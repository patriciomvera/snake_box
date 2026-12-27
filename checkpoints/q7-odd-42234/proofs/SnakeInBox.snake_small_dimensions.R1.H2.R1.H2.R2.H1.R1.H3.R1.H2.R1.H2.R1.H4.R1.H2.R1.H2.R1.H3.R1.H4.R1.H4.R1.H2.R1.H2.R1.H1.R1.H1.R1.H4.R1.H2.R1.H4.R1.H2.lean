import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 117659019165736) (lf 30239321546787) (lf 30239321546787)) (lf 1613893) (lf 53332690034719)) (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3758546982) (lf 16040714439) (lf 132506789159081)) (node (node (lf 2214846487) (lf 15301640199) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 8120901705) (lf 140203773485287))) (node (node (node (lf 172037) (lf 17249067247) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 125356540198966) (lf 127005875314855) (lf 127005875314855)) (lf 1026930679425286276) (lf 140202833862875)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 126459138850916) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 60480119693350)) (node (node (lf 119309428007061) (lf 12214902838) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 12953542831) (lf 136903761928345) (lf 62129856716849))) (node (node (node (lf 1122313) (lf 141304224686305) (lf 1122313) (lf 1122313)) (node (lf 3837174991453258285064) (lf 136351925076026) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 113812943986883) (lf 9371954918371161194654)) (node (node (lf 1677893651) (lf 3277117) (lf 1677893651) (lf 1677893651)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 66528037642343)) (node (node (lf 102815008792731) (lf 15436128358) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 50583441014804) (lf 139104127639757)) (node (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 1144019870952046750) (lf 999920078253801626) (lf 141303419347121))) (node (node (node (lf 630829) (lf 3227907) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 123158724870216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 30238650327059) (lf 3342673) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 5436465223) (lf 136904835916005)) (node (node (lf 4093878293) (lf 11274616839) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 999917878962077846) (lf 69826572574799)) (node (node (lf 55528357404707) (lf 102264782405656) (lf 55528357404707) (lf 55528357404707)) (lf 12953460897) (lf 8389369885) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 55530505150531) (lf 69825498701903)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 15705260122) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 486445941139210276)) (node (node (lf 18143619768341) (lf 3342715) (lf 18143619768341) (lf 18143619768341)) (lf 12416639143) (lf 53331750412361) (lf 8855486620552901755048)) (node (node (lf 6375596055) (lf 1916935) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 53332287234073) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 141304359002361) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 47833655337027) (lf 123710025162911)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 12885991488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362543129) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 12482723857) (lf 53328528777241) (lf 53328528777241)) (lf 12953510047) (lf 1117012018962432152) (lf 4169459615997977296944))) (node (node (node (lf 79791760605864921497911300) (lf 141303956250817) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 117660629778496) (lf 101716705222823) (lf 101716705222823)) (lf 127007486189767) (lf 1843297)) (node (node (lf 1946361877) (lf 3342661) (lf 1946361877) (lf 1946361877)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 120409073885339) (lf 16107217008) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 423386749323493398) (lf 132507057823917)) (node (node (lf 1335331) (lf 1916945) (lf 1335331) (lf 1335331)) (lf 35738221944865) (lf 122060489179290) (lf 132506789224625))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 131954818023496) (lf 25841543503907) (lf 25841543503907)) (lf 3246987285079943315464) (lf 141302345474257)) (node (node (lf 84022336846697872777953286) (lf 3162463) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 6375989323) (lf 132506789404873)) (node (node (lf 10537361557) (lf 12482723847) (lf 10537361557) (lf 10537361557)) (lf 4362575931) (lf 5973401673) (lf 13503521126143398363182)) (node (node (lf 6778331173) (lf 119856968712216) (lf 6778331173) (lf 6778331173)) (lf 106115557105825) (lf 123709890977949) (lf 16712016089)))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 6778593349) (lf 52232909938719)) (node (node (lf 1433759) (lf 3326231) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 139652607492186) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 15638241445)) (node (node (lf 48930482233367) (lf 1187845) (lf 48930482233367) (lf 48930482233367)) (lf 101167352037526) (lf 62128917192781) (lf 130307900137643)) (node (node (lf 1319071) (lf 16643981319) (lf 1319071) (lf 1319071)) (lf 139101174472861) (lf 136904298930391) (lf 9372026984762366017710))) (node (node (node (lf 73735) (lf 141304358969585) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 127558852591782)) (node (node (lf 7969822190145161560200) (lf 14362386518) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 8855446076609906933904) (lf 13429788191944442740780)) (node (node (lf 87046200935750735069642768) (lf 13422362641) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12550856879) (lf 6241869899) (lf 132507192107241))) (node (node (node (lf 7379454313395251101828) (lf 9482770506747171569856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 126456722931776) (lf 128104984289445) (lf 128104984289445)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 85771907383428) (lf 3260743) (lf 85771907383428) (lf 85771907383428)) (lf 62126769446957) (lf 14027432133) (lf 62129454227497)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120780440) (lf 51682885550102) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 35737886392352) (lf 6241869901) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 3825508373) (lf 14027448523) (lf 128108608430249)) (node (node (lf 12684894365) (lf 13422362631) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 66526963769431) (lf 140203907735787)) (node (node (lf 125905424130211) (lf 15704719384) (lf 125905424130211) (lf 125905424130211)) (lf 1597507) (lf 139103322218653) (lf 1153058409375531192)))) (node (node (node (node (lf 1597603) (lf 1153060608667254972) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 109963377180726) (lf 100616656707747) (lf 100616656707747)) (lf 125907571876035) (lf 105785658228184424664121374)) (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 131956428636256) (lf 12684992683) (lf 12684992683)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 3246879176145877778440) (lf 10201636888) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3825655833) (lf 114912858317001) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 17046683655) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 1122439) (lf 141304358904001) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 1450159) (lf 16644915320) (lf 1450159) (lf 1450159)) (lf 5167996997) (lf 62129454243941)) (node (node (lf 32437673615379) (lf 15033475168) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 6241689621) (lf 132507057873069)) (node (node (lf 123708011454623) (lf 14630469649) (lf 123708011454623) (lf 123708011454623)) (lf 17114292383) (lf 122610379350171) (lf 132507192074417))) (node (node (node (lf 237573) (lf 3162371) (lf 237573) (lf 237573)) (node (lf 128105521225897) (lf 138551351017536) (lf 128105521225897) (lf 128105521225897)) (lf 8486466154191170060422) (lf 436900846807679008)) (node (node (lf 47830433718291) (lf 3293515) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 15906480325) (lf 66528037642313)) (node (node (lf 1946378261) (lf 1105937) (lf 1946378261) (lf 1946378261)) (lf 4094124059) (lf 122060287959238) (lf 1957999)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 12953559201) (lf 8389402717) (lf 2072825))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 15705227350) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906183) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3309935) (lf 100615985488019) (lf 100615985488019)) (lf 3758391316) (lf 13893198023) (lf 136904835899593)) (node (node (lf 14832607389) (lf 14630469639) (lf 14832607389) (lf 14832607389)) (lf 4362575901) (lf 66526426882073) (lf 132507192058063)) (node (node (lf 1026915284114751620) (lf 139648178307096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13356277955) (lf 1826911) (lf 1040475))))) (node (node (node (node (node (lf 548883) (lf 8389501021) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 4899512387) (lf 53332690001999)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (lf 128106595131529) (lf 59380608049220)) (node (node (lf 7895918115861830975622) (lf 3195259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3758546966) (lf 16040845519) (lf 136904835670185)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 95509714830349899919622172) (lf 5973286937) (lf 131407411994831))) (node (node (node (lf 303109) (lf 17249067231) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 126456051843126) (lf 127005338427555) (lf 127005338427555)) (lf 1026932878448541828) (lf 123710025195679)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 15705342052) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 57181517430822)) (node (node (lf 101715631349897) (lf 12482723845) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 123709085556937) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 11275477032) (lf 35736342749209) (lf 35736342749209)) (lf 12953542815) (lf 1117015867454570696) (lf 62129722499121))) (node (node (node (lf 40134926082057) (lf 141304224686273) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 138550948364346) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 1946329107) (lf 3309885) (lf 1946329107) (lf 1946329107)) (node (lf 1433767) (lf 139654083887216) (lf 1433767) (lf 1433767)) (lf 7315497029) (lf 62129454243913)) (node (node (lf 120407194837147) (lf 1916933) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 1761367) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1144019870683611294) (lf 122060556427418) (lf 132507057660081))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 125357748158536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 48933703852103) (lf 123710025113761)) (node (node (lf 47830836371475) (lf 3195229) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 6376005711) (lf 128108608659657)) (node (node (lf 6241361941) (lf 11275395112) (lf 6241361941) (lf 6241361941)) (lf 12550758555) (lf 122060220711062) (lf 69826572574767)) (node (node (lf 6778298403) (lf 105563317338136) (lf 6778298403) (lf 6778298403)) (lf 17248559281) (lf 105181121531399715726917660) (lf 17249018089)))) (node (node (node (node (lf 1335429) (lf 68726725247036) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 15704850472) (lf 30239724199971) (lf 30239724199971)) (lf 6778560579) (lf 69825498701855)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 131956025983066) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 15906709733)) (node (node (lf 13745439023113) (lf 1105925) (lf 13745439023113) (lf 13745439023113)) (lf 12416639127) (lf 62127843434569) (lf 9150634525732254580904)) (node (node (lf 423355959239458838) (lf 1917063) (lf 423355959239458838) (lf 423355959239458838)) (lf 139100906021037) (lf 66526963769369) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 141304359002353) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56629748359235) (lf 140202833862863)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 130857454854342)) (node (node (lf 7969822190145161576596) (lf 13422362629) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120705081) (lf 8265082710607389065360) (lf 68726792429613)) (node (node (lf 53330676293661) (lf 12483436602) (lf 53330676293661) (lf 53330676293661)) (lf 17114341559) (lf 1117015867454455960) (lf 508967238280806448))) (node (node (node (lf 110512261243017) (lf 141303956119745) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 119859653066816) (lf 97318121824393) (lf 97318121824393)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 204821) (lf 3162439) (lf 204821) (lf 204821)) (lf 62126769446959) (lf 13758980293) (lf 57731273269289)) (node (node (lf 102815008776339) (lf 16643981317) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 51682952798230) (lf 139104396091597)) (node (node (lf 2617548835) (lf 1917073) (lf 2617548835) (lf 2617548835)) (lf 35738154893360) (lf 1810525) (lf 141303419117745))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 1342097980676988962) (lf 136352864600136) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 3837319124235667931144) (lf 123709622460577)) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 6375989319) (lf 132506789404841)) (node (node (lf 12684861595) (lf 12483354682) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 8120901719) (lf 13503584177088541343790)) (node (node (lf 6778363941) (lf 123155503644696) (lf 6778363941) (lf 6778363941)) (lf 141300197728417) (lf 139103053766861) (lf 16712016057)))) (node (node (node (node (lf 1597575) (lf 16980484317) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6778626117) (lf 69825364418639)) (node (node (lf 1695903) (lf 3162395) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 125359358771296) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 128108474179749)) (node (node (lf 48932092846103) (lf 1089553) (lf 48932092846103) (lf 48932092846103)) (lf 1515577) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (lf 864795044787617948) (lf 123709622509721) (lf 8855513644349823500462))) (node (node (node (lf 188423) (lf 141304358969569) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 47834057990211) (lf 122610245099679)) (node (node (lf 14295127719955) (lf 3244331) (lf 14295127719955) (lf 14295127719955)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 1269787) (lf 14630469637) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 8855446076609772716176) (lf 132507057873125)) (node (node (lf 123705863954589) (lf 13422960712) (lf 123705863954589) (lf 123705863954589)) (lf 12550856863) (lf 6241869851) (lf 132507192107217))) (node (node (node (lf 237585) (lf 9482770506746634698944) (lf 237585) (lf 237585)) (node (lf 101716168319113) (lf 15705047104) (lf 101716168319113) (lf 101716168319113)) (lf 127008023109831) (lf 436900847076180048)) (node (node (lf 85772108734596) (lf 3342663) (lf 85772108734596) (lf 85772108734596)) (lf 62126769446953) (lf 14832771277) (lf 66527500738633)) (node (node (lf 837756402579759250) (lf 17046683653) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120665752) (lf 122610110881991) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 292766964886405152) (lf 8389369947) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 4093943829) (lf 14027448519) (lf 136905372803301)) (node (node (lf 14832378013) (lf 13422878792) (lf 14832378013) (lf 14832378013)) (lf 4094124061) (lf 53332287348761) (lf 132507192090831)) (node (node (lf 125905692598437) (lf 131951596797976) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 1008927827197264028) (lf 1040509)))) (node (node (node (node (lf 873787397950718084) (lf 2089087) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 117659958689846) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 105785658228184424395685918)) (node (node (lf 139273) (lf 3178785) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 136354475212896) (lf 15906218155) (lf 15906218155)) (lf 1486237360290627659) (lf 1892455)) (node (node (lf 3246879176145877762056) (lf 11274616837) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 8120639543) (lf 123709085573325) (lf 129758144315562)) (node (node (lf 1302679) (lf 17046757502) (lf 1302679) (lf 1302679)) (lf 1135011022429847708) (lf 136904298930377) (lf 1974385))) (node (node (node (lf 1237127) (lf 141304358772929) (lf 1237127) (lf 1237127)) (node (lf 2066251531580122365960) (lf 126456320278586) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 84672462880915) (lf 3260721) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 16913350780) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 50029859659795) (lf 15301640197) (lf 50029859659795) (lf 50029859659795)) (lf 106115288719529) (lf 6174736452) (lf 139104127639781)) (node (node (lf 106113677893785) (lf 14630920282) (lf 106113677893785) (lf 106113677893785)) (lf 17114259631) (lf 121510733373595) (lf 141303419363537))) (node (node (node (lf 630789) (lf 3187075) (lf 630789) (lf 630789)) (node (lf 6789194545579406164104) (lf 139650862661696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489772093574) (lf 436899747296051232)) (node (node (lf 30238650343447) (lf 3342667) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 15906611405) (lf 66528037642281)) (node (node (lf 2214830101) (lf 1187975) (lf 2214830101) (lf 2214830101)) (lf 32989308600346) (lf 999917878962077846) (lf 69826572574823)) (node (node (lf 2751766563) (lf 17046839422) (lf 2751766563) (lf 2751766563)) (lf 12953526449) (lf 6510321693) (lf 2040037))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125705) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 3342703) (lf 118208171532435) (lf 118208171532435)) (lf 4026826772) (lf 14966972619) (lf 128108474212521)) (node (node (lf 8117414157133615939732) (lf 14630838362) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389140541) (lf 6510288969) (lf 132507192058031)) (node (node (lf 1026915284316102788) (lf 100066832859176) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624713411) (lf 53332690034775) (lf 1040443))))) (node (node (node (node (node (lf 548899) (lf 8389500989) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (lf 55530236715075) (lf 69825498701911)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 125358956118106) (lf 3288703019) (lf 3288703019)) (lf 128107668971721) (lf 59380608049188)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30790016876566) (lf 8781650092566125297862) (lf 9150666052579048063176)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 8120901657) (lf 131407411994799))) (node (node (node (lf 565253) (lf 17114718431) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15704965174) (lf 127005875298467) (lf 127005875298467)) (lf 1026932878649892996) (lf 123710025162959)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 495453140528185382)) (node (node (lf 119309428072601) (lf 12483338298) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 132505178579145) (lf 62129722662957)) (node (node (lf 53328528793625) (lf 12214255633) (lf 53328528793625) (lf 53328528793625)) (lf 17114341563) (lf 1008925627905540248) (lf 508967238281003088))) (node (node (node (lf 79790579942186610048679940) (lf 141304224555201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837174995301750308872) (lf 139650460008506) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 172051) (lf 3350935) (lf 172051) (lf 172051)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 102814874558611) (lf 1917061) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 52232641372183) (lf 139104396091621)) (node (node (lf 8265006124671624773776) (lf 15435874321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144016572148727966) (lf 999920078253801626) (lf 141303419314385))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 126457259802696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120437257) (lf 141302345490593)) (node (node (lf 47832446984211) (lf 3277149) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 7449747535) (lf 128108608659625)) (node (node (lf 6241624093) (lf 12214255623) (lf 6241624093) (lf 6241624093)) (lf 103366643761306) (lf 1777753) (lf 69826438291535)) (node (node (lf 3020234789) (lf 109961363914776) (lf 3020234789) (lf 3020234789)) (lf 17248559265) (lf 123709890977997) (lf 17249018073)))) (node (node (node (node (lf 1597573) (lf 17249050861) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 5167980613) (lf 52232909938767)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 136354072559706) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 31337759301653) (lf 1089543) (lf 31337759301653) (lf 31337759301653)) (lf 101717107859607) (lf 62128917192783) (lf 9150666052578913616040)) (node (node (lf 10805829787) (lf 16107044871) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 66526426767385) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 141304359002337) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 139650191573046) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 15705358438) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 130857454854310)) (node (node (lf 7969822186296669536392) (lf 13422862408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825541145) (lf 8855378520966094717072) (lf 13429734148748914294828)) (node (node (lf 53330676293657) (lf 12885426193) (lf 53330676293657) (lf 53330676293657)) (lf 17114341551) (lf 1794139) (lf 508967238012370992))) (node (node (node (lf 6198790635083801870468) (lf 141303419248833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 123158187999296) (lf 128104984289447) (lf 128104984289447)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 237589) (lf 3211591) (lf 237589) (lf 237589)) (lf 35737416605737) (lf 14832738507) (lf 66528037642341)) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 48384350666774) (lf 139104396091565)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 35738154893344) (lf 6510321755) (lf 9445818464107210014928))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 1342104577880981547) (lf 138551887888456) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 3837319128084159971336) (lf 141302345441441)) (node (node (lf 87421443301523) (lf 3342687) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 7449731143) (lf 136904835915977)) (node (node (lf 14832345243) (lf 12885426183) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 5973401625) (lf 13503584176538181550126)) (node (node (lf 88255274378863047984037892) (lf 125354526933016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197630113) (lf 139103053766813) (lf 16711884985)))) (node (node (node (node (lf 1335443) (lf 16980484285) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 1695919) (lf 3195163) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 126458870415456) (lf 11879686315) (lf 11879686315)) (lf 50033081278531) (lf 15906676901)) (node (node (lf 3246879176145877778452) (lf 1187973) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362543159) (lf 101553310987325458780586000) (lf 130857723322570)) (node (node (lf 10671579287) (lf 16912449543) (lf 10671579287) (lf 10671579287)) (lf 1135012671898730668) (lf 136903762043081) (lf 9372026984762365821102))) (node (node (node (lf 319495) (lf 141304358969537) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 56630151012419) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 139653412798566) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 130857387475110)) (node (node (lf 32437539397651) (lf 14630821978) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023593) (lf 6241853509) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 17114292407) (lf 423388948615217178) (lf 141303419363561))) (node (node (node (lf 368657) (lf 9482770504547611443392) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 131954281152576) (lf 128105521160357) (lf 128105521160357)) (lf 7896134315035445444742) (lf 436900847076180000)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (lf 91880723694654925561987088) (lf 15906513101) (lf 66527500738601)) (node (node (lf 981871590655615122) (lf 17046741118) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 122610110881943) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 12953559225) (lf 6241869853) (lf 9445818464106941382832))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 3211631) (lf 118208171548823) (lf 118208171548823)) (lf 4026990628) (lf 14966989007) (lf 132506789388489)) (node (node (lf 12684861589) (lf 14362001415) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 66526426882121) (lf 132507192090799)) (node (node (lf 774711505958748292) (lf 136349643374616) (lf 774711505958748292) (lf 774711505958748292)) (lf 5033730115) (lf 1135028616763637916) (lf 1024091)))) (node (node (node (node (lf 1089541) (lf 8523735135) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 119858981978166) (lf 100617059377319) (lf 100617059377319)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 270353) (lf 3211553) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 138553498501216) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 11275378728) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558569) (lf 123709085573321) (lf 130857655943338)) (node (node (lf 14966579351) (lf 10200743953) (lf 14966579351) (lf 14966579351)) (lf 1135012671898615964) (lf 123709622395033) (lf 62129856946257))) (node (node (node (lf 1368199) (lf 141304224751841) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750325284) (lf 15704997946) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 17047568510) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 10404224882845128286226) (lf 15301910628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719513) (lf 6174736404) (lf 130307900350669)) (node (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 17114259615) (lf 122610245001371) (lf 141303419347177))) (node (node (node (lf 368669) (lf 3195139) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 117661166649416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 47830836387863) (lf 3178833) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 8707854109071898132676) (lf 66527500509225)) (node (node (lf 4093911069) (lf 10200743943) (lf 4093911069) (lf 4093911069)) (lf 12685107371) (lf 122060287959190) (lf 62129856897103)) (node (node (lf 55528088969251) (lf 92369177608216) (lf 55528088969251) (lf 55528088969251)) (lf 12953526433) (lf 68725987057741) (lf 2072805))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147913) (lf 1876069)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (lf 32989107224596) (lf 16040714443) (lf 136905372803273)) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 8120967257) (lf 140203907735759)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 53332690034767) (lf 745531))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8389369917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 5167947843) (lf 53332690001951)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 57181383196708)) (node (node (lf 1253401) (lf 3309947) (lf 1253401) (lf 1253401)) (lf 30790016876566) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 66526963769417) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 140754603065566) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 131953610063926) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 140202833862871)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 136354743648356) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 12885426181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362543145) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 12953510063) (lf 1117015867454570648) (lf 508967238281003056))) (node (node (node (lf 79791760533807327459983364) (lf 141303956250849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 109964048269376) (lf 97318121824421) (lf 97318121824421)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 1946361877) (lf 3178821) (lf 1946361877) (lf 1946361877)) (node (lf 1958063) (lf 139654620758136) (lf 1958063) (lf 1958063)) (lf 3984911095072614334532) (lf 66527500755017)) (node (node (lf 120407060603027) (lf 16107044869) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 51682952798278) (lf 132507057823949)) (node (node (lf 8265006124671624741008) (lf 15436226662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1581121) (lf 120960977551514) (lf 141303419314353))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 15705112648) (lf 1400875) (lf 1400875)) (lf 3837319128084159971396) (lf 141302345474265)) (node (node (lf 47832447049751) (lf 3342685) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 5302214727) (lf 136905372803303)) (node (node (lf 10805813403) (lf 12214919222) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 6510288983) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171377) (lf 139103322218715) (lf 17249018041)))) (node (node (node (node (lf 1204359) (lf 17249050845) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 136350717116456) (lf 56628540137507) (lf 56628540137507)) (lf 55530505183301) (lf 69825364451415)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 138553095848026) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 15638241477)) (node (node (lf 18143619768329) (lf 1106053) (lf 18143619768329) (lf 18143619768329)) (lf 12282290327) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 10805829783) (lf 16107233392) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 123709622509769) (lf 9372026984762366017742))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 105565599039546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3326247) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 7969822190145161576584) (lf 14362001413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639529) (lf 8855446076609906966672) (lf 13429788193594314162220)) (node (node (lf 87045020344130017658339344) (lf 12886089792) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 17114341535) (lf 6376104027) (lf 508966138500743216))) (node (node (node (lf 7379382255801213173892) (lf 9482770506747171700960) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 125357211287616) (lf 128105521160359) (lf 128105521160359)) (lf 127007486173379) (lf 53332689952801)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 15906480331) (lf 62129454227529)) (node (node (lf 120409073901723) (lf 16912449541) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120780456) (lf 423386749323493398) (lf 9298240007368016167116)) (node (node (lf 23092294615075) (lf 16107315312) (lf 23092294615075) (lf 23092294615075)) (lf 35738154827808) (lf 68725987057755) (lf 9445818464107210014896))) (node (node (node (lf 1417373) (lf 3260681) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 139651399532616) (lf 129204361732267) (lf 129204361732267)) (lf 3837319128084159954952) (lf 141302345375905)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497287824) (lf 7449862223) (lf 136904835915945)) (node (node (lf 10805813397) (lf 12886007872) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 53332287348809) (lf 132507192090855)) (node (node (lf 95119098552483) (lf 126454038577176) (lf 95119098552483) (lf 95119098552483)) (lf 9445602263833815416992) (lf 139103322218701) (lf 141303956185305)))) (node (node (node (node (lf 1597587) (lf 16980353213) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 105565330604086) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 105784551419033653416149022)) (node (node (lf 927837191354318982) (lf 3244315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 15705309280) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 15369543845)) (node (node (lf 3246879172297385738248) (lf 10200743941) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825655849) (lf 101553901283135817486237712) (lf 130857723322538)) (node (node (lf 1302683) (lf 16912539772) (lf 1302683) (lf 1302683)) (lf 1135012671898730652) (lf 119311441666201) (lf 9372026984762097385646))) (node (node (node (lf 581639) (lf 141304358904033) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 123157785346106) (lf 57727649128487) (lf 57727649128487)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 16108044400) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 1908841)) (node (node (lf 50029725442067) (lf 15033171973) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023577) (lf 5973254165) (lf 132507057873101)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 17114292399) (lf 122610379350219) (lf 132507192074449))) (node (node (node (lf 630801) (lf 9482761497348356702400) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 136352327729216) (lf 101716705222793) (lf 101716705222793)) (lf 8486430125394151096454) (lf 436900847076114464)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 14832738501) (lf 57731139051561)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 4094124075) (lf 122609976533143) (lf 9298240007367613317292)) (node (node (lf 93469629776035) (lf 16912621692) (lf 93469629776035) (lf 93469629776035)) (lf 12953559217) (lf 6510321741) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (lf 4026990612) (lf 16040730831) (lf 132506789388457)) (node (node (lf 14832345237) (lf 14362402902) (lf 14832345237) (lf 14832345237)) (lf 4362575917) (lf 48934106505241) (lf 140203907735783)) (node (node (lf 1026913085091496068) (lf 138548666662936) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 40686628405315) (lf 1135030266232406172) (lf 1024059)))) (node (node (node (node (lf 73733) (lf 8523726942) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 123157516910646) (lf 127005338443943) (lf 127005338443943)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 401425) (lf 3244321) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 60480119693382)) (node (node (lf 101715631349911) (lf 12214255621) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558553) (lf 132505178595529) (lf 1941613)) (node (node (lf 1826975) (lf 10201735192) (lf 1826975) (lf 1826975)) (lf 12953542839) (lf 136904298930329) (lf 62129856946225))) (node (node (node (lf 1630343) (lf 141304224751809) (lf 1630343) (lf 1630343)) (node (lf 3837138962656239321096) (lf 131953878499386) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 98531217821735768159698950) (lf 8265145767599913156766)) (node (node (lf 1677893651) (lf 3326257) (lf 1677893651) (lf 1677893651)) (node (lf 1433771) (lf 136355548954736) (lf 1433771) (lf 1433771)) (lf 7315529805) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 15435874309) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184567) (lf 5906137108) (lf 130307900350637)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 864793395251757214) (lf 122060556427466) (lf 132507057856721))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 141302345490649)) (node (node (lf 47832447000599) (lf 3211601) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 1695823) (lf 132506789404901)) (node (node (lf 6241394717) (lf 10201653272) (lf 6241394717) (lf 6241394717)) (lf 12685107355) (lf 118761685827734) (lf 62129856897071)) (node (node (lf 3020202019) (lf 100065759117336) (lf 3020202019) (lf 3020202019)) (lf 17248559289) (lf 8389369933) (lf 16913465572))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107132035269) (lf 57731139018789)) (node (node (lf 118209782210711) (lf 3162491) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 14966972615) (lf 136905372803241)) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (lf 68723839311901) (lf 6510288921) (lf 140203907735727)) (node (node (lf 25841275035683) (lf 105564391079976) (lf 25841275035683) (lf 25841275035683)) (lf 111063963566275) (lf 69825498701915) (lf 1702429936700833850))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x843f885650a7d2d4e4a58b5116a6249c18a891f0fb22dba5d7c1fd06212e9e3ec894f0fb624ec35b802500462e9a5d6c77116612eae294876f0f992e9e5d386890e42251a5d4c02300420bf25d3c6b70de62d725d2c1fd0d492e8e218869e9743179c40c4b9f8eee209a474c90111d1221e47688678106219c4434b9d87a22e6e3d086589733144c32c411382262d1a5cbc5f90cb11d1e3a380748227044c5a84b9586f60f325c9c609103d2e46225855e96fb1d2c5be4b8f8eb61a7a5c6c2210d592e2e31c8b898f16209a5c3c44b0d552e1616180969707109c34f4b818b1e15725bfc61d0ab92df63a6807496f7112c2b04b79833e0f0c5bbc2bf06c9224e480889296eb067c1e14b738c62170a44ac90511292dc639086b90d092dbe4a787f70fe6248c1da895296db18bc5b5c4ad0b912da649f8b6784420c425b2c6330ac52d8e1a1831096c312bc2e44b5f871e01d25aecb5712752d6e289846e96a720d441f8b5296b3109c2b14b57804a008c3434b558c62158a5a9c9530fe6253a455c8fd11552d46011802105f12d3e21c854709de1a7a5a6c44b0d612d2e47e88ce9693183421c8546968f0094010853e968b1ddc3ea4b439076163c313867896830dd417a4b3f862e0be259ec4110d0d2cde2808b36967709f438e4b398ede1c7259bc2c7012d2cc64188826965f12bc13e801a90bf217c54b4b2d899e171a595c2090d412c7e3be8b179056209a586c0e701ca2b92585c0bd0a79217e5958a9d162e2a7c5868b0b163e29cc42f87dd15252c7e389827b04fa09d44df897f12720ee404b84f9095613ec2b1801b104e03c41d284a1016a02e41ae81c7101e05ec03a4b1796562a745858b0d04f609f413a89bf12fe24e43fc8a83095e12b4253801b012e01d40a885ed1669217e586835d0a862cac54e8b0d16161c4c388827b04fa26fc4bf8939165a206459788291056293454d8acb15322c7c1b183b9076a102c1958097162e287c26f84f900360c0c42f80d50d0202ec05e82f8965b150c5958a9d161a2c2c389827b04fa09d44df897f127226f44be89370b96133403a8157074a0ee41da8a4d012e2c5c50f84df09f213ec00d8827015620a44158a9b15962a64190853b0816104c42f872500c60c0443881fd10b61ad442c8a95041e001a595cb0b161a09ec4df897f0fe61fd454f8a83095a0ee404b4b1f963e2a745868b0b04f609f44df897f12722cb45988a4d16562a644158a9f0ff22a0c25784ad0036025c0a88b35833e170a58fcb0b161a09ec13e89bf12fe24e43f987f5153e2a0c2578b1f00362cce0a885c296632cb45978a9d0fe60e9454f4b2f961a2c2c13d89bf12fe20bc54f87f9150612b41d18096965b2c3458587130e2209ec5968a9d06ba2062596c9bf12fe1fcc3fa8a9f15062c7c4134b2b878e1e6c586836316562a7442987f51046170c5414b2b961a1e6c1e38363161609f44bf89390fb22a6c42a832b07720ed458b8a1f00360c0c56f853e9653102c3414b2781be0c0a592c4110ad214ea591c2090601217e53989bd12fa24dc54d86cd06420c0c180868501ca039c0fe81cb000e1ad442e885f15292c8626d871496172c341b18b0a9633203c4134b0b92fe26fc58c85c915061fe454f87f5153a0ee45858827101a1c5258ccb0d04f609f413a89bf12fe24e458c8a830ff21fd454f8a9d104a1c5438f873b0e6a2a4c54c819f076a0e9404b8a1f149a13fc31c87d914e62a6c18a86cd06061a0c06a80df080227ac1ff801b15e6033c05d4b19937e25fc49c85c7163e2a7c3f98a9d163217b403a4b1f8c6e18d404b4b1d818a0bda42fc85f04222b8257cc00703d62be258cc5eb0b8d2c462f58074961b2c441b2897f137e2c3454f8b1916161c7438b8939162a2a743fa8a83095a0edc04b4b19961a2c7258ac38d15e52c3658889bf12721fcc54e8b1506ca1fcc54e838d16192c5638d8af3071a0d92589c7170e3a0a9c2678074962326fc49c8b1102a2051454187f516262a745798716962326fc4bf89391622053c0a48b130e2e1c7457984ad153a025c3f98b1496232c6454d893912fe2a0c3fc87f5153e2a7458f801b16260ed41d28717143e293438f87350e760c8454c8a930d9a0c045888684963f2c7c5898b170e392c7e54187f9163b0ee454f4b19927225fc4df819716261c5c38e84cf162e006c58c8149095a01d404b8b1b854a0b0c0eb4b1995061fd43ec8a9c962f26fc4bf84af09562a0c04b87f9162b0edc54f4b13832e26fc4bf8939058e025c3c384fd153e1c6c3f987f9153a2a0c0a48af2962307f4587c1d903ad2c364df89390fe61fe454e8a830716129c03a4b0b8f121e1c04b4b0980c606c4439890511392c1e43f8b0580c62c0e42f88729603216c0628aff90b2001a57ec4af0e352bee0038af980c62164480887095ef1b343424af590fa240446e4af38e861d0403a4af1895a2bbe31a85be95db112c2ac4aeb88222982220c44115d312a41ff4ae786c6170a572c20f04222b8e003808310ba241443f4ae190fe020a56fc0d515bb02f405d4adb87f61c5256cc341025d2b5e07b855e95ab08843584ad395a629cc2c38a5c95a715c42ba8a6095a30c6c1958a16959f2b3c5538ab10d722afa567cacf15421b045524acf8d761b345574acb95962b362be856b14e52b2e53e85671535) (q (ReplayFast.packedGroup 6 0x14ea672c5cb0bea26dc2f389bf0afa03dc62b4c9f985e273c6408c9e99c703542b14c9f99c230bc4e7865d106e327a612c01701723092670c06500d217da654c99f01ee269a617cca9134e19746178cdf8ac6331e06a8cc586360c0a617c5f519a2179c4df8cc70aca109c617844b13661b646624c2f884e33444e386c10cba203c5c789db185e209a66ec0cb0a8133663d083d0995317d466885e7137e331c2b2865d19b2165c07b89b30ac61b6428984271951336e208846699b3267c66bc5cb18d13346663806500d217dc2c98cd1133d335600b84510202158a669c781104d3346663856518a9333e3908be2998f19742e58cc70aba03dc634899e998f331c4d3831b1995333620885409997035418189a699931fcc4ed4cc78cba1572662c513195332a42334cc38822270a660c3210605328e0d68ca2996706b419b8ca3819604522fac65d0152029403280691376328c2f985f519661fe44ed4cbf8d3e109c2ac4b9f90562e7a63ecc970ab931b605480a7010e022463e8c6d0fad319605480a718c932f635c8b8e98e315bc6384cbb8152029c38f8ca10fa132e62188cb78a26119a65ac5810a7532ce41686789963210433c4caf880214ea656c73b139532ae1818b0d060122064408082994b10c42a64ca3994615942e58ca50a7a14ec62e859d136632a62088ca78fba270a652c9bb0fea275a651c06500d217ca632c75918ca1f4a650c76f1395316605480a70d6e316264fcc8b104d32763c089ca97e70ce45f989a29937005c0a88c24993312244d94c9781aa0c0a64ac7210d05324e0f489a29923029c052882307dd323605480a71919323e38f8c8b0fa532363ea8c8b8ee2272a644c7970e29321e28985870ca532162138c2e990703542af4c8190563112625c58b189531860f486848cbb01a4032865d18c2189c31885f298ff07a43434c7d8152029c3ea88110fa1319e37387d498c3276c6308c6700d201942f985b70bf2272c409871518f71d6440f4c798e3e1a0a63bc0a90146112c3768595091d31d606582f898e715ec638c5130ca531be0f482f498cf319c4ed4c6d8e6a1e62635c0f7067a04ba634c58517d1319e32e861d0ff226ea632c7351395318e07b812e98c3197403480650bee18742fa465d81120214630865d0c893186034806518c217dc31085f498c30214044865d0c7e16dc4e58813104a1c52627c4270a8d311661d89ca8cbb26dc2e580a5014619746228c4f13a615ac29e8c5f817a04a462ec0cb133d316e05280a306260cdc097899e98b31f543eb87770e8a271c35d89c298af2fa44cf4c4f936e028c62280a5189e04bc4cf856d18ab172c5f44c4f988a26dc2e580a501460c4c623899f02520d341a580bd1346313c4d74c5383d20be2628c5690a79313e3ec87db13ae270c1bd81e905f931361698242989706b432a4c498fb2274a622c0d5136e17e46228c4313a531162e589b7188a267c623c56d17d1311605280a300ca245462280ef068a03440984c4581aa0294051808512b6269c08280b502620c4c1814c438ad6152a620c0df0a9530fe24789b2987b03542a54c3b8152029c3b887350fa530e616987a6986f159405480a51066166c33b89b30b9630d6208853a98670d9c17a4c318c4219da617c7590d3d30b605380a306862f72615c427091530a60d2865897e7029c0518313064a2fca613c4b30b7d309625985c89847029c05186b70daa09944d14b5b88222d6a610c5130f5d307e21886a2983b08940eb4c1b880a10a423542398472046a60cc3130609305e0c48ae2982b001c454885d920a2172609c0a901461bc4225848a960f2c1c0414c11851e0a241e94c0f8a261e92606c1a707a1302e195831b17d626ba063c0c705ed3026065853e980f0da41e64c0583fa1a82601c32b06d20bd2600cb0d134d2d1605480a710562d125ffc6f10d552ff6438806297f717e433b4bf983d22cf25fbc31b17eb0e7c4d34bf384c608844d34bf18da62f8a57fc4010915216e42d8afe97df10c42a34bed851e2bea5f5c3ab134d2fa6065853c97cf1b344e74be581960bda5f1c4110d052f8606581e9065a0be246ac90111a90e5e1fd84cb08450e561cb806f07292f7e19d8bdd8442098a5afc39116bd2f6e3bd82230d592f660df85f10ce92f5e41383af166d2ed62298bb48eab136c03a85f10ea92f5626b841e97a7135c2114bd18ef61f525e7c0a5015226dc4df85910cf12f36033806901521d543eb4bcb8aba11d42b14b118bda2c425e4c4fd09e21f525e3c77d0a3e1f525dfc347038204ba49bcb53126e246c1978b509777167433c4bb788921aaa5b4c6e90d5924de5e289370aca2d1a49bcb5301aa2444485893716a20cac18d8927123e157c2ae84ff0c520e9c04b493796a624dc5db892b0b0e2efc06a855f084e2d4418d8bbb16d12ede5db8bc5925e2f065d98b52976f044c48b804b16a60354488890b0b2e2efc097855f0aba111c0c980971782249c5db8bc386362d425e0c91101aa044c48b859700962efc097812d02de15740c983c7038a2dfc31389330ff2254a5dfc02300420c4c17c4bbb8d8e2eea5b4cb69123d2ef635b86b09777009400f846a977318942238560976f0e9c48f4bb58ef21aaa5d9c56b168d2ec621386b4974f07f41804b6f83fa1ab25a9c94b16a20c4c5a98ba7004a) (ReplayFast.packedGroup 6 0x8b2114c03d0451041601d8104883f00b420f40d38052034a176c0a705d907ee01581fa838b02940e2422f807a08ba115c03d0455108e0168422884b00b421241f9805607e20fbc02b03ed07d601581f49a4700a46914c2f899630ba1cbc02d072d35a62c885589acf15e46204d65852a0bb26b1c1ad06520f326b0c1790bee357e039839c9abb012c0974d5b895a1c6a6acc4530d69355e33b8671038216a26aac4ad0e29354e0dd83ee9aa3140c27a87d49a9f1f3c27b87d69a9b2e9c3564d4b895a16fa6a4c4ad0f061c526a3c58f0ab1351602581309a871c442e34d418a4e19da69fc7370e7201d243ec87d010534f625087149a77141c32c4d398d3a0c0269bc2b3060121e603188eb10f134d630785468cd719ac3eb4d1d81be3472699c1fd1a630354182485d90ba001a697c4270ac134b616a8b0380c62c0c45c4d2b855e0c02689c1d91a2534a605e82f69a4f1d643d34d258e0616843f84d23816e05a40684d2183a607e268fc04b024d347618c83049a37012c2d0812e9a33012c2484d178c0a152a68ac20f0d41344e38f86989a231c0c2ca87f09a1f145c57acaf5010534363d381d90592096a685c84b1a131c0c3f84d0789560ffa682c42707fd1d4642685290fa91d1e3a487468e9f1d3c0398750919724044654d038eb61a82680c6d1187133fe218854e99fb037c2bb854c99f70ecc59b4cf98bde17c403a4cf78b9a17fc625425384aa094c2484cf58c061964679c4e10a8d33c60388073072533be2b3853a99db1aec3514ce989aa14aa5c2c03d170933862088a6699a30b743bf87d4999715ec61a4c459326025a43ec90110f930be1fd84b2971f17ec2a34b2f8eee273a438c9c704d2276c2fa810d13ae2e3c4e986a700ce24544ad80690b9621c43ab856b0fee26ac4e587810a7a1c5c38a80bd06c62cbc1d283b5017626bc4d388cf81aa3302439c827074a215a438c9c704d2276c086865d00ca01a43bb8827106e17da134cc6d021b270c1348b8f0bea179c4df89c70d4e150c56580a90146172c29d8871080210444cf85a71366122424884270de21ba429e854d0a8e268c4e7810901be043430289a713b60eac66889ae90e3271c35385f50a862e3c2f38acb137e172c29d840108261044205853d10e6181443889da90e702f44d98107138e255c05480a50146026448885470a96194c32a842701aa13840c0815b0916049c21e86f10626233446789a3120a23f4439889f00c606bc600c1e510ff0ddc17a48718cba272c3c08b1884d31a9c2fa8543171e179c56589bf13a6270c32e8957013224442e586bb19c2169c08382690a76102c29e869f169e1a8c2a6854705662c34056860710b3020c074888311ee223a134c6a7084e17d45c785430bce172c32e89d3137e2b2c67085a30b4e270c05480a3185e26bc29d84010826122c29e826913b632042e586a7171e17d42f389bf0a862b2c32e89d319c2169c2d18427185e26bc4e186bb0a76104c05180a90802122c29e843708721a6c4ab80a7013224444e7870710b2152c303887f0d4207f40668c4504b60764342872500c621c4480887d01060b2c3d6864f180131164ab809912220d044d380c515c930060fe86bb014e028c12d81d90d0a1e8c19583d090ff1aec4ab809912221d7c041887f120a21cc600865b0f3a1e843428c45019a018a622c28f079d300604c89110c9e06ac031872505a21eba42cc0bd171e17d42f389bf0d4e10dc21c85431596255c05280a3013224442e580d50a8a02b4093865506260d040d389a715ca0c02134c0bd13a6270c21b84390d761a6c4ab80a50146026448886050a96194c32a80d5015a069c0d5812704d2273c383875b06823004350426988be255c04c89110f361c0428b89a311ba237c480890510b221f443980070106018c10181e304d2073a617c5f5171e1a9c2a185e70b9619744e989bf159633842d185a70d3602a405280a3188a276c302853b0a96100406a848b0a7a02f4093833d068e269c6178706988b274c34d80a9014a028c605853d188a14ec05e840109161c1c1a381270756332a622c82f188933864e18ce119d2276a675c0d50a9933a635d869b0a86255c05480a301320214032895b1222022429d84010822102c61f89b309122d3c351854d08ba2c3400b83fd134e1724672c3b502a53386302853b080230fc2a34c999052209a62bc2d30f5d30fe05480a3084e10c464c4c378d721a0a5e7c73313952e3e3538bcf138e197405480a300ca01a42e587d90fb617dc4e18c3713b6315c33387e3108e273c35c8b8f084e10c461f4c578152029433c85650b3e315a61bc7db138602a40528833186e19e25e7c06500d22f3c3ec85f6979f19744e585f5179e276c66fc5e718d92f3e4198cd28d4f1a9c4e987d9179d334616983d0979f275c35389d30cba33843248bcf198720cc6644c9f8d7e31fa353c9b70d4e3342636c7f313ad319629d86df198530be4ed85f50bce26fc2be89c712ae026448885cb108631b46328cc50d6e207c30586090d3e1a8429e853b07e602b457246a7936e33944d3865d19be327c61789cf084e1a9c6744ce5936e30bc4e7865d19ca158c675880f0152029c40989cb0ede1f4a675c427193e30bc4e78ce9938e203c6328c6d19cf1adc34f46a78152029c40788130fa61a9c3eb4aff95fe))) (q (q (ReplayFast.packedGroup 6 0x9fa715c7fb142638ac4fc832d01960be40f48dfe9c571fec7178e2a9c6b03340628bfd10ea216c719c86d040638c602382409c5f1fec5098e2f14b6262c6ff4e2f8ff6284c197857d1ba6383c08389d91332254c3ee8aab1b3e07a46378685167a1a1c17c836706ae104c29c840b018a2ff4031887510b623cc43681cf0e5e011c1008245145a0b243d1833d0cb606841f74e2d86d2358a715c7d9158d38a607b8b918b2e2e42713c4110a7d389604d809f0489388e15882b3047938762be8e1c9c431f744e04e1f90fa2b845fe8df70826150270ec87d11022b845fe8df7080e218470dc0c50a79101e203853a911b0c0c69b888d01d5386620886889c2f1d6c5284e1584e61c5a709c3691c23069c1e64e0f86e6383606682f69c17004c007803c9c131c8c28887a49c0f07a43444e0588961ba4701c76f0d553806200853e9bff1f745554dfd8976196a6fdc3f90ac537e63ee8a849bef176c2eb8b049beb0cbc6e94df38fba2a3a6f8c427197937be3ec8a8c9bdb17346f44dd98bae37626f5c0f7025537a62bf8be89bcf1cbc03188f29bcb27144c28b069bc703dc2ae4de1835e196a6efc20704062b8a6eec5070ca5376e43e88c69bb3143c3294dd783b21a626eac2d30795374e1b881e505e9374646588c69b9f159c2b48a609b9b0c741804dcb85a60c9c1e54dc99882289a25bc6e10d55126625b84989b8f1c7c6b54dc58a2611b26e1c0a1013a19626e0c9bb0026003c00888fc800f105400388c89b7f102c21e4dbd8fb22b226ddc7fb0ffa2a42446c88d110136e60d78db790ca22826dac5d71b67104c29d4db186560cbc4ff4daf865e0c6c4fd498b86d2262a6d6c7fb0ff228d26d4cda91b562a0c3078a729b5717fc3028a709b532a7c54085fb1521369e31c863b0025369627a84ff091d368e1b783ca9b4314442868b06867336844fd833913bd3686192832313b9367e55586d51425367616082c503ad366e11186b49b3334fc38a4d97812a13ec38e829b04fd365637486aa9b271fdc51e4d9189fe13ec1ff4d8f807e00ec2af4d8d89fe11726c5c7f515113626080855e9af335e455b46418a061e5c04886448c7b1904049863c9b0f023c04586449b0b1ed43de87149b071fdc6c0c7f3148935fe0ce81049afb1b4436d8aa680a3028c0284d7b9af627ec18f89dc9af70ccc18e89de9af31c845514d77929a274c03a4d7593d2037c50e4d738fea35c63fb8a349adf0bac1508d65852a1c5a690c95b0ae2259a5a0c07102a5266e01f803d0d69265e38a829b0ead260e0e98982932707a45a0498f97fa060443e498b864e31ba4c3c4af07fd0a6e38a829b0e39260e14b81f492ff0c74591497b8ae631024bbc1e70d0925be2b48bee92d71aec5ab401b9292006a4b3c93112dd258e494896a92bf24844b3495192a2258a4adc93912bd25664a6895a926b25544ac490b928a242a484c92d1211241e48c8906920b25044824903927a240a480c91d120123fe49288fe91fb24d447e4097922a025a47bc91511ed23ae48988ea8073009c01c402f921a00ba462c01d118925ce0158d20921f0ad46b24051804e0142026c0270099013e013804e808f026c023404581360112024c09b0091011e0188046808b00c402240498062012204bc90f012d004e00980968023004404b400f801e025a00dc98f003525be4bb801a92d725bc00d496792ce006a4b1c9970035257e4bf801a92b7264c00d49599336006a485c98b003524264b9801a920f257c00d4905930e006a481c983003524064b1801a91ff25ac00d48fd92f6006a47bc95b003523ae4ac801a811b023400d408b8116006a01fc03f003500f601e801a807300e400d402f805e006a462c90b0035023e047801a807700ec00d4063918a018a003c8c5000d22fe46288be9123231444848af918a22ba041c8eb0105236647588d890ef23dc43b486591ee2192431c8f710c5234647b88d0917723dc45d486f91ee21ba430c8fd10c1229647e88a4911b23f4446486d91fa21b23ffc9050ffd238e48288e291af241446b48a3920a228a442c901110922c648088b0914f24044534889920222223ffc9030ffd221647f87fe910724243ff487b920e1ffa041c885010521de441808280c721ec031487590ea018a432c87700c5001e432800690c7218c003486190c2001a67fc57519fd35b635e8be2961b00cc5864ae5806a2b92667c6c3199d33560098cd497af00fc5eb4bcd814e2f32692c34d1a49340e35c8d0299f700fc67d4d1b869a346a6b5c6bf18c131664158c5897b321145ec40eb806603aa16bc09f05ad06be04e81ae836302740d842d5813e0b520f6c02303d903a601980e8842b00d410a4213806a084a21dc037087510fe01b843e887b00dc21e4415804a105228ac0a10a29011e00f8046808b007c02245178142145a024c01f0091348614b8d209acb029c6b24ce9815233a261dc82b18752f560168bd4985b1bbc6164bd3805a2f4a298c0a90a61117601f845c88ab00fc22a4459807e116222dc03f08b5115e01f8456884300b4210405180720142299c0a90a6514ae054852a8a5f02a4297452d815214b2068c02901a10bae05382ea85d3029c17442ef814e0bba0e1c0a50385071e05281c6809b00e4026404f8072013a59bc03f166d040601d8100820700ec081422d807a) (ReplayFast.packedGroup 6 0x2c0068fa518d225627dbc4f7012d08d6006800b00123e944ac89211f26041c1a88929062a009c015858b035a0c041e881fd0592096c48082351f6b032c08d4fb38bf6359a7d6c37b17c93e967c989290012002c00687d912a20dec490831517c933362c18ccc9f27003400580091f2625347d28f909ca721247294b3f819607a459f4f9584521ad27c9cf9312423ccc4aa800d001600247ca8fad1f631fcc4a84faf83ca2c127d6c00d001600244808f9906aa1fcc0f486d506360be417a8f5102c20f1c489801d05260e0c461887909861a1a7d5c0db06053ea620784bd08cd3e9e1a38ef49f2b3e547d2cf331f471fcc4aa4f9592423e4c006800b00123e547d1890688cb046c23285169f470d541e3831b01962f9417c828f1f43032c2c28913003a31a429f816509823e7e1c1886511813e763668f998fba24f27cac34712420c6c01480271f2a049c1f08f989f372c342a54f999242009c0158f97974e096a7caccc712413e4e7998f359e6a24927c8c7d912a13e262088f189e6b1fec4aa4ef58052009c77a4f339e663e241d283ad075e025c0058f34892f0fd424b4f8f969610f27c4cf331f113e361ee86749f17039c2a54f89801600240068827074a20bc4928f878fee2542799c3af1e653e160a785c29f07012408b4f8186ce206279bc7f712493c060658f009e673cdc7994f7f86622f927bec5cb0a793dee4178bd69ef31d845c94f778ec23dd6309881e9ee715ac29e4f7187a205741e54f6f905a209a7b6c2cb1a6e1eb27b5c4bb097a14ea7b4cf67079a057c0ad853c9ecf05940b0853c9ecb165c2ae4f6383fa01b4013802b0556081410882ed123a2504378825e9ec30b2c69b87a69daf070433a86770b3a3b5a7afc5fb18e13d763c6809690ff07ac43f4f5b84f61c5a088c1a101aa00a40138565022204a448c4f5983d23d5e29c82f89eab0be434085409ea714a42484f518daa31827a7c62b163d3d3679f89669e9703547a4c1a1024d3d1e0d083cc9e8b01b4013802b04c2099415b82ec9e870b4c11e4f418eb61e9a79fc029004e397279ec56d18813cee39a87149e73159c5f44f378f12251279acd9712893cce04b878712893cc6390801a9e5f386c0f581e31e5b0334795c4131e53102c57d4f278b863c960cb83be9e47064c0e2472b8e560df44054f218e7e1cf403a4f1f886233f278ec6fd09213c6e21b843915c53c662b68c089e2f14a42474f1587f21172789c0df13f13c460f48a129e1f0b4c36d87ac9e1b064c0e14f0b90be1ff451b4f098fee3c1e42f8a369e0b26fc008800f12b53c0e2e185c902f2133403a4af983c62be2780c37505ed3bfe0ca81009dfb08841a182609df702fc17b4ef98df6012c2464ef78022004c01d4ef5838204c2779c32f18dd3bc63b786ac8b1b16342bb8a7c9ddf07a42088e6a9ddb028404d846f13613bae293867a9dd30b943e94ebf8c3a3afa773c6cd140d3b7e050809f1dbe3b863688ee09dcb032c08b4ee3818a2182770c7210f5d3b7e3ed89c08e5b21e43964edd8ad6151a76dc6db048537ae19e8dea9db30ca45f24ed789e214b2443c8870c2d3b561fe84f908a93b4e33a867b09ea14b2768c6290c4a382a767c0bd0a7d3b363cf823c9d9700c401a898103d20902764c0a1013e1eb2763c0a501521a9c33b4ec59c4a07a44e04ec38b963b0638f88189d7b3af405280a90cba19ea75fcbd90bce3ae42e181b902a602e45bf4ebd814a02a433c4ebb806e00cc2a64eb98bce187433a4eb78a2a3ad603188e096032c045fe4eb388261c8c7034eb1881a3abe2e8853a9d5b164c6f14eab865e0c9c52b4ea986d23752753c0cb18a53a962c78aec9d4723ec3b44ea1866606b41e84e9d8e4a1e9a739c2030d4107fe3fb87fb15921f640ff4e2b8e461c946f0c86d10e907fe3fd8ac9142627644cc8953153e38ac563832f0afa37d47398e9d1556367c0f48c6f13160be41ab8a5b0196031459e86850d0e210c261840b0a722b0c43a886510da21844508047039e09140ff87a31bc23a7e32981830cb53a763fd8e9b8fba2b2274cc1330b913a5e28884c30f493a560d581630ca93a4e21485469d2302b40754e8f9cf606c2746c32d17c936860508da08e5b23c43964e8b8e2a20442df4e8986d2372a743c4f9096539fe73f85be9d0b14443294db78caa194c0c081af0a2236da741c56f0a2631c40af86589d0307f45d84e7f8332171a73ec1af1cf721dc4504e798cb212f432a4e77844e1ad26e2c037006237144b843738dc62e1a063c373018d39d6434804508d939ce1978e0e9bc336846f04e7181aa1572737c4c90a5539b6206846e830b15c454040b1830a02c409f4e6b8d7e1a1a734c0111201399e008895897872f0c48f4287839a0a1c1354e65911203a2731c7210d093986056854a9cbf0b943eb41138042007c08981169cbb03dc0964e5b83b62bea72cc0b10a9538ae71583551b05395e2cc8de29cab07f46814e538dfa1fc2728c4ed0a8d390e43e8e4315c1393e2088e4d884e119a725c57d10fa2b846fb853d0a76104c2058bfd01862172724c41108d5391e3748b869c8b15f443e8ae11bee14f406480c11c872ff4203885c9c83112c2b14e3f88961ad2715ce2b1c7b1fec54f4e2b9c5638ee3fd8ac89c7337dc6f44e3790fa2b84440886117fa37dc2034e2f83aa)) (q (ReplayFast.packedGroup 6 0x248408f806b038a08d448c83150052009c2cc8c1a90df1bac35644698aae122211bcf931252047c11b8639012e01ac0e283b7124a0da445142379f6e3e4c08f806b038a3ef47e08f9312520de41bb82351232047c49c8921062a244c0148027003a1f842be846906060c0406a82370252049c2cb834f125a08c42b184270fba24f4208846708d6143c6f0804488d31f842a1811f127208d448c89211f2624a418a89130052009c00e857d06060c041e880d5034e04a40938597069e24b4118843f0002031470d853f05f2175c2088875114a07b221fc913121a0074075888b111e37dc582886f11a2143c6ec840d080e011442e8469041e13ac21f4fbd9f26047c03581c51147150c08f8939046a24847c98929062a244c00e830305ea0bdc1e683cb02220a2405681a71bee222c0754111823e24e47c9892912420c541e681a70796150c11a89190052009c06a81110252049c2cc8597069e24b41188e1b01d6222c17a830111460a240e58c3503d93ede7c9811f00d607142a18939046a24644908929062a244c006800b003a00244a8837b1f6e15942cb892d0bb2386c40582f51c1a0c0c1e68291034e14ec075840d160a222a7dbcf93125208d448c8921062a00a40138c1a9ebb0c541814b258f163d7208fcf9312520024005800d023e25441bd823512322c944b3859312420c540148027060603547de411f823e2554004800d00162c944b38fb70c3a1fe447e4fb79f2624a44908315192e3eda7e0c7d912993ede11a8919001200340058b2512ce164c2ae4faf84f61c7248ac2c70785047e11a8919001200340058b2512ce164c313882d104e0b1c7d78915023e03d47db8678922b164c48a8029004e04a42b081b7166d3ebe490823512320024006800b164a259c2c98f9312520c540148027192e04b2592c00d0016002411a8919164a167c7d78951046a24644908f9312520dec7dfc3150052009c7948fbd9e8e04a27d7c7d9164939ee10283009cdb0dec1e54e5b85020d92592c9210a86192411a89191f2624a418a800d001600244ac8b250b3a24b473d89551f5e38347dd8e5b1a560f440d8889d113e21b47364fbb862a3e6607383029cb73e4c4948921062a0034005800912b215ac2a1823512322c942ce8e7b12aa3ebc706892d122624347cc886b15c210b42a3854d09c60394233846d082210342018045127a396c17a837b1f731f744a84e5b9226243400e81e583ca396a7cccf931252248418a800d001600244ac856b0a8608d448c8b250b3a39ec4aa8faf1c1a24b4489890d003a39b4434886d10fa10b42a3854d09c60394233840d080621d442e837703be0bd2706c3791c1939b62b58913001a002c00e80091cda0dec1bb8951160a103429f82f30d0e3e627d7c92d001a1adc36386d9128225243bb86ab08aa18ac7b6c837104d39b62b582f705ea0314489890d003a3db442e81db03be01147364f6d9226007420184290a76119c23584bd1f5e011211bc2c903fa009c01586b7046e097c48e4e7b846a2464592859d125a0034005800912b215ac49086491f2624a418a8913121a0c0c7b480e71f4a3db41e683cb036234ac73d4f6d924215ac7c98929062a3e94004800b001a3da418180e70fe62544489890d003a0ddc7b68ae1160a103429f82f30fba24f47d4c6d316793e963098f9d885a151a7b6cf9312520ddc004800b001a248418a856b1ed20c0c07387f312a2039418082351226243400e8d2b1a6e082c1e8881f0362151444d889d0fba216c582893d080e1b4c7d44e6d960a3dac7364c07862a301a794c9211f2624a460bc315192d2c96006800b0012248411a89191f2624a418a8029004e2c9449e87dd12a20dec60b8c1b992e04a260bcf931252248418a8f46964b3e4c11a89190a863ca41a7800d001600244ac867d0fbe200460b89211f2624a418a8913121a007459282f505f2300c1bb8379018a1a1c209840b10f221d445a8861183610444964c1b92423e4c494831500da009c006800b001200ac7a9801b1836141c7b6826d039e07f410789410de21ab412f82bb05d9306e0168027001a002c00484890922109c3788905041e33b260bc00d001600247ce86d312923d4c4844b258ad6078c0f582310c9208d4489890d003a305c4a48f53125a10445928bf10a7e131406680c510ea21b4430804518353d4e01680270e023d4a60bc9211f2624a418a856b12262434006800b003a002460b8905169e3e94341840b19553e960f181eb1226243400e86810e4614ec29f80cd018a219443a88e510c2178c21b85af0a8d305e2b581e303d608c411a8913121a0034005801d0012305c3408723121614ec29f80cd018a219443a88e510da21842f180450ff216bc60d89550a8e24243c0842717fd305e7c9892912420c542b58913121a00b4013800d001600740048bf10d063d84484840b0de212442468507084e1e942a6854709de039460b4f298052009c004812d0262063c082423592423e4c4948315001a002c00482351f5a254211ac7dd127a24840658f9312520c54006800b00123e944ac823512723ee417c81e9123a078c2c28be506f20ddc083835112262434013801d00560c0c18080d501be035c0fe896704c2096c35b82c907a2043c7dd88fd0ba23ca429f4fbb8c3a2dfc2b1858f084e39244964fb98012) (ReplayFast.packedGroup 6 0x6c169802d004e3f54246858f0b2e24e475089069fab111c73d402b9252003400580091e6e2564434809700363d14480802b005a009c24585071e1e1d643ad86ab128100ae006800b0012025c00d8f4b127a109c65e894108923d2401549258a0e122a04bc09700572494494800b001200341b488691e6e25647a5893d1a42009c0158ef3123a09947e3c2c9079539ee73d806a812f21a40168027001a002c004809712ce1acc4848f490a3e111c2454f4980d60ecc7e346b390d2003400580091e6e25644948f4b127a009c01586d308223f1448e826104ca0b2459e853f01960bcc7a48918812f002c004800d005621a479b89591e9624f40358027012e24b43698fc5123a0984110890508622eba04bc00d0016002479b895910d201ac35984270a9a2ebc06a89410622089c22483b3012d1ace2a1806b005a00a4013848b091a14a428f85a70d66049c0798fc78762025a5d7cf4b127a01ac2a68ced01aa2eba7d1c60f0a9525260d681149007200c29d48699a42003400580090d6e3d2c49e8929121a00747d189491f8e247438086eb125a24142088683167a0a440f1853f018a032c0668fd5097e1314203846f10b621a40224fd59226243400e8b0517fa21ac42d8045085611aa7e3c6b71e9624f4006800b001207a47e289090dd2241473584131c6b102c7a5893d03d2244c486801d05f230040658e349f8b3d2c5fc893c9f473484006800b00123cdc35b8f4b127a24a4035879b1f46240438381e905a6262c11e890b11fe07f41d983b1012e1e0c7e34fa38f36348479b8f4b1f461c14006800900161e6c7d189051e9624f4494806b00da00a4013802b1f4e096c0fe830f1a0625541da892506d22f941e689190342347a7d1c06b00da009c0158fc49e6f003400580091f223e8c79b8fd3876a01aa7e6c5d919dd3f0e2fd854a907f00340058009107e20d47d189509dfb01ac2cc8f3e9a43002c004800d1f8625340358fcd12aa34841d589629a43002c004800d06263d2c49e83270652247448c8efd1a421fc469287d90b3e24b44a889391fa310447e7c5d90a753f367e1894d0016002400687d91f613f2e25687730e2934864188d209dfb3d2c49e800d0012002c77e89050dfe1c0c00d892d199e3e4277ec06b004e00ac3778efc9f873cd47e14fc981ee164c2af4f4980d600a4013830f1e920f3a7e3c06b06221ad406a842708a615344984fc584423e9c12d4fc3865624a27e0c5bf1f7f140c38a4fbd88a618e435a830f0ac53e9e15c82ec9f270ed447f4f3580d60eac1cf8f349ec703dc2c98b7e9e970024005800d0fba254403587f70fe623fc794c3b512a939ee1dd83bd012d08ae161822a9a4320d47a24cf58aca00340058009126234842bc8fa712312fee0e582f492430abc1e547a3835a312c32d84e30a2d08de3d183d2846b06845fd411f8ba614f2088c315174d01ae7c9892912420c545d3806b032208d448c80270052066c0948565024e02447c98929023e04444988921046e255449c8605062a01b467a82e904b2207c18085470eb21a7421386af128133d60358191046a24640138029033604a467a812680d73e4c08f8111046e08d448c806b0052009c00481c5020a0f0c094812705720b0c67accf50fda044408f85a299eb15940888931023e24e411b89550c0a3e4c4948921046a246418a8027001a002c004802b0b420d3c12f86f1120a207c180869d0a8d228e28987ac846f3e4c08f82370d6608d448c8029004e3ca409487ed024d1ace03588a2846f08dc490811f046a24647c98929062a01ac0148027060603544518128846f24840888931023e24e4006800b001225647c98929062a08d448c823704620d3c3598e7b1f2624a44908315022224c408f8939180238347dd8913121a007470e8b2584020c02359c5710052009c3018cf51e96310a11bc111023e168c490893112720034005800912b215c47c98929062a08dc47f891d164a34ac18083cb03fa08447b1837b1282254435985f9173d2c9648e8f931252248418a81111262047c49c800d001600244ac85711c1a168c7dd823711fe01b4013802b06060c0407281fd1f6e3ef40e5820f05ea25041bd86f112a2097c35985f9173e0edc17646b38de2151c21386b307722c927dec5711226243400e8e1d0c06151c78d8c158866305410a4fb786ee0bd47c3c28907953c8e10f86b291a3031405948a38322071221fc37903560f3211bc2371f2624a41b48921046a3efc48c4237801a002c00482370fb23e1a11bcf931252248418a836905ea04444988301039607f47dd8e0d023e24e42b38913121a009c006800b003a002401589590b460f2c16482891a5608cc70e891d0c06097c2a386f108722412088cf9312522484088892506d2301c0d088a2822308dc0cb8f931252248418a82351232047c11b80f5001a002c00488d10b32159449c8e0d0b2e24b40be85430052009c0cf83b903220c0c1808955024e0d3c3fc823111fa170c2e58e1b02220ddc21f48d19f2608d448c811f046e03d40358029004e04a4791855c846f3e4c4948921046e255408f893900d607142a1823512320c540148027001a002c00488d112b215f470683030602035409481270b2e0d3c49682310fe625443ee893d08221b4c59e853f05e607ac06283cd034e10fa468cf931252)))) (q (q (ReplayFast.packedGroup 6 0xe4c77bc2f507aa0eac0ec81e9134e3bd67cb89a298b30d7c1ae85c3104a1c5a618c82d18612f9e62c8be69da30b44583438183d60e0272ec3f30a8d32462b283130462117c615899f0b2e0d044db8c91134d26ee33e80a7014626ec72e89c70d7633b40fe825f0d3e07644b987590d0a1c7c38b89ca9cbb0c4c4e587810d5a2e340fe8e4d8602269a4ddc4271376271c4e587810d5526ee05180a9084e122c20080a70d761a1c0ec825f03fa1a843ac89ba801300247814e0b80123b42700c0091ded36660048f209b1f0024705408d801202326c3c0091b0d35de0048d9881170024045403b801200ea047c009011d00f6004803c9a7f00246c7403f801200fa4cdc00913351d1e004874699f3002467c4ccd801234fa3aac0090ea92df60048b7c96bf00245af4b1180122c4203ac00900e92c4e0048b1295e700245794b1580122c52648c56512ae026448886b70de21c044e389cf169e32445a78fbb12ae0264488869f19da1d7c1078fb71c9526ee2b283130fba270c118845f12ae026448889bb105a20bc4df89af1856267c2cb8341136e269c5a78c91886e32aa615c09912222dbe06581ad1eda046c71c886b009126ee04380850112209c4dd89b70b1e18c42cb89bf1b8237b44cf49bb8aca0c4c3f08957013224442a18b4f005210dc2d383411956269a014cebd0ad6302c05480a50146021c04280890b3a267c0658be90a7e172c2008c310cee00a46e085f901b2151c6668c2a9193109c4dd8c31137e17644eb85db0ad6302c4ab80a9014602644888d210a7e26cc20083f30912122c35b8b6f0ad6302c4dd8c310a861f842d3853f137e17642eb85db103602640428065122202ac17c82f7051e0d9c43c80631192105462989a310f60d541b48153135e170c1a38c909a4314f429f85cb0822270c69089bb186226fc2ec8d0a986302a40528c309a43047c685c7dd13ad1976034806700ca35dc4aa8089010a021c6e0865d0bf215942a180a9014616a44cf80cb0a9603646668cf59c02122a666c0cb1816255c04c89110d6e31a42ea853f16df0bdc1b388190fba1c7c4e18af98cc61a124aac5f90aca313a4a6cf2f0a79251637886b0928305ac0a9493d8eb21ad249cc29704fd24a6004892892630c6c17a49298eb21d6c4cd8904923b185440f49198c0a194a41fc37b1015198e209840b15f108d6004803d007e1adc35d890503bb1dbc357406b969e10dc24d83f6805b1534275854a8057081c71186a08053152c11a8114804f079c0ee8afa803b0cc45f288070662032c006853f0816104c5f282f91ece07ac432887511ca21842f180d90b6602ca006c1e305f1002e37f87f0801300742b2800d001600240168313004e253401489190056255448489391dea24a4193891d1ea61c0c7a24029805215b44984029804e25341898565001a002c0048efd120e00ac4aa832d0652242449c891d1a16258a013c3130aca01ac0148027001a002c004832b065e0cc44b1891d1232397467a402d803a1594035802d0052009c006800b001220fc4ac85810b0a15f42b58909123224e44b380f7025224f44a0844b0ac2198c244493d9e9624f4006800b001220fc4ac801d0b0a246403585650ad6259c79f8341120207a472685371cd520fe00e856500d60034005800912aa24e44a2891d068600ac4848f530e063d1441f87f092ab01ac006800b001215fc2b3891912ce0d1477e49459e9624f4006800b00121f644a887f312aa264c7e988fe80571594035800d001600242c185691e9a246200ec94516de2554004800d00163d2c49e806b0056007448c8341120207a419e8929068a256460188ff199a25041848f490f061ad4356844909f234843864e358f0a3d6a690c7150e6a3ec25b7c009001a002c7a5893d00d600ac00e8919068224040f4833d12520d144ac8c031f250e061c082f492271bac5c6401d9e9624f40158d2100d600340058009019600744b1833b18a6240200ec0cb1e9624f46908f6d01963d2c49e8d2118a60072486c75916dd007666689411a4224740658f4b127a244c0168027001a002c00e800905f238340f1853f082610442058b051212243443586f112ce0124225811b091a06b42c78938999b0024006800b00d600ac71a8ccd12520d044838f4b127a348411880cb1eda2f941b488ff1c1a3eb429e853f00d63d2c49e8913003a104c2088b0510ca21ac4728049023606b42f187f91e512436489890d003a2ff4582885b10d603647c14f6d86ee07ac17e4f3788ae158a69dcd3b09113cd606e86110a953cce3108f6c9cf70b340f3823c9c6b01ac006800b001224040158d211c6a25341a28e7a9c6b3d2c49e800d0016002448081e90d7e33344948d211ea239ac7e284c31c6939ee48380cb1c9b3d2c629893c999b33347998954999b3d2c49e800d00160024015806b067e25641e3833d120e0cec48081e91ea234843f987fb05ea0a4c7d04baf82a6170a496ce4d0ab121a60658ccc8d671044604402b9e6a00aa04bc5d30a7501b628382c90fa100ae01586b3125900ae494800d0016002479b895910d2025c7a28901005625547ea893100da109c5d78941089239ea036c00d0016002400d82d31e9624f4366802d004e122c28387af1e1e1c7c3ac890b1cf601ac036800b012a13c438c83b504fd3f56006800b0012) (q (ReplayFast.packedGroup 6 0x2a408785f90ce619744db8593133e19f44068b0106ce3dfa32ec01d014a17d4054883d13a620b4420810f0bf219cc2b289db0fba273c3098615108a26bc324865d16020d9c1958afb020e403257dc01d107a274c41687dd0cba2c041b390068cbb203400e4029895e16fa00ec7d913a600a438f8ebd0cba270c00e89b70b1e2fc44d94ad58092046a00ec7d913a600a438f8ebd0aca19244ab809912221f744e589c30e6a273c3668bf10d061a144d9894d0b3a00744cf49558dca2b5232eccad0053312457d87e1015202942fa86770bf23af42b280a3186234cc3ee89cb187600a432e89551366152c5f78d2101aa271c05e8781201e049a57dc7dd13b617d440c83670152029433b85f9014e402430e89b715f631ec3e94afb9d7a02a405285f50cee17e44e18afb082226cc2ce900695f7273c2b289c3188603544ab80a501460264488853b0a7e3dfc0b180bd018a267c093859d062626cc74982f517e207ac0f1872315f5403e35a86ab049e1c32804cebd0bea20641b380a9014a19dc04280890c8e164c803cf7f133d2c062fa89c3010e02140448b011b82401c2fc88191082043a803c5f513b602a405286730cee1594420810f0c1e40244db4b018bea276c4e189570132021c04289110112401c40c865f108221144e589cf135e170c2df86cd095e0cac3fd89ab02a223dc0e4827d0e2e1e5c1e1822503ae07647db8e0d0d0a1a1c17c872308162c02806c95701320f2c1e68f6905963a3a087c9db021e329a803c0a9014a401c33945f58bce17d2805cb8d1345401e30e810b136d043e42289af139e1b3480385650cbe043c4d383210482207c3b0830306020354805899f01be26dc2c789b30ac610445f884270f3a119a805c56512ae026448885930b3a26dc4d980e701ca3a4c7d48ae103962172087c9cf0d9a401c33e8845135e402c4db85650fc2273c40f87590eb6151c2a589c7084e1aac35a81fd0442268c386833505a616741e88243021e267a805d0070aca40262c9858f133e1acc4d950078cfa043405480a5010e02140448673021626dc30e8ca98ff2370262dc32118b60cdc6544237846e1962802c2911bcd400e1088e44a0030a341e54fff83fa097a7fec15106c93fee39089ce9ff309b40e74ff78fee26aa7fac15b1fe73ad428b4feb91be145a7f4c087010a02242ec85d3137e18846e04fe78aea2fba7f1c5f90bf63f8a763c1510b8d323e05480a7191d35362c88ebc9a6726dc3138ec6968b0e941cd44298fc2150c17f8fdd08520f1c1a7467f8ae2150c05280a3010e021404485d90a7a02f409480d5020a152c7e180b90bf23f9a214c54305fe3f74189810b13b60d1c4d7867f06f6275c21489bf105a3af2214c10b13b6150c17f8fdd068e26bc18984290cfe0dec4eb8b45139e0de41bb8fbb0fba353438f8d329a9b02a4051808913961e043558715072e0ff424884549a67255c4888f611b421e943ac8d4c8cff029c05280a312620bdc0ec80bd04be34cc09444298a860bfc7ee8347135e0c4c05280a30852035409480bd0cfd317e1bd82f68cff15ac62f82f705f219fc1bd8d0b13853f7605280a3010a3fba214c10b13b602a40518429139e1b644d9848f084e337e2b5854c885302a405387770faa20dc4df85710a9a272c134c4271c05042e2b58ff1021509063b1881e8217337c7f489b3138603542088c5e804f3fa44d98269138e337c06a8fdd1fe2270c43886d31fd603544ab80a50146026448884110a8e14ec29f8427085202f40b18e610252267c06f810b134e11bc25e86b103fa08844d1802704813fc63ee8c6c98bf02940518c5f0a7d3f7605280a31fb93fbe098812f016a041266fc087010a02242a58fa31a2e3fac6e08cdf137d3fb61978c529fd309a47f488711fd6152c1348fe91fda03544388feb015202940518fef133e04a47678401189e12227f7c9c70dd2273c37889a30d6e21c47f589c312ae02a40518099122201a406c8c4f09121004211853b0a7e0fc40b186830d0e1c8c0134fed9fd202a40518069091e12441fc84229fd702a405285f90c0a19cc4df4fe984d2271c05480a30dc6123c2488427080202a405285470bf218144df86731fcb172c29d4fdd862604bc5f9899e84d302a40518fe50ad609a45f789b30a8e109c24786f51fb6273a134c2691fb93f9630289bf010a021c044860f1b8202942fc80a919be19ca7eec9c31fba26fc30289c31fba26fc2b88543103602240428fe49fbb3f7475e4fe58c8a3f927f3c5c31b813f9604380850112151c61f8401072e14ec2e68fe38b7e37027f0c48f1e2a12427efc45d07fa1c527eec67d015202943f989d7021a210433989cf0bf23f6e3ad881e88371cf420d87150a020ffa7ecc2e70f9d3f5e1c88af29fab160461a472d8bb214ec70d80cd0e5a202a115c22b06213f4e13e871a91f7219c47d4fc584f60b1c38b4fb1870e05240bd4fa18c6605342e14f9789b605e403a4f938dd63e0e10f86ac9ea7269c008800f0026257a7a6c84305ce1f5a7a5c30114553d2601280230d113d16195837b107e386c17a88031c1a1cb6148866309861cb279fc5671e053cbe4cf80110026003c4834f29862a0c02790c5110bae2462781c1ab0bb6195277ecb2314ed3bde1b380a701463bda62cc0a70146019c032871f1032272c1b38c0b18b2) (ReplayFast.packedGroup 6 0x206c2af842719da07f4651873518d9328e66180890e2a348438083530621316e6098c5d138e1d6c4e98b0301ee3a8462d8ca29d432c0c07b89d318ba271c35d8597202226ca651c0a5014602644888129025e02f41a08f6d134607a47a88e6b05fa130c1bc837b1bcd31764e98c5d003a15f44df4c5da01626dc4e98ea11606304c3ac900918b6328c2af844b1366389c8088c5ca01b0a2c16b4ea1a01626dc4e98b0318261d6480485651d4226cc806899f01ee4046208853f08222c0c05280a3017a049c1a08c7f1345388e0f48e22a01b402c4db8ea1003a041c2d54ea1803a26fc6098759170e391c2cb86f1139e267c4d182d31d41402e00e89bf13a62c0c60987590cfa150c302810b2016273c8069011020e169a808c9b3003a26fc2b886051606304c3ac9009013224447818f210a8e109c35586b50de207f44d1833505a639ec1218b0510d6011a806c01d137e274c2b8845f0a8e109c35586b504421c32805c9d3021600742a18c130eb20f1c40d900b0dd2168a805ccc31395402635b86d52015304e5818c13200f1adc35289d30daa1aec36689a3138e273c6508b8c9fd339d40fc4ca3803a26fc06a80f71946267a7d6c4af1bbd32ce1948fac9827304c35289d2983b173432a4c139826271c581801d137e1a7c40f84270bf218144db85630ab2035407b85651966267a609cb03003a26fc33e8087010a022434d8871183a268c616822113a6207c3fd89cb0ff217e430289ab1b8226dc2e185bf02a212bc1cb8ddf11ee304c0eb89b303b23ea260ecb030cfa08c460e4fdd8ace345a60ec69b10e2021c04280670112207c3fd89cb0ff217e44d58dc10b8616fc0a884af03f623dc6ef8c1c9da31c945fe4ebd8d7e2caa73ac0a7014609940e882629ca3099413181d103f1377e04280651bbe005413e81529bbf021c03388f702a209fa690c3fd08ad330e00e80a9014e1f543e8873510a1319660281d6987f072c3424b03810e206c04283c7078520f605c85c28d4b1fcc30cc7d913ad057e0af83cc8beb2c0c16b43cf8c1e2fba088c0431899007600e89d7022233221b7c5df081a14ea186c0a501460194098812f016a0342088c5f5020e00744eb86a5106e20ec41989cf135e274c6328c3f022217842e985df061a271c1e78c430a9a00b4213861903060dbc16989a3191a07f411089a710130c84183461990361924656861911d2330a1e7c30d138e1a94632801d13ae17d461f883313a620dc4e780a50222172c0548fe90ce616744d985d30bbe178441d89af1036041c3248099122220243ac8c31107a32b466188e90c32151c21386ab1a42219445081b106df0f3c1e8836f064235364d58d33876a269a690c37d0e522fc41e589c3066a1b944d14cc3803a275c32480991222226c5fe81b106fa0f3a656c95701322444633c2cb1da120f60738cad134d202618689c70d4a319400e89d70bea30fc41989d3106e273c05281110b9602a47f486730b3a26cc36c85d30bbe178441d89af1036041c3248099122210a45fe887510ca23a443688a1107a151c213842d18ce039c0c089a710120b4c4d18221191b327435a4c67803a275c3248957013206c443e82cb10131e9c40483ce907b1b640c485450c32142c2368f0f008910a639482d10f4d0c363528c65003a275c2fa8c3f1066274c41b89cf014a04442e580a91fd219cc2ce89b30db2174c40d864908622fbc2a681890d3e255c04c8c310ebe30ea088c6a50bea30fc632883313a620ec4d78c67080204441278bcf138d093e12789a7014a028c29e80bd025204c464e80d5061a2ec42a6424f8a8602940518087010a0bfc2148fdd0a7a02f409489cb01aa04143c0854d002a109c35a824f045104462fa8c670d4a20cc4e9883b135e20dc4e7801d13ae16744d984111396270c3fb883d1356271c3c083b5134e0c8408889a305a639b2088c6e502221ab261fc9b70b2630fa633c53b18cb1a9441989d30aca15ac61f483d8d4a20cc4e985f5080220f45e78c3f815202944db86a70c4e19ca5e7c0a5014615ac61f853d0a9a02f406a8128907b1a9441989d3106e273c36085f512ae02940518099122215942c9859d136e26cc21884030a8e153429e80d5031202b405e8127169e1a8c6ef8ae513460d044d346a58bea041c00e89d712ae02644888ebd1a6615942cf859d13a626cc5e7883d139e1b6465a89cb080614f463289c708622fbc2a68189015a32b44d38c670eb21a9468a820915ca216c2858e7498cf17e44134c65803a275c043808501121e04413862118ab1fd46e0483d979e17d475e859d13661594646883d18ca271a41ec5f51d7a16744d98c8b10792f3e00e89d7015202942e58fe90ced20f605380a90fa61c7c6b68bcf1385197605480a70eee319a2fac83d0bea267c2b680a9014a197462a8676995b0ed47fb465d8cba276c4cf85f50ada00744eb8fe917d10c7e18f8b269877219c476861881bb037430a854a986313bc728483d803a275c2fa899f0fe61fdc4ed89ab107620cc4d789d3066e20f2580c3371f5920f61da8b27134d17d64db85f5107a274a57dc71f0e2920f600e89d71986353232ec01d18d917d64cf801d13ae17d432e87f313b620ec7d689ae8cbb00744eb8d33199117d6198899e821f138c27787a4803b329c00e8841107a274c41680a50bea))) (q (q (ReplayFast.packedGroup 6 0x276c64080c88cbb08e464089da819303244eb41118472276c33e80a9014e1f543b88bcc819300744df85d91bd1030632e89d70222271c35c8e6303b21c8405380a31ada26cc06080c90fda2cbc1328d6b1345032632e89d70222271c3908d6d10e2274a060c01d137e19744eb8111138e1ae43908d6d13661764341840b082615fc2008e6312ae02a4051809912221224213853d10161a8c06080c9187e2fb2597c703192521c632e89d706621c84597865d13ae1c8408889c70d720cc43af875d10e12bee10986a28cbb312411c89db181619743ac8b2f0e3e2bea597c111138e1ae400e89bf0d422fc43d287a70a1a0abc4384afb8472276c33e810d1efe0d9c56ac8211031197600e89bf0b16032c32e8e271365197600e89bf0222271c2c580cb0cba1f8411c89db0d72041c05480a3010e0214044845f15aa35ac3418c2b080226bc244882f0b4e209c3188dc10b9a14f256ac45f003a26fc088858b0fc208e44ed867d021a1e6c05480a30e3e272c38a839709161c1c1188c2b135e20bc597465d803a26fc08889c70b1608e44ed867d021a1ae40448069084e1a8c34f82b30eba272c08c865d08be110c438871f0e2e308c38a48718222271c00e89bf0b16032c0068957013224446b5868503d638e4722886b034a2b5232ec0891366348457d8bf08233109c00e89bf010e021404489b708ba151c1fe8fe2822304444d981190cba274c63b89b717c2268c6168d1d134d142606f8304880b20bc1df4111823219f434d88710472276c033806908be142420289cf0cba274c5fa89af0222268c3778b690eae272c199c08700ce022403487810e2e1c5435686ab07fa086c717845511ee12c40a88b7282230ccc0884bf58cba274c5fa89a30472276c1d58b3f134d2fd633e80a70146019c37783491cea07e41324bf39c5e1c5a5b4cc490cbb046411c89db0cba26bc60583ab1c992cbe77b88188cbb04645fa8f29134d101632e823913b610144e9882b13ae00744df8ae38bb23f5232ec23913b610144e987770152029c3e9871f17e1142611c89db0da61b3c4e989cf080b20c432e41198472276c0fe8b691366046435b86cf165e1ab208cc23913b62fcc4d38319003a26fc5b489b30b1207f405480a717ee1ad4356842718321bac4d18201040a010c236846b0a12143c2028ae3023206b462e89af0e3e20e43e94ae392ae026448880db01ae2b8a62ec01d137e255c04c8911034a06a457089771609308e25886311bbe170a60ccb69136600744df8589139e144c0fe8bf71c9e1ad2609c8fb0ed92fde11c8c9d13b52fd611c89db003a26fc1da8e2d13552da65b489a717e700744df823913b60ed41d589ab1c5a26ba5b4cbf30472276c0fe80df16d12fce18c830296d326dc2258c8c8d4b1ddc5b442398d4a274c11c86b70d76304c4e3899f17e631d411c8c13133e401c4d386a513a61b344e786d313661aec4e386d513461adc05380a303b2308c12f81fd1832037c4db8ca1170d08e635289d304722fdc4d142398ff626ac63686a513a62fd44cf8331047226bc1c4839f134e330c62e4dfd8a1a1d843d24cc38d4a274c1988fab0cfa043400e89bf047226bc4ab80a70146026448883df060220640fe871f18ea07640f581e317e2097c4d987010de2273c4e38f79200531761cf89a7014e028c18081fd04b6076463a4bf5847226bc3fd89ab1986268c1a38c5d17e9330e35289d317ef1fec4d58239135e1fcc5fb8099122207a47a882f519470be43438293019a130c7cf4c5d8d4a274c18d80a7014631740ec81e91de9317605280a318b70be405e8c97024d304e35289d3047226bc33e80670d6e1b544d183471fd2308a581c1d915eb1c7c34247a3835a2e62081c103045508e663687d90471119678e8f15091d08e600e89bf13a615f400e89bf047226dc30289d318ba271c35d8c130eca1d9c3ad89cf10360f1c3ac89cb1986119457a86590caa0264488854717de1a744d985170e02237c4d187a31bed2bd635d801d137e255c04c89110356069c43e8bfd0a8e1a7421889b30e02268c3d1c3351cf5119600e8db5137d08e600e89bf13a631744e386bb18b6267c0d68ca30d0608e42608dfc847300744df89d318ba271c35d8c5b133e0cdc0d68ca30d0a304460987670eca1d6c4ab809912221194305808310fa0f441e688bd17fa0b5c0b0823888cb00744df89d318ba271c35d8c5b133e0cdc0d68ca30d0a30443d18c130eca1d6c04c89110cb2119458288df0a2e117c2d5446598ba271c00e89bf13a61aec651868318b6267c19b8c130ece1d943ad895701322c0c57a84649d4300744df8087010a02242fc85ff1b823eb42e14465835a196474a84649607007458189be994700744df89d318ba271c62d899f035a0cdc609875b139e1d9c3b28759078e206c4ab80a9014e026438f8ea10fa6214440090090e5e328c477887d1607182c78147a3803a26fc4e98c5d138e316c4cf81ad066e304c3ad89cf0ece1d943ac83c7103602a40538b0301aa04543d1871f0fa621444008ea11d6a4026146829307a53ad600e89bf12ae02643978ca311de3a54305887c9d43131425f865a994702644888de68f470cdc00e89bf035a1aec04c89110d0a1a0c60884110a7203242098eb50f452c0e4e98c5d138e316c5818c1313961d6c4e78759078e) (ReplayFast.packedGroup 6 0x269a05fc37b010f0c5417a40278182270c3ed861913a6044400e89bf0b0e009c2008802810b02fc17c4027810a03044e187dd13ae044438f869903b21f6c4e980a9014e0ccc4d78027139e1f5c41c8cc8804f03044e187dd13ae1f6c4e9801d137e176404281110e3e1a640ec8333135e1fdc4d580270d4e1e6c64389cb049e0e94043433386560dec17a4087810e02244ed87970e2e3a8438a424f8182270c3ee89d70222272c38f80270d4e021422f824f06663322127c0c113861f744eb81111396021438f869913061c5c085c7811991009e00e89bf0ade150c042845f0182270c3ed89d30b46009c4ed80c113861f744eb801d137e17643ed89d300d201942fb8c69133e1fdc5b4867e810b03044e185cf010a03044e1865d0dbe273c00e89bf136e1f842b7845f0182270c3ee89d70b46176408589cb18e231a44ed87810bf2267c1278827061a0f7c4d7465d810a26dc00e89bf0ade117c4e387e1136e03044e1801d137e1f744eb85a30bb22fa45e7899e810b03044e18085139e1bcc37b89d313460cbc04289cf0182270c37989d3003a26fc2c389570132244432e89a70fba275c2ec87f71e8a26ac1cf89ae8cbb03044e189cf0dbe271c37b8b231345021606089c3010a173e3ed89d2810b03044e180851fe2276a042c0c113861f7400e89bf0a26161c32e8adf135e1f843cd845f13ae215c39389cb010a176464340858a861a9c35b80c11386021c04280890bf2209c6698759138e1eb42e78dc10b7e170c25787131a422d5405c869118ca23da2e7c01d137e173c2fe86010cb606ac6564adf8472275c3fb89ab074a3322464c01702a51976088861993ae08e60608ca6823b02a405185970921044600e89bf0bb21fcc4ed883f0fee26bc1d289aa821b032c18c82f68193119c3258bee818304444eb810d023a0324060899f003a26fc18685d9069620fc4d7411d821a03044cf801d137e15942d08fd1136504463ec810c8193043408880c90c310446086823913b620a44188ffb13ad043611c89db02221974060899f023a23244d3880d13962b7c07b810d136d2b7e0438067062220841da8bf2821b08e44ed865d13a603044cf801d137e15f446489a70cfa0434043808500ca022406a80ef1f86310c6e085f919ca170a4ddc5711f85232646489a30472276c088865d105e26bc4e98321023a03044cf80a5014607a462d48c98472276c088865d105e26bc56f81fd1376274c190811d100203044cf80a501460c1406a8127017a232256fc0a3014e047412d81d90472276c088865d105e26bc4e983210182267c0528c5a937708e44ed81110cba20bc4d789d30642047405380a3060207f412d81d91805047611c89db0222197441789af0182267c00e89bf014a028c1898adf13562be44d3830301aa2e0c4d18369180e0bdc0d580bd025226ec08e89b2970708c41a74af98182267c1a0898b13452b7e11c89db1a660d541898adf15f12d6e5c1848895f308e44ed81110cba20bc4d789d3100203044cf80a50146232405e8c1a886b10d434f411d93a600744df857d022208e44ed865d1056273c08e80c101322444208851308de2fc4715804495bf08e44ed81110cba20bc4d789d3023a0c4c706801d137e15f417f834f046220ac4e788010182026448888c915f21c8c3928b0510d601144dd8b5b136526ee11c89db0222197441789af13a600744df8c9113751976088801d0cba1e6c42b823913b60e947fb89d68cbb04444e789d70cba1ed411c89db13961ef438b8d85107226bc4e98087010a0224195837b0fea1fdc17b8dc1135612bc13e8ddf11ee0ed44d38adf06052f3613e87168cbb197411c89db0152029c38f8c8b0fa109a6134854c8cbb00744df865d10e31764405465d8472276c088883906f626ba08ec11113a608e44ed801d137e1adc35d86cd17ce271c4e789d7197620e4438411193a608e44ed811d0d6e1b345f38110823b047432e4b7384422d1607b83108cbb00744df89d701921974438c9af0bb220fa32ec23913b6275c060899f10e20d1c32e89a290e3029c052806700ca2d141f7465d8192318208ec9d30cfa043443889b3023a268c0f4865d16e6269c498836715ea20625b9c2390756276a32ec23913b626bc32e898b1a992da61da89aa823b03044cf811d068e0d044d3865d8472276c605801d137e19744e789af0cfa043440089570132019c03289110afa38345b4881906ce0e4c49882f706aa07ac0628af90cc61c8c5fe853b0b9a22125b4ce0d0e3e2be417b836911912be600e89bf0afa255c04c8911018a2da457c853a96d314e434148c99c1a00744df857d047202644888f6d0a7a175c2e6883d90f221ea08ec23913b6302c33e810d107a2da411c89db017a03044cf801d137e0c342be8597023a26dc188853d03fa08842e689c7119233b25b4c0bd010e029c051806505f20764132825b0de208bc597c01501a120f60448087010a00744df867d021a03044cf80a50146347c09880d50aca165c4db802d0a963f0c2fc86071b822cbc41e8104965f08e44ed8c0b003a26fc32e89cf0cfa04341d58827135e1d6462c8e090f4e10fc656487193a600744df85870cba273c28980c101322444208846f17e21c9459e81e9008a21ac6fb853a822304444e740c98472276c3908c8f139d030606089cf0472)) (q (ReplayFast.packedGroup 6 0x30b463687210fea2a12636c7f51515319636784110af632da62ec6bd0d7229a262dc0cb13c1316600e800f1c01312615f871c985b1fd4615c83f1495308e5288cb313dd2f9e2ec85d315052b7e4d58100939f03c40688130937f00742ae892d0fb61f642e485bf032a02e40b685cb0bee054c26d89bf139e111c1db8e00939f007441a892d0fb6273c55187151fa60edc28080131205273e4e78aaf1ada29a24dfc01d1af226fc7e983b70a02004c69f49cf8e42273c41f8a50939f1c84667883f148d24b63ed87d915522acc4e78a9d15be20c43f28ac10d72208c5f38a6d0af610442898c0b125a29fa5f3c7d9139e2b7c4188ab310462a743f187e5106a29645608be7151e306c3ed8bf51552121c2488c2309f20ff422e855d1892170c0ca80b9138e30b40388c2a985b06544e380b909661e2461683b70eae01bc0a94c498fca15743ec88310fb613342fb84b300de1d5c4108c2d8e2e066c15f89c69847296454e85c90b7e172c0b685f709b6308c28087151575308e611855d032a02e44e38c2b876e054a611cab314fe159c02086b913aa26546f4853d19de386c4fb80cd0cc6012c50882d3064e091260dcc190b9216fc0b684d30bed306627884c90a5d302e2b38c018d7210c42088cb697eb0e5c2e485bf02da135c2fb4be78fb217345f3855914fe17ec4b78a6d0ace33bc2008ddd090d2f9e2138bf514562f9c53f8567171d2f9e2e68de317cd2fd6213831517ea17ec6004bf5862a2fd4600cc7d14fd2fd62b3854697d703d42ae4be79bd227da4a4c0cb065225220e3c1c5038e05bc5c2c04b02592b7e3ec89cf15662b7c3ec87e117d602245c28bf717ea29641d283ad17cd2fd65fb83c706d2290c1db89c70efa209c2fc863909f629fc18f89f712de2aec536829b0dfa34941748d50970b1f6455d87e10fb61f645548beb01122eb43b8819f170a271c1db83ad17ea29625c2c5f90fb21f6c5548bf309f629fc38a871f12de2e125facbad033e1dc41e38315077e025415f87170e3e35ac50886ff19a233a46928be513ed2fae3ec83bd07760ed45f3c9c714861df44138635176f1ff45474adf8fb22acc4e78a9d15822edc5f38a2b17ea0eec3ec8beb14fe0ef41d583b5138e29645218787104e38b42fc89f7179e2b7a5fac7d91566273c54e8ac1176e2f9c51587db155228441d583b514b2262c5214beb97e626aa5f3c7db0fb22aa45f38a7f17ea2fac508831718dd2fd65f987d917ea271c5fbc3af077229641b48a4297eb0edc52183ad06d229625f5c7d90fb62aa45f38a7f17e62fd41db8a43075a2fac52c4bf58fb21f6c55489c7075e0ee452c8beb14852fce31c8bed8f0e209a5f5ce2d13ee16646928a6d0af610442898beb084e305c2af4beb8d72119a5f3c6b917ce209c3ac82c70f0e271c1d78a59063e27dc4bf8a111a4a2e8c5364be78ace17e42a38439086e17e45e78a6d0ace1ae44ea894f1882152c4fb8b0d1a4a1a84508831703d23b346b54bcf8ace2fba5dbc7d915752e165368f3d13ee34945c1cd6b14212da6163879295ff18e44ebc4470ab1273e3ec8ab31066273c41382c713ae271c57cc78715752b7e6928a6c93af20cc4e788270eb21f644db8a7f0fb62aa43f083af077a066c0c883b914b20224521831513ae2c9c4fb49d793ae29b44edc4310d7a1a7a4ebcd1b13a7262c50849cf8fb218ac0cf8621138e2a3c1db89cb8ffa290a4e3c01d0022004c00789509387123424784d1084526de41989b6937f1c7c38a8d78936f00742c886270aba209c2ac89b383362cda4d7c833104d26ae00e83bd077601a40088013001e34fc70087ed0621269e025826493471764390883e933f012c1314993858a019a4bbc0ff0ab9019e00e80668e5b0bcc39649578e4235aa3c8c319164d1e3e3c780950f211cb6010872c9273370c6db49118d9e303a331c0230cc523de3648b2a893b00dc78d441b893a106a401c09d1cf91a9e49f8de48cff15b479a465d864e30022e7c6d11d650c362bd8dd8849f1afc4bb42398a06365a0fac77b1f25074e3c086b4823b0af4717411989f23482088c1d31271042e05c8efe81831234279849081530074008800f00262412053c3271325029600e8011001e004c4b140a3976e026600e800f002600444cd408994561f645144069803a2e12033c0111b1d01960238244804f15f47e7401d922202644ab801d137e03044e18027136601943ee87db13ae274c088837b0bb20cac2be871f0666076429e872d0a76100434c86fb1baa268a032c0c11386173c4d780c11386019c4d18d0b003a26fc2be80c11386009c4d986fb014e029405181110bb21c7c0328069134e02244cf834704ca098c0ec81fd05f202f46988d1e811303044e180cb18ea15040ec84010d3101a63fb839f1355019600e89bf0bb201a403288010bee15f406089c3004e26cc37d80a9014e028c189831b0662098c4d3899f04420c342cb811915fd019e00e89bf065e093c11c89d70afa00744df81110e3e176411880c11386019c657869880cf044438f8027136603044e180a90146019c04481d90d2e07d44c1848b0032272c38b8c75133e0474085845c8c33180c2a3424f935e093c5f580c11386009c4d9832f0dc62c8c4e3424f8182270c01389b30dea273c37189c7003a1adc11889db03fe1d6c4d5839f1656) (ReplayFast.packedGroup 6 0x187c1af8acb1f9e2064068885507ca0f7c09890ce9f9f2aec5658fcf152d433e60489f0a19b43342b3856d13d54336539857f13cd431e34790c6a1970cac59150c99af21a0c55150c78c6a0e5c2df50c589a2107a861c31306360c447a950c1829205d41b250bf95ca0c0285ec0752177129c6bb50b985860f0a85bc1950172041285ac6bb0d4142ce2be856b153e187454050b18c521894839c01120e53bae4268eeaa15f134426b867aa15b0b9c3758262977714a45dd50ab8bf615c42a350a9843641fa853c6ab0d6a1b9411450a58f022e1a851c5590aba114c07a8c58a14321ac022509f901a1c5a84ec7dd1455426e37286aca0df0cd46ea50578896415a82fc39709153aa631d863900cd1cc603188f30e61369e3ee8a749043208431c863b1b4e0eec0074da7904218e431d8da7077602626d3c8210c761e343c08da720be242a410d06f1042209c3bb8ea8a0df005483783bb077a418a410c3bb077a208482f90630132023c8269099861e1ad2754cb8b075642546d883b507760ef479a905f001e02944808ea90035425e0a780a8a12b0eec1de8012a12718ac7b7504d8026113482650919c5a27ba847c6f10d5942361108b4c90df1ddc437508b88a200fa844c0131215421e2c2858113c942161a080510251420e2298cfb07620ecc04c508193261ac283fc6e50d6141f622886b4a0f70cec5b3507984420cec37589b2a0ef2d7c40c507585721f4a839c00f002624d2838c503033e0b1c00842cd9f0e0b34122506f81fa158a836cc59062141ae3c2878318b141a63bc877b18b1419e2578f92a0cb1e04485506388a2114c830c00f007d417e11280110f16356282ec1710385416e009800f0022259a82cc26304c20a7417640438086045a175c29d05d5415e37886aea0ab13cc22a50538a7610046c8505190ae209a827c0510b4604b2826cda70ac53bd63118ef4a0971dd416e87d0a0930d1c0e0812aa08f1f1c3de82a8a08b170c2df81492087129c03a5041868a0d0c026503f93e20cdc5294f0d8cf63c343384c8d8b9a323281ec279002120961ec88250ced40ee35a86ad0dc611523e2c7c50ce940e61c3838500e940de1c6838b00e9400614990009f0f0a3c7c34b25863a2c9281ac3631e3540ce3b98775001d40c638a871b05821dcc734502f8b5a35ca816d02d140e1b24550502d8d761b545044fd795361734546401d803a3f5a7cbc01d1f2d3dee00e8f7a801300740044e0b803a382a6ccc01d1b3135de00e8d7680230074008400f803a003a009c01d0025369e00e8da68e8f00743a34cfb803a33ea67cc01d19f1333600e8ccc8eab00743aa4b7d803a2df25ebc01d17ad2d7e00e8b5e96230074588404d803a0132027c01d009d2cde00e8b3680eb007403a4b13803a2c4a579c01d15e52c5600e8b14a05740a455487d9154d40a63ee87db1589409e17a82f90d0e05842618874a04b1aec0f5868520470a4c17a50218dd21de422486aea03f2a3c80ec7f91591406e00e8067001e004c008803f0d5d406635d868298c70d0463150178bf62fba652c5751949405615181f89df70ca477d4e67803a004c7334c45803a18d431b8c44a027197458250118cea19e4269852c9fe7189c41382c7077e2b7c0c8856108ee19e274ac6531d2a3fca805c01d15e61c5a804c5590ac6165c08044a3803a01d458884a30b7d171600e838d07160d7c03a8b11094e1712734c01d002639a24d9c01d06221ac44d986aca00f13f4801c5c916aa16fc7fdc16d18ed3fde16282289fe3005c00a842300e607e27f4cfe315921fd45484fe38fe61fe45474fd195821fcc5614fad951a1fe45634f938e361c54160827e9d3b0b4474e4f35803a0044007801311fd3c761908caa9e370afc13f46cb84121b2c351400b869221240054f1589f20ff42584eff8bd2170a77bc01909560a0277ac01d094e01d42f481430b8504d6582885d018604d40594b4d8de22d32766c6750cee163c2964c77832a31da75ac6df0d59336e2c086d319b53ace37186ac9d4305241b24e7d803a204c5888e7584ea1c5a737c62513ad393e380899e9c9b067c722c1970b8538be5a78caa9c5714343d24e0186fa0b441e5415f86fe057c4054de597fa3d8443e4ddf838219e22d3c04b0b4d37663be88269b6f1c043eb4d9785ca0fba6c7c19f0ced353600e88131dd233e2699c01d0f9e1f34172852719f22d7c40c4465833602ea12bc465003a095c0264d31869a3512690c4f11cdd3476076808a9a170a541744ce58dce32ea664c5950231330e11386ac9977067c35686ab196f13fc0344cad803a12bc253814902a201d458d808c994f12bc22a4ca1803a1bf4294859b1ca619c41a58349009a327678e848f07f22f4a649c6fd0b36121a648c4cd096532362b385fb0ca531b651f8a3913fa255c51d4c2d947207a44fe4adf83360efa4dfc5c90b7e05b40a949ab8fb61f642ac855d18e21f8c6168bf5183626fc27c811907fa1244646819b00d226ac62c82bf05722b7c078804b1a7e075c0fd8073054a31b42594adf803a156427c855d18e21f9c3f187db0fb22b7c026810b002a09742e181f9099a323e03785f6991b15642ae882118e1322e3fb8c81947e1c8451c4c7d907e28ba63bc0b902a531c600e89b3104d30b64968be70fb620d46164c6d8e2e066c15f8c58985b))))) (q (q (q (ReplayFast.packedGroup 6 0xec48c29152a2cf45f48a950e9a1d2454e53c90db157143a68b38558a1cf45ec1ea84d7084a120408183f90b96100486986b722fa44543418a7521b62a9a3dcc3b70c6a004a241c31b1441040e8bd83fb1a960f548738b1102060c2e13a871a8207439c6a583d516220e2c2f685e709ae109438086e90906120423f917b07f20fec00c8401185e040c1d091530026140c0fb85c906c61ee2081c38b231a1adc87491870786006400b83b3038a03441858353020543a615f82b921d1439e1ea84d71a9645ec1fd83f908fe100435b918f17ea17242f4814f06c60d7c03a8afd21ce1ee682382a920ea1ee42828012a31f352c8bd83fb07f211fc8c6819f21a6442456d8773002546361db83b9002618d43be8504985f067c617518b955a282c5918a24a313042c2b05187a30a0f0c0cd819f0ac146161d985590c5e460e00888c8a30318c48be8b37104d45fe53f8a2b0f2227da8bec6310ab145ee1ea868f17a545e688482750e2e1c6c2568796a2ef0d8c2e45175833631628b9c2750551352e3478d4aa2e316dc38a85030f2d45be3fb8a40a2db0c8c591514d802e12bc8a6516b953e37a44fc51698bd201d28b3c19f0c5e01a400982c70d6945660499158a2cb0b1c41343dd87ba0f7c33c516383ae02328b0c5850ad6279a6efc83b1bbd453e28180129a97352c1ea914f0b6e451c0cf8bd3003208e40094d5b84e6356c008515f94562acc5918a10a2bb1fdc51c5075858e41d28adc60514f1456604a83c4a2af28ac52c8ab312fe28428aac0130022447a8a8ca9d0ae229fa617c093032e30bc2e44d4b87aa10041cb8bd3002e352c58785c922a243f28a9c2e5223945462f385cb0c621f64565853aa29f0f545e98397002e45366a585c8a29729fc56290db8ad614ea6a5c16d032e054a1eac68f07a91a4e86d8ac287ab1a4c1ea83970e360d8c2e346938d1e1a4a5a0cd4b001d1a4e1ea86931681452656387f315892d061cb8e7f228e2d0411c85be96830e5c5a05147858e1c521eac68f07a9451600784fb1d8d450e556875b156d45062b185590b32042a89fc56b20b544f63ca80989f1b0f7c7c6513b948244e63fd8ac69dfb286c77e8a00a26f38ec52151358ff628ca48bca6f0ad22a02089c113122d0c2e094830b026144be0ff8a44a22702541df50e3863628b2867c31b1449232631787c78026003c69f4473889a00fa210c37b1b950f561cb88c9222644043f188c9072e444c2df91011046438c73f8693080211cc3e3839f07aa21141f285c702a2348c21080130c5e42dc56590cf025612042d144218842361c2408d3e8f8f16fc88088231cfe215430f912088e723241cb91130b7e440441185f921c639fc34988430f6a1f1c42083c3225e004c2e3862f06c60d7c0a48d23038a11cc20b8701226701d40fb82a888e711cc2d1913310be299c5568bcf14f144ce37586b500a20c3c0949133154e283c4fa8eab1d4d44ce6d8913194162a8c75389f0a25f0e5c21084810b8e0544896cd3f1b0d440688088189f2b1bbc7ca512b801e006a891c57b14e5444e34990e321a60e5c73f8aef2241438e46483971cfe11cc04a82c705860e841db83b10b8e16fc1af85f921a6206469187d90d6a449c871885522261c1432f8665216e120c0948a79144a3cf44f850e3900211cc20086b70f362104322912301aa24dc2af85650902109425a8eed21c62a8c529868303d644a67068de6a24f2b44514831514ad448e1818a249193232489190fc87ab0f7c1ea8818a24b210c88e83d71031448e1cb8e7f15de2d062e38013001e2d0421151218026447e007890aa23b210c3e948c9872e171c58785bf119243f288dc16b18ed43f655e90ef8ff628f2464c091075a208c40c8cf102d623242114fcf83b2096a05bc0b721f92c3e6c98aba93a7160453344d193a6296223fc47f09a21092239c47307f21082349cfcf003243bc5878693222e4464008814f033e170461784a704fa107c38b86e30dea1e5a88cc2c304ef09dc0eb5117876e0ee40084b0fa1de3f3c2008397161e16fa88acd7915752c3e0cf801104ee01a458751138c3a171c42a911186be2062880c35f0b8d2c3e7e98b0f220143be34790eea21f360c3fd8a42a21b2904885cf7f13c1442616382bf0e2d441e5098ac7065e44165098ab5164628b2877c01908460e5c03890eea20721343e951018d6e438a877ce7f002a43ba87fc3bd0776004287ec16902a543ee0ff8a42a1f32b4c5358a7d0ade2a6a7e7c68f1f9d43de2b58a78a1eb04b4097816f01a1424654a8a3b21222942879ca3f14aa2a6471689f2a0a30eac82850f1890211cc2ac4fcf9f9e024c1cb80150032108c03890ef82a6171a876c1e9141543ae3f98abaa1d30aa4873c1d921c71a1c5514fcf8d1e3f3c00c84010d6e0e5c21087011fa6438a872c6871555438e5518c7f98fe282a870ca1318fe2aaa64fcaa91566327c50850df959229fc3028a9ca1a3434453a50dd952a181453b50db94262aac4ab8ab4a1932b0c53d860515313f3e7e787db1f9e100435b83971fa6432286cca9f0ace2a02864c7d921922aea86bd0d715013f3e3478fcea1af3f3454f50d594fa181454d50d3a18e2aea0c2ca9f030a2b1a863c7f315793f3e86380190802108c1cb842100e212042418fcea1a318145494fcf9fa600542df85c70c5e) (q (ReplayFast.packedGroup 6 0x1cd493d827507162bf47fe89031f9644241b28197002149ee5889044a4f31cd42f388410a522064915867102e216742e185bf031a129c5af81c2a4ef129c26e42039696080a931c84d0a52163c93186710e7245a263cc6b7080231e40815275a002093a939c0d50ac149c63058e4a84070014101843b0d4513a66fb81ab0cb5125e2748496a4df21340e08bbaa4db441c3cd86b721a620044e489431546282c7a881e90e3e1a1c261902714a6210c77182831bea2c4451e912987122062771c32f0e5e23c443c80cd05f139ce0f4832f0d0e102c7a88e73204a3b8a813c1e9065e1a1c7a884c3200244a2477c32f10fa23bc812872e9dc7409c77182f8a4d71674934c18d24cf059c0e152658a52163c3385263909a14a42c7861d1dd245a43385261940e2cac510525f81fa110c01f525d8b0228c2883c7dd220d496e7268068a4b3289c4fd906f142d495e2fc8c428ab718742c7855aa4ab1fec520525381de00ea928d25108f3158c23c855ca4a303f407f803b238a12b47df89bea49f05b42e4524d85aa1eb2923c31b1431441e883924722bd492e3fb8a44a493051c2e15247a20e443a922c9fd06462852346c68d0205441e3459106a47f1c441b252199fa21fcc7ed8ab2a3c7176454f4e6787720ed41db800f247d2b9e37b910723c61a441db83b5077208b49218e67243218d457381d6a48745145995219a432422291fc3b70772399a90cd21915dd399e7a980a91cce45b473451e38dee441c34891e3247e20e41da9127231548fe8b4923f074a358291fd241076a0ee488b923ea48318d46ec523f876e0a047fe8365242216e46ec8012a3c701cc6478621106e209c1db83b507721edc3be91e31936004c90852258efa1f4a883c7dd220d47761d983b10021441e081910721a648e48ee9233126a48947df9109033e41ca91ed109033e489a91cd2391fa548ee2569236a3bb434c8ee8fbf2212067c91451dda1a6441c08187f3246648948ee8951247312b413e92378e2e48d68848796a44b054459985c922f2442425384ad00ea48940075233895e0ffc38a850123b548c67e9827d03ae12b438b82c50f2d48be22183fea45b45a4915c677090a19d290ec441011d441e37b90d3243a3f2c88490730766441a914c7f3138d48960cd9224a44f003c733522582ee02ea90ed21d21a5488e0088013001e416c2ba8908a44345a4822521f88ae15628b4c5e522d1487637b8fcb22121fcc4e383a30766485290dc1190ac53cde0098c591e6d4866254808ea42f12a40094c8f80e6323a8fbc57d23ed48565598a11158a29648658a2aa4270a8c1ce521192be24144ac916d1201483e009814f0b9133562ac859319a946be02891aea41b399c86d905aa41729fc5368ba31565482601f803b0ac1481e3fb8a36a40b18bc3198012a407140c3ca52018c3e188c00951ff8bb22a5a3e2c7c50ce547f615e82c10d6947ee06a8c429293294c54b894913e147e61bd8c6ea3ef160453051f594ce2ab453c89d317dd47ce27a85030fa547c673f8fc1228e004a8f7c5c706c21c6a8f6c637076e45128f5cab91546282c51281e9126147a627f85030d69088e13b82230021479e13881d6a3cb07a450851e3802209dc6ce82b70fa547860a786230b8109de13b8010a3bf1dc485e51dd9fa6023c8edc715228e1e5a8ecc08d011e022c8ca4ebd95662aa45608a1114561d6c75e51d792ae284a644d1471f823222891cab51426296c4bf8a2c89a313445544dcf9b9e448c52e51d5a1b6292265ccab314fe2b0454e8cb914d9474e3fb8a3114762e8c51951d1a1b629fa8e7c7f713fa28ec47b8a14819315f454090db08620322347c61d0b7d1636347858d0af229728e6c0b90075472e52185d9146d472686a8ac6a38f05ec03a4fc1895a3f028e2d03d22c53efe2568fbea3870cac52d4e179c2e29528e0cf35237f1fec83951bd8c961eb288dc61d0b86446c2b0518f8126463c31985c2a37746e4311918f0b8546e6256861f0b7d458e38b899322c61e5a8dbca77188227ba8d2d1a514f146d67bf89f0a3671eb414687a4a2c3458453e856d13e946c63fb8a32a33b003c0a3919ca35f0d3c09351ad94322fbc51151ab80de051c046827ea353370c4de51a78a7e058c29d51a5988227c28d1c0991b36266a05ac0b50075468618d833113bd467e3fd8a38a33b461c03a519ba32e1d6c8ccc7fb147d465e3fd8a3aa32b271c8c9c7f320e546460f781d6a31f02443cb8d4a9917322c405518d8fee28fa8c3c789230b09bc38b517b829a022a8b3c78d043e1ad28afcd831591453e81e8716a26709cc38d4d4b828605346a58074816f16fc05b85c6a1d3003c7348f351cce240c1ba8ef29a9738540454c2f94fe2acc5f78a6c816f066405b468f93ce15d44f2447f953615fc4fa43fb801e054a1eacac5142228ac191915e82071a3c081435f8bf21722081cd4b22f611fc61783fb02060f5426b84250dfa1c0c1af90e78fb2434a1afc019076e0e943dc82ef0b9205b41b1835f2265396e41f8a5282071a3c081478f857e0ae415445058762396a081cd4b22f6040c23fc3fb0e36442456d83630b92067c8a7410387aa135c212848108fe040c8bd83f907f6352c2e58401185e439c87491670f1e46148a991870742004c3178504a30f2c441c583c3057e15642dc8364a30b) (ReplayFast.packedGroup 6 0x379a888c841228a2df488885c2a24b172c5518ff59faa299a739c86b253d1f1684b87c51ce61cd47e5923c9ce700ac3e2909724aa49f493d47c58f8a425c015910722ee39cc8cf8735020643547fa807100e649dc3db90bca1ab2c442db830a9ce71c0486a8e7314ca465c49f89c510021e6c35b922d152a0c348024e7390021c04118879b1ce61fec49189a924ba4aac5184e738d6e435491691f7250646a49168f070d6e2d5c400879b1b6a401440f87590eca1d9c73987350f361c54256852b224a4a9a802cfd517e22cf42ed9004a54f4a9c52390251c1a2c1445c8ae105ae3032916c7351082498c90fd0371031435639a85cb162216dc18590d4a2ef1f1484b802b220e487c35b870110021e6c91191f716ae46a43fd8f0722ee28c42088bf11f520c3495651778e0248b286ac7fb1faa28c23e2d0970e6a17e43e292af21aa179c4209263005220645af917724a94abe3e290970bf21cd40158701255e00a42e185bf094e046495887b51a9609cc4ac80b90ac54ac62df84a70b8600a439a881916be05ac2b1917718ed4abe2fc8b1124aa49f6171873524fe0e2c95247c5a20e425c01587c50bf2487e93e919e94c30da419583ca8f8b17e438086b7243e1f1435b8701243e17e4530922321b9298635b85f910021c043cd8b57244629849548f0708223ea45f88db5255b469c8024a6194ba181453052238e6a1c042f3884124c620647e5922d0b8605ac03a829916261edc3ba8677031a0fea3e2c5650b1a43e42f3884124c61f1433881bd036e1edc2908075244609bc805521f8bf2487c400879b16ae48b43fd8a3113524aae2088fa91faa2fc48d384c5200948b639a927f24f60e2c17182752459487e2b291f70bce46e4014921ea553028404d89b5086211b2953c32b248e0e7c52344e589da139466d52638a4e498a952c2751ffa07bc4ac52a38cee059c2e152a18eb22e8a139cfcb04e60042833c01920cd09ce3ba914e83df07bc13982a8a53f0114237529d868e07041f7529b8fee23fa94cc4af05354a5e3fb8a3aa52b1fdc518529395522fc45365291894e3f4a947c4a702ee01d2946c5d912b54a2e0f18e4a88cb1194007527f895e3f2c884920ea4db05242e44c058eb23012917d109002148b61548ffd03b207bc7d48908a28b05242e1402b8056441c8a2871f154e283c6b58ab0a28b00ac55c802b228a3f2c3fd922ca28b00ac8838a0f154e295c8a2898b148145160159145245e067c1d88fcb244d45160159145245f283c52b8ab112fe28a2916d027148145de93d838b04ea3ff44ac8e15228a0d940a78914a28b0ecc1d89227095a1dcc8bb8718a12f441c3ef4c2980c62c144708c28a0671d9421c869e98532b8428b8c28a04f0e841d19226923712bc917424f9ea227f20f3c09d013e0f42015d26d220e1e6c01589c5127e282455092891002079c54a857d1b6a07a41978f5105ea0a4c77141e78e6a179c420881906ce3bca015c02b220e49b4385845f0f361adc0f387350206425c48d893b1382093c54987fb147231ec7fad0370e6a20643da8fcb1b0a3f1493e8e4d229e12bc8a2890298f715f42e5853b0ca612ec9168ff4849f1cd408190970bce210429492791032188c30f8b5f049e1dd481992010022240a48dc7350d6e31ec8138a050afa1fec6da89fd123627fc7e58fc5074639a60078e68923715f44d0896112361cd4400879b1e060cac812887911e21cbc80c86850cc602ac70d85cb1f963f147268e68a04f31ec39a8103212e117c35b90268cbb3d4419a82f50cba39ac1bc84c31bcd409e78387350f3615f45ab8db50406409c2e58ff50ca648b63b290bb89c21a7a813c8010f36409c5ab8db1204a07a47718f509feb172c588853d0caa194c1418ff4a12f1cd425385250bd61372813c84320ed31ee39a85e7108214a440c926316be31ec127c7d30e2e0ad414f82e883cf441c0f387f31551079e127802b03ce080c0f387f31e0e15f46da832f0f36253c8f28d6b204a3b8a739c0712175080e8d4857d1379079e35b82030c46187c10381e7221e1fcc52c83a1138d081e3f989d48407441c936870b040e080c35b928316ae14a493187f314b248b43ac8e72840f1adc94042038d6e079e5ab879b0fe6409a015d10724da1c2c2fc927f005649e40f3820303fe28ea101c73524f609d41c58fcb1f8a425c1b241e78bf249e40f3820303fe27f2101c73524f609d41c58ffd1f963f141b2814f1cd1079e35b92810d6e081c94185f924f2117c101828303ce39ac205928b0c0a18243058881169610ec40e869ea51707fc93d8a3684071adc9418b570bf249e439a845f040607fc51b8e7324f61d6473a4f078ff63c1a015c02b25131fcc55952638e6e040c931402b8056093e3f98a10805700ac93f9107049e1c2a477c5170cb5093e35b82072506117c3cd87f313aa2a74304860b04060184477824e8407081c9418b570c0a1824305927104062202015d1070e1649fc015926c840f081c3b386a0a297104c8a59287898a1a0a916c529109a48b439c8ee8a45b01d40df922ca50b09d403a52638e6e129c2f284dc80571adc9418b570bf21e6c94087f323ca0cbc73990271ea200ac34387590eca2964261926311de185453f5283806e00d43515281865e3b1293fc5f9220e49b438587df24f249f40ff8a38a4fb))) (q (q (ReplayFast.packedGroup 6 0x5246a18ea0816b494484b910700561c14383927115ea0b6405a871f1dfe465c91ad10700561c142ce87070096458e3ad86b70f4a141c13c4eff837a01bc2ce804b208a187c3118efe84f31adc3ad8c7916b502d616c81bd00e2167402586b70206206491991b923763bfc05a83130682465c3ad869f0ff6109c50a8489103e19841818d470a8a28ca05ac12f0262316406780b504f2458a77fd17718b22b641e142d995e6040c91991b91912129c03a91bb05b20aa413a826f0ff63cd257ad10700561c1c84b92510e0a167402586b703b225cc12a923500de07e457a8efea4eb0da417b4eff837a04c40b4871720e23bfa91acaf31f8248d4805527190021adc5578a5518f249c493a807124fa1c7c342901903d646640de806f02ae251c4e686490b5a0524822817b0c3a02f453d856b08263f9c29e527da4663f043fd91bb147e48c47e2912aa4eb2bcc64487fb094e28fc03a827505b20aa2938c6b703b225cc1288c030d0a28fc38f8ffd15fa006c75081ef252201d2928d097220e00ac38287070d6e2c442f3828324ea49441c5829f233249f4189834116a2466c938527d809649f412d52a38656294293ed1991caa465a928d2750056425c2f38b110e860a0c2f691070e0a1c1c02586b724f2466493e82d903de0aa4928825b06260d045a892719d921fec4b48a3b146e28543508d15103e084493852518056425c93c8b110e86040c91985e7220e1c1435b81fd057a08bc8b892510d42437440f42d98e86243c16c900b0e3613f43cb527d8eb6465a93ccb110e8645e293ac02b212e2c443a185ed220e25cc805871b09fa48d2938cf7924e1498e2919276a49b153421b8ae5060948f639085d90afa398c29e82f3101548b65fe8b0510fa237c3af85150f49201e7bf880718d1488e29c82f68f6b1ed433951058106368445e924ca1c32a542b88a76a00b18746a34fe780c63f9647385e29de725cc12d4dd383fa2b8e13e81d68f6b11dc2ac44a38ff62782186c9e10fee27da064c7f314fd00ae88386b700562b1c55580c90bf2128c3da8701061a0b9c8598ae30c3a18bc3199073153e29bc400895313b21e6c5f8871f200a12d42958abd0eea4472571ca6f15c62ad2186d10700562aac55a87b50e0229bc56380c90946374c54f8bf10f3620042fc830d1f520a444a989d914b642cc7818de69ba742cc2fc861d15c72fbc54047b589462004883802b15562ad4563895313b21e6c35b8a131ba600ac52d9107158e128c50983350d6e2aac55a880112a627643cd90e103d23d4426192751dc5128e883802b15562b1c56484a30e0229bc3da8ae3153d1ed601584a30e0229bc06485f9158e2ad430e8fe71501128e0158a131592128c54f910700562b1c2ec832f0f69128e251802b220e1c2c064861f0c4614a48398ef31eb3284c5558d6b15693bce16f871f157a1dd488144a3a20e00ac0648a5b15922b1c3cd86b721662aac5098ac7066a26644a989d921c23d647a240c9a20e00ac5558ac70192128c4218ef3220a1c0453784111fca3fd455e51e3908620641f781bb16f93f9654f857d1fc944160158ac709460324400910715562ad44a989d90f361adc5098dd383d20cbc6b58687082644141cf8a451ba63b8a779c02b0946032442185e70f6e2af2478c06b10b5128e015915f005603242518abd166648f40149039126a1cdc94844a38b9600ac56480c9220e2aac56384a3070a45a454f87b5065e284c3808fd514dd128e2e5802b159203248838ac709462a7c3da839f21c51ed65558ac70afa30d4537870114263d440f4880505e9128e4788abc819300ac8838aab23c603242518367158e3bcc50986b70e0229bc400895313b21e6c55e9223153e498c2eb9004894703248f1802b206e1d2c1c6838b09462c44599893525222af2064d1e30056441c5558ac7156a1adc3df8a9f245a49e42e185bf225e2af4380873500523f2c2538a6f0232206420880c90f6a158c38b8d4b18ee40f48d552798056441c5558ac70b96498a477cbfd160a21f446f81a711dd498e5228a5b06d249e2916d1e3005648b455e47bf90821efa916c735247a49fc588927d2221478e0159107155648b48f19262a4fb16ec0a891331269478e5648367157a2b1c93e92a30e3e0a9c405922123c54a8e55e8029166624d47c28272a4fb0d9c2e59279a3863f5417a8a6f03d21c04509522da45a498e015915ea45b00ac9168abd247b2ccc014893504fa0d940cb8149199a09ca916cac914b62b1c55e87f7148a172c564899912a627643cd88f1153e15f47a2511184ea0d92478c5e922d2333447882750ee61dd4839814f06c923c613a927f1c2a3ff449a47b78f6e23c23dfc5e710321efc8888b7ca2ef0afc75051118bce4a8a7fac7351f963fd440c85c71cfe47bc8a3839107f53fd639a84a720ed274e3a6838f103123c6931873500ea20640b585c28f6f1d3440c838b00de170c63b8299005249e47e5871708ae1edc3ba85630cee19c41fd81b70b511f160098f0480571f1455c91070f8a425c0158ff515461c0435b879b0bf2299c4008b571392274c8fa8fa917e218741488a97061a23c27fac7c5220e2a8c3e28ff521f923c63978c3511e2176c43c4ff5a12e441c01587010f8a4494380879b0d6e299c8888b571002272454b8fa917e20a447fa85db0bae) (ReplayFast.packedGroup 6 0x45e400892430072446a687c84524c6163c40c90371d7d3436883802b0e0a425c13c80b50f6a215440c83671912129c4b3d0370ff6442a3dac1031236498c30e858f2376170c93387b492b7306429784f70e292416066853c8a830cc44f044a384ea3ff213cd0970bce172c05a802b24f2128c3fd8de9146d02d613c80b5157105a615e81d5045d02d613c802b13a2264488387070e0a425c05a839315361adc0b48a7d0a821c7c57981570ff629041cf8a290d061a1433180e51fb91506883802b0e0e425c08187fb1482150423484ad204d15061c48b1105c248cc95244699d8e3f4c919895882d3441c01587070e0a425c05a8393068e012c2cb81690056441c3838705212e02d41c982791562040c23485971be22afa234c91b0bd62c445af82e1254a495213cd10700561c1c3829097016a09e45568393152a2abc1a383c7020e1adc23485650b2e437453b854b0a820354482871f15e6055c0dd8d1f017a14fc4c289c50ff61a1451d8663073e039451149059f82465c7e283a3015111a61c98a95068e012c23490dd14ee438463c854b01aa151c0978427034234ea2a0c93f0b962c44141910088d30e4c1a3804b0a8205a63a08af30bda06ec098812f02d211a22a0c393152a012c081891b0a82241205bc38916be0e4425385c7016e31dc096490599123f04253918f01523f148cb4541868e172c2f58b1116be0b842be81ef120a03c4585812c84f3256c2a0875b220e00ac3838705212e02d41c992ab0726012c2cb8a970eb60f1c11886b70afa458c3928b571d92340c65e8279084e141c2ac87ad0bf20abc16a86531bee22e24adc541220e00ac3838705212e02d41c9834700961adc6878565090a12042cb8d0303fa343438f895b16be17ac93b495b8d6e340c0fe8b5712b6259a686c75b1a1a1a124b3d27724663f0440c8d0303fa1d6c1a38f0712ce01d488d9237207a050c2e192318bf2207a88dc1f907c6096a4b3c75b068e0b840f7825b12e6446c4b3495b868e0f1c08385cb16220a0c3a182e103de096c4b98afd12ce44044ad496792ce3ff489a51018c0a3f747b9865502b624e24adc95b1ffa3f7e3fd8a369a1f1504883802b0e0e1c140258d0f0e3e458a234cb6d0a5e171c2e1839708d1343e6878541220e00ac3838705212e02d41c98df18096040c6448c191be21222687c541220e00ac3838705212e02d41c98347009617ac588874305c2340c13c81fd183214bc12d84f712e61c6263dc151011d1506883802b0e0e1c1484b80b50a822ada5adc4dd0cdf14648ed4541928e27341c986b70a8219bc2b28597219229ec2a5869f086e10e43fd8a3f0d422c341cf8a268cdf15041c98a99068e012c35b866f0e822bcc0dd8131025e05a406a8c790d3e3f742138a7b09122db4297466f8d6e040c3378c8918322d6a337c5eb16220b84350869f03fa109c12d848912e6306429784f70e3115061c98a99131a251c4e6845f0d6e1d643b287670a8215942408597219229ec63d8db51fba1fec51f866f0e3e2bcc342901902ae07ac3318b0501c62b82337d2330e2e3f044b98fc524620e8c89545418ece1d943ac839315320d1c02585410cde2bcc0dd812f01aa3f7453d8c63198a289a337c6b7020648cc64487171f82306425389730912109c7ef86a3231e07f481e825b00360b6c0074541931a273422f85cb16221d0c70a857d0206150406a8fdd14f6246c078801a8a8304b409780bd0342150432a865b0826182c6874393868e012c2f38845038216745df922b1d72187c3118fef074e316205ac0b5157202d45568393212e205401592ad10aa0e4c88387070e0a02d484b8ab70ff619bc8a1804b152e28f488085972469440613c8c19220119be2f5866ea55b02d4556910700561c142ce83930e0e02d455b804b212e09e43fd85230cdf40dc51e4393816a2ab4883802b0e0e1c1405a8ab7212e0e4c42a866f0e3e450c02592ad22c519be40c85cb0bd62ab455b804b228619bc956c59725572a5c91ad11b14f119be13c85070a5e13d454b89d70afa246453c4393816a0e4c556871f005602d491a8ab68727425c2f380b510322ab401591070e0e1c1405a8ab70b3a425c2f3804b197a09e4213866f0cc2170c2ac8d23026204a41a090b6816b425c883802b0e0a02d41c99255162a4a4608190370bd6129c94892771d8e11dc1ff8958872700ac05a9097072621549288af30bda4a9e16c9254a4a300ac84b881924f249521c9d0970bce0e4c579874324aa0524822861f0c46489c77fc27b06c90e4e84b85e70056441c382810324c648cc8dc91bb244e3f1492a40b5a12e02d440a802b07263bfc05a9251220e1c143839097191230642539037232e1d6c02582790ff6165c93eca3724e328cc88dc605103d0e4e05a9097102a441c01587050b3a3bfc05a92510e0e012c84b86b70206498c81b919722360e4c0de8175026204a41a080d50ff6331450a511b8eb60a7c1518b571d92340c65e81fd084e096c88d83410ff628cc50a9033086e2c346624eff816a494484b802b102a32248cc8d43894e40da05ad251212e00ac05a885510321c7c579815705b246648cb910700561c1422f870704621adc57ac75b0d0a008c80c8ec90f4e1e949418d03197a0a2415784bb187e13841f98bfd114e232c42d887d042610ec0718cc485b3)) (q (ReplayFast.packedGroup 6 0xea48849072816f291406e834700962a7c35b857d02062aac55a899912a6276470780b70d0a406445f81d908160e4c05582f706b2234406a92331f8243d449a91c50b2e0ea45408e2f145902de54f86b7148a2aac06e8347009615f40818ac30e46301405e80b706ae2d7c1f592770f6b12140984357950202f41a3804b15862ad46448fc1094e0d5c03a81bb024e05ec85b80f3221231621abc0c5017a2a7c555902513b2254c7078bfd11aa15f44cc85ad05c207bc3da83570a72078c47840b7868e012c48d8597016e04c409681bb07da03c463b89350b8e07bc8214c0585f2239e340853e81bb0d1c35b810315862ad42f58b1116be0a0c17081ef08d2291406e83ef036a44249199073078a24d425680ef0536301418840dd953e1adc2be85cb1c36041c08183c7155626644a989d90f6a438c29d853d081602f406680dd15022d3c57a8db5117e2c145fe860711ce216c570820d841a1a8257ac9390a95239e3af879d1d3e2b8206ec91b01ba24d23daca9f0afa386c555899912a6276470788bf0e463d545fe80bd06ae1a0429d4357868e012c555899912a6439417a840b06ae216c0e781fd041e096c516897315fa24d407783e51a3d11a613a84a315fa24d2035c05900be441c0158ac7212e1c143838855157a296c5558ab5158626644ec86b7238631e4035871f15e609e457b901902ae29141b482f707270314331406b953e2aac4a989d908be08c403589f90b162dba035c04b15862ad454f8aab1332254c4ec85ad0afa0e4c40c83671912124c60c84a7206e291417b8e0f180603148128663117e078c3918bfd11aa216c03583f71502109c2cb8488872726644ec85cb24f2386c5228e0f180602d6331853a80bf441c02c8aab00562b0c563899912a6276484b87050e0e02d41c989f9157a192440086b70b5a2bd438f8af302ae017a05ac059157a016452d910715562ad40158ac3158e26644a989d9212e200438286b70b5a02d438f8af302ae470c57b81eb203222fc20980c500c60bdc1b48882816b296c8e180b513f211a40659275148902d65618a5b156a470c3248aab1332254c4ec88010d6e16b408380b5148a0da46018e0f204a0bdc06288bf0cc61c8c5828063113a239c2f190db15023d8c5168c071eba0b660c081b080b3441c02c8aa300b2441c01587070e0a425c55382d915262a84552875b04621adc68689ed0f6a343c69d871f15e61d0c6fe919f02ae1c7c3d383c7066226044e0893b208a0e7c2fc8a211f560904882828b051224c269dd10700561c1c84b80590e0a0b645498d0d0f6a343c081919f0cdf48cc3378c889a1f27b42e58de89a1b0164883802b212e2a84552875b1a1a1d0c40f85f924f6467a686d10700561c1c382909700b22a9455382d915261ed468687b515422a943ad881f0bf200a42df866f233d34361e381071276172c2f58b1116be0a0c3a182e103de15f4081910114ea246c48184a3233d1ed642a87fb147209e493c88191a8647ba16ccaa305b21ed257ac8450bce040c93190768f6b1fec51c827908d3179c08192630f6a40dc75f92331f82117216ccaa51542179c3ad83930ff628e405a87432462411205ac5e70206498c81b8ebf24663f048dd8fc507863d8c22e405980b22ae402c9097016a495413ccaf30bda0b6205ac0b5020601640159097220e1c1c13c846924a922fe34286630d0511a623484af117d259e8138b5e917f11a4337c4a71a7502d605a802b00b2425c883870510aa4944948925481bb03f423c85b9017502d602c80b5212e03743a1866f14fa2bcc0ab871f0bce19244fa89d11296200435b85ad117e295c1c892a6917f1a0c20983290196311c7b68fe68cdf187493d925481bb425c2f380590056441c382810324c648cc7e091bb2212489a02cc059155a016405a909701ba19bc57987fb05b228ea02fc58500bb2bdc34181eb1a1d016635b910700561c1c382845f016a037438f8fe5156e450c1188af500b2176c4b340599a1a0174029805900be1a1480c87a70f4a4a0c65e8d0303c60abc270851507e6237447088a7119622fc109843b1e3a0b527f2c6b7220e00ac383870508be425c06e871f04622bcc0ab8af50056425c05a80dd0cde2bcc8cc82d9962a0b62686c75b16ae1a1480c8ec90f4a32f40f584bb1a19343e209866300c63f9470d4d0d89c23ada337c5cb16221d0c4b340dd816a425c883802b0e0a1adc3378d0d155a037455b8d0f078e20048a18ec916ae27c454b83311c12259c2ed87fb1efe40947cf4d0f90aa3e048da40dd81ba0d9c8da40dd9032211422f8ab70c92294c4f889c91312250c81f8cbd0b0a032c2138f6d200a29e48198c0901ba104c63a8e0d0d0248b2686c66f016a172c4b3cc6913e119be05a866f12ce44247268fc101511ed60818d0f0f69259e66b89ee8cdf040c883802b0e0a09e4337910700561c143839097016a040c13c8d0d12ce2d7c40c9233108a34ec8cc875b1e0e1fec9384d3b9f820e8c69d496792ce19be253866f24ed259e81e885512ce206281ed03d12cf0d9c4b3503da4663f048dd845d1d7e44248e04ebfa46646ec7e088191f8a45e4008924324f600e432f86610911343613c9097220e00ac38287071a1a3afc813c4a719113afe081891b231e3f0469d87fb1be3442479a4d3b96be20647e283df00d2) (ReplayFast.packedGroup 6 0x1e1c38a4359988e29fa02cc02b06b219bc4b3802b00b219bc3ee83fa8cdf01641ac8ab1005619bc37a86310c4243e453e85f917de29aa337c35900563ccc69d835980b21bd401583590fba19bc2fc86350c6e18c431091f50dea1ccc1db922f0026416c782800f01522f3c484466f80b20d6401583fb876a1bd437b83fb0cde2b9c3d888268cdf1ef457343fb8ee21ccc1db927f0e2e3f2c13e83fb0772416c00780a91ea6242448084310d950fee1dc8f3686b301643ee802b07f6016437a86210c622b4c2fc835887f701643ee866e831b06340b383fa8cdf00ac02c866f1e89411e0c48c3a9e8b343c82383af075a3d12823c6f71b62209c3b8903f2315410e0c883bea07f0ef41dd8f44a07b13342e44efd9dfa28041918a1a9e8b49048aa466f8056016437b87bd106e20e437a91f7161e1e6c7e591090cde2dac1ea466f8cde1fdc4918969135237f67a28a2e92cf0edc622405980b200ac6fe83b70772489c4b39240a04f12b4717924f15e137f602c802b1bfa409c81acc45157240c639a9108a04f00ac799cab91dc720ac6874e2f999a3f2a6fec0591a772904412c7f715891efe2e585c68cbb0eec913405980b22a8c015865d1bfa1efc1d28d3a8f7f188441c87bf0bce2d7c7b78527104937f6015865d074a00ac32e883919ae37f402c8d3b10021e6c4e48943152e38bc51e87011b6a282c7a881e91bea3b8a57dc56b14fd258e4e292a9136119760158f3300b21e6c4b185f90c42335c57d87010cb938e60088013120519761018aa3155a250c5298a0b204e07a4400865c95f700ac79989630bf237f402c91f492c73ccc4b18e390e022bec0154e3980563ccc6fe89630d6e0ee49208e39104d38be5518aad152e299c53c91f50862104466d864b22a537f63188e2f1bf9399e7338a62a04f2aec4c4894314a63f947a25005802e12ca799cf330e0200ac4b183b51056016455d8a5306f647aa799c02b105620dc02c879b23ee3ccc7f2d1ff15753cce55d89c91312250c75fcf4514a5258e02c89630e0228f45518a531d3f282c73ac1e9180538be1f5847924821dfc8ba49638056258c02c8dfd1c5e17e48fa4e6795422fbc53a4e45929a300a71cc7590efe02a4008800f0026416c5d189089c5f00ac4b18d3b00b2449492088270f621dfc40c8cf10b7e393490b84b29bfb18c41f592410efe350e05b8f369a7701645874cd78aca2b2c8be863118e215725b5c3bd138d02de318819b032e02dc2e4496380b200ac4158b0e8f1f14e434340b788f2486a02cc02b0ee201643de8735016e0e943c747b9837e19da3c7c02b075e209c31a83ad138e093e3fb8f34816f016439c802b016e093c3109220849f00ac02c87bd016e0edc3b883eb0e6a1c7c3cd8acb104e18d431b824f23da004c05289c700224a3441f424f8c6e18d42e585b716760edc3dc878e816f02dc02c802b0ee21ef41f587350e3e2bc441385f90c6e18844b18701049e1fdc48d83d4849f093c51c4963a1f20d6661787f7146228ec51b8bcf146502de015877100b21ef41f587390e6a1c7c8b482d52482209c2fc8637016e1c046d88b6b06b2246e1dd89c6816f4a4c66b80b68f6f46ac0a9405992360164380802b0ee2259c4b187b72482209c31b82731a76206438b82991e3534ee58885eb05c614ac3e947b7805618842f387b692c700ac3b8896707d6246c02c870112c647dc16a80b71a1e17e466b8d0c9a1f1dc4413496380561dc44b389629a1b2fbc5594cd7a40e2f3c94b4c79895e47c24b3c02b10561f7a48dc0590e0200ac3ef882b0ee20edc1dc896704e647dc48d49678ee2258e31088268f1f003c4a888eb12c600bc4628f4480b300ac38580590f1e20e41d7827318f2419c1d59241075a259a63cc77110720ebc1398ee90a3e0eac1d6801312cd1e3e1d2802a80b300ac3b880590f1e1f7c58887171c9a09cc78d4b6b8fee30b41998a2e8f1f0164015878f15f74904733478f80561e3c03891de8f1f00ac03a8149104600ac5b58e6680b300ac3b8806f1c2a2bec02c882b2482209c31b878f0b6e206414c8b128f1f451c00980a5001e3cd4818898b120501660158afb0ee238540fb839500b2490441386370f1e004c06ec00f01b901660158059191e2bec1ca87711c2a07dc823826f18f218d431b89c7002643a263cc02901ba39145a04afb80561dc473a4967801e484248dc3b907d6209c92085f90f72003c82d80a917de2422441c80b0cdf1fdc8e543eb8c62209a1acc3d5252e1fdc4fe83579646285216ad1b114fd037694d8950816f4a54536406b81e200ea02fc823206a172202cc7711e6500ae02c8abd00d60f1c02c805f153e441c5558ab500562b0c563899912a6276484b88010e0a117c38382310d6e16b405b871f15e6055c34281e303d6406445f841308162c1403188a91172233444180c705aa1e9c3d7875d1b4204e446880e301c210ec57d40d980960d1c2cb90f4818f1d7c35082af0f4d02de081805900d6017c54f802b220e2aac563899912a6276484b870508be1c1c11886b70afa02dc4fc80cb066203743378a4505ee031c1b88c751c72076443592331f82322402484a7022e301445f80ab01b224d4540918f2389037666b89f8816f040c035805f220e0164563909700561c1438380dd0cde02dc4b38818816f037405b90e31f82)))) (q (q (ReplayFast.packedGroup 6 0x19745148aa70e0a27444c886b7224e335c56583691956488c3414cab8a7a03146554e459a9643849134cd7992e11e2655c53d019a22fa05ac53d010e033405a465d877a19725fbcae7163200aa57fcad3132d2b9e0e68d3a85df0eb4135c3af244d073602c802b05de09ac38387dd03992b5627e84b2928329e459389f08e0f3dbc2f38940839b0164382826b0056073438387b112820eac2e5915316d2137c0128aa3155a27244c48a7915ce2892383c05904d6073438389418b7e13f45b44707839a0164382826b0056172c3d88acb22a628f40128aa3139226247228a52839b0164383823104d60bbc01586b7104e20bc40785c30266073401582ef104e203c417805904d61c1435b83bb15aa2b2c51e8aa3156e2ab44e4898912862a5c5298a7912820cac6018fb7169e0b2c709928a95ab11e407b8ad501aa2bfc4a4c56512912c265298321144907368938a3d039a294a254c0932225054e04980170952054c2e4494194c2294a3dbc0a518063cd2135c2ef0fba0bbc02c802b0e0a09ac41685e724563dbc3c38789031a170a135c0590e0a0bbc01586b70f6e1d643c3878904d620bc1d58cd70f620ebc4c9800f0022004c62c80a91e0a3cd482d8f53218623ac481802f118a42d468a8211198a409470780e7169e3872135c02b0f6e1e243c382ef04d6170c2df870f12812b5623c8cab18b12506726800f12822b52135c2ef00561e243c380590e0a1adc2e58b11101e204c40b828319ae1ec48a68b09224e392c5a88bf704d5392e3ac8a39124625a451d8a3f135228dc79a8a150afa05f485a820f04221a7c7258e998a1a13ac3294b09877a43fc00780a516123cd25fbca6106d2300c16481d90552099c3898e9906b522de50f8de913bd22ce41788268f6f0bbc0158827101e203474585c300522bc47268717094e46748a787b6855b130494341cd86d229840e682ad06b509ae5278a5112da26b45fb8a16839b2d446018f8703ce29841b483cd05ee0d6c0ad81cd04d622d445988b110f2229445b81ed05ae1c8c70ac4130d052fde52491d5169e2b9a584cc03241a240c475802f118a253256ecab714163c3c52942ef85de2c3a3c9c50109fa0ffc04746f59806294a348c09301221e4a1fdc59302010c8e33385be85df0c8c32483fb00b200ac35b86f51c2a1a2c3488add0eb21e241778ac1129e27545218a11138e05f447b83af065e0a0c52c82d31e1e0da470687a707a612fc7bf8b08872b22740d842ef8f12093c47b83af05de0e5415487130b7e45345fb4f3186f641ba70ac787095a355657c91690b7d1bd61fd802b0d6e1bec3458c2515ba1d643c486f5156629b44e380b71a872e8c53f46f595ba00ac1fd868b0d6e1bec6128789049e02dc37a4bf78b9244cc8bd4add80560fec3458c250646209c38a883b2212129c2578d43138e246c6a588f703362fdc8938e1505ee2b740454d438056093c05b8d4b11ee066c2e18e150b96022c3fb80bb1466343605e8f72984b1e1c6aa48f7a2d23bd42df432386462c3a1abc501200d02e605c8c250b9213342e1432386461d641fd802b0f0e1e241ab86fb1a1a2acc4e38a11077a23dc5154d0d8f121e1c3ac824f077a473a1abc32300561e243c387590d6e0d5c905832300561e1c3c483570d6e1bd63ac91d286af350c015432386ae2aec1ab802b00b2414451586f514220c8c5918ab28deb0d5c015805920a228ac1fd86b70df63cc437a8a6d156629fc2188a9d0b0e27544a78cdf01ce039465c8d0d0806180c57286a2a1bb111c8be435787f6437437d802b00b241443fb8a3b13fa49141ab50dd9b260fec346805900563cc437a845b130e1a2c413910910ae0ebc86e50e1a29e467404650dd8022003c94d46f58056209c37a88569e6312b434587148deb1bd405b83ad08f23cda57cc4ad05350fee02c802b10361adc2d6870507f643743248f31129e26544ea8ab3104e1d643d88afb14fe2d3c350869f15f210dc5b58a2b04222c345878c430f12271c0be8c3aa1bb0fec02c870500561adc7988ac1129e26544ea8ab31552290c54e88270eb23824350869f15f22dac5158d1504221ec453f8439086e2c346218607026b04d45704b6b858e2daa7a2c4ad132d3cc61fd80590e0a00ac35b88270eb20b1c3d88b0f0f0e3d147989067875e093a7a2c3bd049d3cc67988937252e1a843fb869f135228cc50a8439086e2c323d8c2c7016e11e459b900718b10fee7a28ab3155200ac3d8883b14b201641fd87050d6e419c53f8afb22962d3c559883b14b216b44ea8995129e192448d8a2b06423c747b4840b21b640947f3491b877a246a833c58f0aba035405b89c7077633045154f459e8a4a5a1cccb1305320e627a2c02b0f6220ec1fd80590d6e3d1483350978322066c09750678fee4a0c51c8923135228bc6408a33203215ac5a7840b1e3a28547e7c3bd07763cd27a2c0590e0a00ac05b847901aa31641dd8f318fee28bc6608a14826b04d4392868505121e9a655c5c3032a11e2590c00f00223cc448147b180b2215c1fd802b0f62259a573c40b063632aa569c4a716411ec602c83fb0e0e00ac35b87b092cf0eb41d789c68f63215c1d683af07c60f7c009800f00ce0044481803900363f3c73146f5875a02dc62c43fb961e01640158787095a0fec4cb866f89b616fa1fdc4ad0056) (q (ReplayFast.packedGroup 6 0x1fec55a899913b23e345555137947a3fec54b8a5321f20134565836906560bdc70680c514f22d44400879b1d762ab44e48f8d22271f7455150f9809a2ae27fdc79b009a43e45878ffb221f206c88750f9959626a45208a4312d228dc8e58a2f0a7a433639683329ff701345658ffb20873c2454e4ffb9ff63c1281fc7331f953fee3cd80b506d2209419587f71566253c4ca89d514fe2b243b88c0305ee38340ec80c51f1a2aa439986990e2e10041338cef0b96170c099835a9f1b1aec6da90251bce22fa78fc7f715753c163fb8a58809b1f640264cc98aba33242b14925884e2492780c0df1fb937268668a7b13e643246e44d81a36e288a6a1c5950aba497c2ac4c0198022b0a698c9f91c5a296a600caab15022ad454f8c0114dd335e87c8aaa993b1f5c6a7852a809b1f6c0264c7d904e49043bf91d498db16846984be38b3e2f5e1a687f097770da476c4baf8ebe200a1bad14702221c6a091c8470a52048c3f8404d809a44dc496804d975e01346b485910aba1fdc1ba42578b22157412b8d6886eb360412bc83318e1013612b8baf016a0dd45dd8aa1147201345318aa50d862f8c7fd8aa2809b01343fd8aaa97772ebc1ba884b016a1fdc51d8d811466209c026875922251086425859f06961fc2026c84b0b361fc41a58349009a2f5c1d783ad1f1a0f74246851d00262f4a1bad15d04ae2ebc05a87f7147636045198833104e1d6416389db1462166c1ba90431b0220cc3f886750b9631b4623834d13c10dd612b80b50fe20d0c210425798fa0c4c12b834906960dd451c8f0113d90dd63fb8d4284af31f45d78847016a095c2c8855d19ae14a4091c1230cf219c40b9818f0385095e63e825706860d141ba8d4314710dd663e8257175e0d141898375108e2eb481f4257975e31f418987f7147228bc50a8257069a47e44fe4257946628ec42380b513c23c7c518859b0a52095c33c8b31248206443bf8f348247211c2948bbb0ce2048c64e4257908e14a433c867102e645a40e180930122095c3eb87d50e721e6263ecbaf016a1fdc51c88470fe2166c51884110b3e27842b28c088cd70b9c131826503a240540fc83ef054a19aa5f2c3150632278a1bac37517ca1fcc4fc4bafa39e24b48e78baf0fee3c145874baf975e24b48e74baf975e1fdc6408c7ca3ab165479b81970336486c2e44bafa39e2eb45874ad5801e004c4df8ad500e213345d751d3953a1fcc54f4c1b8b42012c5fa8c1b0921473e6c19136a38b2b248e0ca5b196627e28ddd10f148946d653f8f3913ed46ae65c8aaaa33b46748d585f6a33b136c8ce51ab82f205cc1f7519d89a61f5a8cbcd23024d462e86f8c2e816f032c4f840b5816a1f6405b511b81fa08aa87cca1317c227e2874ca6f13f2104466e4d4393fa2f844f04cb9986a29ba5b5ca791fba2a5a05bc0b7135f28ec3fb8ab28de70c5c19689de89a3209c3c38b6a88f3316400790f4816f02d43ed86f3016a43e426889af016e1c0c23c85950ab231c441a8cb922ad02de05b80b4935f134437980b5135e1c0c6a18a1114560c5c1048f4a9a8702d43818cb98fee31b24d7d0f9016a1bcc35b8d43155229b453f89af1971350e379911a935f2e8c3ac89ae89a343e405a86f30d6e0eac87484d11066209c6a1870323162aa45088b6b1ad61e1c88a518b88422a9451c8a071d12293a210d18b0fee27f42108a2ea31728fc506898b14a9350e3ac8d43077a0eec8c58aa30f0e425487f918f801e240a8c5c7590fee28cc889c9db146143a605a90e908f2165407f8559088e0eec62c50e9816a43a463f87ef07762fcc1de8f3689a3444c381918b09a2290a8c5d15d0e06462c39087f718fb472c63e518b947e28340538a54a2271adc889911ba2ba463439087f71ada28c287cc0b521f21c0c37986b72236335c6c1914aa23702d487c87030de61adc88d87e918fd43e6379917a97c743e43f9872117c629ba8bec5c30b7e04648a0517ba2f644dc6c087fb23ae2aaa8bdd1991585458e161822ea2bf2b043ad8ac89a87350c536514b958229b45648a7f224b1d6c5d1435986b227da88fc4db0ead446e6c1911399722aa2885ca0d154a289c59f89f2a20f2a04882cc4713f1440655491e50d0943e68cf8aaaa1d302d463f87ef0cb94396008912a816f31fc3f7865d104e02dc5f982c71e6d43862088a6e999f1fcc6678a6ea0a3129c2f285bea00f44241e04cb9953a29fc2b38a6d082232e27fdc835104e0eb41d787871c73003c71c4f05906a209c1d683af0f0e3cd2379c0b50de62eb48af80b50de62eb48874e4b8dfa1bfc028834b0382167c097819b1fdd39160e8803c98ff31fc2ae4cd78b222dfc63fc55902320732379c0b50de61bfc37e86b71546299c2088c7e96d30ef487f9095223d09ae13588b295cf0ebc8aa465d904e0d5c5b441cd8b7e3fec2e440b5816a1f7457340b5839a2ae405a865d039a00ac135c7870f1209aa05ac1cd016a2ae23d8c02922f6170a05ac1cd0cba00ac57387b10f121e1c9138e4d14fa290452b8369154e27444c885cb0bce2b2c66b8a29224e2fdc05a4cd78f121e1c1de92268f63197402c87050f6200aa32ec1cd0cba2ae2655c0cd072519760158ae7116619725fbc0e5060519760e6802b17ee00a457885c30b7e129c72281cd00562fdc5788ae70e3e295c52080591ede) (ReplayFast.packedGroup 6 0x268c53f8a9d156629644a7899513aa24b4815915f15822b2486f8f3f184b159c35c854708723c848db891d10fa3a745fe49a398da30943f991d314b62aac4d18ac2984b31b48b58c251af23c242ec8e5aa2d731b43f080ef1e1245ac90883b7014948468b585d906f6202c1db8b20984b2bc461291b5991e447a8b5c63723fd363665582f498db1f646c68c6d242213d427f916b01921f646c6921118da13d427f916b09f61f8407790eb1c5e3f2c0a4871f0b8e172c3f98a9d156640ac8da8d6d245629b28b5c5f9156a2a0454f8ac90bb225bc8b58a6f2457168437e8487080233ba908c7d91b1a31b43f080ef21a645de256926d1c5d31b66c692110fc203bc3ec91ff1b1a31b491490d321b3442439c8ccd208a35848bb4c6d8fb236343f080ef156a2a7c83990d915562b242ec853d220e02f4916922f18da29bc55e922b1ad948be0e2817122ed48b65558ab514262af46b5922b8e3e44228ffc091029e170c2e484cd1ac2323c2fb836502ee11948ff84b300320a028ffc4af04fa022a6c6c7d90fc203bc1db8831248248ac2fc8637001e02a4009801120b600e48ff8d8d12de242437e85a1138548ae1db8bad206b445c1dc912087271fcc51542ef84ca098415b822e81df03bc3358a4105de188489c42ef8cd629040778393227218d417743938cd629043fb9029072534267dd8f290a8e083c24e43938cd62a6c53e8a4114ae03bc2d691390fee2b1481a85f91e7e311456583930776449a608c3491a1119ae0778c110c42486c3ec866a9c7725bc533466b81de30443108e3a80170d24335800aa423067c3224ce98faa33a43e7520d801e004c00887db120547fe0528f2f1966271a608cc11147647fc3fd8ab4a3ff47fc51d4c1181de3044906921124371f648dd5211a41a1f6471d520d8c6e18d48ff920b875a3cd28ffc7f71259394e1a585a11ca538ee3fb8e3aa3cb168402587031b4a19140ce81931a352426007801300222422645c3bb1e5d30460778c1119161f6452151458e664422645c0ef1822322c3ec8e3a991703bc4968c11900230443fb91cb145e0dec3ed8c8a9e73386c45f4dc789aa14ba608c8010fee28cc8e591bb146e17e479c89e10c6a18dc4188f350efe0ae460887db147130464b78a310dfa34943e78dc713f909ae17081f3134d03be077804d04d62902077d1e5100240ac07791e50bce01345208a5706d229f45588c11157e2ae492a8ac71e6620b43ac87890f0e45149138a6b23f23b644fa51f98b3a06dc33a51f1883a01d23d5c4ef09c61eaa8f6cbfd10ea216c45280c505ee0bec19381eca3cb013469d40ef809a2904077826b8fee09ac56251879b6a43e45828df7120943e639281eb0d0903be0268a410fee01345588a7d148203bc535843115362b1487c8abf18ca40aa87cc04d148244e477190f89d2b008474a511b8ad62532861c6c7174533762c08cdc8f47316486145898b121e8a85fc0152235232631988c897171e041f58b8b104e18ec85f514d8f0220cc41386210c56067c85fc0690d6a026415f871d2212133c78a4de58606039c07290be9b873d246f24b6f86522dba57ac56715e930a66e18c289d2b370c74a51458d9e2e8a4a6c02512993fce2c78ff28cd72134335446582a21192441c8011105430e03390c29c97159c0a940c78d72031a6a6ce4b084133562288cd4995b1c446564ca1909a35324dbc849194126ae4db89aa963709f458d4f218ace3c82590c0131641409e31a9026a16317b48a25085a10a04aa731c6cd1cc5400e31890029a6721346995017865610fa7fac8431fe93e5e8a680288adf15bc80b4c938a52324a12bc61d04ad274e42189d29e6718847b744978972125a2c6c7e10b193bde31390b09c7b025477b4da7854e3e5a135cab90ff609ac5634d13960a2ff4570820d10b530463fd8f33158d269e1a389a696831eb432783d0963b0a241488c110c9e1eba21acc030656384c360836905ee03340628975136a24bc7fd8da70d82409445f81e30e4638745fe875d086a216a58cc0cd0bb63dca0c6c09d013e0f4a077ce3d1a26013456580b51536295c89c8bbb13ea43e40778b1d02a703342ed853c81df0c4c7559127141e012c8f2815301de0c441de83bb00d22d043c38b1882a7256401484af0bda2c442e481cd15e603440a99187031a347a8f2c219077641628e8c607226f069c32a420d8ebe083258ec5ad0fba0e4e55f836914fa2ac44e8899112962b3c5538b1d07253fee3af89210d410e4e1b482f705ea07ac0f183931ff61c8c45f4ffb97fa235442d84371e3d3c9e3ae8ae09e3f0fdc2a386030935344e02680b51e3e290452191cb146628bc1bd90db0802322c4418d1306653c7e026882520863c140268f1f10ae2b2c88780b50b5a0da419587f71566253c4ca89d514fe2b0456486c118060bdc7078e1303b22d3c4788aa91e4e1c7c2688a2b1e963d841078fb71c393c9e34c840123a2209c26885cb0f123c9a478c0c51b6a40940f1839300c62ff446d88f09c7b0134565879b1ff644dc7718e3d1476290451b8a33145e2914302832b1fba151c7818439236e25a44d489231002475c8efc7dd1471475e7c690250002038c70e51b78ece207a71ec04d1ff644dc771879b159644e48eb91b71c79475e3fd8a5aa36f20041b4832b16a20bdc70780c50fba))) (q (q (ReplayFast.packedGroup 6 0x12bc01d4c9f873e02e605c87d9239d30a607b83451971094e16e821d04c502e606480b90fb21f6c6b182530c5e18cc61487f322ad094e3ec80c9193e16541298d6d21a5358e3ec8253193e03242ca90d307623af46b64d31895e48143ba8fae993f02e412980c90fb21f6c8698d310c5e18cc434c869185348b483948698fe6085a2aac7d70f9a0aec1744473942e278c4ff8b3f149d085e5548a6d0822327a05cc253019221a461485550fb211cc56480b9238218bc31982168aab30a4064825310d21f642aa91c4985330a487342178b2a0d34025847905ba48bc7278d1b02620af407890c101a102e63ec85950172275c2ac855d069a47fc22180f118b234fc16e82171c9d30a6064825310d2165422f87d908e6155423e8d6d0c661fcc4fb8a59185209f41398d63199a0d9c7504d6da1b2275c2ae91ff18b115563ec8595069a012c2aa90d913ae47fc23c4555809618bc319847905ba01a472744738b2a155423983b113ae03fc62c4c298f362acc4a789f714b226542bf8d6306ce0ddc1bc8d6d0bf246dc40f8765185135b62ae8d89241203ec1e182bf1ff921a612987d910d21f6c5558ab514de35b438f8abd019234c48848fcb0c6641ca80ad1410b9121a63ed82530fb2434c37f87d901921f84698862f0c664a2480a834d08fa1fcc43450158fe640ac53689c70d7a104416e806904ba07643434d31a1b234c2434c79b129e27dc5548a5914da275443486bd0822175c2ed8d6306ee379c341486993ee2aa44348a6c88e715545b18563199208642e483b300d2054423945558762155475e4d31a2ee47fc79b4ccf91c2145a2aac3b10aa932460fe81d904bd2cb62ac855d1b12111c64848538af615fc4f245898ab2157408c8c8888fb1fcc54e425384a611f4596912284a7094c02685f90b12214c6118a451a622a7a5ddca37149a2eec4f54c23a336207a429cd250fb2214a2c4c7d90fb61624596c7d904a601342fc92188b132ad45618ac9199e2aaa23ec25301921f644298b2d0b1243ec23e8c230fb645ea23ec59501ee0d1480a855f08fa1fc22c4c0c9217e16645968253009a17e42c450bf965a0144129804d0bf2032480a8588965b1f6442980c904a60134319862f06861f6c688919521a6087418880f7009e0afc15c82c722121c7412d82a50b7a2cb280ac0f7068a42fc87a4589a1e607fc51b8a2f146216244f04c91821624462e48c910b8502e62ae89d701722442129c25321cd34461a18d108aab18bc319855500ce2d8a5b7c57f16dd3af631786332305395e0f986989b1315642ae83fd1913042c2e44c0187620ecc8ca48c9a36a170c2df814f095a32b479b42538fb6094c17788c88fdb0a940fd46938ab204642df42ef8fe61a4a129c8c91002214c3ed80c905de16546928d11068632243f68d3f04fa244431786330022085c8c881d722121d5c26a84d904a524462ae89d723fe04023f6c15116da1fb43198c01001d1fb60a88b6d0aba2ccc8ff91b51f8a3162177c8c90fb620048e985d9019224440278c8905de1fb42b287f321d22aaa3f6c015019248e48da87ed22fa18bc31984571b111fb613e821923ba4644317904485df476472b815116da1fb43f48ebd05de25cc80a8ffc9d7b03f41d883b300ce0c42644c801095e32248da8029240a09ec163871c9ccf0a9c1ce4e57a3b205445b684570ab2157c3198c59180309ec8848ffd13470a9c5964911919220043ed80c90b320d344d1891124721c7c3f98ab5155635b453749a3895e32248da80290b8e39fc9028d23245e04ac2ab898709b21092488c9a323b123263ed80c918021f648e98aa914b22acc4a78ac913aa26545608ebd14221ae48af8d6b0e3e395c4fb857f122229b406492390b2a350c1d888c89caf395c07b83450c5e47741154c018fb6032460087d923a62aa452c8ab3129e2b244ea8995158227dc35c915f065206b470492190c16182491a8ae1231e358c8009244997301a41884c1b807600f41884c01869a1f644298aa914b22acc4a78ac913aa26545608d110d72457c53691d30af6244628989110e461c9427449a381e205442af8b6d08ad03263f080ef13460e946008a810fb20322600c9a30fc203bc1d287e101de217c4d18c010fb61f6488285671836176473387f3197237a472989f89ccf159c5108aab0c0a25ec4f68e531ccd306e2b390df1836394c8c5510593461f841cf80ee983728ac79e89f69803268c3f080ef074a1f643ed91d30ace47942ec87f318021a4c60d9104a4bf03547ee51e58fb6474c4d187e101de2acc56490df1582457c5e78a6d073e0e4c79e89f724be284460dc70323ca306a931c4ad0b8d19063208714a4bf082436286a0a4ab0ee482d5171a286207a75ecebd15913b1e5698074965b1d5c88f8b2c991312bc6449233228e45c45fa49359d8e24d2451cb3507851b0e36188a2a4a3397421e48fb876a3d4a3b5c8fb0ed5493e1bd883f0f3e0f2a02fc05f0e3949161bc8b04a46f0b4c509523585960f42918c4370d3d268e3ed89a2a457176c0d4865489d31eb4165881f0c16182457084e918cd48460d38658a31f1ae43d2864b1bd130a60d68e791851268e3ec89a2a2d70b2c3d34e9d876e445c1dc8013231d396e1db83b9014935e6257920e98db18d4256878715de1724647911f06c61c624d1cc6d0fc2) (ReplayFast.packedGroup 6 0xd6437086ef04ae1f6400591ff0022088c3f68e3486b31f6400582ef908e0e8c8ff42578016095c1d183a1108e0d6489e42578fb2002c43486ed0dc20d6455e875705de053c03486b5084e095c23e42ef801621a41ac87570fb217242e184cd191e3584259850507fa1c0c177435980161bb437087d911ee053c0a8836306b200a48da8afc91ef002c37686e10fb217242e184cd095e46d42fb910902ee11940458359845a0d62434c7d9001635b4423c12300d22cdc356479382ee2ddc2324757858e1e52381c2c30d691bce01e803f0d611a4e12b8a968cd7113c5744591802600441164473812a024c90b85be86b311548d1878523290bbe3ca8f9484af2adc5338c651545085e2398d7b2261048e35889930d5502e627e84f90d55013635685010d61002e05c800b1066188402683b707721644005892d0fb61f6405c8621009a20cc41383b5074a095c177859b024614743c384fd0ce219e42e485cb02a242dc9348917042e29444ff8a4f12ae295210bc37b06b1048e1dc83b718b2003c0918917042d0bbe005892d0fb61f6405c86211066209c3ac804d074a095c177878709fa44542df90e90b9620fa2c8d241175a0f7688b912086b3445440542ef87720edc4848e390152276c82d421787720edc47d905b0f223cba091c3b9076e396c47d80a912fe39a2005c0b90fc2002c335861d0099002e05c800b0c3a16446b4855d0336048c425821713ae0e8462c42178c3a15740cd839f0742162479b81c109e619e2091c0b9001618742c8855d0fb6085c17786fd02450bbe00580b90b22187410b89d70aba066c62c82ef0fb61f6485c891505720d645968c9f0e060d344cf4359935648848bc899700de399c58d42efa3ba350a10bc0b9001618746b481190b92053c2c8869322d21f6459b829b21a5002e05c83590016187c31187d91b11002e1ac80b910961f6c3ec800b0b3630444db83a30742465428e83dd0ce21fc47c2916880170d641cf87db0172002c10b8d4d05de45dc910873922120e8c02142ef94161bcc89842178fb61f6400582ef042d002e1ac87db0fb202e400583a321a635e43c9435981720d6442387570c462d8c43486fd0a52358a434c0b90eae188c30f87db0fb221a45b180b906b21f6437fc6ff11ed2d8e05c87570c3e0d644238b630b361bf429487f120823f825b1c0b90eae0ec487947578fb2434c1ac87db0fb202e48bb8757244209d439c830b15fa0e5c22e8c9311ee1bfc10b87f318dd1bfe42386ff17c523de8bf87f322091d5e3ed83b1076631640338b6306220d1486c43598fb202e41ac90d30fb6188c3ec861f232a0ec46249123122a1d5a1acc7d921a61f6c3ec80b906b226ac47b9123058e1d5e3ab82a7132e2c6e6568b76935701cc2f29044922f012c22cc34d21e90d6605c84590b361f643ed83b306b2300428e91b9095a17948b4899722f22cdc38f89170fe63d6248bc703090e10043f98ab515862aac35c8c9486b302e43ec83b308b2166c3ed8c010a3a46e425685cb0bca45a44cb9179166e1c7c5c18703091e012c1ac44598fb21f6c4d584590bf21fcc48b44598fb2434c05c87d90fb626ac836910108b2116c58d8028a203312447b9123084a09ec3ab82a5054e261c88c8ffd23b141b605c87d90fb626ac1d9879318022c6e2f28b1a9f0b1adc7c2871f22f244527c2c2ef2201358e48a906d078531262f284a723c2245462483c291ef0f0c311814f1f0a358c47b5123a21245e41e191690c464112882ca81145a1e444fc4b8395662e0c55440439e5e416c4848f531cd2037c2b680cb0632010a005c8470dfe002c5f1804ea1f70dbc5834c6f94b62aac5168a1306f60c5463750f38bf2187c311905b121225bc05450e994a2292452389db149d43667978e6917c238e285fc2a503f141b615c87d4a02b09d46cc871a922f2ad4540891717de29ba5b1c06916c538ee53c8e3b15593ebe1a581c10b3e04aa6bcc9ab0bca0e8c1d0919516373d143ac87f31af11e4e59991b9208a1e4c0088b1b1f891e4e8ec84af005217942128997130e1e4c22d4d79956a2a0453789db1555358e8bc82751b4e0d924d5cab3155231744d54c7d872628b24d5d14b1565032604880931af102e606480b90c6201341d287d9135635b44188c7d230126ae31889ab07721f941f583b7076a2cdc6b191d49adb024c8ff4d6389fa4052698c06720d902e63ec80b9239d32e6038806f0ead327e1778aba920f250c4c489c9160d232649d898113822c1a05cc7d90172434a116c03f0076158a05cc0c9045a1f6405c8faf1ad908b63ec8d63193e02e406487db119208b431786331a6232e44838cc987420042483d12d0b32241a65cc6330c5e0e8400749079202240c4af8b3f120d08b6064917d191e332465c801904fa45dc0fd845703ae4504116800916ed32e60648cb9094e1cdc80a927f007d23263ec80b901923ebc3ec88c89973032465c917c9ac703246b180b90fb23ebe319862f1b11358e3ec8faf1ac6434a7d7c0c901721f646b6c59513ae0e8c6c44d63819202e43ec8349193e45f46b688c98fb602e40648d63119209f47e98717095a0e843cb4ebd945627dc750c31918e936261d091949adb212417386ff2339358e0648bf5193e02e48be91b524664764664c15107460e845b68f36997317dc0a485c91992)) (q (ReplayFast.packedGroup 6 0x20f41558a9714f2294c58c832b0fba2a5c4c489431fca2aec32991d1249e10a46d0483d95962b3c41e82031286262454b8a7914a62a8c5568a3d0dea2c64195836911e20bda41ecab706aa080c40d8943152e29e4551923d163243e46da883c884b2ae41db878d084a18c431b8635122e01a475949178bf22b2c1018a970556250c4c48a7914a62a8c51e86f51632151c195836903c607ac6da8bfd160a384c17b8ae1018a245a6bdc6f11e45109631885f9076e10948fa80ee9af329a42d2cbf1154910961db8b0f1af21f74318899f00a218dc3c685a30d5a16941138017020a0d3c2124d798fba1e34386821f0d6a35b621386929ad31fdc50a4d61812202544234911922217226afc21f1abb012c12f4d558dd201626a6c3410096094a6a5cec51341350e36a8a0c8a130cc42844d1b812612b44df4cc986a2097264fc1f304b9244627c83fd1221326e1a38d5c834b06946d04c95898212ec3294c938de23e0a637c44507fd3146378825c98930ee49134c27805216fc2e184a7028633346a54c01904e0ebc42b414d829a1722217c51323661b0c85a8e090d3e0abc5fe842f10f92f8e5508a63218629d25d6c6bb0d8e298a5c1c1a718cd2d8e1718265054a1f42598c3af01312cb659684af08aa01a40e94b2d857e0f72590c6d914c52c6e254884695d31b3c55349d795821b3455449b79582284461c8a5893571e344d1c827075a215a4cfc78d1f05266e3fb8a2e8cd719ac0094997839a12cc488807118ed169631a86370b49242e3bb8b3090d3088482c48498c6a18dc00947ed801e004c01c47eb801e004c00d47e78c6a2e22381c7851f051bfe3c18f448b4b115409144a3895e26fa1eec7850e39034e1808a26809b02241dc808901a60ed402640d3874a0222026c08900160134318863501a61bb425b83dd094512de00c801108aa1e346cd44a3811201340058635076e128a232c1d31215034e044804d0c6a445c06983dd876e003a069c089009a18d400583b700261bca026c0d30112002c1db83dd009a119400887e31711119600586e101a60f740058089076e1194251c013093f419404c44658112002c3c5808f0cd632645fa43dd801602241db801502a22ccc00785c90f1612b424f8c990fd901363ed83dd0022002c044878b0d56114c082804d0436028c23e8b8900a21f943f38425a1ea085a1eec08900161bcc42382c18f16113c35540d38112002c8a688330c422e241db83dc811302240cf800b01a61b9c160808881a702240cf80d287b7135c21240d3a1ce1f64044800b05821b841ed80d308fa0042069c00b0112034c87387d905821b841ed91950fb21b841ed86ef23d20e7c1144359833e211a177c5471435034e005808901a6067c37382c1908e0aee27f85030d55034e3ec80d28207151c53d40d38112067c00580890206034c3ed801107b6434a069c00b0206022415d86b70dde1b8406983db033e003c00982ee81a70d6415d8089033e002c37686ef00a2040c0448645227a0b042a9908b0aae054405d87eb245e2ddc0ba812f01a50b06160800a86b3002c15d86e10dde1adc081808921a60d641edce350f0a09ec38e85bd13462dda1acc6232402003c177c0a50132271c734801b0eb22c8461c42c182061d5c38142bb8206002c423819f01110a0600786f284af0aec15b86ac84470af416086ac82071f64005810308fa434a081c00b011213fc28184b70d5613ec30f809501261fa40818d49132e46d426c92430cd644b2081c62f0c3e0254049874f020619ac6c392430193323c6b082811ff9022612b87d90016022486984ad0f063552044c257001602243738223019200645ed8011029e2442064c25700160224373822305de1bcc1ac920f07fa03221acc6e70122211a064c00b01121b9c12b822305de03243ec86ab02461ac43bd83b30dfe08a2111c76f2442075e13a87390e2d03268458d688113439c12b800b0192022437692210fc61fa480881910022088c1528e348113032413e82570fb2002c3f09221108e0ecc1d1814f06ca0d9c15181d704360222064c00b06b21bb437086ef0d6e095c3ec89ab244214b403780c9094603441ed84650f0a41ac7d790d889472ccc251800f1b4e38d2232c3db0eb21e144e380a5002639a45908c3900350f6e4cd84af132d0326910806f0122032404584650322034c3f1859f0cf10d6612b800b244201bc42380910192022c232819b0746034c1ac859916fd0d6600582570fb2488403783590fc20244064808b1c9a11940cd81910946172c05e80d306ce0f6c35884551a36022604487f31586296c6e58a1281132b040448a1114b20c546ea43db83fa08a468d83db0fe6296c7948a2c87b729fc6288a6c86b30ecc42342ef82a20d6459942578016095c3738869002a00645ed82ef01261de45da804d01461aac10d822503aa415402883c3020a21243ea83e107b60f5c3f88365232e16924abc6a90fa1245e219885a91ef01c46af48698016095c37382ef0ef202e435585c9089e31ea177c2570fb2002c37382ee8fdb323c2fb828102f23ff223ec4ad0fd9095e3ec825708fa434a3f6c78316751416138836488fb002c3ed8d49095a46d42df4359a07a326a12bc25706b20e8c66443598fb2002c1ac86e10dde095c23e8019001647fc11181fb00e6323c613447d8016) (ReplayFast.packedGroup 6 0x23e43b68a531ac21c5c80586f10e3e055c4ff87a7059e2c12232c1d314a50b362a1878d01a60b0c04883b710920afc4138b9f1596119431a82cd14822afc25b87ab157112de3018607055626444e88ae1012a150c3c682c320762a9c1dd8a290122023425b8c93141e0c744c8894b1b6a24da166c6030c0e02542a1878d058640ec1dd83ad055616b416680ab06d6289c50a8965123e26945108ae11b6a2b4449bcf6918890dae301860706422d1c75d8f6903ce21dc570887d113204fc49b8301050a313c5fe428586d60f2c142835a989f01842eb8e430396300a622c1e718ce2c141b583ca926f28fc51c86cd1b6a2c1458e87250d090b3604a85430f1a0b0c81d83bb0d360aac048808d0d6a211c0e484b7084e1adc22f8c9319be00cc49b82cd142a2694510925915c236d47b3836b16090b36019832101ca037c7b481e701062b8444088ad10da011c1808215059a37dc7214849802e18c435a46358a862b2c161878d189e1ad2232c54301a60eec15f82c30f1a209c5cf8acb1536287c54c83210606039c23284270a8e18d454b87ab8e2e18de8058811249118d606983b7058611944de897d057e1e3434d82ab0122025440d88470d6e18c422a8c93152e281438b82d30e3e1eac60987a68c630ff44df446583a62a5a0b7c2d300c9034e31a863701a62124033800f002200fc0b78465001505be31b863501a60044424800f0f8a18c482d85f9188a05bc6c489c7251a35fc47d824e9aff02a4008800f007e23ac462802f0072366c003801b00b2159c4b7853b121210046ee848a800f159c3608c870a76397464a853d1886151c6208e610caa039c21c815b100635fc10680069b3702a42b38011001e00fc47588c5005e00e429e8fcd188625bc2a38e611e06194c8e884011cba325448484390a0e122c35b8059003635fc0038415041a376a6c4c0d30c6a18dc0b780a9188a0044424800f11d623143e2863120b617e46c482ff11f63cd447883ab014923c62b38f3f06560da47088f7f05ee310c06280e911163edc4784d89900218d431b863120b6159c0088849001e23ac462802f0bf23d4c6c4831b02a6310c07287dd1f1a38e26c4c6350c6e18c482d85670022212400788eb118a00bc2fc8c430a8e1f7471c81531afd361e3ee8e389aff039421c843701ce2b9436085671b6a07843af86a082df034c0b74ccf80ce127e0e9915482df212431b86350207003c008849e81a705bc08180d2994f00cc42c44358dde1c0a081c00b0f1218dc31a863105860afc42381d30e3a1bb465340d3875a17e431883b71596034c0778103086a0eec628c2d51aaa1e6c1558ccf135e085c01b8439086e2d1c1018c50999f28dc4b489a91476290c8e58217087210c47e691d10ca6219c64a8cce886b2b2c15583bb135e085c01b82d5087210dc21a8d559e0a28ba21acb47040610d4628cf1d11071fdc5154435968e28dc51f8a4323963c0c7e691d10ca632546d08c510e52220a081c16f2062034c08187dd159d040e31880d315960eec2fc83b70c6203bc1018103086a29245288439086e285c4938ad11bc910d608185f90c620edc0778203086a251c53d8aaf144e10e421b83211bc910d62d6881b0bf218c415583b701de20041018bdb1aaa29dc21a8a729aab00dc2d6881b0bf218c415583b701de20041018bdb168e33946aa8d5f887210dc78e8c4315a20da47bf82f71c26398442c4d558bf23c0c6218b470556288c190830101ca039c60ac03706d23edc7448bfb182a3872672c037152a287c21c8c91886e3c72081c5ad103617e431882ab076e03bc400820317b6040c2a382ef14ee24bc4ba8a7314920c841808f03041e0c847098fb71c3a1d7434f4bdb92d228ec5198a150a8e152c21c80e702e71ffc57040d38c622b2c069816f02e6109c81883b70c6217e410b41738f1218dc31a86311b2a2cb2069c16f0c622b2c1db85f901a60b0c0e98427042d034e069863102de295c56583bb0c6217e40b9442598ca29aa0b9ca7d1452151c21381d322ce07f46e68a0e81a705bc3188acb0f1217e40b98a550206109c0e98e7703fa289c19080d282e705bc3188acb0f120edc2fc83bb05860afc0e9900b084e17b42a3817305de29cc52486310c6a0c8418081fd03a61ab4212842714ea319452e834f8de20d3a5c1c9fd185a3d0a212c73b1d6631e422a416f875a10943bf816f19ca002a0b7c4250c6205bc02c8b83076e03bc5ed8a33149229dc1dd8a1b06d23dfc8b689e71416012c6018f2905ba3242628c5d91e06474443e837d17f92f6e0b78631076e03bc56582ab0bf20eec4a189c914a62ab45128c4301ca34225d6cbad14ca1b4c5504b83957217e431891f502df109431b863502de1b7c42342178a8e0b520b7c42502de35541db8217147a2a8c5298e9f15710d3e53e8e751401085e5ed82dd043e085c6af8c5107760d4210bc77f03f20a9441187ce82e72b2c2a38a3282df10945c183bb069e085c02886310b4618dc31a8fef038a059c0b7807102e6413c2e390051afd2e0e375899e884b2adc212804d001628f45298e891706282a610c2d314212e0e377899e83c310dc07380e51a26127439281e10d09245e289842d18422e0c32c44259572109455b48f19bee2c14214cf6b0ca510962128429107b1b0455644298bf218c456585ad084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b43b68aad15ba2d1c4e48a971fca2aec5298a25161218648e88f691c0212dc3af8907080e3c723b6c42d0f362c3c216885701a62e2410b9034885b085c069876d105e0e942168ab7104e0ebc58f8ad4885b29e410b8acb085a034c3b683ab0fba1e6c1d78acf074a03bc8aa84df016a2ab454b8a251546302c3d58a6722da282c1d58a25074a27244a187dd105e3dec41385a70eb248c43508ae5015626fa3b6cab9126e085c069876d156e2c7c5b4476d94f2294c216893715d62ab417f821716d2137c54b8a3d13922b2c5a386c115ba0cac1b488f10fba1e6c7fd876c95d70ed449bcab9085a20045658937128626244e48a9714f2294c5128b09155a2c6430c87dd06023d74551821123ad24de2168acb128626244e48a9714f2294c5128b09155a1b043d5861915d628f425b83011e3a34dc7b489370006313a30cc4390c312bae1aa8aad152e200440d85ad15d62c0e108830095d71eac4e4898902e52ba67648b470f4e1e947b58c6695cf0844350442d842e034c216882f17122b9a216c0d3173e10b455b4997877a43fc84a912a885b2ae452987dd08591bd6110909a885b0cac21682170dea2da24a0c037006615344ba46f5932e28f456581e709be2a5c4a1898915461bd47b481e31c263edc53082cb1c3910b63ee80d3173e2adc55c899701a62e7c21649379a6e30c449b442d8952085c2168a3d14a60da48f586f114a62b4451e8a2512821bd45308301009607641648ffe95bb00dc019869399be25d2216d15502fa2b2c23d8a9714a62b446e281e714f228f43498aa314ce29842168db5059624da4cbc3b50fba0ee410b8ae901a62e7c55b8ab91606034c5cf83b9132e2bac5128a7915962b445d98a970f563aec58c91eb14a6282c56e830106ee08146d04b0381a62e7c5818ab68fd70ee488b87ea96072ae41dc899715d62b2c10b8aa315a240d426f8a7923d6294c5128a0b1ed23eec1bb85cf1a6e241a575c2170de2028a4cbc3b9042e265c574c78b22a9265e0698b9f132e35b43554997842e034c5cf870d132e170c2e5915319c22a8a4cbc3b902a2265c1edc82707b6023c10d86b509f211ce40785be87b711cc1ed866a932f0ee4477d117211121263528abf1a862a92352cd7d1dce283a251c47b157e2a943698a6888f71a945748a6a888729ac2088aa687ab2bac5494217842e002c069804d01221e3441383bb075a1f8c58d4217842e0f5456283b722dd0f5606983d50f1221221eac21715710b3600b82cc842f0edc23d89a3094623bc3c482170886034c16a9145104e265c1ea89ae934715f451b447b894623bc8a280d3076e110c251878911de085c16a8827132e26bc4d183d58fee1e244138997016a3e5c15c82c3075a0eec04a8a2b155229641ea86bb06420c0c06a8b550aba115c23d847504be2c0c82549a3875a1e6c49189691352290c8e58dfc932f35843de910891df034c25187890886268a251c3b7161e110e06983b70c6a110c3c488270946024404a8637901a453a251c6370945169e1cb8c1908ca169c24346378f12209c15f86372211128e04884a30119212641382bf213d1dae5238c65149d18c651b8a3918ca28c2221c3bb076e110c069876b0cba20bc0488095152e28f45298b09144a0c0c06a8b550aba18c422b85971c5a27c2318c0170c611dae22183b701220254069878d058621244cb8b55084e112c3ee86928d4b1b345904443842e29e2166c4432011085e2a186a5042e0edc07742178a861a941668acb0b5a0edc3b58b2d075a0eec4d782170fee451451e42178a860aac4ea894f132a2a745218a2b14b20c8418083030f563da410780e5093a085c301887d10ee313c44c8bfd016302c414248db99be1a74182476b8d4a0edc2a182cd15960aac40d85ad165a1e6c1d683bb18a226bc3b588db0d76457246dcf0922ba266c7e684130822176429e8ebb0c0e180c5a387f70e5626a450a88ef10ce0c8406188db192649323b5c9d5129e265454e8aa91456296430186070d761dac25b4b2d81a60edc1668b0f0f12268a4d5cb471ece2ff4149828f0d091eae3038f8a8d4b0b342a180d313560edc58782c3012202543528b2c859b1f7406986350f560b341d68a54859b150c56582cd076e03bc0698635159e3aec3d582ab075a0eec5288a4d149e2d3c6224c938c0e151407286a3182a2b92622ca17135a2d1c56891871f322b823d5c7dd059a150c1db80ef15960aac40d85ad159e2d1c75d83bb17b61eac4e68aaf144e0c84180836b059e151a3d5c5ad10360aac2a18acb059a0edc0778acf077620043d5436b8c063c74001836a982b102c78f4937968e24dc5704bdb9d762d1c54a89bd19ca151c66f8b4f208d1eae5a3877f0f562f6c60a809d134a301c4d44c158c06181c1e38ad11d762d1c041887b15c2383c6019187163a288470e820f06012f6e75d83c70a8646a42a38d5f17b51eae1e38ad11d762d1c4de8a3715263394707869f00ba1e7c530477f878e2b444e28a951476288c1808fbb1c1e2fdc1b58c150a8d1db64e48a97156e2a8c303918715c118d63bf8b16896f48c478e44659832417a167c43708723e6a166c54315960aac048809501a6206c34d83b70f1a2e7c1d682c3057e212481d82cd149e29344d6896d124e295c52a86cd1b6a119421384550a8e181c301808315c2) (q (ReplayFast.packedGroup 6 0x23c0648b3281e31f7418680b101a62c7c0788787095a2fcc5b68af1107a22cc80181331022109c223871904ce10b425b836906b503c618680b101a62c7c078836b07560f6c32e847309f22d542ac80d501ee25221edc3b506d703c418680b101a62c7c049821706d6101432e436b81e20c3404980b101a60dac1ed844716aa40240858b330b92203c27e83ea87b716ac2c4436b861a02c41b5859721b90dae18680b1144a0dac6638b5486d7034c58f8d6c81e30c3405884530f162d5484c80b101a60c342298b550fce20bc0498217095203c4080880f166503c6229855916aa1e2c58f809301e2165c1ed870d0d550c3606980b1042e0b541d7836b08ba034c10b80b105aa05cc1dc8f970336065c5aa85c308ae172c3b5830d1bd22eea318c5850afa27aa2c8d18d158111761b580d3042e02c416a817307721e040a683af033606440cb8c011c8e15742e485c30b56129c2fb817708ba46bc0fe886e82e71f7406980b1042e0b541b581731f2e16440cd8b5508ae1dac21383af1dc62b3c3bf87590c611dfe05880d3042e2c8416a476b81ea3d92318c69f21211646069821701620dac16a8aef171512de526876b14a910b63188a3e86d7034c058821705aa066c0cb891116a90b56007859082e749ec13a838b1ffa0ee488b8013045902c6069842d02e602c454d80ef14821e0441382d5095a2be409a871d157e047435a8427089229ac4128c65085d0b56216817301a602c40778a4115362b2c10b882505aa053491381970f0229042e48493085e28a452b8a7d224e392c5fb836a885f2004815436b86d20bd417b89d11322252c6da898b141e093c0f581e31956172c5fe87b110b6086c5d883f6849f363429d4135895a2ce457c8d85023a1ab2058c0d3085a05cc0588787095a2be438e8f1b002a346a06ec0bd1a3d02c60698217085a037410b8173026a093c05842d58f022cc2058c13502e62b2c10b85ad05aa0dac4d783bf02fa02c490387f7135e248c4b489a9145e2854190845d06f62fdc80b82f50422083c7c386191c6d02c654e8a59148628ac19080b086d710b40b98135085e034c25b836a885f034c10b842d085e037609a81731f2e43fc1de80dc885f04d40b98217103616b4217877f049f0ebc127896690c71d7c573477f95960b544d788631aaa1dfc0588321110502c65a38883128218643d5830103ce3da41818211041e2b840728895016238da431ca1f15261aec431477f946e25a44d48a43239628e435d853d247a4332217c13502e610b410b80d30f02026441383af1f2e215c21786ad096f07f422ecad11e960c046b4442f8f021ba437587bd08aa1c5c0e9834f83aa08a209ac42d026a1e1c06984ad1d16209a09ac135042e0d3c1de905a869f1f741a7436b8f023e5c81d434f82e604d450d821720b605f421680d31dc629ec5398975136a24bc5658a75069e02d453b83af1e4a3e5c77e8a4908ba0c84180836b14ba169c2e4436b8d9a3194208869d234e10ba1a7ca330f020ebc7cb8a4906420c040fe86b50d5a0d3c22a4135885a05cc09a80d3042e053405a8ee31f2e265c87f83bd08ba003c05489bf0fba1f1400787ed120611946058908829b1e041de8098826b1f742168b2d0f021d640698ee302e62b2c10b8acf168e04d41d78f971ea6003c00887c501520c6c662830111d618649188b0c826b10b40698ee3165a1e045678217159605cc56e80b50eb2206c2d68135142e287c5118a151ea6288430c89db0d42286434f8427029a0abc530414d81a62b2c216836b143e28846da817d144e26945a38add15c2220443e88ab1356053419a84b6829b27ec10985a70392053404544b785a634041e9872503562c121b5c029130e172c6574135968e218c3d584b706d626b452a8a51149e186468a92310d4208445868db502690dae5a38863096e0c840f3836b0efe34ac530477f8efe2aba25bc9a9147628bc30c84b690c7218c54a4b698412090a596c0d31166085c0b983bf1643209c577c80f1c990dae1908619168e0c0425b82110d3a0dac2a34863949a2f6c1908b02850b0c0c0728863126e226409f828482e710b410b80d302e61fac5778c488fd720f46244173885a085c0698173076a1fac92a8aef8f0e12b457785c9191e052476347eb82e610b406987eb0f0e409c43947eb87720e940b980d3042e10b402f8acb138e3d4c007801300221f140548e5b118a00bc475928d1afe180c59088730fd61d6436084b696430ee44e383a51cb614f40078011002623ac017879b21992b4e56985f682e710b410b80d3076a20f40b99254907b1e1c41e882682e71f742168b210f0e1d640698ee31002085c02f83551596206c2d68acf15ba0ee405487c51ea6003c00980110c321eac47586a1042205ca590c7dd01a60ee42168acb042e2d1c56e83a510020d5440d85ad104e2c8441e80a51d3a1f147a99117001e004c6da861911d621ec78e88d9086e3052590c3b900be02a441ec4ad15de49ec40882750e31017e3c083b9104e0264256847d15f2017a117c9a703a208ba216c83d085a364a58dc31b143510b61d2842c95d70c6c513493790ea2fdc430442d885a2ae2478c3bd212a003c60d476d8656294a216c42d0eda2c3a41ec42d15751db61da8acb085a1db456e8b4713923f9475f8aba8edb1db441e8a791596) (ReplayFast.packedGroup 6 0x1fdc7e74285878e01643108cd30c92206c2d684d114560a14660916501aa3c94191cb7f16aa17242c78118861b1e6c05a83b5074a017a05ac0590c423ccc2f38ee3061a05341fd800f06fa02d405289bf20a21c3c83b40b5878e01643108f330bce0c343c0814d016a0fec79a8011077e1fb41b4832b1efe322c3db906f0796076473482c9068209920a6c2790b8a2062069c0c900b220dc41680d306fe164406480d306fe016441d83db1336032406983db0fee0532187c51d1a31053606480d306fe01643108837107620b41ed814d016a0cac064805901a60f6c41d809506fe024c31083bf095a0dec17a82f7172a41bc1e5910d03b202f40d089fd05920d04132825d00960c3c1919084829b02541bf809300b218843c383bf029a1bd43fb8f3113f90f6e02c883b012a0dfc04983bf095a20b441b8a5907b6109420286670d1d10962128059105a20ec216c32b14b1109602c882d106e20ec04a837f012618841df8a5907b62acc53f80b514861b041b48ed905ea3a2453089f703b22844164834104ca097402581fd183e29b21edc37f0f0e025402c862107b605321bfc4ad0f0e01643108b3b2442172494c8c7a86fb004c87240d381a60ed47e787f700b220b448d43079ed60c1c3d240d380b220b441d88370192017c069859100b220dc41d882d00be0df46b48a2a86fb016441b883b105a017c6aa8059106e20ec416805f0b5a0dac46780590c422dfc5aa858f0cce00a422b436b8c92206c1428d6913361fdc19086491036248c4b489a9146628ec2b586c1169e0c041818de50422039c21b8c3b0a8d0a165158ab314fe2bec52c89d5129e265452186c106423da47a583030422083c07380e5093a151c61d8c31021e48c414283078986131486d40d38192016441b883b105a017c2c880c900b220dc41d882d00be034c1838d6900b220dc41d882d00be0c1c4cd83070fee01641838321060603545bf859316022782183c0590c423a943c0882d107628ac52c8a4314da0c847a5830303fa03545bf86670b863c94884871f17e22aa484d836a81a7032402c8837107620b402f86211f2e19240698d6900b21924064883b105a20dc02f86211f2e034c4cd91b1064201643108f970f0219242b5830706022c9c07381fd0fee3aec0f381d3207632040af86ad084e115435b85470de2043c1ab89fc81a71e045158a7f15f629644ea899506420c7c7a583031ed207f407381d30d5a109c22a85470de228441ab8c3109c63c3a02fc0590c420edc02f91170772271c0098c59001e02a40528f5311d62314017801b007e1b041908b5520b615ac5a780d3100a37941e5879f2461034e360856b169e0c847b0815f06023804181820f01ce03945708e430bbe2c12064cab9019220040698b0e82e704344f0413387560ef405240d381a605cc02c862107720ed4099882705aa2cdc8c084fd16aa164c644413382660e94529413381a605cc1dc91550fce2ab453c83b5144a03241909241156e04cc394837c82672ab455b8a790ad60c8426f842d0e4e3da418082110849034e064817306fe364c02c81330c4205440a782d5076a034c51284f90d1e199c663855c880b016431090dd18fd0dfe064880106fe2c3a1f5c10f19e61e921bfc059107603241f58405155a294c1958a7900b220dc55b86c11076294c26f842d0e521c9c4028ffb08ba10941bf445d9c1a294a216ca7906fa0dfe1da8a2486fb15ac36084df1ec20df42f085df1c0210921becf611392250c405837f06fa10942038de4884b3e644834405a1ee0fac02c83b5107620dc06489431312272455b8a2514f2294c584878b00b23da426f8649080a1c9c2ef883e880b3804582889d03ce0c1c07380df18ce06c41e843078a9a3a0418343eb82e640d2064c0c915760fec0b980590c420fac3838f4f22a90fae1fd80591e6605cc31087e707d62b521fdc0590bce39321f5c0590fce179c0b983b9248623ba1edca430dea0dae7448a1080bb383402e435785a6081474783d0861b01641638f3282e705cc1db8d9282e705cc55d42178f1a209a0b9c0590c423ccc31a878d0e0d04ce02c86210b862444333855881a701643108b5507f61562064c059105a2aea058c31b204a2c646da86190f562c1a02cc0590fb60164069800b01921e044138835121602c40268217029a3c9456f81330b8615740b987ef0d5904ce02c804d042e034c00580c90f02209c41a80b11216053479281330dda1ab42e18173991e46d408e8716829b05342568d490cde1bfa099c05901a6002c0648781104e01347cb813308aa1f8c3554133809a002c3f38835095103c61fe8454819301640268b0f01631f6402cc05901922904412805901922a6c05880d3100204cc7718abf02e612b48018427088e109481540c980b2085c06980f1061a04cc0648c48861b03c402c80b1042e04cc6248787095a2db46368b3b029205441b1836b12b104ce02c8ab881e3016410b80d30fd62ae202cc0d3061a02c402c835701e204cc5b68af11a36051c569413380b203c45874059876a03c418680d302660164064c787207e21ca02cc0b1026601645aa80d5198a289202cc0f1061a02c410b80d3088e140427c8453089a13cc43985bf0b920e9402c8c8f17aa052406487470d321f440f882e886d7333457e413381e21f7a064c21701a6))) (q (q (ReplayFast.packedGroup 6 0xd0e0098011001e1fe400588fc8207004c08140898022003c00980970036144c140905b191a23f402c808920e60cfe3fd88fe85030cfc3f48281001637043ec87f5138d0cfe00887c6812f0d0c19f8f5320b60044009800f007e00e404b890906961f1410484790b423cbc780907300b20d146e044798022004c007803f0072025c48486fd12950d0e04b89090dfa0044009800f007e00e41a143458bf6310204bc0110026003c1a286e7001637043ed89031f2210441048096868b0044009800f0fb6240c2088209068a37043ec8097138d0d160088013001e00fc03386b100150d0e2ca894a867f004c008800f06860cfc60d43439a620d0c1a28f2f019602941948e6918a648321a5c59b12ad0d160098011001e0d1460d42098aca0044009800f0072252482d856d1e5e11e4008800f002600e401f8565126a252482d85670f8a15a44848957003615b4797892506260d2c1a2834d014a3d4c73482d312b21be43768903015207a4104823c92b324d40088013001e252482d8039007e15942b4894b1211255e37e8f169293004c2b2800f002234fa49ac011001e004c2b28d3f227e489a492c5650022004c007803f00721adc49a80a91292489c36386c1124925264a489090aca0044009800f007e00e435b894b8fb6270a4a4c93501521af490642818022004c1404935801e019c0088013007e2ef2492c37d1212123c294857d0f89246e037827520152446116905a846b003c008801312a21f640098011001e240c02c9073014a3d4c2fc9227103e24a402c90730bf20c848aa83010afa36d440f8d371e060044009800f11d62314017837d046a3edc5fe8b051bce229c45c86830d0a30fc7a8821505ae32ac3b28c0d1c3d242e02c90730026004400787f31f7123be181881f01aa17e4697869e919f10c465e48b38b1e2dea44acb0d0d45220e4b9890f04b521ce2ec8ac890b31a3c29d484f8aae0674091483d8b2a112c37688258ab20aec091819d0abd20462ff8c728fdf3fdc35847ed9722391c07a90688fd7212c2cd8c108fcf31e449a47e380b228741d58a4a8f7726e402c89d88f6f1fd43bf478d8c0a17ec3bfca2d00b228723abc7f914591d1e701876f1e2a1c52383d02118b11bfe1b2819712291aa66ba8a708d1f29b42088aa88cdf149c2aa425784ae2f42333cfdd1465197652d8c5f1591191651f8a39197a28ea31fca551eba289a31ac7f9151116464c38c85253114963918ed0883b0fcc21d439b97ce2a3c2e68a9c84d7378c18886290c4a01a20fcc0b90965000e43388d30a96151c42c80030879044613591f081db012c1a3821f022215942cb859d01d904462479097088a4182076c11100960d1c10f80ed048e019c0da81f905c2269c15183ee83f303b40fc89a707ae012c1a3821f048e019c1d1827f033606d409380bd075e04446928475073618d42228cf4873702f40cb819f00ea034400b839b0fbe402c87e439b8d52119424584d917a620642e08590848f098c13082e103f103b607683af108d03b6135839b009618fc1a3821f0a4a406c1d1808b048e03b403a841d0d32366487e452584d60e6c025863f068e087c292848b0802107403a863504c2091c3ee83a3138e1f147e6905a8c6b019c076803c8a4b0e6c1a3804b0d522cdc131826107460b84123439b971a25541d48b36848f07640888d25009618fc23a8347043e0f140da819b024e02f404580cf00ea1f741cd83ef048e1a5484d87571f26129c31a82f90636134450f411188ea012c1a3821f07c60f945ef8263134e019c84b819b07460ebc0cf81970aca16842ce81270222213c29287dd03f118fe22284190915149605e81d900e601bc0f980d1002e3fc424586a9201612cc2e482f9219e18d223ac04b068e087c17390ad134e019c0da852500de0a8c0f983ef212e066c09380d11fe218fc354847516c518fe24587bb1b29149602582e7068e42b44d3821b0a4a06d45ef821f00ea07e40768e45088a1064245863f07de066c0ba81268c7f1eec85340ed868e033c076452580e201cc29281f9083a1d1c4ab848a8c6b3f5c29e422f868e012c11782628c4318fc02c86448bc301640154591a0861346268853c843f087c16d82628b1317ec00344f78b9a11ce2fd847289a32f9c2e68a8e81db03b40da8d1e896f08844d9408586620212239c56b19de42ac32984011249117627b85030cf110962ae80f505a91016331853e87f7085445488ad10ba020c30184330a8d0f6e8178d8300b228d21bfc5d3188d0dae7b382f6864715f454b430d8f562a02099c1810605034e2b58a488193016455e40b5834e2e6c606405fa1c22aaa02cc05900be0134005914d0fb22c3a02fc0c900be02d41bf8a4100b21e1c7998824816b017c05a80590c4203246698323104e1e2491383b901dd02d602f8059105a34ec02f83b71891017e06480590c42034c5f680c901a604cc02c862100be343c1d683af06f9017e06480d3026602d402c862100be343c8c642858e7235943e740b580b2188406480d3016a04cc6878ac080bf02d402c8621076a343c02f41338192034c2d680590c42334c18680b506460a14099836b07b60eb48334133877604ca1edc0590c42334c1918285016a259c52c432380b218848b282d50336065c1914285816a0c3414283c700b2188466985ad06d6) (ReplayFast.packedGroup 6 0x316406c895f11f623fc19583691efe14f479780bd06823d1c09341038ffa23fa06cc0d90086489c1048089014a0c841e582c9079a060c03690730a7a056c0088013001e00fc4758039118a00bc0338301060634ac8aa80ad03a602a41078fb705ea390c0ec84eb09de339c12f40d98086489c1048089014a0c84036907300b2370429e80110026003c01f88eb118a00bc033816101b20c041819155031202b40e980a90422083c721860d09d613bc2fe905b0d3e1f14363834b121103660448377014901b69148011001e004c06c801b00da1f1408191550ff223f40a6c0110026003c01f80670d6a02a43ad809682070044007801301b2040c4af806d0f8a206c62c87590f2a1e5c3fd881f11fe17e43fc86f311fa2d9c2f385c504b209540a6880d22e6411206cc06d0f8a206c0098011001e21041bf80d90eb21e643fd881f11fe17e43fc88fd0bce053206cc06d0f8a010c9138089014a206c1bf91550e6a0cac06c41038112206c17f83c281b332a442085e7005620643e783671f8d025e0098011001e1fec40f88ff0bf2246c910406d81b202240528043244e01b4190830105fe4554007801100261fe447e849f24522004104803f00ce24a41be80970152242c34e82350a8e2442036d155001e004400987f911fa0364021881b0112029424f92290eb2082401f806712be1ad4054802b0eb60df439a8c1b06260d0479781ad07a201b432c40d9893e207a044c043244e004c008800f01120c6c22c895e8113004c007801103ba1f1406c90730206082422c8f5308421fec47f88fd007e019c23c91550112025c0d4905b01be345a0d4c011001e004c00d81dd0f8a036483983c70462082447588c500ce2d3411686f3121217e435b86e51732144c1208903035246cc3d68e091a59022602180d920e6004c008800f00561fcc40f89510bf249ec1708088893f17e430282d520b511e68aa80d920e6004c007801102061fec47f88fd0eb2004c008800f0fe6254423c8e7d1fe9108622c84211ea5116606c907300260044007839f067d10860088013001e10844a8800f0022004c08188fd03ba1f1406c9073041211643058133103e19548aa85cb1fea11e6494801a88b303640078011002607743e2907308b2207c2fc86051221116606c9073008608241808f2f068e003c0088013020623f44758039005e019c40e8d3708f2020c22c88f90a8e1a74494876888f3036483980130022003c01c80670eca1d8405490ad06f9116669b8301060608c44468881000202b445582f9042a076434d802b04c1108606c9192820703643fc907281b307743e280110026003c01c806700b2370406c86b706920df41738263068e11e206cc0670022004c007803f02060364210890900b237040ee87c508f2316402c8dc103ba1f14021922700260044007803919360d1c0938597017a416c2e68f7281b3108448483ab03ba06842ad8f2f002600440078421121231641d58f5303ba1f140219227041223ac462802f093e240c22c80d90e02416c05888630035156e7a980591b821f14021922704120044009800f007e3ecc82d90090bf2307224fc0591b8207743e286fb08b211e66f68f2e88b31a6c62c83ab1ea601646e081dd0f8a0f1c02192270026004400788eb118a00bc11780d905ce416c00d85cd0b11108602c8dc103ba1f140219227041215bc82d85cd0a76104471c82d50bf2321c1be82e70dee02221bfc0110026003c01f80670dd61ac20eec1dd20b6004c008800f06fe3bdc116437f8026004400787f30ff21fec4a888fd22aa23fc422838904f22e821a5c0110026003c01f8c590b1e156c2b08dc10ff23bda1a1c5290e02123a0eec1dd068641ca1a4c043244e0044009800f007e019c35b86c10d6202a21a1c0591b82004c008800f0ffa0e9447f428196921b04218889519490776021922700260044007803900ce0d0c14082e703ba098c19d83471ea63cbc1a2c0df198907760ee890900860d0c05482090bc20f3c6e0434383ba242440d8543008608240088013001e00fc03386b101321adc37586e50eb21e5400d89030ff623fc3f989510712104429d85cb108a206438f87a50a0e09e440986471aad07760088013001e00fc01c806703ba251414041dd85ce2134294870104be122c3eb869703b90a0640d80130022003c3cb91550fe61fe43fd895111fa23fc4228e7d071209e440c424785ce1c043a841dd89b2108a04bc6eb03b902260098011001e00e4033826304be0c4c1a381d918ea3cba021c24701121f1402c8dc10086167c04b8f2e8207127c05440438026004400780431202004c008800f0072316408184591e5d040e02c8dc1012f0a0482d87d906fe271a021c043014a00440078013012e23ec47f898b2419025e08180a9008625fc052404381121f14021824702061f6c0548011001e004c04b801b12060d0c3f58e6903d22dc449643438026004400780a906860a0482d809700723164484870908622efc1d58f2f19fa3d4a1a1c84b08421fc41a487db21b1091e3ec919480871fa404487c50b36167c12383ab0085091e0098011001e41cc379834280870a040098011001e00e403380430fb60d24123408981120d1408180a8868b1a6c044805918aa24b2044c00f0022004c044890906960d14054434b8dda1bca1a2d0730d36)) (q (ReplayFast.packedGroup 6 0x3ee38786aa807b04d439a8ac91b0604d407d803d158e0614375876f05ce1f5428387351592333454f83070fea2a440a4818f1792348423a8e472209063e56487f515221efc56487f5152217242fc90b30ca5061609a803d060e28b41188a5b030a1cd4564871f153e1ccc5558ac7064233340ab879b13b2254c41f83811a5617742fa4185826a0c1c5168ac714b60c8439a8e6d159104d63b786eb01f604d45648307145a2b1c7ec8a5b06421f3401e8a9f0f3627644cc87151a42391c0c290cd0cb904d63b786eb01f61f3c16e82e30f9a1c5c38a84c909e201d40078ef10d56047478a819f216103ee37580fb1de207f41838a2d158e210c52d811f86420c0207dcac9007a214407d87330dd60c1c3b78ac703ea3bc4355821b023e1fd4548818f046a45dc09a418f955629bc3fa8a91001e063c8458fa10b963f520c7c05f21ad047e375876f1de207f41838a2d158e096408f40fb8dd60b9c07d803d060e28b43b78ac70fa20a840fe86ab09e614ac08fc4751c8e27e42848a8081f71dbc39b87d109921c5201ec6eb0ede2b1c124803d01f61cdc29387d081f72b1c1248841007a1bac0fa80fb0e720df442086eb007a07d407d8739199a1dbc355811f001e46e47f4411f86863fa40a185c681f71dbc3e886690cc214840078c270e8d00f61838a2d109a210437587cb0f820b8c16e803d0cca19b407d8075036606f400789f9176a2a042bc80df04d103ee16e86eb0ede3bc4355824b0e2a132c25280b90922003c22a818f0ab900f616e82e30ede0d2403a803d1a7a003a01ec76f0dd61ab404982e30ede0d2485e8a9100ea0b741648307145a296c1908ac90dd6086c1258da30e2a291426684cb094a00f40a586ab01f6159433984911c16115207dc03d01260d2c07d80bb017a047a1a5c42715021154248859d1e2615321a4c2e30dd61dbc038834906961c521a4c2dd001e352403886eb0e8d0926183834905ce0b741e1876f0dd60924356437da2d23fa21a9c7370a4e1f32124c30706920b9c16e82e30dd61dbc10d824904960d4c39a8cf90e2e1c543e68819023a132481b4353958e28b452d832103fa2b241a9871f199a1f0c0d9837d107e2a042e58e0b0ced0df6516865d060a02f406a80df024e27e21a9c76f0e2a1f34264834a86930d24563434b8686380a1a4c6eb0ede1f543e7871f0a521ccc5558bf114dd0d0e77a8f14867f07042ce8c9a860f0884150c6eb1de10a4e3bd8779001d09662248d9484ab152c2a380e900fe10f211ac09523d20aec3758228845b1fcc563422b9aba3322104c59d00960d0a0f6c7fb0ffa071e52d80591495064e0258de301ee318c0c981c683bb1bd41108955166e066c18841a980b20afc884871d0e7a3c520a6c9d513ee3eac5724125806600d41828964824315c432a40d9801e18ac5f640a987762fcc052c3bd001d010e04a83c2807f10444f2402f903e1fe43ad8a8a80573174350401b8a263232008c62722c9003e00d90730022004c007803f0056333c054401ba452004c008800f067e003c0098011003600bc73487dd120607a402192270daa0cbc40088eb118a0d5404b409985f20bd40b082931f3d025e17a8ca30d09006e6c39155001e00440098c59005602a40219227005e39a419a820911d6231436a80991212029440f87f90bf2127c47e87c51166416c7b48613012e1dbc00d8c391e1e0c1c8008eb6812f207c24f80970f8902960088013001e00ac054803f0eb2468a04cc043244e00bc73486d522aa200401580a90412004c008800f11d6231420880990eb21dbc40f801b0ff23f5424f8c390e461c948d38fe6813300ac04c80a88057004c0078011014a257c021802f02060364839869b18b245543f987f90ff6254447e88ff0056416c11582d51a7e17e440f87590eb60df439a90d50e2a129c2de8353206e0d94092812104ea471a015c043244e00bc73486c901b241cc015896f103a2e8a015c0110026003c2a180d920e61fec47f87f911fa1fcc4a89155121200ac3e286210c0a207c3ac891b24f500ae34d80d90086003c008801320e61fe447e802b0ff623fc3f98951005e040c8aa85e7029a1cd4420852910320e2c2aa414d8022004c00780d920e61fcc4a887f911fa455434d801b0f2e0532052c043244e00bc734810321960292081c02f1cd2010c913832f02062c8c7a94103801e00440098103073e23fa081d1bf01b3004c008800f0086489c02c8dc1005e39a419787fd11fe2c8c47d406d85420bb2017c043244e082404480a502060c84036907300b2370406c85cd0f8a17542e882310026004400788eb118a00bc7948cc51f6e21d445281a905f214fc0e581ed0cc6104407289090696416a0d4c06d20e601646e080d90baa004c008800f118a23ac2e88089014a010c913810306423edc58288b9113a33142e989510b9a1f1441685cb0462032c29c82d9079a0f441b382f31a56206416b87dd0e3e0d243448902820701b483980591b82004c008800f02050366036907300b237040098011001e0364081c8fb0205036604480a50086489c01c806d20e601646e082090022004c007803f11d6231403387f512a245540e980a91c3614ec6348f2f1e520844684905b0026004400787dd1a7e240c2cb8411121100e603690730086489c04480a50412004c008800f0072) (ReplayFast.packedGroup 6 0x45440a38945153a1ccc0838a8f14fe2b0433e8a2b050229641cd853b190e325472e841509a23f0c73091d11cca231a140c73b028e0eac7f440478e7629fc0a38a8f15661f6c56287331b321cf40238afb112a1b2c2ce828114561fe41d58ac885032b0453f8ab314da27544a78281185e100c2d7853a8d9703540de86cb067e284446d812b06260cf45918a2a91b705dc3fc8ac91076254433446cb837a1b2c8248177125220ec80e46cb94da10c45088051025e0cf43658a2a912b1cec53f8ac511b6167444a48db8e7629fc0a38a8f11b61fe42a58ac90bf2377c4a8c51d0205236e53f8ac5112b32945364047837a055c38f8a5915821fe456480471129226e0258ad88973174429d84b90b6922565158545876a272a023ca7f15f62acc3608b490c92041c4ea8995129e0c844a58ae90ebe220443e886d113606c402388db169203942a28895000a16bc1e683d10516390a023c32115661b0457d810714fe27544a78c4312de30bc2a380d5008e167421382cf189a28440258ef902521004767494b8c2225260738c42928b2a3c54e85fb14fd25065258cb313d124d63fd8a3482e305c40b38380925306fc7694925817a03540964911953a29640d689f6921336048d6854b17de037c4f240d987760ef406c4833906623ae1dc83b701b11b163628c5690e71d6c59542eb85d60fba2eec873153d09de3818900845b45a42ee414780b21cec00491ce8177051c04540b58aba158c2c7845680131f6c00485f91b32052402c873f016a18748b486230c3e003c13d85c7095e2ddc1d890c106ce01a41168ac7150228b413b808b23f602ea13bc27710170764498422d801202d4311861f1b32052439f9169001e171c257827b00d21cf45bb903906ce43041d8861d0e761ccc2fc87f315822b1452c9127045a02ec045827703e230841e5422da3f629fa05ac059016a08b405a80590e761ccc0048d990e3e1e4c02c880b11d61fcc87148eb80b20e7c3f991c29017052402c815710160e7c3f9837b14b5202e1b3819f1016498c45ccb77001d202e0cf83670bf201642e58b77001e2db456587f316a225041018ac3153e28b4540830d190e0dec003897b11d51e4e3f9880b10e6217a05ac73b0e6600246cc873d15822a7456289d5132a0164564894f0bf2055c2be8793121228ac18d82411222172c2eb88b906ee207c7bc8df7016a2b8245cc9d5129e0d540ab8a5911720a3c7cf48b994560c6c75e82f9017a22e2488c6550ca604cc2868da106ee0a3c7508802921305243c98367070217e448847938bf205243c98909145624464858b6d24c629fc2e581771886436c64380d5080229b405d921c921315f44ea899500b22b244a78157063624247bf8a5913ee0bdc12080bd1172172c32a865302661434401490b8762160a484c32b010e09047948f79079a3edc0e581a71c391e4e1c0827d20e2067c81c871d14b213ec8ee806904ee28ac0ec8086801336640a4873f0f2600241c047939b3205245b0873f084224240458da70f25242621084ad120717240b6815100ea106c0454673838216743394901801e1e0c05148ff8b1e2ee247ec57d0a791da62a186490bf61da486448fba152429a47cc78101f2028a478cd37103d23ae2b8854719de04843298e5d035e138444d88c5919610f2175c2b905d522e60dd8fb084d703dc13548a595821fd47e8876980b22a2a176c07d00fe1da215bc59915ae114c6f1819f185101b61328261121e0adc176806d00e61c6c78a8464911b06ac32c485385261aba428cbe513be0ca450b478d943e1e3450d484f81e62d9a425c84b00b2439a425c7d90fdd085e5c482170fe30ee400747ef9b162aea3f5c63515791fa631388268f971d8c8d9403f90a637a429d803f13d91f1e31c8dd88f8b27dc6f48a9c8f831e1c3c4800e8f7f086c5a640f1857e39dc07883dc8f7317bc5af479785be44723bdd0ff11e11d4652d87479316284a39cc2e519391cde7a780a48e1302ec045417382e6285207cc19f104d00ee07c803a8dfb28f43fe8a888687140c1a146f9875e003a37bc1c1109a0fba37acdb11b5e0eac1cf8a130ff627f234bc69719f11bce1d4800e8d2f0e3c6cb466d85e214fa334c1c10b3a19ea330c7ef0d55069632a81a50ca518ee4228818814b0eec052462d833e1882238c471218918ae315862c8c63140c310462d8c5a003a309c4ff033a003a2fac7730eea003a2eecef51cfd174e35f88751c663caa2e2c32718a502162c280cb0e4a14fc0658331001a1a0404282fd02ca3caa2dec6b90eba168685d87a48087024c021459f90ba1024582459b8e0208aa2c6c71709fa1c6a2c4c7831ab1133e38b871d099e12c22c1c19f001d15de2a3854d0bf635d22b7c2d30da208f22b6c093012a0f022adc5cd1521155635c90f88a130d940cb83c2893f0ee423fc3b7001d11e631d800e88b31cd4544442180522ccc045438184fa0d921bfc84d0f71040e1d783ad02050df61ec905c869711441a4c5590c4a0d0e2af884f0ab10a862c68a7d13ea15dc53542698c6211fa091c2bb0245094684389f50b0629aa047c08f150903ee2678f1501f5092e0ce8fee84931e0c11ac785001d06ce1d1800e831f09441f7418580ea17cc170929c826b158c2ae844b0b55023e3668a8a811b21140dc8d8e8117022c047808d001d)))) (q (q (ReplayFast.packedGroup 6 0xe9c1d4800f147a1cd46a74357948628dc11887dd1472248c4d48a2f0d2a28cc1ab834113c23e245b7435794861f64520857d1fba035430287dd1472054c4d4896916ce28ec35d8b4f236e0d5a34ac7d9148228dc40d857d0fba28e433384110a7600e42e585cd13c228d41a080f7062215b492d4667945e08c451b8923135228c45b789e10ba70d040c9c597032509b65218a37142a174c1368a370ba627f43ec8a41142a0cac517866707562912333c7d914820cac517854106261f7451c869501aa03dc3334695a0f60c4472a8a3a84db290c3ee8a390fb229042be81531b6a27f43cd8923135225a413681eb10ca230436580c51c360bdc60285cd07062fc451a83c716de28c402c89e121fa291434a86a5147628cc3ad860518491b2e4d48a430fba28e43ec8a410d9a15f40a989231b6a09b40f58bfd03c625a442d8f2b0a7628f434180390b96173438f89e1146a22141a08fc10d9628ec5b380f31be11b2e3ad8d03246207f45a28a3284db290c3ee8a390fb229043668923135225a457b86870a4a102c45886c510b600341368c5a8d8b031417c426d94861f7451c87d914823ea4518804b06822bdc392871f147a1b343cd89231352025c1e386951476083413681cf03fa0c44441910901e61c5c1e087870ef51a5602583410de21c0c43445d38fba28e43ec8a410afa285449189a912d207a41978695148a054c35c86c51466314c30280c504ab173c19781e90d9a3d447d486870e4a149420585d31112232c12a46c5947207a4366879b0d7227843528b3d14611ae61978ea68d4b03dc2cb8e290abe1a7621386448d2b0cbc51e85cf142a08c449189a912d2016451a80d9146e268c2e681531bda30d429d8e1b0d1628cc4108a3b0aaa174a345cfc30bf604840c08af701d2222429240d9905a036230dd20b0f0e424a30cca430fb2290411887dd185a28e457b8a4304621f7461687d914820cbc17c80c50d4a18640b08a390b9e248c4d4896901321c945c182011e561a1a30cc7dd185a24c2254c4a906b2334a2e8c6850d06078c2cf45a194421b3451344638b1e0d22230c46108c614ea2bfca9d0a262b021abc96b23ad0c7618e83568a8b4a0c68940b18ad602c2285c6b9230d13462a18908897301643f344878d9a48f2234c05908d10d462c08eb08613161c5cc42818ace18620d4c57f2455055635c886282a3016485941458f021c52045c1450115052e0a5808a81fb03f404540cf819e022a068c151011502ae055808a802f005c068414d802e055200ac01502a9040600a8100820b0054082404793d21fd44fb40398b0a3022003c7db028e366439d87330e3e2b045628ab30d82001c0238a59061200e42be85850b022a744fb8a6d029a28444db82d322be134490a414d837a29640258c6314563fa43138e711eb900e639d87db158a011c52c832b1566001c1848147151e1ccc2a18ac10d8227544ca871f06a2174420382811d6214ec29e86c50f5e1e94536840114220b2c3ac915f0eba1d6c37d850b104e215c324814d090e00e40be886711da186a01cc03903521562243c51d088e121a0a6c5d10a7610047588a6d129e12e43fe80af14860ee41da83b71456003c180830f0299142e2fc8627192a2a721a8c73b0fb62acc02380070612051c7f483510e761ccc56087db158a2acc360871f008e1e9c3ae875f1b32296419589d5132a253c0ab83d1079613445158377131e3d72268c73b158a29641da8a6114850d46399873b1b32055c0a38ac514b22b043608fe9151e27544ca894f05a60b4443a886d06a21d743d08c670a161804268450b8e761ccc56087a114b20b4c3608147151e12ec268ca9d02fa1ff452183b5076e28ac007832106060c0406a80db0d3a23fc022846d14d90d4639d894f13aa36640ab8a590e662b04168806311c21c7c0a38ac50d823fa454789950f4a0d44633869f084e134425d8a9d09df189c2ac44d18c0216bc28a84610a7512ee2e6913686a31b042d043098e76051c7f4873b0e662b0456286c10aca29640a38a8f13aa26544a78d9902ae1c7c184858f0b2e2a741cd885713ee2444625865b0bf218042fe8511104e319c69343098e761ccc5608ac50d82159452c8147151e27544ca894f1b32055c38f8a6d1d620d4418485f90c4e2a741cd8c7286a31d643c487870f4a1e9c007850b02fa319a184c73b158a051c547873315821b042b28a6d1d621cfc38f882710ae3e9c2c9804f06a20c244db43518e76296456289f7066e1ccc39f8fa715820d440d183d105a60c2450843518e761ccc560875d0ebe29644ea8995129e36640ab8ae118ce2c141a2c37707950c2634a868b04ca097c1848350808f1cec3ed80071566011c39d8147073636641a281bb0f890d1639d8147151e2b1454e87331b3231a42be853d017a0f1c56086c1132a055c38f89f7068a29b46438513181e13bc3008baf0cb50d162cb8deb1456331406a916d19362842023c73b000e051c023883b1fd10a062e884bb0a75011e7f48bf312cd001e39d8a7f0fb62b1400389f7008e0d1451540478e76051c5478545203d001e39d8a7f0e662b043ed8ac51566051c0238945050213441e38a9d13aa26544a7839b000d1346140873b0fb62b140239151028e2a745478a7f156627544ca894f14b22e3c5a48c9085031cec3ed8ac5008e) (q (ReplayFast.packedGroup 6 0x46014801100bb199c37e402994860f6c8e740118e7a477c02e85cb02d628bc0148a45105a036450a831502ca28fc7ea8a311c1a169c63489e119f20a0c4008923135225a4324861913fa0044519856b1f76197c5fe8b05113a06c491a887d169e28ec37884a8802320b431380110ed60efa02ec029148a20b40b58a2f01b2285418a805d135225a440c87dd06ce28e406b893105ee32ac12790db24ba13bc519402980ba36b43ec8a4100521f741f98a3904aa4142014c05d1b5a179c3ec8a4102d628bc3fc8801135225a440c87dd06ce28e4195866505ee035c519861d0052093a0b5c05d108a0cfc5228dad0bce46e440c8b5f071e129c11691471e69017640087350e862bcc3a08cf900ba21140df87d9148205ac50a831b033a291419fc3af0c3506766d687f923721994519861d1d9905ae02e874319f203645228dad237208b41d38f3480bb1cf4517816b01b229146d6873b1472035c195805d18d228cc7b189e082d728543ec8a4106361cec51c8735147e192438f8af302ae169c0b5882d060207f43a18fa715ee30b434181d9135225a406b8bf1223628c45198ff3045505ae51f8a2f0d062bdc50a89a912d229140b583031f0e062408784131b85059639b87710e6a442407c83be81af172c40087e1124626a44b486490b5e067419f8a33082214d429c8a3108462784886854118ea059414784051fce1fe42d98a45016620b405480d71429108e2118dad148a20b4313801117e647e479a442380b218742118a448b5f169c156433f8b4e200449189a90c92067451985af0b023ea48d3853f0d060a447f387f9148a20b405482f302e6164c19f45af833a28cc2e58a3109df00e44f084ef105a291412a8029084513be2c784ef148a36b430e8eb916fe170c0de8c7689df163c3138f6f23f22cdc2ac433f924626a44b4864902c6031434381eb03c63f9c5fe885b0ff216c41fb8a45084e13ba0cec5a70cfa200449189a912d219242b5819d234e14fc343868305223f9c5fe87f90b5e29142a38e61105a109c61681e310b63a4c21b8a311476459c37888f8833b172c208853914621a74197831b065615044fe8a15145e16740e08845067e19d433d83a7033a14743d1469d8ad620044d489690cca0dac17c87f90b5e10145228c4301ca036450a4665948615ac1b589231352192451a805921fa1f7451c85a70cbe01747f381eb1eae1a1a02ec56b00b243f42f387dd1472169c522836b135225a47b98e1b0a76093c33183670d0a1c7c40c825520a2017232fc2ad1b65169e35b86cd0d761b4c51f8a3b1462210439a8baa86d703341b544238ff6443c3ee8a390846163c2c98a3113c2104401c4423903643f46d69051221e179c2e1842318ee059c33a880d00b9108e5bf8dac805336b440d90fd221e179c01487e10ff615942c2925d0ad627845198ea51ec6414451d85e1142a1f748b6842313fa012c248848d0a521a721f9c7fb1b5a443c3ec8a41108a21045178a3f06561f7451c86cd04aa01742b2858524ba15ac4f08a331d4a3d8c51d8a1505331d6c477405da21e36b42f387fb0fb2290440d90fd108a28bc19587dd147209542e18841147e383435286cd237231e43248923135225a43fc87f300ba1c8c60285251fce03140658fd50a763cac4f08a310392167405d87b1239a157403a8f35146609bc15587170eb21e1448e8a3b206621f212ac7fb221e2114517832b108228fc70686a50d9a192449189a912d21fe46d687f30bf2199430e865f02d628cc50a856b1886017406a8723180a3f9c73080cb1faa278412a8a31113627f20b5ca37221e36b42f3881b21fa1f841e3881f0eb20fcc4208735103231e41b38cf10e2e443414c8075045a05ac0ba82730e1201ac38143f3903e1d64887831b0ff21fcc51f8c230fba28e418081fd0c321ab44fe86f114620dfc7ea41e18cfa36b42b88059148a0784618881e83c30bfc02c85711472291412087ab2376200439f845f0a8e109c2a580e503c243bc3668923135225a4570888116961d541f984370d0e28ec6a485a71e6a30b43c28d7a8eab10f442e875b1a291cfe2d68a3106fe321a0f0c71f00b229142b88a3921de09043668923135225a48dd873f15e6041c0ab81e11462144c6438fa506121ebc40182ad18cd07860ab857100b2291412086cd124626a44b4845f1dba310c79081e107d730c41f541e18d9a22045a5868303c2494239fcc4113c1169e2b88241124625a40be85a70b962c4448c865505063dcc0ad8da08b4f39fc50a88010a8619243f0879b0c3227f476e84270de2169a1bfca4306fe1cf63ec8a4086ff28c42c08a390d9e10448d3868314721c8c3928a311352248c7f3857b0a262c144358a390d9e10442378b3d03d2091e01c804481130b9c2948701048e1f5c39a87450e9a2df43aa837f0a06067c16380888e0747ec51946cb8c5203d445946a58e4a07ac57b46958fb2290c90d83db80b235ca1abc6331e6909b61ed8a37142a290c3ee87d9147229042be826d06ae27f46168db502a60cbc36a8685124626a48118de68ccf016487e4357947e290c51b87d9148215f43ee8a3906ae291402c8a350b9a0eac29e80cb13c2332c51886670e02012c2398a3286af28fc52187d914820d5c1958695145d0d5e52187d9147e0d5c34ac2e720f21fe451a85e11086) (ReplayFast.packedGroup 6 0x17742be844114de1b642898c8710e21ebc14588ed021e196c158818302ba43ea220cac90fea2a446c190c7028e3f141d1800f1f7e12b422085c91fa60342199c1471579064e2ee8401158e2a7c2be853a804f064c01384ba83cb15f454f402783ca064c5618ac90e422aac38f8a6f14b62b1c54f8fe906e60ccc34c8401004d0dce37185e083cb064c5648a5b15860dcc555855b0e3e1c9c5638ac903ca0cce0ec833283cb2b1c54f858715923fa419589d912a626642ee80270666383470d840108061a640f283f31425156e0c984bb9592296c3fb8a4506f61e4a1b9cac703262b0c22f8ac90cfa017c39086d90d0509e630084ba8327064c5638a9f2386291452d836905ee03146ff8a5b148a2b1c7078c030afa2b0c4ec89990d9a198c55e853b0b96156c341871f1c9a401a0c9c80110aa2b1c54f82790fba15f429d8a9f158e296c8e18e0d155615f470d89d91332198c17a8367158e470c54f8ac315561a942be8e1b0d9a2af41aa89d912a626647ea865f0a7631a429e8153049e29bc65589f902de2ff47958af71426221438f85ad1f8a0dcc17f834103261a2a1b9ca2d0a12099c4b9890f039e07f41078d5d0de22ad213cc5cb0ab60dcc40c827915790dce81b897f157905be0f486db065e0dcc43c8875118621b40b783828d17386c54889d912a61a2c540497f894e1d042f591ee92ef0a8c0ba807492d71dd438b826f2179259e1d9800e92bf257c6de46ff92121bfa4afc80111dd25660cb801492af2c4c1c048ef91de360a4aac7170e3613f425849518fb2244647791ce921b1bfc28482c30d5924261d988f98762003a477c04d1fd123b65618c0f153d0ef666183bd01450d661ac8c9891b720d4463ccbb104d225627f8c98908f1aac229855d0336211a434c04d0b65218e3b7871690a719f43f08d9f0d7600f455a483390662ddc2e185c709f6003a419c14f166920363788bdc85131e943d78289056234b20e3c5fb0c0a071a3f3c6f117191f162188a468f63088c68587d08cc3162c2fd8fc3021204821b9c72515ed040622586e30cc20dcc3d88563033604023d8c6e305770aec1ac43739722165c1b986e301ea156428190808f43209c1db8478842f20b410b477b8ebe3c9a3aac7551066212a3aac84b00b245346b9892c8e7f0b1c8ba473da12603e41dd800e8e07032c4f44217842e0edc31546fd8dde2e3237bc62912ed1bce35182b30d3d1b3e63885588c73165c0258d4d18d606d46f18da5001d11e631c84788d5f2134173869d8a5236da344c84b1571199e41b8665876e186e31588268c331b4c23745d18a3e003a2d9c7f70d2916c63128629001d16be37582210d5d09663bc82588b4f0ecc42945419072489229ac6330c5e003a277c7cf1a9e1e6225ec34116e5048e2af855901ea048a254c4d30a5506561d386f2829b05340ca8014829b47340ca814c86ff114c2ac435785c636da116cbfd0a4a07ac344416b8d2a29040b58a310b0200a43ee8a39082214ec1bf8357148a016451a85cd04590dfe0b58a310d2a290401487dd147207ac7d4435792d226a4491816b14621a54520858106ae00a43ee8a390da6104429d80390a7e0314211880117e21fe41bf8de68847018426284bd0ba2381c739426b8b2609aa1f9c6e50bc10d5e29a869502d628c420880cd1482160429f434390721dc4413871509f6040a192c33d0ded09b63b78ef1050a0472115c6eb05ce3f643e8884d1a4105ae0b5822b14761ba451f86f113fa1b8c34a87df100218641f9422b8d2a05ac34d85e1146a00a4008834282d708ac519816b14761a545208923135225a401480110fba0d0c51b826d147228d421180b100b2291430288f0845705ac51d86951482248c4d48969002228dc136842304560f1c2778a390d7600a440089a3204a197c04b815310f2076461688c30706443417b8597134e0d1c02580bd018a093c09888bf0b960fb41f48ec0845713bc0b58a3b002209b45178a3708be28e4115859713c21a545208923135245b45b7422b8d2a29040b58a3b064a2914008826d145e28e435d8a3d0ff228d417f842311de1d643ad8a3f00521cd438b8fcb1e5233148b6897303fa03544fe822b0aba0ad41ab426b867a09aa192c3250952189c2ac855d18e220b452180590fea28d2254c059146a00a41a1c26d146e1a545208923135225a440087dd1472268c18d86bb0b9a14ec29e8e1b0826033465588bf204a21e47958de7116a083c1068ff8864b016451a85650b1e165c51b89e10b9a2fa20b5c16b06860c9452290a514790d0e5c3844b06862bb2192c16b08c609b45c3844b0d620b140fe86951482165c4f0832500ba36b4182890101aa2d92231c44b08c5108e34a831b148105ae008816a83c33dcc29d8e1b1e5905ae0b58a4507e628cc34a8a41146e15c430284ef1472078451f8547084e380c02e41e1948a28dc34a8a41146618140f0416b87e612a4519816b146e108c51e416b90760eb40b54535947213be3ee8028895328cc34a8a41145e0c8402e8011146e108c52283010c0a243440f44238d2a290402c8781146a1aac21390aa87e7004413643db84420cec4d943bf89f618b219fc60b2421095636785130af618147d28547103e196448b8763034e21f4292422d802228da0cecdad148905ae3158b89075e3cd206bc70119a1))) (q (q (ReplayFast.packedGroup 6 0x241a238c843105e273423889d889770d1c7274471813e02843ad86c10f59022e0458074847f08fc231c9ad0486079a11fc3ab047d0cce3fb89d4864f026c05084110c310a263fa87ba8487090c14442b18a4e21341d683af0c56003c33b84db0a81090e19589ad066608fe1cf89d90ff626a20fdc18b13421adc3728962831b26c4369855a831706344e8832f03f6081c0c689d100ee01e402a807b00a6015c0c586a70d9238940f48e2083f7276403b807900aa01ec029805703161a9c0c689d10d9208fc4d681fb056108fe0c689d1066a079a0c6c18d04771f644ea418d831a3b7c4e6418d80ee01e402a807b00a6015c0c586a7046206344d687db11921afc11d89b11ca626741968d4a847701dc03c805500f6014c02b818b1dde1a9a0fdc07700f2015403d805300ae062c353809f01360c5c5b4418d864e0dec0c6418b80f601e403b805700a601540c5890683ef172c40c418b8486275404f807b00f201dc02b8053014201540c589cd03ee3b8446441f78316273423187db13a21b6c0fb81fd09761ab20fbc09f01360cbc76d418b83ee118c118876f047607ec4e087330d323ad470182230e2a2b6c0ea84cb08e23c543e887b103160b9413f423b80aa015c03b807900f6014c2ee88c903f707ec0fe81e9013e026c11d823f064e0cbc19686d7135a27444ce8e53136107ee2318ef083ef08c403d807900ee015c02980551306143446481f703f6074415285e510c627322f2c24313aa118c04f80a10e421b4435687590f51143611889830a1a27342eec73310c514360ec850d0fb62742286c32f0db63892121ce2104860ad63ec89d08487090c4e686d10cfa4a02121c46304621f644e886d5050a210c4d6833508c6027c04d824303fa3bc2142c76f0e6a1c5c38a87cf0f9a0a1415a84f105d2003c1d1826c88c701ec03c807700ae014c02a86b708c62324286928113a1156e2088eec8a1b1adc37386ed0fb227344d889d50e42104470344bb8eb23b22243c0ff20d5118e23186df139a1b844e886b7013e026c197824303fa24f476444698d6a41ac18844638dc626c437086b7084e27442c0809b014211b2220c8530d9a2b0a1c3c8011b06431c7f48463070e12ec2438fd3088211a48b444bb92be20047f490c7028e1f7a1c3cfe90bd20e1a234c38508d112e62578c79061645a2243c4a7207201d41d083a31ab611a2231d0c710023fa44af810f1b062b1c231885303162aaa231cd83218e20047f4895f021e062c40085dd12be2b1c54f857d0a7a360c1cf8a2d021e1e6c4cc89d9155615f43968685100a24c21c3c149070e20ca220cfd30971107e80c8ab4882b0eb441d83f3075e1e1c00743f9906e0ebc2fa83f3875a186a1b9c6eb1fb10cce18d82b187562692144c31b134909ce02c897883e710546e8843c832715f470d853b02a63caa064c7db0fba016456480c90326043c6c190c7228a40fc1d99072832701643ee91cf00b2032455e85e922d240542568908820303441b240c980b204040c980c91d35064e02c895f0bc103264008059020203243ed810f22d217a4199924b157a405413a923a819301640c987f7148a062c06441db87460e84007419380b21e6c40081010326172c2d687bb14b60dec0058ac71602076c4fc8a9f22d21d2417a81d90d32100486d8a810c3a164c2ac8b7f07f201ac07a827321a5040602c81930b5a1eec15887db158e040454f80270f361f740edcac914b6266432e857d2199040602c8a2d05621f6c2d687bb1332254c2e5867d0326296c56391690506179c56481f31426076c537837306f60a240808a8121b610046eb82f483b70dec2c08c5f126203340ed836f196a100c8f641f380b20ac452d85e715921f6c5638b0113f217948b485cb0dca07cc14486990802436c54084630b260d2c20f428980b2179c144433380b20a22158c0590fba2b249258abd0746051c6a48e35001d0a260a390d2832701640d983130fba1f6c56383f32386438c1d4828903260b9c15883330fa2134c2fb816d032a13c427a85c8866701643ed8ac72386064c87183a90bea0322158c2e722d2213464f8fd91a9e264a0c9c28900b21f6c563833113f2438c8e181b307e61f7408791690326395a144c059066506ce4af8a13065e2b1a0c9c68d08021f842e5805903263d8c86d8a808327100402c8ac9021e065486b80f70c7218bc6fd8bd4831740fc8a281b282bb14342fe865282732b1c56186cd153e2bdc34181390bb627644cc894c82732b0c56386cd0d06104c5638ac30d9a1a0c2008af7021e200401383c7153e27644a9899903d2078c0f58a1305122ff443a85070a261434465886d14de01242058cab0cc614f42e6864b0ca20574540843b02722ad4378844b0916012c4fc8331023504e645380c70d4621f44428213027203840c5415d8a8e152c071843d018e387a087cac715862a7c564848702ba043c55e8ac3004e2aac1588ac90e522a7c56385dd12a611044fc81930afa0f1c29e80bd15ea195449c8a810342165c6f58cc5145911062be8be8856317e4564871f24960e8c7f483a1001e12b47e0830b1fa6240a0c9c57d02a505760878ac3004e2b2439487270bba2a7c5638a6f0a26161c643865b03060f1c4ec89530a7a056c43288a1019606ba087caab1592009c5638ac3153e27644a989990326) (ReplayFast.packedGroup 6 0xd62e688fc806720ec313867480630eb4007400b809a264412180a912c201344c8800b130a00d401981e7006212f44b6880912c900c60058985015225840f3812312e200c44c0834703ba0492018c04d13221604018803700f104964b28125009a0c6c4c840a9815225740ea818c815302a402689910dba25c436d898d0016261401980370fda1a4a0f3c04d15ba26420eac04d065e2642054c04d13220cbc054899904563b2a0c6c04d132200c401985851dc902a60c68961015225d40268991001626141978821024906360c6897d00b225e42e6804d132202a44ba800b130a31a44ae84bd12ca0c6c092418d815225d402689910016261401880370c4e3a944b88581031a1adc3728e49130106360548975001626143138ea512e201344c881d512ba0cc40c641d58b26267c036418d809a26442c0823e82471bc42258597024502a602681d480f31b4c724404d806600dc03c8975009a25f42b380a8809b01e44ba8755133200cc01b85510c1e25e402687fb12d102a62a48fdd03ce09cc4cc4079801626140548079109502a64b0800b130a20f44b887db13021b5c054895d065a3b2a054c00b130a063441e89710fb6260415b859912ca02a44b083170dae3b2a054c6ef17ad002e0548207001625d4941823b13021af435f897112c234446928595182221440924285904e442423c423b8fb602a64c88207001625d411d8999056a26444b6832b1322002c4ba823b1332081c142896501522622142c03505090ad64c4828997e6040a142c0330609090e4ae8585066208fe01880331dc9081e11f899900b225e40c68991006a00dc67689810fba081a11fc18d132208ee94186bb130208ae3ee823a831b08ac0c6899884771fcc4ca422b80b220a44bc82078fea26520e6cb1304fa0e62005c00b12f200cc01b81cd132215440f3c60f0bf6257c3aa897c8017002c0eac991039b00cc01b8cde80171a6c005418d8fe61f644ca418b8dd2095a0a5c56b143505062e68a7281e315b41e082c701e102ee05d870881df35cc5db40b98ad6160452e40a18fea1a7c543409f84fa09d40a58141094a01d204dc09101262424284405190861cd402880a1013e206404d87150bea062c05c83a3033e03bc0e68bca83171cd43ec805103162ac204dc0510fb22ac439a83431f5a210c39a80510142027c40c85ed1c5e25ac05c85b7001e066c1d18bcb01dd0146421873501361dbc38a8051103213340c68d491622179c2958ee8831b1cd43b787151086014440c84cd0fb2026c11587171e2a1ad40ea82bd04520ea491384f11dd20e7c08e405181361dbc39a8715045601443ec8a0f0e2e10bc421838916be0e3c1c8811d094a128426487d30d6a0b7c1f383e917c2115413f800f13ea2cbc07a812681431f644218735014220640c685e10bd62c442f38738831b1f64558873503170d0c7d640b990861f642f08e5f162102863ec838914822ac4050913881371dbc04d409f8fb22d7c1c48a41013e1ff46f740a18e6a0d0a04fc5eb1fe902763808fd88137210c37487351fb20a1203dcce909e61f5203cc04712a101263c682ee808f10d437780590eaa1e0446d86ab0d5a109c10d80790136011c1a6807b013a1f6c04f804912e642fc38b409f80b21d546b98dcf14fe25142a3409d808e1bbc3c0834d00f6026c21a86ad043601e43aa8059118e1f9404e809f14da29fc54e8a8f0afe323204fcdcf00b2027c3fa8a70813f01641cd87810d56109c1dc800f01720b0438e83630a7a02f46758708813b012c84b890080f720c446340478eaa1bbc3c086fd0d56109c21a807901360164023807b14fe2a744a2897b1455026e355889506b101ee3fa8f0914e227a42b9857680f31e0423c8b8b0fca211a036c47921450126025806c803f014c00f8de1009101de029801f00622c1a02bc5cd1995014e02b820700a60ad202bc05313a20a2411d405380a607f411f89a504860c0202ac5211aa219c2029c09d013e26c40c589a1013601ec03c807700ae014c05080550b020c9c4e086e520fe109c23686d908e1027604f89b10b0201dc03c805500f6014c02b86a7047e269404e89bd031a27640f389b50c4e027c4d886c70142026c121846d084e338c181418d8fe6063471089d483f734e440f41e7813e26c42ba85430316268404d807b00f201dc02b8053014201540f388c90da6258c23684270d621bac4e6893d0ab5079e04f89b10aea150c04d807b00f201dc02b8053014201540fd81e708da1b1c36c89c508e311c44e641e783162684213843120fe271204ec09f1362161c0c689c10142027432d85d90fba27520c6c18d013f12ec4e6850d0eb2156c4e0809f048615040f389ac8ab71b3476445418fba27543fb83a31351027e286818b1342027c4e286f113921e14480450d8316268404f908f138912ee02a807b00ae01e402980770316268404f89c50de211c6778890688c706dc33d409f813e118a101c667076e1df43f8409f813e028410189a908e2273436087ad0eb60e944ec447183162684199899d0b0a2674121809b013a3ed2199c2e70975080e199809f00f601e403b805700a6028402a84710fba232435d850d139a1eb43ac875b13b2209c1f985f90405143602a805700ee01e403d805308e2062c4d0809d014202244de857d0cb6172c2e689b91fea)) (q (ReplayFast.packedGroup 6 0x30fc180417f8d820a6209fc0a70afa2a32057c7dd011d02b60538a8d18061fdc547832b06d20bdc0568fb7079a0f2c1658df902b60da40538a8d1266078c3668233050e0d6c0bf80af027e225c44c8893056e08d429284090d0508ce0538a8d0d9a24cc45a88b10456149470a40ad86aa06745458355015a17e42cd8a830c4e17dc53840ad95160da41aa80a7151a0cac3588749143a17dc3968c0305ee0c041818fb70796248411980ad02120b5a3a4c7890fee2a3a358c7f7151e301c3c48a1c8c070d0c32d45f7946a1fdc5478369014e2a34195879b0e9217e40ce8789173e17dc50e8a8715061cb4581916d0c063edc35883ca8bef28d43fb8a8f10820f1c2fb4749946a1fdc54783c70b361fec5418a91108217de0b28a888b3728d42fb859b0fee2a3c3fd8749152117de2a185f68f27048c54345f7814e2a3451a836906561e6c3fb8c0305ee2a3c3fd8e1315221d2450e830106063edc1e58e2d0466248405682d781d60b5c45d888e8b37029c546864906d2287419083c7126629c45668e1118060bdc18083cb03b239840fe81cb046624841648a0307f6166c2fb4749814a029c546882b146a0cac1b483cb059211643a44789963e02923c3c0a7151a1b5435d8a03060e2a1a394c7291ae51df64008fe88bbf177c86d84c3107d1dee7528a5e8eef016420a8a888ed32ad402c8a868eab2a1402c8aaa8e9347cc58f47398db61cd43b8836f104d16be5cf87770b5e13fc052473194060164509472d82660f32394c8011fd2362c41b8771017d1bf6053880715190e5610283948067164c0e080328ddf27bc2e98a648ddb1e2423c41218bf60482373c3471aa51b96173929c8dc71aec8008f870d090ef61de87188dc302b4181466f80e619ba36fc7171a161f4a36ec1b701e604ba095c1a102551b6e1db87c70fe10566057815902791b5e73585370b89086610c8ae2808f011c48843bd895a003a1cdc51500c62382023c92d008e0e6c36b8abb0f020ef4224c0590f021ab43558449088a133c1a7c2bd069d1b5e1cd86ed12590e6e5368755153a15ec02c839b0fb621621e9c64f07a51af635e8a988ccb21a43fa80a68bcb031406685e480f70b9c375807b0d5516ce66d879d17e1113652a8321144d06766dd819c88071134683429d84c20a7413143bf8682351205fc6651fd1029e2018a030b66292c3ed8a8503d21f6454783bf014e1a541da80bf143916ce3ec8a8f077e0e942d946d18ec209da201c7d908061b441cd44038db62a0c3ed8a85080627a436b8d251996297a36bc6dd151620c41dfc95f077e1b5a36ec3bf151e1f6c54287210fe6257c41a8c2a8db71f64368c7550da11b5e3f98a8e8da323bc54744038fb22a3c20187d90b6f3fa41d280288807041c4a043bf8fc237ba15dc2bb19a50dbe1df871482bf280c7f480290fde2a3c525879b001e1b443f088570c9228741908fe90fde1e1c26f8a8f14060c0c18080d503fa426c54386c10dae23fc52f858106de2d641808a87041e380418189330142057c10281e70b6e2354070849b056a100c1fb415f82be1e7c7b846d7943a0c84180821106063f8c4998a710aa2039c21b85731db91b463c38a1d12661e84413866514e217e427f8f0911f61f6c5438a8d064215c418082cf0a8d1b2613988ab042504a60db8d1d025118ee5af863a8d7f067c65b46bd8ed229ea358c083117a0b5a023c04715751a6669b85948d2713cc2b1468da19e2ae2345cac7155642d455a46678daa282a331c75f22d519767b782a38f121e1c3f8429781a2171a080c29715fa0a8c4848101095a44ca31cca9b14fa47242fd805915190c5e6d78a0f062e28a230dcd15069a1a7a30cca870bef2fbc52f45e5856a079a0c9c24303cd014e5958aac8017002c02981928bbb014c6dc416f80a605ba211c00b00a6108a116c05304590786029800b03c116de00580530ef50956029800b04a9021600580530109149602985248b3f002c0298f388b33014c005859e834b002c0d2409780a6025a2cac0530016304a001c00b00a6000a2bfc00b00a63caa1fdc00b00a60fea202c0530016101204cc05301310b3e02982ce8aef002c02989368ae7002c0298c3a863b014c005831c849f014c005824e8adb014c00589168163002c02980b08ab7002c574455180a637922a4c053194d142e029850a8a8b014c2a2454180a634b2274c053001613a2295c0531bcd143602987308977002c0298c24894b002c0298c66893b014c0058caa88e3014c7f3445580a6002c45f443580a62dba217c00b00a63c721f3c0530016221a1e0c0530016370a1ccc05320250d8e00580530cc50d66029800b22350d36029849c8687014c6fb432d8016014c70e432780a6002c70f43058016200a177c00b00a6390a16fc00b1b410b06005885c856f002c43042b58016216a13bc00b00a62b82139c00b00a62202121c053001621f211fc00b00a6219a11dc00b00a621da041c00b00a6020a11ac05310c908ae029887880c7014c031420780a621d2102c0531609079e0298bfc83bb17d46bb41c7949a071c52441d58fa641d4174418d8e3a13ec267413982722aaa092c12523fa0d3a092c71d09f6190c2678091003208a2077c6f104ed02a62c48234805303bc014403190721f1c0184079840a0844504404d8ad629ea01bc7f30f6d) (ReplayFast.packedGroup 6 0x14ec23780850686428203cc273150a029c546806d150624cc0ce8a711b5a2a4403c828907562872144c155016101e60ad8a8f014e2a341398a8500da2a0c0ce8dad152220bc5388a8914be1a6c1e3893315161f8c39a8771063602c404e807906010676544815b151e0674143c82f051109ce6f9815b82b635c20afc2cd00d5056e40080d7874a3fa205fc3ad08f100c61d78030815f0ed451a83ab015a292a036c0af149602b451a82b7017e0edc13982d513d2164c03640bf82b628740578a4b014e2a3405f80d70f3609cc0568a35056e0b544f4859306ae2a3c1438a8506f60edc1dc906f02bd0d5e32e8f6f0d222cdc9398f5c85ab029c54680af149602b451a82b701ae2c04547865d1511056e15b80af149602b40ad42b785aa0adc54342d585aa09cc06b8ea4856f09cc16a858f15220adc05f80d70eb632fa16aca910fe602bc52580a7151a0b54192c32b1c190b565478933014e2a3432480bf056e297c6fc82c38d4a160420880390a7e32d4062842308e10ade13980bf01ae029c54686c10db21dec54342b18d0a2fc47c3839a852b246c67c427384e62a3c6fc82b1052a28740578a4b014e2a3419580bf14e215ac7b480ad04e6192449986a503ce11c486d8f73188e0d6420880bd0e060bd452f816f110a16745018f7706820efc025812d034203541e88c430c2a1292158c0a7151a02fc538856b0f360ac4542808f0cbd0ac61398df2852b029c54680af149602fc538832b0ad60a547ae80e51ed209cc547879b0fba2a14047872308a90a560538a8d015e292c05f8a7106563edc7ae80e50f223eec2b58f6904e62a3c3cd80d70c9224cc102889d03620f4491a84a51eee30c4548882d0fba023c544861b19a62a1a139c0a7151a29c42b580af149602fc324893305ae3da47008273143a3d742ef86fd172a0d6c16c42738efa1fdc0adc3b5146904268d380cd0d020be205fc15b015e029c5458109143a035c5258649151a24cc5478737152202fc31a87dd150a38343c381f714e23ab44f487030b0a31a47b6865f08e107de706856b0cbe06fc0fb8f7306b2093c34283770a5507de29c8f6d08e106fe29d868703d611c20a6c0ff0ac504260538a8d015e292c1908a8b0c9224cc0568a3502b62a3c42087dd150a053452f858108b210447db810903ee14ea0a6c0af149602b451a87dd150a21040538a8d06420bfc06b89330a5205347ae8fb701aa2e0453886a90b3a19c42e58cf9102607841ab8b2514050536294884101ae029c54685650ad61614658867114e227a40de81b7102e39bc2ae82d5029a2dda0adc729151504267ae8367206e0f3417b872d096a04240ad8394831708fc75140d7837217e40cf81bf012a0b0c15f80d703162a44323802f15122a1c83e84ce831706fc1db80af149602b451a40d7837e029c546829510460eec50e827314be14a406b818b140645b45434273814e2a340dc81bf052a208c3138a7105622a141db83bb143a02bc525832105720aac2fc893308be1b4c2ba830301ce039413982b714061bac30c42b7815e292c4c58a3484e73a4c3e7871f04660adc7ce8272856345145444295837e2a447f190310c6906fe0cf81b9015e18ac6e083c309f613fc0df8a8b15123cec7f441bf837217e43cd80a7151a2a440178a891fd22a1c35a82210e2a280c38f873b1ea22a1205fc0af1496029c1958a8c815f02fc0dc80af0eee2a42057c0af1fc506169428954815f211405780bf126a0e2440c8cf915120c2c27e81da815f1fcc54780af037e0f82057c71f0fe62a3c42281851516029c54680bf0eb20a5433b8507015e1e9214ac5f107c1061605f81850bee1ecc4268b7d0be206fc33b81b9858e067c281800e830b17dc0c28a5f0d5e280c294884d0372206433483671d1a27a20dcc18514be1abc5018529109a172c67c838f05ca1f5c35b86e9150e029c54680bf0eb231a459589e9064a28720c2c0a7151a0a5454286d3030a2fe45014185852a1ca4547884d150a061440c83890c760b9c05f82c70a3606e41eb82b1033e0f120c2c0a7151a172c0c289e9082233720dcc0bf0372166a28dc0bf032a1dcc54443d7909a350431d4295951202fc3ee87711fd1027e38a808b84f609d404f800f094238f404540bf814e2a3405f831b143a0eac1cf819c830b21142f88cf90bde0e3c0c240bf849a3fa405f829507ae2a2c22c910287af0a541268a910f360f5c6dd80110c6a0e7c0ed8a1d123633e41f983010bf207f401791e9150d0fce42288190cee06fc57943e195e62a221ebc38903390a5612680bf052a076c0ce4295908a029c54685210a3a13c4279851b14be2d7c54487dd150a0a6c38a841100ea1c7c80c81bf150e403c1f7424d90760fca05fc3e307e602fc3ee8fe8817f02fc28383d705720f8c12685210f921f0c0078d33074635c4547424d950a0b240538a8d1516023c3d7871f0e422a2454788190e2e0a5467c40bf87c20ae41f186b1049a2a3c05f8d70849b09341f98a90849b2a246b782e119f219dc04685f9001e00bc27f8a870d6a093435546b187ae0f8c3948a8f1942116440c45f78e522a3a2cdc5f51511102641d83ad075e0fcc3c5800e86b708d4450434d8b623ab216bc0a7151a0c6c50e832b14960e7c6b9429981ca0d32143c0a7151a1b3439083210d0a1a0c24e8c5e8467))))) (q (q (q (ReplayFast.packedGroup 6 0x473c56285c7094e12bc3848833017a0d9c81c8a59046f0cac17b4095959243ac7f491cf012a08dc25685c90c3e2a7453f925f008e3fa456490eb24c638bc0bb8095095a17242e591cf046e29fc56287091b22100486d42378a6a45da05fc0bf05a9063e4c58a0a808f1f64332804682c3016405741458b9a20420a0c18f05d504562cc8276815b173452640a78f822452050c1790739023e53d8a73028231cc52e40798d2a2902036c95f158d01ae1c58275028900be0538a8d00da2a0c2be80a1151e37e40368a8300f2292c0538a8d0656028454780af152210fc3f580ad146a24cc33e816114be0ab41548a8b10aa023c12f81e9140601ac01781e3065636d400585cb10320d9c1c68b1324461d6434184e90c96194411b402f80f202bc0368a8b0fd62a440508a8f149602b451a8b15013603bc543802f022a36a2035c1e3014e2a3433e808f00f202bc5458a4b055a1fac54880ad146a09f4177806b0e3e1c44341840106c602ac1ff8c6f084e32f4543406b815e1fac03c8a4b014e2a340368a83015a28d413e885515220284547832b126620641b3903706c20bdc25a85e5017a1c0c1f8870901aa01ac7ee8a7085df029c546807914960ab40368a8312660e3a12fc0a7151a19f403c80af00da21545458a4b01422a3c1568a5f0fd62a0c0568a35065624cc17a82f915ee0d9c38f87231032172c38180cb001605bc501804b05ae099c4878973039e07f4441825f06821bc450e820f150d0b5e7e2871b0e2e142427e89088553029c546807914960ab40368a831b6a0aa2156c32b10fd0aa63cd816100da2a0c03c8a4b014e2a3419580a1087e24cc2958f51140610d44f4806d150601e452580a7151a0cac0578a91087e24cc0f3879b14be0aa41568273067e090a156c0af152201b45418609103e30c43b2879314e10aa605787eb152201b403c82a9143a0c1c2e98a871b5246da154c0af1522029c546807914960cac03688f116061e4c6d441618142029c546806d150624cc09f414585c60aa209fc6d302a636d45f884111f523f54148803903d20d0c295886b0a264a7a057c0a1151e01e4525806d015a28d409f80af151504fe16b8a85014e2a3440d80a100f2292c195806d150602b44998885027e10fc292413f828a2a1c49980a7151a01b4541807914960cac05082d7150a206c05688850ffe1a94063813f04ee069c0b0857d1cf219540f3816306f20bda0b0c079149602b451a8189076a3d7450e41459266029c546806d150601e4525832b01420b5c542881b015a22140b08a0310f6236454486cd0d4a0bbc1ca82ad14be124c2c38145077e1c7c24b868282c307a47a88fed05ea058429242ad903601e452580a7151a01b454180ad0142221454482d7150a1b3419586a512660bbc1ca8a5f087e079c29282ad081e131a1dfc653111a0ab40f3439580f2292c0568a3506f70ee407742ef814e2a3403c8a4b065601b454189330a220bba16bc0a11be509ce1028fea814301b454185d9014104fe360875d1c550286139807914960dec16b80a7151a01b4541813f05ea20fc14888011fd2362c49987590f021dc43e08a87151605f436087271ff6028474c824305df10fc0f3427380f2292c1bd82d700da2a0c09f82f5107e0a4438f82f710023fa46b9893304e60ed41dc8b95087e0f2c50e8dc1034e34ac79486e109be2fec17742739b163d6c6b9424781ee420c2b14125888e003a057c0af1511035e2be8f0308a902be415873880f301e454787f701ae28d203cc079150e09cc0578a71017e2a440368247126a2a241ca864308a6140c8f4839f0249091e03c8a8704e602bc53880bf1522029c5468a89059a287418d87fb048e28d21cac19f04e50e3e2e5800a86b72c6457a40af84e601e4543806d0a8618f40578a1d014e2a3418d830103fa0ebc31084ff03a62a22139c079150e09cc16a8a91073e36b215bc1e9012d09ce1398a7100f22a1c16a8a91056e029c5468a1d06361fec51a835b07463b7418082931d010d6e54582b7014e2a3403c8a87027e0c6c16a8a9111e209cc538806d15061eac40083c712663c8479e8b1906ae37e418d87fb0d9a07ac04b435785be177432c427380f22a1c16a8a9106ae28743fd827314690d5e03c8a8705aa01b41ad81ff073e28d215bc06d00f22a1c2fc82d51b522a441ab8a1d06b607fc51a82b715110d6e03c8a87059a2a221abc079150e17e416a8a911b5a01e4543806d0bf20b546d4827384e62a2216ac82f075a2e2437c413f80da04fc54142cd844216240ca42b780da2a0c6d58273073e2872139c079150e029c546831b048f076c0adcba70b1101e60538a8d00da2a0c499815b151e01e42be8247074a0e7c0ed8a91143a137c18d916d140633141808a8901aa083c10882730c16054c19690251bf109ce0ed881f005e1d6442182e70e6a44748f98692822b17e43ad806d1506029c54686c10afa24cc0ce8cbd14be109c2ac85630b2e03544f4870306620454326864f1eaa1e92123c0a7151a01b403c83a51b5229c4499839f03b6287426f831b1dba10dc2a8407984e62a1403c841100da2a0c0538a8d0b0e1aec4998b3d03d6091c43583430a75091e35d8b3d03d2104412386bb167a078c0f58bf10822161c237846b097e10ac2f2853e833b10442c386bb0a263ea480c81e903d6) (q (ReplayFast.packedGroup 6 0xee0238009005e1fd453f8fe9005200dc3998007076a36645628a590656055c00983b7008e00bc3fa8ac5145629647f488a50052429c1dc8427023e0c0c593800f215607f407384df21360c745084037801200a47f483b50e3e00dc004802f0fea28ac0238009005e1fd456289d7114a2aa40148fe91fc60edc1dc83a5001e296426f832115ee047c0e586831ec20c0c06a809514fe039c01d80830b2a22b46808214812b011c01787f500523fa43d0885711fe1a3a01dc047158a1a0c4a7840b085d00de00480291fd20ed40238009005e1fd456280291fd228ac01b83a514b20c8401d8a11174e21ba01dc047001200bc3fa8fe915521c7c56282310daa1a0c34786e9089100de004802f0fea2aa40238009005e1fd45628ab30d7628ac66681570e3e004c4a780291fd20e9452c8321023e084410786850d060c0c7c380d5076e0ee400784df006e29fc07380e5022900de0ab894f209a02ac2bf4013808e002401787f5158a00a47f483b514560e9452c832100260e041b3803b1261004e0238009005e1fd40148fe9076a28ac56283a514b20c8459d801904fa133c27c818d179a004c0038ba703a5004e02384f100123fa401483a512b205b40b8802f0fea2b1452c83210e3e2aa465c8013006e1ef407d8ab30d761a1401dc30103b2374a01bc04709be002401787f5158a253c7f487c719a625145668a7f1566406472e842e802720dc33b400980b2473c01b814f0026034413e80090e3a2f3465684ad03b647741e1400980b2473c01b801301a209f400485bb012a1c6a004c04700b2473c01b814f0bea229405d85ad002603443f980090076043c05091b9001e36740ec8e628013053c0648009014d02ee01b81dd00b2473c0a7801301a2029c38790710b7d029e7e08fc5001d02860239148812b011c0a38059239e00dc0a785f50eb2004c06881dd223e1fcc1528387014e2b8c0fe82250d15004e0238059239e00dc0a781490b5a12bc1b0803b002601b45648441014216fc05d87590bea229408784b90e420254341876908021e1433540bba5323b1a050c04700b2004c03685ad239e00dc1b0803b088212bc0a485b918f23334087920104f60f7438e8ab50eb2025638f84af05d601d434f84d91a09004e02385ad00b2473c01b8361007612bc00c814f02921fcc56281dd084231e438f8ccd114a275c341840107fe36442138013197a09ec1ee8ab280772aa43f98754806f016401b80950fe601b425785c70b962d848e781b9033e1c7413d815120a6004a01bc04700b2473c154803716ee0d941c08275106645a4050800f16da2b2c05d87f3070e00ea050c19f0336172494787088077011c02c91cf006e0d9413a8381106645a442f85cb16ee1fcc03680c9021e296c555879b0afa14ec20884130a7a1cac05e87090336003c26f84ad06be3a5201bc059239e0aa401d87f3052e01b41b380a1039a0e740bc8395006d028602c91cf055200ec3f9829711ee02842109263121601643f98a5b006e097c03a8175071d097e13a82a70e2d028602c803b0fe6473c154829704be01b41b380a11b4e0bdc13a80bd0e321c2425680d50336003c1d88cc5006d0a5e02c838684bf016401d87f300da0e1c8e1403b80760aa402c91cf070a40e42538b3b052e0bbc12f403b855201648e7830b07620e7401d870902ea399c1ae83b3077900ee0238059239e0aa41ce83b1158a494c01d80fd13ee003c53f92630af202ea1cecb3b095a4772185c04714b22b141b382a900b2473c515830b071e07340bc8395901601648e7911911450e3e60b8708861705d4733835d0e2d0aa60238059239e0aa425687130e1e0d9488481db0e7e06e41b3800f0766449c2e181790142484c1858d290e110c2e0238059239e479c18587f301921f7a185c04703fa449c7a542a98372172204ac4af16c2171c04a82ef05524a62177c047158a45a42be8a9c8553140c0cf82ee83bb01648e781490b7607740688361055235dc57f42a980b2473c0ee80d1029e0aa4177c2c700250bae34184010b210aa60238059239e07740688361158a053c2fa89d7155216ec0a48501061507762dd8059239e053c0a48ac904fa2cec38d85f509b6051c560807515520a948f381fd00d211f46818ab28177025402c91cf017603442dd8b3a8177011c02c91cf012a172c56281dd02f217a40bb8b7707022a7405d82eb001e010c52c8b6d24a6437c62589f683bb01648e781dd04fa255a0eec0950b9607742568b6d0b9229fc2fc82a9187a1c220eec059239e003c13d8b1316ed025602c91cf095e02540a4814f03ba011c02c91cf012a0d842dc82ef095e172c56289d7071e45a429d84010d1e16446378ab2871f016453f90df0a8e109c5fa8986812b0bbc5b0819f16c200641c7929922d20254310438f8c620b1c90042ef895e006402c91cf05de097c5b086330a6a09ec1d880a70e390bbe2578059239e05240a7836103ba0bba1b0c14f029212bc0049015228e01d420d800e85df011c5608059095e473c5648ac51552275c177830b930e100426b868300ea1c7c18542ef884e114465e8ab284bf097c175c04701aa01648e78ac503b612b45b685c924ae29fa12fc25f05d602f47be42eb8e1201648e7825f03b602565b08059012a187c7df814723690aa60238ac51a1a29fa12fc04700b2) (ReplayFast.packedGroup 6 0xc4c6d8804b00b2294436084271f92034c05781ed145e294c1c784010a7e02f4178812d0d0e494c52781f104310e3e2ce804b0912147448440af808a09ec6d8805914a20cc44f18a550b3a109c7e486c1015e293c0698649124e001c0f6865f100228bc1da8a5b14a61fe41ce83ff0802469c0df405b80b60e3a1c3c605070d004e5e68012884316b42f940158b5a005220dc5ad096100be2e3802e8833170c01740d181a200ba207c5ed005d050e0a1802e82930524017414f829e00ba1f8c5eb005d0f86319802e87bb188c01743db8c3e00ba1e1c61d005d0efe2f3802e877b12b401743b78c5e00ba1cec4af005d0e56253802e871f130421143878eb612ea127c24f05ed03b637880ec870b01c4494437d9af205d21b7cbe301f502ae0558028804300842f2409b8746026a1b0c8450d2d044637d811086bf1bc423a4025804a15fa187c59d061d0d6e37883da81132114044427d8b1e39ba045c27d01150c765e18b52862311340ba414b829605e2185c82d0e790c1e220806c85c716840bc403d814e00f215ccb1b02c9034e069818c853b4a8c08a428596121a22129d24702d9087624180fa835f438c0364191a38601b2093cd9f00d903ce0c8837c81e31bd40e640af88323be2035c27b1b620cc44f1821d0096016418983bb23860ae4131828506bd016619889e3008a36c413d831300b201ac52340598096167436e805880d70c4c13d8db10662278c427827b1b62011452983130662278c5b9845f00d608840578a2f07622d9c23487a319f63b542278b3b24a502be1aa80f080d70ed451787f714a6036452c40598442012c12940459b6209ec189832b066229344f1804514a201640338a470b0e2dcc0e38b73149208845298b6701aa03cc8358bb10a9d019e02586f10539016613d8db106560114528830714a50116195804500b22924195833113c602bc6d8405980ce0cac5268059179e291a022c32b00b21a6c19889e31b6209ec08c804509fe116c08083b106de0c2a022c045065636c413d812714b21e248e1806b020307b4517406b94a61cd47e987f9005e1084588810100d5049e400800680cf001c02c869b0bf20cac0e3827b0662278c07b8db10ac604640228a4d0f12470c2ff8a53005e1cd414285bf162217ac171880f193901161958a4d00b2291c2c386c70d360cc44f18db1046209ec52a851300ce03dc09385f90ac6109c08c846d008a21b444f83110cb6060c0a981ae8623172c05681678b7e00ba093c27b06560cc44f18059148e295403380f7149a144c2c386c70d3636c41898309190e06842e58167084e0464236804118c6049c2a98d23015a07162e0802e82cf0cac02c8a4714aa36c4198806713c602be13d83610615019e52686c71492071c67f8ba31d060c243af875d03020c1202cc69b06560cc44f18db104f6174c52481c700b20a1438086fb005e29545278555149a249c056835a80b336c413d832b0662278c2e98385062207f41958db104f60cc44f185d31492012c5268067070e296c02c80af015a11ca033c0671b6209ec28f832b0662278c2e98a490096071c5668313012629342a3842709161004677853f0b9602b405e802f024e07140b3926314a502460538a5280cf0c446d8827b043a019c195833113c6174c0e3869b01220c721c3ca550d821a6c70b86a0863b09ec05283b31846470a048c27b0656024418e87f7076628ba188c32b0662278c189827b1b620c442e98385959a03540e3854b1491094e3788b67053a094c383436f833e13fc03343619b6209ec10e80f70ac63aa429a91c306bf1fe401740a18b9200ba048c32b01220284529409184f60cac04891c30ff200bc3fd8a2f14a61cd47e58966853b0884406829d1f4d0d7675685b1043a0c2a18ec42d02e10c5e2b184f31796115a185c0f706820c42177c17503720454361816c808f011c34642eb808e0c5a15fc04710910aa6023868a854b011c31c4027808e009a09ac047026904e60238138807b011c01e42a3808e128a150c04705410946023825084d3011c1344299808e110a14bc04708f50a1602385e084f7011c893425f808e4582111c04722190846023913a83bb011c75541d9808e168a0e6c047141d06e60238a9a831b011c52b4185808e21520bcc047145105d60238abe82e3011c562416d808e29aa0b2c04714f9054602385a8828f011c2d54137808e27d208ac0471561043e023870481f7011c55340c9808e1c32061c0470e1502ee0238ace8157011c13485d323ed029e00380a18e6a20ac0508771162e0a141b740a1800e0fe441b820302c9027e02c8cd3033e18ac03482bf03a60f741fe84ce812b1f74003403b8de2088a014c047159500260658034800f001c3f7805921a5001e0048fe900520a8c00340378422083c01b8299087208fc12188e10a2a1e942928137018602ca01bc1550c35004e04f8716800f001c004802f0fea00a47f487170e2a09ec01b8a5900760ed451580130772003c27c8c170ac5004e0238009005e1fd401b8a59158a3fa401483b514560c84003871700261c54045827b0772003c25584a1030a0c0c8bf80d5019e1c2201dc0091fd200a4003871704f611e4315871509f60ee43104037801216da003c0091fd200a41d280091fd200bc3fa8037000e004c01483b500760ee41db9063214d))) (q (q (ReplayFast.packedGroup 6 0xe040bd80cf073a00ba0d0ccf9108a040c1c284d500e903d607a8597193505c617082a7253904c63f9817082230c6c00b40c1877a059a04ac3910dcd005e04a8016811b0ef41ed8166802f05e48d0827b034207040988aeb018206bc088801704a6087436982eb000e211494e82c905c20b6c67c88190e3e1ebc283808d0cee003c3fc83da8343001c00b8253143e08740bc88010b0e247c09f40c184f60e94060413184f605e48d0831302220bac173813123c6001a0a0c39502cd04c610e81790b96005c7ea8252825f21345af839107122df43dc852722b241d42c183d68223001c13d8389018328543fe87fb0efd024e097824b0ce901a63fd8a14802f05e40a08aeb2342005c50f8069035e0bac0258093034204c4091859714461b043ad80c108021a7c2138111091103060bc91a105d604c40918a23002e287c0a08aeb04f6024c0da81bb00d206bc3ad80c1043a1b042be866d0d0d04468d085970a0e15f45cb855881831b048d0859705d6012c13d83130df6044477c80c1084e003c16d8ba504c504c60bc91a1002e1e3413d8093036a05045758069035e0bac0238fdb03b1024e0bc814115d6005c03481af0126288c3ad82c5026205e48d082eb009609ec189859704cb273c64d409382f2468400b82eb02462b3404984270091024e03481792342005c1758123159a050450f81af05721bc4025831301260b8c7ee413182f205048d08017143e01a40d782eb00960c4c2be826502621bc409182b90092024c7ee842705c7122c06a84011d9e347a098c06902f2468400b82eb02822bac0d7821d00960c4c5118c7d0eae1d6c65e840f084e04c4162c78d103d04c62cb81311a4600bc1cb8c190911099603481af0fe64272104c3bd0e2907463608f40828305e48d082eb04120c4c13d81410e8a001a0a0c22f0e020ccc02582e704ca07440a087d0841309ec1758179234208bc189870100960b9c1048e50845f0ccc38082e7058a08bc3bc835e84130ccc02582e70e0209940e88b630283147c1af916280d305e48d082eb04f605041738701066620e41d78bc700d105060038179234205040d08aeb002e287c3ee821d05c605840bc827b0afa173432a81210bf20bc416a8a22828305e400b8a1f02c2050405e80348283005c50f817905d60c4c6a28d1f0b2e03544dd82b8802f05e48d08209002d040e4228cf90cf5005e2ce831305d6012c13d81c102622efc0cd8fef0246288c18481031686122400b81af0c4a16c41c9806905b62114857814082070bac13d83130a461474007810305b606bc034814184c6096c4bb8393108a050200bc59d009619cc247848902ee1bec00b8bd286130bac025859d062609ec0e08bbf03363fbc0918a23088e155c007806902060b6c0d7826308ee0e4c422867884134684175827b24de082435f833285e3468415c859705d6012c22f891f062615f42aa842d0612196c27185110a7a0334178859f00c61a1c3ce88d3081610ec34f43098afa46841898308885b15f432a830983422c2c09842bd90860b9c7a6874b16fa2d7c37341d981de288a0ccc149005d000e18d800282573c8430285710db2144c741830917823e942a581810bba1f2c182409385d646843248507183204ac049852f0a62134c02581d9033210b20ecd1a10ae2150c21c90b7086d04ae3248c190a0e2bac8d083130a8610bc15e84f508820764129853309a632340b081c5035e348c302812b0611110615e84f50a0e192460c842f05d646842b8804b08730c4c6468161035e181448c86590b9606848cb81c4857b141c3248c19085e0bac8d080450626150c2978531001e188403984d300960b6c15e8e51090a04b46918437991a071215ec649008a0bac00782db234214c40258dc718320c4c37d8263058a0af438c8046885f15c42a1864901aa0c6c3c6854a885b3234017432f865e03c2211c3bf02cd0ba60688418853f14a43e987cd053e1c04174441b908214a483a43ff829e0f7420c42e5908a0e2440c8cf905ca353c0ed43fd8aca2fac1284319863204da1f0c3fd1d0d07e60508419099a07e21a7c40f069d057e6f1855d0ed6057a1ddc4bf098a24621c7c5170ca50d3e1f88074869b210c17383a109dd0c2e065832911ce31d211fc843225108a60a3855884330f841db800e841b210c1b941f18356069c0c940a5814a1e2c7de409f8f0220b4849809e80330d3c11487170e3a00643a084fb083502be270843d119a234c46b889101d2396424c85b4812310ec46688d30582083411f406b8f4e12fc3d64059808a09ec6d8833113c602bc022827b1b620164528833113c601ac2a18091148e1c04025859d0a523f844f1820909f214042a180d313c616740f8854d14a6035444d81bd1aed0246022833113c601ac13d831b03ba01645288db103e2024452d85750d8e2fbc6528fa503121a8c37986c9000215220f8c4271f9208243e28a4880d70cc44f18db104f6011403580af86ba2922035c04504f60cc402c8a5100d6291c0578a550d820eec8928a5a815f295436089e3069a29245d187590eb6296c185800680d70cc44f18db104f601640228313015e01ac0f8834d149107c62ce804b0dba003c2a181f10802034c66f89250a7d07c628e84910df607c452d83b5020107c65288a4f197a2952057ca5504f6011419889e30b3a) (ReplayFast.packedGroup 6 0xe340a488b88023004452387dd14aa19244008a4f0047160436c80228117197c15c40698f0a1e0c034823680471fe4011406987ba003a008c7dd03b201a400887fb103e28e43fc85f9077e096c045836e80230764126806905460b843fd881f0ff200442fc83bf011707bc20c80c1072a0e74045814901a240dc57986ff17990b86324880101721fe432f8023125629747bb891d05720cac7b442b98ab6129439280f587361eb2011c65f08223f545f88fa9234e178c392802301e9096e1df82371236096a11bc7850f06033e007814f083101a612681d90eb201a406782e1046e0ae2170c335066e0c8450389ed06ba288215cc24d03b201a40678a6305e21d640e9893b123606f41a883251f6e0812067c759019e08de11b81d284e31e7c5f842618a4a0982137c4131d5d098628a84a50f5d033e3b0876305e2090c324880104c20cac15180cf04dd09863ac891b0ff206f2067c8e30b0210441388b4706a2469c10285251f0e3862034c1d9049a0a8c0348759019e074e3fd8010819f1fe413040698c922004067806903a6467a034c06904fe44d20e9c0b90ec61d8417881d304df1fec51841d383a60c8403440cf8eb209bc53a8a210ff2246c1df8265071a0c7c06789ec84df1d6413787f902fa246c12d826507b60e340a48eff001d09fe30a894884df02e43b187610c920bc4121827f125628641908f690cbe09ba13fc0171002074e13f8bc11ed2074a13fc41111c6090c497827106a2469c116427188223f5432f91a70bc509be29282051f0e2bda132caf30571098648d825b07ba0f6c47c41bd8786096a067c1bd019d096e1df8423072a0e7481b807505d205241c0424d8fba29a42c089470c9220041518aa508221fe47ea865f1f520df48d3829108e108de0be87f907860efc0f7841901820e540a4800f15e6461403a421b9f3234dc0c541818c22060462141d983b21a220f7c3c3084507668898ab714ce1b645298abd12861924400832503a71fe416141c58246282a0ddc1d30f02086c06486aa835f1954329815d0a2207c2017c395002600ba033c34100cd065e11b8a5282ef0cac02c41058c4e0412021c7fd0021005603a9037002a0f0c02184b302cd026e72e80ae802b09c4282809b002905a62fa8d77201612ac137800e826317ec2ff8a808223107c55541058d9e157207ac23511c9011e17387d7193a134c0cf81970389005e088827b002e011c028800681db0e7438a407190860f648ac83c5103212a483a4033836a03d200bc007002e0444098827b00e22d7c0198819105e06bc02387f904c2084406780dd80ea01ce13a80ec806701c413d82eb002e04c401981110626037403981ae81bb2d7c0878161105e1084373806f037605dc16d83af1a8a347c00783a50b2e041413f858d0d1101ce3fc827b05d601c4207807505c2206c0398b5f002e04c4019810f00960444189804703de0374108811d82d203b62c681da81bb08244ad80ec80e70444400902880e31f7400b811100660bac038812302ca09ec098810f054a1bc40ec80730372012c1898e5107da011c06e807305de0e5408e40718222093413d81d9105e06bc00b82eb0066012c098831304b61fe41328071082e132c24082610d123fbc64d82111fa63472132c82f0d120e545ad426187ca09ea038c07107ca09820b4c1691de509862cb804b04c9096e3ee827b03b201cc17580170066012c18983e31ca1093640781d9849a0fc412d811103b1096e13d83a50ff206ba126c27b026220641c4807300e20bac00b803300960c4c12684cb0612011c1ba871b1f2605a4597826104b612041f48d448613044417580170262012c18986f1023a1a22126c131049a1374088827b10320e2403c80470ffa0e52126c27b05d6005c0988033021e306428c824d036a003c8a38046849b00cc13d82eb002e04c40878c1900e60c4c126804710320e24039807100960dd438d8f9302d22cbc3da8260849b09ec1758017026200cc0878c1910320e2402583130de2011c08ec3750e360474130410f908a0b8c3dc86690a462d7a019c111000e00cc08781b9035e044413d82eb002e04c412682e2821f00cc0d7811102ea05b40a28111021e00cc0d7813104f6011c0bd82ef86121e0c0ed425d8bb6175c1c182351181043e0888033035e001c13d810f049b0e240bd410f806606bc088817b022205d413d82eb002e04c400382e3006606bc08a875b06261f74087868903b616340b4897304ba0b24177403382c204440038175006606e42e6816d0af6200461a902a806704c413d811102da005c17587dd05c6102414b87b9022a00cc12692a102c90c6e23c86ed1eb50c662c982a686131c541de81da85e31d8c36842098f06082215cc2b90e290b8e422929d10320b8467c42c58e2a075c15cc39500e90a9e2d884248027053c2fa8012845f08bc04e4287908a0efc40c41318262005a04ac2e716fa210c04a4263814e1a2200bc01723420c62129c62506fd06860e0859302e21d0c0d0424b817e0454143868881bb17342b3854b0a7a035406e4131822209ec098821d82c20e940ecc7fd00f1024e0e0884515e60074373881317b20b6c2d8809282e307040b8874e82f71fec03c413184f604440d781310ff61fe4344807915e600740dd840f019d05c642281710ea6135408140cf8292)) (q (ReplayFast.packedGroup 6 0x34002806d15562b0c3668a810ad6296c0088649006e022c1f5802d0e4a1c8c07a81811e1e284c09e8b4f1569060627084e31db904f60368a5b00ce044613089f881eb2914036856b14b6254c5168f69063e081444e82d9180d022e01d80051556003401b8a4500da2b0c3668a810ad6296c4a9801108be1924400808b02fa3da407a8a1301de2ad415492310dc60da43fe8bfb0cbe072a07ac6cd1a020b4c0c3408b80da1b342b5895308be1924707808a806f01b45618a810ad6296c0088c3101ea00da030c24301a601840ec40f58c92291407a8ab500da1b34540856b12a620047b486e306d21ff432f8471049d03d63ac87e70e8d00de036856b14b6254c5168f6902223e6469b86e301a500360028191000a01b45558ac30d9a2a042b58a5b12a600ec008845f0c92060c01b8a2d027a2ad41548b4f0aaa003450982d31ed203d2006c06d0d9a2a042b58555169e28b41aa895308be192440082310312060432f836b040a079c45488850426184433f800d188627e405e80d50b3a0d045c24189859624841bc80f483033da4069413d80da2b0c366856b14b6254c008845f0c9201a40c4826f027a0ae426f83eb0e3e38d44b3413d80da05f40c080ef246d00de008803b000a296c5618aab030601b43668a810ad6254c22f8649027a2ad4154869f02aa2d3c167865f1f3200dc2b9413d86aa01b456186cd0ad6296c4a9801108be1924034894b04de062415c860d07d600b476e852501ca139c2198893056a04f40f1800d0f1e16d20c4c06900da17540668f7283070d540368a810ad6117c4008c31030628b40c48ab50ebe01b43668a810ad630c44a986a506d6197c06981e7110a18440c08c430f3e038c22a41898eb201b4366869b00d21f9c50982d30302388c2ca418183020f420c1c06d0d9a15ac4a9864903062ad43af865f1f32090c1b581d883071a6c034894b0b2a0acc79440c78de212da002c1d3000a0594063818280b30634194827b03ba016409b41878e4a03d20c1c0fb02ea06345a9803b00221fe403480bb022a060c19481dd026e0734819801100761fe4189827b0b3a012c36e818703ba24740c44187877e0aac0c391b68313155418a808301a622b41bc80cd05f6078c1098d02830f17e4060800e83071fe4034811520662d4c3fc8069022a117c324891d0aaa383406982cb01eb01ac07a40d384ee090c1028525082630da063c00502ea00ec3ad81b10229016603381cc800b0d5401d8649100200144938a55149e292406986cd0ff201a452880590aaa025c1b5865f03c611c40f040058076200412281bf000a24ec53a856b02ee1fe448e806901762a841b590330ab601f4800850c80fb130c262853a800b06fc122803b0022117c32486cd04e224bc0bb87f91c1a01a453b869f000a13ac40f4005a16a1b3434f80c700fa207c0c381890306331446883d108aa0b4c29288a71196084c002843a818f0a648db80c70c2e23a4292429987ce207a138c6cd0ad6247432f81771782004422f86490ad61b347068f75057106fe122803b00221d6c0df81b1154106fe3b0875b08be192440086cd0ff220740348a77127e0a742b58f690d4a3b7432f81bf040e102c7c74245807619244008947154a29ec0bb87f900d202ec0fb41c987b6003a0bfc5b11d4900ee02e8abd002200ec2c781c9048a1a245298177156e2a8c5568cbd02fe109c51282611f9227c2130c58506150916008803b0392163c22f8ab70d1204a411891430176150c5518aad02ee2bdc85a81e3018e1a0c65e85bd02fe102c21d8213115e234a0e4c58f0896028c15f868914a636c455b8aa314160b4c0f4856f048a07f402086b50eb23c3c283848908021a1a094c68902132a8c7a88a0a8147112c2c78ea50f7e1bc431485b10696157c6bd80fd122900ee53c8abd10021924008824d0d1205dc529845f0ad62f0455b8aa30d9a1c8c01d8109155a450c819891d057100ee3448bc10ad60d54008845f0c92200436687250e4604243fc830b08e206fc4f881e11ee6093c200859d039202f41b3816f14161bc4033804b061e243401d848d0f2a028c2228128849b1a2455e8a79156e2a8c3668bc10ad605dc35287f90cbe0dac3428683046b11c41ac41d991ba0982008c7dd049a004407d829902ea01b40ec8235022a1fe43fd807904e20b0e1df81ef07861064060839d029e003c06882c7229d09c638f8c36846b004403681d303b20934008823504b71fe4036424d802205b40b280fb02ea01b412688cf0229093600881d900da06c410841cb804211c429e41b18ff201a61df806880231f74008402b93b610c42d940118c9200440158a4500be29bc2c091a70ffa2aac5618a6f0db2254c40082c282230c8469b8f990b2900ae008805f15860764138802b00be2aac537824d036100ae5558ac314de160436c8ab502221a7c01587250e463ea421581cb0042389a126c581046a09bc126803913f23ea41ae8f10849b1b642c091a71c4e150c52d8953145a0c843708f5d045a00e444480eb1f520bcc39642358786096a0d8c27100be2aac537858114b6254c3248a810a7e3f548d389db0b962ad4034826f03221a9478c823511423ea417983cd030206c2034c06904990b8601c89f884e329bc555858114b6389c0c882711f520bcc1e5424d9236096c13283dd07b6) (ReplayFast.packedGroup 6 0x13b410d40a9800a3c1c0134015802a1a22051cf0303ce175c74240158fba005203ec005152d007e2be8a4c802b294c0028045000a009c00a914301762d7455b801f0a862a5c2be8aa3155a1a7c7048e0d033a142c46691711ef2182c252841d07a2193429d401f800a009c00a8ab701762d745668a9714f22a8c55686051e060e1a00ac05d0fba00541aa80051002011400f8a9700fa172c551857d14a62adc391894304c227c421f813f049e299c0b781c480fb20040028015030a01f400f8045152e20641b38aa314a62ea42be826113e20bd409f81e9038a299a03ec015000a200438f801f8252007c134812323ed007e5518a5304622adc3668f49152e04fc21a8a67024627c200ac015000a1fe401340158fba0014400801f0b96103c1f8807505062a8c56680270d36005454b8a7900fa33bc48c8bc116321814208840b0302079c4628edc802b0054529401f800a0614400801f10320d9c5518acd008a294c0138ba90d36005454b8a791c223f7458c811101462adc29281971112031407440a38c0a2ea40438f2911e203940f481e307f5007e00288010e3e294c5518015804e0114566801f025208c400a845f049a019c089843513e100561518a791e92005200fcacd002e294c5518a79049a2adc6da8b190d4a1b341f58a250f560f0200acacd152e0a8c5338ab71b6a2c6463286050ad9001600f806d02f6001400f806d01ea1cd400a88412212061c40c90370a4e03cc0b280a90ad2028c0c9816c81e7210440c90370a4e16c475680f30ced061e00280f50e6a06c2054c1650e6a44240c380a9022a0634420881906ce40dc293818f053e17d40c8859d08c5064676c8136831f0f3c0b640f58d12007e00a87dd031e2aac52d801f0ad6161407a8a8113f229141ae8746803f007c0c780050fba2aac183819114b6254c39a88410f3620040df8a451c1e0ab40db807d0a5506fe002801f031e06443ee8aab060e296c4a9873510821e6c400818704de022c0db81bd855a14aa0dbc6850d06167c24e85cb1f020bda07ac005003e1cd407a81b199f2205c0d1c27505ad03d639a91090aca210407a41938bea0a7a0c7c00501a2007a088c0cb1df6101417e40f5903240dc1c685271e1a19ec33881b70b6217d414f80b8803f2af43ee801e818730cc40c401f8ff2007a045c5d51209007e00a800510820efc00f83c308323ab493486770a4e01741df88410076487a00fc05d077e001407a8841100200ec40c90370116030c00f8a528187030c337408b877e210401d8819206e149c045811107b6106c007401f8a4e063c3b6879b003d063e380869d02221f3416e83db0f31007e324801e8313063c51e413d94621acc4f040f5800a005402e87f910820efc0458293122600ec40c838b206e149c0ea403b81160efc5be881502922ddc0e48418802b001400a806d007603460c481d2815302a40e9403b8d120056002803b002a1f740688a5b145a1cd488485b1182e2e042ae805f0b260b82068c0050076034400280150e6a21043b780a90e2e1f740b5826d0dd6074c3a88aaa802b017455e800500760054068c7f910820efc1e181ef0832499408c817f0ac6164c085401580761fe40028841077e0f0c045841919aa052406880150a4e19c433b8593038500ee3ee803b002e192409e81d314b62aac5408a2d1f6e3d74183856b0cbe03d209ec0050076005c09e81870346254c5558a81145a2ad4183856b12962c0c32f8b4f06d640940c941a3800a00ec0c4c7f9030f1cd442083bf005e487a09ec005007602a40e98a5b007a2aac3a38a4481531dbc39a88411c6a075c67c8819206e149c1a986eb0dbd00ee3ee8abd00ba294c05480170ff2001401d879b0c92200409e902d15462d740fb8a78827b001438085291082022c6b141118ce219dc93584188153074c01d80050dd214a4420825904ae003c3fc808a8147159412f81b7033e32c2045c3bf07fd00ee55e80171002192452980050f36007e3fc8b5114ce2a8c53c86d303ed00163ee800500da007c0bd402d83a601b200fc005027a01b2002c1770009004604581d2800b004452d803b000a1fec0458a2e8023004401d80050306163c00f80a3015200b455a81110d3e109c08d817f8786156208dc7fd14890446051801100760014054801f148a163c3ac87fd077e0f0c0f784190dee03046f1855d073a49a407e86370ce900b60bf802d0f0a16c2054c011000a007c0518a45145a0c0c06a87fd07862e02051c01f03a500b60bf84871165007e008803b000a060c0c38649005a04f44a98aab01462ad4054801f0d3e109c7e489f90b0a0984634826f0b7a1e942ea82b0803f2ad45558953005a0d540c1845f0c9220043ae875f0d4a3834030801f14260b4c2e285cf0796032c0b7401f84620d744fc85850346032c08d826f003d02a609e80a3156a001400881830b1e28b4054869f084e320c18140a9827a2aac00880050306061c0518ab5145a05544a9845f0c921d74706806102661cb408f830307a20a2c10780e10f3e009480c40a3827a2aac008803b000a060c0c3844b0146284c0f4856f03fa1ad43ac80a918721b2c088417f889639dc0bf4187958604f40e941838b1e1adc05d844b069104f6002803b01171fe4016403783d21b5a016c1bd0e860b0a006c3d1201a0f32002c0050322)))) (q (q (ReplayFast.packedGroup 6 0x15f40658e27086900563fc8014804f17342be8057071d00565298aa3000a00540138a970afa3c0c001879b00fa20044a18aad0d7602a432f813f055a299c2958d6b141610d42e989f08153001400a802700061e6c54b8aad236e1aec4a1857d1e06200453c8b6b050236d4156852b120e038c06b407d80ba217c2be8f0312862a8c1428a25155a36d440f86e311e21d948b6822b0151009e5298aa3002a01f40728003000a1fec0748a3d031e009a074c57d002a3c0c001879b10022f1453c805d0a8e36d4213813f055a299c29586e91ea2282c11085a681cb03942be80030f3620047818943050a289440f87591b6a0ab4180813f0a5607f45338f5120ae282a072c69b00061e6c2be8a79050a28942a380e9103d00565298aa3000a000c3cd807d002a01143028801103a250c55686bb01c902a60f888bd00190056551801500fa17e40018005100201142be87fb01520c745128303027e035453387ed026902a651e8027848e04d41d880ff0526003c7238453045100568ad807c80071f7400280270ff203cc0018005004e05ec0548015000a06140648111206e03d420781990e1e2062088c741072a03f41db91da81eb40dc00a8af301e903f61f8814081e7000c054811501f605d400281b9031a2d4c0138165054a3cfc1c340a981e60014013881f002a000c00281b9030a009c2fc85ff0ff602a403c8237081e0fc4579903701eb068c03a40f3800a009c0c2801500061d64054c7f90ff601e448d812880d748fc0cc40038fba000c0028027100202ec0358927149a29545278e1714a2011440f80778aaa340c2be86090c161fec04b815303c6034c00582af237901ae00180bb000a009c400804516ba3c1c054807701e62a8440f857d02a618243058fb701ea0b2c331806b0a1903d613b80f50686053207ac8c9094a46cc1bb83d281e7200400280270006011478380bb015201dc40f8e0916ba03d203bcf0701762d745528aaf00ee150c40f80e58afa1a7c304865f027e10fc81282050a56233420e901880ef1af453d91b7206601da054c005004e005400180451e0e02ec3ac80a90eb62a8407e87f90ff6032451d40a9800a009c0018759002a011478380bb16ba2a9455787f90eca1d9c03b87fb019228fa03bc57d0d7a29ec5e78f031b6a409413980f280071f740548005004e200403b892714aa293c2be86cd0006039402281110ff604fc04b8a4703d242344ff4111838e207a072c00500ee0054013875901ca01dc52a8005004e1d6400180a9149e1b342be89271002071c5248547084e1ad411089ff008a1fec15b40038152001403b8a55149e00540138801142e000c3fc87fb145e011408880c90f0a1e0c0078219029e08dc05083f10e1e1c4c81b82d682231b34704857d124e071c52482411e7a1eac58c809703d60d5a001c077142e001400a80270eb2000c072c7fb145e1fe4064c91b04ca103c051c38d029210645bb8218800701dc52a8005004e1d8c3b080a9149e1b342be89270d3620040e38a490ff61eac79e8fdd1e42090c09580e500062c6404b8363045901de06480a9000a009c03b80a3022201140c38297057e42345a68ba71441063e1d88218830f24ec2be881f01ea175c0a6ce970a75044603b80a90192001401386cd16ae207c3668e09008a03d630586090afa054c07a40a3800a009c03b80a90192028c0028027008a2e4c40f86cd1c122f14305843f01eb12945a040a3a1a2207a03bc0a90afa032400280270eb201dc07a8045022224ec40e814d01460b441a2414d8ec61d8412181a719b20cfa088c7630ec215f408887250e461e7419f82f116ae0532088cf49022104a6132840f071a05240cc923f103103f65e287630ec215f440e81290e4a03f2094cbc5022320743b187610afa197c57b8f87030d01de0648005004e1d8c3b08759015215f4094811114420c847948fb7087e07f471f86b50546298c213851308ce11b419f840d00ed044600280270ec61d84054857d0d9a044448f80450d4a207432f818783e22e72088c7630ec20c8408887250e461e7c1e8831d03e104a60648005004e1d8c3b080a90afa04a45108a7506421eac7908f691f6e2322094cbc5000a009c3b18761015215f409487250e461e7419f82f1029b07c430141298d9a00140138761015215f434d8f490222286c024878d1e423c0c12a86a501461a0c4658dbe82231b347a487630ec215f41908233103a3c0c57b868306063e1c01280a301c2090a07ec7230f3a03ce0f88658819302a42be8aa5128e005400280271002032407981290222112c07e87850f061fe410c814d001d04a62be89470c7e207c06a813f0bf2390453440f3804e1af440f40c9815215f45528947002a001401388010eb2032407980fd022304fc53440fd9c7e2e1c2258227044a38a44f98cf70432158c87880ff01fa100c00740f3800a02a42be8759154a251c34d802710020c4407981fd05661ad471f842714d2336c27285a50a1e062c800860b1e0614aa079cf29144d03263ac80a90afa251c34d8005004e200435e8a7b01e603d406483bb0a8e3c0c02284270a561ad4148828d03fa088411e8a0c81eb1adc5c682be81931d642be8aa5128e1a6c6da854718623c0c21386b50d5607f41108a0d01920cd422f8e7b040a2334594843c81e7289c1888edd01d3) (q (ReplayFast.packedGroup 6 0x40158003000a00040018262800b05d40b081b90b9a03ec0c68b53011609bc6f680571c3614ec09b816d06c6001403381cd057e0b4c1cc886b00c9001607d836302f2027c043802506d201e40028685057e0dec34440058e3e1a243c0871704ce073c0fe82010d5a1bc40e640038056000401380030052007c05588210151000e0158045000205844008003168e022c0028a4d015a293c5288db51c3614ec35d859f06c6020a002c001004e00140b087fd076a28e2002c02b008a000c013800102c220040028001014e026a002c26f01162d1c17f80bb1e1617346f6827900ae386c29d83630816300c156824f0d0a14ac0ae816f0a8a282437780148007009c17f802b0002058434d8003149e2a4c01a80cb13da09e40028a75097a2082001c001004e00ac00180a70b5e0ed40c48a528007058434d82ff0ffa3c2c2e680350a760ed40528002804f00ac000816110020184013857d1e15009e053804502c20c7401380bb0116018c5278a9314422a9455085cd006a09e40ae8b031c3614ec11d827711321ff40ac80af11920cb40d7840706a2083c2fd80910d4502be1bb82f503be2c7416083f50b69018e04580bb04de018c52680ad006a14ec2cf849d010707b404c406384de022c05d8f0b055a173401a827900c6386c29d800b093a23cc20586850e5e05742a286a71446082c08f4027808a029c18e816101161ff478585cd1c3614ec0138a4f14aa0d8c3668096804f058478587fd0f021a6c053802714422a9451c8049010629d2024c5cd02ba14ec2fd90ab1ebe397406b81f2804f3c2c13c85cd0a76386c01a8ded0ffa022c34d831d04de04fc127840b06c60ab40f3820500c6008444488df11e6009c2a180eb0606289c45b8a1902de048c4fd4027919609bc2e6802702ba2bdc21e80af0091009e2e686bd14f6009c0c08652815f1c7c397871702ba099c121820b039d020e1dc815b08fd01860158323015e00ac000816100c22d1c0458f0b00ba17340418a53144a2a8c5568e1b0a7602ec55b8279013e09bc205815d0a8901860228b471e1601845128aa314f202c658180b0815f00ac191802b008a00040b08801015e1ff4785805d0b9a020c4a18aa3156e3f5429e8a67016e0334065853b0246093c209816f141502be34d802b008a00040b080619e1617344a18a53154629e47ea853d21b6386c2fd80cd0826102c1b18edd05ea0ddc646820703023e3a015c00102c201840158688813f07ac1bb80868057000401580d901370ed402e402b80020584030802b0aca0004416810521ee00ae000816100560186021882d11d500ae02e8001005620b43f48627013605dc0b08083093e02ec26f850116ba022c55b8a2515462ab4352830302aa034c06a80db0ac2164c4f8402b8136000432481610056080c02e402b81762d740458ab7144a2a8c53c8aad0056252c0aa8b4900c2294a04dc001013e085c02e408390561b6a017c16101f6015c0b6401594a229dc13c80058b9a14ec29e85fb215626ec64686611cba118405740038b9a28bc5198a3f04f217ec85589bb191a3d7c330809a8003000412d802f00060054002808323ee00a470287dd0156007c054c57d1526281401b8a94810700140008003002a200404187dd153e173429d80350116296c4a9879b15560c1c137849d037a1a12041c7f9000100be3ee800100060054002880104b6005c3cd87f912a6296c54f8aab03ca00d42e68307019a0314127853b06c60ddc209852b0d0900063ee800100da000c00a802f00ea05ea017c00100da05ec00180150e6a00bc00a80030e6a020c8848b7481071cd4009903722220032000c0150006000403a808314b61fec51740838006005400080750f360014400808312a62a7c55581e5148a0c1c02282ad1c1a0da417b80c508aa36d4295408380060054000807500fb1fec0b540758e6a004c03a802f87e200ba03ac3b1206e0d941d98275001e01d41de840f0331003607e8419081e01d2000c005000207942be8f0680030054001879b000a2004000895314b62a7c5558a2d060e0c840068ab500fa2914371808306d2197c12792230a564062041c1ab06da0f3203ec321060e254c400835502a6409443d865f0455003600a8003000a00f4072912e8003000c3cd8005100203a40008101008a0c7478387fb142a28e451d80a906020c0c59186bb0dc636d40a98b03041e0034295800b103e406422a85390eca0384193400181d20014022831d00061e6c4008355000229345278a510d76409404b865f02a6078c295800b203209749114001800a217c00a80030e6a004c0748045063a1e6c400800100fa288435d8db50dc6054c295859f0b9644245ba841880fb0054001873500261e6c0548b2306062c0c06a800d103e1d640768bcd0e1202f429e85cb05d200bc81b8b78801b1824305823b0106223c45e800d035a1934748853c80030c745508a231b6a02a4180830302a63edc102852b111622a447a8f5100fa03cc40f88f105da000410a40f38bf2182c20c8e911ef903a600280450006005440080e5063a1e6c78387fb142a28e4054813f1466381451840e5802a000c39a876f01da38d45e682c516ea103c17440e386ca103c1f8928481af175c21440a98c0a09fc40f8edd186234dc0fd818a8003000407540158fba1a2400a8abc80fb) (ReplayFast.packedGroup 6 0x10405d914300c300041e38801154601dc5564041802e09a4378844b026a035408580a108ca01044f880b7022d014e55b831d002e00041e38801144a27c44788f7f18ea06a4147825d03490136014803f802a005c18e8001078e20047ef87fb147228fc4f081730d9a025c01ccde9051e0972014c01500471fe4006c03900523f140118219033e18c4006891b04c9008e06080ce803f000400a8023009a0c7454b8147078e019c032803f00a6007c2fc806080cf2a5c6e48a6714f228943028f3d0255019600a8a9700ca00fe2e5803e80cb0c7454b801f00c217e420c810b026901865338ab7190e2a8c04289f0803f007c551405b8ab2157408c810b0141013600a8023009e013403e405382ce106408c9188809b00041c480390052206417783df07c60472006c06f0292066400683bd0c5900a601c800115e60e840148199077a003a01cc001081e0fc457980dc805700a412480c88047008c4f989eb028a2792011cded07aa00e200ac023002a15ac540858513f216045378565009a09f4153802b10264422015c001038200ac422867500860f0a026c0231579011600083470096043c049817080471f740118001073e01f2011c0450022008a015c001108a0164312845d052a19d2011c02b0176450c0118a2500a6282a022c02b0176005402d8045029601342b58a7710e62802015c0150aca00ac030825300c7016403e4061800200542b280b904be070403e800100b21e0c28e891b020500ae00a805b0aca1fe4015405ba1ee005202cc1db0001011600085650172097c025810f068e024a011c0150046074a015c001108a0efc0f783c302fe19c426483e08047159400083890b0a27c4000817105c500563ee8023008a018c5558059156a00040118ac312a6005402d8845078e200400b806104de010c3fe855501160e2411588c300560e0c22a8ec3049d016603180010046005402c826b059a335a02cc01500460164000804300ca33e4409807280cb018c00a802300b2000402d801701162aac1378a2d1586254c422880106aa0e2401488190e3e019450981e91d420bd470c816e80cb000407781a100be30244fc4063802a00440114061800221141df81ef078600dc20c8395073a3b5c08580b480b7060c151405980020efc0f783c3006e0e54752852d16be0fca013c0b71c4e299a011cabd1546009c05d8ab7228600543248801155a1a7c21387f900460f0c6a38a66804f009c551402b80020f1c40080c50d8a0bdc1478382804f074c00a87f900020e241e182871d4a1c7c00fcbf114cd005600a80bb004e007c5618a8115562ad40158045805e000402183bf004a00dc1d3800e8057254c51680170aaa0dac0aa8b4f01a6039c662401f804e005400f802a806f0efc046402b800200ac3fc919f077e0e241438af3029201aa015c001005602ec5ae83c7006e286c53b87f902aa1fec32f875b0aaa28cc5958389050e1c7c57981d102ae150201bc0bb16ba1fe4000864910021fec32f816b07120a1c38f8af30d061a140ab81eb046900ae05d801716ba19240008801154a2abc81287f903a60dac1c482870e3e1a0c2cf841308e1009e55e802700021fec1cf8a3c804f005455b8aa3002e289405d8b5d155a29e41b585552066055413f80d2802b00044228015004e2b0c5408abd005e00ac18981b30662088406389f9075206540e0824908d213fc2798ed50cee0a6c67c402b9556010c015402f873e0002015c0010d9a254c422864910020efc0348025148a00ac707873103d2173c6fa847121b600bc342402b8676088483d83a708d2065430980c0804f005400fc001073e074a00ac001078e200400b80150b960efc67c8283003e254c5408aab1ee6436c0668413049e08ac46187fd0705007e00a87f9077d005600b8001108a0054013802b003e28b45408aab060e00dc021838900522064077871f18c2284a01bc30712a6117c324880100d22914707802501de1cc40f485cf1bea3a84238820703c208044368e30804b0094000402f8e3e1a04061401f803e00ae0138001108a2a8c5128017063a01743668001078e20041aa838910321c7c53c865f012e0dac34181e303d6102c2bb402795862adc3fc802680530e8c000402780d24662012c3dd01fa106431d814315e5005600088450c922004151801512a62b0c5408aab00be29bc29d853f1e32058c062805b0d061c7c392881908e20e240214015802a007e3fc806903a5005655e8ab70c922004551802314cd001630081330ca9000e44580eb060500063ee80010056000c0028263037200a413480fb02ea005405d8115037215ec0b6802904d2063400f85d3006e073200fc1150af605b42b2816116a605e400b86890ffa01e40b087fd1c1a05542aa85cd003e034c16f85fd0eba195c01382f7018a1154391852511260092013c3c90f59009604382f703c6056401084950b69007e706816102fa1f0400f871f179a0c6c0af401f8d0a30dc22a849d01c204ec05940158af605b407d80590246073415f81e905f214dc3434005800600041318003000206340b080fb005606e40028175017600543fe83b500f1005608a85cd02f2005c706815516a6093c2cf85551c3614ec1b48525004a0d8c458820f1ff100160008003005606e40c68005002e077419480f1026e16bc033802e800b))) (q (q (ReplayFast.packedGroup 6 0xbc3fc8031807e00041a38095004e0b9c421800d0062086407e8b5f23c61b9c1f7834f036a01c40b485f501ee0c5c88e402f8036009c017803f157a006c0138009005e00fc0208b7d0e9a1fe41a780a300b9010600082e70e02210c04e82c709dd00fe000870110861cd404e8f4d0bea066c0cf8bca805f006c013802f007201b2017c011028e002401f87f90082000401783a7043215742ac811902ce02842078c7680830024000805b04320e8402e403f8022051c004801b0ff200c410c855d0ab2016c07f81190bea3cea018c73500021dd48a38d210f2d004600d80110002070404a83470b260d84775863a804f00c4000401180360044000808904a22a8c0008089004d004600d8001011201441fc80110073017c170402b80021cd417383a7075217d4007852122390026020801b0dd6000417388430012048c225802b05261f546bd85d08057066c0cf81348013010401c800100361bac01580bf1086002404a82bd041a348414980470ff22af2004d1f700020b9c375803f0056051c004802b00910026013800880931bac0fa88250432114409a810b03f10106000801b0dd6022401581f5176a16c400783fd0632009c551403f867612f40278bdc8073006c344802b8002210c3b7873506e5006e001801b005601b4008803380061a22015c0050d11006e00180010496000c00586888033000c036802f02f5002e001806d0ff200340bd40038fba000a004ca93001227b2001c00b00020eac0058003000a2adc00580030002102401540038032000c01940198016006c0008161078e1a6c05f82d5159a17e400c8109152e289453c8d671782054c55b85cd1376012439289388033000416a83ad105e05843c080f9003247a4007401b8016006c01ac3ab0001006e00d8033801600040b083a50ffa28fa00dc01b0057002c0018005000200861d2805c800b105400040038176002c0108b5d00060c8c0058021002e02ec5ae800302c2173401a853b0ffa2a8c00083c71002127404b4003802e00044178161078e00ac56683a500061ff451c40039bda1734137824f0006286c0208a22800717340ae8e1b1bda054c0028033024229dc285800280670c142ee815506e228ea015cbf3075a1be2010c00b1e16058200dc00b0002058420480bf05aa17e4785801500361bc47858a25159a29e48d2804b09ed006e047801b14cd005600082d5075a20bc3c082bb074a03e4378800f09fe06ec11c400b8fba002c55e800b15862aac366801512a600041e3880100560084509402b80162b0c5558015153e0794000803300560cf40838953078e00e401f8a6f0052031c5408ab502721c7c02085cb07520e9c00783bd0c820302020c6cd050215546da8b191c3614ec57a840b0c0e151201fc953100204fa01cc33d020e254c1e38057011617345378029018e2a040988ab50aaa2bd2015c01500162a7c4fc83310b162b0c0158aaa8067002c55e800b15862aac3668015002e254c00083c7100200cc50981ff056d00ce00a800b155600cc0f2803915861b345168017153e254c00083c710020d1c0068a451c1e04fc537804b007e2a0418682891b6a2ad4378821f0082013438f8209180a003c05e81b5192e347a026c3eb0d321e9a020c231059234ac72882830a8100fe55585970272301405e804b068e331c096403980162b0c3668015002e2a7c4a98001078e20040f2808b006a1734062853b06c61ff404b4033802a002c54f89f90b162b0c55580170057254c09c80cb010a3d52005c7dd001500860ff832f056d002e010800b0ff600bc51f40218042467c017800a80431fec0104029807e00cc1d381248043005400580210d9a00a40178001067a0f1c400892300720cbc0154039924600e43228a3b084e1d6c0ce8a3124fa00fe2cb8ad68073041c25e80c7146604ac5184029802a3c1a010c00b00421fec0178a38804300840058023805e0172010c0150016000401081ff073e0cbc6168c7513c1008600a86cd001600041e388011e0e00845ae80230ff6088c4f08a3b1bd2155412e4021867609a41cf80c70ff604f2005c07d001600a455b400b80522a8c014800b0d9a0d5400b801f96ae00041e3880121da025a005c029003e005c00a8355152e00043668b570ff215f41a38107078e200432f813f02a6025c53381e303d6012c00585cb04ba0bdc9118021007215f400a815303ce2354366800109360fdc213803f2286018440f403f8de22ffc10f84652406059a01cc07f010218241ab401f803e00fa015cc2d012d007e0158a25003e00ac5518a0b167e27c2015c01f00ce014c00a801f0082181401590d114022cfc4f3402b802a007c13480410672044c1aa8001078e200401589ed140e3a3401c8c748057005400f82bf04d20ce4089835500020f1c400806500a6005400f8269008217fc19c811306aa00ac0264053803e442c00a8269003e0ce415f811306aa00041e3880100ce014c034806513d901a679e8a01167e29d2033ca2113be1ae44fd4053802a007c15f826900821fe419c811300020d541e388010056014c0268065856e2772029caa10eb64982026cb3f00020f1c4008a09204a043412e8de880832a4c50f89eb167e281200fc04d21de013400a826906aa2a5c0298605156e29e400a8269002e01341aa8a9700a617e400f87f9063a) (ReplayFast.packedGroup 5 0x1fe40048001157a0e9402140098012000410e800900020034028800a801b1a24004c7dd000600240088161001a003c39a80010712004c071823e801b0034004801102c207fc55180090cce005c004801e8023000c0008011074a029c02e40119e160044000800d002e00241e388010ff22aac54089531426049c0f485cd21b60054209835501321a12008cf0b0afa00447858003004e1fe455e85cd1c0a46aa008cf0b0afa003400b8003004e0024816879b10022d743fc8aab14262ad4045826f1ad64094295400d80020e7c02e8001001a029c008839f002b1fe408d4011801a029c0048075001f07fc0b5400d806a0062004c7dd002a003c0008009001a00440108abc80230004044805107f2004401c4015801e0024006873700562af2004c00d001e002400a8a81014e29e200ac00f001a006c00a80250002008400d800f001a005455e80258002210c00480a7007a1cd454f8ab50b9a04c4883896f045e29ba00ac01b001a05843aa8a2d002e2af40b0800f153e254c036803d01621da2006c00f0012000440d801b001a00540448011004a05440148031005e29e2018c00105ce210c37582e500b2204c02a402f8c1e0a84268402980020e2401d8286804b003402e40118002210c0084015801e0094006800110860024877801514ee01643bc825900f50056000800f002a003401290ef155a1bac42f86051dba109c35583a3052500963fc800d0d36002440d800f00ba00a4380802514f100a600082e710860d345be881303322f240ed40258d362a5c3028e3a801b003c068800c8047016411f85210ee6328200ec0010e6a0efc14389d3004a0e442fa8264801b1fe4006807c8037008c007800100360ea42fa401b80561cd400082e710861f4c04e8d211e750056000800f00a21a22008c1c1025e1b92007c7dd0006003c008803500d900460018001001e0e7c0bd400f80061a240018001001e0874036400f9036000c00787f9001a0842007c009000603ec007801502f200440b2813704be037c7d1803700c50056001811502ca05d40b688cf00da00140dc82a5179d003e0018689001e0054005400f8002003c1ad8003001e1a24000816d04420cec204806d001205942b483a9032a11a401b84271a6900462ce8044801f000c344800100220d1c0e0884500360efc01b8025001e0b6c1f7801d2211006e00180010812096a008c003026e05e400b8009164e0592004c7dd0022000400d8843005e0254014803f001200c48fb8a9715462eb45ae8801027e299a01fc0310d1100a6014822e806300bc00880090036009c01f803100822a7c555805714dd010600d80090022)) (q (ReplayFast.packedGroup 1 0x2c000800d0006002401b8059000a00b2006c00900160004001800504b5002e01980018016002400e804300021cd4011400b80160024014805c8017) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h53 h58 h59 h61 h64 h95 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u31 := (R u95 Z1534 95)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4038,Z900,Z900⟩,Z1693,Z2386⟩,⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1839,Z2560⟩,⟨⟨Z521,Z3866,Z521,Z521⟩,(R (R (R (R Z1344 u25 25) u31 31) u59 59) u155 155),(R u71 Z2003 71),Z2692⟩,⟨⟨(R u7 Z691 7),Z3965,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1499 26),(R u42 Z2237 42),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u95 Z3246 95),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,Z4070,Z933,Z933⟩,(R Z1743 u106 106),Z2411⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4147,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z569,Z3910,Z569,Z569⟩,Z1382,Z2045,Z2764⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,(R u95 Z1562 95),Z2269,Z2869⟩⟩,⟨⟨⟨Z141,Z3304,Z141,Z141⟩,⟨(R Z975 u148 148),Z4087,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1773,Z2431⟩,⟨⟨(R u42 Z425 42),Z3602,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),Z2652⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,Z1409,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2787⟩,⟨⟨Z784,Z4001,Z784,Z784⟩,(R u95 Z1584 95),(R Z2324 u105 105),Z2900⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3321,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4105,Z1001,Z1001⟩,Z1800,Z2469⟩,⟨⟨Z486,Z3696,Z486,Z486⟩,Z1200,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u6 Z650 6),Z3945,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R Z2221 u123 123),Z2814⟩,⟨⟨Z852,Z4018,Z852,Z852⟩,(R u95 Z1621 95),(R u42 Z2348 42),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z4042,Z907,Z907⟩,Z1699,Z2390⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),(R Z4135 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z528,Z3872,Z528,Z528⟩,(R u95 Z1353 95),Z2016,Z2696⟩,⟨⟨(R u7 Z704 7),(R Z3969 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,Z2241,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3291,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,Z4074,Z945,Z945⟩,Z1748,Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1889,Z2639⟩,⟨⟨Z575,Z3914,Z575,Z575⟩,(R u26 Z1387 26),Z2054,Z2768⟩,⟨⟨Z752,Z3987,Z752,Z752⟩,(R u95 Z1566 95),(R Z2273 u106 106),(R Z2882 u184 184)⟩⟩,⟨⟨⟨Z164,Z3308,Z164,Z164⟩,⟨Z982,Z4092,Z982,Z982⟩,Z1778,Z2435⟩,⟨⟨(R u42 Z434 42),Z3641,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨Z616,Z3932,Z616,Z616⟩,Z1419,(R (R Z2192 u41 41) u171 171),Z2792⟩,⟨⟨Z792,(R Z4005 u53 53),Z792,Z792⟩,Z1601,(R (R Z2328 u105 105) u125 125),Z2904⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,Z4109,Z1005,Z1005⟩,(R Z1821 u164 164),Z2475⟩,⟨⟨Z495,Z3750,Z495,Z495⟩,Z1210,(R u7 Z1973 7),Z2679⟩,⟨⟨(R u70 Z664 70),Z3951,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1482 26),(R u42 Z2225 42),(R Z2829 u53 53)⟩,⟨⟨(R u26 Z860 26),Z4023,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1627,Z2359,(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4046,Z916,Z916⟩,(R u42 Z1707 42),Z2395⟩,⟨⟨(R u71 Z311 71),Z3430,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4139,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,(R u122 Z2582 122)⟩,⟨⟨Z534,Z3900,Z534,Z534⟩,(R (R Z1372 u89 89) u123 123),Z2025,Z2736⟩,⟨⟨(R u95 (R u71 Z720 71) 95),Z3973,(R u95 (R u71 Z720 71) 95),(R u95 (R u71 Z720 71) 95)⟩,Z1523,Z2255,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3295,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4078,Z951,Z951⟩,Z1754,Z2420⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z579,Z3920,Z579,Z579⟩,(R u26 Z1391 26),Z2062,(R Z2778 u53 53)⟩,⟨⟨Z761,Z3991,Z761,Z761⟩,(R u95 Z1571 95),(R u61 Z2284 61),Z2886⟩⟩,⟨⟨⟨Z190,Z3313,Z190,Z190⟩,⟨Z990,Z4096,Z990,Z990⟩,Z1786,Z2450⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3647,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1178,(R u70 Z1944 70),Z2660⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,(R Z1424 u90 90),(R (R (R Z2196 u41 41) u59 59) u171 171),Z2801⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R (R Z1612 u31 31) u64 64) u160 160),(R u42 Z2334 42),Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4123,Z1035,Z1035⟩,Z1826,Z2482⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R u26 Z1283 26),(R u71 Z1988 71),Z2683⟩,⟨⟨(R u70 Z673 70),Z3955,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1486 26),Z2229,Z2834⟩,⟨⟨Z875,(R Z4027 u53 53),Z875,Z875⟩,Z1640,Z2371,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3208 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z4065,Z926,Z926⟩,Z1722,Z2406⟩,⟨⟨Z315,Z3446,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4143,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1875 u5 5) u53 53),(R Z2590 u113 113)⟩,⟨⟨(R Z552 u140 140),Z3904,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1378 26),Z2038,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3977,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1531,Z2259,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3299,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z4083,Z963,Z963⟩,Z1763,Z2425⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u95 (R u71 Z1144 71) 95),(R Z4159 u53 53),(R u95 (R u71 Z1144 71) 95),(R u95 (R u71 Z1144 71) 95)⟩,(R u6 Z1912 6),Z2648⟩,⟨⟨Z592,Z3924,Z592,Z592⟩,Z1395,(R u42 Z2135 42),Z2783⟩,⟨⟨Z775,Z3997,Z775,Z775⟩,(R u95 Z1576 95),Z2306,Z2892⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3317,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z995,Z4100,Z995,Z995⟩,Z1796,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z478,Z3668,Z478,Z478⟩,Z1190,(R u70 Z1950 70),Z2664⟩,⟨⟨(R u6 Z638 6),Z3941,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u61 Z1438 61),(R (R Z2217 u105 105) u123 123),Z2806⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,(R u95 Z1616 95),(R u42 Z2341 42),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,(R Z4127 u53 53),Z1043,Z1043⟩,Z1833,Z2486⟩,⟨⟨Z512,Z3824,Z512,Z512⟩,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R u71 Z1997 71),Z2687⟩,⟨⟨(R u70 Z679 70),Z3961,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1493 26),Z2233,Z2838⟩,⟨⟨(R Z896 u90 90),Z4031,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1670 65),Z2382,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u61 Z3166 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z4039,Z902,Z902⟩,(R u42 Z1695 42),Z2387⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4132,Z1057,Z1057⟩,Z1841,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z522,Z3867,Z522,Z522⟩,(R (R (R (R Z1345 u25 25) u31 31) u59 59) u155 155),(R u71 Z2004 71),Z2693⟩,⟨⟨(R u7 Z695 7),Z3966,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1505,(R u42 Z2238 42),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u95 Z3247 95),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z4071,Z937,Z937⟩,(R Z1744 u106 106),Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4148 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z570,Z3911,Z570,Z570⟩,Z1384,Z2048,Z2765⟩,⟨⟨Z745,Z3982,Z745,Z745⟩,(R u95 Z1563 95),(R Z2270 u106 106),Z2875⟩⟩,⟨⟨⟨Z161,Z3305,Z161,Z161⟩,⟨(R Z976 u148 148),Z4088,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1774,Z2432⟩,⟨⟨(R u42 Z428 42),Z3603,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u95 (R u71 Z1153 71) 95),Z4164,(R u95 (R u71 Z1153 71) 95),(R u95 (R u71 Z1153 71) 95)⟩,(R u6 Z1924 6),Z2653⟩,⟨⟨Z610,(R Z3929 u53 53),Z610,Z610⟩,Z1410,Z2170,Z2788⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,(R u95 Z1585 95),(R (R Z2325 u105 105) u125 125),Z2901⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4106,Z1002,Z1002⟩,Z1804,Z2470⟩,⟨⟨Z487,Z3743,Z487,Z487⟩,Z1202,(R u7 Z1967 7),Z2676⟩,⟨⟨(R u6 Z651 6),Z3946,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u95 Z1468 95),(R (R Z2222 u105 105) u123 123),Z2815⟩,⟨⟨(R u26 Z854 26),Z4019,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u95 Z1622 95),Z2353,(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z4043 u53 53),Z909,Z909⟩,(R u42 Z1701 42),Z2392⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4136,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,(R u122 Z2578 122)⟩,⟨⟨Z529,Z3896,Z529,Z529⟩,(R u95 Z1354 95),Z2017,Z2697⟩,⟨⟨(R (R Z709 u31 31) u143 143),(R Z3970 u53 53),(R (R Z709 u31 31) u143 143),(R (R Z709 u31 31) u143 143)⟩,Z1516,Z2242,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3292,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4075,Z947,Z947⟩,Z1749,Z2416⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,Z1890,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z576,Z3915,Z576,Z576⟩,(R u26 Z1388 26),Z2059,Z2771⟩,⟨⟨Z755,Z3988,Z755,Z755⟩,(R u95 Z1567 95),(R Z2275 u106 106),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z187,Z3309,Z187,Z187⟩,⟨Z983,Z4093,Z983,Z983⟩,Z1780,Z2437⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3642,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1172,(R u70 Z1938 70),Z2657⟩,⟨⟨Z618,Z3933,Z618,Z618⟩,Z1420,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2793⟩,⟨⟨(R u1 Z795 1),(R Z4006 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R Z1609 u31 31) u64 64) u160 160),Z2329,Z2905⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4110,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1823 u164 164),Z2479⟩,⟨⟨Z496,Z3756,Z496,Z496⟩,Z1212,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u70 Z667 70),Z3952,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,(R u42 Z2226 42),(R Z2830 u53 53)⟩,⟨⟨(R u26 Z863 26),Z4024,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1629,Z2363,(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3201 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z4047,Z919,Z919⟩,(R u42 Z1710 42),Z2399⟩,⟨⟨(R u71 Z312 71),Z3441,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4140,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2583⟩,⟨⟨Z537,Z3901,Z537,Z537⟩,Z1375,Z2028,Z2742⟩,⟨⟨(R u71 Z721 71),Z3974,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u90 90),Z2256,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3296,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4080,Z952,Z952⟩,Z1757,Z2421⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3521,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨Z580,Z3921,Z580,Z580⟩,Z1392,Z2063,Z2780⟩,⟨⟨Z769,Z3992,Z769,Z769⟩,(R u95 Z1572 95),(R u61 Z2286 61),Z2888⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3314,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z991,(R Z4097 u53 53),Z991,Z991⟩,Z1789,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3651,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1181,(R u70 Z1946 70),Z2661⟩,⟨⟨(R Z627 u69 69),Z3937,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1427 u90 90),Z2201,Z2802⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2335 42),Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4124,Z1037,Z1037⟩,Z1828,Z2483⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R u26 Z1286 26),(R u71 Z1991 71),Z2684⟩,⟨⟨(R u70 Z674 70),Z3956,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1487 26),Z2230,Z2835⟩,⟨⟨Z884,Z4028,Z884,Z884⟩,(R u1 Z1644 1),(R Z2377 u106 106),(R u61 (R u57 Z3106 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3211,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4067,Z928,Z928⟩,Z1725,Z2407⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3469,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4144,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1876 u5 5) u53 53),Z2594⟩,⟨⟨(R Z553 u140 140),Z3905,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1379 26),Z2039,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u95 (R u71 Z729 71) 95),Z3978,(R u95 (R u71 Z729 71) 95),(R u95 (R u71 Z729 71) 95)⟩,(R Z1532 u90 90),Z2266,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3300,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z972 u148 148),Z4084,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1768,Z2427⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3548,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),(R Z4160 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨Z593,Z3925,Z593,Z593⟩,Z1406,(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2784⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,(R u95 Z1578 95),Z2311,Z2893⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3318,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z998,Z4101,Z998,Z998⟩,Z1797,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,Z1194,(R u70 Z1951 70),Z2665⟩,⟨⟨(R u6 Z644 6),Z3942,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R Z1449 u25 25) u31 31) u157 157),(R Z2218 u105 105),Z2811⟩,⟨⟨(R u26 Z847 26),Z4014,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u95 Z1618 95),(R u42 Z2342 42),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4128,Z1045,Z1045⟩,Z1834,Z2487⟩,⟨⟨Z513,Z3825,Z513,Z513⟩,(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),(R u71 Z1999 71),Z2689⟩,⟨⟨Z682,Z3962,Z682,Z682⟩,(R u26 Z1494 26),(R u42 Z2234 42),Z2839⟩,⟨⟨(R Z897 u90 90),Z4033,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1673 65),Z2383,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u61 Z3167 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z4040,Z903,Z903⟩,Z1696,Z2388⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4133,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1842,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2005,Z2694⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,(R u42 Z2239 42),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u95 Z3257 95),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,(R Z4072 u53 53),Z939,Z939⟩,(R Z1745 u106 106),Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z572,Z3912,Z572,Z572⟩,Z1385,Z2049,Z2766⟩,⟨⟨Z746,Z3985,Z746,Z746⟩,(R u95 Z1564 95),(R Z2271 u106 106),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z162,Z3306,Z162,Z162⟩,⟨(R Z977 u148 148),Z4089,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1775,Z2433⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3613,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2654⟩,⟨⟨Z612,(R Z3930 u53 53),Z612,Z612⟩,Z1411,Z2188,Z2790⟩,⟨⟨Z789,Z4003,Z789,Z789⟩,(R u95 Z1586 95),(R Z2326 u125 125),Z2902⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4107,Z1003,Z1003⟩,Z1812,Z2471⟩,⟨⟨Z490,Z3746,Z490,Z490⟩,Z1204,(R u7 Z1968 7),Z2677⟩,⟨⟨(R u6 Z653 6),Z3949,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1479 u89 89) u125 125),Z2223,Z2823⟩,⟨⟨(R u26 Z856 26),Z4020,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u95 Z1623 95),Z2357,(R u122 Z3090 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3195 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4044,Z911,Z911⟩,(R u42 Z1704 42),Z2393⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4137,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,Z2579⟩,⟨⟨Z530,Z3897,Z530,Z530⟩,Z1356,Z2019,Z2699⟩,⟨⟨(R u71 Z714 71),Z3971,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2243,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3293,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z4076,Z949,Z949⟩,Z1751,Z2418⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),(R Z4153 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z577,Z3916,Z577,Z577⟩,(R u26 Z1389 26),Z2060,(R Z2776 u53 53)⟩,⟨⟨Z758,Z3989,Z758,Z758⟩,(R u95 Z1569 95),Z2276,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z188,Z3310,Z188,Z188⟩,⟨Z984,Z4094,Z984,Z984⟩,Z1783,Z2439⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3644,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1174,(R u70 Z1940 70),Z2658⟩,⟨⟨Z619,Z3934,Z619,Z619⟩,Z1421,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2794⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R Z1610 u31 31) u64 64) u160 160),(R u42 Z2330 42),Z2906⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4111,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R Z1824 u164 164),Z2480⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,Z1213,(R u7 Z1977 7),Z2681⟩,⟨⟨(R u70 Z668 70),Z3953,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,(R u42 Z2227 42),(R Z2832 u53 53)⟩,⟨⟨Z868,Z4025,Z868,Z868⟩,Z1633,Z2365,(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3202 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z4063,Z921,Z921⟩,Z1716,Z2401⟩,⟨⟨(R u71 Z313 71),Z3443,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4141,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1863,(R u122 Z2585 122)⟩,⟨⟨(R Z550 u140 140),Z3902,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1376 26),Z2033,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3975,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u90 90),Z2257,Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3297,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z4081,Z957,Z957⟩,Z1758,Z2422⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4157,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z586,Z3922,Z586,Z586⟩,Z1393,(R u42 Z2128 42),Z2781⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,(R u95 Z1573 95),(R (R Z2298 u41 41) u173 173),Z2890⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3315,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z4098,Z992,Z992⟩,Z1794,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,Z1184,(R u70 Z1947 70),Z2662⟩,⟨⟨(R Z628 u69 69),Z3938,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2203,Z2804⟩,⟨⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u95 Z1614 95),(R u42 Z2336 42),Z2910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,Z1830,Z2484⟩,⟨⟨Z507,Z3820,Z507,Z507⟩,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R u71 Z1993 71),Z2685⟩,⟨⟨(R u70 Z676 70),Z3959,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1488 26),Z2231,Z2836⟩,⟨⟨(R Z892 u90 90),Z4029,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1647 1),(R Z2380 u106 106),(R u61 (R u57 Z3111 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 Z3225 61),Z35,Z35⟩,⟨Z929,Z4068,Z929,Z929⟩,Z1731,Z2409⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3470,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4145,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,Z2613⟩,⟨⟨Z557,Z3906,Z557,Z557⟩,Z1380,Z2042,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3979,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1533 u90 90),Z2267,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u148 148),(R Z4085 u53 53),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1769,Z2429⟩,⟨⟨Z421,Z3550,Z421,Z421⟩,⟨(R u71 Z1148 71),(R Z4161 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨(R Z601 u5 5),Z3926,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1407,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2785⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,(R u95 Z1579 95),Z2317,Z2896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3319,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4103,Z999,Z999⟩,Z1798,Z2462⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,Z1196,Z1952,Z2667⟩,⟨⟨(R u6 Z647 6),Z3943,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u95 Z1456 95),(R (R Z2219 u105 105) u123 123),Z2812⟩,⟨⟨Z849,Z4015,Z849,Z849⟩,(R u95 Z1619 95),Z2343,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4129,Z1048,Z1048⟩,Z1835,Z2541⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z2000 71),Z2690⟩,⟨⟨Z686,Z3963,Z686,Z686⟩,Z1496,(R u42 Z2235 42),Z2840⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,(R u65 Z1679 65),Z2384,(R u61 (R u57 Z3124 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u61 Z3168 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4041,Z905,Z905⟩,(R u42 Z1698 42),Z2389⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z527,Z3871,Z527,Z527⟩,(R (R (R Z1347 u31 31) u59 59) u155 155),Z2011,Z2695⟩,⟨⟨(R u7 Z701 7),Z3968,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,Z2240,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z4073,Z942,Z942⟩,Z1746,Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4150,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,Z2626⟩,⟨⟨Z574,Z3913,Z574,Z574⟩,(R u26 Z1386 26),Z2051,Z2767⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,(R u95 Z1565 95),(R Z2272 u106 106),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z163,Z3307,Z163,Z163⟩,⟨Z978,Z4090,Z978,Z978⟩,Z1777,Z2434⟩,⟨⟨(R u26 Z433 26),Z3632,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u95 (R u71 Z1156 71) 95),Z4166,(R u95 (R u71 Z1156 71) 95),(R u95 (R u71 Z1156 71) 95)⟩,(R Z1926 u166 166),Z2655⟩,⟨⟨Z613,Z3931,Z613,Z613⟩,Z1418,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2791⟩,⟨⟨Z790,Z4004,Z790,Z790⟩,Z1587,(R (R Z2327 u105 105) u125 125),Z2903⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,(R Z4108 u53 53),Z1004,Z1004⟩,(R Z1820 u164 164),Z2473⟩,⟨⟨Z493,Z3749,Z493,Z493⟩,Z1207,(R u7 Z1971 7),Z2678⟩,⟨⟨(R u70 Z661 70),Z3950,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R u42 Z2224 42),Z2824⟩,⟨⟨Z858,Z4022,Z858,Z858⟩,Z1624,Z2358,(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3196 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4045,Z913,Z913⟩,Z1705,Z2394⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4138,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,(R u122 Z2581 122)⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,(R u95 Z1365 95),Z2022,Z2729⟩,⟨⟨(R u71 Z717 71),Z3972,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2254,Z2853⟩⟩,⟨⟨⟨Z88,Z3294,Z88,Z88⟩,⟨Z950,Z4077,Z950,Z950⟩,Z1752,Z2419⟩,⟨⟨(R u1 Z373 1),Z3506,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,(R Z2643 u113 113)⟩,⟨⟨Z578,Z3919,Z578,Z578⟩,(R u26 Z1390 26),Z2061,(R Z2777 u53 53)⟩,⟨⟨Z760,Z3990,Z760,Z760⟩,(R u95 Z1570 95),(R u61 Z2279 61),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z189,Z3311,Z189,Z189⟩,⟨Z986,Z4095,Z986,Z986⟩,Z1784,Z2444⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,Z1176,(R u70 Z1941 70),Z2659⟩,⟨⟨Z622,Z3935,Z622,Z622⟩,(R Z1423 u90 90),(R (R Z2195 u59 59) u171 171),Z2800⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4008,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R (R (R Z1611 u31 31) u64 64) u160 160),Z2332,Z2907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3355,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4112,Z1034,Z1034⟩,(R Z1825 u164 164),Z2481⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,Z1214,(R u7 Z1978 7),Z2682⟩,⟨⟨(R u70 Z670 70),Z3954,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2228,Z2833⟩,⟨⟨Z872,Z4026,Z872,Z872⟩,Z1639,Z2369,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3203 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4064,Z925,Z925⟩,Z1720,Z2404⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3445,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),(R Z4142 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),(R u122 Z2587 122)⟩,⟨⟨(R Z551 u140 140),Z3903,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1377 26),Z2034,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u95 (R u71 Z726 71) 95),Z3976,(R u95 (R u71 Z726 71) 95),(R u95 (R u71 Z726 71) 95)⟩,(R Z1530 u90 90),Z2258,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3298,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4082,Z958,Z958⟩,Z1760,Z2424⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),(R Z4158 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),Z2647⟩,⟨⟨Z587,Z3923,Z587,Z587⟩,Z1394,(R u42 Z2132 42),Z2782⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,(R u95 Z1575 95),Z2304,Z2891⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3316,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z4099,Z994,Z994⟩,Z1795,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,Z1186,(R u70 Z1949 70),Z2663⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,(R u61 Z1437 61),Z2214,Z2805⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4012,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u95 Z1615 95),(R u42 Z2340 42),Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,Z1831,Z2485⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R u71 Z1994 71),Z2686⟩,⟨⟨(R u70 Z677 70),Z3960,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1492 26),Z2232,Z2837⟩,⟨⟨(R Z895 u90 90),Z4030,(R Z895 u90 90),(R Z895 u90 90)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2381 u106 106),(R u61 (R u57 Z3112 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4069,Z931,Z931⟩,(R Z1741 u106 106),Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3471,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z559,Z3909,Z559,Z559⟩,Z1381,Z2043,Z2753⟩,⟨⟨(R u95 (R u71 Z732 71) 95),Z3980,(R u95 (R u71 Z732 71) 95),(R u95 (R u71 Z732 71) 95)⟩,(R u95 Z1561 95),Z2268,Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u148 148),Z4086,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1772,Z2430⟩,⟨⟨(R u26 Z424 26),Z3551,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u95 (R u71 Z1150 71) 95),Z4162,(R u95 (R u71 Z1150 71) 95),(R u95 (R u71 Z1150 71) 95)⟩,(R u6 Z1921 6),Z2651⟩,⟨⟨(R Z602 u5 5),Z3927,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1408,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2786⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,(R u95 Z1581 95),(R (R Z2323 u105 105) u125 125),Z2897⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3320,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4104,Z1000,Z1000⟩,Z1799,Z2467⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,Z1198,Z1958,Z2674⟩,⟨⟨(R u6 Z648 6),Z3944,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u95 Z1457 95),(R (R Z2220 u105 105) u123 123),Z2813⟩,⟨⟨(R u26 Z850 26),Z4017,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u95 Z1620 95),(R u42 Z2346 42),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1837,Z2557⟩,⟨⟨Z519,Z3865,Z519,Z519⟩,Z1322,(R u71 Z2002 71),Z2691⟩,⟨⟨(R u7 Z688 7),Z3964,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1497,(R u42 Z2236 42),Z2841⟩,⟨⟨Z899,Z4035,Z899,Z899⟩,(R (R Z1687 u105 105) u113 113),Z2385,(R u61 (R Z3129 u53 53) 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
