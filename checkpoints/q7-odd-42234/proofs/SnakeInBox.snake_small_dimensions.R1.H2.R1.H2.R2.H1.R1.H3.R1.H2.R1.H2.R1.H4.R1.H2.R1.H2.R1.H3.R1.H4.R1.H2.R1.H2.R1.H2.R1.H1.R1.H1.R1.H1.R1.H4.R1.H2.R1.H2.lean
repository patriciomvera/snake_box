import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2477622 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 286725) (lf 286725)) (node (lf 15906218149) (lf 17046757502) (lf 15906218149) (lf 15906218149)) (lf 13490495683) (lf 9298154428528259072156)) (node (node (lf 270353) (lf 3522845) (lf 270353) (lf 270353)) (node (lf 103916265447603) (lf 126456722931776) (lf 103916265447603) (lf 103916265447603)) (lf 1053962173398212802) (lf 1925347)) (node (node (lf 12684861595) (lf 3195211) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 680003) (lf 1071986469458690250)) (node (node (lf 11342766243) (lf 3473785) (lf 11342766243) (lf 11342766243)) (lf 140200686117039) (lf 136354476007624) (lf 1007699))) (node (node (node (lf 303109) (lf 1157564759124410592) (lf 303109) (lf 303109)) (node (lf 11879702695) (lf 15033573472) (lf 11879702695) (lf 11879702695)) (lf 12027736546106405347394) (lf 123710025195679)) (node (node (lf 5704687637) (lf 3162411) (lf 5704687637) (lf 5704687637)) (node (lf 104465954128038) (lf 128657088397396) (lf 104465954128038) (lf 104465954128038)) (lf 14027432133) (lf 1892455)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 12544200348022960848916) (lf 139104127639757)) (node (node (lf 92919941079177) (lf 3473791) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568176) (lf 121510733373595) (lf 2039929))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 91880723694654925561987088) (lf 119858042454056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125705) (lf 53332555735073)) (node (node (lf 5972959253) (lf 3522869) (lf 5972959253) (lf 5972959253)) (node (lf 12953526453) (lf 136354877866086) (lf 12953526453) (lf 12953526453)) (lf 100949364644900102929465414) (lf 991335)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 10994736881380318601250) (lf 13422362629) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 9445602264933595480224) (lf 68725718605909) (lf 8255266875))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (lf 12175256455500821782594) (lf 141302345441441)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 53331750395977) (lf 61030076801099)) (node (node (lf 29140078338083) (lf 3441009) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401632412) (lf 991321) (lf 1144045712428351662)) (node (node (lf 3020251173) (lf 17046683653) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 121510733455565) (lf 140754468831452)))) (node (node (node (node (lf 1335429) (lf 140754602934462) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 12080783412) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 1319057) (lf 3457315) (lf 1319057) (lf 1319057)) (node (lf 103916265447589) (lf 139650862661696) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 15504007363)) (node (node (lf 14832378013) (lf 3359055) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 14295916691) (lf 1071985919098699946)) (node (node (lf 15503532199) (lf 3219847) (lf 15503532199) (lf 15503532199)) (lf 17114325179) (lf 51133398278171) (lf 679987))) (node (node (node (lf 1351813) (lf 1157563659344150720) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 15704662122) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752142502) (lf 123159932829786) (lf 12752142502) (lf 12752142502)) (lf 15906480325) (lf 7449927719)) (node (node (lf 6510092321) (lf 3359067) (lf 6510092321) (lf 6510092321)) (lf 35738221977645) (lf 119311307530389) (lf 1135037413930401964)) (node (node (lf 792726454291169416) (lf 139269) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208974138999439392) (lf 120410684874907) (lf 17181909176))) (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 12986944728738600452128)) (node (node (lf 155035032059931) (lf 3506491) (lf 155035032059931) (lf 155035032059931)) (node (lf 16711688377) (lf 138554169589866) (lf 16711688377) (lf 16711688377)) (lf 16040730831) (lf 8121016361)) (node (node (lf 11208532131) (lf 3539297) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 778323) (lf 69826438291503)) (node (node (lf 129204227498147) (lf 14630469637) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 53332555767885) (lf 68727731888189))) (node (node (node (lf 1302673) (lf 3326223) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (lf 34638576050203) (lf 114912858317001) (lf 109412288176133265261412394)) (node (node (lf 11342749859) (lf 3539313) (lf 11342749859) (lf 11342749859)) (lf 35738356244527) (lf 5973385289) (lf 909393)) (node (node (lf 7315267629) (lf 11275395112) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 139103053766813) (lf 139104060407996)))) (node (node (node (node (lf 1597575) (lf 141304359002305) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 12886089792) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 69825498701903)) (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 126457259802696) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 15906660549)) (node (node (lf 8117414157133615939732) (lf 3211601) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 1744981) (lf 7315742765)) (node (node (lf 15503581351) (lf 3441021) (lf 15503581351) (lf 15503581351)) (lf 17114325151) (lf 104576584825608357357895706) (lf 1728691))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 16912621692) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 1144037465621381278)) (node (node (lf 954848892909928580) (lf 3506479) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 138553095848026) (lf 66524816023605) (lf 66524816023605)) (lf 5436465227) (lf 108203214782563297027211302)) (node (node (lf 123708011454621) (lf 3178845) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 121510599237829) (lf 7449960527)) (node (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 990912328639266970) (lf 8523849851))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (lf 972891882211803272) (lf 141302345490653)) (node (node (lf 120407194837147) (lf 3277119) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 14966972615) (lf 598057)) (node (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 5973385289) (lf 140203773485263)) (node (node (lf 129205167055019) (lf 15435874309) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 68725987057693) (lf 1711436586065559612))) (node (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 33538661834773) (lf 128655343566906) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 1859683)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665754) (lf 941365585509941392) (lf 131407546245291)) (node (node (lf 11611218085) (lf 3473779) (lf 11611218085) (lf 11611218085)) (lf 1432179870104240174) (lf 8120967257) (lf 7315529777)) (node (node (lf 11879686315) (lf 13422878792) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 139103322218701) (lf 14093884496544902529118)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 5302198343) (lf 8523604047)) (node (node (lf 945853788618653843) (lf 3309863) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 846777897163456660) (lf 139651399532616) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 15839543460)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 48933972254741) (lf 8389500973)) (node (node (lf 2751766537) (lf 3359103) (lf 2751766537) (lf 2751766537)) (lf 35738356260897) (lf 122610379350219) (lf 991351))) (node (node (node (lf 756683911430455428) (lf 3293443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362477615) (lf 102265856147496) (lf 4362477615) (lf 4362477615)) (lf 99135164195684672269221896) (lf 53332690051153)) (node (node (lf 466965) (lf 3391797) (lf 466965) (lf 466965)) (node (lf 4362543145) (lf 136354475212896) (lf 4362543145) (lf 4362543145)) (lf 5302214727) (lf 130857387704486)) (node (node (lf 1008911880453062800) (lf 3318163) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 95509714816837451367415836) (lf 990910679573217476) (lf 7449927727)) (node (node (lf 58827831894059) (lf 12482723845) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 53332555817037) (lf 8523833451))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 1378133375302656034) (lf 123157382692916) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 58829979623499) (lf 141302345490593)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399027) (lf 1712209) (lf 61030211084331)) (node (node (lf 8338730055520019054755) (lf 3506539) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 8120967257) (lf 1144045712696983758)) (node (node (lf 1053944579064430763) (lf 16643981317) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 123709890978005) (lf 141304224653533))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 11363464596172608782356) (lf 109964048269376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314768067) (lf 7181459523)) (node (node (lf 6241624093) (lf 3424585) (lf 6241624093) (lf 6241624093)) (lf 105016045559987) (lf 696403) (lf 131407411962059)) (node (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 136904298930377) (lf 974947)) (node (node (lf 11879686309) (lf 15436144742) (lf 11879686309) (lf 11879686309)) (lf 11953868503918561476612) (lf 9298167940976811344076) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 548899) (lf 140203773386943) (lf 548899) (lf 548899)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 101716973740197) (lf 128655746220096) (lf 101716973740197) (lf 101716973740197)) (lf 1679437) (lf 1859779)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 6107586627) (lf 1071986469458690218)) (node (node (lf 127004935774371) (lf 3506553) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 1794139) (lf 1007667))) (node (node (node (lf 565253) (lf 1157564759124410560) (lf 565253) (lf 565253)) (node (lf 12819243183) (lf 15435874321) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752191666) (lf 136353669906516) (lf 12752191666) (lf 12752191666)) (lf 14832771277) (lf 6913024071)) (node (node (lf 4362346525) (lf 3424599) (lf 4362346525) (lf 4362346525)) (lf 68723570860085) (lf 12544200349672429617172) (lf 139104127639725)) (node (node (lf 101716705222821) (lf 3506559) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568160) (lf 122610245066955) (lf 1693419988264353848))) (node (node (node (lf 237573) (lf 3482023) (lf 237573) (lf 237573)) (node (lf 97318524526761) (lf 123156577386536) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217) (lf 12986944728738600517712)) (node (node (lf 10330573028833030733832) (lf 3359035) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (lf 14027448523) (lf 843849)) (node (node (lf 3422904355) (lf 3473761) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 778329) (lf 69826438324303)) (node (node (lf 102816082665643) (lf 13422862408) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 51133398294557) (lf 8255135803))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 1532083) (lf 139650057355316) (lf 1532083) (lf 1532083)) (lf 12175328513094859710530) (lf 141302345375905)) (node (node (lf 981871590655615122) (lf 3391811) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064422427) (lf 6510223437) (lf 109412288176133265261609034)) (node (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 53332287332425) (lf 909421)) (node (node (lf 7315234859) (lf 17046741118) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 139103053766869) (lf 140754468831420)))) (node (node (node (node (lf 1597573) (lf 140203706269886) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 13758963909) (lf 69825498701915)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 103916265447573) (lf 116561655005256) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 15504007331)) (node (node (lf 12684861589) (lf 3457359) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 14698569923) (lf 1941613)) (node (node (lf 11745419427) (lf 3375485) (lf 11745419427) (lf 11745419427)) (lf 140200551866543) (lf 50033349713947) (lf 13651140118577370775602))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 16643981329) (lf 16040452267) (lf 16040452267)) (lf 927851487757353094) (lf 1144037465621479630)) (node (node (lf 117110136283283) (lf 3457325) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 126458467762266) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 7986798631)) (node (node (lf 10625756967207516209168) (lf 3391835) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 35738221977629) (lf 121510330785989) (lf 1957999)) (node (node (lf 828755251310133384) (lf 1187845) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691421881) (lf 999920078253867210) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 797232803100295312) (lf 138549740404776) (lf 797232803100295312) (lf 797232803100295312)) (lf 936859236700815496) (lf 12986944728738332016672)) (node (node (lf 155037179543579) (lf 3522875) (lf 155037179543579) (lf 155037179543579)) (node (lf 16711622825) (lf 139653681234026) (lf 16711622825) (lf 16711622825)) (lf 13893198023) (lf 6912811049)) (node (node (lf 11476967587) (lf 3309923) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 12618104422856315781190) (lf 140203773485287)) (node (node (lf 129205167038635) (lf 14630821978) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 68725987057749) (lf 68726792364093))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (lf 32439015923739) (lf 123709085573325) (lf 109412288167125515646877738)) (node (node (lf 11611185315) (lf 3359091) (lf 11611185315) (lf 11611185315)) (lf 69823350956091) (lf 8120901717) (lf 7449747505)) (node (node (lf 7315234853) (lf 12080701492) (lf 7315234853) (lf 7315234853)) (lf 15235375299) (lf 123709890928845) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 141304358969569) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 6376087631)) (node (node (lf 14161191059) (lf 3162407) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 128656283091016) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 15235326117)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 8486285992611741450374) (lf 3473789) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 104576584816600607743361050) (lf 15168323762))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 17046683665) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 1144036915530023070)) (node (node (lf 954862087049461892) (lf 3211569) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 139652607492186) (lf 3825639465) (lf 3825639465)) (lf 5436465223) (lf 127008828350631)) (node (node (lf 864779649745649808) (lf 3277149) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570810925) (lf 121510599237781) (lf 7449960495)) (node (node (lf 58827026571307) (lf 11275378728) (lf 58827026571307) (lf 58827026571307)) (lf 141300197744817) (lf 999919527894007962) (lf 8389615723))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 141302345490649)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 16040714439) (lf 8120770601)) (node (node (lf 12013854883) (lf 3391851) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 8120901717) (lf 140203773485231)) (node (node (lf 129205167022243) (lf 15436128358) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 68725718556749) (lf 14020088513050138345532))) (node (node (node (lf 1695879) (lf 3473689) (lf 1695879) (lf 1695879)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (lf 120410416439491) (lf 7181492323)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (lf 94905178124558541550600218) (lf 1008921229322190992) (lf 130307900334283)) (node (node (lf 12148088997) (lf 3506547) (lf 12148088997) (lf 12148088997)) (lf 12953575611) (lf 123709622493385) (lf 663601)) (node (node (lf 11611234469) (lf 14228185172) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 139103322218653) (lf 14093884496544902529086)))) (node (node (node (node (lf 1089541) (lf 141304224751809) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 6912811079) (lf 12913288357932669026382)) (node (node (lf 1220629) (lf 3408169) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 119860995244116) (lf 12416606375) (lf 12416606375)) (lf 13758980293) (lf 15168209060)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 12544200349672429731908) (lf 16980484331)) (node (node (lf 89462576903014139050622984) (lf 3383707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356228129) (lf 122610379350171) (lf 8523800679))) (node (node (node (lf 900799099506311300) (lf 3326211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 466977) (lf 3424565) (lf 466977) (lf 466977)) (node (lf 66524816023593) (lf 138553498501216) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 127008761233574)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 990910679573217428) (lf 8523735119)) (node (node (lf 58827831861283) (lf 12483338298) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 68725987057755) (lf 8523833435))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 1482931) (lf 126455917625396) (lf 1482931) (lf 1482931)) (lf 50033081278531) (lf 141302345474265)) (node (node (lf 120407194820755) (lf 3473729) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 53331750412361) (lf 59930565173323)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 794713) (lf 1144045712696983726)) (node (node (lf 1053944578930204834) (lf 16644087928) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 123709890977997) (lf 141304224653501))) (node (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11363446580124630417428) (lf 116561118134336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3457353) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559979) (lf 6107603027) (lf 131407411962027)) (node (node (lf 1324083581899038754) (lf 3408249) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12953575599) (lf 123159866671304) (lf 974931)) (node (node (lf 12685025453) (lf 15704580202) (lf 12685025453) (lf 12685025453)) (lf 11953868503918762827780) (lf 8265136760400524181660) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 141841429446660) (lf 140754603065566) (lf 141841429446660) (lf 141841429446660)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758931139) (lf 1826911)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 103915996995733) (lf 136352327729216) (lf 103915996995733) (lf 103915996995733)) (lf 5436448843) (lf 1859747)) (node (node (lf 10805813397) (lf 3440973) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 14698586323) (lf 1071986469458493610)) (node (node (lf 11745435815) (lf 3539321) (lf 11745435815) (lf 11745435815)) (lf 12819325103) (lf 52233044189259) (lf 811091))) (node (node (node (lf 1122437) (lf 1157564759124213952) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 15436226662) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 140202833862815)) (node (node (lf 10182981059645553156100) (lf 3244331) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12349489318) (lf 138552693194836) (lf 12349489318) (lf 12349489318)) (lf 15906513101) (lf 6913024039)) (node (node (lf 6509830173) (lf 3473751) (lf 6509830173) (lf 6509830173)) (lf 68723570860077) (lf 121510599237843) (lf 16980484301)) (node (node (lf 6789194545579406164104) (lf 3539327) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779502624) (lf 122610245066907) (lf 141303956054201))) (node (node (node (lf 368645) (lf 3514795) (lf 368645) (lf 368645)) (node (lf 106114751783085) (lf 126455112319016) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321) (lf 106389051217826615441096736)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 139653412798566) (lf 16711622837) (lf 16711622837)) (lf 14027448519) (lf 843817)) (node (node (lf 6644129827) (lf 3490145) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 729159) (lf 69826438324271)) (node (node (lf 129204361732267) (lf 14227767301) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 647215) (lf 3260687) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 105565599039546) (lf 1466531) (lf 1466531)) (lf 12175328519692063703115) (lf 9445746397716005191888)) (node (node (lf 981886983818403986) (lf 3424579) (lf 981886983818403986) (lf 981886983818403986)) (lf 67624059232283) (lf 6510223433) (lf 109412288176133265261609002)) (node (node (lf 10773096719422698307588) (lf 3482023) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298023808193998979228) (lf 66526963769429) (lf 7449976913)) (node (node (lf 3288703013) (lf 1105937) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 121510733455517) (lf 140754468700348)))) (node (node (node (node (lf 1204359) (lf 141304359002361) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 14295834821) (lf 6510338127)) (node (node (lf 1712273) (lf 3195173) (lf 1712273) (lf 1712273)) (node (lf 101716973625493) (lf 119860189937736) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 15772442819)) (node (node (lf 14832345237) (lf 3490127) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 14698569875) (lf 8389501035)) (node (node (lf 127005338427555) (lf 3391869) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 104576584825608357357961290) (lf 1859795))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 16644186232) (lf 12819226791) (lf 12819226791)) (lf 1035937878814244998) (lf 1008928926708908190)) (node (node (lf 117110136348821) (lf 3522861) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953542185) (lf 128657491050586) (lf 35737953542185) (lf 35737953542185)) (lf 8707854109071898132676) (lf 6912794663)) (node (node (lf 106113677910173) (lf 3440987) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 121510330785941) (lf 7449960551)) (node (node (lf 828759099802173576) (lf 1089553) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691421857) (lf 999920078253867162) (lf 16711876792))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 864788446912544912) (lf 139649252048936) (lf 864788446912544912) (lf 864788446912544912)) (lf 972888033719779464) (lf 12986944727638820388896)) (node (node (lf 155037179789339) (lf 3178813) (lf 155037179789339) (lf 155037179789339)) (node (lf 106115288703145) (lf 138555109113976) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 991305)) (node (node (lf 12013838499) (lf 3424615) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 1777753) (lf 131407411994831)) (node (node (lf 102816082649251) (lf 15033171973) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 53332555767837) (lf 1711436586065690716))) (node (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (lf 67623924883483) (lf 123709085573321) (lf 109412288176132714901618730)) (node (node (lf 12148056227) (lf 3391859) (lf 12148056227) (lf 12148056227)) (lf 69823350956079) (lf 66526963769417) (lf 893009)) (node (node (lf 7315365933) (lf 12483354682) (lf 7315365933) (lf 7315365933)) (lf 8338874188302428700867) (lf 139103322218709) (lf 69827243663455)))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 43435608825923) (lf 8523604059)) (node (node (lf 12013756563) (lf 3211559) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 136352864600136) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 15906414757)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 104576584825607806998102042) (lf 8523817079))) (node (node (node (lf 4899282953) (lf 3252619) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 17046839422) (lf 1450033) (lf 1450033)) (lf 4899528773) (lf 1843297)) (node (node (lf 954862087519248516) (lf 3195187) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 1008894837821505680) (lf 3342685) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570810909) (lf 119311307415701) (lf 8523735143)) (node (node (lf 32438613270563) (lf 12080021509) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728441) (lf 1810525) (lf 8389615707))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120764072) (lf 16040845519) (lf 1925227)) (node (node (lf 15235080355) (lf 3441003) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 729173) (lf 140203773452495)) (node (node (lf 837765199746654370) (lf 15704342533) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570650179) (lf 68725718556701) (lf 14020088513050138345532))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 93089501971846011145191444) (lf 138550948364346) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (lf 94905178115550791936065562) (lf 1008921229187940496) (lf 130307900334251)) (node (node (lf 12148121765) (lf 3539315) (lf 12148121765) (lf 12148121765)) (lf 106115691405487) (lf 136904298930389) (lf 1657385143260282928)) (node (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 46734412161093) (lf 139103053717709) (lf 14093884496544902398014)))) (node (node (node (node (lf 73733) (lf 141304224555201) (lf 73733) (lf 73733)) (node (lf 91277957943850287122169894) (lf 14630920282) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6912794691) (lf 123710025195727)) (node (node (lf 3557007381) (lf 3424553) (lf 3557007381) (lf 3557007381)) (node (lf 12819308711) (lf 123159530176596) (lf 12819308711) (lf 12819308711)) (lf 14832738507) (lf 129757540286628)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 12544200349672429731860) (lf 15906726093)) (node (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 121510733439179) (lf 1040503))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 4362477613) (lf 109962437656616) (lf 4362477613) (lf 4362477613)) (lf 119310502125765) (lf 53332690018337)) (node (node (lf 729121) (lf 3473717) (lf 729121) (lf 729121)) (node (lf 8120705081) (lf 139653010145376) (lf 8120705081) (lf 8120705081)) (lf 7449731143) (lf 130857387475110)) (node (node (lf 2885984291) (lf 3375457) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 972894631594852500) (lf 8523735087)) (node (node (lf 10994520702001000833058) (lf 12885426181) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 53332555816989) (lf 8523833403))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (lf 58829979639883) (lf 141302345474257)) (node (node (lf 120409073901723) (lf 3506497) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399003) (lf 5436465225) (lf 59930565173291)) (node (node (lf 24741763391523) (lf 3375473) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808194401697964) (lf 8120901705) (lf 1076488969238724782)) (node (node (lf 1417261) (lf 16912449541) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 139103322218715) (lf 141304224522429))) (node (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 11363464594523139899412) (lf 119859653066816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 13060772241828601151522)) (node (node (lf 10805813403) (lf 3539273) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 5704933443) (lf 131407411765419)) (node (node (lf 1324114368627269666) (lf 3424633) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12953575583) (lf 136354476007636) (lf 974899)) (node (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 9298167940976811344028) (lf 141304358887647))))) (node (node (node (node (node (lf 1204357) (lf 140754603065534) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 14295802051) (lf 6510338139)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 99517816152213) (lf 138551351017536) (lf 99517816152213) (lf 99517816152213)) (lf 5167996997) (lf 15772475619)) (node (node (lf 12684894365) (lf 3490125) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 14295916739) (lf 1062978719843958954)) (node (node (lf 127005338443943) (lf 3187075) (lf 127005338443943) (lf 127005338443943)) (lf 12819325087) (lf 52233044189211) (lf 811059))) (node (node (node (lf 1220741) (lf 1157564758855778496) (lf 1220741) (lf 1220741)) (node (lf 11745452199) (lf 15704342545) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 99516339626131) (lf 3260715) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752191654) (lf 139652204838996) (lf 12752191654) (lf 12752191654)) (lf 14832738501) (lf 7449927751)) (node (node (lf 53330676293661) (lf 3490135) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 119311307530437) (lf 16980484269)) (node (node (lf 828759099802173604) (lf 1105925) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238511067168) (lf 122610245001371) (lf 17181909208))) (node (node (node (lf 630789) (lf 3547567) (lf 630789) (lf 630789)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3440955) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526441) (lf 136355146301546) (lf 12953526441) (lf 12953526441)) (lf 14966989007) (lf 8121016393)) (node (node (lf 87650737709102135901454371) (lf 3514795) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 974937) (lf 69826438291535)) (node (node (lf 102815948431523) (lf 14228168788) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 68725718605853) (lf 68727732019293))) (node (node (node (lf 148439304618000) (lf 3293455) (lf 148439304618000) (lf 148439304618000)) (node (lf 1466515) (lf 109963645616186) (lf 1466515) (lf 1466515)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 1286173) (lf 3490115) (lf 1286173) (lf 1286173)) (lf 34638576115739) (lf 101553310987325458780586000) (lf 109411845445267746617638954)) (node (node (lf 99517145063587) (lf 3506545) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 6510288981) (lf 7449976881)) (node (node (lf 4094042157) (lf 1187975) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 139103053766861) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 141304359002337) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 12885426193) (lf 7449485359) (lf 7449485359)) (lf 14295867589) (lf 8523620447)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 123158724870216) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 15772442787)) (node (node (lf 14832607389) (lf 3178833) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 981901281160872082) (lf 7315742797)) (node (node (lf 15503515811) (lf 3416479) (lf 15503515811) (lf 15503515811)) (lf 17114325167) (lf 104576584825608357357961242) (lf 1859763))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 16912449553) (lf 16040452263) (lf 16040452263)) (lf 1035941177349128326) (lf 1144037465621479582)) (node (node (lf 810733704834072708) (lf 3457327) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 136354072559706) (lf 4362543157) (lf 4362543157)) (lf 1695823) (lf 61029808365639)) (node (node (lf 123705863954589) (lf 3490139) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 117112149942421) (lf 8523735147)) (node (node (lf 828759099802157192) (lf 1187973) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197744829) (lf 999920078253801626) (lf 140754200232120))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 864788446778294416) (lf 102266661453876) (lf 864788446778294416) (lf 864788446778294416)) (lf 972891882211819656) (lf 123710025212121)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184565) (lf 139654620758136) (lf 136902151184565) (lf 136902151184565)) (lf 16040714443) (lf 991273)) (node (node (lf 15235063971) (lf 3457383) (lf 15235063971) (lf 15235063971)) (lf 106115557138589) (lf 6510288981) (lf 131407411994799)) (node (node (lf 129204361715875) (lf 15033475168) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 68725987057741) (lf 1711436586065690684))) (node (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 33538661834789) (lf 126456320278586) (lf 33538661834789) (lf 33538661834789)) (lf 129206375243971) (lf 9445746396616225063072)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 94905178124558541550665770) (lf 123709085556937) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 3424627) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 6510288969) (lf 892977)) (node (node (lf 90673421238059478307651620) (lf 12886007872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1613893) (lf 123709890928797) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 141304358772929) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 4899528771) (lf 69825364451407)) (node (node (lf 14161240211) (lf 3227943) (lf 14161240211) (lf 14161240211)) (node (lf 846776247694688404) (lf 138551887888456) (lf 846776247694688404) (lf 846776247694688404)) (lf 100344827939109294114947140) (lf 15839543492)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 51133264076821) (lf 8389501005)) (node (node (lf 3288670247) (lf 3539325) (lf 3288670247) (lf 3288670247)) (lf 35738356260913) (lf 122610379350227) (lf 8121147495))) (node (node (node (lf 9740205152083120300036) (lf 3260675) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737416622121) (lf 98967321215016) (lf 35737416622121) (lf 35737416622121)) (lf 5436416069) (lf 53332690051161)) (node (node (lf 270357) (lf 3375413) (lf 270357) (lf 270357)) (node (lf 8120639541) (lf 128657893703776) (lf 8120639541) (lf 8120639541)) (lf 7449747535) (lf 130857387704518)) (node (node (lf 1008911880453079184) (lf 3211615) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 95507501207548606221221916) (lf 121510330671253) (lf 7449927759)) (node (node (lf 58827831877675) (lf 12080685108) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 53332555817045) (lf 8389615675))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (lf 58829040083011) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 12013887651) (lf 3457387) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 6510288969) (lf 140203773452463)) (node (node (lf 1053937981860438178) (lf 15704563818) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 105180088500219139439820828) (lf 1711436585126035516))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 11363464596172608782372) (lf 139650460008506) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (lf 94905178124557991190806554) (lf 1728595) (lf 130307900137643)) (node (node (lf 6641602578041397330052) (lf 3252619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 136903762026697) (lf 1007735)) (node (node (lf 15906218155) (lf 15033491552) (lf 15906218155) (lf 15906218155)) (lf 11953832472922519257092) (lf 139103053717661) (lf 14093884496544365527102)))) (node (node (node (node (lf 172037) (lf 141303956119745) (lf 172037) (lf 172037)) (node (lf 11879702699) (lf 15033171985) (lf 11879702699) (lf 11879702699)) (lf 6912860231) (lf 140202833862875)) (node (node (lf 5704491029) (lf 3457321) (lf 5704491029) (lf 5704491029)) (node (lf 12819259559) (lf 126458065109076) (lf 12819259559) (lf 12819259559)) (lf 15906480331) (lf 15839297700)) (node (node (lf 999903581619609754) (lf 3359063) (lf 999903581619609754) (lf 999903581619609754)) (lf 33539064504365) (lf 12544182333624451366932) (lf 15906726061)) (node (node (lf 101716168335525) (lf 3441023) (lf 101716168335525) (lf 101716168335525)) (lf 35738221944865) (lf 121510733439131) (lf 974951))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (node (lf 4362477609) (lf 116559507521576) (lf 4362477609) (lf 4362477609)) (lf 119311039013063) (lf 53332555800609)) (node (node (lf 729145) (lf 3506485) (lf 729145) (lf 729145)) (node (lf 8120639529) (lf 128658296356966) (lf 8120639529) (lf 8120639529)) (lf 7449862223) (lf 1071983720075411622)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 10994736874783114616866) (lf 12885991488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 51133398294605) (lf 8255266907))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12148170915) (lf 136351522422836) (lf 12148170915) (lf 12148170915)) (lf 58829979607107) (lf 141302345441489)) (node (node (lf 120409073868947) (lf 3522881) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487979) (lf 6510223439) (lf 59930564976683)) (node (node (lf 29139809902627) (lf 3408241) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 729161) (lf 1144045712696787118)) (node (node (lf 3288703019) (lf 16912523388) (lf 3288703019) (lf 3288703019)) (lf 14161584323) (lf 123709890977949) (lf 139104127525053))) (node (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 11363464596172608667668) (lf 123158187999296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 1892579)) (node (node (lf 10537361557) (lf 3162443) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 745555) (lf 129207851638955)) (node (node (lf 96218610196643) (lf 3449251) (lf 96218610196643) (lf 96218610196643)) (lf 17114341567) (lf 136354006204616) (lf 1007715)) (node (node (lf 12684992677) (lf 16912539772) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 9298167940976811278492) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2477622 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3657e8b1303a2074c0e58a2113ee273c3d887b5157a2aa423c847708e22c6c00c807b00be2d3406f826b071a2d4e087830e96a30c3c08e85ac969b2bf458981d103a628844fb89cf0f621ed455e8aa908f22d0c00c8b4b81be16b259ac389061d2ca659c891e95fb273c4fb8b1303a62ca458d8aa90f6a2aec3c68afd0e361c0257ec9cf13ee2c4c0e98b2916362aa43da8abb0f762af457e86f10e961f8c59a8ab496532c4c0e881cb144227dc4e78b2916962af43d887bb15762aa406e80df01ae01ec5868b0300be1c042f384d50b552d2e5948b1303a2072c51089f7139e2d2c55d87b51552037406f80d716862c64586805f0b5612ac3804b4b96262ca41858afd16962c4c594830b169a1bec3c94b4d9442273c0818b030d021c02594cb4d165216cc55487bb157a2d3e1c4880a969b27dc5108afd165216cc55487bb157a2c641c68b4896971fa437ac6f50f252ca658981d103a6072c5948aa90f762af41c48afd1693098c1874b338de21ff43f14b29944227dc4e785b116862af43d88abb165217a402f4afd962607440e98a2113ee273c1818b33157a2bf455d87b515522c6c2d98b438c52189c03d4afd96662af458982fb05fe072c51089cf06962cbc02f8b43168a2ad457e880d0f262d1e37d8806968b1a1c3c9482f905e00125a1c78d0e021d2c55a8b350fc22d062538696967f20fc48b851c967b153428e4b3b85560a8a59cc84912292cde0508278966b203457e4b3396260c0c0e981cb144227dc4e787b10f762aec554834b1657017c594c5e70b622c6e286850b00312c4e51089cf16262c6c3c6878f06262ca45958abd0f621eec55d8aa906960d242d88b318bce017a595cb2916262c6c3c78313062a1e3451089f7139e0e341c58b1900f61c145978abb0f6a2aa431385b296532c4c58d878f06260c5451089f7139e2c7455e838d071601ec235847716512c6e5898a2113ee273c58d8abd16622c643848b3306260c44134826b16560062599c9f714422c6c55e8b3116321c243818b13139e2cbc5968abb0f6a2aa423b807b07162c7c18a4b3196362af45898a2113ee273c1c68311062a1e44134826b00322cb43838b2f15761ed455486290b652cbe1a58b02965b28844e7847908de2ca655487b515760d2c1a4805e96372c4c51089f7139e1ec43dd8abb15522c6c23c8b1d06262c7e134826b00312c763d88abb06962c7a58dc70716060d2c2f483130f2216c2589ca2113ee273c58d81011626037406f8b0d16462c6455e87b1163e2aec5818b1c96471c0c3848203093e017a589cb1b020228844e78aa916461ed45894b1b9636037c1358aa9061a1eec593c38915792c6e51089f7139e2c3459680dd01ae2c6c00c8269061a2c9c3818709160611dc55d807b0f622ca2596c9cf13ee2aa43dd8abd165a00641348b06965b2cb44e789f7161a098c1868b2716561c22596caa90f762af41c68b08963728844fb89cf01ba035c587847916061c2455d87b116352cae51089f708f211d4554807b0f762ca61c58abc964f046451089f7139e08c403d8751099e2af458e87b10f762aec55480d716052c8e55487b515761eec55e8b1d144227dc4e782fd02020d2402f846f08d62c8c06c811b00321a3c381874b164b2ad43608ab9101a2022591caa90f762af451089f700f61d4c590c6810e052c7e51089cf0f621eec55d8aa9069211c402f4b1d944227dc4e787070e0a1a34347801901be036455487bb16372af458cc7530ea201ea58bc861162b0134418885496272c0c55d4b11905a20ac0024b0f8d1a11e43834b0d8d1a1a3c00c4b0b800a0134415898710a5100e3dc8abd01ae037c06e8a2113ee273c201807b0c4e16ac23984690032017c13481c7160d100e3dc8abd01ae28844e7838b0806127c02f81f71613098c18644038f722af41c584030f021ddc06b80df144227dc4e785ab0c0a2c24186878f04d21f9400c8811101a29fc55c8ad515b225e4424891f0a961c9c209805f09520fb2584ca21139e070c392805e960b203440344038f722af406b80df01ba1b5451089f70a0a2c1403d87e5071620444068a7f15722c242d5860515b225e4424891f08060c2c572cae50f25100e3c08777144227dc4e7830d0f1e09a400c872700be100c1f68539082615342a54b09944227dc06e807b0716141406b80df139e127c02f847d03ee0f74186853f04ba02ba582c505144227dc4e78b0508ee13342398469156e16b43d987b90f822aec55e8a6d01be035c00c805f04d2071c1a48b0787120c32582c5051442273c2d885ab0c4e135455e87bd0f721ec45368ab71576035c58187e906061c12581c7230e42017a580c4770c4e16aa57fc25d06760c3a57ec6c115712bee3c78ae895f30cb43e74af7884611cc1f64af580ce20bc4c4886095e721840334af181360262577c84113212bb61f083dd0e012bae0c186ba95d3062435d428782da09841438019080e14f256cc9f7139e1e6456c878d057a2b8c283850900321b3c52181690d9a1a6c573c40d151d2b6615e87990d9a2b9454787a315aa2b6420687d90d2d2b96360867f15692b8e56a87a295c30af43d14adf82e61a6a56ec6c114b52b6e3608a9e95b3153456a8539081a2b5e2ac855d151d2b5656a85530ab22a7256acaa30a9e2ae2569c027011e03fc070806900bd) (ReplayFast.packedGroup 6 0x8400f800104fe22dc42488c3123e0bbc108817b112a225c418883510f6218c0658b8500cd2f0e3cc8129139a1fd4302861513922f062ec85ac977f1d2403348c1908e23025dec35300bd2eee12d82c305492ee6422891a974f205440d8ba6976f09ec5dac91b1767251c45f4bb1931e245a5d7c2d10f592eb64bc8b9d93362662354c9a7003605cc148878f04c2097c34d8401003106f62dd87d0832f05e405e80bb0046008400f81bd032e1b3c4ec8b79136a1aa45ce87810f0609ec45f88451236147c4e28ba5137a04a44e6857517571e9c5d4c81310322e9e4f087b113b92e9616482a50f52098c40d8ba393721edc4ee4b9d895e05e45bc89b5018a26ac02189a90042007c00d8b9d13720324131887b054a0aa441882c906ce0e2443089bd13c2019c0948219139a2e844cc8849116e09fc18b832d13ba206456cc7e506261f8c2f984ab15b12e863ce87f2973b2de44da8b9104a622dc45f8849108a230c48d8ba1137a04a418c89cd173a0bba5d0cb79136a094c16482a706ce1ea4177881b06462772354cb79136a1aa435589bd137204a418c8b91139a22e445f883f108a235c48d8b9d07412e7e2ba87a6973b008c00f836706d6278440988090f4e187c2ba89c916fe27125cdc999109225e43d14b99934e006c5cbc26704ca00620bec9a90002019c0be886312ee225a5cac81b17270b243d44b9196f226d45c7c021003e094c13d4b8b81921f0c0654b8185de1ab642488c28d57098c35282a88d5326ac4d382c9054e0df41bd807a8d4b26ac4d38387070a01ea176c25b05820a92175c8110fc10b8e206845084eb1c6c3f141bd82f202f405d8021003e08440de82e905d60b8c176819717021a9436586a90d921ab435589c113b22de44da8275116e22e4424883f123e25ac4cc88d7171615243c54b8b8a961fec27c89e1138a2e2c5c6c5770f4d2e060cb8211037a0bb417182eb05d205e405e80bb008626a40118021003e00044e8817d112a225c418883510f6218c06580670c2613fc36789d916f226d413a88b7117222fc424883f108a247c4b588d712362e043ce851f13c227145c587a90f4e0b242ba89bd025227325c5c815074226f25c4c92312fe267a5c3c86311eb25dc47a4b858f3e13fc309841f0a952e0e1608b7a9703152c20986bb0ce21e2a5bfc4fb0a3d2df633f86ba965b2cb445c4b7b86a20f125bcc25b058a0a925bbc81106a21f8a0dec0450086000406481bd10fe229e4ad88a696eb094c191827696e7129c02f4b71821e17fc24e84ab0e0d2dbe2078535052e0d3c1a6805e96cf12745b34209841206f25b6c3cb090e11841fb88ff130e23a25b5c69b0d3212a42084afd89a62bf25b4c75709a601ea5b0c1d30e112d7e3ca87f2964b262c4a8c99b12a12bf6118807a95cb1a2c00c4ad983ee017a201cafd156e1ee455e8403164a2d3a201cad915ca0c042014ae595fa2adc3df8aa915b2169406f89f7139e1e4c3418b5e88072bf455b87bf15522b642d28ae50f662aec20187e895b32bf455b87b9157a27dc51087bf15522d0c1c589cf15b21e4458d8b59839a0c5256ccafd156e1ecc55d87b9157a273c51087bf15522b9459289f716860e2c403880d102229fc55c8ad912f620fc45c87830b622d643f4831706960d1c1a48a5900be0ac4236827901362c7c18a8099039a00625acc45315fa2adc3d98abb0f722af4406881114fe1efc5548ab915b225e4424895113ee28845a1838b0c4e2c943bf870b0fb6127c188830f08fa06c4113878f07c61b9c35f8b278e5a2ad2592cae515fa2adc3dc8abd0f662aec3df8aa91442273c59287fd0fca0d2c1a4805f0fc2127c5938791060216c2593cafd156e1ee455e89f714421efc5548b251686200c11782a8964b2b9457e8ab70f722af43d98abb0f7e2aa451089f7164a1ffc59384cf0b5e0bf43f24b2595fa2adc3dc8abd0f662aec5ac875516492d665728afd156e1efc5548b5916c62d825b3c49f0fc12d8e3c883010b592d8657e8ab70f722af43d98abb1012203455c8b590fb62d8451089cf0696017c57287bf155227dc5b185ad062a16bc3c68b1b09362d960a5869c96c72bf455b87b9157a1efc5548a2113ee037403d875716992d7e342801896b32bf455b87bf155228844fb8b59061a0c3c1158b5e96c32bf455b87b315761efc5548a2113ee0d245ac830d061e070c5afc0dd00f52d665728afd156e1ecc55d87bf15521e443f484030b592d5e0e18310964f0e341c5807a95cb098c57e8ab70f662aec3df8aa90bce28844e785e900be0d243dc8abd164e0c3418781f70b3e1f8c4068ae515712d363608ab4964f2bf455b87b9164d2cee3428792965b263c4bd4b1d814229624a7c965129d2bd657a80049627026c28e4afd963a2af451089f7162607445ab807b071a2d3455d8afd0dfa1bfc37b87831016201c5a18811101a29fc55c8ad912f620fc45c8b590fd20c5c59682ff068e11ec52c849b16762d7613b8b5b82b61a725accb1d157a28844fb8b1303a22d5c03d838d15fa1bf44058b4d1576201c08d87dd16912d5e5a68abb163a2af45898afd03a6072c51089f7139e11ac23a805f00320d2c069826b16692d562848792963b2d3455d8afd162607440e981cb144227dc4e787bb163a2aa423c847708e22c6c00c807b00be037c13585e916a1)) (q (ReplayFast.packedGroup 6 0x2c660218b8a85b326f40908b19139a0b641b3837f13c21e743078c0f13b20b245ca89dd0fea266442488b7122a1ea460ac2c906e626e41d7802116ea2fd44da89c504b60a440b989b10da22704609c5770f59303e307879d181d30464cc8849181325e45e942d9939a26f40628021003e0b644ec82c917be0a8c4da82510f22098c5cc89b9106a2774191827b180f22ec42089910f9e1f442da85bb0e1a27244ea84790b610b664de8021003e00743cc87a312f6260441f88431172227c16c8ba5136a09fc18b83bf07820b1c11a8bf88d571cd43f842d9937a273416c80c50d5626e45cfc26305460ed418746ab980e277216cc0c505b21aac4da8b9f04a2094c4dc8c0386820c3a5cfc021003e300a16cc799008626a4010801f10221e8c4f0897912f6183c424883f133222e43fa87f104361cec0338861174a20c44da887b04f609fc16c80c8963326f40908043135218d40958883105a21e406480cb16320dfc4f086151822276440f8c0913ba00845cf8bed16ea26d2604c81f0042007c60489b504a62e7c13d4c1186fe27843ce8367181f1e8c5d687f4981320744d5837b06a2096c16083c505220a940fc819d04952c664de8021003e2c644ec82c9103e2f7c1df89b5062e2e7c13f4b19963230244ee4c0d8a9612f43f84c09937a301e0108ba5136a30045ba4beb8e761fc258cc9bd0042007c40e86ab136a094c60146ab86a20b041df4047817a02ec09080c5025227340238b1913b21aac6034b19963230345f58c0913c12c663c18021003e2c645ef89e1136a1ec413d89dd10322e7a355c6ab181b2774605c7b70f6226e41c489e08d5726ac4d38c0913c20e3c1c886ab00f530263de87bb0f7226e44e489d50d4a177430e84770b5d301e3c18021003e2ff4602c9b5180709ec600c8b9107e2ffe4bd8bd297fb096c15182c317871b3c4d840478252065c05e80bb008e0e741cc8bc297f70b2c5fcc19b13612fde1a3830e97870d9c4e68021003e00745e18bd313b22f7c4da827f11722e7c41f8813113627840cd836b136226e45f8c2cb17c3098c1514bd38f321e8a5e1c3670042007c00e897b130220fc42188b9113e09fc0cd8bd3136922be147869c808f011c09489cd032e02f405d80c50042007c5e189d917c227744578bed136a2e7c196827e973f22fc422891b17ea2e7c4e248af939a204c4f0879d174222bc4da4ba18042007c196827f116e22e45f888ba915f204c4f080c5008626a412d82c517e60c5c18e839f13720324352831310f612bc0d8883110c2019c39e8ba1043a26844b288ae97e7204c4f0879d17e62fd44e285750f592fd6011801f17c52fce48a891712322fc6424883f1082266446b89910fe60e843b387ce97c30484010801f10322fac4f08be117de26d413d827f04a2094c18b89b915b326ac00d8ad897df20645f6c2c50f512fae40c89ab134e0e3c1c8807b0c4620143aa84c913a219b42bc8be98d8627025e1c0470252273405e80bb1356269c3cc8bc313c20e241c78391137201ec35589dd063a1e8c4bd897d107e21044c688d90f9e2f9e3b783a097cb05cc34c46ab8c46203c40287551791011e06280bb017a04a44e686ab13c21e7402380431352008c010801f178627645ef89b517ca2774196827f116e22e445d88bf109220fc42088451332235c4c8891b0fe61fd41d087d10a92186430a820f0a3e019c2eb885f130e24c25f2cbdf136a1aac4f08021003e2f8413f827b062e0c64128830f13712f8e27c851e97c322fc422891b116e21244cc88190f3a008c00f87f50f4e15242ba851f13892f7e12d82c505452f0e3ce80bd01760314011801f0f4625e44bd8849107e266448b87f50a92185428f89c9138a14145e14b91863a1f4258cc8131356269c40488070c46189403d8757045e274415382cb0d8a26c2355cbdf13b2204c4d589a71012201c30f86230c4a272403d8b1909fe1d5c11789d513a20aa4355879f0ce609444dc8b910f1622dc4cd896a97bf1e645ef89ab134e202440386230c4a01ec3ab8bc897bf008400f880f0f4627744bd897d107e210445c88d917be26e413182a3061e0c5c13f83a1136a08fc16189b097bf008418e8b75074226d411f8bd384b62f4c4d84bdd8e4e017a5edc2d30f512f662e5852297af25ec5eac98f13192f4e16182a297a3207c3d34bcf973a22da5dfc747177d2dfe011801f16fd2f3639a87f297970b3c3d44bc18c161fd25d2c25b05820a8a44ac9a90f4625e442489990fea1fcc25f8bbe842305cc1484197817a02ec0bc8197136222541088bc113b20b2c15282630f522e944dc89bd0f6e1ef409489dd13c2203c4e64bc98d8227425e0c7830eee2f2244bc505178122564d88179008600041b3821702f62254418887b01920b9c16e82a7059627643cc8021177626d410ccbc704ed084605d80bd032e26c40bc8021003e08644ec82cb16f20a9c15289b504a21e3c13187a91372225c13f8211116e274442486b913321cac3ff8ba113c1086605d80bd032e26c45e582510f3205e402189a917760aa44da825313720324355838910f612bc4f0883110c21e8c0338979043221244cc8ba0979702ec05e81970f322f264d881790042007c5dd89b504f62f1e45c8bc5907e25ec3d14b8588f216ca44bc323063227744de883590361ea2108c0431352) (ReplayFast.packedGroup 6 0xb961b382e513ba20344f08c0f0d8626644e088490aee24545df42e584b60b944dc831d186627142bb8be885cb1e7c1b3838913c2183c6078999133e21244208915127a25345fa8647138a16ec2bb89c91382141420d87930ce23094172487385561eb20bec045017e05f43d38c490042007c4398129139a15d44e28bed136a2fd448d8845117e09fc13d8317065a0c6412889dd1372226e4d5801b15b21f8c3f2810309562f72439c023003e0074061886d10de212441f8929122e2fb44da8c3b10e60c5c4ee87e50b6a148c4e285750bc627344e4839d89fe181c2c7417d804200740be89cd103e206440989bd13ba27843ce8bab073a26d45ef8b7904b60b1444e836702f215d44e28bf317ea0c5c1cf8917052220fc44d819b02e626c21cec021003e0074196827f174222e41b3836b073a20fc4dc889b04c60a8c15482cb02f22fe25d5c81913ba207c4de801f003a030c437883f122e21cc4da8c4b113921ce1968c3a82fb05f43d28873025226f440d8815188e27744f089b90f3a183c5fd89b5174a0d9c6078999109222dc48a8c1490e7007c00e80c310da21244cc8873137a206c40a8c4713ba27844dc879d0c1e303c5fd8baa90e7007400f80c310e2210446c886d109226644398bdf054626d41318c3b063226e2439c3670746303c4f0880d0712277418e89b882fb05f4094887297f70084129832316ea22dc45d88491082230c4cc899105e20bd43f887cf06ce06c4395872f0e160a8c4ea878f0e0505f60be8873937a0b243d6417d803a007c06188731086227c4388841128221b44248999004222744da8c3b065a0c644ee89b9101a098c4f0879d0c1e1fd432587f106ce0db41cb84df0e6a0a8c0be8bfa97532ea44e64bab936a2e8e1b38bde9733245c4c7893e96871e2428f4b198f361d1c3f8489d858a1eb205fc54d017a2eac05f487981be0c522a1c3510fc90b9634089d4808f25fc44e4045803e007406280470a862d0c4de8c55008a2e644ec4045818a2d0c4de8b1910f220b44668045055e0ae443d89b513622de45ef818913a20b944f08389101a2e8a172c3670eee1ef43d88c1913ba20644e687350c1e1fe2022c0c5168626f43c180450086008400f801d018621bc438883f108222e446c827b136a2f7c1b383a3062e0b944dc8339166a301a62ac5430a9a2eae2b0855b13b22eac4e64c078f6227822a1c047017e150c60389d898a7103434b4c07980e2f2615f82b7136226d45dd8189179131461b9830e989f0dfc5d24c078f32007c00e80c310ea21144c187a297330af4577c0c310ea21142a3c98317a5150e02380bf018a150c1b38bdf136a151c4de82c9188e0a8c4dc82510f222e643d48021003e207c40d89cd13ba0c8c603827c8d532bbc45d454786ce03141578c3b062e0b745a489b88a87011c05f85430a8e278443d85430556205440689bd055e0ae44da89b104b62de45ef8189071227443548bae9867172c6198bf4989b2bbc48c46a98d8627040b986a9052a042c1b081fb040606bc222869e8a8f011c05f85430a8e21ee15587a88a8f1e742a182ab0a8e26f440f881b139a277430787f51332212449e864b0c8e13942e589c1182627122a3c79d0a860abc15c89b513622de40c489d1179a26d412d82ab1332212446a893d0a8e0e9443d89dd1032273430787730c9521ee4cc8849122a06244e8817910f62ebc625c575177f2fd44e2487b933e21044a689231332212449e879d008627343078647175e172c2dd89c5019615dc43d89c11062106c4308bbe9833266442488d5136a096c02189a913720324352887b095e20c44308067183208e41d24bbf8a961e145df4c19936a0aac2a3c3170421150e00f801d018621b443888491082266446c854717da26d461d854313c23064624cb931379150e00e801f018621b4424899910e2210446c854717da26d461d886f107e22e40108543137a0b2462389b905c209ea623c37317c131160c486b89833031418b8b3513720c645f689b4966b098c59a4543803a007c061886d10922664438884111b2150c1d345478a8e26f440f8815139a2784607c60f0f3a1fd22a3c0c507460e9c2a189e1101a2774607831d071226e22a1c04313521e743fa87f30c32185410782d8817f008400f854d0a8e15842ad8543017e27644e687a7103e20644098c19137a27744f0836706d62f7c4dc89b504c60cb4151827f059622e44d8883f047e235c1d44c19903e206440989bd13ba27843fa8999109223541d183a7065a08fc60c89b498871d544024c4183122eea61fc7f1187b2e7449e4c3b8042007c00e80c304fe30e6615886e986f08b403d4c3590822502619c91b0fa221144ca4b3996722662618c2c50f5530be61588d6985b184432584b7896e1fc2615c98f117130a64a38874977f26a45df86b0984f103434d4c258e7e1ac2611c4090a7130864cd88d4983f21044be4c1d930e21e260dc97d12fe236260ccbaf1361305e3fa84bf0fe5303e18b832d063a26d44dc8c0384ba0c3a16cc067019621840cbc98910f5011e06280bb017a065c02389bd05b22d0e5a1837f06e627843de89b8968726ac4d38c0313ba1ed43db87b1139226e44f08263062a2e7c40482a9044e2d0a601c9ab134e2e2c4dc87bd0f821f0c4f089d51392204440388090ea62d0a5c5c2631805))) (q (q (ReplayFast.packedGroup 6 0x75c3a58cd9944a106c66bc44f1429335650c8051009e335451687ab18620eac1c4835a99ab0c5c1b38cd506fe284266ac7990aaa0af43d1897b12fa20fc420891711b232ac05b83a299a7005c00985970a1d334662e8700999f187c3354ccd89f2146a665c6070c8533261658c54998f1cbc3f84cc58e561fc2660c2cb198132a63dc8ca899870a8c1b387f49983022c0438c54997f062465ec2cb0549217e16887a8905b20b442f80669977022c04382ab18a932e60c78b78996f063c35f4cb5831e1aea659c5dd0fc932c62a58caf8826112a56cc12915b132b623e85b2995713e428e4c01980209fa46fc9a50746211e42388de99531cbc3ce8c82994f13e42e5851d194b31343ea4ca3901a1ea2650c2cb1409327e04580890f3a28d41bf8815078532761628c9b84b60a42644c08b010e322264cc5011621325e27e8b0a992b097c1308018992720343f04c9187122832647c12907512c5e58b8066991b0b440d74c8b811602241588c6314212f8e04e8278906302845f1482f906220ba644c2cb035d321e1c482a8990b0ac4129831904ed320e30787f09903028413f485390a6013263fca0518fb315c5124c7b856e2f4a63cc379078131de420891918eb1534639c4f918e3028428e4c6f857e2812636c2b70f4531ae20d854a98d30284632cc651305319e4ca8c6597721472631c37f0785318619687d098bf112c50a4c5d8f260fa460c859d0fc1316e0db81bb0b1e1634063845f08b22c2a47fc36b0fed0d7e4c388fe86bb0d7c02c835c98b314142d64c57858e31560c481ac977b0d545de4c4b894a128434b4c49831a1ae2619cc33187717c439287e098672f743f087e30be62ef260ccb6708f5305625384109817302c4f48a3d00f61b0c3aa8a4498171b444f8807b0d8a1d545484bfd97f21c943938bfc980f274c602c67f0d352ff6598805f17f70d543f24bf98fc21f8c1a98b3097e70acc01a80c297d3182c5574b318bd22cc25ecc37f10112f361a882929793109c35b4bc38f1a14f25dfc2b117a52eae2a98bf491f7259447d4ba98e161a5a5d3c6070c8d2c862f6840d0a8126a65d8897a91a307fc02f48c382f20a9245ac849123e152a44fc7cd11372e744c548958e161dd2441c8491332303a43ac60f181e210e5c4854a873325fc491417d9652152a05fc99b123d011659c87f0800305f44ec8bc902fa276405f8021003e00043c18c0517a60e644f089ab134e007c00e8983008a21144de8875018604a44e68bfd18160e441c4838f13ba01ec4dc880f0c461f04402875113a90e663c18021003e1ef43d887bb0f7226e44ee89c913aa30143cc83470f4625ec41f891717ea27142f183718e361fa2021c06706e221944ad88d0800305f44ec80bf000226f402189e117a601161bf8ba5136a008400f897b107e22e413d825105460b1c5e14043937a1e64010801f003a006c3d1897b130620fc42288b9122e21d45fa80c3138a010c4da827b171e09444dc8c4706e60b1c15489b10d921b4c4e889c1031e19fc206869b0d2e08040bb40438f321e8c4c08843113e25e44248999137a010c4d48021003a096c5d282c106ce0a943fa87f3181e05e430c812b110620b442f889500ce2744107818917f100060be89d9017e011400089e10f32008400f801d0f4625e44bd8983109220fc42288c31172245c4c6887517ea030c4e28121025227341cc8bfd136a09ec13f8b8f04a20c5c19689b913ba203c44d43999356269c1c88389071e26e403d862307322014264866b0b6a17b45c889dc87330d9c40787ff13ba0c743e782f30e161c340d88b2113a900060be89d90f3202fc010801f003a1e8c4bc897b1306212441f8845133222e448b887517ea030c4e2800104f609fc12883990fea1fcc30a89c90a0a1cd4397879313a21a1c4ea4001817e05f44ec87990f4625ec41f891717ea27144bc8849133226d412d800113a22ff41b387f50c2a272428282598cfe1e4a000c0bf02fa27643cc87a312f620fc48b8bf5138a26d412d8979109226644b5889510c220c445a800104b20d9c3fa85490c2a1e2c4e4867110d314143c9425984b621a2000c9b504b61e64000825906d61fd43f986150e7e27244ea850516571a043c944b7896a12da44ac79504b622541b3886985460b0c36489b0907b091c1dd46a58046007c5ec42e580ce20f4434417d817e05f4172887b0d4a26d417287830042007c00e827b0f4e22e445f883f108a21bc48d80c317ea27142ba89cd02523122352cbed05cb1e0c010801f003a2e9c4de82e5136a0abc13d88b9107e21bc061812917510b965d389bd0eee26ac4d3801b17be2de412d82c51816277440689e10f7a1eec3dc89b9139227541a386a508ee0a4c148814916360b943c982b9161a26c406f80a702de2caa172cbdf06ce007c00e8bef139a04a430780c310da21c44248841133223644a087f9074e1dac325417d82fa02fc05d82e510f52e8619182f085cb0aac010801f10e60b944da82af137a207c40d8815188e27344ee89e11372183c1298323186609f44e288b90aee20fc4e0893f15b3139432542e590e62f7c5bc836705ca26f440f881b102a27344ee89e10c1e303c4cc8849127a192c32384e50b9627042bb89c485cb05e41b382b9136206244e8879f05ca2734409857513c227145e68b3917e9) (ReplayFast.packedGroup 6 0x180c2ff85051a3120fe3ee83170676284445c88130b2e01b4029804f101620fc3008b4700a6013c30089e700a226bc3c68b1b0b3e0c540a581d30e521a6241fca31145a16d42ec8a1d0f6a1f444c6883f12f6348a68cc80b168f1e4c572801501be16cc18a86fd08f92b96036806b13ce26bc5728b0d0eb922e63ee833b17be20a2420c5710f45165e68c88b9145a21042cb880117bd165e420825b117228b41628d2d1a32165c68d806d00d601a4028804f186215d429985250c5a0a4c14a859b06c21e4c1c48807029e0c5437dc6fb03ad21066968d191a3601a40298051009e28241b28841141a2cd413183890b36038c66f85ff0026194403580510f260c345a381d69083346c5188d2d14220cb445c8a2d0b2e18142da8b9104a626344c8883f1082235c49f88bb1a6228842ba86510f560aac16582791a67281411f80b7075134c62ad8cd29a5f34743234d2d9a3222e463e8a2c9a571c2c34c4c7d902a022c044837f186b0b241e148b99a3230d45088c4f141231f45108559117131f661a8a111a3216d468d8a3118fa25ec41f898d1a4e28341bc8597011602242ec8651143a0f043da8d17862e1f4245ccd190b6a346c5048c7d12f620fc4c68d1712fa21044a088b90c0a01b40348a210c5a191c2cd8a311412349c5068b35062e1f443c18d29816e09e2693c7b706461f4268bca09186a284468d8d1901160224036806900a2013c1558c8b0ca2200431683bb0b362e7c1b14c7d986a28442cb808b010e345c15a8a050d8231f268bc08d010e2f4c2a6855d1a2d30d661a898d107e25ec2cb8d23857a2f4c2ae8d23142930d668d8a311a32165c2da806d00a62e445068c350f9a31843e8870b0e1a282418b8a2904ba1a044348d270e0211ec28387929a4f0974401879319be300a61acd190b6a346c51887990c0a1ed450e861f186a2882692c79918692e463db8b909a470234043840d08a21534690c2bd17a5347e1c488069a3b02fc49e4d1b8b2e01b403485e30bda18b268cc59700da01a431885d90c65345e1718a149a2b226c3e84d138c8e1f44688cbd5127d343e3d682c910493436272856d0c85342e0558296986b15c461a4d098fe21fe43de836716922832683c30f1419331e3dc8cc69a0b01ac02880170d1a1c243c9826303a9340e13281d4970f2e1c0334cf98ace334a671c0a104f5336e2b18cd589ca190a4a6c97f12991b863dd892912d626642c6878b0fe2114c33886e10e561c045144b838e6a1cbc5128a2915c31a1c380484981361482422c56b15c1193e04580891705165e50c86050b6a01b40348597146a18c4319879d0c9e17742cd8cd519b628c45168a110f62154c15e8bd312f225ec424883f133226343fa8c610fa20d9c1b58a09062e300c506459780a6013c2cb86030c3e18022cbccf919c6165c2be85b5108a328a67fc413116933ae02889af029a05da422ca19108a318e12d8a08908b0aac1288c750142246c42288bf04f20b241318cea8b2f165c3c9806900da33e4316859b19c618142da89e7135e33fc3418685003215f402789af18c60b3c05a809898c72044045808918c53406490898f12d933fe3c98a110cfe2864510854f09f201b44f38683085e15ec0468087089604a41f7851b19fb245c41f893f0c8d2ca62a58b290a3533ee0508a0895cb279c4d7868915c933e62cb8a1909f218142da808d010e193c66a8cdb145a28443cc8553057a2f4c4bc897b109220fc48f89170a9632ac28d841307de112450a80a1083628245128ced84b6096266dccdb1432335451685b519da154c67bc7990116021c67ac7a305560adc15f8cf3941233c65028cef82e606ba676c553011602244bd883f122e263465580a114120b041e183c506e60c5c1a88a0d14621edc3e84ce399b6286466a8a2d0aa618142da806d00d228843188ce3142233945e9897b107e245c65580a1189e2822672c08b01120aac6314ce38aa61e6461a4cdb9432335451685530f3218142da806d00d2014c0278651144218c43018811142230d615e81290f46191c61a897c99ab01b40348053009e33543288631101a180a66ac7ab19aa19443d34cd982fa32aa66ac6050b6a01b40348053009e28843188603101a33546188a0899ab28642a780a11956245c41f893f05922844669c1290c8d2f162288a148b2f16d4036806900a6013c2cb86010c6617ec669880f0c9e337c66a8a190aaa28643c88bc519b232ac0508ce31411336650c8791178a181448a8849123e336c4018ced19b202846728a0899b72454424891f0116022440383c1061e28445068ce314120c6466d4ced9236211445f89151092247c1558605100633643be879919ca28b450482c9071209e4675ca1119cf0c645064cd98f1a286427c808d010e152c209829d0d7e33625e2c08b01121eac1e28a2d14221e642a982bd19ce32ac5e2891699cf026c0508293141133562cb8cdf00a6013c2fd864f0c0201a40368633101e334c3c8878d143218142da87df19aa0a8c2aa8ce7123e212448a8ceb18e62822675c55509f20a2448f8849122a146c674c3ef0d39339e403831719b62824144869899cb1e641628a2c99c730c41618a2d19c31b3c5024cdb8aaa13e40508cab176a336a66fc069009e337604b80e299b70234043806b00a20aac13c877d04a6152c5068413062a)) (q (ReplayFast.packedGroup 6 0x14c3d48729050e014402789af13ce014c6b086030af21a5c34c84110506005c1ed8177033e1aea6b0c5310d2d246e14385e3143213e42ee8a210a9a28a4035806d1236203451a875f0c1e1cbc3dc879d0d6e1fc4209884292371ea4162891a9abf1a6c141c28302da31d658d8792923716d42cb82870bba178c50c87a905561534035806d1412357c2bd80a118ea246c4a388bf1ac21a6c21e86bb0d6e1d7c14e88089ac30a1c4d789e702b609ec12882530f26283458d859f02960c4a6afc2ab050e178c50c84f90b6a0c5c3ef86970d320fbc0ad851b1236251c45f8c8090e325fc4384d599ab22e5c1f185b291f325fc47c4d038f261c0438184791a0535763dc87f28dff1bfc18a4d5b80d2013c6ab4b97935e279c5cb4d5980d2013c1318d5784ce03826aac25b0f25354e3958702992b26bc4f38c950f2524964a789249aa3023404389e700da113c22883ff085d353e5e288da986b022c0448367186935261558cdf82520e8a66ac129074d2e0e2ab8cd492fb1cac5c1452585722812173c6c712f90a1e2cb808d0a4a02240278053050e17fc33682e70c031e643ce8a2d102628d2173c597011a1494044804f00a60a1c2ff866d0c020b9c51a881319bd0b9e50e8597011a1494044804f00a60a1c2ff866d0c0216d417383170c2a13fc51887b500a2013c3e88991131625fc4cd892313321fd43f883670e56341450a8d49145a207c5ef83649a9315742a586c708262894683c67f0d6d0b9e2cb808d0a4a02240278053050e17fc336860105ce284440f8cdf9a9a28b24becd0514290b9e50e86150a4a013c02982870c0228c43da85b505ce267c4ce897f131e25f44c68c611412227451682bd0f4634142ae8a1485cf287451887b500d601a4028804f0fea0d9c1b58a0d04c60c3418780e319be004c59581d6850f35446a787d90fba0a1c5168a1d0b6a341c50a8d49146a354c2f68a190116021c2a98cf50c2a13fc4bd897d12f2263c4bf899b1256267c1734d539a0e2854292804f00a6354a6a4c5250b2e0234044804f00a635246a9cd050bf5354614387991459341e14386e18d9a28b2173c7bb0dc2163c3fa8251018a0d9c1738d069a9f0a1c51685250b2e0234044804f00a619b42fd8d4d99ca3416046808705c52f164b28962850f2f142928a1d00a2013c4d789e700a616d43d687a70fb220642fd8d050a56353433f86b90d321e4c0cf8153050e05da6a6cd4d144934163d388191442203404680870d2e11443c68a150aae34126a6c40d18bb1b0c50a4c3187ba1a5a5e2c52500d6014402789af13ce01b40298d41178a28b46868d4d0d2e1a643d38d43103217ec203852b08f61e4c3838b1f03a90eae028804f00da20343f187ab10120eac618835b05f60be462e87069a9b01ac036875f1a9720343d34d0d8fb21e9a5e2cd410a4a165c0468089010e013c0298d0d0fb219b42fd8d4b0d9a2f126a0c06b00da1a0433f875c9a1b1cac2928a1d011a021c2da8d4d146a1e546868a1909f61a5c1f786cd142a113c20985530c2a2ca24d4c9a90a3534363ca87bb0b6a17b4510860b0fe226644cd893d1a1a35026a6c6970a4a014c0278089011a165c6a485fb1a9710346724d49901e19b26a3cd1d0a95351613087929a8701b40298017029611ec3834d418d2e34fe2068a149a7b266c49e8cd29a7719fc56f4bb392362ecc13c4d3787de146a67dc36b0fe5331639a841b1923210c3f8452599f628b429285750af2285450c8a1d09fe196c2a685b5192228d43dd86151a621e740508cab122a266c48f89990a96104c20d8a250cfe331435b4c9199f628b463e8c9096f7022c04482cf16f53246292865b19f628b42ba85971012286469b8c909a73004c00b850e9a6f28442a685b51a6e32ac48d8947117e2fb450482af0632094c13c4d37814234c65f68a0899f7287427f85250cb6013c02985b51a622864300864f0a9a2f4c4bd898f122e32ac28d83ef19f634d63608a2499f71b3c5028c0502e633ea431c86300cd34c62928d1b8ae633963668a148c9f0af415b8a110c9e2822658cce51421149650e804f00a617ec2ff8a210a4a15342da8cb1145a15dc50a8d1b1a0b28d43ce87bb0c0e13fc0358051135e279c2728643128224fc4a2897f131e251c491892b1346152c2c687f1198e106c229872b145228943438d050f261c24681cb1f1a05346e4068d1a9a5b31f45084d1b8aee28543688ca10f5132c66968a350a6228842a68597011602242da8d1b1a6213fc3038799196231b44bf8a091282191c0948a1110220d441e286cf059a281268dc54d12fa25fc4a086070c8e04a468d4d318f421602696c5310b6a1e54510860b0f4215342c084ff196225fc4a0899f1a5932c60468087124632c2696c7bb181e1e5430587f1043613fc03e8643096e019c4308989120234b44bd8979131e266c495891f0b1a152c24283d1198e118a696c79d01160224607864718da0d9c0948a0914220d4416083ba9a4730f43234d1b9a32284265dc2bf1976281268cc81117b12d1e4a389448df70e2437d4b258f661c343e64ae5802a037c656483f964a1b9237dc83f0b2e01ac0348051009e202c131830d061e2b940718cdf00261bec3c94ae58b3e037c572879291731e4423c8b0f061616ca41fc2630fba165c036805300a2013c41f8365102e) (ReplayFast.packedGroup 6 0x377e08d830e9bbb072c1864ddb81ee1f426ecc1f703ad375e2e88dd5866a1f426e9c7cf0f9a0cd419985cf0099374604e833504f1373e07b82789b9b052c186485b809a24e442d4dcb8c2a13fc2a54dc98f66371e38687ce9b8b16ec54d496392c625944a14dc397aa24826e0ccc711362c926dfc7b10f9d36f62dd8b2491db25dc4764dab82b636aa475c98911d536ee1a087e29b73104c2274db782a605441864db583ae0c326d9c4130d6d36c63da8daf8b761f324c6c98f131a1f3a6d6c74b101536ae385869e9b53127c3944da78e7e1fc26d2c1d30619368e30287f09b430c5c0ad82769b3f2b6c5514d9d822603f409a4d9b8b6a2c926ccc2c7188d365e27f8a9a84230b1c131833b0421365620586969b270c5418681011645364619d83ba9b1f1c6c38148f1930e23c26c6c1890541362e3ce8ac49b1314142f187e518b2361e2d5820302022d9c02f4d858c0e295a610c67f084e1aea48fcc21123d03c64c889410ba21f440788646996b1a2c65a4d8394862af4536823f06d60e8266ec2630f260c34189838719b936061c38afc84331ddc3c182189aff17dc2fa805e9afb17c42f9805e9af7183432584b30a9535ce1da83af0541352602d805d06b5351e08e83929a1b153c6664d09852a0a4408580b09a0329c418e8a8296d72dac015869a99af09443c9496d92da1e2a668c1690d3130de0178c3698ef0e444044b1f93fa01ea58dc5ad0b5e0fa423e4b0d87ba11f248ccaaf0aee2a3248bc78b1a02152a37ac027005614fa1d5c25304ed0a0e37a82871636178c50c84f90bba28842a78283144a1e7c046808713ce01b42da8b1f142a106c1d58a3519ae183c6a343ab8dea2c6c141859700d601b46a8875d1a8234341d546f58dea34b41438b1b0bba288437a880d0b2e20241b382830b6a178c50c8d73161a24644bf88d9101a1c6c3f18317122d2c361438b1b0bba28842da85e3143213e42a7851b0b2e0a0c58d82870bba28842f18a190b6a35cc1f789998e361a0434b49179a921ea237ac5b50b2e0a0c58d82870bba28842f18a191ae613e42a78a250f3e01ac0368a350ec2183c37a87dd0fb22c344cf8999122e25fc4cd83ef123224f46ba8522961b0a0c5128735050e2c6c2ee8a210c1e1e7c4d789e70fe234243de85a1141a1c0406f8b0c8deb0a0c512879f16360a1c2f18a190b6a165c2ee8a211ae628d430787350dea282463b87f119a21ef45064c7798ee267a668c28316360a1c2f18a190b6a165c2ee8a211ae601b4035876104c635ec3408cd09af70a0c1438b1b0bba28842da85970bc6286438d8d728deb0a0c512879f16360a1c2f18a19146a1774510860f0e6a16d46bd87f10ff21ef41b38a0d068e098c18787e3061a167c37a4d7b89f2153c6bcc99f133225fc4cd8919127a35de28e8d75816e191a6b9c54f144a1e7c035806d14521d743968d51146a1ee43078d718fe235a64cf899912fe266c48c893d1acf191c6acc0b71955354640688049a7b34f44cc4c838f62320a681c7b10f9931764c6898f127e334a58dcb1b0506317451286c31aa2285263ac28d0d3531761418a25163615dc62e4b1b850628942cb808d0112013c0298603163619b462fc57918b92c6e141808d010e279c036865b1636285458fc451089e10042174b1b850625163618a249247098c154491b831e0aa248bc08d010e267c4cc897f1336248c49e854b1706104c62f428392360a0c5108687050e01ac02889af13ce16d44a28a310bc61c6c50c86970d3213e42a783ef0a36245448b899b131e247c4cc893f16361cac3a58a3519ae1e743078a150a961fc420084130f7a1aec5068149163e31d258dc6870d722c6c681494592360a0c5108687050e165c0358051009e26bc4f380530b6a1f1430185050f26357c50a8945146a1d2c6ac86b6928b1ec43ce860f170624fc4a2898f128e26344d187cd0fe21c2c3958d029abf15dc682428392361a1c1438597011a022404385b50bba17645188a1909f2359c51a87b11abe28542bc84510cda0fbc40f8a110f5a0a0c4c8897f1232155428d4d5f8b2e246c1438d67146a1e742ee8a310f62176450c84f90d0e01ac02889e700da16d421885511ad21cac6b8865b103e1eb45088283132225fc48c8d5e850726bc4f387cd18c21c2c50482830d3135c63d8808b011226bc4f387a91abe245448c899b12fe26644c887f30f9a1f441b3870b062e1a641e08283142231845044d5f935e279c28e851b01420fbc6af8a089adf1f346b6cc4d0a3535ae4bf89189ad31a1c35b842b002e142c23c87090b66075418587929acf204c6b2c74b1009335e51a860f19b5246e48d8cd70f4d3586131879299af28a448d8cd714621c343d982870b6a358450c85d914421eb41558d650df620545068a11063a1f4c4c6898f11ae3304502823f191d35965108a310e1a1ecc51a879d0c1e227c6634d619452246c66b8a310e1a014c02887290f660a1c035804f135e279c03685b50a22180c3e68813103e18044c58a350ebe28444cd872f13321fcc1b58a0d04c619fc34c87930d722c6e0a48b1a99af0a1c04680870b6a17742f18a2114321e9c27c854f101a28d439787b90f3a183c3f8899f133225fc4cd8923127a152c5c1841319ad246e33f804f00a6246c6b0865b0c0614c40288d638e521a5a6b0c91b00a2)))) (q (q (q (ReplayFast.packedGroup 6 0x291a734ca3b1ccf0dac732c3191cc7303c730c9a5108e37e272fc23f074139765c98a889cb7394c1b787f1097a20b472d8e598b7a16e4429831f1cb1396e2c782dd1cb30acc1d54e57971a2a6272ac36f0fe212f45c384209ca70214040864a9ca32e4c53f4e4f9c5617dc2fa8e4d96062ef43f14e4b84621d441c88e49943a0044006800f1219391e15a825309f216dc3d1897b12f2260c5d88909017e39165a3854b1c8710cc3214e418aaa156c54e4e3f8cf638a61fb800511dd389633d8e2488670f4c259851b0866122c7144e3d84a6242271dc8e112a2316c3724e1b9c36032271cc83310f938de07480c89c6b1e745534e338fea38c61b58e2f97262942716c7bd0f862aca715c7e10fca0d545814e2987ee23a44788b110cee1082713cb931475389625c8421000a23da711cb9314f9388654e86071535387e2db8caa9c3b35ac4964e1b832e2bca70cce1905760ac451b4e1994760ad45284e178f7a1eec5354e139c26385630786151551384e55e86071565384655c85bb155d131e26384d1089d383e0e98d929c1b276455c8a2b1c17191c32181251c13138c26f8b169c0f02b41a782929c0b2af42dd8ab29c07103c34e4e01845608bc0ac4dff831a1afa6f1c079099a329e384898903a930ce3db87b314e130960948648971713442174b278f6a1ecc5564aed956e16ec5564ad7948e2adc541812905720e8a500c72d0dc527fe08d80e093fb01b4034863093f713543b080750c6127e6347862f84be1e4a315c62f00ee18aa4fbc07300de18c24fac7b70f6229da4f9c5070d1a1e4a4f8cad7157215bc54a49ef881211224ddc561137527b634486b693d72c9c55b49e993b628b402f49d38a0a1a0420384790a7e1c044c485b10e3a2b4a4bac9c312ea274c3e649e78056101c4d749e58a7a043429c49df84c22d524e9c7cf064629642dd8a5693871ed43db8a6a9377156c55c49af805e0a9a4d3c031005e1afa4bfc14b12fd266e34087030d32055c4bf497592ea29ac3da87cc931f11e41f649898e0207dc384498782520ae41d4497f83e605da4bbcaed0d02103c23d870092eb29b42dd8a6a92e7153c6534971903a30ca4b7c79b184900664e3801892db26fc4b7496b93be25b24b2c9cf12d5256e4ed89649297278c4ad494793ae252a49cc9c3128d24be4db89389257274c4974929936624aa493c9bb125124364e5892692170dcc5c548d3935e243203dc9ad121500b6012802c8037006c4694039804a00e201dc025007500de03f80368023004403d400f801e01ea006c00d00f500664f9801892df27bc00c496d93fe00624b5c9f7003125964fe801892b7280400c494b93f600624a3c9f1003124e64f58018925f27e400c492b93d20062494c9ed0031249e4fa8018921b279c00c490b93ca0062038c071003101be0378018806300c400c402f805e0062016c02d0031234e4d3801880e701cc00c404d91a60132002c8d300092146469885080cf24e40334839927220e242cc95b10b120ee4ad883a906f256c41b483392ee20ca447c977111d213e4bb884e9203262448048a39312228a446c989111922864c388a09127261c44948e392fe238a433c97f10cd24264c7896c87b3263c1ec4907931e24aa462c98f118922c64cd88b09113266c44448e1933624a20f7c8e103dd03ee47080fa91972384465487791c221da455c9471155125e4a3849690cb251c4324905928e24ba473c947124d13064b284c090bb259442e414792ca051a3c5c9750f1523964b9878a91c725bc3c548b192d61e2a456c9710f1519f64a5867c8983242c26048ab921a1302444c9090981125e48384969103241424b43d991c60f62433c8e507b1219647383d8843b22c410e41ef915a07ba42ec8ab03dd051e444814681f7220407d406790ce019a42cc86500cd013642e804c90af215c026483b90b20132002c83b000920e641c8004906f20dc0024833906600125b0c68f16c1316e3e08c5a96df00ac5b74c2d8f2a30b26ddcae315712b962868ae4905700844154d438d02378a641c79d1905053e0a78d4291ff1ef447f4b9f87122e7a612c673184936060188d809237099448d4bf784ba2fda645c2ab191536762ac8bbe96d300c45b4412b810204aa052c01f01490906041824082cb00840b243f780460fda5b6c02316d90fe601183f889cf02142734aeb8d162baa01bc01d006d0fee01183fa982b1ec457c4b7b903636ea27ac81b16f513ce0158c14885f00c4217442b806210aa216c031085913c604684f4849f023427940af811a13c2013c027015d02ce01380b28163009c058424b8116092a104c08b049d04ce0448132826f022409b4039805a00e209cc089027100ee016803a83bf077c1044135811204d257ec03115f910460158410816b009c05a424d811609320c9c02f032505de0148176961b02246ce488b89362c32415c6750cee00140b2882b130e222a6fec2631b1937ee340871d0d3137e609482af074537de08786031beb01741b24df388ee1c026f8cc3d0c95255e4b289569bc337843d14def973a1fc26f6c171035d37ae3788698917725fc45d4de989fe210a6e9c6151535254e4c7895290c303f41df48558f62375c3a1806710c2262442a8dd30e2a1c4c0264de788020fb26f2c40b0d3d378e38e870109361a5a6f0c98d12f5) (ReplayFast.packedGroup 6 0x40408585b10a7e3afe266888a986b178c3f287e104060c5c16b804f13fa0d6c62c8c35018a303c75d82f093ff023c4ff4ebd83fe05da632cc650f453aee46589a49d731cd455a4eb78b9a172458a4eb5856a39461298e50992f057c0b18c969d672ed42914eb18b6e13ec12982b3014231c448a891d11c223042c782dd04f13abe1598bb781422edc6384ead89fa2c42638c56718e13aae5118b169d5319e4753c50312113a961f78ea38d361a5c750c20102ed3a7e7498a489ca30c7c723c16304ed23c647888e89c8b08fc4c34c198e3630646bf87e09c87140c57a4d7789ca2a4a60cc7270d021f8c0ff81f50d3a1c0c3838407099e306267fc35f10a5087600f802104f5051e7168e13028e08745528ab1157629844ee8a4b15a213e42db854f04a630fc3fa836b150e2e4c56682b518d331a43d14c3f8a9e13e44cf89a31ad60e6472288e2843b384c716821d15aa30fc5678abd13c229345538ab31c8e298a61fc21d15aa384c74c8c3f146e297c52e8cc7133e307c15f8bd2987f38b4709821d15aa3a641298d7709fe30fc5218ab9156e0ad47488dbb19fe2ad26bbc253153629045578aad09f20ad474887a3155633fe4bc867f017e2e742a587f108261cac35b4c3f84a638b427f8c3f19fe3a4452386c9158d30fe27f899f134635ac1cc8c1f11c62d1c2a58d7717a60ad451f89b1187d33fe27f8e2d198e33fa719c6431c4b2e6428d48b5916a25e26bccb470c8533fe3f8872b148e2b1c55f82b50cfe1e8c35b8cff12f135de0008aa3187f16dc721421d9c2638b410e8abd154e2acc531854f0b6e13e41298e99159630fc3398909116224fc48a8d76987f094c55384f9157a16dc2a789e10f4e15ec05084311956245405f88e11162152c2c686791c492b5e39a8c3f19b508767098e2d043a295452c8a5709f2153c2db8d791c65087673682531d32384c7168ad709fe087454e89cd143e2adc3d482ab1ca2267c6b588bb11c619e433d80a1195609e458885c30b7e0c7c4294e518fea0dac7284ad784a62a6c55684f91d222aac3d482ab01422b5c4cf8d6b1176147c13d8e9d87de056c6024ad78fea2e4c1b58a7c843b094c74c8e131c5a13fc10e8e9117262a0c1b58319181e125c56b4e998d021c6c3f087e30d2e129c745c10f0bf5087627f8e131c5a087449088e71762268c3fa836b17263a2a10ec21d09fe152c2098d070e561fc44cf89a51ad6211c5c98e7d1d173a2c53d421d89fe274474c821d10853a6e2bd87a6843b094c54f85b7043a3a663fa836b17262a0274bcd1d17053a5674a8a9d0aa22a3a74ac54f0aae2a2a745c0a11cd316dc28e421d933e268c6b588e3168e390a0a3ce2d028e087455d8a611caf2b445c98e67150d125e42389a4843b384c7168e69157a29345598a631cda094c27f8a3513c608745628497159619cc48b841b1cad125e340871b0d321f843f181ff1afd087627f825317262a2415683191466278433f87a70aee2a640948e8b15963a5443888bb0732238c5f983ab0a9619e433d809d02b6058c2098419105e2c4434d869910a6341c35d8af307de1c2c2dc845909c21cac0bc8369046e06e424b821c9d2b04a418c88d9128237e44c386470c960da411d85bd0b72136c58b4e8b8e363a2c34b4e699c2638b47348a3714b2295c2ad84ff172629441b58c0f133e268c4d28399168e211c2a58a07136a1e9c3d485770556294c09484190c8e0e9c1d185bd0b72079c11b8b169cd3384c71682d71cd2290c5c98a7f06d60c6415687f5134a211c6c14e93847e0ab41d04e699c5a39a2743c2c90f5d39a67438b931cd13a46339873f12123a3e4ce87f09d0f399c7434e8d89a610aa745c5310fc13a26206871b0d2d3a1e3d487a7059215dc353c6d114f1051e7098e2d028e2ac455d8a61159a292c56884ff04a60ad42ac87a312f625e4615890712122e743534147828e3a0e51b86cf14bd39c673887a2828f051c73fcacf1cb31b3c52648f3881a2a62002c005162223dc2108b830b7a16e472c816310a5051e7098e2d028e290c524855911e6396e4cf89cb983e31b2479c9b3140a39aa0a3ce13028e272c47986cf157123ce4cf8c1f11e60ad442048f3934a211c73e87850ce22a1473786730cf219ec4dd8a85133e0e642a5841315821aec35b822f13b628b472789d90ebe12bc41788f30da2108250ec507080e0fb24e5ce2d1d06241c61587850ce21fd43f8836b0e5639fc15a8e5b1552272c50e8a7d0ab2393c5e98aad12f219cc05f8aab1d0b36cc2a54e5b856a2e3c3fa836b06de1fc43538a1f139e288453f8e4f156e19e433d874315e91a9e15a8b8f0fea0dbc3f887850ab22f4c4bc8983017e2d1c2a58e5307a612f472d414784a638b40a38a43149229042ac84ff122e2424209899d0fe21a9c3958d071489051e1298e2d1d06242427f85011552272450d89cb143a2abc2ac82b50f4626044bc8b9d0fea1fc41b7836b0e5629f47278aad0e7e1d0c55588630cfe20cc35c815f037605e40a34e83933a1fd41b586cf1cfd3a0633f86969cff2a146638e6e9cfb0dac73dc3191bf1396e4318e5b02be20ca73cc36f162d39de3c782a29ceb094c27f8909133a1fd44728905116222dc49e8e5b122d39ce5968d9c9ce3220c4bc4e6f93b628b47278ac69cdb15343d34e6b8fea0dac51d8e4f198e)) (q (ReplayFast.packedGroup 6 0x28244db8bfd14a20ae450489b717fa3bb418b8a5114b2183c3fa89a51e17211c72f4eed8fca3bb43f14f098c1e2962738c7bd14c229642b28f09141226dc52c8bfd1c3239c2784ca61141226dc1b58bfd14a1273e2b2882d15e63adc4e784fd18c9273e04f84bd90a63bbc41744b7897a152a074c147096e2aec51080e91d862a72074cabd1486287c1298583139e29fc18c82ad01d22cda77cc67f0d022ad439f8ab681d30ab418c836b0f7a094c45b8c2b0d5a2e7446b82f105de1fcc3fa83a3042a12fc07482d8939f28844e78bfc8deb1cbc55b44b784a6051c37a84b714962b441598ef9150e0dac7814f079d6e31c427ec4fd105d3be677c8b9315993c161f7869a9dff1a0434c4ef981420acc2b387bd13ba28bc129858318da25ec6158edd1ca209ec0af8efb1df20dbc39d8ee69c1705440ea44b78dea094c0a384b70f021ef43e089e3146a293456582b30142382c45f8c2b1772235c63885b51c9a1f9454483171c89382e13c831704e912de25b8a4d0566094c77f8e0b15123c0e18c8c2e9dff153c5268a3313c2094c27c80a11c162a2418c8369025209e445b88bf185602fc5dc8b4711ae32ac6bd89870b9a1724416823b10a5382e51a89e317f926b65d98caa914f032c17844b79c1612dc45382b71491229e15984b79c16094c4538eff096e3b342b287a312f630ac67144b784a6160c010815f02c63b342b287a312f625e44c18bb118562e745a38edd135a3be477d87ef06de028477384b716321d0c32185c9192e216c780c9090a3e0f3c33e4ee78aca1e8c4bd8bb11dcd3bee2b287a312f22e743fa86110fe625ec6158edd118a2ec40af802104a63bec4628bb102c6057c01082530b923adc64b885b15e624243a28749042a19f41e782ef04e6147a4d6c9ad00fa2ff277dcefb09fa146c1e789089df720dc419887f10c6032c77d4ecd93b63b3277fca0513662ff277dc21505ed3be62b287a312f630ac76e8979173a2ec43f887f30c220dbc773c82d10c62bcc4298eb71dde20ca453ce0b1dce183c4534eef89fa0fcc28d4ead983e231a453c583114e094c3fa836b150a28442b287a312f630ac72880a11d5a09e477783170fc93bd625b86429d5b26f450780a104f6057c75648a7933e307c4538a851de315943d148a7933e22ec7288edd04a608744d28847133a23141b5831907420bc417783ab046e04f4065887d10fe20cc4538ee9037d3b9e12985831406292451d856506d60c6477387a30fe61fd44bd86111856231476e8e2785e23b241774e0b9c4e0acc5c98ef10c1e382a779c6870e05382e16b8eff1c4e3bcc7058ef9133e1fd41b58ef49df322ec1d5831706323bbc3f24e0b85ae1f8c3f083170b6a17a41d5835b116e22fc0ee8b9d168e1fd41b7836b137a283c2b38e0a9de7056c7798ef90fc61f841a98283166200ac34f4ef39de6058c0af80210c1e3bea77fc04f00a20a0c1ad87e49dfb1cd45404efb84a61fd41b58a0f1d5a3bd638d8cc715053ab63f187e1062e16d42b380a104f222fc5dc8b4718e2148c32386431d5a049424588529de700841298ef51df2183c7794ef99df22ff438d872f14513be638d872f13ad3bd630789a5108e39f477a871b1def1cbc5414ef584a63bd2778c60f1de12fee2f48bfa9deb267c45d821d1de71f842da8c3e9de31fc44cf88bb04a63bc418b8b369de31fc43f285b5133e22ec129821d187d3bbe4df8eed8e4e2cc2774c4fd0cf2238a713c60f1c4d30be0508df9185e09e2770c68f03921c0a713ce271dc23b1c51d4ee7933a23144cf88bb0632160c1d58ee91dcd3b864d98a050e5e3b82713c7f1133a23144cf88bb04a6389c18f8ee91dd7028413e4ee9863e26cc502825303c20bbc5fe836b1475389e3f8887b0b06389c773c99f11763b744ce88c504a60dac18c82f105de0eac09e80cb10fa3b9644781649dc713e44714ee19c9a291a76fc2af14753b7612983211dab028c13c46f5828e1bd43de87c115a22a9c56585e3186b1c6c3f046f5828e30d437a8ed515a13b6e008800d005d3b563078ed49db309e407582f09daf1b9424486ec9dab2a945258acd056a21044bc8b9d0fe21cac36486d315862a5c33f840d0d723b4e34d869702923a82768c19711463b3e0df8ec181960bd2735c6810e3e1a724e3c67f0d311bd616b86f513c628d455385050bc61f943f08d8704062ff438d8ec106b51bd637a89c69b1305e415446f58a0a178c37a8e6b1b120ad41568ece9b13178c3f287e10406141437a82d71da23b543028d8918b216ac029806d15a63b4c29f4ed58bc61f8428286f505ae1fd41b58ed517fa1c6c6638a289dab178c3f287e10406141437a8a1106b6361c080810b0b6214fc2668ed38e36222a768c5e30fca0c5c28286f504a6267c7658e571d9f2a14766ca2d17f939ae2f187e5062e1f8428286f504a60b5c5028a491b0e39ac4cf8e571c3227fe1aa8bbd16ce12a42d889ff0a7d39ae2f185050dea28146c386051cd5395e45d8c1f04f21e8c04d854d0a7530d60a38c351cad3b2e4d288471cf930d661a8a351d862a9a61acc35138f183c4e34ec9842a0b626c3c7e50fc2361c2d649c7938e28645fe8a7b1d8f0dac730c3191cc21fd2726ce2b0bce17a47264ec596061f8a61ac253186a3b0e2f187e50fc2080c28286f51b121c6c392805f1d83) (ReplayFast.packedGroup 6 0xe6421c86390a95219610981bf1e921b7c43288e495cf2a9c129832315ce264445d8c1f04f21e8c04d88f38a9a15b4479853c95cf2a9c69385b515ce23044c287a31e8315342b68f3115312b9e1918aa704a609e404d853f081a1b4c54c47499396160c16b80e913ea3d045218a9d0a0a2b9c15982d9943e27341298323170226444c588bb0d5a2e7413c82f10fe6305c075874905b12e0612983231a4e1f3c24a8b81126603b407b82f104f222ec4634ae785660dac53f893517262ae2499c5d7107624ca49aca9d04a60c8c49a89911176307c13c87a3013615343698ae70a7924d654e8323143e27341298d270f9e16d472b88c7126a03dc13c88c1130a1e8c2a686d31e622a3a49ac49504a60c8c2eb8931126a30747a1804c9e83272c2c1825301d20c8c16b89f51e823d7450189b10c1e1fd47b4c99d17aa23146938dd70f9e0bc41778f678b9e078c75a4f65801e24a27aec2d713ea0acc7ae4f63801e256a7aecf5d0a0a160c4418f619db2094c1918d270b6a173c30787f5133e26744d188bb118a2d1c10e827905e2026c29d854d1ca63c5276cc25306463b627afc57118d93ce6441858304a60c8c69385b50b9e3ce430787f5133e267445d88c5043a3d5a7aec2b31eb93b666eb8991131622ec3568ed89ebb285c4e2858304a60c8c7ad8ec90fea267c4ce88bb17aa23147a7cf4f1a4d3d6e6eb86a91ba13b26308825306463d644c586ad173a0bc41778ec90fe53d6630882530646349c3e785cf17022c54579873d0fe6267c4ce88bb118a3d5e78a82f09703094c5c04f55942e27142c18aa3056a21047a9c253064625ec5ea8c2b118a349c6eb8f4f85e2173c78a4f4185ae03a44fa836b1e8228ec7a78b9314913d464ca8b470c8d3d3e15b8f4d9362280c1b783230ae21e8c4bd897917aa30ac5ce8d271bae1f3c1d585cf03d6183c58a87f10e762bca7a0c9cb05ae03a44fa82b31e813d1e39f8ac09e8321542ad836b1e822e4c5074f418b063d1c22bc32304a622ec6e883ab02be394410e836f1e9a264c4c5899512ae1ab45ce8b4708ae1fc47a78f1510a60bd44508f4110593d3e1b785cf1e25115e1b78253064618443f7886315e620cc58a8ed108ae1c4c33c86e29e9b0c8c12988bb1ba239441d5821d06de349c3e785cf1e2a214c796882d0c223d3417a88cb134a2faa7a6c8bb043a37442e788531142057c7a48f4b8a02238a7a4c6dd037d3d1e4638991133e000430787f10b061cec1b7885915e621fc69385cf06461f3c6eb8253162a3d0e0f18ec09e772644129821d1e65215642a8991183e3cec4208a2a9e770c8c1298855132222ec13c809b132a2d1c4c58b9d0d5a307c47c8f3b0ab23d0a7a2c40d0d3d3d0e2a68aa30a0a14f420689f09e831d0c0df4f3b84a6374419183ab02be39442c18f410b6a173c79d4f4186de094c19184bd15e63b4479fc60f198d215612983231a4e375c2da85cf1e72215445d88f9183e09e404d8f3b0a9a15c479ecaa30a0a14ea79dcf3904a60874728832304f2026c58a836f0f462a8c2828af30a7e0fbc2068a9509b600d4796841508713ce612983231456285c2828f390a9a15b47988a129e731e8c4bd8c2b04f2026c29f840d0da6284a42ac001133e0c8c3e7870b06de160c79988c1130a26ec3d18c830e56215456386811e6f1c0c4bf86989e6b06c47604f33933e231c69385cf1bae0dbc12983230756394478a815f162a216c17a8af3115218440df88550fe13cc620685389e5b0eac7288f2982be2c2a792c4070a713c567288eb5907621fc0654bc7978e3ad24e5c0e913962af478a8a4c939703a416b89f513963c9452185831e5a0acc50f89cd04a60c8c3a48f290fe51d2612983230e8a1d2410a8ab7156a0bbc34388c7119622ec4cb8f2f87561f3c0ad8d2a9e5b290c50f89cd0b060acc795c25306463be460b8f29933e267445d8bd5118a3b747288d2705e2174c7908c1d10a53be6129832310b220b443f8ef91a4e1f3c2e985d510a62e0672881e3170222da77cc2531322262c45d86ad1e420bc236cca4304a60c8c55c82b51e4e25ec4bc8bd5118a2e743e782ef0fe61c2c36c81b10e563be43818ab69e4f14446dd4f258b96349c441c88313153c8e051827c9e3f18442e58d271322307c78f8a49056e3bc278fc5110b062b5478f4f219dba032a78fc5cb1a4e264445d8d6b04a60c8c35289b7056a28ac57981970196028c13e851d02be13f24dbc5cb1a4e26446b586a5132a2d1c4c58b9d183e22ec1918ef107563b747288a2b02be26da4e5c2d701d227d41b589cb1e36290c1598a7f05923c7c2a687aa9e3f094c19180a104f222dc45f88c11772265c3e7870b09f222c428f86711e3b0fbc34b4c0d8c323032421c61910862c6278dc5cb1a4e264478ccd6b1e2f153c63949cb9e2e290c52485cb0aca349c4e589909e2f0dbc28885831e2a273450f8ab9056a36ec767c2b504a60c8c4bd897917aa30ac4628d270f9e3ad41d58edd04f212540af851510a6215c41988b1183a228433c8ece9e2b0acc77ac5cb1ce3349c4c888bb04a60c8c59b49b7828e12f63088ef4828f20b425e8af281d3051c0748a63141229844db8ec314a927fe2f187e10fca14144ff8d86936f298451b8e7114be38c44db4f139c12190a788c73514b53c3e3978a5c9e1b027c06149b78f7a))) (q (q (ReplayFast.packedGroup 6 0x31b41e6897b13062ec46158b47171e09ec729815f139e216c58c8743192e3c026e7c3211b9d3c0e3de87f10e6a1fd445b88bf017e22c45a3854b0c960f4c2728e549d5f125458a4e2f914606fa27ec611139e0dbc71741b58b061ef4129860f0fea0dbc0da8a031362292451f82b70aca31b4050897b130630ac5a38edd04f2190c18f8e08836b1ef43fa836f056601244e28a17154615c463683cd12f6260c6158b4717c63c4a024c2b30f7a1fd41b787f104a6159c0508bc71e06276439d8f3b032e3c1c18f81631ca23abc45b84fd0d5a06d417a804901953c1e4ec82b30ace02845e38e0d128235ac45d8f0702be09ea781c2b30ace02845e387bd18da273c4c18b4709792f8e129832117c53bee1298f029c5f02842b382b30f7a094c636897b18563bec13d4bc7810a020403f864d018621c44a049cf8142159c159825318da0f344bd8bb118562e3c13d815f139d220e17a845783621c0a1e6c2b5178d03a61e680e914c6296422b88831c5e26927a0c3250f9e078c1774e2f908e38bc3d44f3b86de2bca717c2ab0592337c5284883879a03a416b89f514c6220c22b4cdf86d6337a22bc3cd14b228dc52f8457133e307c15f884088af0f3452f80e905ae27d4531845714aa281c4da8a59146e0afc2b887a312f6260c60f8bd5168e183c3fa80f106de38c42e78f3b15e62c5419287cf0e1638ba79dca6313ea2faa784c91b03a939b605481109c631fd41b787d10f9a190c25e8325091e2c5a717c6c90da6296c7118a5288af296422b8a5f1c6226745ea8e2e9c63115c52f88839c623c243fa445788ae0afc51b445794b2115c52f8e31110639b266fc31d19bd39b652c845714be38be2e58b911c5d35d6504800d0022003c497499b93361e4a22bca590b963bc42b2897b12f2260c5ea8b9d168e1f443e684bd064a0c9c6078a07136a0dbc579871716290f3607483cd08ae35d222ac4550b19395e3d1856d0d922a645f48ac49aeb29341598e051a4e26545a38991183e2af44208acf1c262e4c54481291cda191a22bc3cd01d2115c1558d75148629042dd860b1a4e26545a382b714921eac2a68dc58176191a6ddc4fb18e135d6159845692eb172c6e24457879a094c074832305ae27d422b8a43148216ec30588bd1a4e0dac4c88995147622ec60f8b4704f225d452482c90f5615346ba49759082290a22bc3cd04a603a419182d713ea115c5548dbb12ea22dc46086ad173a265c17887f50b0e349a4bacdbb06460b5c4fa83ab02b6395c554825305ae27d44ba870b1c261fd427f899f1e67238c72ec6710d31395e4c58b9d1c261fd26ddc36b14fe2e4c3a4caa905ae2ae43a48dbb1182265c4ba870b0d921b4c55a8a8f1c4719fc6294dbb86462ae455487490756056c36486d3156a2a3c5f4c40d18091d2654e85c11a4e264460f8dba88af0f3416b80e913ea115c76c88bd1392286c3a488b711822e744cb8f590fe91d2645e8a1b13923b64129832305ae3b243fa899d17aa23144ba8d2705e2125478a445786d61d2422b88c1132e349c2dd8e2288af1d241b78253064608741d58e5102be115c2dd8d27131626544708b9d168e3d6c2ad860b1ca6272a22bc36b143629f479d82c90f56153422b474986de1d24129832311f216ec69389911316265445d8c1f11c22e745a3821d075639440af884114562b8e7ad89bb1397182c25e864315e62c5441784850a06163247ccaaf11f226de4c888fb983e210247cca1b13920b5c4ba870b11f223044c2884091f3349c2da825306460eac799815b1cae23ce3c686988e93094c1918749117a272450d8a9b0b96349c4c586ad173a0bbc3f98c17042a3be245ec5bb0c16349c44d87f490cb172c69389911316307c5ce8ef117d21fd23a4c36b07f23bd45c98a7a89c31cd454f44db932222ec59b43f987f22a6c55185bb1a4e264460f8ae287f30dbc12983230b9626dc69385651322262c55789d9145622ec4708b9d0c1613ec1d587f10b1a238c0af84bb07ae2bd21e6c749149a0acc4e58749154e14145268a3313c22af42c1825301d20c8c16b89f5079a3b641fc88b711821ab44cb82f105de349c7b387ce87f32a9c26d8acf05ae27d476c8a3313c2094c191827909c2262c4ca86ad168e0bc41fc8f1489c30c8c129827901360b5c4fa8ed91466278469385b50b9e14ec29f854d0aee0fbc54c80351e5a140420b88f904a63d5a26dcaa709b623044cb89851a4e1e8c2da8f4089b72a9c191825304f2026c26d8d271322307c47987a289b70c8c1298aa705ae27d476c8a3313c216d42e78e57118e3d5a1e6c9cb0e922a9c2828a4d157a160c12980e906460b5c4fa8ae7159e0f344c8898b132a22ec3568b4704f20fe47ad84da87f3173c1fc44db84a622ec52683ab02be394451989e11e2a216c79682f51152084c0df86791e950fe655387a70a9a15dc54c84e1016e19321e6caa7149a14145738acf0b060c8c16b89f51a4e375c3e785cf0e16219445e88b711f602fc1e681dd0e2a2b2c340869902ee05343c943cd954e28cc4f08b1510ae23b43d3854d0aee2a6401a83cd06d239721e6cf4315e6106426d854b079a0fe226dc4db083210e27a1c60d15e521962da8a3313c2094c1d58e5104f2057c42d809b115214ec29f854d0aee0fbc54c80351e5a140420b88651e2a0bd447cc8c711f2) (ReplayFast.packedGroup 6 0xfe630783f901d20014525881b14760dac3de8e6087f3001407483f90e922a942898a8706d60ab477d451390ca183c2894ecf8826153c763c4f90a95144e4d18b47133e22ec6b589dd145e1ef412982b30142159c5f1851290cb183c3de87f50fe2331c1b382c90e561cd45648ac30d0e273c35b86b9084a063c4b5826705451d263de825310361d24432836b06320ab411f83a111b2235c46a88bb118a2e7413c83ab1ca20bc43fa87f3182e03ac0af860b0e7a1cbc50d8ed115e5219653d8a7d09f616dc432899f1d6335ac63848658c161ef475887f48e931ef412982b30e92267c4d189a511762d1c4238be31cfa29ec30780a1056622ec10e8a0f1ad6159c289c27b1eea0fbc0ad851311c619c434d47498f7a1d244328c0e9c4f099c132896c90cb0dac35347498f7a303c3de836b0c1e1fc4663872b0e6a2a0c54086870d721adc0c784251d4225b21fcc7bd07f21d24558860b10ca3b1c543486587f21d24432800495c7238449e49cf8da22a5a4dfc2b317c6394458a49b786d624d618c8e9291f70dac3fa474981d2001440d8749134a211c73e8a11007226944238e7d0d4e15dc4d288471cfa1b14540840d0cfe23e62288697089a129442ac4c5049d1d26159881b0e921ef43fa87f3182e182c50d8a7d1cfa389c39e88d910b222ec43f8be301951d2640d87bd06d629f44df860b198e1fc4541872b0e6a2a043a48c130d4d1d2634386b90536063c3c989f30a1200ba1fcc00510aa0fe43a48ecb11f11d263de8c0e87f3215400287bd01d2206c1fc87f31d961d221fcc0e9000a206c16b83f90bc61ef47658e270fea03143028c5890ab03a4002836b10aa23e6543886585921b446098a9690ab0dac40d87498a0a178c3688a790db315dc79843f9937e178c282872b0e5e1cd45418a810d0e3dc43c9826704ca25b46f184790b62046c31840499ece16aa002c005009229241598ab914920c8c3de82530db20fe455188650b96349c4c586ad173a0bc417787f310aa1fd236cca2b13b22ae452487bd04a626dc5578e11117a349c1b789911316265445d88e1173a2d1c5ba8e5102be2b8a024c0050f7a01244e68a1f14860ad43a4858311f22a7479386d906de3b3a47cc511056a1ef42c185051269012615b804890ab085478f4049809223ec4cf4049800a01243de8f4d181d012600288410f7a01241fc88bd1eaa2a6a420c5cb1de22f5c69343f98f7a0fe477a8854809300143de80490c1626dc47c88411392286c7a949b78a221ef442a8ed90a221ef442a8f38809314443de87f510aa23e42dd89b71a4d00164e780491ee6292415980049ef71a747bcc97f0e0d001602480051ee62b343078a490f7a2a8c4cf88bb1dba094c7bc8ac1145627644d18b47133e22ec6b580a10ace09e413d83171eea144c6388e910b6a0dc45634513992e144c27186429ef32924551899f11763b741298a2b13b2267c45d8d6b0142159c13d815b0cfe3c147bac5230a3e172464b4ea18a1a099c3c940058c1e01247508f75000a2b32706c5bd1c193dde58a885315e62c4439d845b0981001652480051ceb1b14560400594921a841598aaf145627644d18b47133e0e6445d899d0f7a094c3688a950cfe103434b8c0513761c6c0ad84ff158e39d413d854b1d5219ec05b8d7b00093dd67b980489d4301247b98a490d8a2b042828a490da22a5433f840d0f26301434b82651d413dce4cf8f5d983e3d7a024c049139d3d661328f038d1e1e4a72ac40d0b013836063858e809301243078f5d159a0b5c3de87f10e6a2b046638ac713b629243958f591ee22abc15987bd0fe21cd451589d90fea094c4dd84ff1e0638340b18e511cea22dc05f8e549e07094c0928f0317c5383627f89bb0f7a1fd451587f10e763cec39a89d906de2c542dc8e0d12820e644718e558a960f4c3688e549ee31a1c28285e30f2616ac133826508f2269a7acc62b0d0e14143c9826704ca3d644d34f5d9eba20840744f6f8d922b0a7b6c11b01313dae78085b09ebb183c02486cf1eb93d9e08d85b09ebb1ef46638a470fe21cd4522868714061cac12982d70ae231b44bd8979017e3d747b38a411eda13dc4848f131ed53db66638a470f7a1fc439a8a450d0e280c3c9826704ca24a41e38f6b92f202fc2b887bd0fea1fc439a84ff0a961b3472a4f678a0a178c2d58c590f2611e404a826512513d7631586870a0a1e4c133826512523d6623c8709131207547abc1910d713d2e325848d0c8d3c860c886be9e270f4c2a54f0783160a82780c0ff011e009a713c253063237e41788dcf918a235a634c2531b9d012602489cf957213f63678a42879b125458541b584a6389a024c1b509fa01245208a49147e13ec2db8565056e31a2024c7bd0fea0dbc3f882b30092271450b8aa3153615c463683cd12f6260c6158b470e762f8c79d8b151c1216e432140498f7a1fd47588049155e17342e489ce89fb182c50d8a41153613f455741b58f7a160c0da860f0fea1fc41b78f01140626c45248a3f0aca1cec57981971d6e0adc6368b2d063e094c3d183ab1e4225ec0f088c505e93c0678086cf15453c0615987bd0fea0dbc3f8858304a617342e489cf159a27645158cc70e761cd45638af31582065c75b8687063e394445b86ad1d821cac0d88d8e939f02842b382b30f7a1fd41b787f104a6)) (q (ReplayFast.packedGroup 6 0x3c1a074c0e91e921f1441288411d06298c52c8a370da235c27c3c3251f0b1c643e74d719ae2294a7c1c5cb1f03191c6accd6b1ab13dfe34b83ef1a1935c63de82c91ae13dde2a7854a9ae3304c3d68a550a9a172c7bb8d709efb35ac6b3cb471acd3dde3b487630c863dd668887cc9e9321045318a5901d22984741881b0c1e28dc528823f06d61ef452c87f5134a211c66ac2b919a93a0e4208e8297871b3c51b49cb8d0e1c6c79b48f39e0214fa420c005149a23cc1598a4d10822b3c4e588c1132e349c5268e05157a172c55385050b6a2f0a72bc1bf05dd2f0e5e185771ed12f0e7988f689397293419182531e92272c5264ae79ea2349a4e5c841159e2dd40ad832304a609e404d89cb1ed1105e20b854a939715dc2068bc30d35210655e82b510822a9c4e58d27132222ec60f8b7502b6395a4e5cabd056a21045538e050a0a2b9a479c00501d22b444e58abd149a206c544823f0632278c47949d38a9e2a9a479ca4d10362a24156831904a609e404d8abd11e6274c7a4cf61154d274e5268f5313a63dd2427c84f10ad23ce526881b151208fc18c89e311e62a9c526881b15120c641298f6091e7293440d8a89047e0c644f188f30a9a293440d8a89047e0ab418c825304f2026c1fc8e2d1eee1f647bf88d5055a0c6412982791e923df27bfc98714993df615683191ef93d2604d854d09ee3d2429e4f778a9a15047a4c40d0aae2a62479ca4d10362a2411f831911e6278e61588d7130d23ce526881b151208fc15683191466278412982790756026c0ad89e311e616d42f18e2d15663ddc0938f490752211c4a44f77855a394411f83191eee3df449e88d50c860e8426f84e306d22c5a7bec3ab02b6094c72e88b09eef0ab418c823f0a063cb427186431292353e423898691e723cc7ba49e390362a2418c8253149a0ab413c809b047e28d44f1870b0fb21c9438d87271596017c0738f7509ee353c46a89869eeb14fc7b9c40d1ed31b4454c4d4f8632094c15680bf0f8208fc51989e11162152c33c867308263cb456284e31a0e1cac4c38d4f0ee93d6e06285b299d3056c6744f4f8cf220ca7a4c12701ee191a4e9c5e31c25272e0028e7e87f314142f1853a85b319ec419400587f203a400289cb1576290c50f89cd0f7a274c16c8a9d1e92305c3f9873d0646094c1598f611182265c69385c11df13d2654e8323143e273477dc253133a2f544628d2705e23d042e085d30baa3ad2717c1451e910b661598e2f0a221ef416c85831c253b3e45d82789c5f0c8c3de87f5133e267445d8bd50f9e1c2c3868ab70d021a640ad82b316e9274e074800507f2272c55d8a4313a62a747178323143e27343de82531ec223044cb8d270f9e174c2ea87190c3239e2717c3f9153a001407489cb15760c8c5218a1f139a094c4f38f609b07094c1918f60978f216c454832304a63bea4f3c3230f7a22dc4608b9d132e1fc469387cf0e76174c2ea87191cf1274e074800507f2272c41282c9137f290c60984dd8da22a3a20ac36f04a60acc4df8dd116ea3cec499885702be137441984151eed272e5218a1f0f7a094c16b881b14fe0dac18c82ad1b0622f646c88d711aa22ec4628b9d1ca20eac1778c170fe6057c10a874995e61cbc71743f987f21d2445e8a3f0b96349c4c8898b07322e743de860f0fe2331c3958735148e29143438ecf0d6d22f63a483f913961ef445e8c0f1362280c19182531ed1272e3a4800507f2183c1b58a3b05920c8c4e58d27132a2d1c5c18c131479272e1b387bd05ae16d42dd8a410a0a272c4ce8bd50f9e1c3452386810f26099c13289e71d45272e28289b30fe2331c3958735148e2914343879304ce09944e989ae8e930fe4002874913961ef445e832304a63d3c3fa8f73178d3b263548d26978f0acc5e387bd04a63d6c45e89c51d913d3e1598bc704a63d6c191899f133a22ec5ea88c51db23d3a4e5c32304a60dac4e58a7b1ee7172c6938f71932222ec7b0c2b3166d272e30789ca9eab1aa413c4bc7942e172c0508567178d272e1b783230f7a094c1598f5b1eaa26444c5899511761ab44708b9d168e3b645ba82791ca21fc40af80a1142e0b24663873b1e7639e476885c51dea272a7aac7bd04a60acc7ad836f0646349c3e785cf0b9616ec4e28a170e1a1c6473c885b0e7622a43f8899f133a22ec4628efb96ea3c5477d474987f21f14074874910493d4e2828e129e9b14042a547498c1e1d2276cc01f004209f2432cbc50ee91d261fc80051db20c8c3de825305663d6c1648749133e267445d839917aa087469385cf0b76286c796855b0a023c4c47147498f7a1fd43f88cc70e763bd41b787bd04a60acc7ad8749117600047288e0910ca3ce62dd8f279a4e344432148659436219278fc5bb1a4d38260428e089df70bd40af81be9db314142c183f906461ef412982b31eb63b644cf899d134622ec5ea88c5168e2dd410e82791ca2349c7b087cf02be026c2da85cf06de14ec2a68e531e2a214c17a88a11e9224242808f2c9db3160c0028ed907f13bd62a687ac9db30b243de87f50fe2304c2ad8cc70e761d2445d800110ca39863688a1290cb0acc5ba815f1ca20c8c129836f0f7a3d6c79d8e09137e3b442e78d7911911d261b787bd04a60acc7ad8323128226447298d270f9e20b42e787190002214a289c2af1df5) (q (ReplayFast.packedGroup 6 0x24cc30b8e78882f1ef430a8b8087a70c8c3de825307a615342ba8579110613043fa899f133a22ec1cc8bd5118a349c3e78f8705e21c5c159825306463b64076885716ea057c78a88330b82162420b8a8a89830acc129832311063e3400084c1132222ec7b08e1914f5220e0408a171872284a260c4551a4e17044d944558da22a2a1e9c3230f7a094c7c683d30fea267c4ce8bd5118a349c3e782f10e161c5c22d82b31176094c1918b7502b603b476c87bd1e2a162479943d385660dbc7c683230f7a094c75d845b07a626444c588bb0d5a23845ce8b7504f239443f88cc702be1cec57988a3037e0bd40758b151da220bc2e28e4308a9116e5e88a0e87a71ef419187cf0e1a1c5c6938f871f1a3aec1b78253110639e442b873b0fe2267c4ce89a1117623145ba8bc702be20cc281845b11c60f4c3b684c09d772f444de49b38646349c3de87cf1f0e1c34441871706de3eb44f3873b178e3aec3f848838f7a31a445b8b9d0ec61fc220ac0c101d210544d986150566220a453c3230f7a094c6938f870baa174c41d8b1510fe2bcc766899d118a229a441c6cf110628ac4ec8fb313163be47dc4fb38d9e3edc441c32304a63efc4c888bb1f66220a7dfca2b13b23ee47dec6191f6130e60508f6118722fca7dccfb3154526ce15989b30d9e28ac4ec83230f7a094c7dc86171f761d264c8898b11761ab45ce8b751ca20bbc76687f302be1d227ddc61706461ef41298d271f0e161c2e285c705e22c544658af3134a3b327dcc6cf145627641918253155e3ee44c8898b11763be413c8aa301363e927dcc6cf1f6f28ac4ec83230f7a094c31a8b811df23ed645b8f609df31ef45ce8ecd182e3be24d9c2b30d9e28ac4ec87bd136623044cb8d271f0e3ed455786171f513ed62da8a2b13b218147da86191f593ed65518f3d1e0231624d9c6cf06461854129827901362abc7d288839ec22a8a20ac0c101d21054367888313663ece2b98f92882b03a406082b308293ec63de8d271f0e3eb62ea85d31cf13ea62e285c71cf11056441841513653e564c588e10b1926ce3678d831545220e19187bd04a622dc46086ad173a265c3fa87f1198e349c3e78f870d9e1cac39d8ac70e161c5c4ec8a2b0d0239e40768882882b0c8c3de82530c6a087413c809b1f4a10543fa899f133a2f5446286cf1a4e1f3c17782f114562abc2da8c690b8a1c2c38681b10b1214ec2a08ac71e5a238c3c68507081e19d4383870315821d3423d441584a60c8c13c809b1ca2087428889b3133a26845ea86cf1a4e28ac55785b50b8a15042068415152937463678a2a93671ef43f8873b06de2dd40af8e5104a608746e888bd09fe26cc4c588e10d9e28ac4318e791066171422a49b384a6374439d87350e560dbc19182790136394410e8d270b6a171429d85411d561e3428485070056269c728836f04a608747558367123522f63678aae818303a416b80c1117a292c50289b310323ea43028f950af218545208bfd1f593e9e5dc88e49f2b181440c82d71f2a3e9c30a8a409f5f08e41d04fa98f7a094c7d48a3b06d60c643fa899f11763e642ba8a3f1f570abc59b4fa990322e4a7cac8191d0d22f606087bd04a603a47ca8e191f5228bc543836b06320ab445e4fa98c0a0b5c40c8fab0af23ea47d6c5dd0fc21f946a4820306b6040408385af0cd6130c0574fab9032181416b8fa71f513e461b58f909f531ef412986190c2a29f450d836b06320ab47c888d911ae235445d88c5173a0eac13c8e5105e23b343f9815f01d62bcc3978ed09f4f177433487e10fca041c101835a9f4b14142ec853a9f2b03040748f951f4a3e345434fa59f1a3e642bc86a69f470f8c265842a9f4317cc3f24f8d855a3e327ccc8190f4d3e560608e1901d10b6677484f905b2238a737c81f0af23a1a72dc7f1198e1cd455f4e19903e2e4a060c7bd1cde292c5248e5b147638641b580c10fe61cac3978735148e272c52240c18632094c4cf89a51176307c42382790f4603041d14e5b9cde396c5248f078d9a28f272dce6f149603a440e8a491cb626cc5028a4b0c2a2ff45204e5b81d220744d98a050f7a094c16b8f07147e154c7cd8a471cb6331a783c81d136628142f689ff1c9e290452384ff1d223e6452248bd917a3e42737ce6f1f293b363de836f1d3f1cf43f94bdd8e4a2f724ebce9f155a275c5fe4e9f9f361a0438d802900561a722cbcfa1011202342cb866e9cdf3a7c7838e6f0d9e2b3430a8ecd155d3e86044808d0cd93e7e33989089cdf3c1c73788409f3b139c02689129e47094c1908f229f3709d41aa89709f2f0c5c1df4e6f81d21b3c15987bd04a60b5c7cb87f1133e26746b588bb1ca22f8c51589d9056639bc55180a10aaa31cc27c827b0a3e24240af83cf09222c2a737ca2d13b617b473789ff155e13fc7488ac11f33388c3928bbd0fc93e5e395872f0e6a2b1c4e58ac09e0f3c1c7cac6cf1f271b4454a4f8d8f7a0dac7c884970fe93c1e0748f071d3f3e3474f4f918632397a7c7c9cb153d3a7e15982530d9e1b145428e9f15820c6446c88bb07563d840ad8be915453e361b586cf15092c862b98b209f17028428f4f898ae63d262ec85051e613a7e54283191d3d3c1e40e88418d9e2b32074c84114c6296430780e89d073e1c74188530b9e1c5c3e64e838ba20c9c3e84d7184ca) (ReplayFast.packedGroup 6 0xa480a87a91036009411650158016001c0048c0713b6402c49582cb045b1b144944057908e247202ac22d032500ae117819280530154015805700521a7c34d86810e51404e3e7901197aa235a807c191055140363db87ce842f1ecc3e8420b842e082c1d0500b805600a460247718ee20ea2804c347052d401e3d98f9ea00b17043da87d0a00713ec2e0851c9c8f0ca472341e5865209dc0f283a0a003172c6934fff865209e27fec1d106293fee46b8bd518c13fe611387029fef07441c583149feb0cb41d04ff383ae0c4a794c1631e513b561958ed49fe32f4c60d83a28833186420c854a9fdf1cbc6ae4fed865a136a7f5c32d0142172c2b38279117e22ec5dc89910a3a1e046304fe9814215544d64fe79eaa1f3a3a1c74310593e161998f849fcb178c7f1c5050a7d3f8630587bb0fea163c1b38fdf818a0c3a7eec5d30f993f6e1e584609fb32f5c77848cf89f63f6219bc83b119e0cda603c02b00521b046034fd98142279a7ebc8b112f13f561a0830c9fa708941254fd1856e136a7e7c4fb0a393f3639d86190ff13f2e4078804891b122c2468ccc81df3f2c1d180f301de32aa7e5c0f901ea32aa7e4c2ff03a9116e30c845a9f8f04ac0614fc58c3e20227e1c60717053f0640e87e49f7f0c8c6f04fbd830a0dec1534f4986d63d227ddc1d10e0533ee3de8cfa9f731ec46304fb7823a046c188402580aa00940148fb5835606bc110824c9f67174c5854fb18af21e9a7d6c8190f51347627c8c6b1a3a336a61ec7f1187a2e0a712ce2517053e76226885508a13e462a7812919fa31ca7c5c32d0c9a34443eb4f7186f220544044f4984c6249a758ceb113213cde458898a9e670dac2894f2f899a16c2635c79f18d53cae38f871d00bd3c8e1f284c5085d3c5620e841f15e93c1e1ab835900bd2dce3f187e106ae0d645b948d18fc61f8434c810f11a13bee1a4834b1afe017c25487e09da307fc7684ef989f215547c54bb389f215540508bb30a3d3b661ed842e9da304041b24ebb861e07d418a4e5198060c4c1148dd89c870cc409183a8994f1f3c3e68331065e12347ce4c91822e04ca61cc4030f8629b25e3c1730e3e1c7414882950216017a5c0c7b7080629b259bca21001e00344b24b19858a0a824f3c3230b8226ce13c8bb50a39266e344868b128d229e0c482cb0355228e3c78ca68e9315d4743467d881e1a5a20bc61916310b6627d858e828b185455840c18f7a094c07480c106460f4c50189b105b2051420b867d0fea3b343f98c170c2a1cbc0508067114e22a44c8898b11761ab413e81e105dd105e2a689b114061ef431a8a3f0aea2924636841712f61d243fa414594060c8c3de8253028a19f43fa8ecd0fe6305c395872f0e6a291c52288a31322262c45d86ad05de0bc442c806710fe22a40f08f230c2a032a451c68706461ef43e7870b1e6d19f64d88a0306463bea26dc56b014213066368437965a09e20a2c9b114060c8c3de82530c6a28fc21b8a49028a1d244ce8ecd0fe6305c395872f0e6a291c52284c11322262c45d86ad05de019c45481e116ea0aac3d582af103e28ea0f0c13d03c206fa260c6871362280c19187bd0f9e3eec3858a410a0a266a0a2c9b114060c8c3de82530fea267c4ce88bb17aa231469387cf1f0e0bbc17880ed0e2e24cc42d85891122238c0a2816516ea02e605c827c886f26c450183230f7a094c31a84171d9a1fcc60b84371322262c45d86ad05de218c44782b704ee04f40f08164886f0c8c3de87630f9d105e1918253133e267445d8bd5118a349c3e78f8705de0bc438b80ed10b624cc448858911c605140b282b704ed0b664d88a030646094c1b58a3b082e2f442a685750af228fc51e80a109f20b643f786191f6226444c98d6b11762f14639851f04fa3eb438c81e5086e1dd216cc4f901420dbc19187bd04a6279c13e845b10c6019c7d889911ad60e6416c88e30a3e152c0a083cf083619f222dc73b0832324220bca49082e116c15b84c1147e15344d88a030f4625ec5ea8fbc898315cc783445b856e0c8c129845b09b626c45018fbc88b70c8c1298a3f08b628fc4d88a0306461ef431a8d270f9e3e1c38b84c10b8e29047a48f06882f292415b8416910705040b244179362280c1918253082e28fc4f38b36882f0c8c129841708b7264445d82770d82056c3668a4517d228f220bc3230f7a094c3e7870b0e1a291c34087630fe2267c45d8277082b056c34c43d3818203a420a83d308b6105c2ba857900020acc12983230a9a220c22a8f710646094c5c08fb4882f0acc20b474986461ef41298bd5118a349c3e78f871f760bc438b854981da24ca20bc549082e000419187bd04a6228c3a4841700022e0445b89b29703349c2e08ef89367360c20b48a38f7a019430b8f2a882f000420b854986461ef43628a230f4e207c5078f9111b2235c33f88bb17aa3cba20bc3230f7a094c31a85490e92105a2a4c7bd0c2e305c44d8b8088b70f4c22d85750af2094c191854d1106000422a86191b0623044cb8fb088b70f4c2a4832304a63dc41b5845b1d763ef22a4c2b307a60dac1918253136615244c888bb04f2026c7d2861517a229f22a4c36b08b63aec1b783230f7a094c31a8d270f9e3e1c38b870d098231a407688b70d5a0bd430c8f3b114606fc0a28549116126ce5e88a7a8983)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431e4228d1b14311dc63b8864a89b70adc26d8b4381422d0a1f3c3e7085d431640787e4a187178c14350c18b0214f285fc08d010e103422550bd81be0c4a173c2e7144942ee6418a349bb730ac5ea833504fe08646ed50b98ca618c285bc78f058e0a8a85ac5810a7135065088b9114193286035806900da172c2e08a210c3e39225b9cb73145a19fc69a4b738f1a0234043806900da014c1418ca10a9a19fc34086830d0a28a423e88d3216a285436c8579143210bc51084f908960fbc3488b7313fa18b42d880df141a1f046498a310b9635ba5b9cb730cfe28943408a29216a285404680870d0601b4650842f08961a443968d410d260fbc3cf82830f1a1b6450c84f90af22884029847d0a9a022c03580690b5639243df85b71ade28c46a887e10fd228d43d2881b062e1fc40d78a11134a28144238e449adf1c346b74b73994242d450a85791442014c03686810d0611f4141878d00d601a430285ab16e542d633f8944a1670c5c13f50b18b962c92855d0ab131542be06f85b099431eb433f8a250d8a3282856c42f089d42ae5ce8c8298f3022c0448c78a1530adc1d550a787860de41b150a58ab62882672c56119c9428e18187e8a13f141c7924ce5a13e3392850c08d0112181430786671441427e84f8a250f3202340438d05089e114450c841307de428c47389832141428e27c909f144a1e6404680890a9618143078a210cce16d428d8bb112f6428665d87a2a13f1a84046808700da1b1c84d8a14a13b014402987e918b22b4c1a38f00a137113c76c8450913322640bd4d91811602246c850998e3a101438084d307d9425e1608292a12b0b2c3d45093868e09741864055854a01541514d5d8f3635726e7cdcf05dd42460e98706a1130a54148810b2111423e12e8291211b0d0c1a2805ea117097c342829505221a6434d810b09524226101805e979f289434086990d362f1c12f82610d9a2f3c2008a90a10f074418682310e053a7e18985a70e0d08361068e9e864f1f343e88717064e214a842c2d10071420e2bd90818072112a83fc55518e541f648289a2a0f71a1434e50798956043c02f50778a0620ca83ac3490fc5386e2ca858d01da386a839cb0306b21f92838c1870d7141be1c18808a0db2044835c7570702201a71dc81517b5306e3df8e3a8c7b18f43e8863b0c6e0e8c60d87a28c7b26444cb8c1f108e1e8c31e83a2a0d31fcc60b820f15e5419e35c86b7084a063c0184f2f8a0a3cbc62c50658a9e028c8308b991955418e27185c92075418609385cd0c8d417e3c882a49e471144791844ca0bb024c059505b8216009a82cc6c314a5415e3968a5ca0ab0a540498c8aa0a7203c4f44f4d847a2c5a795c9f311a50f261e48f4c9e0f01ac034806d09ee14142a58b738c0e3922003c00716e53bee0038efa9ddb001c7834bdd800e2f7276dc0071e553b160038ec49c9f001c7274bc7800e2f1a468c00711a1361e0038d869c9b001c7764e2b800e39325fcc00717f1383e0038eda93ff001c4ff4d93800e38aa60cc007183135fe0038e0e80e3001c038406f800e01ba4d7c007135d01ce0038072805f001c0174031800e00c24d3c007134d35f60038d7e9a13001c6be4ccf800e364a645c0071a112ff60038bfc92e3001c4b84bbd800e2ef2598c0071661017e003805e9647001c5914b03800e2c0a597c007165d27a60468089199d151e288805300a2013c4f4854700da01a40358e4909fe322c2a6808d010e15fc050844b07de147c5d88bfe8a8f01b4034806b1c9213fc3028c8b0a9a1e64209854b11ce151a823c10f02060c42142c007050a1e445e7895b0db224e43c7802f00621aec7a4c6c3125527de3dd86150fe10a1682a82850fb227dc5c6893893ef001c4fb4285a0aa001c14285ed0bea01cc1278031005a3d2449c8577089d3d26003828513ef178c48685ed12ca181c27f85b50f1e00bc0188557170625041cc8c6b208d0a163c787e10fd2414c4b689f7121a415440688191296259481e8f490f76182c3fb89a3168e0a1449c855715b10a163c88577050a14ea82acbcf12b5414624d847a9f9307d47e4504b83f60932142c10b050a009a5e7c0070f1e00bc01886c1208d27de00387e10fd2414c4b6878f00de414430289f720722064329894b12b63e9481e8f490f2a41545e787f893ef001c03787e920a21f843c789f7101a1ff44ad89a72095415618b825101360a1449782b104f127de00389f6a0a7001c1d783b5135d41463c885ad16c6413e08080e0a09b1b3c0b98928a0971b04495504983e6075281ec0072079411e35d892a826b042409a50458206038a821c4b515e5410611f8cd4a07f1a1c35f503d8e561cd44d3892a9f37001c7cd503b8c1e190a81cc80f0fc140de19687d69f3720747cd5035858e0dcc6fe5033800e00bc1288253190e249a818c37f205f0b1c1534749903e1d22764cec916e93eee343874f1f7540b63a58806a0571854663502989fe181c2a550238826408a813c5b518c1409678a854a9ff3064c1178ff8a0471364225502187120a8a80fc5cb1fd61e24638501d86ce0a8a80dc7bb0c2a1fd280cc5cb1999405e2bc844ca02b19dc419500b8b56301e26a870093b71d44313880a845b088c12640298b9631c2012c9910017307c004c55317a5001e00580070012301c4ed900b1256) (ReplayFast.packedGroup 6 0x28a44bf8e9f0ccd41361cb8a2d18be28946608a05058a34a63d6857919e71b4450a4c5f872e28b462f86c51409317e1658c5f0f592ca6045808705560ae41578cf2872f433c1cb457fa0a628421cfc07d1356013458a891315e6139c39e820d0ee90e5e1798a310aaa2f4c4c2884712f21e8467a806900d601b44be85c11c92174c2ea85b50c0213e4288808d011201f44d59053142234a48698c0d146a187c33390d70afe2c544268397073e37841d0870d06ce2ca4514439f92f202fc25b8981178a0cb43e58a090eea413425a854a872f10c41288555047e281401b83970ede37821cbc397073e15545e989831852030c7f880a1063a282450682c32041434e1798a310aaa2f4c8298a1112f202fc67a897d0b82174c2ea860109f201f44d590d321ae2c5486a50d7865e1c646f050d58fd618d45b989370c36152c20986cf140a1b045748a24a1a71e841799053104542861638d8ca0a7022c04386c10d9e31fa826c41f144a1b3c6208a04896f12fc25b4c0d817e2e746064d2985e60e543d08d2910452d2e2868b4a9a5318041798a311fda282412d839500d201ac036897d0b8239242888b7300a2013c69483611a6b3554286850b0162234c0b682969a5314444be806900d601b41798a310b82392430f86011fda282412d855519ea2dcc028804f00a60e244058d3514521ca43ae8ae50e1a1e4c0588d290a16246c82682969a6b096c5b98d550a1a142c46982a903a636dc18a83170b5233943834cf580d201ac03682f3146225f42e08d351c9125f61798a3100d601a40368cf51c9225f469ac7b10f6e1ecc51a8a0d1452187c4098389165328b4405874b1a6925f6300905312fa28d440b881314222114516497da0a618044be8a1509f21554046808719ee28b414185792142114422783ef08262ca2867ccbb1a6925f6034806b00da33d4724860109f215541798a310a222dcc21886cd145a0a0c868897d0f9a26446b5851b18e60fbc504869b02e6368e3688a0492fb2dcc029870b0e1a28a434b84110a1611e42d5897d1b45414e27c855505e628c45b9897b1762433a67ac60105e628c43da8cf5146a205c4098a11145a211415e897b17aa1f343859052a19303241e5859299eb0bcc51886010aaa022c04390c9103e28b467a86150f6a13e42aa807d135625ec4bc8bb117aa241c5ce90030a3640143e6858d0fe2027c24381ed0e761cf458b50c985e628c42aa8a11219228240448583050e023403680690fd618cc33386150f6a208c30084f90aaa0bcc5188b7300da15e450a8cc5144a43443f8872b04b6341c3c983e5085543464cf899d1ad6433e5ea851b219b1f34865c3ef175143262e080a11f72427662690029ab72dcc2d6879304ba356a829c4fb0b8215ac5b987a312f62ec4784cf1d0a3534a618b82f314622dcc028804f1bc21e5451a881706ca1b3c7844ce58e160bcc5188b7300a2014c6f087970f2a289451a87290d9e1d2c6944b9b84d2234a569c7b7063a1f3a3f6c0b1052d151e19783a085e7151c40c8a2d101e339451a806b00d201b430a82f31c91193e23c85aa8a8f2b4c516864f15a628b42a38a350f2a1fb40468089219a19ac30285970a9a1c6c5148b9b198d34ce0ea87088a8f43343f28ad3145a165c68d909d15a64334829808d011219ac2cb8a2d14320c5c034806b00da392427f87990c0a15345b9808d010e15fc2a3864f14120d445088bd312f625e44c28bb1017e211c2a5841308961aec1f781891a66147a863c23f075142765698d3514592b4e3f690cd0b2e15d42bc8a1515a6414c3f28945062e2dcc84e82810f51427650c806d00d601a46ba8b730f520aac84e869b16d60fbc1ef8cd71765427634a8cc116e63a8c6758d3916750a0614482810d362dac6a6c3df0f252b4e2cb85790fda023404490cd0cd601a4036863315a632ca674c2b317652b4e50a8b7300d601b438d875f0d86289468386b908561ea428583db0f261a6c140819f19d51fb686687e089b725ec5d884da85e70224866808d19ca1814333881d142228d43ca8b7319d2286462c8505018a16ac863897b12f223145ce8ad30e360dc423c83171a9a1cac3f687ef0e0606c418182f31419353651a879516e601ac0368cfb141a0bf406f830311a61c0c48d876095a714142d58c5900d60144027806d00a628a4445847d0f721cbc29f8015002e1fcc013909d15a6075c1b3825d0fb60c32674cce5103a01ac03690c9219a0dc438d8089011a1814333854d142228d43ca8b7300d601a4028804f19d228341ad839306d61ef46a687f3133e307c3d182bb1e132f945024d4d96e601ac028872b0e6a1c0c7848a2499d343341b883170e361e545b9806b00d201b41a38d75056235344bd8bb1185633a2672c81d142228d43ca90cd00d601a40368ce506d628348658cc714521c6c1b88317068e35d41588d4d12f630ac8674ce98ad6028426d8ce904fd433e5b986c10d9a1a645128a1502b6388c13f80a1143135363ca8d4ca19728d43ca90cd00d601a4036899f183e432c1b883471aea0ac46a6c7a30a9a35344228a18a19b177414350cb80d601b4864c75f16e61b043678a251a5331145024ce5946a207450882bd0f2a01ac034806d19ca196c863897b12f226146158b9d108e331c3fa8a290f061ef41b88a0d062e0d1c1d18d291ae9)) (q (ReplayFast.packedGroup 6 0x1edc1918fe68df7096c37d82f314420b9c50c85cb16e601ac034806d1aea33ac2b380a10d360fbc75986fb140a0b9c50c806d00d601a46ba825116aa3d8237dc2e714320bcc51085cb0116021c035806900da1e5c6ba86fb15d6284416981af02b61f344c888bb04a2028413e8b5586461802575c06d00d601a43cb8d7504a20b9c50c82f314420cb457c899111762bac1558fea95d709440458087035e056c77546fb8f6e18061318a0c85cf01ac034804f00da33cc1738a2d05061e5c30087b30f6a1edc5148e49141a1414595826904d6234c01384070a7d18061738a2d05061bec6798aeb144a1e7c6af8a150836180429f8b650a7518061798a211abe28542b7806d00d601a43cb8d751a7e141c2848f0711a624843008bd505a6318450846fb80da01ac0348cf305ce28b43cb8d75009e009c00a8b970df51e5e045808719191bee5b9804f04da2d5401342e795d628941798a2100d601a4027806d0f2e0b9c6ba857118da1bec15b897b12f22f546158b9d1b62392465d80271e02024472a87cf21f22be418b8a0d14223d34187860506ce0de43fa8a349cab013c01380910f6243a451a4cbb80d201ac03682f314422bac51287970ae20b9c6ba8c6d12f62f546d88e490a0a1bec3d0853f18f3395429d42e798f22bac1734c7985e61e8472a8cf302e62dcc34d46fb85e6288437d8f5d13211bee2da8d03206e349c3eb8a351422283418b86fb18f12bae67982f3197643f400a84070a0e34ec57590c1009e009a87eccbb19e606245b9806d21f710ac35d4b9b84d62e6a646c173191943e619187cea1ef0b341484aeb80da0a0c87b853f080e234c2158aeaa1ef013c87b85351a76009a87bc04f175e009a65dccf305e628845b9806b00d201b46af840d217e28b434d8d3b084a056c0b48d750f3232ec4698f5f0a1225ec6158b75141a43d6135879299e7281467986cf145933ce5028d5f19e543ce1318b2a99cf09441318ce704f143c61a387e8a1df074c38150a781160224028804f214e0f12876c181054134fe1798a2100d601a403685cb0b7634fc50c50eb86f2201a874c7b7141a1e0c036806b00d235d404d8f0104f20c5c196830f06f22842872c01321c9439e4088542a1cb052464545978b2e3162871c2f31e0e2882870c2f30ae22882698c2c11a61437e3958c82a1bb005401350db9a2a1fca86cc5cb1a05346e32385b71a363922852c2f32149433e0f481ed0751414e24a848f0c993cae157901e9a8305441544d3f8a0a392258cc25b1631346e504879299cb27f42d54a098a1a142c46946018116021c0d781490359165e034804f0b2e004c0e980e08b2f01ac02888d301be07521cbcb7316510bce046839714320bcc50a8573010e11441cb8a191a7e0bce1798a311a36433c50687b7063a180451682bd0f32282451a855d17a633946f0897b1856165a504c60120a628b22cbcd1b0c0228b415e82f31462433c506831d1a820e5c50c8b73011a02243868a290b2e199c5b2869d02b60eac50489df04b605b47954b6596e6149c2038b29972e1e4a2cbc597072e28645b9806b00a201b43fe861f0e0625dc5b281d48c03433c5068d1b0b2e204c51a836b011235040468397143215d4333860505e628c418e87b70c021fd44d2884721b2281411f8b29074143661cb8a1921ab15d4869c2cb0f59433e2cb90cf146a204c37050cf8112350404683971432414c51685750cce1fac5b9806900da18cc2828d60a0a7165c3f582f31a360e543d08822a09b13fc30a8c6a9e9b037c62c4e9f8b8e171458a4d918ec21c0a68dc5971422207c3704597872e28642cb85751a3628b26a0c397143217641434d3186e6364263fc08b010e1b1c3698c7e9a531e543d889151ad62e744c887f10ec6340a67ac331196317543e84ca18ba60fd428d4c5f84723d324f4c58d0f9a114c3858700872f0bcc518808d011201ac034806d072e317c51a8cb10eee1e64516828318fa19ac4f48a110c0a32847248cf5122a35ac470899105b240145c880c5062e2cd45064cf58aaa34c2658cc5f146a0e5c2aa8cf51a5228b44228cb117a534a662f8a35072e15541798a31011a0224035806900da0a0c33589e9194239243da8d29132235ac698cc731a6134a663e8a1118c22e445048a0d19ef0e245ef4cf585e628c41cb8c5f146a25ec5ea8cf50c0a0234044866b0b6a20241bf8cf699eb25ec5ea8bb118be28d41cb855505e628c4046808919ea19ac2da8c73141220246278cf78712350267ac90717aa2ec462f8a350aaa0bcc518806b00d201b430f8ca11c9231cc3da82d9200a28240628317189e2cd46a04c5f85e628c43d8839709f21554046808918be28b467b897b12f22ec45ea8b9d017e33d43ce8b730fe2152c395873508261adc5124cf58c0a19ac5b985b51a06432c28d4c5f85e628c41cb8597011a022414185790cd6155427c879d0f6228543028cc5144a33046d1497d82a20c521cfc50b0f250e5e1cb8a2d103e28444098a3519ea01a4035806d05e628c44be85c11c92174c2ea85b50c0213e42aa86351652317c5128cc1140a41346ba80a1065a030450682631a5230544c8899313161b4445d8bc5173a303413f8163073d34a61798a31102628d4036806b00d235d40608a0d103e013c0288365140a2dcc04680890e1634a438686990f4a) (ReplayFast.packedGroup 6 0x28546af8a1905f20aac27c8797140a42941798a2116e61ea415c8a1109ea327c40a8d31146228d44fa85cb21a21fd42cbc36717490be68528053142a0bcc5108b7305f228444bb8d5f09ea0b3c50c8a31193e165c27c8915173a02fc5cd854b18fe104c35b87a90e56205485d4c7f92ee0be450884f514622dcc173870b0d3205b43cb806b03262de25cdc97716e60be450884f514620b9c385869902da0a0c69f4b2985820dfc1504977945a0be42bf494581360a4a370d0a50dc1234e2e58d0c8b2f0b9c3858053142a2dcc34b8597081a286217cc2f90a9a438444e8a2c85f3096c17c8053142a10345b9879313be141c469816d0d350be617c8a3114321b845168bd312f62ec42cb42f98dc228b412d82f90586338217cca2d14320bcc5108bd313062d1c0298a15011a021c2be83970252114417c83ef1b451b8612d8053142a0bcc51082831abe1e5c1628a19140a04a41cb82f91292211c11f901d19a9165e1798a2116e60b9c2e5870b1efd0e5e009816d19150be61798a2116e601ac034806d1a7e346a0a7c09b0a450226162829280a73304029840705f202242188b7300a2013c0a790c30fd2251434c8d5b0f2632540a6835b04d6234a182c2690f25053e04482f3029e209466080530d9a0c1451685270f4d0c161cb80539982014c218841107ba0f7c1798a211432158c0a78a3509ca0fbc035806900da0c1472486e105063392182c60b09f616dc719414f85f20bcc5108089142233041f7843116e601ac034805100da014c2cb8a290d9a28b414183051462053c50c84110ac6172c00b83df07ba1e4c38381d5061609742d88d751c920cb427d8d6d2009053e17c86cd145a0c142cb8a2905e6288404484e519822dcc028804f00da014c20383970a0a142423d88d30aae42441b0814e872f33042038396829f005c1798a2116e601ac034806d00a61e44282852b0a5e392423d814f0fd20a5c3039091146235d479c8a0c8b2f0be42cb8a310dc20c161418c9285f31b84639805100a61ca4660843100d601b417c880d06090be6141805100a631cc3948cc101122dcc02789770f4e1ea43f2854d05f2101c2938793192a2e6c1ad42f9998201b4639888b05e6288404483ef08622dcc035806900a2013c0298a1908220a041ef835b0f260c0417c85b11012392430285b709f638924bbcc7300a63304218806b00da0c163af830508220f6c783430598e601ac036875f198210c42038976811310c4035806d1d6602241828c730ebe25de2158f06860b31fc14183051452165c72a8a308b2f1c341734305998231fc759808900a610c4208806d00d60c143b0828305e62dcc036870312ee27f42cb43059982014c218808908222dcc34c83050a122ca272ac81b0fc10c1672a88d2811331fc6608b73011602240358051002e0f747a68f5d1efa206c51882e70e1a28a438381d51f920974182869902ee0b4c1dd4f4d99820f6c759806b00da31cc7a64f7d99820f7c5b987929ebb005c63f8b7300a21ea434c82cf17b605da7a6c75f1e0f341c4a24eb398fa31fa6d1c2f3144216d48618bd3143225ec5d88d0c98ff31fc5164cc18d8628946608d3b1b45330621886c3144a2dcc34d86e11caa33047514e5596e601b400b814921f5356e5b9806d0a12141c21588d302921aea69fc2f3144201ac034806d0c0a181c7248a091ab534d627b879298e71c2c38d8c7299d7004c0134c7385ce28c23bdc7950c222faa37dc01501c1180660f8bd28a4b172c68187951fb10b9e1738a1905e628842e5806b00d201b4300877b0a4a33ac5168d3513221f346d887d7164a1edc72483171452283437d8c729a6b0bcc5108d6b1a1a1b041f786cf144a34ec5024cf38f6243446414ceb8a4a1dec16782e714320bcc510854f0b961ea440a8a351a06183c646c9911efa2652292c2e7143214946468991183e33ac0048a2c99d732344cb8847132a2d1c4c88d6b05e62884508877b0c020b9c50c85cb16e601ac034806d19d605b42a7879314123924678c60719a533ae3cb8a05142228641798a2116e601f44d58ceb062e1e4c27b85670252261c28e851b0c9a191c11b823b013e122c58a904299d728641798a21052e026c2b38caa991b0bcc510877b0c020b9c50c85cb009e2dcc035806900da36c43eb8e49062e34d2292c77b0556284404580870a4a28b415d8cf08a4b28443cb85248ef701ac034806d1aea1dec64682af1421323664682ab05ce28641798a210b961f146758d03146a20548534ceb991a01b403580691aea33ac1598a0499d731f451a898b173a0bcc5108cc1144a32ee39a8c82991b01b403580691aea0adc5164b558116021c62b477b8ef628b464682e714320bcc510856716a93236036806b00d235d41738a1905e628842e58d6b132240dc50882e714320bcc51085cb18fa31ce6818a3496ab01b403580691aea0b9c50c82f31442172c639477b80da01ac0348d7505ce28641798a210b962dcc2b28b55141a1edc87c8fbf13221dec6b588bb0a362dd4631c3ef16cb056c34d4b5585ce28641798a2100da01ac0348d750b962d5401287cc96ab0bcc510860105ce28642e5806b00d201b43bb87b10f661ed47788a35145239244bd8bd5206e1f5c50883170df70de418681d314122caa300c6fb145a318c1738a1904a20adc050860115d7))) (q (q (ReplayFast.packedGroup 6 0x444934e4b809e3df47bf82d71c5a1f0c7c383571dda1f7c24e8fc9155e3f647258fbf8e023efc3824fd98f8638b48168fcd8d822aaa7e4c04f1efa3dfc71687c31f0e0d5c3ef8eed093a2f7c02782d71f921c1c380822b1f7a1d441c8800e9f93013c16b868f0d1a24347de870504621d441c8800c9f7f1a3c7dec22903a93e1e02787c31efa3dfc762810d04b60a4c16182c5117a29027bfc04f0bce17a47768ec49efb013c83987e09edb04341494f5d809e206c7154f4d809e103479886970d362794255820100bd3d0616987ac9e7f1e3c3c68f6c9e73132c1f1847a9e2f005c23a81d69e0f013c238805f0bbe03442d64eb384d609a44974eab8eae202a754c70d14b93a462e08d029d07035c1894e7383961c0a72ac11d023216b2723c2bd14a138ce18e90049c5f0e441c78d749c4b19cc3714e0f865e08f41d04e0d8afa111a705c0c90b2537fe1c183811ae9378e6b58ccc9b7310ac35b4da383621b926b7ccfb11362b4a6afcb9d21bd35760ff830c9ab72b4c6acc89b11f534fe16482a09a6b02d404c4d31893a11f2665c54f199534b627c8a549a3713e4682cf370f9933f62d985ab02060382679c0590c0533be82c8a5a99cf2a7c672ca5b156a3cac5404ce1a0ae296a66ec975153a17045544cc197623c5a64fc4c30932093a64bc6071f2132562b3812919fa31c2649c18505413226085836498ff23945dc8c7098fb0b2c18a8151032531ce1c78c3698df1d444024c378ea6201a606c2310eb92f26027800f002200344b54bb5845e014e0278052973700bc1544b9792ea1f32219c78508652c1e3db8e8287a706541e949e789f6279a060c7eb0181001613680048eb71e6c58344678d1a119a3acc04f01fe017a2fec75900f21d6a2fcc5f900b617f21e9c7eb07a52dce3d98d6e96c71edc7df49e784a6279a5aac5551ab1030613680c096871edc7a040058fd60012583c7b91d21119e2339098946b1e7460648cf84a6233a518c2bd1fd928b64e88eaa94531e543f848fb8f7a23ea512c2af1fd528863ce8fcc88331e7420c4a1d855a391a50cc7b71f0d28563e18e0c94231efc7544a0d89aa378a504c7b721f1281639f8d5c93fb154c65549e38f3a406a4cdc68b1bfd25de34790908f471d2c81f457f858e3ef226dc263160d0bce0f18e2e85cf1a0c50e4287844e382a0abc1571f910a0e0a5904884e71a1c4cd4199889a1314228408d809e003c00680111255022e027800f001a00444b64087979201b203ec391055101b6027800d0022003c4d3406b949206245604069809e30da029c00f1c1d01460bb869c809f15fc036806b00d2022c6ba82af00fa28d40298a15033228b46af8a1905e628842b3808d010e13e402880bf0f3a183c0278db90a9501f60cc8a2d05ce28c4406828680a3014c50a8199145a357c50c84f900da01ac034808b1aea02841798a210ace0b9c518828300fa15fc5b9808d010e245445b851f19c6339c13f83ef04a60c5c139869b089628341b88013002e052c2178b070ebe419a027c2f3144215fc1738a31033228b4036806b00d2022c6ba8053142a357c50c8283072a2dcc028804f173a0a1c40687a5146a27f43078f3f1f2228a42db8c7306e2392434c835b16c62cac26d82a4850f0bcc510857f05ce28c40cc8a2d00da01ac034808b1aea014c50a8d5f14320284141807d0f521f941658317140a09fc11f89e2833301f42bf806d00d601a40458d7500a628541798a2116e6066450c8d05217e153420987991b3a25ec4bc8c2b017e32148718d61141906661798a2100da01ac034808b1aea01f42b282870efa1e8c4bd8c2b0332320226dc14914110a1e1798a210afe01b40358069011635d403e81991ce609da0ccc1990f4215fc1ca806d00d601a40458d7516e60c6450682630f2609cc0b4814905aa417a139c57f00da01ac034808b1aea0c64506826316e60b9c5188793062e01440278a09050e33741b881d6833301b40358069011635d403e827319c601b40358069011635d40cc897b17622dcc34d83ef05e628842b28b4284e701b40358069011635d40298a1516e61a6c2068a1908022e5c1f782f3144222fc5dc8567014234d428f419980da01ac034808b1aea0bcc5108d9d0afd01f60298a1516e6056c34d840d14320fbc03e8a2d0f3209ca03ec06d00d601a40458d750afe0bcc510815b191228142b38129014201f44378199018509ce036806b00d2022c6ba8053142a2dcc0ad869b081a28641798a210aca1e8c4bd8bb107de13e428f827316e6056c34d83ef00da01ac034808b1aea014c50a840d14320bcc510856509b61e8a27ac87712390b9e5b982e70e1613d434c8a1902b615fc036806b00d2022c6ba832d05e6288415780a104fe2ed480f457f8afe28b450882c912ed26ae1a087e492ef25dc508857f145a327c502806d00d601a40458d7518fa28d41e98c47141925de0298a150afe28b46af8a1914220bcc5108b730a9e13e44bb8a3517262d5440d8a2514621cd42e58cf292ef15fc6968a2c8f2f056c1f7869e8dc30ad45e944f580a628545b98c5285f3103429f407d98562ec4036806b00d2022c6ba82f3144201f44d5851f0a461e242e485cd192e09ea045c4f5145a0be463782f90556022c0438cee89eb2dcc14186e1142213d451882e70e161a640b68d3f00a6) (ReplayFast.packedGroup 6 0x3f409951db986629d43e08ac8a3272b545518acd09f2464a8ecc50b0a1a01c28ebc07500f218c28eac05b00ba0d828e9c70d141147460e68158a39f0e2c1c6800ea35f467c8d751cd93ea1ef453a51cb8fea1fcc39a91a8a39308c41148702a35f46bc56851c78aa62a9a8e2c11d023216ba8e1c391071e003a8e0c0ff01c12e861298ba0a37f2ad45378a811cf6296a8decaa10ce62a7a897c37f225d46ee5de87e8a37341a48dbc2c1052146d627c8a68a3671e643cf8ac0a363189c2d751af8f621ee45644f479e8e2b1a746c2d11d19468e8d18a96a35b0b4414851ab95a2183c55d51a98c1e2ad28d3c68b0f25469624b9040a3471b0c56151a195321b0c5624d8b8f36362a4e9c9d31579467e3d887b31595467655e88d3154d464e5638aa323262ae28cdc79f1b1546663078ab8a32f2af42ac8acea32b1fa43f08341104d464e2e58b72a3231b34529518f8b9629fa8c6c34b00bd40f6250841084e740f439a872f04e624aa8c5c25d1e013a0e8468e829f432b0c2e08aaa9de31e64778464f8a16193a4b8c81d1f4225c28a6c00f22994626123837b0785402612e9008a30f1414797888b0b614616895829689831e6429f853901361534260518389fe181c2ac854aa3031e3c14a517f8cfe45f60b48b6aa2f70fbc69d51798cfe1ae28bbc0c7161545d633f8086a2e7099c1328284a2e30e44312880aa2df19fc7a6516d8236098c18a8ddf03ea075a8b5c26500dd45a64299167983a03228b2c0c516690bae17587e506aa2f728b1c5b718e145860c282a8a2bf0e3c1c88010a2bb061415351598ca645628adc42515f545663288538a2af188c7e550fb8eaa43ea4f3c0a114ca279c5435155865a0e8a8a9cbb50d75454633f8ae8a29f062416382a4a29b0034008894aa297135408e8231001d3c360918f0c85db0df403482eca293223c42b514788f23faa6d1cda30619451612d82c31b19450e0838132a2831b3c522513f8ee60ea2126c1ad035607e4126513d8ea2202a89dc25b0586324a89cc05f226f103c29c51358d720644043513382da0a52898c191071e0a82897c829100944b65628a4d1a76298a783c6211e0d44ae130825f129544a627c879d122d449e255881b224e0f04084805f03ee0c441868b0d022609ac2ee80e2a24f12ac0fe805f208e087c125474585a60ef41df82490212017a3a1c7450e8544960c482a498db15ac63651238b82164a834c34f069a017a757c5ad0b56035c238805e81e70cb43d888d91322267c7fa83a3182a31840f4906901e63aba890c78d0e122624143511f8a161434495511d859600e26eec3491bb943162f690c4a23715dc86951198586096c8445117857a2a0a648c66f1922199288ac7c10f7e29aa889d05f030200ba888c7e30fc217d4776510f871e3aaa7d4c1690d353a7e40d8e4e9d1b059c1484c178d723a3435d4a2982da1a723cac99f133a254c47182df0dc9185e3ca87c312f625e45ea8b9d1d9a305c74f873b0c2e28a274fca190f863ea44168326982f25e45ce8ecd12f62f5450c87c3182e20b45798e9f064d44360e7800ea2171d5c4034e03a2160d5c1ac8e02a2171e4414b910b0a5a2f743f4510b8f2202b414b5109867e0cf402f452b8f1a1a74207852b220f1fa4882c34b0692017a881c7e50fc20d2c5ee4d8f8f1a363a880c459162d380e3c6805f17ba380a87fc373054143f6071805f02320d240e3830ca0f3201c404822b09aa0032184c3091f7906f62c189c30379013e0279078a10b013c8425089809e4222847c04f211d420e0279082a117013c8454f9b809e3e6a003c04f000d3bee0278efa9ddb013c7764bdd809e2f724ebc04f13ad3b6e0278eda9d8b013c7624e4f809e393a5e3c04f178d234602788d09b0f013c6c34e4d809e3932761c04f1d8538ae0278e2a97f3013c5fc49ff809e27fa6c9c04f1b2530660278c189aff013c6bf400f809e003a006c04f0019004602780109afb013c6be4d81809e3602684c04f1a11333e0278cce9817013c6054bfd809e2ff24b8c04f12e12ef60278bbc9663013c5984b6f809e2dba5b4c04f16d100e602780388077013c01d4afd809e2bf202fc04f00bd2c8e0278b229607013c5814b2f809e2cba19bc1ed066d4116189830d023241127ebc4f91fae002287dc4270d7943e655889e315a143a60278053001a004400780310d79085611c82150ee9438e02785e50bc2017a870c4ff0c0e31aa86fc68b0d12256a861c6830d0a256a860c201052d3d8e02780111ec52c7e02786270c522c7a85fc82f162a095450e50bb900e2ed415450a7809e35f439450a5809e05cc5f2869b0952422284cc9e30ac23042846c04f211942460878360a103080c1008298a0e7013c840505786ce202a824c04f16061c0a7b2c04f00223d92821c54d0d823484540501f87160c34115880a9bbf04746ef45ef809e17ac2f7805ea037155c6354fed8bc216c27f3cfbf0a1a142c4b587b112953efe79f8ad10f6a2aca79fc7b10f762ac2725c71b009e392c7be8f7f0fc60d5c7768347093a385c53b8fbf1fce3fac3c7868d1012201c49384d50ea6003479f828b05453fae3838701045607527f3c04f0fc63df47bf83571afa34e44fc4fbf809e392c3f183471efa3dfc70b8a7706ae3bb424e8fbf04623f663a88fc987223e1e027800f001a)) (q (ReplayFast.packedGroup 6 0x354a9adc1511ff14d66191825305dd4d5e0918b1699ff44246284461867a07dc18643d78dd21b941eb867308c2288c67f5355933a114c4a986e298a3098c6285353a1c63162998c47d215d487e90f8b4aa3d34cc48f4535188362a5a9a7c30708e616ca17fc68103fe494c17f8370a4ab0e1c1c2800ea0372e7480d91a9140a495285ec26b21794d36878817516614d262859348a69714344ad534988f20fb438084d325d94d1e871853ea6874d0c37153458a1616b42d580d708da017a9a1c5b508a616aa9a0c0df16963aec18785b321c64914087849d0c052bde57b8072a67f2f546e343b98cca0ee43334f63801a3d8a99ed2451d5d4cee8238602a48b176c9224d5d9aba05da99cc5d90a714cde19987d0a66b1c5458553339d76438a998c47300e54cbe239801099e7017467947eda4761fb2996cc03062608a40eb532b8d061a145cd532983fe0d92993c50b002203742d95325950a0cb452f53238f22167c75d532180e21d7298fca9d09ca2a2a98ec0b124494c4e5658a5d1f722a0a17fd2590396168423b93131d760bfc188531b9766296298cc1f50e0d4c5e884831097f3206c5fc4b5786922d5a98ac25b0fd94c4e13481c706293f4e7e98806a623476c90c8ab723b6371a987c79d01d14c3626a875ea61718743108010a61309743c952f7a5ee2ada983d19b1cb547c653a91f101d149d68279274a5874b0c3f8530589f231aa37fc50b0092402c94680108b4f1e3c2d386fe9b4b09a46d242ff84d60bfc6c8c0711b214be613492f8a3a309a434591d1031a003a981c3490fd14c0613492fe907f1ecc386883f1b8d4bfe038807300de48527a7cf4f10c54bf61968dc682ff1e443c6817ea5f7071c02f52f983a60c520bfc00f02fe474297bc5cb15414bd606e86210b5d4bce54f8abf251e2dca978d1d903ad47468e8800ea5df25dc03992ed8e024a343b052eb8f1e0152974c50524ee461c44592e780ee4702972ca9f251f4a3c56152e38f2216c40248d569f8b204c7e252d186ae4b42970c847126935666ac8b90a5bf27d43e8454589f2151428d52dd9722226c67d52db8e6a33ea96cc9f50fa248bc53b8a4f1f72299296bc7d1245e293c6308a64a52f48bc94b8a4ea5ab09844ad52d38fa21f343868d00a5a3096c6aa850d0fd945ce8b98792a59f1ef447d8efd0fe14b3667d8a50a4d32ad4536926914fd4b2e533836b14f14b1e2d792c701c14b265648ab720322a82961c7f52586499a963c50d0b554b1602982a6a5871cfc95d52c18a1a4a8295fca710182297295eca7514da172c53452bb94de0dac5405199a3322b3a95cca7715a22a248fc8ad2a56f1c3456952b589f22a9a959c6210b5e044c335500b88ee402a958c1c5048a0812603c477180d4abe3078a6ca55b298c1588a88a557096c161829086c707ec1b152a98202355a953c4770c3a16aa952ca7b150e406453f52a38b5a16c4313888aa5431e44154805324ca00ba94fc25317654a7651f8e4514f54a6e54e883114b14a662b085551545431e54090c7148906fe17a82f1042606fa93ec7b724f94a5e1968a6490c3040443052958cce205c8ee52939ca6287a948c06d1336269a3b8c1290ee14a3e2e58ab4a51b1c041158706a51705fc0ac5289954a20c4530528780ea1d82942c753038a1c0a941c0db00dd45ae133916aa50305bc148527f9412296293ec32305e949ee347910d0e0549e6130809883931a3c0e487069dc3034406d8ee100bd49de2d5926d0b613b86770806ea4eb470414b5273958631ac54b52718f220aa2937cab724ce303a936c11b238149ae53a836b150d49a639f8cfaa4cf29c41b58a82a4cb1e440c582a8a4c70034070526194ea2aec5438e7b14c1497e39a872f157d49761678292a4b7187426b4ff3870a098c7f9525983961c1a92bc6cd159d49563078ab6a44b09749125253a392072c928c7030e0e493e23b8760a49b166438084d50ec1492e80887d0a49329cc6938a5ea453142c00a847924512ff640d8bfca48f2af45538a63192a2a22922c5df00bd490e5d88ccca3f748fc8fd87cca48313e4552523f9a4e48f65928a5ca47704340878296a4730b0c8f65237964a29c28dcc25b237148d65348aa701822952919c81117f948c618e8a7aa45f0c8c18e8a50a45b09941338072a45348a42d9522b90363a1a914c10302320382913c37106920d2c17d805f09361c1a912d08d052d488e08c806f0a1a16b2910cb4b23de16aa90fc00d099a42be28690aea3a729cc5638acd23a6297a90eca990d8e2b1290dd0691a17098468552198fa2172c6e38aa0a42f29dc5688a6323f2282290ac75f00d947fe8ff8a74a42715742a98a8aa3fb47f45534f0f9e1e298a908c49b07ba1042907cac3241b1b04566520b8e6a29ba904ca7515a22b345258a610f320f4a903ca73159e030452f5205a0d20a5a901ca7314be094c178520194ea2b448ffc0c114c147f62a88a98a3f71c3453851f98e1a2b2a8fbca790d862a028fac25306320bc28f9c0e914ed47c6568879b15852e3e5c789b8a3df222c1ee8072a3db096c14a51eb87b610aa80dcb9d017e1fd43c084030f722a4c80d8abe979b096c5e651e98c4e479e2d591e58a16143403951e3a3c61ef43dc8a70a3c729dc3e08acaa3c31e643ce8acea3bf1e64560879b159d470604791c0a3bb) (q (ReplayFast.packedGroup 6 0xd442a18b3104024204a598290a927524c3c6871b1ff152ce04880b09fb320244028c731fb1521e2e59486a963293c51b8a5514b2294491785cb047e2e446a7cd4f132d52be1bd82a2a95b1cd4568528780ee4a1aa55ca75154a2b4455d8a8714c252a693585128c5f1a1431754a782ea4604840869c995b01bc039807119595296a28880aa79f00c403993cea947497c3968acaa943096ca4fc2c500a9527628285d90aea14e2a4dc6c31515505e12f8396a6931a0434e934902ea05b47f58477282e47646a28070a82f1d84a0b54998d862a62a22c05b00ba11c42ed9445258d3fe67fc8b78a92f20545ec5495829200ba43ac79b083621d29b9c25b26e5524e16289f92923096c02a548f95421cfc553548d80ee016c2ed8469258d522e28285e31b0d4f5e39293d6840b05c4102548984b60aa2a43c31d0f6e1f44a42c991290735ac83f548184ae3c520e4cb310b3a1c8c0e4547f87020e0c7b14d1b8b96346aa0ad42f22e25054405547da3663b8aa3dc72702d61a72a3ccb310fb205d434e5477a38216caa3aca5d190a2a0aa39c4cf08f951c67f1934717ba51be45787e8a8db2f743f4869d03fe0d6aa35cd57245a51a602d847ca8cf04a455b523982e648e2a32c5e32805518e40785dd1f965144a32850d196620248279463181951962ee880f1b0d518e26785aea643143428591e5264151861c7880a88e701dc00a847301c216caa2fc3710b5a51760ff945b8202017a715c8111c55516659887dd02de4aaaa2bc6cf148d515626984cf07da01caa29ca6f14e21c34500545180ee01d43ae544f902e2f62a26c16902b1512e32d85aaa893205c83754439db61bbc2ef9442a88f1ffc08f4df38ea237caa22d2451e0e16aaa21c0d10b5d510633993bca3f7254c5ea91db286e47eaa1ec67507ed50de2da92e524c616ac386943688931a041c8943d0f22142c286842f00de15f401c8449049e1c7434e943f82920aa2a1ec6810f2645ac928c64f19e64942a1dc1f3161d494623c864f24a2451aa1cc1711cd550de2298a00a86b2c9455f54178d02505aa19c16d00dd28063398a00a47f17948718edb1cd607cc3815237a47e48daa18c477131150be897880aa6874d0c3e6542d81fa4b1aa05c8090462502aa15cb2303ea0d82a14c2c722d60a82a13c249077550965ea89530f9e2804680542380b612ac9635421954a41fc530541f871a01bc9a0c50d2681507654f928f27354d969b28c58a16b05d487190b4a83712742d954199aea0c8c7c353598f6e4d62a0bc70305061a7222bc31d0f6e2f544628ad305de1c2c22b5415871e3d8a9dec7c12779504e2a98aa4a8231cac5a7540f84c642ea999c59b2665498e97b8ac8995b498c0088caca81b0e3c403540b87222f22a04ca8714ea2984a03c3190562094c2605405871635fc038500da45e4032a01c5050b5a470429f496d801a00444b646ff8d1a11e437f54018e061e3c18a534780b24d1a9ffc0ab013125b64b6896aa7fb1f5c3e787b725794fee32393f6931f142c4c753f992d64e544b6c927172225b28e7c38d239e00440068018a7ef29fc5c88a6c8613200418485b2a7c3072c9f08b0f12954fd693b8fe291bf237c50253f3960617a49f8cb2f0fc94fbe27c93dca7db14ec9f593ac90a3214447753eb9e02461a9f4c8270fc14f9e5d8907ea7cb327c12784c90e014f8e15b8a4ea7c3072c85e53df8bce44143f153dd8f7a38f474753db81be01ca71ec7bd1c794f661b68e08a7af179c3f053d595020ac452d53d38f7a0dac18c82531aa54f46234846d085d4f3e12784489eff3dfc7be53cd857a2a229e5c50b0a1a444a9e4c1d302b14f1e2e78d02a5b72a1c96d8a74820b04140838292a78b0adc53153c384ae04f476053c184d20c4a9dfc229061d4ef612988b0a777026c65553b983860c329dbc011166d4ed600980b09b4f1ee46d353b394da094c52c53b1810a020432650ed84ca43b29d7ca4f11f629429bcd10926f14eb62828538a60b154498253ab819606fa9d4c55f15294e9e06b8026a74b29741918a70a7471f3450492bca28f005c3469146a743141485a539f94da349c52c539d8d1a11e44c4539b94de2e44540539988e225da9cbc471021a017a9cac0190b9625929c9c26b01314e4674184710e0d3a0e12e8e8300bd4e3e3c6859d24b14e3677687e4a71703749c4cebb26a535fe34782691afd4e1e4bb8da5270b11c4884534184d64d029c1c7b1132203cc9c0c36d23b94dfe0c982a6a6fb0e1c1c28f629ecb00347b2518da6f237748c6537b9dda1fa2357c6af0a954de6187830d01ae4cfa4c7c68d131d4dde3d8861115e62c542e883310fa14cfe0e5805e8a8f11c4256423b8476151a658c33519614ce628285732671477667a8b168227044c8ee42ed85da2e923cac99d0f2a4cfa9bac16d00a94dce17682a2a23344648ea92aaa6e311c48dd4b2d965a32129b7c0ab1fc54db69b6817516620dc29b6c1ff0e361a040b68eed08e23faa9b5c2b907414da659887e8a6cf29a467d8a7aa59b4b3452753658a0a23ca9b1c0770c422c6a9b0c4530dc549a6961860f24d14d6e2ea85d310a549462d981031db5493e92787029ff33fe49ad818b24a12d6e6158bd514122dd43858b5aa6bf4d4c87188f2a6bb14346a253478a0a02b49a34d53918e267c17787f30362) (ReplayFast.packedGroup 6 0x35ac4718bd529820c5c96f51dd957a172c4e98a3313c22b1427c919b1916444c8ee8acb23f2528c3c38257164a2dcc4c889931ad6255c65586e30dca027c24383cb036e2c2a8f8c2cf29a627d48cd91f1154d51765c9825b174a0154a29c3af24a305cc95551f1953e1cd454e860f0fe226744a98bd5142e27145348b071916444c55091bd0e1a1b940dd8c990f29422e0b6908a9b8f05cc852869b080244aa022c09d05922e4c40a881f2336011453a8ac313ba2a9455d8a6123e22b448d594ad04a613e48e6875b0fe253345648c3f0ce216d475093cb0f26193c132896a808b02745c9881505921eb42a6881f008a295452c8a631e22172c30794c8808b02745c9881513ea466c40f8dc714de29a453692bd236a29dc3078c710e6a01126e3c09d172620544fa919b103e0b2407493cb28a6371c34092510f263a8413289af053e00b41d981ac9b8f4bdc8cd8dc6a5ef4b9496d4dc789f20c8c12992db25ee19cc79b8dc6a8a70c8c4fa8a9f153a2a9c30787350fe226745ea92191a4e1a0492887931d4209949ca52dba90a349a8eecabd23f22b2c3398d1a98ff29c4307875a90cf19cc63f409d813a47744338ac30f3e2a1c5528a75013a298412983191f5622dc5ce945325b62b42a29c8130f4e15e48d14867813a219c8eec2c504b62fb464587ad28ba196c2d648678b0653844fa919b10ce26e45058a6f14d246d45328a77149e0abc19694530d02536c4c8899f01e63ee47c2841706da174c8ee54db814215546b588bb1062318c13f54538aaa29bc5388dc71322264c4c58d6b12ae28d441886c316da514a433d4e1233602744338a8114a22a2406082cb0f5a15e4a47c6c314f1219e91794e123360274a4786811d42536c52d8a55136a281c531873509f233ec6b792dd133e1c2c38b87190b6a175434b869910a6193c1f7892f0276052c5888707083a19d42298866a9b71a04750825323f6030416593cb0f5a1ea43c9865b04ca193ca6d51fb84a647ec553548fa45e466ca4794e309f2094ca7394e524be33eca74c99f11763eaaa71ca6319c2538c52e54e7958a2afc92f94e2a9cb4ae456594411315523e54f8aa71542523ca71c70d1add538604e94df9f8a204c40287a90f4e08c42bc83910596302aa6dd1fb00313b3e9088f78872f0dac767409d872e02745438a7514c22a94561879f15763ade51789dd135b0c6412984f90a9e04a405082af0a263eac4d68369116e22fc61580bf168e235c6bd83a915e608f475b409d813a0e5ca6754d9904a2fb280cd2110d2d027604e901929ab0b14a5bc57b0f594dd612d8d55214a142c9ba8b6aa033027480c94b18d86299a80cc09d20321b0c54751fb81420abc5d990cb15d5406680c85cb013a406474a857b23f61eb43c684f705560b2ca5887b729b552960b68b6aa86f4844a11d28d27fb0a0c3835019a93602761cb809c9edb3db42d6409d813a466c80c80e9215b209484a501994d229b495e8a6514ee52dc5274f2ba45e273450f8a7f14b2535455e4e67953a29ec5538e6714a902761cb809d14d2299495e8a6d149e3cac5128d6b0f06264496b409d8f6e0e5c917809d23f61e3427b850d0a1640649fe949520be447459b87a51e46102c34a93e51be642b29fece410d361a641f7870b1ada4ff42e589911ad64a6a80cd311132235ac80c83ef0d361a5c1008729093e12aca1191c5294940667209019253547ee8fd868124a21e4c1288e2704ca099c4b28a25125d47ee720922f0f6e47ec988893f1322264c6b58957286e41fc52c89b514a229746708129195619cc41f81b9036e193404f8e08872f0b1412d839728ba322ca6c91138d02355204eca7b063a1e7c54e8a17138a1edc52a825322261eb41658e41253a027446c88d709ee238c5ea86750cee2c44583511394f60c743cf854d013a13dc286850b29be444c3d28b37966e2012889c0190f1a2a74889905f253a052446b869917aa1c2c9fe54df94aa29ec18e8aa1237a4c44a6ed3bd1315027604e868124a21e4c13282670031027652a8a7b055e2a740948253063a27143db8aa1237a47ec988870d0e5a20fc0dc81b7127e264c5758957013a50dc704864ca9b73b246318d6d9ada4b5aa6cc5ad0b6633cc24e860321221ca408682930f1e09848f786969d9f0c741298ecea9af104c26c8446a9ab0dac76745499686152417854d3902a1ea27b6c5b319e612748488f6d0c0553466b58f2aa99f29bc54f8ab51502521c52d4ee39dc6267aa66cad123564fbaa65cb55132153266b48c8299bf2e444cb884719bd3b3e15780a11d9e03caa63c4f9298b23eca61ce3d133951760588293052a4754a2e4c8b84b61434285905f292a322a058c08f01fe02c2a60c7ad0a9a52fe128878916260a4a7ecca611fb22942a5ecc4d1e5552ee7c88a86a97329a45368a65296f183c7c854b589f23e9a7ecc60f1ab1361e40693d71c9a20246a88d870fc2142c38d8bdd28e6303408091b09c5f20346a887e10dde16ba59bc809072208c41b38fd90ea238bc8af91c3166e0034045851300311eae2bd87aaa967005428694730b65130e0808107163616bc261866aa58f211c94e52b39c9a4f5c7764bfb996617745fd8bbd16ce129495992c69f4f3e9c28d50819032177465987e11dda127c25292b32845151e2a3937a8a872fe440d82cf17f6))))) (q (q (q (ReplayFast.packedGroup 6 0x22c4a604f3380662a8c5398ac1236609b4a2486710ce62b1c79994710f8a48cc38d8f7f27de03a434b840b02e22cc48dd547195723c6c566544980662a8c53994491e6551ae05185cd0a39512655c84f9158246cca21d081159a48cc5679199286f1cd49ee540581461472799c03314e609b479953ef9a7a2b32773c7991dcd0c9e50c8326a3971fac8e5463d8f3218f2913c71b244d039600980e490871e7c42153cfa7de51c2980c26b2601449e08e91268fbf1f7c5bd5123a2d650125e0c799178130ee27d912280fb099c03e4c199d8630624b8c81d12e230ec5de4e319ca638c20dac4bf03694e063d893809aa71ef46a94ca7810a329a6d4c6831b514b4602c92d0864f1edc19350b58a0a42d29c9c0df2725406e6c5901aa397466c8e54cc58f3a3312617c2af185d4c1e160948690eb155c43a52d3805a4f3a94dc7eb260d43f6720929a986730cc96940e5a1fa03925e7c173179d116e3ce845aa65b15d47cc4d1d8ac63472421c41f10854c063c79300a5fb1ecc97e51f384ba4cb28b6c79923e5449e03a916c8fbf1f7c8934fd78f323f5a86bc79921ad41962e69064a0c7153c8314b638f322d8a6f0c7991bc1394612e8e5087a709b41e94c658f32319202bc79d00ad50a63109442a80b098ca35523f8d0248fa9f7d47925654f961be942895ef479457b52e98a6e4ba2911c11d24454b0628592c0a2ff005c8bf4bc18f762f02891c7b52245332e2db8cca95d7094c5754a318f3228c27e8c7991fa13a6660c8e989b4f1e6c6d353d18ea650129d6c62528914aa635094a2a4fb094c93e5229a452193a5d0c7b717413a3612f8e8ca3071e648c14c6d8f3231b294fc4fb22c532de3458cb6a3130b1c8c450a78956429a870c55721c13fb62828fec93af20744eb4f5f8f323d7a422c799108949a6342947a9f97187c7e551cd8bc64eb25e6c2c1179944ce268842aa167097c8994f1780f23c5a7edc4871fb50c0618092a8a1071fac8e64d8b8fd6362a759c25d1d6541461ee9050809f080c027508184a6172c3db8f371a4d417e05185cd13f9408e040808307513dfe38d8efe9e6700cc8d989d914562a8c55c8a5f135a2a1202bc60f1b4d011679b92d6806701140198f3300ad3d6e9658a8f14f2144c5294f339eba20642ee908119661f846a48b030202041c3d385af0cd615e423b80ae80af011401980571a7b1a0438d8697118350dc34c4057918201140198f7f00ae0b1412d8c8b292651642d685ab016211c47768292918334f402b8045006620c6340871b0d2e102c9f2869902b60fbc7ae8f331c8229a453691b514ca293c30780a1055e20c464a891d0b6a230485983709e671c6c34086970816234434c84011eba1ef47338ea1292a3ccc3c9905f223a0b2c3d2897f089e363c2698ed89e670994713892f1e662592771c9ad14b5361e3de82531b0e29fc30793ee9a7b01140198d3d1bc71a0438d936d0d3134f602b804500663d748cd8de2966f130c2d592110d361a7c3c787252111130e3c6850b16d500ce69e80450986206440d805723c6466c7208ee31eb62cdc5378a6914da46d45328a71149e183c654812901420abc662899f1346299c6b5887107322d1c41880c30a96192c1f7803320453d6e162825b19161eb42d685ab1aaa02c464f91ed052605cc3498eed27a2420a59bc4c3008a206c40c8ee300ae478c7338e41233634f459b86711d4203a416593cb0f5a16b42d587930af609948f7869728da2bdc39280d108fa4cbc0c282a706ce472c4d28847237e19cc5418a5d1cf62ada59bd19b24be13e48f18f5b239626744d28847133e2cdc8df4f5ba4ce0dac93494c314a12cde59b82cb01d12cde4a983991ad613e48f180e911c638f45fa93cb2766095c5038a5d0b56183c229854b166e1bb2771c057233634f402284c31032206c6f182c504b6322c84585ad016238be8f68df982e601526f2c7db1bca3bb263fca6f14da46d463f4d3d9a7a130c02287d90fba2cc42f3881902ea1a6434f878d0f1e1a0c8d68291052e104401c87a5016216cc64f888b0996113a69ec4c3008a1f6459885b51032206c02b91e3233639046f1925f1a7a52e47208de31a7a399c720825301d205c434c869f0ce20fbca5a4de3954e2fec53b4d3d94b22944966860f1a79361e7718cfa97f727845198a63151226b455e44c380ae01142618bed0f520b2c5fd8a6f181b1b1451c4bfba33603a2261c5dd210232cc3f0820317f63524261835a966f06e478a4057808a20343d482c5008a35444068809046234641c88057166e1d442ee8cb3001a413c7174057808a20344048d5107222bf43d4911d059634643d3836728c630342bd84c908960fbc7268d87062e16d46f18a6914da46d45328a4f18e2015c6fc4de3901a1e9c2a687a9055620241b38f5b253e29645288a372082378c46c4f5b9aa220344048c0d099e0d9c54e8a7b14aa2a8473d8e4d27ae361c3e088d70fbe231446891f50f1a3d6aa70c27929934ef445b54c1916e3eaa3cac795154d36a634b8da907d9521e0b992ab076e06baa2ec6c30d8a28f23caca8914c62b4453b94871579027624f8696808b011404e82cf211651722cbc2cf23e213e4a6989f52336322c889925f29822adc5368ab50ce61c348cd87950b2e472aa60c7ad0a9a13e44fa85cb190643444cf899d0ce2) (ReplayFast.packedGroup 6 0x232c3de8a991d6a1a8a472c8191f611e5e53d8aa70f7a0dac39a87fb134a211c4db87969147078c00d861f0c0a228a465d19b09f2232ca1b91fc9197094c27c8917083650dc54c48a39c32466c31a85830a9213e4129919b1dc20c8c3db88b1116e51e4351cfab151115261298a7b142e27145538aa506321ef46ac836b1ab623ec24a899d17aa23142a4401b83c61a8c00d88a314de2ff45408a2313a22a7c55a87791359228e00d8a9f14de4bdc561401b8f0e1de43bf86050036232c5fe88a3137229a45368a77257a30fc35548a38efe1de43c2801b119619cc47289fb23ae19dc33a87870ce2181413680e905a62f8c55b8ea127961e4c13288a308f225925f1c26d1c823c6c4ee8ad1295a33143f8899f187e35ac2e48e29251123963028a9d154e1cd43f8899d17aa51ea465c01b0ce61e1c3c287790efe181413688cb11ca26e45368a7714e2153c39a8cc50fe2299c61f88312579239600d826d0ef21dfc3c288cb0ce61814472826d1c822fec9678cc5133e268c7ad8d6b168e20c45fa9293288a2a0a472c26d0efe232c30287870ef209b475b8d6d1e55232e7338a68803719cc3138629003620544728bfd1195239653893ef1f0d232e40a88cb0ce623941c088070ea62b2493192da91cb0034008800f17924e5496d48cba37a4fbc63f401b8c52189c339867111ca232c406801b14e201ec7c3401b901a19cc3bc867100363d745f1807b156d3d7603d8a8297c719cc3bc867100f6275451389ac80f71c6c3a991c9100d006e045800d00224edc007807b003626b2465c8e51196160c5f14d6d8f0a1de43bf826d0a9e172c96b8d6d1e4e26440118d879ad60e64219854a97c71de47208eb70ef23c6c4e68a1f14fe186c2ea92da91cb29a48de926517c62a92351c1e30c0a1a8c55a8a9f13a229bc2a784f904a6361c7b08ac523361ef471e88e311ca24fc4ce8991177251ac7ae928f1c622b0a7aecf5d19522afa7b0cd870c4e18a440a808d07024d2a6c3ca9f09f229bc3028a811b0e2b148cd94c49b0f29bc540831904a62a7c55a826d299e2b0c15781291f562034615909511ae431a351c1e30d4640748cd94871b0e29dc5fe8a6d09f24af48418f609b0f521c80e860523362e5427c94931b0e50dc55e5493a95a5332a43d01d233618145348a9d154e1ef439a87f1133a2f545fe947ba90e51ec31854878f7a2a941918a0924321c2c3408c06a8f72a9c302873514d21ef43f8899d17aa04745fe8a9d154e29a43de826d154a48d419192df14120b2c90c82a30b6a1c2c37f916a989b31343e653ef870230da9a5c807176a0b24153501d902a2e4a7b0cc71122a2e7445882c9181e094480e4d8789f2420263fc00d00224d2a351c79f03c6361c5368a690c0a29943518a75236a32542da8f6113f6303453b91d705964f2c9f78f870726133487682a304a2228c63f53ef823a0124151825122d611e463f4f61901a42546064d8783c64fbc7b08d86a8f3530c9674d8784da2fec39a8d86a8930034008800f12713d860f186a30c52189c9f786051d6e20347268317101a094c27c9449011642546398a3b150653247b0544989f220347208253055e3eac7f48001116e22fc2da93bd168e1f84949871b288b26b455b4eb795763adc54353ef84da4fbc55387bd1ccd4fbe351926515494d2e0078018a4cb203484a8fb38d8a28fa799c72d15413b8654394c715a13ad645b80bf2609275e1298faa8f2f425451f46a38c0a1f143518a6914da299495e8f908d47275c351879693af1a8c3028be313ad354e252824e97c72a7453d86290c4e09b43028e4102522b9c2da86811d42354c00c8be30dfe4c7c385864b1a222b4a6a9c00f04ca470c932879297c70064200801122be3a8c0c282cb054d275e53d826d245e1f149888aa11322265439688bb168e20fc0dc81b7138a2a7472082af02522f8c704864a919729a453292bd14da18147c8479784a618142c18a7b154e285c54e89c51ab223ec6ad836b092a17444ce8bd5118a2e845a18eb48d4709b491787b704a613e44589081116e1a8a3c5c501083a245a351cfab14fd078e0198ac11e661a8c0f185830ce6275c5668ac71546513c13691b3240e0b1c53993cb25b651142da864f254e16b42bf87611ec63b840688eda83c71a8c799897100661a8c7998a7304a62a8c27c8ac123662b343db832311621e2c471898b11961e5c340944f159e1f3c38581e28f2f09b48e9441781423be43cb827c83c7267c53983230f6e094c51589d904da160c3e792491962105c6a985d31cf23cec0f181971d8124ee0ff869e8d473ccc0198ac1236609b435185dd127619cc563871b1efe0dc432790391a92481ca2f8169269524ee79986a30bba00cc5428a7304a62a8c27c8ac1236624ec563871b20722b3c71e873518cf267467d493b94e62b0436a87c10e5a518c4718acf133e33ea351c03327de2b3454292990d451ab6a0a87531ec51a8e0198ac114e61edc7998635154613e48d98a2b13b2160c30d80a30baa319c67a461b8cee19d433987b709f23ecc38c823d143226444c9898b07322f1435686a30a9624dc30d87351add24de25f84b50ee9186e30d89371276065c17280cb06d247d27d9cfb30f6e0c641298c6113161ab4419887d114a4eaa9f7c03314e62b343db8a850632094c55184f92366)) (q (ReplayFast.packedGroup 6 0x2cda03dc1e3008a2a8c5398ad5150a2ae452f8ac10f8a1edc43d85cb172218144c889951ad651f45a388d3195609441f7809b079a0a54845807b02e61a04889937523ca112435643cd87de0b0c1e68a490d962a521e6cad515720b0c2be80390252114426c864c80f70944a5f908b294e47541b0909102023db48f28b1a808b078c0198605008a01ec3bf86710ef22ff41e682cf0b2e2ad454f8ac329a62b143c28bb117aa234c86590d88f0b26745d187f48b2f01140f183cd059e01ec5fe8671006619cc1ec85971592422c5068631023a2f7a2cbc1e3008a0f341ec88cb17c50f3603d8bfd0f0a19c43bf803314b6295452c8a610ce6153c2e58a5d21a20f3453185439e22320a1e6c6270c5220546ff8c371ae901ee019807b14b6150c56183cd0b2e2b121e6c6270c520f3203dc07b0a860f644d78a7517c7165c53b49af8a860f644658bdf0d8a2fb4a298a4a919747c416785970f6e4772418cba32395186e3628a4a87b30b3ca6943cd902a0b3c1bf8b1907b24b1203dc0330c0a293c52c879f00f6298c3de87350fe2267c4d18b4717fa29542a78f8314c101ee0198a4f0f3e295452c84f90c4e18a440a8dff1aea201c5da875314ba1f0403d8bfd14aa298445885cb13162c9203dc2511a7d011601981e3079a011433881e300f6293c20bc2c51916355203dc0450ce600cc0f1807b082e1de45318a550c3629744188d3c80f700cc30286270c5201ec01986290c4e21d6162825b054601a45bc407b8ce619c44da8a0714aa29645288a5d1aea081c43a8a61101a01ea43ac54f0cee1e143bc877f063a172c3e88be31321011601981e3008a0f3652d8417156a296c5408a6f0066189c314808d058a0e3c89d8d711632291488f822f047e201c4068ac3063a353c65040458066078c0228a4f082e00cc3138629186a3e1a022c1e3079a00cc02291d71a8e466c302887517be298c52c8a51146e0dac8d293ae90eb011401991d71a8e466c5ef91d71a8e0b2c87684f90c0a298c52c8a510f7a0dac9d788750a9e267c4d18a5307322d1c2a5841302520a9c151864b0f1e099c26c89af0802112c0d0869a808b00cc46580449b0f0e3c89d48cb901a4acc4654d6d901a4252465c6270c52232c62ec6c5146d011601986290c4e01145308c351791011601986290c4e18140228c5d276e0e3c89d8d178d8a290a650c31d22264c4262ec87b011630d61c78bde97f72ec45ea89091a2e52fa43dc54f0b9621ea022c4f90f3e1edc4da8a0714b235d491785cb0a9e081c3e880451322095c5f1c3992049232e84a82cb114720048ae92c490f731745c8461b94c6296453085cb1fb1145e3db8ad3231e1f321e6c03303c629541e68417a3ae351c5ef43d9845e201a1e6c0330c52189c63f838f22763eca0f1c1e3003646cc53983cd0c42187430f8f63159e186c00d81e3079a187c5678a7304a62a8c27c8ac123661814542831907b219c433986750cee2b1c28b871b27a635ac45d84168a2f2b3c542836b04a628ac4ec8acd1ab6356447d84950baa26745ea88c516862c2a1eccacf298a2a121e6c01b14e62b048d98aa303c62b541ec86710ce62b1c1e6851723ae51c438d8c0725da49349b84517957213e453989d90c0a09b49198acd0b9649247938d8713210f6600d8ab914e62a8c27c8ac12366510c1e6c01b15462ae45158a7313b22a148d989ac8037078c302801b0c3e466c1ec877f0a2e29bc5348a770ce619d433b83cd0e6a1fc44cf8399260a39bc53343cd94e21e5c53a8a7714d2282c4dc8a650e6a1fc44ce8bd507991e5e2ee881918690f3660a8cf518c23e141e645179c32145a30dc57f0181145e3c3861f23361874302826d0a2e177440c8cb30fc20c5c1018d4906b6041c30d8a9f158a2a04a7492ce8c3720643c2877f0ce6152447280af0cde153438d8cc51525152638d8aca8a2f1e1c3bf861f2336187431086350c0a160c2a4851713a2288c0468ac515022b0c10392bb1ab2356c3fa85d30baa26745ea88c516864d6442d88a905e5145e2c186050c6a187c8cd85490f0e1e14338877f0c3a19cc3cb861b259e267c1cc8517260a2a5a28bd19b259e26745ea899f117609b41918d27201a1c2c34b86992422056c976827d1526145c662461b8a921dfc4f08a3315122b4454c91fd260a186c4908bd519e91e5e2c186050c6a187c8cd854904da0d743c386710c3a15e43cb92cf0182267c4ce88bb17aa21ec32c86510cae228c2328a86914709b4191900d0e161a5c34c840b1db210040ad817102d2113c13e805f005a026c06a811090f715e43d7c2cb0f5d1e5e5448ad1063247ea1ecc1e30036187c8cd83d9153e29bc56284f904a61ef445888b70f2e21ec5fe8ac290f7207c54f84f9233629bc56287bd04a622c445b8323014221ec13c479784a62a7c540846586323eaa1ecc1e30036187c8cd861d0c4218143cb91b514ee3e1c1ec8bfd14d23e1c8418e6f14ce106c2a8912904a2232a1ecca7714d2160c1ec88e529610f661038a0b137229d484188a314ce106c2a893052252210c490839904aa2ec44cf8ca11b4e0b945798903105e11941f883d89147299453a832d210615e439a87f1133e26745ea92fd14e21eb434082ab29b51e5e0f1801b0c3e18144518bfd0f2d232e16494ae8f2f20642ee87e5062e094c8cd879711ca) (ReplayFast.packedGroup 6 0x1cac39687352552152434082ff125f4064380417b8c721e8402289bd1322267c0bd8a7f125e2a1c2e58c83151232845928a8299431a046508dff0c4e1d44a188477100a2d8438491e5061132866ad89db1cae022a497ca7f1ff22a246548a83291e0bfe38d86811ff23dfc34b840108160bfc426d10526d105ee4de899f132205ec52c87a1008a100c4268abd1ff22aec7c58af8909b1e8402284030f3e1fcc1b38bf11a2d082e75d81d682f705ec62e87a1008a082c7fc817b137a264431c884d0c35082e4de899f0f3e1e84022820b14c6183c64180570ff2298452e83670d021c6c1318ea1231a0e7c9cc892e924b2b4419685cb206e098c10b87d10e162b2c5958fe712ee11dc2d4925525f1224e568884d865a172c51287830fa1212e1968e44841705ec4de86390a9e250446c86c5149a26c43078f2a82f705ec31c89bd13221e84022820b1ff229842e58f6d2479082e0bd89bd133e1e840228a6300ae3db452e417b8d861e840228ca1137a250446c86390f42011409482af014206542a7879f09f205ec48a891d017e21dc6bd80c300fe00dc425882d04723c141d3417ba0fe16d40ca817b0c0a183c5a5826305964f2c7b08b3b0d06252a0bdd07f0b923be427c854f28d62fd409482af01421e7c729820b018621440bd89250791082e437886d185602fc1e483f71c5223bc12a8fff009905ee3cf803710a2212c4268003083a19d44498b150d620ca4105817a937b18e43d080451ad60e6465e89bd1a6b1b1451d49bd8d86294453f854f137a1e7c27c907f1df2172c5438ff91512183c1e48d3504aa098c16593cb0eb62cac5414d35a0fe3e0c77c4cbd8f4201148128f5b0d8a28dc13182cb212a32f49e58f61054620940c281810d060e1c69a892e9eb725343cf86390f42011436286c3218e290c855841d0cea3d6a863c6c30d8a18e4812839910e235ac3cf84f90a9e431c526860f0a96107405082af025241fc77c80c30b922142863c6390a9e1b0c362894d10e235ac3cf87a1008a0284157812920fe3be406185c910a210741e78f5b9eb61ac269ad21f01be17a469a50ab8f4201143cf89cd080635ac27c8f6121fa19c483f88e3092240ce12a8e2890a300dc42883f6a04b1e8402290250d8a328451b50258f4201147fc90250d8a328452550258f4201147fc88bb1ad618e419694d108063e2c57c899312ae0abc83f94db1f5616d433886830d0a1a0481990af26c22ada7c5c70b0e1a2adc3408d5b1be6399c9db4f838b9238a26a7c629071a202231cc7a1008a2a7c31c872d15421a043628f61147d287650e8e088c731e840228a9f14f618e43d08045153a2a7c3cf8aa70d8a28fc6a789a5108e268c5a3860f14aa27147208f2b855e04a4325877307520e9c194832b27b1353e3078f2a8c7329ec54e8a55142e27147fc8aa51a9e3e0c3068e41055e04a431c87731f1617442e78c5e8c730cb41d488d711b62f545e290370c721dd2806cbd5206d3e0e7fc8a7b154a0cb454e8e41055e04a47c18995132e2d1c423913f0c953e0e3628a3f25fa3e0a6a7caa50e161c3455086811ab637cc6a78e5718fd3fe64068ff79c9a3f669eb91049943098c6504f8395423db63408f6185964f2c6b04f5d824a191a7adc179197b098c65e4f2b8ff23c161b38bf09dc3098c6434eb7a7be1f8275ad0ab1f71399e1c68e569ab7356c13580df1fed395e06e92f91cad33964c88d6b19c9395e03a86291bf2507a6ffc38b071a022a6fcc479264d356e3a981d127a21a3423c87089a9f0e2c8e74d3f96da2802650c38918fb0b2c1514c3784c60a8c63e82a8986b35fc1cf892e97c71fd43f883670e5635fa1cfc68d073d2cde2e594bd18c126be1c4880891ff01d406e85ad0b6612746fb8cf30c060c4c086939311fe11f400b81d691ff11e40e9806e80f73864019861f2336181403d8a6f149e29a453b88ff21061cd43f8899f07324c1453388cb858a21ea03dc0330c3e466c302807b11fe232c5408ac51586356c38594e70d021a640b98ff891ff206495948cb919600cc30f919b0c3a1814967899f133a0e645ea82c510f6526c9828a9714f20c745698dc90e162a4c9a4868124224bb2465c0330c3e0b14a4c887b8af21eb2357c7b70f7a2b4203dc0330c3e466c30e86210c0a26d45038a5b14aa29446ba8a63040e1ef41b5807b0f0e19cc33b8a5d0f2e2984788831d1ab2356c47f87190ba617544ce8853118a228472b407b8066187c53186210c3a35d41038a5b2336181452a84f9140e26d49d7899f0aaa1ef41cc88e32902152a022c1e3008a2a8c8d98ac114e6297c55c8ad509f221ec56791990f7a01ec3388673158e378c56685cb0f0a434449086af0fe101ee022887b159e29cc56a81e314be01ec8cc8ab92366232c1a8825b05820a448458df891971ef455184f915822b342e582c117f62674355487b80f601140f18c4f14bd1e162e58bb117aa433446946ad82e61a6c84590a508024b5203dc04503c629cc03d8a5f150a46645518ab910f62b341e6c827256501ee0228a851572078c52f8a7315822a8c03d86710ce62b1c6f18acd0b963a846aa8b910a1626444ad8d6b02da3c14469407b808a078c52f807b159a2b041e685978d8a2922224c25b211601521e6d2b302e60b0ca2c92ab1dda1f6c1e68b1f100244ea1e6c69f0816))) (q (q (ReplayFast.packedGroup 6 0x1a5a019c01b0cfe45fc8328b4b00664d143939086806710ac01786ba8037006c0bd861f00660e247e24c91899e0c142d980df2542515232bc38d071637fa089c31721b501ee1658c92803705ec3d0801b02f6044c737807a89d719cc3724113822605ec465807a82ff01d403c91d902d205fa089c17b00f632442bc90d30cae0e141c38367233613ac8d7861b02262b1484dc6c51499044e01c8d91133a2f5484d8d030b6a493c30e84ed089e199c26581130b5d426e4ce8bd5133e35ac754909b09da11441f7870d1df22a8284dc011001e003404592fd128d186e30d8ac289d7098c340839f1d42426c38f9245249e187423b84eaa49f02343628f64a1371a0434c92ef12fe493a648c579103217743f2834b220a13bc6484b9ba646358232bc17b00f615e45cd937500721e9c960807900ea426c32b8f48a58305ec03d8b9b25ea4b049a0861d00194b0697a85790ec230dc96081130b3e16942768666a6eb05ec03d931d8af2434a978c6830d0a01c2950c6830d0a01ca92dccd1223d494e47a9018a23f2bdc200807290f309ac43c4b9b8bba2e6a86dc7b10fea226c6df4fd98f62436a7b6c0171d453ade1318d610ec21a0c06f8eb7215d3d269a092c10ec10c2e3658a4a80f705ec3d0830b0037006c03d4d638d02072c76d8706861705ec1858d63227d3ade23e8ebb1d6d358e16590950ca61eb25cdc8191fb21f92185c30b02f524e69b88697093e017a185ce19061513ae3278b4b0d024bbc7b685ae861705ec275924504c60c2c3c6850d0b3e24e40e3816b06262e0e027869886172e6c1b3817b09d6176c2da8133061646bc8cd83051706358c8d08d91a4be1fca6b1c99d17aa47dc8d18c6119dd2e0e1628b82973705ec275924502664d04991876089d70c2c5cd8d9102f62d2c49c850b085a1e443c685fd24aa358c06b85a924b613ac208937100bd358e5a581330b5e48442348d6300b2071c0b583130d324c7480c49398a16447c36189389b232e6c18585fd25ea142c2168791169605ec6c880d70b523d24950925b09d6017c20881c702d60c34101907a9e93142c8f292a09b231e4475d831525e2073461b4b9b96960c146b086831b211d8618282631ac21a0c5cd430b82f604cc340830b0bbe491476d938f24b2072c929830508ee168423c9401268201c43b0430b8d0205ec5a5864f06163d2406b85a91db64bba7a4c17b0616193c5a592f50b5e11dc95092551b233d2449c430b8c9e2d2c34092a70b5a3abc1828b2b06161c7c6c853718d36080434b5369829641ea9b0cdf901ba4d0497c806e9bf301d403b8df8a5eb037403a8387186d3ade02d8364826720642ee8cb31d6e26ac1a59105094a2d9c33592f502654d361bc880891ff01dc47f5349845e1c22988c9d5144e2c5a97bc4ab0e511f7e40d87df13554b561c992c4a4cb5074561524d8b9604a49fd51fb88023a8a182c685060947c69df83129e0709a478151dd8142030a8e7c5670252192c3b983a6a35b113c22684a1049d463e5368a9d14fe119452c50cda19a2a0a8aec053049944fea2e913b948a1b44548512983ae0c42698c5b31a6216b2866cab728ce35dc3254da38e161f6c6d14c9384c60e1464950c78fd212b488250ab82e21a7a843c6970fd2101488250658bd22cc45ee903382e21a62812c2250359406610183649fff07fc8434ff9a7e63ada7f3c02f05493d567aa87d09f1711dc8f285b09f0710747144f6d81ae3b6a0bdc7a1008a05ec7b0c2c9188d3d6e0b991ac9e0b353c6ff4eb59746303a741c38921d9395e412885e99b313e466c4d7b8c52507a47ac05b11e933963618a9699431a6434d84a9263a23d602c872882f71e84022817b19ee23d25c1c25d211a423c1498175016247ca4b2d0af129523d63d0804502f618e4a6c484d8e3a3a0a31cc309068e0974162908b05224d345ee80d71ca10c26340871b269a1a6217fc5a1062105ee3d080450c7205ec5408a5b05fe3fe456192e5065a0c2455f8ce5042d0c263408d5b109a0e3404686270ea250c423b88050e122d8488f8308909b356c4ed8e5701190bfe55a8a810f4201148cd8ac505fe213465e8ac2909b1cac92f86810e361c0438184710396213217fcac5156a0bfc56192e51d690bfe56282ff04c617f4340871b16560e7c75092ef0b3a11c488342ff8c1e41942a78a2313a213e413182ff157e1ee4654899f1342268c4d28d6b07322f145a3884720c6249462f88f5040e0db44b28d0d170630d661f89bd879240ca4b2c2630b6a19041558965054a0a8c88f83871ac21a0c90f802e8c8316d41d083a7062e190444a87e892cb0aac15682a503022912492c1291af523d62a784f90a96419451189d1145a317c431871111ea1dd405084e50a3e0f2421042ff8d021c6c595870303a6447a0bdc7a1008a05ec17f8735157a1cac4f5868104c60e24750839f1afe259217fc7a1008a05ec17f8925137a32843968a82937b3bf454449258f4201140bd82ff0c72249461a89bc9bff014c7704c358e5a1e84022872b1bfe2974340826307123a8461a4dff8b96153ca68872b1282264481b87650c86345e3028b4e937b1cac3968ac90d02098c1c48ea1073e35fc4b549258c721e84022817b05fe26f44928f11197b183c2e58f90937b1e84022817b05fe52b2492ca6329a2264449242ff9ff2) (ReplayFast.packedGroup 6 0x4d7e282935ea0af2be44c9899712ae211c82b93fba7ae2afa82bc6e314021cac82b91bea7e74e3c3d64eb784ca2cea3b0d3af101a302c282838904c61d8406f9341166a189c9998eb7230e4dba3b0c3890ec14f7e1c48be0a7af1b0c54948a38c4e18a445153d38c4e18a400853d1801a004401653cb8d023d328aec71f0d314096a588a6e848745745da9024838b07141218232888f14142bb86d9081a3d342f083e7049e111a9dfc577175d4ebe3d387a90aee4e3a1f5c5050a7e49dc01383eb28d14e3e165913ea697438c7f15327a0b60c42837c6271885302e8378815264e01e4313880529a61e9c169857718154c9e837881506fe4d2a894c4071d4541be40a862920dd41c63a79070a17b10ac7a44fc596d63a8c0bb805d08213dc65338d7b8da228e26a7c4c307c63d2268ac7ad0ca61ea232bc74f0e110c1e018802f00e24dd435e86870ebd04e600d8033060e01dc314838d01ba353c7b88dad1f8a203432b8269061e42f41a281388caf03741c6862900ea01dc6bd820b0a1609742d690bd19e644a2183c03300364e3c32b826307124e54993801501be0c1c43c830f0c4e41e46ff880d2262356c1628d14a72b0e2448d53278066006c99386271bfe1d5c03881910d121ae29c7c033003620541bc8f712216189c6ff499b802e003c215875713354d3e0c38ea2860f006c019933b0026143406f8b4b001a16cc3aa847708d23544183533b87163aaa998d29d15394c9e019801b0cfe4c069ba8df721ea3aac0084df78eaa10a435b465780663f1400d861f1026310c32b4d159bea37dc9984033803619fc0194ae580ea01bc135820a86031ec468a87f080672b94019801b1ac21e442d28301260201d408e831525f205443af86b8a603003c0e690f50629082e1058314a3a3089c11586b895cb00cc00d80b589a2135435b4033803602d4343868b0d121e340198ae500e201bc3af90e8806700cc099801b016a1a2c344878d00e6037c9a08b4b0b66133c26586bd053a1ea432d87ac99434c8c92240b59942006c97f80b4994302d48f28d60934f155466647dfa0fe2a9a180c01b22a6358205ac033003602d418080170fbe207c94887a70af210aa3efc30104d202d400d87df134e474403a80dd0ebe0c4c0a886b8934f09a40a4814b0d72269c18647df80360c0400b80b5252210ac0198579002e004c099801b1942494c34c869702d64ca421d9245020e199a180c0b50036454c9488ae500621f7c1f193270b6601d487a8033003649140e19153161201d41808792a49f1cbc549460384d2469a05ac01b006604cc05a8603249d4b0621d8666a49f4d8492740b5806604cc00d9153267a4c2402c92c11bf201bc05a9392a58343d438f92c095cb037c5728b4aa17b37dc58d8df580b637d2301c38721e90c1e679860303ae043c85e4033a65e00cc00d830725ff063c0bf4dcd9b9a16ba72fc4cf099632da6e6c2690bce2cc488288b9838e0c4a019c033060e479445c8793269e01ca183d32f060d2b96a0d8ae4860f00cc92a830691ff2a2472f8a4c860f00cc00d830706ee43d2183c3070066006c87a8dcd252223fc8a9c50b0a1a4dd247fc0dd00364c2447f85b307c64c026e6c0dd1bf201bc2868dcca1eb3d240348afd0d71373600d85ad0b66127423c860326ea04349c94307803619fc18349a784621d7a183c01b0066495418388b98a1a43d2183d3750a161e4c3ef83070bd216cc45c9394827304e408f47df8b5616b406e8f4907c600c2019c01b00661f7c9a0932f22a6269c6e65047884e41ca4d3c07919e605fc4d392f70d321a5c0a484a703ae4cea4d3c74d1afe341c21489a69b9b411c00d80330fbe4d048a98cf325ee1a6434b929107b6129c980803122123732823d153003600cc3ef92c10e3a3b6c9bc80d7208e1e4437b85b28fbf1f7c977c81b17b5454e00d8b4b265e454c97792f525fd4cbe33f801aa2a7006c9c7850b1696454c97fc91b25fd454e9c78033265e2d2c00d9361249e142c8a9801aa71f2d2c00d85ab271e4e5498091a725fd4e561f19290a71f00cc5a5801b0c9e3abc19e8da526eb00bc01886baa65f206c4d552f580f201dc285932f0b554bbe5a5874d0c9e35fc03952c1a6824d847dd8011001e454e0189152a5231aec35b822f0ebd493e6bf874f001d454e8a99290a4431cbc55046f58dea2af290ac2cb1bf922e658188b89e931aec5da86b68067006c33f8033104a4d047a4817f1d36063c88f4f49803600cc4128f491d35328633f8ca102da4bfa7a4d3410cfe3d24833807526c21d7a8f3c4250802263a5cdc50b002e193c91042ff8cfe10ac9278b6a8067006c33f803300ee01e40bf84c305fe109c8ba84c923ce2e6c8398b4b0816447c8828db6a3cf19fc832818323cd0bfe33f8b9b05fd130e26784cb0d6d0bfe5a585ab0a165254261417f8d72134c35d4033803619fc019817f242a0c2417f52158cfe48545989371264610049808792a42b027406b8bdd0d2e3b3c3f442ff9ff21c6c7bf92c10fba25fc17f870682ff19fc83292c1013a037406b921517ba05fc34b830524414b0638d908786e21a5c767c40b220900ce00d867f00664b0484383091d9d4b0600d867f17372e6c59850878cfe2d2c04e80d717ba1a6434b908723d6493ea4a86ba813b16bc58d849b01393b3e38d8f7f1d9e)) (q (ReplayFast.packedGroup 6 0x438c2f085e302ea2b343868d552186486c6858a85062e04a47a887d28347355c206802f0a0a1ba2092c02f045609145398b1f040e2ae44ec860514be068c2da90e30bc6077456689bb1e4e049457341a3805e2b1c53987c11aae103431385051fc649dc22981a3002a11f424f81db1c462b348e98ac10e1a264c4ab8a00834714146ab840d1fc649dc0178b1f0c4e529c1f58da908fa48cc76183e310021ff479087931582068c0c28596848b00bc1158d57081a141412287610dd34dbc8618d54848b00bc1158b1f07160914999826b264d0916017822b163e0e2c3748d568457355c20686290c4e141411590e30b3609149b8878f27fe19fc978893b8d8202323b0c59b0bc2438c6ab825d275e507c1a191f10a664b4a122c22b21c607742f185b51aae103431486270c0a00bc3b0932b137604d44ff800d040e0e041228e0917a60aac1dd804f127538264bd898317aa2d1c91b89dd1c122aea4ffd1db0c52189c6ab89ff27a6003c5e48d75128e506438682b71bc14cae3b0802f0456178c87185b51aae18a4313860513764cac4ff932b10520e3c13390baa6574edc5e48d7501163e1c0948ae6a5a718a431393d3001e4b4a3b0c76104554c9e8718d5713ff103497893708ec30e243b0422b9aae103431486270a0a3f8c115934726de27fc9939277193e5114a60844b12721a1497893d0a64f141411586291aae10349b7862704ba37fc978879293ff355c206936f1d864f3c400878f265508ae6ab840d1fc614147988f010b62114c64f934f288a5304a03822b264e27faa04c2b709814c9e2bf9072a58b4b145374da9881a51741f588f518a527fe8ed940928f227fc38690430ce650944bd422b8a0a355c2068fe31e0216c4a03934f288a53043148627071608ac6d4826b173e42ea6d4c40d264e07340e185051b5201c2115c02f105208aaa03c6290c4e355c9e9800d294e11f2115cd57081a0e2c993822b100d4d3e2828d57081a18a49198ec30ffa53149a786c128f127fe52e8a71280e2a0a0edc72513fd068e282840d1fc63c042d8878f012251b4a53805908fa005c0ed82a704660b540d1869aa69f30148bc8149269d531676188011aae10347f185051e0218a43138305298a4f4c006941b041553166ab8ec310021ba62069327044e1ba413582a88dd3355c2068fe31e02416c59a46e78dce1ba2993c879264d4d3e33f9179269e45d2704c6430c8e04960928e08a9870e3c15453279fc63c049934c49a9463122a60c3e31715122e248848b0c8545861c79160a97b2b2453a93bd14c152e621283eca96b0e3c151916105a927fe4ff94af9a921fa2a53c05b08125172a51c6890d1601c2733ce671ec5524e06e8dfea91705d473554878d024dc2a2ec0271fc54c0e2f187232605355e0178d5728b91e2e33a878aa90320447274d578d82355c85a547b9ab637faa3cca8114b6501c53750a38ffa20042f186290a0a356c90f8f0327a60a143c9918d0b4e1c8438290a30b6151c6540831d0e1a0af46f054698d822afaa2ecd570efd37b61248deca86f342c6564ead95762a1ca1b8ead1b395166342816b0d31514e36090b4a7e72f7402f87e9274307fc34c46018c022642962ca5b06462b0a85ac6cd152127fe40889fe9d573bec3f2477f952a1b0c56046e78efe1b9a6abc5051aae3aac2ec861f112e2c043278dad023210ac03487a29d57355c85a8eab1aae4b1485a8dad24521d2c3438505160236e2755c74b100a36b4343802f21c6178ca188eab10520e0c0364d578a0a42d46ab85d927e651142d54d57a74219fc2828793216a4b14a2285ab0b6617948718d5726e2101c8b554458cfe130c445869711ea24e29d0c67f216a00bc28285e30b564e84261888aa8871a24345806e9d571d5c7558805070220a29f9c80f29154bae3ab81870d724bac35e50b58c4e18a44cd867f216a101c9f9527fa4fe29b2a1bca7523ea2a1aa0fc0ab275d4e9e9d38fe2a83709a4142538b8cfe101c182941b0f254b16962938a9bef1a246fb538ba6762d3c1c482630eaa4e2c6ff541d8a0a19fc182869726e21e4c8539345283709ac9ba50b58c3e18a4313802f0cfe4dc434d93f31e9242d40bb93d316d2061c8bc52c58c52189c6ff875703224b1435c48a3a2120c32017c8a3005e15dc282916ea803447422853f58eaa2d3a9f9c6270c5242f29d7c25d244a0d0c0f98312a71f0f8c4f652eb8d1210aa962c6bd0d1244ca891d0e3080e4fd2451c505005e302c45182cb058a19fc750912926e9415e1c7900e914714140178c0b007619fc6768ea126ea1ea42038ea31146500276cc38f2215302e13291a683330624126402fa75e204c0cc802e888f3b648d641998aee1eb4206911d0332111a3b0c263266500be9d7880d23464e3c01d87610d023a8428291131eb244fc9d78c0b114650042038071005e09323b0d3af101a302c28287611d6e415c12d82c51aaa1a0c7f380ab23da0a4c0ba8693268e0d8282bc5051d6e4ebc82b86270c5220049f987a511464b148918ea11d46101c0385123a75e415c9f987a51146141475b92ea925719c43398ea11255415e9d785051d6e00ec9f987a520ae4d7ca0092eb26e1415e60593af10261d8440691db27e614142038531230e16ac89184530f2619c467791f720ae1c349fd5401a6be05c40d781fd0d3d) (q (ReplayFast.packedGroup 6 0x37fc06e891b0415266e36686cf1479240e04d90088c4f004485e41a78056069c313801a834f081c01585831336189c8d981a7158201146ad860d959a2b1c3d98aa3157228ac704919321621c34306899305ca255c4818fdb1401069e01583c71336189c56d86c1034e38ae3a99460834f2b5403a80791c56264460f8bd30d9e0aac5229461176a08940d3817318da296a790d1c10b5938ae55a8ac321622afa4cdc02b0c4e266c715804524663b8e3608a809c570f1c313899b1c562a043608a849c570e2c4088808933700ac31391b3133638ac0228f210d8229bc36686cf152229147719043a5663fe60b98de525553b8e51189d11dc53c8655a802b0d820112715c07500f20f1c7158bb51d5b0e2c4914e2b8716202a4cdc6270056367a313d10f078f00ac3138629078e4f4c006800f0062266c00d8b1f8cfe3d224cdc3c70c4e18a458f899b127535c60ad8f7e977735d45dd8f6493370f1c313862927a6166e006800f0062014c5be43c7878e266c015859b0035266e75683c71e42356c015899b008a46cc1c08ad50c0a13e45a68e2b0b96359c5e982ab1ae247648898add1ea2349c8408f27132235ac1cc8bf508663b1a7a8c6c114dd38ae1e3802b1d5a38ac4cd8d5b008a3d0e3608ac29e430f1c6ad802b13362b6c0224ead878e3ab47904d678b96359a790c82918e53ab61e38681078e356c3a986290c4e1c6c93d9285228e3a840384e6d84a63f42735d3b3231d36a6343907093370f1c2cdc6870ea63d5a1e3c02b078e166c00d881520d5166e1e386050056160c4cd91b31b522b04022859b1c132b1c56687b315462ae456a91930e1a42c4361899113260e644ab8ec71402107c5b64da9933600ac56a86051b52382473594689acf25ec4c18bb11acd39ae3608ab515864a3c64690b09c1348cc1e3459b90220e041a0859b0fc936a60158ada9b0f1b345474d579b3232b63678a3e993321145404c4994fe29b455d93f70a2e095c67a85d326692bc618e897b12f2307c5ea88c5017e03c456987150e26214c62489090a96095c5784c49983a1e2464c81bb1d812d664bd897917aa49945ac8ab714e229748008ac896b3476c33994bd16b22e1e2e592d696c729949de8a5096b329649de8a6c96af0ac43008c6095e3107458849f9956a1b1c547489986323f421e3c3c70056266c00d48798a9e29b22d2c2c504b644c21e3c62900560f1c44c89f9008a0e2c2d2825d0f2621e486149f991320f1c36086cf1b0e291243cc0df10f22fdc4149078924b096ca614899878e096c82b43c793360f1c015804504c652d21e3c02b133646cc1e38adb169a2b7436089d114462a044d68a6e878f00ac30288990862266c8d98ad50716169456d8add0d82288c55a8a811b3a13e44bd897913062ec405f8b47124a3b1c27c8207060a2e1c21083c7079201c428f80df04d62bc24cdc757032245e244cc02b1132266ca29804493371d5c313862913364bac33f86b723d63a8a44cc6290c4e0e2c44c8bb5124522661c585a50c4e201c414859b1132005406f826b10f242bc23e92a3093e1a7c8b0897e91330e2c2d292f11ac1166e598859b16ad16963c885a516b24762400ccab15391bce58a83691e85199606a8e6c8b33060415443d5831243ea0e2c38f03160994154402b80563e246ab402b805610346ab40e194da323c532402f809e4302015c02b005e521c871402f805e00ac2828b010c9e16b40e2934726de0384a49940313f201ba070c0751ab603820e2d365005f00ac0e2802f0b32438c2f28681247e3b6c735875327f9049615b8b62805f07140158505005e4d1c7f1927708e2522c02f402f838a04943148627005e14141ea8b1f17923e1c6ba941904a650221eac02b038a14147f1927708f21a043c9809100e2053434d41db9586296c5b18a6e838b18a4313947b0055049631486270056355c28285e31fca049493b847908e2076c0e2934716064dea0e2d4c1193e41cca408f5907aa1e4c37c86f30fd21f84085905b06b62004006818503890f56048828483b72d14343874b01220a14624806c824b428c7fc402b9aae141401585d90c3e15cc44b85ab024a222c03b84ed252a1992092c02b2672355a015cd57081a00ac0ed812507aa355c2828899268e14143178cad21c617840ba93710d3e1a0c0279436995b14142d683eb28052266a22867f0c5e52e44ef937487ab00ac0ed81250a0a178c2d6946507d614142f1936f28ca510c6aa402b9aae10340ed8125005e4d942da90e30bc6476c3b093710ce200ac56089d914562b1c52f8acd14e6474c396870d04a60c8c4c88993107e25344ab81b903761b8c8d98d051e2a0f5435888390d8a2262015c12526ca178487181db0ec24dc434285e50a0a1a0c656878f005e178c2da942f28a252cc8e080c50a7a38241548da9005538268ed836706fe382491b8991183e410a704cead14c136a640490b7105127fe0b881a68ec319fc9b843eba8a20464405422b80b611b403780e083b704940ed8d57081a4d1c1f5822a8dd305b483d43eb8bc62f74878424587164ee20edc1251aae10340ed85e3045708ac6ab840d005e1414a17826307121e4c648875d26824bc2115cd57081a50720edc5050b5a2d2c9d341a3871a037475d4125805e1414302822b158e2ae41228a730f8204944dd81a30b6a) (ReplayFast.packedGroup 6 0x19430f88090bba04648e28b6726c5226683783c71e09068e032880f1e86068c032880f14ea205c5438b690ffe22641298a61228a2cb244cc02b154a22645964c7782da1a6244cd145113229825b4d0a3165b1b3c52541a3878e0194407861f07122d3c13193410eaa2f2406e81a32886491404e492580ca187c407809d288a32842d943c780ca187c1e38629871e2022313c25502ca09fa306d22f149d0f1e0158065101e205c1e3860d0c4e18a40f18a5e8c5300ac7a194690e1a1b0454f85531659189e032861f28c208bc492460d80ca187ca30822f1d590f1e032861f221d069e3148c7680cb00ac1e381a700ca006c306874b1a0e01b4015801b084e3302306c02b00ca006c33f81a70c4e3a84833875516d218341c88c4896d319fc0438b69163d189e0328627198300ac00d867f1bee05fc5b58ea12929189e0158065003619fc0d386270c1a142c28682fe8c1b00ac032801b0c1a511433f83c70b5616cc67992f701a22d0402f4c499236454a5acc3e30855277657d8cbe845700346988cfd001a08ac23e460d878e0194406880907221834015806500360f1c4068c43163d18360158065078e2034404801b1aa20e445b441d981ba34c206dd47514e10196015806501b60764022874b0d0e277423b860c93bb019406d83c70056076402281a700d9076603283c703b227743a8912f13b52cb69ea81da93bb00ac0ec80db00ca069c1e3806d15aa2b6c3608681156a2b0c9728a6f13ba25ec5e982ab0d9e29145e792db14b527763db8784864f28649ad832683b301940ec86810e3637ca379d27523611836a18859b8e120a1c35c41d980ca0f1c06d802b15aa069c68c806d1bc63dfc0ad86c1150229bc9ea8a5b165a2f4a036cdad0e961a1c1c8806c81b701940d383c701b604961c489db26c237fa06dc065034e0f1c1c4826313b637748c68dff166211c406e85ae80cb00ac0ec80db024a2ae45518acd0b9601945398c4f25b6297a032c12503b200ac2c1859b23662b045668ac715462ae48c9860d216201944c989570de5166e1e380db06f2069c40588090eaa2772092c0db005607640d383c7024a0dfc405875d09a613243608ad515b613e456192f307de3834a29412583b2069c06d83c717b250bc3aa89dd0b3604945ac8c4f0b9648dc4c886cf16c63c6451b4b63831240c25acc1a7078e2f644ee837f174a29b49d98a5906463f424eecb591bfd166e09283c701b600ac0ec8ad5034e160c55d8bd9285e1d545e48b5923b629d42cd8a610582253e6458cec8b372b244ee8a2f056e094c5e98fd712f619e433d8bb1118a166c82f85c9129d2d661bf826301ba3734105818f1ae5253e588883310a621f40db831f1d81166e5e98cc112f5049606d802b03b22b545528aa106fe049452a914519590496015870d1aae049453440db83b20f1c01580db0b36382402246f38f661b0c3868d3e81b7410c7ed83c70b361bcc01581d915aa069c27c80db129e01dc5ac8c990d92211451d802b1a4205cc679909125552d665e984f90f324f544228a7f1506299452886732101253e56a8bd30556476c4a7825b21160a8c4b6c39122be00347f3494f97a64f544a785cb14fe0ac452c494f8f324b5c4c58845150619cc5b140db8de613e48218fdb078e166c0ec879900562b544bd898116b22f544a7825b24ca036c03b841d0b6a172c69086b18d92290a20ecbd51865036e5d88bf517aa13e48ed81a7078e00ac06d92630b96401c3398a1f276e0e44624880b083a1cac6c486b081b700ac5ea91db034e0f1c9fb87850f1a1a0c3428d3127f2036c4b6504383b2166c7a14f219aaa1a6c0b691e49a43096c16190a524721e34790459b83b2069c1e3859a95e337dc91691248b3720a4621880922be0e442cd46f383b23f6c8ed802b15aa160c4e28a17153a2a945508a7b14d2410c54f91bd1a42173c2e882bd063a1e645e98de115e21c54379863c9a432e444c88c1f1a41410e01581a7078e20a4648cc43192220227edc1d9078e38261c488291011373e0b9869e9b9b03741c6830e935b05b48a941d9878e34644d6802b034e076402283c7169e0e246e784cf04c638243c693211b9a035c5ee943f0d3132461c88c7e935b076464891b30d822ad453786cd0d9e2a4452289ad2086296a4d6ca8100562a7c51189d11359324601581a7071207647ed8ad50d823242704c7931c1216ca648c1a7078e2d3c3ae838900562a7c9ea800912f62ec46484fdb868e424c5fb80d701be522498a81511f2707cc0eb4c9180562a7c36686cf152232445224e0981be4a826e7c75d12b63d8a648c80b099e373c2da8b31199a4c8c1f78c909b9f2d2c2d792a124b6035c5ee495b871a202a0ecc3c71a3238241e381a720f207647ed8a4912b63d8c3aa91751f25256e524867f1d420e4448d86d112b62a523e0c31904a61f041b481b91b9e24d24add1fb12b541e670483c720f207647ed90fb8d9e28ea7edd1512146134c7ed8b68a0f343ec0ecc67f1d4238241e381a719da142c0ec91e500de41e20ecc25b0cfe00ac0c7816d02b24b440ec50fb805638241e381a721f601dc7ed8cad17861e643678a39148626c450189aca1f741e43aa90c1a2ea266c851c18922f141e633f800d001e4c027edc67f20ca02740688bdd295e4fca704c3c7034e2d3c1c482630eaa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a6274844a92b733742db8ab0929708dc1b48cd49277141c284894a926b20943d4492b859e381a492c6351c263472424c4fb1565187e1688dc68b2f298c53b883515120c64129801b154e1a8c61588d715120abc0948c2f07520d9c11f82a7031229322a3c25d0526423c056820100bd115e196823f1ff60e821e3c2af065a17047f442fd82a61e443c7817f0d721d3c3778049001d069e3fe9446824b1a0476d869d02ea05b47f5849d00bd036e29a80ff1e022c0c2a3406da876451a032c55314f5002e005899e805700ac032861f29bd00ae01580db024a01b417e81a703c6165c52f41a781b6049403682fd14e601943a88fcb159a187c4028817150a115c4cb884710160d9c34390a3286229249228935165a297a036c12500da019430f80db100a20243a983911ec501b60928065101e069c01580db0c3e50540368e2b1ec6078c52f9429078d069e09280db1ab6399a092c0db00ca187c0928c6f034d10760ba8698834f036c09280650c3e359463981a71275049606d812500ca205c20e88491dc5115e5698b910e1616d46f9878d1601107636080db024a0bf420e884914de115c129859714b5115e0158a9f01b6049417e8a6f00ca205c3a889db06ce115c2cb93d488af1edc0048fd712f619c422b484980f201dc3a890c08de745d44cd441d80ca203c20e8f428b2f0bf4032861f0ea2276c914922d08ee01dc34091131be650c4790850d0d2a4914379441d8ea22da217ec4770ea2019430f8b6123ca4cf42d9939d27b5049606d80650c3e01b440b8ee300ca187c06d880f024a205c17e841d0d82165a306c0531775165e032861f1c5601b40158a9f011a13e464c897b0b2e2f541298ad314b61c2c1e3c681078d165e3db879912f62f544848ad30ce21c2c1e38a3114b51076032861f101e01b47a143c7a226142c28694330d310bf67a8806d9b5a0e3c036412580ca187c6ad8124834725ec00440db81b62b1c0d183c705fa2b3438687b3005641bc56084af154628ac4ec80650c3e160c8d984f9289e26bc542880514e6078c3068ad31256297c1288991132616d49228d6b12ae1b0c3628a0114920b0c0b78b6d10920a5217ed06f00ca187c17e9462878f036c20e8ac10b2e036c0158ac7034601944078acd083a2b043d9870d00ee187c1e3899312ae1b0c5008a9508a624940f18a5f05861ab491c878d28ed249606d89d9145600ac5518ac70346019440b8a85101e2b3420e8ac1236618343d9870d0e5a0f1c4c9895709d606c43618a9504a2187c1c493412186447c0c0944c878f036c032880f159a2b1c3868817150a068c03b83c725fa2c945698a5f0b6a29cc161921f1d0647a2306c72d0ce613e43d9870d095e019431a900711c634144af8955132217542e986c309d63724569895b194e0cbc8f2877510a604ec45081de883b036c5638065101e2b343868817150a068c30f875510160d9c1c48a73063a2b4c4cb8847083a1d54851441d949208ae11f936a8347036c1e38f63034e036c032880f078e187c0d1875d2829068e06d8065102e2a144078acd158e1c3401581a314e62b4c4c888bb063a2a8c1e38f6313ae036c33f839114be31246aa41a383460f1c06d8f63071a019430f875d1015068e06d8065101e0f1c7b1861f071a4d0406e90df1249036e0d180db045641bca3443d7883a25ea0d1c0650c3e513c1eb80db045641bc0d187c523b600ac360860c92db002456d492b8992133c03b80650c3e46c4a16866a8c1b2a7c537855328e108ae06d83c70456069c4a3422b878e036c11580650c3e513c0d3808a8457068c3e283d723b6036c01583c700ca187c30681a71f0e31fc0088053001e0234115892b0f220a941558fd704a635d416186c91ec918361e381a301b60f5c57880650c3e20241ca8553034e457c8e1860d04560aac3c8896c95e3019430f802b19210f5e06d83d692b71ecc032861f26850f5e032861f135d036e0d183d712b6036ca34494780220034007894681b7019440b911714e2275403288171506289c0158aa10aa634043e291db0b0600246f090d712f62f5461588c519ea0c9c60e88a101b63104a2b40db9a0229c43e291db01b63aa49e182532755256e032881712b63b8c1e381a307ae256c65082ab00ca205c660808b0d9e2bc451d4cc18722330415b8a5099834514659c2bf147532860158065102e29ec2a9870d14ca1f148ed80091bc225ec9178bd5186616d47718065102e3284596808a9943205c1c8914521f5256e0d183d712b52cb603b867f1aaa096c75091e502da397c379495b857a019440b85610c1b1c343e291db1bc20c5c18e832d0c1a1b3c9288a3887af256c1eb946896371c5c7ee43d792b60f5c01588998aa62b6a1ebc95b00ca205c77183d705564f7a1ebc1a30e1a00ac0328899095e256c56d87b30c3e160c5e990d71bc225ec18b8331065a2ec45ea895317562c942da85d325ea3acc58d872b0ffe0c340d883d69637019430f8b4e92b72264032861f27e9226603283c70c3e22643ae895b1bfd22661e381a31bfe1f14032861f071a4d04a2180dd1ac2328404e41a3834622647a180650c3e41bca0588049133019430f889928c62cb41e38dff05fb019430f88090bba3f2c26791b105fa32ca44ccb2d00ca17741e3861f20de22640068cb3209e16bc5b38b1a965b) (ReplayFast.packedGroup 6 0x385c3f850df859a096c861c67f214901ce40d8bca80e301cc66084a91a7501be037807099830b347039069198101ce130825f0f1e4dd42038d3a80e301cc0388030a1831bbc35b449989321c0285cc0d10b61424e55185c1155d424603c80770e9a45d2430c55f0aaa2a2a1e1cacd06022b3a1b1c3bf078621841b1508598c2404442544c78f5a44742635079902e41aa0f8c1f10495412693b918b0b613cc62b98f30a08b1ef43e19029951200ac53e43d5871e0e441ea80309fcf0a1c3844f9f91c2262a7bdc02b1ef61c0c3808fbd00ba3ce27bdc02b0e3a1c7c79c8fbd0e11389e3cf90289bd3434c2a690950fd606248a890a30cfe32fc0bf84130e561e441318e271ef60f6c1f193710f3a3e7c53e89f70c2a37a27cfcf9f0fb249144124f9f8b56012485c4f7ba1a615343c8878f1aaa29447138265212a29943de82510d321a5c0b883ef07b6101c1ee8feb22a229ec00d8a83150229f439f86730f3613ec9ee8fa70c1634fc40c8a7e84371fc410d87f49ecb15643234c6f8062188c6374f6396022f742f9834b0fc931d6609840d171a4214228865d0db215043c68c749d5f15845e94e498d021c6c3f0869711a3129c4684db58596291a6bac767075135361c880309a1712a429c4cc58e6a1fda56ccb990a39143e56c850f12d609741a385090156342c14981750f4a35f429d4ad9868e09742878013058a0a4414981750162024c59591f28fdb13fc2c7450f998a1fb487887270e360d1c12e8ad9027202c48f980170a1e2cea662c34704ba022256cc7ed21e225ac1a38bdd0e4a02b42a390090f4a1a542a047f9956a2b6454847ed92d6203412e83470fb22f2482287ed1afa07cc16282908fdb1fb40a587f90d06353434b4bc98bc600ca3fcc07300e201bc00c47f78ff21ddc3fb4bb7898e46b258fc2c5182525ae12e83470fc61f9413a8bdd0e4e040c91d816d23e524c660b83e50d7524a6094856f0c99023630588fa806300c458f808c924f1c541998dbe921b122c28d48758f7e3e7a3d7c71b0d023dea391cbdd0e4e1c6c1a58db480a7014c58045d79262125442985d703d6320224bc4ff0c2a386c2a583d108c50c1e3cc82b101e509ce1a3925082672c0c3f4408b8b6e13ec5db400d801a0234018c0190d823d8a006c00f00220034018915080a72cbc391401990ea24a43d7914d005a4edc00c881917921e74183808b001e003400880531eca030411f82ad124e1ec413182a904e60d9c3f984971fe900663d7914d0f3a0c1c045802d276e003c006801100a624a47b28273003233ec493826305520d9c4f187f30ff224343d88605026625aa00cc2ad047e267c4d28d6b108e26dc493826305520d9c7fa83a112d60c5c3f2932d0b6a41fc00c49298f5e0c1c1658fe68f5f00b49db88130f5e15e484a94490da23d9243ac8751ae91ebe01693b710260044007800d198a1ebc4944cc5963e1b140464307860e00b45e893b6928f13fc4a3430780a641e4008800f001a4534183800f0022003401693b70aea006427c857928924124046801b1c92251e3dd8615198900b60078011001a00c401686350c5a4244a248947235a3abca4b808a9d5f251c0158e49001e00440069091289215dc00c85b70c0e13fc0298c952125251e007800d00224534183808d0e6a18d4316914d001a003c008909128920c1c4a3879d0c1e1fc44cf8d6b2181251e008800f001a1ec43dd87b90f7a25ac4868947124e006c28285e326063aba860c05316f235d431a800f00220034018802d235a15dc00c801b253e3922849cb791ae9424658f86c301192c7e007800d002200c458f5079859241be1bf82a69fcf0044007800d1fce098c96a5049a092157ca245049a09215340078011001a00c4016840d089941260078011001a412282fd0c50bda080c81c49ef89de27ba827c5ed0a7541262aa8018a08715cc2f68f309fbb307c7edc55917a539ce02c81cb209119ae38f8e728a03140433c890889431284253866a9fb32a9c2e58ad09f97096c8524f878b6e3dae3058c949ebb182c66d4f2186ce3f6278cc4a7052e48ec29b85fa8e8311743a086e29e0b013c087868d094e0f7498c805e92cb1bfc4b24eb3943600ac5194d799af2268a756c4ff19893a0e2ba8fa49ccf01642ff4e0da8ce2a0a704c18f054936e69c78dff098636e26ffc68b2886528c03990e89bef38145684df38f1a142c8a9818f182d37363c6850b0a1a4dd40c18c169b8f13e454e4d978c1e303c5c48ec69b134ad46b9c02b1ab713e46cb4d3f950e170453d4d31825229ea690c31d0fa513d627a80c299fb10042bd4cf39f7e2b44a5687f099133aec644830e9933441464c830e99ab1ee43dd8aac917309a445c4cc1a502017a653c3f90bc63daa391c7e50e463422650c17500bd3266135941a992310342bb86d90a821e3404d869b18ff056c13f4c49917635ac5538fab04a629dc0198ab3253e2af42bc8f9915a217043ef44a389461e3436c4c2f8b7a3d725ddcab5155230e43558abc965b33745588abb0b6e2a92580c7e30fc20d246844afd898611f211bc3a1074608dc9ab4af1850e4d22518c67f188a45441be8afc93b71094200844a92b7017c5ee8d9489d32a9455885b7174d0ff61fe8011084613a2316c62d005618c2123c4f912b614720d6d42700bd061e0c382470359)) (q (ReplayFast.packedGroup 6 0x1c8c4684b27964e50bc5645449a87e4454a23c80d288541d68818d7d0e4e41d2a21c263071226bc40384d528a242eaa1fccd515961efc559543b90323d8a758ccdd213a3182449ca891d62224a786c8d7136d2cfe3c88cbe90df3c342e18b3f10dd3b7ea1d82b31dbd50ee52882b9146d3b467688314a86f29ec53c856913cd50ce4e192d69a233444802542f8f7e2ac2a16ca7b18e229faa0cd419156d279e53d8a5113ce29f2a12c7510ea600c2a0cd419154148ce9198aa69ef31a0438d86971efe34f4908850f1ef150765408aab153e2ad49fc8a9122c616dca0e541f85a23f2a8bec68522f950765cc8928a837182c6d35419955a4a7c52e516395562ad48b18a5aa82b2a7c2758aa0a81729ac534929f149d50263688a3a970f2a1c4fa8a7b170e29fa880c45d2201501e3ce8a88a8071a1c816874b1aca04743168a0d09a232da9ffc56f14d94ff63cf8a5a9d171f8c6a48e8aa37b46f454d53f9955613ec54f53f7948213ec51f53f589fe2aca9edca7d06d629aa9eac09900dd4f4e403811d10094f4653b825314c5445688a8a710f862ab2424c849154d234646887e0a1d7205487553cf90120e0c01853cba646201a9e1c2b7146d4f060608a38a7532f649d693a8a77328e4523872f19f5232654992cb1fdd098612f8260879b00ac1e642f785ee23242c953b7920a25629d7c81d0fcd4eae362869f02e629229d4c62300614c6623c806e9af335e447d4d859b0a183c0158a628f5f1ebc98c536b88264daa9d3c85f007615ec40f8fb49a3b181c68e4fb58cfe0b440b98be5035e07f40b98fb4a0fb41f42c753a1802e1a14a525375825229e29b7c40500bd4dae3958d06a6c7508c2619050a6c334e4317535b823a18b2745c7e11d161f8a5bec19f16f94d5e3428176a69f4d5c1ab835917ba4d3a9abc80f26854d3e68490389e333c643f453498056203c2fd50098c16331a7bec0b1201104964b5871b1efa09d4003810f02494d0e3f187e50e4e34229a0c0a700dd4cf6393841ca07b10ec81e46258c46189299ccd3906094cd6406932b9012201c993d451264713543164449858a1122990c54d0af2204c5458947154d4c7e40987a68993207c5e543dd93b6109412784c91a0d098612e82611fd60f740374223877e0f14111824aa6331a0438d82750fc2043c9d0805ea62b3a544a347af8e421f845b384a70f5d1896312803091932414464530380763152980cd8105514bd600b868b182d4bce80883a8a5e31a4c29f52eb95a22af45598df71b624b966888fc29277434c526893b1ed2363e2bb93ca92771a0449d8d8f1ee705a434d852721a5363e53b85051c5a094c340826d149a363c568832325ca1c2c7b9869b02b64bac4c888bb056609da975c7cf15a13dce7b98a4ca5cb1a0434b8699284625fc96ad051099e1c0a6c7c6810e363dfc34b942312fe41442678d8e8a9309b436a82cb1e06141449d92d511fe152456848ff84da3c0c282893b25aa2acc15587b5059223fa96ac1d30d021a5c947905112ed23fe544832d0e163b6c57c8997108e23fc1b38da502024be2781c6811e062cac751826b080e01ba052c0a501853db60bf86bb182e47ac7b652d3802e004ca4a8698a5a33c1c0245067802632d483384d30ebd4ad640c87e0a56704541544f959f2a1f32951c2cb25431ea43d692958af22092947c78d25031c0c2678706a4eb1c0c384849f08f532061968c809ffb0e147fe494f858a253a932ca4d14c6143c53b8511058a253c16e523b80ee01e41c942dd951208fc09485670c6a2acc7098e2d0c8e24fc4a48907108e0b644c382dd2081249649292338b6e2aca7fcce9721c1165e2cb911b154d165e16585111ff2239455e85970a2236247fc88e51c2648cc41a8a889ff33fe484a52338a220e5491d801b11ca2acc55e85b70a2248ca91dc5110f52206455e8c41248e16dc55985978066165a57dcafb2249463e8c78a9c8fbb0d9c90a4745827217e484a87dd101a1d1428785b51c26356c720924724ea48ec53d8a9d153638d40949264a477384c91d92810f3a098c83f8915173a32fc5dd5281a5024a16a41899ea5031e744fb89e306ce325490a8efca4eb39046ad8a5914ae2944094879d24cb191c131893f127a241c5ce8fe0a4b71cd44fb523f94f232545294b3396663eda8d3c2691a72469a91dca5714fa32545545233956613ec9234b7b92820e64870492989ca24a23a2c1390bf20d045bd881b09560dcc3a24f258aea430429d8f25245b02a403752298c9e2d2c037521fa35e396a679ccf31585486e162908b02e652428fdd09d1d2147a633f8c050d3212a48444b858a162e128a1c1d327813a9e33a8ea6875b0eb48a14243849a01d412151db8a12141c037878d23b310347d451c38d16063470086b8a27315849d44be9a532158489c85090a0e01bc2af816d17d22a5289cc561253215348b793a8a18317bc89c50558d321a5c0ba840f00bd3d2605a8f489d1b1e4482a4d338d0e01e43a68d3299fb1a1c24f8f3921812f1e8e18e8d1796207c03882cd178e1eb4130806f19fa34ea8e2c7cd15a1258e4b18774a3872f2c1d79144a37b182c54e51b193861f3a652d0030b8232928c7d31f0c85462e1bb830ca2bf1d343a78030a2630ddc018512f8d6e5154948511f8d7205fc3af51178a1a444e285806ea1d3) (ReplayFast.packedGroup 6 0x3b6c340812f0c4245e40a48b6b180a1adc21d843d0ccd0bf645a871f01321a0417e859b116a1d34a14800e85fb073c32b418d916a1c7c9228edb0d021414953818d2172227c007418d8e3e491428292a71db63e2445a80171e0e1bdc377800f031a0bf49a3936522661af217ec6810d2a0bf40ac4af18a0a11e489148b58e3e491404c8681116a01bc327847926162bc43a786b8916b1a04750465989f2154c45a800881a31c7c92280991db61c6c34080d10026005428680d50b5a4a9c79286210036351485e87931f62024440f865915ef0d7408840d18e3e491434080d100de142c327847926163c9400d91d10cad034663f871f248a026476d871d0d021d640688e8300360bf43c985a915ee1d34890817e98ff1c7c9228edb0d023adc282801b18fe16bc23b86ef1b721ae4683884d0af205240078c05025e4b0263fc6210c3a168c57bc019113f443432b484d831a45e23ebc93b14c5026638f8edb01ae213404c81390a0a438c57b8e831e4a02a482d9142813331fc76d80d70132188430e824b8062044e1318ffc813300ac4268edb01ae1c7404c8af702262ae452f8acf154633fc65e8a8482272bdc04c802b0e36213463f86051db61c7438587990226092c86d8403238e264460f86c10d9e2f4c5628a4d206a4ab2125c0d7062e450c12587990c0a035c015870b19fe37fc9568f8b0f621fd42da889e8497035c18b914300561c2c67f8dff1f162b542da8bd312f62f546818a63065a2a22089cedb01ae0d9c08983171691044e76d871f109a31fc302871b0056208404c8af702261e6438584031322262c4ca8c1f173a2d1c6ab8a6314b21ec42e5856504961fc2201c7cf1b7e1f5c7ec84029aaf3b6c38f884d18fe181438d802b1042026457b8c6d0225092e3b4864282271e6406b802b0e16295455381131aae0d9c1258dbf1322307c7af8a9c8497035c18b832d06220c3c53d81d10f2236642d8824b02120f026abc02b154e29543cc90db065a355c53d4d67a5f2452c5b041138e161bdc131831506260d9c0894af798fe3b6c06b871f15ed0266426871b18fe3b6c06b871f0e3a1a045668099154a2bde28290e30b623cbc37b826326b60c5204cca6101ae359c67f82631bfe2a1c8f28f8b056216d408689a90d9a0fbc54b809915ed37fe06b82631ffa00c46ef8387021e0c5437b90b9215e444a6b3d2f903a6452c38484cd24a931fe76d80d718fe4be48a1810f0b5e353e23b925498ff3b6c06b8b85245201bc086850d2725213676d80d70e3e1c74846884d22861bdc63f85b3170a14340374c7f9db6035c38e908d228609748f88ddf18fe00c2426c681109a4e4263fc25d23ca2caa5fcc4f90aa628d22ebc32d12f630ac41685d69353154c27c89a900112f263f4869f062e31fa597c0310e9a021a57ec605253526b660f8f5e877b12ac1df83bd021207f402f494fa1ce12ac3f1475f8cee238a337c27b0a3e0f2479446698f1e0a940aa80548c7315646b346318c06392c3d740af8cd219bc31180ae88e7163c2c680eb07962c2a1e2c3c506922cbc6be87e0878b1f942fb8ec486b7047487a42ff85a62092147cc550766451204ec79d1add02562bc803a8067499455e4027813a179c2ee85e91662009c00d802b006619fc393869728b2454c3c9828f22a600ac04a83db08e64a4204ad15315fa01bc04a85b2851f475c05a803125220f6c8b5426b956e2a842898a5c826b0f141de81150269054e33f9064813b0274013801b0cfe3a8204ecb95004e006c1358153005600cc04e8bdd25c64fcc3f486990f2626b46a4409d804e006c1358153051e4bfc013815300360a3c13582ff013a034487a891a85ff054c013801b04d60a3c00b835b05fe00ac8eb906686b7006c40c8fb105fd0a3e13591530b6201242d58101016a393440c862c84d71a24345806e82a700ac013801b02a609ac3f4803317f2253c6a4426b804e006c015849f02a7054c9c78dff15f9054e267875f28e601d4a518d4e804f00ac30185050bc6009c761881b103209ac0a991cd1fca15342bb927708a60a3c3f4870b17ba1c9c05680a926be18148eb930d1b72468492f929b133a268c4a98b47219a38943fc428f82a6009c7f28ec310361f6c34f8285821607fc147835a82a7009c761881b0bc64ba48c383f90f4a15dc01d840f02a60a143ed8eed02020d6c9f981ff03f651643c781af00a90a162f19187080e14143f4869117ba1e4c06a8eb7050909ae0138ec31036178c13592e9230e0fe42bb91f702a7178c2828407081e19fc60b93f30f26054c06a828484d73b0c40d802b151247342bb8a7923ee37a4a044027a892206431c85e30a0a00ac5e48fe526ca3c048eb8f2f0c623954135802720b60164188830503ad09ae2f1801304d52f262f1918701ae3d22301d42f0056478c09c8bc90aee180c9fd87b923412f26a17802b235e478c5e4850f027214149f64f49881e2f748834b9b95061ee45444b4b94ba1ee45314603a85e00ac8f181390a0a46bc301944910322f24135806f0d121e4c5a583db23de2e6c0248f48969701bc344850500563f9489783e3209109ae282802b01be09ac5a58f2f23ae18c472a820aa8933b0c09c542fa22a50fc5939449289a4854a175455832a36d43d4544da22a0e24a1f542f901a143c83a867f26723a8c1318ed90712))) (q (q (ReplayFast.packedGroup 6 0x1f462e8a5a80fb23fc03e860d01521c6c3858681227e283431793f9155629141b18e9101420acc4c891fb1ad622ec2a6852122c60fbc5e8869b1502056c640462f81521c6c38586810f361cd40608bbb15ee0aac16486c5148218bc51d85c1132202841968d6b117609fc6318520977713dc27d8d6114d52bde7df887b1c82384c59690d10fe128367d98a9e92773d8453d48ff80fa1834531913f112f02a4559871b15a23efc3858897182615dc47f893a912f2b4455385c1098d17e66248990898f31343ef4447931626545ce8b470c8e2eea1c1cfc507be3a8a09bc81527de201440487510706006203ec71b0152225c50c85f90c1a3b6c3408447098e40745068ea3080201bc133879320ba025c02a87a518e6064c154807d071204dc57b44c7888e286444b857a888f225c50c871b16de02a4596860d0e1600e4223941d0c3634d482c9037065a26444cb8d6b108e41fc99844478152286450684c7088d283669c8eb6888f225c306871f0d023a8c22380790ea228340ea880b0e123dec64f844e898f286444b860d01521a041c493391d46111c263913c98b32aec0948a86979f099c894806e9433286489f4b6f902a3a1a50cc577081a00e47918d8e93bf270c94b87d2935b31cc1c88c6e912f204c3d38579227d21163628aaa8ccb05b40ac465593be27cc037462f949628fc7488a408c1b096c38e82c524364222291ca410a1b1b4454643639f422a7a0f1c6c5148102a638f8099001e0034054836303c605ea1b1c0a9001a003c04c871f0d02078c9ae8363059e1eb4845806f23ce15ea1b1c00d015200ac38d800f29b102a6006868104b602a4676850d0a1601bc0b6818f02b20636378917881531c6c907800f001a1a044dd825b00561c6c04c82fd0e3e3b6c385818d06c625ec5ea87cd0152078c28bc517257902a676d8099001e0034340818d0e1600ac38d82fd04b626ec1b1897b17aa1f3c18b87cd12f22e7441082c1015204148e58367077d145e569851714f50d8e5e982ab0d9e42943608a4485ff3f6455e41e38d02141457889df03c506365608045268e10340c640a9801e00ac55e800d01321c7c76d871b0b6a3f642828af1268e02b4895869516de14ea006c681001a141438f809915e200b67508f5900dd003638d800f013200340168acd14e62ae452f8f1b154500b6015871b013200b409686810e161c6c0158099001e02a41b1802d05fa183495e8a69149e1f342b380a1132235ac638852309ee0bfa306c70b00560264007802d261e076a17fcc0b1d49076e53b8aa7149a298c15980a115d500b638d800f00560bfc2bd871b0056003c05486810e3e02640ed870b06c636a401691e70c190bfe3d682ff0f4d18360c493e525450d8e5368a5915764ecc54e8a09064602844c88aeb11760aac1598eeb0f5a290c0ad9151114e11042bd41db88ee1d347f3817e825b2b443ce9200801b02a4015871b001e02643858799001a298c5308a59149e295407490d91322307c3668a5323ce0654340884514a242440c4907127ca1832006c02b001e1c6c3d088210152026476d868103b629d4552920904a64544622907109a60034a558a31025a0b1c7cb8fd083b71c2c38d809900560bf400793a31322307c3d08ad518f5073e0bf824281531c6c00780990e1602a47a18f5115ba28244c88c1f0d8203f67af8ab481a326b44c840a98152034206ad3ff14cd03460078099008902a6015871b001e026417e871f1db61c2c34090e315e202a441091df159a2b3c5398ac1240e297c39a8a091ade262c5428b9d0fe21fcc302836718b20b1c07e8362815300ac8cd80a914de2b0c5628a5b258a46a406090db06ce4aec16990ed1d4201ba054c5050db200aca4c85050db200ac17e8ce529621e6c39a85050db202a44ce8bd514124162054c5050fe2181462c80a781aa3adc037400f81a2003c0538f8901521dfa0c6c6c3152902a638f9245014e14149538b6b0062034438d862f1db602640078af11f1244e4385818d00de035405488971f4a194c32a866506ba076c15f9189278506361328edb0e3e49140538505254e28645b580310d0206340e74b6ba48a4b4250cc6f721724432317c71f0132029c57885051db6078c056850501aa49e20f1c62f00dd029e05382ab01a2003c04c868114322b040f18a5f0d8a1b0c52486ad1529286605382ab001e1b043678a45179e22d615b8adc913f1b04562443b81aa01ba053c00f01a2029c5608a9f004a00ac007871b1586026453780d115820bf438587cf15a64b1454086cf148a0b345e740a7801e03446cf80d1013210ec01580d1014e166e3608ace814f1c2c38d802b01320bf4068800f23be483476d871f248a1cd46b7859b0fe626745ea86c10f9e2824542831714be096c160908b0526322c053931924ed166e068802b001e477c385871b01320bf490687351ade3b6c38f92450e3a1b04542859b13162e743f886050c9e078c52f825b058241a4426d08b0d5f4d04149459b945627640738b1b143239e494c84f9108510ee3608a7285fb1abc4fa8a74839f073c068802b001e477c38d80990e161a040c5815902da4824903802b13ea158417e837b1dbe4a5c6f042fd8ac20a9c15581db8d82076a0c6c1692515003e45a82fd08ee1bbc0c6884d001d063617e86ef031a22d400b871f248a) (ReplayFast.packedGroup 6 0x4c8a7bdc267197d03862398bfd004e0dc46f191e7062e0384465c0ab197d0386527847314ca1a1c51c823f055a0384a6d88d881e729b407988cb08e603cc2888f711d3b4e9c5d749278d0e3552079ca6d01e6386453240f39ef6036c0798a7510323d3a079ca4f055e299c2a884f908e626e450585c10ba629ac0158a770f3a37cc74e899101e6249c22d9380924f00ac53b8c150e1607744938a710cfe451c0164e9d9d3a11ca7bdcf7b1cde29927bdc4730af23e6453a85c114d600ac53b879d0ba6293c06d89b914160abc74e8991133e03cc7c2938117d718645f54e9d949e35ac45d8ef9129b3a746404473929a29a400d8a6b204a11cc2e085b714ea23945364473a04a253400d8a6b14d229bc7ec8a651fce29b42b381291a4629dc7bd8941127e35ac5ea940b0c0e3ecc2394f7b929a006c5358fe714da3f64532812914d22e9e2b38ba69a47182c6918f7a9fcf40942bc889d204a15e498f8a7714de253400d8a6b14d2293c7f2d07f1672355a7ecd0251cde0b244a68a6914da159c00d8a6b14de534c53b8e131ad2355a7e4ca4f1a3b028475840f58ac616dc66d8941127e35ac5ea890701e930362db8d1c929b29bc4a68c0c9f6720345f6496f88a21134262824f881a354c1278c530d3e01749ab44a388a211342628d53049e128c629494d94de446ca5848c39b4e267c4a688c312dd3e967e5923921163e5e341806e9a5f181c69790e099e315346784f7b9c2e182c3cd861a9ee73dcc539880f0d8229bc76cced90c4a310c7e488089ee7203c7d88f4f94ce1ea436882cb1471036e6d080db1d433a8488a4da194ea0bf401589c281b7036c4d68a7681b73e6c38d87c51c2e177495a8a73001e036c6f18a4e81b729a453287bb056229d4004897b18561e0c535802b0bba478c7bf8da106e1003e3de87eb23c6385c84185050bc63d3c5368f9b001e1fa43f080db1efe103ca2f82850ca6413a06dc5e30a0a3f948e691590cbe036c2d64f4f9c2e420c2f185050fd6478c3d086351e9e3f9493b847101523d262f18f489e9f178c8f187a101521fa43f08827081e2ef27a4d1bb27d13ca60c48267055112fe25f820f10593c96024862c9e37096c14b40f5937213ec2db851d0f6a1f4407a851b0f9a124c505858f03da45a2239ca7509f629b42dd851b200610c43da826d1372282c3e887cd03da03d4249804d066e23bc1ca83f70006493457184729e0f03242c74eeb82e23422701ce0302da02ca76ec09b27a93b163ba86cd09cd3b0e004897b17aa174c4d484931a053ab639e836d0fe53a8601591e29d0f4f8c53949ad901e26b46398e558c4a2022398cedb20a91b9e37386eb0e661cc47a74e4d964a262c5ce8ca69c9702cc3c944f589ea1472718c4e51575125e3ce84969c571ec47184473803e11ca11bc2b9046d06d676e81b48a2f1f1428b486f813e21ba123c511048d389605582a8870702cc1c14d978a9e365a6ffc7eb243d036e2f180da92cb00ac4b24db980564f826cfc6c12755363e0598f2488af0ab422b43eb82360faa3c5c79f0f15355e3cd925a8cb31e6432c4d45802e45f2690c791209132061578c808e8319cc3a04ca78f3a40aa645c7b71a412b962828ca68ccb0364572425f84be19924fbc79d13ed2b862828c8a8f2f1d2c57045098f2e009a0e4c1c9222d099e8ad80aa8167141c13340ab84ca02ca037c0ab00dd034e069806e81b3036403740df81be01ba048c09100dd025e04b806e8127024c03742678a1201ba047c08f00dd02ce133806e802b005405940e3802a038a009c01301c534d652085c1147d33ce6198cd3063a29ac2e08a6899a734fc53e4c7fa13a4012637d1db1e61318e38d8447241d317603c80750c5a38aa57bc817144b31cc9d4444781521c6c38586810c1a01f431784470fae466c5128ac315622a9456894ad0c2a27dc4cf8399260a4c7454b4a259f7e4254869881f0a9a289454f9321153528968cd8d5b15ee170451287cd14c626446b587de95ef295c53e832d15f20abca6d8990944b170430a91fb21a2028478887f08faf1c2c38d80a90c1a01f4317844710264252223cb2d088e1f5c3c18a2515ee295c55886a915512bde61c87b514c22a1c4ef8f90944b2a943da8a9a8faf111c59687d7154a2a6c53d8a9d0f9a181c4ca8b471c82334a3ebcb2d0fae277c3e689911ad6356c720851d163a31c46c249df9562181c55d47d7888e2cb43eb87cd14c252ec55d47d7932235ac5968d5b1c82147458e86ab9c823232223c2d329a61eb42a68e1323363efc59687d70f9a262c5ce8447154e1aac54f47d7a336508459c8cf2888f384c8cd899116aa111a354ca2514f918be03e90d500fa18bc054871b0e16434c2a686a9203a3efc57b8e1323361f5c5dd85bb1b62262c4ca8b9d168e190c2728a910d562a623ebce1315522ad45478ead15791aa603e90d30a9a1f5c3408d610c5e1834054871b0e163adc3c9826700de101c34d815b13be296455d8a7f14da49fc15786a916e9277e5dd84ff0c0e277c6268a9714a629e453385bb055e3b224efc941127e0e645ea92730b76277a626c60709ca3f0c32585bb18b12eee55586c315191f5e03e86810a12141c7b9806e8a9315243eb4af795a22b0c5588a971433157c4a3462fa3b6363a03eca1900f9186e3f892cf241501f638d861b0c1a)) (q (ReplayFast.packedGroup 6 0x3e441628f0ea13b1cbc556509195061cb45404f339e662a7a3fcc7f90e5a4332844ca7d0b762a1a841d2a9158941c61bf8815100d169e561872d15910e7e131839f0b4d41aea568ac28b4f14146b08f592452037c08985b11e5e00c491185a6a0b7026c59f504f8d2e0d3c76d4b3f862e0222327c2cb167e1ea40c48825030e19fc327911e96a32d448f885ad0b6213340184b5181ba2d4272ac81720d63952826c55f209941267808c88a053181c307902892df10342bb896e90d321a409c502b84c60962044c25b01113ff635f82a90eaa35327f3cfe70a6f35f41ab85369fcf380c7f38bdd015a0d6429f86951e353f9e7fe8fe728de3e5e3428f969ffb380c29f8fe7881e4dea29bcd7d02ea14dc78d4f19880e1a7229bcd7d02ea17dc5ee85371ff91f6683a825d1fce35f42f187d902ea3c6414b8ffd8d3a49a47cb4fe784ba380c8788bdd0e4a02b491292f10f2502de30380b71ec93f662dd933680a3017439280509f670cb43e28b271f921b146e48fb3147d3f263628a469f672644360899312ae35ac4c5870d0ce61b1450089b1140629049fb8a4908ba117c7d98a4d102600a45214fb3973a1e6c75688b104aa2bd20d4c17103511fde92f87f69ee30c5c191830d01a93d3e403880507161892792d15727a650340184813a63e3d3c7928813071e0e443128c4300611ebe09287ae9ed7526c54f4f679b922a4a792cf251e9f204c2bc8ed89e4b204c7434ed9a12a44fa74dc0a115353a1e8858e549d0b1e740604e6d8fd62944a0380c09bab171c6ea4dcb8f3a372a2acc5591822320a6afc3870cc9343e7578cf1975a27da64bc267224911ce1918e6c86fb21fc705437b814213d20e7c0e901a907261bd837d006103d64c8898b183e2e745e987f5155e182c55c40f381aa3a1a070c32d2009035607a80f314d20354239867f039e325c4068819103629dc53686af14ca293c0708a6b09f63daa070c1cf192e2064239867f01ea03cc53480e1004e07240164c97839e03d45c98e4914ca009c64b8a6a839f03d40e78a7719e2204c7d84cf1839e29dc80e8a65005629ac6d08a7501e629a4536856719e222747e44cf188e6073c53b901d14ca00ac5358da114ea19fc0798a6901aa33c4578c785127d073e6d08a7508e619fc0798a6901aa282c3f581cf14da159c8da879d0f0a183c8688af0929b343c3d341cf9b4229d407a847301e629a406a857910f622745e882ab149e4a5c96c8a65014226447aa8d6b11761e244a6852081eb03d453b8a6701e629a406a84730f3a15440e78a6d0c1e336c4a0893d07322e747638ca9082629c46838d3d0e56320c53a41cf9e9e11cc40f867f00763dc41658189039e311207ac47301ea204c76c40f5805629ac53380f314d229b46af80f514e9357e079880d1d35325e0798a6901aa2fb47d88a4f192e29b2016c0a9005a01b434c46afa67a096c1628fcb12b6422c01c805b06b20f743574af1927e12f4607821b0c8e04a402140f58c0e03d248fc67f0f0903ce23980f3149e2bc453282af01aa247c5368575263e4cb453b8a751f724a5c4c888bb1abe10346488d8f8ec217ba6afcd5f1ee1247e6af8039147211cc079863503ba247a6afc4730cfe2bc488d818921460b2c01d81ce993f476c7a6402d8d0e00b2578caf110362e345ed8f7095e303542398a750e9229b457882d30f5a38ec609854d14ee299c272903b2146357c49e4af188e61d2407980391ee207762bb840d089a1144213824e81e711cc0ee8af10a5e03ca578c473058a304c01d825b052647b40ff8f7110be451462a828f04590776239889d03ba32e405980f30a7d077623982c51826299c2ba8a6d09ca153412d80d50a660a4c8f68317021e07fc8718d7d14d629d46d086070c8624fc5ea87d30e1a29c433f873081e7096c60587930d1201ba06ac0f314d203542ba889d01e629a406a857521a628e40ee80f314d24cb406a41dd81e629a406a874914ea4a5c2398575149e299406d89b91416065498f8a770f3a2bc475681dd14d63e247b841dd8cfe16d42e385c513ee1cac39d86b915e6063c58a81dd1b1d2bc60798a6901aa1d2453282af0b6a267c45d8c91123d0b8e21d93d481ab29b41718a7701aa03cc53485b508e6039c2e885bd14ea29ac28280270d0e2c0c572c7930dfe02aa171ca6d01e629a40158a6b0b7629d44068b8d1e9d03560798a6901aa29945728a7510362e341714ae594da03cc53485bb14d6141417180f314d216d436c42e385c63dc248fc6d114cd193e016864f08f202d479242e381aa29943f58a6d01e629a423982d317b6304c41a803b14ea061c2dd8a6b18ae06241d98249054219fc0558af1223d03560798a6901aa299c171911b14710b8e5368129072a1fac2bb84730f4e209460989b9032a08fc01c855b0c1e1e741628a4f1af60b8c26c8c9f0c96247c57289410e561cbc535839914e213fc3438e8485c715dc1714d7b847e04a44b38969168e211c3258987208227b619493d8923f1dd43858e2290f305240bb40d594da1394218839508e600ec06a81291af6183c325893d05962e740cc8ca91b5229c2079c5b50a2203cc31a85b7257a29ac0138d3d005629dc23980270f3a183c31a887917fa29947bd8a3913da445c65a891b08260d9c763891f208127b6343802d084a193c23c89ed1ece) (ReplayFast.packedGroup 6 0x8b403386b327ea384c7028825171a2fb492346b3845a144c39586b3071e0e448ba46b38a2608b439580390ece201c40589eb0f1e0aa473b86b30f4a2eda4f5c3950e56180c35b86b91eae021c212818f01562f7c8938793252e02cc66e92d71322265c45d88471c8a39aa3b3c22d0a26019c39589d513d641c43b38a8718b22cf4609911b058a44744b74b3d9576156c4ef8aa5165a13a47c88941129229846b588471956026c04483171c8a292c51ec3d5228927ae03389d5045a144c37a8ad11c26165c5ca8a8913d62a9c9198f9124c927ae0338513045a165c01c90cc93ab00ac0138ad0930f3b1c9218920923f35441ad8b048fa715dc8b7840d01660524602429f8aae3132116c22d0a261cac3b38513053e229c116802b0fa6216642c8a8e914f15ec86947d3965a180c3e988a715422ab456481c11f85229e59686d1147e290452592e521611f4e5498a8b151a2a5c8588995168e1cde3b48cca853f08b401587370a261cac301803b03f21d9c14f8a8f152629e44e08a13147a2a3454b87330ab604a411f82b90c0e13fc38685bb0c8e24fc4a48bd5120e211c3e9858d1c860cbc880429f8e6e1cac289803b03f20a7c42cc6d114850a7e39b872b0a2608b401d81f9053e1cdca0447679aa22c14406838f023a1ea4018829d09a21af214fc56f09ca1cac289803b03f200ac30181290da2291c52086070c9624fc5ea867f0056290435c818f01660a845258b05053e1e4a150c70d1b5d08b60338a990a421cdc289872b007607e64538c4503120b2c62a878f054207e411647378ece1cda3fcc67f17c91d9e28987638e56428a39bc2c90e6d1ce62688d508e6f019ca6985a7953214863688a4c8a27019c84185130e5a14842d3880d0f521b146da451380ce420c29085a7101a1ea41628067210614842d3880d28863384033908310261cac4f585210b4e20345ca90910f4e153458283671aa2181406a91bf0a26237454f8b470aee1fe2290c06721061cac2909071123d1486290872d00ce420c40989eb00562164395860321d61d8c3958067210643ac848802b0e5a204c4f588590ece24a45498b1f02521cac79985671a2e191a290c72d00ce420c015881310b21d9c4f58987212224a45498e0d155a14846708b1f174e3cca290c72d130e340406a8067210600ac40988590ece27ac848892915261ce439b8603210a1484523911b1e65261e03390830e5641c23b3c0672106204c01588590e5624fc5ea876721d60f6406a8d2719c11d9e0339083102627ac015872d127e2f544a4884710b2180c8488e0d0fda33844ea8767167a340490c8d75130e0aac7d28a46967b019c8418813005624fc5ea90910c061fb467b8ce093ab180c3e983171a0209747ad8fc8923f42440339083102627ac01588590c062afc555870d0252156c30384ff0c8e24fc5ea890719161fb43e9858f14de338418b80c50712300a42cc9eb15da16ec3968aaa8fdb318497e8aec8ec729745418c61055e26544cb8b47108e1cac196812922aa0ea41b3876b10161814324428f9d9602320e0c91f127d019e397925f051e2adc03381c10ec6291c5d78579274d1d8e397828f156e070444e8579215d070603392210e5e0a3c55b87eb214a2b2439d873d1e1e07042e08aad027203549d285211c323bda290c25301420abc7d58aeb1856235c5e541c180ce48843f58f0f01421cbc8528ac924be1cac30181c1032a0acc3b18ef726260cb44c88f551ad61e2433f86b90a42063c75247638e5e0a3c70c8ab68383019c910872f051e2adc8528ac9148e07043b18ef7103e1ea23b1c0a10c060cb41578c611eaa26443c490d31ad62cf20e0c72f1b69019e397828f156e15d43d68db50e761cf43978a27214a2b243f5925f051e2adc3a48ef70aea1eb415581c11e1e019c9898997108e216443f898b11c2180c11f8457136e390c93387ef019219fc13188690fda42720e0c72f051e2adc0b1c5751139019e397828f156e15d43d682c50b6a1cbc1478ab70aea1eb415587491dee1fac8528ac9144e275439d873d1e1e0cb43b18991132e22ec4238bcb17f642742e285c72622317c0338af31c1e22a41b58db5217e058c00181c103dd2feea4e93eb1d052f2e3b387170e32390c98847638e5e4294564876318290a3e3f5872f214a2b2439d873d0c060a3c7878bcb127e2f546eb8f850ec62fea5e5c72f214a2b2431a8bcb2442498c6bbc5670ec92f2e1478bcb00721cbc523863524be07748574bfb8f9a173c9884bcb8fd642f477b86350e5e4294564925f05a61eb4609854d007635dc81d85b50c9e2bb2147c72f217a3bdc92f8bfb00762f2c16790af051e291a5fdd0bd1dee0b3c3d6854d0c6a1cbc8528ac90c0615dc91092630f3a13e43b28941127e35ac5ea8bfb2592436433890ca8ecb183c81d86470eca2d544c890d8a17b18d485287eb072a209485e8bed1e1d42f639790bd148e1fac8528635072a20945648cbd24422e3485750bd8fd6429431a8395104a1cbca2a50a5a4be1cac85190a524be4cb401c90bd219b15dc44e81dca17b1cbc52390af8da2493a852c027213a488427d8b951dee1cbc3f58603214a206437a94670c1616dc2b38647192a24f47878b9d0a1e49ba852c027213a48845ca8ef70e5e1ea48528ab705960b143ce8f63257d429630a87eb0b6e)))) (q (q (q (ReplayFast.packedGroup 6 0xb72284c3dd05ba142409c88ffa61e03521eec50f07ba378c01343dd87ba1e3c33f8685293d0f7699e895b06b20f7434d840104b60a5c9b0934087bb4cf44ad805b007205b447f8bef07ba528247fd33d02da256c1ac85f9a68202222d3c6811efe1c6ca11869720a2102c200807905062fea16eca4d0bf22af42d380330d02312455388ff0d322cfc724881b13a6143c9b682dd01a9274e52685a700662cfc724881b0bf231244e94b3f8b4e00cc34088ff0d32056c34b8401081617e46248a4d15a20bfc59f8a6312fe0acc76480d502722fea59fc0330d0223fc34c825b02da2cfc5cbd1170f252cfe2fc85a7006631245538abd0ace1a0447f86970802102c34c817500be05b49a08ad103ba0bfc1f788490a3635ac4c88b3f0fa123fe2fc85a7006631245538abd0e1623fc38d80a915a20bfc4248fbf172e159c4c889951c2635ac5a38029233a298c1f78bed174e2092624c6811d121cda4fac3870061274e5448a63157a274c09c80d50632312446c8e449297156c4a089490732211c713894b1e290b7691982dc918304e405488c11d0107760ee89f49a034d0492e4ce1a00a416c8014c7f8136022262acd2714c5313638587d48a93298c2a487ac97732a9c09c80a10ad231fc55946bd9ac2098c4f980b303a62fec94786bc8f5f20643d745f98bf2169a45fc6871ac1225e59191428bf33ec444b85791032207c5688a8900661a0447f8c5300362a9c7df8ab30b822274531832d0bf2318244bc579112e1e9a434c26310d1225e2bc8897113a298a44bc81f151200cc34385791f322b4444b8e8118a61a641f78aa702b6320445f8bb91df1300e40f80e897f71c0c38384cf08f51af66fa84c68c670dac67d80c1134a3c2c51b44c7861a0e1c1c28030845b01e403a863283bb04e47df403383ba009c019851303bb01c4531822d132235ac568807303ba2a9c26386c3158a19fc35e89d515120cb415794da93ab207c5ed46bd8cfe10c45318f6d1da60fbc77c44c780e62a647378a9903ba01c45318ad1045a2644544832d18910776039807114c608b44c888bb0aea077454c90d315a215d45e88a89065a293436282ad081a32446c78ac483bb1af4039c07303b608b44c98bc515962b443868a990da2293455e86c3158a13943ba823500763322039c07114c62b2c301873705fe2b4438684c680e301c45268f6900e614442bb8c7503ba1cda039c22d132a2d1c4c88aa700e6006c44e854d0af22af401982ff1c263e02039caa700e208b44ca8b47132235ac4ea855517f601cc2648ad11bee2af4709919d07de2e9a5fdc89d17da15e4019882493ab0b1433f89d5004e01c411689911ad621ec3d4919d104a0fbc740937117971ca425289ea80e30b445e5807118264cbc30f4071975e2f2c013822d13222fec4ea8d6b00e246848bd919c97972ebc5fd803317952fee2ba8579274e46825e5cacb15a21c34559885f045a26545a3898b146627840ed8abd1bee209410880d527ea384c7e18c1b153219c430f403380660772492d03501a908b61168aa7124a4cb41168aa7124a2b2c5688bcb14c64bf43a48a88979708b45538163124b08b455381dd0e6e24942d3807185a21ea48d0882500e21fe2492c22d154e077439b8acb15a21c3430192170f9a16d46fb8505234219fca22938b0f26348429f4737971a304c41282cf05a61ace01c896e83bb0774562909b0b2e52620eecaa7172a07742cb85218076141e16583f583f23154112819883bb293401c83f50f1a141c0598cb9031e077460b43f58da22a642bb916e845b2b2c11686b30e6e00ce0198597149a144455e92331092384c5ca924705ba1482019c033158a2af44928a9880672b2c0ed860300662a6455e856309ca14449198849156628cc4f08e13172a3f0c5448941127e250c6b58907178a3334655858d0b1e0fbc1fa845d01d63a043858c5f0ee900ce2888abd246600cc5ca89d3957a48cc4248e13248d00ce2cb826d00e600ca39bcabd21622b42359c22d157a2b2c85889d48a43143c06a422d845a2b44289c8e51532206484a8520845b2b2c38687c50a22180c3e685c1156604e495c84c9242d076e0ed8e1903b6204c033822d1596144c39586b314c622742bc8a99007607e429046b390262a2497e832d13221acc3e98c488d7b15d486985208d67204c54c90a30a4108b603381db1026144c3958ad110324cb4472803b172a2fb40fc867f1a0e3db4769818f07b63f120edc22d0a261cac3b387c503b61acc951818904ce428435e842703911ace0ed822d0a261aae1ea82cb04ce36320edc767045a1cac35986ab03b61bd48388a7e8d57144c033872b0e1647e43868a831a0e3a0440a843d0f4d076e0338513045a1d9c359872b0c06076c56590711505076e3e2872b0fa636243558a8905fe471455389d3132a2dcc5a383ef0e6e04e44f581db113a10fc68349eb859227aa5d3c2c90c8613644f5d073208e10940e480ab05451cde395873713d51aae3e2802b20e242245cb90290d5629ea4f5cab314fa43ac40a83d901aa2e3452b8cdd25b62a6a359c767045a144c033872b0c061acc5238a4d14861c340158a410c0e16ec2ad81290c8e24fc5ea8b970fa71f4c8bc479580f201d4316933a8d670e543b387c5045a019c359802b104a2e345f681390f291ace3b383950f8a) (ReplayFast.packedGroup 6 0x5c4598924521c62b441be82b7159d0df6015869702720fbc4a6837d13212b2e0158681149b29340198ace949b00ac0a993c493c30b7452682b5159d054e155802b02a627840b982dd149a0afc56749e1a3022e0c14c4153855600ac4f08acf05ba1ea45d7865b0a6605ec33f8be502a600cc5e3882493c300ac4f0817314230afc52649e18556326c015804f0d3e129c15e90691511182601585dd0bc6182433f8ac502f6166a304cb310056178c55383ef0b6a419499e82dd149a298c56782b51351137e26f86090c8520de12d91b68ba30dd4946847126f1173e10c8acf10922b3c36086cf158a2934201c267229d0fee34b93710e510df66b5919c84332b3c55e8a8906fa495c54c8837232e0fec201840d154e0bfc10c89911ad6307c28d8ef10d8213dc5628ced255908665538ad11b624714559919f0d0202a410c440395a22b3c55e8acb12f62f545698db114ee2acc2018a63142216d417f8fe30a0a3e5c98444038562100a1fdd19715a22a245678abd07de2b2c4bd8bd515a636c453b8ab307f6298c9568403865a40dc57c84030b6a1e0c28284c087f72af45688acf07de2b2c4bd8bd51b622acc51989e1142216d417f85cb0ba2173c7f1934707f63e5c4778731057a01348d790d695972f4c36082b1057644b2508cdb10f9a2acc8cf868101521a5a41bd25706fa2b445678abd23f215c456886810e162a645678abd106e2a9c17f821995121b3c5268be514c64ab41968b571de21e0410c897b02b62ec469b869e906f1c2c62947e78d0202a434c437d959e0df442443cd815a2f721bec37d04da209c56783cd0fce20dc776938d0bf604343608ac50cfe2b2c5088be51cb12f2e3858e8095971b3c8964a118d2a10048c248af8136319241bc72508163a0444f47e79c06103429b853f1f2e02b45ee88af0fcd0f361e6837d957a0df45318acf14ee2a246ce897b185632140ad837d14c62b3c9e88837154e227c602840d10931b3454c483794ee2a2418c8fd1159d0df61be8acb104e39221becabd104e2f2c16b8a89159e1e6451989e10daa3fdc83a896b156650fc553884914c64ab42b28ef118ca25ec4bc80a31762241c28d8c5504e20ca450888b10cf62cfc41b848706f9315683a8aa7157a15947fb8849151225ac9568ef112f62ec428d83ef130a211c4a98c2b14c6319405186d5287e2acc8818a3313c21b043668ac5153219fc60287611d02256c0ad870b009e040c13b825118a92d763c7825116b9315636a830f23e20c4c1b381d703620e8409d8239047a44043734bcb8b6a440a5cbd3f10fc12cfe41d885710fe43244194b399f7e37dc3e88ad093db445c087810b217211e49ea49eba05a449c4d7494d98aa29da47fc0170d1e2fea44dc1ff0216017a319c5050d021a64036c06d0bf10fe6282802b0f26053404883f9104a1e9a2fcc0ab0f2516767df813905f905ae05e816b059e422ca48844b817a05ac1ee826104b60b3c8f4817508962f2c740443f954238d46e04261817a05ac34082cf211610fc03e86990d2e05d4205840104c241a4680805e887f096c16791e902ea13243d6844b1d0227ac21f8d530e9a341a225c2cf2116102c20090690bf2017a0b5c0bd05ba2e4c164881f188e23fa097c07d089502f64de8edf00720f7416e80bd0c0604b409c816b025e295452b8ea914ba0d76653817d91363a420b5cab1154a2b246538555133e35ac1cc94212512372c59683ef0826405a097c12f19a629f453d8a8320fe2ce4653412f865a3ecc0978aa115362a7c3868ca70cfe27b2097c32d025e26446b594db20fe19fc7d0412f865a4bf48028aac825b0b7403380d5025a39b4917879d0c6502f64de83dd0d0202f400d8139001a00b41ae86991d02417488b897f02d6508c2058cb50e06017c2d4859d087a1d3c088894d025e2cba05ec9bd07ba0b7405e80d5025a39b43ce92350182295c2e086151ab102f61ee8fbf0d0226f416e8d6104c634e42258ea30e16111c76d83ef0802034c0898b2f070e0c5418786f1062e041c683811f082618143ce8d5b1dbe02f40be8a6114ae15542e0898682fb356c0be40bd94f62a9451f823f0f9e26444cb8399108e152c05e83a882fb15540be8ef893db267c4ce8bd50f9e536c552444b8d021a642258696937b0f74284466f955a170455046418d0202a463b8b968c631a0414693411db61a622e6c4ef08161142284cbed252a2272225c97f081610045fd43dd85ba0f742848b3f1a42019c30188e5172a10c46ad8e130c62390476f844b0b9a287c4e68aa914862a7452c8b1d13ee16fc2e1879d133e35ac45d83990cde26f477c45cd9dbe356c4f685c90b9a16dc50d8a7d148227245568a571d3608fc6bd879d1952267c4ce89a51ad622ec1cc86c512a6211c131866f1df22aac320878707de3a041b38da293db3b7c53d8aa1138a28fc52a8a9b1c6a331c11f81290b7a268c4d28d7b168e211c3258e4513da1902690c6811efe1c6c4bf8d178d2e4b543834c359a1a153c1f7864329ae3b1a318c50911ca2e5459f83dd05ba3924881863100ce16d42254ba793462d1c4cf83991ad634342a78bf520c630d2225ce131ab600e42258aa9153a296494289f688971e743f88b391c821fc44cf89a307322d1c32386430a961364209844b07de146c6984b3f87ba035447289d3a61e)) (q (ReplayFast.packedGroup 6 0x6f43db8f85064637243e888c50f32087420a8aa707a603b606580ed24fa078409e8ee51149032e0108bd514121edc19187d1092a3e146e48473118a20ec42d887f1152032a20ac21d00422f543db83231b9211cc4628cb1064e307445080cb81960782179cbd50f6e32c4065421d864630ac85441eb86de0bcc76041bf97aa1edc1918073037a1f4450484951f0a11cc6158583200a171c8498aa7138a215c3cc83d321522f543db83230fa2171c504849508e623141298447082906f623988c518562f543db832304a628243e88495037a0adc10e8b7518d207ac41d885b10fe22a46e481e1037e032a0f0c7b70646094c178927d042607820dfc32318562f540de82b70f6e1f446348a09092a11cc129821d16ea07ac42d88a911221e6446284ff0ac23abc48489791106050405f81bf0b0e3c4c79641bd837a2f543e28073141209b416b91d30d021c2c30441bd80e606f41578a84882b105448441bd84a601cc351802b037a27542cd88171caa0e043aa947e93ab1a8c0de881700e6289456346a3837a205c9d48c2b0646094c3db8bd5037a1a8c15b827901362dd40ad821d0f3200ac23988c513aa2ab450487d11f0a1254634866f10ae12e42238a9312121b4c20a49d5837a205c9f746a386462f546e4459ba366166a327c9d915e9166e560859b155d0e064038805070218922cdc4ff200d06f6015807318562f543db83230f8a094c50487d10e1616d45968e110f3206f42cd82b716ea09e40ad89c71556401c04d84f718f213022cdcbd50f6e00ac0de8aa91bae01cc19187d11c221f145968aad056e1a044e48bd50f6e0c8c3e88a09092a1c2c23988c51856094c5ba8b5b03d6103c203885317f6307479a41bd805601cc5ea87b706461f4470882b706460b5c5ea81bd139a1edc3e885c70f32282424a870b08e62314615825316ea056c0f58857088e397448444478b1241dc09e927c882b07ac8a4888280e704b43e2841515da00ac2cd801b0aea01cc00d84471685166e576802b025a10542cd8c2b06461f1412986a30aea15dc01d802b05ba054c32746a385ba2a9c17f89d50d450d6e05a835a95db10540968bd506461f145768ab3167240142ba8aa695db10545ea87b706461f144098a090fa237243858b2d15da2d0e340869715cb101c29385f891971e7c5404415825a434c16e8813005630ac5ea87b706461eb41558a090fa22dd46e4870b02b63bfc576412d95ca232c3a48ae5119615d40968c2b17aa0c8c5048dc90e162a0c3408873082923c620d88c291972f543db83230f8a1fac3e885b5141212543858ae50a2211cc6158253119623c455a89cd0f361cdc6e48f85000a2a3c55b86810d32056c0b4827d0166026c07b853b126615344a348f191960c8c16b8bd5037a1edc3e885b514121c2c5728c2b1b922d0c55588f1157d2d0e3f587c50e6e0c8c12982d717761414565853f080e4f5c598c6810bf1232e57288cb0f8a1fac572873700762b941918c2b0cfe2f543e287eb14121c2c34c815b07560aac3d687370f6e1f4416b81bd0b6a37241598b3115da193c5234b319d02101c33f8c170a4e19fc0c4802d1481232e5ea8a090e1630ac191867f0d323a040ad840707560acc4658a4295cb30ac5ea832304a609b4572801b16622d0c800867f14121c2c34c815b163a09f25a1cb3115ca1fac54e8bd50f6e0c8c504870b003609b416b8e810cfe1a6490c8e35284648d47bd921096633864572812d0fd62f543e2826d05ae2e1c00d8c2b17aa0c8c16b867f141237243858a831d021a640ad942307564844155887a95cb04b45ea87c515ca334c6934ae597aa38643e28b2d1a4d289e5d8865b8b8241fa096cbd5182a3ee424a88c506d62e840768253168611cc1918c2b26b22cc400f885b11221c2c1ca87eb0f8a09b416b82af16ea056c09e8165032a3bfc096447397aa196c515847314663acc4098f1f143d11ce5138a0f08e6285c32d8a2b0106020461587b70646094c1b583a511aa2e74572809b16630abc13c4ae5981e278c50f8e831435289e32d8a2b08e6285c5ea87b706460b5c3a48a1f037a28243e88dc914361c2c2da8a2711e314143408ae48cb711cc50b806300c2010401e803f18562f543db832304a60b5c32d8a1b0a0a28243e8870b0b6a2b2c29f82b7081a2dd4509815b11e21a62565c09b04fa056c34c869f0d024ba2478c67f0d8e28b232dc4ff17aa28243cc87b704a62424338870b056e18266158415882a2dd22cdcbd51a4d11ce9f38c2b0b96287c2398a2b01420c8c12982790646094c1598fab1406275450744b9881a15cc29e85410f1a16d4626869c879f2074727437d879e16347638487097207fe1fb88f10841054e2da802b03fe2b440a982dd212a434c32d80330d0202a45f286970a620df20a9c02b0c12054c131859b158a278633f8c450a3345440c4930082a700ac56585d9154e18249228171032a07fc5678ad102a616d453b89a907de1a7c38589e11322166c60f912d17a614645754acb8056173a4a6c6811e3918260158e7e83ff182459892690bd21774015894d1596521c0ba817103e607fc3c78683004e2b3c8b680df06252b2e598860926e1278601589e0949b3eec01849e18e1602a48d787cc929b18245ee869e82a700ac0a980a91499054e015815314c627842da8acb0d32) (ReplayFast.packedGroup 6 0x20c042840d1c464dc438590a70d9e28ac0ed8b8d18261f4c2bb86d90556150428280b30eea0a3450d814b12c2257450388bb173a32444fb8a33101a1ffc7b88a2e84fb1cac68741d59ba20754517827d143e20647d88e6084fb07545178047004e286c01f80630082018401e931104c225744b38b9d168e329c3038a331ca615346a541e1901a05aa0eac1e1140e0a6450f80470c06075413e8a17180a10347304299808e075430181eb141e020c04281db0eea25846b58c050e920fbc77c8a1684fb153c2e58f75276107ae19682ad2026408a0f0c04703d628ac0f08295052e0aac1678317141e408c46d8bc504c107860f58a2b04fa15340f082cf0f590786023826112d2211c50782b903c2408a13ec1eb1456011c13e826183b6098213ec09b03d628ac03f808112c221c406182ab05720a445078ba5075e1ea2130c083010a07543ba41eb83d6026c2b0807f010247a41558aee83d707ac517829706ae0d643698a13043b19fc4ad41eb857e1584023803f00c60104030803d26221ecc14b83171bc2075638589c682f3153450f8a330c1e4a4a023c179008e1b3c51584c903a905e66e8817903ab07ac5178047143e1a1c3688a1304b6156c0cd8a170c82172c50d93b10f6a2bc20cdc7d30e9631220bcc047032a204c3688a13137a15e463a4047808e07ac5178a070d0e020c0408179062e1b3c515819b0d3207540fa870b01523b6c35c828714360cfc3da8a0f0f9e0ab4979417982f237440cdc04703d628bc5038687010602140cd86990e561d2c38580a914663efc50d877512be2f5457c8e911b62283c50b8749143d066e02386870d3202a467e870882f3011c50381eb145e1a1c0ca8083010247440ea86b902a205e4507832d055a0ea446b84730d9e1b445058a2b1426066c3e98b350179075602386871bd505e634391d1008e05440bc81cb18a2066c3a686f1176a1a7c06c80cf26dd066e34386b703363b6c06980cf085200c20cdc69f0e020f6c24d80df1e7105e60a8915d03a9011e0ca897f02b607ac5178a070d0e020c03f8081043a283c19682ad0d9e0ea451588d911ae011c45d8073033609dc505817904a21ae40bf86bb098e3604768421d940e06544bf821d03d628bc3438083010a1b3c5158ea31d023b4c0a6870b0d7205fc395874b0e9e00cc00c877512be2f540398dbf14160c5c8c5421d8d2a1b3c5158687032a08740158b0f0e0e2cc428282612421087634387030e0e1d3482841eb9c9207ac507881b1ba107ae343871b0d2e0fbc0ca839503d628ac15d821d048243c42da85371352285a120cf7f04824cf438d86972846169c24d92111afa4dea120c30926d908760ca81eb14561e6472486870e361a5c7bf8a071a4225fc2c1802b0e0e3acc24d83d3104e282c2ee8263244e46320f5ce490e363dfc34387af101a0874690897f03d62c3c1fc80bd1ef10876343871b0d2e3dfc2878de326c507ae38d8f7f1a4225fc58781eb0292445c59841eb8d0e1c6c34b86bb087a3db20f0c317193907763c983e50856132c4c48d328197083412040b98d02032c05c8a7714c600844bd8033159e05be15b8eae819707ac05481530dfe02e401980cb03ba05bca11847120d2017c9a0843b022204c42e741dd82a602a40659117201607ac16686ff0066173c0ee914d251a11c4834829925624d0402f40cb83d602a40a980b902ce096c01985cf0196078410e40cb82ce096c166862104fa032c1a68e8d16d509f60b390f6843b49ec700914c83d700cc73f41e184b611dc953861d0b5e1e34a4691c1284648120eed2830c4216b20dfd11705c506f6340841c833b096c84b40b9815202e4134868f270e25dc2e8837708ee453205cc0330b9e067488b80ed248a098c06f80b9270a2d420cec33d1b7103b634684790dfe4964922407180be17bc611403380660b7498e807080670b7407680330d0206745318be51d3a18320cec071037a207c544819d15a20cb413680ed23fa2a9c54c80a1055e2ee453b93d1119e2bac5d98ab30e160fbc740801a837b425416e419d8a2601c2076c2dd21aa01c205cc97712c901c616e90d305ba0b2c05c82dd006636a4038857701da04f601d819881db03b405c807100661a1c16e82d3106a15dc54c813d1d021a64203819d182d04f638580a925d503b605c807105ba0b4c2bb9302819714142d5825b08e2330205ccac500e215dca4c407185ba15ec2cb8ad10172298c03886810c3d02e62bd8abd0f8a15dc55381dd05fe362496d88930fbe29dc48a8d6b027223844c88ab31c26163c59c80c5062e3142010cc2b0646094c01080b90755008603981bd23c2032c4628bd5064601cc0de8dc90f6e3e143e88a09092a11cc2e3802110b622a40f085891122094c13682d71212220c0ca86cf240d032e065851117aa1edc1918073037a1f4450484951f0a11cc615826d23c204f410e802101da065415a80e918d218d449940ed827a08745ea87b706461f447c28dc9118a03b209ec2d704da1f145ea807314121c2c3db83230fa216d40658511092a3e142398c2b04a6276455791d30d02314c34c8acb02b63cf413e80f7126618d42c040cb80e606f48f08bd508e601cc09e89d9037a2a8c19388a1183a1edc6588acf037e0c8c3e88a09118a30ac12980cb04fa1454179890903d60bc209ec1bf17aa))) (q (q (ReplayFast.packedGroup 6 0x1a72449c2850d3922463408c5291071a3c383486d83b621b243bc72b2146497a439c17905f120f603c82c7039220f217cd1db05f1218e13188630061076615e8a80809321cc0ec85051bf211e4346804921c6072c92c82031f6d21ce0ec801701ba01d41318863870e082a23ec1cb262d0a2e06e80751d760c3c10589ed06c9076606e81d926a6098c1c38eba83b307641318505023a4ccc431804883b31414131807703b20474999804908fa016c06e83150cca05448c38ddf0a7e33ac14582a690db1cbc563486381ba0c3c75d847125f227b402f485b8a0a43cc8c34857a22e037c2d8485395724664303802b155d213e2ca859120ee16f42cb484d8e6a30f241dc73702d520d62fa8d7d177a1c9c3f1464f8b4e145201ec03d0c9d20b601e8b3e8fbf00f44a547b7807a2bd22ebc03d0bad1b9e01e86e68f6700f488044bf807a12fa021c03d00850c1e01e8306892f00f424b4237807a08da193c03d064d1ebe01e8b0a8e9f00f462f4397807a0e5a3a1c03d27051ce601e93808dff00f49bb46f1807a45da369c03d0e85185e01e8616866f00f419b46bb807a386a35cc03d18351a8e01e8b06836b00f40da4645807a3b9a30fc03d1e75183601e8e78828f00f40a34609807a2bca2e8c03d10c5169e01e882c85cb00f4172459b807a20ea026c03d0099165e01e88568a2f00f458a4515807a214a289c03d18b513268148a7e88e7106c2a88cd888df28dc51d807318cd10e628b87cc859b0b341fc4085810a368210fcbd71de107c610f81f08843270c3e843f591ee10821bdc00919590bc612d884c84c324fc321424d9646074ca15422593ca43020eac173000e1a7a0bccf4502e235f2067cf77153502164e187c31561020e1c6830d03960c3c067805f1b4a03643468b031682033c09940819b0a296203fc1d303960364067846f00bd018e03b84c680c31a1c3a58c44808f1adc39c891e80830174143403784c632fa00ec03d003a213c01b403f807a007458b403d85e228ac04180471436006c0bc803d1f12284a01ec04714360bc45158083003605e4a4e83ef1d06026c2ba8061007e018c01e8041145a01fc04080850836157c21c88fd10ee21cc06141798106011c0bc8a2f1d66018401f8063007a01045168a1f06f6156c949893d173a32ea023c179145e018401f8063007a01040418a2d05e228ac0238a03010202142c187b503aa287c1bd85bb0c92156c4a0893f1a5e35ac5ea8a132236285c3e8929f048e0c5c63f8a0683ab018401f8063007a01040418a2d05e228ac4098a3303aa15e450c8a1283ab0bc4515804721a6280a0bcc2f1145605e4030803f00c600f40208083145a011c501911b0d86284a0bcc2f1145605e4507881b008e4254501417985e228ac0238a0302f2287c40c909482f3285c2aa82f1145605e4503850f072a020c00d8a1b00c200fc031803d008228b40238a03010216dc6918d6d146505e650b80a105e228ac041801b1436285c030803f00c600f40208a2d00fe02042aa82af04c2030c50f886d10262e746ab8a328107020c0238a0305e228ac0ea8a2f0f6205e45038baf0a9a089450f83f506ce4512112c2f11456011c5018179140e2ebc2bc8575274d05e60238a0305e228ac16590d303121ea40bc881f0af200ec6648225049905e61788a2b008e280c869854d0106075451787b10fd6287c0bc83f5127e0d9c096921514150fd6040808506f637c460741d585e228ac0ea883507ea11cc50b43f5808e280c1788a2b182600ec1fa4225844a07e2239c04714060bc451581d50f5a15347d68a1f01060204042879d06f613e432589410732152c223c41315f507560238a0305e20b2c5154083808e280c1788a2b1466020c6b68a2e8107111c5078a3305e228ac4098a1f1d661ed42dd808305e228ac0238a0305560b445038ffb03a9020e75982f1145628cc4098a1f0b76020c02390a31405020e1788a2b1026287c041806300c2010401e8085007e1cac3a593110e1a1dd44b38b471dea4ec2223ca3305e228ac0238e3b140510a63c68930883b14dc29f840f1dda3c6a20ac80f11a23a021ffcf970a7d0fe60b98c9a86ef034c02f42f3901e2c02178c2f1010602041bb8a0705e6283c2b08bd3130a211c81183a706320d9c50582630552011c501806300c2010401e803f03121b04516437b8c0e183c759437786ee285c2b0804714060bc403f80812472026c0618c29130600221bbc04714060c261618fa485e30bcc17842ff82e60a62179c04714061b343608a130806288a178c2bd141d0b8e13190fe8533096c1a891b6851b096c594426180fe020450b84fb0b6e159c1bd41eb8c16396a023c061007e018c01e8041008e1b1451641d5865a408a023c0470d9e28ac17181d50f1e0654130814d1d4605dc34a805d00b207ac517802711a24fcc40c85fb080e02aa0f5c0470d9e28ac301828d141e0b8c503803f00c60104030803d26221c340f542618d9e28ac023828d141e0b8c503829903aa1e443c7826112d2211c81183191ac2282a146cdd1032a00e417180470da2284c737896f05190b8e12d81d485bb0ffc29c429983aa0acc12d8a0683ab3984023819503aa3744146ca1701060204042816b03b61fac4098eb3143e16dc303854f0c8a25044a18d6b178a33341f788951d0107560ea867f008e) (ReplayFast.packedGroup 6 0x2a4319481f8f0a207c09c87a70aee1ea41658858903f18144d78e1290371e1455b46298c0a1c2c3c2870d156e1a043d487a70d321a5c31487dd8d021f740158633284605ec90880bd087a2df23eec6051c262014a11875120a11e163078607006600ac0d546298eca384c4048805071a1d4431447658272141487943cf9c5a385c53b41f3a9020f3c74f86810e363dfc34b840f080e2ef47a48bfb06e207cc6be46a98f4226ea072c5f51afa178c88280e5117119763c6853a8baf0cbc8678de0860f00244bc897b17aa33d427c8553146a307c5ab8307182a0db42eb45239e9e3efa126c68f0499128e3ce803286b71cec3044211806e03520e0ccf701a906ae1ad81ab14fa205440d881f00663efc5588aa903c62a6c59684a30a463d04108854d14ae07042188e1320fe1e745d387f1176224fc3b2452386b606ac53e81e3102a1972251c4a306b606ac53e881b103e078c5968ab1102a00cc709879d038205ac1668173062e41a41808dfb03b507061ad81ab14fa205440f8e131036078c5968a9b15522ac47df8a8d1776070466d44a381aa0d6c0d58a7d1036207c0f18b2d15362ac496d8a5683c70d6c0d58a7d1036205440f8737151a078c48f86a883c70d6c0d58a7d103e206c40a87371776384c52b81e3124a0d6c0d58a7d102a00cc3ce881b15623efc039899d0ec61fc20f1c35b035629f440d881f102a1cdc29141ab8f42078c01988130fba2a340d580390f0a246420684a28f0b143452b82c50f0921169b8869708a221146258728908b1a5c228844d0e3a21523c2c1e30066204c554850d14ae2a6c2b3835b101a2cb4558884510a223f45d88785048e3434042809b07de097434b8293068a3b6a47ec1e30066204c554850d14ae06ac52088d717464102428c84503c600cc4098aa90a1a295c54d856706b6203459681ab14822ac43018aad0f0a2c9446b89911c8a35ac18b825b128a091a422c1ab148219fc42241ab8a1a295c3ee8a8d03c600cc4098aa906b620345588395175e0b440b993bf07f22a6c0d58317088a1a6c34f868123021c2c301809b12e51f7647e850d14ae10c401d83951f6a1aa63688a408a1b0d6c0f1803310262aa44068ab1072a1f743c1850d0d522a6a286c35b03c600cc40687dd010a180c286884b8d020184317869902d2098c725450d84da078c0198813148200e44b7850c8fbb214454d87dd081a101c50b867f141d1f761ad81e30066204c554880d1562285c7408c050e16056c57c82af025226444cb88bb108e2dd4425915501aa1f745204a1790a22a6c3d08aab0d862a3448c84c5898a304a428c35b03c600cc4068ab110262cdc55441e390a229040f18844942b02f4509c57707cd078e3f581e310a21976520816b0a19078e42881e31c46148a0f1c70b142615d43d6885114820d6c15c803903c62ac41628a57065a30544c889971176211c4db80d5205610a42068c910cba1142509c1e30fd60e54412835a941f10a42fc4a0b92fe3572478c68100fa1af2428c39510a223c452b8221807606ae0b982d1035606bc110904b193923c64788a9b10a22a340f18ab1072a272401d82cb0f3a0e5c06a807b033223f63618aaa91e3214454681e315621fac7df83950596434c184857514ae2aa4709832d1cc60d9c9ed90ed04c602cc5958aad1bfa23c4555485190a2295c0f18ab10596446c43d8a9b197a2aa2428c1e315621fac7df82d1175e4efc43d83f90a9a2aa45968e13062e090e0948d1283c70d6c0f1824305a205cc4288de507f121465d78a8d0d862aac47e93a684870d6c1ca81e30a1e4f6c40c8aa91c2e303c4d28847208229020f1c1e31556214433f8395197e31148a882cb0312099c269803b048521463f5835b10320e5452086d11415078e52b885103c5282e54686b3017921463d087350f3a1fac1ad88191c262aa40ca82cb21a621444cf8cc521d20d9c5f04851855e04a42a68d6b10e20e64361891915363a6c7c88ef9018617241e4885086b742541ad8a0b0a450d6e507835b13d7202462188da86b7283c3d482ab0cfe0d6c3d38813172629f484a8bed14ae201c991891b13d63a8c06a83ef15ca094c18c8bb31535283e555909503c5282e5c6816a941301e403a862c8f671ccc3d943c190221f943f1837f10220ef45ee872702120f041638fd286b304341ac8292940f241c4904a03942a2b8c61749ed977a4eba0dbc1b9036e1eca4f2c3af0545275630285af1c25270e02688ee937b2dec7e1439387261d4446d498984ca0a924b4c2c52165131688e83e7881a113422884c507ce3c8c7a6496789921fc21c9d287072525965468607151d1b6620686d91e46476c01c4963a12a29120bcc5f717ba05e24b0c05d1ccd1cc6340873092bb1a1c3a68708929710a48b9494384c62f7439387db0e46034c7f946298c5a18a401845319afa14c4855493392c6192a353c6a7147524c62a0853d1afa49a405944b18312305a214c0b3031e10a2242cc25090a12c4327491f85a6304c01d930717b51f4e51b86d114a506a60fe81a88a93060c97a40ffa2de141455887d30e561e4433f8c5314c23b6c3a585490336042c07f89f70e920c4c4d28a8724d64b8453a48fd82e62ebc1688d3b0a6a47b247bcca12371236e1c78d4c919f031c3d948a58f1a28a405948a182e63d1244ac6812846)) (q (ReplayFast.packedGroup 6 0x2a5c0308ad12356112c1478505053e2b0c9a8844904c62cac56488c305960c2a224c29f089601840d991ab150e2b443ce80d524d623ec4d2884724c20c24224429f851e06cc62c806101fe2a5c55d855723562a1c568879d0cfe21a406a88fb13462d1c718864a851f01840d994d900c206ac0d980ff152e2aec2ab8ad1051e12c414f428f80c206ac568879d03662a1c55d8a61051e29d427f844b01fe2a5c2ab91ab158649cc1cc899f00ae2b243408c630d79112e03081b323562aec54380ff154a15ec44e8a611f22112c59644e9973a27da0d9c0ff0366468a258c941127a0e645ce8dcb26d627da0d9c2c9036603fc167444b950e018456884e9154903fe258867f00c214cc165911d058a292c2258577081a1cdc3b08c050b9a17bc4bf83fb01fe1502225c5330596018422584b08a67018425884c5254113a609c94a901a913161648403182605aa258c06115a21e7426282c91cde12c4609906b157646ac2a6801b154a16743f88247133e268c5aa8b4709d1131603084c510f60b2c297d11d142913165438061157646ac262857700362a946ad8247192a142453044c580c246ac55d8a870f5a227488e8a6107ce006c55282471f2112c67378f411075091e2da8b2d02f715dc36c406180c205ec12384578aee1312123c8131576156c0bd802b035613fc4ef901d18b22a1c5968aa509d232544a08a611ad60b1412d8247282e026c717417b80c2115c58f881300c205ec40a8c59150e00ac59e4457902600ac0bd881518b22a1c03086ab0d662cf20bdc06110262aec0158b8d165a2a944ef8bed14c23e440bd43938292064a1a6c3891afd018603082cf939e292a0bdd01d150d018601581ab00c22a9427d8a9710262aec2b18b2d13be05ec74b927282f7204c01589df0356018455284fb15762cb471d8a8710aa325453040619c76204c1a682cf0cfe01845d4876702f50b3e01581ab09fe204c4ef8abb152e15bc71d82ce869b00ac0d584ff1026277c55d8a970ade38ec20382e3059f49cc1cc8941059d0b8e33f84b0859f204c55d802b053e06aa0bdc81315762a5c272802b007631642b789df126608d466440a7959a2b1c56086730e5a20fa04ec075071a082a03ec6831861003603e809d001a384c0538081059e1eb40bd82d382d615ea14ac2cf296d05ee0bd867f283d029e04e800d1c2605ec03e82c9014e06ce0c4813794620a9a053c00d0066027470981391d0a0352006c09d001a206c03e8605005620549a68e3b19ba388406a8393164a264445d81371b06020204ec0a700fa18140d98e131ea6096c17182d3059e1eb44959055052a14cc29a89390b5e02748e04295859e497414a804f0d2a3f8a171c2cf0f1e3e5c92e9181069a1a4c9a542d384ba0cec9848f9724b906ce053813787b201f2053c07d0c0a029ca4b8e12814f01f409b82d3182600ec6f685050c0a4d7c9a98407081e029c02f41378056274c09b80d483371e3c3a941378a0a01f430282c906e6358413182e302aa19fc0c98227062a0c3406f833d21c64d12006c07d0c0a04dc709800d00db141405487e70d021d94036400d8c0a01f409b8e13027205ec343819b001a1a6434b94232422100c0b5419b8c0a01f409b8e1304b6190204ec07726e501f60d9809d0356066c2dd89cd0f8a184c66e85c70b8a01f44c888d9099216141c9823f0f6a020419682ad0fda3e1457c83a10d02145438585a706d21af406a41b3813a06ac03e89910992384c3da81b303821f3a0d9c585072613240cd82b900fa236411f87cb17460e820cdc09d03561ed4709807d13221324630808103821f4203ec09d0b0a06cc0d5860700fa33741c986c510b2066c314407d899216141c982b908ae02740d581b31c2613242c28393047e1ed403e81c124960e8203ec6811c2618141b38dad00fa355458c94a102924d844b4852f20f5115e04e81ab036613242c283931c261ed4302808108ae0d9c6d687dc836702740d581b319ba16ec3e28585072600e436288590c5210342bb867f108906ce40d870d099216141c9823f03b62c944c98bc50eea1e142c283930da235ac42c809d0b0a0e4c264870d164a264c5e286c50c5219fc11f8937132e211c3e280390572390c0d9840d0aee21120d9c9cd1c423904666848d07de139c34d890f1222056c2d38517065e06cc42e4585813a06ac3da8e1310a218a430384ff0f3e161c04082d102e62ebc45c854d103619cc2c28d6b11c61b0c1288965052a304c04d8cdd1001161638687b512aa264450085850f99161e04e8e130356181c4e686130f6a132447e88c713221fb40708f8518c238842c385c50b8e212c28a80d50b4e0da45d048fd9ad61324136809d1c2606ac30388510c521e7c27f87b50596434c47e881b0fda19cc4c588b104a240849d948fd8a9a1a043eb869707de2b9466e8ccd1c4122e634087d70d31070618e81c090ab05cc5d78fb5180a111411048518c0a0274709881f8596443c355813c900b1e74002409d805602743e288248ea71a0c06f9388813b027484a8392813b02743a987dd8d8a18a63c28ab487271e14521409d87261b540ed84c9103e0354314809d00651d4e30289ea8727206c3c2881f0c0a1f740198809100a35943a983928fbb207c06a862909921fac3ce8e131ade3ae40548e81138e1e9c3ee87a88c67) (q (ReplayFast.packedGroup 6 0xcc3ce8145058a1eb42a6825b0f8a144404488130b3a00cc2e0861521a2330a11bc14517622f54670421189d2262a0a2c0891c3205140d585a5102600cc11b821107b237a453c8a19150108462e080890b4a204c0198a5314a228643ce861514b635641084237828a06ac2e084fb0b4a1f142888089102616740198edf046e294c51b8a510ad200d43ce861510de356420c89151316269c68183ef0e163a043658a5a883318543ce8b9d11c228d4147858f05a7065c06442378112204c019879d0356170427d87c50a220224409859d006608dc1ec861520fe0b4c48a43d98b82161a11bc5a50112204c01985110f8a0b5c917856f286d05162d285110112204c019801b02720f6433f80d5028a128c70c92971eda063c7698fc507de0f6c683872b08de08dc1298ce8846f26d45298a5d14a20dac67d92dd1ade13e42af899f134a174c38a8399108e106411b44a38112204c25141458a22006c2d283d901121f146e69445028916962888089102615e4869816a8b0f5214070456f84a60e5c1578023176514362888e410c8613646578ec68897238416c423b824e1d3a044c44b011200ac0d587b50476172c80e850d200a1f3418b870b0ade169464e8cf7050630cc3a58ef28adf08ec2e5808908964074286802b03561ed43e6870b200a0c5c2e694330596136c4bf89c68a1b08ec2e58995168e1444720800d2996191a225c56f0b8a1e94044802b03561444225825b282e143480283171eb60152286c56f0a9a003411d85cb1919112e2b785c50f4a0224288857b203a10c4225854d001a00ac0d584fb0476172c2e689910b0e35ac28645cd80564f7ca1945c5811214442b7857b203a10c4225854d001a00ac0d587b50476172c3e287a905560b14165812f0b0e48f463089e707124caa2c3c7b509f6172c2888991131635ac47086a50a3a146c67394190b1a163c24383cb07ee19cc0758e2911d2238c60e8257019116162e58d1119b5112e22580890ade1534006802b03561ed411d85cb203a090c465444b811216149fe832d0896232a2c2c1c1189e232a2b7c00d011200ac0d5823b0b962dbc2c290050ade26545a38cf91195161618b808916de003401581ab0f6a13ec11d85cb0b8a24fc2c2891511c2161a2e2c317005606ac3da89070b0f163c0628b35113a4a5a2c2c317001a022401581ab09f608ec2e5929f0ace33e428e8c7f14a115be044800d005606ac11d85cb200a26444ca8d6b07322d1c66d8585113a15ba2c2c089005606ac94f823a8867153c7638bf50866332a2b7cc3514a5143628d87d7129912ee2e5824285a72e7447087f50fe2086c2c684bb0085022611d87c50a2216742e5800d05a6006c0d58d5b0ade02244ce850d17aa241c13187d10b1e0c5c7ef40898476003404482d30a22006c6ad80331b161f142ce85cb0fe23c442c28511003626446b5873522c516168008c6101aa3d8477e456f8476172c01987c50a221674006808905a6362c1b391cb0ac614340b583732159158e4d18b4719b62e9c529450d933a2f5428882d30036356c0198d8b011208ec3e2859d0b960354a19923701d23d04340854d21a10b4e288850d0f8a158c41282d30f4d158e288850d02d61444299c2c9296d14363e282cb03121ea409b882481131434620823b0f8a14442ce85cb02d63a54299899f133a35ac5ea87d1062e4eec04445338a221f1411d80330b3a3ad2286c00d0476172c2a78d690f8a1444019859d1061142666d89411ad6458c3cd8ad6829f0fbc0a743d9803619fc46042e981d60322166c1970c110a565ce88e11fc108ee14a8511047605ac3e29095059a2092097c02b025d08ee01581ab047629645c08511203a2c7453f8e411d6108ee14a85110f8a08ec0b58509059b100c166423b8a220a541628dc7001a22742a684311702273401583d90356337453f81c1200a26444c9898b132e35ac4708847199a20042c6858f0796121c04d80eb07ee47b491c88e911de056c5218c1d009a08fc15c87190476217417480c888970c8c7b080d4861723ec53f42958a221434185829514b10c2e136844b0a2200cc18581ab027203544538e848a1b143428894d48a1b296453f85110f8a14cc286802b027200cc41280d50f52008446b89b70596290a299c30b0a662af2185c583170214441858a7f0ac6296474a8d1c8ac71f143f594d90617144414a85c109f614441858e95163a14748fd8d6b0e161c3433f89911d022adc34c939f242225dc92c803702ed155e98a8a8e859b0b3480e8abc859b2ad4288801b035617043f58eb90f360c2c0b5800d1fca0c0452c831705990c2e547851100360c2c0d545338a225354225c02b1552144474a8b8114b234742bd8b6f14fd0c2e50c8ab4853f00b414f830b1032112c5f68a5289631d3c1d0444b97de206484a86d1146d0c2e185802d102600cc06a88190f3a42540604449973a278a185d43b00590a7e472802c81b30364187428f843618220d9c477006103fe369851480c3139c0268912805b03fc54b830b051e435414f867f051e03fc54b8061027237cc01694450da2292c0a2c2cb21a6425468a944a80c303fc54b8aa50aa20184568879d028a06cc87c899f07323b1c209829f22a20c2a0d9c1b301fe2a5c14f806115a20d9c935921506171b44525429f958603fc672428f81fe) (ReplayFast.packedGroup 6 0x4d0c558426f83562abc3b38a7d04de0c5c1968a570d9e4944520426f8f8a1d840d58aaf001225ec5ea805304de10843e889af1f7d09be3b08dc9155a1f143b38a7d0a2209bc3e791b11f7e09e429147618ec215be2b78a8c8f9319fc2148d608ec318fc204c6a515550b7605982dd08111af603782d4879f1b2c0d58aaf139213e42a98cf50bdd08b60e88681199d05964918a6a80a706ac55780530d9e1b043b08a4080a713543e481ab155e014c55986250eae3f32092ca570c8229aa029c05302ca2902029c76714fa06ac557872b0c0a1e640298a6b21d24f6c4d28847024a2ac4365831d17ce35ba092c76714fa014c535864114ae1fac1e781250fad014e0d58aaf0e5618143cc80531e7e1fc44cf8c1f0d79014e1e780530fd608b498647d7a28a17f21e7c7fd0fae3efc5598cd5079e06ac55786cf0d9a29042378a8d0e361a046ca47d78ffa2acc395860503562abc3cc87f1133e307c3658eae8d7b1d9c35e8a7c8f9308c408e80308f8f4cfc5fd476783562abc36786cd0d822904546840315551d961188377823a1354018407f83a2072c03f803108d63c5c1bb44a58d4a2aac366824f15191266252849886eb0dd48984761a1462aaa3a9c6cf14811c160588c508703205c1c09079275a1d5401843279d9a169c19346cb83562abc36582bf14811b2e36581ab155e1b6412d81ab155e453c7e646d9857a29f2365c1ab155e0adc52b46bd83562abc75781ab057a2aba359c62510511a960d586c1155d1a4e3408c9e8c9f203c4d68f4f288620243ab86248c83094c18c863a8c7f093c54d463b83562abc36086cd15562a341278fd11535124e2a985d3056226a45e98493201a25ea314cac500562aaa2f7cbd312f21ec451a8ec30c9d171613493c88a832a945518b5714f5093e33f8529049e099c3c9452d8c0a4d7c70945298cfe1034294825b04ca3a8a294c67f049e1e4a228d1d103ad093e3c8863b049e476c2068761180a18a443c8c21007211442bb863e88a310343b0867f126215042f78844849f1e4433f8c5323b610343b08c050c5221e48bc85290c7614b404d8c2112fe1414059803919d63c04228810b0626136412785c5265a3f0416a45c585561cac38588f50e9618fc5e88033005a06ac06a8aeb0b8a29444fb823f10ca268231fc2d503920aa231dc2a5081a1d846028189031e21e431bc0b319d918a620680b302da30122ffc7070e064a1c2678bb48ba31a148ec45cda64a029a2e2ce85146d102605985390a761024916805e8b4b260c5a384bd00851676701841d0a6a3e5c34e4587896e1ccc304451f8f6225044c8899f01e2190c3e687d11c56123c19b43f1a7962f621b1c2ab1f960c1e15e8cb284df06ac55787c504de2a6c386866f0f8e06ac55786cf148225d438587f914ae1a040d58aaf139231143a58307156509e60d58aaf0e9609be3608362827f06ac5578a9b0ad602845d8851f056e30ac28e85870baa174c0148bd513923e1463d851713062214614813f190216941f88165003a3f1a0b2c1ab117904fe0d58aaf153615ac0508bb10a3a17544e485d317aa0adc61585871f0a165c447813f00061b3c0b2413f814215ac5d8851d0baa174c5ea82b71856161c7c2859711da223c28b88850a2a09bc13c813f162109be2b58c7b130630a405082b718562ec428e85870baa174c014851f0f320cb4137890902820fdc2ce81648b4b0adc0508ce304fe095458883330a2916760958bf28b0f1e0c3e482788adf06ac3668aae8ad318ec31b8ff08acf267c4d28c1f108e2f4c31f83a28aab019c14f452f950200ac2978a9f27f2204c55a8567025200ac0448ac3101a3a6455585b70c524cac3238c9506ce252452d884710be4104522452f950214bc4068b8d15221b444b1452f90262ad40158aab158616ec4098ab51586156c4098ab5025214bc29ec00d0c8d14be0158aab0f6a022454f893f17aa318452d94350d021f5c6298be5227513a63688a448947181c7b244858a7e026c5e440d195862ad40688db088df44141b88eeb1efd065e22c85bf0b1905863d8828f032e3ee44ca8b47131623844c888bb04360cb42378255019209dc2c88161090911be7dc898b11c21ec410d828f0ba2065c83b8f06882f412429d84170a7910660b88f44882f129c2ff810316a506ce0d98704873f08dc54087c5073e2a2401581ab14fe422420c808914f609b486986b3046e2a043e2839f151200ac0d58a7f211229e420b8a7e8833022453d8a7f0aee29e420bc00d1ff10e7e3e2808914f62a0411b87eb0e6e523a11bc23700ce47dc156c57521a6204c2978c128423074c6d28df511fd078e5c48dca80cf08dc2ba90d3046e204c019826d0f8a0ab43cd80c101aa0c140f188f100ce3f2410892fc855b08dc40980330aea09b43e28a45047e105c06a82ad060a16d44788fb900ce2afc4c9870d178a1dd489f87ad09b21034a0042ad902600cc11b8a45082e035413687c5055a0e7c478441780e63c32156ca45055a0cb455f92fd132244fc45d8c90860b15d42ec949d0a0a216c84f830501bd08de044801b153e08dc0448a9b0112204c019816b14322a2a11bc0891536425499090d2828b130c5ac40898a22051433f801b0356022440980330d02019c4fb8555046e26720bec17d13c505160a28511082e06ac6ad80891026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c00681391ab6022454e8aa100a61ed4150898b11c21b142c78a9f018a1e541cd820a87bb00dc033802d011228fc107c16b08a90586162820e80cf00dc09c80530f8a0a7c0b08067153a1294a238ab5006605ac2ab406782c21f1414f813904c6019c99c84bf027200dc20e83dd1ed5019e0b086031ec2143c01b813900a61294a238033081216dc019816b00cd12960b087c5053e04e4131839b094a12fe4068389100e110404e9322888320344d7439b8272469a121cd391eb1011e343874b008d078e0f189e282c3143c01b81391a41019e27d879b0c162b5c91f403780ce1f1414f8745006e04f409c84410596098c15187c518c61a049138696827b20345cb9446824f1e6c3da832d18c20c04689898b0e8e049c5ce816107361fd2033c2cb04c61e84033902101f1019e03d802d011236640338139237a04f2033d0d3005a022453d857900ce088452a413da1a61534131802d0112366453d84bf0272014c3da8b2d04862a72033d0d3059615e409e8066897f022418b832d1eb62952220c05300661eec3e2850f1ec20a7c2fe90d30a9a4ce4709862b2336356c94d89a3134a2d1c42384bf088229ec52a89c51e5511064d18b47133a241c4cf83991ad6153403d80530f7616dc2c7858d0a36190c2b180c508a60fbc26c88630a1a110426b44bf8f764a6c4ce8907133e0e646b587c5053e296455a8ab7153a27342ab8875032e10c476382551f0643f2252c089005a144420ec2630a1e19fc3c98cbf07ba4ce41c1440981120a7c27d8ab515023e1c52d43a7a1ba14fa13bc0d514e509be5288fe714f506ae7cb816481f300cc56740ef88be11643d740cf8d522f4a029c1ab155e014c5548571019e0a34a1f876714fa06ac55780ef14ae03e4558826f12f630ac1588783074e0c5c6b88276874f033c146943f0ece29f40778a570c8229ac1d381cb01f22ac438d868104de25ec5d8878106e216d46be8f0915350e9e07c8ab1019e0a34a1f871b0d02345a19cd0510d2d0cbe3838703099e131a132c3471dda1c84750420f84b60a94872805483cf0af463241658a7e1074207869526f503e620480cf0f8a05947df40f58d1e43ba067c40901ea295c1378979017e2e742918a6b094a1fac0d58aaf00a62aa43cc8e130fe21cac33f8d6109ee09946d980ce81eb06ac557805315521d9c53e8571057a30243b38a7d00a62aa409481ab155e0af42b884a513922e7407a836d01f22ac45e9897b1306261460f8bd5168e211c61685d70b4e079c0788f4b0a2903e62918a6b0ece12943f580530356209c4b540f583562abc3cc84a50a461fd45af80f501f22ac207ac76714fa014c554812903562abc15e8571094a1e644e48bd30c7a03d44c18985065e2d1c42383a7041e079e37f9053278d03e63b38a7d00a62aa409481ab155e0af42b8826d0f8a2f4c4c18985168e211c1d383a3097e079c466833901f21dac326452383562abc3b38a7d057a1d9c53e81ab155e014c55484a506d61e6429187f51fba267a291c0531c2912c61b587990ace15a447d43ff8f1a14dc20783fe894b0a3455944758d063c62137c1ab155e014c554876704dd11461bc8dac8843062481743bb83120d9c81741f183e20eea1e7c81120da310c9e74357868220441bc934d100e2ccc991427590221c6c13a8bbd16ce102c44a42eb902220d413c412598ba0492146c1ab155e05947e6427990220baa072c5f701c909be6ce8a7c84cb06ac2528aae843b040400941f784ca382204ec11b013905960d58aaf02ca29f40fb81ab155e40c43a9416584de08740b2821d04de1904a448a5684df09e4137836710060f3c4c2884706ad09e60d58aaf055609e4520818920de1b6213cc1ab057e2aba137c21d04f229ac1378a7d1a320a345588a570646094c31d426f83562abc15e826f079f014c55481ab155e15bc778863e84df09e45358985108e09bc405836706af014c554904121462902137c1ab155e190452b875511b609ba13cc26307120aa410ec1ab155e07de0c48752827f072c684405380a6295c077c1ab155e1b0455586cf18822902029c13f1562014c0d58aaf0ec2154c3b38a7d13920ac4320800914d625ec4bc898517622e7442380ef043a07dc7b185f10e4a203c3f48ab3062e2884258421d890607de0d58aaf0ece29f43208a6b027e2ac488282630ec20ac40048979173a014c3cc9343101e2acc7f78aad06e21c6c34085f31a121f1c0e58d6308ea131a09fc1f70ec206ac55785530d962f4c4bd84f90a221b3c36086cd14822aac5468a3d027d07de02986cb0ece29f40d58aaf0ec2154c5e98985108e383c4bc8b9d12f62f543e2879915663efc75683ce827f04fc52b41258326321a029c12503561d9c0fb882315621d845578a7d0d9600244bd8bd506ce144402986cf0d8229045558dad155a4bf46e48a57062e33cc12e87f926c20c3480f8dd883ef1d840d58aaf0d9600244bd8bb10a2209e452b81f70b6a3a6c4fe41f78ece04944078ab327b607dc1a4834b03562abc36086cd1556087454641f78ece04944078ab327b6098c3b083670a220c343f481f70d4a2aac1b8867f2672114213cc1ab155e0d9c3528aab04df45143a941258d961d9c53e826f156209e42108d0906920d5c092442186ce014c2108809156510861378ab10ece440c9ed427984de) (ReplayFast.packedGroup 6 0x25400c80d500560a34406802d001a16ec010809c841f01ec1088027041e296a108d11b0a41083e03d911b0f4200ec283820f0a5e03e2107c01901aa1ef40228a81257639920fcc6f102c501ee01c807b142644fa03dc07b039f006406a8033012a009c987407b8a5201140e7880d0ab601ea0e7c02708521e9c605867f15ca3a8a03dc02b051a009c0228095003203540169297001a16ec353807b127e252401088471c8a28da0cdc019039d009e013819b0441078627f88e312aa05520dbc02b0519009e013913f0337009c0cd82c517da304c00d81e10331066e01382d1277e217c1fc8173003637940ccc095005a2cb40bdc0950112006406a8a7b172226545a380450252390429e4163909e16e42c841558dca06dc3714027812a006406a814b004e05ec0168b2d011229ec18e8b91132e211c0aa8163266105ee0a580950cfe2274357857a804f00ac162815515c2009a0aac14b058a025472b816b104a1eaa013c927004d052e65c8636825f101c602404582960b1404a8045003203544e9801901aa025453f8a590632052c0228a43057200e4097867f02aa25bc0bd842905361e4a0aac02b00324ecc54e931b07de0552097c095008a006406a802b051a13fc52c8039156a44fc3cf896f025e39ac55b9441116d055633f8ea31a72302a0a5c7ad02aa02540228a43029613720aac155012a01144df417b8cfe2de47b64155812a2a740448198808b02540aa8ab505960114015828d09fe05ec0cccca3005905ee165801901aa02240068a9d22362a3c2af8c6b124200847d28a58808b0b2c04a893502aa006404a87a102f6014c0228633004d05ee0aa801901aa00cc3de809514fe0dac8e5899f11760b2c55a8a19151e446c84a8e6b07f205cc6f2415582aa058e16586ab0f5200ec40f87fd03f1055604a801901aa00cc3ce8155005a0034185899d0042395c52c4155812a00cc00c80d514fe0dac0aa802700a60b2c869854d088e078a0aacf7b1b5200ec1658198825b025400c8e8a812b0a7c04488130066006406a815514f60dac0b1809514aa215414f8089102600cc00d8a9f00a62ebc2a685791516106c0f1409582c60a7c044815514f6155414f801901aa204c019812d11ae0c741b582af074208d486980951991058e14f808902aa28fc409820e82ab43544098033003203540aa879d0182058c3e94155849e0ab20a5c57702d504f60a58f92824b182c09c8e8e813b24fc03dc6430c8e13949ba406794f616dc53f40498956342a01bc50506ea3e2c23b85e121c616cc88481cb0eca0c4c3c794308033098c01b80190a0a2cac03d806705920b1400c8027005a180c13180370a0a1e4c015803300920c14342867f0d06037c04e8367070a406c0188cef13163cbc813839e813b1a0c34280df041628240cd407b80ce447400c8263006e14143c985770cfe0f9a033c0370032098c282879300ce19fc33440678032009c015803705962fc41b987ad0f5215d4412401984c6019c1c48c7d00ce0e2401b826300f6049409e880d160a11046be83c509aa02741a48245003104f601b8125016601ec03383891ec2204c4b0813d17be05ea09ec38904c6136c154822703262d140eb412580f6019c1c48f61102600dc13180e512c2049409e815502f62cd41f58103002505ee087836482ab33dc03341259b4a1a3c0e98b7080f7019c1c48f6100f605540928da525f204045ef90190421049601b806704c6055440980b3168a04920aac15500ce00dc1318e4b016601ec1c48f6110262f7c1519049082e14fc3d283e1135e201c332932282ab019c1c48263027a0aa40e28db7186e04041f58012827b4e54033407b8712204c01b880d160a110409e83c52646246c8934067806e098c0aa8e4b0cfe115c033802d04c600dc0aa80b31656392c341867f20ea3d84287829f00a600cc3dd8e1319de05ec94d82cb00f61eb44cf89430a6222ec3f491f7220a103c157848482f700dc13181551c9619fc89f415580ce00b401b8263002e03940aa8685048605ec11b913e8487093c4a54237859626220e0c68f0b8905865f18e5a82ab019c14f803704c600b40aa87930c5605440a4818f01ca005c881816102f614ac2fe842d0fb61c9426384f108fe135a033cf6100cd058601b82630c5e1a0472581d30bfd04e65ea8db0817b42342a340678f8a019c05e80370e6e209476c40bd80ce00dc131824f085232fc595803300a602f42dd885880cf014c03380370e921f142ba90d30066093c33f87ad113a10a47818f6d0322063c14e8ed3080e04e429d85b5017b02f43688e4d152504e67808161245a04e434c41619bb2494c188413992fe4ca418841278c2a1e7418040bd9c9a291a033c0370e9215d486982ad227d00de09c82d700ce00b404481c100660e6c05e8037024e295201bc0bd006e0582093c02d01122a7c1ca8dd3138a014c11b8b2d153a390409340bd8382019c1cd81390542090c01b8263168a1a1c1ca83dd058a02f41c143dd805a02241ca8a3f0f5a1ea4412857908a90e6e033802d011224ea0e0c13900ce00b44098b2d01123d8453d839b0112014c3da8c610fa2070452a439b80ce00b4409800d011204e46ad8f61165a014c3da80371316265c47088470b1e031459a831726610a8601b8067005a022451f813904c60f744098389165a)) (q (ReplayFast.packedGroup 6 0x1b40228343211a0d14238824d10ae49142e7404580560bf4019804500560bf401387b100da098c03d92291f16044c018811d051501ee01380738f62054a036c02b0171009e0068acd004e2a1c15e800d0056009c566803305fa098c3c08073068642341a284711fda093442b8aa5222e16d40368edd18c9009e019802b05fa0cf4884847116c2215c036802680e700cc01582fd04c6044c022911727aa042c644901905f60e1c0d9404596c2353c97c403380560bf4131803308ee1be437e86ef062a47244fa403380560bf401985b30b5e445c0e98883009e450a019c00d00560bf413180330e561e043bb86051ace445c42b85b5248a438c3b2830f062e0f0c35493d5013601143d880b9154e079c544403383963aec189823104061c1c3c683770b65004601582fd08f2142c5c285b1006601b4008939c80db0034566924521c62aec2b28aa48023135434681cb24b2080c1888fb704620042033c02b05fa019c01680de80cf168401582fd03a602a44414037806600ac17e803701be16845b0403780560bf40198263006e043c0869143037d00de01582fd006e074c3478896806f00342da8acd222e009c543806708ee16cc302861d006d019e015824b05f900ce01582fd005a003400b85b5159a009c5c28a870c0a00cc31080379a4a2aea019cb8500560bf4019939d248a01b43164033a646491498580ed0396080c1188310805b037406b850b08f21a3404c8d63251a017c2338030804f00ac17e802d006e00cc0134037a1c600dc2f0847c806716d4033402780560bf4131800d005a445c552802b05fa1e04566879927aa1a3423c8b850c0a01b41ba830f15fe3c1401383ed11ce104c4c180330cb101b65c2868d0152301a033c02b008b00345528acd013627f45d8897b28260bf43c08c6500660af4543837315fd00ce00682fd159a298415886e1150e4f0c81a8f42805b003488b802b05fa1e0c56685b108e211e413193d516a2026c18b9109211a2a1c53082b1086e2f4a013d1170c0a152c209898f04c64f5200ccbd318f6391a006c00d0032052c0968027001a0064033891f09d1006e1a885370fc9006600c8067086214cc01340199c32009a006c02700362054019800d00ce10c400c80d5012a1e74601401b9726009a006c07b001a01b400d400d80f60034044801a801b01ec015919b008a009c5fe802d0066006406a8a59001a01cc4ce8dfe808b009c03d8bfd005a00ac01980670862011400c80d502be4a6c67780731339057e03d802717fa00b431a800c81171e6c426407b8f4201ec04580f880f7009c0af92ef1b1601ec3f586350335057e01680670d86014c03d85bb00ce006406a8a5b013b008449f8fc280f701ec013815f013a1d2452a415f956a04b63618066813b01ec013809d0e922a7a04ec053102600cc00c80d5053e0084490904d00cd02263a4802680f7019c044829f00f61b0c55a407b8116014c2db8089053e13ec03380450066182c2844067804e019c03d8a8b011200b4915829f0af501ee0458067004e39bc019801901aa0b242628b950036091c0b5802d00a6384c0448a9f087e355c340899d1f96008452a4067804e019c03d8749151d019e033807b804e0b246094067804e2e54033808b006602543ce807a812b009c16487a9031200ec62b83b3054d022e80e802680f7019c00c80d50182052c5294067a27e2a4401680270592006406a8e3b1f4a00cc5298735008f00844ce8c82808b006406a87a10f861ef4029802b01f1009e03d809500320354023801b00a61f0c0968253008a009c019919b1c26019c96785b7000230fa013c07b008e006c0968027212a20340cc4027941a0224016880d0032035400d8d5b012a009c02980450b6e1f0c129852f1d321e7c99a83670116219c541408b84a639ec135887511ad011e096807b008a025400c80d50f42011c045857b00ce03e404e87a68117011c03d80950af6434c04a857b011200b46a581ce808f011c029802b1ef6073a033ca7b06320882023c58300320354096825300f6011404a87a11c82022c2da85b7165a019c2de89c51c420c64094822101f2203435580470fc228fc94e81db15421c2c11f88d912661f0445d8a1c811701ec04a8e410b0604b4022801901aa1e840458a7b1c420c6409482210c8e03e44a486ab258d022e03d817b005a02542c18d5b025a0114045880d1c263254019801901aa009c7bd8e6c811701ec09690950032035412980951c821e840138edf000201140bd802d0b06356c3e18785041e28eca168e6d14063fa4045891501f20c7c0af88e1008e16340778a82841f01143c28c94825b01ec0138045012a006406a8a51136a295404080890a9e13e4016820f00560a3440685b7025a1c2c84a8a37047e0844a0181db14ba1b4467c8129128224f44998d6b0d72138c28d86791c7d0846013807b14aa0224016820f101a0114015828d0b6e425451b801901aa1f0c27c8095010226d45288a5b27fa33e44a087df04ae1d7a107c095004e020403d8a5514a2011400c80d500661ef43ce836b11f603a46cb89a308262d1c4ee801b00a616dc67c407b804e01ec88d820f0422416211ac41b09fe245a110c7bd06d6398a108c07b22360b2c108809d0f510846107807b223600cc361801901aa1ef40228a792596399204ec0450ab6) (ReplayFast.packedGroup 6 0x295427d80e30aca09e42da897b1762146c4bc80bf120e1e64458887514b60f3c30286cd06f914365e980e28a17094ca70441d8c0e1072204c78908111426307863881eb3a84937406781ea019a0b2ce0302c9065e3df81968a0f0e24327438390220e0a282c0591ac513f62c185fa8027160c00944f18b0634e223dc58308f512062c1848080a716c402944e98b56014a26ec5ad00a5037e06f8052887710ec02944cf8bc2014a263c5e500a513162f48052897f168402940d781ae014a06ec0dd00a512ae2d18052894b167c02944978bc6014a236c46d00a511fe2f3805288fb188402944798c3a014a23bc5df00a511ce2ee805288e3176c02944698bb2014a233c47700a5115e234805288ab11e4029444788e2014a220d11700a510fe2828052886f1f140088dd6876b1f1400887d082a3311c62883b506f2366413182a9062a05441138193121640b4019442d8f76125a20ec5b70865007e00f882c82ab1efc0aa44178d820512204c7831c150a3e3dd828e87f31a2c83343f18f6a3e521f6cea1258504963da8124853f004414f43eb86fe0fc21f3c79f08e50f8e3da8fd887c3390495240718ae601c20b2c53702c9065e27d819687bb1e745f543c3849e0f9a1dec0010f6d0ece1a387d881fb03f406c43ad8d0e2cba1cfc68b25a50e6e7a882768047008c71442418d0209021c2c263098d0e0e1a8894e86ef013c1de436585863f2a1a2c7bf0e810d0e2b989ee84d31a147d4407f83a601fa072c26901c90ce62b080d8837b1c7c0de4311901e3c9212fc68504bd0c2e4fc819a860b2d340cd406580ca05ea181c4fd03350c0656d80ec85fb2b74071426584ca004217dc3db2079045608a83ac85ab4f0c0cf42d197560662165c5af00a50b2615b8e46858b16cc02942bd81b20ab6362819e854f3d0c0a2400d801a3d1a150c00d0d790a7e00685408537003442940a7801a029a10cc00d04310a3600685ce807b003401e428b801a367a135c00d078509360069138849700345f44247801a1ab2122c00d26f9090e006947c846f00349924231801a464a117c00d23c108a60069202844300348e9421d801a4a62108c00d2491083e006920683cf00348d941db801a4652035c00d00d5073e00689f0837f003416a41b3801a208a0cfc00d1491066e0068ab8833300344ec417b801a2a120b5c00d104d057e006857c82a70034563414b801a20820a2c00d159904b60068828823b003454a410f801a1602076c00d1545038e0068a5e81b3003456040d594c216ec52c40b98c0e349204ccab5158616ec9cd4095828a1ada015c00d00562b345398e1100ee3e7c5c8408f983e021615e8fda80f700344dd406980561a1c6b2811d0c4a01a411487a30cae0f8c93a4077801a00ac14684ff10a600445668e110b190116312944e80670e2413182a900ee36dc26d8b35044e376409e8033032619fc3c9869d07be025a019c00d04c60e2415480771b6e136c1138dd9027a06c415182ab006600440c482c31b321a7c01685cd0e5601142069139017247dc1968cee808b003494c804480ef098c1c482a900ee05441138303041501de131838905460aa404c82030e5212a403b891b031202546024077801a00ac1318389062a0fac03d810101c6023c04b809904061ca425492f7062e0a8c15580330f2614fc03b90190586021203bc26307120a8c15490b7076a01dca074099801a098c1c4831502020c5c15182ab055200cc008809903120b0c6cc819f06ca1a7c1f780a9083244e405cc00d0efe2f4c4bd8bd50d9a3d9a054c00d00561fac6c4929901522f4c4bd8bd50fa2372433740a9801a2b1c8498b7315450266006826307120c54080831705460aac1548033005601dc04c83eb00f6038c5da90bb012a023c5a7862d0ca2194c34c865d010b021473a8a488133098c1c482a3123619fc04a869880ef0e24131802b00ee01e403d81930eaa19fc05a8b4e812b0a245054089845e28245a7408580220dec4bd8bd50fa21b3c69a40738d060f7c34e404580562f4c4bd80450cde2a0c5ab8a5c808b254c5ea802b051a2c942e0870d282900ce1c48263005600cc042838904c60aa4022820b044e0c52022c00d04c60e241548acd008a45840c88072808b098c1c482a30112347c022830d076a00b2022c089169e189401982630712347c01581d700b20114071809704b10226019800d159a0e2413182a9176a1d547a140859a8201ee186821d062900ce1c48263055200cc5a79127023625f2039cf6f149500ce13183890552514435a915114960034420401180222c9c01591ae8023003400880531f7e1ed456680330e963d0a036c26301b1019e381807f0e01011600682a9032636644144033802202147df8b4f002200cc3408701099a0ce201bcb9f1a3d00ce006801100a61ed45668b6918c500b600688070d66202a013c00d205a1acc6d6401180560bf4008802704c6037c0e9868f005a1c246a78cce805b004401582fd004e037c13180dd01ae019c04c89770b521a3c9cc900b00be00c47ff8e00804f00ac17e802d0023009c00887b10a1611e40a985b0804f003401582fd04c600cc013830f0626450c0e5911716a24914871806d15aa011401b406da22e04742d9939727a9011601582fd04c6009c8a1911700e62d42013c00d006600ac17e80270f62))) (q (q (ReplayFast.packedGroup 6 0x66c0a9807b072209dc1b5904111aa02945ce8035140a047407bc24f01b1029609488d911aa21c45ce80c3050203dc43580a4872309bc01f83b305990df618b832d0fd20512137c153019a022401f877d001a03a413b870d032205120f4c70b0906123c24a84890e26051488287e9092e182c3248ae30b1900fe066800d01121df40a980ed1c8207a407180e901f2066c0bd8cbd028a09dc3c4870b03b61c4438785b5007e0df20f4c0ed011203e4066878702a61c2c06a816b028a1c44387839083271104676412d825a146a006c0d5011203343858145001a064413b825301c605cc70185372556167489b8eec832305ac83a400d828a022407c80cd02f6066c3c4870b01da0034071825304ee06440b881db0b6a32543058075898a01d20c8c0e301da05ec0cd8191220a1fa42da81928323066c0c88193853632520c8c5b50b6e1a7c34c840509361e3434280df00a500360768145011203e4066817b033604a43be878702a61c2c3fc8173001a064c13b836b19f64aac4d283171dda211c1d2848303d205ac0c84193868e4aaa044c1b7019a05ec3be878903361c2c14d807b011203b40af826f0b6e33e404d80a11282038c6b583992472001c686854b007203641f784130836113408e408983361e0c0bd829b00f60f5412883d707660e241ef825916760364361811d1dc20fa4044819287d321cc0c28f0104150f7e059852b029305240b481bf05490f5e13b82531fce038a1eac1b7025205142dd8d13063a0e3a1c8c96b032209da1bec1450efa1e243c1870b04a6095413b80f9033605ac0ed8fef0fc6267c4ce91051ad6241c1be847e871f00cc13b437da8d6147400f851a86af102c74042f58e221c3c28a42e384da0a6c0cd80f903b6331c2da856308622e9a167c60b0a3d033606682cd81aa051214ec29b1b4d0a4e629810e83e310fc780853f0a7606b6206810e819b1c2c066827704a6038c5bb80f905820d443be82510f06066c3f4886d0b6a14dc1ac80ed1c8223dca5f847f122a182c6f740cd84a2066c1a0837312161fa43f1830d018a040c58685b5102203e44368291019a11fc0d681f0819b0d043f1881101f21fa44858103018a09441b9830d05820b1c071897f019a071c06f86830d310a463be87890f06182c83e87f081f7037c25286830f2503362da87890f0635f402f80ed08fe31c4305844b122901d623f805e80c701d409e8062807f0db464a803f0c16184416680cc807f0284157812906da325463884f50c22247401f832b01f503fe07f87f085031ee436987f284df13ec2db8ad919f106ee3f187e108fe2ef20c8c17b04a6038c3be8789033606643f18eed0fc216d423f860b011a02a44ce4135855604d20b1c90712a6058c2c585890321058e48388c505ea1b7c0dd816284af13a4936805283f33afc44592e709b90646376858d0376140c0fc40a98f7e241c054845f0b1902a6483890905b2095c3784007804a310401280070152236c3aa838f07221bca054c8db0eaa0e441c7870b0ff245d4049c19f01031b4408e4041901e3a1a003c041004a1c2c003881104b64d3c6768e031c8206dc27884f701023a0420583ef07be4dec77680930b6a0a4c15580a902f603b414d819b199a04b65cc8cf8815339045e9897b1762146c13780b91539020602080250e1633b433f8e0304b61a5c1ef84f30fd20a0415140078cfe001c34b40418082009412d8011006602040968e87100e45143aa8ced0cfe49c4627891b054601ec01c86b501660aac5d4815f07de46b411882cf17a60a44054412d91b61d5462184d11a0d0206020802501021ffc33f8391071e0dfc0198ced22ea1adc1f28c1707ca096c14e818f0166024c5d4841123aa0a4a040c67f004a0104a448191025a1894040412da912063c67680b3228a00cc008825b10161d5435a8bb517520fbc1ef8039012e313c151811f025a0aac3308663089e0b3c06a80a906f60a463e583d681ab1c340a94041804a096c82b804080d3051432c8aa480831c2c3a5868700d2010468f838900ce2fdc04040418d0e1d2c381879704b606dca0180810f260fa406a88db08f6010493840d58d0e1d2c381879704b6133489e846b1cbe3ef49bd865500b24d22040cc4f025901a638586870e961c0c3cb825b070201a48b88625004e00c45a784cb1cbe3ef414186bf03ea0a74148402586ae038c01282fd010210948c8408185fa00943448ae8804b038c1ab80812322298417e80f101c606dc12783d501aa2954171837d004a48f21becda9004d0b8e1558c9681030d5c0408a5905fa203c17183d51d0d0b8e17e82e306ad0d7e33f841486af2f0c07140698e96203c8ab8069205902060788a5106ae18d407180811a490d5e17e80e3036e16dc19bca55049e464206aca610b6a170406a8c6f14a909d62e084fb17aa241c4f440f181e20e0417e40f181c629641ca89b5036e1aa404084ff06ae25ec4bc8983183e09d45ea8907017e2d1c0088a6101aa16348c180f11b6236f43e884df07a2122419b846306be1a8a1abc35714a6038c28686cf05fa0aac64b8a3686af1b34071427593062d1c4bd89071762038c0db897104f20bac52c85b514aa346427d85650c0a146c24586cd14a609d452e87bf06fa16342c7845f018a008c4858257149d09d64b8835704e90df60db87bf05d6) (ReplayFast.packedGroup 6 0x13fc501867303c101e612986c104ed004e0198a74801b1c2c00680d5028a004c076807900fa03640549043025102a68ed812880fb1c2c00980ed057a01e6127867f0d42018c0cf806b02fe06b2031c24f010100fe33f917319da3adc75e847480271c2c00680d5028a054c38884f9007e004c0f3806301f203643968673033225c40bd8079048a09dc03e85b508e61854054407d92e205ec03e87e880f31c2c00680d5028a054c38884f9007e004c0f3806312e205ec07c85fd01b21cb4339807908e61fa403e8277220a0d2406381298d860472063c7b9081613bc256845308da024c0d886970dda1e3434289570526268457e409384c60c5406e80df006209a40c58209046501f606c872d0ce6079c27c8cfb133a38f436180e30126047203cc70b001a03540a281530e2213e401f801303ce018c4b8817b01f2036439686730c2a27dc3ad899f133a09441cc8907260a047403c87e900fa09dc71e80e3012704a4776407da20a102c27784ad00fa120203cc7b9033216d42f880a905b209dc0629105061d018e0a980d90ce606640db82f320720c447b9934f101e236c3df85b50eba038c404820704a61814471892d05b2233c2c64013801a03540a2870b007e004c0d68092802719fc1af8e81045e4a4434c83ef0816100420980ab0026018c03c84410f2501e61af822f01f2144430a807913da16d410e898680f309dc07c817b06d608740f14063811205b410740138156358412291050fd20c3c03184730be6004c04b403f81aa0514006870b00f20bc401f80c70cfe308474082e3031e1a642058401027a02ac0dc82771ac2441404b8312837308bc16b870b041e4cf47768d090fd1031e01f80f910da054c17880d5028a00342fe80c70f7213b427c85110e1609dc58081b90b6a11cc328861513ee267c4ce8399120e163422984d7082608746e541b984ee1ee427c81990e161fa4882840b218e114c22b861513ee2674483858d0b2a170c8b382f4818f054c06c8673007e03e4436822f001a0bc427c80d5028a1c2c063897102f633ec4ce8e3d01c64dec094c40b0515031e0a980d90ce600fc07c886d045e1c4406a8145001a06642da84730c2a02a44b8817a807f12bc0a9870f0e2203540a2800d03321c2c0db897105e640e43118f73269e203c404835f0f7e05ec2da80e306ce079c1298319007e231c8fa82ef018e06e409442f18e16047403c82cd05c60292137c47304dd0b8e33f8281042d0b3608e82a18d86036214ec5b51f9e11ca0b1c16313ad049e2e081268527037c26e40a989f61ee41b587fb133a241c0cb80a8850b0e4c34e423588e211dc02f41bf81ba11f40a6c30f0f221372066c60509b900fe27d8ee911c619ec36e86db0de20bda006c70b007e03e406680d5028a0534006811d02ef103417582bd114205e44398c530d3e1fa4780878f050a45841c4813d0629015605582a100a9003601f80f9019a00340a980d90ce606dc3df81e7086205da0a6c153019a036438787110ce600fc07c81b70f7e00340a640eb89f61efc2c682d908be03aa0a6c19b01da16dc27d80d903320a6c12181e71c8205343c5892d116205dc16c891508621474075c3f701d6270a0bbc29b023a073c11a414d83ce39047d340cd819a00fc07c870b01aa05145e582810cfe06dc34c88d1037e02ac0a68407080a0a4c0bb41bf902219fc0db8793053a06fc704429d82ee02cc02e829380b213f49f942818cfe428c0c491510d2e1d541ed88db1c4907a6059902a819b00fc07c826d000d00fe0068153007e03b406681e901c60a4c3858e410cfe1a5c1f7829b0fd608bc27c8ccd05022452149c19b0e1616dc4e3816d032507a601f80ed02a61ee43f5870b03d209dc06a8145045e0b8a140c7b9173a22c436b87f083d32014066867f0fd61c2c06a81450d2e07a40b588d083d31c2c0f480cc84df110427442178312447a0f4c67f080606b40c4817e835b19fc34b91eb22a103ee34c878f01f60c3a0b1c3170632494407140ffa2061f8c23f910481cb1a0c6f340cd82a6003401f80ed01b219cc3dc8243133e0a72045c40b080241a417888f6807f00fc16640898d0a334201fc03f02a600340cd870b01120d043f4849701ca182c059902b019a0362044c03f0e16022404580ff01b104a62d382f481ff19fc3f4867d1779022e0448277007e1fac385879b011610fc0dd87e906a22ef41d780e9081e14e485b8292819b13fc3ad408b8336182c0a9873f0ce61e6c350808904ee1ee400681990e161fa472d83170e221c3c3ad81631339022613b81530fd61c2c04480d92336066c24b860b0a6e16d43dc87eb01d205e4045811c811335f4127808901250296368819e811319fc819403f81aa05143f5870b007e038c0b59110807f00fc06a814502a605ec157819b02521fac0b5907504ee39f41b5831911ba237c5a380d91252093c08e403f81aa05143f5870b0b6a05ac3f04035835a14fa006c153019a022407c800d033e00fc137803500f605ec0cd81290efa1e243c18199014a0dac1b68277076607a40a2871505020e4449f8bd5042e1bfc19880fe872304a43078646850326744d18bd5168e1bfc32340a582f6029413b83b30e1a0512052c2b90336337c0a28e03234a281467680d8806b09bc136803f0a2203340bd800d033e0ae404480f90efa)) (q (ReplayFast.packedGroup 6 0x44c60c83a508aa45ca13fc24d02260594152921d04fe267c60f91f7177e33ba13fcea1045e09fc6c842a58bda059433f9173080e51b429f83151e020d6c3f24113a05617b40b281a904f61c6c1b88349220a0d2c20790c1022614fa13dc24d04f6267c60f8c7b19dd09ee15291a0835341d42f6827b06e21fa40d4835a875f185430d43a584ae13a4329853a82270f142f686610cbe194c3f491051e0214d408990c708d600c41c3811e8727298c6538a5c87231f0c06d4119887e04621afd28108f50c5621f810b02020c5429f435b887e137418a915884f710fc2f6910504f62d9c77d88f300a509fe8fb91a106d640920fcc43f03f214ea0b2c1651dda17d413f435588f61c2219ece5f12b90cc660889f6862b014c75f84dc85ef012410c41f9887e095c0fc853885e71e0c3c4859282cb14dc0b242f194da1bd467d42ef91f63bdc3f842e792f22e741f642e38612266a15ac9e3194e499a152d25f13ed05963f483cd02c90a2e50c842901b109fe77683471c061c9420783ff112614fa113cee109b60e246db82271bb102563cb874b0129048e24181230e9d09ee21f827b1e02014c26e849b22b109ee21f853b0a7e194c24d84e884cb03b427d87bf0daa00340cc88ad11c6255c49686e502aa170c28942038336506c07c41838fd61e640749453026728c421040499782060c0248341001e303a024cbc103061e6430787f50406003c0248133049e1fda099c4970fd210fc099872101ae03cc266845506ea3262024c7990c1e1fd400782031782125c3f4843f00920994099872101ae03cc22a8c9884cb1fdc1318d61061a28243458dd884072f0424b843f0fd213743cc87f5001e06a606b8bdc80930d9c5e080490307125c21f87eb0f3205ac3f287e1062e046430287f50f06099400782c91d562e5c2608b4a82331f843f2820309d213745b3945a8093125c21f83670fd61e64024800f0fea181426e8119238202f6087853a8093125c21f81db06ea26ac1d8810f0a76012405e8f0109ba133402940ad88ce13a2037c0ad0ff234ec207840700be01bc0c181a884c3111c383424988aa1a3438042458d2600ba119c1cb24b20dd425f931684431284208416982d2060c0e0420584920cf40e5820484134a344bb8031088211f4274418b88ce14144bb818a840f1cf41ad41ab8d0e1d340d541fd828a04740cd829b039e13942dd813904c107866a28440837318542e08dc08357119c38041a18e2e145a0c5c235088205fe233847909d105de22384e881fb0d544ad40f381ae014a068c6c50d82067a063c6c1235102a6234843f1e6101f601780570072093c03e8573078501f6a34807b00f22f4c4bc8b9d23361b0456291a90f72396a03cc26d056a0b5202bc24f057a00be127840d23b617440f3802f208605e403d82f9013601e46298adf0d361c2c5ee87251e02056c44d80e7245a015c03e815301b2038c14d86730e5a02a413c80f90f724a6c4cf899d11760e644a986e308a60b9c13d84130f12152a054c19902f602a40db80c7166a09da063c31904fe05544a888b6815305ac3f2407d80ae00bc0bc82f900f2103434d815b15be026c12791db20860bf403d8bd312f630ac66b827a80af093c206807915be22d4127802f02f20be4206807915be3c04629870b23b614e4821815301b2038c0cd86730e5a0abc0bd8279121603e475080f300ae267c4ce8c1f12a61b8c229807d00a501e6017817905f2476c2e8878f0d0606ac9168bdd0fc21fa403c80a901c60abc0bd83af216d02a615589e5059101e601781790ba20be4341922d17ba1fa418b840d0d3e056c8ed81ab0136093c821807b00f2300417e4079805e05e42e882f90d0648b45ee91db0356093c82181e7081a054c071829b090a22dc5ce8cc702ee03e2017c24f03ce476c008802f00f202a479882f900f60a34780925f01a219c43c780fd02fe054c00680d9028a066c06385bb00ae4d54029417f851a497c00881e717a625e45ce8e5b0c0a27dc26e40fd8022079c15580fd026a25e41518b9d06ce364207ec2ab028a038c0cd80c7055e16ec0bd805309ba0a8c26681c881a3093c01780a905f23c0403c91db1e620a3403d8011081a314c5d483fb093e275494d82a7133e267460f8bd50f9a04d40cd85bb00a502a68ed817f1e9a093c0f3802f00f206840c580a9049e079c0178079034203447a140a9849e079c01780790342103435480a917a6106407e40d1849e079c0178079034211a417e86c101a106862da8153028a03e40638dc10c2a11a20c5c2ab02fe1e3c12783c30b6a00bc15281a11e8a1c2c0c5897b0ac204d20c5c01117aa0adc3e68a6082ff16d40178079049e079c206854d0ae60a3406380a9083203f409ac8b517a503f614681e712f22e742968dfe8153079c2da828d018e052c38592f7009e07f40548bd3026a0b22063c153028a0a6c6e040a9851a079c4bd897917aa2e7468191ab1bfd00be8ed840d11422b7c3c78f970a7e00bc97b4079836e093c01282a7015201e406380d1849e476c55f833917a61c344bd80d117aa366c79840c78d8201e601281b70066093c27f80d902a619cc00881e700f23cdc11040a9849e00940db81e709fe02a40a980d90ce600cc07994dd044102a615b802480fb094c0f3854d0ae603f415b819902a600340cd829b0e5a) (q (ReplayFast.packedGroup 6 0x41c0558b45088212ac65a843d05f6199a044c71b000a48d404486c108822a7c1338b4481b7002c05c80050322089c137872b060233c4004400b845e02e400280db029a002c5418a65001225e45ce8ca71fde0d9c7718f2902ca39b2005c005045e036c0a6820700160ad2103c0db0352001405c822f029a00244bc8b9d040e364436092ba840f059410392bf14e221dc67d42079fde0d9c79486cf2771059633f825b02ca05b40f1d1c307f10536910820726cd036e11780b9000a036c53d8b9b150600244bc8b9d194e024c09d85fc81b70b5c11780b90862078c06d80b9045e078c09d85fd001225e45ce80930f7251a2049c13b08e63d8c72d8d910c0a0d9c0a6817906924414277840b095a11b422b801926d2024a0f1c00515420c0409d8207194d04ee09d81e2823313bc205811884df1a0438d8e731a12421a113c6810e36043c05c8e811efe102c882846f04c625fc19740db89f61eec00486150d8225ec4bc8659120e2e745fc8ead01b5081e4cf8c1f043a2f4a0f1c1791d9e3a020f0c4b3096a19620a4c2b9033d04fe02189e28233111c25640db85ca05241fa40b981b602e4166410f84ba0d1c878813f065d02e608c86810e36036c07c817b000a02e41b3836b04ee098c6ee8d0921e23a0490887010e9a0aa40d688791efd02e6076811d01f234f42a8871b0322278c0f1899f134a104c6b588470172038c21a85450b6a0df48a88e93033d036e42480db021d02e605c90f081b70464340871b01b6001490981e112f625e44838b9d017e34f4002921306da0dac0c889f703221a0436a872b0e76081c73989011a120dc488284830859071606b805e81b71e6408c80050e361a040e280db133e307c43081e081b733ec3f987bb0322036a0f0c6cd17a6266c1588be514a5071638d86810e5624ba0d4c7bd01b50646340871b031611cc0bc8209088e441208cc11902a61b34549411982322a6436680f882f311cc3f44119823205e408e80a5023a08bc397817b04ee33ec4cf86c301b20e6400280ed0aa20dac8bf915108263e8c76381e30c0a09ba0bcc22f02320014909899b28a61b3433f8a791192267c60f8bd305620d9452941658882355208cc0050232054c08e80f901da15440b28947194e03644cf83991b96104c8a880a482cb001408c811d0d861b4406c8165033d04664248119000a05e43668a9315160b240058ca682f3514c4cd800502cb0784815414d97ba1f6c06b814c827740ac220826308e63d8c5ee87db01ae0c3c92a84791cbe0b2a08cc347023204743689251033d046600283471336514c9d081730ff23df472840b99a120a740ba890280af4ed40588e50803311041494005800a006409d80568033001408e82a1000a046400c811d0502029200cc0050032047405c80b30a92029209dc71b1121046600280f902f6064413b81650352038a002c0050232093c7714119800a043e3668a78800b00142068999000a00bc12780958d82450202ac68101290016a298165000a009408c8055016636744bc80bf03890156087805502ca00140128019059219fc3c986a917a625ec6159173080e2d7418c827e821f04ec00c80b98cfe1c9c6be810f22e501560bc840d1332059411380550f220f7a02ac227051600140bc802f036e01542da80b880ab093c20681650fd214fc1a58ceb21ba0152113c00520ea1f6c113428b82f2093c00c830482f305e41738165059200140bc828b02310b9e3608a90851715b45e98979017e06dc87090b482f340ac09dc0b30a92266a08cc0191b0d043e087909e800b059400c82c90f320a2c5288a89032229941298005023229e409d840d049e05e426086a909920c5c5e9837105cd046614580190f3205945288a8903222994002904514fe0b242b68bd312f22e7405f81190c161fc439590a321c22a0208cc79905160644532801914fe2a240b282c90ada2f4c4bc8b9d208a125c00c816b1832046430282ee832300640c842f7839e2f4a152c6a906610a2e152816500321e6410c816b0516306483a802f178603047a842a5849e0a2e00c821902d641d413f836b1b0e0bdc047c08f133d09fe3668a6684f7066400681530e5a0552114c3691f5d071600b80ab0d1606dc8c18413038a063c7fe41f5855e009209dc22f087e1eec7a980b30f220b24354813b17a603a44bc8b9d0fea0d9c2cc41a986320dac3de80191cc6066a09dc43f0f7602cc09d84f705921aa45e9897b12f2241c5ce80bf146a086c6e5860902920004417414987a21aea089c10f03f102be0628b48803305942f68019218a141c82f9039101e352402f810b020e044c59080b30f221e346a480af0a4e052434d41138a7e101c34885f88033006401fc573048a00e41e14019803203e401f843f0516047201fc165003203e40bd822f0bda044c13b836b01c60474126803f0c2a28640f18f8d01b2104c8a8819e807f09dc1b580e306321ef408e803f133a26944628847045226dc062819f00a63e8c8a882a0807f0dac3de8cfb0fea21b439a86050e360dc406c80ad035a00fa089c0f9023a40ac06c824d128e06a200cc113087e006421f879102ca1f241ef871b04f5044e089827f003321240b2824d003225e45ce822f0bda003c15a89f70e360dc4340872b0e021c0c7d181f5050e40fc30d87ef13c509fe13f86810bda) (ReplayFast.packedGroup 6 0x43c0058093004a203c7b18f7304a64d0c18b8fd0821f012c0028ada80970534350809300160b240db8bd312f625e44c18bb1017e2d1c08784fb009604b453f404b801606dc049802505922f4c4bd8bb1021e4a7c05c814d00962ada05cc09300161c6c3a582811395012e0058093004a0b240a68bd312f2043c0db8c390daa02e40aa804a817313ec05f879903c2184c25b845d11121b3c20991511485012e3cc8bd312f613ec484867b0a022ec45bf80b913022f144a9816300961c3c22c85bf091a051c10a86e682c72f4c4bc80bf13022f143a78799105e2c44488858705ea3b120aac00b012606dc0028251276609641c4879509e21c8c1058281012e282c039410f800a024c00582c9029a2f4c4bc80bf0f3206dc54e8d730c0e043c2a5414d8082002a0a1cea7202a2422096c5b709be146c3cc860723063f0c1e4808f03fd048e5d8929e81cf094c27d819903ce090c4588955122a02e40aa409380160014049934f1c81024e091812d0126036400280ed0536002c0db819b0b6e039c156412d8016024c00280ed02460a6c0db819b0b6e039c0cf84fb02f6020433f80ed0536039c0cd933d12b6016c0af8039025a0fbc7ce40e7a472039c620809b023a0f9c06c4123a69e002a049c0d30126048c5e9830701ce514a091c005001606dc3f58d89024605344c18b47028625ea0a6c00b01264d3c55a86b100164d3c073830a8247024c0028a9f0d921b1c51f80e71515024e005934f036e1fac0028d89024631040a68bd30126266a0a6c97b13062ec45a380b70605050e5d880b78b6e02da091c0050016096c9a78a9d14f6048c5e982ab0576430c51f4123801606dc0028979017e460c087c41322a232b205bc0b70a39010618880410eaa236a083c5b518c9023e2e4890c811b1e6454e8a7b14d2023c04640ff89f62ec4483851d05d20b62042ce090881002e042800b02d6392207ac47f02ed021607a89a5108e268c5a3800b043202140a987b910da003400280ed033605ec0cc816b045e390414d84f920c603fc08e810f04ee041c1b591ce821f440c4b585b5174e038a07fc9a3168e26845e284e508b61dd411d864a81eb02140a9800b033632a410c4085821e3b8c08780f5001602145a640f580161e644bc8b9d024625e45ce800b0432043c3cc816b0286053407f80f4829b1eec0f5414380160c14087c7990016001433f810f14f629fc2b281430016048a0a4d22126cd043e33f810f0f32002c35480f50287267c60f8bd3027b0d8c16440f584320bc465480f4827729748048a58821f0b5c3cc800b02d60864354810f02761eec27d910312d616d41648bd318ca25ec4bc8983120e2e745a389f70726278c37a87ef014612f414782d305b104ee005816b01ff440c07f84c517b9048e10c8ef71736259a087c00b0d5205ac10c800515422a74654899f183e2f4c4b582c881a7001410e40b989f6170ca02408981ba11f426e4087a4be2d7c4cf8c1f12d9002e05c8005045e002c04381070112043c0bd80f901da09dc06c81a906d61cd43f9899f1176048c069410f8172043c0054107845e0014087817b01f203b4436827719f6267c45d81070247039c0a4410f85920c1c073d23902e649440858de517ba0752043c00b0172021c38d86810322043c76f4087801602e400280e702f603e4436808701b2048c15780e2824709cc15640e780160b24139830681270aac64b8306801708bc05c8635000a002c0bd80f901da13e4049827703520dac073808901b21cd467d899f133a269445d88470482038c18c825307a60eac71e81e51055039e07c817b04ee0dac00280ed09f20664117800d02a621b47f7899f133a26944a9884701ce036433984eb0d8a38f4121819f01c60b7c92883a10746087477688430245039e07c817b04ee0dac11781531fde269442389a1178a267c1cc88bb1ad621b4006800501da0664218867f020e05941b2933d033e256c11f80e70eea0e8410e831b1b9612cc030410784ee05ec069c0e302c6083a049c00b0172024c11381910579024e16b8005001603b427c80f902f6066411780b9086218d4006815310da1ee404385fd01b2024c30a89f70eb626744d0890712a62f140cb8a0109d60d1422f8143162220e448788a909ce077c3ba409382a600140bd886d010e03643dc800d01da024c4cf899d1ad6254c50086c5033e09cc071821d09f210c44218b6d1df1021e00682630cfe04ec81589f709e226840438bc5029a067c11f877509b2034c751840b0802441404b831323e204f46ec869881a719fc1a3933d23e6256c069803913b502260bc81068017002c44f800b01120014553867f036a0d9472c41b594ee00244bd8c2b15124f442328a628113001400580b90112089c44f41918d021c6c6ca846e8113022444f867f205613c40438e59029b454406dcd811e51021e7ab86b7010e10946af40898276227a030c48d00c1002e11780b9000a002c06d81a9011205340bc800912f22e741d741798d021c6c7408f7f08161004a1184c308f5053653d8a6906d64262044c0db0352002c38d822f01720014239817902320c5c7768089020e00244bd8979185623145ce861b029a4b340c88a651ae20eaa0c8c00912f22e7467d8f50829b1cd43f78f11036a29ba083c4730e3604640bc86811d023dfc9f984012846))))) (q (q (q (ReplayFast.packedGroup 6 0x2c002802f02660362017c00b000a0bfc071803510da054c01780ed0ce6012c30a806b103a3d8c13b825304c901ae30a87b90fd6066c10186c30b6e2e9a025c00b000a0bfc071803510da00bc07684f90fd625c414d804b27ba09da01ac00b000a1c6c035803501b101ae3f580051f3600bc720800b0536066c07682ff01c601cc3dd85b71aae251c5d3402f801600bc08e86c3001603640ca8005058e01ac09b400f800a0d441e0400b800a25c4002800f00f20e0c87381b7001613f40868bcc8017001400780791022002a03cc00f00f202de002897110220dfc1f588071c92514203cc00f000a09e42da897105d600940db87eb079e3624073830302be00e403c86a90f320dec4bd897913062ec405f8b47016e18148c7854b08262eda022c0e70afe0112073c0051a3220441bf880701924c9c0028811058e0dfc68c880718e650946c9811706ee0a8c85b83bf02ae1c1c24e8bbc81932d8c002400f8192003c72c40c9801e0014073889e805f032401740e788062122025c00506820dcc485826301ae02e45ee81db00ea05c40e380fa809303a4021400f80960014007804905fe2f3414c82c1016205b40ba80e7088201d4676805309ba133450481c926fd039e002800f00922f34058890b053205d40b6809b05820bfc12d804b1c821e643dd80870606182c07387f10d9e267c51f8d6b1c3d039e3979456810f00141a8871b0d020dc47f58359093a13f2024c04b001e39043cc8049010e006c0748bd312f22e7407380ef01ca4afc9578cc681cb001448582630172035c06e8bdd03b601d425f84a50386071c01880df08460392077c0871335039e025800f1c82021c00d8bd312f21e64074800501a60d0413183030d9e024c51f40878092012c007800510ee039c20180ef01fa0bf4750839b04a62b6c15b8c6d1fa2021c4bd8979063e0c8416d836f1856254c5ce8ce3171e1dec322860d02821b0476b8abe81fb3a8455b8a59153a2ad49d982b70ce63f5a073c04901ce0012077c005058e0d041b9890b04c602e4586883d284e075c0c0902e81cf00ec08394528093012c0078799009201fc03980e901a71b3c51c407380fe1a0438d8005058e00d40398f7f02e201d406940738e3600140dd86810076039c1b88075098a11fca1c817124221044039870125da4a1c26a86fb0589039e0028bbd06a60edc1308447050e508c0d240498e36012c0078e410f3200141ca87bb0092006c0748bd301de25e43058b9d0fe2086c3fa86c10e5616942db8f8e80931a0438d800500923dfc34b81710816100407e895b06e2040c084890b107a508c141835e8093001438d9453006b428c201874d0359003e7f380c900961e640248497021e003c0fc80ff0036044c92f80350c0a1fc44cf8c1f01ce0bda01ac497087e13747808034822703fc00d804b0092043c24b807b087e03243cc867f22e62f4c20389790a7e2e7478084dd0c0a331c95f40ff8096012407f810f892e00140f8890a81ff012402580c9005e125c08940498192039c087801b01fe182c3dd80c900961e640028395039e2f4c4bc8b9d00921dec09d821b0182010a087c0ff0c161eec064804b0f3200140178877039e00ec3f8899f183e04d4083c2c70cfe061c10b40ff8192012c37a8a59056e0a9207ac6810466119c28240ef8096390452c8a9d14da028427d810703b5039e127807d05f9034e07e8370819307cc00240b9800a0dcc7ea407f800a0d041b9890b04c636946ee8fd503a201fc06e80d701be11040188b0300be1a3438084d501e902b63cc83bb0fe9024e27d85b70529020e05684dd01ba00c2025c971000901063dd83950c2a278c10d836700864284060401b857e0b52005c01b000b034c02580050016024c02080c90336020c0db802502f603b413b82af033616dc0bd831904a6048a041c0b901b21a0438d800b000a03b40db826307123774041834b12b6303408e408384c62cd4041942500cd03260058093004a012c0bd80c904ee0c6412981b7000a03b4020819b0b6e13ec07f810e8193002c025800501da01040cd817b0126009407380ef11ae03fc064823d191d03fe0fa817a8193001400581b701260094025817b01da01040cd82d701de257c49f85b709be039c07f80c9024713ec087c0a1136503263c38255019103fe0cd829b20c103260a9800d0b6e13ec0cc80c881df03b409181b681cf06dc0a9800d0b6e13ec0cc831706560ca459a84db018a06c4073893f01de03fc3bc810f12aa25646b5890501d6146a087c7bf021d03fe16b81b702a61efc00684fb033204b433c867b01fd04b63df88ad12ae043e37287b30dd503be27d825504e203bc28e8e1d05e5039e16b81b70f7e241c4a9810f05b219ec30294110dc9010600581b7000a012c0768093004a203c7b18041062226b413b839101b21cac00681530ce6039a064c0ef025a032427183f31dde35ac44040c98f7e145c2cd860910fe1ccc06486e3276e164a096c153001a0664419803d0b2e08e439984e30ee9043e27d8bb10a3a146c48387bf021e3bbc00f40ff8b6e18d40cc829b073a03fc4968921127e35ac20e410f8f7e13ec483883301de21f470540ff9c7203fa075c5b709f6147431a819905363f0c04780ea8097024c00580250592043c5e9897b1762012c0db929f000a0c02087c04b060a) (ReplayFast.packedGroup 6 0x3c400c82b70d5206dc5e9897b004200040658a6d0066098c133874b153a0d34059825881972f4c4bd8bd5028e06dc11d8983168e008448385bb053d030e00c828d0186032c00d9035149e060c201801881970adc061c6a9051a00645e980c314b2142419b4041973a00643cc80408187006414686a917a625ec01080c30606006414686a917a625ec01080c300721e641ca8227133619fc127824902be09cc47c40c3a06a428c536872b0ab1006607788b50031020e5ea8b9d064d006617e82a9053a1b0400c82a71589006600c86c1053a185404182b52281020e360801905520b5c39d873d072a0ce409a8979173a04fa00cc095053a0aa4360862904c60dcc15982b50c0a186400c8339026a25ec5ea81470186069419a8a9f1b9210fc0418abe80330dcc131862909063b0c88481c5153e090c0b8846108d2071c23a801881870654314826306e60acc4e886350f320e542cd8517110e22cc488812b28a61b3400e84e7067205bc4c0897913062f145ce8c290196030c3ba80a10e162a7c85b8c52856b1e641419453048a2a7a159c72b24be35fc11686810882333c04481cb04690ac60a381e1034a145a154c2fd02ff1b04537833904d50226044817f006109162b98244854f2bdc019429d853a03be36080ee854b43cc019429f854a36c214ec29d01e20a7c182801b036e16ec03d8bd312f6260c5ea890700422d1c1f184371b620004152c7170a2a30740fe8e3709450a7e14e80f1056e0a74078807b17a625ec0108d991ea10a7656e82b7051a0c1403d8bd312f22e741ca826b053e0a948d48a6f0ab214240d4872b053a1382152c7350ab10a86282805e8213170405f898b11c2042214fc6a90f320a941138eb8853b1a041b98263199e072c0e2871d099e103c2238499095907160e28cfe85330afc15980e28393095c26e84cd039242da105c30d0416442406e83fd01bd09264bd8021049229b214ac26313c1068e07c81a314c509861308a548527093c33f84291d6e2f3c3c942918c020ed2145c28b154d0a3e54f828b8b8215ac0ef428380122eb4089426784ce002213fc36b13c5068e0738a77154e00840d1411f81ba047a13cc1ff0e8509d61268bfe84e7102c200910919fe090c06b92fb01bd02e627c86731762254c8038ef920fe02e412a84910796008a138d2f9088103d607a823484df03fc0cc839702f509ae0108bfe8097012c07642198a120862133ca2712f509960cd80ff0b96038c738827684c303dc0108a68849329a42848086844f25e45ce860b0b762f040f8822684870dcc58442418d0e10fc6b0400d801a0bba0fec00d0739001600281fc847700346ea4239801a09d2034c00500d108ce00282a68133001404c402b800a00aa03bc00500ed00ce0028032805b00140164027800a009a0b0c00d02c108c60068562844f00342d2421b801a0f7210cc005053d085e0029048814f001405340cb801a032a00fc00d003d085600684b8841b003421c4207801a2e9a101c00d1d5907fe0068bf883f3003430d41f5800a105a0f9c00504d507c6006821a83d7001469f41e5800a49020f0c00d1635077e0068b5683b700347aa41d7800a37d20eac00d09d507460068d9083870014a2241bb800a23d20dac00523fd06ce00682428363003468d41a9801a4a6a0d2c00d196106860029118832f00148d54191800a08c20c3c00507c1060600292b882f300348e54177801a1dea0b5c00d1a0905960068cf482c7003486b4157801a28d20aac00d21a10536006820c8297003431e4147801a3e120a2c00d1bc1050e006845a8283003416c413b801a2be209bc00d108504b600688e2824700345af4117801a303a089c00d0fe1043e00687f2821b00140d94109801a163a083c0051591040e002814a81ff00140a240fd800a2a1a07dc00514c103de0028aa481df001456140e9800a2aea073c00515a103960028a96819300141b040bf801a1f3205cc00d0dc502de00687ce815b00343ea40ab800a292a043c00514e9020e23480ab0106111c0e88086815710fc23484e8812700344c6408784c6228a009c005159225e49de801280ff00340564079801a18544bd897917aa2e746ea8f850f9e0f740d0828e80eb0224039c1ab1499012e720804a80230044071406b801a13ec0a140299ad600a2025c005001a066c0a2829b097501160028253071d00be0068ca480230acc0cf400f8356092421580ab196e11045a2400d80220016002800d001e08ba006c005008a08ba005c5b71eb9001600289710016066c006800f01f2012c0a9802f0c16331c4cf8d6b000a2f3404d8fe700a313fc0cd80ed1c8239a2017c00b001a001414c816d005e067c2208ced0d8a0362025c00b001a003c07c8005053205d40b68bcd01360b0412d835103360dc47f385b500ea03b404384fb01262454720851c801b0034022c00504f20f045de84a706fe00bc05b867f12360142006c00b01f201140a987b9001a21b40cd802f033e00143688ca9023a26744838953041e242c13180e5018a02e41ce81b10b6e13ac07b80ec808b002c0178045041e002c07c87bb05361a0438d819b033200141a083731216098c6ee87e900ce03142da8d7d0e560a440768c3f13ed0116005802f00fe083a01ac99d008100be017822f0192079a017c005001600bc02280f8805f)) (q (ReplayFast.packedGroup 6 0x41fa01ac4e7006a1c6411e8774806b223428b8ed50146189a014c01501f200448cd80d901c6000c076826f04ee1cd407f817b046e049c0cc80b7028e0784158870b01aa1dbc3b6801f03161a0497689a3134a114c4238ff50e72107c30c88aa803f080c10d86088037005406c80110d860344122811c802b227c0778003059200544b6919b05fa000c4bd8979183e2f540a386c113a22a0454f81e104f1005600a80948033000c771401580220914a294011851a0044001817b01c60abc06c8735033603fc001823702f6038c14d8c83133a268c4d28bd5168e211c03d8771027500461468233002a466c14686a90466000c1648bd312f22e74008817906ce25ec5ea8019060a000c641860f24be3bf40fc81610d0204ec1318a0b1a550066146823323362d3400182c90d522f4c4bc8b9d02f20d9c641860f1dfa07e40b081df04c602cc10b85b505f202f200ac00305921aa45e98979173a004400182c90d522f4c4bc8b9d060a086464185cb09c100462a18a588007000c00a8019053204cc0cf40038006006407180ff01b200440db8af7054e03540a9804504ee19cc19181e709fe4ef4096898b12aa02b42e3827a8023006406c81290032038c001919b002a0a640cf807d01da087406c80f90e6a10c40088277008602e4023401181b213e409b8735033203fc129802125b626742e9810f064e187c4c888eb1ad606cca1e8ef88007005400c80e3000619fc00d801f0806004200fc29b033603fc0db85bb023a073c00284e50e160354793874b04ee019c01b40038032066c00a80e301fe036402481b70b76079c14d89bd003e39040018bb1127e3712001c0ed09fe066c07f800300424204490893f0839007e00c804901b2066c07f81b70b7626f408e829b002a038c14c807b033e00f413b80bb15cd005600a801f070200540db801901c603fc0cd85bb005203546d889911ad600d46dd80ec806b006407f8015036e00a406a801f049e0012014c01f0cfe00540148451016a18b408d8150805300640508015003e1d2c01483791afe07a2014c0190336007c127811d002a06dc07f85bb01c6027413b401f83ce005400f82a7002a06dc00c80d9003e13fc07180ff04ee0c8c01480d502a619cc28593bd0d86026c4c588b7023a02b45ba85c102b608540764029802a2bdc00fc01901b200540db80e301fe066c2dd803501da029c16b89bd00062454470802903fa0c5c8b240039c820a6c07684fb01fe066c2dd819911a60144a35800302720fc4490893f090e10cc1e581b104aa008a001c7170e32013447783f700060f24503801e80c3038c03080fe814f006401a80a184ca03b201ac015036e006407f819b0b76036407184ff006a018606a8153008a19cc0b54035803200540db80ff033616ec06c8035137a047420683790d0200f41528c5d0166369419f89231db60a1201ed1db054900d600a81b7003203fc0cd85bb01b2038c13b821104a6008476489911242056c27f90e1025a04743388c26802b08bc00c803d002a028403080ed003203e407f81b902a6185433f80e304c60304395873b047200d2030c019014e067c031803c802b006400a811d014e029200ac0a7007a0054030826306e600e4807827306e6098c33f83f90416376434b40a7807a40d4030c01900c1005601e801b014209040539109002a062c039837501ea06fa00ac0a722121c7c76d82350029028600c803d00c304cc107403d803203e407180d90e6a0284076803d04ee018405cc6150181018600c80d900c204a2053c4710d021c74223818b0411018600c80e301f20284076803d0036030c021c01902a603fc06a843101da13e406c87350c6a038c0cc8395043a02e409b895f133a043c021814d04261dd405381d5066a0ccc4aa8d6b00c1030e00c80e301f20284076803d04ee006c0489109038a072c121409188e2030a023c047046a030c884805f002b04c406b81112286417400a809123e20222061c71d023100f606c819901fe094c010899d1d9a086c1938991036619d433b803c818303fc2e080f9022607cc4ce8317120e314406281408143006406c801b01a201f600c80d9048a04a2023c71f0409006e1178019033603e407f804701da0a6c00d807d1905006e07f85cb01f2038c00d8431046101f600c80ff0b96038c83f8b991aed00a605085cb076a076c4c887890051011e0248019049e047405280190336012407c80e301fe40d485182770e56011a024c01901b2034400c80f901b21cd48cd819b01c603fc14d86c3190604744ce802104ee006c076807d23b61a04629870b1db6049419f80d7098e03cc26e84670dee3edc316401b8b96081a00cc01b00920e0400c4041843a2f4c4bd826704c1006e00d80c3003b1b3c055401b803a030c00d401d818639640618bc301860064060801d01a6093c10e84ff06f625e40ab804081a7030c4cd404184c6010200ec0c30182034c1bd897b130630a4024863513362f540a3821d00020e54218827301d21b3c51f82b11d860072074cbd5066a376c6d580b681a7030c00c80cb849e266a060c7990182034a061c13300310076442801d02564772024c0c301d203ec00c8f5f12f62ec402481b7253e03dc03fc24f0d9a0392024c0c301d203ec7af8979173a00643cc8395051a05dc0cb811703e201fc02440c38186) (ReplayFast.packedGroup 6 0xa020c01300060024127804900821c2c1258bd312f62f5405f80010b820112024c0030012096c023c003058202146764045954e185c5344043800611040b38e8c8083000c00482c101163a0201fc00303560bb201ecbd312f62ec45ea851b25be48c453440358aa629a2014c1eb0b822a9c13f8a6880433104001400981de00840148009036e1fac3cc8d89043a2f4c4bd8bb117aa241c00f80350b82319428d900503c230cc9cd80bf013e0fbc38581ed0b36165c44a887f00d6114c61d82e1081100d61808029a8a600fc0778003001206dc01083050b7600d47208bd312f62f541068c330e161a045f28305004200d4014403797ca000a01ad453000600240db85bb00421034067897b17aa36c4619825b0e162294595402d89f63c22014c009036e39040168bd30d9225ec5218a3914762f54014402d801206dc55a8a9f043e0262014c5bb172100860048013989e000a004c0ef113e002400986c113a229bc014861717a60254a29824500410026004889e804315ac54f400980261e6436089d114de00a40108a9f001213e42a9897b12f2055c04140298f3229bc54092bb156a0c74258814b1ab1004e00980ee8033000c12d82c11c0e006447b4013913e00a40098f51005a25b44bd8bb1003e185a016c0030582096c70388f700ba103c1718071048a15cc01c8f2280331a0438e80188053000c00982c1004200a402d8059069e11dc0ce9251282e1d649a0837b088225e45ce802d08aa095a016c0cd035100a6001801311ee514c23880210f32024492f80290e16127c016860505060c02016c003059602c410e819d062e0512014c4ef081611c4256845708da10bc83980259b9e000a010c00301520b8a00cd0550005004e1ca87990d522f4c4bc8c1f173a00644fb8eb90002004a00cc0030d522f4c4bc8b9d02060b0400d88f700421a0476d8019088e1c0437490b3250e27ec25391c10595008606381a8803f0b444e2401b80060b0412d8059069e04149288222803301743408edb088e3faa009c0110b760b3a008c26d0007000c00980e302f60abc009801901f206dc07f800302f6038c00f827704a600441e380ec8023004433f824f052610a40c490a30502006c60b874b040206ec34a90a7074d007e00f80108037093c33f8189025e305a00cc01301fe000c11b817b01c600443f5822f0032067c107823f052603b40258021133a26945ea8847027603847fa83a90e1603541b3812100e611f400d40218006004c0bd80ff046e1fac00880190526012c076819f0da208fc117820f01c6066410d82030c120ac44c889971ad6211c7fa83a906ce048432d80030026038c0cc80ff02f6080c10d86090562264c5e289911ad60b94489863504c61fac08680110042044c302801b01aa1dd426c84e70cda1534246401b84c619fc00d811f22bd0086008867f00261cac436801b8cd608b46bf82350882022200cc0130fd608bc008867f188a1cac00c827704c6146200cc003002605ec07180ff0042319a009c0030026391c009802514c6000c52880fb136a1e6400886cd14a6093c52a8d2d0012154c4bd897902c62f545ce8165002b080c2f740138f32000c1648015003603dc00486cf0156006400980e68033005436780ab003603dc00182c9001225e45ce879900220a5400c401f84c6007a009c1b7130a211c0f2800301fa00448519151052a1d2c2098087020e004c0348319045219e433d86130779006e00a807f0021006600180fd0022021c0da876319f5005600c801100360054016802904c60a2c00fc38900661d2c00f402d8036006400a832d00060b243cc86cf005a0dec4d88078805b004413e90a28053006c00a80030592010200ac01b002200641968003059219fc1278029005a098c00a8a990aba051438591f9117e27cc05981d312ee397c19781d708f500b601480030592004412782750022093c00c832d17aa008404992fd14ee1c2c02a8a708053000c1648011049e006c00c832d0f321b344e08079049a2f4a00dc1b7005a396400182c9003600b41bd8c1f12f200643cc86cf005226c42a9849303fe058c3a1402d805a098c4f080108053006c367802d00320cb400182c9002228fc85191510e56360410e855903be05142da870b0e1a00a2016c01b036e000c16487990022068c36793c121461cac3cc802d0032000c164821d17a6058c13584930506307c4dc86190e8500b60018261133a4d9a014caa1153a01cc03a80dd04e1006e00c832d0022000c164867f049e10fc4cd90a322a2134c8f581ad26e21c2c0a2854d044a073a00cc00300221b3453c824f14f61b3c51d8019214645447e880db252d0066001801104a2094c53286cf13c228ea008c2fd000600640bd82af00220064001817b01fe0bf40db802900320364361811d01a2091400d402987b203b200fc003045a00b200dc011036e006427f81e701b203fc17e819b0b7600544de806104ee04743408ec9081a2d9200cc0ef0036006400882fd036e1b04147401b81de004400182fd059205fc00ac263000600cc1c481b713e60a94059834d1b4a4be43a881d7020211ec1504011802a000c0bd80e3055e005407c80d90e6a03fc001823702f6038c0cc80110c6a466c00d80ed0d861b1401489911326262c6b588bb178a2e74101821b003e169c48780350ba6))) (q (q (ReplayFast.packedGroup 6 0x36001801104ee006c08e80f9003203b411784f90aa2050c014874d001900a6001801f01da09dc00880090002170427c868702aa1adc20983271b86372a00fc01100be011a00dc0030012004407c8687049e013407684fb0b8208bc30a8d5902f6006c39589f7003e055200dc0110d6e109c006400b8006002407c8277020600a4005817b063a012c00180110012066c014811d09ca03e401a85bb0c1608bc0e78d788017000c0088009023a066c00d8099007e16ec305808901da390427d800b0b0a250418b8d6b16260242014c00900060044081824f005205ec18e804a8053004400d80991db60d5a012c0210023000c06c801102510076001822b02f500460018009002206dc01280ed0b8200b405f89911ad60364362819f0106026c01e4013800600240bd831d25e6322a008c009000600440bd80d9233603e439a8013005200b46b78277055a000c00480ed003a011404180a100fe01ac039809b01620c5c340821d1926218c0178048805b000c00480d9005a0352014c0030026036412282ac8027000c00480d901f21cd48cd805f0336009407685cb01a2007405083171e420a8a008c01300060b3400480030052004407c919b006e054c01d81b901d900ee030805f048a15cc03480390132017427783430bd601c416e83e5009e2e2c1dc808c806f000c06c802d8d02021c06840298006004406c80d100c202a46cc80450106021c0218079016211c40e4401180060024000819b01b203e439a919b072a009407685cb053639040f98011062e35ac9dd8090804b000c06c802d01a1002607f80038012009401486cf0d9a19fc05580e5006e0114032803b0952000c03e4029804a010400f867f00aa014c1838bd312f62ec45ea8029036e0142014c5c1005202fa028c041004a0144004899b00b2019c220804f03c5015602a80411959015601280410195014e0518008800701d420080530376000a029c009008a00940428065095201f402c912502d2022a01dc009008a00940428065095201f4127803b00dd0106010802581de025401281b70012366402280550602226427d85c1008200ca012c0ef00aa02541808899004a014c4c89005062e0282029cd6b2006026c041404180121a046fd813d115e01f2012c09528a60024020802508e2014a012c009004a014e03a80a0804b0024205809d04d200943c6868301be127c0294041812a011402a830100120164182828d1c82172c0208bd3052214944bd83170e162ec402d814f004901560168094804f1d2c02c822d004d010602a804080a3002403380510881015600480550e0a0242051c061188d015e02c8687013e01460e9818f03ee0cf40e080510709000e02b800281434944001406f80de000a04fc65500050046008851e813b2b7c001409991ee000a048c19d0005023641b8002811718c400140898e62000a043c365000502163fc8002810748e4001407f848e000a03ed225000501ee6aa800280f346e40014075a11a000a039d08f000501ae845800280d3381c001406799da000a032cd3b00050186160800280bf096c001405b852e000a02cc25d0005015619d800280a30a24001404f82da000a022c1730005007616180028013000c004801d060e3104020c6c103b100f610e9002803b000c6278009003a0c1c0018c4128a6000c004801d24a248e408580c903f631040ec802d01620aac0b98e8d03424f340868365004a1a0473b89ff035e0fbc222887706ce48ec08a81850886048c4458d47133e267433682c503ea35ac5ea8187073638cc046402d8612000a00ec00300120aac3cc803d0082284400e9417008a013c33f824b0d9e00b430a85c1037234a46558ccd148e026c1f7904f0339013e01e8094809311c423c8457059500fe38e803e808b0afc51f4041807a266c004803d049e1b0415f8a44807b000c86f8233000600f491c809b24a241a418b817300120aaca29840b1d1a0874012870b093e013c12b802f060100f6001803d048a0b8a01ec00321be514c001828d00120aac3cc925102e60d9418b90691bf6102c73b802506ce1c2c0e8899d17aa02dc119401d857e02aa006c2ed000500260018009001a310400e4035887e012200bc1f70165003e0018049001e11040c7818d04bd003e001825b0092003c220915f073e005c374847d25660882016c1930005001e0088006801b000c004800d1882266a014c70b0059007e1258002801b0024020824f001a06dc00a803d06f625ec5ea8c330b8207ac55092b714d1005600181b70cfe1d2c0de8d4322f21adc1438427084a0d52006c009049e010401a803d06f625ec4bc8bd5173a30cc0148009049e010401e837b12f22e7401a897b17aa06043cc8bb1003e30cc0a485d5002a003430285b50cfe014402281c305950146004824f008200f41bd8979173a25ec5d8801f006a2f5461981810f3205242ea801515a643ea022c0030e162ea434c840b080205d40b6843b00bd00f60018c41001100d6004824f0082014427f805506f625ec4bc8bb117aa2e7400f8029008a02fc3858e8107de00f40328e330069015600180510012093c27f80411a760fbc1258bd3007a25e45ce802880a3013400440158012093c53b803500290136001867f009211040c7816d22f237ac12f401580821e645328a69236a058c00a4049924e) (ReplayFast.packedGroup 4 0x35ac4cb84fb0862100c1c0819f03360644720829b00ee332c04780eb0a26117c3b98023064a00660ae81ee802f002c00780090006004412780ed0b822c944ca8b470cfe1cac3b48ccb03360056008800d22e244d2007c1b7001b0024003800b000603e400680150022000c0108063033d003600280110cfe003402f902b0882013c0c78159039a447a006c0110006002400580f904ee00840cf800d00c205ec1b5831d003a40446e4400d800e00240058003001a03e4007801586ba03b2007c011002e019a006c005000e0024001827701f221b400f817b045e35ba005c0050006054a003c0050012000c06a40058022000c012819f000a002c3a58007004e0e2c1c691750101002e0018009001613fc07c8615000a0034076800f0e161c740be810900ea0d9c057400f802200340058005205613c40078003023a0094052400f802200147dd8e81075a102c200838700ea01b2006c01100ae0012005c04d0021001e05180058022002c00a874b036e1a1c02f807b000a13c40ee86b6800b000c0088009000e017c13b800502f60c74012819f0d0e027c48d8367003a024c46b40058022000c003800b002a06dc57b8004800f0044003800b8012000c00582770036003408680f902f60dac18e800f004a067c00e844911a9003e0088035001d)) (q (ReplayFast.packedGroup 2 0xae44ed8013012e04840d3400180120014008800d00060004005800f000e09dc00d817b047e0c7412780ed0b822c944ca8b47131623844c88d6b132e13ec218819b0322390414d802b011e03ac289845f0032008a00dc0050022003400180010016003c0048007049e03b42e08b25132a2d1c4c588e11322) (q (ReplayFast.packedGroup 1 0x2c00780030022001c0068277003605ec00b824f01da17045928993178a19fc0438067033e13c411f877509b2000400a87550eae236c0188e870072) (ReplayFast.packedGroup 0 0x440018001023a1b44010819e8003001400680330012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477622 : (runProg 6 (evenMask 217) (s2477622,get4 s2477622 0) p2477622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h52 h56 h58 h64 h91 h114 h120 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477622 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1102 70),Z3978,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u114 Z1722 114),Z2380⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3458,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1296,Z4096,Z1296,Z1296⟩,(R Z1904 u69 69),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u70 Z667 70),Z3663,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R u57 (R u43 Z2078 43) 57),(R Z2747 u125 125)⟩,⟨⟨(R u91 Z926 91),Z3862,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1569,(R (R Z2274 u76 76) u107 107),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3311 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1142 71),Z4000,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1769 u3 3),Z2412⟩,⟨⟨(R u12 Z437 12),Z3517,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4118,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,Z1487,(R Z2142 u58 58),Z2787⟩,⟨⟨Z980,Z3884,Z980,Z980⟩,(R Z1609 u64 64),Z2311,Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1184,Z4039,Z1184,Z1184⟩,Z1834,Z2450⟩,⟨⟨(R u12 Z540 12),Z3570,(R u12 Z540 12),(R u12 Z540 12)⟩,⟨(R u91 Z1402 91),Z4155,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z1979,(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,(R Z2169 u122 122),Z2818⟩,⟨⟨(R Z1030 u5 5),Z3915,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1637,Z2335,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u121 Z1252 121),Z4061,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1874 u5 5),Z2480⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,Z2022,Z2712⟩,⟨⟨Z850,Z3828,Z850,Z850⟩,Z1531,(R u43 (R u12 Z2233 12) 43),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z1063 6),Z3937,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),Z2360,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3260 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1113 7),Z3984,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,Z2384⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3483,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1306,Z4101,Z1306,Z1306⟩,(R u6 Z1915 6),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3680,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R u121 Z2100 121),(R Z2752 u125 125)⟩,⟨⟨(R u91 Z933 91),Z3868,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1573 91),Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3316 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1150 71),Z4006,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2424⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R (R u91 (R Z1374 u75 75) 91) u123 123),Z4132,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R (R u91 (R Z1374 u75 75) 91) u123 123)⟩,(R u70 Z1950 70),(R u52 Z2601 52)⟩,⟨⟨(R u12 Z758 12),Z3733,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1492,Z2147,(R Z2803 u120 120)⟩,⟨⟨(R Z1000 u116 116),Z3899,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1613 u64 64),Z2320,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3341,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1200,Z4045,Z1200,Z1200⟩,Z1847,(R Z2459 u64 64)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3595,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1408 91),Z4160,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z1994 71),(R u52 Z2656 52)⟩,⟨⟨(R u65 Z821 65),Z3764,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u43 (R u11 Z2183 11) 43),Z2824⟩,⟨⟨Z1037,Z3921,Z1037,Z1037⟩,(R u1 Z1644 1),Z2340,Z3168⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3390,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u121 Z1260 121),Z4079,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2484⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1442,Z2038,Z2724⟩,⟨⟨(R u114 Z875 114),Z3832,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1536,(R u12 Z2238 12),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u6 Z1073 6),Z3946,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),Z2365,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1122 7),Z3990,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2390⟩,⟨⟨(R u65 Z402 65),Z3495,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1317 u122 122),Z4107,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),(R u114 Z2573 114)⟩,⟨⟨Z682,Z3690,Z682,Z682⟩,(R Z1478 u125 125),Z2117,(R u56 Z2757 56)⟩,⟨⟨(R u91 Z942 91),Z3876,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1579 91),Z2300,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1156 71),Z4012,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R Z2433 u107 107)⟩,⟨⟨(R Z469 u76 76),Z3542,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1388,Z4138,Z1388,Z1388⟩,(R u7 Z1962 7),Z2620⟩,⟨⟨Z781,Z3742,Z781,Z781⟩,Z1497,Z2154,(R u56 Z2809 56)⟩,⟨⟨Z1004,Z3905,Z1004,Z1004⟩,Z1620,(R Z2327 u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1216,Z4050,Z1216,Z1216⟩,(R Z1851 u116 116),Z2464⟩,⟨⟨Z610,Z3610,Z610,Z610⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R u71 Z2002 71),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R u43 Z2225 43),Z2846⟩,⟨⟨Z1045,Z3927,Z1045,Z1045⟩,(R u1 Z1653 1),Z2345,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1275,Z4085,Z1275,Z1275⟩,Z1886,Z2488⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1451,(R Z2060 u120 120),Z2730⟩,⟨⟨(R u114 Z884 114),Z3839,(R u114 Z884 114),(R u114 Z884 114)⟩,(R (R Z1555 u15 15) u27 27),(R u12 Z2242 12),(R u56 Z2875 56)⟩,⟨⟨(R u70 Z1086 70),Z3956,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,Z2369,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3302,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1751 43),(R u43 Z2399 43)⟩,⟨⟨(R Z417 u75 75),Z3505,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R Z1321 u122 122),Z4112,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,Z2132,(R u56 Z2768 56)⟩,⟨⟨(R u52 Z967 52),Z3880,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1590,Z2304,(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3325,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u56 Z1172 56),Z4034,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1821,Z2437⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3564,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R u12 Z1392 12),Z4144,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u7 Z1971 7),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z791 u76 76),Z3756,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1506,(R Z2164 u122 122),(R u56 Z2813 56)⟩,⟨⟨Z1019,Z3911,Z1019,Z1019⟩,Z1629,Z2331,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4055,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1860,Z2471⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,Z1429,Z2011,Z2704⟩,⟨⟨Z840,Z3808,Z840,Z840⟩,Z1526,(R u43 Z2229 43),(R Z2853 u120 120)⟩,⟨⟨(R Z1054 u69 69),Z3933,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,Z2356,Z3198⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1292 u58 58),Z4090,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3654,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1455,(R u57 (R u43 Z2067 43) 57),Z2738⟩,⟨⟨Z898,Z3858,Z898,Z898⟩,Z1564,Z2266,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z1095 70),Z3968,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1718 u50 50),Z2376,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3257,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,Z2381⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1297,Z4097,Z1297,Z1297⟩,Z1905,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R u57 Z2081 57),(R Z2748 u125 125)⟩,⟨⟨Z928,Z3863,Z928,Z928⟩,Z1570,Z2276,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3312 u120 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1144 71),Z4003,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2416⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,⟨(R (R u91 (R Z1371 u75 75) 91) u123 123),Z4120,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R (R u91 (R Z1371 u75 75) 91) u123 123)⟩,(R u70 Z1946 70),(R u52 Z2597 52)⟩,⟨⟨(R u12 Z751 12),Z3719,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1488,(R Z2143 u58 58),Z2788⟩,⟨⟨Z988,Z3885,Z988,Z988⟩,(R Z1610 u64 64),Z2313,(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3335,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1190,Z4040,Z1190,Z1190⟩,Z1838,(R Z2456 u64 64)⟩,⟨⟨(R u12 Z553 12),Z3589,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1403 91),Z4156,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z1988 71),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R u1 Z809 1),Z3761,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,(R u43 (R u11 Z2177 11) 43),Z2820⟩,⟨⟨Z1032,Z3916,Z1032,Z1032⟩,Z1638,Z2336,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4062,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1875 u5 5),Z2481⟩,⟨⟨(R Z628 u69 69),Z3623,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1436,(R u56 Z2025 56),Z2721⟩,⟨⟨Z856,Z3829,Z856,Z856⟩,Z1532,Z2234,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R u6 Z1067 6),Z3938,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2361,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3263 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1731 114),Z2385⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1307,Z4102,Z1307,Z1307⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3684,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,(R u121 Z2107 121),Z2753⟩,⟨⟨(R u91 Z935 91),Z3873,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1575,Z2294,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1152 71),Z4009,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1794 u107 107),(R Z2429 u107 107)⟩,⟨⟨Z457,Z3531,Z457,Z457⟩,⟨Z1375,Z4134,Z1375,Z1375⟩,(R u70 Z1951 70),(R u52 Z2603 52)⟩,⟨⟨(R Z763 u15 15),Z3735,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1493,Z2148,Z2806⟩,⟨⟨(R Z1001 u116 116),Z3900,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1614,(R Z2323 u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1212 u120 120),Z4046,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1848 u116 116),(R Z2460 u64 64)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3596,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1410 91),Z4161,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u71 Z1997 71),(R u52 Z2657 52)⟩,⟨⟨(R u65 Z824 65),Z3773,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u43 Z2191 43),Z2843⟩,⟨⟨Z1039,Z3922,Z1039,Z1039⟩,(R u1 Z1647 1),Z2341,Z3178⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u121 Z1261 121),Z4081,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,Z2485⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1445,Z2039,Z2725⟩,⟨⟨(R u114 Z878 114),Z3833,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1538,(R u12 Z2239 12),(R u56 Z2869 56)⟩,⟨⟨(R u6 Z1076 6),Z3948,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1685 65),Z2366,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R u43 Z2393 43)⟩,⟨⟨(R u65 Z403 65),Z3498,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1318 u122 122),Z4108,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),(R u114 Z2577 114)⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2122,Z2761⟩,⟨⟨Z947,Z3877,Z947,Z947⟩,Z1584,Z2301,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z1158,Z4013,Z1158,Z1158⟩,Z1800,(R Z2434 u107 107)⟩,⟨⟨(R Z471 u76 76),Z3546,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u12 Z1389 12),Z4139,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u7 Z1965 7),Z2636⟩,⟨⟨(R Z786 u76 76),Z3746,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1499,Z2156,(R u56 Z2810 56)⟩,⟨⟨Z1008,Z3906,Z1008,Z1008⟩,Z1622,(R Z2328 u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2467⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,Z1419,(R u71 Z2003 71),(R u52 Z2667 52)⟩,⟨⟨(R u65 Z832 65),Z3803,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,(R u43 Z2226 43),Z2847⟩,⟨⟨Z1048,Z3928,Z1048,Z1048⟩,(R u1 Z1656 1),Z2346,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3436,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1286,Z4087,Z1286,Z1286⟩,Z1889,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1452,(R Z2061 u120 120),Z2732⟩,⟨⟨(R u114 Z886 114),Z3840,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u91 Z1561 91),Z2260,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u70 Z1089 70),Z3958,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2371,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3303,Z35,Z35⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u43 Z1754 43),(R Z2406 u15 15)⟩,⟨⟨Z421,Z3509,Z421,Z421⟩,⟨(R u91 Z1350 91),Z4114,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1938 70),(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R Z2138 u58 58),(R u114 Z2784 114)⟩,⟨⟨Z972,Z3881,Z972,Z972⟩,Z1593,Z2306,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3327,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1174,Z4035,Z1174,Z1174⟩,Z1826,Z2439⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3566,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨Z1393,Z4145,Z1393,Z1393⟩,(R u7 Z1974 7),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,Z1508,(R Z2166 u122 122),(R u56 Z2814 56)⟩,⟨⟨Z1022,Z3912,Z1022,Z1022⟩,Z1634,Z2332,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4057,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1863,Z2473⟩,⟨⟨Z619,Z3617,Z619,Z619⟩,Z1430,Z2016,Z2706⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1528,(R u43 (R u12 Z2230 12) 43),(R Z2854 u120 120)⟩,⟨⟨(R Z1055 u69 69),Z3934,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2357,Z3199⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1293 u58 58),Z4091,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z656,Z3656,Z656,Z656⟩,Z1456,(R u57 Z2070 57),Z2739⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3859,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u91 Z1565 91),(R (R Z2271 u76 76) u107 107),(R u57 Z2921 57)⟩,⟨⟨(R u70 Z1097 70),Z3970,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1719 u50 50),Z2377,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z3258 u123 123) u125 125),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,(R u114 Z1725 114),Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1301,Z4099,Z1301,Z1301⟩,(R u6 Z1909 6),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u70 Z670 70),Z3674,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R u121 Z2096 121),(R Z2750 u125 125)⟩,⟨⟨(R u91 Z929 91),Z3864,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1571 91),Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3314 u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1146 71),Z4004,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,Z2418⟩,⟨⟨(R Z446 u9 9),Z3521,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R (R u91 (R Z1372 u75 75) 91) u123 123),Z4121,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R (R u91 (R Z1372 u75 75) 91) u123 123)⟩,(R u70 Z1947 70),(R u52 Z2598 52)⟩,⟨⟨(R u12 Z752 12),Z3721,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1490,Z2144,(R u114 Z2796 114)⟩,⟨⟨Z998,Z3886,Z998,Z998⟩,(R Z1611 u64 64),Z2315,Z3097⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3337,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1191,Z4042,Z1191,Z1191⟩,Z1840,Z2457⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨(R u91 Z1405 91),Z4157,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z1991 71),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u1 Z811 1),Z3762,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R u43 (R u11 Z2179 11) 43),Z2821⟩,⟨⟨Z1034,Z3917,Z1034,Z1034⟩,Z1639,Z2337,Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3386,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4077,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1876 u5 5),Z2482⟩,⟨⟨(R Z631 u69 69),Z3625,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1438,(R u56 Z2028 56),Z2722⟩,⟨⟨(R Z868 u50 50),Z3830,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1533,Z2235,(R u56 Z2862 56)⟩,⟨⟨(R u6 Z1069 6),Z3941,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),Z2362,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3291,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 Z1733 114),(R u43 Z2387 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3489,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1309,Z4104,Z1309,Z1309⟩,(R u6 Z1920 6),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z677 70),Z3686,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),(R u121 Z2109 121),(R u56 Z2755 56)⟩,⟨⟨Z937,Z3874,Z937,Z937⟩,Z1576,Z2297,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1153 71),Z4010,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u107 107),(R Z2430 u107 107)⟩,⟨⟨Z466,Z3534,Z466,Z466⟩,⟨Z1386,Z4135,Z1386,Z1386⟩,Z1952,(R u52 Z2604 52)⟩,⟨⟨Z768,Z3737,Z768,Z768⟩,Z1494,Z2150,(R u56 Z2807 56)⟩,⟨⟨(R Z1002 u116 116),Z3901,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1616,(R Z2325 u125 125),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1213 u120 120),Z4047,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1849 u116 116),(R Z2461 u64 64)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),Z3598,(R (R (R Z606 u5 5) u9 9) u15 15),(R (R (R Z606 u5 5) u9 9) u15 15)⟩,⟨Z1412,Z4165,Z1412,Z1412⟩,(R u71 Z1999 71),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u65 Z826 65),Z3787,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,Z2223,Z2844⟩,⟨⟨Z1041,Z3923,Z1041,Z1041⟩,(R u1 Z1649 1),Z2342,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1269,Z4082,Z1269,Z1269⟩,Z1883,Z2486⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1448,Z2042,Z2726⟩,⟨⟨(R u114 Z880 114),Z3835,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1543,Z2240,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u6 Z1077 6),Z3952,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1687,Z2367,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1747,(R u43 Z2394 43)⟩,⟨⟨(R u65 Z411 65),Z3500,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1319 u122 122),Z4110,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),(R u114 Z2586 114)⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2124,Z2762⟩,⟨⟨Z951,Z3878,Z951,Z951⟩,Z1587,Z2302,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3322,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1163,Z4014,Z1163,Z1163⟩,(R u52 Z1802 52),Z2435⟩,⟨⟨(R Z473 u76 76),Z3555,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1390,Z4141,Z1390,Z1390⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨(R Z787 u76 76),Z3749,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1500,Z2158,(R u56 Z2811 56)⟩,⟨⟨Z1009,Z3907,Z1009,Z1009⟩,Z1626,Z2329,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,Z2468⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,(R Z1427 u76 76),(R u71 Z2004 71),Z2700⟩,⟨⟨(R u65 Z834 65),Z3805,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,(R u43 (R u12 Z2227 12) 43),Z2849⟩,⟨⟨(R Z1051 u69 69),Z3929,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1658 1),Z2348,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1290,Z4088,Z1290,Z1290⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1453,(R Z2063 u120 120),Z2733⟩,⟨⟨(R u114 Z889 114),Z3841,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1562,Z2261,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1704,Z2372,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3306,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1132,Z3998,Z1132,Z1132⟩,(R u43 Z1760 43),Z2410⟩,⟨⟨(R u12 Z433 12),Z3510,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R u91 Z1353 91),Z4115,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u70 Z1940 70),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R Z2140 u58 58),(R u114 Z2785 114)⟩,⟨⟨Z978,Z3882,Z978,Z978⟩,Z1595,Z2307,(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u56 Z1178 56),Z4036,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1827,Z2442⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3568,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,⟨(R u12 Z1394 12),Z4146,(R u12 Z1394 12),(R u12 Z1394 12)⟩,(R u7 Z1977 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3758,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R Z2167 u122 122),(R u56 Z2815 56)⟩,⟨⟨(R Z1025 u5 5),Z3913,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2333,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u121 Z1249 121),Z4058,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1866,Z2475⟩,⟨⟨Z622,Z3618,Z622,Z622⟩,Z1431,(R u56 Z2017 56),Z2707⟩,⟨⟨Z846,Z3826,Z846,Z846⟩,Z1529,(R u43 Z2231 43),(R Z2855 u120 120)⟩,⟨⟨Z1057,Z3935,Z1057,Z1057⟩,(R u65 Z1673 65),Z2358,Z3200⟩⟩,⟨⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R Z1294 u58 58),Z4093,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),(R Z2511 u50 50)⟩,⟨⟨(R u70 Z661 70),Z3660,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R u57 Z2072 57),Z2742⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3860,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u91 Z1566 91),(R (R Z2272 u76 76) u107 107),(R u57 Z2922 57)⟩,⟨⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,Z2378,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3259 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,(R u114 Z1727 114),(R u43 Z2383 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1303,Z4100,Z1303,Z1303⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z673 70),Z3677,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,(R u121 Z2098 121),(R Z2751 u125 125)⟩,⟨⟨Z931,Z3866,Z931,Z931⟩,(R u91 Z1572 91),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3315 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1148 71),Z4005,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2422⟩,⟨⟨Z453,Z3522,Z453,Z453⟩,⟨(R (R u91 (R Z1373 u75 75) 91) u123 123),Z4122,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R (R u91 (R Z1373 u75 75) 91) u123 123)⟩,(R u70 Z1949 70),(R u52 Z2600 52)⟩,⟨⟨Z755,Z3722,Z755,Z755⟩,Z1491,Z2145,(R u114 Z2797 114)⟩,⟨⟨(R Z999 u116 116),Z3896,(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1612 u64 64),Z2317,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3339,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,(R Z1846 u116 116),(R Z2458 u64 64)⟩,⟨⟨Z590,Z3593,Z590,Z590⟩,⟨(R u91 Z1406 91),Z4159,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u71 Z1993 71),(R u52 Z2655 52)⟩,⟨⟨Z814,Z3763,Z814,Z814⟩,Z1514,(R u43 (R u11 Z2180 11) 43),Z2823⟩,⟨⟨Z1035,Z3918,Z1035,Z1035⟩,Z1640,Z2339,Z3166⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3388,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4078,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1879,Z2483⟩,⟨⟨Z633,Z3629,Z633,Z633⟩,Z1440,Z2033,Z2723⟩,⟨⟨Z873,Z3831,Z873,Z873⟩,Z1534,(R u12 Z2236 12),(R u56 Z2863 56)⟩,⟨⟨(R u6 Z1071 6),Z3942,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2363,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1120 7),Z3989,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 Z1736 114),(R u43 Z2388 43)⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1312,Z4105,Z1312,Z1312⟩,(R u6 Z1921 6),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z679 70),Z3689,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2112 u107 107),(R u56 Z2756 56)⟩,⟨⟨(R u91 Z939 91),Z3875,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1578 91),Z2299,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1155 71),Z4011,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u107 107),(R Z2431 u107 107)⟩,⟨⟨(R Z468 u76 76),Z3540,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u12 Z1387 12),Z4137,(R u12 Z1387 12),(R u12 Z1387 12)⟩,Z1958,Z2606⟩,⟨⟨Z769,Z3739,Z769,Z769⟩,Z1496,Z2152,(R u56 Z2808 56)⟩,⟨⟨(R Z1003 u116 116),Z3902,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1617,(R Z2326 u125 125),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1215 u120 120),Z4049,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1850 u116 116),Z2462⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,⟨Z1414,Z4166,Z1414,Z1414⟩,(R u71 Z2000 71),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u65 Z828 65),Z3789,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1519,(R u43 Z2224 43),Z2845⟩,⟨⟨Z1043,Z3924,Z1043,Z1043⟩,(R u1 Z1650 1),Z2343,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1274,Z4084,Z1274,Z1274⟩,Z1884,Z2487⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1450,Z2048,Z2729⟩,⟨⟨Z882,Z3837,Z882,Z882⟩,Z1549,(R u12 Z2241 12),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z1079,Z3954,Z1079,Z1079⟩,Z1693,Z2368,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u43 Z1748 43),Z2396⟩,⟨⟨(R u65 Z412 65),Z3501,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1320 u122 122),Z4111,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1926,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2130,(R u56 Z2767 56)⟩,⟨⟨(R u52 Z958 52),Z3879,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1589,Z2303,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3323,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1168,Z4032,Z1168,Z1168⟩,(R u52 Z1811 52),Z2436⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3563,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R u12 Z1391 12),Z4142,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u7 Z1968 7),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z790 u76 76),Z3752,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1502,Z2161,(R u56 Z2812 56)⟩,⟨⟨Z1013,Z3908,Z1013,Z1013⟩,Z1628,Z2330,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1234 57),Z4054,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1858,Z2469⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,Z1428,Z2005,Z2701⟩,⟨⟨(R u65 Z835 65),Z3806,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,(R u43 Z2228 43),Z2850⟩,⟨⟨(R Z1053 u69 69),Z3930,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2351,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1291 u58 58),Z4089,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1454,Z2064,Z2736⟩,⟨⟨Z892,Z3854,Z892,Z892⟩,Z1563,Z2263,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z1093 70),Z3964,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u50 50),Z2374,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3309,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1139 71),Z3999,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u43 Z1763 43),Z2411⟩,⟨⟨(R u12 Z434 12),Z3512,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R u91 Z1359 91),Z4117,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u70 Z1941 70),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R Z735 u75 75),Z3716,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1486,(R Z2141 u58 58),(R u114 Z2786 114)⟩,⟨⟨Z979,Z3883,Z979,Z979⟩,Z1601,Z2309,(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3331,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u56 Z1181 56),Z4037,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1830,Z2448⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3569,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,⟨(R u12 Z1395 12),Z4153,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u7 Z1978 7),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3759,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,(R Z2168 u122 122),Z2817⟩,⟨⟨(R Z1027 u5 5),Z3914,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2334,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u121 Z1251 121),Z4060,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1869,Z2478⟩,⟨⟨Z625,Z3619,Z625,Z625⟩,Z1433,(R u56 Z2019 56),Z2710⟩,⟨⟨Z847,Z3827,Z847,Z847⟩,Z1530,(R u43 (R u12 Z2232 12) 43),(R Z2856 u120 120)⟩,⟨⟨(R u6 Z1060 6),Z3936,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1675 65),Z2359,Z3204⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1295 u58 58),Z4094,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u70 Z664 70),Z3661,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,(R u57 (R u43 Z2076 43) 57),Z2745⟩,⟨⟨Z925,Z3861,Z925,Z925⟩,(R u91 Z1567 91),(R (R Z2273 u76 76) u107 107),(R u57 Z2923 57)⟩,⟨⟨(R u70 Z1100 70),Z3976,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,Z2379,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477622 ok2477622)
