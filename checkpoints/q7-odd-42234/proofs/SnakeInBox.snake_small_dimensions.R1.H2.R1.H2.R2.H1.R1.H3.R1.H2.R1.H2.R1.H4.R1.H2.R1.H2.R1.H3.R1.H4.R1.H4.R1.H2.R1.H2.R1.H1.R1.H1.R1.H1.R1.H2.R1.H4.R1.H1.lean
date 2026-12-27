import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (lf 286739) (lf 1026932878649893058) (lf 9445818464106941382832) (lf 286739)) (node (lf 119307280490633) (lf 132505178579145) (lf 3506485) (lf 119307280490633)) (node (lf 15503646887) (lf 53332555767837) (lf 3506557) (lf 15503646887)) (node (lf 103366241058964) (lf 62129454243941) (lf 136355548954736) (lf 103366241058964))) (node (node (lf 1433759) (lf 1035941177416278210) (lf 25502253148) (lf 1433759)) (node (lf 14832378013) (lf 1531274456545771540) (lf 3490133) (lf 14832378013)) (node (lf 7315234859) (lf 6376054815) (lf 1474612) (lf 7315234859)) (node (lf 66524279119897) (lf 136904835915977) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 10182981046451145187346) (lf 6241755205) (lf 3260675) (lf 10182981046451145187346)) (node (lf 53328528777241) (lf 122060287959190) (lf 3424613) (lf 53328528777241)) (node (lf 4228243499) (lf 6778806307) (lf 1753174) (lf 4228243499)) (node (lf 499765) (lf 7584194637) (lf 499765) (lf 499765))) (node (node (lf 10256777031044749778962) (lf 14966989007) (lf 3260687) (lf 10256777031044749778962)) (node (lf 15369281699) (lf 136904298930377) (lf 3391859) (lf 15369281699)) (node (lf 434227) (lf 61029942616135) (lf 131955623329876) (lf 434227)) (node (lf 6644392003) (lf 7449927727) (lf 6644392003) (lf 6644392003)))) (node (node (node (lf 1597587) (lf 56630687883331) (lf 203416228479026) (lf 1597587)) (node (lf 7969822190145161560200) (lf 1080987069898670284) (lf 3391803) (lf 7969822190145161560200)) (node (lf 12416508069) (lf 123709890928797) (lf 3441023) (lf 12416508069)) (node (lf 11437233557518980268054) (lf 62129454243913) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 1812111379) (lf 12101532526851584983048) (lf 25636487230) (lf 1812111379)) (node (lf 2214846491) (lf 120960776315076) (lf 3473751) (lf 2214846491)) (node (lf 7315234853) (lf 53332690051153) (lf 126455917625396) (lf 7315234853)) (node (lf 12416639129) (lf 16175145189) (lf 12416639129) (lf 12416639129))) (node (node (lf 117108525670547) (lf 14027432133) (lf 3482023) (lf 117108525670547)) (node (lf 123705863938201) (lf 136903762043093) (lf 3424615) (lf 123705863938201)) (node (lf 11879702699) (lf 59930162520133) (lf 1966192) (lf 11879702699)) (node (lf 4094074909) (lf 13429734148748914294828) (lf 4094074909) (lf 4094074909))) (node (node (lf 100615985504407) (lf 16040845519) (lf 3227927) (lf 100615985504407)) (node (lf 15369347237) (lf 6376103963) (lf 3408249) (lf 15369347237)) (node (lf 417827) (lf 13208364209916567371846) (lf 126458199326806) (lf 417827)) (node (lf 55531042021443) (lf 132507192058031) (lf 55531042021443) (lf 55531042021443)))) (node (node (node (lf 13490135177) (lf 113812943986883) (lf 206716307046456) (lf 13490135177)) (node (lf 87421711769747) (lf 712787) (lf 3162439) (lf 87421711769747)) (node (lf 828759099600830600) (lf 53332690001999) (lf 1245208) (lf 828759099600830600)) (node (lf 104465954168982) (lf 66527500738633) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 10134659219) (lf 8560262138234951729288) (lf 17249009904) (lf 10134659219)) (node (lf 6375596055) (lf 1761367) (lf 3318163) (lf 6375596055)) (node (lf 12685025453) (lf 141302345490649) (lf 109963377180726) (lf 12685025453)) (node (lf 16711622837) (lf 136905372803273) (lf 16711622837) (lf 16711622837))) (node (node (lf 117110136316053) (lf 5436465223) (lf 3195149) (lf 117110136316053)) (node (lf 2885984291) (lf 136903762043081) (lf 3285391) (lf 2885984291)) (node (lf 12819226791) (lf 13134550210374361710628) (lf 123158724870216) (lf 12819226791)) (node (lf 516143) (lf 15906676941) (lf 516143) (lf 516143))) (node (node (lf 118209782145171) (lf 62127843418185) (lf 3309861) (lf 118209782145171)) (node (lf 1368103) (lf 1810525) (lf 3506553) (lf 1368103)) (node (lf 33538661834773) (lf 128108608413863) (lf 126458870415456) (lf 33538661834773)) (node (lf 117111478853827) (lf 1974385) (lf 117111478853827) (lf 117111478853827)))) (node (node (node (lf 1679517) (lf 118211393151171) (lf 140754200363192) (lf 1679517)) (node (lf 6241361941) (lf 679955) (lf 3342673) (lf 6241361941)) (node (lf 1342097980676988962) (lf 778327) (lf 126454038577176) (lf 1342097980676988962)) (node (lf 1515577) (lf 15638257893) (lf 1515577) (lf 1515577))) (node (node (lf 46732801122323) (lf 7315497035) (lf 3187075) (lf 46732801122323)) (node (lf 14966595743) (lf 1540278906820018198) (lf 3490145) (lf 14966595743)) (node (lf 15906349229) (lf 9445746397716005126304) (lf 126456051843126) (lf 15906349229)) (node (lf 4228276251) (lf 130857723052202) (lf 4228276251) (lf 4228276251))) (node (node (lf 1237015) (lf 6375989319) (lf 3326221) (lf 1237015)) (node (lf 1351717) (lf 123709622493337) (lf 3441009) (lf 1351717)) (node (lf 16174686383) (lf 129757741613220) (lf 136352864600136) (lf 16174686383)) (node (lf 12819218590) (lf 7584211047) (lf 12819218590) (lf 12819218590))) (node (node (lf 1253401) (lf 12396716473473078771788) (lf 3211569) (lf 1253401)) (node (lf 12282290339) (lf 761933) (lf 3391869) (lf 12282290339)) (node (lf 11363464594523139899412) (lf 1071984270166769830) (lf 131956697071716) (lf 11363464594523139899412)) (node (lf 117111747322053) (lf 141303419363505) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 548883) (lf 1630279) (lf 811091) (lf 548883)) (node (lf 7969714099905612644488) (lf 132506252353737) (lf 3359031) (lf 7969714099905612644488)) (node (lf 127005875298467) (lf 6510321741) (lf 3359103) (lf 127005875298467)) (node (lf 1499191) (lf 66527500755045) (lf 1499191) (lf 1499191))) (node (node (lf 1695903) (lf 1035945575865442498) (lf 25502253116) (lf 1695903)) (node (lf 12684861589) (lf 1531270608053633044) (lf 3359063) (lf 12684861589)) (node (lf 4094042157) (lf 123710025162959) (lf 109963242962996) (lf 4094042157)) (node (lf 12416639157) (lf 16712016103) (lf 12416639157) (lf 12416639157))) (node (node (lf 99516071190675) (lf 7315497029) (lf 3326211) (lf 99516071190675)) (node (lf 1297054836638056472) (lf 118761685827734) (lf 3457381) (lf 1297054836638056472)) (node (lf 4228243495) (lf 6913024067) (lf 1835104) (lf 4228243495)) (node (lf 499757) (lf 7584194605) (lf 499757) (lf 499757))) (node (node (lf 87421443301523) (lf 13893198023) (lf 3293455) (lf 87421443301523)) (node (lf 99517413499043) (lf 123709622395033) (lf 3424627) (lf 99517413499043)) (node (lf 3557187619) (lf 61029808365639) (lf 136353669906516) (lf 3557187619)) (node (lf 13356277955) (lf 13503521126143398363182) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1597603) (lf 56630687948871) (lf 25233924200) (lf 1597603)) (node (lf 1269787) (lf 5839167571) (lf 3350935) (lf 1269787)) (node (lf 15637733541) (lf 1826911) (lf 3473791) (lf 15637733541)) (node (lf 11437260579116744491030) (lf 66527500755017) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 3422724115) (lf 12101532530700077023240) (lf 25636356158) (lf 3422724115)) (node (lf 2214846487) (lf 120960776315028) (lf 3490135) (lf 2214846487)) (node (lf 7315365933) (lf 1585320401457348688) (lf 131953475846196) (lf 7315365933)) (node (lf 16711622839) (lf 136904835899593) (lf 16711622839) (lf 16711622839))) (node (node (lf 117110136283283) (lf 15906513101) (lf 3383707) (lf 117110136283283)) (node (lf 88521290514584) (lf 119311441764505) (lf 3457383) (lf 88521290514584)) (node (lf 11879702695) (lf 59930162520101) (lf 2031736) (lf 11879702695)) (node (lf 12684984476) (lf 16175177957) (lf 12684984476) (lf 12684984476))) (node (node (lf 118208171548823) (lf 1712209) (lf 3277079) (lf 118208171548823)) (node (lf 15369412773) (lf 6241804315) (lf 3424633) (lf 15369412773)) (node (lf 1482805) (lf 13208364209916567371814) (lf 131955757547606) (lf 1482805)) (node (lf 55530505183301) (lf 16040911055) (lf 55530505183301) (lf 55530505183301)))) (node (node (node (lf 13423018121) (lf 127007083520195) (lf 141303956185305) (lf 13423018121)) (node (lf 4093878299) (lf 5839151171) (lf 3342663) (lf 4093878299)) (node (lf 1044936279761125512) (lf 6510338135) (lf 109961363914776) (lf 1044936279761125512)) (node (lf 101167352037526) (lf 66528037642313) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 84672462880915) (lf 8560262142083443769480) (lf 17249009888) (lf 84672462880915)) (node (lf 6375858207) (lf 52232641470535) (lf 3375457) (lf 6375858207)) (node (lf 15906250925) (lf 9445746397716005191888) (lf 116560447045686) (lf 15906250925)) (node (lf 136901614280857) (lf 16712081641) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 117110136348821) (lf 6376005711) (lf 3244301) (lf 117110136348821)) (node (lf 6644080675) (lf 119311441666201) (lf 3309935) (lf 6644080675)) (node (lf 16040452263) (lf 129757943210180) (lf 125357748158536) (lf 16040452263)) (node (lf 516127) (lf 15906676909) (lf 516127) (lf 516127))) (node (node (lf 118209782210711) (lf 62128917192781) (lf 3227943) (lf 118209782210711)) (node (lf 56628540137507) (lf 6510321749) (lf 3187075) (lf 56628540137507)) (node (lf 11363464596172608782372) (lf 131407143297191) (lf 131956428636256) (lf 11363464596172608782372)) (node (lf 125907571876035) (lf 13577312605488510992464) (lf 125907571876035) (lf 125907571876035)))) (node (node (node (lf 1679533) (lf 127008023044291) (lf 140754200232120) (lf 1679533)) (node (lf 6241624093) (lf 1744981) (lf 3375445) (lf 6241624093)) (node (lf 11611234467) (lf 778319) (lf 131951596797976) (lf 11611234467)) (node (lf 31339772813337) (lf 136905372803303) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 46732801155093) (lf 5436448837) (lf 3195139) (lf 46732801155093)) (node (lf 12819095703) (lf 1540282755446259734) (lf 3514795) (lf 12819095703)) (node (lf 1433647) (lf 9445746396616225063072) (lf 136351656640566) (lf 1433647)) (node (lf 1414164371881738266) (lf 1941613) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 30238650343447) (lf 7449731143) (lf 3162383) (lf 30238650343447)) (node (lf 55528894341157) (lf 136903762026697) (lf 3457393) (lf 55528894341157)) (node (lf 16174686381) (lf 1892455) (lf 117661971955796) (lf 16174686381)) (node (lf 4765294659) (lf 7584211023) (lf 4765294659) (lf 4765294659))) (node (node (lf 18143619768341) (lf 114912858317001) (lf 3375413) (lf 18143619768341)) (node (lf 15503515811) (lf 761885) (lf 3416479) (lf 15503515811)) (node (lf 103366442524836) (lf 127558852591782) (lf 136354743648356) (lf 103366442524836)) (node (lf 125908377215173) (lf 9445818464107210014928) (lf 125908377215173) (lf 125908377215173))))) (node (node (node (node (lf 141841429446674) (lf 47834058006599) (lf 811059) (lf 141841429446674)) (node (lf 7969822186296669536392) (lf 1008921229322191048) (lf 3408183) (lf 7969822186296669536392)) (node (lf 1035927981531652258) (lf 6510321693) (lf 3383707) (lf 1035927981531652258)) (node (lf 11437260579666835947558) (lf 57731273498697) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 1695919) (lf 1646665) (lf 25502122044) (lf 1695919)) (node (lf 14832345237) (lf 12544200348022960848916) (lf 3408215) (lf 14832345237)) (node (lf 7315267629) (lf 123710025162911) (lf 117659824472116) (lf 7315267629)) (node (lf 101717107974297) (lf 15638257865) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 117108257235091) (lf 7315628109) (lf 3350935) (lf 117108257235091)) (node (lf 88521357631641) (lf 123709622509781) (lf 3359079) (lf 88521357631641)) (node (lf 7449468967) (lf 6913024035) (lf 1867876) (lf 7449468967)) (node (lf 499741) (lf 7315693645) (lf 499741) (lf 499741))) (node (node (lf 100615582834835) (lf 14966972615) (lf 3326223) (lf 100615582834835)) (node (lf 125906229436579) (lf 136904298930329) (lf 3252619) (lf 125906229436579)) (node (lf 3557187603) (lf 61029808365607) (lf 123159664394326) (lf 3557187603)) (node (lf 13624729795) (lf 16175194343) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 13020446866) (lf 12027664488512367419458) (lf 206716307046456) (lf 13020446866)) (node (lf 237595) (lf 696403) (lf 3178821) (lf 237595)) (node (lf 12416589991) (lf 6510338135) (lf 3506559) (lf 12416589991)) (node (lf 105015642742935) (lf 66528037642341) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 5570207763) (lf 128106595147973) (lf 210014103650366) (lf 5570207763)) (node (lf 4228112411) (lf 118761551593620) (lf 3359067) (lf 4228112411)) (node (lf 11879686315) (lf 1585320401457348640) (lf 136351522422836) (lf 11879686315)) (node (lf 136901614297241) (lf 16712016101) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 99516339658901) (lf 15906480325) (lf 3178761) (lf 99516339658901)) (node (lf 123156108132508) (lf 136904298930391) (lf 3309933) (lf 123156108132508)) (node (lf 12819243183) (lf 13134568226422340206660) (lf 116561655005256) (lf 12819243183)) (node (lf 1564735) (lf 16175177933) (lf 1564735) (lf 1564735))) (node (node (lf 118209782161559) (lf 53331750412361) (lf 3277089) (lf 118209782161559)) (node (lf 125906229502117) (lf 1558297154291384394) (lf 3449251) (lf 125906229502117)) (node (lf 31339638579237) (lf 13208337187768711561254) (lf 136353804124246) (lf 31339638579237)) (node (lf 55531042054213) (lf 16040911023) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 147339658756124) (lf 127007486189767) (lf 141303956185273) (lf 147339658756124)) (node (lf 4093911069) (lf 5839151123) (lf 3457353) (lf 4093911069)) (node (lf 1044936280432230536) (lf 6510338127) (lf 123155503644696) (lf 1044936280432230536)) (node (lf 855785096552431766) (lf 132506789404901) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1220629) (lf 8560262142083443753096) (lf 17248944352) (lf 1220629)) (node (lf 10805829783) (lf 1540282755446358086) (lf 3408225) (lf 10805829783)) (node (lf 12684992677) (lf 8302034753247350751392) (lf 117659958689846) (lf 12684992677)) (node (lf 16711622809) (lf 16175145161) (lf 16711622809) (lf 16711622809))) (node (node (lf 810733705035423890) (lf 7449747535) (lf 3260685) (lf 810733705035423890)) (node (lf 11476983971) (lf 136903762043033) (lf 3375473) (lf 11476983971)) (node (lf 16040583343) (lf 129757943210148) (lf 126457259802696) (lf 16040583343)) (node (lf 4228309039) (lf 132507057823917) (lf 4228309039) (lf 4228309039))) (node (node (lf 819742003801809042) (lf 62128917192777) (lf 3195179) (lf 819742003801809042)) (node (lf 56628540203047) (lf 794717) (lf 3219847) (lf 56628540203047)) (node (lf 11363464596172608782356) (lf 130857454854342) (lf 136354475212896) (lf 11363464596172608782356)) (node (lf 117111747289283) (lf 13577312605488510992432) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 13691617436) (lf 127008023109831) (lf 136904768684216) (lf 13691617436)) (node (lf 10805813397) (lf 51132995624981) (lf 3391829) (lf 10805813397)) (node (lf 95669055742114) (lf 778271) (lf 136349643374616) (lf 95669055742114)) (node (lf 66524279136309) (lf 132506789404873) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 46732801187861) (lf 6241787981) (lf 3219847) (lf 46732801187861)) (node (lf 14966579351) (lf 122609976533143) (lf 3375461) (lf 14966579351)) (node (lf 3288719399) (lf 6913040483) (lf 1638472) (lf 3288719399)) (node (lf 1414163271698956314) (lf 7584194661) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 47832447000599) (lf 7449862223) (lf 3211535) (lf 47832447000599)) (node (lf 1315106069726666786) (lf 119311307448473) (lf 3482023) (lf 1315106069726666786)) (node (lf 131953275027628) (lf 57731273482311) (lf 123159530176596) (lf 131953275027628)) (node (lf 5033730115) (lf 7584210991) (lf 5033730115) (lf 5033730115))) (node (node (lf 31337759301653) (lf 123709085573321) (lf 3391797) (lf 31337759301653)) (node (lf 12282355879) (lf 53332555767885) (lf 3441021) (lf 12282355879)) (node (lf 103366442524820) (lf 130857387475110) (lf 131956831289446) (lf 103366442524820)) (node (lf 125908377247941) (lf 9445818464107210014896) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1335443) (lf 56630687899719) (lf 679987) (lf 1335443)) (node (lf 7969822190145161576584) (lf 1080978823360118984) (lf 3424567) (lf 7969822190145161576584)) (node (lf 11879637157) (lf 123709890928845) (lf 3408255) (lf 11879637157)) (node (lf 11437260579666835947542) (lf 66528037642343) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 13825851550) (lf 44535120453701) (lf 25636487262) (lf 13825851550)) (node (lf 14832607389) (lf 1531274456545656852) (lf 3424599) (lf 14832607389)) (node (lf 4094009381) (lf 1843297) (lf 125356405981236) (lf 4094009381)) (node (lf 136901614297269) (lf 136905372803301) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 99516339626131) (lf 13758980293) (lf 3449251) (lf 99516339626131)) (node (lf 123705863954585) (lf 119311441764553) (lf 3408231) (lf 123705863954585)) (node (lf 7449600047) (lf 1876069) (lf 1884262) (lf 7449600047)) (node (lf 4094074925) (lf 7315693613) (lf 4094074925) (lf 4094074925))) (node (node (lf 118207768879251) (lf 16040714439) (lf 3277077) (lf 118207768879251)) (node (lf 12148121765) (lf 136903761928345) (lf 3375481) (lf 12148121765)) (node (lf 450611) (lf 61029808136231) (lf 125358687682646) (lf 450611)) (node (lf 1613893) (lf 132507192058063) (lf 1613893) (lf 1613893)))) (node (node (node (lf 17716936713) (lf 12027736546106405347394) (lf 25233924152) (lf 17716936713)) (node (lf 221203) (lf 5704933395) (lf 3342661) (lf 221203)) (node (lf 15637717129) (lf 794719) (lf 98966247473176) (lf 15637717129)) (node (lf 104465954168998) (lf 62129454227529) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 5570224147) (lf 8560226109437932765320) (lf 141303956250849) (lf 5570224147)) (node (lf 4228112407) (lf 120960574849172) (lf 3391835) (lf 4228112407)) (node (lf 11879686309) (lf 141302345490653) (lf 1490998) (lf 11879686309)) (node (lf 12416622745) (lf 15638241481) (lf 12416622745) (lf 12416622745))) (node (node (lf 117108525703317) (lf 15906611405) (lf 3178765) (lf 117108525703317)) (node (lf 123156108132504) (lf 123709622509721) (lf 3342701) (lf 123156108132504)) (node (lf 11745452199) (lf 13134568226422340206628) (lf 117661166649416) (lf 11745452199)) (node (lf 516151) (lf 16175177901) (lf 516151) (lf 516151))) (node (node (lf 118208171532435) (lf 53331750395977) (lf 3227941) (lf 118208171532435)) (node (lf 1026919682631049378) (lf 1558297154291384346) (lf 3473785) (lf 1026919682631049378)) (node (lf 31339638579221) (lf 13208364209916567142438) (lf 125359358771296) (lf 31339638579221)) (node (lf 11953940561512800755778) (lf 1080995317645164718) (lf 11953940561512800755778) (lf 11953940561512800755778)))) (node (node (node (lf 1417373) (lf 127008023060679) (lf 140754200363224) (lf 1417373)) (node (lf 4093878293) (lf 680003) (lf 3178833) (lf 4093878293)) (node (lf 1044936280432214152) (lf 6510338079) (lf 125354526933016) (lf 1044936280432214152)) (node (lf 104465886920854) (lf 136904835916005) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 29138736029715) (lf 113263389532354) (lf 3162371) (lf 29138736029715)) (node (lf 12819112095) (lf 1540282755446358038) (lf 3440993) (lf 12819112095)) (node (lf 15906218149) (lf 9445746397716005191840) (lf 125356540198966) (lf 15906218149)) (node (lf 4228358171) (lf 16712016073) (lf 4228358171) (lf 4228358171))) (node (node (lf 954848893111279762) (lf 7449731147) (lf 3293453) (lf 954848893111279762)) (node (lf 93469629776035) (lf 136904298930389) (lf 3408241) (lf 93469629776035)) (node (lf 167129056133164) (lf 127558718357668) (lf 131954818023496) (lf 167129056133164)) (node (lf 4228309023) (lf 1957999) (lf 4228309023) (lf 4228309023))) (node (node (lf 963857191877664914) (lf 12396644407632502292552) (lf 3309867) (lf 963857191877664914)) (node (lf 1324087980348203042) (lf 761941) (lf 3375485) (lf 1324087980348203042)) (node (lf 11363446580124630417428) (lf 130857454854310) (lf 126459138850916) (lf 11363446580124630417428)) (node (lf 125908377182403) (lf 13577312605488242360368) (lf 125908377182403) (lf 125908377182403)))) (node (node (node (lf 148439304618014) (lf 963883583378350274) (lf 1153058409375531192) (lf 148439304618014)) (node (lf 12684894365) (lf 1531274456545771588) (lf 3424597) (lf 12684894365)) (node (lf 3020251173) (lf 6376054863) (lf 100067638165556) (lf 3020251173)) (node (lf 66524279136281) (lf 16175145191) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10182836931263069331474) (lf 7315529805) (lf 3227907) (lf 10182836931263069331474)) (node (lf 14966841503) (lf 122060287959238) (lf 3391845) (lf 14966841503)) (node (lf 4228259887) (lf 6778806339) (lf 1736788) (lf 4228259887)) (node (lf 1548349) (lf 62129722662957) (lf 1548349) (lf 1548349))) (node (node (lf 10256632915856673923090) (lf 14027448519) (lf 3244303) (lf 10256632915856673923090)) (node (lf 12148056227) (lf 136903762026649) (lf 3359091) (lf 12148056227)) (node (lf 3691421747) (lf 57731273482279) (lf 126458065109076) (lf 3691421747)) (node (lf 6644359235) (lf 7449927759) (lf 6644359235) (lf 6644359235))) (node (node (lf 119307280507029) (lf 132505178595529) (lf 3424565) (lf 119307280507029)) (node (lf 15503581351) (lf 6510321749) (lf 3473789) (lf 15503581351)) (node (lf 101167217803412) (lf 1908841) (lf 136354877866086) (lf 101167217803412)) (node (lf 954875284611965122) (lf 8892402629997261095088) (lf 954875284611965122) (lf 954875284611965122))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19860e981d10b29094e0b38660847f10ac0e881d3084a10841958253038608fc22e467980b20b02174c4e909ce12242df81bb05d210aa050c0a1011104660a0811884df0c0c137411f81a2047c08c459f83f60aa218ac1f705510a3e147859e84b70c7c12d4253862a094a33bc52b07b214a233ac39d0bcd18761a0833f08750476189867081ab035408e45cb890a141c0c3842b00b2172a234c2d30c3901860c384b108d20182129c253065519ce1ec8546854f00ec153467185160ada337c3e506e919b6318851a85330a6421f466b80da0b02137c26f065519a6036819083bf0a2c284850d093e129c0ef84088b3b0f642ce86308ccf079c06c83568ccb16e4213466380760bcc1504661839e061a32fc507084d19761cb83748cb7074c0e8845c8cb301ec196448d835a106a0efc4b9056a077c195425183de001424741df83be0944150829f0072089c11d848c89230584257448d83de12342488437068a083a234c46908bd17c626f8575895e141a236c44308d9141618783190ac913ee0b3818489eb0bd42ba44ed80ba0aea272c2650445138e0e7852e89c314bc26fc1cf0855029615680a505511346038819089770b6c1d0c3a10839122e1d5841c82930e042f8412d829204b200ac48b00290016245800488871344221444189a2110221fc4e5087d11be272846e88d31394234447589ea11d2204c4ed081112be27d84e0895b13ec257448989f6122222ac50508a912ae28284ac88b312ec255440989c6102222ac4df0811005622c801488a7114c00a444388aa0052002c443000911062208004887f10fc00245af870216ba235c33d08d504b6096815c8caf08741be44f9844e0fca1e7c3cf081d11fe008808888b713b423f43cf89f213a21e6c3cd079e007200fc45b003d072618281c9084912c60a38145030911e60eb8317862e10aa22bc0150962115a21ec5d3094910ee21d800482af055c00a843d08f1195617a842089f313ec27c84228b7b16f4205463b875a1062262c63b098918ce1db863289e708440f98230892313cc24845978202063a0cbc5970a5d040e08181968ca70e2c103840b0c520aea327c4fd096e0c1432784248c9b101432684288497092c142465187661892270c4e1081118ae14685a28c030b24155445b89e6116a235c3690c020d32230c4090c560ad202fc01f00be1184268846a82e705840b945f3877a07b421085f3053d127e276849e898313b4260464d8c9a142a2d7c3bd0be216bc210464f812a0cb2326c4cb06d10a9e0f682a68c970e3420544dd81f60dda26dc4dd09b51926205860f053d191e1ec82070c8b1814213445f88be007a321c207057118be3178186897312ec25c464180b20aea31fc1c1084918f61ec84268b5f16bc27b463b8a0a135231cc4210c0e109a31bc3d9070e1864213463589ce102a319c2d1083905de01d81768c6309d4195462f8a12121e2768486899313b4264462d80da021a315c4a509f613822d0c28b040e07b415a85a1053d18a630184e68947017415b444b8936017422584a3056d189e145829e8c4b06c420c459185160a82208c3830812164420846238626109a310c1a702f5134e1c1840a887713d421d445d88ba007a227c44f002910e6145803b054110de21c843688c7081c15a43e3803e0f8c23184b109a5187e08081148c2f087430b461d842e0b0a30dc0eb02fd186628484470815125626e84948c2f0f9c1ba461587760d4a309c20306f918460e785e88c1f1714274460d80220212305c0f106ed182621086078b7e13da302c5b90569129e27684a68c07141425145038a06109a300c5af097917fe07583a906a91196103836884ab03ac1d483cb06a9094e1298254888b007c22284648bbf07342ef449d893a13ec25a45fd83c608822fdc3ad083917e61db841c8bef0f7c21345f583f60d4a2c9c59308fd17ce2c9849e8be30f6419e83688bdf0cf41b645ed867a0f641c0836a8bd704041bb45e9862610aa2f3c21706e9128608084a08b3b109c2df84b282a3054401345038b3a140a12ac255084d11f627d847c89d70b4427544bf89f612fa2e0c58b07b21702275c3b7082d111e22384ea8bcb0edc2e1425d8856097421445e3877a0e041a745e187b6109a2efc1ab032117760d5841a8bb707f400e45d9834e06422ebc411084a175627485d389f613e22e8c1010325173e164841688f7166423d45cd861e10aa2e5c30b0581120e241844b0b93139c20745c789d2103a250c1a30325120625084bb0901171627d849c8b8706c420e45c18852139c2dfc5050a0516f62d784e688e71394239425b856a096c21345bb85b6105a2dcc4a709da14222dbc1a7032516d61cd85b3885e105a2d8c161038205ca2d7c50509890d3e19e834e8b5b0b2416043d586ae0d5412683d5003916ae1ab8355049a07fa2d4c26702aa009a2d3c4bf09f613a2265c4dd0995130e01a82a08893112426145a580ba061a2d1c1ed053d16862ce84a28b3f00e4150459d8896126a22ec45d08a3005421ec43d08a110de21b80048b37001400a843709e6113a2ccc5050905165e0e7842881eb03cc07a8005003e10ec27a845c8b2b117400f4593888e13f22c8c4df0a0a139a2c7c40b070e15222c6c06d0585162e1c3840c8b130e1c20545878b0a03ac0cc817b0b0b14bc2c1c19d0a41) (ReplayFast.packedGroup 6 0x1b460e0852084330b1416082bf004e01c410c800c8d9f078c10f46cd835e05f2365c5850a95006e00c801b03951b1e0e9840c8d8b10ac21486c507b21b1a364c02500460762151c2a308151b1e2b883130ad11b162b583130ae5186630c842a8d87183421046c1851a0a7a07dc0df01f51afe1d486b28d7b03842d542cb859610fa052c39906ed015615680a500a90abe07e819480ff0abc03f82a886630cc419782a88d7701a40ca46b984360032347c21b06f90fa61f683eb004d0f9e1f383e9004d11be23784528b53068c2cb43db843a009a19dc115022604bc0ae4333834616a218dc01d03fa0aa216cc2d9049e0aaa17cc15907fd0ae614582b908150ba61db82db053306ac20e4139834604e20e9c511033f067c297413d867604f419941d189d2174c0e0816105d218fa0e1c4e909ce174c2df81d105f2070c1ed831b084d070e0e981c30d1e007c14c42f989ce16fc0e884e90ba6070c215825d063a007c2ca82f905311ade214825d07c51ad61ce83e7042a0de21a6c33d07060d32316c1a90c591ace075824c814f04d405381ca87a7064c1bd83d306ed167e1608263806201d2127c3070612007211bc1fb0b3e0d4c1ab80a5049e04dc00e41e584c6079411b46b1801201da357c09d01951ab61ca837680df01bc006418b839e059c0c5406380c60032295c09b0a5503ee07d81128d570b3415f46a98b7e12ac215842705da051c12b83e28d4f059c28f460d85ea0bdc2ae45a981fa063a067c0cd019e027430643d3817616a20a9c153004d01ce03982c084db05841e9414f87d209b206ac14f01a9097e118825f04691a0e0d686828d4b0c3c17a832a8d47171431346a1839a016418982bb0b7217a234fc00700a91a760e081d68cff0eb433f469380a21a060d7817e88470704211467f85be18a60da841c86d70a2c2f9420b81f2063a0abc20b02ad06260af818882870f84214814306d5187616f85908c2b06a40c8436b867a0daa307c3b504650be617d82f908a117ae21580af056d0cfe19f81ee84b7180c2df825a8b4f1424283849f0ba617ac14f43518816169c1a844398872102a2f6c2f70841142e265850b0c4515d61488575096117ae0f38615084116be1f0836f09f3050c214443f80a20aaa106c233041a08d21e0c3b30356106202bc00900ad04e60bf817b014604e2126c17f02f60d541ab80a3049a04e609c801c85fb0e8c2e14299884210941e081c5089d0a5e16482a884df0a5c14c4169895a0bb4349842b04ae02b4014814708be165421f861d02d212ba136c39f01ff03fc1bb409584de0cac196826d012a1172139c27305fa13e20edc1db0cfd164e18c842689ff04c40ae44f986260caa263c3b1098d0a8e30782a289b30ecc2d944d78b2616c226ac3e5073e17aa263c2e1082d1316148831908c5130617d8424897b0c74215444d85220c6415b400f889a003a258c31908550c36148830d056d125e0a6815c8903068c0bf446b85ee1092225c28d05ee0a82224c2ff0c7d096612c8368840b0c7c10282b4887318a4231443787461072209c28d08720c6422543f5859a0b020ebc6810845061e0eb8187016210aa1e1c2410841071e0e383c280b7075c02d8186857318a415c43d3851a00ec24043d188aa139a18bc1d3062d037618f80dc83ab07542588428867f174c19f842086830f9433a433f8b8a12bc1a4829e86730cfc1a084368653044c08b814b02b90c4619c8413066909de0448085016a0332138c2c5055508f61e983d10039089e028817c830306fc0c04223851a198a106c1e30445055e18884ec827f03ac1aa413d8172032a093c0eb07a60f440bd817f01460072059c1c7078e108a04dc3bd067a0e041ec813d085204fc059836908d616bc26384c9048212fc2e984d9069e108c1fa809b024e055a059c3d9027a10a409f842707020cf41de80b309b2135c26085d3069e0d3421084230482026c09382268247069c0c740b387b204f42138259024610a409f80b307020cf41de83f3003e111424b8493041a0d3422484ff084208f41948276841b09640ed823b041a0c4c13b413d87b20e0419e83bd0a12141c28584c10992174c26d834f069a17b4210842307ea049c120813d0136055a091c3d907020cf41de8123084e142428584c109b613e41a641eb85920afa091c12307b20e0419e83bd09b2135c26a84c10ba616fc1a7834d0842108c214812703d6026c09f822788a21a72091c3d907020cf41de83f307ea09c4113834d097a11242df84ff08521084211813f0d3a026c0918450827f0f641c083bd028604fc2f684c507e912060e082f702ea1204150469d84b202cc2ca469b875e00441184699863617da34bc3e506ed1a5616182650bf91a4e14682ee8c8b00c402a40dd87b6081432240d381a60372348c3930815133622b84cc8d1f0be417d865a8d1b18041568307045b08b4345c1e304010f761928323004d07460e883dd08511a2604e833a8d0f0b3c335459187361072182c305038a10920e1c1c307870f0c211407b894e127c338807b0b211966284850d093e129c25c85910cb219c2342c1c308451a0e173848a8b27164c31f46818b2605d233fc2930569133626683c88cfb0214043809d019919ee14582b487430b9c1d0446d87960d4a061c301007a1642055c32d065602ac061827308d9)) (q (ReplayFast.packedGroup 6 0xb642a180eb0a8a066411381bf007e0bd429e84250baa1012072c53f01ca00fc146847b0a7a102c32484e903da174c0c5403f8a5e074c07284e30816139c0e185bf0a9212c4079803f0a810396297858503a606641bf80e50dce15141c8838d0a7a152401f8541063a059c1634365896216e4226431d880619bc27182030632181425842c7807e15042718574831711ac2a281bf0b0d03ce2a386990852173421584b107c2150c185831d0a82117c16782c100b218d40b3859903160d94079826f08a904660468547071614bc20684e70b7e166427185cd085612c42a1830b0a820b3c33c8252811b151c1c581d30d8e13a427784e70ba6122426585bf0b320b1c2a2823b0286138c2a386990a5e10ac18e801f0b2a059c2228303089e11d407981c5011a0462163c38b09c61704206854903a20f2c2ff8520819f0a441468541058e14fa05cc0110cd601b431680b9019d10161c8840a830b101427084e30a5e0614284441183560eb430543c9884e051c21543c1875e17d21cdc631093a18aa1c4c3bd0ca90576099815c867f0cf420842898506183a121c4f109a505c622683190cc905a621783c08217106c20e83b3086903961bf854707060e2c2a280e50a7902f615e80bd02a5025e0b48426807f11a433a806b07cd00ae0d585fa8007174c2e2828d08d6108414f812b012e090c2278443002a119c24784cf0512000c01f8171021612ba001c00300560cfa144c5c5051a0a7c12181ed079108fe1ec8389047e0c4c201864684d30c641488646847f142c232407b836213ec03d830f0a8501ee144853f09f6150c357807b0936171424f85bf096a13f4327823e80f701ec2a085390d5e164416886c10a8a07b429e407b873614e4357828900f609a433782030a7a151429f867b03da030635184a480f713ec2a186af05121064288852f0a7e12cc19680c100f613f4284823e89771ad401344b3896616fc2f481cd0b2d10660c186f2851313ec2a1839b0b22106430e82c90ad212ec00982890a5d1bce14885110a5e1a542514569873615a2357c4fb06f30bd42a142898a221504189805d0c22142424384a7031613b4078820305120de234ac4a70a12137a0c2c487030917f618985e90b7219ea27dc39b085e1892249c291051a156a23dc2f70a7d111627184fa87eb0c941fa41758766170a087c0310bfa008c1314055888a0c2c2d68059021e1b8c1788601006a015423d8174821f043c27e44458592111401a82ab05e2163a222c4e10a12116c0bac6a70a4207040ba410f890e0156129852e80630b2434a85ac80130ab402a8031001216b435782c282170ce41e4409d87461062044c1ad00a20b7c349841d0216043c0c7809d01110ad61d18568813b02dc04e420f85e61b0202fc44509260a2c33882b500be000c10746f183e608ba36dc3af0dcd182e2cb810107a5181e0da84368b1f138430386e28b031424223858e827f0e6409f41858c1606121c7c38f0b0215e41c88556871f1b6c1c785588bdf132c2f746db871a1b6a072c01101c90f561ea80e900391bbe1b5853c8ddb0e8c07f46e58dca15821c9c15b0aaa0e4c2be46eb835200440ac46e980220832149c34305250ffe07885ee82b70e1c1c58556826f056c08b813707fd1b9e0d786b28db70e4c2a9438f871e15ea36cc6310a4519a616d85e48b770eac2dd40ff87da03fa2b4c10103560e861e9859684d306cc1d0409d813a0332132c26504d20dd228dc3bd0a890dee172852a82a70dec0a98374883f10bc1d9841e878b0f142b445178a32146c04d8516880310042a3452b836a17ea293c5290a56149a0a8c06d035a0544334415982b203f408a43f987661232153c2a70a890a261fc8114846308cc118824905111a761db848c8d0b0eb40d880e48bf306ac2fc463b835618ea0a8c1510325197e2408622802f005c07683d484a3058c1284301874e11b2060c30101820cb2173c2e70c530edc31443c5878a159a2f8c3ad0b8514e60d88461875a1aca200c6db0a890ff60b385f0877f0ebc35940e581d603941a7c1170226052c08242af83520aba125c40104960ff2149c2930412118206dc3bf01b60d3a0b4c28d02d1050e1c181428987058434e449982c21b621fbc029023109361fb853882f703ac0bd40e581ca093220fc2e5036a107a065c4350c4902d605a80ca8923066c288409f8ade027c2b8448d85aa18a20bec4c302f90a9e29e82a70a2112061ec857888ff0b942464075801201d20bbc53f0a4205dc288433581d61202064c0c9066902de05b80bb010d10fe2a28421077a1522033c067001902ae0558670826b124432f4131826a04c408843c785c606bc02680c908fd027e04d8572813b027404f817c878b026c2b543c385ba10fa1a6c20709d90c0e1e3868484f302cc227423b8ba612fc1e283c3069908ae18183c5084104e609c801b02f5049e075812706b10196032800c8453111424c8229045608ec13c46098c1210a2372c55d04ea1532371c6d108491b8633984268d5f099411043378d5e0cda339c6730a9105ee0d1817a87ef15a42518518824b0fdc09283f2823306f408c81ba8dbf14c423185388abf157c2ad84630a990f461e8840a8dbb039c0bd46db8136152236cc1c103791b5e018800c8d4f058435345378a6e067429346d58176009a369c1a502fd) (q (ReplayFast.packedGroup 6 0x34c0b9803f01c612240b580010af6133429b812109aa06f42bb8029068a0d0c220846708d60102000c5d30382109404c8423048a12240b080b30886115c233847705ee0002069c549007f038c244847d0ba607040b08423084a071c1dd8245077a00fc14d82fb01a605cc0bc803508a2110c22b846708ee00040d0807d0af613d41e0818b0ab215b414880dd0cc20d92069c4890ba607040e384250846091417d845708ee047c175847102c2034c257403f8ba607040718425084609140e3848908fa058423582fb007e110c22b845308ce11dc068817302f2068400040d18ba6070421282fb08460914244816101a2057208fc1c102c206ec24c8141023d05760ae84ae83170bc4138803e81a30bac13780d109310576094846f01a5056e1d9825281c7038c0ae818b05ae11f42e9854908460ef41dd854502b606642fd40e382ba062c07181db0a89038e0c5815d01c6151c0b0833d095e10bc1d985cf052215020edc2d70479062e2e981c106f210920aec5d308f618fa0adc5b101b208da069c34b01a504f617d85d6825b0ef42f6409f861e027a087c50d09721424253849f0c4e09cc0ed828f04a2077a03bc06f00ed0416240857681af10d42dd4073853e079c03940c1818219ea05ac54f0ab617cc2b3407585e6062a039c39706a500c60ad843880430e9430f4001808200041fb4019840e14f2005c1f706b1002611382cd0016002400c832f060e0c242d681eb0c8a1a2c15640198016089c14b82710042078c10080190d3e1b5c01883f50dda0f6a010c22704e20b3435582c3064a098c13b82988013089c16680090d560b0c19280730042098c15e4073859a1772004c2cd0836173c03981ab001101ce166868c8013173c11380090746043a004c2cd0b9e002c11383a30011002e166800b0362106a010c2cd0d560b0c192826300ea0804156400b859a04f4113801300161aac1618323064a0cbc198802704e2098c0d380fd0666053408880e701be00740fa807080170b342e182cd044e004c20a80b506620ab4154824f001601cc36e813101fa03e410c400b860e0794166824f082a004c2cf80230042035c11080e70016041408883ef02ba04b41dc40d784360dc406b800c816b089c11681e3060e092405a83230746088205ac2cd027a16b405a8310844f089c246827787461002113c2cd0a5505560aa86d480070bdc00141a5835e09da039c32500e505161b6814506d102160d28226808b011404242bd860e180208cc1a9055501ae16182bf00d60462155c06d0ba10a9619085ea84b317dc1ef8258850f0b3c2c640af815e10aa071c2d70b69035e12780e301ad001e05d800684eb0c7c2f04261885e131a08dc2cd0055035e08d80d6847b0e9c2d941758356042a02ac2c907f205d418d8054846f0eb41aa4143850e008c130833681db08ec0a1845c80071714001844a817306a416980b881b708f4076407780ee00ca048c00b0651012e1c080da801b012c006407781220032038c07100190116022800c8087010c0064007800e01da0c2c3cb077605440c285490a8e0f642a0847b063218e20c2c3bb0796054411b860d0842140425c84350a9213ac0c28543058e14f211bc3bb07960544166802b09c608da0a8c3ad0a7208f41e5819102a212341648009005600c41af830904e2043c131832503d5054633f81910a7208f41e583bb04ea0c2416b82ab005600d418d84c302a20a44292427583220f2c1dd82750afa155c2b58573098a10f432a42758a0a0a9417a865509ee14042df84b9065609d431e8554854b15c42a882690ac905462a083190dc214242538150849b199c15241038a261454081866c846f19cc23d8608835b00d402c808483230eac11b4151849a1b7c15b846300ba144a024c3090091040e1878514819b0144369404f8322021c04280b7009e033205fc1ad05aa19ac2c680bf09a2040a05fc2d50b1a087433580bf02a1040e35c82bd020509de028827683db0b6c0f6435f886a173a18dc31b0a5d032e16f860680f701ec1d180ca868306ac21b433f84360dd2163c54705e60b1a194c3ad0d790c761d984168637124429043158a3215c43318528826717bc254403380660032050c1b101d604fc08b81330629013602680a0862b03ac19442c7861e1672144c3ad0c49011e023800c84cb04041cf83a084bb06a435d425385ae16ca11bc2db046d07b620e841b076210d20e8c3eb0cad026e2ab8553013615520cbc57d0aaa0e6c2bb418b8aae18ac2bc415387b2164a024c2d702a60aac18a8049001906162ae86e50d4905c610d80bd857e0c8c16180bd057d054e127831a81db0d541a980ed0bb504f60298309055504661328152819f0e64359408d861e15ba03cc3ed004d01860b8856c807f0bdc2b1402f807e103c01781c30a9100be01f852f005e14f408c806107ca1114078818a805f04f42a0802f0682151a017c52f02ce00bc01f8079067e151203cc4e3079606142ff81d10a41018601f8482805f101c09e8541007e14bc271818509ce16fc2cc819709be09742228253030e0f5c18580f100b200bc03082c100f2033c29e808d03170e7c1bb4185807e103a09ec319052200fc29784e107fa14242438447088a10341af837f0a8e0f940c240f385c6004414440e58d1204f201fc58503a60394028869301ce) (ReplayFast.packedGroup 6 0x151c00a853f005214f402f82c90a0a150410380e3094a141c15d84e1085601642ef405f805205d42a1816b05ea0c3c2c7403d8a92005429f85470052150c200843501ae14f411f80d30a8100a601d82d709b210041d68151005100ee29f8015802a01cc166806100ea13f424f8545007a017c01d828d05ee0bf42d1809a80eb0bdc02f8061087d01ce0398061007a0a6c24982f7011602d2039c05f0a91018602f803b007a0a6c040405f8076005421786508093031c03480868077005402f816900c2017c02482b50a2e149c17b803b0896127c27e863e80c3017c024803d002a0b9423f842f0a92089c1a0809b078a0bdc13480e880bf0054030842f00be005420f8061802a01242908061044e0b9407181b50a0e10dc06e84e080c3152401e829b00fa0bdc27e849f054d017e18e82cd00bd0126030807300ea0054166823d044e0c6c1d682f7030a0d5437186a709c6036426b85d30091018600a8075059a0a6c2fd803d01220eb40b880bd00c20dcc03c806f07e901d6039801506f6017a039c0150236005401e863b085e1524208853d0a8209a42a34061872e029432e810900c100f600a82e10bca0bdc3718015053600f41d582e10bca0bdc1738521051a122c0cc84fd093e116c039815f0a2205dc01d824c80e7005417085f90a5d017e290851105ee1504209852e807b0054130803c8093172c28f403d802a0b842f28521002a0b842f286d10c5214442a48161007610042a28341077a0c6c0eb4015807a0fc42a182ff051a0c3c00a85bf095610ac21383c9062e0bb41778257011e06e42ca845503c21aa41a2843a802b00542a182ff093613dc21286e3037e069c0be403d802a150c0398505007a01d4024808d0a8600540398505007a01d4024829b09260bfc2138677089213f4280849f0972152431883d90aaa1a0c18a40498536124c0c18527078a012411280930792112427e84f7093e129c12d854904460a940a9805e81270bfc28385d30a9204b4087408d853601cc249854305fe0eb42d34075802a06ac21a809c807b005401e83a3013100f600a81a708c201cc282854305fe0f1402482e70a2e19642a183c50536124c282801505fe1b1431181cd0bb2016408e803d0209012617f809b0092065c2d0865e80e700542a1829b05fe01cc0d38075061e18cc040809b032e16742a44075856a0052039c0150a860bfc0d5863300e601d415a830f011a15542ab85230a260f642818222811b150c187828d05fe152431884b7093e167418a4075802a150c17f80bf0a920b54096852b0aa602342ce857680e7140425c8073017e152416a852b0136027c31840738a0212e427e849f0a92040c18782230db100562a182ff00e6141c2e98421061e0a3425682ed0472109409582ef0126143425c8095068e02a40ee8015091e01d40f740a980e6142424f820f0a8501ce2a1830f051a025417f80a900e60a7c0f383010dc101ce2a180e5012a02a414682ff015a0eec03940ad861e10ac14682ff0caa13dc28084ab09720bbc05684df06b60c3c14685310c621aa2054c30f051a0bfc24d849f095613f4059842480eb18c4068404985fe1424283850d093e174c25c80750c62012204ac0e50a8603bc17f828d061e151429e862b0936171424f84ab096a13f4177832d08421094054812b07920252077c2ff0a0e174c21284210256143425c84ad0a12127c146830f05da0bbc11c809301de18ac29e40ef8aa618c426640e581ca150c0718507061e1382072c5210a860c3c17383b70b860b44288852f023e1502050c0e50492050a04bc2cd0d560b0c18580590c5e10b201ec4a5094e17142848627054207a404b400783560ac400380f7022603bc2db86a1024500e601c803d0b35013600881af009a0692022c21504fe08ca00ec0110352028400e825f03e203dc07c8065008903de089812f022902860fc827b0469020604880eb0be2028400980810d01028607583ad0362044c08b814b014213fc310834e8107117c23980f680c7031c0318082805b0e54016413180a206bc30d41298d0a0ea40d186b2824303e4098406780ce0b0208fc05d0d2a0c32074c36b0aed039e19e857481bb0c641e240078326001c0c7407983a201e2035c3a5042e0b4c03540d3875a173a068c2f50caa109417682ef025608e404984cc81670bbc0db842a813304042d481a307a5022e377854480fb11ec28d842080c30d5c0f185aa80930e242a940418592042a01fc0010b8d00de0d183be8067014434980e705b100b61e5846d07ca0ee412381e50cdd00a61a9835503fa038407480490039000600085d3084604a40e08425048a0bec0688452800311f40b081c102f200fc2e98423084a091404c8001068e13340e085d3084a0bdc23e8161038205e424485d3084604840de808b00020eec069803502e600a40ce81a10a5e14fc1d4835506a603840fb803300ca1442014c0e30a95000623e8161038205e42e9842501320bc4211824501a600d40b980e30912000414e802d005201040d0819b00fa15ec2b1853b016613542bf82eb0376196c1ef84f504e20182014c5d303821094211824509120584233844302420bac0de400188fa05840e081790ba6109404c8423048a05cc07184af0002068401b857b067209e2000c161095e174c211847d038205e42128099048a)))) (q (q (ReplayFast.packedGroup 6 0x125426585bf0c06007c2018259028a003c19080af0ca5007e1c584630c86081405885af001d0066101828701e600642a040058a42068428880010a8e001c00a80050a7a007c1018207050e150200fc521034214440038015003e008e02f8540803f148400a80070b0606840008547000a14f401c813b0a920e1c20584ef09ce132c3018023005e190c058801e807315241c385110082150420584ef09ce132c2df8603004600bc321831f01620f64232836f068a13e4041402388060f641b440058a4206842888007000200540cc8005004600e42a0804187ba1a1a01cc2e30022012401385470a920e1c02081e7052200e40fd853f057206b4151404184fa08d41d780398a8e15142a483870b7a0522002c007002a14840d0851105c600042a3854904060a1c2a08039000a1a6c2004039856618da002c00503f615140f385490002151c19e83870a420d440b683d0800b00042a38007002a14840d0851104060a1c2a0820905c600442a483870a7e102c14584e909de171426d8005067a0d8c1a28545075e1a6c11981e704d60a7c15183f3024a091401c40058a92001c00a85210342144400280010a8e0e1c1018287008100160008547070e001c00a8521034214441018287081613a42e284bf0a8214fc1458209044a05940b1816d02de001415082a3091e09042f181ee8083150429f828b07a100c6019804c805f0894018401d85ba0072014c39d0089009601780548047001c29081a10a2200542a4805f0a8203f400880010a8e0e1c0cc8673031e07340a6864d022a0ebc0738544800314840d08511002a001c0cc8023000214f2011c01105c601240114001800e148426a854900021a42011c1010022010200ac007033214840d08511002a151c0118549004214f434884e70c060aac28282ab0a8204042e8805900d20fa430982ba804300441d280208047001c00a84d50a8d005629080150a7a0e2c000840a802b14840d08511000e066405c80110a82141400a837f076a0ebc2a485450522102c27484e709e212fc2e286030972012c15b805900460b7402740238a8614fc3068072802b001c29081a10a2202e40cc802501fa03e400a805900d2009c03282110a0a00441ad806d04fe08bc01181f308b2090c2a24015800e14840d0851101720054014854880db18dc2a440298a0a18da00ac0070a4206842888199002a000600084e8802b134c205854500520052012c521034214440cc8007032600943758011022602e41ad805900d2009c13f802308b213c403684d30a8901b600880e100ca084437840238a0a1504338802305ba14fa012c01101ee045405c85050a82152419d84970b12009415784e700b2180c33882bb0a7e080c16e823080830e9401081590975008e00883b5008208cc01182030c8219f2010c101004203dc24b859680bf1a1c1ee80fd00da06a40c94007800e1b2a02dc007071d0156003854a80a3001c219403b80760b2a020c3b50dd100f600381d30a9500ee02880a70d2500ae00386730a8e152c2c0842880530b4c2a082dd0a7e0a2c17185430a0a0dfc0d4860b0a8e1b6c2908615039a17f41b0835d02690056008860b01721bac00a802b01f200a433e808700460314106828107a900a6034802880570044089819504ba0384014c02709e6019200ac6eb002202dc013867d04fe097c0c6823303c6044c07080648013001c21880a0800f00242a080070a420054297802900561842004c03b007a002402080550a8d010602080070a420d6c02f405587460d7a020c041007a00241db835e80830054003869d00b5005600a81ab00aa010429f405580aa002415a849300ea058401e80290a0a14fc370854705e61424204833d03be150203ac0070a41015615a8074807b005429f803d056a015403c403d800e00f42904079800e002428285210056138203ac00705d2017c2904007807619a40038079051219442004007836201042a080790012141421a8075002604a403d85090992129c1d980130052151c288853d0a8a0d3410383850a5e0ffc003407b80f2138421585470a8214f42a281cd040e0e142ec812300b203c409982ba80eb00a4187807b09c21424253802900f20c3c17381b30012042c00a82d505be01d203dc009011200ea03cc00900f5010600480408057000428340298a86002600a853f02b60b5c03c807d001200ac33f852f09c61a9c18d85410b96038c290400980f201f416b8029056a10dc1d1852f09c61a9c0cc85410012085c2f383d7012d01f616b82fd0cd217c400483c480f30b5c03c85f105fa100203cc2d700520ad421b80cb0a5e138c353819909621424283848701c6169428740758926157a028c0510d9901ce06180aa803f139c2df84ef09960f6413a820708ca0dbc1a28082801f007c007822880c30cf412c80ec809b0b7402683c280b714fc00a831b0da2016c20784e90ba611aa02ec3cf00a6060202dc53b0a3a158c296819b04d900f6014803d00be016c2a080150a7e015400a853f05b605d202dc0150a7e00a402f82db02ea00a400a853f00be151c2a181ed033214bc0af831305ce144402e829300c2142424384a700b606242518157052a03d2030c0150a7e0b9c288852f062617dc1e4842708f2007c0c8854500c2174c0e4822b04f1018602e8485094a06241b384ec80bf) (ReplayFast.packedGroup 5 0x3c2828015000a138409f850707760102007c003001200f41f28001073e0cfc26e8043001e006c366400f873e003c01383fa801f003c14240038002002401e819f07e201ac026850509c2141c001853e805f008c004819904c900b6011835b07e2102c27484e70006011a00ac0010012005401e40298066000200cc009003200f2011c00903320124010c5470042151c20584e909de139c2e984cb0b7e00fc2a240218706151200cc03b0001005e00081a30202128408c868f002600640384009800200e40048023002e103c27485d300b20bdc0108420804b11ec2104023801200e40118001073203ac02e80da802f002400b803880470004004803900430eec09f4017872a005c01680d50041007e29e83910a89002601c801f004a016c20684e90ba60d6c273804b087e0bc417b80590012018c2ab802f0ad5002600082c5059609c400482a8803f008c1f8803909aa138c2e4803906b616fc2cc84b1003d008e018803907e2135420784e909ce174c2df859900c20a3417b85ed005215142978349004500c601c802500020f941cf80310c2e1a5c26e833f00a2092c006810d020e05fa031c02500b6070c20640478a9a00bc2ad401f803e14d2013c001079a0f941cf814f0c2e137419f8027008e01da030c03906b614cc00fc167003d017e27485d308f610fa012c0250072013e1d2804e80b3070c2b04017802e0002014c40f09d2171414f853e80230004141839d05c606bc00880f301f600a410980590086018a02cc3e705f2009a027c0990001012e1bc843e80931afc00040418ba61b0a01cc041009200e42be4049808215240e1858a8083000412a854700821512022c5470a8a150c1c184d309d213bc27385d3099616fc1818044807f00fc0e284c0808b174c182831700c101061c1840d09ce16fc27784cb09d200fc0e2813c807f174c1818383067a096411d80ed0cb612f201cc1c3081d00c6162839f02e20f9433780ff09ba0f6c1ee806f0581007e0e7801e805f180c2df82910962164c1528205028e0f8a000c0550a42000401f400787ca0e7c07f84dd000d008e1468167095d00861f286ac803f061c0ea86b6803b06a4010401981be03e41058193022202ec0a681d8802b00c400a800589c614142a280050a790056098803c801f08741ba4007859e0f7403382cf02e100161c886188003148400a8007034214440118015000e00042a3852103421444002801903320ac4007853d076a004407982e3050608d410682670422139409b81e70632007c00e824f0191007e29f847b0181003e00a85210342144400280070002151c00c838b07e20c9c20584ef09ce)) (q (ReplayFast.packedGroup 3 0x1401e8003080204042d484a1009e1b240aa80bb002e1ac410f837c800b00040048199000e033c00185490a8a192c00185490a8a0ef400284e90ba60092002c001000a003c0198014801f001400c4007800a138c001802a800b000400180050232007408085a909421b240aa837d0d9e001c000800300120664067805b00be102a003c001019a0214053807e800b00040018005004203ac19a86db027200d41c9835903ce14fc14682a2800b000409880330089000e00080090332008c0678009005e008c0018007007a00a4002819f003e00b2003c009000e00f2002c001078e0f340084003800200bc01180510006) (q (ReplayFast.packedGroup 1 0x15c00581ff024d002e0008009000a00f401b8002800f00040048005007a066400180eb066a00dc0bd81390016014c009800d0242072a001c0010012) (ReplayFast.packedGroup 0 0x15400080090332001401e800700060cd40bd801b0146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 5 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h44 h53 h58 h59 h63 h64 h84 h96 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u29 := (R (R (R Z4077 u32 32) u93 93) u96 96)
  have u45 := (R (R (R Z4093 u32 32) u96 96) u109 109)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1742 u66 66),Z2910,(R u1 Z15 1)⟩,⟨Z568,Z2049,Z3569,Z568⟩,⟨(R u84 Z933 84),Z2342,Z3878,(R u84 Z933 84)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2648,Z4162,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1795 u67 67),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u71 Z311 71)⟩,⟨(R u70 Z674 70),(R (R Z2140 u44 44) u58 58),Z3713,(R u70 Z674 70)⟩,⟨(R u6 Z1067 6),(R u63 Z2401 63),(R (R Z4050 u32 32) u96 96),(R u6 Z1067 6)⟩,⟨Z1391,Z2681,Z1391,Z1391⟩⟩,⟨⟨(R Z443 u2 2),(R u6 Z1923 6),Z3323,(R Z443 u2 2)⟩,⟨Z752,(R (R Z2219 u105 105) u123 123),Z3778,Z752⟩,⟨(R u7 Z1124 7),(R u57 Z2497 57),(R (R Z4092 u32 32) u96 96),(R u7 Z1124 7)⟩,⟨(R u62 (R u29 Z1488 29) 62),(R u62 Z2767 62),(R u62 (R u29 Z1488 29) 62),(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R Z496 u3 3),(R u71 Z1993 71),Z3386,(R Z496 u3 3)⟩,⟨(R u84 Z875 84),Z2266,Z3835,(R u84 Z875 84)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2600,Z4119,(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u1 Z1659 1),(R u63 Z2824 63),(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1760,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z32 65)⟩,⟨Z579,(R Z2061 u72 72),Z3591,Z579⟩,⟨(R u84 Z979 84),Z2368,Z3883,(R u84 Z979 84)⟩,⟨(R Z1346 u59 59),Z2653,(R Z1346 u59 59),(R Z1346 u59 59)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1823 u44 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u1 Z373 1)⟩,⟨(R u7 Z688 7),(R (R Z2164 u105 105) u122 122),Z3721,(R u7 Z688 7)⟩,⟨(R u6 Z1076 6),Z2437,Z4057,(R u6 Z1076 6)⟩,⟨(R u84 Z1409 84),(R u84 Z2686 84),(R u84 Z1409 84),(R u84 Z1409 84)⟩⟩,⟨⟨Z454,(R u70 Z1944 70),Z3335,Z454⟩,⟨Z778,Z2252,Z3787,Z778⟩,⟨(R u71 Z1139 71),Z2547,(R (R Z4098 u32 32) u96 96),(R u71 Z1139 71)⟩,⟨(R u62 Z1500 62),(R Z2776 u53 53),(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩,⟨⟨Z506,(R u71 Z2004 71),Z3425,Z506⟩,⟨(R u84 Z884 84),(R u45 Z2280 45),Z3859,(R u84 Z884 84)⟩,⟨(R u57 (R u29 Z1234 29) 57),(R Z2615 u59 59),Z4126,(R u57 (R u29 Z1234 29) 57)⟩,⟨Z1701,Z2839,Z1701,Z1701⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1773,(R (R (R Z3076 u44 44) u58 58) u59 59),(R u84 Z187 84)⟩,⟨Z607,(R u57 (R u45 Z2076 45) 57),Z3642,Z607⟩,⟨(R u84 Z998 84),Z2387,(R (R Z4019 u32 32) u96 96),(R u84 Z998 84)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2661,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1849,(R (R (R Z3312 u96 96) u126 126) u127 127),(R u65 Z396 65)⟩,⟨(R u7 Z704 7),Z2170,Z3756,(R u7 Z704 7)⟩,⟨(R u70 Z1097 70),Z2467,Z4065,(R u70 Z1097 70)⟩,⟨(R u84 Z1416 84),Z2690,(R u84 Z1416 84),(R u84 Z1416 84)⟩⟩,⟨⟨Z463,(R u7 Z1965 7),Z3373,Z463⟩,⟨(R u1 Z798 1),Z2257,Z3823,(R u1 Z798 1)⟩,⟨(R u71 Z1153 71),(R Z2565 u58 58),Z4105,(R u71 Z1153 71)⟩,⟨(R u63 (R u29 Z1549 29) 63),(R u117 Z2785 117),(R u63 (R u29 Z1549 29) 63),(R u63 (R u29 Z1549 29) 63)⟩⟩,⟨⟨Z516,Z2023,Z3495,Z516⟩,⟨Z898,Z2329,Z3863,Z898⟩,⟨Z1275,Z2630,Z4141,Z1275⟩,⟨Z1721,Z2859,Z1721,Z1721⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1783,(R (R Z3100 u122 122) u123 123),(R u70 Z278 70)⟩,⟨(R u6 Z651 6),(R u57 (R u45 Z2083 45) 57),Z3696,(R u6 Z651 6)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u63 (R u45 Z2394 45) 63),Z4026,(R (R Z1027 u5 5) u53 53)⟩,⟨Z1375,(R u84 Z2677 84),Z1375,Z1375⟩⟩,⟨⟨Z431,(R u6 Z1915 6),Z3318,Z431⟩,⟨(R u71 Z721 71),(R (R Z2194 u44 44) u59 59),Z3762,(R u71 Z721 71)⟩,⟨(R u70 Z1103 70),Z2485,Z4071,(R u70 Z1103 70)⟩,⟨(R u29 Z1440 29),(R u117 (R Z2749 u113 113) 117),(R u29 Z1440 29),(R u29 Z1440 29)⟩⟩,⟨⟨Z474,(R u7 Z1976 7),Z3380,Z474⟩,⟨Z845,Z2262,Z3828,Z845⟩,⟨(R u84 Z1196 84),(R (R Z2592 u113 113) u122 122),Z4110,(R u84 Z1196 84)⟩,⟨(R (R (R Z1584 u93 93) u96 96) u127 127),(R u63 Z2811 63),(R (R (R Z1584 u93 93) u96 96) u127 127),(R (R (R Z1584 u93 93) u96 96) u127 127)⟩⟩,⟨⟨Z527,(R Z2035 u8 8),Z3546,Z527⟩,⟨(R u84 Z926 84),(R u62 (R u45 Z2337 45) 62),Z3874,(R u84 Z926 84)⟩,⟨(R Z1294 u58 58),(R Z2643 u113 113),Z4149,(R Z1294 u58 58)⟩,⟨Z1730,Z2894,Z1730,Z1730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1746,(R u57 Z2926 57),(R u1 Z16 1)⟩,⟨Z575,Z2054,Z3572,Z575⟩,⟨Z939,(R u62 Z2343 62),Z3880,Z939⟩,⟨Z1322,Z2649,Z1322,Z1322⟩⟩,⟨⟨(R u71 Z312 71),(R Z1798 u67 67),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u71 Z312 71)⟩,⟨(R u70 Z676 70),(R (R Z2141 u44 44) u58 58),Z3716,(R u70 Z676 70)⟩,⟨(R u6 Z1071 6),Z2413,Z4051,(R u6 Z1071 6)⟩,⟨(R u84 Z1403 84),(R u84 Z2682 84),(R u84 Z1403 84),(R u84 Z1403 84)⟩⟩,⟨⟨Z450,(R u6 Z1924 6),Z3327,Z450⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z2220 u105 105) u123 123),Z3780,(R (R Z760 u8 8) u32 32)⟩,⟨(R u7 Z1127 7),(R u57 Z2502 57),(R (R Z4094 u32 32) u96 96),(R u7 Z1127 7)⟩,⟨(R u62 (R u29 Z1490 29) 62),(R u62 Z2768 62),(R u62 (R u29 Z1490 29) 62),(R u62 (R u29 Z1490 29) 62)⟩⟩,⟨⟨Z501,(R u71 Z1997 71),Z3388,Z501⟩,⟨Z876,Z2267,Z3837,Z876⟩,⟨(R u57 Z1225 57),Z2606,Z4120,(R u57 Z1225 57)⟩,⟨(R u65 Z1670 65),(R Z2829 u53 53),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1763,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z33 65)⟩,⟨Z580,(R u57 Z2067 57),Z3613,Z580⟩,⟨(R u84 Z981 84),Z2382,Z3884,(R u84 Z981 84)⟩,⟨(R Z1348 u59 59),Z2655,(R Z1348 u59 59),(R Z1348 u59 59)⟩⟩,⟨⟨(R u1 Z376 1),(R Z1824 u44 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z376 1)⟩,⟨(R u7 Z691 7),(R (R Z2166 u105 105) u122 122),Z3722,(R u7 Z691 7)⟩,⟨(R u6 Z1077 6),(R (R Z2456 u44 44) u64 64),Z4059,(R u6 Z1077 6)⟩,⟨(R u84 Z1410 84),Z2687,(R u84 Z1410 84),(R u84 Z1410 84)⟩⟩,⟨⟨Z457,(R u70 Z1947 70),Z3341,Z457⟩,⟨(R (R Z786 u72 72) u96 96),Z2253,Z3789,(R (R Z786 u72 72) u96 96)⟩,⟨(R u71 Z1142 71),Z2548,(R (R Z4099 u32 32) u96 96),(R u71 Z1142 71)⟩,⟨(R (R (R Z1531 u93 93) u96 96) u126 126),(R u117 Z2780 117),(R (R (R Z1531 u93 93) u96 96) u126 126),(R (R (R Z1531 u93 93) u96 96) u126 126)⟩⟩,⟨⟨Z507,Z2011,Z3427,Z507⟩,⟨(R u84 Z886 84),(R u45 Z2283 45),Z3860,(R u84 Z886 84)⟩,⟨Z1269,(R Z2616 u59 59),Z4128,Z1269⟩,⟨Z1705,(R u117 Z2844 117),Z1705,Z1705⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1775,Z3095,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z641 6),(R u57 Z2078 57),Z3651,(R u6 Z641 6)⟩,⟨(R u84 Z1001 84),(R u63 Z2388 63),Z4020,(R u84 Z1001 84)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2664,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1850,(R (R (R Z3313 u96 96) u126 126) u127 127),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z706 7),Z2181,Z3758,(R u7 Z706 7)⟩,⟨(R u70 Z1099 70),Z2482,Z4066,(R u70 Z1099 70)⟩,⟨Z1417,(R u84 Z2691 84),Z1417,Z1417⟩⟩,⟨⟨Z466,(R u7 Z1967 7),Z3375,Z466⟩,⟨(R u1 Z802 1),Z2258,Z3824,(R u1 Z802 1)⟩,⟨(R u71 Z1155 71),(R (R Z2588 u113 113) u122 122),Z4106,(R u71 Z1155 71)⟩,⟨(R u63 (R u29 Z1550 29) 63),(R u117 Z2786 117),(R u63 (R u29 Z1550 29) 63),(R u63 (R u29 Z1550 29) 63)⟩⟩,⟨⟨Z519,Z2025,Z3501,Z519⟩,⟨Z913,(R u45 Z2330 45),Z3866,Z913⟩,⟨(R Z1291 u58 58),Z2639,Z4143,(R Z1291 u58 58)⟩,⟨Z1722,(R Z2880 u64 64),Z1722,Z1722⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1786,(R (R Z3101 u122 122) u123 123),(R u70 Z279 70)⟩,⟨(R u6 Z653 6),Z2117,Z3707,(R u6 Z653 6)⟩,⟨(R u117 Z1037 117),(R u63 (R u45 Z2396 45) 63),Z4028,(R u117 Z1037 117)⟩,⟨Z1378,Z2678,Z1378,Z1378⟩⟩,⟨⟨Z437,(R u6 Z1918 6),Z3319,Z437⟩,⟨(R u71 Z729 71),(R (R Z2195 u44 44) u59 59),Z3763,(R u71 Z729 71)⟩,⟨Z1110,Z2487,Z4074,Z1110⟩,⟨(R (R u29 Z1451 29) u61 61),Z2753,(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z480,(R u7 Z1977 7),Z3382,Z480⟩,⟨Z863,Z2263,Z3829,Z863⟩,⟨(R u84 Z1202 84),Z2594,Z4113,(R u84 Z1202 84)⟩,⟨(R u1 Z1644 1),(R u63 Z2814 63),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨Z528,Z2038,Z3563,Z528⟩,⟨(R u84 Z928 84),(R u62 (R u45 Z2339 45) 62),Z3875,(R u84 Z928 84)⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2644 u113 113) u123 123),Z4150,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1733,Z2906,Z1733,Z1733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1751,(R u57 Z2927 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z577,(R Z2059 u72 72),Z3574,Z577⟩,⟨(R Z950 u67 67),(R u62 Z2345 62),Z3881,(R Z950 u67 67)⟩,⟨(R Z1344 u59 59),Z2650,(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩,⟨⟨(R u71 Z313 71),Z1799,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u71 Z313 71)⟩,⟨(R u70 Z677 70),(R Z2142 u58 58),Z3718,(R u70 Z677 70)⟩,⟨(R u6 Z1073 6),Z2415,Z4053,(R u6 Z1073 6)⟩,⟨Z1404,(R u84 Z2683 84),Z1404,Z1404⟩⟩,⟨⟨Z451,(R u6 Z1925 6),Z3328,Z451⟩,⟨Z766,Z2250,Z3784,Z766⟩,⟨(R u7 Z1129 7),(R u57 Z2503 57),(R (R Z4095 u32 32) u96 96),(R u7 Z1129 7)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u62 Z2770 62),(R u62 (R u29 Z1491 29) 62),(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨Z503,(R u71 Z2002 71),Z3390,Z503⟩,⟨Z880,Z2268,Z3854,Z880⟩,⟨(R u57 Z1226 57),Z2607,Z4124,(R u57 Z1226 57)⟩,⟨(R u65 Z1679 65),(R u117 Z2833 117),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1768 u3 3),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u45 (R u29 Z590 29) 45),(R u57 (R u45 Z2070 45) 57),Z3632,(R u45 (R u29 Z590 29) 45)⟩,⟨(R u84 Z982 84),(R u45 Z2383 45),Z3885,(R u84 Z982 84)⟩,⟨Z1365,Z2658,Z1365,Z1365⟩⟩,⟨⟨(R u1 Z377 1),Z1828,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z377 1)⟩,⟨(R u7 Z700 7),(R (R Z2167 u105 105) u122 122),Z3733,(R u7 Z700 7)⟩,⟨(R u70 Z1086 70),(R (R Z2458 u44 44) u64 64),Z4060,(R u70 Z1086 70)⟩,⟨Z1411,(R u84 Z2688 84),Z1411,Z1411⟩⟩,⟨⟨Z459,(R u70 Z1950 70),Z3351,Z459⟩,⟨(R (R Z789 u72 72) u96 96),Z2255,Z3816,(R (R Z789 u72 72) u96 96)⟩,⟨(R u71 Z1144 71),(R Z2562 u58 58),Z4102,(R u71 Z1144 71)⟩,⟨Z1534,(R u117 Z2782 117),Z1534,Z1534⟩⟩,⟨⟨Z510,Z2016,Z3472,Z510⟩,⟨Z889,(R (R u45 Z2297 45) u61 61),Z3861,Z889⟩,⟨Z1271,(R Z2618 u59 59),Z4129,Z1271⟩,⟨Z1707,(R u117 Z2845 117),Z1707,Z1707⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1778,Z3096,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z647 6),(R u57 Z2080 57),Z3656,(R u6 Z647 6)⟩,⟨(R u84 Z1002 84),(R u63 Z2390 63),Z4024,(R u84 Z1002 84)⟩,⟨(R Z1373 u123 123),Z2674,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨Z421,Z1851,(R (R (R Z3314 u96 96) u126 126) u127 127),Z421⟩,⟨(R u71 Z717 71),(R (R Z2191 u44 44) u59 59),Z3759,(R u71 Z717 71)⟩,⟨(R u70 Z1100 70),Z2483,Z4067,(R u70 Z1100 70)⟩,⟨(R u84 Z1421 84),(R u84 Z2692 84),(R u84 Z1421 84),(R u84 Z1421 84)⟩⟩,⟨⟨(R Z468 u66 66),(R u7 Z1968 7),Z3376,(R Z468 u66 66)⟩,⟨(R u65 Z830 65),Z2259,Z3826,(R u65 Z830 65)⟩,⟨(R u71 Z1156 71),(R (R Z2589 u113 113) u122 122),Z4107,(R u71 Z1156 71)⟩,⟨(R u63 Z1552 63),Z2792,(R u63 Z1552 63),(R u63 Z1552 63)⟩⟩,⟨⟨(R Z521 u67 67),Z2028,Z3519,(R Z521 u67 67)⟩,⟨Z916,(R u62 (R u45 Z2332 45) 62),Z3868,Z916⟩,⟨(R Z1292 u58 58),(R (R Z2641 u113 113) u123 123),Z4144,(R Z1292 u58 58)⟩,⟨Z1724,(R Z2881 u64 64),Z1724,Z1724⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1789,(R (R Z3102 u122 122) u123 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z670 70),Z2124,Z3708,(R u70 Z670 70)⟩,⟨(R (R Z1051 u69 69) u93 93),(R u63 (R u45 Z2398 45) 63),Z4029,(R (R Z1051 u69 69) u93 93)⟩,⟨Z1379,Z2679,Z1379,Z1379⟩⟩,⟨⟨Z440,(R u6 Z1920 6),Z3320,Z440⟩,⟨(R u71 Z730 71),Z2214,Z3775,(R u71 Z730 71)⟩,⟨(R u7 Z1116 7),(R u57 Z2490 57),(R (R Z4090 u32 32) u96 96),(R u7 Z1116 7)⟩,⟨(R (R u29 Z1453 29) u61 61),(R u62 Z2764 62),(R (R u29 Z1453 29) u61 61),(R (R u29 Z1453 29) u61 61)⟩⟩,⟨⟨Z484,(R u7 Z1978 7),Z3384,Z484⟩,⟨(R (R Z868 u2 2) u20 20),Z2264,Z3830,(R (R Z868 u2 2) u20 20)⟩,⟨(R (R Z1213 u72 72) u96 96),Z2597,Z4115,(R (R Z1213 u72 72) u96 96)⟩,⟨(R u1 Z1647 1),(R u63 Z2815 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨Z530,Z2042,Z3564,Z530⟩,⟨(R u84 Z929 84),Z2340,Z3876,(R u84 Z929 84)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2646 u113 113) u123 123),Z4154,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1736,Z2907,Z1736,Z1736⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1754,(R u57 Z2928 57),(R u65 Z31 65)⟩,⟨Z578,(R Z2060 u72 72),Z3575,Z578⟩,⟨(R u84 Z978 84),Z2366,Z3882,(R u84 Z978 84)⟩,⟨(R Z1345 u59 59),Z2652,(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1800,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z679 70),(R (R Z2143 u44 44) u58 58),Z3719,(R u70 Z679 70)⟩,⟨(R u6 Z1074 6),Z2435,Z4056,(R u6 Z1074 6)⟩,⟨Z1405,Z2684,Z1405,Z1405⟩⟩,⟨⟨Z453,(R u70 Z1938 70),Z3333,Z453⟩,⟨Z772,Z2251,Z3786,Z772⟩,⟨(R u7 Z1130 7),Z2541,(R (R Z4096 u32 32) u96 96),(R u7 Z1130 7)⟩,⟨(R u62 Z1499 62),(R u62 Z2771 62),(R u62 Z1499 62),(R u62 Z1499 62)⟩⟩,⟨⟨Z504,(R u71 Z2003 71),Z3417,Z504⟩,⟨(R u84 Z882 84),Z2269,Z3858,(R u84 Z882 84)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2613,Z4125,(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1693,Z2838,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z1769 u3 3),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u45 (R u29 Z599 29) 45),(R u57 Z2074 57),Z3641,(R u45 (R u29 Z599 29) 45)⟩,⟨(R u84 Z993 84),(R u63 (R u45 Z2385 45) 63),Z4016,(R u84 Z993 84)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2659,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z383 1),Z1848,Z3307,(R u1 Z383 1)⟩,⟨(R u7 Z703 7),(R (R Z2168 u105 105) u122 122),Z3735,(R u7 Z703 7)⟩,⟨(R u70 Z1095 70),Z2464,(R (R Z4064 u32 32) u96 96),(R u70 Z1095 70)⟩,⟨(R u84 Z1415 84),(R u84 Z2689 84),(R u84 Z1415 84),(R u84 Z1415 84)⟩⟩,⟨⟨Z460,(R u70 Z1951 70),Z3372,Z460⟩,⟨(R (R Z790 u72 72) u96 96),Z2256,Z3817,(R (R Z790 u72 72) u96 96)⟩,⟨(R u71 Z1148 71),(R Z2563 u58 58),Z4103,(R u71 Z1148 71)⟩,⟨(R u63 (R u29 Z1547 29) 63),(R u117 Z2783 117),(R u63 (R u29 Z1547 29) 63),(R u63 (R u29 Z1547 29) 63)⟩⟩,⟨⟨Z513,Z2022,Z3491,Z513⟩,⟨(R Z896 u66 66),(R (R u45 Z2299 45) u61 61),Z3862,(R Z896 u66 66)⟩,⟨Z1272,(R Z2619 u59 59),Z4140,Z1272⟩,⟨(R Z1716 u2 2),(R Z2857 u127 127),(R Z1716 u2 2),(R Z1716 u2 2)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1780,(R (R Z3099 u122 122) u123 123),(R u70 Z277 70)⟩,⟨(R u6 Z650 6),(R u57 (R u45 Z2081 45) 57),Z3689,(R u6 Z650 6)⟩,⟨(R u84 Z1003 84),(R u63 Z2392 63),Z4025,(R u84 Z1003 84)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2675,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z424,(R (R Z1900 u69 69) u109 109),Z3317,Z424⟩,⟨(R u71 Z720 71),(R (R Z2193 u44 44) u59 59),Z3760,(R u71 Z720 71)⟩,⟨(R u70 Z1102 70),Z2484,Z4070,(R u70 Z1102 70)⟩,⟨(R u29 Z1431 29),(R u84 Z2693 84),(R u29 Z1431 29),(R u29 Z1431 29)⟩⟩,⟨⟨(R Z469 u66 66),(R u7 Z1974 7),Z3378,(R Z469 u66 66)⟩,⟨(R (R Z840 u89 89) u113 113),Z2261,Z3827,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R (R Z1184 u8 8) u20 20) u32 32),(R (R Z2591 u113 113) u122 122),Z4109,(R (R (R Z1184 u8 8) u20 20) u32 32)⟩,⟨(R u63 Z1553 63),Z2806,(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩,⟨⟨(R Z522 u67 67),(R Z2033 u8 8),Z3524,(R Z522 u67 67)⟩,⟨(R (R Z919 u3 3) u20 20),(R u62 (R u45 Z2335 45) 62),Z3873,(R (R Z919 u3 3) u20 20)⟩,⟨(R Z1293 u58 58),(R (R Z2642 u113 113) u123 123),Z4147,(R Z1293 u58 58)⟩,⟨Z1727,(R Z2884 u64 64),Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1794 u67 67),(R Z3104 u122 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z673 70),(R (R Z2138 u44 44) u58 58),Z3710,(R u70 Z673 70)⟩,⟨(R u6 Z1063 6),(R u63 Z2399 63),Z4048,(R u6 Z1063 6)⟩,⟨Z1385,(R u84 Z2680 84),Z1385,Z1385⟩⟩,⟨⟨(R Z442 u2 2),(R u6 Z1921 6),Z3321,(R Z442 u2 2)⟩,⟨(R u71 Z732 71),(R (R Z2217 u105 105) u123 123),Z3776,(R u71 Z732 71)⟩,⟨(R u7 Z1118 7),(R u57 Z2496 57),(R (R Z4091 u32 32) u96 96),(R u7 Z1118 7)⟩,⟨Z1481,Z2766,Z1481,Z1481⟩⟩,⟨⟨(R Z495 u3 3),(R u71 Z1991 71),Z3385,(R Z495 u3 3)⟩,⟨(R u84 Z873 84),Z2265,Z3833,(R u84 Z873 84)⟩,⟨(R u57 Z1220 57),Z2598,Z4117,(R u57 Z1220 57)⟩,⟨(R u1 Z1656 1),(R u63 Z2823 63),(R u1 Z1656 1),(R u1 Z1656 1)⟩⟩,⟨⟨Z557,Z2043,Z3566,Z557⟩,⟨(R u84 Z931 84),(R u62 Z2341 62),Z3877,(R u84 Z931 84)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2647,Z4155,(R (R Z1319 u89 89) u122 122)⟩,⟨(R Z1741 u66 66),Z2908,(R Z1741 u66 66),(R Z1741 u66 66)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441140 ok2441140)
