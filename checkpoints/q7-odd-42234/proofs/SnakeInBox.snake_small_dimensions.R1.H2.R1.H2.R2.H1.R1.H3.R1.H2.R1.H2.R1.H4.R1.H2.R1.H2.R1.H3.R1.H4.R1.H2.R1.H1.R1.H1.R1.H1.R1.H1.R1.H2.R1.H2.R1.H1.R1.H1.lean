import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (lf 3959775267) (lf 1468220762757849154) (lf 811043)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 15906513101) (lf 128108608659625)) (node (node (lf 85837127663781805736280084) (lf 3375473) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639513) (lf 12544182333624451366932) (lf 69826572574799)) (node (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429847708) (lf 121510733373595) (lf 140754200363224))) (node (node (node (lf 13691617436) (lf 3260687) (lf 13691617436) (lf 13691617436)) (lf 7315267629) (lf 13356277897) (lf 130307766132963)) (node (node (lf 48930482233365) (lf 3211591) (lf 48930482233365) (lf 48930482233365)) (lf 12148170899) (lf 100949364644900102929465414) (lf 16712016041)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 1761367) (lf 1144046262788341934)) (node (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (lf 17114325167) (lf 68725718605901) (lf 208915598639164))) (node (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 1044953874766020744) (lf 56631493189671)) (node (node (lf 7969822190145161560200) (lf 3490133) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 16174948557) (lf 8389501029)) (node (node (lf 2214846489) (lf 3441023) (lf 2214846489) (lf 2214846489)) (lf 9224227824150620029098) (lf 999917328870719638) (lf 141303419347177)) (node (node (lf 31338833174565) (lf 136353804124246) (lf 31338833174565) (lf 31338833174565)) (lf 6644392003) (lf 1135028616763637916) (lf 210015244632158))) (node (node (node (lf 10182836931263069331474) (lf 3244331) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452267) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (lf 12819259543) (lf 14698602707) (lf 139104396091565)) (node (node (lf 11476983971) (lf 139648178307096) (lf 11476983971) (lf 11476983971)) (lf 4094074909) (lf 1117012018962530456) (lf 2056403)) (node (node (lf 97318121808009) (lf 131956697071716) (lf 97318121808009) (lf 97318121808009)) (lf 55531042086981) (lf 140202699579599) (lf 141304359002353)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 15503777987) (lf 15504007363)) (node (node (lf 1252047977422454807) (lf 3309887) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 131953275027624) (lf 8707854109071898132676) (lf 16712016103)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 121510330785989) (lf 8523735119)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 122610245001371) (lf 1153058409375531192))) (node (node (node (lf 1433759) (lf 3227925) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 14564253833) (lf 125909316706469)) (node (node (lf 84122774184073) (lf 3195211) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 16040730831) (lf 7315677259)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 12617996333166656897046) (lf 1974385)) (node (node (lf 11342766243) (lf 1736788) (lf 11342766243) (lf 11342766243)) (lf 4094107697) (lf 12839352759550854397980) (lf 141304224768237))) (node (node (node (lf 14161207443) (lf 3195173) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 6107553867) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 6107603027) (lf 8389500973)) (node (node (lf 10805821592) (lf 92369177608216) (lf 10805821592) (lf 10805821592)) (lf 9224227823600260169882) (lf 66526426882073) (lf 141303419314353)) (node (node (lf 57727649128485) (lf 126458467762266) (lf 57727649128485) (lf 57727649128485)) (lf 14161584323) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 99516339626131) (lf 3522861) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 5436448837) (lf 57731273498665)) (node (node (lf 981886983818403986) (lf 3506533) (lf 981886983818403986) (lf 981886983818403986)) (lf 101167016493206) (lf 14698569875) (lf 1135039063399366828)) (node (node (lf 8338730055520019054755) (lf 117659019165736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 51133398278219) (lf 1728691)) (node (node (lf 128105521225897) (lf 131956831289446) (lf 128105521225897) (lf 128105521225897)) (lf 14295802051) (lf 1144036915530088606) (lf 141304291885296)))) (node (node (node (node (lf 17717067785) (lf 3195149) (lf 17717067785) (lf 17717067785)) (lf 102266125508770) (lf 118211393151171) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 6376005711) (lf 16175145189)) (node (node (lf 14832345237) (lf 3424627) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 125906229502117) (lf 116560715481146) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 9224371956933029675162) (lf 17114816731))) (node (node (node (lf 1204243) (lf 3424537) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 14027366537) (lf 130307497435301)) (node (node (lf 119309428007063) (lf 3178833) (lf 119309428007063) (lf 119309428007063)) (lf 31339638579237) (lf 14966972615) (lf 1630363545496010794)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 122610110881943) (lf 13577312605488510795824)) (node (node (lf 15503532199) (lf 136353669906516) (lf 15503532199) (lf 15503532199)) (lf 1441184869865881632) (lf 121510733455517) (lf 139104127525053))) (node (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 120410282221763) (lf 131407143526599)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 5839151171) (lf 68727060930637)) (node (node (lf 3422855203) (lf 117657945423896) (lf 3422855203) (lf 3422855203)) (lf 4094124061) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 97318121824421) (lf 139652607492186) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 69825364418639) (lf 141304358756543))) (node (node (node (lf 117108525703317) (lf 3227955) (lf 117108525703317) (lf 117108525703317)) (lf 7583703087) (lf 7315497029) (lf 66528037642341)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 51132995624981) (lf 1957999)) (node (node (lf 55528894275619) (lf 126455112319016) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 12765570287955625000986) (lf 206716307046456)) (node (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14295867589) (lf 6913040483) (lf 3187075)))) (node (node (node (node (lf 147339658756124) (lf 3326221) (lf 147339658756124) (lf 147339658756124)) (lf 4094009387) (lf 1035945575865442498) (lf 13134568226422340206628)) (node (node (lf 14429642899) (lf 3178821) (lf 14429642899) (lf 14429642899)) (lf 11289668610479358230546) (lf 7449731147) (lf 15638241449)) (node (node (lf 2214846491) (lf 3252619) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 990910679573217428) (lf 140203907735727)) (node (node (lf 1026919682631049378) (lf 125356808634426) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12819325087) (lf 1810525) (lf 2072701))) (node (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 1044953874766020804) (lf 1062975421309026468)) (node (node (lf 7969714099905612644488) (lf 3375445) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 1712209) (lf 7584194661)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 999917878962176198) (lf 132507192107217)) (node (node (lf 15503581351) (lf 1753174) (lf 15503581351) (lf 15503581351)) (lf 5570601027) (lf 139103053717661) (lf 1139548160517701820))) (node (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 119860593524939) (lf 1071984270166999238)) (node (node (lf 120407060603027) (lf 3342685) (lf 120407060603027) (lf 120407060603027)) (lf 12416606359) (lf 14430150867) (lf 139104396091621)) (node (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 16711885013) (lf 811059)) (node (node (lf 101716705222823) (lf 2031736) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 140202699612375) (lf 1153061709118423230))) (node (node (node (lf 954848893111279762) (lf 3391797) (lf 954848893111279762) (lf 954848893111279762)) (lf 7583703081) (lf 14832738507) (lf 13282196226605860028456)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 48933972254741) (lf 7584210991)) (node (node (lf 55528894341157) (lf 139649252048936) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 122610379350219) (lf 141303956185305)) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 1026937276964839618) (lf 843875) (lf 3260675))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 1468229558850871362) (lf 15504023779)) (node (node (lf 47830433718291) (lf 3359035) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 14832738501) (lf 136905372803303)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 125905424130211) (lf 1474612) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022027194524) (lf 138003542139035) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (lf 4094009381) (lf 14564335815) (lf 128108474425541)) (node (node (lf 84626873552489231146975240) (lf 3227975) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1532083) (lf 14027448523) (lf 9150666052579048063144)) (node (node (lf 4228112411) (lf 3473785) (lf 4228112411) (lf 4228112411)) (lf 34638576115755) (lf 52232641470535) (lf 1080995317645164718)) (node (node (lf 1324083581899038754) (lf 139650460008506) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 17114325151) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 12013707411) (lf 3277089) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 1044953874766004360) (lf 13208364209916567371846)) (node (node (lf 1269787) (lf 3539285) (lf 1269787) (lf 1269787)) (lf 101716973740181) (lf 131955422773452) (lf 7315693645)) (node (node (lf 2214830105) (lf 3473791) (lf 2214830105) (lf 2214830105)) (lf 9224227824150620029082) (lf 1777753) (lf 141303419347153)) (node (node (lf 57727112241189) (lf 138552827412566) (lf 57727112241189) (lf 57727112241189)) (lf 97322144410151951708749891) (lf 1135028616360984732) (lf 210015244632126))) (node (node (node (lf 10182981046451145187346) (lf 3309867) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226791) (lf 5167996997) (lf 1908841)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (lf 12819161239) (lf 14430134467) (lf 139104127590605)) (node (node (lf 12013854883) (lf 98967321215016) (lf 12013854883) (lf 12013854883)) (lf 8389107765) (lf 1794139) (lf 2056371)) (node (node (lf 101716168319113) (lf 136354743648356) (lf 101716168319113) (lf 101716168319113)) (lf 1459212463857246274) (lf 140202699579551) (lf 141304358969585)))) (node (node (node (node (lf 1597603) (lf 3178761) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 14430101703) (lf 15504007331)) (node (node (lf 10268893331) (lf 3350935) (lf 10268893331) (lf 10268893331)) (lf 131953275011240) (lf 1695823) (lf 136904835915945)) (node (node (lf 12684894365) (lf 3539313) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 121510330785941) (lf 8523735087)) (node (node (lf 99517413531813) (lf 136351522422836) (lf 99517413531813) (lf 99517413531813)) (lf 8523341883) (lf 120410684874907) (lf 17114833147))) (node (node (node (lf 1695903) (lf 3277077) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 15637995657) (lf 130307766132933)) (node (node (lf 101715094462613) (lf 3244363) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 13893198023) (lf 7315677227)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 12617969311018801217558) (lf 13577312605488510992464)) (node (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969646010416) (lf 12839492372788972978204) (lf 141304224653533))) (node (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 6107521091) (lf 128108608643239)) (node (node (lf 50031738707987) (lf 3473751) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 5704933443) (lf 68727060930661)) (node (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 66526426865689) (lf 9445818464107210014928)) (node (node (lf 89464347826477860678582308) (lf 131956025983066) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 52232909938719) (lf 141304358985919))) (node (node (node (lf 117108525670547) (lf 3244337) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6241787981) (lf 66528037642343)) (node (node (lf 981886983952621714) (lf 3539301) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954029718) (lf 8043744303020015894674) (lf 1080994217999302828)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 51133398278171) (lf 137454121795762)) (node (node (lf 128104984289417) (lf 136354877866086) (lf 128104984289417) (lf 128104984289417)) (lf 15369543875) (lf 1144036915530023070) (lf 141304291852528)))) (node (node (node (node (lf 11342651529) (lf 3244301) (lf 11342651529) (lf 11342651529)) (lf 102266259726498) (lf 127007486173379) (lf 59930430971973)) (node (node (lf 14429659287) (lf 3522881) (lf 14429659287) (lf 14429659287)) (lf 3557187603) (lf 7449747535) (lf 132506789388457)) (node (node (lf 14832607389) (lf 3473779) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 810742502202319010) (lf 117660227125306) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216705567) (lf 9224371956933029609626) (lf 17114816699))) (node (node (node (lf 1812111379) (lf 3490073) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 15638143173) (lf 1062977070778040516)) (node (node (lf 101715094446217) (lf 3211601) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834789) (lf 16040714439) (lf 1630362445313294378)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 122609976631447) (lf 13577312605488242360368)) (node (node (lf 11745419427) (lf 138552693194836) (lf 11745419427) (lf 11745419427)) (lf 1597507) (lf 139103053766861) (lf 1153060609606910172))) (node (node (node (lf 29138736029715) (lf 3227943) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 120410416439491) (lf 131407143526567)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 5839151123) (lf 68727060930605)) (node (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 16711885015) (lf 9445818464106941382832)) (node (node (lf 101716168335525) (lf 1867876) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 69825364418591) (lf 140203773386943))) (node (node (node (lf 117110136316053) (lf 3277107) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 7315628109) (lf 62129454227497)) (node (node (lf 6241361947) (lf 3457383) (lf 6241361947) (lf 6241361947)) (lf 3825639449) (lf 46734814781461) (lf 7584211047)) (node (node (lf 29140078370853) (lf 131952670539816) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 12765561280206010400794) (lf 206716306915384)) (node (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15369609413) (lf 827491) (lf 3195139)))) (node (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 14027382981) (lf 13134550210374361710628)) (node (node (lf 14429708439) (lf 3227973) (lf 14429708439) (lf 14429708439)) (lf 1482931) (lf 6375989319) (lf 16712081641)) (node (node (lf 2214846487) (lf 3375481) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 1026919682631073957) (lf 126456320278586) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 17114325179) (lf 51133398294605) (lf 68726792364093))) (node (node (node (lf 3422773267) (lf 3277083) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 972891882010476680) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 184723389923404) (lf 8389533805)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 999917878962176150) (lf 132507192107185)) (node (node (lf 1035923583082487970) (lf 125358687682646) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 6644342851) (lf 1135028616763703500) (lf 1153060608667254972))) (node (node (node (lf 46731190542357) (lf 3522857) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 119860459299010) (lf 1071984270166999206)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (lf 12819308711) (lf 14698586323) (lf 132507057823949)) (node (node (lf 11476967587) (lf 131951596797976) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 14564368537) (lf 679987)) (node (node (lf 128104984289447) (lf 2064508) (lf 128104984289447) (lf 128104984289447)) (lf 46734412128323) (lf 122610245099679) (lf 1153061708313116862))) (node (node (node (lf 954862087250813074) (lf 3424565) (lf 954862087250813074) (lf 954862087250813074)) (lf 11216124826914795126824) (lf 15906480331) (lf 132506789404901)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 10773132750418941878306) (lf 102266661453876) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 851282596235411612) (lf 138003676373211) (lf 141303956185273)) (node (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (lf 1630279) (lf 6913024067) (lf 3326211))))) (node (node (node (node (node (lf 141841429446674) (lf 3514795) (lf 141841429446674) (lf 141841429446674)) (lf 96218878664867) (lf 13893165251) (lf 15369789635)) (node (node (lf 47830836387863) (lf 3391803) (lf 47830836387863) (lf 47830836387863)) (lf 97318457409704) (lf 15906480325) (lf 16175145191)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 119311307530437) (lf 8523735143)) (node (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 122610245066955) (lf 140754200232120))) (node (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (lf 7315234853) (lf 14027382921) (lf 128108474425509)) (node (node (lf 84628054252200188107210772) (lf 3342663) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1466531) (lf 14027448519) (lf 7449976907)) (node (node (lf 6375596059) (lf 3506553) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 12617996333166656897094) (lf 1144046262788145326)) (node (node (lf 1324114368627269666) (lf 117661971955796) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1144019321196232862) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 14161191059) (lf 3457315) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 50029859676187) (lf 3359063) (lf 50029859676187) (lf 50029859676187)) (lf 103916265447589) (lf 1728595) (lf 7315693613)) (node (node (lf 1297054836638056472) (lf 3506559) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 9224227824150619963546) (lf 66526426882133) (lf 141303419347121)) (node (node (lf 31339370061863) (lf 139652339056726) (lf 31339370061863) (lf 31339370061863)) (lf 13356277955) (lf 1826911) (lf 210015244501054))) (node (node (node (lf 99516071190675) (lf 3326251) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 6241755211) (lf 62129454243941)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128038) (lf 14430134419) (lf 139104127590573)) (node (node (lf 15235080355) (lf 102265856147496) (lf 15235080355) (lf 15235080355)) (lf 8389107757) (lf 52233044189259) (lf 1859795)) (node (node (lf 128105521160357) (lf 138553766936676) (lf 128105521160357) (lf 128105521160357)) (lf 1459221259950268482) (lf 1144036915530088654) (lf 141304224751857)))) (node (node (node (node (lf 13020446866) (lf 3227913) (lf 13020446866) (lf 13020446866)) (lf 95669055742114) (lf 15503843527) (lf 1035953273856082082)) (node (node (lf 118207768879251) (lf 3375425) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 5436465227) (lf 15638257833)) (node (node (lf 14832378013) (lf 3359091) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 125905692598437) (lf 138550545711156) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 9224371956933029675210) (lf 16980599003))) (node (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 14564335813) (lf 130307766132901)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 14966972619) (lf 1630363545496207434)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 13577312605488510992432)) (node (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (lf 1441185969646010400) (lf 121510733455565) (lf 141304224653501))) (node (node (node (lf 14161240211) (lf 3309861) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 5704933395) (lf 62129722662989)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 4094124085) (lf 14564384981) (lf 9445818464107210014896)) (node (node (lf 89464347826477860678582280) (lf 136354072559706) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624729795) (lf 69825364451407) (lf 141304358887647))) (node (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 7315529805) (lf 62129454243881)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 104465551376534) (lf 1744981) (lf 1135039063399170220)) (node (node (lf 29139809902627) (lf 1376296) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 52232909905947) (lf 2039929)) (node (node (lf 6789194545579406164104) (lf 138553901154406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 1144036915261587614) (lf 141304157634800)))) (node (node (node (node (lf 11275534473) (lf 3260685) (lf 11275534473) (lf 11275534473)) (lf 1417261) (lf 127008023044291) (lf 57731139018789)) (node (node (lf 10671546515) (lf 3547567) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 5302214727) (lf 16712016101)) (node (node (lf 8117414157133615939732) (lf 3506547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 990910679573217476) (lf 132507192058031)) (node (node (lf 1026915284316102818) (lf 119859250413626) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11732696719070832476190) (lf 9224362949183415074970) (lf 16846119099))) (node (node (node (lf 3422724115) (lf 3522841) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 14564237449) (lf 1062977070778040484)) (node (node (lf 119309428007061) (lf 3244369) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 16040845519) (lf 1630363544824922154)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 138001528627387) (lf 118211661586583) (lf 13577312604388730732592)) (node (node (lf 127005338427555) (lf 139652204838996) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 139103053766813) (lf 1153060609606910140))) (node (node (node (lf 46730922074131) (lf 3309863) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 981897982156300482) (lf 127008828350631)) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 6107586627) (lf 68726792429645)) (node (node (lf 3422871587) (lf 1245208) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 14564384921) (lf 9445818463007429755056)) (node (node (lf 92919941079177) (lf 1884262) (lf 92919941079177) (lf 92919941079177)) (lf 15235375299) (lf 12913148743045081579550) (lf 1153061709118554334))) (node (node (node (lf 117110136348821) (lf 3309875) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 14027432139) (lf 66527500738601)) (node (node (lf 2214830101) (lf 3178857) (lf 2214830101) (lf 2214830101)) (lf 8120639541) (lf 51133264076869) (lf 8523751535)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 12765570287405265141786) (lf 1693419987324829752)) (node (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369674949) (lf 6778806339) (lf 3219847)))) (node (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 14564253893) (lf 13134568224772871192612)) (node (node (lf 963857191877664914) (lf 3342661) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550840499) (lf 7449731143) (lf 136905372803241)) (node (node (lf 4228128799) (lf 3408249) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 68725718605909) (lf 208915598770268))) (node (node (node (lf 82814444134824463330082835) (lf 3490077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 1044949476048404616) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 14027448525) (lf 7584194637)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 972895731106496662) (lf 141303419363561)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 995415378645057692) (lf 2089087))) (node (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 119860593516738) (lf 1044962122311188646)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (lf 12819308695) (lf 14295916739) (lf 132507057823917)) (node (node (lf 12013838499) (lf 136349643374616) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 136903762026649) (lf 203416228479026)) (node (node (lf 128105521160359) (lf 2080894) (lf 128105521160359) (lf 128105521160359)) (lf 55530505150531) (lf 140202699612367) (lf 1148555359906676926))) (node (node (node (lf 954862087519248530) (lf 3473717) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524526761) (lf 14027432133) (lf 136904835916005)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 12544200349672429731908) (lf 62129856897103)) (node (node (lf 10773348923201055662114) (lf 116560312827956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1135011022429913260) (lf 122610379350171) (lf 141303956054201)) (node (lf 3959791659) (lf 56630687883331) (lf 6913024035) (lf 3350935))))) (node (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 14430036163) (lf 15369789603)) (node (node (lf 1252017190694215698) (lf 3440955) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 131953275027628) (lf 15906611405) (lf 132506789404841)) (node (node (lf 14832345243) (lf 3457393) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 119311307530389) (lf 7449927727)) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 122610245066907) (lf 136904768684216))) (node (node (node (lf 148439304618014) (lf 3522835) (lf 148439304618014) (lf 148439304618014)) (lf 7315365933) (lf 15638143175) (lf 130307497681061)) (node (node (lf 84628054252196339615170568) (lf 3162443) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1466515) (lf 14966989007) (lf 7449976875)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (lf 34638576050203) (lf 103366625961301253300994070) (lf 1144045712428351662)) (node (node (lf 96218610196643) (lf 119860995244116) (lf 96218610196643) (lf 96218610196643)) (lf 4228358193) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 6107537483) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 5839167571) (lf 8389501005)) (node (node (lf 10805821596) (lf 3539327) (lf 10805821596) (lf 10805821596)) (lf 9224218816401005428890) (lf 48934106603545) (lf 141303419314385)) (node (node (lf 26940786647049) (lf 1785946) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 52232909938767) (lf 1720444884026638398))) (node (node (node (lf 117108257235091) (lf 3457325) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 7315497035) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 3457381) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128022) (lf 14698569923) (lf 1135039063399366860)) (node (node (lf 15235113123) (lf 116559507521576) (lf 15235113123) (lf 15235113123)) (lf 8389107741) (lf 52233044189211) (lf 1859763)) (node (node (lf 101716705222793) (lf 139653278580836) (lf 101716705222793) (lf 101716705222793)) (lf 13758931139) (lf 1004422578034032798) (lf 141304291885304)))) (node (node (node (node (lf 17716936713) (lf 3178765) (lf 17716936713) (lf 17716936713)) (lf 102266259734699) (lf 15503909063) (lf 1876069)) (node (node (lf 10671562903) (lf 3408193) (lf 10671562903) (lf 10671562903)) (lf 3959857203) (lf 5436465223) (lf 136905372803301)) (node (node (lf 12684861589) (lf 3391859) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 125906229469349) (lf 139650057355316) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 8191345281055680184474) (lf 16980598971))) (node (node (node (lf 13825851550) (lf 3277079) (lf 13825851550) (lf 13825851550)) (lf 12684992683) (lf 15638077637) (lf 128108474179749)) (node (node (lf 101715094462601) (lf 3359055) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286643) (lf 16040714443) (lf 1630363545496207402)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 119311441748119) (lf 111225344864161882050265136)) (node (node (lf 127005338443943) (lf 131955623329876) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 139103053766869) (lf 141304224522429))) (node (node (node (lf 7748434236364146507923) (lf 3162407) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 6107619411) (lf 62129722662957)) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 89464347826477860678565896) (lf 138553095848026) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161600707) (lf 69825364451359) (lf 141304358887615))) (node (node (node (lf 99516339658901) (lf 3195187) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 6241755205) (lf 66527500754985)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 51132995625029) (lf 1135037413527748780)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 12765570287955625001034) (lf 206716307046488)) (node (node (lf 8560118009301034123428) (lf 139653412798566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182403) (lf 1859683) (lf 3162371)))) (node (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (lf 3288703019) (lf 127008023109831) (lf 13134568226422340206660)) (node (node (lf 118208171532435) (lf 3391811) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 6375989323) (lf 136904835899561)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 8117540287063797563540) (lf 140203907735759)) (node (node (lf 1026919682362613922) (lf 1523770) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12819325103) (lf 9224371956382669815962) (lf 1144052860663316666))) (node (node (node (lf 5570207763) (lf 3162395) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 15637979273) (lf 1044961022799544484)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 15503515811) (lf 119861129461846) (lf 15503515811) (lf 15503515811)) (lf 5033730115) (lf 139103053717709) (lf 1153060609606779068))) (node (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 113263389532354) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (lf 12416606375) (lf 6107586579) (lf 68726792429613)) (node (node (lf 87650737709102135901454371) (lf 125354526933016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 136903762043033) (lf 811091)) (node (node (lf 128104447402149) (lf 1966192) (lf 128104447402149) (lf 128104447402149)) (lf 8338874188302428700867) (lf 122610245099727) (lf 1153061709118554302))) (node (node (node (lf 810733705035423890) (lf 3375413) (lf 810733705035423890) (lf 810733705035423890)) (lf 7583703085) (lf 13758980293) (lf 66528037642281)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 51133264076821) (lf 7584211023)) (node (node (lf 55528894308389) (lf 138549740404776) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 122610379350227) (lf 1693419987324829752)) (node (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 6778806307) (lf 3227907)))) (node (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 15637995717) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 7449862223) (lf 16175145129)) (node (node (lf 6375612447) (lf 3424633) (lf 6375612447) (lf 6375612447)) (lf 33539064487979) (lf 990910679573102740) (lf 1144046262788341966)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 51133398294557) (lf 208915598770236))) (node (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 1044953874094915720) (lf 61029808365639)) (node (node (lf 7969822190145161576584) (lf 3473749) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 16174948559) (lf 7584194605)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010609527555859234970) (lf 999917878962077846) (lf 141303419363537)) (node (node (lf 26940786663461) (lf 131955757547606) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 1135028616763703452) (lf 69826438225983))) (node (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (lf 12416508055) (lf 14295916691) (lf 139104396091597)) (node (node (lf 15235063971) (lf 138548666662936) (lf 15235063971) (lf 15235063971)) (lf 4094074925) (lf 16711884953) (lf 2056419)) (node (node (lf 101716705222821) (lf 126459138850916) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 140202699612319) (lf 141304359002361))) (node (node (node (lf 954862087519273109) (lf 3506485) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849709) (lf 14832771277) (lf 15638257893)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 12544200349672429731860) (lf 62129856897071)) (node (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913244) (lf 121510733439131) (lf 136904835801273)) (node (lf 3959808043) (lf 56630687948871) (lf 811075) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eca5f9c5f30d7219c430b4865800a21443f9c92b0fe5204640880268ffb219422687fd11592fc635a86af08ce11325f7c6c114592c2602e8b0897db06743224beb85ea0a3c1a682b8901f203c00c4be986c60bd45f3c7a115ea1dca5f2c6bb144a247a5f1c4c700ba13fa569c2fb0ee51fc656986168fdf1fc43f74be18d821e725efc925100a13fa5eec3630f412f6e02e82ba97b30f6421e4bd783fa08042b8856f018e032c5eac44b088e28f2522c76101262912453c929114d0dfe1e3847707f10df61bf801b06f92f4e0ac82df05a12f4626d8590979f1edc3da8bcd8b722cba5e5c1b103e92f26240847d0c652f1e0da865c978b1c540da865a973f105c5cf4bc38aa626e25e0c48307f12efe38a8752977b180c31b4bbb89c2165c2c68541008e16d40724bb98a76108c2a04a478b6a291a5dbc4af09461d4a5dac717097e1d4a5d9c40d0cb12ec63b2851a975f1c4432c4aed8aa22bb25bbc6850cb522064408b770ee12eb61f586369757297c3b74ba983520ba25d3c941174b20043b74ba385360b425d0c40d173f1c4c32c4b9d8eee2e6e567891c973308e40104b97802602f25cac3150f092e4e47086fb101224ec3e448c5901223142924b918f3a2e3e55e892c970b0c3c5c24b8d8d2a1e1a5c5caa50a49232649088c8971324f44624b8794921f025c2c55f0f092e0e18a8b818abe1e1a5bfca8f11c12df60c786930c692dee1a98b798d761e7a598c49116612dde403892696eb103c2a04b7391ba209601387fd10492dc61ac832a96df202449d8b6d8dea1f025b5c3090f0d2da6071834896cf1b6c010485b900e216a5b2cac50ee12d8e38687c090af248442b4b61957a23825afc26307492d762a18b5b861a2d66350878696af0d8c1608b55969a1e825a9c8e10c352d4636c8b4f87ea18ca597c6df165d2d36511887a9697288c45e4b498df62d1e2f88642968b17e43224b438be21bec3328644968306c432d4b1f85460e6c58f4b3f8bc22cf638d87d49677103c32c4ad583622b5259cc263005d2926524893a966f1a0c3c04b3586121e12599c879111d2cc624987c090f324c443c4b25964a1f02471c93111c52cbe37080209067237c4194b2d94361bec5604b2b95461f0a594c7050c912c9e1f885149003200448f4b25957e286a41bc929106d2c8e48f892111212c86207853c963f1e4c1a14b1d8e121f0a40ec027019e207441cc92b10712c6e365866515152c46588887696331c143e04b17957e1f1258ac525093a1f02589c7010f812c46404893b0f892c3e1b88342961b248c479864496170fdc0104b09898e1402583c29b06120b9a42cc3530f41200e4018858960b1d7443b893d12192c0e34a878096031b9401047898d421e2257fc5c50f812bf638887d695f710542a04af98956115a57bc7a115eb2474579c931125d2bc62a7878695df153c3c24aed89b214f2575c5530f012ba63508acc95cf1e342c84ae58d422b2a571c5db0a812b862048a3095bf1a843c14adb900e22023c4c5530f1122ee56d88ba95bb21e456dc7ff15b324743b94ad7923a24c443c82bc95ab0a6c18282e8900b20144604ad38a02239e4738909117d2b4646f887e959f24c445d4acd8aa61e1a565c3130f0d2b2630d8ac7949e21f2562c91b1587202449d8a9c95831f0c55fc91b157b24f449d4abb8c862ae6547891a956f247c4908904956b17642a04ab39276202448d877290a724644294ab18652220e4048882955f1a14388865e955b103c54c4aab8ab21e02554c3ff0a4a127c3214aa78a4a1f24552c8c9154724844a04aa18c062a7e207865c914724644514a9d8e0a1f0a54dc4cf0b8e0ffc2924a9989b2153429e4a978cfe197252eca5d10f12a5614d830905d12a4e20786890aa619743b2853c95230a3c1ac82b8951f24f44764a8d89060082545c5f10c3129ae23c8a6a951313642a7853a8487090c1014a87914e24a444c4a858c6e18d424286dd004129de2598a7695071c74259802e950317cc35c86ae94ff06ac345865c94fb17cc36086ac94f717cc3608a2d0d5a29e649688f7927a23da53bc267005d29d63f187d494e717cc35a4a7188f608c40104a6f84160d22536c6f313a929ae23d87b294d31da419b859094cf081c1a24a658d72274a531c6070ed5298638b87e10fa9297e4718a5d9262247252dc95500ba260a479c90911e528a6514800494b3014427f4a5782d618e252ac39f0bc61f72529c113068529460718590949f200c4734a4d8abe2552525c5430a7227fa524c809117128ee00281791475291e2d98020948b155429e4a438fbe1f62520c16b02d1204640e87f580321fd44084a3f8de619123f7c7ef000928f60028a3b80321fbc494880e947319c430c4a37804e12ec519ca33103528d64538a33925222c2518c767143128be3658a2d86c61e7a515c40f0a711016202845307ad28a601387f312562072513c81d004d28963ce8a23900224ca510c90d127a246a50fc1ab0cb92876049853c943719ac3b84a198362197250bc6710ee128560c082d0942701cc28d4a118cd619c44ea860313a5283e4ff8772941b19ac3b74a0b831e18da504c9870cd62622503c9ad0cd626ba502c54313fe280e1fa8514940328044f189eb0cca27c2500ca0113be19ac4f04a018cce19c44f449ff93b226a44fec5451371) (q (ReplayFast.packedGroup 6 0x24543ae484592221d7241ec9130eb9128645784a08787225c1e1429990e60a62413c86f0531208e4388298904321d414c422990d208a240cc8670451055e4228156820320f4080403d904e00f2013c823004d205641080268033206400c4813902600623fdc815003100163fd80048ff31fe400247f78fee00126b9c66b0cc619bc4b98d71831e0fd431b87650c0a181c006806d0a3a1d9c16981130c7608f4243802098e719946394b7f8be22dfa640c60919012eee3c68bba941f283c4ec4d6f8f161daa630c04b18c1330e2748cc297bf0bec5ef4c7f89d231fa502c76d14092f4e1528bd2965317e45944d0b8cfe342a689c2a51a2534c618b8d30961f0a745874c5f8cd2317a5e2c60b17892f1e3058bc694c31e2c5304a7f8c1629fa534c76314d134ee34a8acc94ab08b469d42438f26295210bc2170485337623b8cdc932b27444ca4d6d8d2e1e1a6b5c22b050d35a61518d169acf044c2e18d65803e0e0a6b1c4170cc131c663887c29ac312d425387529abf1d3425487549abb12cc39248fd921223f26adc6bb125d35660ea843c9aaf20043b94d558026030243dc92110f5354e2678b8a9aa31abc48e88f9926223e26a7c3eb07ad35361f9863a925f1dcc497891c9a9704dc1a14d49899e269240dc81b004d351e118820c9a8b0dac3d048178032236c40b4d438b92350626785249a3b347439547f38fe6001269fc9ad0e0a26d244dc919113534f6020810300f934ee0ad81989a7309741064d37845a083269ac16302c20d02699c75f0ece181c63e4d318026157c05f492f926224bc3cf4d2f845a0d02696c7610a7528ce51980269a570fac3194d29880e14e2693c5d90fb93496270876a9a471a5c3c149018d96347a476c90111d9348626789a69a3f1cb468ec79f1a372bcc4814d1987e618ca5b3c9410f811ba636e8b668dcf1b9c00f86e898c30134630489f9252227a68bc1b105c923c649088f10c8934563398c369a2706dc1764d11803a006c3754d0f89b616bc3db8bd11a1b163411e810514d60082685c6031a13103432e4d078ba61f12611c60b18452cae59588f09a0b25b44eb89dd132e09e41c583aa987b0a8c3b58341068e0e6461e4d03873229da680c261041933fe2dc85b70041078e0f281e3088533f6247852499f7007400f837a99f304f41d24cf78fc61e0267ac2d1059a33ce087807893a31e443ca89a2932b27443c9899499e31f8c5754cef8d3a30b2487c90f0eb933b60c1863499d71c641ce87d699d31a3c31d4ce787461f62672c23506f5338e26c854f0a31337e0bb8cdf18bd338609c854087a716442c983d308ad206e494881a99bf2b1c15c4cdd878e115a5bfc64316fe185a66dc10f165d311e3ae8c470a4920be3f687d4810f009c043882111fe20ba66cc28f0571335e040852a99ab1f7c6504a2584f21cd2472c617144a2392669c6650c2d33463ce8b4b09f922f649088bc999f1e546444ccd924223924a2c8cd11be25143e04831924220c2635c78518d61e1a62ec5f10cd23172639c6cb169231cc3ce4caf8a9a32ba665c06d059d332615380e4998f180c662c29b0ed52f965f2876e998700240238c1c9983190c1fd8c96997f1f843888ca0997b149432188f3119532ee55f87c0997332943e2491f8ee2247c490894116312a8e3ae87c11546244265bcc550f8132d6344878699672164658caf50ee131d663a8770995f13645154cad870a0b92655c67d0cb524ee49e893b19531bd43e14ca78c4a1daa652cabf0ee1328e1fd852499431e2c3ea4c9f92861ccc483c909120d32763b78c9b973613f264cc67f0c65325e26c8538992b180c0c786810c6d2b4648e87769183230456882ba99270e2c3e14c918d72323a275c007001613aa647c5f30c31207e40f8026991b19ec3194c8b8db2306a644c2a30ed5321e1f4851a94f329e43574c85841a0d12641c40907ad3206319864d07ad31fe00480e3183931f6106834098f71aec3964c7986b21e8263bc59918d931d648e87ff8ffe24bc5ee4c73951e24b2638c93b120324f44804c6f971e1e82636c6bb0f3931ae34d87e898d31bcc2fc864298cf0a8c1a04c6380a2318a632c06d05a52bb60498aec98c70f6428d4c6198921daa62fc177151531760bb861a98b70a8c1a14c598fca2bae34d8aea96df2dbc48d4c57881e1a242a9844098ab2504629c92111e131463448780989f152c02e88bb917613fa5efc54b00ba2f7c3ba4c4d812602fa60fc54b183d312e14d8342921b0d341954809901224343ae4c49800e00243064c47918e24c44874c4587a20f2c21e4c43870a1f12620c663088530fe5c4891a987b01340734c3b81720b740604c39861e1e1261bc2790e5930d626384fc9867057c3b54c3189d20392617c30d05d130b618987829857131c27f4bab97561862614ca5f0c3128863ae8a210ee9309e3af8c25836e1982611c1b70cb93086331843c983f0c043b94c1d88ae165a60dc78b0fc21ed260cc78b0fc21eca60bcadd05813056306876a91270eb4403c8071125304e382864298232d2c3d24c0f8f261f5a606ca2317ed302e0df872c9447288c4724bfd86122ff2604c6670edd301e3828644980b06dc0b44c0389a21fba600c29b05a52ffe35b87b897fb0a6c1664bfb8be61b0c1f0861697f31a0c3f2878297ef1b043cf4bf58fbe) (ReplayFast.packedGroup 6 0x1e02715c28f1c1938a617782f70f0a155c4aa4e278cfa1a3c712c9d50df6275a711c2f91bf30a3c6fc4e19857a1d5c279861a8d530e441e0c70b0f850d562ab8c3884db154c3c2422981920f0449f8873128e2f5c300844708921aa43f987ef101e289c1aa817304da08a26e8c5531605318e26584cd0fdd247e6d784d9123e25b44e9898302ee0a3c63189d905f219d43b8891d0be63862631c54f0f0a387c33182ef0a9e0a3c4b6817709b217cc631888f127e277418d838b069a1f0c68287051ba1388626b87f699730e2c17f8cb89c0f381c3b84e1f8a9e1e0270ec89907c5386e34d89f49c3315346314df38de63452631c8e310f2186c63182bc923f36bc6f9891f0b8a27744b689c713b2260c17c85cd0b9e38466578e1113a9385e5a886349c2b13642a88e13812614ea660c7050bf21dc449188f3198138463378771123a055c4914e0f8bfe382e26a887482af23cc14785f910ea135c26a8e0b0c8a1c1c40f87f7040205b40ab4e0b8342067c514491f9be636bc26c891f13f225e44c782f9051e382c4f7866f0ee2247443c83f50a9a146c0288e0d869a0aea705c6030cfe380a5a8c16b17d5247e6f98daf13b625b44ec898305f22d4448f89d49c0b32ec3b84b518c062dbc702894110021dc433b8b5096df198c33d877116de275a48fc66f123d38266d887729c0f07241d54e058c061f043788b3a9c0732bc5568b3b096a04ec2f54e0185f21dca6ffc6370c6608ec0c94dfd84f20eaa6fdc09305cd37e61aa81cd82e60ae20d2c1cf039a05340d24df7913e22626f9cdaf0a9e2c0a6f8c8a7101d378e1a587ba9ba71f045b6870513d136be6e98de313ba37c44ff8da91be627044b4897f05f236ba6f9cdf113fe36a46f98963131636ac4a0880105fe1dca6f9cda91be227fc6f9828f1bf2133c4b689d905f22a8c5078df713a937e614789a712d6273426382f915461dcc4e48df79236180c5c48abd0a4a1f041fd86f10cb12316462891a9be7260c331828f1be6133c4ec876f123a246c43a8b89157a14943e0863f13aa19ec6facb6d13ad37ce33189a7139a131c3b7891d123621d45c48abd0a4a1f0431f89c90cf62db44e54df193ba26e434a89831b520a3c6f8854318a237cc2638aa313a937ce4d389ad099e2a8a6f8c28f1b5237c426789a90f060bbc6d58941117a21ec46488450a5217fc300830f12aa01740418c2b05761fbc2cf859b06aa203a6f8c28f134e131c55189c90f060bbc187895300ba36ac4a088bd10f6140415e83d902d62ef26f7c1130b79378e6e98deb1bc537b640389469bd71a545554de784f20bc41d54aa38bf21c145514de58c0619f432c4de39ba6276c4c18de313b9229645284029bc736a46f289c112d20be46f1894110021dc433186770cde0fd44df8de71379378e3e08b6d0e0a26fc6f189bc9bcb25b46d48de50bde36ac4a0880113b20be43b889110cc62d465a889d69bd313741f783d69bcb25b41478de510ea133c4e34de5923a24fc6f282f90ee22444331866f13ae0fd44ea8de78db2180c3194de58f822db438289f113d6378e36c867b1bc3180c5a74dd39ba6274a6efc393072220426eec76705cd374e6d48dd29bb71a0c3c14dd98aba30e26ebc0cb147937562ac8c509ba727744b68b111305374634189d49b770a3c6dd896c9b7336e448e4dcf8bf2277a6e6c3e5000a22726ddc5f31b75372e14788749b9325042f988449b8f21bc47b8bd70d5d37166da80cc9b870c3c3c14dc18cd21b144664dbf927e36aa6dec875127d36ee3ae8adb11b536e62f988749b6f17e443a48ab8fee22aa588c38b1622236a6dac839144d36ce26785289b630bfc17a89629b5f1dcc48d8dad957a36ae1c587c491b70d3446d4da993ba271c2e489b89b4f17846d2c5e3005d368e25384b10881368600683d10a79367e4e98d9d8cea25b26cdc42d08661d3a6ccc6e90042365e1fb86389b2b098413281689b2706d43304d9197ee278a6c7c6850cb136362588418980f17e46034d839b06362e36089e69b1327d44f78d878de61ab26c2c13701c9360e6bd89e69b0317cc36086169aff279c6bec35317ed35ee2f986169af31aec36089e09aef00a42f645e9853e1daa2f2c5e9005617926bac13b013935ae1f4843a99bf24c44ec4c7f8c1219625a4c6730cee278a587c29f0ed6057c166493d859e0b5414f8194926326e42a48954923324644cb492b8a36044428a49298542137c3b5492181320b9a48cc79f06b2260a484c0070542242248bc65b084e198248ac3590d96243c489cb4d0f3d233e0ad88ce922319dc3b8490f82ee2a42484c06d11ff0b4416782390329237e2ac8cb491b70a3c1788177057123462ac8b8c919f08b40c948cd82ea2a2a457c66919bd22a63ca8c7e912f19945a448958f1e2c3a445c2551ad500664458018800b222c002402791b6009a40ac8ff10291fee47f87fa8ff323fc3fc48239232208a3fbc9190fed212e48c884a905b24644164829923220a2406c9191019209e4958826910b24ac454485f9256217a424c92b10912176494885c909f24a442748459242211243ac931121d0f0e49883c290e724c4468487192622212250c93d094121be49e88ce84532254114403d912a00f241ac8951069040646f810090d3237c4664819921220620abc90902ad1d7648b875c90cf))) (q (ReplayFast.packedGroup 6 0x150c33185190eca18d2743c91d123621c4742cabd0656159c3e24e8393b20a3c4d4859d099231e4499892d1002211455e8a0f0ee217bc3e186630cde1bc4740cb3b13a939f61fa8bbc9cf3237431a4e4d89b2146a43ec10d01810d565c787c484530d5473e8979136a08a417c82f713f237644b0422986aa39f44da84db12f20a3c0ab83591c9a27e4114893310f60aec48789e700a226d42ac8e70845326d44bc84db1c9a27e41ac8c79045221f452789b50ab2166428a83d9140631444f38c5d13dd39b62f886690c3508a62cc828f057601441144e4d936a0a3c1ac888113ce39e41ac888113ce26d463c85991c9a0d644da888113ce0a3c7364e7f8d5621d273ec3550ac6055c4b6838b05e220761478359156224cc496887b11062af415d832b0f861f1458e80f100661c2c092881c95630a3c1ac8c790f3e11cc5588e7b01e603f41958887857621ec4434e7b8b521fec46b4e79926621ec40082bb0ee601442a18e709c9b2b6c4938e4d0ee52ac61478ab09cef288c3cf4e758e12206a739c3f50c7539c61fa851a9cdf39343b9891d10f239b615d80511c5d39ae36487f49c9b150c5014e2382da28f2353c28f1bf20aec3fd80331076033a27bcadd1c450d564ee8157071625b43538e4d05e20a3c1ac8e6b0f8a250449f887b11922bcc43882bb18f20cac02e84f109ee04844aa852906aa26e2735c28f06b204942e9832b1372221c43d82bb00ba39a61aa89549c9b25b42b18e6905e20a3c1ac870b1c9a1f0a734c96d0ac60bc414783591c922c74726c941127e21ec579887106ae37e463c832b0b4a393441b880e9c930a3c1ac8815103620ec7248c790f3e16942d3880f156337e410d8ab110ed39261478933125a21ec4418e4d06551a9e4b6828f06b2276417c8e49123a246c5798871157a1e7c19486a70f8539264ec896d09da3922726c28f06ae0aec02b80ce899b133402b84fe962b174458a449d893a14925c5c5d117162d8a724c7730ee2283c2a5866f09c239064aa8e5913a90f6e40d83db144d055e0ab89829c57262437d89869c0f1e343db87b50dca291a6d7c68516750f6e40783db0fe5224e2fb85f50fe5055e0ab831b051e27744ed896d0f1a224c4d484db0b5e2bfc3db8d0d13b20d2c2e282f91b5636bc4a0489393ba25b41478563069a0bc444980ef11b60aec4e9805d1cbe255246ec60310ff1c144ea40ef85e20d341c5828f10ee21fc43c8883157a2014447832b06521f0c3e283ad07560494127849f01de09cc40d8a27104a20fc407883911ba051406785d500ba151c2698c2b08de1402449c96d13ba0bc41a6838b13b239a45f588931282251c40088071c0d224e4b689dd13b20e2c178834d1102274c276831b0f861f1471589ff141e224c49386d9100e3412715c9dd12da0e2c3e285c50f861bc41a6828f05e2276444089d31cd20aec02e89550f1a0c6c29084e11c8234343da8a47046a224c2a18e2b112239246824893893e0d343b98e4d124e047c4494e6993b213b443b8adb157a249c3e28a0f183e1dcc3b885c512aa150c5c34e678dea275a265c4cb099a1fca732c5530a75398e1ec86369cc313842ab8e129cbf157c5814e5d898e271272dc2a5054e003272cc0931641395e2708e510a8239562eb802e964315545904e538e0a27aa728c417005d393e37a89f09c9b1e342b18e4c87770eec43a432f849e0cba726c773123a21e41ab8871051e1ed43d9834b0b320cac1948d0f1c97133402b88ba87b7132c1ed84fc9c931a443a64e47812639162aa853a9c87154c6284e419c821b9436c8a471a1a138437a89be9c8326ec2708d0d0b6a2cbc71fc6f513c138f61728e3b833a301a71cc553088538de26385289c6b131c4224357851e0d5c719c05f057538c635784670d6938be1fa851c9c5b180c33d86349c1f17cc36186ae9bc7337428e488182ee19d44408cd89b7705dc30f4daf90f6200415d877300a2150c28c4d0f849e2072686c78d0f6e1ecc686859096df12b466e4aff8f1a16bc3db87b3047a136c687891f021e008453585950082361248fc4db0b5e08a62ac851882af260c48f8daf051e26a44ee89db12da271c2648dbb13b20be40ab887715b62af440489270bde1dc43b986630cde150c2a589d512aa2cec5c386f115fd055e4d4896d138e38a44e982f9099227741478de3045217142e685cf16de0af40b588bb0a86152c4aa8b870ee224744918acf02ae140c4ea83d90cfe2ef25b7c9c70b9e17342e289a912da0be4264828f00ae01744aa8b6f0a8638ac4a08b870ee21aa648e88750b9e173470786a8970f2e1c4b64e2b92da20043b88b878cde275420780930a7d2dbe1478773123a246c5678875157a13f41dd86a98c021fcc35442299352271c4b68e2913a6378c17c84c913ba0a3c11482bd02d62a8c4ea860316de2ef459d83d90de22e1c28142299352271c4b68e2913a6378c4ee8dab1352015c02f89c709920a3c4a0893f108a21cc2b882290add378e4b68e2313ba0a3c2cd859f0fea378c48d8e2b157a17342e786a98d52289a6f1c59905f21dc43b9867709ee275c15d86d91bc538ae4ee891b157a1f143e0839307221c245134e2985f213241478db98cea36e43b84dbb923e26a44e384c912da0a3c6d785211c5236ec4e9835512aa01747158877101217e44ea867d1786) (q (ReplayFast.packedGroup 6 0x185a77cc5f70522211251dc171147532b61d1809c98e706746564c0b86d21b5c3cf4b7f8bee0a4443a48ed8d9617c433286fb181623b43218b7f18e623bc629846f11c62bcc4828a8b0f3e1cac07f822300322cc445b84ba91db1bec60587c311da1f0433285f10d963be44828903199a2bcc54586170f3a1e7c23780ff04463bda77ec30905c93be637d8c0b0f82126c3e188ed025219942f886cb0e56206c4588ef90c2e293c49a879d1df711ac25d4ef9893611a425d4c0b8df619942f886cb128224fc4a18ccd18a62bcc4838a8b0c2e2d0c605879d0f3e088c0a6846f01fe205c4268a2d02f53bde3fa8ef291db1bec33286cb04a2091c5a188ed0e593bd62f0871b0fb93bce24d8129144d014e029829305752c2e28c851b02262c2a778c013087d28fe2fc8a3e9ddf19d43b84eed87e2055a775c5cd16c53ba61ec85149dcf17343e04ee5899215c2771c03f00ed3b8648e87709dbf152c02e8ad314bb297415d4edd8a8a38da76dc67112dd3b66464852a9daf1aec68f4eb59d6a24726efc5a10b46377a76ac8010ee13b4e40288669da309c41d54bdb85e62f6a767c4c712cd3b3611e837a96e719cc64845d596e61752765cc0713d13b2645884ba9d8f2fcc762cb6116d920f6527883c9d87241c395439187223b0638187c296031b8c5804c9182ee324275fc4bb003222da75ec5f31d731ae430b4e818b3613f273cc4d91405392602e85009c1b1a0c3c346a9854a1aa26fcc35b1bc31b4c3cf4c0b96861b2c6058a8a9107220c4c14b118bfa067c322427584ea2ac635f872c92771c144c348878cfe3782441c03d13b9207626484fc8d4f17fc3fb456787ea055e26c854d0a29049627b8e2e8233136c2d7851881df136c2d78a02807b0a3c0ab803d12da24ec4ed83591d720e2c1788567135204643e28b1d0f861c2c44380ef126624b449c887b1106201c1ab832b075a0494706814481df0e2c08c87c305e20d6463c879f0b3a1adc07788db1522274c0b5868f1cf104661788359051e250449f894710f62bcc438880706ae31e419583ad0b3a169408c86a68acf0bc41c58359051e13b45588ead103a158c6d4854f0ace31e4499887b11b60aec4e980511ce12ac627682f107160d6414787c51622250449f89d310f62bcc15d8a911bf22ac4028816b02da158c740488786b20a3c17b8eaf10ee2b6c4418939065631e4092859d1c91159e14785990ace338c1958051110d3aee43d82ba9d73055c01e893b0fd13ade25d87309a0b157c5c6493b92da0c6c3f289d707160d34178893b1a09328e2638ca29d6b2bcc5bc4eb38d2a18d2758cb4d18f13abe17b8bda9d5b136426d8da89d571a6c3c34ea989a21492753c2750da61cb2752c35916f13a8e26788749d4316542c88b6f0a293a7e2ab87869d3b131c2924e9b8d122cea49dc93b111932d62af8cb49d330d2c1954e97871632a2515c55314553a561c58de7869a379a749c4a509853a466c285949d1f15645014af98a9e2a2464b80990a9e136c671851509ee01dc1e2858f003a2be2714ce290b1900f60ab803d0f321f9a70bc70512e100f601e894110f620044ed896d13b20be43b886630cea19bc33b89d313aa275c30186d91c2d384627482a70ed5220633d86030db218d2197c5f313c500f601e89db12da36ac2e2888112aa0cbc70a8da897ff17fc43a432f92aa0c6c2e2832f13b522062e288811b52171444089c70b9e17344ec82f91c21220604f89d909b61e342d7859109ee146428e854307b22b4c48e88e311020fd44e9488185f2220433a8dbb06962ffa746c6031d1d3a1638289ec9cd304dc0274e29826e1652706c8151085380666e8594970f06e4330482d8102029a354c1b305c913de081804100ed0cbe2ad84db0f1a16bc28a851917a21634065c10300820394044c3c708ee00ac22b403d93b236ac4b682f913520a3c01e805d0a963834700403d8b8a26a44b6828f1d1a271c6d485cd0b9e172401e8e8509ee3804354891d0b36159c43887f51cd2289c19787c2807b25b471489d30992255417c828f0a862e1c3b8891d124e21d42f7838b0f861bc474789d50e1e17f42fd8a27103e1fcc41680cb00ae022401e4e8f8cfe2cea354c4c912da0be41478e011c961aa2746c9550b8a25b417c89a90ac63a347428e01123a21e4438838b0f862c741a68d0f851e0aec195832900ae04946874e8d8a863a1c4fe4e8b88e61fd2744c6f5135d383648e88791c193a1e2708e129d0b0be43b98a5d06ad13de17c84f682af055c4c14e8386b61e7c10d83289cd30e4c1c88a269c4f1b5c4664dad8d921e7a0abc9dd02ae25b246ecaf318f108a66d6892c82af0bc44b68229051e055c1ac89c70716237443b8adb11062af449c832b0f8a159c63c48dd8716237473489a9051e0d6466c8df90576243c0b5816d00a2274c740892d157a1f0c3e28e271c3e36a2740c9c7051e0d6418d891918f21adc23985990b46204c6718da913721f142678941127e211443885ef065618d4065867d0fee17ec4ea4e69938e0a3c1ac859d18f224cc496887b157a0aec3e2805d1cd236a246ec9c7051e0d644ec888113a63a0c46e8c791d0e21dc4418e8491bb24cc4968801157a1dc43e187c50cc619bc37888dd1d0236a2743c359051e0aec0288cd902d60c6c48c8c790d6e166474387730ee2) (ReplayFast.packedGroup 6 0xc3456f50b3800e056467a50b18bee053430c486590ca068a82bc6710be6415a5bbc71116ed42be38787c304a24272856c8e30c2d42ae0048076a15331543e350a798de1f0a852c77d05cd428e11082270761087e10f827aa14317cc5d5509f86122b3284ec5f10c89426e14d8efca1331e3c644509789c2322284ac6c10be62fdc30c9093869605ac166509182b20652847c2ff1ddd4236367880ea117250c3e14c718dea31c468a4a578d6e295a844c0f90759421e2b286aca10b168c2d087f4a1071f140938528a103131c64e507f86ce41f62d387a0a0f70c5465a4ff584e23fd283cc6d304ee1cb2308c61107c941de0b08348a0eb1aec7cc507386ca1b4c497507180ba0b02837c0850ba614a2836c6d30f3e087c396449d893e127258acb89157a2c52835c4e901c61e542c8506983120b4a833c38d0e1e1f0a832c3d90c654106820891ca0c70d4c3cf506186ca0eaa82fc491093e1caa50cc681143141761e4876aa0b720fc0a250598cee30da82bc6b917554156168803f19e9414e1e88418a0a30bb40ee82e6a09f1dbc826ca5f0c35412e0a083aca093038c1a350478d821862822c59d18d9239636588e4a08705941724cd18d763342820caf3207f16743ce503d8abe156403f503b87960fe281cc0e30b2940de5278935145940d62678dbd1f5940ce0d8830b03e90a663fc8298a0631adc3a7502f80e61462816c4411e4e110a815c69d20530c343c1502786e20a741a050258d721ab2811c2e91f3e0b9a810c00900f1406616882cd021e406280fc29d059a40761b6836f0041406e14f860705a20b3431a8637021e121480cc23d00413b061238ec086bb1e743d086d106ba203a80bc0150879404e26c9012a02b181c31c50138a9e1452710c4870226008226ac4d51c41404614e8f3a9b8b0dcc3da45758aea15bc09180f31b89403e3c787b70f660dd4597500d8f6e1eec3b087630a3a18c4169500b999a21ec784861aa0131a1c0d7865aa00f1f0c58e8fa90492289a802c65b0cb21024801c1b70019400650b8a5f17e53d0e26d8f4317a13ffe0248d749ffb1da417282e90272027279ac4431e6a10fa03dc04500f53fee08780769ff31f646ba82ec9fef0b440228cf49feb09dc4084ea9876a3aa27f9c113020e0d127a4cf4918553b0e76189229fe317243e04fef8ab601da7f6cf5b0edd3fae11a82869fd304140724fe78bf221127f2c763059d3f8e2e48cba9fc3041c0734fdf859e0b4c18981949fbb174c1c787c69fb30d8c3d34a3b87c20f7c51d48cd8a56126c294411f951623347ec40a5810a14a408f80a49fb705d47ecc16f14793f5e0b8829105792e6e5cd85009fab026c1734eb19d622a42249c49309753f4e3f087d69fa31b5c7e7c3650f3d3f36099809c9f9717245b64fc98d0e2d027e3c35f02f20b027e2c52b033a3f0e04082ec9f8302142e58e369f7f246c55e8fba9f7b0d3414788ae9f770e2c54e4fb981360bb202cc36b00b20b027dbc5d116c53ece2678fb29f6b09ac1d54fb38b9214a27d8c39b181d3ebe1c788109f5b17243e24fab8f161f843ec4fa9823a047c3e24fa7895e115a7d2c27912222c8c1d54fa384b20a1a7d0c7dd0e7a1f627cfc26303753e763798f989f3709940dd4f9984f20d8c68f4f9584f23e527cbc6910c6d3e56379872c9f271a6431d4f8f84a23e3a7c8c155029a0ae27c7c24507553e361b882d29f1716743d04f898992167427f41cd86be07327c3c39d06813e1610e83aa9c9b15447264f838936190a3ffc7ff111d0d562ce85c906aa2f727c0c36307553dfe10683469c4705cc7114e3386c238ca7bec77316460eb27bdc78f0f713de634587869dbf0d8c76f4be384c20d22460c05d0a8e23045f14f77857621ec4998bdc9eeb2cc425d4f739132202c007805d07c536ee36a8dbb1ee311bc3ce4de186d237827b7cc3f0a553db62d78f6b89b614727b4c5450ee53d9e360892e9ecb12647b1c3b708993d863b087d49ebf156c05c483d8ce620f27a5c0291e953d763b88f5b9012246a7acc2fb1dbd3d5e2a28c2a81ef0ebc07b83aa9eab11a42358c3481eb3d4c1d680f901ea30aa7a9c0ff01f630aa5d2cba512651846579879d159e21d430884fc9ea319d40bb8c2998521dc22fac5f50bee1fba7a7c3170f09244e48982ba9e1705dc33982791e1622441d5412d818202f409681469d2710fc74984429e9b1d9c16b877f0cb93d2e01587229e9313340bc817100be3d1e1f083df14793d16404892c9e8712b42ca4f418262051a79fc3030ee5323e0bc8c8e9e7b0c5479dc073059d3ce600e801b0ddd3cde34d84429e6b0f3c25284189e670ff41ff8a289e630ddc1bc8020951b1ed43d9837706f22a32797c7b50f6618d40898b989e5b2bfc2d787b70f660dcc1ba84850041392626385471c913cae499879e9e53131c2a3805d11821402793c3c508313c962a38be29e470d0c11783489e4324cc5174f1f8e562adc3b84f1d8496054c1014f1b98960d1c12f8d469e33063c31a4f1784f219dc3994f1586c60bc40bb8f0a9dd317bc3b28ee90c2d3c4e33985f30dea185c788cd151923238c481483d8be620f46484f0f86ce050c1d84f0d8f3e1e741b3836508d63afa785cccd10f61864784c75905713c1e1cc809c9e0b0c241838cde9e071e4c1cd83409e03118c1f14eff907a)))) (q (q (ReplayFast.packedGroup 6 0x48ae38d871d005d48a60c890190c71489e6d384e30a8148961cd87930fb9488e140874e9ceb1c2c73a4f6f8a8a131c7b791b6a44333ac3eb8717005d487e03782cea43b06c417450078e921d0411f4e8b86c6224449989411f020eb45168bdd0442401c07c8e8aa437139c90cc4e900192cce1d58b330571485e187830d002948562a78c96a4271a842ac830d0f0d4846182829b2031483e7fe81a90019482e5e78df9241542de2ac90b6a41b0d2c1a68b1f1335482e3da87b30b6e3cc2904c78f0ed5481e0b482cd240b08bc1075203874206e48b4876305c948060c18636996f1c1465b8c06a3ff2a744de514183020b32842c7b70f6637e636f8f30960b236c2f88b049bbf062431c4393a28224b21c8c31f0d5d0d7648e891b15e62af41c8908506ba1c04773435d872637e46ef881b06b9421648d8abd072224745798df90f8a2c742e7881b144e42141ae51fd802a10ea8fdc13b027a344a8fcc2f50ee147de3b4818506ee0b4a8d9c5f9236547d638e87d6a3db17e48da4d97a3da0ddc1bc8d96a3db1da43b082d323da142c58087b8a3e70d1c09a80e6a3e30e5c01751ef8b8a12c43e086610e0a26f28f6c76900ea0b4a8f5c7dd0cfe1c8a421c843028947a633f8bb28a131d843b2863907ee14248f3c7b923cb0dd41b98020a3c71edc3d983751601478622388109b2f1d940108b011b2d477e3f091db179e0dcc67f51dd89b226e28edc7e1201d47661cd90e10fba0bb41858d74a3af17cc5fb86c114f147563b087650e361f742588660a3a70bfc4b44f8584463e128e8c0e7004204d41b991cf84120d028e6cabf1925472e3eb87d904c212d401751c980ce43028e3d1c712de19bc4ef51c78cce19d44b84fe1868e0d0409a8fe09eb7131c7ad8f68a38b1a1438991c3881a197a8e0c5f10cce185a626c30b1899093e138824f0e6146fe2d885ad004146f63b484dd09be0b440c0800ca37701cc085810d1e761da428c51b985ea286a8dbc5450edd46d614782f523673d6c50d51b1860e46660399198a08f17cc82351af8692041407351ad85e6014a8d5c6050c0e00328d4cf310f6a469e11d82d2a34b17748d1c5df005d46862f0802ea33f1fcc3fa8291039946763eb90f705d9466e67f86ec9e33063c78c8637090a40628cccf3b05a2465e11c919582260e028c9c23d04760b528c8c689087a10e42af8014a31f1f5c3ea8b3f027a44d28c6c4e70042291c228858ca3173cc436c8d18a1fb0ba432e90fd0cb546262a18a0d13a9346e68d872aa30f12bc8c2c4e10b2e2ad42c69183820e448a8c0c793073a0d0413087dc9a9704f46a5517f854e001c54a8309007e23fa3e3c7c718aa4272854c6fb21522d0a614c671185145f608882cea2f70fd450186330c6e24ac243917984760082734c7670eca04ec734445589560f3422a5177801608328bac68b0cb52a7e3468a9ea2e702641765171830636528b7c2ab22db0aa4006516b801202728b4c71d0fb9448e0999122a2cf0b8c33051658d7626228b1c67b0cb545862058538a2bf0d4c7c5515d874644d28adcc6d131145661b282770755455e78e885d101d455648e8af316f5454e0098560a2a31c5c3ea514f84fe1d420f3c1e70029453618b8d54a297037c689800ca293241c396514783f21aba8a2cc93171e418a8a1c1530345450655e8c92a27f21d449f87c8a27b00c43f7513b93121bd44c7513984720d0289bc1b90cb544d61d0802ea26708a4831513184c644be1d1802ea25b3d143ce512b933205dc4b251298b2e163408380e4a24f006c2e15125933a1b2c4cc5123808e0392890c7d921fa1f5288fc7230fb9446e2f8911aa23b26243798986a237190c88cc6690cca25ca88bc9a90b3a271a88ac421084a1222889c47908ad44461058340a21f44342cb858d020e11fc2e1510d894611d4261510b86fe165c2c681070906170a62ec3d918b944260d682e4972f051c0a48109172d441e0878382a20b0c341a481610375440e1338722a20310fc220847d07f143fe2a98538a1fb04e453b50fb87b210fa87cc9bb137e25a41b186cb05e222ba87bc265005d43d604d853a9e2706f48794c8f8d723c4a01ec2ad007924863628c8e8e430a9c490471f820600822dfc71f005a1c822ddc5bb003a16fa785c2f11e1543ce3de8882807b1ef401e4edf86023b7a7a8c2f91ea140962f990249f7b0bc47de4fc18a8e3f020e6c2f10399304e2fc8c129b431d946d04e278cd2389a804c7152011364e3058d9299d71e4c67550278f1e409a780c3b71e013c0e1518f029bd318146f450f1887e129422150ed896243b2877c2f1122943b6344865897672ecc0174fcd808e3f32461c067009d20d641a88c2a1d71c4474650e99f8614aa692c78d1a49439e003818919e94396154876aa1c713643b550e185460e6c17250df8536024c18382e8a1bb001c03b50db853633d482a80072045436618482cca1af1e543b5491386b2244a86ac30f1a09434e039831105a143461ac879ea19f2bcc51650cd8f261daa865c67f0cb5432633e878696b30c5c5ac50c7949e24d45f04b958abe2e52862c15b0329430e1b887b8a183156c28c50bf974a1e7a55ac4e1156942f600083e29e570d8c78a8f2aa17706a417250b9808e164213dc3090f05091e1d683b1048e09ea85bc69b19ed2b7e1898adea16b) (q (ReplayFast.packedGroup 6 0x1f1e16682d3060e01e20edc7950552076c3e384db1e860ccc06d833d0d420fc46198020a12f0c4c8a04f0b86260b32619cc33005a0a2411f47c783b61a543e34e1b93ea32dc4f447c783b60e6c154879500160e141ec866307f20dfc00e801f08fa10cc21b841f0d121a8460285c5257e1d9484b89db21861ee40cd834b066205a40ce8e1b0f8e3c2c960ccb713bd3c2e8548c8f12e11f1e4f489e10e0a1f1a70dc9f512f2279c70d8f0b131d425e2e28799212d373e2f98dcea57f175c15487950b2a0ccc61985c50552001c87285ef0f724afc03c92c905a6425c4c689f3138627944d9895f0d72131c02e87f0a57f1fa461c509793ae1fa484b8b35130e263c4768984a19f27ec65b89eca12f433c4eb893f050f2db44ee41db83b60fd40ed839b070a198c143867f1dd327fc4eb89d90ede246c55e89dd14da1f0a602c5bf096d0a1e30381dd8f2a425a0edc2870f2a3d0c19e833325aa12ac2c4844f01b6008421984af0f720aa41ec8663180a1a8c0ee817f047e09ac0ed92bf02d23ba4960898c9dd34b946bc891d11c63ba44e94c058c1630140ac8660a5cf25cc4f089f113124b762f98f50a5ab1e541438f4306661ee406d833d09b60e6c1ec858d0b8a0fc401092d3070a0aa42e286631af24b5496e86a302fe08fc13581e9203e4afc97092e58ee24b8e17a8982a5c3247448d88e3157a2db46c152dd9af217141c28663180a05ac4ee87c51282333496e4c058c16301296fcba70f894b6e4a189070dea1cb296cc60b0ed54b564fa89e10be61f1445fcb610c2d0a1e1cd879500160f641fc837f003a007c21b841f117e1d9496a8587096a0a1c968c7eb0f650a1e154802d184a1a8c4eb81a9050e4b441a3815b25b607b2968c38306620aa40c092d0a5ab0f641cd837f00160fe400f8437117e1384262876505521e5433192c50b264b0c19e83330b7e1a34327816902d6066c4ff92d513e627dc82b89e4a5ab27fc96c92df25aa26a296fcd7925bb187c4e952d591d2201496e48bf8f2a16342ca85d7067a0ccc45f92d50fd61eea96ac5c525a61a8c15486631866275c4ff802d035235e415481690bde0a1c0f682ef13a6185c527892313aa1ddc47689f8a5a306a40b452cf859a0b4c1888078917f27fc2e282a9070a198c34692d502d6066c86192d925a227fc96c92cf1af222fc96e8757098e27045d589baa5bb140402882cf25b70bbc96652d993c227c496bc5f3209d4b5630582a918094b4e4f992d193f627dc76389e4a59f26ac4da89af1d8e26c245fc8b9117e2af452787c51b054b364e9900113b14b2e4e089bb17e626fa964c9b913524b1e2a38954a58b1e54962844f23cd4b163ca859306661ee2867cd79219d07763ca818103ba3d0c1f8833d01b6407c01081e9047d07760c082a90f2a0dfc88585930eca0cf416681dd02d14b0e2c684db07f211f420f84b6a58327cc4f282f520014afe4c589eb13c627c44fb83630de6240295ec13902660d2295dc9ed0b3a27225d7c75f0d062eba95cc667213a2ae43b852b78d222d3a95ac78f05560d22528c4e914a14ace0d087078e0e1912958c3770dc21ed27c6c29d1f19386e4f383f908fa110435c8e1a9c03136c7a18e0095bb147428a80510a862b7415d4de38b5e136c70387b3160204140878f431bc61652957c3e7087a11d41eb52ad8d263c62955c29710114aa63b592a7853e4a96150800ca5471d9c16852a189ca025c2a048898fb61f743c587ec872b22241ca529f80e6393294ec6030d02196a6ebc0c71bad4a6e17f8dfca46b103c91a529986fe10f294bcda7195d482e3c587e1241547a630191e8a52b1ae44dd529381160c62948c6bb13854a3e301867f22f549de5b986b91e21498e09b82a30692352c117820ca2cf25b433b89d69ac7358c2f091670fa21f346d292278bc617848c781b9244e1d9c1529262a44f06e4176926d0a6e364a8c7c2a7005e06e48b95167a31e358c2f0871d1b49358e8b38d63251d459e92e916707420e8c7285167a4ba0a9c3ee865722e5358e6b187dd22d249bc6899271244e00326b1c3a107461f3c6b18e51001a18248b39276a51f2cfc8ae87d8a51b0a94006528b86924a2612e82ec9fa71e2c38c8fd2a50f0fa428a51618a9a4582942c1ad05d94a0e28d892b00ed4a0628e80ad0a292b863468ae0a4ff0c2c939527d8d1a470a93dc68d03dd468692e85e3234149e615281a91f7149de0178411244d49d61d1809505d9470e38d91c2a4e70e8c04782eaa4e31054006526f813648aa8d0d1a124b949b67dc9173245648fc931d26300193ee61d18fb8a4d70d8c1d65269882e499e1cb8399005d28663018a18a4cb182c92c8660a4c710543305261955a026491f525f84b21d4292ec09909ca1502520c1f91481496e91f8660a4b31c4c92bc715005d49563a9874b046e0a12929c84b102549462f1809b074600a46898657244e1504272800ca28f451c1a0524f85360c1468b524d84f2347a6b1c1b70c1600bc38d8d62a2931aec8a4524b837249267288540a48f19dc4b84d278f22349a922c11100f1490e01783a1013243dc0d987dd001a1d84694524185360c14884523f8c1648f6304800ca47733d491cc0790036065291bc65b03722eca91ac68d0cbd48ce0dc83a122d21d7c32d523183120b42917caf510b148b60dc83a105c9) (ReplayFast.packedGroup 6 0x198c9b0879526bd4d869ab802ea6bf29449aec58d09ce00329acc3971afd4c9e993934d0f8a2504400877125f535fe0ed8d7f26b20dfc99283a506fe00bc2ee935ba43616329accd7f26b21e4409a83a4a6b31e446bf837f19f2163a9abc5c50bae27744ff87c5128220049aac76f13b14d4e7f487b89aff35fc0ed9352a633010498c5353a4360e84014802d06fe16342f6843306fe165420f853d008e0b84006934f87961daa99fc93520c535fe6bf933f0f221d7c20f826304ce19843c684330d424d3a75cc9e51d7227ca9a8cd790f3d4d3e3f489db166a4c6a994c029005a4ca429885ec93a31e343c889d1268b27ec6c5934d2683288c831533f8d3635fe20f83d9268a10cc21b8d7e9ca723b44f84d7f8ebe098c13386610d46373c3c687910ec209641c286631ca64d3c2e28d7f267e4d049a6534f96c214e44ee89ff174f2e9c9984e538cc6373c18281ed02d6394c99689d29ca714e4729534d9b0627ea9a5cb611b9e36c46198771123a246c4718879157a1f0c9728d81269326844c688db12ed4d1613382590f1a1e4421792bea3e31d8c84a4e91803a007c1c041db9d22076c99991f0a67f35e499f87c5128224fc6668af30c2e1e7c9a1c36313094cfe4f3898f13ea360c5118a2ea63f1dec5874e9183b63a44999802f07ea4c7a999c13d026a4cfa994c2dd0fd21e1298fce910052098c12f8433268e001c0ed8cdd263e4d1499984db07b24ca49a1534789b6001c9a193238ebe4c8a98fc4db263e163a9a2c267083e364a9a1c51926323802976cd7925da27929a0c9f713ca3b1c4f9533d8f3e26641ac8984a667076c8ae4e9183b63a4499986070c5e4cf401780e1027a4cfe66e858ea67b0aa4131933b841605a299cc39d266f0e7c01753339d22076c1bf9333027a47c2976c6b913e548164fd89e725da481299ac9e3191e25d2999c58f01c247c2995cc8f13d1394e6e7866316c2394c4ff904ea40b423c4bc4e918016001c902875f0eca188c1fc837f003a3a442c6520583b64cac3178cdd24094cc671287c2a40b4814998813d005e2ce412f82a502d14cc62c780d5005e2ce412f81690ed21d8c2c6532b83b6107c00583d907f20dfc992801d240a001c072858f22ba4cac2ca84e10bd94cbe4bc89fb13ce27bc4d189f504f21bcc1a98900a6574cac017532d8b8a186c4708abd0f8a2772995c2671b264ca60b583850cc617146e78d7f0c36274a5b0cb6113f135fe3c688e1149e2af449a87c513a235fc4fd4e53935626ec4f38e530a8a2d82993c8e1149e2af449187c50ee227e2902d205264b04f409a858f8b1e1d842c95205805e2ce4902825f26471d8c0b45205800e00bc59c80e504be16543b4816883b7076c9029321805600b41d2531fa632146297cc03d1342259497c8998a63b4c5c98dc883134626644cd88ed13394c6608180e4a62f220c4d05205a40a136c0ed802b000e1e447a180e502064c562198518a5ef27945f989f296e30a3c5b852f18cc2058c3b5520583b600b4015866325e2181c31792f7089e12ac25784ad1d6610cc33f86990d220e949819204a62747b44be531192e2266c6f389869daf27ac4ba89f704f21bcc76b4b9b97361dba902c79113fe4c2c3dc8f31054a48140b4819d2621042605e80bf021201f2988c9d72622422c4ec5311924623cc987ca3f13a94c364e08993137a47b44bf530b8f2220ba984c9af098e26fa983c5f913594c164d789891612256a981c4e10a714c0665b89aca5ef076c015802d25ee0e9297fc993098e264297ec433083e14e297bd2f10c5e181c0ed802d0056001c33187910bba4bbc2c680e50ed2138400d8103020a3acc169841f085e19fc34c84b70de2083c0b4819d13fe2764845892311e62d144ea52f183b600b4015800b000e0fe41bf801d01ca0e94977c7910bba164a58bc79125e1076e3ca82a9162e136c53181db0d36076c34f8795162e3d0c19992f703b60e6c2eb84a7096a136c97752fb93c636044fb52ef8f7200b41ec866325aa007c219868525dd4bde0ed8b170f2a3d0c199839b01b6136c331858d089e12bc25184330d0a1a7c97b52f98d823d4297bc02107b24584977c7b9070a14643f38751046627746e78b6125de36c44c189d30ee2247440088e30c3605dc7458976a5eb2d84845891d1236238c55e92f5153a27b297ac7c31b024b92977c073203e337c17792ef0eed2d864f189eb13ee2a745b08d80a5df246c55e8a9d13a94bb652f8d82a5d34b943e14e539b9e4bd4972904f1ca54b9638289de962f076c34d81db0d222c5a845cdb10eed2c5e0ed8795005a002c1ec866307f20dfc00f847d0d0a1a7c974876509c24bc484584b5162e066c86192d4962f12d401692e513fe17146e782a9070a0cc40b4819d25aa430c9618b170ede4b1665b89eaa5874bb44c7508b80161e540ed837f25e2198c1ec83f9003a007c23e86850d3e4ba427087651b9e0e14962859325860cf419986f113fe422c0b592ef25eb1f0c4a08ccd1002186c3b789e2a117373c1548007070a1f1c0b4819d1866422c979c8f30c8a2752619cc3313f54bc62ee871725854ba63ca85950b1a0ccc2ee84b525d14bbe4fc904f13cd4bae4f5897125d6277a976c9f912f2279c975c177209d4ba601692e58f724b5614292bf8fce1d42619c9f912f2279c6c58f51131d))) (q (q (ReplayFast.packedGroup 6 0x3ba29cbc54b0a8a25429c2ceb3260627fc3c8859907b24d5c26289d9193a26a283ac97513e241d44c5534b860e2e8a994c139026a0034153804e9ebf21644cc4b93886614e21d2d3971ebe04f49c283a51ebe04f40ed9397172616bc28684db083e175c29e802f26521a6c1d2cf5f0b8a4e5c0ed8b930b5e16641c283d90cc60e9497692d30f3a24cc4968ccd157a1f149a643a59ebe04f40ed8b93085e16bc9cb83a50fce497e133925e9ebf4e5c0ed8b930b5e14342cc838507b2198c7af869b0d421a249a5939d8fd22cd29a5c8831332268436092e89ebf4e740ed841f1726136c9cb85af0a260e141ec866307d23d7c9b589970d1a220c1d2802b027204d49ca829b0e4a309c97dc04f00193d7e5c9842f086e4e5c0ed841f0a1a4c0c33183d90b5e4e748df85130d0a1a7c4ee8385074a1f9c9a58139025e0a6c7af8cdf21434bec3a88233046a0a0c16990a0a5f71bc497d87c2a143220c4cc89a1133e4db436090a0a73b076c5c9842f083e14349cb91bf0b5e16641ec8663273a1a6c35086891b9e096412f83850fd24cbc59a933106fa4c6c4a0823f13ca33340b5861aa73b198c12c826304ce1f9c3a8939d27454e5e0ed8b930b5e16641ec8663272e04f43e985dd083e2ce4217939d0bba1f4c3e8813d005e09643a893a2a73b17bc3308dcea72f1e445c984db03b64e7400483c7272d4e765c984db0f224e540ed91bf0b5e143428985b107b210dc20f930307424e749cf869b0d421a249d253a798c203929d2c147051230ec72d876b0c1a31240b2816702be027411f8a9506f94e7e981939ea7474bb44e98617149e24d49d0c79d13b54e469769390a73f1e442cc814726ae30ec9cf882f0e3612bc6249396a73f198c34287170c1a1f540b3815f0e9208fc1a58cdf273e278c4cf89f70d824cfc5278d80a73f1dbc48e8af30f42276a9ced395005d4e5e9c78596a72b00ac09a8cdd0b2d4d5e72d876aa65b278c4fb88e513e12e4e0ed848306fe107c5e0903b0012139c219938f17261e342cb9393027a139c1d2813d005a42042f6532b85c21daa840cd2505c214f26bcc9ab2102278a647c8e9149e2014491876f136230d44e04b9383b6120c81d8bc1085e107c1bf8599070a0f643319395191e04f45c9802f26ae1a6c34489db25da4ba25c9c5c50b320e143318d790d361a84344932f1b9e4e744f98eb9172627b26c5c9712656277a6bcc5c5070a198c6bc89e513f64b4c2f986850d3e27b44bb8cb7264e07049964d7984b2098c1338599070a198c33092e9257e35e2647c3d903b60dfc20f842f178210cc9ca85990cc64e5c6c5869b0d421a246474d8b89ce00249c785970a724e542cc86632736362c976879d126633344eb89d917e6274a6c5c6630d0a1a7c6c5872700560e926c5c00b096e00bc09c838516c24ba46c58763070a408c177877112362af43e186c125c94e5e0ed8bc10906107c1bf83d920764e542cc866304ce098c33093970d361a84647d39d13ca27ec4f98c8f12ed4e76976838525d3373c974539783b62f042738433083e14e41ec85990cc64e5c9cdc9b3138627dc9ccc4c70a8a32729cbc37f03b62f04241903b04ce107c13186611b9e0f649ca8599070a198c9cb92ed25d31e74499892d199a2af49a6861725d14e5e1bf81db1782099c12c842f257e4e56004938f09ce1e442cb93938bba45729c8c8e315e61e7475c538f820e04d4072538da03a0b4a9b2c135001a13a42c8533389b64d942c8513593c627e4729c9f71ca627aa6bfc7b906e60dd41f9802098ab315454e41db83b635fc9999134a7172afc8db535d8f2a29449b8858ca6674d74999839707d600349c4c02f095a40e63ca84e920714d763ca8a5126e24d729c3c99f13ee27c4752898a98cb0a846325377923a246c5798abd0f8a268c9bb89fa9e27267c4fc8f1312e94dee9bd89a0a6ff266c37d899c95732ae451f537b9e2625da9bbc9f51d4a263a9bacdb10ee144d66bf83f51afe1a549bd85c5266644d41d2826304ce35fc31183850cc64dfc9c3841f0cc24dd49bb87c5128220043b886991b614e1e0ed921b1afe10cc20f83eb26d214f29bfd13526f6076c99983a52436098c6bf862f26fe4ccc9c2c3a5005a17b29c1c069009d4dfe86f937f27030a6c82a82e8a6ff0b74219841f0a794dee99981db243635fc1fa937aa6fb1aec4ce53598d7627d289ad3592666177489a537ba6b235fc31181db070a0e94016826704c633742c79379008e4dec20f86610d2a198c3488ee8921b0a3c486537b883e15029bcc3eb00194dde4d8899f138227ac4c5828f098e36f62fc8dbd15394dd64da89a3138a27bc4c789f9051e0bd42fc8f5aa6b31e446bf862303b6486c3b585910b1a012c9b84d7f9afe4d643ca81db1c02038c9b9c3e900194dc61e3800ca6df10cc08c536da25625ea9b5cdcf13ba4cc44a08ccd1d7235e49b3c61713a54bee4a08ccd10021dbc97d5359a6b235fc99981db074a4d9c01685ed083e0fa454c936981320032999c02b26654d9e6bf84db005a00a466e858f26cb4c6498a5363808e02729a0cd79133a27849a09046a6bf26644cf900113394d666bf87911c0204d498c84db2629486690c87950b2a4d3e071800c9aff4d646bf81db26be1e54151936309ce4d3a9b1c6890c1a4d8690d8ccea6bf0e6c1bf9325070a) (ReplayFast.packedGroup 6 0x3d7c2c75003a00644ce4418996a0070dfc5e086a325da4fdc80180410b1e27744ed85c52266265a801c75f083e400c33053f78ebe1a8c20f866107f206dc9fac763003e065474882d2a7e3291421981db07b2198c3c893f127e616649d185ef26ad4fce3c8932d1c0214642ef9318a7e31a8c3c88bc107f20dfc00e93db8b1a16547148d85008e33249ed53ef86b20cb29f6c13301be0bb40b0800ca5270bb4172929300194f966d88e04a69b16349f38594a5f34c641694f5fa2460bb2522c1db07b2198c7af8a45098a1d843b484db09c213a45e083f9085e0dfc00e86850d3e4be43dc8cfb27ca163c4ee934d033a4fae3b482ed05ca0c1c7ff53e5a2460bb40ce89dd269b27644ff876f124623cc60389d4a5f3007c00e93e525f24812980c2e5001a06cc01752f98b8a373c4ff800d27ae4d3417382e5033a2f4c980805125f2278c4fb86c10fe14f962c980e527bf00ac014872725a92916522933327aa10cc3428f5f0d3e107c331933327d24f7c9f289d8a7d31e34700811927cf04dc98c53e58b8a4ccc3c683f906fe00742ca91230a7a27fc3b793e392364f8655e887f90fe1f029efc9a30f1a220c3dc8f3106f211dc9eec59518c236129edc76b0c960bb29eac78d27a94d1e04e82e6a64f46c417782d51b614b163e082e512820bbc76a51b1a64e1dc49e8891d1236238c55e8d811d0a1f02850c1b905d929168508f5f03b6198c5228433083e10bc342869f1b9e17141ec92c5268e4d349ed8e5b27ae46c4817534da69a2d829edd34727b2396c9eb8909001a35d4175815905a2144c03a8d851c014f662eb85db0e4200bc354800ca69b0bbc3b8891d1236238c55e87c1269a4b929a3c3d9240b48144fc52c597820fe41bf8595003a007c89181370a7a30362f6802d096a4b52522cf5f2142076c3318433083e1a1434f8a44974f30346c04a459b9e15ec3b185c507b22e9c52289dd27ae40bc18389ff05ce0b94045819d001a4c045e98051258a4be63b78b9b123a131c47189bb1b02270a5d3c57b0ec617141ec8ba707e214644e893d919be175c2ed853d013200bc00686a903660bbc5b08dcf07b24be44e98771123a246c4718abd0c361f040b5893b268e01d41028020a7b32d843b7891d1236238c55e87c50f824f449a6c7051b0227b25d3c5c507b20fe44ee934d13b2337c3b7891b157a1f045d38e84a69b17142eb85db0a7a0264017800d0d522764177801d1b9e4be43b889d3123a246c4718abd0c361f040b5893b1d221f1a863c9e713f6431c9a653d79306220c97c899ea7ab1634996837ea7a726649b685f30c354f461c58998a79b0e2c4cd50a1a79a1a146e7910b0d3e10bc20f84331ebe1f9c1ec86632606277472d8b6125f2260c996859921414f3634f8f5f25fa198c1ec89d10ec61f9c0ed8433085e1a146e78b6125f2260c9e685991782428628991bf2362337c3b790a1123a2bcc1d293cf871626829e6c3d916c24f3428c902f00ea01b466f876f12362af49e789a11f7627b29e7c3d927a23374015809d279d4f462c79123279f0bb40ce93ce96c3267c1c58b60a79f247449188e311e6360460389dea79b0f641fc837f003a163c89182ed05ce06741778ba713ca27b44fb870525713d7e1ec86631ebe136c2708bc118324e4e5d389daa67f05dc4c653338b5e2f02996c58d01124cca7afc1db0f221a147d085df0bba3d7c3a4c60d02ce00bc0b287190fae1d241344f5f8f224d5a5d3c9ff13a61b046c08a4f12464cfc3b7899e874b2f847af41db874a333c5d3869503b6120c5d3869b074a16641ec866307f216bc344839b1b9e4bb41c29391127e4cc497489faa60b0a749e652f5a60a26fa7bfc39705463dfa92fc9ff1d7b323c75e89ab13622fcc4d74ebd991e4b2c6bc93991d7a27c2774c9e30be64cb272ac617149e238c49a89030e5a2f844f94ba7874a2e9c667c3cb09ce333a729c4b7005d2e9e77483f503b63ba49c9925f0d3e144c21983a50cc6107c21b868d0b5e16c41c28399072e39540a38c3b19be27745d38e5313c5497e0ed83a51dd216642d7925f25e94f2e2f989baa5eb136c1fa82a30f2a0f64331876b0bde4e8a92fcee907ea076c2418685085e10dc20f93931dd216bc28985b108660e941ec86630fce497c9e58e5525e94e5609e9394a79b0aa40cb52f5870a0e640a38c3b19be4bd44ee4e558732395498153cba37e1e549e4c29d203a4e341168185269e0d1a9e3c5d9278229dc3ea53c58d1a4f0e6e793a2a7831764981538d853a4e32774c1db074a198c5e086230cfe1a449c98ee8a77f4e144fb53bd853a1daa774cccf09c23ba29ddca4706e64ee63f58e06a76304e4017539387360e929c2c97513d627c44c586bb1f394df62ec8433083e4c0a789c88313450e961d283f51e2542069d8937d0f393c4e9c281db0af615dc1d2862f0c4616641ec866308663acc20f86990d224e4c789937721024eaa9bbc7eb15193c4e2e283850cc64ee49bb93751e254ee62bd857719894ede4d984c713854ed62e193b3a54e4eb29c2c3a507d64e129d8cc7922b54ebe4d8899f138227ac4c584c7186a17e41478ed2a75b044408982d2a70b0e941fa9384a73f0c145d15385874a18bc31181db0cc610cc759841f0cfe1a449c2939ea75727fc78993a991064e964c892ff19394e7e9818ee9870a)) (q (ReplayFast.packedGroup 6 0x279456489ec9f3b08bc350937726fa1a6ca2083d9274a16647ce899926da266c4ce912512f62c6c5118fd89f3b50dc4998ccd10f6510c7ce89e112e6236c4c4544393be25c446d89869f3b198c9768d8112de3e744c24c2789b6309aa20c6a109b61e449d2851327e70a6c1848ba30ed6057c47f53a58866136c9f9537783b608bc9be8bc107f20dfc34d86a126ee43be8778996a6ef3a443c8801d1dae007c9d2801f0f221dac2749377032a056477e543f92ce25f4a1ec6cb1f7943be87789d6959325dc4c685f102ee2b2446d50ef93b6274c4b690ef13054e963b2934d05a6057c7ef537d8d2a08ba9bbc01d1d224c4e16982cd062a01e276bc7690b2a38a4664422f845e4e9434c86911dae44cc3c693769daf08bc76b93a50b5e1a4433f862f0c460f64331937d13fe27642da8a470b5e1e342cc9439285e4d5c2cc84c5193a26b498989aea85f0ddca1753a5845e19fc9d2543ba782193469353a5845e1a449d24229845221629dac53907f6304a9d2d3a51dae16649da89eb13f227c437d89f7133e0e4e1c98858a76b4e9476b822f0c5e0fd434c85990cc64ed46d88771123a2bcca1b9316a76b120c9da542da87248bca16543993224e644c953a59dae08bc1fa93a4a86f1e841a98bdd12f54ece1a9836312f54e96241862f07b2198c2e1937d13fe27642cc93a50ede50cc48e8af318f24ecc4c15435811e00ba76ac9331b623b52a19c9b32732270aa18c79d0d7621644ce542f8f220a6c66284e90f8d50b63b882ff285725a48db8966a3d737b46494ed7a3d608bc76b878d0f661a443f54ed7845e1a4476b542993aa3eee7dd8996a84f0a6c6fd90daa84b0b9405582eca7b303e41d8528d8f8a1c149e64ed7a3d608bc0ed928d09c2198c33f869925fa4f6417785c513ba38947028ed713e1508e603899aa84320048db540789d2501aa0fc99d007a2622a0ec04700194a368f5822f0cc60fd433f869925193b5e76b899f06a627da571c4e115c5506e1c5899ea82f04eca0b5419934627ec9ac9062a82f04cc2c74e5d9cba26d2946d28d13b150566498996a7db4fb4a0a82eca51b27fc94654158276164aa06c29b060a0b32986c10519914a364ee876f12362af4946933105fe0e2c4b2528d8eee246c55e9335266147ae117862303b61e4494687b918324c348f5940ca8271e442c885950bba3372a06c7910ed60a9415393711fd21652986c791045e4a343d98c190f72076c26d84e109d250347f4940f0b8a17743e6841f1b2627fc26286630d320fcc7989413133e27ac4c585f9051e21d4463930ca82727fc845891b17124c362629407010214a498689bea80f00bca03800ca823265c4ea89d723da260aa07c7910fba160c2c9540d845e4a3460c81db23d5502e4d489b913062c244aa528d845e076c94693ff23d55026a0489c11362151c4ae5409a72e26942a4894ea3d7177c014802b0f2247aa9ffc5df0f22076c7d0528d845e0fd40ed928d09c227fc274866327fe17142ee89d9001a1dbc017891b171213144dc85290102501e3b481b305d94ffe3c887d91f421fb29b7c7691b2a486a946c79103b64dbc9e285dd19ba1654025928ca6df08bc3c892538c461daa5cdd25302f529165cd80fd193908be117878d26664dbc27484db27fe003452292d1005200ac3c6837f03b6177c2c987dd0266344c39154058e5a500e13c896ea8030c1498053ff845e1e3499987b3148a1fac117878d26de136c1bf933309d20fe400e80e50b261ee43d9841f148a076c2ee87cd19f6364c35192412349364e0178d9300194dbe11793330f1a4dbc0158cdd1c51297652e8770a7ab00fc006536f845e4ccc9ea878d26de10cc9f483f906fe00742ca80e50f1a31829b7d36f045e4ccc3c68a4525a14dbe117933327aa1e3452281db0bba33749a6936f083e0fe4017801f0d1a1c741458d93042206e413453fd82fe05a29fdc0df00194fe636590d0845f29141ec93f7045d400e9769002a7ef138426d93f58cc64cb6976932ca7e34f6c017533da5da1dbc48e88e315e64bdc30b933ca7b706b417282ed06164d8a9e2c7dd0b0616329d1d2ed07b24cb64ff89d90ede24744718d7b13a508be522932d045d4dae0c582cca65b4cb41ec868d26d546c68d88b60a6d7198c9b5936793ba4cd61c58996a5c34b4c17789d713a22d849708770a65b0f64331932d0b324f12996d32d08664fca996d2ed07b2198c20f84330d1a4f046e7900393fe27643b7891d11c64d9a117ca4503b60f64331843327e2400c1178c270b324cb44419317133226742f988e4a65b198c35192cd274600342f78928a59b0a7c96c4c27a65a38049f38518845f08bc8994583895e3372117c7630ebe400c20f84330d4608bc2bd851900da309c32784b505ca1c9400682c91b2908be3b19003083e10cc35183d925fa4cd428991bf0b064f6c327822f11fe0bbc966422f8ec61d7c0c28169045e0b4a9edc7630ebe1984613890926830b7c02752cda59a275a99ac7630a3240bc03a806d184e193c1769123013a02242c74c27984e0032801c6a317820fe41bf801d27b6400c8995323a2e60032801c6a32006193c37883f91782107c21993f7096a1c9401482610bda14f49918007007e4fd2991c3d90b8a4b4c331800d264605ac3b1930105de27449a08e0526694fde3b1801d06fe) (ReplayFast.packedGroup 6 0x2c5c0ed92c31832504c06d82a90f2a469438c820b06820e0c13f8c0ca587309c0f2879503b64f128f7cc2703ca504c07090030552402c2c281db0d4610cc20f93c123de17749f8521993ee2e9c4f151ef8f2a4f12827c7950b1a164423b80db0041402e613879503ca188c8729003984e07949ae8d9596de486253cc0e1069116163428c270f2a076c2c28e0101c629e40064d93a5b62db2602c4b1096a198253cc60b05521e5470080db07e200841048341047206dc53c45858cfe07946138795162e0f6433183f906fe107c00f868d207238a42c6819b0b0a00346028bf585522fd2602c7950bae4b449964bf58c164cec0da802e8b0b17745fa87670b092fd6006860b2676193c6c94a79841205a22c2d16d2199079660284db07f22c5c0f28437086600741bf84e909c21da4613879503b616143d9877b1b2a01f40a38bf48b0b136c0f286890b0a30141fc801f162e1a840cd869b003a107c1bf842f09d21da4613879503b600341c1834301c229e26cad41705cd2fd606093468b0b079426d8c050d421a6c21b843307f2007c00e8689184e1e5458b81db07b2400c5fa8dcf0336136c274807d09c21da43b287950cc64bb400685850ef60e0c4e9814706820d0c30b80c103f2161c47088e925921f7447b88050de22a0497a4c058d2a079253cc7690eca1e541a18d350b0e301499d458b8d7629e45bc45858f2a1f6460785dd1b2a1c8a0f2c4e909b61da46138795162e076c1ec86630b0a0fe4217837f083e007c8f7904f0f66079460c869f0e7a066c006858b01c20d240b093ec8b17162c4ec4b6782ee0bc4382900b16cd162e6e784e109b627fc961898309c21dbc49188f31236373c3b484c50eca1e5497593f5096e161c1a481611f86162a9fac7690eca38ec99d41e5984e1e5482781e525a1075e0eb826883cb1da4274858523de309c3ca904f001a1a8c3dc84db06fe1d940ed945127ea05a40f290e0a7eb06a4351504f8b0a47bc9fa84db162e1a7c27084c507b2198c6e789d3209e4cfc6c088e11012260c1598ba6a67f4cfc4bb53f589b6161427083d927e94e8e4fb89e313160d8c5d351ef8b0a309c3ca8685274647bc96853a38b0a1a141ec93f6a3df2c5c26d83f9003e1a340cd837f09d2309c0ed91ef00191a9e353881e8b0b19fc2c251ef8ed21d943ca900323de34d48ea933aa3df1da43b2879528a20d240b485870c9e1f7276bc8f90d5d18be1b18b788b17171455e8b890a5247bc4e2458589b6309c3ca83f323ce18bc3118c2703b6198c20f842f0d2213a400684e113fe1da42c289dd13aa162c4ec8ed70ede17149f14ed78f2a164c60280e128a9162e27089ff13ba1da43ca84450b160d240fc89d91c4a1dbc48e88f90bf21ad22c2c7690f2a3b5c2c28587068651441a44ed78f2a34be3f687d8962f309c3ca81db053a2c5c76b84830a2646fc80e8d2f27193b5e2198b1709b614640368075184e1e540ed83f1053a40740108ed706812c5e613829d0f2a076c58b848317824074317834118960b4c071871f1daf08240064b1788662c5a70dc92311e6304a58bcc2703b6386c81c879521860f643318ed707f2007458b869b0d421a2400693a3069637ce6e792ed13a6185c52788e3126a240c5fb897713da37cc4f953a3853a0d040ad9312a00703842ef940e981b06cc1344b179dae107c61381db1c3640e43ca90c3053a0f6458b8685274600349ff866313a6400c27085390bae3032801c5f320054ffe3058795005600a407087250692058433053a39dae2c5c3428c270f2a430c0ed866328764e8a606c29d0f2a182c017820b0692161c3b54b179dae309c3ca90c3085e076c70d9039053a0f6433194010d3e003458b8c0d09c2163471485c50bae00bc10583410696481496a8ba727bf27dc4bb89ed0e0a511a96ac9e312de4b94a234c0da0720fe4006801f003a515c3ca90c327be4b543b28c0d0b194b563ca90c327be1f9c1ec89d320720a749ff92d50f8d4ffe017933b1b2a095c3a852d586961e5401692d50de212d42c9833902d206745d389f712ee27b417f92b8962f3b5c0ed8c271c36198c1ec8795207250040068dcf083e2c5c9ff93c1209e05ac3a49452a09f274c4ff904f13b1514e017829d28a5500676b8c270f2a430c0ed8e1b20720a741ec86630d46373c80184e10b1a38a42eb9400a8af0a743ca81952122056c1a082c505c95156017945383664ceaa28c3390416503c97791a2a89f1bcc926533ba67600baa23c2ff1c093b5e61381db1c3640e4317829d0f2a0fcc80e8c4b01b61f1a70dc29d0f2a11dc1bf901d0c5e0d04625938d01c61c7c1049370984f08bc9be94470f1a4ccc3d987b90ef2386c67d8c2707f1386ea23878d26fa4ccc11787b906f23cc423b87b30fca2b240ed86630d123b5c5838efd224606742c785c51c3627745b6894118a64c3aa23c22f0d12511aa26c883283e26644b2897b0dea49daa25d4170139511e117869b288d35de0168d76a8931d8c76b5447845e1a84564937d263a2b243f4822f08662cd2a22c8ed1331510601e8984a87b06e417253a5a7aa408a9bbc979287a263a7ced0911d220b32065c4db269a032c7004eb380564c62564c22f1d661a245644eb38f2208bc3ef8aff0f661ed45e08a470472188c7594ac9a6fa08bc9bb944107b2198c3508f9d1342))))) (q (q (q (ReplayFast.packedGroup 6 0x4c74184893c900b20145338a46900b170c0898c5a85ef25cc4f989e1133a26244ad817705ee3ac22bbcbe50ea201dc2bd85770b32076c1ec8bed100a291c2d787df151a1ed43eb834b06e61bc456483cb20061dac146869508661a843c28c3905de4b2476389bf137625a44de897f0d7222ba763cdcf13ae23a461a84c71da523a64b389ab24ee25f2402c1db0ea22f9403b857d0af6120c2cc83d90cc6410c2e1801b0222044c8e786a10d12274c6e792ed0c2e23a45278805126a316c877893d28620c544d989c3259230d2600c3e915912fb65f2875100ee15f42bd857703b630045238bed0796473c35091f1198a37d6a268f1297db01dc2be857b03b62fb2600d1cf17ca1d4403b85c50b320f643318689218e373c6e99391127d2fb65f68c2697cb1a6c3a8cdf50bb230045f283d90cc60fac2e28ec70ea227e2763c5c513ba274c76389d6a29f098412e8660a00717742ef91f5005d37d603b904313fe2f942cc83d90cc6473c75e4d9584ba36525f2d14f03b601dc2bd857d17ca291c6008df5251a299c82183cb0b8a0f6433191cf0d0a1a7c80189f923de0a6c69250038b8a27746e783d920064b548058941199a200430d877102d60bbca134a6786e6299a6fad14f00ee2f9452390430afa15ec2cc81db1be9453e03b8be5148e17742ef87e1085e00bc38c914e9beb27fc2e283d90cc61a148f88df513b1413e14d87c69beb1dbc48d8abd201627149cc89b497cb410c60080770b8a16641ec8663209e2f942ec83eb25da4b4c863879d125a2af46fa4be593fe2764a198be513ad413e03b84832086170c089811100363004005857d0af617142cc81db07b2198c92985d9239e431c342869f032a316c827525380ee410c600859907b2198c4ff83eb2736274c6478d80a3e30a8c79151cf87d63002821c3e9180132e65119046980301dc0ed8c27090615ec2bb8c0107f245bc9294c018afa15ec8df8bed866e3c8c155800c866f0aa4104834880ef076c03b80090016139c1e383cb19720cdc5f6858d0b1e4d743b187910d360fac3508689263a300401492be999f0c3ca254c0181ca4c647f4801b1fbd0cde3c687b90b2a38a43b583371fd12fb68e78077078e32e4273800b0012333c5f687912826177c9a68d851fd2006c1f586a1032a30048774d8b96f2275a5f6cccf239e01dc65c81db078e139c1ec83eb0d421a246e785c50cc6410c3b189d11b1638946e9894123e2314c5f68efca0871714331934d2086374c9f991f0a57f0fac4ed800b0d1206ec84d931aa51b175c2ed802ea40b12d439251f1a5da250449f8ccd15e635ec4f289e10c5e26128f7d00b1106250466693d2a39f1a6c65cc077078e139c1ec8663197216343c691cf07d60fa497e932ca39f01dc1e384e7197216343c683d90cc61a441f492fd13fe27643b789db123a238c6c089d2a3631d8c18282cea2233fa497c50d7a7a236049e750cf86320b9a6c1d3cd180e23cc4919375283532e603b83c709ce00246678cb90f1a165471493529973333c03b81db07b2198c6c18791219e0fac1f492c3265a176c01790d70d1a171465c50d78f2217143b186630d464b8488450cf80ee333c6c187630f220fac2e281db07b2198c342869f13a24b545b091b12016400c1778941127e0b946668af3033a47c48674d839b0601dc2ec8ccf07b2198c1f583e92725360e03b83c709ce333c71485c503b60f6433183eb21ae4bb496983e9258600bc65c868d1b0628b49208982997348143a88997197225b286bc077199e0f1c1f584e70b2a00246c2801b1c523fa49a685c500160f6433186850d3e410c0ca904fa64e2d82821d3451345402e94687c09d8b25f40bb89668ea3278c4f886b90ea129a653490069b2b095c11f4ccf999e01da619d01d068129a698283408ea3278c4f88ec51af50a1e0d6826883af081c0eb823e83cb129c25a875080ef07946138795162e076c143807714a216349ae8a6918660dfc219851919124b6c7fd4c338c46322203bc28700ee0794613879503b62dbc81c8595066e30cc3d9877b0ed6410c0064c33984e0a1c3ca81e516de165419b80db20722c5c0ed8d9524a6435c0b28c331aca0fe2619c4330a3250947fd45858fc633aa143c07703ca309c3ca81db0f720a1c9ae904f0552473a143c79516de40e471482870bba00341549111005d0a1e2e283d90cc61a6c34a89db13a6275c6c088e1157a0a1a03bc0770d3e16125b3c1a704d116166198c270f2a4afc2c291ef20162c5c33187b90b8a0f641a589dd2006262c4ba89e316ce27aa801d375123a238c6e793e525aa24ec30d81771c2d30ce03b869f23de402c58b8c270f2a079495f8b6f0b2a036c71485c50b0a400c1548dcf03b6198c61992f5068234d4467820902ce4cec01085d707e227fc9f19354a5eb373c61985c507b20d2c96a92f5174e27da95fc07723de309c80182a903ca1e540ed858d209e10bc2c1820906820dcc11a92bea5eb4dd448e88e31b9e4b54975cd81267e186a96dc165284901de613879503ca076c58b85852016400c8f7807716de165406d86631c524b442e282a90f2a0f649698d8326a20d2c1a082090416008401783f12587175c9964d83926624b46668abd1ba6360a03bc2a90f2a16342c8837f01b610cc003876b0a320594a128076a3df47bc61381e52006) (q (ReplayFast.packedGroup 6 0x22aa528c5c50c4a0a7471286631c0a0bbc16886990c0a181c9ea82ef20451ff63b2829d1c4a1ff44f889f723561aec7698a51070a16644e8cb910f851ff631286070c0a1d9414e87fd05de407c00f90ef00191ff671286630eca1dc448d8abd0f860e1476991aa8aef319c3488e25063601dc33185630c72063c2bb85c51ba6250449f894318a6200447c890713a227ac4ba89f113ee076c58886bb0bf2364c35686af0e56085c2468461077a1ff24e8c663277a136c27089ff0edd15de63380770c7206240c8829d0d22198c80389f113ee1aec4e884e90aed27464fb90ef001a3ba4877800d053a16644e885810f3a0f5c49983fb18a6076a803c1890322389433190c7070a1f0c4a08801243643bc803876ea24f46fc28e50ef853a038c4e88a50a00f43bc14e89d10b0246fc80350c78312486c0c4829d1da6064486390ef8b22163406d802108a20032863c29d1da6198c2cc89d10b0246fc863876f200f27fc803800ca18f247457989db208731b44eb5007880e0f5a633c69918cd400e2738ee98b22163406d845100413b5663489f29b2b1664222858c98cf1a4471286631b2a319c2f787650ece181c8d580e31da60d2479183430b8a07e4106834b04ba4b144f8858b13ed3b4e0718a511e460d0c2cb91bf022611e42e14ec78c0a0032729c34b228d319e331869118ce36566ca93be98cf394c331869118ce064c15488cf06820d24082822e9cab136c8df851d1fde1452633c8cf04724efc6ca8c66880b10140064e5380ee18e26cac385083d35e63b48348991f44e40c94c5b8d9228f2613d25d23552fb679191be9727114c0064b6188a600ba521c01f224d107e6d893751236200455e841e93a3165c23c901d1277312c1a3825f041915de8d5876b0c72139c217c1890019107e3e1893b153a3a2c4f6422f84720e0a0edcc1313d501de0eb86890aee01dc2cc81db07b2198c20f87911f4210bc2d7822f2666139c97e925e915f0384017462389ce00bc0708596883f075c03b842f0b5e188c342841f184e0f142da878d09ce15dc1e38597224600240728ae313fe16641ec86631d79188e03b842f0b5e075c20f8c27078a16d43c684e70aee0f1c2cb912300120394571859907b2198c3408cc72755107e03b842f0b5e291c0eb85770b32076c1ec8663180208bc20f84330d0a14e492f442f83ae15dc03b85990c461d843ca8c27078a19fc5c983e907b2198c342842e8c4715dc1178623184e139c1f4910a8c4701dc2bb81db0c46136c8df8bed0c46136c0eb85770b2e038c64483cb100b182c0064623845e01dc241841f03ae15dc2cc83d90cc60fe4219868509ce14e4217d39b1dd24bb43ce8933199a20049658d7b236e26aa117c67f03af15dc0ed88050f1a075c521880503ae15dc11780770906188c1fc84e70d421a6c1bf878d0b2e16d40ed842f22462c1c6fa442f845e01dc241862307f2139c402878d16c1075e117862300ee15dc402878d0866107c2cc81db07b2198c0eb93c113fe3e8475e41d7845e188c03b848307f2139c2bb8433083e16641ec86630a7227fc75e822f0c460dfc03b848307f2139c2bb88050f1a165c00485b503ae0394014841f086614e452385990d3e27fc1fc800b07b2198c6e78213191e10bc5468f31200e05ac30d8c5a885f27fc9d493ae83af08bc311837f00ee120c1fc84e70aee20143c68597148e10bc20f81db06e6038445786a30b7e12dc017827d03ad22be117862306fe01dc24183f909ce15dc402878d0b2e03845238373085e107c0ed869f0f6a1cf44578a68900b01dc241822f0c460fe42738577100a1e44885480580ee188c40286a10d360f6433189d10b324bb46e7932f1c4a4e4449f87c3279e4f4472a83a7174d274611780770906188c1fc84e70aee1e548854805845e188c03b848307f2139c2bb859907b2198c6bc87910f2a4bf4402913525da50cca1c90c707164ba2402c66307b2188c1178d7900ee166424183f909ce15dc97e869f0f221e5440289d09af308bc311807709060fe4273857722152d8681d8c88900b20145b04c5b9af226ea61cc36313152c5e6ca81ba8c47188c1f5937c900b50b49cd46238d2a076c03b8b17148e30043ca8577100a16043114c018f2a1da42bf8f228c4730041f58b170f2a15dc2cb80e322da188c6b74c018d2a3002619d01d053a4c4a600c69100ee4eec58b4bed8b02201258bc0770d220fac58b8699045e16641ec866317da4e6c9c28ed517c92fb631181dc97cb1e841b1915a845f2f94600822f0aee01dc20f921517ca1e440ed87d90ef646fc28985b10a1a10dc1f491f101c603840a380c126c645b41734be597ca1e545f64be597ca2fb61f48c2697cb15dc03b841f17ca46fc26d81db0b7e201421783e901c61604070800d096e0aa4104802f068206cc11a826897cb1a6c1174ac9a71a0a741168c32845f01dc2d7859907b2198c11783f5278522be1038e52845f22bc3ca83e9045d22be1f488ae927b0d4c4d148af80ee16bc1fa91bf09b615dc0ed83d90cc6309c58b869f1b9e2014071800d055208241a0834b24324dd44e9891d11c64baa402c597066e3c8c15593708ea326e44c18f2912a915de3a880770afa15ec24181db17ca15dc2ec85d70bb6410c34a86a10d1240ec0178805115e349414d8df4915f170c00d81110226) (ReplayFast.packedGroup 6 0x3e412350bb854a42ea969c36d03160a74166419f833e276281bd03718bd3b4e1558ed2a5a324cc7458d95871a3652713c70d07fe190a511ce2714463f4286bd1bf09b6449c03a9314a18b220c4cc5089891e190a83ecf310f7141860d0870f21393ebe23986169ee3249c403891d15e60d9c84487a08dab2bcc47186d51ee24702139c27320c13d4e238879c9ca70dac83e4e0f845a43126cad07f1f5d319e3ca8c66883f169c7a987a0833f275420f81db0cc636540cf896c877f1c143b892b9123a248c48d88f3157a304c54e849b071a04a4013881f10aa228c0d183bf02aa21d2413c5230ed21d8c652419f9b9e0bfc0cf452391c62bcc84a419f8e0a0ab42b187712572381448e8923123623cc55e8c13153a04a424d88f9033e06843828ef3103e217c4518c93077e21d441380170406383a1dfc49b0a460efc2004827910a217c4134d9583b6274a20fc41f13a9132e1b082c0883f1c1420f81db0cc64f942e284cb09b616bc6868ae70e8201dc28a86c39ed6156c27b44cba6ea248c4798c0712362af454e82510e0a4f94609849b123a23e443c88e31b62373c2b189d30d86258c4be8ef316220e2c5fd885f110a132c43a8827904e000422686ad0d6a1b1478e46c384a204a424d89210d86259c40d802717f6203c42a805f1fae068a361c92104a2126c1c58f5102ee1b0a5f7c177208d107e0ed8dcf0cc6158c20f9375123a248c47188f911e62fbc4f689e5279e25dc9ef8e85131a301c609933f06360e344908f5109361b0e779861b0d86217c44283b51e3a11345394bef97de198c0ed937512362af448e8af3132a1c149f28d950f2a50526cac5c509b6274c652c8f915e62f846ca8a7c97df198c0ed937512362af448e8af3132a1c1464981db0cc64dd448e8af311c6265420f8ca517de1e549e8936d208d329657988e3051a0a8c6db83a521ae13bc4c84bef8cc6076c9ba891d15e6265438288f9083e0e146e793d713a62fdc3608e52932b261c5f789de83b71a640ed8ca513de1a444fa86f30f1a27ec9ac8563132a198c8f78978994b076c3c687950cc632944f589f7133e1c1434889f10d3245244ba525f8132101c0065149992609e48a48942a453007c9144ca583b61a4434c8ca4a4234844748940c994b198c6524f1385fe0c044a44ca58f1a1e542b18ca50ee2360e17f896c994b3894652891d1246246c57988f911e62af45b6933119264f3c92f8964994b26744b98c9305fe32923e3c7051335076e34c81da860701b47b541db8f8e1a444fa89ef0de627e418187fd0cc625e413c81db25a61adc3108b010dca1cb48e79127120a2714a1089b483b71f1c34889f512f209e44fc89ef0de6198c4c791b91246241c39686b703b63c4a3e3cd830f8e267c34889f11c4a0e2c6498943128e241c40392d513161a644f883030cc625d413c872d0d6e4b4296acde70d3225d26c1cd8305360c0c3fe866325aa250440092d30c422c04371862d0dca3494893901905de0c1ca048776a5a71a4496952d59b060a6c3488e250f8e0c0c3fe866320164cc42e293cd0bf24b5435b862116021b8c31686e51a4a16d41bc912720320b4c1778307020650242c78777088a456c48e52d58d22360c969c30325a34ee479885b325a14afe64989909b071a646c1524d992625ea6c1c6910f8e198c7129375283e4f94491891b120e23cc55e9331192604a46c193cd04a225942fc864304f23c5c24d872d08da28da3e3c6910606076c580837527710c0e34c83030f8e1a444bc89fb134627d44f7866326b21bcc8f743038d321a4418189f70f8e267c4ba89f10d7627ac37d866323df0d4c92651518ab6284a181c699060647bc34887fd0cc64afc3b7877105de454496252cb81160032962c54313fe284c66f52c3853618e416886050c0e4e9295fc91b157a389464943038d321f1c4d091ef0d221ff43318965257e1dbc3b8854305de0c0c8a8894d1326284c8db8990a57f266c4ce86fb0cc6158c48e892312362bcc47c88f3157a1f0c3e0925f93361beca1181a10bf21aec6098c6d0d5a3bcc90c83bd08ca221422652538bf6190a509c4db1425486682f849b120a314c60951f18a82109c29d4a5790f22bcc8688a57152147be3e386910d324c5c441941f133625944bd82f9143615de2bb891ca39f1384662512789b601d4893516d86b20a3c19451518536138466286050c0e18949d292a28ffb18ac0eb47c78d22076c316862b0c421adc331915103ba1a648b6801d08f6121c4ec9039053a0c6c3e384db0a3a01cc2c68cdf0ede171448d8abd1ba627ec3fe89788f8f1f1c1a589ff0ede2474579879f13b545b6376901d271a407c00d8231060e2e4403c84db1989456e47c86aca2af23cc51f51518d22076c34c86b70cc64efc6d88771123a2bcc4ed9139945a260a89ad1bf17a1431e00d8f2306da038c3e3504988ae40e2803c0db07053ba62ee91509b130dcc52341db8d22076c9dd92d098cf0aa41a48269115d2e46155904894a3430c0c88a4683b7076c4ee47fd93de27d437985f926b224744918af311f2241c4798c6d16f236243578ea70c8a03fc23291568aef2bcc31741db8d22198c2b18e2518ce15dc2f787fd0b8a374c4a0893f1286314c47c890714a227ac4f889f72356076c65b86bb00621ab4357872b091a11841de844d02a6))) (q (ReplayFast.packedGroup 6 0x7ae0eb930b033e1e44a3281eb03ae1a8c9be930aa8cf0ddc9b641eb83ae4c2c0cf879103d651965739463a8b231847f480e528c334443dc41eba616067c3c881eb0f561f520f5c1d7033e51740f5545f92fa3d6c4bf545d874222220f5c1d7033e07aca2c802ea8b7261488e902513114eee9dd8d26a8b30e8c44441eba61616d40cf879128aa07aaa2bc999133a26444bd89931e933d2482b54558056002422980e50b2d07ae33181d70d464c2c4cb819f19421ebc01580770b6a291c3c88e5b0ed6312430680e502ce057c2cb823f221a12ac13581eb0876150c3b78927100e22241c292e1a5c2260aa29c239020a0082361c6c325e93ebe2378faea8a326144c3817b151533ae1ef8ceaa89b291c3d7936ca88f0d344c4543b860e0272a1cc4e90ed212bc90d858f03124442a19ce9108ad50b6a13876b0c720a94664801b0325509e3b386050c0e4a4aa11d11126de163c2578722a84312cc25783d700194efe2fc931aa30f1e442599186a6174c2c0eb819f277e440c3c88d2e9987011c661859708f216429dfc1d726164efc0cf87910cc600ac25984af230a508c4ff876f123a276c47c8af3095e1bc4a1084c513ae265c4ea8b790bf236dc35d8390a8431e44a10858ca8471ff433184db2442165c98c851b0a861dbc48e8af313b650862cc9430a3fb15848fe4d878bf2361a109c639042608fa9dfd3bf13b5506e3c8941b0fb14ffe3ec8267225d4c2e0eb930b033d4efe9ff819f0cc650849df93c70edd50860cf81d727fe1e443ec87d52206136c3c884af0b2e1634630938ea837099c3c884e1277629dc8c3802ea827026c01751258f3a1e841a99124983b1e448f88c1d2781503e57988f90d5a1bcca00d06313394ffe0eb87eca7ef26cc4e18f251319075e34881d6a7eb1e441cf800d1da713a476953e5820a0e02993c4790b2d2f465e88f6b026a4c62910cbd126323daa109c6070425435e52386e11b891d264718af311f21d220ebc1d713b13d9638c87d699d70a549934a69936615144e14747873648822c4c6f12449075e0cf87470bbe17742c481d719d600ba3a3c19f0f22075c1cd8fa08b13075c6e7819f0f22198c2b187e127ca17643e88589053a1d1c4ff876f123a238c57988f913b6274c3a4cbe11b022fdc360904708de0d2c07f82230682203c0fc88a70d5e3d943594747853a067c3e885df0bba1d0403b87470f22136c3b5874907aa00bc5f684890d3e435c80e820714d12fb62be8bec8b13067c9f285d90fc2198c2c489ff13b61dbc9d7c91d15e63a1e74389d28b13067c9f287d10bb21f843a080770e8e075c9d7891d15e616244e953ed87fa1fda2c4c9db0546177c2ee879117ee2f841a5859906863c0c2c480db09120084103802ea7cb067c39e922503ad4ee67b588ff05a206148df4e878d8244e20ebc19f03ae3a1c2ee85df005e0e847e94e87833e3a1c0eb87911dd232847d08719225d075e743819f0cc6075c9df93b8a7bf1c649eec3a10fad4efe3c8854313fe4f0427085d9224214ea0ebc9db033e3a1c9df86630d3e4f1c3b78771275e075c9ba53c7923a2bcc9e64931a0c626620ebc93105de075c242807323261bba9dfc4db0f2217647d093bb0a9a4f1a9ddc5d9027247c2743c19f0cc61f8474385d9277627fc9dcd3b90edd4eee0cf8e870bb21f843a0807727724ebe331876f12621a7c8a893749d0f067c3f093af1d0e4ee648e8af3279a276a9d7d3bb2772067c3a080770f22449c5e88303277e0392743c6630ede4ebc2a18e8713fd4eee0cf87e10b324ee49dd93d7923a2bcc1d289daa7a700fc04e53bb8e8201dc3c886630ede150c96293c1081645747d053b9833e1f849dc891d15e621e49dd93cd932e35f66be89d2a78726844c68add869a0bd41478adca77f04d47d053bb93ca26844c688db0d3e25da9dcc6630d3e4dd2893c01b224d435e86b8020a75f29ac3b7485990b2265a9d5c8f3120e1bfc84e82450e59067e0cf89dca753015c51d48ab915611320edc5af09b61e343db87b306e23cc4242847b269a3daa0cfc1db033e274a9cdc5f1151628ec30b539989ee1462535c9550a9626a21dfc4e10b2247c40238fe8833f27644ea819f0cc6076c35181bd14d6373c1df535d8ab614521dfc3bf1306198c8dc82f512362af49ae43bf9c4a27a44c482f5077d430626d90c0a7270bd44c34a6b94d627629a3c4e1241d29ae9a381db033e1a8c3318a6b0fd61e349be87b30f6e0dc47988485258a1dbc48d8abd28514e46227845108314e1647c902494d74d1c0cf87eb03b61a8c270878d26fa34343d987b71a220dc47988a6b27b94df62d98a471e624db60c5940c877f0efc702536389c20a6c70990df1bf6175c2ed8b38a6bb0efc58c5347a68e27729aad193237d4d4e96991bea41f139c274920ea68f076c4e9819f13aa276c9a2c8ed13ad30768918407183934a669492a6a65b156c8175327901e4aae63192ab0fdd4c763db87410f71067e0cf89dc84bf097c1a1531b851e2022618c0770911164e2c68c310b25239e4738c5ea62b081c1a04cdb8f1a16bc5e787b3165e336c0828e011ed5386647188791c3221d2982c00700f1067e34f819ea5fb3124155876aa5f3217478e52f589b61452975cf1d17e14ba6061890ca5c30d3417a83aaa5b7264c147897ea5ab265c147898281f3) (q (ReplayFast.packedGroup 6 0x4c364ed89d30d4248a44eb89970d961a848318933261a43e64bf828f21f14c362f8930b898e4b544225229935e50fc4c8511b829a1a848fe811f038348a498b81c122364ddc4f35229a83e27d288dc8ed28813bf64f986fb13f534a69fb895e8c4b26fc4d788c112b517a630385e8823f047c26d814d06120a6c69487fd0d2e449c3109229237e008480983030a2a15741c082cd0312408c0068451289518863128621258534a614d814d0612047c26d91fd22361e44694876b0dce312403b9127259e18340b2815f152a3bf45d183a300e60272967c29b0f221daca2a83d522ba2234583511b8ab24e7208fc14d0d2a047a845c10719913ae614f90e6823f05343508eb913ca17c48fe89f3023e34a44fd86fb09c20534331855325da14e41fd911b11de238c30c816b0612422a75cc11f1a5247f40e08eb913c2279c37d91fd1a52279c97691449a530534350879109c205342a991f10a7234a4446840b080e44843bd920728664c7a903d3d511fd4276119823505a53ae60a686a1029a47f43319207265d346e68d879c921747bc4b341c1a59e268a08fd1fd029a198c98589a11366270c26386a112ee27cc37992ed13ca17c413c8c37120a240c4858ccd18a6211447c88071d722fec30c909d052e1abc1ef81c1023e0c8c07b530185360c248ae8b071dfa4c040ac808f21b54c2e4cb814d0d4247f4976866313ae25b453691eea59f51144ce52078612209a8fec69b0299460e0ac800c9d9f3b3c4b448278e0a0a6c41388ef127e301c54e819d070a3bf2845ce6121b53e562a289ae973b15145ce8f569ebf136c2d78d0c94831e443ea8a410fb1379e37185b30f6529068c39102911b16348c185968ebb0a3c6f388070eb905360a689d88c5b2a3c446432b80be4ea2109c2710dfe24020a6c1d7261605343fe82130eca0cac7a5921b085e291c316943903124dbc391462da616067c0eb814d0ffa084c3b2832b243610bc52386f109b613844ff84e70f22198c3b789231236241c279801d1f4e163c08287b90d6e1a64a28442f8dca061c31c432b8426138426d87690eca4c2c0cf81d7029a1ff43c88f6106563d7c7ca842f160218b437187ad14820b4c2c783d300de443425591fc885f13a42738765085e18e27cac4e909ce481a7afca470f560efe0c886388657067c3c882130fba0e147b084db03ae4c2c27089ff029a1ff4331876f1246246c4938907100e4b3c19583bf0d6e307484594271f2a4c4260ec99b133a1bcc60e43bf8f720d2c9dd908b2536509a195c4e909ce1d9452387ab0c72061c0064213a616067c0eb814d0f220cac7a582131a1a2b9c2c687cf095e43dc1df942d261a04147af542d853629021dfc1d706563d2c0cf87910426163425790f72616053468687cf15ce4b3c3fe81eb0de2198c9ba89231236241c1df942d0d6e514660e9427186e422e4f49309277e262260ec99d186e25921dfc7911e961bc433183bf0f721adc4eb8c3712d9084e98585b3148e075c1958f4b033e05343c88213198a0a6c0c883770c0a0b4c7d393190b2d084e0cf87912616075c0a687fd06563d2c0f592cf0b6616d452386e5183a27fc3318db12116247443c82130ed618e4146816b132e2fac4c385f928bd509e4b885f928a1084e33192cf033e1e4498581d7029a1ff41958f4b03d616cc2da8a470dca30744ff908b124e201c48d8625132e084c1338265284d084e2f794510c0e0a240dd8213284e0d2c1c2929b28c951464b3896912c6131c98d4c1d8ffa1e443319187183a150c2138c27239e18e4845816b123a21e4a11c99725c32fac4c14ca784f24b82520c7b9160218b465344f396021ee431c823906f50cae967930b14822b9c061819f03ae05342798a050f2216343fe866328b251743ee81eb16c20e1472d8a630ed618843dc8fe9008e00bc811844f05de3cc43bb891d1236249c43888070bde18843dc834b27765194195828f2536258a9ddc99d25362592967c6990299329e08182d29943063c9cf4a4183ae4c2c0cf814d0ffa1a6452386e50b6a1e44a2c945d194200bc14487af28aa084c72d8ca689e7067c3c893bb1482163427991f09483067c9dd87910b6a47c4891859709e7349c3c8945d01320b845b08a63001907ae2d79220829b075c351930b033e198c0f584e909c2136c2738769098a1d940a684f30de23d2c520921b0302508a520c9ff0ede247447c891b1b9e265c98d9465130a0034540905703522902279c4c50ed2136c27084e9029a139c2799207a8ba003418287690eca06040d4920689e727fc3b7891d11f21e44a3189970b1e1114a2d876f1236373c98d414d837a166452385b5042a05340c58377259d05364ff8ebd0ede2474567891b1b9e515c0a6931b223907ae0eb81eb1e961bc4351930b033e1e442798ae70b1a12bc881872328a24f6c9869461199151463c8858d088a2b9c33191f12246007422b84072782150c3b7891d11f2275c9bed02513a513ce0f586f103ae1a8c0de930b033e198c2cc85af148e08549be89ff1d7a519c0a6c76f124623cc48e88e31236373c4cb946509e626144c3897d213a0f7c82b86b9029a5144955884689e71dbc48d8dcf051e4c6c17a834d14ba13cc4d45465a6124c6c4c4537d8b6a16cc523941b230e1eac3d78723183a098412d8543047e05ac4eb905713a5) (ReplayFast.packedGroup 6 0x16346308f290036448c072813505ce0a344cb89dd176e26a2794caeb0f7204141bd4aeb88f61baa520cb831482047c5758f29062a1ebc523944d05361e1c16682cf030a02b48114f2995d629045c187ab0f5e291c1fc878d023e3ca40c886350c761d943b38f0b059a0b4c00a877d15fe165c8868cdd213f12ac2204f2995d629045c1811f213e1ebc2da878d06120a6c7fe876b059e312403c4aeb9e5229045c187ab148e0fe4312878d023e440c2708aeb030e47f62a9853b24be14e2881c9dd1c4a265c4ee898313520a3c441818d0c6a17bc5db4f2f861e2e02794c3f90c4a37d431283f9023e0c343c38553132e26a44ee8e251306373c71ac28f176f324c71a89b895d7138431a86050aa614ec29c840b28b12906312811f04f61e0c186913287f32e0c3f2811f0f021d7457583f88ebb1f943c68e070db21ecc3ae8a468f6310b43aa43f98c4a2e0c3f2811f0f060bbc6e1902b23e21e341fc85990b6616d45238b2f0f6a0d2c11a874d1abe1c9ca28802904ce099404e82ed051a220c4c8899312f623044a6475d846a08e43aa842d19d10fe63f2878d0f6634343db8b2f0dbe139c082878307f2163c1e98bb70956128c0f3843c8c4b2e0c08f87df0f060c245c187df0f1a1f6466a83a314ee047c3c19217061a370c9a28a41220612a421e83d9265e381c6f391fd06961ec42cc8f2f0c4a17bc4dc89970fbe1e0c177878d0fb20e144d48983098e0a3c794875d12914cbe66a84af0f1a4cbc2da9432a68b2e0c3ef878d0fb23ba48ae5229a63621da5c1d34506122e0a75dcebb13512e0e5c184e12452047c2a987810a7614e4205840728a61fa43c89459911a330c66e8457235645f2a29cb830aa6047c3c087e313b64d145c18e61061a446e4ee911b007a3aec4c85345970634ec9144ebb9d76265a8bec47b0c6545360c7940c9807134c601501b8312406a873c4830c652c262af914c8a8f01742a388bd10f62c2473182c09707276c4ea8997023e514c5c1811f24524d14a2989a925920c2414d8ffd21ce4bbc8be875f1e32408c4dc89dd0bf21c14a148081098e45141c98941127e21d436486c70b4e232414a829710264fb4295517da2fa1642a29c997268a047c44194470abe0c5c3c34fe7926624b455e8fbb1cba3f9aa23c9a91d77255496a835313063aec4ee53e5862a34129a2c997268a48a408f93e513524354a23540ba592502aa23c3531b1624cc43d898306a60a3ca0dcbdb12a94f963c883090536341487392ef1ffa4f929ffd31b1259398e0b58e62a7cb16442cb8a4308f2170c8ca86ed02220b3c3b382a126e218ca9c7c6050c654c4618b8d049d770e2c75d52a3935625f44d7891512cd48a64ed92290612047c3c3855f24524c4408f8791159a0a6c7fe92a325de45f62cb8a4308f246548be85c2a4534e3c9f289d526221e4408f922909c2442c88789d52452154c9ddd217088548a691493bb13a548a64d5830d24514f9608f8acd271e274c4d489d52777275c96a89b9130617c42638f45145d4e3e98893458f221f8c77493ff14e938d671a8940a667276c4e989d5268a277275dc2f300ba3aec745531193ba276c4ea8fbb171e4f32977caff059e0b447489452a5470a6c2c8876b15fe4a8c16793f303164f927fec29b09d2139c7fe918319e92bfe020810300f1296633490468eff0a343ad8a59059d0536243847f0ea9047e0a6811f0f1a1dfc26d8aff0b5e1de428c80cb0a2947f63c687df1bce381c3ec8cd51a1a1ecc2738b011f4e440c08292ee8eff053434a814d0d421dfa6e5c9b9118225523bfd311023e053466a87df23fa1e343ec83a3170a29dc00a9103095e12a499785b328a24e3c2cb84e72666372c3bf843a8c4b25cc4ce8989288e0bc414786249b974c4408f814d23fa33549dd86f113ae372c4cc896524ee25ea6e5c11f029a4c4466a86f10f1a1f7c9dd91fd170a1f644eb9103095e4cbc2d994511b9e506c3318dcb13a951164dd897f24ee25a26e5d38f0b2e3ff40ce84c5288a19144778dcb28af1ae44c2545198c250b2a22d38f0b2e13147fe819d0c8a23bc62989051b9650fe4c28d1512c550ce5e084e728a950b600484e91f4e165a9ddd311023e1e340a687df0fb233548f89103095e4cbc2d9939d1e62503408f814d26221f7c8f88cd50f1a1f6488184af265e4e745ca93a98612436a997c78d0fbe1f643d98d11265d4e763c685b3148e3cc411d87b4a623053434a9310a6ef026481152c38f1a381c6f38f308c431a5c3fe878d0612188427484e7001a0a6c0c490e724624b0c0378b00a6230534350913313aa05343509310a65f4c942c95311a6222996379899713ba324c4a1890712da198c5328c3699231ae468a8c9115154c460a6811f13ae47c63c687e52562291c8424df99bf21eda310c69706121884662411f93aa053434a811e92171aec485511b910625ea08fc14d023e47f4350931113a605348fe811f2236156435091f10d96198c997896512f63c54790532f829a1b2c350866320c624cc49a8ccd120e4cbc62f896ca65f258c88e8c36a3e326744b9898902ee136c1788fbd23e23ac298fc6e700ed47c62cc86b700ee145288dd11b029a047c8fe91f126194c464d089e512ee26349768fbca3e31e440a684e123e2154c04c809b0a72102c2039121005e00343bd83a10d51)))) (q (q (ReplayFast.packedGroup 6 0xcae4c18a7b2666276c4e98a7b1bf227544eb86cb065624cc516432b8d96333462f85f119a62c6c45e89b912da131c422832b0d420c3414987871476150c2d38c2a96b3157c5ac4df98eda07444d689ab135e19943658a2f1266314c78a8967061a43840ce8a3e9613177c6fc4a7b8eda07443ca8a7b0fca435c8074a7b9306276c4dc933713ba518c4d489d300561db40e889d506c651948ab87050d822fdc53d8933088a333462f896d0b8a0c342cc87952152163c69e80db028e2c249a3510585460b9c88282eca8c7260c4ed933713ba274c3b681d113aa0d8ca31546597ba24cc45e8f2528be2552a31c2a30f2a1c143608bf723ae24cc49681f9199a2af462f87c312da0e141a480e127e1517e18794538abe3aaa99bc76d03a24a963ca8cf38b0a1f8c77491a319e545de55e8b18a2af0d8c58c8b8f17ed42a62cc858d0e0a111453d4df98f2a00a407085910b2e11e46b38a43068e45dc22b4cf38fc6161499b87d894cb063c34c863720363c641f592a483a307444ec4a4d8f221f849588a471bf230620e8c9d50bf227544cb82d90b8a29344d481d119e635dc67c8a6512fe27144df830921362c1c1c58dab0df606744a090a918a626ec32286630cda09ec80d89690fd2486c8ab4a6585b233cc6bb8cf903a2275ca2988830612426c58381bb000e2f4c6ba80ad166a1e1c3f4862114c9514e0e88cf305b235dc67c89d70b8a0c344c1909b160e067404089dd071636ac854894113a623246b685431c6d455e3c6813b1aee00bc2568adf1a6251347e6859499e733cc8ab52c387424902679c7910fbe260c85a92c305360c245ca90db1ffa4e743b593f30f6e31246795157a8a6276a465c52922ae232aa29c1d105b2177c2ee8983005e275c1d0909b033a514c4998c53248225b4336930ea8a70d4c6c550318d4242d418687870fa200bc2af81ad05d60b94153809c83a30b64a2f81d123e2514a0e8cd7719f217144c18b07027600bc25384b513b62c1c84d829b061226e426380810d361e1c2a1855f0a524154463815915e606ec83181d12061517e3c882d90bba177c017915d170151760dd818f20a9516e34a827aa61b40945fd844c949b29344ec4fe797b6255a526d32f149a27527b2c3a1170138d67928b4b0f39372e792896097031f8c7b24a4d932e372c4d48a4d170134c62af80130d42368c2f6813b026234c25c0c9dd13ae1bec71a4a4d9b9629347f38b8113b648a63ef8e5e97030ab4a2c830f261a2e027f3ca4d1352276c3ef92291c0e0d2c4dc84c71fcd48a64dc87df216a274c2639229288d51663ef8b849b97265c5268dcb055a276ca29c883284f1f948154dcb949a372c757c75d13b5372e52689a92836276c4dc828f0fc61a6c3c182ef069a1e44263942f1b9625bc4ab92291d5d372e1a6828f288e21dca1385991b95509e15687b30d6e3ef4a135447869a0a3c5ed88db129150be3f1902a8ebb1f94347875d0f01506e34d855f19ed29364cb8a4d1352506c86a942f051e20244eb89d3125a28baa1cc481098529365268996a83750bc1a98fe7851e202443b941a949b0a3c15694391fce26e49e68883288e0c5c4d48a4d1ad950e6a1c868f19ee26a44dc8a4d86a60a3c263880910ee2f6c5265439851e4f344998845286726a4a17c4c71371127e24f84910e61501e02f84fea7df1b3c0bc8a8aa2931bd48a452438136490a8ecc79323b131c635c8c7081d3001c0744ffd89c23ff29bbc00726ed4d962d79364a44f0e849135263827a498a8c5c6912315400e3ca9002a7d31e5476952338e3a48ca8c2c791230949d61539274a2e70a9c8b94d0f893e343a9edc01b285d4eae0159438a3a319d479540e9a3a203a29c8c793105d2e2e1ff8b8aa6ef0a9c9bb46c38b5e1b0a109c66504254e2633293aa92770a7449d536f80524f6a9b2d3e91ffd489e38e9226a5e3182c97852638052498a8d4c01f23513c6e33390ae97db0a7478d47478f261d1a2bdc57b17d9101690d8404a0c319a483046238f2a188a564c01f1591032e28980caa6c704f49b2534589ce501a99dc2a926754ace2fc92b2a30b17648c24913851e244a796c78d1e59395e0dc8e56a5eb0c1c9b14ee98f223ba2533c78f14cd497e14793eea4634e248355097853e425a8e4c4df239130963058c24a33713648b050cb8c06432a8c6c487233545c630391709187137c46150c38f1a4632728c1b91ca110be303842e9fff16bc97a4de78f1a379a5c8c79517213d8e3b2936e9bc71e346f14f45853e48c2732c78f218538862318f62976f14cc7ff4b83847a388237fc6ff1f1e1912520c4c7282118967a2943687f31f7417387190e2e50d216cc2d9023e3cba16cca4117062edc1fc84e115ce399402391ab1a4a0b6469d43f9976e29045c183f9023e497c3128996a4bf1e34184829b1ffa2b9c2c68cc515fe44345d182cf031e18a47989391202d18964dc83f90c4a26a492f932f8bf2275292fc38b26624c2c4a046258c4a2772907c7ad1a9a3cc2881caff15cd2ede5208b830f1a2edc88184e115ce163457f830905364fcc5d18d2503020f543065103976e29045c1878d06120a6c7fe8ae70b1a1dac57f83d50c1a057c1684bb794822e0c1fc878d176e1384573858d1e52006c8918e64976f18945c18dcf14820fe43c68df513ba3894186920f15ce) (q (ReplayFast.packedGroup 6 0x209c29185c5127e2c621f3c1c30cf202b4189869d0eda074414e94530996312467a81810316003458483e707a2130421e81d521363c1c54a40ad8cf2373c3b681d103860a743ca856315be30cc9768cd7015a26b44d589af1366259c33286f31a2a240c1cd874889eb277c4b789e50cda513a056ccd70cf21db40e881c315be30cc373829d0f2a0c241cd90e1160e13d4003800b02c205640b28bd326021dac1a4901f21b61774227857f015a48943c384a9186113d60e1876d03a22b7c1cd8b0701020c24870819d19ae19e461986e725da0a743ca88ff240e33cc0dd803f07aa0f2c014826504ba02749128f03069202b42e2857d069640743c384890cc612e46f989d709ea232c4ea44f589ea29b468d89da9197131c4654cd795be070c3b681d10626335c698c39b2175335e0e18adf0eda074414e87950736490466b820d045a431a66bc76d03a20e6c583829d0f2a0d245ac8fcc98670a743ca83710fbe1ed43db8d11148e4e741188b9126252b7e33c933315be070c3b681d106e2425c33c829d06120b340ad8de695bf19e40e1876d03a21e5461987e915be0a74184902311fe2e5482a8fcd1c1e0b2c1a34adf8fd22b7a619c6791a621db40e881c3053a335c62483710f2a30cc06d93131c1e379e813838513ba274c4eb8d3998e225b2698c67919ae18343b681d103860dc414e879506263c2c167818b148e24ec8018d3115fd335e3b681d1038619e466b8cf298670a7449d8347003e006c7078c3299e70a743ca83091912408c273920699af1db40e88371053a1e541898f0b059e062c49d8b5915fd334e1cc8095160d30be2ef93f49157007400d86ec8cf31db40e881c30cf20a743ca83090736438458388ab0c0a181c8d593d501c62b2469c83489157070c3b681d106121e5464490d51ff919e60e1867911552e1600d819115092c2680e87950042036c49d4a7b8db6346233cc68f0eda074414e87950612406c9b087650c0a19e453d818f032218a400a90231f9a46ac49d90ef203a3634260843c94f7407c36d83f319d119e6347830920364d84302829d14f6063c33c902294f71a3c184901b26962946032800c91571db40e881c307fe1a5e3f4945a8b0b0a7480e901f059e0644037802087ff0dc414e87950612188480d82cd14a22c0406d8bec838726e40e189d4839f3aa434b41c38eda07443ca81c30de21c144ee8a6d13ae16143f18a751dd2468a0e1c1c3128224cc48289a9039e260c3b681d10f2a29ec4ee83ff13b628b435d88aa94f73f743e18fb7071a289c53d89db17ba28b483f84731cd529ee7ee876d03a23edc3e1838d103622c41c2875d13ae29ec4b6866d186e09e4399846d1ee929ee988830d039a06b415182e721761e542658fcd23564ad4195cf230419073615182e48387260c0e18c53119226a426381cf0eda07440e6866d12da29ec1fe85fb0c9206745c2832b19ad07364d48c53039e23d4584896d1622183c86a82f110f622f44aa940b1e4a11bc6e683e5052622740e68e3300312c2662988f514f71db40e888bd098e183c86a84cb12aa502c2f78f25108a11bc14882931b9923d61fe92528d2f0a446e64679811646aa0e1c98314f61a5c4d481cf0cf223d4629887b117a0d8c4ee896d05e243544aa805d1e4a014c5ed82c10b4a169c14881730386204c9f68b288cf31a5c4d481cf0eda074433c88f59d5e275a33cc30d1ada157c1868d6d0a860d8c0de88c910f622f4307876d12aa502c26582f31e4a014c5ed86050c0e16641488679001a23d483587ef0b8a3aa253dc76d03a21e54455ccf313ad1a5e4c188ab0d2e26a40e789dd13ae25b4347875d05e2276c1b190d518a6232443d88bd098e4b244aa8b8b00ba3c948378547058216942d385ef02e61fd432281a1144d22ae3b681d10f2a29ec0e790d50eda07440e783ff10f626a44eb895513b61a3c2c287e305e60d8c7748bdb0a8e00bc146876516111a5e4c181cf21aa26a445581cf0d2e314c464887b117a131c3b681d12592275c3ae89db13ba25541b1906f05e63c940298bdb0a8e16643ac82910c0a181c32186451e6600340ce8241246202545c24a7b99e62622519c5df073e1f62455d42f13ad132e3ca84ca90af2bcc7ec44cb99120c349a343ff8fbe381c6f391e48657150c96483171719073e4c189d31372275445589a9098e29ec1ff832b0eda074433289dd0df630bc4b682790e5e1b3436781cf120a25043998fdd26623edc25d838d1465073e0bb82f10be2333442b887b108a3be473681cf05260f7c3f7880f1ee6132a617c6fb0f2a1a8461789410f824cc42e28385054642d4186878705ce157c9a38fcd06861ebc5734c2f8d4206f42f884c71062314c4228ef9112e2d0c14983fd033a1fbc405830d170a00443c380810a86157c4aa805d05e6029a5c2c2a3185d22ae53d89d68e5f3c4462f43ff865629ec3b681d10f2a1f7c6c486b71b9e0ffc4ef89e10de637e44b7866d186e2414629872f0c890ffe4c1832b0eda07443ef8d890d6e29ec2b183fe8e5f0674151839b170a3fe4230cc491c210ffe66987df13aa26e44eb8a6d0cca131c85a896d04f22dcc41e88e111c60a441498a8f11ee240c6348d870e5e0ffc1fe8461115537e63ef90b484e309c43964cd38fbe26b466989ae9b131e543d98d890f69334e37990b511d1) (ReplayFast.packedGroup 6 0x22a26bcc42903e12e867578b3914ee196a311c2670e4908be933822f17b64fa40568683247e2e845ed80ad0d061e5431182a9178a00bc0708f2306860d240b08d79003a044c1e94d79a1360e0a311cbdb27d202b43418795001a139c8728d79079a188c2cb871501b6196c2e18257090e11fc3a750e58f2a16342c880e11d5e3d8e1e6800c9af32f6c52180ad0d061e5432e8659001a1c5487b84e7041a03849de8d67068931663448d0897c710348c84a33895e12ac612422f8f2a02b462c822f09c22f8c51993e9221648fc6bc8f1185524b626bcca43001a49c41eb84790b863fcc8a7820c946702b41178be309c228cc20b90fe946716cc51988a9247d2f8e3ca84e120d648fc644422f8f2a02b411787670c12182c00680e31da641ac7918a46845f08bc016802b18b21e540568689081a2ecc2548be31af24fa4788800b14fe2f048c84f11a436442c2024d79a1ca2f8e11780ad081a1e548358ccf22de2f8c0064ccf805a00ac2738b610b192f8e0db8c251a260b942578cce845f02b478893e9247e3c449f48795015a08bc34490db081245bc006876b14f215fc5f18724845f3c449f487e90f2a02b4344878321b610248b7800d0ed629e43928f631af2081c06d8341058a08ba86dc65d0cb209943924f11815a3c44304860b21b616cc89050db815a182c304911a9e231e5478890daa227399c4ee50dba22631643ca80ad20d61a2486d876909ce003453c8725040e3d8c1a08373204e066a53cc7950cb606d40b08a79005d4486454800ca23741ac0065113a21202b286dc7950ed6163457390db22dd44261868d68a1b70f340708eaf8cba43dc32c4c59815a180c0ee80ad0cfa180c86d93e918b234240db8eae98b302b486d87e91cbe4fa433e860318b240140148724a1b702b433e86030f2a436c015802d1a1243bc20691e909524424872919120d60fcc75791e51a6944263018adf03564d6a877c4af09561962872c7951e233c4452350db815a19f430190d7148e0b6460083eb22de482286bc795218e036c5808d7f9afe18ca863c58f07a611dc8be50a98b2e038c19d91ab0ed5426625784750b2e038c8d59420a00f0c3462a5003895610e2633c2a90f2a319c1a08349046a401a6d0cda112bd2da63ca8b689fb3232c1a04f758bf21aba7b9c66d186d3c56379866d1f311cbe4f689e513e6263439789769e2330046444f0799da3aba75dc8ab11953abe9bc840496d30aac5b44eab85da3f341a44e9f850a08ac11a83409cd708ec0cc4d798f2a081c6bc8590840f41ac10582072006003262cc79527d2316404e934491db26644cd89a3133a23b44d04df385b218cc23d80209b4325644ad88ed12ad316623a8ec719111d767d483ac85b318dc11d8632815b02b4270804f0bb21e4416c8553278214ec205840722421f7c3f1910f0eba00bc1ce8d2727d243dc00682a908ea442c62c44f5a5da13d44f04c598aa604245ad90e1002a1dec71c475d9e96090a265c4870dd90426049830f099637ea03fc281035a07d2027c07f021202b402782d90bb6175c1848df30a623aaa084c04f05b2171403f80ad0eba31640849317279a36844ee41098d3a042262cc07f18b202b23aec0ad009e01fc347875d02124c5c86a911a8213042475d89da8c430d8c3104da1a7c224b223ac60721c9097e12f8346809f02b42a9807f0d361e1c5ed879509c20a8c0ee8309242e013c68d92fd0816101c006926702ce0d046d08d670a6e1634885845708ea38e2027c2a309c21814303800d009e47f26c4c7550e96096c1424bdb8fca36248078b038b6a2cba310c79f08fb1b044e9442b8dd218ca18bc441087e11f426141c1932e26a44aa8983069a2f6a084c3171d3d01fe03f80ad02121fa42158553166a275458181c0885704243f4828b0159042603f80ad09c21e347358553021244cc14d830921b61884692937727e6057c91c41098aa61384049830f1d3e0424215853c9be737cc54a4621861218843c34109a5ea024c1879377021139ae0568e078aa62d6a6f9cb39160d01fe056855300fd33ce4eb89db192318bc4c14789861a348a33cc5972226164203fc07f0fd22c0c99945bf931a27cc93b897685170c343c4407f8f2a02b4270807f25fa154c33c807f0b7e02b427082a321322d6c145928d072e368429b8cf3192123a647489ae992327bc4f389f512f21bcc33292771922263c0b593a899e702b494685d70b8a0054270909919e6346c3bd8d89287210ec242903a9b4336846f3c16505d9346e21f83cb220133ce1cb8787039a198c0ce825d204e4b047128cb7130e27a493b897099af1adc3d691468517138484c82a30f2a4c0c1e8800d02ca059c205926718ce0d0411a828a98ab0a8c1cb91089867315460946798cf202b25e9c9e912e22ea635c8d1487ff515c4c4407f80fe154c056407f9752181c302876707fe1e54056800d01c62f4c027c5d70bb600bc071879509c219e404c8397009e0d0c087807e98630c346b64bd389c214e429d8cc30956165a5d4ca3301592b7e2da8a471602063431a4a3389c24262465c23d0705209e0498ba88cf30a8c730830f1bf6175c93344cb96720ba2056c0ad1371070e0c78f0a815b02b43b681d1254a070a1f3c7951465070e0e180ad23e20f9c33c876d03a20a744ea830913a627744ed896d0cd2))) (q (q (ReplayFast.packedGroup 6 0xfa417b800d0c164b640b1865a85ef156426d868911be4a3c60e80cb0a3216641ec8e1124262dac18785ef05ee376c4bb89e513422634563c8db158e2dca6edc96d1dd2274a60ec55909b614542d684c3277522a62ac80990d1242dc26d87911e223074454871b244922a626d88a918934dcc26d85150b5a00342618409087130763c884db01323c442ac86890f0217742ef87d1005e412415580e30af63a825e9c88d08ae19e400e9122962f1dec03b8f2d0dcd2be60d7865e95cb0aac2bd4a89853a4e341b6822d068d28ce1e68c7e90cb1f8c6ed47fd8c121daa3d3c71114e91cbe1d090a089eb0e848fa433b854a4b62161c2c32251065e3c89203032e1f741d19129005e0b0e5b08a330019065e901871b0c9e49cc017409989b61e4416187df0fc6065c2ec8e610a9e2a2404c809b22c247f4909915d248600bc7a78d272136098497686f115ca2be49418f030e5e16641ec834b09ea1e9c4998935199a241c6c0911917a5065e16187e30676065a312cf27062d0cee2ac8b8d0d2a0fd490b90f10675065e909855905861f8c3ef84db0f224bb40cb830f061218941ec83e90ffa032c28c859905ee21944f6897713ca26847de898c90cb373c27a908111ca24cc332887b1bb11ff61cd8c89054618340b381651d551aa67e682ec832f0b0c3f187df0dce4bb4909855909b61e1c03b85151f3617742ef87d10af200bc85486250ffa065c4f689f30de61cba312c79108c2156426d8c492505065e97685590f0e198c90984db0dce01dc28a8599074a24d44838c1d1266314c43d8ccd0d5209048df851b1b9e1ff403384f5032e0df4a21800d162e43e41d982e50ece0a341eb862507f6134c3218647223a42c462f8864a1530a8c2bd4f9b8f22047c9128c8921c205947cd4ff987421f727afc2f112913d3e1528a62995b17742ef87d1005e06b417582e5054e35d2624c4db0f220a6c184876b189232b40b2800d07aa3d3c0d683cb224e469496793530b193d3e0dd82651f3e408c6ba87dc995b0c2414d8a95195a0b9227ad34309e934763798d1c9dd319cc4724ae595ca007c26d8f4b28a244a42c1928295cb136c89a91bf27310cf626d833c9427019c28d47fd8aba136c8178073062a4d542ae8315142601dc3c3433da69a146219dc4db0ab23a3c1fa917b0b5a414c26184388667156457242c389b61e44161802b005a177477487d90faa29dc25484af0b1a165c8df8ff921520cec199833d0ed63d7c8c787fd0aba3d3a3fec4f70ff9463e18992d29ebf3d7c3738289047e057c0cb860d172a00542ac8d6a9ff30b0c2ee91ca85871e4416190b70e46468c3ea42c3a16e0b0a6ecd44313350b0e3c882c327b91ff62ac87fc8587376416147fd8f02136c08c851b0ffa4c7a161c4db0f22463c9158ff90ed615646f587810f0a1b9c03b92830586146a918cffb06893fe63c8802904ce43dc8c787d90bb21d9c7fc522b89b616bc0ed87b71e5a3fec28e518f8f22463c70847fd89b61e043fe851aa3f71e442ee8b3ca397047c555518f9bd63122890c1b1061a43f468b50eda1de0f347574c85a47623fa209c6b70c664bb21f3c795045e104c01585df073e03841f387df17b60aa41a1834907a6058484d4bdb81c20e7c2ef802900561e54617832b09ce0a742c883d314863212209c22f0f2a02b4151839b21da104c00480e317b62da41a185dd239600bc3ef922d0612359a876c39b0c1606dc91590e10cb61dec60744139b9608bc05684130bba41240174a798c160aa401793390e3a29e2824c71d001a102463f4bdb815a1e541178bc1000e13a4071906b005e165c38d844f19aa44825e0c39d22d1104e1178795015a48f40068413174245a401744138e36104c32c422f8f2a02b411790ed0c12182c5e080e1027a45f25e0cbc117b602b434190ed0c1618243b3822f2092175c91f802f072e463a824c7950bda35dc00684b1094e12d407192310cbe0cac52181b1050a3dfc5c1874e9acf35946b39048a237180c3b2840f0aa6346c29e8787015e00525e0c0ad0d1202b41178bc1096247ea5e0c0ad21da180c3058609045e48e401684a7096a00349188bc1223548e691c8b390c46197a91cd239005e197c006825d16d148e6902826116d200328bec02922f948265e2802ea3f7103c2f64c6f98de1f02876c22f015a43b434191f124122f148fd802ea4131e54056822f21da498c34191f117424824006802f229e2da2904c68323e2002490451f1896212d432c50ed845e1e5405690ed23e20aa496c8587247200a409e87250d1229e291cc02f04160d243448ba0a3e302b434491f0a41317b49388eaea3e343b411780ad21b647c40148d77229e2e845b49270a3e302b43ca90ed045e00bc070813d081245f68b7832b86560d228abc25b04ae196a8a7c25d04c2196a876c0ad045e12d487645bf8b7e27928a3d445137d38fe0db8d089b971a240564c59936a372c4e24b919c7e279a117c795015a08bc5ed8c590eca182c91f80e320d622a42cb8a43005a113c5c848a98f2a038c454906a87a7359c1e98d65803a3592890ca431723170c1068113172108be117879518b21d94056860b0c1200340718597095612bc886860320d62f04344911b8cbe06c48c84c59a6c202b411781b718b143fe2c782a90f2a16cc52391e521cb08241a348a9a64e) (ReplayFast.packedGroup 6 0x1e4414e836d04be4692213c09909e616bc2bc91bf03b6177c2ee85d909b61e4456e8cdf084e00bc3f683a1054e1f5c87b82e505de2a1c3b9442787ea4a0c1fa91ab05b2109c6f48f4f00192b7627985af03b60fd426d855b0a36019c8d5917b0cc61a649ba8a87923a2bcc6794a05873642a2279c1db07ea136c3c884f3060646ac66246c38c064332279c1db07ea3dac26d8a030ab61e4427b8595088a13cc3e986c32786332456e86bb231217e4a07891c8d87076c8d284f301321fb41fa8791073a1b0c13087d68fa719fc79344f38f22136c0ed83f51ed6280c2ad84f70b2a176450285df0bba02646f187d10f9a2a1c3e98bc708ae18143b58cc915ba469427981ad0cd61bcc2fc819d1b622c343bb4add93122b744ce4cc9930e2b744cd4bc78dc649ca279c4db07ea3dac501855b09ee16543b3804309e648ec6ba801b08ae002c10882eb04d20c640f481df0c6d1f4e33f8bbd219605643e94a878bbe1774017879103b6378c3e883f50d8609747b58a87055600fc1764a8789b6076c501855b07ea3dac27b8ffb163d1b0e5b486c28fa719fc30190cb23d206bc6ff4625a0fa34443758cc92231076e04c89d90bbe17740ed802e8a2f3c045438e2083b702643c88bc70f9a076c3e985df0bba176426d871d1402145c31283d907d20fc45b78d8d0b2a16644988fef123a1dc43b782ef19be4a9c8cc4d8d98c2003414f876b02be44446c2d01d2245189628b8099178e1c7450087910f9a076c97685d9258a1dbc48e8af30c4a16649d04931853a15ea312c5170bb202649628791178e1f340ed871d14021dbc48e85df22a21f4c37885dd09b63dac1818d750c4a4d3422289308c4b0a74915451781322f1c38e8a011b9e1e443e681db25da1b9c2ee87d30de2176427685630a2e16642d684c31b0a0f641f4850d00ee18946c68f9b23a136362be91bf0f220cdc4544d858b3228046e781db25da13b42b190a923a2150c66f89d3130627548fc891d1b0a238c57983fb0c32420421d8013267d145e5e382610e3a1e443e681db0fa61bc42ec809909da158c28b8b6923a2472466f451781322f1c38e8a011b9e1e443e681db0fa61bc42ef85dd0bb213b42b1851707b20fa45b78e01001a36348e885430679363615491230696363448e93f126e9363697688e315e6185c97b91fd0c5e278228bcbc70e3a1e443e681db0de2176404c84db09da158c91891d10a86337c28b934d221a363495251d19402373c72a876f267a2474491846f15e623cc8e88643076a0f8c44c88a725a6125471052d391f24bb43565231978e09843c887d30d87136c28a8f6b0ab613dc91841db8b5e076c3d987b70d8608f43754bc78bbe17745e3802e9fdf4bb44718af30f3a4bda5e3cbc70b5e02643c88fee9f37337c4e9801325ce23947cd4e5594024bb43b7891d15e64e826c2c91d12462bcc479879d1da92f1e2ef85dd005e177c2ee80990f2236145e382a1060601b41f88e0101b2011c0108e55223341f479891a6978f136c6c2932d0bbe17742ec80990f2235d45e3829b1cab0e849154bc79caa177c3c8936525a60fa47008433083a00345e39118a5a7136c6c281db0fa24cb472a85d91aea1e447b5934d05360bb43b581b3259f0f540064d8d879a363295ac68d035e4124305865aa3a347444f652a5887210ec00986a29b0b39543c88d8523924a94700804b25694b062f7876aa56b17647e6809907420b9c9b78318a54b026400480070bba136c3c88f6b269a010c22b847b24e630543f684f4a4e71e44929ccfb0f71361672a85df0bb2026426d879124a60f641f480cb1c02003486085191b0a3fa466f841d1a224bc43dc8dcf14024cf2929c0990f223dac7b6810f1a221ee47f7c3a11fdd48f63519016a47700741f88f6c9cab177c2ee8e55005d48e64f086f313bd48ae3f6919ca3fb26245bc898c9cab026472a839d0f223fbe3f687d69edb136c28a8fef1ed53956915839d0f2239943dc91e506e60dd41f88e5523fa3db400382ab16d24f54944522b873a176426d86e71a2248ac996829d204e22547e69288a4570e742ef85dd0f2247f4361845723ca40e4891800c8d87136c1f8847b0d8616528fec00907d239543618a66a3a327a44c3899b27f2277a8e5c4db0b2213dc7b551c1860e0b9a538c79109b616bc2c68ae701b629c4912839b204e160c27b8f6ca31f0e6c8c751a398ca00328c7c7910546489479187190e2e22ba60ecc1d0f360eaa572cae51319061e30381870c6944d658080210f7208e431a4a71867229c43dc4a5f9812297c8e05123855200bc105933906813b366888ecca23331847f494611b0943e62ec8791005a105c92e82c29f3727944c68f5112ed3cb606f86789e4f180c8778cdd0c6622ac6f94ee99b622972761c9f3186e25da315c62b00ed3aae38e882e92634bb457988f91d4229f44984ea193e640944f243a590f22bcc1d2934913c93986831899912ca47444bd4cdb8fc2336a6edc6b91d861dba60ecaf310e228b4572c90d13412a260368a8891530e74572800c85ef278c36089f682c705dc4c540998132237c344879102c60bdc38d91c305b61f7217bc1630132136c34490b711be1e4460e83e90cf20bdc06f9233005d0bde2ac84db0d120cec62441638132136c2ac86890f021f7c85b88a911be1e442ee87cd183a)) (q (ReplayFast.packedGroup 6 0x2aba56bc1b916ed1cbe04485dd0bbe15e4017872f237e09fc00380090e32026426d879103ce118415383a114261a1491681b9155e4f5418c82690a3629546bc4a138742284a502c4230e9d1cbe2bc85dd0bbe00bc3c88f6b007e010c39784608fa700240448cdb0f22038c81c82ab073a0d0c6b284568af3177c2ee802f0fa60fa42bc80890e32003456b83e9001a176426d932d14091f4e3e991a495cf064431d47d38af2449c04487d3235624c637492b68fa715e48a885d91aea0264962808919b61f4c2cc893105360e8417382ef27ae1dcc4ec4931873a24c23e9c5791ed645442ec8d7509b61e443e9934d198a06cc96747d3873a0a7417382ed058e09741a045798bbe1774017857907d2022438c800d0fa62b5e8df827f040a2b5a19bc39d066d2b5e1d08c0c8fa715e41f4800d0bb21f4c502cd7503670e840d982a505d9244e3338d808fa715e43c883e9001a2dbc2ad833d01121c642ee8cdb073a082c0d98c668af3177c2ee802f0bba022426d87910af21a448d5917b0c6e29ec16c855b237e3dac27b8ffb0b2a115c00581930bba46fc3c884db1ed613dc2ca8457001602243e982110e320e8414347d389ee2c7a2bcc4db01121f4c2bc89130132075c2ec91bf19b628144ec891304fe166438c83a5074229c40d682871aea29541028231032e07c4006874f0ece10941eb43a5a38e4dd41d2891c94e30c2c009807e922748fc4894a05940a1f4a509c197219d244e6418b77036a00323e9c0890e32177466d809909b61e4428a8f6d24763dac2ad801b00a23fec081859508ae002c1ea83cd163e08445c387d31316267c4fb82f712ba0bcc48947d38e324f0c1d0876b051a0a1c8e38db126ea247457983a51cc21e6c3608a5d13090a1e14082868c4b08f411d8c648bd3004c81644338cea25ca1ffcb83234d07ae3c88e1083cf156c50941db8d3248020cbc3a1250902260cb81e703b6026426d879103d60fd41f8808914e21e441fa83f10112136c14d85e90ed5022606584db0b5e2b9c2c680890c4907ae0cb81e703b6026426d879103d610cc417829b0ed617a41ff84611e9616b489483d51f4d17a604c8791105e136c755871b0c12194c33c8bd305da04d4017443389b61e44219811f09b61e442f487d3237e064416c863b0c0a2e0c8d147d389b61e442c88405244110ce3e986030bd2320c494800c87ff02640f581e703b61e449108bd11e961fb43ed41eb832e079c0ed84db0f2216bc57381eb080a136c2d78303247e0a6c6b74197813227640cb83f503ce076c04c84db0f220ffc2198a71905e11847a58583225110ce1ff819707d2079c0ed809909b61e44755882f0e3600bc33c8bd3272a452a1ffc19707ea079c3c881db09b616bc573858d19ba3ca4015801b01ca31840cb879109b6076c2d7858d0b06079c0658119086610742a18ae701860fd41ec80990cbe4f141c281b11b621dcc9af891d124e21c44038a710d6e0ffc3dc828f1d3129c6973890d194e258a0cbc09913b2076c3c8819703d216b48df81e7091a047c16c860709b6181400680990b5e16644178f4b285a4c6428d854313b64204499880123121dcc17a89888a2f06340f7448d8cfe180c16c419783ce0264276856314e216642d792ed032e27c44f1898b13ee267c9c38359126a23f456b8a0113d61bcc6c38d1d091a145a56bc09914e216bc0ed87911d562a1e417871b005e0e8c6974197813229c42d7859903ce076c26d8791032e047c543910d0b022a2421c85431ca92a2625583cd0cf12a1e0cb879108c21e4426d81e703b602640cb8a710b5e44a47a5882e832f076c3c884db150e165c04c8a710b5e16b45448197285a20ba544c00b08ae3e9c25592f0832f076c3c884db150e165c886844503ce29c42d780990b62166400694550c1210243b5882f15c21bc4544891d15ae146c6b59283189202cc0cb4ad78a86156c3b7801518412a269768af311f21e747504a878f22026453885af03b63aac54380df005e1c6c4174a8794e2160426d8791247e1dac6418e5a94e3076c213c79103d110167a581350fb907a626d935d2395079e0ed842703ce0fd489381e9150d08fe0c4901483d316bc5808e6483cf1e4421381db03ce0fa41f881e9047e46fc28993c885130614006423f87e20fa404c84db0f2230bc2c641e9884e076c26d85af265a29c20f3c427053a1e448a88b0d0dce2d848df85ad09e6079c20280e31511079e14e836d178e08240c2802f047e407c9c6828903ce143c0f490f0880b1e44213829d16c246fc1b68bc709e6026458681db15ae45440178405001a0f449c884a926da48f25e3c39d26292d86586809903b6109c14e84db0f2216342c880e1178e007c1b6820716c230be7d39390840f1e441038f86978f136c3c885910b1a3dac04c871f089e4ce46974b0d83b6109c8a88a7095af0a7404c84db0f222f04866860b0c122b5c9c88c2f15bb1c6c0174ad78b5e0c0c0064a8789b61e44151839b0ed63b4c8d54a7d95ae1dc228bc5f318da239449a88fd0a2e29f2279c791073e03847914427884e16bc0ed80990f220e6c697442789b61e440ed859101b616348358f6d0b0648920edc09913b2076c1fa85d90132136c3c884f30b3246fc2d78427258a06445438cc5235631945c1863b0cc61dbc48e8af32862276a543c57d237e) (ReplayFast.packedGroup 6 0x1f7c3b389b3206248b417792a2836b27642ec89b9036a09ac312872f13d219bc96189728e5f19ac33b92c312e118964eb85d9036a09ac04489ff0b8a160426391b712362e242948081124623cc14d83a10b0f0bb40ce930e836b276413585870e3a177c2ee87910e5e18940da89e08c4b19d431289728e5f1c742ef85dd0f2219dc33881b512de18961d0924e8b0f17644dc826b0b0202242e285d913fe1dbc48d8b890b0e3b720dac603219619fc0da8eaf2436102495445878742020414d90a084d727644eb85d9137202241358587148226a22c3c26b0b0e19ac4ea45878bb226e404485d913fe09ac2e285810ede246c5c4892311e624741ce84c71dba02044ea930f0bf221d40ce828d05d9160604489a8884f131c5f983df17f627545368aa9261a376c51a84ba84d702242ec89ff0b8a1c74135842713e2262c4cf89b1051e161c2c089e28b0f2704263871d0be620f4623897507f615f2213c26b0e3a02242ec84270b0306e48654427884e14364eb867113a5109e4ff876f1236109c984898913c210c64ce85f32635109e2e289ff0ede1c7428689a884d709ac21389d884d71e441ce826b0bbe177433f8a7920920aac3614427873a177c2ee84270cc629e48248b69229e28444eb442793ae02242e285d913fe1dbc38e84270a1a10c22bec68d15f1143648d8b89123a238c4dc833d098e1a340d7852507f6197a218c76f12362e2448e88e30e3a26944be89ab05ea17cc8008b731f5e415c0b88ea912ce0f8c95a913d1131109e04485d913fe1dbc48e8acf1d7a26a44e989b91e92260a19ec9d313062dcc4b642c38f6e3b343d942118462084213fca470afa299a135c7690b0e29bc90d41e7935230ac4dc409980123032044c1e704fe02640448a0509b61e4413591bf067a0fd41f4851305860a6c66283ff213a109c38885830e2e1834446915d1bcd109e04484db0f223fe43ee874f272a12fc01743d5a38e1dc219ec26b237e16c40f380990112281419e86e915cd0cf63e981e722a209ac8df827f0132022450284db0f22331419e87110e321c5c01783a30fb21cfc1ea8c4920a50f5621c843d0a1e00540c5939e867b0a6c04487911ff21f741d1802f067a118403691c30bd20b6c9dc433d8b62136ca2a84bf22a246fc89480e5001a2a243978185087a143c9cf80148587463c044426b83ce09fc04c8089140a136c3c8858d0b2209ac1fa8cdd00562c3406582c318c24dc47f4829b198a057c16942c38f22032c26d8591265a163466e91611f9a12ac2c183f5184a2b548e193c505360b6c47f426b89b6079c996879104fe16442c6809901122814181912702ae3f3413587110e321c5c4578bd1058646ac6f942c38536331417683d502ca1832135c79104fe22a45e887dc83cf079c1f483f504fe022466d809909b61e443e9826b0e22160c38c87170b1a22342cc802f067a30349ca800d1cb606a4176426b8fa6079c1fa80990112336c13f8a0509b61e44135859905863fe43ee9395170d0b0e0f3826b0a1a16c42cc87910fa6032c1f483f504fe02640448a0519b6136c3ee9395028e0e8461d802f084210c40098e5b096e0cf42c091c305860b8c461426b83ce1e443e980cb0112336c1f483f507b2026413f8a0509b616342c88cdd018600ac01684bf22c2109c66f8fcd1cb64f141c289db13b21894569891d124e4f5c4718af3100e2654617801b1e7203643a7800d04d60a140d482e905de30744898984985f0fd49d3462587ea17a428c8db11c12247449393d715e6201c73086b70f363ed46cd442783ce1e443e980cb2181079e312827f0132022450284db0f22109c2d891bf03ce1ba40c382d90c761814119800d181a1c5c25f874e981b3cb401741e783ce109c2cc87d30c4a09fc0448cdb0132136c3c88c0d0fba1c4438b802f185e31262a690f4985f337c4ec8c21a7ae2b4e5698772981b1f4c213859903ce189404c808919b609fc50284db07462e1e017916119be4f5c4ec87731c1217a4569d39315a630244c245e98362470a0f3c427237e16c404c8089140a136c2f486e9030e0b640f38ec68bd3156c21385990fa6189413f80990112281466d87911c2a2e1c01783a30fba1f64388873f0bd20cf25c3c4bf088610e4009840d06792d865448596884f09fc2134ad398122b4c4ab47d384fe02243e98b0d8c4a09fc26d87910b1a164407088a9095e00ba509c20d1e0522a613f92248fa7463c8df472f897e400a312c08904fe1e442bcc7191ff10e962ad8ef0867b0e9417b88a884ff02640448a050af217742ef802f0e5e1e4438c8b6f0fa6284c1f88e0120720cf406c802104fe18946cd47d38132022450285790bba177c017872f0fa6284e04491bf04fe0fd438c8791074211840dc865f04d2106c118874e940b1a140eb48a99316267c4f189eb1f7a25d23e9c5dd0bbe15e4017872f0f223804023804b01324724509472f8af2022439786910fa60a84181806d237e0ffc57347d38132176426d85790e5e079c66f80890d2217742ef802f0012001c66d87d30b3216c48df88a90dd218ec0c689d91c122474579943713b51f4e04486910e32002400384db0f221f4c7b5806b269a1ba422b863b003e130491181928e5f02242ee85df0af200bc38c84db0f221cbc150830300da46fc28d83ff04fe118434281b9140a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc82b900117f63d6c7c28cea89e747ec65f80890f222b54a2684f3199e0604006921b217117663b98927100e247456788e31372274c07a85790ce217cc82b900117f625b47ad83df052e3f6a2bcc1b124f913ce14d8ad503624e7ca06830520aa02a47f581ec88ef180c3408adf218e03545809253226910ce33885f31fd9075e0cc8cbf011207443c8922507360a8c38d87d9005e03842798895163e0d241958a4723ca1eb40ad81610c16344c87f859108ee4384040808f098a18e4177831913fe1a340eb83fb13b21dcc48d8b890a5626e21cec2030d650e4630581ab1a11090610389f108662782103cb491db625d20e8c08903a2176405641d193b206643c8857903a10806301916283af0dfc886872f22a610e20e8c9d7005a00a40cc879103ae07441d08ff921ee45cc135820704021e443b78a0d0ee628049c991ab239d0806016802903321e440eb81d109c20e847fc90f722e644a466e910d088a1bc4103811f04822474491887911f223cc1c885f90cd6191432183fb156a024c21e8015037a49044cb90251b0e1ad435f820103462144424817d25c10e4647c8879133640944ef91ab239e18dc5a8898684d713843c88543278214ec2038bd2840f074427081d7005200b40cc879122d21c74131826b17a6103c55a41d183a226e20ebc1990f2215e42ef839d03321e445e081d1005200b40eb8391244a0a8c3ec86f121ee098410390e116d21ebc1ba837305de430c00689b913ae138450d858d08ea2474222938513a50e460cc8791178227520e8c9d903321e442bc8791011206640e885d90e9226a44ea8ff90de2276c4eb84c70a4227fc506891d11f22bcc2fc86bb1b6e2de41c88996907b4c642c847498e921e440cc85788fa7275433589d68e9307442efc79103320e7469745dd950a063401041d1833217640e881d78e32075c2ee41d1811214844ff85d90b02131c2ef8521011207440cc89d513ae283449188f313aa148404481d113ae19ac014802d0f225044987819d07420a6c31282ed09d2330a312c29b05ca50ec17645df93b20e742ec802d033218943a4826116d246ac3e9883d0cd619bc2ef8972907b27a433b85df12e11f4e31281990e92098437885810a42176404489ff13aa275c1ce8b692356409c0cc876f1246241c47984c712362e2448e802d0bf22aa42fc88f5130621d42ef8291052625b40028f731e2e22dc35e84ba8e930e743c887dc8c4b0e7429085d9011227fc014802d0f2228046e7876f124623cc31286f121ee09845b489d50c860fec15190e105da0d2404e93f1016202bc3518316884f1dbc48d8b89124623cc48e88f911c6373c4eb842713a518960cc8624840f1e4410345dd8fc217747b082590e9a2c0c686472fa21a4a62103c207178e291a312c7911ff1177e34c8adf21ad177638c87e10fb517660cc87910a4f0e848b4434f869e1fd2135c0090c1209ac330427f8be6311a135c4e7079a44a20ccc5dd0bbe066401741b58cfa180c75741afa0c626420ccc0890f2206d438c8199015a2e043f1868304c6096459b865f08462efa0ccc5d9137206642ec8089035e07440da81d713fe171413f89a904d63da48db85270cde307c4b68a7112a9149e60f82ff12b229c44b8426b923a246c1358b8913aa3b741fe8af3098e17e443a80390557265c4ed885920c60a5483f85a518b50a1e48d89d50bf2084213fc1b50e321e443f093dc8423260c98d8996835f27642ec89b9011206d40d7839d0bb206640eb89ff0e321e442b18287053a08442938625055646dc13f91c685570e7414e8dcf123a276c4ea82ab13a5189698389ad136626ac60482ab1239149e10885df0bba1e448d58a7b170a361458442ab8cce1d22143c089036a17640cc81d713fe177c4d482871c123da4177874714e232b2143c0890b8a06d42ec89ff033206bc4d4891d12362e2474e8af3098e27544c189db07fa28b46db8e530d921b1c1498291147909fe15181ad23b106be1ce827f23b506660da8719033219ec3124199811217640da85c5033229345028bc520920a8410889ff035e27640dc922d155e0bbc1fd877304d7246c5c48e9d137106be4c889b306a606bc177922c84231c643c8839d01c62da46258255203a13043a78b8308f640e20d7c9b113563d9c4d94199836a17745028bc520920024135819903720e84153929283332f1438c8281035e15f40cc81f1084a0e8414382110e9d066638c8a55033209a411d87d10e9909ae00480890f220e7407182ab1fa6359c12f41cb869a3d620dac9d70bb217740da8089015a1cbc0e583e70bbe1e443e9826b107a198c2e290310a4e4b2442dc30f1969149e38e8526907b2664818867312c909ae1358990839706d439781cb13ad1cbe04480ad0e3a1cba0e5c1b5011202b43c885d90bba177c1f3883d0fa61c740e592c90d1206e4187865b0ece48b20e5c71d0b8a1a240e590310a4f06e41d084f50cb6197c3ef876707f648b417682ef0102223442d8526911b25fc4dd8969122a270a293c4c70a4d216e46388e30679072e344871d0b8a264c4bd89990be61ae4818912b12ca1864178827911c223ac5c4885b03960674651865e907b02240da83e7015a177c2ee85d90f22264413587d386120a6c916426b8e3a09ac397c67d0c4b180c89b426b8e3a1a240dc84f50cb6) (q (ReplayFast.packedGroup 6 0x192634484090c1244848c846259cb62b842049190884f12240cc84268b03242c4d9448ba75a4c4a213c791084d122624480df011202b40e881990f222cf401744898912118406f8089015a07440cc87910fc61f3c3448bb3005e1d942f4910b221e2f8a244c0df011202b40e881990f222b743ee446183321e4406f87df0fb20e8c04480df015a06643c887df167a0744017444f90d214aa06fc0df13b103969288fb881c7038433c40df81c613840cc879101be11848c38d2701ca102c55a8c272655077636e874e81cb11840cc80e301be461c69381dd09c21e444178489023e0e14044802b03a2442c2058ab50a7246148d0809305ba150c22784a3087a005407285910b32290c8ca85c30dde04443a781e105aa3082072c01501864c647f480e51e721d3c0f082d515a624745798871279a2b92244c02b09c243e2230c1dd01be06643c8839b244a1f641e9c7170fd90a1e301867b0cb107760cc80e301be0774143879109c23d3c01581d107a62eec8d08b9287a7038c20580de850f13843c89225054612bc24441dd81be038c0cc8a61005613843c88287140207741e98445095614e42a1876f123a275c47c89d50de64df21e9c461225107760cc82871b9e037c0718a611402122c27085210f22158c1cd92250fb21bc425784b30b1a14e452387af0a863c0c0ee876f03f2082448e860d11f20ecc4ea83f9080222844428bf0850f037c07181d10f223bd420b871b156a4684171925a84d7024472240df8332074407184e1005e1e441e985811a4e1f64143811f0e461cdc04d8ab50a7609ac203841d0cf2396c31d80df23060bb2135c0e303320744270802f01362ad41fd87910b02349c14386f107a609ac6e784070cf2037c0069279238e27541fccabb0edd0a1e0cc80e303a200bc2c083f9050d16062708791027204d45b08ab487f306640e880e3005e349c7d5872324de494455a8d1322e649c2143c791050d0f4e07184e103a206643c8802f01c2165c544809b15c50f0e4f9866b16890aae23b896c81c7038c4ec42878fba1f640ffc7110fd9038e4dc83d303fe06643a4811f0b02022407189ff03a21e4426382870ee61dbc17782ab078627546048c1f0cde0a6c0158199023e1e444e9901b243633148d583f92046022c4a443f981121e4441e818f14864654a0642ab93fe1dcc17782ab07860a6c80d912f005e075c172945d05cd0f0e9718772855727fc3b982ef0ede373c50093cd1266211414682ab005e2b4c1d183f885570aac6048c1f005e255c1d181d6855700bc60f83a303ae2562143c581098e0f4c0ff81990e92047c071808913fe1e4448e892312360a1c57988f317120a6c4ea93cd0c9200ac4248599132e189441e8db70bf2418c14b882f12da0aac421866f07fa0f6447a86a50785192657984c703a206643c889971b6e17e4017829707460aac3ee83fd0de23f14324484995e62162421c79110861d948d585910b1a036422786e915ce0082421c791198a045c31b483d85360c1478c8ca10eca20f23a4c0e303fe02244ff81d103321e441e98a870e221f741d1802f132e15e44b6835305fe24bc36091e913a5106630588fe87a7038c4ed41ff8112038c0e881990f2248941cd82a30fb21fb439e87110e2e00bc5ed80e103fe002c1a483d306de10640ad816102ce075c54290e10ac20c1400a91008c57063c31d41ff8f2203841cf8342822f062490d40e393b2038c0cc811714c2275a08bc19903a2275c01783a31f55038e4dc8563011227fc08b80e313aa1e440cc81d10c56122c33589a9132e29b4263876f0bf22474491892710ea23e44798807052e0a5451f88f50fe6001442888ad17e207fc18f83232536068a315c7290e4644bc3ee4625895e4eac2c6442787461f72071c9b9011227fc08b81d107361ca40cc92251e96038c21344898ed61d242cb442781122754506892311e62474567866b0e5207440cc92250e4612a425982a30736158c4d48427261e067487082ed09120c6405780b1088218ac21d40e386e2409c44a80db01c6189482781611a6d122634c84888e93038c8d545df84ee2ac2244c791111212bc2448599148e30d460083d921311226835858f235612222ecc72d0e563d547fa44899e0e036c5804117833232fc4eb811713b1075e14d888c822f12240eb811706020bd46d884771295075e30181eb03ae07443c88cc709ce003414d8603011206dc0c4816927b6083a23bca19036213cc93f8a82822f02244ff848903ae06640e887910bb200ac08b83a308ee1f7437889a913061dcc49388071246241c48e887912da19dc13c8f17186e09d42368997051e0d341ab8f590ff6210c1d845d9805e1c6c8f444f383624a72244c08913fe07440cc87910bb20c0417a82ff0bbe0e8c17780890e920a6c2798207005e25bca1591fb20ae24740b588e3059a2fcc79887af0f5a0f6422784bd091113ce279802e8e9336c42bc802e8bbf0bbc3ee871b005e177c14d924f05ce023c4a445df9b6221244a545d98112075c0cc89ff03a21e442ec802f132e26a43a485de911b023c8e045df9372274c33885de8e930e8c3a44849836249fa3a4c77312361f74378891d11f226e44e984c70be62a0419188088bb302244ff81d7033232fc38d8889070a265c2ec89a88bbf1dcc48e8acf124e201c07a88e31236) (ReplayFast.packedGroup 6 0x34da484c29d06e21e3c16682cf1212383c03a8c0da3e6409a09ac29d06e21e3c189909726d60b3c036807517da039c0148135041a409a600c30910912ffe2a7840f0d1232bc5fccda3062d2fbe18488de97c30a741b8878f0f6a1edc58086e5020e4eb40c4893a97b70ddc3da4bd38d7226aa5e8c67517dd0da636483690f3d2f3e2d286c70f392f163068d6e97771bcc7b94b738d022dca5cfcb010dca0dd463e44678ae6119c3ce4b9391aa11cc40785a9044a41c25c3c2f51d15091e0a18246970308ac0f84b738c0619725b4c7c31bda3e02582c28f160925167d985c912892d4636c8c1889a313445ff48c191821e125a4c31303992c361fd853e91831e1c34e87e8868b23047b4433f868a1d8c19f4b098fd2390a581c29b1e312be6048808d24120032573c53702763aba572d1f11d5e04ec29e4ae380b613fa56fc40f18ae3a6c25490da954300542214a4d943210540d886810c0634242799173001a0a946899171282522fe37d8cbb1419216624182d3275a144c2de4611a3ba1462266caf70ee103ee26e83ef0a3a2e0c31c403595e62b3c2648f8b0f3a13f411380fb08e2203c3fd80191056227401a8061056a2ffc2664035800200d430844cd959e133452687ee90a30c240e6434f80361702114c351069d0736341809710a238344328bf911be073455085c50a8627744ed8859132e24cc49688bd157a08a42a981e700a2324c378907b05362e8c7fe92ef059e08e48ca85830b1e23fc20c8007117d2a860e688df10ca38341f382298aa636a20e6c1cd178638320e6c521012e2fe446f86831c1a150c432885113b627744d4829b0452265c0e68aa1126622f446481e71c6e01440408ad511fd2a8604b89d310a22f82494d1c5005d073630581b721fa0732428c30911be214245fc65b0cb206dc7b14851a0f60c245fc8a6707ce219414d868316d6166404b92ef1ffa160c42887a30a62176c72b82e890a31a0c2cc8b6b06120a6c5fc8a6707ce4bbc7fe8583012e16442c7875f21de214417481b7190a0024508801f1f39214614d8309012e1a0c01f9209036e04e484d403f91fe00fc64247a385360c246bb8cf921362c1c0db9207001235d22c1c8a1243a16442ca8531095a2812288ce5d0112141628888bf1349025e04b86830612406a04bc6030d06025c00490050a0a025c39b85828a2322fc69045058d0609ea04bc683012e09ea0dad157177d025e04b850507f61f943418603001a06d449482a10ed613a453380970fc636a40248045098a4f949648b6b06122c1c20e82cf070a22341a586b713ba1f144a0893f11922bcc29287a3138506d60068761036a214404a851090a3180c3418b8515bd06d63018683036a21445504adf8dd234640104aa18cb6342492b41b5850e1c4c0da4851801a0c2432b860305421a0c5d982632879025e3418603001a2e7c550809710a12b761b7833e812f025c7464aa18d062a82288c2a101a24e0a04bc0970cae144495045838c061a0c6954511827a2c1a282c2870e26180c341865d21ee1c4437889dd16d60c2413d81b717f21cdc319858307d60f644ed85431372003404a8cd3160e50544a088bd0a0a26a461a8599264a445a282c5050a224ca2569cf23220e0d0a085c10b0256051a55dd01d07e24a7a55ac54f16b52ac62cc901295170aa487246cd8d9a4232544c19100412a1e0d88a9e94f30fd42ac8e8f0a3e1d94028863714e305ac1604a6f9136000c1f1421d95161cb4858821d037e2e6a533d11713b5295643c887516fe0b0414987ef06c2203a526c2910c0221d2521c3fb21f5290679e80730f5e3cc41f8851e946b1a2c8904a11a1de115a502c13b0bcd265620483eb087924560108b011a3122de26088b70e2612143a749138ece1da41eb490b8be22eaa2f3c5e7011217b2461c9f1147e27aa460cc3f1db9067e044819e917f132426389b6916f103425e843c915f1b2c73b8b1a9153102495748a18ec61d7c68b81b121f90dae471904702e2248457985f317c22fdc7d782b306d621d440984d51cf522363018c9890d3137426f800c818301d418a855d2376030212dc7b10c66096c216874a8f631ec43194851881e3aba424c29d059e407c03a917890872f3c39b87b88fff0d8c13c87ff075520f617983630b3a2302065c78d019520be301876a8f4f02242eb840f21b51e462f986b9117e2db22c0c581135d1d260c886348d4b241c25c8a2489131b1c364881288c30e6c3ec442789761caa0f5cf0d144907461d087d883330a3c7ac40df8846197a044c7910332037c04480ad0f4e11841f384270cfa180c79381d109c21dac2c685970912422a0e8c08901be02b423084270cfa1e440cc87a71e4e180c1f381d121aa07ac802871b0d4a12241d1921b1a2606dca0b909b0b32290c265863307b2276ca1b8933117a502a36ec3d919a11a96301867d17662a0c0da44898112037c0568461084e19f4793860303321e442c685971486132c06a90e70041109e04480df015a066421384e11455109e24481990f22109c67346498d1630b2213c0df0912118404483e7015a1f8c34484270de21f3c3248765098a1da490d9121184606dc68983fb2136020404791470b7e4b249e68ed91265192621387cf08c2037c3f1848901120f9c05681990f22442c887802b0c4a19245e9914b0cf1))) (q (ReplayFast.packedGroup 6 0x108c6f38089009e197416b876b1846486a04cc7e50f661ed408987650f0210b40108f31046a1d346af8559207a379c044804f24b21c5491f8e69013110b63f28113003e16dc23f8d89117233bc1bd41df8fca1a3c36c842d0f621d7c3c187b30f6a044c11a8021090611fc67481df1b111ec634787e50f0210b434786d90c6a1f943c181df04b510b636c868f0fca10b43d88780885b1b6434787e50eaa1d7c3c087b30f6a05340898021085a08e4674425b8f62096c31a4cf38aa61a242078a2b096a33ca735c68916d5398633986b9186e2414666860f037a0cf272ec00d005e47a41f5942094f71a4453d4e558d8225ba722c3ef0c71383612e832a9c1700f44b245fd8bfa21d40aa86469c1317246d54def92e63a5c4b24ded874647a26f4d289041921f6037887c98c3154c34a8c57081e3a3425483168117022c8d58c610019379e3d98def0f69378e303819284b7096c1198284991b180c6464ddb850a1d3a6d2c06f060e0b3a42cc8590f7101a6034800c8e931b943a44d93896a179a6c6ca89059936164ca8409098612a46f24d818d2a2452433c4b1027600ba227c44f10cd35e60d886871a2e487409c90fd24b2182c0d886870cbe4714017828100fe49ec2128e6b0e9d18a6314851c9aeb002c00391830c9e18d26b3cfc7057a3f5c160829306c23d1a52ac2f102ee19a42f888e310f2317c30d8fc7057a11c41ef875b14a935760038c231aba40126a9c68d061a1fa43c146fd8cca1bf4844872a87bb1fcc1ee87f49a6f0a741a34d2f89ca138c0064bd786c641c2574c3091ffa331c03293f30f46440a518ca31243900ee2f883df18a613245a186fb108a1f040aa893f10e623e4772803b0fee218435c8d9315022f5c10b421d82aa19942f8859b0b3e08744098f4710a6186c5cd82b315d1087633293ef0d9e087259fc293052e260c032899695d305545cd82b10dfe068a45cce0707ce16ec85a87df0fca01942cc8b5913ba260c4d489c71372255479288b9157a444c7f847cb8df63fc23d4c2a909d64b62256cb3f26722cfc3ec91f51b49116e5748da880d701ac00644558f52115404480ad0fcd11563d4847b0ec61d8422c845508b600ac01684ad0012002c0dd902305ca02743e585390aa61f9a5a5cb4b1f11349e14d8309204600a409c81bb213517ee2fd8e0a89bf137c26e800d0eca34861fa81da970305fc5c093fc9a3b10241f484389a33256c2a489be99e714f4573853899d719fc5358543251e339e26f84dd001a062473e4ce184ce0bb266dc95b0a9626ba535ca6b13b1334e301867f1991333e11d8194999347c47574c998d02326265ac7691fed30467c4859d182132b62ce89b6994749c43308ca31671329e32d8d090e49328e09e8ce09933180c78c44298852197a642c59d136927364d8859d13992466976891898cf10346c7446b88d62892103c663040e2d042bccc6513ad081e103857918ce275a63ec2db0fad319e3018c6592da19cc4e94c5b8f0e485c6d1420798b6198c30488050c06081c3b3875f005e49d41d180950caa1f5c173877d242e0c5a103cc65040e06c42bc9275005d31964f889e10cea31944b9802f036249d2632c6750af225ca62dc663005a00a491992270bcd31362f085e3081e15f40174c47935619c44d74c3b860e37ea5cbcfad154a3eca2f4c3a1074617a4017493b8026384c0498c4d02622e5a484c5c91aa521263e082530f89070e2a48772829314444048877055a0d3415c8149288e3b120a4cfe7135504d667f850b23ed035e0758149022901961b8829d026a212406b8303026a001c0328c4715fe24ea06bc303026a001c484893b0606242461d806506e20a740e18015026a035c0208b01059e39943bd877d0b7a11fc241844292770a741b8878f068e24ec00d801f046216f47324c47860604d4003829d06e21e3c7ef801f003616f488c4c0198e225a2484c13518760a741b884df00da319416781910efa33fc28c4303826a30ec3ef822f18b641ac81c8b6f06052126036862786120b3a09acc3b0fca019414e8371188e399409a862710920b3c6888078909330ec313813507ce311c73287e5053a0dc418988491a224c4a424ce0f1a223032313cc3b053a0dc442482cf0efa189a424cc471cca1b941b8813500ca1e3c57f893b06123ae2313c06506e20a740e18015188e399461d878f059e3e343bd81890c62189c006876b079e10fa09acc471cca30ec1b8813516021b8c03a88491f1a1df4318851e826b30046238e6518761f942ac86eb1876019424284811ffe04d400a89090ef6110a624c5591ffd30066238e6506e2007c6004c4798761f7c032829d06e21e3c3d58c5b1fc2311c67f822d21b1311e245815b045a00346248111188e0b3c302877b18c341743194c49801a01e401082cf1fbe120c3bd938e98770dc43c787b7189230ec0448c5b8b5e08ba624c3710f1e1ed43db848717c20a740038c4700422fb402091a8988f006c0888fde98770dc43c787b50f6e121c5f0829d1fc208c467f8021091604440ad8fde80cb0a741b88315059e01bc166901107ce0194606822d02b630ec70790070419303614e83710f1e303261dc29d06e20c54167806500de40441f382cd0f1e16140e1818903222c04006860507da18cc33e9023011e039c49d4c2f868e308612f8c1d82b6) (q (ReplayFast.packedGroup 6 0x2bfc32a872f0b2d012e02385b30b6a291c02780cb015a0224117878d0cfa180c3728633030e486c3b581f12436022402583c528aa436a025d21b14220034025859683e347c486d83c51cb506ae06580ad011208bc3c681ab0d161cec0f8828d22420c342f2923f1a2e48747039321140a330a0f8c089019608bc4cb81ab009e032c4eb838b1c0e274c4d489b9098e372465441ab8112013c065822f1be904863b484e709d20a242454047808e045e065885b0159035602780cb015a1a242708a2b22361e9a023c0cb015a1e3406a80090242045c95384e90012001c044822f061206ac01f80470d16160c56541ab81122c1c54a936316bd045e08b80d509d2032c0568089045e1e340d585951c521634025804701b207c2161c30d1ef107c6044868903e212bc2f38cf9214a316a0f8ce57152506ae04480cb045e048406a8009009e02b43c6837f221a06ac7d3845709562f8c34581db8362197a0d5c47b24a5048606a80cb015a1e34090411781aa032c056878d022e04863018e10822f1e343d987b7047a03542748d0d009e032c0568089045e0b0c57586eb0c9238a424284811c862f8c2f640d5819602b491f8303011208bc3c682d70cfa03545809449226a1ee431a876b022e33ea06ac0cb015a0b5c33e923f060606ac71f804f019602b418182d7247e048400a801d0986315c065830305ae02b40d5867d247e1e34a2581db218e03545d08d1283b70c0c02780cb015a48fc16b81ab0cfa02246bb8d5c835719f491f878d001a486c714858d199247c420a85e68243013c06580ad0cfa1e3404481210356486c714858d23e2179a0d5c67d03060e440d58a7f03b645d4210872522ae07c216bc04f019602b491f8303011208bc3c6837b0b2634443dc81050b1e165427084e71aee003490282d71be9164e04480cb045e013c1bd80ad247e0c0c6fa804f019602b43458089045e51243c68d250ed612bc90d839103561c948ba437b8606013c06580ad011208bc3c6871900f251241bd87550b251c6600e8d1120f90dee18180cb015a0224117878d28920dec2c9c00d09ce1ff21bdc30306f512be04480291aee164a1bdc78d019602b4044822f2892182c38c4303809e032c0568089045e1e341bd87b9095e0c0c00e845119f601e400692a70ea61d561898a148ea7013c04480cb015a12bc1818451001a182c3c6837b0f7208bc67d92a70e33349457444af8196372a1bdc04f019602b4044847b0d120c0e1818a33100a2842181c4af0e4a3e9c014923f21d90466087823905960dea065c1191892032c48f41198232013c4eb41198ab21e342d7830309b6145408c8e0101b6038427b81470e320c3c3c38437017d1c66181878d0e7616bc26d85151c02036c38c87530dea1d5493b89d28eab046418185af0f1a136c28a8e0109ee02ac3c386a112d91d4e37a89851cc22d6c4b1473b8112277238cc3f71602479a38ac25519fe1b946e2465185460e6c23087d7096a3d2c391919d04c23c0c1a48375008e039a312d11716962f722f2c7690eca28d2256cda112c110b62168f5f129510b617982fd12c50b5e0d591748517457420b8c2484ff274c35c89d684ab1e3c8f141df85161f7c4ee419b9eea26b20a4c1ab153d04fe3c787df09590486301840f1bca29fc6978cf2813311248f0404f8d361f943c18309009e1f943c7878b205644ca027c7e50132403c8429427009e037e3de9132809f509c3f28099210a1e0c02787810abe154c06f82ef201e1b8435b81df02424f7c14286251b9e10b44cb898312da3ef44ea4121931e279c4d185f30291037e3f28aaa8133013c37087e501321cec06f87d704b240ac14240df8fca40ac090804f0dc202645978851050a096412a8ff3226502663f28783061a02643f287810a861e0c0ef804f01be04fc678819b283609fc01785e70e3229d213fc6e119fe1ef42888dcf05de2cbc0838a471706166435b8b1f07463eac3eb85c50de21ce413f82d7085b26140a4899885af265c00a851105ae05244b189810cd2371c65e88e107f62f646bd4149851e052216bc97f1f7a25a213fcdcf1392266c6ec8dc710ed066e6b08a60827f037c090c04f03be373c04c87e50f02150c3708cff148e166435b8dc30aa6260c09f89d30a0a27544b68da918be23845478b8910de20248308291052626e429285291e6641bc090857112a504fe4c7897913ce27bc4738c5881bf1f943c0855304fe1d6c146804f0dc2291c5c18b2f020e1f943c1842d0132077c0cd87810222043467f86df0c4a36a42f287b101be1c5420484230ea62efc92c86570ca2083c3aa813e81bf150c1c282db01be1bc439c87c9128223244dc82d70a491ec64d1828f131d09fe02786e117062cbc08387e50f0610b404c87810222043467f8a4703be1b7c2a9827f0c4b4f7c3888cbf176a00bc09e87d684ff14140cd8da90bca431413f87150812108c20e8753177e49643288657041e04fc312875582d2025604a800c8e2b3d3438a8d8f0cbe31fc3b2934110091c5639c9259232204fc81d82df0cb909fe2a1838505b6037c378873904fe0b5e1fd91912076197213fc2d704fe271216bc2d7227d037e06f8752885b0a8c1a18399068e3dfc16d925902ce196a16bcaa7279502663f2827a809f02643f287b30f6a044c3c18781085a008411a87550ab2) (ReplayFast.packedGroup 6 0x15a46c34c0d8d763c525f1cac7132d2f660268c1497af099c9d84bcf8d96418a5dac6bb17752e864f689e90f321d4c63646738f7a4c5c4cb941f288200f44b1867322912e3630493689563238c57986170f3a0f645584b63899e172c0428528806b167401a426b9b4e466c135802e96bf0c441bd475d871e1d725aac3071e752d2e09b91048d0f1b2458c8a9d1dee304a330c5a31a8915f6612936905c6182433041db8d0e076a0e1cfe3038510960d891c500da1a1468b921d027200bc92c825900fe15f4212874e96931d346af8726943f0c2c5a4408d943e14f429c8091011a332250fc765143e34ba57cc415082e2be25a4c09314624874591c4151cb52c4e04981b71a5e2c82574c5d321051b0636082ef25da2c4c574897696271b0417792ed1caa2ba617f945305ed1b065748e5505fa1b02574c97705fa257a360c6c112ad2b8634284bf0e952b7656e8133000d2b76a0e813300112b2e0c282d28e1b2d8c3868f82958343f4172419f8d1a067a55dc15102f52ae62e7838f0f892a9e2f888e315e621d458d82b30f3d2a7e1b18f8a952701743124a8f8fd2314253fc7e904f529de184829b036e0b9454a8a75827201ea0c9c159032520d634484e101a9029e2808835014d29c62e88b12948f0fd4a1c84c3169e18ec00f8de294732c0c650901b146b181400648c1861a2302519c309060528762ae87868ffb05c43fe8b7e942b15144c9498f836201b4176497ba54e0b4a4b5c5531cd5252e49a8907177524ee6cb818910d1247e7b4891d15e616947a985ec91cf41fc5e7880f1b2a39d43e148c58daa3c6c40846cf8d9e0d7c0bc8f09147122e61c78d0691271c0c413c38d0f8500d656780351f112016185855512751ffe149805705791ff63ab875b1c310f7644986190c2e05c41ee47e58c12182c9ea47c98a9a45ea353c6b10d661be437b86a68f670c1453240d1812a034497d47b19b0e15943ce47a78fbe1e2c3eb472190d21daa1abc3571a1d194604486508dfb17c437e462d855a3ba22f1c2f10ffd101609b840483834b540e044e5a54e481a22ac2f317ad0df61528826842302748be41ef85363692073c29d15b9037614d8c3a80db2b8472d400d80da0032068c0d10019027606e800c80cf019c006404380860032026c04d00190116022800c80830104006404980920032018c0310019002600480e6800f001c073407b800e027203cc0bb1d720a6c03d80790bc6178459c81ef05ce1c8400a85310a6e00348d583eb087e10ec1eb86912219066635d91ee80f30664898829b05ce026c87b87db00f61c848d58cc50f1600bc90180bb1d7200340f7819d011234ec203924307d6150c1eb8a6708aa1164319801d14f6198c03c82cf069627643b7891d12462bcc47989d50f4228fc4f941ef8536063c0d69055225e0b9a0ccc0bb1d720a6c03d802b005a102c613925d1cba33d40c781ba81d7253c4a98f8b12bd035e4b5859d12cd02ee14d8c3b0126437c1d183a11672369c03e407b8ed213642728d2f09c607bc17482e70366460c8ae8da700f632d403ec40b0aaa14fa03dcd2f0ed207bc17482e700f60e8c2728089073603ac0d481b709b2131469d807d028e035c2aa80ba81af2764535842d03321dcc2fc8211123501ee3b481ef05ce0e8c2728089073603ac1748d2f0366369c8ae84e3230606a40db819d09b20df41668d3b081614fc2a1855500f6035c21685bb14c2275c0cc89d90f621dca1bec76903de0ba469781b31b4e0b9c8ae839b070a13942719183035206dc0ce84c50696043c168837d14c218b469d89d88c5b1e9c88e898712c626245048b450c5a4a6a3d3c7a71b620a3c3d989e912e636dc3378ee08f6736c43d98fa512e11ece6d8866b0ee21ec63358ab88f4f25ec4cd8965133a4a6c59191b883df34bc27287690ec2022404d81ef073643840b091af1a6907be0f78d2f09b2024c75c8997012613644aa89a913060a3c0e541ef8a5e2e344ec4199930e27ac4d68959241a06644cd418383061a640f747a394361dc4337897288d313242cd846919391d563e08dab26fd1d4e95d89ac8e4b418c4cb471f93f627cc77e8ac11419036606c800c8e3336c49d9892e8dcb131c2a288c51ed119262638545162917b62a284c719363da22c9c7b90c76160e1a58a708aaf044467f85af00da08b460644ef8eae1e74277861689d30af42808ea91c45139e3b382e902ca408a257c0732695122e14e8abb1e750236046923e854f2d5415c4109861e155c7098a1d082e122c09e82a70ece0422245c72109150a9e2ab8a1d082e384c09e810914ee0a941538ca289572e8468491f105c6492a245d2710a6e344a23dc13d17410e46207911b184634bc06a437f89b646fc28a85191c020fc438f437b80e604b2181c55918d50b5e4ea82a18e0a2772117cb19045e304a144ccdd0946004c84f422f8b8a0fec90a41f18096156416141ab9cee187a090c767199648fa08bd2590cbd038e3ca80e281ab33cc59d404b9c0e011c0258089045e274c4ed93cd126617cc4d4930b1371032e5a4868b0fd230b2025c0ad0d1630b45a480890fd2011e0658047148e045c02581ab06ee03540c583131e160b54150924481ab032c0568689022e00540658047148e012c0d583770242013c0568089045e1e3406a829b0ed648fc9f987a322fe)))) (q (q (ReplayFast.packedGroup 6 0x2adc39a470f8c660b6437646978c062a1a343d01b0c0a29422f1c7bb201a01d45804573880637dc1f144018802125424d856e8a8f17dc29fc295101113a6426817c897b50f4a1a82e68973019c28d42758f1a16bc3dc41738d8e1a1a0b6c239021e0082075c03d14fe1a2499940a3a0c21c3c1c68b2a807b020c01e853f21aa154c21680150d2a277473384bd015a03ac0518977139e27cc4d9895f13da09e4264805d0cda09d40b98c5302da3b54959859f0b360fec4078441037e12e464f417393e625dc3368279120a25042748ec282db22f4629850314863b52051c42d02e625cc4ad941f135e272c4f4816d00ba0a8c264859d06c62e842fc8f7712660a4c43d80a308a905ce2a38173187626b22a3cc3b139105ce2ce8c6d1272201c496886f157a24d4483893310f61aec2648363187625c44ac82790bc63a5422a91ad18b23c3c398838d02e62cc42b940eb931a258c4c4897d130245944c3894b207d00f686a853f085a020c34a89dd1cce00f41f3854701d626244be897f130245947e58b8f207d151e4e789f313863f2c4a088bd14ce34a2075c69701d626bc59d89ca81d70d8c61d8547134e26b435d8fcb0c0603aa2a3c3630c5e24cc4968abd0a8e3fc44a94547917a151c792860325751a5e28289bf134a26dc4a8836318763e2c4de89330c0621ec34b8e6308a900f64ee8e67132e4c5ca0f835300791a5e45e805d0a8e32b428140eb928224fc579879f01d626cc2a389c28a7f020c34b44bd8d2a180c56f408393ba1d540238c5b010643546e88d3b0aa61a54733801518c200544eb89c712da26a452d89d5099209e433684bd120a25045dd84e98e663bac44981bf08da3b2225ec5f905461e3c45e8c530c860fec5fc853f088210fc18b82dd097212f41ec873323ca140c481859911f2335c3dc427584ea0d7c0b9890510f60b020e7c66d1282250c6298907256609d4408408393ba1d540238e670c1e14146d490d5259210b452489c712da26a44aa89b91306296c7f889450b36167c4a08083117a21ec46484e9039e3922524c9c7135225544dc89831fe229247924c5ba2661d5602389dd00ca1a5462d87670c06181c5b583092046150c2a980810a0a36a43aa8941119214a45e14c5b8d2a1d246c0837917fa1a543a48d81003a4f9400a818918b6361414d8b6b0612349c811855322d5316e34a8749031236041bc80690c4d2ffe23f843a978301cc07d4bb380a2189a01ec38b192600f44a38963100e37f259dc363148316742e48c6e9457499c1a04a29803e121c6c44a1d862635b248cc7e91bd51cee14d8a4116691cbe34a83f515e202cc7264085810a020c5144109993a28743cc81091aa6042464e8ad10d4b17a4186806d1a2d0426084896c8cab28ac865452d87f614b2103c793005a00a42f38bc08213399c39d8e6713ba28744eb8799193a2b44378885b002a04241cd83a1074600bc8f4840d2386081c97682db11be1e0c9e6872f0fa224d435284b6821332743788ad110b628744eb879902121d7c3c986590cb644dc5d98409036e025458386551456246449986dd999a0cf232aca1d222e2cec8404109993a1bc4568885b002a287408487d70fba2ffc32a8a0518b6150c2ac802d143a445c0848e670a22281425389d7193a219c8c886dd135119563b382ed1bba19543be8bf897ff216c37886590cb644dc5d9840910ce06dc72d8b0724c61dac4349117286e2cee499887b0381287664e8ad10de2444c50e89da961317a49274a2b8ab24a3c1fa886902b22ef250eccd50f4e1f7c1d0813d0f0600bc16d84b10cbd077e1878a1c8213327437881090eca3a6a084c1df193a1bc40848c4d145504260848c9d15a20054207855317f228aa0efc1df161232720efc109193a399c56886f103be2cec5ff911a82133274378810899471f7c3c04c9d94da275a64dcc4d195d15ce40a8099107603342b94bff802a2ffa552c8b9154a41ba63fc6090c16003262cc38f028249aa1bdc081070a2e5a060c3150aba03041bd4bcb8de627ba5b4c79327792b464eb868914d924de4f686f313e520c677e89ec84df1da428a41c98d1a2f2a0e3c66f1b6e2b420b6c2f104de0e343858b68814705b40b982f10636028c2d085a31c46203c225885d040606fc49f894711f2201c35a8e75071e412a0dfcab9103639d477340a382ee27840b9816b05e20c6c3cc82ad17ba24cc4968937127220c46298801157a21bc4038ab918b203b40a18f0f24d604040df81c703920e140618ecb01461dc4301808113e20bb4689867d037218d44658d47067d316604c85730ade03342e68db4961713dc56940fb81f60644585851b059e0fbc95340fb85a203ec16a4c5787ea1a542ac8443087e1294523473f955a103c22082df0e7e197a57bc7010b9a3812084c68916761d940844a35a2de1b0a313c29b0c4d1eae57b876e81f71d9c07d92a686ef33fc1bb87aa90b3181c51a47ab8b7233fc58081910f560b4c3b38e45254d1eae67f81910b722c042898c568c531e3c38a829d0c5233fc2d787ab032221641698c578c7210bc51a4629853a1e3c38a893b1cca1b6458086e30fd601d49c686291add31463c9834898931e541a44b21964215540488cd30a7130ee606896c97431e645d08bdd01ae30ec2ce8c0d139530ee60689ae985b040c56e4c1591f2) (q (ReplayFast.packedGroup 6 0x15643b0875f0d2a45ea59ac30d0d16228253ac2a514e9129672d9369204510fe1fa843f088612948298f3522f512de8ae87cf0fa212da18ac55d062a2f0255ac55916691cee2ac873a81670fd44688e8f0d2a3cd428f84df01651cbe55a804f18ae1cbc00a4a398d3216e451c4d278d32159c4268a39960228e209ac13510d134962f0919a9a1f181496584e69a1b00b438b8dda869f007c1a74d0985362d52354c39b0d522c7a683c00d0a312f060398bc11e8a21a2600cc0113751f2626c87c883a3179c0e8802e885f147c28d8cff085e21a2397c72f18ad33d60398311237a4cb2679c60919050cb63b4832c99e31bc427940b3816600520f1c3f5090e11fc0f18e7299df396c16f92fa81f7136403983070aa203ea674c6931ae133665c1851c877f01d442c83bf0041335e3b28ddf10d133560c786991ce5334e08c863898b316dc77648fd8ebe4ada395ccff047212563488e728753153430842459a6a09746a341c58cd6071410cc5f90df648643e08941127e314c47c8643092a361a0e2c66b0df631646698b6d038a23f447c893512061e7477d872a838b19ac12283a90252207c4298a270df6361c7ba8219126624d46298801120e301c3b8872d02a607140d142198f3e1e7407f821908ca1fd2669c66b127e250c57988f9120e1e746c3872b08ca12ea62cc3a90cd60914458838f10350ea633586fb0f862cb449f894315e6241c3cf83a90e5909162fc86fb048a250c6548ec1049a316463d42458df6241c479872d048a301a665c6fb1246246c4838abd1d821cb2661c1091c9d32f6302860714a132c637884f31c4932b626f8e2e99030a8c640802e9523063c1828a91203d327e4ac8549137932764ab85491375321e0c283f100412d8626d928d16c24852071c0e3001603840148795054632061cc832a8af7471c4e742eb88fa1e7209ec55b0a3d038e26d879522de00ac071813d0af638a422b801d01c2312410881611c02352c09d851d0a2a320416382ea9903156c86e4c799b2227da630c4750421316e36486c7101d316676b890294b325d44f18a5913d529d61748a7505c930ee8ae82e488731a7c21c4bff8cee19bc4f44bf9a43e00825dfcf95137d2eb677789d29397272c2ce89ae974325a433b89be971f2e3c4b48911137d2e3e7b4877116e3259c33b89ae96a74a9c3b48073190d2cee6ba865c9663496491b4b2b881e180c746867f0e3619749288eae943f1a3450f4b218de23a321bec30b06f92a4636d8d4c951b248c4884a658c0a331252bc18f151a18ea51cce73031a33fa518c76504b3181c30284b8836b1a140da8bbf0ebe096457e49f9853606c4927830515aa43f43f282ce9393198c3198a00930f20245a9497b8d96274a470c08107f628c246ec68b0d492366697840f164121362a683f509be24aa3fdc7651a5e056431a43ef86ee14741fb83ef1e6225ea355c4df14051a1e42c851c8cab1a640c782cd0ece2eb495345a985ca261c17644f1883a1502274c3050d3228e21ddca650d0e3282196d0d3030221a2137ce5b07d209ba194c66f0ee10afe33f8dd50caa1cdc4434123a4b23a3207ec2f91ddd03ce01b82f91dc1033e470892d0c321e7c0b5834b1e15018e9ab83cd0e6e0f1464040378ad6277457990d106b21e842398037044a21c4147838b22da2dc40a780f30ff6203c46b86ab10ea318c274403790f20a3c1ac82bf19b221c457990d10f4211cc07e803700c61fec41d882b07760bec43a86ab06520cb4091803311b2033a1ddc56b077627e4579835921a221e414780370d6e213466c82ef07160bc46de8975084a27aa031caf30d92434201bc5a910f20a3c1ac82bf15e61e848688cd907761b2401b84f1098a03f42cc847300a21fec415806305f638bc4d848d99f16018a426cb2b10f20eec5f589f090532de43a9c9cb1f1626ba2b5c75301120eec43c8af306b21e6414790d10f421adc2cc8a6713a627642b586bb13960bd4548816b105115ae04483bb15e60d643d089d90ea6274c3cc8a6705ea0d6457987a10b464344239887110f20a3c5488225102615ac43a85ef14ad15ae2b584d5029e497a414ce2d139236dc2628e6e8ea7183c2d443bb8ea616a20bec17d15e61e641dd47538ea605f6044817d13b911ee8f8847a8ea71d4c3cc88dd0ab2299a3a9c7530d1e2cac4eb475382fa2774579835919ee362a2d4caf308fa43421ddca6718f105f65798a2d02fa183c23e417d82fa2bcc5ee838b145a1adc147887906b21e641dd8a91057605ac23e8e2d0b5213b427880ad1b7a1d4a2d4caf3145a0a3c438838b1d062f742398b7101e645b4355801911b213a65798bdd10e20e2c5b880f3145a11cc14788750ad616a21ddc2f312aa43544e9417d95e62f74438838b16e203cc516847322da0a3c741887906b213a401988171026213441489d7145e05f466c82f30776018a0bec14f02fa0ab418d81bd0c5e507a274c2bb057e0bc40a789d7102e28bc2744b2b95e63a9252bc3f514ad0eee2788e7e87730ee41dd4adf8b46133255bcd2f1cb1292614d90df1f3e37ea521c599139f32c43ce49b787d242ac28d4097861a025c51c80ac934f484c1f3498786163f324c0c18d1ce5258e33b89f492a7152c4b0494b90d2153494f81570a3624ac00a800d0042101c5ff47559c52179c2c647358ede) (ReplayFast.packedGroup 6 0x5dc33a82f9175a051c48e875905220a4c4718f510c361fbc2388e1c83e71db44ff810d09ba0fa42a1892b0d6e02f40d589830dd24b744e9410d817a1db40d589831372337c4ff8543017e04345e689db04ea0a2437481f313a50a265e6848717061adc2cc82f9003601c42d88107138e133c144899706b21e94499887b108a0ae448785ef02d6274c1fa8f96851306f48b786ef07ea1a4428d87650ec218dc467834684eb1db44ff80bf021a2f344ed8b830d6e16640d58983017a0be42a1828d25aa09d44e783f50dd219bc083892b13aa1d8443481b71a16499c1a1410d817e16643b681ab130602f417c8cdf13fe150c086828d0eb24b5413789d30cea05dc13a85b901d221a425c8bad07b2413213ac0bd0356260c4e9867505f231d44ed40e98b6e33fc2d7878f23ca03a4545426f87ea28c495b410d817e02f43b681ab130626e44ff8543021a09bc4ed81f313a60fd45d892b683e72f444758adb03e509be17c85af138e133c137851b0eca4adc6dc89d284df0f641fa89d30cea05dc2f9898683e705dc17c8363057104363b681ab130602f466f89ff00a201c403381f3028e274a05fc76d19be27fc05f810d00cd07ce3038930828f0be453e410d8eda06ac4c180bd05f206f466f89ff0a8609bc08689d50cde1dc448e88e3028e1d94303851518ba274a0a3c76d0356260c05e82f91372337c0de854313fe09bc08689d50cde1dc448e81470112271c26781f325aa36da0f9c5430eda27fc13781470356260c05e82f919be06f408689d50cde1dc448e887915e601443c9839b23b650944ed8d3506960b043cf81770d6e4adc4e941478eda06ac4c180bd05f2337c0de810d13aa19bc3b8891b157a248c47989dd153a0e1471d9424821b182c0db9425238a2ddc9339132817f1db44ff85430a3e0fd44e985f3017a1db40d5898313fe150c28f83f513a605dc33a83d905f2186c52789231ddd02f62a1876d13fe337c4b680bf028e0fc408680210d56274c1ec80710356260c17a818d07d217cc05e419f8eca146205ec69f0d56274c009830b04de02f46bc92cb13aa06a433381f30ee205ac826418da002275a0a3c9b90a861db44ff896d017e1aac4e985f3021a337c00981ab1306147c0388021025a275c17a8a17123a246c5798abd0c5e276c7ff8515138e13144348fcb10ea277496a812f861634c2096c69f0982110a086c5430eda27fc4b680bf0d56337c00981ab130627f408689db025a1d7c3b087630a3214541f4806713a625b40d4812f170104b64dc896d021a276c00f85430eda27fc05f86ab13a6337c00981ab130627f409689c7099e11f42f9812f031a067c4eb8e930ce2051a0cfc013050640ca0c6c6ab13a62754333836b123a47e20a3c3d91dfe40041578ba6825f25b4331869f0d1a275c4ea836b123a46e2096c01f017e1db466f89ff0a86067c26d812d0eaa115c66e83cd074904b600990f11b460a242c6410d8a861db44ff80bf19be004c08684db033e1e347ff82890eaa368c2c6410d8eda02fc4ff89b90a861aac4e981ab138e04343c5878f13ba4b544cb85f302570e2c81a410d8eda150c4ff80bf0d56274c3b681ab13060bd44dc89c7099e27fc00d801f0a8617cc08689410256275c50b9001123a0f6443a851525aa1d9443491e5041230f2095c01f0dc230643dc89dd1b5247946d58996821b007c4008845142e4b544eb91e50dc21ee205fc76d19be0c2c2a1876d13fe337c08680130356260c17a812d00a2142c289887d04ea02fc0a3812f0256222c34f852d074a0634116817f0472274c19f84b925aa265c204834d13aa199c52e488b8056007c4eb8e930986198c34c868d08761dc44e989d507f6248c4798a6d168d09d63b68cdf0026150c4ff810d025a144c43e801f00a206ac4c189b905ea166413a852d13ae3a4c33186990d1a067c3b889d313aa271c56e834f123a248c2f884cf11e621d45a9828d25aa08d44458c8696a707dc0f6868d033a27545a185f1236a27744cb91e5163d14b634f828303ed09d6040876d0356260c17a89b919be27fc0b5818d045a08ec11c89d316a6276c13a8add0a5a0af41468c8725a914b613a89c7099e21dc43c8b89123a285c4eb869f18360e946d4852c96a70bd45ab487d8eda06ac4c182f50b3227fc2a18cff0042276c23f836318821332086c071021a35520d5c76d19be27fc2a181ab12da08ce009831110fa33d20d5c76d13fe337c039854316a606f47828b55269608cc5e0834b02d6274c33a81ab0a3e166409a89db08fa32e43d241ab8eda27fc66f85431e0a2f044e9867500e64d2c0b58b5316aa0d2c1ec83f11e62276c23e81aa90fb21f45af4d8b902e21b26c2c40d097e110253ec67502ee29f2095c12b026602fa643c78f068d08ce2a1902f1e0a2f045a980731e764d2c47f851b0226321a0fac1f3046607d26c0c365214624ba6bbc5990bd935d645c88e6836b1a1438881b524a92ad63ef8ab49ae315645474d6d8e02289a6b0c4d90a9e404c49585c097930b64319844317921bb26afd217087d343e30386031a1d323e4678c8e8cab063c90786549697381c027872f00792cf63ec8b3d22b91d1e1cd8f650e8e04ec5a54913922645ba6aec02d0052179a6a9c11106f20b3a6a6c81f10a6068a6a2d0dd0a392b9e6d78caf155a1a143898ae69a53))) (q (q (ReplayFast.packedGroup 6 0x154c34d8cf70f3223044b68acd0612260c1878a5b12aa485c3c084ed138e445c2648a9f126622f443d850308aa0f640b581771e6e274c3a1863a82fb07f44ee87e309da05f405689c713721a6ca0d878312aa0c240e8898325aa20f20fec7bd02fa2754150817d09da02b4a2f8955259213b488b89c700c626e45498c6f1fe2260c1a58941117a2ecc0f3417d937205f442d92c682fb1a6c0be89dd0fc62cdc0fe84230d4a06d20fec7e30e2221945d78c7d155d05f60be89c709da50cc03189b910a2260c54981fc82fb13b4031808907ce27744288997130605f46df41fd86c613b44e391170c4a0d5401a8c6f00ae0e3c1c688c7093a021c7d940eb91ee202435686af052a112c22381fd1479012e1f3804b01d619ca168ce6d09f2295215ccab91092289a157c54f1c3e1cfc578429f8bea186a06ac69509c202b430180d48167156405942899942408a0e8c7930e8e074213dc159037509d638e8e1f1b4e193490a425993ee27c44f585f90de6162a125c79300520e7c19542398c0a138c5b4411f8c0a0f1c31940cf853e41a204bc6db21cd018e08f80631b52271c3f1809712da275c0678905126626e42e3823913a6319436581ea847308e403180cf1266047c6d487e31922275a11cc06304721e6488b8599012e047c6d487e3062a005434a83f50ab23a3c3b28bc88473033c4998063023e36a43f19042842b217c51341fb886e147a067c11f00c636a43f189d7012e25b44e381090d76033c4e98d150be6240c57988f9210e1e72067c11f00c636a43f1810910f6025c4b686bb019e166488b81fb13060d8c1788f990cc629e20fdc799023e018c6d487e3012e25b418a801503f6198c33689d507ea15643018bc883f7025c4b680630d7609e408f8da90fc604240f88d1e819f1aec04b896d04f2047c0318da90fc604246368935120e1cc404b896d0d7631b449a89071776275445e885b00c6271c4dc85cb012e25b435d8c6d126a241c5dd89d50c061a5413c849f1272201c08f8da90fc61e6400a895505fa3c3c06783f50ab22f22067c9b913524b2461a8f5507b212ec31b88b1116605ac40d87f506ca07ec40c409780c6271c08f8da90fc6025c4ea80cf13a626e426789d7042a260c189818f143a150c2fc8239117a211414682d111a2014488b81e684731aec47d89330f6108561b182ad023e018c6d487e3138e26e44eb809713aa133c18681090c5e17e42c5892d101207e414692d50f260e6c781834905ce07ce0828adc819f025c4ea81bd00c6271c08f8da90fc617c406789d713061b2c3328a2f06c624cc49a8213199a241c58d905f02e226e462984cf0b9621146a682931e66191a067c09713aa018c08f8da90fc6033c0b581f1115e275a0f8c34b06a6189c4cb839b163e30b458340cf812e275403189c7023e36a43f185c51372133c2e585c713ae199436582ad0be206f414d8bfd273e033c1a5810f10121e7c1098933126a207c666890710962c6c55d8799042a41e42c48380812f018c46e8da880ef1fbc42340638112277403b899707160d4c03180ad13aa2a7449f8af3006e2fdc4c189d306122342031c0630112277403b8997023e1e643f4885121e5018e04489dd00ee265c1c5811f0f321fa434e9213015a179459a81b103e2025c8ba80630cb9025e3af809713aa180c0f840978d3a02244ee85c50e0a2a7449f8037194a260c04b89d280ef0f9c26d87951912047c3cc80890fd2038c4d381f30ef21dec3a080770d06146c273945f27a507ce08f879901121fa41f389a712da136c3ca85c503be00540f9877d0612260c1bf801b136e08e47888d85269e19e211cc9d5087e274c23e903683e70f9c3cc81ab81120c0a08fc11f1556047c13d81ab0b8a07cc6d49117028e50dc499887b1b8607020f9c08907ce44ca0d5d02b023e06ac814896c835706ac11c89d5023e09ec4eb8c0d130506ae4ee810903e6265c0d59144847307cc4cb81ab023e08e4125906312662cd413d86dd13ad092e0f989970356047c11c8e5f20c624cc43d827b1a52070211cc5c5167907ce08f81f315560f9a0f9c5c5028e36a20d5c6bb13ad047e08f869b035507463c987d90faa0e7c38b81d083571e6434481ab1b524ccc48c83e6835717140a3c79308c1047e2e281471b521a2408f4147932e0d4c4dc8089138e133c0d589d5265e051c34d898325aa275c404892d0c5d06ae33186830d1619f44eb896d13a609e40848900828f1a6c4eb863d137202244e385cb099e0d4c33181471352457c4998c53108a0a5c14a8ad1261e162c321824b1e65051e35d86f323de0ccc4b6410d995e103c2ed8cc881df14344ec40bd8a861db44ff8cdf137206ac4c180bd037a0be4086916713ae051c4e983f503e610bc3b8891d123621e455e80ef138e0fd402880711602221c4ea87cb13ba1e2c11c87650a1618e42c187b884730fd4501825919fe18e411c816b119e0af478192d483e71db44ff814713a60fd408689d7017a06f48b381ab13060be466f854313b603cc3b88997123a2bcc43c81f318ee01c402883f514061d943b084db145a1adc31c816b119e0b041a58c3c83e71dc448e8af318ee147a0a3c10d13ae02f40de81ab0c1e260c17c833d13ae293c546410d8eda06ac4c180bd19be27f44ff8543021a0ecc1f484dd03e609bc4e9851b00a2) (ReplayFast.packedGroup 6 0x29848ae43598f260e6c15187171b26281409b835885b715142d282f50bda1dcc238885712390afe48d8b891246241c24e905f19fa3c7a152c77312362c5448f8810839727044d2897f1326072c4a841939a5e1502073c0e7073e0fd433f8603091a2d3c152918d195a0afc9ea8193131d07a620c833e8327064c07382a5057e07a451a82db0c4613ca16dc0e7081a286215fc67f07ea039c1528bbd08120f5c0ea8b7283d3039c33f8603169e0fd424682a5231a32b41cf8193057e07a430182db0cfe0afc23d819322f6156c1fa80e7192a2d3c24682a5231a32b427b8df3122a163c2f4879685b7039c03682db01ce19fc3018b4f07ea1234152918d195a0e7c0c983c703d30074455806b0f1a07a464143c78cfe180c0c9917b0ab60fd40738c95169e1234152918d195a3b8c4c742db8c06064c3b542a5854a0afe30180e7032601b43b542a58cfe180c5a780e70dd2064c1cf876320120a9415f840900d6034215fc0e70cfe0fd45de8603169e0a1c5b987391ab10a9692c91e883d343bc22c416d89ee05b41a3415d8b8a36a43ca91bf03d1039e33f8603169e0574374819307ea0a941e380e7057e1c4456b8dff050e319c017807508120342152c29b054a37fa073c67f0c062d3c0ae86e90db2064c1fa848d078e1dac15f8dff00ea449c28e8797020e106407382db073249641004419a29e083215fc67f0c06064c8bd855b0ab20fd45de81890631057633f8603032645ec2ad80150ab20fd42468bbd169e0f5c15f8b0119fe147403a806b02ba0c641e342bf879a0afa1ebc19307ea19fc3018b4f132a320c2519438879b19fc1fa8bbd0312064c2468603169e4634455851d1be6320c00642bf8cfe180c0c9917b0ab60fd42468b4f1bfe46344558d4483270f5c26f83f5091a19fc5de8ce70326342c46784d90ed21d843018b4f0d6e0f1c20c86d9057e2ddc211851f1706220c515899f079a2682211c55b063110663b483c707ae19fc26f8ce70832005421185590631108e1fa867f0c0610bc5e4441987ae0fd4246867f0c062d3c2ad918d0a3d0f5e26f83f5091a19fc5de8ce70326432c68587690c062d3c28383d7083250948ae8622883319fc3018b4f09be0fd42468bbd19ce064c865850707ae342c00a8a4708850f5e1fa86e90e7201c455043cd817a1c621e3c67f0c062b041fa848d0cfe2ef43018b4f036206dc0c98869198e45ec2ad8015078e01d400688a900410f1e66c8fe485c70b8c87e43a58cfe180c2078d2f01364da41f590ed07ad0e7e3038d2084b330e412c439590d2145428c83f100d600821bec8691a0d0b06013839481d721d414b80ea854f127437c8a2683d716840f540ad97ba2d341b182a71d620b043ad82910ae215bc63780f1093202b2137c55b04dd07960f28a6086b3498c83b82ec86ab32fc3888afd03b612c48ae41eb91a624cc233402385fe19dc48882791246249c483880706b2047401183ab22b21e6c3fa8c37144a22cc249402385fe09e44888927100e248c4838677023a008c63d411d86ce4f62011c67705fe2444491890706b209e44938807123a2bcc1aa8023023a0ec43cd81ea86b31b44235435584a60bfc488891d15e61bdc40d880f06ca2de2199c51d00a2164a037c06f197a2a12193c4470b3615ba18ac80506fa34ba189c54b1e7d02b65ee892d10de1f141c7884906c60ae440f883909aa15c4056831285f32c2c28c82f90a350c4e7bb829301990be624185c1020e294a117c8ef127e08ba178cab91dd6206a145d0b314e909ce305860914a21062109c5c9157a21bc58a82b90ae220e406641fd8fc62bf20f8d2271b4d079e38d871d24de45740178d1324a234bc7dc8b230a8107468ae817d8516105c697857d0a81035683284fc818b1f8c3c98747028d02b601980f10199012e02580d509da02b401e87990fd21e22056c0ad1306012c2768089138e0314988895516ba2a4a062c0ad130603544eb896d018a30344ea40c58112271c056898300961a542768f2f1656296c9648624815b012c34a80d50f3229fc276804b061234eca1980630d2a2dac5e1854301aa4f944aa860f13ae02244e3911703e23e2c4998935125a24e445e886f100e30d40f3856f0ae20edc2318051006603c41f28ba31942226444e816b12da20dc00c827905fa1b4c13988190762047419380cc809703544eb84ed0f32274c02586630d421a244b680ad266603140f8827914da2402062c4ed00961a2405689c713a6275488b80c4809703544e984ed0f32012c05689d52666271c26480d513ae19942f884ed222e1b2c062830916d63cbc5668543178625543ce88e500c607c449983df108a084c66688c916362a6c71b81510109031606a89d70d96260c0628f210aa6260c6668c5f16b625b2062c4c901aa275c33285f10d96018c5178363225a23945538933125a084c148829307be23bc4818ccd10de1fdc9cd86fd0ae2031440f404b81aa275c4e986cb09da012c88b817d1786157c4aa81d11c6a260a0e8c0d513ae274c36584ed0096445c0be85530abe150c3cc829b061229dc3ce8933117a079c02888ff0d4a032a0bec04b09da445c4e980d513ae1b2c3cc8a8f0f3a042449a89071a2a1a944b6404b81aa1e6404489dd09da012a06ac4ed0d3605f42a98acd242e074406a80ad106a103c68d41d182fa)) (q (ReplayFast.packedGroup 6 0x3040598053007644ca029c0c512aa0304029803b132e030402789d712da25545ca89d30fbe27741c58c70818b03044aa873b12da030402789d70076265c4c180c513aa038c05989dc81c73a5437d91ea818b25542ae896d0182013c4eb803b132e03144e9867d1946220a062c98300762f8a060c0c116b22552060c95513b6012c4d4830f03be030433189550d3634144eb897b07cd03060ef855d0076030403984af0c4e465c0fd40b3a8b22552041c7df04d900f62ac803c80b308541014053809e48a4041403b80b2485c187830900a6011c15187950076136c3b5855906fe006c4db80b30c0e180c7388695269e2c2c21f839716c102ce01d80530f2a15641bf801b00b20c3c18484db0166437428d80e3018a1a6c58b40e380a6011c4ed808900b200ec187879501660a8c26d876b02ce0594788813f13ba312417681fd1f990316029804713b6022402c803b06120c3c3ca855906fe006c05990dd0546136c3b5819f0b320bac4968abd242e27741c2926705ba368c29d80630f8902ce02c8309061e00ec2ac805309b61e541bf801b136e485c151876b01c618349a786891e460e5c16e802f25f63d0c28990f080b3014c02381ab0075014e15180530f260e6c02c830d200e34c4173832b15ba019600d810514250166029839b0f2600ec151805900ca02cc3d3850519fe12d41258373178e00ba059c06500b2014c1cd879305460d3c059811303e6426c5838add1c1a3142059c39b05463c0c58f810715ba37a2032c05900a61e4c062803b054603a41a78065016607cc58f8405020e001a0f9c113070502ce029839b0546426c0568b0680b3014c3c9839b00760a8c059872100b207cc9b483cb202507ce43481f3283a3f341e5928083e71e4c2868c5080b3014c3c9803b05461c84434805907362c1c173830f16160be4671851d0efa0f2c23087d70422364a059c05300b21e4c062839b0546019405982ed036634d48828105080a001a059c05300b21e4c062839b00760a8c05690e121360c3c58580b319c601ea059cf4b02764892056c79302c234d40f98c5080cb014c3c980c502120e6c01d82a31a26182c0db8f1121c6438484d91d5140a0c3c23581470d52056c3bd8ebb0c6a189202cc39b0f2600ec3ef87a70a0a17d413a871b1b262814689926280a700ec909805313b6013c032863100a6276c3c7803b0546016439080650c061cbc46885590d2a357a02cc05313b61e3c01d82a301d2016453184d901ce02ca02cc03b2426014c4ed80650c8d014e02c879913ba014c01d80ad0a9e23040fecdcf08fa274c4ea896d0cd207f2056c47d0f3202b449f8af3146644e2056c06313ba0b5c3e040598f3200ec48c879900a600ec34783f511a2156490b843f1c7213046b040538076039c4e389dd08fa08bc89c892d10de2af4499887b199a00ec193868303be484c216831b055e018c3e0898313a625b44aa89b906c605dc02984cf1f5a1c242f9870b015a187402c82b90aea16841db919e855f1a0c01d81df2426005415743e79306274c795896c864f1e646b8803a845f2fbc01d41fd956208ba09fd213007503161cd81fd018900ee193803b009e019408489a9027e17d401e8624872300ac0148c80827f04fc3c783e70546116c1c887df0736303c282824b1b250e461c889dc8a0b1f7c0a3445b87ce1ea21fec9091f5904fe1fe813f0be90ff61fe806516950ff6032804f0c6200ee1f3832707fa17d401d43fd861a0f9c4e382a31c0e0b0c0d89109243a150c8708385010227745cb839113490c9e4ed821d809626a201dc9c713ba019401d860f1862381c2a18da90a0a013c6e9893f10e6250446488bd130627544d489b91b6e0c9c5ac8e9d167e0a44a0583fd1b9900ee0278109061a06f44e389dd13a627544d4845b0992013c4eb8665163232dc3c88aa31282250c4a3803b167e33346298907100e08721c8c04b13b6013c08482a300ca271c276861b10b60e44964864d061a487404089451371193602589db0c8f013c318c1090c4b275c4e9862513050e463448e070721189693b896c8c370a8c02786030cfa448404145f58f1e013c3ef86508bd321641f742718df209c2231c29b05d242cc81143ef8a3a0fbc1fb863120f9068e799829308c5054e0d1815300062fc22f2c1bd0cde0c6471e45b1a83a263a2c9c2a31912182c304821126d2492c17640b5812602d46978d1324d2309205ac0930546384c2a0841524d237ec1768d13016a33bc04e8e5083df0c1c14d8f3103de36322c5c54d1ce116263b2837707ee1a1a144c6070c0632f496583070511160e11c941c8abf0a74183839b03de2c7c56e82e68a5b1814722450d9e460cac680850b9aba3fe2283c2930fed0e562ad839489f3166428a8a6681d316e407444e7820a001a125c1370495138e0ce92b8824f049c0948edc89ab0e3c2ea44d391ce0d946d6449f9fa219246ba44998a8a3d5c7e3850108de0f7c40787f7052638ca249c09b0a810e5643492870729123634c898080cf019c006831886fb21a4943837c88f70c1c44a8aff1f1911ae1518a2b08cf07cc1a44465828a3df2231c4d310e910de2e28e04885f1abc35885ff08ca125c6f8844c8847060416588690a31106675a8a0c8467156c11943bb8d320eea206c1f306810f5e399872d044a11b43fa43c79f56) (ReplayFast.packedGroup 6 0x4140048041009a027411e86ed090a132c35b834b015e0b9c17789db0a3a232c3cf8305126a0684011890713e227ac5da8974813b035c057809d039a074e151839b05da193c04141cd807602bc06b82a307360274828879306920bb40448405019606ec016922a813b035c151839b0f260d24082834b015e0b9c17782ed13b6022404e819703620c1418581a903a610141c180830c76002401784b509660f640268541091a00ec04487bd0a2250240e68773123a2bcc41441cd807627c44e68cd11361027606b82a307361e4c1a480af05da06840e6809d080a43dc2f39224813b0a8c1cd80af05da07343c983491a26180c0dc8633005e0fac04e41cd87360a8c3c98089005600b406581bb0e36180c8f8922483430a8c1cd879306920bb404481cd019606840168ef5037507361518793080a039412141a180760a8c1cd87932455035e151839b0f260d2408280af05da276c37481a1039a077c0e08da702b23e8431d87fb01ad077e3c989db015e068408286e905460e6c17382ed0366099412b8d2f03a21a443a7863b1b36106c29e41d1858a323a0e6c2a307360bb40e681c104ca073e6ae9224839b0a8c1cd879306920bb4044860702b2032c09b8fa10c6907063c981bb0e220a1c91284b124c600ba0d0c03b020a1ba41a582a307360b9c1768197060a414418581a903a618ec1c183d90342337c24680890f7a445c28887a1126622f40d5c4fd135106866d38d2f01af13c429d40af87360a8c3c98089015e119c1a040af815e0e6c1518793011205040168261244a035c1a18d5d26d208e429985370c0a359422c8d4e80472e3c48e8af30f42008c3a940d781121e4c151839b015e05041309225005a507456e8605003a11646ae85330a6e353a011c02301ad066e01d9074833318141e4863882830cac106801b15b902be1cd82a30f26022409f820b015d04fe95e80ca815f07e40574109963e2bfc06740e38ee6247447c8af30112271c5f2859d13961aec0cd40af8076038c9128147015e026c1e9802e815f0a8c1cd8089015a43844ed80e3244a051c05782a301120e6c05690e105de03dc3b9891d12362bcc47c8b8913721bc40408089138e36cc08485650d6a1ac42fc86bb13aa1c444eb41098f4231b41a589d7163e1c5c099802e81ef00ec4ec40af8076150c66f89ff015e039c21f873d0fd9038e1518089073602b4870813b1b4e00bc6c9807b015e02c404186911b45032e1a084e70691031601d87ec81830f6485640b380761bc44fb82e705da0bbc271408380761fb4607406386022582029c94110020f52027c55b087d012e0d8806d0c062b02023c3770bc500fe04489c6807b1d9c139403b807a0c24031803b132e220c01d899713060d340318053013e011c01f89d712da0bf400a80830166315c33e808900764b544d4804b0ea2276c1ec878b009d02ce031896d00a600fc4eb80471372020c01d89970112271c267809f130600544ea8c5703824efc43b40838076265c4c18ac713a5013e3018dff09d60cea023c06312da00fc4eb804f13aa19b4065804f00c6011c01f89d712da00ec4cb898313aa038c4ee87df1ba218c2027c06300a6027c023898312da00fc4eb803b132e013c4ee8e951122223c43d803711b607044ed872f13a5013e01e8063008e00fc0f881e703a21f6c3ee877d0ebe34b4084862505be32aa023c309007900fe01e80630076265c02789db009626a485b8309110500f601f803d0166275a01ec03d13a600fc4ee803b132e0e2c0318d38807b00fc4ee8047137200ec4cb838b00a6018c4b682fd007a275404189d71c4a4cc413c866d1282250c4a38c53120e201c7b98733075e03dc23681410bf2389c0e74083807e02ca01ec03f00c600ec4cb803d13ae0734441403da19200fc03187290079011e69d803b132e00fc4ee838b00a6018c4b682fd13a6011c4ea86690146020c4eb8e2504f2324c4a08943128e314c4838807112e3dcc39983af01ee1b3424781411035020e027855318d5011e4e9803b132e00fc4ee838b00a6018c4b682fd12d64b544c1834d02ee2ccc13c89d7009e1a0c4ed8af1043900fe01f88df007e23444ea803f0076265c023806312da274c3348b0513062ad44ed85590f0a1f8c062403f8076265c023806312da014c04f89a90096276c3ef878301061a5434489d313aa2c144c1829b08c60a2c01f40839352012c04189da808f011c4ea875700a6018c4b682fd0076265c06089d704f219b409f89dd0716389464989411286251c6298907100e190c3228f730e660eac1d781a1091e11b41148141144d04fe02389d500c625b406089d70cda02244e384cf099226e44d48aef0fbe032e4ed80c593ae00ec4cb81090331030602789db009626a40598089138e1f8c2678aef137102ce02789db00960c0c4d440478d121e1c02389db0096237c4d44047808e271c2678bc280c7381c031804f0166276a031c063016637e44ed40b38096484c4d44063861a018c05993330fd2348a059c0b3008e271a059c0630076265c4ee838b26622504629887b061a275c4ea89b900a6027c3509213216a07049648b9701022a540ce8b430caa274a031c8dd0076265c4ee80b313b6018c6d5893f006e032c4c140b39372277401d899707161a2c02389c7061a0b0c2a18b9711c20ff2029c95516b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a004c5630011136e2b185ba8973158c27544598ac6116222ec56308b912ce2ca89c6896316344e344a98b22271a235d3fb138d119e9a789c681b303644e3445388a6271a231c5ad138d11862da89c681b7036c4e340e181c2271a22dc57f138d11462d789c6888311444e3443f8b66271a216c5db138d10362eb89c687fb486c4e343ef89c2271a1f3c4db138d0f4e3c689c687871e544e343bb8e3e04ca1dbc7930ca10ed637a8e6083cb1f840f241cba5b6072a0f1c1e30d5504360868e0287070a8c354437f89ba26da1aac2f50d9d0d3e3c78b9e86730f0c099406580ca038a19bc6930bb90cbe1bb83ee811302242af42e38f160d52170c2e105c50c9e333890a86331a4454840d19cb60342187c3b50ae50c3643484b886130c1c524430388fe28a20ffc37103fd0a26953828885fb1a3458442f9854628aa135c4d904d50bde3898ae085bf1c4c63342c3860a2c0a157c793178d0aa63c98336851713642c542758f26477a139c31107750806388820081d30aa4074426d993e02b2130cba102050526305814884b3336c0a04257988e02fa125c7d301ed090e53481328483459c07b423d940e02fa11cca09016101b6009868d00d907d62c789c680ff1a34036807f125107262cb89c680db06c403681c903ea3e8c68b422f84de0fd42ad84df12561ba2115c98d05ea04ca10ec4b321ee338439342158ece182c0dc860926450846302860726d100ee01d85e480cf00ec03341cb8076072a077c03b01dd083601d89c8841300ec19741ff807618a20fec03b149507ee01d8cea83cf00ec53541df8076230a0ecc03b25cd074e01d938683a300ec9af41cf807622220e6c03b19bd070601d8318834300ec4ba419b80761faa0b1c03b0ac1050601d89f0827f00ec3f34133807627da081c03b1381038e01d89fe81af00ec50740bf807626c2058c03b131502be01d895c815b00ec4f5409d8076278a041c03b0d4501ee01d8a0080cb00ec18a8a6a8083265c2b589828053008c1cd82a30f260224020802900ca0bb40d9825d03720d041a48bd9020a0022032c041005a008c1cd82a30f260224235825d04c2082c870922505de01949b4926d1a5e322429883cb01ee13e44ed82eb1266200406b4065808202243c9802d073611ac13081ce808300ec15187930736040c1a1834b00820224032813f02ce1dac04e81f9015a008c03d89f713c60bdc4ba80e30f3e1bc44999225199a369c5028c0514b24fac0b1407b854602241cd80410f26019405690e102060d0c1a582ef027e059c3b5809d03f2008c0418307176e4894378807b005e026c0a0407b8076005401591d50e2e12cc254807b0d4614bc220408380760a8c044839b00821e4c03280ad21c2040c1a182ef027e059c3b5809d098a07e40ad8209001602040118ad303e60c64047809301624cec275861123aa0f54057891b244a020c5c485c5017e14a2081c03b054602241cd80410f26019405690e105de04fc0b3876b013a07e40ad82090102008c4e3813315ba041c99d801d1e72040c8ea938d015e48947d885c51b4e2edc25384eb01621fb428f8d0d07b2198c0cd83d5017a477448d8b891b65066e01d93a2815f00ec01186f10e2e4bb4057825913ed02be6e78d5107a9027604e80af163d02761cd90bb06162edc0a392250de20bbc1518089015a1e4c09f816703f2056c011834b013a026c071814193b611f449791d71939038e01d89f723ae278a04ec03b013902be01d839b21760c2c5db8147244a0a8c04480ad0f2604fc0b3815b026602761e9933a80cb0cac0a0840c8083008c1cd82a30f260224176809d036206a41958041080a2f64032800880831e4c151839b00460b9c18282ed0352038c0ec9051015e498c6d383590082179a071cf391a8e3f62057c2a307360b9c18282ed03620bbc0119225015e11f489c8933100203dc06bc7710197274c059c66713a902be4f280b313d90276151839b05da008c3c98089013a1b9c057816101960d2409b92250e6e051a057c023013a1b9c79c82a307360b9c17687930376351c3888afd068248943a087451196498c6d385e7060e407400a88b6813b0a8c1cd82ed0f2602743b581650376192c30486530422489401784a701061e4c74f874e813b00ec151839b05ce0bbc176819d00461e4c044809d0376373c0b08d3501960d241a58137244a1bc405789e313d625d463c866911e224ca057cdcf07aa471c9798922813b00ec151839b0f260224689832b10d2013404e820d06820414004824b244a07fc0a3409d8736344c15182e705de008c3c98089138e006c004824b244a1bc438880af25da02742df40af80360c1c8108ac8813b00ec12088e9033616744e7402387360a8c3c980af05da008c69a8f03163e09746a38c1d013a06ec30190cd0c720f24026409d807602bc151839b05da1e4c0118d351e0609746a3820d003e006c115809d183a07e458f82e705de276c0d8830520a20c2c202863b0c6a020c12c802f0eca1bc425a84b30a820fd401d940901c50276151839b05da1e4c0e090510bba1d943028c61005e1c5c9128041894e1d3a011c2a3073602bc17687930046058412e83390655008e151839b015e0b9c176879301ae027411e86ed090a008c68981b103a607445de4023807602243c982a30736035c1a484050196) (q (ReplayFast.packedGroup 6 0x74a17dc0e7032e260c0278133007e158c26782fb015a17e401481d3932e4ffc0e942fb93060bec4ac895b005217e435d899727fe43422b1c10305f62542027c69901ce004c0274561851e265a099c03f0266270c4f6895f13e6133c17d91b3051e156601489a08aab2f2c4fa419789be15341cf828b0d321f2430293d50a761714693885907ea055c2cc81971c4a1f0449f8af317ca08ae09989ed13e608ac592419789be15341cf828b0d321f2430293d50a761d9c4ee81971b4d064e68981928a7f063c18293808a171a641268d2f0a7a0844695936885031a4c140874c8a070f0c23384a8894b19ec3018b3087970c1c2c2430d9266250428541cf8a7e4aaa04bc1130cf638b404b8b98806700cc28141bb87b23232033ce5b00ce4e920d9c3f5007e13642a681bb1e9e24ac0d981c106fe12920d9c54d15da101c18641198f72046428e407d8aaa024c2ac807d03661c8c8ae81ce878b0c1c80d830881cb05f407240958c061a0412684f303622864319871b078a2a0c8ae8e5b012a0bb2083c29d0f1e0dc473283cb012e041c26e4479839212a423c8a108abf06c4653455d862e12a2251c693049a0f0c22b80db08ce181408f8633066e120c25844578d2612a40e48461087e047c22b8fa70042128c14181dc879f0fbc1e182a3191211d41e7825f19020c5c2058c26867f0f0c12a87b5087e47920c3ce2d0cf6061c0ad92090042034c19f424d8c0e33b202cc24d00b107e63c7845f03f238c2092c1250951142e6ca8a9c879b11841e6450988ce4bea132c1ff06e20b3c1668aff079506ee26c854d07ea055c11f892b06ee252c00f84e6811f1e2c01f839b037635bc434850901d205640ad8f7b05da31441ba808f000d06ee30186050c0e4b2c17382ed061606ec132850a8ab334bc70945538c0619fc46c8e8d081e2cea296c3ef105d07e60fc91e5068114a635f86bd101d0d663f083c706b23ec227ac3d30429136e296800c88b7331c53284a4888b150c0f38e79039904961f381248873111425843cf88ce116c302876a879b10fc01043cb984234da1e4c371204e225457f82cf05a60c1470743a1944e22142f98a7317e2000c1de8c13165219a46a64317885a103401743138d0a14ca17bca1f03cd0a16304936916e9085625893e7096507965b78cdd1d6612a20eac55b164d06e61958d5d095104c664485930c160854304840d08ce320208ac4d9191214f49b483cb1ad610e400a40b790e60454225856e80d326e403489d2816745740eb4069817a11f403480b313b6482c4d486b71832306c1e381131e821e2c3f085990b8a4f7c01f84cf016e46da08ac87310ea3b9414a8dd6816f0c1c14d891d12362b3c5c48c2b0a520144040934b05d202dc0ea827a80d311f435b80690cce184c4f68959241630641808d77135901a605e847d00d20266180895480d325543b78927100e246c5c4892311e62474439803f099e1adc5b189d513b6482c1e38c1918361b144d485c50b320d2c5ce856f0a5e016c04c402d805a09fa022c5990f5e1dfa016c47d0a62276a015c0450f161d7c034802b005a1c6c8f483cc81a34a444df4069808a1e2c09880450ec21d7c35b898301a21c74017867f111a0fac1f98635031201a2068c983008a1d7c3b080d10cfe1962068c0d1005e19fc89b40d18d6e19fc44690cb08120fcc31a81b700d30644010806901a1011635b8983022a01148ae83a1035606e44eb417da2ba1c6c0f8817c83731ae44e9804522ba1c6c1d08dec83570b8c3f081e517b60a12022c115008a09fc0b1c7e115f9011608a89830d6e0a6c0728cc7127600fc25c84c5111a0fcc1ec83c920fa3cc40228599059e0bbc07b80e30ee6247456781aa822b260c14d811503722bf43ec87d7249e0394976871b1b26331c50281d727d6344c00a864f0cae21a40b18316837313d48ae83a30e3647a435b82f725d9045608a915d03720c4c1e6c2df25d90c4e1d187cf074247a2024ca7500920ba2100c60b0c120a6c18392cb243a00f208ac9830536039408a81b98c0604c2072c1f11dea1f748b480e5005d04564c186b7007e08040dc81b7018a1c443ee81151c5a04c623e89da822b171414d86850cb247c41fd8867005e0b9c09b813105de0b24162876b10d2136c2a7811508fa29ec5444201853608043b593eb0fba1c441e692ec840300fc10084b91989080614d82e5060e079c3de851105da0204177924f0402270c4bb895f026626cc1898345123617145c487dd0a561c441fd8a9725d9080614d82e505de0bb49278029007e11f4663820100924fac1e787dd0cba1bc43318553171e247457994310b3a16044c845538d7605022a7c9c302661b944d94537899e10ca299c40f18462ada298c7e10f160f1c9ef8da68a5f17e47c787068a1b1b64645872b16a103ae48e80eb123514161b287f489cb1514820876e8823369c04d93690a721044017403d8c0600f21bcc685053613e417482e5238a0b8409c86030c121f9401784e5059e0e5c21283790dbe3a4227cc60b036e2b02236c72d08da1cca1bcc305009610948c980210dde0de44fc4263a1be098c06e41e38d32078a278c01f22310cbe49d832e85c71f8417142e185ba0b820e2c6bb03890a26302828889d71e3c38a44e78ac61702271c5630f2d13862b185ea89bb158c2de40078ac6) (ReplayFast.packedGroup 6 0xb200fc00903fe007c67f85b7026a144c287920b05364db46b7801518fe020a00fc00903fe482c3c587b70f72004c004878b0f7207fc024801e80eb27844b792391ee6277a00fc6b701ee00240ff878b02ca007c905807b031a07343bb8923120e014e4ea896d1776275a024c78b0f72059400f829b0f6e482c1829467057a05fc3758aeb07a204ec24084b6803f0a6c63f8cc510d2002c0db8049059205a4118820f1aba149a004cd090012014c2288cff026a007c2a6851b07d24a9c169818526d22a6429d92fb081604dc270401f80a633fc22885990012007c07b818d039a27743b9891b157a2e2412289b90de2350c03a82b128520fec3af8d8f055101d648d8abd04fa030c9e885f3123a246c4398abd04fa09144dc87bf099e15c44048325132d014e00480530a420ea2029c00901a2007c07b818d039a01d40f6875f0ec21e3c28c851d083a46c44ee832f00a650a2197cd8f0de22acc122cff1137107b600481cd00ea034400f80f7031a1edc3dc8843263a1adc3a186e105360b4c1678305199e42440af81ed07b2196c12241ed802a147421e91dd1d5a0fec32d8d41187e0f52068c01f03361edc3dd87610ec6344428e82d307e245e203ac009003e03dc0c683d307ce1edc3dc80e90a3214740cd86b70e821cdc1ec83e9083a4a9c169816b008e036c06c818102b2197c6e791c707aa09a45d5891b27a22b0c4ef404789662dbc254400981ee063403a804718b2008400f832f0a264db400a80d106ee0f5448d8abd00121e3c0f64009831a03dc00f8075008e3164010936d065e144c00a80d106ee0f5448d8abd053613643b5800903d903462a680d10107020c749437798fe2b9a068c54d09b2103c0688c7f0d1a0bea197c01f00ea011c62c802101ee0634102815707b203a43af936d005a2b9c1ea82e192362af40f6d42913b903a63db81ed0f71011e07b818d039a007c197845113ba011c3b9891b157a0dda023c0f7003e0cbc2cc845119fe4db44ee81cd0b6e04d4289850f002a011c0c6878f01d2003406187770cc60b848e340c3923a246c4398abd1372133c13e85c9070a15c40618c4a808f0a6c07b818d13ba15e474987770106246c63f8abd0ed61e3c154401f808e007c0cd432f80ea08140e680f7031a0cbc59787b907a61dcc48d8abd06fb27741bbd33504f90cbe0cd89dd0f6e0f4c154894110021ddc331857913f201ea170cd1d087612fc22c42058f1e081473242dd87a60f9c10a81e50a290b2e9338d1285631e3c564838504fa2772004c75f0a1e0a6c09a85b908a203a42ab800d059a0f4464b853d24c60b740048c4a855f265c8898c9285530aa44df8e9713250aa62e48dab1f96267213ecfad137109a64f38a5f13dd09164e98a5f13a908de684936d002a0a6c2a68d2501ca130c0418e93188a144c565860c833f3cc41b8893b0dc60fdc2c48cd30a3905961c18f0307360912009c78b0536316469290e30a9a1bac8ae819f06fa08c411b801302ca1f341348da6803f1b6447e801e84d7349415793391b4e4a5c88f41ff86ee24ec3c5832f0bd207fc03a8b0120fa1ee41fb8cd2803f1b641bb893b20fa0cbc2f487b9003a007c1658d9882770b9c8b58f4b02761f72102c7b703db2cbc0cd418d81ee063404c41d18536345c90e8c7f0d1a0b820c6c18d0b6e04f6039813c834f0bfc4bc413d87e204f20c6c0f705360bbc7988d09059e0b3403a802103163c4a0bfc29b1ade02ae26c8869065a02a60d48a748123333440088450c320ac43b84043869647941d583ad08be050c7fa402d831a274a00dc6eb0995004e62c8d250fc2130c2a684d90a7614e420393d50036004c0bf8f312819006e07b8caf0fc2020c2a684d90a7614e420393d507f6373c03d8c591a4a130c3c5801b00e63cc4587801505de0b74221802d0fba0f643788771123a248c47188f30c2e190c4ef401b995e020c2a684d90a7614e420393d50036014401f898325c63b8c1028091015209ac003844305520f640e84013803613641bf80430a763b8c9ea801304d602ac0bf81a704fa07b21bfc40706fe004c6b54205851e15e41a68a5c80871f346d384d904fa313426f82050085137e26c8da70fa21f345b38c4d0087010c5e244cb804233fc28c810f0f7111363ad83250ae110ee1f48cf2873f1a4c31542fb95ca14e216cc6b30d5e1c2422642bda54e450400641d38e0635b20cbc6170c3e17dc1118b9a811b023457c853a82671b443fa40d18a9a055c94f840f195e005421d847f094e130a035c0f70266034451c8cad00d60fd434c863702d60b64505805101ce065c02784df130607343b9891d123621e455e82bd051a0a3c6b789dd1ba605744cb41338d320fd40358a0b25c6039c0cb804f0d320fd40358a0b03a501ae0688a3909be039c0cb804f0ebe17a403592e303a501ae068875f14720e7c656860500d62c043dc834b0d320fd431d816b09be17a402880e7032e013c0e680f7182e260a068c0e70266034407b89dd13b627540e289d683a702c417980ae82671a6426f83f519aa282c3b388590a3a0ffc26540d1807e039c0cb804f130604cc17d81d30ac6158426789bf01a2286c335891d182a273a2b1c0e713a915860e982fb01ce065c4c1804f005215846db91b3123a34643b941d3930600fc01480e7032e040c26780ad0bf2))) (q (ReplayFast.packedGroup 6 0x1e3c7c682cd0622010a09dc2ef1f0904de75f8732826b13241f08e808237172c08d8344822b0f4c08a412f8c061a042798a4d04ce157a08cc3d30a5904561fe8cc4821b2f4c4d5897d0be6041617a877118522474491891b02f205c447c8907157a0122074c0dd0791037e20b8535059501265b68ca90dea417c094804880874c1457f8bec805b0ff4281401b8f16010a004cb110345001607b80050012006c01f8983005a143403580e725c64b544cb89d5069a275c125862d23660144267828b1371023e15192bd05d900c686e90ab00cd00b6002801b04ea01ac073800913061e2c4eb89d5049646e4491890711e60a8c0298a3f0d6e06740d990e1011e070200dc005001200b436c801b07ea4adc24a875f0eca046451c9132803700c4002802d0db2006c00492e30f1e13ac1fa92b70d2209bc24a87650ece181430380df017a1dcc48e8879066633fc51c87af045a070464783471f3e507417440df8f1e0a2c62c8d27119e05b2050c2910a0d00c60048982805b002400289dd033613ac03580de8037039c002c00501ed004e1c38ed0800b274c018800925c6006c00984ed1b9e260c01f92d5132e27543338771123a21e447c85fb10ea3a8c5f584d7137205c4298800513ae00b413f889d1e02361a018c0130f1600c426c80e503e205f472d87dd082a49bc2a0403193a6004c3c580310fc2010e1e382e315fa457425381b4806326e400492e3017a1dcc48d801b0026260c01f84cf08624b54219401b81ee006c26c800923ba004c13a84c5006221a2003c78b007e0e6c17681611a6a0d241ba8405000d00c605e92e30ee6249c403891b1712248c483891d11c60c6c01f87bd13a6275c13f833d006219c415f827112aa2d8c16081a900860e0a018c12f0679006e009803118b24794692854d04ea1e2c01f801b08b209ac8b783e9080e244a018c0f7002600244c192e3006202f43b9891b1712248c479891d04ea00fc4e989b913ae19c46d98081014227542f88ea3051a0e6c2c340a1817a00fc4dc84cf04ea18f44e98773123a2dfc48d8b890a4a275c338802d04fe10cc75482bf05260014452403180124b8c00982750f16275c2e280bd0ee6249c403892311e624744c1803f13a626e433885cb099e2dfc01889d50be23a8c14992250de223d45a387ef03461bfc9c483610d9900c64dc89d311c602f41038031051a43343058609067a0e6c2d8832a806314dc01f401393ba00c4004801307ce136408284d907ce3ab4434876925c6477405e80e90ee6220c48d8abd17121f146d9838503523f0a009c0f7001200c40868013022a4b8c96a89d3132e260c9b3834d1b5625044a3887b1002201c15d87730ee20eb433380a11c81045697185c5195e4b544e9899713064d9c4ea86670be21dc448e887110ea15b44864013821a153401884510025043600492e3006202f43b9891b157a04349b3827c821b002497180bd0ee6246c55e891d10e200c422883d3001204349b387c4821b17144c1899709520e2c974403193ba002418d80311d5a03dc074c3e710d2052c26c84c525c6477405e8773123a246c4398abd17122c5442487c50f822ba46a18db3144e207c06887f3114600e4201863f10e900c64ee803101ed01c6930810c806300c4038800925c6274c0748115128220043b88a17211e199c4eb896d13aa05245738b8d155904562e28c5923ca15343c787c50f820e141518c890682352c0b384e10816129c5768115222503a64e980310a9a00249718caf13aa199c3b8892311e6274c4ea8667276900c6038800925c61e3c05e8773123a246c55e803104f9034600083bd0ae900c655e824504a61efc5c4887313722ae42678d43162a207c45183fb04a61bc418d82d70542322461284030c1200c4225857480e31e3c004845100e203a42a6815701a21462074c00925c602f409a877312362af41518c43026d01c63c7855b03aa14648f2807101d104de228878f001204dc8f2837507e2075428e84f721ba06e209bc4510f1e03a406d8342826b11443c780090b8a12a406d80e906e647941f8815c825732243058c890b2618241cb839926d24922082c9dd0162040c4cb8209051e04aa036c30b00d9034627b804681870f9c087810500eb011c28e404980b22a02004c0091e6216dc09e80091e62316407b818d001201240e68f310b6e067c90580830eee01d401f837104fe07343bb891b1712248c483891d11f225544e989d7132e26e45b182710be6415c267880902a20afc14b8323103e1fdc22586a6810715e417e807a80eb03dc004834b1e6216dc0cf80492416275c01f845f031a0ab44938807075609dc94d83ad123607344aa89d3137217cc82b8143099e20240a88b9a809301240048f3118b207341b880f7031a1dcc48d8abd18b20df2024c0091e6231641f885b706e203dc0c683d307ce147410a8441001a4b340e682e10ee5007e4fa838b1339004e1f382dd0a310026684800903fe482c3c580f7003e0a6c13f82d3059e05ac1828579002633fc2db81351ade4b0411b81cd1756274a009c00903fe482c00f829b059e0c142bc82d302d609fc3c580f7031a13b43db87b9002613c466781cd0dd642440af877708be121466289230a3e13148ee89070092373c5d58074809315e43bb891b171218f448b87cf1a26020429588cd061e) (q (ReplayFast.packedGroup 6 0x200409dd08f0ede25b433189f881db0dc44dc8005286602f42f989a900221e6404e80ed040a1a1409d876f1fda247456780f505de011204ed433017a26a404e8663027719d44fc896c813b23542f9876f1fda24744718acf17f6203c2d586c50efe04ec30c4043881e309455b401181ee0014008804313ae2754506817d0091010e4ee80111c4a246c55e8c93124623cc483891d11f221e4021819b000a26a44eb89d504964c3c15785df0f862db44498c690bf22f841c2838f09363bcc97189830546207c42f81f91e3a3bdc35a8e33077a0282021c011000a010c03d87710ede0bfc024c06512d9010e4ee801113ae389448d8abd1926248c4798907123a23e4471807b13a609fc98785df21620122008c09d000a010c00889a9183e25540a4c67f0a650046008812f93ba246c55e82ae821b3a2495f4043813a004405e8043128220040a58772813b00444ee800500b2275c04e81e726ce274c50f8d38813b001400889d713ba027402c810d128220043b78c1f0af219c450f8956821b004402140a78cc614cc4ad409d935e3a244d5825713224afc1c5894118e220044b380650edd01664d480bd00862504400876f183e15e403689570ce2256a021c2af13b900460cd878f0086095400887b523ca120c44640118336010c5f08011000a1adc04e81e713ae287c02c824126e90276971877313ae0166491890722264164097896c808700440cd8005008606cc13f8058808700443c780050d6e344402c8371053a063424384dd00420fbc1ff92cd0ed6010c3048a5080b30c6c4ee809d00b20bdc971831b0ee6274c97189dd1306247443c88e313ae0d54338891b157a248c483891d11f2029a02cc9af04ae0432008c19b13ba02f40d0801117c24b8c3b9891b157a444c122401182fe068426489dd017a0c6c0cd8005033e16640a481b325c61dcc4c18ab31c9622ec48d827d00be0e3c1098059002106ce3c783710f6905260cf8d11090e05220d0c19b0342069e12a833f08c22c020d0c78f0336067c230843f23ca1ed40a4c19f0b3205fc05e89dd000a1adc0088021047608c48f28005053a0b4c8139019029201441c282ef0af222ec5ce8c012611067e002819f1cca09fc008419f800a1adc6888011031b0dc4102417f800a26a201dc093007505f617f832882f305b409a81719242203a0b6c4c90b3e501a0b3c4c90eea246c55e8ab9123a2b3c09a87751236151c55e8b1d0f86249c403891d11c617cc3858e751fda207c51382970fee08a41ef83ab148a35ec110880e82cb17cc4d54161869a0d5a0afc1ef06121b8c1f9823e82af27d44ce897313d2389464982ff157e1e8a0a9ce250f86250440087710ee608f42a58259165a25620a5c0f7000a00740a589dd05ea38944bf897d04724e2c926414b803a00140258f13051207bc37183f3041a069c8e982ff1bde4e2c4b3404b8d3232840c7914d0f66043c907875f1602295a00ec2ef0cfe180c0258db11e261d240f7801d122905067aa8ebe824f3da4493880712362e244918907123a2b3c2a2846d0e6602c425d80f51162049c128881a826f01b45c7411b86e24532057c4c90a8a3da42e488bf123a246c3728873157a192445c87c5112602ba082c17705a103a61d7821f0759034624784910dc902fe093811b075d02c62368136815f209406888a4815b1cd4512827702f502762bc81d9015a02741da81a0815b4dd46d8810d123a248c48d8907157a23e437a943f0e5a09dca0180a78ffa0122048c29d01d1016694a89be80230c6c0088dcf00f601644ee8141017e330c04e8103015a02c41da8219098e029c4a0893f12863334048890717f622d421340a7898e050466180ad04323fc47ee8893144e009c40f888510aa024447781df1a9a054c77c88fa8123238c43a8d7b07be028202cc9dd00f6389402c89bf134a26ec4de897f04320bd48dc814b165a381466584c909a90166712807b1b9e01640868545236e2474491891b10f2241c4798abd0e5a055c4ef898504e23f7465483f90c8a0bd40d183a71f210166712807b1b9e26bc4f0930913d226242a28b8b05ea02447ad83271c0a23ec4a0829102f2174c7ba80591539004618d810513ba050405f8cc3013a082408180b1076a06840b080a71282004403692c8814f22f443d806d015e01741798e490c2a359a008c1a1098e27740a08ca9112629c47ee8385103635a44c7806d02be202c1778081015e0f7c008805d014d058608180bf098e050403692c9015e2a9402e87f107be057c4a0893f1286211477c88f9120e0284540872d10c2085a0afc63d1952224c5388385103e263c45180a10102100c227414b923a248c48d88e311f22dfc4838abd12420122082c9dd029626fc4dd93cb12fe19c4082414b8296055c4d58b91130a151417a87731246246c4928907157a19244198fdd1952224c40f8385101a057c2bc940482bf06f40368957131e004402e882c82af19c40ab810d0a8a131c8db891d1246246c47c8907157a1cb413b867120ae10cc0a8804882af3a2489d82f50ce246dc48e88e310f20d5448d8abd159e131c38187010ffa22e40e9881f1036126402f805707b9052e4d789e103b226242a285f3037a0bd43b98f5b123a249c149806d159e21e4403895b1c9201741ef8d671f8e02841598a3b10d6091a0a4c371053a) (ReplayFast.packedGroup 6 0x2774040817f008a00ec16b89d5010e2504400877302fa4b8c08d896c810f17e426482a3153a2ae41228eeb20ce0e1440f8a27010e4b8c4c18773123a2b3c47c8db702da07e405087f508961ab410d86b4810f132418d80110db20ab408d8e6501ba25b42cc89551e2605f40e3866f11760154491882311e62c42040c04502fe13243c7801100761b6400288810cf6180c646810707b24b8c3b9891d159e13f42cc8d7e808b004401d86d9000a01140f380e30d22154c03283c5011e44ca022c0450bf205fc01d89d50eae17bc1e980110db22204646808102d60f649718773123a2b3c43c84fd0b321ee41a58f09130501164ee803b00220114043808d25c61dcc48d8abd011e402c2e2913307de0f4c008803b0db21a4c04887671cb618cc1f6811f066e1184258409187de0f4c008803b0db2115c3498087011e3d3c3b586050422309c5dc80d908d608743a7828319ca008421f87b8811f0f4c1f78f4f05463224302821108ce023c0168317072e4a2a047c1a70f5e0f3a046c0110076021c1f783d30db20a6c66282890422023404785c5062e402c4a088010ee60bbc78981ad05d1023e1f783d3198a08447a786d90a8214ec348804b083a116c31d82c503220f343dc408d86e20f3c732408787de04640918e5b085a026c57d404582fe00ec008808d008a4b8c3b9891b157a50a43b9891b157a21fc3b9891d12362af449188f30b8a260c4ea8087153a419c09489b91eb625b4148866f0346304a022c03b02fe023404780110db20014a1489411002307c3b787730cc60bbc17f901b07fa01142638ecf12a20a245be404585de22f407683d30db2211402287b901223c4c687918a81230f4c36c8ca1073e079427a408f853605fc1e9801100761b64002811b1cca1664230843f079600841328f1303221dcc7c6847b123a246c0288385159e2af47ab91fe811b0f4c00888810c0602040b592e30ee6247443c94230c0619ec64483fd036e056c611865b094a340c04740878db2128c349824d07f902060c48114807703dc01d89dc80bf238c06d8921159e17cc3fe8c6310ea0a4c7a38501056e4b5a02ec5f30d8a020201dc9d30be6021c002803b00be26a460f84c9211e037c4b6895500ba2504422828d00ca06c4095830b05d20b941bd89b880bb17cc3e088490de21c24095805c810f274c02f803b12362af458c89d502fe246c55e87c10e1221240df85f30f8a0e14378891d159e238c002805d26ce02d4048804302f2260a02fc05f000a037c01d805f27c502060ba861880bf00ec00880051352274c04087c11282200460f908f025625544b680d70616017a040c0050076274c2f983d30de21c24385805d07de02d402192df070a04c49b3405d93a6001400880bd286626e402e908f01ae25b4177805f811a4b8a02ec0051352004448e891b10ea2af45c4828d1b5622e43e28e371d3a265c1c2808100720fec173808703b6027c1e481c08077001402e85cd0b92173c4d489d31372132402f89d505ae199c06f891d1246246c6db88f3157a0a345a28a9d2852419c0ce8155070a353417680910075037e4e989d51812423c024405f80ba17244dc89d3000a26a42e2801100be04ac48d8abd19261f0c4cb83850f1e03d469781b701be344c04d92648257307c847812b12a9017e2e489b90b9e171437887bf1cea274c4d480b500861dbc02f82ff013204ae50f896c8087010c0f340b593a619d44b681b12469017e48e8acf026a249c40388e3099217cc0b3805f132e203c05a859f15c6255207ac12b132d036e5fd8170811b06c41bc405f8d8a3e1430c405d8b8a00144e9805d0a420fbc02f89d50cce02341c29367071e0e3404885d525c6126c70d8770811b199c54e8c3312820fec40081fd1811017e02e83ef13a600144d483d30b8a004402f92e31306023448e891b10f221c455e80db132e4d9c0b08c9281b70fbc2e2812a811b307c84787730ee225544b685430cc6023202fc3ef07a61714966829b050a1daa02ec9d30be6001405e9433137217442e9805d13aa0b5c3338c0907f23fb448e89231236238c47c88f3157a2d1454e8c9320ce055477983a11a9a217c6e0820280bb26e44e985f3000a26a402e805f25c64b547ad405f80ba4d9c4cb80bd13a60044076805f0f862504400908f0ee604ec4b682ef0f5a109202fc9b90ba6174405e800513520044378870b1cea207c04e80d700be24744938acf100e03d204ec30105fe25544b682011f91017e46a89b90be600144d4879901ae3d6c4938297052a201c3fb809d07be3cc42f6845f0b5501764dc85d30ba20014a1980bd13a617cc4d480110f32036c07692e31306035c7ad891d1236249c1468291159e21e447c8abd100e017c14885d30ba21c2c73a87bf103e20fc02e40ed87a6421495883cc81b726e42e985d1000a50cc4e985f313521e6407680db25c6260c06b8f5b123a246c1468291159e21e447c8abd00bf1f0c1c2838d03f2205440f881b11ae028424c83df00be16ac2f640db800a50cc05e89d313520f4c14e83710276247448d8acf10ea2af43e183851896036c1e48205060e011209dc0bd027503b64dc85d30ba20014a1980bd0be626a43858e750f7e207c41f80ed25c6260c06b8f5b123a249c1488acf10f2201c02ec49901ea017415a846481db02f41b880ed1122)))) (q (q (ReplayFast.packedGroup 6 0x3b52080c005067103f60028f2681f3001420940f5800a4652078c00526f503b6002933281d7001412140e9800a4fda072c0052421037e0028e8481bb0014a0c40db800a4f3a06bc0051d210346002813e818b001406240c9800a257a063c005136502e600289f2816f00144f640b5800a27ea059c005138502b600285c2814300141c0409b800a25da04bc005134102560e289e680bf1dc470289cf123a15948ad404993a6017c4ea80050cce260c02484ed0ee224741b589da8127199c3b8891b157a248c47990af123a1b542f888e315e60244493880701263ea41c78f711b1603a2049c6670be21c348578053004e0d9c43680f90999024636b879f04461862047c77112362af4178880f011b0d9c56f408b901e2f5442e839c80bf274c4c1804909da017c3388a17123a0dac02d4089800a022202fc05b0116275c02f80490e223a1c49988010ee6326c05e408b9b3a016c9d787708113246c98d8558810f1b442d089ce80fb172448e891b15e62af43308de10f3e29c409982b880e34984573405f8092017c3b887730cc601c405e40619572018203dcab9101e018673a8827037d013607f86191f5e088c73d4029800a00a2012c0251d8202c2024c0f725c626a44e9898300c200144ed804d009101863b9805f923a2bcc4c1862100b700144ed40578b3a2fa2029c5f10e1a231201ac0350edd013633a817701fa24744718af310f21ff46058e531b761ffc4078f47053d012e3b9891b17122af457482a4806b00d448e40458de210da01dd1c71b9e288200ec3ef1c8d006e131827b21bd005e5df8a1f04b1004633b8964800f13246a440058036004401d80f7003a00444c182f5002e1e2c01f8005000e038c4cb8d63051e012a003c011002e150c00d801d0f1600fc00282a30736079c0718045012601f41db800705da369c2f08d2f04ba0be4644853d18a21eb48f287af0c0a34f4085845d222a02e2025c9d71352275426491b2802f03dc00b801b002200ee6458b510226007401f80050a6213741ac8cfa802f005c00e801113060bd401f80051352275412589d70ee624744918acf11f2241c479816d002200fc00289a9099200744c182f50bf246cc8f686f30bbe28fc14692d505260a441cd81f917aa203c97c86b4802f006c0088603002e00ec64540178022006c00e898305ea1dcc48d8b89124e201c0bf89d70f16358c4dc8053007e248c4838603009a012c00b4053807e3f0405f895504f20aaa026c4c9171203442e3849d0892128478b83fb143225b200bc773123a132443a860109a22b3c0b68923120e23e402680170d7a111c2cd8f551c960f6c12786a6809b1dcc48d8b891246241c48e8879159e3fd402687ff00ae05ac28082bb07b20d7c31c86370fea1adc33182a70bb101363f987ef11660a9c2948eb6809700443c58d630036007401f8005051a4b54361839b040e12e41a7832b012a0134647819880772d4436c8096803703dc008801d0f160014971801b01c601946b191c70ee200ec48e401b93a605fc00e92e300361dcc48e8011130600fc0258011003a00fc26485310be60d6496a887480971dcc48e807b0095006e4e9817f0022007400d92e3130600fc4eb86710ee62474025cacf02da017a022c0110f16001407280e2803b007407b401b8fc2006a00ec011000a007402280bb03cd011600e800501c5007600e804b000a0044022808700f214c4030801d007e248c492890711e605fc4ea8997048225b44eb805304f21bcc6348a3f0d7e1ccc0ce848f21be2554058859f06a2031c02d8143020101e6182818f00f2437c9c04087803a021c025c29b002201143c587730ede0bbc331901b00963c4c81181ef0dc6022a043c17f12362e2449188f3120e0044022801d0f1600fc4dc89d51536012c04387e119162d4436c86912562362423f8f30810f27544b6866f05fe275c02986f304f228fc35f812680c30a6c008878b000a0dc41cd80891e062c7c084826508f630748c0825d1aba160c176401d8536004402282ad0f1600fc3de800501ca00ac288817f00ee0184043801d0ee5021e04389b880c31b64030408792da0bfc493880712362e24491890713ae090413c8a25057e09c405f8469146d01de14d83051931011602289d280c300443c587e127be058c0d5915c808b021c0028011008a05fc008878b0fc242142cc80050f7a14c428883c70b8a0a6c156803f132e018460f87730ede302417786631aa62cbc26e847f06061d2c17187171b2602cc4ac40618be6247448d8927159e21cc43a8547100e04d427e84ff0ae215bc2268297016e0f7c07880c9064211243f987f90d8a03ac513882b0492018418083aa808b274c4d48081123a2b3c491890711c6246c4cb803f0992151c156827f026a275c5f9807707be1bdc0224087853600440028371073602241e440778ce21cb401f84c9055a416413b905708662fcc0bd829707be01da040c0830edd011633885470be6415c0e78847116212ec056403b91c626a44c189d312da04144ea401181ee004401d86d9000a01142a181e701c6277403280930aa6057c971896d05ae27540be866f1246381447985c5161a304a022c9dd000a00ec4d480450ede1dcc60f866325c60bfc4aa808712d901160409367132e011401d891b157a50a46498b2104f9021e14482c28103) (q (ReplayFast.packedGroup 6 0x20044fa89af137e2efc3248e8b0eba169c968838d0049005e01f800505ea012430183ef006e010433b801701630bd40588e0b12f102c600286970091010601883ef007e001417a80490c0600244fa800b002f0f0c644400b85ea0014004899d283e005c005403785ea1dc448e8af30c5e0bd40048771123a00dc1f7803f13ea01044ce405787de010600280490c0619fc0228399095500c617a804901ce001607b8005130600fc0048031008202dc05c80c70cd646e4264892311e602dc00289830012044c08281010c820222020c031000a260c01f804102c20024002803f1306013c2bb91b8809f26bc5df8056808300144c1803105ea00fc020804f135a056c54f893310020c540c1404f808200144c18363006200fc8dc891d0052019a020c005130600c417a803f001227a44d78a9f02e224cc4ad8801062a1e8a018c005130600240188041016e02e408191b8808300c4002898305ea00a402780411336063401b891d0305010600289832372010448e4031800a260c17a80490052002401880b70172025c335834d051e05e452e4031800a260c17a80490052002402780b1133600dc48e80308163013c4c1836305ea01243358126809f00144c182f5009200a4004806b01e500c60358182804b3604112881b08aa416a002c0f713ba00c402d80251306002401889dd25c602f43b9891b157a4cc402d8005009226e44ea936713ae1f2c45f8be907ce0f0c2e28599024900c6002803113ba016c4ea898303ce4b8c3b9891b157a248c479891d15e620040ce8a2d1bc219ac36889a912aa3b7c96887590e1900c69718049000a013c2b3828b022200c2027d2e302fd0016027800500b6260c05e89dd13724b8c0048773124e201c48d8abd1246241c4ea89d7049638944b68fb71d4e09e45f4811d0161001602792e313ba001402d8983001225b45ff92e300121dc448e892310022bcc4838a2d033a37843688e2513523c5c702849125a100160048e150b8a067c08a8004833f154402480090ace0fd42cc8a310f92198c70284cd06c638aa027d2e30092277418a804f00b600964c192e3004a26a20cec00913ad066e2e2812880474b24011402d8b8a00b2022ce8d008a064e207867f18460e940c94199a07e26a2043caf7010e20420b8c4c902e106360248009133626f401b891d1ed201ac4d641839222286c4b840f393d226744b9866f01e505fe004806b009105ee59680b8804b002405e8773123a2bcc729891b157a248c4838e251372275c12594331bc20094025400981ee4b8c004413f8352060a004c00901ed019e5798f8b0259008e00589968013002409f802300b602f40bd4023827e00248758009130604fc03380bd0ee6008c081c03f016602dc26785f90111008e05e87730046040a033c06700b505e6028828a80cf05e4004813f00ce079c0bdc773123a008c02041358d22153414583f50ace044422184c10269019e0bc813f0012136401f8029008224743b987710a861114331828b22f6349408887670c0a181c108915d026a0b9c0f1806682f300244c1803f027e00a418a8179016e025c04d834d0bf20a3c337817d0112297426480510516031a0bcc315001200a4020891d0ee205de4ea81758cde25b2081c91d006e265a003c007020602cc4bf8951134a05c62ce8c4e82d7180c5a08a190616340c6b4412d825a25f20b3c3991fa9058e2fc891d12362bcc47c8abd0f3a1ab42b28b1882bf27140af89b482c326f44d6815f8a8a015a0aec6b7139d056e05b89ad12b216742a58be882ab32ec7b4414b8dd21a4c5a4412995e623e43ce86ad0b3210e2091c92f123a246c40086c915e619246ca8b8681c7266c0be8964801700dc56c400981ee04fc004867b1306016c0058129135216745f480e30a66079a005c05b13060d8c4ee8009027e04a40a589a90ee62fa4497891d1236249c40085a710f200dc55e88071d16265c3ae838d001626e4a198649054a206c6c0883f17260512005c3ef0cf6180c091842d0015053662d880f0b421e72005c3c301c20e4400584788297038c0f383ef1cb104a609f80e7001303dc4ee814b001226a44ea898300b625b41b1817d0cde133448e89231236169c57988f3157a04a4516414b81ee27740de800913aa260c4d4805b06c601943b98be9125e2474491891b124e20042d285a715e623e44798abd100e2e1c833875d05ae21fc2fc836918b6239c77b884f092e2ca48a186b4825b031c01b8990801303dc00489dc824f13342cc85668013049c09680bd0ee62474491891b11e62af44ea8983137225b483388b90cde17e43828009182504b6093812d027d050e15184d90786322423a86050422019c284412d89b20fd4348854d05161f240a1892b21ba18140334129a0ce05ca093c98313ba04b405e877312362af448e813f00b62bcc01b8a2d132e1adc151822f07ea034495b848d0ebe05743e087c50de20e1414081271a6604a4656412d81a204fc34983f50a9a159c42686e9091a39cc010812d03c205320a1c4d90aa228c4495842a827f012407b4005800a08aa09dc00509c504d600284e6826700142a7412b800a23b2011c005004504a600281f2824f0014585411f800a1c3a08dc0050d8104660029196822b00144184113800a24da085c0050959042600283ba820f00149db4105800a) (ReplayFast.packedGroup 6 0x256a033c005060a02a202bc77115ea4d42005c05b001627544eb899722aa286a027c00507ea01cc2ad8e710a3e21a466b8b83019d010626480d4806f265c4eb8bcf13a500ce2ce89a88017002c02d402d8d2600da012c59d245e307a005c033005a198c012800b02ee00de002829b031e13a41618ca1229a0c1482a80d7021e3774010915d05061c5c25f81dc80670094005803f006e02f40198772806f011c005402d806e00b4005803f017a1dc448e89231236249c57988f31712201c4ea8955132e1c9465983530b4601044dc8c5b0a5e2a6c40d402d804a002c01f8691005a265c4d4859d196501269568004808f02ec0024037804a002c01f87710067247457980050d220a6c144830714f62e1480d8bf9069603d47c5839513510096065801fa78e1dc2009c91d15e60662005c013016e02d406d817b002602d406d8097001602d405b801f00ca037c8e687728017004c05a80db0016001405a80b719d2007e04d8ac502f9004e0098025003e00dc4d1401f800a0094009800b003e266c4f4835d0ee6060c139806b008d007e002801f004b27744ea8013009200947df877302fa019470b89670b3a0e4a012c0050016004c0248991006616740c7914d19421a4c1a5806f004a2f9a024c005001633a40248fbf02fa25b2024c0130f8e038c4b2892302c619bc47986c90d8e4acc04740338026264407189650b3a132448e891b100219bc26689cf159e2af41b283671dd62ae4833808f102a07ac238883b00660332023c9ad0a96256200fc00b003e2cb40ab8b651ae609cc0a9401f838a007a022c0050cc619bc33582c312e501061c4904a802727744ea804113aa004c00583ef008a198c337896d000a063c3d9914d194209cc072863b0ebe035c0878aff015a011a022c9d500261dc448e8af30e4a246c55e892311e601144c8906720fe05ca022c38b16c9004e4ee89d50026010605e877312362af47dd40138016004c331802c806f27bc4fa8a1b123a23e4579866b26b215543ce879f1eea361c2fc831f0ad23d72018c005031e3e4a016c0050f92216414540138026002a012c54b1299008e6628004802700141fa85670516004c1df859902b9004e2318eec8017016c00593c707a9003e2918004801706f400580cb0ee224745798d7c801704ac4cd89a313321ca40494009855a001600280f6800f224c02540059306002417a8049000e02e401880c7004602cc7b4800f0cee026c002802d0169001600380090172003c33b809b0062031c17a802301663da448d8b89157a03ac0838049000a0094005400f800e00c406382f50012008c0598f69124e201c48d8b89123a2b3c07581070172012400780b5007e05b4016809b04f202fc0098029012d004e7b48927100e246c5c48923120e247443c834d051e004c5f583b11eb2051441f8841103612741eb402d807e249c403891b171203ac0598107001202e40028a1908ee00941fd80c9012e0224099852b069a004c2ff86010b8e0212007c0070062031c17a8009004602cc7b4891b17122af4491880301d6041c05c8049000a18f445c8a711126002c40f8853004a026c13c81a5000a0bd402480070062008c08380b301d6031c0048f6912362e2455e800b004a02e444988b914e2207c44d880d05460c6c48e8acf0c1e02bc007867f013e03a472481c10b3211bc27c83e5076600b47544025854613cc0d88a191a060fec8744023800e002405c800505ea0124301802500462cac05a40258cee2a1c04d4023800e00c4063800901720bd402480050c7a1dc448e892312362b3c4018abd1126002c020809b04f2008c57b8ab90992206c513881f1016214c0d2802502da00dc1af87f50b362f7c007403785ea00243b8800712362af405c80050092002c020809b124e201c94d8385008900962a5800e8047001c17a80490ee2246c55e80570017001404b80f119e2324a003c00b006e00c400380230052057a011c031006e002c1b182f5000a00240338023123a04da003c009001600dc018804f06c60bd40128663010e001c5c7807d04c1001e024800509e605ac37880071482070c4a740878012002c01b8031009e009433b82f5000a008c0368e0a806f002c1b182f5009200140188037010e029c33b80b100822cac4bc40b1806e0bd41b1800b0062021c05386770092001459580b0814f00143b884cd123a167403389b50f26358a043c0370062002c17a8049000a1ef40128677016201044b3814902e22522020c4f31432340c52640378062002c1b182f5000a00244d7859d02e2029c266402586c60bd43b884cd123a246c49385a315e62af44038de10eba005e44980868017002401f80250016005c4b18978802f0bd40048031002e002c5c788011236009401b8677008225a42a282db0c9241cc968400b80160f0c15180250cc6005c01f800505ea0124301800909e606c450c8d030b520d248a7855e8083009400b8031006e19dc005866306c60bd4024800512ce05ac9648d5a806f0d8c17a8009135e26fc5df8f6905b6048a005c0250062005c01f82f50092001400489dd001619dc70584f30de201b401b800b05ea4b240e5877320e60b6c0aa88010ba24b4201bc12d127e4afa012c031002e00fc17a8771123a2bcc317800906c60bd42668771123a2bcc516847310f2249c403891b157a))) (q (q (ReplayFast.packedGroup 6 0x16844b389ab012e26b451180a3011d004e8e3876f123a2bcc17591c70ede2474471891b157a248c4798af3100211f46e790bf01fe004c2d2802d012200ac04d808723a500b66e789df06ca0072015c009238e11f46e7876f123a238c48d8abd124623cc5798801000e0c6c5d584ef0c2e024401d83df102605444518299007200ac32488b91ede014c201402b937a0076386830c80232774008801d000a001c01680310d0a080401540318066027c8e38031006a26a2018c005060e001c14e80bd1bf60e1423e89d10af61c1404d402d800a0c1c003829d00e612bc684848b11fe0d2c80e80bd02b204f41bc8599238e1eaa00ec011000a001c183801d0cc6471c01e802b96620e640eb401d800a00741838007053a1dbc48e88e315e642544e9401d800a0c1c003829d017a37ec00e9266804b01840a640118022016a009c9ab02ca0132008c00504660c54032806f1352032c4ee876f123a238c49188f315e620041758dcf13a616944ea89b90122389c1864007800a001c1778031007e0044789802b0026063c650914d00ee0394087834b00fa028411a813f006e01e4964802d0832009201bc4db0009004e009802b8022001c18080c88027001401880110026079c23e8007010a3c4c17e807d0cce00c401f8ba50081004e23e8007002202140028013000e004401885f305363c4c17782fd00fa199c02c40138a86001c0088f1305de00c405e800501560a6c692915d2176490420882e6802300240028031007e001c1778013006e01c414d828900d2025c2ce8047013201ac024807f0cc60044053802b00820d4c4998c11117a014416780d7103a0f6408f407f800e00dc035804900d200c402391d3007e01c404b86bb09c901ae002800700260a2401882ef00d601fc002829b05be457425e407f800e00dc0ba809a80d7001401b800705de004c348828914f60a6c5c28bf9069601a40188047013200fc03880970b3a1eaa034c04f002500de002827300270014018803f000e004c0388069006e025c2ce9125126620040408047013100de002801300d215e4003829b00e20bbc03984af11fe061484890df006e02f45d24069800a001c0098069012e00c408d829b00e200fc177804723a6139433191c7007a2cc416f83a3097901a60028007002600c408d829b00e20bbc03984af1a1223fc0c290910696437c61d80bd0e2e42fc04e91c6802700140188047017a004c041876f123a2bcc01b805a8027016c0028031008e0bf403480bd046600fc0658012808b011405389e88027004c3b74059800a42fc8498baa80930bfc4b9403180d6001400380ad00b24534650810f014208d403b807d00fe2bfc177818f196a0a6c82a80e500c601243d9869900621d7c6ee851703ee10d42108cb1070a4c840d6850b0f86337467c92c9127e07240848af3132e457c4d44059800a001c0568049015e493c56a932117ae06c403f923500b101fe00284e9000e02b4024807f015f0c0408540ad809201b40028273009203b2053c045248d0126003804900de360a04dc2ff12e102668e98545012f0bfc4b340879172014a042c30112ad01f6180895880e30bfc04d4049800e01246c1406b9b06001a024c00501a20a6c00382ef00e202f4035807d019601248a68ca1051214fc08781ad01420a0c0a5407d85c21dba038c007062a0262035c007013208cc0024043881e0fbc2168492800f001c02d401f883e007a020c0850f39007e263804a80171adc02040078016010c00f80e7000e00fc0358071171e247457994310b3a26445bd89ae80d7002c00f8b2b000f002c00f80e7008601ac0388b8f123a246c5798abd286201f4005801f01ce010c0358071171e246c55e891d15e60374a18810d0b4e001c6d585c50b3219fc3018097010e03f40fa409780d6002c00f80e7008601c45c7891b157a2474579943101ba04342d380070f3e500405680a6810f001435b80f90c6a0fcc1f58191031203640104071800a007c03b800a80d7002c00f867f0c06010c2078e8d21b64c8425a8192800f002c00f80e70086268c4ce8087000d007e002804300d6020c00f406b88fa01c404b8043003e275c035806518c901c604b8043001602bc03892c9010e0d4c036857900ad02be04b800b07de4f3472c893303ce355a003c99113264bfc8398006815b418c04340978086002c056807f0af21dc448e891b15e62af409d80dd012e0aa203fc00505360c1434681d11a2e4e7c56a81b113f24c84311813900fe04642148422815b010c00580ad0af204bc3b840ad800a0a6c182868d03a222849cf82cf0316046406180a08153103c2999016802300444ce40a786b603fc3b9891b157a247447c86f516da32a418e842e812f001414d926121c50076206801c811300143018b8480e311f449780711279021e50a8990810b16740d7407d8b3a26d44c88e09134901c63b9891d12362bcc8318abd1322264c24f899880df00140d8830506f101ae009877280870024005806b0e2200ac392893310021dcc05e8071008501ae00280d100161a1403580bd0ee6247448d8af3157a1c9435b93cd0c0601dc6468b851b12277420d94150de20a1a035c06b01a2002c342840f0626308c0f38d2f0ee6247457993cd0e4a180c50c86b704b60bea035c00b01ce01c405e93c70ee500964ce89af004a) (ReplayFast.packedGroup 6 0x2007c91b157a248c479906702e6058a006c38d0781000602d8049000a00340f3876f00320004491890713ba25b44e989d70dea2ea2000c005000200340f3876f123a2bcc00c800f000a001c0268039010602040338fcd073245ac9ea93510696014c0438c2e801b003400e847d003200147898771139e015c48d85a3157a0d944ee801113ad003623e8001001e0014003804d0072020c0408067073245ac0068051069602f485f400f8002001c02680390106020462a8167070a00bc20b857d13ba1bc43e189d3001e24fa00ec023000e11f40008005003a3c4c52140238002001c1f383c300720074644809b08c601e200cc00508fa008c0f3876f217e247448d8af3157a0bac07f80190b4216741b2807b13690066002801908fa000401181e7217e1dbc48e8af305d603fc471891b157a23e44ee89d3004a411c2f98d7b00ba05bc7d7880f114e00ac4dc88b9180639d458a8e210d5900ae1ec800707de0f0c3428043081e02a492c865f026212fc59c402581fe11f44ee89d3208e17cc1118faf101e025c4538003029e0b62011c47d000a006478989cf00461dc448e8af30f3e03fc471891b157a274c4b689dd00ba0092011c47d000a006478989cf0b320004003801d87ce0f0c011833b015a18242338074803301bc000401781c21a148e2811717ea1024233400180920002009c97913de2eec4fa400188fa005c002800100263c4c00c857a802700046e7847d002e0014003831b09da004c78980470eea15ec4978bab123a248c48d85a10b460d9447188f911e62af440788130c2e226c030897913de05bc95990bd0115004e0008dcf08fa005c00285431e26011c01b84d923ba09b42a489610a8600dc3b891dd123617248bb40019b9e11f400b80050002012c78987750af642fc1b289231236249407f88f3171220cc00e8013136a25e44f7896104d214444e285a5256613ec55487f5014a289a009c01d002e00040258012803b005c23e800100960014789877512362af448e88e30af6001c1e18dcf07de00c47d789dd002e0014789877512362af449188f3100211f485f83651b9e26a400e89d4801300140154001800e0f0c6e7847d002e001418d84ed07ce00b478987750af642fc48e891b01fe238c5798abd06ca00c430b86191f5e204c40b889b001205bc1f1800100e60ee2018cdcf08fa277c4f392e503362c62016c3e71b9e11f400b80051e26150c01b89d28057254c4da40198056321200bc007005200cc0de800508fa373c00b8729003602bc022877100ae273c614836706ca247448d85a5012e238c579815109de202200bcdcf08fa00cc0de800500764b243b790bf123a248c48d880111c62bcc47c88f3157a0bac01880ff0b3a16941b28019115a005c016861707be2eac16c814f012d005e00292c90a22279c5d580171fd900ee23e8033037a0014003804d0072059c0258c55005e1dbc85f891d06962bcc17580310b3216741e183ef062e12c4254845315fe119c01d8052806300144a789b5135600c44d6404b800a079a004c9cf0f3e03fc2768091001218644098a6f012d00ce019847d0072373c003804d017a01644e94033806601260148006808b278404a89de806711f46e78033008e136401c8044808f373c00289e725ca021402f4045800a001c02680590a8600dc031807d001e23bc49f8c0718e62a7201bc9cf0ee2166448e80c10a2900ce003804d0072059c62a8317233600ba018c30101250016002805a803f26f40e289c4803726b40e289b4802f054404b40119572005a002c011003e090400d8047000e00140228011018a00cc01889dd017a00dc026876f12362af413e8245070a1bc4a1e91e8808f001405b8037000e01341e1801b00d60ff401e81b700d205a419882e48037001c002801f003600cc00880c50062277405e85790ede247448d8af3157a09fc85f879d13ae26e407f8d83135250cc4498365009501161cc808e80672c4c03f401f800a0044036401b809e001c002801f0022027c024801b017a01e41a585790f56166405f401f813e02dc04080a1066a322200dc09d014601fc50f81b7032900160028011000e031401889dd018e02f400d80b5016601143b7891b157a4cc448e8acf1246241c579896d13ae38944d489b905fe0e34836801e80630e6c0a38fb1011e364a002c0c7006200cc0648011000e013401b80471bf600144ee838500d20d2c71290a68063030c00383c307de00c2064c0b30185031e02780c3800e00a400dc01101d9001600d800480ef01dc00240098012065a05fc13d000902ee8a680048173116c00240b78402001205ac289000902ce13980048163326400240ad98fe0012055c3190009029e6748004814703ec00240a1865a001204fcd09000900360068004813b12bc002409b8242001204cc1fb0009025e0048b9a811f075c0024087a3620012041cad500090206927800480ff437c0024079a03a0012039c009104101c6004882280d7331c0024069859a0012032c2c70009014e16a800480a30b3c002404d853a0012024c36d000901061b78004807b0624002403b8302001201cc305000900de18380048023001c0148010806b26f401a84c715d100d655e89bd135a131c58a84d2806300141448022802300440038005051229ec1e540118022016a015d1c70b3a)) (q (ReplayFast.packedGroup 5 0x14004800f0132180c0068f130ee624745678af3001600fc003400b8b3a002c3ce4007801e001c0088002801b001c009800916e20002003c009000a003c00180131e2602640038773123a2bcc00680010cc602243018a7b16620b7c03c80210732034c0f481870d6e0662009c013001f00246cf80008013003c004401381ce000a004c00901de0002007c0770005002603780038002092c00181770001000e00180ab000d000e0658001800e00a402d8001000a001c026800305de00240018001000a018c0028f13000e01f405581c50602256a004c0b11e25000e3b8891d15e6003c0048003002a26d482289f48007002400780050ee20004001809912362af448e8af3159e023400989b50b3a273c40e86b703750056046877112362af448e8af3002701840a68c5b1f9d003e0018001001e0046003804d0786180c03583fd007a06dc0b4820b0cfe329a007c001000e003633d83c30c06013403583fd007a06dc6118a85002e196c0208d030685002600180e70001000e00187711246241c48e8af3159e00140068011272e003c20f84c700124d644fa85551e3e0afc8368140801300149cb8771123a246c5798009000a4e5c55e89bd13d241fc324891f1172224c839881080232774001800d002a1dc448d8abd0032374a007c01f137d003600187711246241c48e8af30002004400693590026003c3cf400d89da1dc448d8abd000a4cc4712800d038a0964004401193ba000c0088015803626ba008c7710006246c55e93311c4a00346e985c50a9a3302006c923120e247457989e916f20e9c63d40038022000c00689dc801f0d2c05d400d800a4e5c3b8891d09da246c5c48abd15e600d4004c77112362af4006891d15e641fc49188f30bf22a74386838f1036289c62d89cf125e1694282400380221dc448e8af30002003c002896120fe27bc27680090a42248c4798873159e001c18d80150b3a13247c489cf1b6e015462d848900e2227c00184010bf9003e0008007002a1dc448d8abd123a2bcc567859d1f1640fc113907f001e152c40e847100f5003e002800f12b1005602683c307de005423a86050422119c97d80ab017201941e7825f0ab9004600889a880331dc448d8abd004627547568018802300443b8891b157a2774011801c801f1c14007402385ae091200ec3e70022275400cc77112362af400383c3124623cc48e88f90636419c4dc887f05ae22e47db85c50bf2301c47a8129004e20943648863115a4baa008c771124623cc0008007002226b44da8d3f260e381432185c507f6309c00a808d001d00561e183ef191100460008007014e050c0028015026a) (ReplayFast.packedGroup 0 0x1ee016c00180010cc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h53 h58 h59 h61 h64 h91 h100 h112 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u53 Z1022 53),(R (R Z1768 u3 3) u36 36),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,Z1196,(R u70 Z1947 70),Z2677⟩,⟨⟨Z656,Z3826,Z656,Z656⟩,(R u32 Z1394 32),(R Z2141 u58 58),Z2814⟩,⟨⟨Z873,Z4054,Z873,Z873⟩,(R Z1531 u96 96),Z2311,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3386,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1073 6),(R u100 Z1829 100),Z2568⟩,⟨⟨Z540,Z3644,Z540,Z540⟩,(R u121 Z1252 121),Z1979,(R u100 Z2693 100)⟩,⟨⟨(R u7 Z697 7),Z3861,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,Z2170,(R Z2854 u117 117)⟩,⟨⟨Z905,Z4088,Z905,Z905⟩,(R u91 Z1578 91),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R u100 Z1850 100),Z2610⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,(R Z1295 u58 58),(R u100 Z2049 100),(R u53 Z2758 53)⟩,⟨⟨(R u32 Z745 32),Z3883,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1476,(R Z2222 u123 123),Z2896⟩,⟨⟨Z953,Z4129,Z953,Z953⟩,(R u1 Z1659 1),(R Z2379 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3521,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1152 71),(R u6 Z1909 6),(R Z2646 u123 123)⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,(R u91 Z1360 91),(R u121 Z2102 121),Z2794⟩,⟨⟨(R u65 Z830 65),Z4031,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1493 32),(R Z2272 u112 112),(R u121 Z2940 121)⟩,⟨⟨Z989,Z4149,Z989,Z989⟩,Z1710,Z2425,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,(R u100 Z1775 100),(R u121 Z2528 121)⟩,⟨⟨(R (R Z499 u3 3) u27 27),Z3611,(R (R Z499 u3 3) u27 27),(R (R Z499 u3 3) u27 27)⟩,(R (R Z1214 u72 72) u96 96),Z1952,(R u100 Z2681 100)⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1405 91),Z2148,(R u53 Z2820 53)⟩,⟨⟨Z880,Z4059,Z880,Z880⟩,(R u32 Z1537 32),Z2317,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3415,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1079,(R u100 Z1834 100),Z2577⟩,⟨⟨Z555,Z3663,Z555,Z555⟩,(R u121 Z1260 121),(R u71 Z1994 71),(R u53 Z2706 53)⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R Z2193 u59 59),Z2859⟩,⟨⟨(R u91 Z926 91),(R (R Z4115 u48 48) u112 112),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1598 32),(R Z2351 u48 48),Z3186⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3489,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1120 7),(R u53 Z1866 53),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,Z1309,(R u57 Z2070 57),(R u53 Z2762 53)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4015,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1480,Z2233,Z2903⟩,⟨⟨Z964,Z4134,Z964,Z964⟩,(R u65 Z1675 65),Z2394,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z453,Z3534,Z453,Z453⟩,Z1158,(R u6 Z1918 6),Z2651⟩,⟨⟨(R Z631 u69 69),Z3782,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2109 121),(R Z2801 u117 117)⟩,⟨⟨Z840,Z4038,Z840,Z840⟩,Z1499,Z2281,(R u121 Z2944 121)⟩,⟨⟨Z995,Z4154,Z995,Z995⟩,(R u100 Z1721 100),(R Z2431 u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3373,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1055 u69 69) u117 117),Z1783,Z2547⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z677 70),Z3837,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,Z2158,Z2837⟩,⟨⟨Z889,Z4079,Z889,Z889⟩,Z1549,Z2325,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z368,Z3434,Z368,Z368⟩,(R u70 Z1093 70),(R u100 Z1838 100),Z2586⟩,⟨⟨Z563,Z3689,Z563,Z563⟩,Z1271,(R u71 Z2002 71),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2203,(R Z2883 u64 64)⟩,⟨⟨(R u91 Z933 91),Z4120,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R u32 Z1613 32) u64 64),Z2362,Z3204⟩⟩,⟨⟨⟨Z421,Z3500,Z421,Z421⟩,(R u7 Z1127 7),Z1883,Z2632⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,(R Z1319 u122 122),(R u57 Z2078 57),Z2767⟩,⟨⟨(R u1 Z800 1),Z4022,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1484 32),Z2253,Z2909⟩,⟨⟨Z978,Z4139,Z978,Z978⟩,(R u65 Z1682 65),Z2399,Z3247⟩⟩,⟨⟨⟨Z460,Z3557,Z460,Z460⟩,(R u32 Z1172 32),(R u6 Z1924 6),Z2658⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1386 32),Z2124,Z2806⟩,⟨⟨Z854,Z4042,Z854,Z854⟩,Z1514,(R Z2299 u61 61),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4162,Z1000,Z1000⟩,(R u100 Z1730 100),(R u57 Z2490 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3380,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1065 6),(R Z1798 u67 67),(R Z2563 u58 58)⟩,⟨⟨(R u91 Z516 91),Z3632,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1237 u27 27),(R u7 Z1974 7),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z688 7),Z3854,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1427 u96 96),(R Z2166 u122 122),Z2841⟩,⟨⟨(R Z896 u66 66),Z4083,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u91 Z1572 91),Z2329,Z3158⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),(R u100 Z1846 100),(R Z2592 u122 122)⟩,⟨⟨Z575,Z3707,Z575,Z575⟩,(R Z1291 u58 58),Z2011,(R u53 Z2754 53)⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R Z2217 u123 123),Z2888⟩,⟨⟨(R u91 Z942 91),(R (R Z4124 u48 48) u112 112),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1649 1),Z2374,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z433,Z3512,Z433,Z433⟩,(R u71 Z1144 71),(R (R Z1902 u69 69) u117 117),(R Z2641 u123 123)⟩,⟨⟨Z613,Z3749,Z613,Z613⟩,(R u91 Z1351 91),(R u121 Z2093 121),Z2790⟩,⟨⟨(R u65 Z821 65),Z4026,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R u100 Z2263 100),(R u57 Z2927 57)⟩,⟨⟨Z982,(R (R Z4144 u48 48) u112 112),Z982,Z982⟩,Z1693,Z2420,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3564,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u32 Z1181 32),(R u70 Z1940 70),(R Z2673 u36 36)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,Z2132,(R u53 Z2810 53)⟩,⟨⟨Z863,Z4047,Z863,Z863⟩,Z1526,Z2304,Z3095⟩,⟨⟨Z1004,Z4166,Z1004,Z1004⟩,(R Z1744 u66 66),(R u57 (R u53 Z2499 53) 57),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R (R Z1769 u3 3) u36 36),(R u121 Z2516 121)⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,Z1202,(R u70 Z1949 70),Z2678⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R Z2142 u58 58),Z2815⟩,⟨⟨Z875,(R (R Z4055 u48 48) u112 112),Z875,Z875⟩,(R Z1533 u96 96),Z2312,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u100 Z1830 100),Z2570⟩,⟨⟨Z548,Z3645,Z548,Z548⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1988 71),Z2695⟩,⟨⟨(R u7 Z700 7),Z3862,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1439,Z2181,(R Z2855 u117 117)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4089,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u91 Z1579 91),Z2339,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3472,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),(R u100 Z1851 100),(R Z2615 u59 59)⟩,⟨⟨Z580,Z3715,Z580,Z580⟩,Z1298,(R (R Z2061 u72 72) u112 112),(R u53 Z2759 53)⟩,⟨⟨(R u32 Z751 32),Z3884,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1477,Z2223,Z2899⟩,⟨⟨Z955,Z4130,Z955,Z955⟩,Z1661,(R Z2381 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3524,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2647⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,(R u91 Z1365 91),(R u121 Z2104 121),Z2796⟩,⟨⟨(R u65 Z832 65),Z4032,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1494 32),Z2276,(R u121 Z2941 121)⟩,⟨⟨Z991,Z4150,Z991,Z991⟩,(R (R Z1715 u2 2) u36 36),Z2427,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3351,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u100 Z1777 100),(R u121 Z2529 121)⟩,⟨⟨(R u91 Z503 91),Z3613,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R Z1215 u72 72) u96 96),Z1958,Z2682⟩,⟨⟨(R u70 Z673 70),Z3832,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1409 91),Z2150,(R u53 Z2821 53)⟩,⟨⟨Z882,Z4060,Z882,Z882⟩,(R u32 Z1538 32),Z2320,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3417,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R u100 Z1835 100),Z2579⟩,⟨⟨Z556,Z3665,Z556,Z556⟩,(R u121 Z1261 121),(R u71 Z1997 71),(R u53 Z2707 53)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R Z2194 u59 59),(R Z2880 u64 64)⟩,⟨⟨Z928,Z4116,Z928,Z928⟩,(R (R u32 Z1609 32) u64 64),(R Z2353 u48 48),Z3198⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1122 7),(R u53 Z1869 53),Z2624⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,Z1312,(R u57 Z2072 57),Z2764⟩,⟨⟨Z792,Z4016,Z792,Z792⟩,Z1481,Z2239,Z2906⟩,⟨⟨Z973,Z4136,Z973,Z973⟩,(R u65 Z1676 65),Z2395,Z3241⟩⟩,⟨⟨⟨Z454,Z3547,Z454,Z454⟩,Z1163,(R u6 Z1920 6),Z2652⟩,⟨⟨(R Z632 u69 69),Z3783,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R u91 Z1373 91) u123 123),Z2112,(R Z2802 u117 117)⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,Z1500,Z2283,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z996,Z4155,Z996,Z996⟩,(R u100 Z1722 100),(R Z2432 u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3375,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1056 u69 69) u117 117),Z1784,Z2553⟩,⟨⟨(R u91 Z510 91),Z3619,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2686⟩,⟨⟨(R u70 Z679 70),Z3839,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,Z2161,Z2838⟩,⟨⟨(R Z892 u66 66),Z4080,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1550,Z2326,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3437,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u100 Z1839 100),(R Z2588 u122 122)⟩,⟨⟨Z567,Z3690,Z567,Z567⟩,Z1274,(R u71 Z2003 71),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2209,(R Z2884 u64 64)⟩,⟨⟨(R u91 Z935 91),Z4121,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1640,Z2363,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z424,Z3501,Z424,Z424⟩,(R u7 Z1130 7),Z1889,Z2633⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,(R Z1320 u122 122),(R u57 Z2080 57),Z2768⟩,⟨⟨(R u1 Z804 1),Z4023,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1485 32),(R u100 Z2257 100),Z2910⟩,⟨⟨Z979,(R (R Z4140 u48 48) u112 112),Z979,Z979⟩,(R u65 Z1684 65),Z2401,Z3257⟩⟩,⟨⟨⟨Z463,Z3559,Z463,Z463⟩,(R u32 Z1174 32),(R u6 Z1925 6),Z2660⟩,⟨⟨(R u6 Z642 6),Z3789,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1387 32),Z2126,(R u53 Z2807 53)⟩,⟨⟨Z856,Z4044,Z856,Z856⟩,Z1516,(R Z2301 u61 61),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z1001,Z4163,Z1001,Z1001⟩,(R u100 Z1731 100),(R u57 (R u53 Z2493 53) 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),(R u100 Z1826 100),(R Z2565 u58 58)⟩,⟨⟨(R u91 Z519 91),Z3635,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1976 7),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z691 7),Z3858,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R Z2167 u122 122),Z2849⟩,⟨⟨(R Z897 u66 66),Z4084,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u91 Z1573 91),Z2334,Z3178⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3446,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1102 70),(R u100 Z1847 100),(R Z2593 u122 122)⟩,⟨⟨Z576,Z3708,Z576,Z576⟩,(R Z1292 u58 58),(R (R (R Z2033 u8 8) u36 36) u48 48),(R u53 Z2755 53)⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R Z2219 u123 123),Z2889⟩,⟨⟨(R Z947 u67 67),Z4125,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1650 1),(R Z2376 u112 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z434,Z3515,Z434,Z434⟩,(R u71 Z1146 71),(R (R Z1903 u69 69) u117 117),(R Z2642 u123 123)⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,(R u91 Z1353 91),(R u121 Z2096 121),Z2791⟩,⟨⟨(R u65 Z824 65),Z4028,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u100 Z2264 100),(R u57 Z2928 57)⟩,⟨⟨Z984,(R (R Z4145 u48 48) u112 112),Z984,Z984⟩,Z1698,Z2421,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3566,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1186 u8 8),(R u70 Z1941 70),Z2674⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2135,Z2811⟩,⟨⟨(R Z866 u2 2),Z4049,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1528 u96 96),Z2305,Z3096⟩,⟨⟨(R u53 Z1008 53),Z4167,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1746,(R u57 Z2502 57),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3337,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1031,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨Z481,Z3591,Z481,Z481⟩,(R (R Z1210 u72 72) u96 96),(R u70 Z1950 70),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),Z2145,(R u53 Z2817 53)⟩,⟨⟨Z876,Z4056,Z876,Z876⟩,Z1534,Z2313,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1076 6),(R u100 Z1832 100),Z2571⟩,⟨⟨Z550,Z3651,Z550,Z550⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1991 71),(R u53 Z2703 53)⟩,⟨⟨(R u7 Z701 7),Z3863,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,(R Z2191 u59 59),(R Z2856 u117 117)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4113,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1584 u96 96),Z2346,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3483,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1116 7),Z1852,(R Z2616 u59 59)⟩,⟨⟨Z584,Z3716,Z584,Z584⟩,Z1306,Z2064,(R u53 Z2760 53)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3885,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1478,Z2226,Z2900⟩,⟨⟨Z956,Z4131,Z956,Z956⟩,(R u65 Z1670 65),Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z450,Z3525,Z450,Z450⟩,(R u71 Z1155 71),(R u6 Z1914 6),Z2648⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2106 121),Z2797⟩,⟨⟨(R u65 Z834 65),Z4034,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1496 32),Z2278,(R u121 Z2942 121)⟩,⟨⟨Z992,Z4151,Z992,Z992⟩,(R (R Z1716 u2 2) u36 36),(R Z2429 u112 112),Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3353,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1778 100),(R Z2537 u117 117)⟩,⟨⟨Z504,Z3614,Z504,Z504⟩,Z1216,(R u7 Z1962 7),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z674 70),Z3833,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1410 91),Z2154,Z2823⟩,⟨⟨Z884,Z4061,Z884,Z884⟩,(R u32 Z1543 32),Z2323,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R u100 Z1836 100),Z2580⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,Z1269,(R u71 Z1999 71),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u91 Z929 91),Z4117,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1610 32) u64 64),Z2360,Z3199⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3495,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1124 7),(R Z1874 u5 5),Z2626⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u57 Z2074 57),Z2765⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1482 32),(R u100 Z2251 100),Z2907⟩,⟨⟨Z976,Z4137,Z976,Z976⟩,(R u65 Z1679 65),Z2396,Z3245⟩⟩,⟨⟨⟨Z457,Z3550,Z457,Z457⟩,Z1164,(R u6 Z1921 6),Z2654⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,(R (R u91 Z1374 91) u123 123),Z2117,(R Z2803 u117 117)⟩,⟨⟨Z847,(R (R Z4040 u48 48) u112 112),Z847,Z847⟩,Z1512,Z2289,Z3052⟩,⟨⟨Z998,Z4156,Z998,Z998⟩,Z1725,(R Z2433 u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3376,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1057,Z1786,Z2557⟩,⟨⟨(R u91 Z512 91),Z3620,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R u100 Z2687 100)⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,Z1417,(R Z2164 u122 122),Z2839⟩,⟨⟨(R Z894 u66 66),Z4081,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1560 u27 27),Z2327,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3439,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R u100 Z1840 100),(R Z2589 u122 122)⟩,⟨⟨Z569,Z3691,Z569,Z569⟩,Z1275,(R u71 Z2004 71),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1458,Z2211,(R Z2885 u64 64)⟩,⟨⟨Z937,Z4122,Z937,Z937⟩,(R u1 Z1644 1),Z2365,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z425,Z3505,Z425,Z425⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2636⟩,⟨⟨Z610,Z3742,Z610,Z610⟩,(R Z1321 u122 122),(R u57 Z2081 57),Z2770⟩,⟨⟨(R u1 Z806 1),(R (R Z4024 u48 48) u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u100 Z2258 100),Z2911⟩,⟨⟨Z980,(R (R Z4141 u48 48) u112 112),Z980,Z980⟩,(R u65 Z1685 65),(R Z2404 u48 48),(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z466,Z3560,Z466,Z466⟩,Z1176,(R u70 Z1935 70),Z2662⟩,⟨⟨(R u6 Z644 6),Z3793,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1388 32),Z2128,(R u53 Z2808 53)⟩,⟨⟨Z858,Z4045,Z858,Z858⟩,Z1517,(R Z2302 u61 61),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z1002,Z4164,Z1002,Z1002⟩,(R u100 Z1733 100),(R u57 Z2496 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R u100 Z1827 100),(R Z2566 u58 58)⟩,⟨⟨(R Z522 u67 67),Z3641,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2691⟩,⟨⟨(R u7 Z694 7),Z3859,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,(R Z2168 u122 122),Z2850⟩,⟨⟨Z898,Z4086,Z898,Z898⟩,Z1575,Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z391,Z3456,Z391,Z391⟩,(R u70 Z1103 70),(R u100 Z1848 100),Z2594⟩,⟨⟨Z577,Z3710,Z577,Z577⟩,(R Z1293 u58 58),(R u100 Z2038 100),(R u53 Z2756 53)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R Z2220 u123 123),Z2890⟩,⟨⟨Z951,Z4126,Z951,Z951⟩,(R u1 Z1653 1),(R Z2377 u112 112),Z3211⟩⟩,⟨⟨⟨Z437,Z3517,Z437,Z437⟩,(R u71 Z1148 71),(R (R Z1904 u69 69) u117 117),(R Z2644 u123 123)⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,(R u91 Z1354 91),(R u121 Z2098 121),Z2792⟩,⟨⟨(R u65 Z826 65),Z4029,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z986,(R (R Z4146 u48 48) u112 112),Z986,Z986⟩,Z1699,Z2422,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3568,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1190,(R u70 Z1944 70),Z2675⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1392 32),(R Z2138 u58 58),Z2812⟩,⟨⟨(R Z868 u2 2),Z4052,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1529 u96 96),Z2306,Z3097⟩,⟨(R u53 Z1013 53),Z1760,(R u57 Z2503 57),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3593,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R (R Z1213 u72 72) u96 96),(R u70 Z1951 70),Z2680⟩,⟨⟨(R u70 Z668 70),Z3829,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),Z2147,(R u53 Z2819 53)⟩,⟨⟨Z878,Z4057,Z878,Z878⟩,(R u32 Z1536 32),Z2315,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3410,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1077 6),(R u100 Z1833 100),Z2574⟩,⟨⟨Z551,Z3661,Z551,Z551⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1993 71),(R u53 Z2704 53)⟩,⟨⟨(R u7 Z703 7),Z3864,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1442,Z2192,(R Z2858 u117 117)⟩,⟨⟨Z925,Z4114,Z925,Z925⟩,(R u32 Z1589 32),Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R u53 Z1860 53),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,Z1307,(R u57 Z2067 57),(R u53 Z2761 53)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3886,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1479,Z2227,Z2902⟩,⟨⟨Z963,(R (R Z4132 u48 48) u112 112),Z963,Z963⟩,(R u65 Z1673 65),Z2393,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z451,Z3531,Z451,Z451⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2649⟩,⟨⟨(R Z628 u69 69),Z3780,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2107 121),(R Z2800 u117 117)⟩,⟨⟨(R u65 Z837 65),Z4037,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1497 32),Z2280,(R u121 Z2943 121)⟩,⟨⟨Z994,Z4152,Z994,Z994⟩,(R u100 Z1720 100),(R Z2430 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3372,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1780 100),Z2541⟩,⟨⟨(R u91 Z506 91),Z3615,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2684⟩,⟨⟨(R u70 Z676 70),Z3835,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1411 91),Z2156,Z2824⟩,⟨⟨Z886,Z4062,Z886,Z886⟩,(R u32 Z1544 32),Z2324,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3427,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1091 70),(R u100 Z1837 100),Z2583⟩,⟨⟨Z561,Z3680,Z561,Z561⟩,Z1270,(R u71 Z2000 71),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),Z2200,Z2882⟩,⟨⟨Z931,Z4119,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),Z2361,Z3200⟩⟩,⟨⟨⟨Z417,Z3498,Z417,Z417⟩,(R u7 Z1126 7),Z1880,Z2627⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u57 Z2076 57),Z2766⟩,⟨⟨(R u1 Z798 1),Z4021,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1483 32),Z2252,Z2908⟩,⟨⟨Z977,Z4138,Z977,Z977⟩,(R u65 Z1681 65),Z2398,Z3246⟩⟩,⟨⟨⟨Z459,Z3555,Z459,Z459⟩,(R u32 Z1168 32),(R u6 Z1923 6),Z2656⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,Z2122,(R Z2804 u117 117)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,Z1513,(R Z2297 u61 61),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4157,Z999,Z999⟩,Z1727,Z2488,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),Z1789,(R Z2562 u58 58)⟩,⟨⟨Z513,Z3623,Z513,Z513⟩,(R u57 Z1235 57),(R u7 Z1973 7),Z2688⟩,⟨⟨Z686,Z3841,Z686,Z686⟩,Z1421,Z2165,Z2840⟩,⟨⟨(R Z895 u66 66),(R (R Z4082 u48 48) u112 112),(R Z895 u66 66),(R Z895 u66 66)⟩,(R u91 Z1571 91),Z2328,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3441,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),(R u100 Z1841 100),(R Z2591 u122 122)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,Z1277,Z2005,Z2753⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2214,Z2887⟩,⟨⟨(R u91 Z939 91),Z4123,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1647 1),Z2372,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z431,Z3510,Z431,Z431⟩,(R u71 Z1142 71),(R (R Z1901 u69 69) u117 117),Z2639⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,(R u91 Z1350 91),(R u57 Z2083 57),Z2771⟩,⟨⟨Z814,Z4025,Z814,Z814⟩,Z1487,Z2259,(R u57 Z2926 57)⟩,⟨⟨Z981,(R (R Z4143 u48 48) u112 112),Z981,Z981⟩,Z1687,Z2419,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3563,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u32 Z1178 32),(R u70 Z1938 70),Z2665⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,Z2130,(R u53 Z2809 53)⟩,⟨⟨Z860,Z4046,Z860,Z860⟩,Z1525,Z2303,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z1003,Z4165,Z1003,Z1003⟩,Z1736,(R u57 Z2497 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u100 Z1828 100),(R Z2567 u58 58)⟩,⟨⟨Z527,Z3642,Z527,Z527⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R u100 Z2692 100)⟩,⟨⟨(R u7 Z695 7),Z3860,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1433,(R Z2169 u122 122),(R Z2853 u117 117)⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,Z1576,Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R u100 Z1849 100),Z2606⟩,⟨⟨Z578,Z3712,Z578,Z578⟩,(R Z1294 u58 58),(R u100 Z2043 100),(R u53 Z2757 53)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1475,(R Z2221 u123 123),Z2893⟩,⟨⟨Z952,Z4128,Z952,Z952⟩,(R u1 Z1655 1),(R Z2378 u112 112),Z3231⟩⟩,⟨⟨⟨Z440,Z3519,Z440,Z440⟩,(R u71 Z1150 71),Z1905,(R Z2645 u123 123)⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,(R u91 Z1356 91),(R u121 Z2100 121),Z2793⟩,⟨⟨(R u65 Z828 65),Z4030,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1492 32),(R u100 Z2269 100),(R u121 Z2939 121)⟩,⟨⟨Z988,Z4147,Z988,Z988⟩,Z1701,Z2424,Z3291⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3569,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1193,(R u70 Z1946 70),(R u100 Z2676 100)⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1393 32),(R Z2140 u58 58),Z2813⟩,⟨⟨Z872,Z4053,Z872,Z872⟩,(R Z1530 u96 96),Z2309,Z3098⟩,⟨(R u53 Z1019 53),Z1763,(R u57 (R u53 Z2505 53) 57),Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
