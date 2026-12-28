import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 548883) (lf 5436448837) (lf 9445818464107210014928) (lf 548883)) (node (lf 4228128799) (lf 16711950553) (lf 3178765) (lf 4228128799)) (node (lf 4228259887) (lf 6913024067) (lf 3408225) (lf 4228259887)) (node (lf 8389107765) (lf 68727060930605) (lf 139648178307096) (lf 8389107765))) (node (node (lf 1695919) (lf 6375989323) (lf 136904768684216) (lf 1695919)) (node (lf 2214830105) (lf 8389402717) (lf 3162395) (lf 2214830105)) (node (lf 7583703085) (lf 61029808365639) (lf 3195245) (lf 7583703085)) (node (lf 4228358193) (lf 139104396091597) (lf 1917034) (lf 4228358193))) (node (node (lf 1252017190694215698) (lf 62127843434569) (lf 140754603065566) (lf 1252017190694215698)) (node (lf 6912598055) (lf 6510338127) (lf 3473717) (lf 6912598055)) (node (lf 1515577) (lf 136905372803301) (lf 3375481) (lf 1515577)) (node (lf 15369609413) (lf 61030076833871) (lf 136352864600136) (lf 15369609413))) (node (node (lf 1286173) (lf 188022797303878) (lf 1157564759124345056) (lf 1286173)) (node (lf 1417261) (lf 12986944728738600517712) (lf 3490121) (lf 1417261)) (node (lf 11584834534455804051482) (lf 130857723322538) (lf 3359103) (lf 11584834534455804051482)) (node (lf 12101460469257547055112) (lf 140203773485287) (lf 128658296356966) (lf 12101460469257547055112)))) (node (node (node (lf 145140366901257) (lf 14027432139) (lf 24831082546) (lf 145140366901257)) (node (lf 4228112407) (lf 16711884953) (lf 3293453) (lf 4228112407)) (node (lf 7449468967) (lf 59930162274341) (lf 3514795) (lf 7449468967)) (node (lf 68723570810909) (lf 132507057873125) (lf 123157382692916) (lf 68723570810909))) (node (node (lf 3422740499) (lf 7449862223) (lf 208915598639164) (lf 3422740499)) (node (lf 10625756950164884652056) (lf 68725987057741) (lf 3211553) (lf 10625756950164884652056)) (node (lf 3959857203) (lf 1612345298024710182) (lf 3309935) (lf 3959857203)) (node (lf 1441184869865881632) (lf 8855504637150434525356) (lf 2080894) (lf 1441184869865881632))) (node (node (lf 18143619768329) (lf 62128917192781) (lf 140203706269886) (lf 18143619768329)) (node (lf 1333096279248781348) (lf 1040479) (lf 3408193) (lf 1333096279248781348)) (node (lf 8120639541) (lf 1080992019110461640) (lf 3473785) (lf 8120639541)) (node (lf 5302198343) (lf 69826438291535) (lf 126458870415456) (lf 5302198343))) (node (node (lf 6241361947) (lf 1777753) (lf 3195139) (lf 6241361947)) (node (lf 4094042157) (lf 12986944727638820388896) (lf 3178833) (lf 4094042157)) (node (lf 12550750362) (lf 1941613) (lf 3473791) (lf 12550750362)) (node (lf 128107668906183) (lf 140203773452463) (lf 139653412798566) (lf 128107668906183)))) (node (node (node (lf 147339658756124) (lf 15906513101) (lf 206716306915384) (lf 147339658756124)) (node (lf 10671579287) (lf 136903761928345) (lf 3244303) (lf 10671579287)) (node (lf 12819243183) (lf 1603340847750348836) (lf 3457381) (lf 12819243183)) (node (lf 8523341883) (lf 139104127639781) (lf 131953475846196) (lf 8523341883))) (node (node (lf 1243008891927830546) (lf 16040730831) (lf 17181941980) (lf 1243008891927830546)) (node (lf 123156108132504) (lf 139103322218701) (lf 3424553) (lf 123156108132504)) (node (lf 11363464596172608782372) (lf 127558852591782) (lf 3457393) (lf 11363464596172608782372)) (node (lf 6644359235) (lf 62129856929871) (lf 128655343566906) (lf 6644359235))) (node (node (lf 7969714099905612644488) (lf 12396716473473078771788) (lf 141304358969585) (lf 7969714099905612644488)) (node (lf 1342104577880981547) (lf 8523604047) (lf 3342661) (lf 1342104577880981547)) (node (lf 8120639513) (lf 61030211084363) (lf 3219847) (lf 8120639513)) (node (lf 6912860231) (lf 110621361578709332299202606) (lf 138553498501216) (lf 6912860231))) (node (node (lf 6241624093) (lf 8120901705) (lf 3350935) (lf 6241624093)) (node (lf 7315365933) (lf 8302034753247350751392) (lf 3408215) (lf 7315365933)) (node (lf 4094124061) (lf 68726792478821) (lf 1245208) (lf 4094124061)) (node (lf 8560262142083443753096) (lf 62129856946225) (lf 139653681234026) (lf 8560262142083443753096)))) (node (node (node (lf 647199) (lf 5436465223) (lf 141303956054201) (lf 647199)) (node (lf 14966841503) (lf 190221686226970) (lf 3178773) (lf 14966841503)) (node (lf 16040583343) (lf 15571132612) (lf 3457383) (lf 16040583343)) (node (lf 140200551866543) (lf 139104127639725) (lf 1638472) (lf 140200551866543))) (node (node (lf 1237015) (lf 16040714439) (lf 210015244632158) (lf 1237015)) (node (lf 6778363941) (lf 1826911) (lf 3457325) (lf 6778363941)) (node (lf 12349513876) (lf 128108608659657) (lf 3359091) (lf 12349513876)) (node (lf 55530505183301) (lf 62129856897071) (lf 125357748158536) (lf 55530505183301))) (node (node (lf 3959660571) (lf 1008921229322191048) (lf 141304224751841) (lf 3959660571)) (node (lf 129205167038635) (lf 123160269275294) (lf 3375433) (lf 129205167038635)) (node (lf 16644513944) (lf 13355938164705535279146) (lf 3441021) (lf 16644513944)) (node (lf 15436726471) (lf 132507192058063) (lf 131956697071716) (lf 15436726471))) (node (node (lf 14832378013) (lf 53332287234073) (lf 3514795) (lf 14832378013)) (node (lf 15906250925) (lf 6913040483) (lf 3359067) (lf 15906250925)) (node (lf 68723570860085) (lf 68727060930661) (lf 126454038577176) (lf 68723570860085)) (node (lf 7181262915) (lf 1657386792527724592) (lf 138555109113976) (lf 7181262915))))) (node (node (node (node (lf 17314627602) (lf 6241787981) (lf 9445818464107209818288) (lf 17314627602)) (node (lf 6375612447) (lf 15101272217) (lf 3195149) (lf 6375612447)) (node (lf 7449485359) (lf 7181459523) (lf 3440993) (lf 7449485359)) (node (lf 8389107757) (lf 68726792429645) (lf 1474612) (lf 8389107757))) (node (node (lf 13825851550) (lf 7449731147) (lf 2072701) (lf 13825851550)) (node (lf 53328528777241) (lf 6510321693) (lf 3195163) (lf 53328528777241)) (node (lf 7583703085) (lf 61029808136231) (lf 3309933) (lf 7583703085)) (node (lf 1441185969646010416) (lf 139104396091565) (lf 1966192) (lf 1441185969646010416))) (node (node (lf 1245335) (lf 62128917192783) (lf 140754603065534) (lf 1245335)) (node (lf 161635054764071) (lf 8523620447) (lf 3391803) (lf 161635054764071)) (node (lf 466997) (lf 132506789388489) (lf 3408249) (lf 466997)) (node (lf 125358017413317) (lf 61030076833839) (lf 138551887888456) (lf 125358017413317))) (node (node (lf 2214830107) (lf 188022797303830) (lf 1157564758855909600) (lf 2214830107)) (node (lf 3288703019) (lf 12986944728738600517664) (lf 3162443) (lf 3288703019)) (node (lf 11584825526706189451290) (lf 1071986469458493610) (lf 3383707) (lf 11584825526706189451290)) (node (lf 12101460473106039095304) (lf 140203773485263) (lf 131956831289446) (lf 12101460473106039095304)))) (node (node (node (lf 1245321) (lf 13758980293) (lf 2039929) (lf 1245321)) (node (lf 6375858207) (lf 136904298930377) (lf 3326221) (lf 6375858207)) (node (lf 7449600047) (lf 1603340847750594628) (lf 3375461) (lf 7449600047)) (node (lf 1564735) (lf 139104396091627) (lf 125356405981236) (lf 1564735))) (node (node (lf 3422773267) (lf 14027448523) (lf 1711436585126035516) (lf 3422773267)) (node (lf 123705863954585) (lf 68725987057693) (lf 3162407) (lf 123705863954585)) (node (lf 3557187603) (lf 130857454854342) (lf 3375473) (lf 3557187603)) (node (lf 4765294659) (lf 1957999) (lf 109963645616186) (lf 4765294659))) (node (node (lf 18143619751945) (lf 62128917192777) (lf 141304359002361) (lf 18143619751945)) (node (lf 1333096279248781320) (lf 778271) (lf 3440961) (lf 1333096279248781320)) (node (lf 66524279119897) (lf 1117024664621465800) (lf 3506553) (lf 66524279119897)) (node (lf 56630151028807) (lf 69826438291503) (lf 128657893703776) (lf 56630151028807))) (node (node (lf 4093911069) (lf 6510288969) (lf 3219847) (lf 4093911069)) (node (lf 7315267629) (lf 123710025179345) (lf 3211601) (lf 7315267629)) (node (lf 104466155389082) (lf 62129722712165) (lf 3506559) (lf 104466155389082)) (node (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 131957099724906) (lf 7969930299079227113608)))) (node (node (node (lf 1417373) (lf 15906480325) (lf 206716306915384) (lf 1417373)) (node (lf 12819095707) (lf 1117015867454455960) (lf 3260687) (lf 12819095707)) (node (lf 12819226795) (lf 130307766132933) (lf 3359079) (lf 12819226795)) (node (lf 8523341871) (lf 130307900350669) (lf 138550545711156) (lf 8523341871))) (node (node (lf 10537345173) (lf 13893198023) (lf 16980476124) (lf 10537345173)) (node (lf 1400999) (lf 139103322218653) (lf 3457321) (lf 1400999)) (node (lf 11363464596172608782356) (lf 130857387475110) (lf 3482023) (lf 11363464596172608782356)) (node (lf 6644392003) (lf 62129856929839) (lf 138550948364346) (lf 6644392003))) (node (node (lf 7969822190145161576584) (lf 123709085573321) (lf 141304358969569) (lf 7969822190145161576584)) (node (lf 1342130966160048171) (lf 8523603999) (lf 3162439) (lf 1342130966160048171)) (node (lf 136901614280857) (lf 59930565173291) (lf 3375485) (lf 136901614280857)) (node (lf 12027736546106405347394) (lf 132507192090855) (lf 139653010145376) (lf 12027736546106405347394))) (node (node (lf 10805813403) (lf 5973286937) (lf 3416479) (lf 10805813403)) (node (lf 90673421238059478307651620) (lf 9445746397716005191840) (lf 3424599) (lf 90673421238059478307651620)) (node (lf 8389107771) (lf 59930565189677) (lf 109961363914776) (lf 8389107771)) (node (lf 1663051) (lf 1657386792662171728) (lf 136355548954736) (lf 1663051)))) (node (node (node (lf 148439304618014) (lf 6376005711) (lf 140754200363224) (lf 148439304618014)) (node (lf 1318945) (lf 190221820444698) (lf 3227925) (lf 1318945)) (node (lf 401455) (lf 15839568068) (lf 3506535) (lf 401455)) (node (lf 140200551866527) (lf 139104396091621) (lf 1835104) (lf 140200551866527))) (node (node (lf 1677910035) (lf 16040845519) (lf 210015244632126) (lf 1677910035)) (node (lf 6778429477) (lf 794719) (lf 3375413) (lf 6778429477)) (node (lf 1507509) (lf 136905372803303) (lf 3391859) (lf 1507509)) (node (lf 1459208065542299714) (lf 69826572574799) (lf 126457259802696) (lf 1459208065542299714))) (node (node (lf 3959644179) (lf 1080978823360118984) (lf 141304224686305) (lf 3959644179)) (node (lf 12550791339) (lf 1843297) (lf 3408201) (lf 12550791339)) (node (lf 1531963) (lf 131407546245323) (lf 3473789) (lf 1531963)) (node (lf 1646665) (lf 132507192058031) (lf 136354743648356) (lf 1646665))) (node (node (lf 990879889489084564) (lf 66526963769369) (lf 3547567) (lf 990879889489084564)) (node (lf 1433647) (lf 7181475939) (lf 3391835) (lf 1433647)) (node (lf 68723570860077) (lf 62129722662989) (lf 128653061865496) (lf 68723570860077)) (node (lf 12175328513094859710530) (lf 141303419363561) (lf 139654889193596) (lf 12175328513094859710530))))) (node (node (node (node (lf 1122313) (lf 6241755205) (lf 9445818464106941382832) (lf 1122313)) (node (lf 2080595991) (lf 16711885001) (lf 3244301) (lf 2080595991)) (node (lf 4228243499) (lf 1876069) (lf 3473761) (lf 4228243499)) (node (lf 8389107741) (lf 68726792429613) (lf 102266661453876) (lf 8389107741))) (node (node (lf 1812111379) (lf 6375989319) (lf 208915598770268) (lf 1812111379)) (node (lf 6509830173) (lf 8389369933) (lf 3244315) (lf 6509830173)) (node (lf 925745) (lf 1612349146651181126) (lf 3342701) (lf 925745)) (node (lf 1441185969646010400) (lf 139104127590605) (lf 2031736) (lf 1441185969646010400))) (node (node (lf 1294487) (lf 53331750395977) (lf 140754602934462) (lf 1294487)) (node (lf 15436464295) (lf 69825498701855) (lf 3277119) (lf 15436464295)) (node (lf 3825639449) (lf 136904835899593) (lf 3424633) (lf 3825639449)) (node (lf 1630279) (lf 69826438324303) (lf 139651399532616) (lf 1630279))) (node (node (lf 1946378261) (lf 188022394503190) (lf 3162371) (lf 1946378261)) (node (lf 3020251173) (lf 12986944728738600452128) (lf 3195211) (lf 3020251173)) (node (lf 104466155389082) (lf 129758144315562) (lf 3408255) (lf 104466155389082)) (node (lf 12101460473106039078920) (lf 140203773485231) (lf 136354877866086) (lf 12101460473106039078920)))) (node (node (node (lf 1638537) (lf 15906480331) (lf 25233924184) (lf 1638537)) (node (lf 12819112095) (lf 123709622395033) (lf 3162383) (lf 12819112095)) (node (lf 11879702699) (lf 1603340847750594596) (lf 3391845) (lf 11879702699)) (node (lf 4228341807) (lf 132507057873101) (lf 126455917625396) (lf 4228341807))) (node (node (lf 1220629) (lf 14027448519) (lf 140754468831452) (lf 1220629)) (node (lf 123705863938201) (lf 16980386013) (lf 3211559) (lf 123705863938201)) (node (lf 3959840787) (lf 130857454854310) (lf 3408241) (lf 3959840787)) (node (lf 5033730115) (lf 62129856929895) (lf 123157785346106) (lf 5033730115))) (node (node (lf 48930482233365) (lf 12396644407632502292552) (lf 141304359002353) (lf 48930482233365)) (node (lf 1333096279248764936) (lf 8523604047) (lf 3522881) (lf 1333096279248764936)) (node (lf 466969) (lf 1117024664621449416) (lf 3539321) (lf 466969)) (node (lf 6912811079) (lf 110620845065368920025317422) (lf 131956428636256) (lf 6912811079))) (node (node (lf 6241394717) (lf 8120967257) (lf 3227907) (lf 6241394717)) (node (lf 4094009381) (lf 141302345490649) (lf 3342673) (lf 4094009381)) (node (lf 4094124085) (lf 68727060930667) (lf 3539327) (lf 4094124085)) (node (lf 8560262138234951729288) (lf 1974385) (lf 136355146301546) (lf 8560262138234951729288)))) (node (node (node (lf 1679517) (lf 1695823) (lf 206716306915384) (lf 1679517)) (node (lf 12819095703) (lf 190221820592202) (lf 3293455) (lf 12819095703)) (node (lf 16040452267) (lf 129757943210180) (lf 3408231) (lf 16040452267)) (node (lf 8523341855) (lf 130307900350637) (lf 139650057355316) (lf 8523341855))) (node (node (lf 12147957909) (lf 16040714443) (lf 140754468831452) (lf 12147957909)) (node (lf 1392806) (lf 16980353229) (lf 3162411) (lf 1392806)) (node (lf 11363446580124630417428) (lf 132506789404901) (lf 3506545) (lf 11363446580124630417428)) (node (lf 1613893) (lf 69826572574823) (lf 139650460008506) (lf 1613893))) (node (node (lf 1269787) (lf 132506252353743) (lf 141304358904033) (lf 1269787)) (node (lf 12550774955) (lf 140202833862863) (lf 3227975) (lf 12550774955)) (node (lf 12416614552) (lf 13355938164705535475786) (lf 3391869) (lf 12416614552)) (node (lf 127007486189767) (lf 140203907735787) (lf 126459138850916) (lf 127007486189767))) (node (node (lf 14832345243) (lf 8120901657) (lf 3449251) (lf 14832345243)) (node (lf 11879686315) (lf 9445746397715736690848) (lf 3473751) (lf 11879686315)) (node (lf 33539064504365) (lf 68726792478797) (lf 123155503644696) (lf 33539064504365)) (node (lf 7181279307) (lf 1657386792662171696) (lf 138554572243056) (lf 7181279307)))) (node (node (node (lf 1433759) (lf 7449747535) (lf 140754200363192) (lf 1433759)) (node (lf 2214846489) (lf 1810525) (lf 3277077) (lf 2214846489)) (node (lf 7583703087) (lf 129757943210180) (lf 3359083) (lf 7583703087)) (node (lf 105015844126878) (lf 132507057823949) (lf 1867876) (lf 105015844126878))) (node (node (lf 2080579607) (lf 1712209) (lf 210015244501054) (lf 2080579607)) (node (lf 55528894341157) (lf 8523620447) (lf 3391797) (lf 55528894341157)) (node (lf 12349513876) (lf 132506789404873) (lf 3424627) (lf 12349513876)) (node (lf 1459221259950268482) (lf 69826572574767) (lf 128656283091016) (lf 1459221259950268482))) (node (node (lf 10404224882845128286226) (lf 1080987069898670284) (lf 141303956250849) (lf 10404224882845128286226)) (node (lf 129205167055019) (lf 53332690051161) (lf 3424585) (lf 129205167055019)) (node (lf 33539064487963) (lf 131407546245291) (lf 3506557) (lf 33539064487963)) (node (lf 44535120453701) (lf 140203907735759) (lf 138553766936676) (lf 44535120453701))) (node (node (lf 1302559) (lf 66526426767385) (lf 3383707) (lf 1302559)) (node (lf 3288719403) (lf 6778806339) (lf 3318163) (lf 3288719403)) (node (lf 4094074925) (lf 62129722662957) (lf 136349643374616) (lf 4094074925)) (node (lf 13826097355) (lf 132507192074449) (lf 13826097355) (lf 13826097355))))) (node (node (node (node (lf 4899151881) (lf 7315628109) (lf 811059) (lf 4899151881)) (node (lf 4228112411) (lf 14564270233) (lf 3260685) (lf 4228112411)) (node (lf 4228243495) (lf 59930162520101) (lf 3490145) (lf 4228243495)) (node (lf 68723570810925) (lf 110016382146554406048989228) (lf 109963242962996) (lf 68723570810925))) (node (node (lf 1812127763) (lf 7449731143) (lf 208915598770236) (lf 1812127763)) (node (lf 6509830169) (lf 8389369885) (lf 3178785) (lf 6509830169)) (node (lf 11879694508) (lf 1612349146651181094) (lf 3285391) (lf 11879694508)) (node (lf 1441185969377509408) (lf 139104127590573) (lf 2064508) (lf 1441185969377509408))) (node (node (lf 1253401) (lf 62127843418185) (lf 1153061708313116862) (lf 1253401)) (node (lf 3288653861) (lf 778319) (lf 3350935) (lf 3288653861)) (node (lf 8120639541) (lf 136905372803273) (lf 3449251) (lf 8120639541)) (node (lf 4899528771) (lf 69826438324271) (lf 125359358771296) (lf 4899528771))) (node (node (lf 4093878299) (lf 188022797156374) (lf 3187075) (lf 4093878299)) (node (lf 7315234859) (lf 12986944728738332016672) (lf 3342667) (lf 7315234859)) (node (lf 12752216234) (lf 130857655943338) (lf 3441023) (lf 12752216234)) (node (lf 119311039013063) (lf 140203773452495) (lf 138553901154406) (lf 119311039013063)))) (node (node (node (lf 368669) (lf 14832771277) (lf 25233924152) (lf 368669)) (node (lf 14966595743) (lf 136904298930329) (lf 3211535) (lf 14966595743)) (node (lf 11879702695) (lf 1603336999258325028) (lf 3424613) (lf 11879702695)) (node (lf 4228341791) (lf 132507057873069) (lf 128654940913716) (lf 4228341791))) (node (node (lf 29138736029715) (lf 14966989007) (lf 17181941996) (lf 29138736029715)) (node (lf 88521290514584) (lf 15101304989) (lf 3227943) (lf 88521290514584)) (node (lf 1482805) (lf 1071984270166769830) (lf 3441009) (lf 1482805)) (node (lf 5033746499) (lf 69826572574827) (lf 126456320278586) (lf 5033746499))) (node (node (lf 101715631349897) (lf 12396716465226540220488) (lf 141304359002337) (lf 101715631349897)) (node (lf 58827831877675) (lf 8523603999) (lf 3178821) (lf 58827831877675)) (node (lf 8120639513) (lf 1925227) (lf 3187075) (lf 8120639513)) (node (lf 6912794691) (lf 110621361578709332567638062) (lf 136354475212896) (lf 6912794691))) (node (node (lf 6241361941) (lf 6510288921) (lf 3326211) (lf 6241361941)) (node (lf 7315234853) (lf 9445746397716005191888) (lf 3359063) (lf 7315234853)) (node (lf 4094124077) (lf 62129722712109) (lf 98966247473176) (lf 4094124077)) (node (lf 8560262142083443769480) (lf 62129856946257) (lf 138554169589866) (lf 8560262142083443769480)))) (node (node (node (lf 13691617436) (lf 5436465227) (lf 141303956185273) (lf 13691617436)) (node (lf 14966579351) (lf 190221820592154) (lf 3326223) (lf 14966579351)) (node (lf 12819226791) (lf 15839592677) (lf 3424615) (lf 12819226791)) (node (lf 11732696719070832476190) (lf 139104127639757) (lf 1523770) (lf 11732696719070832476190))) (node (node (lf 12147990677) (lf 14966972615) (lf 2089087) (lf 12147990677)) (node (lf 3557138469) (lf 16980353181) (lf 3309867) (lf 3557138469)) (node (lf 11363464596172608667668) (lf 136904835916005) (lf 3539313) (lf 11363464596172608667668)) (node (lf 55530236715075) (lf 62129856897103) (lf 123158724870216) (lf 55530236715075))) (node (node (lf 1946378259) (lf 132506252353737) (lf 141304224751857) (lf 1946378259)) (node (lf 15772000427) (lf 140202833862815) (lf 3342663) (lf 15772000427)) (node (lf 16644513972) (lf 13355938164705535475754) (lf 3416479) (lf 16644513972)) (node (lf 13826064583) (lf 140203907735783) (lf 128658162139236) (lf 13826064583))) (node (node (lf 10805813397) (lf 66526963769417) (lf 3482023) (lf 10805813397)) (node (lf 15906218155) (lf 9445746396616225063072) (lf 3490135) (lf 15906218155)) (node (lf 33539064504349) (lf 68726792478765) (lf 125354526933016) (lf 33539064504349)) (node (lf 7181295691) (lf 1657386792661942320) (lf 139654083887216) (lf 7181295691)))) (node (node (node (lf 1695903) (lf 5302214727) (lf 140754200232120) (lf 1695903)) (node (lf 6509830175) (lf 6510321741) (lf 3277079) (lf 6509830175)) (node (lf 401453) (lf 1892455) (lf 3391851) (lf 401453)) (node (lf 139650795946142) (lf 132507057823917) (lf 1884262) (lf 139650795946142))) (node (node (lf 2080563219) (lf 53331750412361) (lf 140203773386943) (lf 2080563219)) (node (lf 1368103) (lf 6510338079) (lf 3424565) (lf 1368103)) (node (lf 1482900) (lf 136904835915977) (lf 3252619) (lf 1482900)) (node (lf 15369576645) (lf 69826438324327) (lf 131954818023496) (lf 15369576645))) (node (node (lf 10604478619) (lf 120960776175764) (lf 1157564759124410592) (lf 10604478619)) (node (lf 15772115115) (lf 53332690051153) (lf 3457353) (lf 15772115115)) (node (lf 11584834534455804051498) (lf 130857723322570) (lf 3539325) (lf 11584834534455804051498)) (node (lf 48933703852101) (lf 140203907735727) (lf 139653278580836) (lf 48933703852101))) (node (node (lf 2214846487) (lf 15101272265) (lf 3178761) (lf 2214846487)) (node (lf 3288719399) (lf 7181492323) (lf 3375457) (lf 3288719399)) (node (lf 4094074909) (lf 68727060930637) (lf 138548666662936) (lf 4094074909)) (node (lf 5167996997) (lf 141303419347153) (lf 5167996997) (lf 5167996997))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x47e0a4840e81e70cec20e40cf817205bc08f80cf01e5016e02d86188e5318442174725897a142226bc33f083502162618085052d1296392805c810b098c042805d08da1292031c07f004e018c02e40f386e603ca10fc2f90007087c0e9800309ad1c9e17c84f68e4b128c304450982da1422391c2c90576174a390c2a10b9d1c7e124824309051c760a885708e3716841b8859c85cb029c172461f8542172a2b1c5970aaf064421e4551875a0d5229ec53d0bd60dc42ec454f8496001c0f145478c3e172a29fc14d0ae114f61b683790bad14ee15085c68a731674299858283d30cb419981e9069914ce05d862c8a4f0a14290c33f084114260948143017604c227ec285068a108227dc0a7029a06a2263c0b90c51004626380108007131c001401b89fa006a237c52708dd11b629f846c893714fc24d44f98aa21482272c55109c912d62a784b48813151c20444f78aae14ea261c55709f512e62ab84c2890f158c24344958ac613e2245c50909ed03ce29980f2881314f420444878a721022079c4b901e5006e24a801a8023122c0084485890a0042237c4870021000e237800288db11b400146fb85f21bea07ec3ad092d038e07180fc8e33029c0a281a48e2f07741f9438f871e104238ac0bf038a0cc22aac131097f151c25f451f8aae147a1c7c5550a850e361c6838f002d1236246801a85570aac0c4c18908511c4e162843c80df01bc0994489802213f4244471185920982387c36d084d1b1e12586c70d391c3632384f0898b131400d446988d2000a385c2a1084915562ab8555084d1c261df84388e0f037c0b34705838a1c12320c64108191c1611e81ea8d8b0fcc289c6c50a251c0e1fa84270cd7191c296439f873e19aa269c54f09a51c0617c83b5064d1bfe169843c8a2f145c2a385670875123e15b848e85630ac415980168dfb0b04173821904c11bee2078641065114ee29d84088df30f7c0cc84428def04a42cb449f8176127c35b46af85f20bec2f0448d8a9e123224fc4c10261124e20486af04c1010600d80410926149c24f46f588961102379c45108351bc61b884248ddf04941fc46ed86d20c6a375c0df02d11ba61f084408a1f151c28745198a3215a226ec54709b9191632284388d6b09ac35a46498c921052373c5570aaa1a32354c6a9082914c629985308dcb0d0c1d146e387361332370c19108751b7e1b586a08dbb0ed40e6867b8cf610e2248c4910035181e303840c8db7073413246d98d9e1b5e324840c8dab0cd418a46d3839a1b4613084f50a3314cc28c832488eb11d420a45078a12141a367c36d08491b3636482e28d9705e421446c989de13fa363c3f30ac31584362c5630a551b0e34084288d83181c20746bf85c610a432385008d7b0eb417f83248d77092c13b82e088f311e428346b98756110a2a2c27b0a8900d60ab803502b11ade05d8628818f031c1fa46b584960b82359c5670d63151c28b44798d3611e429a46af89e2155c29d4545829e029c20882e308eb11d42a246ad817604da355c12501951aa627785408d4f04941fa46a5875e10e2343c68706191a8e2a1840c8d430bec18644cd889a10ba23dc47b09991a7e1df83248d3b0b0c21c46058c0a143a34dc24b07f11a660dc830a8d2f06dc0e381e08d2b116c216469386d210ca348c2fb06d60c2a234c55108d1185e05284838906006a255c0110c2e12aa30ac1cd04960fcc29585630c29120624080108c0f181c2a244738a86119e23985550c19119623384648d1f0734130468d830210a21e6c01b079a125427e85288d1710c421782b707411a261ed84048d0f187420644df8a66137a342c1bf04bd1a0e0a9841e8d03190c2a9467f87aa188233ec1810c7919ee319826089e7151c27944ef8ac613ba33cc289084119de09280cc898b124c29384c48ceb0ab4218449785fe07341924471803611c424b467382f20582338c24b05cd19be15d82968cdb0f2421c466b873a005a23ec56108fa150420744b18a8e12c21d1c1bf06290e861d083a28cd3181425f4667876a0be4192466587ce1102331c117004511d623a85028cc30cec20d465f899212f62ab84bc8a1b155c28643a38746005a32ec1bf0631196e23a85448943153c25046598a8a151c2654657887a08a421d44a38aa2128a32ac261044e10e2259c173085111de23b84b28ca70ab422784308ca310bc15a82b70c9f0e9c00b464d87ae110a325c4290c93150c323c5570aa9130628884c08c8b1504321c5630ac1190631585408c7f15142a3852e8c7b0a84214463b89be14cc2a444af8a7e12ba31cc3370835138623c84e08c6f0a1420d463583a2098411483248c6713cc2a3856689ab14fc26a4631858e0744130462f88ba106a316c12902f204c2315c5630a2518a617c830c827b00d40a9813c8c4f114c147841e81fb03f406844e389c6153c267462586320c5c109839f002d188e06f83668a3b158c28e462188a2110230fc3ad0b91187628685570a85186e29985188c17182c001451188ee1442247c2b5002d120e247846b802211ac241446588ca000a30cc0030022119430bc54f0901185628983248c2710cc308c399072e005a307c3790c1b0604213460b803611a42a8848e8c13123c00d4607884a181623a85588c0709b413885b68c0309c42cc45ff828204ec2fec1470b05) (q (ReplayFast.packedGroup 6 0xd409f407582d2059c04980748f730aec34746db84e21b6a186c2fb061905160a2876a841f0bcc17a820f04b51ca6135868e856f10c415b87288f6f08cc0fe43ff87d21122178c2f307fe0bc23dac33506591ece00f8021033d08ae16a83dd0881082611582088dc3096c17740f581ea049a340c6e10d021e522abc7950d02155a36ac643092a10f421c82950216088c1e644a585f20c2a06ec0dd02cd0f8e1f1844086e704641f5433986e60ce224fc3ad09490e760a1849e858309ac160423f873a1b5210fc26b047d000e0d78002836706cc10f469f85fe1a7a3d8c3bf08751ebe1f0833281d306b40744617813e185a3d6c179084d1eae19b84208f5309b43bb47a781be0d8210bc181042e1e962ac84268f47060c213468785f60dac34341c38386097a184c007029a029c092824b05ce140c28284b109ba14c406681e506121a6a3d0c0eb01e206a23cfc2f9064d1e7615086f08f370df4240479985921a3a044c43d0112098a091c47b0351047608e81228f2f060c1c0838e845300f41698262844f08a4113465589de190c32a4677800e053433b460786f2181a3cac173084d1e4e09281a8894b0bfc2524641869a0caa1b8c2710c8203f2186c3710619144614a83510871093e275824e83df0de418585110ab61092029c04500a507660ec81ee8f2305cc2cb46d389de098234cc1530015129613986d2810f0a6c14a808700d2129232cc3830d31195e32c8410820710ec32b8775020618223c7c0110a4a0e1a183c30702011a46207861d0d211e3601b805e84cf07c413381ec8247048c241478b8426070a327c64f0a911e2616484388417082c0fe478789ee150c209407580ea017a3c2c037027d10b6227842c8857060421540c9818203241934619817218623c1c3470516106a28cc5190c591e061f08442898b0b243524197898a065a24fc16d0252127a3bfc1b705fa0c3a3bec2c904c51dee1408453083d1de6164843c8eef0aec13147758102020c21e4773824a06043814771820e03fc0d1476f87120c6a330c45d0cc11db6092875184960fda3a2c28900a10896112832489931b9c264472f8232067a38bc18103451c0605b86188d6b104432c81a485a30b440e4826085830b043a846a1878a123233dc3830e8a0814212463f830e1cba296c40f090e1502274c2d10cf50e5615d86b482a305442084339817a1a8216fc3950726005a133c22d03b109361c483168437095c0f7421987e618fc20742178302050c05d81b880330de409285650ad2191c298801907f1080e35380a18a1a14b2013c185014206a200cc379084e060c0c28173084a09341018019042e086410e821b09021a9c250852f0a5a13cc261829b00ba009c133424d884e10940c2818304060ce20dcc50f097e06861868101880e04c2076c08f015d03a60ff81ba818f061c1c2842681170de417c83b5018e10ec04583250a2a1ac4323852f084e06841fa408b876a031c21d810108720be41bc808b0a5e14b428786470c520c2c2128427040a01c4076850a81170ed40638439044a03a421d810101160be41bc83f3091a13a40dc830b0a22156c212820305be09320dcc22504020b0c12640c7876a159c2b4850f0d6214c406340e9876a0be41bc80e90872159c2b4850f0a621c5c18540e981d20ed417c83790a5e14b4295850f0c8e190c314830b084a109c21d80ed037201c4080850b88d61db2074c3b505f20de41f983f5048e0774185850b0a22190c2ad843b084a109c080876d00e203a42354101876a0de408381010e02144e28983f48edb089404586088ed700bc09581328ed30b3433643d387a60cb236ac1c10da91d9e22d843081cb0394069467b8776072433d47658aa6125414a475f85921d7a3b1c23303ad0ace15984308ebf168c0a1875e8dbf02ec36f464f8a620fca1d2c3a50c9d1d8617f84f68673093400884ec863306fc19c83188ebf06443af873508791d7e0b687388ebb04841fc472f8702109a063c70106f2031c31440cb82060424065471981de109a365c14d014e069a290c5210b0519a61a2865c8a43046c2d441c7838e098208dc11b0b35146633486ca893319a409941cb8792072c28c866c85230a44290411b8e321d542b385650ada12fc23d811a82eb05b4397411b897204a40c8816d028606940d1813302c2057c0ba80a5023600940188499096a119418180d28e331d542b6847b0e311d6615187588e3306440b687188eb709ac12586b500da0b9a3acc059052d1d5e00381e08eab0af42ab406f825201ba0bbc391086501be0bb806e898f081c235417b87220c6a073c17b084e039c0af4259870a131a104c20904b108fe11f81c903c51d4e2ae850705c51d4611f82e68cab0b4432a4227844e09823a7c2fb0b1d1d3617e84688e630a4439840c982060424064474b836a0c6a3a4c5d9075e175a0f2c00703c91d1e1bd824907e51d1605d83108e870f4c1954175825205d23a0c335062d1cee19a873a86070c0c27b473f8182182a322c645081d091614f82448e7b17f42074245848a0b8239dc39b062d1ce609281a282eb05d405b81308187030c06544d389a6133a27dc12509f51cb619b83410e5a092c2f14737836a0c6239ac47b0ad91cce1a083168e630d1420d472f824a050c0d1472d866e0d142dd472b8472075a20ec1250d35) (ReplayFast.packedGroup 6 0x3dc378407580ea0354247474b885e10c403a80f7091d1bc63de81668dbb0de438541e58e960792345c0a704f20ba2325c377030e109a2a7c00709d90c9e203812b08da1cfc24883cb064d12ce35486da837306e421744358592021c13081af03f510160a380ea88030b2436e428b88ae1a2a10dc28b068e086a1e0c033015a01421b7c36f0eb90bd617782f500f202ba0fbc1f707820d52197c64b081d019e052806703510c8e2ff882e847b167c2d483b50d39052e0a5854e845f04941258007014e0ba428185050962137429886ab03c60c8c3a841e784d60b0c36e410f8f22166c3cd810f0572207c2d4410f8f3604ec0a98435067608bc2c084510de60f5c13481e70ab21574279850704c20b840e2823d065e03e4087840483cf04ec0a9879b0b020f5c19d86f308a208fc2bb84350de21c2c2bd83690cfe1d0c20081e7100508be137879b086a1e4419d80a705c6140432384b30b52165c22883d70fea08bc221479b8f2208fc1bd859d0f3604ec0a984350ae2029c13782e30a0213fc32386430de2188621e8563100e1682117c62101f2066c11782d8886b0a7421a85a705421e6e3c8859a886b115c21a878507411e4619d845d0502106a397c7910b4d11fe0b4816701261cba1ccc7f70b2d08fe19d847f047e005e3c2801686f70af42cd42b186f61e6a0dcc43107320ac20a5c4d909de1ee209ac0bb06f206e2051c2a3014500be0a5812b005e04d2118c23104760bd2264c181024a13240d1482f84ee1052416c271081920ae1d987e890530fa42204827866a0caa351c4f70d4519260a386490d190286050869a8983167426085828c3b092c0e4869b0c3a0b9a412c5cb0b8e1b7c2c44823801607c221fc8210b4908161bc85a6822b045421f81668403081410082e086c70da41b1461d813e0472252c40d0c3a129206dc02301b61f4c0b346638cc61eba410c71d0821193e1b5864f081916462c485910d36161a260c50909821b7a079c45101e5207e1eb8620903b156c29886ef0bc510762ad85990a6210723f1c6c905cd1b1613581cd04961f8a2c2c7950856161230ac6150bd61b142d1481b86d20f6240cc5a30b42205e1d6859e8c6f0d1431b454f84de153a40ac4590835204e2e185d1061215fa408c1530521203e0cc87be87ff06641ff480d8cd61bba361c6c308711d261b48740846f08dc11d832a8bbf1d242ef4233846a08cc195462782a6189a405c08d05e90d5e17f8356834b1dd40d247f98b521e7c2cf47f38fe6167a359c6b30d3d1fc62ce85a106d6168a24cc49908510fae1f587f088ff004c31240b7839e1fe2004c47f0902002405b80cc8a9f07342a746b783361112101c47b034d028e05182e281930ed4101837d06f604940a182f90a1e12c4358830f0192199c0e881ab0376133c268848d08ca00440ca812b02fe197a101c2030d6d1b161d6824b0d8a03f2404c43d100f062c3834753814e1d4a12ec21104b918a61be80bd0c510c2613c83088aa30fb42a8480587c2114c22082d50886026433183330046044c1b387cb041a1eda1e1c2ff0785154618f85508fc304a43f047b984d61ee2401c23703ad20061db86088fff0b0c38447fd804a034a3f1c6d30a560fda3cfc59d0fc6169a2a8c7dd075a17c21d3c3a706350fae2e580a70af5007600f801d07d514ce17f8550899b0e2c2664149829214ca302c3a1086916ce2d985dc81ff186c29883b90f3e03fc1fa41d187920744192425984b218143d1447388e6103a3d1c3850f45030606083cb0f3d1fee154838308491fe618083248ddb191c37687ac89db11c427687f882bf05e4094815e8ff307840f1820104a11c36386868c81bb1f2c06e44af892212bc06147f7832216a2352c5a10d4a168a3fac4510df11fce21c83bf0b411fc63c985ea82d7037c0b547ef875e168a3f6c2710b751fae0b981810b0916d629085b48fbf09d43ef47e986da0fd23f3c5210b2d048e09281230a99034e0b18161020a034a1b8c5990b46167c1b885a08fcb1664347859e8fc7022c2d147e182f2058a37bc6f70b051f7e13885728f9f1f3c2c147dd8fba0ed41d785e08fbb178c1df85ea8fb70f541b047d98b420db42d147d786da0eb43b947d5823211021e3c14f078d0f6608c83d88d671acc3d84513824a0eb41b68512898f131c2e147cf828e16922d9c5b30a12164a381c5970b4205cc09283ad06da1c0a29ec53d0f9e17723e9c1990fa3066c01147cf8bde0dac2fa47cd8e3a103a3e5c11902260d82301c6030b8209ac2e747c98042007c0ce4673825219ca3e3c2ff064d17de39a87c08b7f178c0e685be893f17142fb85f10bd2127c2c046af8d5e175c17f85d48d8f0ebc3634717881a1692201c117033d0246048804487870304086c3c3064d03d6201810d01e91a8615d826d04c1016e14e869280b3016402d46578f76169a265c6df06d6080a263c57f0bea153c2e843db894201721ecc1110805049e1ec83db004503e6202840101f2049a0b8c1710e3d0f1e13d86570f81040e1e386a081d7060426585590ace1c5c0d2860d0d1a03ac081806d098d197e0d1865f02611f160a7857a81db0bdc07682ee8f870a141a386f28f830494365472b88b219d2198c32d0e560cc2216c2ad085914b617f852c8f7f0fa422147bd82d2017e049805e8f77113434540358276))) (q (ReplayFast.packedGroup 6 0x131402780cf04760f7c1a4404f809e114c1ce404f819e013c08a823a809f1cac140845309ae1e0c20f81e3019e167410282110fa6066c3578253046208e417782f5009e0a742d181eb036a07bc2d3420588a60a0420f814109ae1e0c2ce820d0b4d078e2298444819f10ec10284530502107c0a084c50c4e06642cb859d0b3215c4003872b0b4e078c2d080d105f60d2413385a3063e08ec092835501f615642ad855f0a1e12c4067847b0cb2030c01384aa83c716742298281040a1cac2d386270ae210ec2cc8273000e13140cc859705b620141a4859f08820fb417c81cd0572124c13086d1025a13c427a850d09be196434b81e308d2087427582508877114c0cc839d8502131420f8783067e16740a0820d06d71cac2d3420d8b2e08340c5859f0b460b54381420d841a168c1aac3790f2908360b9855f08f61ce42d14205841a08142cf4267888e1f2405742058b3a08142298281083e05042628267041a066417c83490516169c2cb8487097614e2102c4530cea0a042628347041a16742d1858308a606642cb8205026a0e742f3426788a61bdc0ccc4430882066411d420d850219841068597100a168426085a28437114c3df823b08890836229836b101e08ea0fbc6a702bb15843c440d18b3a168417d842b0ae21c6c21d800b02aa03442cd80a7021e167c0fb8599068e1f0c14285a902ba143418581b504cd07de2cd827904b505762b287fe81b7191c38540d180161e44140857101a20d1c2cc80070b3e0b6c1f6815d0b52036c28a81f681b7108c3238425084e0a7439783930456083406d415d84e60734359819302b903463c8859f05020bec37985a9077e0964340821b0a2a186c28f856906aa0d5c38487b1020a034210dc3bf0d3e125c0e2821b0b3110ee2ce871b042e04ec2c1442b8b3a1c6c09e82170b050f962dc82170b0d0f6e165803d04c50ca60ca871282130ca40848324834b06540d240b1879602c20aec1cd0d3e1acc28d861b032a13842b487690a9d03c6279868e80d70aec15085430a82152c32384ef0a0e10a407884c304da098c035821309ee0a5c03f8029090205741ed4189854e06221e4c2710f0d0e4e22a86f906fb08ec220435d84d60a84386826085a70554079408985a60222112c66d0792089218ec2a508490a3e14788148627127c06a850483ab0cdc14281bf03da07c40ea825c81ab0534003873701a90b16147868283ef0f0c0fb4265868218ba12ec1bf04ba0c7212dc2a1044108be36487b884430aec36687b883ef09cc0e684db09e20994318803d09d9068616185590ace0aac3b4816b0566120a0bec37d02fa02f40d0416b832a1bfa0b2c3bd0163064c21d409b858a1dd417140958896110a00ec28b003902460a184c8811f09c4259408d85fe07da03dc2770ce101e61f0835e80e70534117407180660abc3424039872200e41b4838900e2169c2d185a90b06167c1da877280a31634396881d0855011635b8022808719ac34d40398cd20e241c882df00e2096c0218033001a0da4028839300720244022807300f6156414e85850b4d01160488045012a05aa039c4f30b32166c135877680a30e241c882df00e2096c02182890b4600cc1b4809b00f201cc12f83130842050437585a70fd6109c2af847b0f25010e1b485a7008601440588073011a023c224835d02ca0f943f587a480a3169c30785a3001a166402887e509e213d432385310c1a08821c9c0330e890146134826b04e615d4019805084b701c416f83930712114c3bd82af050218dc0aa80ad04b5084622982d50336066410843e589e60bce2cd85990f72167a16ac453088a110c1f2823a80e31e1416f406b80d601c4109425b85e60bdc16a825a857f03ac0c0855481c7133c26884b5091a004407182bf0eb1184605282e68c1f0aec2cd4591850a135a1b5c4450cca20a43e840a1824a0dac05086de88631944218456f8eda16f2062c117018904d60a1860f030204d42ac40af815e083e046820e831f05340a1856e815f083c0c780ae8b1717d42bf85d1093e170a2c0c5c70b960dac2e6438b87160d822bec74f0b150b3e22180990881088609283ed0b21034611080d1096e0b3c00d418f841e005403c86e082e30ab434a416f831a063c0b781708a231cd4365447988f2127a16bc44f03b108ee16a82d6803b112c2228443003a08ec16c44c588a6106a1fdc3890e650b5e16b8022841b0ff41fd82f7011e0bba0f2c36106ce08340fe40bf817e1aaa0cfc2bb04c105a6377836903c9024e0b481670126067a24fc24b0d15115e15087650e1510be18084f68457115411544198fbe15f413985c0880716041d7857a86b708343db835a87c70ebc2f9435b86b60caa198c5410c86150c2618510856710e4085843c842709b4171421180460b541f141d9885e0acc1d240d588ee137c355871503c101d616484c50c4100861f881a8802f1f24221823b0889004e03a843300261e141d24013802601d4219802101aa02cc0ec80170e9604f41098211001604ec20b81f083b31d2c219836908ae112c22c813d03b21c8c09d84170662127c357859f0fba166430a859a83b318441cb8037038503563a58419027500863a580750866115c225845902ce04ec0b480930d32105c20c847f033e100c010825d065a07643c6878b04bd004e03a84330026) (q (ReplayFast.packedGroup 6 0x143c25f86b10c861dfc098822502d60c9a0c8c23303ad03160628706804b0094032805c831b1a342c1413f82d60acc30441018e0e1ecc0f240f982aa149a06bc2bb0b9900fe206854b0a0e152425280ff040206ec01f84ce812b0ad424780d7012903a6136859a81c7060409b8101005a0c3c0da81ea80bf0eb429983570e8e0fd407180e880b30cf41eb805901f100de09f803700bd03c6161826b01e206820bcc181014e15642a9855d097e13cc32185070ed6071c15983290582182a0bac7e30e5105ce26184f081cf06b40ff81e301cd05861178394803b005c00f801d08960a2c0b08373059d058e07e85a281ef166c2ce85a30ae2183c18485988087010c06f80f70751058616c80230faa11120afc25f074e123a0a4c28104c9051e1eb882682471aec13b847482230f6c0a780a7023a069c0b781a8807f123401f846481cf07fc0de40e580560f8c2f640b581be02d206ec37706ea1202061c2bb0b9d024e06e809280df17fc0b9406987aa0e2a02cc33d0d120444326404d86ce0d6c1b0404b875a0862022c45507261be41ee804480630da418b4011897a191c034815f02f210a403787ad040e18b407780110a4a00c40a380e7070d00c63238179085212f4034815f00de04a43d682070c5a03bc24484b708de127409984b90e1e00c402c804b009a048c207405982f204a40b087e1020a0392025c6470f5a12f4034815f0c5a03bc0bc84290252081c27b805902f212f4323806902be1eb431680ef085201bc25c8129040e11bc24e8489096e04cc38780310822153423d854908ee11ac2568301024a05d40d4818d0096030a0a3c64702f21eb4214820702f204a427b8377029101a603485a481a701a4323817908521c840a3853b025e17f40bc86470c7a10a415387ad040e12e425e81290c5a04cc0778489090a12dc24d84f70dda06d40df85b7081e152426f81490062034c13e800702c601620a4c4b906060d4c0a44163836207820afc12f0bf9052602c8162828f01a425e864702f210a40a4872081cf12f40bc8129028e0c1c27b406980d216a400f86e70542166a034c7250c8e18343af83ed025212e40c880e70d1a081c33980690912148c1c3815f06a604a427b41eb83d61a320b9c173065d07ae14e825e83bf074c26981ba82bb090c1d8864e829b03041e581930a2d045e3d5823f02a9017e383805f0dd502561b08365046a07f2033c15d07ed010e0b3847f0126045c196403d88ba1e0a01cc03d0076182a015c02b003e010a015c0390b46025440c814d102200ac2c481350632171a015c14d0072168c21180951032149c18c8811028214f42ce81350576163c2be82a108ae07e409284250ab2156c2a9855f0a1e14c424a847b0dde0a5c1868249081200ac0338618829b00e42cd82a10b4600e42cd857104de168430785710ea61b3a090c4610b2100e601c80950b4e010c142809e812b0eac01c8819008602542d3859b0b320eac2d18819007209ac15d82a1072a140c2798261038a0caa04ac6f5012a026411b82d881730db43854043808616a204fc44b083502760b586330451015e09083810d3500e60218819067e16642d180390b520eac22582cf0dea0cdc00f82d900ae166c2d0859d0142160a02bc44b0026005a028c16d0cbd010e3f785a08073168c01c83370086007c0f68051075e16a2028c01f0bbe14f42f585ef0be204d409283bb077a163c02884250f460a9c1528483032a04f40b584030ada053404e820280a317ac00f85f10b7a15642ad85530a1e13cc2988643092a1bbc123805106160c4405c8057054e01ce0b5848280af0bf40b5848308e21824273874d03f6015c14c4051803e17c42de81df03ba1c42021c039066e14f40f680430bd617bc2eb85bd00a2172a021c039066e14f40f685a300e6010c2e885c7026a1622021c0430542027a021c1250086027e2ee85c30142164a021c3e500861b3a039c039066e07b41d9859b0a7a01cc2ee85c304961bbc29785350a6e04f425884dd0a0e11ec409857f0cee162c3e082dd01720a8c14f850b098d01ce1508125027a01cc23c85b9083a1b72039c5770ae6014636e824b101900e60f687dd03d6168c0f781f1040a007c2a380390bc20db4150812508f2014409e857880730eb430f80730af600e409e858e8073049434681810286156c2af853108f606a4052809f007101ce13c8072840b15442f441f183da0d220f7c5bb075a16f20f6c5a30b420cfc40b41eb8bce17d41d685ee83c7138c0fd4187830e1c6408040318ffa00c20ecc1bf068a0a140f881ed045a097208cc4370ef20b241cc88090d4904561dd82cd0c8903f63b68598815f0a842a2404584760112027c45b03b100e609285bd0ade1a6c1db83b906fe0e04241401f809e114c057828104ca168c16284c5068a18e400f859f0ca6169c3eb80fd0b0d007e2d0804f08a60a0426283450c72099410882d50072005c3e5801e815f013c14084c5068a114c31c8265022a084416a80390f921f2c11d80ae822b114c140804f0c72167c0278281098a0d142cc85a1009e0a04132811505ae169a08ac5a301fb144c07e40cf87722002027c04f019e0a04229811507ae0fa41f3821b003f08ec011801f041d0456067828108a6131408a84450232078c1ee83fd1016008a0f1c281098a013c1a441158502) (ReplayFast.packedGroup 6 0x2c2ce80270b4e0a2c2d1836b0b3610dc11e85670d6203042b6847b0ad6141c1bd80050ae200f414e848f01c200c43e084fb05ca004c0ca871f02fe160a01ec019004e169c14585a306d6166c21b823d0ad214c42cf83b50d261a9a013c2c90032167c005859d029a009c211879f000a11743c1859905b6022c17c857103960734139809d0da613642a74027801600642cf859d000a15c42cd8259029a029c30782a104de0be417186bf0a06140427f81850d62191c32181d10ff601ca005c0050032002c33485990ae209cc2cf85a7004e168c0a4859b014e096a013c0050032009c33485990ae209cc2d484010b3d009e01386690b31009e00585a7003e166c15083050032167c0028571000e09e430781cd0f7213c427a84c309be0a5410f875701ce073413c87b909e2191c17f86d106a21c2a005c0190b3e0014005857108460a2c1b585a30b36009c015c14b0b31009e211836b0516076200cc0270f220062013c005004e0fb4015803d0b4e112c2c8804301ed00ae01383ed008600aa018c5a9000a01442b8402b8056169c2d480270c1e166c00285710062004c028c3990bee158a018c02707da001407c80f68057009c1f6803c804f166c30785a30062168c14585a70542043c01585a9004e01f418f80d1069e1b542a9818c8057001416940278056014400cc0190b320dac00f85a90b46009c19b859d06f200142b88273000e049429f831f00ea07dc274809d0ace0ef425884ae804f00142b88273003e0dac2d481250a7e01d416485670aca15a42b684b109e6191c06a847b0cee1df40e3859d004e00ec30c8379063900661b5801f0b520b6c2d181db0cd2167400c807480a300ac2d18125000a15c42cd803d0b4e014419f8527050a027c0aa85a90026165c1cc85110ea901460158051000a03da028c02b0087168c002800b03aa0cdc00285710b36029c2cc827904960354282860f05cd00f62cd80050b4615c401e83370cba166413c82a1062500f6211859b0b4600142ce81d7011a0482015c00505160cec09385a70f2200c406883d30e8602cc08781550842149c30782690b3206441b1802a80631d041b48005022e1e4430783190b3209a411f802b851600140c785830b4e1e442cd857102aa183407981790b51001609e858300a200ac20b8289000a13f41a087ab0b46167c01e859b0062112c2d483b501fa14ac321823c8063168c2cc859b0496050c2d3818105421a342ad855f0a6211ec0b180570dde0084067837f014a11aa002c02b00a2167400285a7042e04d41c283830b46114422e833b068e16a42cd859f01e21662015c28900621082002c05105161674015812f0286168c092844b0176010c2d484590b3600142cc824b00ce0eac06f8100800b014420b859d01760a2c2d18125089616a422c859b02860a24148859f047a0be41da85670ad2143c25886b10a620c3c066866707ee06d4002870480a30a24341841b0b0601442cc83470e62168c2ce802b026a0adc2d3402b8b46168401584ca80a301742cd82890d06160c20d80510b4e0a2c2d18091066e167405082b70b41024614581db08620d22028c1db00ba166c14486830b06106c028859f012a0d042d181e70682168c2d482a10d1a02442ad818b0a621ae40b1409580a2167c0ed805d0b360a2420d86830b060d2421580950b5219fc15c81cd06b902562ce82890d06160c10b8383070a01442cf805d01e2166a028c2890d06160c028841a80bb0a24341858308360dac01e80518676168c19b81350b39010e2c1859707321bdc028403182a6160c02185a700ba168c09a859d051200c426285a902320c5c2b2836908cd00c60a985830086169c02e85a3026a16740c0859b054210a42ad85310cd2168c092859900621a6a021c28f0192010a032c0b306c1010e14782890516102c0a98583013e16a42ce806506f6010c144809f0b52102c0a98583051616740328095086501962d185a101ca132a021c1530512027c1cb806500861f9a064c289013e16a402e85a30b360c5c1b48391037616840df86c70b310196145842306d6166c210809f02a6160c2cf85a3024a16a41da86c50b3208f40fb856706d20e8c2ce80bb0191017614585a7051219e420d86f30282054c22e85a90b06166c1bd82a1031a15642a984bf0c861254032805d0176167202ec28b0b4e0fec2d087f30e8218941b480610302155c36183c500b901960c08519026e0a5c14a86c300ca088c02e41d78b32092c1bc880d0db902362ce80370ae1017e046805e806f007c2cd87c30b461b742af847b0ab614c41bc8423026a1a9c27d8583005600dc39741a383ea0a52067c3f1019e02060d180810351060e1f7821d084e12340c18480807b00f41b541bd8576084a0ddc3a50066057a0d0c343037e09fc12b88228137152c28385410c86026a09fc2f7015a181202ec68d0aa6125421e8195030204fc2518297004a1264095805c81270aa41ba8424807b167c0dd828108ba107c0a08093007a007c2d481810b3a166417c8259042e053405d82c903960e0c0d0868d054e120424681ad032a159c15f850f02561dfc23241bb803e024c21187f8836306042ac85670d1a109c0d682a701b9024e2cf801f029216a43af85970b460ed43eb87730b420da406f8092835b05ac3b4848c8343050c17c85590aa6)))) (q (q (ReplayFast.packedGroup 6 0x48c14e824b0c2209142a084ef0a9214c435086930c3901de17f8771021901c60d08071073e1b92034c06907d501d6135817480e706ac0ef4071850e01c2037c283078101ae3f6803480d31f140284005800a1f3a033c00501850196002841880bb0014301405b800a190202cc0050b9d015e002846280a300142f6404d800a055a024c0050be5010e002845e807b00142e04035800a1792015c0050bb50066002802b099a006401a83d500621694074840d0a861e9c01e4037839e00dc05b40418b0619f42cd403d897a16cc32387eb0c7a16b40698588805700ec00c80e9071a0da426685a7081a150c3238785005500de08483ce80330f5400c845508850066022801907aa11543e4859f0dd208ec08981e4803300142d2822b0fa6165c01a8455031608ac3e981b9003200f414e804104fe001429f825708aa0bdc076807702b2103c09c80368083095c22a828d05ee0bbc056823b071a0f6201ec06f0b4d00ee00285a4803300ec00c4039881e00442a14019800a0064023859d0b4a1cbc30085970b320be420986b5039a0f242a68039011e1bec041812d08f60b1c3b88040807700142ff85a4803314fc00284190b3a169439785970ae2166400c82f90d6a07342a480390792023c04180490df6137c163812d0d2e1cfa01cc5410b3213bc34740378a861bdc393859c806b00dc22a83d507120d7c01a80f504aa082c3b74037849a0d0c19a803701d210342a084ef05e500de1ea838906be00dc3728208806f0f541c4835f00761b9400285c10b9e07cc06180370bca1ca40b98038807700d41c483d5089a03d201cc005018617e43908294806f209c19a8190806b0e243ed4031800a00d2015c70b084e06042c4402788d6093a011c38906c21b941af820901e9007e0e38468803b049413d80a7078e13ec0b783f900b60ba200bc43302ce03642474015825611b2009c015050600cc0e1400b84ae115402c400784d2001c005828704fe0074001c60f0b36004c2d185a1000a169400185a70dae02e2001c5a30ae200142d284ef0eee00ec1ed86a10a3a076c2d08437029e208405385450a96153414e82a3053e141c23d86fd05ce047408881a708660da40cb83b3020a0d5c00183588027195c2cd80050b4a183c0578570801710dc13480050b4a166400582db050615c400983ed002e007427783db004613bc113801b0a520f440e6801e80470eac22a80fb06f9007e0a8863b0a9d005e005828304d2005c00ec5410033001421f40178016194c00980050b4a001c2d08599001618ac24b859f050615c40a785a708aa09a400285a507ae19340228017088202640ce838f05d6206a009c00b050615c42cc80070b4209a400285a50b46004c1b8840d0a8213bc1ed80050b4a169c134840d0a86191c38785490a621b6415382a50032005c176814f0e5e11243cb83ff033611ac0118215023a20ac304401986da0eac1f987e904820472009c6530017001c2d082690c1e166c009854109de1f942cc854b0a0e091400285a50a8213bc0e387770a86191c005859d05f61e7435185a700521eec2d186870eb61862005c599000a16942a084ef0d4207240e2854b0a0e1524298800b028e168a005c0050b4a166407e824b0eb601ec1d9836f00fe120a003c00b0b3a001c1ea838906c202cc3da859f000a169437285990032183c2cd801f0e51006622a844105d603d2003c00b0b3a09a400285a50b4600642cc801d06d20e4416f85a700c210342a185490a82191c298847709be13bc212870b054a166c14185710e3a001c1ed81690d4e032c0c1401d8016167400c8599000a1694134801d050615c438e84110a92137c013859f0696073418a81b50ead009e1f0807906c202cc199831b03821eda00ec00b0b3a006413480050b4a166c2cc860f003a007e245854b0645007600285a50d421f940e283e100ca0cca00cc0050b4a09a414381bf04fe1c742cd84150a86191c18d836907221c2c2d3400b84d200142d2800b0b4600642ff840f0a8615242a0854b0a9a143425e853109de141c23d801d050e09fc2b881590b36183c05387c107b6028c2a282e7053a10cc1b4813b0d4e160c085817d0e3d007600285a50016168c00c85ff081e150427783050b320d3400e859f003e0da421687b90b35007e00285a50bfe103c2a48531024a1a6c2cd844f056d00761f081e90166013200cc00b0b4600142d2830504d2169c3038379081a0a842a485410b3611dc26f84ef050609fc2b8871d0b32001c34b80190b3e0f8405f81e8803318c436d80ff0071005e0cc872e801709a400285a50016076c143827f0ae21c742cd860f082215042778777033e00ec3dd85430986191c2cd80050b4a169c150870b052a0e0c0d9806a80170f5400285a504d2002c2b882830b36183c009854109de1a843f281c50f5e02cc034836706c2169c0f9836908ad004e0028716801716641f680050b4a09a40238151052615242a082db08aa137c30d84ef07b6002c15c82c70dd2167c17c81cd0212153a005c4550fca09843c080450dd2071404c80170cc5001601385a9003e166c00985a70542002c00c859f0b3a00142b88037014e166413c82208027009c2d4844b00560a1420f8019000a112c0aa8013056e0072015c28b0b46009c2d4801f0b3600642cf8005005615c2013c0190b3e) (q (ReplayFast.packedGroup 6 0x153415282a70c8e12f430d84ef08f618c434782cb001e1244304801b091a11ac29480dd030e0092007c18100ee04240c3878e80070fb40c080030b7601ac2088649071e15041538029003a0372001c2db060a0fb40078065008e000c207400f8822150432d8643016206c400740038a8615042a686470c8611ec0c4868d0c1a05ac05881ad054a129c001848080670abc312402d806600b401ec2710d521e6201bc00100e200d2013c0650e920e3a007c00f0a85000601d859b000200d418c8027005e16542e282a104ee1922013c01f00020c7c1f682a101d2104404d8543004e036a011c0dd063a1202000c03b0b52166c01a840f000215043218023003e150432187f30b42167c2a186470126150432185490c360bfc1df87b1064a160c3e382ab0c96041c285402380460eac34e4035800e00ea000c001008500ce00085e6805f00042fd402d8002170a007c6470d1a18341038011098612f42a0854d0cb6190c277847b080a1da40b580b10c12123427284f9094e0e1c00787a101de02a401782750869001e003859c804b13dc31a80370029001e00f80250b06103c2a1850d0c8e12f405d800701c500ae1bf82a50d81004e0098598805313bc32182c90f12195404482b30799009e2a082c906621b52012c0250b390076277864304e2022400e40258002160c01285fb042e00042fd840f0a86191c063850d0cf6062424284bd01760604071868d060e04c4150830f002a174c0db827f0b8900962c1802508e6007a00bc16b002d00962c1801f07060e1420785430a82196c32384bd09860044321818908d61204250818101d605ac0c98609059a191411186ad004a0a6a00fc0010b4d00763218013002f040c3c4401389de190c13887790f120224168810b0799000e05487a0800300ec000801f037e05ec0008031002617f400b85830006007c3718319037e03a420985430a92152c2a684bd0a62141c23d8597025205b4099802d02be0a1c034852d003900261f0836100f21d8c03e40038002007c0df817b000600cc00080170f76007c18c81db02b600c42c180130bfa10cc14e848f01c203a401484130a96141c2a084ef0a86130c15d804f0c620b8400485eb0346009a014c5e30013103c2a585070a8213bc2a484770a86130c092826d05761ddc02781bd0cde0b842a280630492128400440038002005c00f8031002617f407484130a82000c0df82870375007e00b80330f7600c42fe8599057601ec2d14017802e00ac01880130b6a004c08d8596802f16a401880010bfa007c019840f0a82190c1cd82bd002e00a401987ff0b4100a6014859e805700c42c1402980021cec00fc01300ae000601d859d000200c42fe8583081e150c25e85090b2d000601d8031003e004c00080e90bfa10442a184c30052031405a402987c2188c0f986eb00aa166c15d829a803f00ec00980e9006217f4208854109de00043dd80290a96141c2a1801f03b6056c2c1802b006a017c2ce40358d420aec28685d90bd6178c0278339039e1d840958465010a0a7c240402b8b3a03a42d1831f0bfa10442a084ef0d420aec2a5850703b601cc2d0402981d217f420885430a1a01fa00fc0010f7600c42c1801300ba00a400f802b00b20124033803d00ea00d41f0803f0ec6188a00fc029002600043dd80310bfa103c2a084ef0096166c15d801e8097173435081c50b7e00fe1f0805a8053004c02e80010f7600c42c18029007e00ac02c804900ce00f403a8034807f00a4357801300ba00043dd80310b0617f420785490a82186c277804b01060aec01f4029802600043dd80310b0600a401580590092014401e4029802600043dd80310bfa00a42dc85c7010e1762014c031002617f400087bb081e152c283854109de150c286831f00ba00a441282bb0d4201ec2de80738d22057403940298b9a035c0144087857601ea028c0a100a1012e2c0804a80ff20942e6405f8b421fc402f859e80eb092c3dc81cd05f2058403a84f10da20a7c28683b9076e18a430b403f881e152c283854109de150c35087a9009e13dc2df812b00f616ec31881cf00fe00fa027c0a5054606f2014c5a3003f01ec2cc4001806200042cb80130a4100062d480310026007c0ed815b0e4600ec2fe80e90822150c2a084c30c8613bc32a82b3087a10e4044871104c61824248800108d2135401481d3064213da000c001035e021a019c0130b35007e01880130fce16a401d80130e46017401885fd08221504321880900ba17f420885410caa190c2778089056618242c185a10b32167400f82fb0256121a00bc43d0316005a009c653055a024414180130066116c12b813e806700ec2d48031000a00cc027839908fa1de2027c031000a0b2423e8808806700c4002847d0119004e0098091009e0a0c156803304be1e2c34a40338066022a009c03b055a023c0bb808f01220ab40098612811f00c4002808f081d02461568767007616a43e685410c86024404787cc81231de41cc88070ef1023e2a08643011a16a200ec5e30b9216bc00e8578810716e43dc85d48097020c2e585b70b9a172435e81dd0095023616486a481170e840b840838b96171c34885cc80e70804039407f88ca0ac202fc40d0d0e12942a18549017a130c28f853101fe017a02bc057086101f605987ae80f709dc20a854b0a0e) (ReplayFast.packedGroup 3 0x643f5800f00e20042007c071001d0046208838f0a8615242a086470022186c27781890b5e16c42d580dd039a18c413083c305961232007c0390035000e00f873d0a86191c0204001806a000c19a831f00020fb418c804d001a003c0308624801f004c2d4400d8632003400740138076019441085430a82191c3218583003e004c32580170045003e00e80ab001d007619a828300a602b4312400f8632003414183350c4a003c04b806e803709c42d5400f866a1d0401982f0800700ec0008035006e003c00185950b1a00f42c3400f805a00ba001c30507da000c2f485c503020734138882d065e0e3c2a185490a82))) (q (ReplayFast.packedGroup 2 0x15242a682a1054e191c25e861b08f618fc306846b090a002c254800f085e04c40928701035202040a280a8801f101c00a81cf0649003600085a280170084067806d08d5000e08a802b09050006002803b0006003c00f8001006a002c02287eb004e00d4026800c801f007c0018001008a000c01a80010b06) (q (ReplayFast.packedGroup 1 0x243ec40038b5200340c085fd081e0cbc2a185410a9a0a9c323864308f618fc0d281650005001601d801f0b3e00342c18181000a047c015832f0a86) (ReplayFast.packedGroup 0 0x18803b0b06007c00180050bfa001c18c8001081e150c323860d06d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u43 := (R (R (R Z4067 u27 27) u91 91) u107 107)
  have u45 := (R (R (R Z4068 u27 27) u91 91) u109 109)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1918 6),Z2906,(R u1 Z16 1)⟩,⟨(R u7 Z694 7),(R u106 Z2261 106),Z3372,(R u7 Z694 7)⟩,⟨(R u7 Z1118 7),(R u57 Z2502 57),Z3759,(R u7 Z1118 7)⟩,⟨(R u32 Z1494 32),Z2768,Z4031,(R u32 Z1494 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1973 7),(R (R Z3102 u122 122) u123 123),(R u71 Z313 71)⟩,⟨(R u32 Z751 32),(R u45 Z2332 45),Z3441,(R u32 Z751 32)⟩,⟨(R u20 Z1176 20),Z2606,Z3811,(R u20 Z1176 20)⟩,⟨(R u32 Z1589 32),Z2793,(R (R Z4072 u27 27) u91 91),(R u32 Z1589 32)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z2017,(R (R Z3258 u123 123) u125 125),(R (R Z495 u3 3) u27 27)⟩,⟨(R u20 Z905 20),(R u43 Z2387 43),Z3568,(R u20 Z905 20)⟩,⟨Z1375,Z2684,Z3858,Z1375⟩,⟨(R u106 Z1736 106),Z2818,Z4110,(R u106 Z1736 106)⟩⟩,⟨⟨Z633,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R Z3314 u96 96),Z633⟩,⟨Z1057,(R Z2456 u64 64),Z3658,Z1057⟩,⟨(R Z1451 u61 61),(R (R Z2748 u113 113) u125 125),Z3880,(R Z1451 u61 61)⟩,⟨(R Z1823 u52 52),Z2843,Z4153,(R Z1823 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1935 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u7 Z703 7),(R u106 Z2265 106),Z3378,(R u7 Z703 7)⟩,⟨(R u7 Z1129 7),Z2560,Z3763,(R u7 Z1129 7)⟩,⟨Z1500,Z2780,Z4055,Z1500⟩⟩,⟨⟨(R u1 Z382 1),(R u7 Z1978 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z382 1)⟩,⟨(R Z761 u8 8),Z2343,Z3470,(R Z761 u8 8)⟩,⟨(R u57 Z1223 57),(R (R Z2618 u52 52) u59 59),Z3824,(R u57 Z1223 57)⟩,⟨(R (R u32 Z1613 32) u64 64),Z2802,(R (R Z4076 u27 27) u91 91),(R (R u32 Z1613 32) u64 64)⟩⟩,⟨⟨Z532,Z2025,(R (R Z3263 u123 123) u125 125),Z532⟩,⟨(R (R u20 Z973 20) u52 52),(R u45 (R u43 Z2394 43) 45),Z3615,(R (R u20 Z973 20) u52 52)⟩,⟨(R u20 Z1390 20),(R Z2696 u84 84),Z3862,(R u20 Z1390 20)⟩,⟨(R u43 Z1751 43),Z2823,Z4141,(R u43 Z1751 43)⟩⟩,⟨⟨(R u6 Z642 6),Z2223,Z3319,(R u6 Z642 6)⟩,⟨(R u6 Z1071 6),(R Z2461 u64 64),Z3689,(R u6 Z1071 6)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),Z2753,Z3884,(R (R (R Z1479 u89 89) u94 94) u125 125)⟩,⟨Z1833,Z2850,Z4157,Z1833⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1947 70),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z723 71),Z2269,Z3385,(R u71 Z723 71)⟩,⟨(R u71 Z1144 71),(R (R Z2567 u52 52) u58 58),Z3780,(R u71 Z1144 71)⟩,⟨(R u32 Z1538 32),Z2784,Z4059,(R u32 Z1538 32)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u71 Z1994 71),(R (R (R Z3207 u94 94) u122 122) u125 125),(R (R Z443 u2 2) u42 42)⟩,⟨(R (R Z790 u72 72) u96 96),Z2369,Z3510,(R (R Z790 u72 72) u96 96)⟩,⟨(R Z1291 u58 58),(R (R Z2644 u113 113) u123 123),Z3829,(R Z1291 u58 58)⟩,⟨(R u1 Z1656 1),Z2809,Z4085,(R u1 Z1656 1)⟩⟩,⟨⟨Z575,(R Z2035 u8 8),Z3295,Z575⟩,⟨(R (R Z1025 u5 5) u17 17),(R u43 Z2399 43),Z3641,(R (R Z1025 u5 5) u17 17)⟩,⟨(R u20 Z1395 20),Z2703,Z3868,(R u20 Z1395 20)⟩,⟨(R u43 Z1763 43),Z2831,Z4145,(R u43 Z1763 43)⟩⟩,⟨⟨(R u6 Z653 6),(R u43 Z2231 43),Z3328,(R u6 Z653 6)⟩,⟨(R u6 Z1077 6),Z2483,Z3718,(R u6 Z1077 6)⟩,⟨(R u32 Z1484 32),Z2758,(R (R Z4017 u27 27) u91 91),(R u32 Z1484 32)⟩,⟨Z1851,Z2863,Z4161,Z1851⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u7 Z1965 7),Z3097,(R u7 Z296 7)⟩,⟨(R u71 Z732 71),(R (R u45 (R Z2301 u41 41) 45) u61 61),Z3412,(R u71 Z732 71)⟩,⟨(R u71 Z1156 71),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3789,(R u71 Z1156 71)⟩,⟨Z1575,Z2788,(R (R Z4065 u27 27) u91 91),Z1575⟩⟩,⟨⟨Z474,(R u71 Z2003 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z474⟩,⟨(R u20 Z858 20),Z2382,Z3531,(R u20 Z858 20)⟩,⟨(R (R (R Z1316 u82 82) u89 89) u94 94),Z2676,Z3833,(R (R (R Z1316 u82 82) u89 89) u94 94)⟩,⟨Z1705,Z2813,Z4106,Z1705⟩⟩,⟨⟨(R u45 Z590 45),(R Z2059 u72 72),Z3302,(R u45 Z590 45)⟩,⟨Z1039,(R (R Z2430 u107 107) u109 109),Z3652,Z1039⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R Z2724 u61 61),Z3876,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩,⟨(R (R (R Z1798 u67 67) u97 97) u107 107),Z2838,Z4149,(R (R (R Z1798 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u70 Z674 70),Z2241,Z3337,(R u70 Z674 70)⟩,⟨(R u70 Z1099 70),(R u57 Z2490 57),Z3733,(R u70 Z1099 70)⟩,⟨Z1488,Z2764,Z4026,Z1488⟩,⟨(R u45 Z1869 45),(R (R Z2885 u52 52) u64 64),Z4165,(R u45 Z1869 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u6 Z1920 6),Z2909,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,⟨(R u7 Z695 7),(R u106 Z2262 106),Z3373,(R u7 Z695 7)⟩,⟨(R u7 Z1120 7),(R u57 Z2505 57),Z3760,(R u7 Z1120 7)⟩,⟨(R u32 Z1496 32),Z2770,(R (R Z4048 u27 27) u91 91),(R u32 Z1496 32)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1974 7),Z3158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z752,(R u45 Z2333 45),Z3443,Z752⟩,⟨(R u32 Z1178 32),Z2613,Z3816,(R u32 Z1178 32)⟩,⟨(R (R u32 Z1609 32) u64 64),Z2794,(R (R Z4073 u27 27) u91 91),(R (R u32 Z1609 32) u64 64)⟩⟩,⟨⟨(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107),Z2019,(R (R Z3259 u123 123) u125 125),(R (R (R (R Z524 u67 67) u73 73) u91 91) u107 107)⟩,⟨(R (R (R Z924 u3 3) u17 17) u27 27),(R u43 Z2388 43),Z3591,(R (R (R Z924 u3 3) u17 17) u27 27)⟩,⟨(R u32 (R u20 Z1386 20) 32),Z2685,Z3859,(R u32 (R u20 Z1386 20) 32)⟩,⟨(R (R Z1742 u66 66) u97 97),Z2819,Z4111,(R (R Z1742 u66 66) u97 97)⟩⟩,⟨⟨(R u6 Z635 6),(R (R u43 (R Z2193 u41 41) 43) u59 59),(R Z3315 u96 96),(R u6 Z635 6)⟩,⟨(R u6 Z1060 6),(R Z2458 u64 64),Z3661,(R u6 Z1060 6)⟩,⟨(R Z1453 u61 61),(R Z2750 u125 125),Z3881,(R Z1453 u61 61)⟩,⟨(R Z1824 u52 52),Z2846,Z4154,(R Z1824 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u70 Z1938 70),Z3052,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u7 Z706 7),Z2266,Z3380,(R u7 Z706 7)⟩,⟨(R u7 Z1130 7),(R (R Z2562 u52 52) u58 58),Z3775,(R u7 Z1130 7)⟩,⟨Z1534,Z2781,Z4056,Z1534⟩⟩,⟨⟨(R u1 Z385 1),(R u71 Z1988 71),(R (R Z3184 u58 58) u64 64),(R u1 Z385 1)⟩,⟨Z772,Z2345,Z3498,Z772⟩,⟨(R u57 Z1226 57),(R (R Z2641 u113 113) u123 123),Z3826,(R u57 Z1226 57)⟩,⟨(R u1 Z1644 1),Z2806,Z4078,(R u1 Z1644 1)⟩⟩,⟨⟨Z538,Z2028,Z3291,Z538⟩,⟨(R (R u20 Z976 20) u52 52),(R u45 (R u43 Z2395 43) 45),Z3616,(R (R u20 Z976 20) u52 52)⟩,⟨Z1391,(R Z2698 u84 84),Z3863,Z1391⟩,⟨Z1752,Z2824,Z4142,Z1752⟩⟩,⟨⟨(R u6 Z647 6),(R u43 Z2228 43),Z3320,(R u6 Z647 6)⟩,⟨(R u6 Z1073 6),Z2466,Z3690,(R u6 Z1073 6)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2754,Z3885,(R (R Z1480 u89 89) u125 125)⟩,⟨Z1847,Z2855,Z4158,Z1847⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u70 Z1950 70),(R (R (R Z3076 u52 52) u58 58) u59 59),(R u70 Z277 70)⟩,⟨(R u71 Z726 71),(R Z2274 u107 107),Z3386,(R u71 Z726 71)⟩,⟨(R u71 Z1150 71),Z2579,Z3784,(R u71 Z1150 71)⟩,⟨(R u32 Z1543 32),Z2785,Z4061,(R u32 Z1543 32)⟩⟩,⟨⟨(R u106 Z460 106),(R u71 Z1997 71),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u106 Z460 106)⟩,⟨(R u81 (R u65 Z830 65) 81),Z2371,Z3512,(R u81 (R u65 Z830 65) 81)⟩,⟨(R Z1292 u58 58),(R (R Z2646 u113 113) u123 123),Z3830,(R Z1292 u58 58)⟩,⟨(R u1 Z1659 1),Z2810,Z4088,(R u1 Z1659 1)⟩⟩,⟨⟨Z578,Z2042,Z3296,Z578⟩,⟨(R (R Z1027 u5 5) u17 17),(R u43 Z2401 43),Z3642,(R (R Z1027 u5 5) u17 17)⟩,⟨Z1417,Z2707,Z3873,Z1417⟩,⟨(R Z1769 u3 3),Z2833,Z4146,(R Z1769 u3 3)⟩⟩,⟨⟨(R u70 Z661 70),(R u43 Z2232 43),Z3331,(R u70 Z661 70)⟩,⟨Z1079,Z2484,Z3719,Z1079⟩,⟨(R u32 Z1485 32),Z2760,Z4020,(R u32 Z1485 32)⟩,⟨Z1852,(R (R Z2880 u52 52) u64 64),Z4162,Z1852⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1967 7),(R (R Z3099 u122 122) u123 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z739,(R (R u45 (R Z2302 u41 41) 45) u61 61),Z3415,Z739⟩,⟨(R u32 (R u20 Z1168 20) 32),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3791,(R u32 (R u20 Z1168 20) 32)⟩,⟨Z1576,Z2790,(R (R Z4069 u27 27) u91 91),Z1576⟩⟩,⟨⟨(R u43 Z478 43),(R u71 Z2004 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u43 Z478 43)⟩,⟨(R u20 Z860 20),(R u45 (R u43 Z2383 43) 45),Z3563,(R u20 Z860 20)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2678,Z3835,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R (R Z1715 u2 2) u42 42),Z2814,Z4107,(R (R Z1715 u2 2) u42 42)⟩⟩,⟨⟨(R u45 Z599 45),(R Z2060 u72 72),Z3304,(R u45 Z599 45)⟩,⟨(R u81 Z1041 81),Z2435,Z3653,(R u81 Z1041 81)⟩,⟨Z1428,Z2729,Z3877,Z1428⟩,⟨Z1799,Z2839,Z4150,Z1799⟩⟩,⟨⟨(R Z682 u94 94),Z2242,Z3339,(R Z682 u94 94)⟩,⟨Z1110,(R u57 Z2493 57),Z3735,Z1110⟩,⟨Z1490,Z2765,Z4027,Z1490⟩,⟨(R Z1875 u5 5),Z2890,Z4167,(R Z1875 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u6 Z1923 6),Z2910,Z141⟩,⟨(R u7 Z697 7),(R u106 Z2263 106),Z3375,(R u7 Z697 7)⟩,⟨(R u7 Z1124 7),Z2541,Z3761,(R u7 Z1124 7)⟩,⟨(R u32 Z1497 32),Z2771,Z4049,(R u32 Z1497 32)⟩⟩,⟨⟨(R u1 Z373 1),(R u7 Z1976 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z373 1)⟩,⟨(R u32 Z755 32),(R u45 Z2337 45),Z3445,(R u32 Z755 32)⟩,⟨(R u32 (R u20 Z1181 20) 32),(R (R Z2615 u52 52) u59 59),Z3817,(R u32 (R u20 Z1181 20) 32)⟩,⟨(R (R u32 Z1610 32) u64 64),Z2796,(R (R Z4074 u27 27) u91 91),(R (R u32 Z1610 32) u64 64)⟩⟩,⟨⟨(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107),Z2022,(R (R Z3260 u123 123) u125 125),(R (R (R (R Z526 u67 67) u73 73) u91 91) u107 107)⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2392,Z3610,(R (R (R Z949 u67 67) u84 84) u91 91)⟩,⟨(R u32 Z1387 32),Z2687,Z3860,(R u32 Z1387 32)⟩,⟨Z1746,Z2820,Z4112,Z1746⟩⟩,⟨⟨(R u6 Z638 6),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3317,(R u6 Z638 6)⟩,⟨(R u6 Z1063 6),(R Z2459 u64 64),Z3663,(R u6 Z1063 6)⟩,⟨(R (R Z1475 u89 89) u94 94),(R (R Z2751 u113 113) u125 125),Z3882,(R (R Z1475 u89 89) u94 94)⟩,⟨(R Z1825 u52 52),Z2847,Z4155,(R Z1825 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u70 Z1941 70),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u71 Z720 71),Z2267,Z3382,(R u71 Z720 71)⟩,⟨(R u71 Z1139 71),(R (R Z2563 u52 52) u58 58),Z3776,(R u71 Z1139 71)⟩,⟨(R u32 Z1536 32),Z2782,Z4057,(R u32 Z1536 32)⟩⟩,⟨⟨Z421,(R u71 Z1991 71),(R (R Z3205 u122 122) u125 125),Z421⟩,⟨Z778,(R u106 Z2367 106),Z3500,Z778⟩,⟨(R u57 Z1235 57),(R (R Z2642 u113 113) u123 123),Z3827,(R u57 Z1235 57)⟩,⟨(R u1 Z1647 1),Z2807,Z4082,(R u1 Z1647 1)⟩⟩,⟨⟨Z540,(R Z2033 u8 8),Z3292,Z540⟩,⟨(R (R u20 Z977 20) u52 52),(R u45 Z2396 45),Z3619,(R (R u20 Z977 20) u52 52)⟩,⟨(R u32 (R u20 Z1392 20) 32),(R Z2699 u84 84),Z3864,(R u32 (R u20 Z1392 20) 32)⟩,⟨(R u43 Z1754 43),Z2829,Z4143,(R u43 Z1754 43)⟩⟩,⟨⟨(R u6 Z648 6),(R u43 Z2229 43),Z3321,(R u6 Z648 6)⟩,⟨(R u6 Z1074 6),Z2467,Z3696,(R u6 Z1074 6)⟩,⟨(R u32 Z1482 32),Z2755,Z3886,(R u32 Z1482 32)⟩,⟨Z1849,Z2859,Z4159,Z1849⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1958,(R (R (R Z3077 u52 52) u59 59) u64 64),(R u70 Z278 70)⟩,⟨(R u71 Z729 71),(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3388,(R u71 Z729 71)⟩,⟨(R u71 Z1152 71),(R (R Z2588 u113 113) u122 122),Z3786,(R u71 Z1152 71)⟩,⟨(R u32 Z1544 32),Z2786,Z4062,(R u32 Z1544 32)⟩⟩,⟨⟨(R u106 Z463 106),(R u71 Z2000 71),(R (R Z3210 u94 94) u122 122),(R u106 Z463 106)⟩,⟨(R (R (R (R u81 Z840 81) u82 82) u89 89) u113 113),(R u106 Z2372 106),Z3517,(R (R (R (R u81 Z840 81) u82 82) u89 89) u113 113)⟩,⟨(R Z1293 u58 58),Z2674,Z3831,(R Z1293 u58 58)⟩,⟨Z1693,Z2811,Z4089,Z1693⟩⟩,⟨⟨Z580,Z2045,Z3298,Z580⟩,⟨(R u81 Z1035 81),Z2416,Z3645,(R u81 Z1035 81)⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R Z2721 u61 61),Z3874,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩,⟨Z1778,Z2834,Z4147,Z1778⟩⟩,⟨⟨(R u70 Z668 70),(R u43 Z2233 43),Z3333,(R u70 Z668 70)⟩,⟨(R u70 Z1086 70),Z2486,Z3721,(R u70 Z1086 70)⟩,⟨Z1486,Z2761,Z4024,Z1486⟩,⟨(R u45 Z1860 45),(R (R Z2881 u52 52) u64 64),Z4163,(R u45 Z1860 45)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u7 Z1968 7),(R (R Z3100 u122 122) u123 123),(R u71 Z311 71)⟩,⟨(R u32 Z745 32),Z2329,Z3417,(R u32 Z745 32)⟩,⟨(R u32 Z1172 32),(R (R Z2593 u82 82) u122 122),Z3801,(R u32 Z1172 32)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2791,(R (R Z4070 u27 27) u91 91),(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨(R u43 Z481 43),Z2011,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u43 Z481 43)⟩,⟨Z863,(R u45 Z2385 45),Z3564,Z863⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2679,Z3837,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩,⟨(R (R Z1718 u2 2) u42 42),Z2815,Z4108,(R (R Z1718 u2 2) u42 42)⟩⟩,⟨⟨(R Z601 u5 5),(R Z2061 u72 72),Z3307,(R Z601 u5 5)⟩,⟨Z1045,Z2436,Z3654,Z1045⟩,⟨Z1434,Z2730,Z3878,Z1434⟩,⟨Z1800,Z2840,Z4151,Z1800⟩⟩,⟨⟨Z686,Z2243,Z3341,Z686⟩,⟨(R u7 Z1113 7),(R u57 Z2496 57),Z3756,(R u7 Z1113 7)⟩,⟨(R u32 Z1492 32),Z2766,Z4029,(R u32 Z1492 32)⟩,⟨(R (R (R Z1900 u69 69) u97 97) u109 109),Z2891,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z1900 u69 69) u97 97) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),(R u6 Z1925 6),(R u57 Z2927 57),(R u20 Z161 20)⟩,⟨(R u7 Z700 7),(R u106 Z2264 106),Z3376,(R u7 Z700 7)⟩,⟨(R u7 Z1127 7),Z2548,Z3762,(R u7 Z1127 7)⟩,⟨Z1499,Z2776,Z4051,Z1499⟩⟩,⟨⟨(R u1 Z379 1),(R u7 Z1977 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z379 1)⟩,⟨(R u32 Z758 32),(R u45 Z2339 45),Z3469,(R u32 Z758 32)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R (R Z2616 u52 52) u59 59),Z3823,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨(R (R u32 Z1612 32) u64 64),Z2797,(R (R Z4075 u27 27) u91 91),(R (R u32 Z1612 32) u64 64)⟩⟩,⟨⟨Z527,Z2023,(R Z3261 u125 125),Z527⟩,⟨(R u20 Z952 20),(R u45 (R u43 Z2393 43) 45),Z3613,(R u20 Z952 20)⟩,⟨(R u32 Z1388 32),Z2690,Z3861,(R u32 Z1388 32)⟩,⟨(R u43 Z1748 43),Z2821,Z4140,(R u43 Z1748 43)⟩⟩,⟨⟨(R u6 Z641 6),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3318,(R u6 Z641 6)⟩,⟨(R u6 Z1067 6),(R Z2460 u64 64),Z3670,(R u6 Z1067 6)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2752 u113 113) u125 125),Z3883,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩,⟨Z1830,Z2849,Z4156,Z1830⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u70 Z1946 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 Z261 6)⟩,⟨(R u71 Z721 71),Z2268,Z3384,(R u71 Z721 71)⟩,⟨(R u71 Z1142 71),(R (R Z2565 u52 52) u58 58),Z3778,(R u71 Z1142 71)⟩,⟨(R u32 Z1537 32),Z2783,Z4058,(R u32 Z1537 32)⟩⟩,⟨⟨Z424,(R u71 Z1993 71),(R (R (R Z3206 u94 94) u122 122) u125 125),Z424⟩,⟨(R (R Z786 u72 72) u96 96),(R u106 Z2368 106),Z3501,(R (R Z786 u72 72) u96 96)⟩,⟨Z1269,(R Z2643 u113 113),Z3828,Z1269⟩,⟨(R u1 Z1653 1),Z2808,Z4084,(R u1 Z1653 1)⟩⟩,⟨⟨Z570,(R Z2034 u8 8),Z3293,Z570⟩,⟨Z1013,(R u45 Z2398 45),Z3632,Z1013⟩,⟨(R u32 Z1394 32),Z2700,Z3866,(R u32 Z1394 32)⟩,⟨(R u43 Z1760 43),Z2830,Z4144,(R u43 Z1760 43)⟩⟩,⟨⟨(R u6 Z651 6),(R u43 Z2230 43),Z3327,(R u6 Z651 6)⟩,⟨(R u6 Z1076 6),Z2482,Z3716,(R u6 Z1076 6)⟩,⟨(R u32 Z1483 32),Z2757,Z4016,(R u32 Z1483 32)⟩,⟨Z1850,Z2862,Z4160,Z1850⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1962 7),Z3096,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z730 71),(R (R u45 (R Z2299 u41 41) 45) u61 61),Z3390,(R u71 Z730 71)⟩,⟨(R u71 Z1153 71),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3787,(R u71 Z1153 71)⟩,⟨(R Z1560 u27 27),Z2787,(R (R Z4063 u27 27) u91 91),(R Z1560 u27 27)⟩⟩,⟨⟨(R u106 Z466 106),(R u71 Z2002 71),Z3211,(R u106 Z466 106)⟩,⟨(R u20 Z856 20),(R u106 Z2374 106),Z3524,(R u20 Z856 20)⟩,⟨(R Z1295 u58 58),Z2675,Z3832,(R Z1295 u58 58)⟩,⟨Z1696,Z2812,Z4105,Z1696⟩⟩,⟨⟨(R u45 Z587 45),Z2054,Z3301,(R u45 Z587 45)⟩,⟨(R u81 Z1037 81),Z2418,Z3651,(R u81 Z1037 81)⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2722 u61 61),Z3875,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩,⟨(R (R (R Z1794 u67 67) u97 97) u107 107),Z2837,Z4148,(R (R (R Z1794 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u70 Z670 70),Z2240,Z3335,(R u70 Z670 70)⟩,⟨(R u70 Z1093 70),Z2487,Z3722,(R u70 Z1093 70)⟩,⟨Z1487,Z2762,Z4025,Z1487⟩,⟨(R u45 Z1866 45),(R (R Z2884 u52 52) u64 64),Z4164,(R u45 Z1866 45)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u7 Z1971 7),(R (R Z3101 u122 122) u123 123),(R u71 Z312 71)⟩,⟨(R u32 Z749 32),(R u45 Z2331 45),Z3427,(R u32 Z749 32)⟩,⟨(R u32 (R u20 Z1174 20) 32),Z2594,Z3803,(R u32 (R u20 Z1174 20) 32)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2792,(R (R Z4071 u27 27) u91 91),(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R u43 Z487 43),Z2016,Z3257,(R u43 Z487 43)⟩,⟨Z898,(R u45 Z2386 45),Z3566,Z898⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2681,Z3854,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R u106 Z1733 106),Z2817,Z4109,(R u106 Z1733 106)⟩⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R (R u106 Z2169 106) u122 122),(R Z3313 u96 96),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R u81 Z1048 81),Z2437,Z3656,(R u81 Z1048 81)⟩,⟨(R Z1450 u61 61),(R (R Z2747 u113 113) u125 125),Z3879,(R Z1450 u61 61)⟩,⟨Z1810,Z2841,Z4152,Z1810⟩⟩,⟨⟨(R u7 Z691 7),(R u106 Z2260 106),Z3351,(R u7 Z691 7)⟩,⟨(R u7 Z1116 7),(R u57 Z2499 57),Z3758,(R u7 Z1116 7)⟩,⟨(R u32 Z1493 32),Z2767,Z4030,(R u32 Z1493 32)⟩,⟨(R u6 Z1912 6),Z2899,(R u6 Z1912 6),(R u6 Z1912 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
