import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080332852) (lf 286739) (lf 286739)) (lf 7583703087) (lf 8302034753247350751392) (lf 3277089)) (node (node (lf 401425) (lf 139653412798566) (lf 401425) (lf 401425)) (lf 4228341807) (lf 129758144315562) (lf 3391835)) (node (lf 4093911069) (lf 48933703852041) (lf 140203907735759) (lf 3539327)) (node (lf 56628003282983) (lf 1810581) (lf 141304358887615) (lf 16912449543))) (node (node (node (lf 73735) (lf 131953878499386) (lf 73735) (lf 73735)) (lf 33538661834789) (lf 59930162520101) (lf 3244331)) (node (lf 29139004497941) (lf 105015844126878) (lf 68726792429645) (lf 3424615)) (node (lf 6375612447) (lf 12175328513094859710530) (lf 13577312605488510795824) (lf 1089622)) (node (lf 10994520702001000833058) (lf 15101272265) (lf 141304224686305) (lf 737297))) (node (node (node (lf 368645) (lf 15301640278) (lf 368645) (lf 368645)) (lf 170428463366166) (lf 1612349146650951718) (lf 3522871)) (node (lf 1253401) (lf 6644392003) (lf 139104396091597) (lf 3441009)) (node (lf 1318945) (lf 5436465227) (lf 25233924184) (lf 16912523388)) (node (lf 3288703013) (lf 1558297154224209946) (lf 3514795) (lf 17046683665))) (node (node (node (lf 385055) (lf 15436873830) (lf 385055) (lf 385055)) (lf 104466155389082) (lf 136905372803273) (lf 3195205)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 69826572574767) (lf 3506553)) (node (lf 11476983971) (lf 16040714439) (lf 208915598639164) (lf 704519)) (node (lf 7449468971) (lf 69825364451415) (lf 3326223) (lf 12080021544)))) (node (node (node (node (lf 1335429) (lf 128654940913716) (lf 1335429) (lf 1335429)) (lf 7583703081) (lf 9445746396616225063072) (lf 3162407)) (node (node (lf 1450129) (lf 139653681234026) (lf 1450129) (lf 1450129)) (lf 516127) (lf 68727060930667) (lf 3342685)) (node (lf 6241624093) (lf 12101460473106039095304) (lf 140203773485263) (lf 1089553)) (node (lf 88859811084653856798556166) (lf 52232775721031) (lf 140754603065534) (lf 10200743953))) (node (node (node (lf 1122439) (lf 13422477384) (lf 1122439) (lf 1122439)) (lf 11363464594523139899412) (lf 1603340847750348836) (lf 3309873)) (node (lf 12147957909) (lf 4094042145) (lf 132507057873125) (lf 3359083)) (node (lf 4228112407) (lf 5436448837) (lf 132507192074449) (lf 1835141)) (node (lf 129205167038635) (lf 14564270233) (lf 1157563659344281824) (lf 15301640209))) (node (node (node (lf 9887797121271134814212) (lf 16643981398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16644513944) (lf 127558852591782) (lf 3522875)) (node (lf 18143619751945) (lf 55530505150531) (lf 9298240007368015970476) (lf 3539313)) (node (lf 123705863954585) (lf 7449731147) (lf 25233924184) (lf 1105937)) (node (lf 7315234853) (lf 1567303803656044572) (lf 3227913) (lf 102264782405656))) (node (node (node (lf 1433745) (lf 16913268860) (lf 1433745) (lf 1433745)) (lf 33539064504349) (lf 1925227) (lf 3195211)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 69826438324303) (lf 3375485)) (node (lf 55528894275619) (lf 62127843418185) (lf 17181941996) (lf 1835015)) (node (lf 11879702699) (lf 69825364418639) (lf 3277077) (lf 737320)))) (node (node (node (node (lf 73733) (lf 139650057355316) (lf 73733) (lf 73733)) (lf 3959857203) (lf 6778806307) (lf 3375401)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 4228341807) (lf 59930565189677) (lf 3342691)) (node (lf 14832345243) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 327685)) (node (lf 26940786663461) (lf 1540282755513507862) (lf 141304359002361) (lf 12080021521))) (node (node (node (lf 1122313) (lf 126457259802696) (lf 1122313) (lf 1122313)) (lf 12349513876) (lf 15571132612) (lf 3473717)) (node (lf 1677910035) (lf 1441185969645944864) (lf 139104127639781) (lf 3309933)) (node (lf 12819112095) (lf 7315628109) (lf 9445818464107210014928) (lf 15436128358)) (node (lf 129205167022243) (lf 136904298930329) (lf 3219847) (lf 15704342545))) (node (node (node (lf 1286277) (lf 15301640282) (lf 1286277) (lf 1286277)) (lf 11584834534455803985946) (lf 136904835916005) (lf 3440961)) (node (lf 10330573011789929414664) (lf 13758963909) (lf 62129856929895) (lf 3473779)) (node (lf 1335331) (lf 100949364644900102929465414) (lf 140754200363192) (lf 327687)) (node (lf 15906250925) (lf 15101304989) (lf 3260685) (lf 15033630744))) (node (node (node (lf 1695879) (lf 131956697071716) (lf 1695879) (lf 1695879)) (lf 4094074909) (lf 61030076801067) (lf 3211601)) (node (lf 102815008792731) (lf 126457663250566) (lf 110620845065368920025317422) (lf 3473789)) (node (lf 55528894341157) (lf 132506252353743) (lf 2089087) (lf 15435874311)) (node (lf 16040452267) (lf 140202833862815) (lf 3522841) (lf 15704342568)))) (node (node (node (node (lf 1122437) (lf 15033909306) (lf 1122437) (lf 1122437)) (lf 417827) (lf 7181459523) (lf 3506473)) (node (lf 1220629) (lf 8523341871) (lf 62129722662989) (lf 3457381)) (node (lf 1302559) (lf 1663051) (lf 62129856946225) (lf 12482723845)) (node (lf 1333091880732491784) (lf 66526426882121) (lf 141304358969569) (lf 13422362641))) (node (node (node (lf 900799099506311300) (lf 138551887888456) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228177943) (lf 61029808365607) (lf 3408183)) (node (lf 47830836371475) (lf 5033730115) (lf 139104127639725) (lf 3309935)) (node (lf 14966579355) (lf 14832771277) (lf 9445818463007429755056) (lf 16107217008)) (node (lf 3288703019) (lf 52232909840411) (lf 3350935) (lf 16643981329))) (node (node (node (lf 918828892453732484) (lf 16643981402) (lf 918828892453732484) (lf 918828892453732484)) (lf 12752216234) (lf 136904835915977) (lf 3547567)) (node (lf 101715631349897) (lf 1630279) (lf 69826572574823) (lf 3408249)) (node (lf 6644080675) (lf 13893198023) (lf 2072701) (lf 12482723847)) (node (lf 4228259887) (lf 16980353181) (lf 3211535) (lf 131951596797976))) (node (node (node (lf 927837191354318982) (lf 128658296356966) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723570810925) (lf 13355929156955920744490) (lf 3473751)) (node (lf 2214830107) (lf 44535120453641) (lf 140203907735787) (lf 3383707)) (node (lf 1368103) (lf 8855446076609906966672) (lf 210015244501054) (lf 16107044871)) (node (lf 8781505959783715651750) (lf 141302345490649) (lf 3277083) (lf 17046683688))))) (node (node (node (node (node (lf 548883) (lf 15033860148) (lf 548883) (lf 548883)) (lf 3288703017) (lf 9445746397716005191840) (lf 3178789)) (node (node (lf 663569) (lf 131957099724906) (lf 663569) (lf 663569)) (lf 4228341791) (lf 130857655943338) (lf 3440987)) (node (lf 6241394717) (lf 12101460473106039095364) (lf 140203907735727) (lf 1105925)) (node (lf 6912548903) (lf 1613973) (lf 141304358756543) (lf 16912539772))) (node (node (node (lf 188423) (lf 136351925076026) (lf 188423) (lf 188423)) (lf 1387141674136125476) (lf 1603340847750594628) (lf 3309867)) (node (lf 10182728842672787832836) (lf 139650795946142) (lf 68726792429613) (lf 3457383)) (node (lf 2080595991) (lf 13826097355) (lf 1657386792661942320) (lf 737285)) (node (lf 10994736874783114616866) (lf 16711950553) (lf 141303956250849) (lf 1187930))) (node (node (node (lf 368669) (lf 15435874390) (lf 368669) (lf 368669)) (lf 136901614280857) (lf 130857454854342) (lf 3359035)) (node (lf 18143619768341) (lf 11880144576919061954627) (lf 139104396091565) (lf 3457393)) (node (lf 2214846489) (lf 5436465223) (lf 3080313) (lf 17046683653)) (node (lf 4094042157) (lf 1810525) (lf 3547567) (lf 17046839422))) (node (node (node (lf 647199) (lf 15705309290) (lf 647199) (lf 647199)) (lf 4094124085) (lf 1080992019110461640) (lf 3227973)) (node (lf 1269787) (lf 56630687899719) (lf 69826438324327) (lf 3539321)) (node (lf 11409866915) (lf 16040845519) (lf 1711436585126035516) (lf 1106006)) (node (lf 4228243495) (lf 52232909938719) (lf 3391763) (lf 12482723880)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 91882494582086001678942224) (lf 6913040483) (lf 3227943)) (node (node (lf 1712273) (lf 136355548954736) (lf 1712273) (lf 1712273)) (lf 1040447) (lf 62129722712141) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 12101460473106039078920) (lf 140203773485231) (lf 1187973)) (node (lf 127005338427555) (lf 48934106488855) (lf 140754602934462) (lf 10201735192))) (node (node (node (lf 1237127) (lf 13422510152) (lf 1237127) (lf 1237127)) (lf 1387141674136010772) (lf 130307766132933) (lf 3375413)) (node (lf 12147990677) (lf 1441185969645944864) (lf 139104396091627) (lf 3391851)) (node (lf 6375596055) (lf 6241787981) (lf 141303419347177) (lf 15301640197)) (node (lf 102816082649251) (lf 16711884953) (lf 3162371) (lf 15302008932))) (node (node (node (lf 1286289) (lf 16912449622) (lf 1286289) (lf 1286289)) (lf 1531963) (lf 1071984270166769830) (lf 3350935)) (node (lf 48930482233365) (lf 55530505183301) (lf 9298226494919463764140) (lf 3359091)) (node (lf 123705863938201) (lf 6375989319) (lf 141303956185273) (lf 1187975)) (node (lf 7315365933) (lf 1567320846287601692) (lf 3178765) (lf 109961363914776))) (node (node (node (lf 1695889) (lf 17047486590) (lf 1695889) (lf 1695889)) (lf 68723570860085) (lf 59930565173323) (lf 3342667)) (node (lf 50031738707987) (lf 127007486189767) (lf 69826438324271) (lf 3391869)) (node (lf 29140078370853) (lf 12396576851988690042896) (lf 17181941980) (lf 1835143)) (node (lf 12819243183) (lf 69825364418591) (lf 3424537) (lf 1835048)))) (node (node (node (node (lf 172037) (lf 109963645616186) (lf 172037) (lf 172037)) (lf 3557187619) (lf 7181492323) (lf 3408169)) (node (node (lf 1812127763) (lf 139654620758136) (lf 1812127763) (lf 1812127763)) (lf 4228341791) (lf 68726792478797) (lf 3375461)) (node (lf 10805813397) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 1089576)) (node (lf 1333091880732508196) (lf 1540279456911376406) (lf 141304359002353) (lf 12080783412))) (node (node (node (lf 40134926082057) (lf 128656283091016) (lf 40134926082057) (lf 40134926082057)) (lf 1482900) (lf 15839568068) (lf 3506485)) (node (lf 47830836387863) (lf 175926021586976) (lf 130307900350669) (lf 3342701)) (node (lf 14966595743) (lf 13758980293) (lf 9445818464107210014896) (lf 15704342533)) (node (lf 1053937981860438178) (lf 136903761928345) (lf 3227907) (lf 15704662122))) (node (node (node (lf 1417373) (lf 15435874394) (lf 1417373) (lf 1417373)) (lf 11584825526706189451290) (lf 128108608659657) (lf 3473729)) (node (lf 10330573015638421454856) (lf 15369576645) (lf 69826572574827) (lf 3539315)) (node (lf 2617548835) (lf 14027448519) (lf 140754200232120) (lf 1105960)) (node (lf 1433647) (lf 139103322218701) (lf 3293453) (lf 125354526933016))) (node (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 8389107765) (lf 13355938164705535475786) (lf 3342673)) (node (lf 10604478619) (lf 1646665) (lf 110621361578709332567638062) (lf 3506557)) (node (lf 88253503491431971867082756) (lf 132506252353737) (lf 69826438225983) (lf 15436144742)) (node (lf 12819226791) (lf 123160269275294) (lf 3162395) (lf 16107044904)))) (node (node (node (node (lf 1220741) (lf 125356808634426) (lf 1220741) (lf 1220741)) (lf 417811) (lf 7181459491) (lf 3522857)) (node (lf 15944596496403) (lf 8523341855) (lf 62129722662957) (lf 3539301)) (node (lf 2214846491) (lf 58829979623499) (lf 1657386792662171728) (lf 12483338298)) (node (lf 1400875) (lf 48934106505241) (lf 141304358904033) (lf 13422960712))) (node (node (node (lf 237585) (lf 139651399532616) (lf 237585) (lf 237585)) (lf 170428463464486) (lf 1612349146651181126) (lf 3424567)) (node (lf 5838659603) (lf 6644342851) (lf 139104396091621) (lf 3342703)) (node (lf 12819095703) (lf 15906513101) (lf 811059) (lf 16643981317)) (node (lf 3020251173) (lf 1558297154291458122) (lf 3416479) (lf 16644186232))) (node (node (node (lf 253969) (lf 16912449626) (lf 253969) (lf 253969)) (lf 12752216218) (lf 136905372803301) (lf 3424579)) (node (lf 7969714099905612644488) (lf 47833655337027) (lf 62129856897103) (lf 3424633)) (node (lf 2886000675) (lf 14966972619) (lf 68726792364093) (lf 12483354682)) (node (lf 7449485359) (lf 1135030266232406172) (lf 3244303) (lf 136349643374616))) (node (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 68723570810909) (lf 130857723322570) (lf 3490135)) (node (lf 1946378261) (lf 48933703852101) (lf 140203907735783) (lf 3408255)) (node (lf 2751782947) (lf 1777861) (lf 1720444884026638398) (lf 16107233392)) (node (lf 1450033) (lf 141302345474265) (lf 3490077) (lf 102266661453876))))) (node (node (node (node (node (lf 548899) (lf 125356405981236) (lf 548899) (lf 548899)) (lf 62125695672361) (lf 9445746397716005126304) (lf 3227941)) (node (node (lf 1187977) (lf 136355146301546) (lf 1187977) (lf 1187977)) (lf 8523341883) (lf 1941613) (lf 3195229)) (node (lf 4093878293) (lf 12101424440460528091144) (lf 140203773485287) (lf 1089543)) (node (lf 6912532515) (lf 14832836805) (lf 140203773386943) (lf 17046683655))) (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 1387141674136125460) (lf 1603340847750594596) (lf 3178801)) (node (lf 10182836931262867980292) (lf 4228358193) (lf 110016382146554406048989228) (lf 3506535)) (node (lf 4228112411) (lf 1679437) (lf 1657386792527724592) (lf 1089626)) (node (lf 102815948431523) (lf 15101272217) (lf 1157564759124345056) (lf 1835025))) (node (node (node (lf 630813) (lf 15704342614) (lf 630813) (lf 630813)) (lf 12416614552) (lf 130857454854310) (lf 3391803)) (node (lf 18143619768329) (lf 1613893) (lf 139104127590605) (lf 3482023)) (node (lf 2214830105) (lf 6376005711) (lf 25233924184) (lf 17046741118)) (node (lf 7315267629) (lf 68725718605901) (lf 3383707) (lf 10200875032))) (node (node (node (lf 9961593105864873607174) (lf 16107962480) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8389107771) (lf 1117024664621465800) (lf 3227975)) (node (lf 50029725442067) (lf 56630687883331) (lf 61030076833871) (lf 3187075)) (node (lf 29139809902627) (lf 1712209) (lf 1711436585126035516) (lf 737287)) (node (lf 7449468967) (lf 69825364451407) (lf 3195157) (lf 13422362664)))) (node (node (node (node (lf 10872733828) (lf 136351522422836) (lf 10872733828) (lf 10872733828)) (lf 97318457409680) (lf 7181475939) (lf 3309863)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 8523341871) (lf 62129722712109) (lf 3342687)) (node (lf 10805813403) (lf 128107132035269) (lf 140203773452495) (lf 10200743941)) (node (lf 95668720124038) (lf 52232641372183) (lf 1153061708313116862) (lf 327697))) (node (node (node (lf 1368199) (lf 15034024008) (lf 1368199) (lf 1368199)) (lf 12349513876) (lf 129757943210180) (lf 3391797)) (node (lf 810733705035423876) (lf 175926021685296) (lf 132507057873101) (lf 3457387)) (node (lf 6375858207) (lf 6241755205) (lf 132507057856721) (lf 15301910628)) (node (lf 129204361715875) (lf 136904298930377) (lf 3187075) (lf 15435874321))) (node (node (node (lf 1417361) (lf 17046683734) (lf 1417361) (lf 1417361)) (lf 11584834534455804051498) (lf 130857387475110) (lf 3375425)) (node (lf 10330320810210796666888) (lf 11953832472922519257092) (lf 9298240007367613317292) (lf 3391859)) (node (lf 725166411895472272) (lf 7449731143) (lf 141303956054201) (lf 10200743943)) (node (lf 11879686315) (lf 15101305037) (lf 3195149) (lf 10201251864))) (node (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 68723570860077) (lf 59930565173291) (lf 3359055)) (node (lf 10404224882845128286226) (lf 113263121064070) (lf 69826438291535) (lf 3416479)) (node (lf 55528357437477) (lf 12396716465226540220432) (lf 16980476124) (lf 15301640199)) (node (lf 11745452199) (lf 12913148743045081579550) (lf 3473689) (lf 15301640232)))) (node (node (node (node (lf 303109) (lf 12482953274) (lf 303109) (lf 303109)) (lf 3557187603) (lf 6913024067) (lf 3424553)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 8523341883) (lf 68726792478765) (lf 3391845)) (node (lf 14832378013) (lf 8560262142083443769480) (lf 1974385) (lf 12080021509)) (node (lf 1333088032240467976) (lf 1540282755446259734) (lf 141304359002337) (lf 12482723857))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228276263) (lf 1892455) (lf 3522869)) (node (lf 5838675991) (lf 175925887369248) (lf 130307900350637) (lf 3211631)) (node (lf 10671579287) (lf 15906480331) (lf 9445818464107209818288) (lf 15704563818)) (node (lf 1053944579064430763) (lf 52233044189259) (lf 3293443) (lf 16107044881))) (node (node (node (lf 1679517) (lf 15704342618) (lf 1679517) (lf 1679517)) (lf 105015911211163) (lf 136905372803303) (lf 3506497)) (node (lf 10330573015638421438472) (lf 15369609413) (lf 62129856929871) (lf 3252619)) (node (lf 2885984291) (lf 14966989007) (lf 136904768684216) (lf 12080021511)) (node (lf 3288719403) (lf 139103322218653) (lf 3326221) (lf 126454038577176))) (node (node (node (lf 1695903) (lf 138553766936676) (lf 1695903) (lf 1695903)) (lf 8389107757) (lf 13355938164705535475754) (lf 3359063)) (node (lf 12483526811) (lf 44535120453701) (lf 110621361574202983892762670) (lf 3539325)) (node (lf 88255274378863047984037892) (lf 8265082710607389065360) (lf 210015244632158) (lf 15704342535)) (node (lf 16040452263) (lf 139652943691934) (lf 3195163) (lf 16643981352)))) (node (node (node (node (lf 1613957) (lf 126456320278586) (lf 1613957) (lf 1613957)) (lf 3959840787) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 29138736029715) (lf 140200551866543) (lf 68727060930637) (lf 3359079)) (node (lf 2214846487) (lf 58829979639883) (lf 1657386792662171696) (lf 13422862408)) (node (lf 58827831894059) (lf 66526426882073) (lf 141304224751857) (lf 704529))) (node (node (node (lf 368657) (lf 737366) (lf 368657) (lf 368657)) (lf 170428463464470) (lf 1612349146651181094) (lf 3473719)) (node (lf 5838725143) (lf 5033746499) (lf 132507057823949) (lf 3375473)) (node (lf 14966579351) (lf 15906480325) (lf 24831082546) (lf 16644087928)) (node (lf 4094009387) (lf 1558297154291458074) (lf 3449251) (lf 16912449553))) (node (node (node (lf 385041) (lf 17046683738) (lf 385041) (lf 385041)) (lf 104466155389082) (lf 132506789388489) (lf 3457347)) (node (lf 7969822186296669536392) (lf 56629748359235) (lf 62129856897071) (lf 3449251)) (node (lf 3422871587) (lf 16040714443) (lf 208915598770268) (lf 13422362631)) (node (lf 3154468903) (lf 1826911) (lf 3260687) (lf 138548666662936))) (node (node (node (lf 139273) (lf 136354877866086) (lf 139273) (lf 139273)) (lf 1564735) (lf 130857723322538) (lf 3539287)) (node (lf 6241361947) (lf 44535120437257) (lf 132507192058063) (lf 3441023)) (node (lf 56627600613411) (lf 1777813) (lf 1720444884026638398) (lf 16643981319)) (node (lf 3288719401) (lf 123709890896033) (lf 3178785) (lf 109963242962996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703085) (lf 9445746397715736690848) (lf 3309861)) (node (node (lf 1319057) (lf 138554169589866) (lf 1319057) (lf 1319057)) (lf 516143) (lf 62129722712165) (lf 3277149)) (node (lf 6241361941) (lf 12101460469257547055112) (lf 131407411994799) (lf 1187845)) (node (lf 6912598055) (lf 120960776175764) (lf 140754603065566) (lf 17046757502))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 1387137825643986964) (lf 1603336999258325028) (lf 3211569)) (node (lf 10537345173) (lf 4228259873) (lf 110016824881924623630434348) (lf 3539303)) (node (lf 6375596059) (lf 7315497035) (lf 141303419363565) (lf 1835013)) (node (lf 129204227498147) (lf 16711885001) (lf 1157564758855909600) (lf 1835153))) (node (node (node (lf 630829) (lf 16107044950) (lf 630829) (lf 630829)) (lf 16644513972) (lf 1071984270166769830) (lf 3440955)) (node (lf 48930482233367) (lf 55530236715075) (lf 139104127590573) (lf 3506545)) (node (lf 10625473221738958618640) (lf 7449747535) (lf 25233924184) (lf 1187847)) (node (lf 4094009381) (lf 68725718605853) (lf 3178761) (lf 98966247473176))) (node (node (node (lf 1302673) (lf 16644833400) (lf 1302673) (lf 1302673)) (lf 33539064504365) (lf 1117024664621449416) (lf 3457353)) (node (lf 50031738724379) (lf 56630687948871) (lf 61030076833839) (lf 3219847)) (node (lf 55528088969251) (lf 62127843434569) (lf 140754468831452) (lf 1106010)) (node (lf 7449600047) (lf 69825364451359) (lf 3227925) (lf 704552)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 434227) (lf 6778806339) (lf 3326247)) (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 8523341855) (lf 68726792478821) (lf 3514795)) (node (lf 10537361557) (lf 128106595131529) (lf 140203773452463) (lf 10201636888)) (node (lf 126455515504774) (lf 1540282755513507910) (lf 140203706269886) (lf 1187880))) (node (node (node (lf 1630343) (lf 125357748158536) (lf 1630343) (lf 1630343)) (lf 1507509) (lf 15839592677) (lf 3424565)) (node (lf 1237015) (lf 175926021685280) (lf 132507057873069) (lf 3195245)) (node (lf 10805829783) (lf 7315497029) (lf 141303419347153) (lf 15435874309)) (node (lf 129205167055019) (lf 123709622395033) (lf 3195139) (lf 15436226662))) (node (node (node (lf 1679505) (lf 1835098) (lf 1679505) (lf 1679505)) (lf 11584834534455804051482) (lf 132506789404901) (lf 3408193)) (node (lf 10330573015638421454868) (lf 11953940561512599404548) (lf 1957999) (lf 3424627)) (node (lf 1008894837821505680) (lf 7449862223) (lf 140754200363224) (lf 10201653272)) (node (lf 15906218155) (lf 16980386013) (lf 3244301) (lf 10201284632))) (node (node (node (lf 1433735) (lf 128658162139236) (lf 1433735) (lf 1433735)) (lf 4094074925) (lf 61030076801099) (lf 3178833)) (node (lf 10404368998033204142098) (lf 126457260597382) (lf 69826438291503) (lf 3441021)) (node (lf 55528894308389) (lf 123709085573321) (lf 140754468831452) (lf 15301927012)) (node (lf 12819226795) (lf 140202833862863) (lf 3490073) (lf 15435874344)))) (node (node (node (node (lf 565253) (lf 12482986042) (lf 565253) (lf 565253)) (lf 483379) (lf 6913024035) (lf 3457321)) (node (lf 10109040946669330530323) (lf 69823216705583) (lf 68727060930661) (lf 3424613)) (node (lf 990879889489084564) (lf 8560262142083443753096) (lf 62129856946257) (lf 12080685108)) (node (lf 1333091880732508168) (lf 1777753) (lf 141304358969585) (lf 12483436602))) (node (node (node (lf 684626317392527492) (lf 136352864600136) (lf 684626317392527492) (lf 684626317392527492)) (lf 3422871575) (lf 61029808365639) (lf 3359031)) (node (lf 2080563219) (lf 4765294659) (lf 139104127639757) (lf 3285391)) (node (lf 12819095707) (lf 14027432133) (lf 9445818464106941382832) (lf 16107044869)) (node (lf 1417261) (lf 52233044189211) (lf 3326211) (lf 16107315312))) (node (node (node (lf 1679533) (lf 16107044954) (lf 1679533) (lf 1679533)) (lf 104466155389082) (lf 132506789404873) (lf 3522881)) (node (lf 101715094446217) (lf 1026932878649892996) (lf 62129856929839) (lf 3375481)) (node (lf 3422855203) (lf 16040730831) (lf 1153058409375531192) (lf 12080701492)) (node (lf 3288719399) (lf 16980353229) (lf 3162383) (lf 128653061865496))) (node (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (lf 8389107741) (lf 13355938164705535279146) (lf 3424599)) (node (lf 1286173) (lf 40136939708425) (lf 132507192090855) (lf 3359103)) (node (lf 88255274414894044026257412) (lf 8855378520966094717072) (lf 210015244632126) (lf 15704580202)) (node (lf 16040583343) (lf 141302345490653) (lf 3244315) (lf 16912449576)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 1482805) (lf 1876069) (lf 3195179)) (node (lf 29139004465171) (lf 140200551866527) (lf 68727060930605) (lf 3408231)) (node (lf 4228128799) (lf 58829979607107) (lf 13577312605488510795824) (lf 704517)) (node (lf 58827831861283) (lf 66526426767385) (lf 141304224751841) (lf 1187926))) (node (node (node (lf 630801) (lf 1835094) (lf 630801) (lf 630801)) (lf 170427658059798) (lf 1612345298024710182) (lf 3506487)) (node (lf 10604437638) (lf 6644359235) (lf 132507057823917) (lf 3408241)) (node (lf 14966841503) (lf 1695823) (lf 2039929) (lf 16912449541)) (node (lf 7315234859) (lf 1558296054712582170) (lf 3482023) (lf 16912621692))) (node (node (node (lf 647185) (lf 15302656100) (lf 647185) (lf 647185)) (lf 12550750362) (lf 136904835899593) (lf 3178821)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 69826572574799) (lf 3473785)) (node (lf 6644129827) (lf 14966972615) (lf 208915598770236) (lf 13422878792)) (node (lf 4228243499) (lf 52232909938767) (lf 3293455) (lf 139648178307096))) (node (node (node (lf 270353) (lf 138553901154406) (lf 270353) (lf 270353)) (lf 516155) (lf 1071986469458493610) (lf 3359067)) (node (lf 2214830101) (lf 48933166948361) (lf 132507192058031) (lf 3473791)) (node (lf 3154452519) (lf 1810629) (lf 141304358887647) (lf 16644104312)) (node (lf 62125695688745) (lf 9445746397716005191888) (lf 3211553) (lf 12080300084))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c36c85c50b761a74375843b0aba0b8c50d44cb8f7e022c04480850a72132c242855d0dd616ec36c8545072e0e645094a1d8f7e287c26784fb09f228643d787b30f1e060c50e8a219356153a50ec45b087a1eac34e848f1439287e3df808b011214dc29a845508b6118424287af0f561e3c3cd818308160b8c21f869d143b1714374855c9437123c3cd845d0f55286627d84f90f5e104c3d94a1780d6019c1e783f2915f22bc2fe4a1580d6019c1fa49558f860f744aa49c58a86125c36d4955938a2552509c8f30f35284620589ac941f15840b78a0d8dea242c11146f78dee282e37c86bc93eb1f0c0348067054625d437b85c50dd2158413289f494131574503c62d0ae9281636d8542940724cc3774a0189a2104c21d49ff841e088a4fec4850ad127ee13e84cf0b1127e612380a9049127de0b788dc93eb096c3cb49f3832214724f8c1830879243e0c1853d087a243c36649ef851625d44f6c23b13d71bf431dc6dd0c7527a637e89e78dba1a824f2c67b0d1e18fa4f1c16f04552786145824093bf114422d87af0f6e060c4eec209032d276e16282d9062127664b986d693af019c02580f293ab082428e4911922208f24e9c4d30ae927462e286751391273e1ee89cd899e161a47fc8ff0849272e4638424939302d41c849c78a8a1b5c4e2c5c50dee25d24e1c40d084927062c985688caf1c0415785c38b86195a4dfc4e3087526f610b823c93771b642a449b789c610f22f7c23b03220ab22e0c78f02de1e4c2e0898b0f1517063c7816f0f2608cc4d587bb072e1e7c3c785470dc217042f78099016a26da4dcc2cb084526de1cb80d100661e6c1d087a6936b09fc11e49b38b42159a4d8c4850ad926be247855e935b060c21f49ab87461e9a4d4c40d090e108a2d7c6e70b5d17362e68064934f0b641c949a5816a0e4a4d1c20f047926862718984933f0284112499d84c60aba4cdc21104c6088a2e5c5cb0091226e3e184d30f6d1b6e44d86da91671b642dd86eb114116b62d688b293330b8c1c7499784e615824cac06509e2177c34586b8932715ac2b483d9098113fe27f853689970134027808b099614e24c8c3af080d263e17584428d1b115c22246358c6a1a342a143fd87fa0e1a4c6c6fd12621502333c6c50ccd242600a8013041e24242a2497b931a1c5430980150026150c4bd86d8931b2574386898b815208ca4c4c2d3070d261e399848f0e5526161458576930705e422249818756154a4bbc2430aa525ae121855092531574316c9030dd1184e39d897712ba1c344b58715002a004c388820f044e18b42dd861312520eac2a7497f89f22332494c015002224a24bec6ed0c2525ee2dd862d12f3083c11349778e7625ac38a801500261c4410782270c5a16ec32787270b3e168c2cc873f0e6e1d0c139820905160ab24bac28b0af119de36e867692e71be433a497187561552494c929032925be104819892db115422d896092d7257446d870c92d30f3c2b5496788262596171843a8d1b170c37145e18d1a16e603285b90bc1258e135824e92c31cbc4a8872a92bf13b42ba495d816a1c7a4adc4bd00b125662bc89578dee17144aac6d70a85186e2e1861a8c2b1b7430a4953913215824a8c017002a23e249ec2d308591306260893c91332264317494f881610ea4a6c40b087d252e34a8612929314342c34913802a004c489494783e601e24a2c4550a9d250e32789418dda18b249fc9030aed1a563768694927b130c02c493b9152184249cc6e1126f1a3c2f7493585a610c231bc6370df21932499c543126316f436d45f38dca17ca497c6db0dba1942496c13f054524ae2bc834f0aed17d637385f492530054008818303321cbc10484550e6d249e1c7834d0ae9249636f86a30879185e13285608b7f16fc30b4923879e24862ca856a923f14f431586f90d9524762638058923713ec2c449198db2245e37686ea922b240c31549138422089a488c8a90c55243e2dd869e91ef23dc30b490d899e1112485c5c30c69242636c86ed0c5a089a483c59f0aa5241634c863091df23bc18349038df21bda480c43b11bf237c36b48ff918e151a47ec6db0dba1b0247dc2e1087523e6205842691ef1b1436f460b8daa182a47ac24d0c87171432148f385a60c5a478c4510a9d23be33385bf0dbe1522476c4b10ad123ae1d3854e91d30b9c1c7834f0875239e33b86dd0df9199636a866491cb0f7c173838e918b231431648e38b46153a470c21104d6088a46fc6f90d392376205842491b702a4121823091b316641d8855291af083c37b86fd0b8a16f4315864d0c76089415780c3047907560ea81a091ab10c4217833d097e0162467c361119d234e0d8848288eb1034243847491a3103424784728d531ba437c86a8919f07dc03c48cd8b2e161a465c4d110c123260c9869d0df21842463c695118b1bb436c48c3817a02ec45f48c18c7a1a8e36286a2917f06140c3889f913e001a34cc5bf0d3122f605a823c9177060c11d48b987ae016245bc29f04b5176614f82588b9b17642d8c0490b62173245ac4d1087922ce2d580069163001c02485ab0dca172a457c6e50b5522b611d88ab8dae22a637c8636914f12e425b8058914b0a542bb48a3892e2286139855e913f01942d786e70bb122762ec80649137157444cc5bd0ddd225e41f83991059) (q (ReplayFast.packedGroup 6 0x1a463b7800c8d1f1d4c006468b8eb60032342c76700191a063a5800c8cff1d24006406f80de0032036c06d001900be017800c805b00b400640298052003200fc01f0019192e381800c80e301c4006402b80560032024c64b0091001e32580068c1f192c30740658d1601922dac68b0b69174635b85d08b6f1adc2db45b38daa16ca302c6d50c09179e36a85e68b931b542e4467b8dce1aba336c6e70d0919a637386688c3f1b9c30f45e58dce179230ec6e50c39182637286088bc71b742f145d58dba175232ec6ed0d99025e37680968cb71bb434046458dda19122efc6f90bbd0d4637c83508cb31be433f46498cb219222f8c6590be1042e347810a8bf71a3c33d42c38d8a0b0a29ec6d30a79178e367853c8bbf1b2c29e45dd8da214f220ec69108390d4633683508587197416145d58cb60b0a085c5fb0215025e2f1809680cb177c03245d18bba0192024c5d50091173e2e780488b6f174402440078b6e001a2dac5b5000d16ce2d980069187008c46148bf804a22fa2d5c0150b55269e2058a4c92cf13444b3420b8102082a0a3c07f028d028e00980a2814b004c0524177802a05da0b9c01502e505d600a8174831300940c442e9804e0ba2166c01705990dae041836a806b004401a436d81060db21bcc08b14910bc601782f085db00bc17642ef805e0bba01cc02900710dd6045837486ef022c1bc420d81160dda056c01b01590226044820c829b021c0a64037805200da0eac1b903a9233e01788ce831f00b40c7418d805a063205fc02b017d053e043814e85af007416b444b848205e44d3844a8b57102c20a8417000e05d42d586e50c052a161ce89c8950714ec10c817308492a0637b857694ff0bd428d46ad8d8a1ab2375c6eb0a8929f60bc82d9089129ee111862f8dba18ba355c6ed0d551bae37586d894f304e412d44ad895a12bc02c45d78bae01920d9c1cf03650b3e184830b056e0b3a53bc27b0ac129d60f381e5047529ce08382248ba7012434585d294e30f841c74a6f8912157a532ca650a3516be2d780068cc71b5433146618dce1982536c16104b11bae37686eb0abd29ae0c28417087929a60d882589417237c2a0469d94161a72533c51d14cb157c48b86be94c71214292495b897e256a530c4250852103c1664a5f8816136421e46a18dba1a8421e4a5d85360fac2bc4a5b816a0e6c1c94a598882295e35086dd14ab1bf42bb4a538fd62194435881904120a141564a518a8a2316462822291730f6445c43d387a60f5402c4a4f86860e3a526c54311be10fa525c265103d292619d8374948f085c13f823a8d9b1b3429e4a3d830628f421d4947805a251a521c503053a16224fbc16f148627da522c40b081a21e22ebc6e50bad290e4828222948308441114a3f927a0e3a51ec8c1047528ee2c885869473083c45e4a378b2e153a51ac48f0ab928ce10485249463102c24b8422945f08242914a2d890a10ca515c1b104bd23ce1d388f2945314142c346978dba1a5a2f5c6dd0bd5289e1078997144b1bbc31d823c8c8319643204a2192ae15d250cc16f044d24f635186788b77150c36c83db8dda1bac4cb438588a21112071c0f901160e14043804b009e24f41ed84070f7e0f0c07187c30b3216ec3dd879713eb280c30b48f388be23ca071c79f0f460f842b8893d0f7e0f0c4ba86fb0dda1a041de80e313e923ce045808511e5285e29186c38d8a1b0a509c451085d277e17e8198927b0f3c3d347af88ba24f236dc4bb13810e163cf87a7070a0e8c3dd4675890e270a2e0c7b3090e17044e145db847211021fdc5db00c90e163d1867507c21f0c3d383fb072e0f0c1c283a1079e1efc3cd808b0112277c3d78535090a1b6c2a049df8f6e150436c86ed0dd61574242849708661eaa480c2e307251ebe26784fb14321ebc17189010a81276e26589ab92321502457c44f085919d61cb8545072e1b5c37c86750f4e0e9445745c5872e15222dec6750df21b5c2a245bb93ae16041e1806b009e012c3df83db0b32166c3dd87b70a861b642dd86eb099615743d984851435132e244855c87ef03cc12d40f987ee284c3dd8a2101f20f0c1ee879f142e1efc50987bb09961edc2de87930b8a26ac2ae84970f55171607c8a130f761e7c1ee86e90b8a19d43d383a312ee22be4e4878a8b7b09cc107878f041216f44a982228b7b05bc4ef87ab0f3611443d782e3071e19d42e286e90ac103e61e183dd142e1efc50987bb09961edc1cb854f13b61e2c4bb87930f1e09cc10782090f46158437486eb0dde17142dd85bd0cfe1b2c327862f055a0ad411182250e8e1c1c03d83bd077614f409282c102b203e40478007115e051a4efc45908be1ebc3d58183092e05bc2b2819312fb25f437549db872e1e7c50987bb09961edc50b87bf07ba0f0c0458085016a0e6c3cd845908be1ebc3d584970816157437486ef0b8a16f433a8697072a276c21149ab9356153c4bb845f0f161e6c3c789c9006619f430d89de944712142174a1f84d61582509ca031425287636c85429427285c3df84cb0f6e28541e1806b009e185c3cb855d090a12243d98a1314370c8c23d4a138b0a275e4eb825a8a730b4c21944cb89960fde1fb87a689970f0c3cf8a15142e1efc0458089143a1eec26585350a86121436d44cb8f7e133c27d84f914321ebc3d984cb0a86) (ReplayFast.packedGroup 6 0x150c36c89410c8a266c126824f02d205c40938b06956708445594b27964e2c7a5a8c365080d2d3e34c85dc969b020c0408522852f0a5c48ec4e10aed1316262891c96932b6c0b787a881f303e45a44b4b803600741e7838681f3021c04580f908112d26043808b080d2d1e01380230725171e2e38034968b104c32e441d86d601243394007800e10725a0c2d308a610c2559cb3d16822d143be87b9050a2aca5a2c5430dc62d0e2e18b209683084444587790e6e1ed414282630a861b6436b89410c8a240c133899b044a093c126892b0aee0594093808f03c2019444e85af0c462ad40d14b3f850a2c7c555857895672acc1318b278ca2193c326862f0c8a240c1338a41049e2c9c1264b3d850a15e437e87011262170c2a18ab384c62aca59dc4550aa92ce624e855c966f09b459ac49f0abd27ce52f849713e62372599c1db03ca065a530c1c90abd05f620b817d0879198633085b102da2982598c45f12692cbe20c85b2965b0b6c1c74b2b83b2065a587cb0f028d2ca6317822495e3174c311826b04222bc2593c92b0aee059409381e1160b22742698b049647245c31c489991320892578c8e115e22c8a102c205093e1472114c013002a08a2592c19b099e13840d186230ba611f43d84b2384a605940d1473987661ce2590c285163f098c5524b1d8c3a068a58dc885081a21ca50cc09914312c665468772962f22ac2a14b1586d2122c28d4b1386420f02588c033060d2c3e2e88600961b043c0564b0b84c6093a134c21104d129ce258856c84d309a45394b09866216c2583c89d160b187c0d14b03896210ca4cfc21104d2267a580c19b08f91d5e3ab8802954709b42af81bf0499245625186e4843b085c55140ef849a094410e80ee8d6f1e4c00586b68eaf21ac3f58211122a09ac42782850eae18ac485864312061bd41278579076e287a3abc285160209ac52082670e92059442f87570dd2240c54685788eaf213c3d287270ed20844135824b0eae287c2428331078e173c54685790dfa1bec2f18645049e10bc07584510b6610544304b01909e219c501826b0422287c2a186d90dae1914481824f076e15e2578c12515e123d6108826b143e157c19888f50d0e03f4083824f044a18bc3234687879216dc3434aff820e2bf631a822495f7002c3454af980161b3a488c61312222ab247ac21111e92576009801112ba034257bc30b0f312bd6520826715e705944584af18422099c11285b7011e17e407748f584ce06fc47a862a95df1a8c2ee492787d2249a576c34d071d2bae0d1825295d310344044ae7901613644034ae59012134c4054ae38822103c2d74ae189c6218a56fc86509a6218a56ec5df0d26109256dc07d0102066256cc1db03ca064a15dc2bb0cb92b5e498864695ab21c4269886e95a710344224ad187662a52567c4190bc52b3605a87c4959700cc0cb4ac98bea187c0d18253011e03ba563c4a9156d2b160b7863514812b0e0b784289583105c44f4abf89ee110a55ec86109b22192133c21104cd2aee25380490d652ae63d687710b992a5e2a18a970db12ade227842e8977113c25d4ab58832197225dc4bb085d2ace3fa8aa51115099e1338ab182d6088a3c1c1830f052abe2638568955b004c00a8226953b0b142184a5391ce15d248ac915153a294c4344aab8b861c02529ca5310d52aa6258842e94a7294c4014aa783062a22529ca8d04960a1413185790e02170c52984bb08b610ba552c20905592a8e14a823c95430d841764a9f88a2110a54eca9d10d507fe0ff85cc953b2a343b986fd1262150c43349bb8cba26ea48aca8d122a1fb440288770bdf08443b986fd0e0218bc31d85c3050a098c2f78a40922b2a3448a455188aa154254dc0eb11612a664538568952f250439a4a9588b2153a48ac86b0fd6245440147a38f46002c34046f984121be2547ca8f01d90d261a4889c9527197437d4a918816197248ac2850e6a24542bc4a8f8bea227239ac2630e692a364358a8b909e0f8441f4a89842e08ea543c35506be0c52541c27f04ca0ab2526c81f04fe093a524c13901e5286e4ad805914230b5421949b783e207d40b1418b83161132465c1b1095a11f23c3c39b13911e0e20989b68eff222424788768ef7291424784228eef103421147638ec6220c24788708ee70a542bc476f90ee1fe450888808ed71d6c43347679196218a01cc08500711d8e244849710dd1d7e05a87ce8eb720fc1ce87d08eaf20642af826b10051d4e0e6847c8e9f09ac24b87491132157a3a5c02f005a1132381c47b0e0613323a4c16f11c11d061d3873988b2155239ac2110e4b05bc111471b84fe0ab2385c3a708be1552381c47b039e120a37cc21704fe060c11d86ed8c6e0ab2373c2d514351b960b688dc8dbb083c541400d8e72003236ac7210db91b4e3a086d48da31ca436946cf8e7a1b42366c7450d9d1b2e39a86cc8d8b1c7436546b78e2e1b12357c70f0d6d1a4639886ae8d1f1cb4348468b8e261a3a342c71b0d151a0639286848cff1c2c340464b8e1219fa014c0190051007e382801e80f3003c3254039803200e201bc019006d00d603e80210069002e0058078801b1dec00646dd8ec6003236ac78300191b4e3b5800c8da31dfc00646cf8f0e0032366c77700191b2e3af800c8d8b1d5c00646b78e9e0032357c7730019))) (q (ReplayFast.packedGroup 6 0x1d1246bc7290012014436789750dfa235c49882730a8a1b4c1cb8b4a97530024513874507c21b52513c7290012248c3698a27173302d436a4655926e1952028c72917320e8c00486d300a21c8405a8acf0786289c13e827f05161a143a2825b0b3229242c54b77848a154a398c01d12e626645bb8730913322642af4ba789a611d214dc4e90bad04ae14d823d025615e25d2c4a115862e8e196855c9743023c0764b9f84f22cd25cec54513b20e4a5cdc3a516952e661d18b4a972f2dec31f4b95817a0e425c9c2e314b52e462a185df0dad24960c189250a852e3e13e83dd0b1d0406159810105592e362ca85869717080453a851c97130a6453a8576970f06bc23e40c7828202bc00d8019072e031c06d870e970b0a2c11d4b8382de272e4e5854284bb04e412e4b818412064a5bfc4d914cd2df6104871a96f717ec52d4b7982de08245aa865105592dde228843096eb125c0064b738bbe1ba25b8c4a304ea15924e1c171138512d625a84b300b12dbe0c18415047e02ec2d9493d872624f421f42a7830602d4171803314b619e433e85bf0be219040cb80d3054e09025b6c35305e12dae17282e7113d2da6320853c96cf12a42174b65829610225b1c37306292d86107827313ed2d7e13286f896bb146c47e854283bb07740ad81a0944b0a2c1078a251141018e24b82090df61bfc48b86c300c614925adc9d516b31a5435f4b4f881a19865a7867486d70dac330867096af09dc0a282b48be708f458280938512175a031c4970abe09d413b82650aba1074195806306820d0c1a383450d0e172c4ea85f30d821afc33b865b078203b40498394883b157c2ae827704ea0cac20e4b558d2e18bc5a9c425168714ec11141338266053259fcb4f08452cf63d3800b0da1297e13c84a30abd27ce20882130cb91af624b840b09b227cc2bb86bd08761a7c4f389170d82157c152851c8d7b13644f9857708161af436089e714be08d42f14a7f804e2d0a35ec4d913e615d41a586bd004e15dc59e812d0816125c5a6851b0bae19bc53f84230d321bc42ae832b06d529fe1a5832906d527ce26c840b092e1bf437d86ff0d2e279c48b86c311ba108c4a88a5f13e615742af8b4d038e054c19681090ba6181c45081728d7b136420584970d7a15d437e86ff0d2e1b0c53f84228d7b0b8c3ce84d9092e1af428e8b3f12a21a4c34c89030de215dc152855e8d7b009c26c840b092e1b0435f86bd0d2e245c48188dd084625442ae855f0aee071c1658109167a2d0e2d88b24967f009c26c840b092e146c28e836905ea108c349869912061bc42bb855d0abe2cf45928109038616c259ec4d9092e078c0ec8a5f164f1a7428e4b2586962c1e096889c960b08f40f1823e85b70b6c1c94af7813a085411240a184e618bc34b822b0446028404e853b0426109421384a109460b1c45848b5882622d2015c00b00552bc61f2895e95d713dc2224acf803600741c34a1f873e0e6c42448af85aa22ba50bc08300fa2bda49fc3e50ae923d61f088408e9f16842b54643879e216a186c30d04521fcc14a87510e221e3413582110e9e23d437d82970aee24ac269893f0dde1ba43178643049a093c09380650c4623844cdc1550376068a49fc7510e221e3450b87e88e9f1c443c6826b042215e437e86fb0c5e245c3228a1f0abe2cdc126824f093a125c07e85d30c0e178c0af8175044517860ac817484530c34114899b0bc20a143a74911927e1ba247ac26b0422245c3228a1f0abe2cdc50b824f093a03f4343474f92221d3c47a49118a7e0844488474f8e9e09ac3d48acf0f5a1144590864f122e288c2af4acf89b22a045a648f591ea2d0c37a48f591ea0f843b08a168bc3266c14a85e083c3078444e45e18f6a1cdc3bc826b0422178437786e90c5e190c48188e1044a099c126824f0aee24ac0b2808f024e07841fd80650b66188c56781a28bc31ed439b85e111e9266e59f899a9593125c292499b84d6084439b87b5052a15e437e86fb122e191450f855f1546093412780fd0662174c358862f04221d24252846d0cb908a61868b3d052a2c1c11487b90efa1cec135821113360f941f38a170dde1ba4317864312062384133824d052e15dc0b28b04942f0f9c1f2826b0422287c59b83b7078a0f1c12785b10c922274380829693372c1c11488588ae7125c28d422984d608442a186d90dbe1b5c48b89410c8a1b0c4818a1f0abe2cdc1148223052e09a4242849d091205942b9824d164a15da2b9c269042209ac1148573169a172c578861d076e2baa3c0c6e90cb20eea2f7c6490de90c363ab899b0bde1fdc18687e907c21f9a186c3a304c60a1410885790e02170c37e862f044a0abc04c81410b3e0f3c1c3840908060d5419b854f061a08322f7c99b04221d5c2f78a170f021ef4446828504c62c9a50bc3a3160e285c4a0864f1641285e5648a170e6a210250bc3dd0b3e23c41e783ff06ca210c1428209163e136450b8652959308441f583e907c21d943d0828504c62c7c328864f0c9a18bc322890314820894133824f052e15dc0b280fb113a134c5644b0790ae17861f0884687db17841f64ad786b20bb2559c3d50ad519d60b786749337084455987f70f1a1d443fa87f3050a098c4ab8579052e15dc49584cf09a61fc44cd87ed096211f40cd824d15ae150a4cdc2630422) (q (ReplayFast.packedGroup 6 0x21c045840112aa2fbc3df808701c6022c025879b074210041ee80f9010a01a4033806b0b361e7c3db85c105b2013c2a186d90dae245c4b9838f072a0e74057878b01b602a435b88a3114228b43d5404f81f2166c3db808701c6022c025879b074210042bf8bef00d6013c2c045c181f2166c3db808701c6022c025879b074210042bf8bef010a01ac02783110b030b1416983230f561c0c46387b28237040c157404d8dce10ca025c04d0f762fbc3df804b0f2e0994043808504fe085c08d8a830ca218bc31d8931047a15140578397073e1e2c2c080da8237012c3cb821704fe01343dd8bef0f7e099403d87070f3e0e643758545038a1b6436b89170c8a22a430b824f117a0cc407e85b70c0204bc08d81468b03026411280a90f25013607c8599010e038c04583a3142a1002025c04b074a1e2c07c85c10f8616643dd859b0f6e1e7c1cc8bef0f7e150436b897311521b64355804d00d2019c03587a313ae16045fd867f0a761ecc4e489db09120ed4239404b8b821f0c07c859900961eea2e0c5c10f7601ac033808701c6022c1d184010ae20fd22e0c5c10f3d1d1e1ee8a208b8301341cc854507ef1b5c4818984809b03e460587b3009a1eec2cc85a311350136026804b810e038c045840101f2019c0258bd70f86160c1fb404d97de302c07c804d009e0e5c2a286d90d2a1d1c3e1859b0f6e13242e087ab06f610ca3a3c3a50f160e5c3cf85450dae25cc454890318161ecc27584e90e8e01ec1458a5d18122272606c3e11331302e267867f80d6013c19188d30cfd30263a38707016a0b6c11e8219043616ba07cc0f90f3e0e8c3dd83a50f16022c04380e3080a0f741cb854513a21b5a603c579180b04a41c84c038b860ad2600c49f040e14725ffc4e117fb0a642bb4aed84ea127c375434f869e2bb2493c9731206249a5fdc27d117925be019896e97f309942af4bf584ea0ab21a2c345069e146a5f7c79f17ea167c3dd859517de1f0c034806700d60f843d14bf7851622f25fac0e30ad52fce10482b497e309f412c4bef8f860a2c4ac87c297db07141564a0b8732282c4b34beb891e10925f4c20f0d6d0146028854097c3125c5f0842297cf1a645f2c6df0a852f8e4a982ae97c31a64378855c97bf197431c88bc95272a4c5584bdd843205ec5c24bd797ae1e9a5edc4270a76089a5ecc0bf01bd2f5e2a1808b010e1b5c48180e317ad0bc6178831497af10041ee897497ab121c2394bd3836212025e8c5b90d7524760ec891c979f090c01b4bcd8412150c47e851c951f043407943d58ad60f542608568824b0f041dd812501fa2a3a4dcc37307420ffa102c4a1137107fe5ae82050a3a2c541b381fe83b715dc495812103b622725e5c017002a10a25e4c0490d6612924d4c4211685231e2a188c713512f1e05580f28d5f1e2c00586ae978b083c11d4b6d862e2db41894bc389a220225e0c2b7047608f40c180b50fa92a9e3f0880710161be43fd42b790862a9c40a402b856e0e3a004c0090055131600484c4896b002425a4a9980122a6250dc0091435232e00488ca80df0024037406d801201b2038c00900e100b6004802c805f0024017474b80121d2a45cc0091171256e004895a87a700241e944ad801212b24c9c0091325130600484c091ab002446a405980120162453c009114d2efe19e82d6977b0f842ba4bbb86660c8a5dcc49711b92ed60048bb4976f044407948c5841e23142a14b07868a2c1a5dac4cf09b21d2c3484bb3815608ca5d8c5950acd1596139856486970e4c1a58390975f237437281671161033e05a80ce975b11845d5c3ad0a9d2e1e1d68a948a0f141c5c34ba98a0a16225cdc5950b112e66137817104552dfe101816d032527de131821113ed0fa61f4895e96971af40064b25858e103c2134af387c20e42567c3a30b32154a558c3e10af1048608f81210af1289e104827314cd273e156899d8abe254e48b864e925f078c497415d82ba054c111492f83ae0ab246bc08d11611d1625484328e2f0fbc2c3444b8c7619dc225401b8b3a2512004c0090e2e006c119473d8b462512398c3ab01b51cb61378ab08e5309bc111872183820ab2004c0090e511c76302817487b70d2c21d400f87b6193a004c009001e1b52389c1f705451c3e139828b041e1bf4380862f0c76170c111823b0e130644382c27305591b3e1078289017a08f22ddc16b15e504be2a2892f055d03861f482df071d01464ec8998803b09fc4ce401989a615da007c00f0e1e00241d28b9b0da6003c3878019159e0f0c139820f003a00242dd873d12a6088c028868b02de1cb459884330862116c228871d090a152c00686910ac608243748b7f14ce1cc44e787448033006c00c80c781ba038409780be80a316ec39e8273132e1bbc37a863b0b860144396816f0e250146107801d001210c422d8451001a1a44345820903060ad4063823e801f002402886cf0e420e7439488d70786002410780510d9e289c3698721016a09cc3848705001e151c36c86d7128222a44b98af7044608f4582823f02a62b3c1c989c907422c9438e82db0b5d289e00480510d9e1ca446b83c3041e15ac2ca87450516150c36b88a9173208f246bc0090d02002402886cf11ae00241ce86d491af235c145874500121ca402886cf12461b4c4d5c9ab132d235e5d488d7144e) (ReplayFast.packedGroup 6 0x1b5408781b102c221145d987ff041e177c20986e79852210a087c25f02c6043c0bc8a8e83ff015402b8a1a838706f442085430dae22a436f86c30db2245c36a879d0ec21c7c42381c30dce212c48e84850abe157441f83c30212274c2188a1117e20154259833b108a27e40d58c4904b603cc52480750232163c28884cf08a61f9c0ff882898931b544fc81ab053e002c1f788a10ffe08cc054837d029a10025f8c059099206c40b1825904be05e413e810f151f08cc5e287fe9423014c0d289f984b2097c14f80f293a71214425838313a5247636a85430db2245c0de8841108e070c373884b08660b541c1891d108a12244e9c8a1189124760d8847d17a6142419146e78386248c41f423588660dfc2b641c3908e06f442085430dae240c36f86c30db21aac48b86d5107a21340e1884513a6134c546857717e2066c0d286e7046a212a373c4cb09120ed423b4235879a20f44e983e507ce134c3ce87610e3e08d407b856d090a147423b891d040e176618d85cc846b01642628a108387213441e8847037a21042a186d712061b7c2df86d9122e1b543ce87610e3e06c411a827d0aee24ac2bc84cf09b213841f388d308fa210c2eb8485096a12c425980f7109630c42af855d089a0f140bc85cb03861f9a11aca690da906f62a186d7120627e42ec81bd108e213436a825f04b204dc13e80f30aee015426784d309b2211442188d31862062c15141bd8bb2213441e89f90a861b5c48186df0d461b6435589170f3a1d8438f8c4d10961b9c623825f04b204dc13e80f3151e15dc495857900aa03dc26783dd151a0f9c11a8845081a123c51a84eb078a0ed42eb8479037a172a11ac6d511a611f461883230a5e0dc4202852b088608d442146e78f3a1d8438f89af0abe15844228485094612841e3847d0b96133c27b85770aea210c09683e50dcd313642683d518972a344ba47178b26264a2ecc9f90bb2212c623856b0b2a20fa2ecc9f90a861b6448b86d50bb2211c12f8259026e03cc08788a31891176638b85010a061764005471784be096441f8137053a166c38b800a93f31b540d88845081a150c36b85df0a7e083c3ff88ff845e27e411943d58b420f5211ac6d503620df41cb88ff0816150436c86df0dae1974351890307ee08d42bb48ff8816133c26c847d108e1214255884b0a8223fc36c89170cba157c1108c4984661ffa5f6c2e307c220aa4cac577125626520e5c1cb17d91c860e38720979f03cc02c8137034a0962025c04b179d0f5602583d4898b012c26244b5809612d250dc04b1435232e02588ca8017012c00548b9809622e24adc04b12b50f4e02583d2895b012c25649938096264a260c04b0981235602588d4919f012c467405980960162453c04b114d311e12f8259176f04dc5db48ad830622b42a14c4590b62ac444a4c4380962834005802f088d31061ce8548987f0e644804c3d84222e425f5c40d17d52be60258af898770a2c4474c398306218219cc403080e0ce4106415b82b6150a61bc95317f117962f285fe986b1524619c27f02b52bee02588a708f929e60258afa921704fc53c469b8306102c0b784270d261a6c454861b121608ec0c982a504450f3602583cd07a201622bdc28b0af51a16025800b0d092a66025856b07b22a62618c359064530be287858e8a5f100c2978400985b044c0a64c2b89122022614c44f0889309e13287fa984b01d403b82a28c1318243014ba184ea081c15646dd8b96173c2eb86050dba2e2a58ec61d0b95056e37185c30dae22a436c8645122e099410b861717f22cdc544824f049a0cc407e84890b9624bc0ad8b1c824f0efc1dd81271741308e1f785010b0d308620689ba806f012c01b4c1f8df6229260ec20d07fd306e361851c839b07340444c198c5a2fe22bec65d0df615f260bc4e3010d305610b87fa9827206c0b787e2954f1fec1328aa69823208424b881a8013012c0044c0f8816108a5e1c80b1786201a605caef140106be0d78258981314242c34bfb83ee14425f7c04b00161b4a5ebc1f5141b012c5064b61892e2d82153c39b054d0c362b8830c8ef711a43bd49c38922270a1b5c08306d508a62b8822897ab125c5334b6b804e2daa186c21f06192ae63978ab8915f10345ea44bd897a22ba4dfc413137d2f462718576960f020c5834a818a0a1132348c04b00161a424c7c98f142b012c005874a928f012c4a34a0d801600b24edc9411481275e10b8b44937b09cc4ff495584d62262486c26516f923ce135855e91370a2c5e241c3838e070c0c947c3913a09d42d847bf82f224323ddc4510aa91ede3618a328f6709945fc895316f91eae0d8847c8f4f1bbc2af479f84fe26f20ecc2af056a0764105479b841e08fa3cbc16103191e4e13a855e8f1f10440a984248f172f4427a4707881a121c47f468d89f61a32373c5d703c713bc2bb81e307ed1a8616b83868cff116422145c187562cea2c0c1c503960ad22bfc1c304150fde205843c81f3255c2bb40e387ee150a045c49b0b95021e145840b0306295c21e4085895615b2025c04b0f4d01ee269806b95022752034c16f041e09cc50688a080cf060c350404f8956159a025c08b010e01ec3838bef0f7e038c07c804b0f360e8420083dd009e1eec2cc85a311e61f0c3db87ab0f3e25d4031878e809f012c3cd83a101c6)))) (q (q (ReplayFast.packedGroup 6 0x287c1ce8828993f040c15a4c9d8912147264dc821061a202a615cc2b1015326613f8826992f09a43434c9590c225944164c93906a1f645c68a5a9807082460186e297e72fcc3f74c9184a6093c0ef81a2991f2ab438a4c8d85c626b215bc81504fe0ada645c8230fea21f45af888a991324740b94c8784121fb23a5ca150317062c3a54b1f97de1a440058b1f151d3216112880494632fbc348800b0d1e28c40064c8384d6094a640c1a7090130561078c148f971f341cc87ca98ff05bc4074c6d98da158451a8a4a98fb31f426c84d310f131f643d84e311052b4e569884098f7212c4078a390fb931e627c847c98ef12242688a26954f2a9c4074c75847a31ce40a80b50f913126624880a98e3221c41c884b10fe259c4464c6f83ee161a635c26318d531b630b881a927307dc49c4c6b904a21fc44686f90fed2c9e3f9870f101527a64f48bd08c1308242688489164d05760ae860898b7208c44288911116316c4064c519046224c62887f498d331a44124ae595ca2042634c7f70452203a15bc2b70fcd319e432886110c622d43f5470d92ba1c32632c8890912223a585c2111615244e48987189827304c3fd4c63910e138c43f4b7984e62de245ac183116931863b1855e98bf09cc4024c5d8a9608ba62dc48911e5315e3b18c5710e9316614e829f0015315e4438487111931563f6886d10de2f444f48782957b2af42bb4c5383ee07bc23e4c5184522032627c89710cd313603b80750541258e10889629893201c3ff880912ce1ff260dc4130879306661c87ea98170b8c4df4bf190de138c436469b90ea21fc3fb880f041e1a6a5c6c87b05c620d25adca4510de104c436498d931a15e25a5c8bf04752c7e5a5868e961307cc1514135826a02fa0cac16f0329237e1fb829391be150a148c29105262272580c6ab0d3d2a860c08a9b89ce10f2547c00b0d9929b62098c0a839b14d40f481cc93230dcc4c84a498a0a163a50dc0e7153528460f9818c93f3122451349d78cea121c5ad49d392a62c7a4dbc5ef049d25ae1f78b8c9287125c2ae493983d614d20e8c5370a620744044491d8c0a173a36ac00b0da924162448c1a8e0b00cc2a4893901a10d4e1a982ec853713ac14d460984e624bc15682230e5206440c4860902e90a5e1458439082a0a5a0e2c2730ca21bbc37e8705055e22844cb81c503b6040c58448d792d625dc1d984628dcf0ab44a182228267102409983fe8a570e9c2308a36852f09cc10785770dfa1bec380862f0c76245c2e1823b047a265c4508729044a0574083833111ad070e33a89050e9106b614280f110921b54373884b04ca14ac41f891d0af20f740e18297108e085c0d6429781e221242d189450a9e210c2968bd107fe21141e884ac835b121441e857907ce15dc267892b0f3a1d8438f829709a6136444e88451086247c420855f035a1bbc12785e301d62b8a48fc4b308a22a7c2228c3102c2120a0e1c83d123a1b9c4258265107e14ac0788849042e15dc267892b123e211c2d189450a9e210c22d8bd110822114205847d0bc6066c0e1491f899e1e743b0871f09a606b44228b0104992476373884b04ca03c442486d502a21bec48b8c19090a158410b883d078e0f1437d8645122e1bf43ce87610e3e093412785e31546066c075846d0b9e21142d9848108fa103c20a835d1082210c5dd8451085914ae078852b10911b9e0788849107e17162cf89688a570e8c41f415b8e6a102c48f410f888a2a8422440f18a861b8c2e186d712061b6448b815b109a043c42580f1102a20f43ce87610e3e0994142861717f20abc15683c5078e072c2d881da835b191432486fb0dea0a5c2bc8b370ac20f9c1e283c70b99056e087884b01e220543ce871f035a20fc2cd884704fe056a0d6c83f021e212c078881504ca06b42428a030abd06b60788815021e212c36a81ad04ca0f0c1c0ca030ac106b60d688450a56211c2e2858b0b0e07dc27d85010016210c1c089d70db117161f783f10016140c2c481eb0a6a0dcc10b82ed0a86062c36c8b45108514ae1328a6f0dde24c429583ef07e2002c2e289b70b111716005894703de058a295c58b0b0e07dc1c0800b06ae17141ff43818262171420141ad8f3a1c7c0d6850b09f21424005884707e2162c13e815a835b161c23e83ef07e206b400541b5879e2ec2087c0f1102a043c42081b50ffe150c36b8bb304660e042b688a7108a103410b85de836b098c0da41c38c8e09320dacac50fcd04462098b90821f03c440a810f0ffe08d42588845036a044442141b5846a131c07888150daa06d40b181790a861b5c4548a46836b05840da8077136e1134222845305d906f628785888223104c61e410f9766131411a40f18a861b5c48181bd1082070c087884d0daa03c40888259034a286a088c27d0aee133c088840584be07fe09b80f281e3213436a805301e209f42bb8579099e0f7454683cd0222097c09b810d02c607cc0ff800a822306c40b0884517a21b9a078c6d504b2096c53681ab03620444078810d108a002c41f81ff06c610120ffc37103fd10161ee835f0aea1134271884283ff1004202837b086614ac218410f838606f442086d503fe284402c810f04b2096c0d580f1001614042c783ef107d043e0de8841038607fc36a8a1100b2150c36b827d053e0a7400585011152) (q (ReplayFast.packedGroup 6 0x321643a8c5f1909376e1398afc9bb313ec4664dd78cea1faa6eac28916d624f2342ca790df21a126e9c865092e217a2b2cbf90aca1fea6e8c63b1b1b36344304d619ac221fa657ccaf1039373e139822291d7117c4754c4388aa310a6e6c59f0a9d372e41087e3103e20944fc87fa988713ec621473984861ce26e4c29d037930be14e8c2e9b8f18ec4d14dc5890a2ada1afc35f06c6110a6e1c561092e317a6e0c1ed03e211126dfc8051b7b210451c87d29b7721344088a390fbd351e6a388469b73223c4ea87f89b6f06a4257847c9b4b369444a4db5906a134c4194db395aa21da6d2c28b1b4936c65e288029b5f1034269844899eb069412f4947954a1fe2467cbd7128e233c222444988e633d42bb402d805a00bc2244dad90ea22343fb8cc7101d36ae107880483eb112422181f50a252b7e56f886a97af11245eb84429b5311141b0844898b30a7c14e8c590dca1a445f78a79001a102c24b8d5e91b3090c46c4da78262101a043c6bd010e1fca6d2c89510ea22343fb807b110d3546440888f102235443fc4da390fe225440787f71a7e083c6d0c18313d9367e0c184d913d907e60cd81f88c5b15e4316855e9b3b1adc53c869119d21b2a6cdc1a9096a12026ccc3b108c6153a4ffc62b13fd2c0658084729b2f212c43f88390fba365615387f69b27015402984cc9b231ccc3ba87b10b99363e395876d0f5217326c6c81919521faa271c4e3105d338e671886089c720c427180870fc9362e247880886ef0c54189833706ed34b6696882093d31f8c043881a937f27a44df4d89890e27526a2cd45101527b64f685769b0f086c2d94c6598ca22026bfc4d11afd361602a80530991360e26884891afd360602988d498cb225444788890ff2319469e8d7f916a1a7634e89d49afb02ec1c94d7b850e08041594cf385ca33ca6bcc0bb0f35352e1438b6a852f083c14b8d4a9aef0a7c2c54d75841e178a6b9c5c3056535c6100851c9adf31643474d6d8af235ae13e8a689a97083c1458d4a99bf279c66f4d698d3e26b26b3c7d31acb27246b1c9e51a4d3586699884a9abf275434e89f09abb0eb422f854e8a6f21dc2588888852f0a5c5c243798a6e0de429946c580161b126adc33b06ed356624d817111b92dbe20b8b6e80f7121c03d4705873e1c1269ec5151a79323628285990b0e0fbc2c4813f128e113450a81ef0906314c19a8c30969708f405e80bb16951b765e586dc975f2f2c5d7436b97960daa20ec08308390a5e012829683b702040ed4bcf8a76323207acbcf01e908a610f82289543104c5504955842225524dac20f136934f621a8d3c9907084464147cb8a7e1f2a6abc07f01020ad26aac4db1139139e27381871835354e0478c909aa309cc0c182090dd9353e12185549a4f085c6934d3b9a7621926a6c21716d232a2685c86910be2184685886a9a97178c0e24b29965207126a4c85f10d61fac60b88629a8f21043ff87e713ae21126a2c805090e20226a1c9d50fc1350610486e68ddb1bb45e24aef95de2592635cc6b104934fe44684d9112934f663e84d1111134ee5af87ea9a73002c0064d378152090c1d580c69a6b27ac12044e39066138c41d4bf197e221da699c825107234743fb4d31816a08fa4dbc21704ca2fe413f89b6898f131c2194d2f904227543f14d2d90f632a43f94d2b90f232a43f84d299086134442342e785ce2802693c27f117933fe1968cfe9a4b201420588068a2301d403985109a4709f45524d218aba15841328c1096eb002c5ba868e9a3f32a443e4d1d85c6346e65488c11359270625589c09a33085c32e4d17817a2daa3adc98b0eb51b96005868e8adf13042b7449189221b9268ac43f046e177a689c7ed1952206a688c85f091e218a687cca90fd91c9636c891717f21b6448b88a10ff50fde139820f0e49075e35186c309ba0fdc0eb851c97a304740a346578cae2f42686c2c50851342e35e88649a13206410888029a0f040c0ec426d894609b42af48b39166150a682c0350331340e03f8081056534061a1843a8f27128c3c94181830213bc1fb4cff8662108a08dc6e30b861b6448b8277023615825d1c9170d2a12845d18c0e99fb009c012843e97eb080c5fa4cfb82de2faa67cc9f10fd933de48286fe99eb1ab437f4cf3882a10ea480c917145a23ca2edc39905c6176c4804cf184d608441264b2b83022caa677c1450b9933b663e857699d70a2c4494c8d841e1ff464687e099d3060c3c1820f11822e12673c1b102c524a6494857699cb002c36a83990d89338e3f5878310c53386139880c99bf1f9c42188450306306a66ecc1b08820b8c4194cdb99b61ddc4044cdb8eee2b0c3f84cd98662157a66bc27f1035335605a879a99a7165c5214cd182de2f9c2134ccf86be0d8c2264ccd834a058a665c84d054e1f7a664c20f14d931fe63f87f6998f083c5a74b2f965e0fea662c88d09a62252661c27314dd33060d8826098ab0a2c62a4cbf90861f9c60b8844997b20c41cc8842997701bc038806d163d32e643f8875111a1fdc65bc4d9010d32c66588894996b1364659c70f130932c64138881111e2d7c3fc4caf90da1fbc39a8806995b125c3d94cab84122f52654c183148d329e2b08265132e1fea652c26504e61fea525c5610aba292c24486171041328e3ab8826994302d410e47cb8f96) (ReplayFast.packedGroup 6 0x26b43538641178a236c35b456788262d9c3654315801600bc17f86e508921a4436a82a714f10bfe00586d505fe1abc53c82a70d22115405a814f005e2afc36583150da60ff62ce8992862b2a3c00d848f144a1ada189c20f1c290bfe17f85a316790bfe1d589450d22102c1d586d5128a1a44171814f151e0a2c4bb8a790d6e060c4d688c11789053e0a786e508b628dc1d18b3c829f310c348800b08161a2c621869100161b541718029054e26b4357869f1a6e2fa432e40df830602d45c989e50f35013e1d683fc805b0c4c357802d1a72002c1cb83150daa013c5478c430a56165c51b89770d221b1422d8a790d6e060c171868f129a05bc205869f0d4e1a5430d842705fe0652027cb3d062a037c18986af04861adc1078a790516002c1cb802d1a72192c03c801f0b4625143488d9d030608ec31d81c50da60f3c02740df86261abc0168d39062a0e5c005802900122cec06f80dd015228c408986d3029e16841e7804f1b390c4e0168d3900160e5c18a86d5005e00a41cd86c507fa2cf2016c3150daa0c4c362802d0ace0e6c59e86af159e167c5478bef14630e5c005864b005201e400f800901ba02a404c86b70d0b0a2c1078b288acf00b418a83970aa500b601683130d8a0c541cb800b0052002436a839b167a1abc06d82430d6e29e410786850da60f3c2b384c5114e1a3c4f7cb4f0d951a16016831506261b1400586d507361abc53c82430d6e145401782730d0a1a445eb868f16ea05bc5bc46858d6e0c5418986c500160e5c36a839b0d5e09cc59e820f001200a406d8515086a0b8c3428d9914da1b2c25a843305aa2eec6cd8058805b0c4c36286d507362cf435783150b322a3c2a5800b005a1a442cf8bef04861adc65a8a788627145418a8397001600bc01489ef1462152c18983771b9a0b4c2cc802d163d28c656086af14622fbc28a831511d6002c1cb8a9519761a3c5ba86d50d22102c53c82f300f2060c05a8d5f099e136c2c4827d04822bee31c863d122e1b0c7024ac193de0c544758a3117de0e5c54a869114f2002c347824316c21ada518ca3112462cf2518c397062a2a543488a79001623ac518868e93df002c18a870b0d1e1d043488a7913de28c665b8a8e93df0c545678b3c91870f844f743fd88c22d8a18ac00b062a003457c83970052002436a86d1073a1abc3d180db07fa2a3c1f08bb51441036e053814b01b50ff61cb8af900160c5436886d5073a1abc014802f19ca0024461831112462fbc51883fd01b528c604c80a91bc61ada461c00b001a00bc50682c505a60dfc3478543118e1b643658695150228c44538bb0862b2be41cb88c3062a2be400586d1072e002c0178029158233941b9831095830b14348800b0706339422e868f14f2150c36c869511f205bc11986b6862b2be46728397001600bc014831506e61b42461c00b005e00a467286d106e6115c18a41a980a606a457d43798176230c220843f09ba2b0202bc37900ae074261bcc37150538be1788075150e38b61ff8407022a0532715c31d09ca11ca5bccb550f4d0dd624b8b7880af0dd402b80889c5318ec1be419d833a09321bec7d11a4e206200dc37d08aa2f7400d437d86fa08ca713c4551c4b168c1d1854e89fb097c12c81370e250d4e176835300ee13f264cc28b193136065448c7304811dfe3bf88949897214442d848f10a91d7e3af883c89fb13f40e84bdd88aa360425e88b197660162224cdff09fa2f5a00dc54f0b46006c434855504861f4441f8a3710d60a2c3f587a50ed21c9c42f8c4b099e13dc712857710c61bf437d848f081a18ec48b892908922f7445e8793135e042419682b9043622c2625c54f0b46155451b82430fa220fc05a886b051611140bc82410c761bf46254e25899e13dc2bb88630dfa123c34b8776861f02a412183870aaa0c3c69b42e183060b8426d84409b8337043cb4dc792ea0a2c6e386fc9c47200c710c28b1345022e24c808a87a715ac25c83d29c3f19dc5c948dd874637320e0c16f092e2d520c8c8dd0a3a1e3c0e081911911387620d865c965309cc5944cef855a0abc0fe8cee9c37085404e82269c331a545f58917081a26bc110865c86af0d5c1b184069193060c46489f09c2f167c2b4400f84e6082400782ac8e1309cc1458997038a1bd4317863b0b86088c3848b84994f087c6534e1585162fdc709c63b038938462d089b89c1f134c4c24e0d82f2111a08ec11f023a08f2587cb410ff91d4e080852306862c3a257c4af0ea614ca705c3651465382624984950b9d1b2e00586ca9c0f0e642a04e05883a28ca587c20902fe2c3c1594e03930608ea700c50f0b0d37fe22784429bfb37d411e4dfb8306065a6fcc5cf0b9616cc6fc80bb1609081e103848d0a3937e62eb85ad01760d2a6fbc27f103d37d613f88189a0b08246824bd788a22f5a6f9ca47103107e60fd81f89baf218c42f8dd7100537c601b831692b7256c3d74c859b5632126f7c79116921e326f6c7f7092e1fca6decdbd1009253e43a894f10fd335642587dd19aa203a354c4730d5231822c2c1f10b0a09626f5c887081a21d26deccd71b7937a625a842e9bcf229c2b64953966e254c5d04b01882613442448b0112cd37964238d270fb11c9639285489bc7083c6ed4de190ea203c5c187f69bbf22344ea87f69bbb2214439848f1121))) (q (q (ReplayFast.packedGroup 6 0x58660a862f02c232ba08ac33900aa045460e48e78fe2123c3f648c9879e26ca453c19f14351f2e05a89c913ca08723d1c6f90fd51e064608c1a8ea71654152431787de0c5a3a5c24307621eea372c5910b161624288836386c60fca36ac27d0b111b4e24e8a1a862f0fc40054281904e2aa444a842f086212d407b84a9111e121413587f90d9a08443e087850e860b4c41d88a10dde1bc437a8209144e18bc36185c30a4a133c39682b5128e0da448f811f050216c418b88808a6f11a443b86cd0da61b5429b88948dab1b3436886d3836210b43458bbb17a51b4613984850952223c45086f50b8635ac4a346cb81a6035404680a48d8b1e042ae46b789b6340428d46af8a2a36e43fc834714650b262d782c90b611a4646089f08d1f085c5b48a888d1711f41ae8480866b11f4241833506451a0e2c38589148604fc0054681891208244ea8777146a133c26a8525078a11141b582fd0c9705e44ee41919ab2126c0c8461f84be096409b82a28c370a7c14e800a8bb7105432e45c78b36308a2dec7d9073a211a2cec7cb10921f6c1cd88368acf1f7c26987d68a9b002c0c68cce8a272f2c3954071888a36a4289406f89a6222a036c06d00e201bc00543bb84fa36ea160c3e110b506fe1958a3282bf191c34186ef049e09341dd856302be0b0419381bf1435139e206840b0fae32343ea44b7903a349c3ea4405842e20521e9c45d12690e3629f88fe86f32ac41bbc8e715e50cf62ba81e70af10cee30f85af01d6324218bc89d09b62752178c00b07de3022152c569156613120e7c5bf0cce277453e8306836b0f844ba41b38b32153a0d2c519056905963f4873510a1058631d85e30816344a0a7c8411ace206a049cc4d0b120d8c2c54009801215b40498bb30989024e0b280090ada06940da8161029e22c404988db067a0cec01b822f0a960c5a0a7c0930ada16442cf81b3045e152c087814e8367229c25b80ab0d4105860f68161036608cc05588a6836b024c2a6822e834b024c004856d0b3a16442cf8259045e097c09b804b0a96153427e82a3161201dc6ad844505e22f1c5df838682cb00242b68053039e01e2004cc4711720694004414f9a922182049c5690ad6311c0e788b8801301c4037806d001101e62028258805f2a1c1bb402d905e121c419400b801600bc53c80790d22053c5478165001a1d2c267802d0da6024c36f86c313aa12140da8b3c805b01e4348814f151e002c017874b099e05940068a0d15021b2c53c800915f200b42a284890dbe1b0c4ea4193899e11320b2c14f151e01e434884fb1429053e145800b00122be401685450dae240c2bc86d507c21a02049c00915f200b42a4407980122be453c802d003e2a3c2a486d71152240c36f86a303060a2c1208b850a7625d421f838d0da9007e0048af9005a151c36c89410016007c347800915f229e401680790d6e083c2a3816f04461b7c36b85bf1152060c5e282a5032501e600488fe803f053c5f7816500120de453c800915f200b42a286e30b861b5c4b986d9122e1e8c005864b00f2007c1c0855f078a1b441e3859b0daa00344728129093e2a9426e80930b9505960048af9005a151436b88a90dbe1a8c53c800b0c9601e400f818302ca0f4c00686d50252133c26e858904fa22b4120853b0432086c68b8d1482531b5c45481830dbe1a8c21e853b047e08ec0948415088205f44b985bf0bb602d405d8b6b0b5a171c59543d3895213e4026416594f2060c0048af9005a053c5f785450dbe1a8c365841309ce306c21f834d02ca00241bcc27311fe1ada0b2c00915f200b42a286d712e61b6448b87a30016192c03c801f0702157c1e283c7092a16c436a889d07c62e520a7ca7900122be401685490dbe1a8c0a788ed0d9622d44c98d38829f165459e40dd8b7a30fa027c3d30ad100a61f08125071e0af41904009967a002c0a78a8f0012013c35b828b0daa00b401487a307c22ac437e867713921abc1d8824301520372033c1830aee27b437e853b00cd013e53c800b009e003410486d5029e2a3c016864b003e0a2c1078bb502ca1e8c1f08ab111860c5437e86ff0e0202f433b86c30b861d4c1c74165829e2a3c14586d5147218ec52a414f967a0e8c005814f0d15056e108815a829f002c027800d029e1a4436a8209167a1664016864b00f2060c2b380b5017602f435789770d6e0de45e2827d050e16242c584cf07ba186c5b5841702ca232230dca3f08810de636a80bd0306002c027800d0f461664016864b00f2007c31e863f0b7e1a8c2fd819311ca05bc3728d5d0d8a0b8c4d6841506f1159e0a786910306002c027800d0daa08243d18b3d0b3200b432580790ace17ec1c9839107ba0f8c30c863d0c761b0c328858b0b0e09f426782b30a4605045a84619847e090410d82191a95159e0c186190c7e064c11f824102ae14ec10d82871ba9053e005804f001a1b5459e8599005a00bc5068a8117ae1b2c3478487029e1adc46c8a950d5e1b1405a803308921bcc3638a3306ca17141198bef185a28d41e18408889324dc2fd80d3072205041ee8338862b2bcc1f08a5285ff382c188414f841e002c0178bd70d1e013c0068a0d150227ba027c00b005e00a40a786c5009e2cf20a7c00b0d160c54357800b0daa00bc17f86e508921a44171845b029e2a3c14581830ace) (ReplayFast.packedGroup 6 0x23643fd838b124620921c5cca513fd0e264f488190b460e8c1fe8825103a209c3f18183071227ac230838b0aae326437e870f0c761fec1218d8093d7207440d8815104e102c40982e3135a1a942fd8c0d102d0e2640d87e3102a0e2437e838b902a209c64c8ab1102d0e2640e818313ce25341c4838b103a060c4138c991a6a25d24f4c821103a209c26c89e89313207c268881b090e18b43f1496f841e0a2c6d048ef8b3e013a3eccba303c617323d3c49b04de05c45a947318a862464451460d8c1a0622372cae3084a108c0b482c88bdf23cc2f78cf0852311dc23c84d709aa2cba0cec2170b6616bc1fd8291033906462c88588808f011c0c846a988d21aa2271c57109c51b4629d8b6e8d6f102c35b46cd87fa1b92316c40b1abd15962098e2a8a6f0f3c70842ff8a0a11ea06ec88d0fee25bc41c40318a6e12c442580c7112200c43ee839d0952223443f84850aca1b7c36b86c312e602d406e839310720b6416983a10fee00dc17f45659096224462087dc8a6f12c44344031896221a425880c7112200c425a4343814e0f444c44031909621fc05383d1074a0e1c169883907320b8c01880af01b900c605383a507a20e1c16280db006223ba0d3c537034d08360868a2a827700343ec41178fd2367c42940c78962045c18784a9090a031c64c8aa9026a04ec36886cc827712c408b848509520c3c14580c79b46354409d87370ef21ed443d80c7101504ee6a8813b00cf019c403413b914209cc374862d12060d0c2bb41358516225208bcb31095212c425a830f041a1cc40538039090a1e9c25981350276374408b86ef154e0f0c2b28c6a827704d403680bf027633023d3c4a9096212d4187820d090a04340368a2b154e1e9c63547318e6220fa3d3cdd1194a1e9a398c82d100621843f580df0fa11a2e45088028967029c398420d861e12d425984a90b322b3c1e883a311d609140a5820c8a9b1534423463190321f446b2883e8a9b212c421881516be1f9a178c59908560a7c14e82f0885716642c585890a160c5a201c39b1ac90dfe48687ee868713644a3430f976612d2140c3430881069e1408810801b003442b40c79612060c3f9400d91b6202c107854d0756003443281b30c62223a006c9eb111e031c187854d08c610ac4328599018e0b541bf87f30756031c46d880b041e0c3c41a854d10f608340a58059108e0b8c00684031106069c3458bbb1901100e2098b451ad10836201840907de08324f5c8db0a9a15c4405820f0c63211c1f089ea818f0eac063888d11b6153443d89fb001a12e457c838689730f5c45c84b9076732040d3868b0645031e2a688db10160eac1d980c701320e1c1e1800d04e618c43748abf945a158a318c87b0fe6060c10788a90bbe34b45e2841304fa29a444140c7818e236c40587f30a9a21ec0c1830f041e2afc13982250c6218ac35188a9178a09f42c484cf08822e344234abf91b6202c3da87790e6e1a1444740c791b6202c187803907561ed43bc8737157e152c559888f15d2031a55fc3ab164e1fcc46d880b0f6a1de439b888f157e0f0c3844abf91b6202c1d587b50ef21cdc57483868767236c405854d10f61fcc0c1830f075620d443884630a9e06545e28ab318750c3e56083b30a9a21ec3f98b1f10e2102c55f83c3061e202c13989fe957f1fcc58f88711582283c55f4b1f963e0ecc22f8b278366219258fc7f30a9a21ec0c18ac10f6a1de439b888f18762afc584ce1317892b9e2058ab115261bf410c821b0c76279c1208d17129927f610789fc93d71fcc447887b187625d44f588ba9583211c4468abf043e153443d8ac1153227ea560c20f0a9a21ec5608871081616444478c3b1526215a560c3b308be37344324a8f814e0e1a2a6cac115ce1534547888c95f3029c6f3454d8a9a223c10f884710ae0f84593897495d302643424ae78a9a223c3da87790e6e30ec57088711302090c3f9880b041e05bc53d888d10ca385c027848511062b462068adc93fb05bc53d454d95662b9c44689fd0a9927fe107816f0bbe27fa2a6cab315a200e457088710fe61534441840d15d22b76107816f15b915362828ba9191a28a452a89e5053a15341f9835b11a52ba669b880a95cf15645598865076232344bb88f11106315c4058871081a22846ba86ee95c30eac4784a0f84e6083c5074ac190161ce401c8d36957f236c4054ab38b32219253dc1c504e629ea467c13f119d2abe4308ae110d52aa6145881083eb0bb40fa4a8f8b3e2192544c3a7152925262c589491c020a7c005456b8ad62abc45c49fb87fa202c3f98883041e2d140c18ce9082618e434f888f117610f42c889fa950f167c1524a7d8c76178c2098d2b103d063e0f9818e80cf10d43f0881115ce0a2c0334709841e1c2253cc20f05161b9a0e0c8a304e607043774115822a0ce60988338829b202c61387e11956201208ac339022a0532536c5090a16002a2ecc31d0bb129565d48a29027e024c1f94a5387ba25fa17bcb5b0cb9065631e86a30b7e18e434a840b030626b40b7819505ee23e251fc841102a1ffc3f3815b108528c641787fd10261f940ad8830944b0a1440b4a158fe21f9460587e68987130c45c4a0d95d220124f7c2d91c1927962c4813f0b0d272600583f30a0623324c9c827042220424a3c84307c2214a47ac8f510a1)) (q (ReplayFast.packedGroup 6 0x32344838c87186d0076438898700c6257c402895310a236ac395876d0f5221b437c85ef08d2007420a84170da618bc31d8225044626d404685aa8da7191c3778b0b0da6228200ec9530d1e19742f185df030e061432786470dde18ac00e824d1142089407f81a3093a2c722f7c86d10e2254c395876d0f5221bc0fd8b5b09a21aa42f789b7063e0c6c453498792be36ac27682f116b62dcc630495f8fda171443a895f10e2261c27682f110da21bc0fd8d7e930f171443a895f10e21fb446c87d300c62434328863b1a4e21024afc59907461fb446c87d30e7a2eb4436882f054e2102475c21711791d8e3b18d630fad239e649884691c720cc53788348ec720cc5c987d68e13166438446f78b32334c37b4709837a1bde18b858a8bdb166447887e1191a351427680630b831ecc40544ed8b3212fe4a48dc9062d123e4ea83ef8dee2ef20fdc55903f63774276877f120e17b41f785c1091e1ec43ba898705161c2425f89fd11cd1c262ac81fb1bba17b446d83ee89db15640fd8ddd13d613b429587628bdb15640fd8ddd0ec6257c29ac55903f637743b189eb09da03044838d1108c20dcc1d680371c5d07ee0fd8535073a17b229ac1fb0ab2150c36b897314ee25bc3bf8c4b13d613b447188eb0ec634441b9859b074214d41e183ff062e17b40e988e501661c2229ac5430db2245c29f899711fe12fa059c3e301660e420fdc9eb09da0fbc1d485590a861b8c2e186d9122e25bc3bf89eb09da1d8c2428d1106e6166c4c584bf04e6265c1e183ff08120c5c0a08503056a07ec29a4a9d84ee0f1c1c04a778ab2150c36c891704ee15841e38c4a93d7241c2ac89eb1bba238c5ad85ed146f381c17186df0dae1a8c4b98d15187d10ee21f81e50875283e2778bfc93d727ac2f649fb97c615824f5c8e305c6241c5ad87631a22168c47389ad054e1a7c1f7865d041e0ec425f49e9879a26e24c0c3c714ed238e48388e292670e644dd49078ec615644838ddd1266257e2d18d10926715643b189071bba24cc4a2c3ab128924ce2ac8763120e3774499801b097d24ce2ac89071bba1d8c10f8551848a1542341c59712920d5434149078ab21d8c688896f0efe13ec4c4890704fe1d8c2ac896f0efe13ec4af89330ca1257e3b18d1113022624483898711d6340c0e585b10bfe150c36c86d7122e22a4636855b0f3e0abc4af8bd09313166c52183170b0d260608d854292df255c14585590bda2ac4625495f816a17b2483c81f091e206a475c4a1092621ba471c86d091e21e236aca370ead170629f88e710da060c2ac8ddd10da21bc36a85c1048636ac5a246d58ab237742e0869f0c7221b45ad8763048633e425f84cf17e22f142cb86d48b8315646ee87630b8215644c0859718aa1dfa3e4c2191c391c26316886f09463642316c495091e363a1f5c3eb180d17b6422848f108113b6419848f105d12fe6c5880487df1f5c24787d287b70c5c2c64389897e1eba1bbc95f09da0f6a19bc39910290b5e14581c484430f9c14785788143102c34a89170cba2ee4110855e80c70e24031881906ee0b5a031c81b06ee0cdc1c48c13048a1d0403183ef120e2062031c3770f920cdc3fd882500c61bbc38c87950eb2028440943ef87462062031c3370ff6018c653882486ef20643f183ab066e1fec1bb85c510490dde03183890e321e543ac8a0f0e12206c413859911e10cde46d83370b8a206219bc8190712389c412833705af11441d181b3104e2cc440987c9102e2054639839b05ad0dae019845113ba05e42178385090a133c49443378fc6208410483a30f92018c38c87950eb2206c6088d210dde1bc437986f50d2e185431d86c30b8634bc5198b57068e034419b8bf506ee0dac2d88033113a05fc4ee437780c60ca45f0853b18e90cde1a384cf0f920e2421a87950eb209f464c828b050e16642c6878b170e0fbc3bb8813102a31cc17d82fd0891034614481430565018e40c80d10b3e166441288271932018c3fd8817102a2ac438787e280c70e2440c83a30fc603442cc88270b3e209439e88210e321e5440a833705e62cc440d8063036a205a19bc815103203442cc88271026236c3e48c730736205c16bc377036903461c4881907461cf441083c3170e23c440987e30c5a236c3e48033102a31cc1cd82d7070e026405585c501a204cc41285ed06ca30443db42d785ae015419b81328c5b20641d1838911e2206c3fd8c150fc61cf4410862d104a2d3c54c881e8c5b0e2440c83a30fc623c440d873d038220820e7c033153a073a1d8c3b112ed155e45d853b13e10e2e22d88e287131f8c1c5881d07122cc42ab438b903a1f8c1c588210ff618b441386ed89b225ba316c62d0b322062316c7e3182a20741c5882103060e244758813102a0b8c316881f0826134451e8dcb04fa248c366462d904208243fd88ed104a3294376827d085620621c5c7e30712207422d838b0b2e14ac51b862d10260eac40a87fb01be1f221c5c38b0ff618b42d188188c5b0e2440e87e311d6155e40a881311b60a9c3e4438b87fa209440e87e30306209c38c87950eb23264584438987161f241c487e3103a20542ab852b054e204a2abc81d0fc6060c40d838910320e2c2e28825074606cc38c882108c630444c482f30c5a10ac26d827d15f636021c5c3891032207440d87e30816) (ReplayFast.packedGroup 6 0x3641d1838b01a600342cc83b10366117c05787fd0fc206f440740af803a058406c80d307460e2c00681b308be02bc3f282e3199102be0b08413074600741c5859911e205340e18511099e2a1c06c80d3001a06cc22f803918ee20e463882e30d4e083c0c18a3d0c8209f411f858b015e0c5c06d81f102d303cc130416181b200742cc80d3074623c40a6838b001a0ec40d9845f0eea1ec4399885510661fc443c880905c6083c0c1816103862a1c2678887144e110424e849f0d3e1a9c57789170c821b444cb83c70b9d05860c1820f10660b8c39987b10eea018c6fb82631952346c31c863d082a105c4a086450d461cb4526824d19ba0b8419d80e903c103660a680d91089053600e8599074606cc22f88f107160bc421580c70126314c0a640d9803a166406983b10ffe0e8c3f388f110860e2c0068c77150e212a069c01d074606cc22f859911e20e2c06982f10856031c6268c53062e0452069c599074600740d9845f11e20e2c06c8843106221e443d87d50fde0824019839b0ea602d46cb81610386133c0698c9c82c3018c25b86371505036600e83a30366117c1c580d90fe61f9c3f287f10f8a259c1718b7b0d49036600e83a30b3223c41c580d9108a211c694820902d2327466f86c081b300741d181b308be0e2c0b080d9106a360c2e2883881b303640b0801d074606cc22f859911e20e2c0fb806303862a1c2678d9712ca06f435285fb11cd07de17180d91a3506f6304896682c300741d181b308be057c41940d9803a0e8c0d9845f02c203642cc83a3003a23c41ba40d98b320e8c00e81b308be23c41c580d900c6070c2678161108620c443c887b0faa1fbc019839b091202d44ea80d38d821b1c2f5844901a605041ab4161882620cc3f8884502bf0a9c3eb415b89ba355206cc24b01b219440ad837f10f5056e209884508261d8a06cc53b0c7629f425b82b6803b00740af83a30b32036427d850f0a1a1c240a6c317001601d419c40d982be0e8c2cc81b301b2162c0fb814d0a0214a46d3800a829b0e8c0d9801d08c503661d181b3003a057c18b850308c500760af801d0b32036418b850b0a06143c0de8063029a06f4031815f01b20c5c2878503099e007446c81610b8a056a0dec15f01b2161418b414d92d2053206cc5c50746166454a8bad0aa606f40af84cf003a0a841788c59053e2d6c1b7835706c20ffc71680d907860ec40068311058a2f8434d42a18b320e8c54a8bad02be06f40fb84cf003a018c1508131080e0d940ad816107620034652849714c9056e43f87f70816056a0dec5990b15056e3488ca8829b056c108814c82bf0d240af81698b8a212a0afc15f11b20d242cc81c300c60e8c161801d036606f417b8e2702d20f742e2883908061f721a4c5990746070c0af82c311b200740d981bd05ee389c0b483dd191a018c48383490fce1ecc4234349842e0d2427387c502761974327890c869309fc10b8bdf1aca10341cd883285ef018c10b84631062210c3ea8d27073618e46b28a5305ed06f60318217081609fc0de87c517be1f9a161c15f0b320e8c0d988d90386018c00e8bad08b205841a4842b032221fc3fb888d04fe0b0a1bac5c510fd0d262cc83a3036611642c3831703de063c0b1806c8587018c10b8bc10c7a1a8c45a85c5110d0586031827f0ab215340b081650fe621ec0dec40b1a99059624b8bf882c3099437786f50c76170c69682ad041223ac3e2415f837a059442985990386018c403826304fe00743d6872f0ee213b41d1855303660dd423182450fde05841fe89ff0c8e21fc5ad8cf112fe066c1ee847d02be14b425683c316c9059600e840b0b32070c031816502e335343f041698b1a313408a4165803a13b42cc83a303660dd40de81c30816118c1fe8d6100c628fc2f185dd0cba177c51886470d3216fc35186390c560b8c577896d040a37bc67e816511c210ec0b4817104fe1b3c58580e7143616c41638349058513b62cc8969074606cc23085990aa60dd40de81c300c6007429e8245001a158c2d587ef1bda102c27645ab8b32070c03185ab038227dc43f45ab885616642c3831703de121423e4563901e1f8424b85c08a7b16641ba81bd03860e8c0d9846100c600740adcc5716b6056c0a6c14d101d056e0ad84ed8bbe1a4c3748425114631fa0adc7f302b621ea1bac59903fb30540e1c5890b0e0a7418b414d978605320dec4ed182a00740e187e1191a0e8c3f8840d0e7a1fcc24387e90ea21e343888599170e1f9427680630bbe2cfc34982c7059610944e18169143607f413e81bd07b507f629e86491615070e1d1859903861cf44b485628387070c2cc896904fa323400e83a30e7a315c56e8deb081a0dd444141c389da018c646801d074616641ed819100ee1cf45c3856303fa212c42381c3108907f600e8c8d09da018c62b83a30b3207f456e813b038237aa2b1c3a30bda203a0fec0b518ae2b746f5840d0e9220cc3198033073611220d1c9d31985007600e81a30dee26242808d6e8347335c031895f003a0ff443a8c5f100a36ac428872b0eda1ea41d1859916ee1cf4060886d0fda343c31c863b122e250432285db0ca226f43968cf11616055450d80e701d203ac1e285af0b66158c2ff86210926051c0d181fd0555007600e85c510e90076438895f18be261c0318cd7003a))))) (q (q (q (ReplayFast.packedGroup 6 0x21a456f83a70595029641f84cf01360ce456f819110d2042c19c809b014a1e94393876910c6033c0a182a51005050e24484cf028a083c37786f10bc618ec33b86ad083611bc23886cf08860a4416c8d7c819f042c4318489105a0ce404d80a511b61fac40181450dde1bc408786150d8605e44ee83011465029656f84cf01360ce40c88869109e042c56f84cf01360ce44168321028a1e94393876910c61f4426b84d507360cec33c867d0d8617c432080cf0286217c4d7827704ea02920a1c1cf0fd5033e244836914661faa052c0b50b9e172c2f385d70be6050c10d80a5019d0cee1cd87690e4e1e9452d80b305b2175c54f885f135e28d413b8275078a172a190c6ef0cee1f4405a839b07222e3c22541919476064409f835f07e50bd6698884c859716442a742a5848625c20a2ccc310c5042e06282a481cb17442ec85f901da0efa062c0c5108e03142b8809b187631f409d84cf016a03941f08ab10dfa18ec33b824113de0e52062c5710136134c0858887018a0eac2a787f1059616940e0814515a90b2e2b8809b1a9e2b920a2c0c509a6042c44387b10e661dd463e8571099e1d2c1c28ae502f20a2c58440c5813631f426987f104120a2c0a285710ace042c44384cf088a05e41658c570aba1bbc37a86150c76170c4ee8241018a0aca165c4d3013631f43f8828b028a15c42b3810b110e2cc42178db5090a0dac4be855c828b026c26985710ace042c44384df09c20a2c3f8820905ea193c326891712060b2c0a2832104ea2cd20a2c277028a157a190c7b10e660d8434342f597422d5c0688d9105970f1442a414594463182085c5710136237456f40e590ae134c42a409b81360394057876710c9026e22c84510136133c072859113ca28ec05783f3028a00b40858864805b20d441987e5105e00b456887fc8217042c46d80e508a202bc3f5886310be331c401410b81360394267859113ca28ec1ee8451015e0fcc08581451bae1f44349839b13a105162c880090125042e057883e81cb2b7c2e2809b8672114419d82cb015e0c84662833908a20b2c0578db306760c842068c5705ea1de439b87b5027620d43f98857111e00cc03484eb09d20d5c37786e90de61a5c4818beb0eee081411082c302ce05b416383fb0b9616cc13b83c7028a039404d810a86af02bc447883502761ed439b87790aba1e4c1e383c50b6e16c42e585e9113a0b0c42381430dfa0e6c2f586ca85eb0ce422882cb015e36cc19d832118ae00e426a84d309ae1fe40b0885d04122b9417a8a35135e0f1413a835685eb02bc41d86ef0de21a5c33b86c30eee28cc17d82f51a6e21344d287de86af02bc41d87c10e861e1451a83c70b6e16c446d85e9113a1f7c0a1884d00660e6c06886550d950c860578db318ae220c44387f110aa22240e0820909be138440483210aba1e4c1e383c51b22211414788db14ba159c38081431ae50c8644180af111220cc37786f10dd21a5c33b86c312061964519836906ae108c214816d06420f1c1b0c2211b210c8620787b10e661dd41108d910b7222743358ae3064203941df4357815e222441982fb05ea29c442242cb90c60ce42288865059621a43f5885f0382200a165c33908a2315c19d84d509ae21a441682cb0693236c3e842cb8fd60824228885f081a213c3b487270f4a087c01982cb078e0f141a489af04ea16dc2d885e9113a050c06886510ca61edc34b85eb08460bec36543498066103437786f10d2e17ac3618beb08460d2451942cb806608242068be1146a0b2c37786f10dea1a5c2f586c30b862fac5198b57069305b417d85b70b6217a444e81430d950ce663e8349067234f4440434998fa0a9219dc45918fa0cec152c2a5111d0cee22c8c7d06760ce4444433b88b231f42688881067302bc3b343119a7e21fa17bc7710f5a1cbc14589fc85e313dc23e42e184f229845a1405187320142161c2210bae0a6c49f42a185420a9605788648543018c186888e8003028c0008d5284c30f7c1f183fa83ef137c1f28a2083e3203c0eec923100506ce3c08ca8803b1f8400e880d0366201c3e3854310021b5c4b988a9101a060c3c887150ffe0e7405a8b9d016618620d9c01d101a1f1c3f08801036607c440785430ffe1b5c4b986df0d860e7405a8b9d150a02cc1a58af305b20f74401881103ba09f42c58a490b1e166c40484cf1016082464e41dd9a4e02d437185c30db21aac3c887150eaa22f4120811b17ea14ec0bc817f1502019444e88090c4616c42ec81dd092611e20f8c1b31002007440687c70ffe0e7405a8d270ff607c44088aa906f107c64018595097d078618b8d77001506f62d082a48367007458b880c803b091400e87ff036602bc40141b38f8e1d043fe839b016a20445548379100100763f08807048a06f40d983a7100a1554230880b196e204400e880283671f8440381b30f8d06f640387c70e1606ce3fe82a70ffd068e46088ba80cf15c40334161912a21dc44781c10ff1053644a887701b332b43fc40d3826a368a057c01d0b32034c1d1838b001a0ec40d9845f11e203640b080af00c605343f7827f100e068c491887e829b305420989231a6605343fe81bd0fc1053620984d118ee2bbc3f240af8b32070c267801d150e05841d1838b01a600341d888f1015e1fbc43f89f9100d02be00e8a8702c2) (q (ReplayFast.packedGroup 6 0x15841e388f306620a9432289410422238411281c90ba6173c31185e70cba0b540ac8901058a0b4c41685430dbe199c129800119220e7c01982db1435094e3228ab508da094a16dc2bf060d094e50d8252859325043a487ea85632504135821113521972003c2b1015e001c322891711e612140fd82c91ba50b560e4891d05210b26057859712fe13e42c4827d027e33c40cd847f06b62722158c0fd0095001e00380fd0543012c0cec0af109d037e1af88ce800f03f4150804b015e0e9c1d587690e4e20fc3e8882d000e218406f87ea800f084432e894111c205641358af7016a0a841d38397083e0a94322843508a2043c0bc879b0c7e17ec1a580b305b6067400342a1922e0a8451188f2854303f43228941122e09ac108845b009623cc057848505422acc53782250ac2218c1e1824b01320e1c16a8143033637d412642a1922e09ac22d856111e60cc415286451282084410f824b16ee0a840608aad044a09a45378b9f0ba616dc31185e9000103f648b88a1090a19141428cf103360ac407e841f03f60bc420f89410422087c1258a91195d03f648b88a1056214541088645050a2a8c4cb8331054a258c07e8941155a174c35884a519e211b4108865c8563245c450899706621914142896301fa084455182a504d6250411280130ba6181c470822905221972152c26b00fe020415287b905ea0a14158864d12060b2217ac7c1015e1e92164c79d15621e82152c941007e00ec02e805f007a016c1528d8f0e921e32152c901058a0b4c3cc879d0a860e6436f8667142d0a4621085e083e70b4c1d0838707862afa0c8c191132d06ee0258892834f23f4292419187860e1a0c0c40d0ba6173c31185b3057222bc23c84d7034105362e785c91a0903660c084ef051a295a04dcbb31bd1012e43587f9009620ec029888f1c4e220404d88db1995026e025883b0ff2014c4478e2711020ff444a88111c4a116c43b816f109a0b8c3b7869f128226f2029c5150136014c43b814d0322031c06c4191902221dc22881a681b301b428a809b00a621dc21982d501b206c40a140d980a621dc28a809b085e114406c8cb0829b053402988770322317421741918a2a026c029830f10ed0536025883b00a621dc1d188f11102145404d80d9112a1fe40a687df11b632c46a8827d02c329a4036414d909a0e6c42680b505c6060c52d893d0cfa14ec32082f481b3167c47640538a2a026c02988ef1129014e02980d900c5014e28a809b0ab2107c0c8806d00aa014c0d884cd0285042e0d8806c809706ec2d1888f021621dc2cf8895092e1fe4179874300961a6434a86f10d7e1abc702404b829a220408581bb0b46167c0b0881110ee2254447849708160eb421182c5045e152c0258b6c83772eac230809b009e0534658809b031f01b40b1c1b114d2063c0b1419180da29a40ff8167945601b2085c45f175605342d1810b0135053659880cf111e0eb422c8dcd01360534031814580da06c4068414388fa12041ae83228217117c16980c7085903961f7852281a3096427e861f03e61112067c5a31759031603b807307e9029614589111985026e052881101361bbc34b8889111e1fe433a8877019e1144062886a819f222404d86ef111e1fe44f388b51101031646e8889111e2254244809b0de21b0c0178db8814b026c37886c31112223c01787f9014a21dc24380c4814b223c3fc809b0de21b0c444802f014a225424480c593aa223a052cbb310d6131470b409b814a2254447809b111229bc13a8877090e1574084840d0f821d0c3c2802f0ff236e436086bf0d2e1aac5f58cff11a2059c2e58687063e16b410d85e2814b1714435409b90d62a1c444888f112a026c6618810813722244478895091221ac0178b3110761fe463289d508a21d2c36086c9085e1f7c30a85c30066243421889dd00c60b540bc84c9199a01b2017c0c5067200bc267809b021602bc44484d709aa029406788110286051410c821b0a7621341d1855504861f7c05a87f9041212243e087430f0a110c22282d902f2039437786f10dea185433b86ad0b860e5452d80d116ae098441d889d0b662d0418f85d51b6611e416481bb1701039605a84890996157c1e383c504ea03942d88677113a0f8c1ca4143818a00bc05784cf0136042c19c888909ae135405280cf10220e8c2aa82430fbe1fe4104884d0286194436086ef16ae0514221844505b205e417a86390c7a18fc34a85bf0bf61a0452d8877166220ea0a2c0af10b9050e05783a30aaa090c3ef863b13060bd2067c0af109a1f043a187851986083c377863b0d9e22742f18419083611142d781791af10296062802f015e026c46e8894805f20fc3f580cf0216029419c802f0e72200c0e08b4110bd00be0678559099e026c19c80a51682315c1d380370286042c10487a50e4e1da4431884f0fa2217c26b84d5081a00bc61b83c5078e018c07281910d2e178c0a28423084a086c10c889d02da0b220a2c119131d039632886ef01a21f0c2af402f8216082406780a50136051412584cf0f4a1c9c3b48863109e1f4426b84d5099602d437786e90dea18ec33b86590b8603445ab80e504fa163c1ee802f05b20e52072cba1117a086c072419180ee01cc1f98c2e828b08240318a4b0dea170c5414143819e156405283390b4a2a22067c09b014a) (ReplayFast.packedGroup 6 0xec45f4083900e1fbc17b887e804f009c43e40538276215c1cd83e10f95009e4118d4d0fe9009610b88228047120c1ad833480431da4010877d162e009c3bc8025004609043cf828b0eb200fc3c2402780421df42a188f7010500863b480211152009401180af13c21e12010c7690c22009c3b880250042389c029877881070094010805393ba1d42013c7610eca014c21a80250042008c01380830efa03341ca86790cce1a8c4a6843f08821db420984cf0eea031c21682c501121e1426c87790ed2168c298836506e60c143ae4089815e1da2041c08907321d741498053004a009c4a689350ed9014e3b280830efa009c01280530eda253435285fb00460e54066c76907c202bc02540538ed2020c3be845b0ef200940118027015e014c26c84410d4a17ec3b283e10729020e01280270106269c3b6408381120e643ae845d0ef210d429f846505a602241cb839d0ed21d341a18083086502262a389d9168d020e01384b50eea0a4c50040818432361a03fc45709fe07ac48d407380e6187a03ec85707fa216202fcc310e050176160884a80b7370c2ae40118076004401085cc807700ec3c6403f8b362624521850103c100f626c80f88077016c02e803d00be00ec01f807f1572020403e8dfb01061ee42df8be4810702243de87a500fe1e8402d805d007a017c01d803f15720ff43da80af0f821364040808301ca1e72054c5911531022605487b500b6017401e805f007600fc03f8ab90102020c04486c10a46136417a40a98152355c681826504fa1e5414587c1015e165c2c5858912160d8a054c6510113185402d805d007a017c01d803f00fe2ae4040807d1bf501fe01e805f007e017401d805b0112364403f8791019a1ef406a80a90f5103560b78cfb12962b6a054c03d00be00fc02e803b00b602246c880a90f7203343de80d50f6a113c21880a90f722f9416280a90f72199c0c982d30f31064e03e808304520c2a06ac081010612240d340cd80fe1e4405487b9007a017c01f805d0076016c0448d91010201f404180d503d21ed406684530f32150c36f86c30b7e199c0cb817904720c2450b82d9058a10cc24281930a3d08e605487b900fe1e4406a81e90f6a00f402f803f00ba00ec02d80891b22033422982290f31035606a87b503d300f402f803f00ba00ec02d84bb1b1e05bc12940d5807a017c01f805d0076016c0448d9104ce033602f805d00b600fc01d803d1b1e2d244a58674815300f402f803f00ba00ec02d80891b2202a43de83fd0f6a0334242848714261ea2066c08901521ef41fe802f0f6a01fc3c880cd11ba1e92066c03d00be00fc02e803b00b602246c880810106114428f80d51b1d02a6044807f0f2200f402f803f00ba00ec02d8d910152033206acb590ce90336139899d1aad02a602f805d00b600fc01d8485142618b203fc233071a1ee404c80a90f12022400d87b501aa1b242e186c10c2a17ac040807d00fe03346818239032d035628a802f1699022606a81e90f7202243d48267158e1ed2129c2530a85099e04080830a861b7c21786c314c502260f487b901121ef404080830a861b7c361826715921ed2133c08103d21ee403e80d50a861b7c2df819702f22baa0f4c7a51c4e1ed405787c103d20a2c68141a7834e150a129c8f715b5022604482670f7107a606a808100fa194432986150d8607a2044c0890f6a0354040807d0a861b7c36185bf03d32d343df8196811303541fe87b90112164c3e0808100fe150c13486e2811313dc255847d0a6612bc0f4808881ab00f401f805b00ba017c01d82531b1e020403f808301aa1ee422a87b504ce1ef424b87a5015e012c29286c904d3170c14582b284cf2a642cf87a481ab150c36f85bf04a637bc11982531bde0354134879c81ab026403e807f0a8e1b8449b80d504cd09a61ce826781521e22129c4510f72114c3cc844f04521ed43dc808100fa020c2a486df0d86199c18582c514c610ca114c39901e103f644a8c63129d032e0008a1c800f001c1e383c50ba5001e2b0855d04ee12842e94001819603f44a0826b0422089413487f904ce1d243c2801500020a9448b88f30ac20cc408380071791077e1628386800f09a400a891711e609ac2b0833103920a941298686800325041358a410562191448b826b000e032c28a8a6f173e15844798331054a0f1c00a85d30c46077c07586070b6e17a424b89410422087c125865d052208a462887570f0a21dc57a82250a860afc15d809900021b7c0f986671076287c58842b1922e09ac2b088f306622e7c152894104d2005464b426984d6276a065c9410422245c1878aad04d6158413482a511e60cc447081c900921acc34380cb0ef2094c15884a48197245c135856112820c8413482a504222ab4479833111c207242e986230c0e16dc2f482250c8a29bc00083390cba032c1488c030a85077e1358211049e320c0ef899a867325041908211155a0a9461a432184fe245c1878559000e23cc445849710e6087c1258c5b090a1914678819b08fa12042848bbb1201094e48b826b11e6158419882a504d60844129865c861f245c135856111e60cc428a82a50c8a2504108865d155a09a417089a9179211b413f824c84a7106c24a8252860f102c42042db8efa1cec44f42c9909e001c43382c910be09ac48b87270ed2))) (q (ReplayFast.packedGroup 6 0x10cc3a7839d090a131405387cf0fbe1f5c2de84d3091d04461cb853f112e1dac0a6885f05a604441c580a7031b131421941118a7e225c0a6885f0eb6200c3b5839710d2083c169818d014e10c42198453096a21840888862831b0e1c1e18a2d140905360c688650fd61d6c401839702de2f9c118814d10d2125c4e2819108520f0c04c81de829b08c43f5875b100605bc2a186d91282088c0a682631031053629f875b10061fac20f85430db208c41cb819101321974205886102de250411181050dae240c36f85bf031a21943b58be71bae1c9c060889705e6096428281a90e5a22e40a683870932343212cc86b151a35b403642278db21a5448b8941022906363f5875b1006225c0c68227098621a411883d304b2217a118c75b041e200a113c75b1006083c11340f587ae22e407a8cf4844f225c11388630f5e217c2068b90844f0634118822700d908c60c687eb0eb6200c44b8869046201b212cc63502de373a118c7af10be18d43a4881914562edc534422787ae0ecc45c418d831a14fc3b580a701321fac3ad8803112e083c0c8895b10bd06363ad88030fd6225c1cb8387058a0b4c168885f02de089c205840d10c2218c2a186d90d2a10a424282f1112e2184431845709ee1d6c11887571032141c0d8818d08f630c4223423188ae370434642278fd61d6c4018897072e0e1c169885f058a33420cec0f90c5106460b78635044d0456139822b1686026421382c50321036622b84fb00fe074204dc1af07b501f60ce807380e6018c02587e90136214429f8723022a01f442d8a2501b220040b7821106d50366427811510ae168c1d880d8822b01cc031884f00961fa404d8851144a01ec42a88ef10b6099403b407380e6200423c885b0542012a03bc4970412273a039c073048601dc06cc83d0096213c3f4809b10a2389c067885301b220aa03bc073052a213c1d182430096215c237810b01a2187c12c854b08b201dc062811480e70a54085823104be01cc5e342958136214442a840d08f2312c42d884f00961fa4391829510a6389c42b802f041227545ea86c10d7e09d434b89170aba33fc22044798b8a213a150c09b10a21fa4391828b06e90a563f4809b182e214208bc4df0451026e1508723052a216c3f4811710ae0a2c04d8bdd10021c3c1b7857702f2133c614409b90a6026c3f4829510b6236c23c411788fe045c14a85710a2a169404d885b0e46133c26c885308a21d2c222880102f21206145836e88ff045c14a85710a2a1694237809b0fd20a5442d874b1966200204dc117109e168c42b846f109e0e8c3dd84510fd2045c2d1885704120a5442d828b048a026c42b8855005e33dc00c447990021c8c238c28b03060dba14ac1170b3e213a08bc29510a6045c3e7847110ae1fa441e884f054e033c4154471833a012c14a846f90a60a2c26c85770dfa18ec4f385570fd10a5647883a3109d045e08b8ae110a5045e3f4819d00960a2c3918183022e216c1b788db1001045e21a87e90a7e01f41fe81170dda018c0048066822f085c14a811688db214c45687e886ab18ec65040dd81ba1f7202bc597119a015c1aa81d088bf123c3ff41a3834622d201bc2d30e16117c5b68037070d024e04980af0d9a16441fe83f317f62792231cd270c7a1b0c4ea87ea88970f3c2b643f387e6002c637858a87170e1c26388b881af0e8c1c5403781ae00da224c5a310d102e605c823880df00bc03744438faa0e74421432d865a1106084826a887f07ec2ae406f80de2212216c0250bbd10ae24a84930199108629d86d7115204a41588a7503d5100e12981ea860f0c1c42143fb838a18ec14b43f5847203321f7c1e901990d8626c818314b22fb42bd86fd0c76279c2ab4083810621b206cc40b03060b8c4d6869f0d4a1a542fd895114b61f3c14580d906c10e561fe83ef072a01741f0872306ae20021f7c71f10960d5c3ff439585160fbc2bc8dc70dfa201c33b839505c6033c3fe43ef8a7e184c14583fd0af21bf44f383ef06ae20044038d251526033c5e743ef90fe21d4407840b1ae90fb614587ef10a61c3c55843159062210c42987d5010302d41cd8314807702d4120402180420202003c03b000d0b6e01d82da85ab00ec16a43ad80762f220c0c03b004206020a6c03b02990b5e010803b05ad0986010803b04c10b0e010803b0585056e010803b02b50e3601d80210dc90dfe01d80210fb10dd601d802113f90dbe010803b16110dae01d802114f50d8601d8ae6808f00ec023408b8076022a1aec03b004216ea094c021007604a21adc03b00421e2a014c03b004200a21abc02100761a1219dc021007633ba189c03b00420c4a19cc03b19110c86010803b1bf10c3e01d8e08861700ec5a5430980762aea14bc02100760a5a182c03b00420fb217bc03b004226520e2c03b0042071214dc02100760a6a17ac03b18650b0601d80210db90496010803b0249076e01081da857f008458342bb807600845d742b180421b42152c03b16d50a4e01d8a7e85230084571426b80761a1a134c0210b69099e01085ae84a700842d94239804216b2114c021007622720f5c02100760fea0f4c03b0042175a0f0c021007616e20d3c02100761742032c021007601920c9c03b0b6d03e601d85d2809300ec02440e58076173a06ac03b0b61033601d85ca8113) (q (ReplayFast.packedGroup 6 0xafc1e0885284a309cc539887e847b218404180d2844f2e0449d8bc483db0e840f6886d02de089c2a141ed8a720f4c43081ed0962248c440894718fa28820f6c1ed090a087c43f823d0132255440e80ad890a08f4586806d015a28ac6c2423d87420b4c1c383c3140907b61d482d303da21fc24288b283db1314053838a839f117416983a106e637c20d9c409029615ba041c0af0096087c2ac81ed0106073c0f680af0096087c0d980130729073e05781ce846309cc37786fd132e157c0d883c7085507b6057804b03da0fb442141ed815e035c0e7c04b04e6083c14581b3002a1cdc6a0871083670a2c1fd41b184422bc40f441a785e221020cfc08d0479066e031830d009503b604780fb01d906560178a07087d051618f802082172194431802f0529034e2e2803a80e701cc0a3405d89c205fc4f6403b80ba042c01d405d9072034c43f805d0fba365442540d38076389c4344073834e180201dc03b112a212c039805d0fba066c6d28135016a034c22c883907360de442d40d38076212c0a2803b026a01743ee80631a4e18ec37e8c4480e700ec44a819b19710176039805d11b61fdc43f8183007622540cd8875101e034c44d8461032a20e2039c05d007622540cd88db08aa01b46d6888718d206c427e8a69184a0cd202ec84b12e2090c1d5854f00ba1124446405d901e083c0cd887518fe00ec09a88950fee1cfc28a820901a629e4138807300ba31144618a931b8e1bf437f817b081e02ec31d8e030d8608e4267808b13a9066e01d88951662212c434819b08a2067c3a5880f021e083c0bc88c310b5067e0cd886901ae22344258b3110721f741cd84510fee073c37f803b026a31120cdcb3110fe21a406b888d007604d4425889506c21fda085c0cf10d100de1e183a7006d03ae0f68796807702bc434400f87ba03ac546807d0b2e1fac4328209001e1b04377819b107e0f141e383e307be1c9c0cf885f0382125c4ea8e051006157c26782f304ea033446d858f03d205fc3e8827d007624ec085419f836601f40cd8727107e0f7c1f183c7078a003c37786510fd603ac546859710ca08244018273173e067a0d9c07d03361c9c41f83df07c60f1c1e2800f0dde1fac0758a8d0b2e219410488db0fa206cc2af8275019a07a40bf8287007618f42df8b31021506ce3f5819b107e01f439383df07c60f1c1e2800f0ca203ac546859710ca082424f855b033f0334156828703d1066e41f819f105a01f40758a8d0b2e219400786ef03361fac59c83df07c61c9c32883dd0aba1584265849f04ee218c0c980cd040218040f488611af60a9c0a3419f81d62a342cb8865001e1bbc598819b9286217a085cacb1059017e1b48a32801f03ac546859710ca1fac1ee863b033e017c41f82010366133c2c7827d0216003c4018c3900760d22085ca8d033e017c1ee8201018e06cc267847d0336163c13e807d107e0f8c075859710ca21840ad87270fd608241db83c5078e035413a82ad0c9e1914128810b00c506ce41f819f00be2a344f3863b0fd60f740d9855710c20806228850514920e14508891f085d06ce03e872707be0f8c54687eb07ba09f4524886113e20a1c15881ea80bf20fc54683dd0fd603ac2cb886510be125c100855d0de21b0c4ea84cf0b1e09f410486f50b86017c08081b280bf1fac0758a8d0b2e219442f84970402157437886c313aa133c519819f0d2e15641928369065220b4607886100be19fa0d9ca8d07ba1fac075859710ca217c24b82010aba1bc436189d5099e163c13e81c110061a5c5e5863b036508063f5807d01d62a342cb886510be070440184970d2e2f2c31d83dd107e0f141e38201099e163c13e81b380ee01f41ef83e304ea03340f488db03ca06ca100c07d107e0f7c1f183c7078a1fac0758a8d0b2e21940e0880304122f5413a80cd03d2236c0bf8287036700ec3e8419f81d62a342cb886510c603ac5468597005e18ec3f5807d0912067c41f83b5078a0f1c0d98a27100506ce39388db0fa21fac03e83df07c6218c244820901d62a342cb802f13aa299c35f82750d56033423981e9016a14ec582419f90c61fac10480eb151a165c01784cb120a1bc2075c3dd01d6067c431897f1519067e1ee80eb151a0a8403187eb1bb2161c43084cf030606ca075c7eb01d6218414f806304ca1be443240eb85a211a4017829f00c6096403e830b0462153c1cb807d086a0b44234802f053e018c12c8ae110ca09fc5fc89b7186e1bbc37883b901d6082410085eb0c761ab4386847708e6067c20c8d8104d309a4306430b84ca217c20689b707721aa2178c26500ee1f9a168c863053e018c13283dd10ca2a2c0258a290f46218214fc23107ba2a3403e89490b16161c14f83f30a12218c41f886510c2153c1d383ab105a1f445808e1f076a1bbc2654259846212144328497085e217a118c3dd0462096454682a18b16161c14f850107e50966546886504b20f742c58587053e133c1f9850910c60a56244825f90ca1fac34e8c6684b30f744a48a8c84632a34031826504b22184118886107ba104c431897f0f46219212cc3dd08aa114443287eb10be08244e68bd4846334ec41f8461105a34743f541df8c7236320d4c6d90dae176c454830a829b04441e7814d01e215b41ce84c5014e1f120a6c111079e29cc49180f10706) (ReplayFast.packedGroup 6 0x217c401886313ae1faa0aac013002a08aa010c40d1b5e11d4212831f02aa15f40ea80210c4106ae031882283230c7c18d83f4820b135c6b8408b82de2e0c0c88223020a022a0cfc2a5042a19720bdc091033d03be14281db055217d406a81b901dd04fe10a8252825f12540e386ea81eb1b5c45486df0d46060c4d682dd0472086c05b823e81870f6407a401f803e213a03ec139116d01661b384db0a35007e03e88590e46007c41583411002016442d8273107a0e64462820f13561bac0978afc80b301640fc407f84122b0c0b789df1465016603e88590516016403f88510a860d1436b885b0c86240c00c88551bce030c5d98800818701f442c828b00b201fc42885430dae240c00c8855068a216c4548643003e268c6f3875f015701541d280a70d41023636b88a91346083c37185c30db2250434a82af044a0474061808d028e0e342ff407f80fa216402c828b0e460d0440085430dae24c448181c50032216c3218a7310a9016642b805907aa216a02cc857035601fc19f86d9122e0a2c08d86df0dae240c3918931038a20042bb84cf027e06dc2ae82750d4601640bd82330156232c036405990ae1c8c20f82330156016419284bd0fd20e141d641b784ea1c8c2208325116104fe1458723027e1b64371820d122e170c0e5855e80ff01f442c828b0e46205c03f821704ca150c36c820d122e191455141ab838606ac0db807d10b20a2c3918543041b1b6408d891719b209aa0e1c07d06c106ae03e8361027f01f41c0885880ff01f442c89f5102d007e03f813f10a606ac42b853710b6007c42e828b067e1b6436b86e3122e240c2e189a10aee215426781c307860f3430b8db7102d070e03f853710b60dcc1d0806d080205041578265102e0834465401f80fe14dc42d807d06e60e8442c859b137227a420383c30386140c28084f9003e05243e783890a6a28120e1c07f0b36101c0a083c30b1a09f409889fb1c5a09cc4c58800835701f442c85430dae22a40d581c3102e32a43f441c389a20b4442a41ab80fa21642a187230fd204a441e417b80fa216442885430db21a5448b879300fa2164428872310aa25bc21f89af065a1dda09fc07d10b22d0442883a102f6215c1a2854310b61b7c37186c30b861fa409f81f882f701fc29b80d900fa216442d854312621c8c42e82d7069d03661b9859b01b104fe10483cf00fe0a2c15981410ada10042428e0a80ff01fc09f412f820e0cc40e4826a80ff01f442c812f062e01fc17383d510b605ec0c5c1690a8505ee097803f102d05a637185c30dae22a436c864504fe05ea097c3dd025e21740b4807d10b220ac41e83990a921b5c4b9838f062e20f417382d905c6062c429416980fa2164097885d07e20c5c42b883d00fe0b9c1ee8723053a216c19f86d705ea25cc40b834510a22a140e187cf07f201b41a181ab02d10a7609781f9924621720bdc21704ca291c541824d02f207e209fc85d025f0a2c1ee82a280ff0f7413e807f0546217203fc07f027e0a7440b87e910ae0bc4491885a80ff04fc13e807d10b20dbc2c1829d102e085c097882b06e601fc236412f80fa216409f836f107a0a7413e83dd0732151c36b8973165a1fa403e8859102e1b5c454879f017602f46938a470e4605ec11c85fd07aa216c132811b028e04ba1b7c3dd10ba09f4151c07d12b2216209fc13f062e0a8a173c4cf00fa2164391836f10ba0c5c41e85030a1e142c42b885310aa0e5442d84891416150c5ae86d90dbe245c35182e708390e5642b807d10b21d4c4288487179a1fa21b7c07d10b2133c3a3415d84e60dbc107815c8717083c5c443858f06214a144c28904510e0e18b85a8868b01f442c8543068a0d86139834f91fe20021a4c497171613d41ad86b50d760a2406a860f047606fc3c78188868b1b6448b84970abd0d0603e88fe867f01f42a1885886571894105430d882e094a185c6d712e61b7c361834f068a293c5ae42f184ca01f442c872304120e042a186d90dbe1b8c48b86c30b862cdc0df81ed04d50b4621a818e857f339c03642ad8dde1ba431d89030af236ea153c30d0fc10a7e55887fe852b0d3c26b822884b3061c143823a823b1b8c2e186d711520a2408e82ae82b714640ad811f855a047c15a4251980210f407281530e3908f60c18543115609020f6c277193d06fe24e81be810b051c15a404d809a08f443e404d809a121443683c304a20cc42a186d912821a540b7872f04e6128c1118b430456084c10a8427020e039412982c7106207b4430404d809a0f0c436816f010a2d54377829512821b642af854304b10a560b78b43170601a412cc87d07fa21fa042c86d04e621fc1fe887d170602145ad42518ada21fa026c23d041e0f0c43d872f10fa150c36c86df12821b0c396804d10da07040c8887f052a041c19580ed80921a241e5404d90f621f42a186e30b861b7c36183c3083e09641288aa505160a1c144804d065603b2026c4690412148c51984cf06b6121419f804c84b321ec2a186d90dbe1b0c48b83c310f2330c43f8259052b26c4519425990f6150c36c891710f2330c43f86df0d860f0c430825913aa31f4490888084b3121428b8bb101c62202076c86d10fa083c43d85430db2250439686e30b86196c3978251154a2fcc5be8afd050e0a2407f819301aa2ae42fc834101da)))) (q (q (ReplayFast.packedGroup 6 0x1cd4401401b8012018c06980af00960e8c00d8e2701ae168c2a98bad0042090c64c80370c7218ec34a89170ca21bf43b9892b003e23d44a383e107ce09b420587e70e3e20a43e6820504ca0cea01bc00900c6085c5e0821d159a0ada010c00900c6034c00d8e270106201c06b8d2502e1006e057804b0012018c010801b193600dc153401b8042006c02b8037106a02bc025800900a6018a02bc8db015e012c0048063050a1f9401687c4806f002403180d304ca02bc025828516fa193448180239562007a010c00900c602bc0d6804a8037006c117800900c6034c01182650041008e00d82431662002403180d304ca1cdc057804b1932211c6f286390c76245c32286510dfa2fe4690871b055e29745588331020603ba010c0af0012006c64c82431662018c069804b034e00843e287ed19422c8c0b2402180ee24343e983550ca1006e59880d3015e012c0048063194a326c0cd87e1100a0a1403b400d801216440494009804220fc00480210046006c20f8037001a3524295882c801b00241fe803b0042008c00d8037001a0b8c00f886300ae1a7c60c894c80af107c0fd8a450d2a245c5a2877b040a10fc3f5821b058e0f1c15d402180120ff401d80370036107c0068023015e0e8c04185a3019e012c271828b197e0b8c4df88090fe225dc0af4009804600bc01b800d0036291420f806700ae315c0048d45041e243c01087f280cf02bc06980870095015e0068023005e097a01bc00d10c2006c011800d10f200dc43d80af00960a2c03d87ee806f0034421801b083e008c1fe803b00ce02bc1d180830b46012c4038bad051625dc27187d5005b0e6c05a8379003d006e006853f005a06ec05788610a7e00b40dd80af10be006c29f802d0376165c22d8cd3015e0a84295805700fa0d8a00dc53f005a06ec0578037003600ea01bc0af001a008c00486cd0b2209f42b5886510de36ac0d187ec805b00b4069803700cf00344304037804600b401d800d01a60a2c1fe8abd0df600dc1078055968a218a01bc00907fa0034033402d851600b437e87010c5e18ec2e1803700aa01ac1078aad052e0572035c02303f630ac06b880280ab0a2c01686fd006e008c0fd8055005e01c202ac28b005a1bf44f3800d006e008c0fd80d719c500de011800d18aa0a2c01686fb0046245c45080550dfa279c006806b01ae01c46248037125101c64f3863b0516003401188db16620c542ab8a1480d70a2c01680550dfa279c00680231662076a02ac571001a008c29f806f17e2035c557402d8ae200340118ced0aee25d45f880d7001d006e00680230215003600684851426003400d802303f600ec06983fd0059008624387f0801b00842288b41021e10c41bd854f01d610bc006802301a216446c28078801b0084228801b00aa0ff401d80a9168200e4006810f02f203ac21788d50a4e2a7c1768075184a02fc03584b3021a095a035c00f018e1a2a02ac9450aa10086006802107fa00ec42f801b100601a43f5402d805e06da010c023005e003400d81b6801b007c057804b0046389c01783a3003600845a084510f760914006810f130a05e437e863b1136117c3f040218046389c01780af0096034c1d1801b00aa1164016806b0046006c05780d31c4e012c00f802f004101ae00f806b0f8e02043ff406b803e083c0358575177a23d456988450fce1984423406b841e1bf437d86970c5e19dc48b855d078601ac66d8e19058a1fc450c838680d723d442087870fa5015600f80af0096008c713802f01a60e8c00d8555048a00866a381c30019006e01180090076008400d801e8043121450981fa8037006c057804b11b600247138023005e00ec03589750dfa1bfc380863b0d86170c0388a090786015409b802108a2043c0bc80af00960a2c12080b502761f141048140804301c400d8e27015e012c03589750dfe1b0c09b86fd0cee008409d87871069008600d80af0096092c01180090076389c017806b12ea1bec37f86c314120a2c37e869700e2144c1e180550e02170c355814113aa321c01087f080ab015400d8e27015e008c228835f03e9015600d80af018a24b41d1825b02722f1c07980550d4101c6011801b1c4e02bc22c8143018a037c1af8071001603ac12e4143801200ec00d8e27015e012c0118b3100d606541e383c512ea1bec48b855f0d561bf431d802f04ea050c4418737108e04ec43880e517ee05144684143801200ec011801b1c4e02bc025806b12ea1bec48b8b310abe09d41458195078601b40a887010b861bfc36186ab005e092c0a08209190e1c443f88ba7000e188c0ea41418a420acc1b28141041901ae00d80af00960f8403586ff0d8604de00d8e27004600bc3f389d5108d01ae00d80af0096389c011802f1309006e004803b004604dc025801b005e218c43287eb09120a2c0354137801202a4011802f003e00ec431872710ca1fac2448209026e2d0442f8a6713aa103413b82750d7e1b0c2ee87c90d56086c0c888d0826f236c3e88865105a32743608677001e1e1c41f40c78dde18ec02582ad170a083c55440a988aa13ec2cb8cd30d060742011c16102ce09540ff8055028604dc0fc8335004630944bf80a91b260804063420d874610020fcca6d0e25076e4318861107e104c64a41c3977a1bec37f89170d8622846a141b790ca) (q (ReplayFast.packedGroup 6 0x150c4e289cb0db21b7c1e283c70d2a245c36186a303ae108c2af86b704ea03540668229000a010407a80f280831c54018806b100e2014019800b1016203c24b8d251396007c4e283c5078e150c36c89170dbe1b0c34a84230d461adc2af8275000a055c49987fe800b03943318e05059a001407940338062201400f8041012e01440194097803e00c438b8041901201ac40388051a4a1c544058bc31a8a150c46f89cb0db21b7c36b81530d2a1aac36181d71152010445784750aca27540b9831f0c0618740f48239034203a4141821b02f602dc04b4033901201ac4078ca5140626ba018c80700d61c5400f841f006214540058809015a1fec40186db101e329408c87fd0a860e0436c86df0dae1b8c1e283c7122e199c35188a90b862fe424a830f01aa198c313867102661f1c1cf813706da0b3c09c80330262004209cc413125e2a6a09bc41309ca23ea099c6270bfe030465481d9028e0184098c20b023d04660e780e712b502b60188051807e200a018c03100d6201c2a187ff00d61c5409487e08063200c5e180310b2a23b2018c06b0a861b6448b880f0062202c40384dd09b601ac38a801f0dc6170c3ff83e304520144502855f078a0f1c13a80d480a3146424f849d01aa09dc0f6838080631ffc0288bc3100601ac29c8485096200c425a80e70f8e02b41ce872480a301ac40387fd00a21ffa089c0bd084101060218040808f005412840418082011a02ec29900b9043e5e5838c821b0d4c177410b9bc201d2080c01506b903ce00a833881df005416a40e787520d0a06dc3a501b5037e27d8c2881af242404040d3897201b2068ccbd0075002600482da819f002458d40c780121672062c0091bb902fe0048d1e815f002467540a98012338204dc0091915024e0048c50810f0024627408380121fd2040c0090e7501f600485a680f7002444240798012091a03bc009111501d6004889080e7002441b407180122122035c0091019018e00487da80af0024232403b801221f2012c00910e5006e00484668017002400d89c1001613e400788670222150436c886900ae0092006c2e5001a33ca013c0091122209443a8a970fed009640c82c91005006e00d800b022212b424289c110d2150436c891717661a2a00dc0090016219a006c43b09e5002e27c803b0b360034005801b1236018c01380251049009e035800909f200ec2cd800d0016006c48d802700c501ae27c803b0b360034005801b1236018c234859b07b6074c00f85710a2a150c36c86df02d21a5448b86a30e32206c20587e3030627c448a89a7069a13cc033c0070d71018e004859b07b621f443f818b103900362cd804e801700fc004800d09f2166c62680531086207410b887d007621b443f872f04fa099403183170016046409880670a921bac36c86d70236128c25088a912e6197420784110641019e004887d0886264465e406389f2166c03183dd0b0d018e00684f90b363134029881d10fe099400481ef003e003427c887d10fe314c241848506321bac3628443197a0f0c033405394520c5c0f78334801b002401d84350b8e186c006802790e6102c013400d8076166c13e85c70c36013c0318719104a205440d840b0a86046c36c86df0dae245c32e86a30432086c006855d16e21284066823905ca1f8c68a823c801b09f42e3861b0b36013c01d80530019018e01d859b04fa171c30d804f001a018c029c3c300ce0e84004837304fa166c2048133022609242a1822d00a5019e1b9859b075e10241ff814b062e12b449c406393ea009643a840b1a9a1fda006c4690012007c03180c100ce1cec0128849106e208c448887304ca102c347800d0cba177c2f18187030a02f405d864f0d26191c102824d049e039c03585fd019a051c0dc82aa80d7187411c899b1649019e03384350a760c1c205872b105e0e6470386d7035225cc472406780ce28dc4098d191439019e2028b9080c700242ce806310e61cac0a7881b1082151c1ef82170351018e004859d0816018c36b8545004a21245ef87da80c7002445489730bbe10b46c08405042e08dc61f881280a71b5c45486d9182a2a446df403b80a6166c27c84a908f600ec0e6837117761d12029c4f90952014c02bc7ab00d9014e5b3844f009604442a086d711523632025c00910cd00ee2548c78805f00245d48383149100860f086ba8037166c04d400f801223fa006c21716d21e7a004c01b0012018c01080c10fd6003c432883f06fa18ec328890d0076012c2c8800d14aa00bc2b4848508c5012e00d800900c60084060883f06fa18ec37e8b190095003e00d83fd007600840608009107e003c02986fd00ae14ac416839b0c61015e00480630ee6012a029c01b001220fc01080c11c5100362c88a99001900de32886fd02020acc495822100e5008600d87d111b6006c3f5803707fa04ec00480630a7e200c029886100ae00840dd40579642136455588a480a7002400d87d1075637d400d87eb006e0ff409d800900c6014c42f845105961d5a029c01b1006002403182631a1208240b786e6806f006c3e8803b006e014c327886111b61fac1d5800900c6243443284550da9014e00d803b086a00240ef803780361f4400480630002236c401402180361f4421a800903be25042c883fd086a006c00480630fd6003447688d710be) (ReplayFast.packedGroup 6 0xe2c44d808905ed006649183cf005a0e9402080190b420dcc0d940198032003c029806b041e01c40dd801f00da230c0bc8ce701250066007805300d6083c03b81bb015e0104016808d00f6006437e80cf0bc5014e020802d074a003c1e7806f102202340298469012e379c1628a8e80df01bc0538c99003e03c44ab8ab0814f007c03680f107c2255c6b6408d85a6039c0c6406f803e255c05c4041808200b40de83a5079e01bc1c38bbf136501be05380b68083010401680af037601bc1e78a73011901be03b807b00321bfc361806f00a227540414041879e01045398041005a02361e780ab1bcd01fe554829e8083003c03f8811109a20ec4478e070dae22a436786d90732083c4448743003e01b40208ab5018a05445e289a30176099c114817f0ff101fe00f80f101721bf44988549073236d40714053902202b4444402d879e1d3c007802d015e06ec038806b041e018c5fb863b0dfa008a016c02d00a601fc1698b0280ff014c234802d0742003c1e785430dae22a40468811017e01fc1c382c5012d023600785430dae007c45489030db2250434a8053079e02cc60a8c99017a36f464780d315621ffc40a87a71362098c4cf808c816703c403683e11ad901fe586816680a700b41d0800f079e007c02982d301e20e1c586814d0a921b5c48188a901d202e41dd825a80a7150c36b89030172204443b87df11122134206820f073a26ea016c3cf0e9e014c05781bb001e01ac03b806300e228e431d86fd003201ec0168a9880a703ac1e78a73001e031c2a486d71152240c36c89410d2a03ac234801f079e379c2b680f7090a014c06385490dae25cc45486df0b7e1b0c36c89410d2a204443b87df1076223c4268dbb00fe1e9c5c980b3018a0a1c160835b06d22d72029c0f7051636fc0698ab1018626342bb87ff07ce014c3d389a30162043a075c01f001e031c2a486d7120622a405c8811109a01046dd40e99932240c45480bf017a006440487d7111202d471040d38f9a2ac43ef40c58a921b5c4b981f71076213416f83df071d030e4478ab1108d02262ed8088817f1f7c4138d27109902e60da80b8817b379441040b9908a383c423402d80e616540dd802d00e102de26088c8815b21dc20681bb0a861b6432e821f1326245c234806d015a030c3fc89b1170502b63bf88a11129025e1e781bb012e21dc2a186d90d2a15b42428ac30ff1025e444807d81a629ca020c88f037620ec70386d712e60e64444828700be010426a831d07be0b7c1b3835080bf04b460240418376381c36b897311521b7c36186d912820e64505874303d608a40f4860b041e1f2455a8267017608fc1c8839303121cb40208271013e2bf2020c04100be0a4a033c287051101860008c1e80a7138408b4009817a02ec0044051801e01ec242804b00560144464807500d602a402981bb007e06ac0008639156e02fc0414053841e125420f8081090a0a2c240835706d607140a9863b156e00ec32b88bb01fe05d4302830e80a3121400380750896012a015c04b090a0314464802a809f01f42b54041891a122c066403392821cd4041402b80f601dc2438024800f01ec2448076800b00c440180051016036440180051016166c01884fb000e113c0868dfe800f200c01f87fb001601ac2a186d9122e07c40fd8bf8800b001440288030ea6001c2428031000a201428a880f1856141417f847d00560c8c199843280570d64008c0eb1501001e03585431232001440280070fc2082403588030e2a007c2a186df0dae1b0c2df897313aa28cc1a383690ea6203c2ae855f078e09d407c860701e201b41cc815102ee066456c82f900220f8c1c74007961e00c2002c06b005600142a186d90dbe1a5448b86c30b7e1f846a18a33068e01440b6800703ba1c5420e880e800f0d1c3f082fb0602336c5998032800b01043ff8005000d010601580410ffd00ae20f8515100600c46a2849700550106003804f00d6150436f86c30db2245c34a880313aa0c2c519878f099e0794019880919b6308419480530082203a029c01f10121aac48b806b0e2a27140b283c704360602019c803006210d438a801f0ae211a401984f500ce203a028c6df0d8628cc10485bf0db2245c34a841f100600c438a84250852066450682fd00663814407404f80d6150436c8695083e200c018849b02da10945068aed005700cc4074007803e01ac2a086e30b861b5c4b986df0d86107c28a88030e2a001c4048d45118e1c1c610830b020a055c0158173025e1c84103880f04fa133c5cd402b8c0618140f48261072200ac05c4007803e01ac2a086d712e61b7c36186d90cb6245c4018031086a1c542b884690066203c4e28aed092e001c1e283c706161ae402480d50cd6013c27a82290ae60f8c20e8391165a048c589404f8dae22a436f86c30db21a5403082c0800b007c03585410dae22a436f85bf0d861b6434a8803006210d438a857104122dfc5c08197009e11a4019880f000a271424b853b078e14741858348809f007c03585410dbe1b0c20f8803101228346c48c21000a133c020c59503f9001603585410dbe1b0c36c89170d2a1c5440789c5092e06fc1e3830b1466108c17e8004806714142ca896b00a62ea2018c803006216540278032806300c440280330016202c407849700d6201c6928715003e))) (q (q (ReplayFast.packedGroup 6 0x5bc4cb805b009d0176398887a8083005c2a186d9122e1a544b086e30b861b5c48186df0d460174205837703c614540458069072e102c020408b922e297c3f38a5d132e0dfc0f4832b03d901a64a089170d2a05bc08a405d8fde01344cb402f8036005c6928807005e1ffa02dc5430dae240c0d88a9d019900be40885430dbe1a8c36b890306ee1f8436c8695122a1c5452e837f1552046a013c1fb16b6150c5c186d91c321fc200dc003002e21fc205889518fe1fdc407854302161b6436f86d70dc61a544a085bf0d46240c2e1801b004e0c444924027800611a443f87f718fe23e4197840b06ee078c4078515004e2974425402783c21acc253826f040616045cc80690192066200dc00310fe1a5447c832f081622541bb81e30e7e318c07e8887144215dc0be8491090e04b40cf80910609005e001801b10ea005c002802718be000c005887110ea1fb42a180cb0db21b8c40d89170b86157c552848504fa141c01740278036005c00285430db2245c046401b802e001402d873100b6150c36c86950dbe16fc00b80030a2a00143fb8c7f0cea221c2828027170205e4540844500360bac30d81af005d016e02d8017000a150c36c8917128222840fd800b07ee1fca02dc01700060014446800b1bd600d62a186d7041e177a00bc0030156005c01a88950e6221da01ac01f006a005c0558731002e00d401b80ab0a861b6448b8b9f13021b5c454890303ee1cac3f680cd1b56017409581e8806f12741e28a04806b000c01a8875002e14542a186d712061b7c2df89310fee31fc06e80c104122ffc1458036806b005c055854303ee1b6436b86e3122e240c2e1803513022e7c3988c8700b6317c08f83c517fe363a01ac003002e150c36b89030dbe16fc36c894103ee0bcc055873f10ea1fdc63f8bff041208840f5819903d208a42e480351c360a44107808a8147000c09a8c7a811f0a2c0ae4017802e007a013c003004d013e056826a803325cc48183e1177a249c1f5833d0031005e0558017009e21da034c04302d6080c396822b056a08540a385e50145017e4b989030732029c02f8ab0809f000c43a872b008b150c49882d6802f000c0558017112a1fe40348003112a1fe42a186d9122e297c3a18695174a2604072894102de09cc08a89a90446109c019886b058e0e8441d40178156005c4598003002e042c2a1853b081a013a00bc0ab008a150c36c89310d2a250400b82d6808b000c055873f0fee31fc2a180270db21b8c12586951282196c2e180450122000c09a81ca808b01141978331064e109c5ed8411081e049c1df85f7011e094a048c0030a861b5c48182210dc6170c36c865b12821a5439f80b1016609c44d489e30446109c04880fb01fe084c1df82af077a0ae414683e5080502ce00182210e7e0c24066829b17fa0b0a058c0030e7e03b4056c107021208aa055c01f0a861b5c481807f1021029e48180a705362ef2053c97312060e645588bbd07d603840f380188093150436f86670db226ec4f9821500920334339823906da0b1c16e8302812f09ec57f8380812b102c1bb837e8127000c0dd8075010202bc1ba408d800621d40fd88a080ab0154430408981aa03e403382290c0e08ec0bf817480fb176c186865c80df29d41ad404f85161b6436b865d0816013a00bc017002600545ed871480db035c38a405390822fc45de404f920622a41108b8905ed00b60a3858080430acc2bf82ae8033008427840038032000c02540118a0a11f417f8ad70021000e001804f05a62c0c001802d0e2e013c5a0801900a5013e001807d0032003c001802d009e1c5c029c5430dbe1a8c633404f800a08d4416871710ca150c37185c30dae25cc36f85bf0d861c9c24284b1098a218c07b810501e2044418587eb146627541b484cf009e0e3c16c82f90c961132027c01f07ba0f8c11480d50b1e09bc6914033842604fa016c01f00a600cc28a804f001e0064393886b10c2150c36c86d70dc624c44a089031152170c5788221141e0194314806d08d200b4107828b115a00dc394820a80db218443589a110c5014e00c800f1005013e00184bb00670064027800380061c5c036807700da003c001800500a606ac019864f04c62df40414033801e000c002806d00a606ac019802480db000c007800500a601bc036881b042221b466b88ad0fd901be029800f00da00640018005103221842058c3c80db01bc00780530006305421a8019000a04442a286e30b861b5c45486d901ae206441f865d1bfa37cc4f98263158a103c05d892f04d1014e00780030e2e01b40298089004a01dc0b180050a0a29a4469827d0c360d64540808302f205bc113408980da014c00c80030222151436b88a902c6003c2828a6911a609f430d8359089a05e46d840538006014c0678051004a003c002808795ba020a029c019001e000c38b811100a61512037c01910bd014e36c86951bae2192020c20f1375000e0378003001e0064651400380de0104179800f0032014c5468757000501be00c886b00322a34125804105e6012c001c01f00da054407881110a8a1b6436b865b120625cc493833d0af215d41f58a71072208a40f5800312f6099c332809505d210dc32e400380060af409240538eae06aa020c01910d600640258019151a021c4e3402d9006388c058820f0516) (ReplayFast.packedGroup 6 0xc026803100022284003818f0029006e2058b7311450056005800101360132005c0030062000400580530082010c2a1820f0042005400d400b800600c4005820f04e6005c00085431bb61b6404c891710c222840f9800d890a015c217400b801a000c0188273002e107c00f8543006e0e0436c86df0dc60f1c48b89410d861a8c2e18b9f1142004c06a800b0bfe083c2ed82230056082408082b5023e2bdc0a3402b81de011a006c00300620004107873710f609cc00b841f003e150c1c08ddb012e1b641e28099122e21940f988a1001a20d41d6802f108d009e104808480070004001804d010201ac03b803b0376136424080a500c205e403d82bf0355000e0008017083e000c01988111102223c3a1854304e6083c36c86df0dae1b8c08e8381118a025c48b86c30d4622a42e18b9f1142096424e800b01ca03545358605045205d40c18281145d000e0138002801706940ad810301a9000e00080030015009e0488001100e2aa401e880a803b083c55a841b04ce06246bc40198022211200ac1830db21b5c094865d1152136c089823e8027004c00a8978801b09e453088c48017010401e804280030034002802b0032013400580df02f2012c01f81ab000218e4523400b80320134054800d0016014403d8005041e00ec20985df0dd2157a00cc00d0056007401384fb01be37fc0bc82d901b200b40148021003201245cb805c8033007400c8026805b003401580d9007e329403e8019805601e400c4027801a0074002800b0056009c010804f041e01042098933023200a2013c01d001a00fc00e802b001a0014005801f194a009c016402f882624ca016c1190059009e08c8026805b151437586d90dbe1b5c48b894100021a8c4b989811226207440f8813102a1f8c21582e311ca0e3c55083e303d1009e0658026803b0034002802b003a13ec06f8dff02f20b6408885450dae25cc454820f047609f42c783dd071e20fa00ec00d000a002c08885450db2083c02a400d80560034227801f006a2d0456380790032007407b88d4803b0074063802d006606ec426883b0ff21f7c4448545135609cc05a820f0e0a1b641e28ab514a202740804019968200e400c402d818e01b4016804d00c601aa016c0c700da151436b8931120622a403f82d7014500660168149003100b622783a517b2052c46a4019968200e41d2844f11aa006409e80da804f0cdc4094019889e2adc046852e801b011400f802b010e0064006802e8033022c019400d883e145400c88810e86213441d827305c60e6470383810dd61b6436f86d70dc60f141e3891712821a8c4b985c311ca26641f1802703d608a403281e901aa1ae421582e10019009e139813908760b841d640198a2a09cc013872f108620c4068854513561bac36b83c70032017c2154027883e145401380c7018200b42a1402784e615144d586eb0db21b7c36b86e10dc624c401683c5078e25043338903126e170c4ae8af1141e06c4118865f0cde0334013836d03921604414822b01920b3a016c2730db21b5c37189171282240c2e18981132e22840aa8221141e06c41e285fd005a0332048c5430db224c44a0827302aa0b5a046c3d111a900be40888070ffa00bc3ff408b80820084014802f805e27647034087806a0464015406380e20c4c031407d818e37143754027804e1b6201ac04b006a21aa022c04d010201ac0dd803b08e2020a01ac803006a1c9c022402b802e01d4005802b019e01ac043802480eb005c03580250126020a034c1c10105000e001813480bb000c66a405b8006377a029c0030e7d013e0018886809b000c03a404980061f72021c00311190106001887e806b000c434403380062252014c00310710086001884a8037000c3fb40178006005c00d872b10ea2014436802110e2150c36c86df0dc6245c4a086a30b862e7c00f8037130203940c980d50c02317c450815b108233cc0198b91044601f40778af70412047c042402180360084001800b100a21d40fd88b28043005c00d880510ee008404686e91206014c00f4027922e265c45083310002196c4a086d70dc624c448189730b8607141f48a5d141e08a40f486690cda19ec2fe84a5008616040e483c9028e386c1ce80288043287400184690036145440288750e56245c4a0899711420cc464289bd020e07241d6401b802e006c4308003003621a400d8027004200140248864804f000c010800b000a006c2a186d910d2386443140218006006c00b8d0b002e0084403800310fe09cc1c0804d0fdd008600d80170a861b6434a896110d6200c00188690a2a009c2a186d9128209ec1c0802102de02b2013c5430db2245c205869500821b5c48186df0d4624c404a828f0389003632e88e9001a00ca00dc01b002e0014013840b006a0012013c00310fe0174001887f0016009a024c5430db2125c05040218a861b5c48186df0d46078c36c8ba308161a5448b80410dc6170c0248121051e046c0ce80208093102c1bb81e3012a019413b86291a0e0e02020c4a30abe071c212402f8732303200dc02f0036005c2a186d90dae1a5448b894112e6258452f804111021fe4205816f174a2ee44cb8115015a0e5c1d0826b109a20ec47280488083006c01780170a861b6448b8a5f0d2a258436b89030dbe1a8c4a0804100ba1af40f18ba30fe6)) (q (ReplayFast.packedGroup 4 0x122c58a836906162e2c14a8a3303d6182c00e400d8012008400b80031682000402180290a861b5c454801f0db2002c02787c9041e2ad449983990d9e1b8c2e189730dbe1b0c32d894100a610d44628afd001a0c2c5c581e9045207ac2fe82670c16027c57b80270039003624581c908d60c8408380fb077d002e0048021002e000c5a08001008600a42a186d7120622a4005803307321b3c10786df0d8610d42348011090a0c2c037805a8017008414580228013002c001801f0012005c5a082730002150c1c080370db21b5c37183c7122e25044b985c311422e7c6618013090a064c06a8019002218043f888e304122a941cc820f023a0ad40338147016a0d2a005c0090122005c0018b4104e6107c3a1883b109a381c1cc820f0702025c46286d7023a2bb437588a9093a09ac49980c502b20222004c091002e000c5a0827300021cdc4478847106a007c10783990a8a26ac37586d90dae04741e283c7090a245c4a0865d115225cc00889bd05c2056444184190641000e00180310016083c01d800100ee020402680710036009400a86ef0de218bc31d85e30d8626f412c86cf082a105c0158073001a01640f580090c0a0ac43cd817508723002006c00d004900ae367820f04b2020402682d3086612140418a270562136c0f540158016) (ReplayFast.packedGroup 3 0x1e000c005841f000a01ac107800100ee01340548081168201cc03880830412001c4508899144e1bbc37886f50c5e18ec2f186c30b8626f439686cf02b228cc15a834706d203fc04440078006001400481bb00162d040268001090a0044003400b800a01ac0008077009a01a401240098ae20004002807700d602040268003086a02bc03a820f06ae071420f862f0c76023c327864d122e240c4508997173e2ffc495812b093a041c1f74005801200140554009800200240218053002e000c21a8b410052150c36c86df0dae1b0c4548973041e008436783991266002c0278ab50f92003413782710642))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4054 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1172 32),Z2483,Z3472⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4157,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1536 32),(R (R Z2751 u113 113) u125 125),Z3735⟩,⟨(R u6 Z647 6),Z1817,Z2840,Z3886⟩,⟨Z905,(R u106 (R u105 Z2150 105) 106),Z3246,Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1274,Z2548,Z3521⟩,⟨Z433,(R (R Z1581 u91 91) u96 96),Z2770,Z3787⟩,⟨(R u7 Z695 7),(R Z1875 u5 5),(R Z2883 u64 64),(R Z3920 u107 107)⟩,⟨(R Z1025 u5 5),(R u106 Z2260 106),Z3304,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4125 u107 107),(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3579⟩,⟨Z527,(R u1 Z1659 1),Z2793,Z3828⟩,⟨Z739,(R u7 Z1962 7),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3936⟩,⟨(R u6 Z1069 6),(R (R Z2302 u41 41) u61 61),Z3337,Z4013⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4141 u48 48),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1480 u89 89) u125 125),Z2690,Z3633⟩,⟨Z579,Z1752,Z2815,Z3863⟩,⟨(R u65 Z830 65),(R u71 Z2003 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3959 u107 107)⟩,⟨(R u7 Z1126 7),Z2394,Z3390,(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1181 32),Z2487,Z3498⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4161,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2755,Z3749⟩,⟨(R u6 Z653 6),(R Z1824 u52 52),Z2846,Z3901⟩,⟨Z921,Z2175,(R (R Z3259 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4103 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1294 u58 58),(R (R Z2567 u52 52) u58 58),Z3550⟩,⟨(R u106 Z463 106),(R u32 Z1601 32),Z2780,Z3801⟩,⟨(R u7 Z703 7),(R u6 Z1918 6),Z2891,(R Z3924 u48 48)⟩,⟨Z1039,(R u106 Z2264 106),(R Z3316 u96 96),Z4001⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4129 u107 107),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2644 u113 113) u123 123),Z3596⟩,⟨Z538,Z1699,Z2803,Z3832⟩,⟨Z772,(R u7 Z1974 7),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3941⟩,⟨(R u6 Z1076 6),(R (R Z2351 u42 42) u48 48),Z3353,Z4018⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4145 u48 48),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1487,Z2700,Z3663⟩,⟨Z596,Z1769,Z2820,Z3873⟩,⟨Z854,Z2023,(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z3963 u48 48)⟩,⟨(R u71 Z1139 71),Z2399,Z3417,(R (R Z4039 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4062,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1223 57),(R u57 Z2497 57),Z3508⟩,⟨⟨(R u1 Z376 1),Z4165,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u27 Z1545 27),Z2760,Z3774⟩,⟨(R u70 Z668 70),Z1847,Z2855,(R Z3905 u84 84)⟩,⟨Z952,(R (R Z2193 u41 41) u59 59),Z3291,Z3983⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3568⟩,⟨(R u27 Z477 27),(R (R u32 Z1611 32) u64 64),Z2784,Z3816⟩,⟨(R u71 Z720 71),(R u6 Z1925 6),Z2906,Z3928⟩,⟨Z1048,Z2268,Z3320,Z4005⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4133 u109 109),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1452 u61 61),Z2675,Z3616⟩,⟨(R Z551 u28 28),(R u106 Z1730 106),Z2807,Z3839⟩,⟨Z792,Z1979,(R (R Z3100 u122 122) u123 123),(R Z3945 u84 84)⟩,⟨(R u70 Z1099 70),(R u106 Z2368 106),Z3376,(R Z4024 u48 48)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4149,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1493 32),Z2713,Z3690⟩,⟨Z609,(R (R Z1798 u97 97) u107 107),Z2829,Z3877⟩,⟨Z863,Z2045,Z3211,Z3967⟩,⟨(R u71 Z1152 71),Z2418,Z3439,(R Z4043 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4082 u48 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2505 57),Z3514⟩,⟨Z421,(R u27 Z1552 27),Z2765,Z3780⟩,⟨Z686,Z1852,Z2863,Z3911⟩,⟨(R (R Z977 u28 28) u52 52),Z2231,Z3296,Z3991⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4111,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u27 Z1339 27),Z2607,Z3574⟩,⟨Z487,(R u1 Z1647 1),Z2788,Z3824⟩,⟨(R u71 Z727 71),(R u70 Z1946 70),Z2911,Z3932⟩,⟨(R u6 Z1060 6),Z2291,Z3328,Z4009⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4137 u109 109),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2681,Z3620⟩,⟨Z570,Z1746,Z2811,Z3859⟩,⟨(R u1 Z802 1),(R u71 Z1997 71),Z3158,Z3951⟩,⟨(R u7 Z1118 7),(R u106 Z2374 106),Z3384,Z4028⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4153,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1499,(R Z2725 u61 61),Z3721⟩,⟨(R u6 Z635 6),Z1806,Z2834,Z3881⟩,⟨Z898,Z2061,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3971⟩,⟨Z1158,Z2467,Z3446,(R Z4047 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4055 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1174 32),Z2484,Z3488⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1537 32),(R (R Z2752 u113 113) u125 125),Z3737⟩,⟨(R u6 Z648 6),(R Z1820 u52 52),Z2841,Z3896⟩,⟨(R u27 Z907 27),(R u106 (R u105 Z2152 105) 106),Z3247,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3524⟩,⟨(R Z443 u42 42),(R (R Z1585 u91 91) u96 96),Z2771,Z3789⟩,⟨(R u7 Z697 7),(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z2884 u52 52) u64 64),(R Z3921 u109 109)⟩,⟨(R Z1027 u5 5),(R u106 Z2261 106),Z3307,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4126 u107 107),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1417,(R (R Z2641 u113 113) u123 123),Z3589⟩,⟨Z528,(R Z1661 u41 41),Z2794,Z3829⟩,⟨(R u32 Z745 32),(R u7 Z1965 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3937⟩,⟨(R u6 Z1071 6),Z2329,Z3339,Z4014⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4142 u48 48),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1482 32),(R Z2696 u84 84),Z3635⟩,⟨Z580,Z1754,Z2817,Z3864⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R u71 Z2004 71),(R (R Z3183 u58 58) u61 61),(R Z3960 u107 107)⟩,⟨(R u7 Z1127 7),Z2395,Z3403,(R Z4034 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1186,(R u57 Z2490 57),Z3501⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4162,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2756,Z3756⟩,⟨Z656,(R Z1825 u52 52),Z2847,Z3902⟩,⟨Z937,Z2179,(R (R Z3260 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4104 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1295 u28 28) u58 58),Z2579,Z3563⟩,⟨(R u106 Z466 106),(R u32 (R Z1608 u28 28) 32),Z2781,Z3803⟩,⟨(R u7 Z704 7),(R u6 Z1920 6),Z2896,Z3925⟩,⟨Z1041,(R u106 Z2265 106),Z3317,Z4002⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4130 u107 107),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1428,(R Z2645 u123 123),Z3613⟩,⟨Z540,Z1705,Z2804,Z3833⟩,⟨Z778,(R u7 Z1976 7),Z3096,Z3942⟩,⟨(R u6 Z1077 6),(R (R Z2355 u42 42) u48 48),Z3372,Z4020⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4146 u48 48),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1488,Z2706,Z3670⟩,⟨Z599,Z1778,Z2821,Z3874⟩,⟨Z856,(R Z2033 u48 48),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z3964 u48 48)⟩,⟨(R u71 Z1144 71),Z2401,Z3434,(R (R Z4040 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4078,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1225 57),(R u57 Z2499 57),Z3509⟩,⟨⟨(R u1 Z379 1),Z4166,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1546 27),Z2761,Z3775⟩,⟨(R u70 Z670 70),Z1849,Z2856,(R Z3906 u84 84)⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2194 u41 41) u59 59),Z3292,Z3984⟩⟩,⟨⟨⟨Z161,Z4108,Z161,Z161⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3569⟩,⟨Z481,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2785,Z3817⟩,⟨(R u71 Z721 71),(R u70 Z1938 70),Z2907,Z3929⟩,⟨(R Z1053 u69 69),Z2269,Z3321,Z4006⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4134 u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1453 u61 61),Z2676,Z3617⟩,⟨(R Z552 u28 28),(R u106 Z1733 106),Z2808,Z3841⟩,⟨(R u1 Z795 1),(R u71 Z1991 71),(R (R Z3101 u122 122) u123 123),(R Z3946 u84 84)⟩,⟨Z1110,Z2369,Z3378,Z4025⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4150,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1494 32),(R Z2721 u61 61),Z3696⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1799,Z2830,Z3878⟩,⟨Z866,Z2054,Z3231,Z3968⟩,⟨(R u71 Z1153 71),(R (R Z2430 u107 107) u109 109),Z3441,(R Z4044 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4083,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2506 57),Z3515⟩,⟨Z422,(R u27 Z1553 27),Z2766,Z3783⟩,⟨(R u7 Z688 7),Z1860,(R (R Z2880 u52 52) u64 64),Z3912⟩,⟨Z1004,Z2232,Z3298,Z3992⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4112,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3575⟩,⟨(R u27 Z490 27),(R u1 Z1650 1),Z2790,Z3825⟩,⟨(R u71 Z729 71),(R u70 Z1947 70),(R u57 Z2927 57),Z3933⟩,⟨(R u6 Z1063 6),(R (R Z2297 u41 41) u61 61),Z3331,Z4010⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4138 u109 109),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2684,Z3625⟩,⟨Z575,Z1748,Z2812,Z3860⟩,⟨(R u1 Z804 1),(R u71 Z1999 71),Z3178,Z3952⟩,⟨(R u7 Z1120 7),(R Z2379 u109 109),Z3385,Z4029⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,Z1500,(R (R Z2747 u113 113) u125 125),Z3722⟩,⟨(R u6 Z638 6),Z1810,Z2837,Z3882⟩,⟨(R u27 Z900 27),(R u106 (R u105 Z2145 105) 106),(R (R Z3236 u59 59) u64 64),Z3972⟩,⟨Z1163,Z2473,Z3456,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1176,Z2485,Z3491⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4159,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1538 32),Z2753,Z3743⟩,⟨(R u6 Z650 6),(R Z1822 u52 52),Z2843,Z3897⟩,⟨(R u27 Z913 27),(R u106 Z2154 106),Z3257,Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3545⟩,⟨(R Z446 u42 42),(R u32 Z1589 32),Z2776,Z3791⟩,⟨(R u7 Z700 7),Z1905,(R (R Z2885 u52 52) u64 64),(R Z3922 u109 109)⟩,⟨Z1035,(R u106 Z2262 106),(R Z3314 u96 96),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4127 u107 107),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R (R Z2642 u113 113) u123 123),Z3591⟩,⟨Z532,Z1693,Z2796,Z3830⟩,⟨(R u32 Z751 32),(R u7 Z1967 7),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3938⟩,⟨(R u6 Z1073 6),Z2337,Z3341,(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4143 u48 48),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1485 32),(R Z2698 u84 84),Z3645⟩,⟨Z587,Z1760,Z2818,Z3866⟩,⟨Z847,Z2011,(R (R Z3184 u58 58) u64 64),(R Z3961 u109 109)⟩,⟨(R u7 Z1129 7),Z2396,Z3413,(R Z4036 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4060,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R (R Z1210 u84 84) u96 96),(R u57 Z2493 57),Z3505⟩,⟨⟨(R u1 Z370 1),Z4163,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1543 32),Z2757,Z3757⟩,⟨(R u70 Z661 70),Z1837,Z2849,Z3903⟩,⟨(R (R Z945 u84 84) u91 91),Z2188,(R Z3261 u125 125),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4105 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),(R (R Z2588 u113 113) u122 122),Z3564⟩,⟨(R Z468 u73 73),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2782,Z3806⟩,⟨(R u7 Z706 7),(R u6 Z1923 6),Z2897,Z3926⟩,⟨Z1043,Z2266,Z3318,Z4003⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4131 u107 107),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1450 u61 61),(R (R Z2646 u113 113) u123 123),Z3614⟩,⟨(R Z548 u28 28),(R Z1715 u42 42),Z2805,Z3835⟩,⟨(R Z786 u96 96),(R u7 Z1977 7),Z3097,Z3943⟩,⟨(R u70 Z1086 70),(R u106 Z2366 106),Z3373,(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4147,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1490,Z2707,Z3680⟩,⟨(R Z601 u5 5),(R (R Z1794 u97 97) u107 107),Z2823,Z3875⟩,⟨Z858,(R Z2035 u48 48),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3965⟩,⟨(R u71 Z1148 71),(R Z2404 u48 48),Z3436,(R Z4041 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4080 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1226 57),(R u57 Z2502 57),Z3510⟩,⟨⟨(R u1 Z382 1),Z4167,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u27 Z1547 27),Z2762,Z3776⟩,⟨(R u70 Z674 70),Z1850,Z2859,Z3907⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z2196 u41 41) u59 59),Z3293,Z3987⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,(R u27 Z1333 27),Z2594,Z3570⟩,⟨(R u27 Z484 27),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2786,Z3820⟩,⟨(R u71 Z723 71),(R u70 Z1941 70),Z2909,Z3930⟩,⟨(R Z1054 u69 69),Z2278,Z3325,Z4007⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4135 u109 109),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1468,Z2678,Z3618⟩,⟨(R Z553 u28 28),(R u106 Z1736 106),Z2809,Z3854⟩,⟨(R u1 Z798 1),(R u71 Z1993 71),(R (R Z3102 u122 122) u123 123),Z3947⟩,⟨(R u7 Z1113 7),Z2371,Z3380,Z4026⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4151,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1496 32),(R Z2722 u61 61),Z3716⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1800,Z2832,Z3879⟩,⟨Z868,Z2059,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3969⟩,⟨(R u71 Z1155 71),(R (R Z2434 u107 107) u109 109),Z3443,(R Z4045 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4084,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1235 57),Z2511,Z3517⟩,⟨Z424,Z1575,Z2767,Z3784⟩,⟨(R u7 Z691 7),Z1866,(R (R Z2881 u52 52) u64 64),Z3916⟩,⟨Z1019,Z2233,Z3301,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z4123 u107 107) u109 109),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3577⟩,⟨(R u27 Z493 27),(R u1 Z1653 1),Z2791,Z3826⟩,⟨(R u71 Z730 71),(R u70 Z1950 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3934⟩,⟨(R u6 Z1065 6),(R (R Z2299 u41 41) u61 61),Z3333,Z4011⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4139 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1478 u94 94) u125 125),Z2685,Z3627⟩,⟨Z577,Z1749,Z2813,Z3861⟩,⟨(R u1 Z806 1),(R u71 Z2000 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3955⟩,⟨(R u7 Z1122 7),Z2382,Z3386,Z4030⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4155,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1534,(R (R Z2748 u113 113) u125 125),Z3724⟩,⟨(R u6 Z642 6),Z1812,Z2838,Z3883⟩,⟨Z902,(R u106 (R u105 Z2147 105) 106),(R (R Z3237 u59 59) u61 61),Z3973⟩,⟨(R u32 Z1168 32),Z2476,Z3469,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1178 32),Z2486,Z3495⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4160,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2754,Z3746⟩,⟨(R u6 Z651 6),(R Z1823 u52 52),Z2845,Z3900⟩,⟨(R u27 Z916 27),(R (R u106 Z2169 106) u122 122),(R (R Z3258 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3546⟩,⟨(R u106 Z460 106),(R u32 Z1595 32),Z2777,Z3792⟩,⟨(R u7 Z701 7),(R u6 Z1915 6),Z2887,(R Z3923 u48 48)⟩,⟨Z1037,(R u106 Z2263 106),(R Z3315 u96 96),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4128 u107 107),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2643 u113 113),Z3593⟩,⟨Z534,Z1696,Z2797,Z3831⟩,⟨(R Z761 u48 48),(R u7 Z1968 7),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3940⟩,⟨(R u6 Z1074 6),Z2339,Z3351,Z4016⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4144 u48 48),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1486,(R Z2699 u84 84),Z3656⟩,⟨Z590,Z1763,Z2819,Z3868⟩,⟨Z849,Z2017,(R (R Z3205 u122 122) u125 125),(R Z3962 u109 109)⟩,⟨(R u7 Z1130 7),Z2398,Z3415,(R (R Z4038 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4061,Z35,Z35⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2496 57),Z3506⟩,⟨⟨(R u1 Z373 1),Z4164,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1544 32),Z2758,Z3763⟩,⟨(R u70 Z664 70),Z1841,Z2850,Z3904⟩,⟨(R (R Z949 u84 84) u91 91),(R (R Z2191 u41 41) u59 59),(R (R Z3263 u123 123) u125 125),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3566⟩,⟨Z474,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2783,Z3811⟩,⟨(R u71 Z717 71),(R u6 Z1924 6),Z2899,Z3927⟩,⟨Z1045,Z2267,Z3319,Z4004⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4132 u48 48) u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1451 u61 61),Z2674,Z3615⟩,⟨(R Z550 u28 28),(R Z1718 u42 42),Z2806,Z3837⟩,⟨(R Z789 u96 96),(R u7 Z1978 7),(R (R Z3099 u122 122) u123 123),Z3944⟩,⟨(R u70 Z1093 70),(R u106 Z2367 106),Z3375,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4148,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1492 32),Z2712,Z3689⟩,⟨(R Z602 u5 5),(R (R Z1796 u97 97) u107 107),Z2824,Z3876⟩,⟨Z860,Z2042,(R (R Z3210 u94 94) u122 122),Z3966⟩,⟨(R u71 Z1150 71),Z2416,Z3437,(R Z4042 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4081 u109 109),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2503 57),Z3512⟩,⟨(R Z391 u41 41),Z1549,Z2764,Z3778⟩,⟨(R Z682 u94 94),Z1851,Z2862,Z3908⟩,⟨(R (R Z976 u28 28) u52 52),Z2223,Z3295,Z3988⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4110,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u27 Z1336 27),Z2606,Z3572⟩,⟨(R u27 Z486 27),(R u1 Z1644 1),Z2787,Z3823⟩,⟨(R u71 Z726 71),(R u70 Z1944 70),Z2910,Z3931⟩,⟨Z1057,Z2280,Z3327,Z4008⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4136 u109 109),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1475 u89 89) u94 94),Z2679,Z3619⟩,⟨Z567,(R Z1742 u97 97),Z2810,Z3858⟩,⟨(R u1 Z800 1),(R u71 Z1994 71),(R Z3104 u122 122),Z3948⟩,⟨(R u7 Z1116 7),(R u106 Z2372 106),Z3382,Z4027⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4152,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1497 32),(R Z2724 u61 61),Z3719⟩,⟨Z633,Z1803,Z2833,Z3880⟩,⟨Z870,Z2060,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3970⟩,⟨(R u71 Z1156 71),Z2464,Z3445,(R Z4046 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4085,Z88,Z88⟩,Z1269,Z2541,Z3519⟩,⟨Z427,Z1576,Z2768,Z3786⟩,⟨(R u7 Z694 7),Z1869,(R Z2882 u52 52),(R Z3919 u107 107)⟩,⟨Z1022,Z2243,Z3302,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z4124 u48 48) u107 107),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3578⟩,⟨(R (R (R Z526 u73 73) u91 91) u107 107),(R u1 Z1656 1),Z2792,Z3827⟩,⟨(R u71 Z732 71),Z1958,Z3052,Z3935⟩,⟨(R u6 Z1067 6),(R (R Z2301 u41 41) u61 61),Z3335,Z4012⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4140 u48 48),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2687,Z3632⟩,⟨Z578,Z1751,Z2814,Z3862⟩,⟨(R u1 Z811 1),(R u71 Z2002 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3956⟩,⟨(R u7 Z1124 7),Z2393,Z3388,Z4031⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4156,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2750 u125 125),Z3733⟩,⟨(R u6 Z644 6),Z1814,Z2839,Z3884⟩,⟨(R u27 Z903 27),(R u106 (R u105 Z2148 105) 106),Z3245,Z3974⟩,⟨Z1170,Z2482,Z3470,(R Z4053 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
