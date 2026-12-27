import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 15638077639) (lf 1062977070778040484)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 15101206735) (lf 62129722712165)) (node (node (lf 84628054252196339615170568) (lf 14630838362) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 136904298930389) (lf 70926084186161)) (node (node (lf 12819112095) (lf 123156577386536) (lf 12819112095) (lf 12819112095)) (lf 96114251522628260181950494) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 73733) (lf 3211601) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 16644964464) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 58829979639883) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 1187845) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 1744981) (lf 139104396091621)) (node (node (lf 7969822190145161576584) (lf 10201735192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858360472) (lf 122610379350227) (lf 1085498367650955440)) (node (node (lf 123705863938201) (lf 131953610063926) (lf 123705863938201) (lf 123705863938201)) (lf 11806492702015303909424) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 32438613270563) (lf 7315497035) (lf 136905372803301)) (node (node (lf 702645114753925252) (lf 14630821978) (lf 702645114753925252) (lf 702645114753925252)) (lf 797232803100295312) (lf 990909030104334484) (lf 62129856929871)) (node (node (lf 120409073901723) (lf 15302008932) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 53332555816989) (lf 16711876792)) (node (node (lf 8338730055520019054755) (lf 119860995244116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1613893) (lf 106390194929469984315408416) (lf 3490077))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 14027448523) (lf 1630362445917274154)) (node (node (lf 118209782161559) (lf 17046741118) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1777753) (lf 140203773485287)) (node (node (lf 10805813397) (lf 116558433779736) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 123709890928797) (lf 140203706269886)) (node (node (lf 1368103) (lf 16913186902) (lf 1368103) (lf 1368103)) (lf 12027736546106338197510) (lf 15504007331) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447494) (lf 16644866148) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14564335813) (lf 1892455)) (node (node (lf 270353) (lf 3359103) (lf 270353) (lf 270353)) (lf 8707709976289488486564) (lf 16175079633) (lf 59930565189677)) (node (node (lf 101715094462613) (lf 15301927012) (lf 101715094462613) (lf 101715094462613)) (lf 3825655849) (lf 136903762026649) (lf 111225898279995991998988336)) (node (node (lf 14966579355) (lf 131952670539816) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 52232909938719) (lf 3211529))) (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 17047683198) (lf 101716168335497) (lf 101716168335497)) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 12013756563) (lf 10201636888) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 1531274456747122708) (lf 139104396091565)) (node (node (lf 32437539397651) (lf 12215001142) (lf 32437539397651) (lf 32437539397651)) (lf 34638576050203) (lf 121510733439131) (lf 1728691)) (node (node (lf 1008894837687255184) (lf 116560715481146) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1597507) (lf 140202699579551) (lf 3293463))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (lf 58827831894059) (lf 100344827939109294114947140) (lf 15638241449)) (node (node (lf 30238247673875) (lf 15301910628) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 981886983952629915) (lf 15704662122) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844221082) (lf 53332555767837) (lf 16980476092)) (node (node (lf 6778298403) (lf 128657088397396) (lf 6778298403) (lf 6778298403)) (lf 55531042086981) (lf 1013431976714764496) (lf 3391779))) (node (node (node (lf 253969) (lf 3539307) (lf 253969) (lf 253969)) (lf 1417261) (lf 13893198023) (lf 131407546245291)) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957927) (lf 53332287332377) (lf 140203773485231)) (node (node (lf 14832345237) (lf 125354526933016) (lf 14832345237) (lf 14832345237)) (lf 138551150198940) (lf 139103053717661) (lf 8657969249)) (node (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (lf 14430101703) (lf 1876069) (lf 3440941)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 131956831289446) (lf 57727112241189) (lf 57727112241189)) (lf 1044953874766020804) (lf 131407277777095)) (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 14295916739) (lf 139104396091627)) (node (node (lf 88520954912905) (lf 15704580202) (lf 88520954912905) (lf 88520954912905)) (lf 3825541145) (lf 9150593986187843240088) (lf 132507192107217)) (node (node (lf 8191210140627843104918) (lf 102266795671606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 123710025195679) (lf 3244301))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 129206509461699) (lf 15638257893)) (node (node (lf 1677893651) (lf 12214902838) (lf 1677893651) (lf 1677893651)) (lf 3288719401) (lf 119311307530389) (lf 9298240007368016167084)) (node (node (lf 10404224882845128286226) (lf 14228267092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371814563866) (lf 999920078253867210) (lf 1040439)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (lf 14161584323) (lf 9371950412022486253726) (lf 3473689))) (node (node (node (lf 368645) (lf 3424613) (lf 368645) (lf 368645)) (lf 102816082665643) (lf 15906480331) (lf 16712016041)) (node (node (lf 47832447000599) (lf 15704563818) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 122609976631447) (lf 110621361574202983892762670)) (node (node (lf 1946378261) (lf 2031761) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 123709890977949) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 139652204838996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15369543875) (lf 1013431976446263456) (lf 3309861))) (node (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 16040714439) (lf 131407411962027)) (node (node (lf 7896026205551489900678) (lf 12214919222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841255) (lf 119311441764505) (lf 9372026984762366017710)) (node (node (lf 2214846487) (lf 16644243480) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 96218610196643) (lf 16913219674) (lf 96218610196643) (lf 96218610196643)) (lf 127008023044291) (lf 13134568226422339960868) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 131957099724906) (lf 57727649128457) (lf 57727649128457)) (lf 1044953874766020744) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 1105925) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 14430134419) (lf 130307900350669)) (node (node (lf 101715631349897) (lf 2064519) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 1558297154291458074) (lf 1085498367919587536)) (node (node (lf 2214830105) (lf 123157516910646) (lf 2214830105) (lf 2214830105)) (lf 1144019320927797406) (lf 140202833862863) (lf 3162383))) (node (node (node (lf 1122439) (lf 3473755) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 5704491029) (lf 14228168788) (lf 5704491029) (lf 5704491029)) (lf 7583703081) (lf 121510330671253) (lf 9298240007367613317292)) (node (node (lf 102814874558611) (lf 14630920282) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648939) (lf 999919527894007962) (lf 1684415536714924086)) (node (node (lf 12013854883) (lf 16644522042) (lf 12013854883) (lf 12013854883)) (lf 15235342531) (lf 106389051217826615441096736) (lf 3195163))) (node (node (node (lf 1679505) (lf 3359079) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 14832738501) (lf 61030211084331)) (node (node (lf 100615582834835) (lf 2031749) (lf 100615582834835) (lf 100615582834835)) (lf 169328817668132) (lf 999917878962176150) (lf 132507192058063)) (node (node (lf 10805813403) (lf 17046839422) (lf 10805813403) (lf 10805813403)) (lf 4094124077) (lf 139103053766861) (lf 140203773386943)) (node (node (lf 774711505958748292) (lf 126458199326806) (lf 774711505958748292) (lf 774711505958748292)) (lf 15369674949) (lf 15369789635) (lf 3408169))) (node (node (node (lf 1433735) (lf 3506545) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 48930482233367) (lf 14228185172) (lf 48930482233367) (lf 48930482233367)) (lf 855785096552530070) (lf 16711885015) (lf 1974385)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 4228309023) (lf 53332690034767) (lf 3350935)) (node (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 14564253893) (lf 130307497681093) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 14027382921) (lf 1044961022799544484)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 16174948559) (lf 62129722712141)) (node (node (lf 84628054252200188107210760) (lf 15033171975) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 466999) (lf 123709622493337) (lf 111225898279995991999184976)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 16913399920) (lf 92919941079177) (lf 92919941079177)) (lf 58829979607107) (lf 1908841)) (node (node (lf 14161191059) (lf 1089553) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 7969822190145161560200) (lf 11274616849) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 122610379350219) (lf 1085497268139327664)) (node (node (lf 725166411895472272) (lf 16644489270) (lf 725166411895472272) (lf 725166411895472272)) (lf 11806492702015303909408) (lf 140202699612367) (lf 3162391))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 58826892337187) (lf 5436448837) (lf 16175145189)) (node (node (lf 954848892909928580) (lf 15033171973) (lf 954848892909928580) (lf 954848892909928580)) (lf 1080961229026328720) (lf 990910679573102740) (lf 62129856929839)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 51133398294605) (lf 136904768684216)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 46734412128323) (lf 123710025212121) (lf 3522845))) (node (node (node (lf 1679517) (lf 3441003) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 14027448519) (lf 1630363545428901930)) (node (node (lf 100615985488019) (lf 1187847) (lf 100615985488019) (lf 100615985488019)) (lf 4228309031) (lf 53332287348821) (lf 131407411994831)) (node (node (lf 12684894365) (lf 117657945423896) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 139103322218701) (lf 70927023743073)) (node (node (lf 30239321546787) (lf 139652339056726) (lf 30239321546787) (lf 30239321546787)) (lf 13893165251) (lf 15772442819) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 16913301604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15638077637) (lf 13208364209916567142438)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (lf 1433647) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 101715631349911) (lf 15435874311) (lf 101715631349911) (lf 101715631349911)) (lf 3825655833) (lf 16711950553) (lf 111225898279995991730552880)) (node (node (lf 12819095703) (lf 16644374568) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 17047715966) (lf 128105521160359) (lf 128105521160359)) (lf 129206375243971) (lf 62129454227497)) (node (node (lf 14161240211) (lf 11274616837) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 1531272257522401300) (lf 139104127590605)) (node (node (lf 50031738724379) (lf 12482723857) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881812010) (lf 121510733373595) (lf 15168323762)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 8265145767599913156766) (lf 3375385))) (node (node (node (lf 368657) (lf 3539297) (lf 368657) (lf 368657)) (lf 58827831861283) (lf 14027432139) (lf 16712081641)) (node (node (lf 47830433718291) (lf 15435874309) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 122610110882003) (lf 61030076833871)) (node (node (lf 981886983818403986) (lf 16107044881) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 123709890978005) (lf 16980345020)) (node (node (lf 3020234789) (lf 131955623329876) (lf 3020234789) (lf 3020234789)) (lf 11953940561512599404548) (lf 8302034753247350751392) (lf 3424547))) (node (node (node (lf 385041) (lf 3309933) (lf 385041) (lf 385041)) (lf 3020251173) (lf 14966972619) (lf 130307900334283)) (node (node (lf 6715326495144419672198) (lf 11274616839) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091751) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 14832607389) (lf 126454038577176) (lf 14832607389) (lf 14832607389)) (lf 138551150084252) (lf 9298167940976811344076) (lf 3162371)) (node (node (lf 30239724199971) (lf 128657491050586) (lf 30239724199971) (lf 30239724199971)) (lf 15503843527) (lf 59930162274341) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 16644882534) (lf 57727649128487) (lf 57727649128487)) (lf 972891882010476680) (lf 131407277777063)) (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 14295916691) (lf 132507057873101)) (node (node (lf 101715631349909) (lf 16107233392) (lf 101715631349909) (lf 101715631349909)) (lf 3825541145) (lf 1794139) (lf 132507192107185)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 123710025162959) (lf 3260685))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 5704425491) (lf 12482723845) (lf 5704425491) (lf 5704425491)) (lf 62125695688745) (lf 121510330785989) (lf 8855504637150434525356)) (node (node (lf 10404368998033204142098) (lf 14362001425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 999920078253867162) (lf 843863)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (lf 15235326147) (lf 1843297) (lf 3490073))) (node (node (node (lf 9887797121271134814212) (lf 3457381) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361732267) (lf 14027432133) (lf 9150666052579048063144)) (node (node (lf 84022336846697872777953286) (lf 16107044869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 837769598262853778) (lf 118211661586583) (lf 132507192090855)) (node (node (lf 4093878299) (lf 2064401) (lf 4093878299) (lf 4093878299)) (lf 499771) (lf 121510733455565) (lf 8523735135)) (node (node (lf 125905424130211) (lf 119861129461846) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 1013430876934635680) (lf 3211559))) (node (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 16040845519) (lf 129207851638955)) (node (node (lf 7896026205551422750854) (lf 12482723847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841239) (lf 15101272279) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 16912678936) (lf 2080595991) (lf 2080595991)) (lf 4228341791) (lf 9298167940976408625308) (lf 3227907)) (node (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 127008023109831) (lf 1603338648727093284) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 16644915306) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1044953874766004360) (lf 1071984270166999206)) (node (node (lf 1812127763) (lf 1089543) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14698569923) (lf 130307900350637)) (node (node (lf 6789122479188201341064) (lf 17046683655) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 12765570287955624935450) (lf 1085498367919587504)) (node (node (lf 6509830173) (lf 125356540198966) (lf 6509830173) (lf 6509830173)) (lf 4228259873) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 1053962173398221003) (lf 16712016103)) (node (node (lf 117108257235091) (lf 14362001413) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 990910679573217476) (lf 1957999)) (node (node (lf 120409073885339) (lf 15033171985) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 1810525) (lf 136904835801273)) (node (node (lf 15235080355) (lf 16912957498) (lf 15235080355) (lf 15235080355)) (lf 14161633475) (lf 106390194929471084095537184) (lf 3244315))) (node (node (node (lf 1286277) (lf 3408231) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 15906480325) (lf 59930564976683)) (node (node (lf 118207768879251) (lf 2064389) (lf 118207768879251) (lf 118207768879251)) (lf 169328817668116) (lf 972895731106496662) (lf 132507192058031)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 139103053766813) (lf 17114710238)) (node (node (lf 1026913085091496068) (lf 128657222615126) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8412670172895966150788) (lf 15369789603) (lf 3424553))) (node (node (node (lf 1695879) (lf 3539313) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 62128917192781) (lf 1062978719843958954)) (node (node (lf 48932092846103) (lf 14362001415) (lf 48932092846103) (lf 48932092846103)) (lf 828762948696850582) (lf 14564384921) (lf 62129856946225)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341879) (lf 69825498701915) (lf 3416479)) (node (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 15637995717) (lf 128108474179749) (lf 3359035))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 128658162139236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15638143175) (lf 1062975421309026468)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 15101206733) (lf 62129722712109)) (node (node (lf 84628054252200188107194376) (lf 15033491552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825655849) (lf 16711885013) (lf 111225898279995991999184944)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 69825498701855) (lf 3383707))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 139654083887216) (lf 128104447402149) (lf 128104447402149)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 10403111059) (lf 1187973) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 1531274456747122756) (lf 132507057823917)) (node (node (lf 1269787) (lf 11275477032) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 122610379350171) (lf 1859795)) (node (node (lf 1008894837821505680) (lf 16912924726) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11806492702015035408416) (lf 140202699612319) (lf 3211543))) (node (node (node (lf 11342651529) (lf 3473761) (lf 11342651529) (lf 11342651529)) (lf 58827831877675) (lf 7315529805) (lf 16712016101)) (node (node (lf 954848893111279748) (lf 15033475168) (lf 954848893111279748) (lf 954848893111279748)) (lf 1080961229026295952) (lf 1761367) (lf 69826572574823)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 51133398294557) (lf 139104127525053)) (node (node (lf 2751766563) (lf 125358553464916) (lf 2751766563) (lf 2751766563)) (lf 55530505150531) (lf 123710025179345) (lf 3408159))) (node (node (node (lf 1679533) (lf 3457387) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 14966989007) (lf 131407546245347)) (node (node (lf 118208171532435) (lf 1187975) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 48934106603545) (lf 131407411994799)) (node (node (lf 14832378013) (lf 119856968712216) (lf 14832378013) (lf 14832378013)) (lf 103916332482716) (lf 139103322218653) (lf 8658083953)) (node (node (lf 56627600613411) (lf 123159932829786) (lf 56627600613411) (lf 56627600613411)) (lf 14430036163) (lf 15772442787) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 15638143173) (lf 131407277777123)) (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 3288719403) (lf 14430150867) (lf 62129722662957)) (node (node (lf 101715094462601) (lf 15436144742) (lf 101715094462601) (lf 101715094462601)) (lf 466985) (lf 136904298930329) (lf 111225898279994892218925104)) (node (node (lf 14966579351) (lf 16912810024) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 123710025195727) (lf 3178765))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (lf 101716705222821) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 11275378728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 50031738740763) (lf 12483436602) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881811994) (lf 122610245066907) (lf 1040487)) (node (node (lf 1306066984232058915) (lf 119859250413626) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 13356277955) (lf 9371954918371161129118) (lf 3408153))) (node (node (node (lf 630801) (lf 3375461) (lf 630801) (lf 630801)) (lf 10994520702001000833058) (lf 13758980293) (lf 136905372803241)) (node (node (lf 30238650343447) (lf 15436128358) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 122610110881991) (lf 69826438324303)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 123709890977997) (lf 139104060407996)) (node (node (lf 6778331173) (lf 16644735060) (lf 6778331173) (lf 6778331173)) (lf 13758931139) (lf 1013431976714764448) (lf 3522851))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (lf 7315234859) (lf 16040714443) (lf 130307900334251)) (node (node (lf 7895918115861830975622) (lf 11275395112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 14564384981) (lf 140203773452463)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 8265136760400524181660) (lf 3187075)) (node (node (lf 56628003266595) (lf 131956025983066) (lf 56628003266595) (lf 56628003266595)) (lf 15503909063) (lf 1603340847951945796) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 16913317990) (lf 57727112241161) (lf 57727112241161)) (lf 1044949476048404616) (lf 128108608413863)) (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 14698602707) (lf 132507057873069)) (node (node (lf 101715094446217) (lf 2031623) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 52232909840411) (lf 132507192074449)) (node (node (lf 2214846489) (lf 117659958689846) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298398) (lf 140202833862871) (lf 3293453))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 1946361877) (lf 12483338298) (lf 1946361877) (lf 1946361877)) (lf 7583703087) (lf 121510330785941) (lf 9298240007368015970476)) (node (node (lf 102815008792731) (lf 14362484822) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 999920078253801626) (lf 843831)) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (lf 13624729795) (lf 53332689952801) (lf 3522841))) (node (node (node (lf 1286289) (lf 3506533) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 14832771277) (lf 1925227)) (node (node (lf 84023517438318590189256710) (lf 16107217008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4093943829) (lf 122609976533143) (lf 140203907735787)) (node (node (lf 6241361941) (lf 2064529) (lf 6241361941) (lf 6241361941)) (lf 4094124077) (lf 139103053766869) (lf 8523735103)) (node (node (lf 125905692565667) (lf 123159664394326) (lf 125905692565667) (lf 125905692565667)) (lf 14295867589) (lf 15504023779) (lf 3227943))) (node (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (lf 90673421238059478307651620) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 136904298930391) (lf 9372026984762365821102)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 8523341883) (lf 1826911) (lf 3252619)) (node (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 130307766132963) (lf 3506485)))) (node (node (node (node (lf 873787397950718084) (lf 3440973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 16913350762) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 14698569875) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 17046757502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717040758936) (lf 1558296054712582170) (lf 8892402629997261095088)) (node (node (lf 6509830169) (lf 126456051843126) (lf 6509830169) (lf 6509830169)) (lf 4094042145) (lf 122610245099727) (lf 3244303))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1679437) (lf 136904835915945)) (node (node (lf 117108525670547) (lf 14362386518) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 990910679573217428) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 15033573472) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 53332555817045) (lf 16712007896)) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (lf 15235375299) (lf 106390194929471084095471648) (lf 3277083))) (node (node (node (lf 1417349) (lf 3539303) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 15906611405) (lf 1630363545496281162)) (node (node (lf 100615985504407) (lf 2064517) (lf 100615985504407) (lf 100615985504407)) (lf 169328549068820) (lf 999917878962077846) (lf 140203907735759)) (node (node (lf 12684861595) (lf 100065759117336) (lf 12684861595) (lf 12684861595)) (lf 499757) (lf 123709890928845) (lf 17114710206)) (node (node (lf 1026915284114751620) (lf 131955757547606) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630279) (lf 15772475619) (lf 3457321))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 12396716465226540220432) (lf 1071985919098699946)) (node (node (lf 48930482233353) (lf 14362402902) (lf 48930482233353) (lf 48930482233353)) (lf 855785096552431766) (lf 136903762043033) (lf 62129856913457)) (node (node (lf 10805829787) (lf 117659019165736) (lf 10805829787) (lf 10805829787)) (lf 8523341871) (lf 53332690034719) (lf 3449251)) (node (node (lf 100617059360931) (lf 16644833376) (lf 100617059360931) (lf 100617059360931)) (lf 13356277897) (lf 130307497435301) (lf 3391803))))) (node (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 131956697071716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15637995657) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 15906349229) (lf 16174948557) (lf 59930565189709)) (node (node (lf 88520954929301) (lf 15301640199) (lf 88520954929301) (lf 88520954929301)) (lf 3825655833) (lf 14564368537) (lf 111225344864161882050265136)) (node (node (lf 12819095707) (lf 128654135607336) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 69825364451415) (lf 3178761))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 97318121824393) (lf 2064632) (lf 97318121824393) (lf 97318121824393)) (lf 129206509478091) (lf 57731273498665)) (node (node (lf 14161207443) (lf 10200743941) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 12544200349672429617172) (lf 139104396091597)) (node (node (lf 50029859676187) (lf 12214255633) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 121510733439179) (lf 1859763)) (node (node (lf 1008894837821472912) (lf 139650191573046) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 11806492700915523780640) (lf 140202699579599) (lf 3227927))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827026554915) (lf 6241755205) (lf 136904835899561)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 1080961228892078224) (lf 6376054807) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 53332555767885) (lf 16980476124)) (node (node (lf 3020202019) (lf 126458065109076) (lf 3020202019) (lf 3020202019)) (lf 55531042021443) (lf 123709890961617) (lf 3359011))) (node (node (node (lf 918828892453732484) (lf 3506539) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944578930204834) (lf 16040730831) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 10200743943) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091763) (lf 53332287348761) (lf 140203773485263)) (node (node (lf 12684861589) (lf 123155503644696) (lf 12684861589) (lf 12684861589)) (lf 138551150198956) (lf 139103053717709) (lf 8658083937)) (node (node (lf 30239724216359) (lf 125358956118106) (lf 30239724216359) (lf 30239724216359)) (lf 15503777987) (lf 8634112179769926238370) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 128658296356966) (lf 22542605918217) (lf 22542605918217)) (lf 15637979273) (lf 128108608643271)) (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 14698586323) (lf 13429720636300764741676)) (node (node (lf 119309428007063) (lf 15704342535) (lf 119309428007063) (lf 119309428007063)) (lf 466969) (lf 16711884953) (lf 132507192107241)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 140202833862875) (lf 3195149))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (lf 128105521160357) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 1220629) (lf 12214255621) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 119311307530437) (lf 9298240007368016167116)) (node (node (lf 50031738707987) (lf 14227767313) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272302936090) (lf 122610245001371) (lf 1040471)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 9371954918370892693662) (lf 3424537))) (node (node (node (lf 237573) (lf 3391845) (lf 237573) (lf 237573)) (lf 10994736874783114616866) (lf 14832738507) (lf 16175145129)) (node (node (lf 47830836387863) (lf 15704342533) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 122610110881943) (lf 69826438324271)) (node (node (lf 2214830107) (lf 2031633) (lf 2214830107) (lf 2214830107)) (lf 855786745484361882) (lf 139103322218715) (lf 139104060407996)) (node (node (lf 6778363941) (lf 16913170516) (lf 6778363941) (lf 6778363941)) (lf 14295802051) (lf 1013431976714698912) (lf 3227941))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 14966972615) (lf 131407411962059)) (node (node (lf 7896026202252887867526) (lf 12214255623) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107859607) (lf 136903762043093) (lf 9372026984762366017742)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 4228341815) (lf 9298167940976811344028) (lf 3195139)) (node (node (lf 88859811120685952352403462) (lf 16644784218) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127007486173379) (lf 1603340847951945764) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 139653412798566) (lf 57727112224777) (lf 57727112224777)) (lf 1044953874094915720) (lf 131407143297191)) (node (node (lf 1204243) (lf 57349) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 14430134467) (lf 139104127639781)) (node (node (lf 119309428007061) (lf 2031751) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297257) (lf 1558297154291458122) (lf 132507057856721)) (node (node (lf 6509830175) (lf 119858981978166) (lf 6509830175) (lf 6509830175)) (lf 1144019321196232862) (lf 123710025162911) (lf 3326221))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 5704458261) (lf 14227767301) (lf 5704458261) (lf 5704458261)) (lf 7583703085) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 120407194837147) (lf 14630469649) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 990912328639266970) (lf 712759)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 14161600707) (lf 106390194929471084095537232) (lf 3162395))) (node (node (node (lf 1417361) (lf 3539301) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 15906513101) (lf 61030211084363)) (node (node (lf 84023517546408279781031942) (lf 2031621) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674337337364) (lf 999917878962176198) (lf 140203907735783)) (node (node (lf 85837127663781805736280084) (lf 17046683665) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124061) (lf 121510733455517) (lf 14093889002892771967038)) (node (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (lf 15369609413) (lf 15772459235) (lf 3375401))) (node (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 31338296188951) (lf 14227767303) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552530086) (lf 123709622509721) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 4228309039) (lf 53332690034775) (lf 3318163)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 14027382981) (lf 128108474425541) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 139653681234026) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 58829979623499) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 139269) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 8043744303020015894674) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 10200743953) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858475160) (lf 1558297154224209946) (lf 1085498367919390896)) (node (node (lf 123705863954585) (lf 128655075131446) (lf 123705863954585) (lf 123705863954585)) (lf 11806195463340117327904) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (lf 58827026571307) (lf 5436448843) (lf 15638257833)) (node (node (lf 117108525703317) (lf 14630469637) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 972894631594852500) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 15301640209) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 53332555817037) (lf 16712007864)) (node (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (lf 8338874188302428700867) (lf 106390194929471083827036192) (lf 3440925))) (node (node (node (lf 1679493) (lf 3359083) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 1695823) (lf 1630363545496281130)) (node (node (lf 118208171548823) (lf 17046683653) (lf 118208171548823) (lf 118208171548823)) (lf 169328817504276) (lf 999917328870719638) (lf 140203907735727)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 499741) (lf 139103322218709) (lf 17114579134)) (node (node (lf 1026915284316102788) (lf 16644751446) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12027664488512300269574) (lf 15504007363) (lf 3506473))) (node (node (node (lf 1695903) (lf 3309943) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 14027448525) (lf 1941613)) (node (node (lf 84628054252200188107210772) (lf 14630469639) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855784546461073558) (lf 15101272277) (lf 62129722695761)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 8523341855) (lf 69825498701911) (lf 3482023)) (node (node (lf 127005338427555) (lf 16913268832) (lf 127005338427555) (lf 127005338427555)) (lf 14564335815) (lf 1062977070778040516) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc44b8aa906a61fb43f787f30f0a1dec3bf87fb10be2024429832b07460e7c146806f049e108457e87390d96197438088d3042617cc46386410e792bf63b2872d11a62a444654af795ea2022576c0250042188c3288aec95eb221c3f74aeb89f22bd2569c887109d2a9635480668f6721243d9479b915e22ec07b8173024a031c4508899009e227c00f8001112e2a9457b8ad306da2b7c1bb836f11be22cc09887b90ee21e6c037845f0eba1d7c2ca85a91186020c27482a5116e0d3c54b83e514ad2b4e27088af061622ec39a87311196237c57588b709d22b4c4614aeb91ae1384012802115921cf446186230c96194446988ab0ed2087c15c87dd15d60e9257dc8d315f3192c39e4af791762a9445780c711ae138457ac73d03c22a2c57a47b791061eda57ac8cb0ca207a44554aa5915e0c2c07b80c70046008408287ad0ef6209c457802700461cd42558aa511952bce1a882d695e322143dc4aef804a008c16e4a5d8c46009401081e90442232c15c863511a50e6e21a853681ef03dc0ce88c314ba0344457839b11ad2bb610f88aa95d71dfc4064a9b804e008c255439b83262a6c1cd4ae98a161d0254dc8a111320e341c780830b321d6c233850b0ba103e62808a9c81ef297407b80f901a222bc0ce88c3018e0e6c46b88a111320094010875f0eba16642cd80830dda0aa436f88cb05fa2a6c4698317116622ac55486290fe6087c573c77f0fb92b962ce84330a712b8e2ca875e95c31ab40334adf82e6013c000889706ea0dec09880d70f7222143d24add8dae1d7256cc3f109bd2b562ea862f0c31297645d88d701f203dc0638ad514ba22ba54ac4ef0e85297656c88ab152a0094011802109ea0b743f7877b0fb2297410f4adb89ea16542e884dd08021cf256cc317033a230c27a874095ab1cc439a88df11962b5454a4ad789de1cf256ac4f515a71654568c3ed09b92b3e1f684da959b123426d4aaf8ca22aba565c6510e792b2624684eb0b2a1362544c5a109bd03e607c8a8901a222bc45588d7158f0c5c5614ac5886a14e2522c3e714892b0e328873e8fef1e0c3fb4ac18b3e1d7a55fc5a90dbe020a544c8bb01f222ac46b865115112af63c0882c957712ac55cc85310ee20aa55bc2dd156b20b4559c8490fe92ac64438826955f13e43a14a998be62a3653187f295130674544488989ea1cf23e9c88b111107be2cf84de81f303e407b80c703de188c54680d1115e235c0f087d3033a2aa446187f50f0220b454c4aad8a021cf254cc02700461cf42808a98954f0b34165801c951b07bc45d88d70427188c12641ef8426078407b8173018e00940108a8d01a222bc0f782210fb21dec3f78aa90fa722cc16482ff070e0e6e39788de83df0e6c147804f004a008c0018001112e1ccc16e81ef0fda1f4c3c287710ff61ee4553813095571e143fd4a9b85920bfc4508899070a0e0c0414a8d842603dc0b9804f004a00840008897151a035c3d287710f7204c455487ef0ef61f6454d822095530094011835305ad2a6e1ce8a9b0f0a0e6c3fd8aa7873a0caa552c8b715470fb454b4a8d83c2031c5464aa18c5e1cf2547c6970e910a4e282873c849b13e439e4213842605cc149824d064e03e407b8027004a008c547862311ae0b5c3fa8781105a12ac45b873d0a022a560ce88c2951f0094011802104421f643bd87ef05ad2a2639e84f511851f561f6861c842705cc149824d064e03e407b804f0002084c5448133151e2a5445d87330fa92a7e2828a9d8c8a1cf254dc02500461fb416b47d585260784028889f004a008c0018897119607bc3e987d50ee21dd43f1879d049e01bc21088d705ae1fb43f987f50f0a1dfc3c0885f10a620b40138025004618ec2f984ab118e22dc2ea83d90c3617fc35d867f0cb92a5614980c700a2227c01280230006000444b84c501ae1e943d387710eea1f8c3ce824f00de108446b82d70fda1fcc3fa87850efe1e044198853105a009c012802309f217cc25588c7116e0f642468a95097614ec28b4a99895622da54bc48d09da136a54ac48d0aea15e426c84eb11852a4e36b872095130a4c3dc87710f4a1f4c5444a8f83c2031c5474a918c6a1cf2544c1e1018e2a24547c0d1151b07a445d88cb11ae2a2e1f6863b09f2187439284da9513000c000889701ae1ccc0f7424d80a2013c0018001026209343f2c7bd10da1f9242cc88b10b129d62278a74950f123427784d894f711c453d4a858dda11c40414a8384c219f2540c6810cbd29fe0fa863d0c3929f6445885e94f70aac0414a798bc2007253bc6bd13ed29d6228874694e71ca419d853294e309441a54a6f8bc21caa536c5db0e5529ae36e875a947f28fc0044a6988da1d6a533c1430a65299629d874a94c71dfc4294a6189c2135c5174a5f8bba1caa52ec6230e79292600481cf1491296e2ac806694b30d8c5234a57859e0b4400e4a558cee19f4143845100cd294e523874894a31e6c3c7c0530ee21e3a3b5c76b0011293e2f184350cf529362f185e50039292e0048a4980a61dac441878c948f1a7c34e8066948b1c9c5194a4387da135a520c3e3085e0efa51fc06f0ede22143cd4a3d8f3601ba51dc3b3075e19d251cc4970932007251bc1f50c3928d607084da946707ec30e4a319412284c3128a20945f27344ef84e313f928b60a2800b00cd) (ReplayFast.packedGroup 6 0x23c02a88a5167a036418c80c302452cf62938934956b24d429d807500e2239402c80550a4216c42b685c316922cf455a80a701e62d04048808f01462cfc0914ab5926202440478ab509ca2d1255ac091011e2ad45a2c9210146047255ac931157624c43948b45156a02dc5a54ab5869224b41a98ab4969720b43c087f506021cdc494838705b62d0e1a9892c967b148402c80550ada170c49889350a762cf44908b4506a22ad627280b709522ad45a14b4980e201545a3c0ab028d2d163a0895096870c0416d4b4180e2239405380ec967f0c644a84b3d92a20244047807111ca1d0418c80a3023a029c07940a380aa229405180c28a4f1cdc49441bd80ea01cc02b875d0eb61d243a38b3d066a098c0de81bf0a4e19d259ec07500b219e433b8523077a10da59dc09501261b54348871e96732bf4282850f12622cde05b8920966b0ae43824b318a761d1a3bfc955033225243bf85ef0d02214e325894c8eff192c02b85e900b21acc3a38b0b0a76214c3bf882b15fd06d60da872a95fb06644a485e909c2016402b850512622cd457e864b129a1acc34085ef10a61dfc4158b3095fb2cd42828931033225242f484e100b2015c57e85ef10a61dfc41584a90a7625543a38b110d652cce049808f16652cd63118093011e1cdc5888733125225344a2862b124a2cce18b8abe966312a429d8884965f1cbc4ac4b2d893a051258fcb1f1242143c4a84b2b86a21d32594c2010c412c9e100861c964b153c3a54b238a162542590c4390a712c7e58f8950902322541d187838f06204258fc0f500aa229428280c4963b143c4904b158a1624f20ccc95103862c7458a8b1903312c7627c863b126a2c6e39989449633024c047831704752c5e34383c90bd92c560e68924962718d439f4afd812a024c33f868115f92c46397873312b22514587c635152522163a38954833324a427c8737126902d60cc80b501fd1dbe442876e961b066c528ca5100dd09c6138826f074d2c2e28289309613065c1bc83a4960f02d416d4b05816e12aa581c35307452a4e04a809315252c0631f86188f1b1e340294aff89c2143c4908abb816e12a23b6cabb0bd91dae3b6876a95fb1c8c4a64afb816e0b6a572c49515c9149e39583bb1472149c3a34aed848a092c28c8517025604bc211841f14952bae0e68adb151a17ba56fc76506ea1d5a56dc0b7039a0c4416e4369875e11341ed436786d201841b34acd891e14ca564c74b0e9215a407b4abf83f608e2554c45708a617fa552c6db14bb07fc30d4a5b8df20fb45184a3994ea10da3f1c3f30fc51ade22e80670aca1ada46dc01b07e2186430e86db0409234e27c850b13a9230e22c83da91571b6c390489f8baa180a44cc55b14b5225e36e84830e4121fe1f5861890bf13c456648318c6e186a3fdc1f305f51f8e36c86188fc3080417d47b18aee16ea30ac28300cd000646b86150002229c28787b08fbb143c3a1477789fa1d0a30ac8d70002229c365802500460c6418d88af11560b743f787f50ef61e043ec882d0c2a1cf427085090eed1e8636a875a8c2b009401086230c291de632287428e03222c41846cb8a1e1d0230aca5d043d000600088d6894f175c39540fb80de1de43d040018e0203ec30a80d100021f740128023094e06744618501116e2adc54d44a7804e008c01081050f561eb43c2877b1066209c365835111b61d2c29d84a7116e14042aa88c3117e15dc28c47dd82e622ba3edc1430a71185645d861509f21ec618087408efb209c44388408c2b22ec27c88bb01f6031c013802300421ec445b877d06da185446f87dd1186067408287ad0ef6209c253853d158222fa30ac0c701f622ec3be836d06ea0dec45988af0fb60b2417f8899003e080451c84db0c2a1cf23bec7b1116e1f8446f87dd11861df43b48afa8fbb228444c859509ba1d7c3ad8a7b03022b6a3bec027004600840ce81050f5a1ebc3bd877d104e202c25383a30a760d443a588da8f63008c01087dd0efe1ec4082819d11862b243f088de8fbb1cf43ee817315da2bac45747e18e7a18ec3edc72d119503ee46b80fb09c203d43a0873d02e61ee6328831c8f53050c1a746a38d46019a3d3c7830fc11e6e44087da8ee30c5c32887428d4f138439e40018002235a192c3d90bfd03de3538aa4800303dc00080d1115e0c9438087708eef2a6c45b47718d961cbc3b888de8eeb07ec30d4771824a0d4439c835311651ce6164838706910c9606888af09c203ec46b8173804e009401087410e7a0c5c311864b0c8a22ac46988c7057208842f98ad30fb101462d3804f8dd61d6a001c3ed0c31000602781730002225c3cd82e101ae1e943b887b9026203dc46b8003064a0144365870186020c4456188aa8d9700940118021020a0b5c109caf50f5901463cd88d700060db4000804f02e6225c17080d70f4a1dc43dc8131064a1e9c3ba879d1176228444c889f004a008c01084e101f60b5c3f7877b0fb21d0418b88ab06e22b7c03788df08be084c11082b911a61d7455f875e8007013c0b98001112e1e6c17080d70f4a1dc43dc813101ee000c1878050873f0a9c04140518046008408287ad0ef61fbc5544003809e05cc00088970f360b8406b87a50ee21ee409981310f521ddc43f87a70eea1e743f180f701f6138446b88bb05c2014444f8027004a)) (q (ReplayFast.packedGroup 6 0x2f3e022850f02412f3635d8760979712142e54bc984c20d1a5a2c2d116892f1e24a872a978b191c39f46b187ae17fa352c34f068e057452a46a38d4a1a8a357c6af00ca1ac25aec0ab16b9205e4418816978707ec17b4bc18c562cd25decbbd177f1cc439b89e2977b265439789a6977726445dcc73713552ede50b872f13b12ed610082fe9767018c03086b29763123c2aa874b159a2ebe298828702ba29d40334bad8baa0e561f5861c87270e5403e8392964f17845934b4785921cac1a3834d070a2d1a5d5c38514f52ea62b4856700cd2e9e2b1856500cd2e96031806506c92e8e18c87409743138c2524b9f83a618021cfc03d073d2e7636f8b9b87121d725ccc2bf0dbe1c825cbc02b005e12fa5cac6410c0d2e4e1c7875e972309fc1b24b8f88aa1d1a5c6c38f0b521d7a5c5c1cd16f62d525c4c91701052e160c584de877714cc29a83bb08711e66441879896f72a3416c4b73875e10e2591c02b02ce03da58ec02b005e130258dc52712a12c462528ab90be52bfe1c382fe8c1b1cfc1898b428a4f18342938b1a954f0ae43864a578c4a17b2293c52701e22e0c597860c90a314145b94829910220a2293c63b0a4e1cf2416c2c90e55149e3068b230a4e17544a089550aaa1dfc49845278a4e25523bdc88110a1149e3068b110a7603c43068b230aaa24c43bd877f12821cfc180807300ea143c49080b715fe20b442487f514ae180c1fc861d0c321bd43af82eb0a4d295e0e182dc8eff2bf405b8b1c8ef718bc3bf89408c1b24d44a884f912a22c8c49a849501e201cc03888a511ca136426b860d0ebe1d0417683910ef61cac1a08b8914ad1dee03989510c1a2c8c49a80f10ebe125426c874105da01c403a875b0722135c39e86110e4e192c3bd86f30cde14e2306cb23126a125407884d709b225645bd80e7154e1cac3068b3c8f5f22043d74aa7970a2e245534b7b96f625625c4c3b50a7124b6276892c8ce719cc1a74b8781520512553c8a511ca2a9a5c2c07100aa0b24166814497071b843ad4b45814a0d22591c0f1012a024402a805916462d142e8856c968b2d144a84b7f8dae1d6a5bac2d30e552d164aa855f127a2dd459180f100ae01545a289590ebe1cf43ad8b7f0dae1c3c5c1894496ff25343b4875b0ebe1cf431d89450d76015c02a8b7f0cfe2e0e3a48365070e2e0639a892896ff253439e8623128219444928b7f110221cc59a4b7f8ca22494311885116a92df65bb880c968b2c8c5a24b7b8e6224a25bcc63b0e852dce3228b7296eb25443228b7496ef21dc43a4b7596461cf25b9c3d9012a023c20d4b718d42025404986410e452d4624684d6956720b455982da96472c8c5a84b6f802e006c24f4b6d8c861c8a5b5c3510e912d8631985fe8f3b1e740374b538c5a17fa5a8c05500b215b459fc50512a129363508748908f2124423492d891a290a427c01902862c823c2c6810bdd1dee29481430ef61caa1a2c729086a293c1a285388ef701d403988e5114a183452686f281e325543bd80f100ea01c42aa855f0b551dee3bd878512a9201e37b86748fdf0c64090478581e201d403885550abe16b23bdc0f10a760244047805900aa16542cf857116c22d44494877b124213c40708b3f02411dee5a8892912a225342cf89390b2a24f4246857500ea01cc277874106020c5c4928769033a2d3c15c884f0eba1bcc49683a7100e20243c2877b10661fbc28b82d9083a07345a98940909f1d0418b89250e7a188c180805700aa0db41c383a50c8a0d9440489410e921dec0e6867f109e17ba5a8c73516a124b61a883530e9224b433482c9068d2da61a8867f0e912d7e0578b5e96cf0db43828b658d761d725b1c79b1085217e070885e96c303c44a884ef15f12d7e1e084be96bb2cdc3954b55839a17ba078c05900aa03c45aa85950b3e15b25adc64b12a12d663968b5196a225425abc64b04992d56078895112b22d3c59e4b5380e6015c34b85d70cf61cac16482cb04c52d464a28b4f812a023c5a6c3ed0c7613e420c4b4b89d206742dd4b49816e0b725a2cab516792d0e3288924967b1cb44a24ab58c761cf2413c2dd094617ca3c0c5dd0ce9170e070812081e301c403a85c30b56148c0788ab5104e254449a853b0f022cf41658526967b1cfc393893511ca2294202840d077e2cf400e47818a1e24c449a892106022bfc05b882d0f021fd439b82db12520b245a14b3d859a149a413cab500e201d42e185ab0a4a03c42ba853b104d043e08b810f01592cde00b80190bcd209e3958935126225444138a5f0baa18344a08b1f15fa02b43bf873f021e2cda3bfc6230efd209e4988935127a138c03a88e5167a17641fa80950126023c2878645124210540ce83c10bf212943918827129a1dec3b488410b752cf6498893509c6143c59e89210c9606744a68769168316ec420877b104e2aea59ec095011e29e41dc83b3082929e604a808f00ea239402c88a507ea0f6c20a460d91ca22942ef8a788b87170c078c9510e8203c449a89310a7602440478055114a1834490811d0186006439e8095011e01d44728059114a19141ed863b07ea104a306c4e5016e12a441687810fea1cdc4948317124a1cf43998adb128a18bc4a040f192a22ad449a807111ca2cf407880ed059a1cbc3998959128a1cf439587410c1a0bb43ae4b3d8122) (ReplayFast.packedGroup 6 0x327e4fd86bf13f132766308c549937175c3004c998f3228f43ce80090f1a318463f4c97836e098a64ac7d90439324e1a98c709923143c54e4c8f86de269a646cab30951322e27e8ba299130b2c1668834990f0384567c4fb159d321610083f318d1320e2ee87d49903021c045822098ff0f0c2524c7d89f6136263dcb5711a91f9627c8ab4849f04cc3f2824e98f3281c35f8a0498ef0d6463ac1cb05b131ce2878ab485671c1438182b3181131c605b8beb15ee0b6a637c5e504ae19da636c353032e0e8a635c0b905b531a600a80110079110632f84410cc5319e345847b0e0517c60e685f0975f1d2c3a38baf0a652ec62358b72963b15543a58747050e123c58e8bb118ca059c0338a750a6e027c5fa4c65891e155428284bc98c71b4c30c4c618a92151c3c74c5f816e2adc62a4c5d8fe2305262dc4f915393166317889e98af13e43a04c5589d22aea629c943121629425afcad315ea17cc5af82dc98a312342788c4f81c21362626c4f10975312e30185ff050a0762624c2b90741311e07082f8988b0ae44604c438d2e310c5d4874698871ab42eb8749050609e430286770cf60f4c2368a389883288435f8a1a987f1d1c3a48a75186d30f63ff883715da0caa61dc3c10386227a61cc5d70d2e1d1c3a485ff08b230de0b5856c986b0ae418683a098671c9c17c4c318a122e8a617c12f149530b62828ab49857023404485be985314143a0493986321b2a0b8c939002a004400987e8829f1f2453e8aed0cbd026e0b8809b029e04c2613c9d10e5e26fa612ca0d0e5e275a611c63b18430c6439f4c1f94ea0efc22d84590e8d30761808c1b8c761cfa60cc5470792129260bc9c3138215dc4df4c1586a623c2609cc13182a27942c389d4982b15ec2bf89d2982728044f1857713e530461298678981f169c2d48014981b1194237841898172fec1dc84da8d4b09843524c0988f611e45284c078812103438e4c05854a0aa40e04c0383fe1882600c6930ce92ffe040846b17fb19f446d826297f700fc01d84da97f311bc1fa4bf78d7a19725fac18902892fce03e85ae97e301ec03b85ae971712442f1872a94ef0634076491d87aa104a48cc3cf0825245e2ef8618922729dc4fc49118c562822185c91112ee0c2c4ad491186260c244ae490d801600341694909897e05a425d490581ce0be2480c9fd13be139c4b848fd80c6051247cc03f007a188244ec1b1113923d6312898491e30c34476c1cd05b123a61b783090741239621a83be91bb14143bc48db8cea09ec33e48c1833a0c4c1d3489d84ee0762445c5bd10ea1c32443c6271715220e2ef88da803b235400e4881917a220243ec8b910f921b6458886c90932374424483d918a20f241dc8d9107520d6470883490672344419481d9152207240dc8cd1035204e4648812900b22b440247fd916a1ff23f4c8c10fd1020e45280828fcf22943f34039805200e2023c029008d010604380408087021c021404180620102021c0310085020e44e8082802b005404140138026020a008c01101050076489801c910323f400e487d91f20072436c8f10039212648c801c907b241400e483b922e007241ac91d003920ce488801c903b23a400e481b921a0072409c90900392016476801c8ffb23d400e47e9920200723f3c8e5003901e603c801c80ef01dc00e403f807e007201ec03d003900e601c801c80f701ec00e403b80760072029c80500a501be41e806e8ee721b43b9400990fa00223e7c87d0f9d1e2e43e878a8f47220c3d147c191021f02224c887089109d64438274835b221c0d647cd910e20d23e5c8870ff91e7e445879e8f93222c41947bf90261efa0abc81302ad1ed640987b48f2f21243cb47c7909220ea224c81b08911f1640e844884eb1f9c13a47c38fd209d20d6c7c903591f063e581ac8f7f1f340d6479f8f8e06b20bdc7c502f5055e3e181568f2f1f040ab47938f7e055a037c79f00dd014e3cb80528f231e4402947738f26014a004c77300112a0e2f28a8291b7005446d4b5d81522d72427c49d109d02d618780b48fbb0c6c3ee4bab807e2eaa5d6c63117592ed61658bb4979f0c6c5e74bef8c4e2d52552c5e115492a1601f8a8481ab00cc06a42bb81160aea0e8c02503a1035e01980d681a700cc06943df806e0f7a1f0c03707c10f2e01383ca94ff178453f40418042010223ec08d08f9010e0108042966718f459948c3805e230a1fac03f07e9122e04a848a818300ac06040c38056030a160c09305810b1604982c4858f024c16341a38122068a0d3c091034d011e01c8046835302440d44a7b807e29ea075c03b01d503b601d80ec81df00ec0774209807a0822102c03d040903ce01d80f2818b00ac06242c381260b0a0efc02d03bd069604881a4841700f41054207807a081a1edc02f07b5077601681dc83b700b40ed41d9805a07625b9c44d16e50da6017836897db0b245e14beb833a0c3c1d14be982d615cc5f3c06506d52f96219853097c711cc232872097c31c6c233872297bf10cc2ee86e30ce92f76219847490ef125426b486590ee21925edc3ed09e610423f8c8810fe12186443886097b306241a446938d261a540334bd784b20d1a3ccc79900dd1e56029883d0f2921d643a887710891dbe3b7800897ab097c1a347dd8ca21f725e9c1b9036e0d1a5e8c265068d))) (q (q (ReplayFast.packedGroup 6 0xbfa14ac6bd0e090a3e14a828f0741226e2eb8cc4901f32e440747e98b3236023dcc54f0b1e17343af81810345007e458801f1b45132e1ae8c7484df0d7416c826f0741007e3dc88a9001e00340058db3003e1ee445480df005200ac08e818100b635d46ab8daf0ebe2382091c4f11981007e4588d710f7222a4005800f001a36cc48687b9115235d402d81a51b62132c39585a70106002c007800d0b3e1fa42ba88c51162228c44d802f0056007c09184bf117214f439a88d9119a0c6c6c48a5f0baa201446888c9173622d41b7835318ba30f26dac25f069d132e01580290996134408e4db19b6222c26d9c4fd107536c639a88cd0eb636263758d889b5f1cc44584dad854219da6d5c2ab073135d63dc88a9116235d46c24da984be0e241a74d758a1a1cd46ba4da784ca0d326c2c00f001a002c41d4cad839632b2635c35f18d52c0e181836f1605357e01780290c9e36123dcc00f001a002c41d800b001e00346af888109f21ee26d2c2a5069d368e39b88bc9b43003c006800b10912ace05b84e515662aea6cfc7410e7a191c18e4d958c9636523dcc0f50e821ee439e4d9d8a161cf26cdc2050c41366636687989b2f02640984d95805e00a424484f30835364e2aa8d91891e13026c7c633113d36362778b97891a2e5a68ec00f001a002c43e85011a392436007800d0016243441d4c6d86e631b26c5c58f0ebd362637680829b0f097c33b4d858912106a6c1c59914d536062cd80829aff1b7c36e80829afb19446ad412380b600ac0148123023e037c0d24d5b80ba00a4016823704760a6c161490d921a356c1264d7b89fa35e618d87409ac716543ad4d5b8c46002c006800f1092243427c86450ca218ec32587411192201440d801d060207346ad885717de19fc3a483511ac60b6445887f303d22b9c15c821c9ab70c044868d5b11721e9c3fb82dd016e22a418c88b1057235de0f4821c996700ac0148cb291d30ae44744d75956a23326b9c1cd0c560ae469e880b0741358e02e805b1ac535c639888e0921b243445e800f001a002c2858d609acf048c08f817f0349243645e890d1acd35be017802900be35b620b8cef083535ae2718b41833a2d026b0c73d0c7635b2486c8bd121a0b246af4cf98dc21d72486cd6100160034007884919f21ca402d805f121a1d742398d6f0dda020c2d28d6a9adf22f4007800b001a35b6399881a921b3584005800d001e212467c818f1ada020c1c6890c9adb1ca402d805f0b4635aa178c2f10c4135a631d861a99f333e4394805b00be35a46b5c56d0a0a2e5a67cc75f0eb60aac393805d005e017c016838b0666020c3a486dd0dce33e43594d698eb61d7c1558729114a017402d805f121a0e3c0418a2d08da14e26b0c00f001a002c6b0884894970f241e38a4a9acf1cbc4704d6588d614da6b0c05d00b61d2c6b08d6385920d926b0c8bd1abf1cdc4584d5d816e03fa6adc72909de2e5a6acc4f91101355e0c181a48d371a6c34c80669aab0edc23183f48c2b1d243a3860102d618526a9c36106c62ea40338d5188b61d1a6a7cb1d0aaa1d2c3a3836106c6116c0334d4d86da0d226a5c4e5016e2acc2554d49891210626a3c4890ba5351613d834c9a870d2413c834e9a8318ac35f85ed1a7f2f0456988709a7b1dec2f74d2d8abe1d1c3a582871a5a019c22b8d3b8b92174c0c181a29a5b058c0b38d2c9a730e1c1a3483d927a004c008883c949307245244c638bba318a69bc5a70dd61d8269ac18501d534ce2ef85e1106534c60fd8317046d02c605882da97fb1c9c5fe4aef8026005401d48a7805600bc2614101951a32fa000c023004200045778101114d34be15a83a095f70c3c57d4d2d8abe130c2e9840b0e7934ae14383649a5318ac6924d2786a20b62692c1cd0f09348e2858a9c843f165c2c98c68806b00c401a8907039a087a690c08d01161c2a570c6ab15c1347e64081cd127d34662eb8697005a00bc30240f181e2346268ec02b005e22e42af84c281e3024404a80f10ba5346e2af848d0979346604880950ba1345e2af874a8be30f2434585f09a2b1a042f64cc98baa3322689c543094931261a98c48948713cc5214d11862606741d24ce78bba1a5c3188ce70ced330e1ba8cc29a1f1a34686c78b0f21342e1ec84c09a13049429c4155833605542dd4d07891a13b425d4d0589e212f2681c48f0aaa12f23bcc50f0ef13406226853699ff19143004cfd86222bea67dc08d1811324e1878c9299f319143014cf78c76000a5bcc50f16f11fbe07084fd0fdd33d624a8cf389f2290a678c375186b0d4c61a4cef88c6122a5facbf50a6d33b62828cae99d711a421c4cd199a214c2674c605113a19ea673c89d0c01339623d85b699c71274166872a99c318b42ea86a10c0133562a08cd499bf0dd466ec35317d5336e23785ac99b30b2c66bc5e50e553356095851899a706240564cd1831214da667c2030c4133360ad809f0181332e3e58808999318c40014cc78d2e1d32662c6970c092c1e1ad8b06998706741d14cc1891a12fa65fc6270be532f600988049977004c41d4cb9908e16ea65bc6c9142532d61ec86069967038408f41018fea1ecc0804cb18bba186a657c3d9097532b60e28a4a9957125427e8c4e995302cc2544ca78bba1882652c74b0e921ab444c4ca38baa1802650c6370005) (ReplayFast.packedGroup 6 0x2c5d748e18016329246cc00b190923560058c68919b002c62146a580161a9203cc00b00f123260058bf0918b002c6004077801601da01dc00b007501ee005807a807b002c01e48bd80162fea01fc00b007d22e600588f8916b002c60548b180162ea2351c00b0d4522b60058ba68d27002c34948a980162b2235bc00b0d6d03de00580f69133002c44c40678016019a453c00b14a920ce0058a468fd3002c52c47b9816e067462e8105193a1e24021449f82d6057c1a5421982ce1d2a07ec83b001600ec01f8a97110214146b040d1889a10da041c15d028901762af874680b709dc131402d80161aec36288f9103500ae2458412803f0f241e38a48801f072416e400d81a203fa005c00b001a003c41d801f11c200ac3b2876711aa2314014c64b1b39007e007800d001620ec02d88c50052007c015805d005a18ec3b488d50dae1d74041838d0582225a02dc02911b200be2858ab48053368400f80fd098a22c4486805b001e0034005802911b2347428584a117461ee4560849f09021cac04185e70eba1d7c37487e88053003c006800b10762314015800f001a002c014802f00bf1da400e402f803e03f426288b1121a003c006800b0c961b546bf873d0bce0e3c282872b0ebe169424f40299b42007c07e84c500ba016c0178029001e017c3ad875d17f2020c1c384650b460d94209874b0a0a15b207ec00b001e003441d800d0016003c4408c7b01fa23143b4802a81fb007c10c88d909ea322c55a80fc8433365446c40fd801e0034005801d00561d94470859515c61d6c61e86e7010500ae10c84e100560c0446c830f115234c445c80fd118a0c344568d5f1af900ae007800d001620ec10c84e1003e00ac3b888ac81fb007c007800d001613a427188a911020c64659402b843213843a088b1119207340158219003e003c006800b0632207427280b71102361440d88b50c4e1f64404883317de19fc4538b57003a0ae411080fd074d229e007800d00160d446ba48339066215a015c219001e0034005887d10921384453855f172e22f446c84e1003e231427388a9063200aa10cc01f001e00340058ae9043228b445448058bba1b946c342198016003c0068219100a2334424883b0016003c006887d1a3a32c4282863b1add34660c280ec9963141454848a38e22173a10cc0b71162232468c8d71039a2adc10c48338fee0b7210ccd19016e22c44648d71039a228c40487ad15d203d41068321001e003400582dd0fe6298c55d853b1066142c462819d109204143a5874706a219fc1d382190bdd20ce05b88b1119234646b881cd100a233457480f5041a0c8431d82dd0fe6298c45188710fb200bc014841b08ee20cc54888d4906722c446481cd100a233468c800f001a002c15c862b1a4a1c2c10e88330d7607846584d858c7600bc01483ed09f2105a6c0c50b152135c6574801f001e00340058d7111592016574801f001e003400588051ae30c5c41d4c5d86ba073c16b4805900a1ccc45e4b9b8b1e1d6a560c05b005e00a4007841307ea2fe403f8b9a945b0c6441d4805900a317245ac8b1119222960e688a395ea0b72402c8a3100a007c1c38ac0900b228c007800d0016201445a8495003e22c44648ae9114a017402d800f001a017c0058c150fea2af446c83191b1a207445c80b709f21cb425488e10a76167c29984d9030a28b2451c00f001a002c40288a3116a35c433f805d00b6003c006800b06ca35d63a488489ae322c44648d19166131d61b6875e96630d4c44348a3803e31d4005860900b6228c0a38b31001e00340058805116223246b88a8d17dd2cc6005805b0c12228c0a3800f001a2ba400f867f1ae21fd455e88d90632363440e88b9016e12a459888489ae3003c006800b100a2ba468c88b11192007c48681cd1b0a0c646c6881d117202dc16b83510691228e00f890d001a01f407488a29acf03a417f4d59840e0aa46d64ae9801e00340058ae91075020e041801e9853067407f4ae998522ba44624c298b66359c6ac88e10016007c61488b9121a03d46b882f90e8213e453b875e9ae3007c1b68387192622d26acc741001e0034005872f1ab1359e454850f0057016c01580291acd357631d8414985330a46c24d5b870e1d72698cc31003d32ce00f84fd19653466006800b001e346418688049a3323641808ac2998b15d43af402d803e00a4016863d1a61330629884730ce932e637385a30ec1234614e82c29163003c006800b116220ea041c38d071e020a458c8b1001e003400588d1003a1da469188c4987b007c02d875b0ebe0aac379838f08ce2e6e0d185d091a300bc007800d001600b45ca86a1109122c6017802d11b2368445888d50d422e52458c8d911621cfc016802f1162181c33f8da11a322344007800b001a236461e881b0d7a007c18b88050c520ae45cd870498931e0c4174b9b801a002c00788d9061a30f45cd836d1036007c43d878318921ff463ac38718bb1cb44704c59854e081a61ec02f005a31625cdc6f91b42346446888d9003e00bc007800d001600b440d86bd1162181c33f8b9b187a0c5c6ad4c3d801e002c006881b040e0aa4396875d11c12e6e006800b001e007c48682f705fe0c0418c8317018e207440282b90c521c1443987af0e7a13842858505118a22e40ce8d5c9163191446c48a3840e)) (q (ReplayFast.packedGroup 6 0x1540088015002622e20bbc98b03f6284a07fc055073d01ce00988d480ab01544a0823b00e503c60ec860480e70ccc039830f12a21b44490407381e224f402a894112aa25445b8894d0ed2214449883330da2248405b852700e61cfc3a5831706a2249416b80918572021657a809080e7070c042807281232024460408580aa25040cc860307b224c419983c101e224f43fa8abd12a21b4449084e9160901ce1998055128206640e1860307b224c43008091129201cc4a683c10cfe254463580f1127a1da40e188e3010a22843688b1912422494274819d016e132c15c83f50f5a202443880ff020a34440bb821705662a9c3618c0886670ccc494470f8f6a20ba368c0551282183618c877887eb2ac425543338e6a34b44a2423b8c8a2542079c30305b1028e167872a812b065c5864093891a1caa048c05512821a5c4aa408f85920e1c17b4075802e0302039c05512821a844aa407189f6106a02cc1b9040901564aa89511966256402c8b57126a2cec02a81990e5602544908091011e01c40398b39174603cc08e407392a232cc4ac805916ae149c3a3805503321cac078807100ea2c7c051873d091e1c3c64e4059929a254465989590a4e1d2c1a8805901e224f40398925039a18ac04983011a7a202c439876914f1024e4a880950d962482039c951012a1f74490405992a2149c55d4057876a2ff202ac95512a2149c65989590e960d443a3867f07ea24a42f4805700aa01641818365059e0ccc0ee8073124a221c4a28b0f19f21aca039c951012a2484049808f00e60c6c5b3823a87eb2544293805700aa0b241b28c848457141c25e420b84c219da0f7c49503dd06f61bc83a2812b255404a895110ae2c6c3a5860d06a21fdc16c81cd124a06f44a28ac3062e2e0204ac20b012a253459f8b5b0e7a2542105c931012a25344aa89511966256459d877f15f102564aa81bd128a189458d89510e8e19fc0de894517de17bc2f6892503862b0c10583170129082e049808f0ca208d204ac3c1037a0254047807300ea082c115801b0e7a13e41fa84148c1b0c0430641bd92a206f44928b331a5a24a20deccb312b22bf43708951161e25340de86d1126218ac5754afd8da224c405b89510bd202540478059169e18ec49a8afd1a62106a368cc2d12a103ee07d86d0837b32cc4ac867f037a2552696c7371a5a24d2418c6d71061353e00c80c09a6310641d683da9a5b2d3c4a84cb38e5a1cbc4a88cb3128934960ef81c09a3b0b245e34cb3969e24d2658c77b16a93296348874696cf18f4105823096b31bdc33b4a55856a29525a1c62f0e7d2cf61cc8b2f836e0d3a579c49b0e55299e24e8a66952710d429840f181e22542519c633146529e615c888596ce0e823f3c2b9074d03c628580f0833306644a8478587720fd22fcc2ff04560be22fac143069906660cc89410baa191404a808f0bb201d42fa84f907ea10542fc8527110906662fa85050fce06644a685e90bea02540478059161613e432587848fcf06644a68635152625645978b59126906662fa81990c4a25142ee8b4f0a1e141449a8921126202dc57e478594f20ee420a41998bea1f9c0cc85dd09f22bca0ccc94903321e12579c7e70bc625142f485f50a4e141453c8651124a2fbc55dc67f11091f9e2f485f509c2149c47180851142215442b8abd0fee141449884f90a1e142c49a8921127a2aec05b854909562bf44aa85dd0bca178c3f38a79012e194400f89250e960c445794b158a1e14140624b0b87660f6a429c1430a6d17d6293873d10a617d4442485395f2149c4aa874710a6256402b80590d66177459e48538e7a214c4aa85270e961d043a380570df2016439e85f50d6619943ae836d128219fc1a88301161635cc5a14b0b92aa2544293874716161a444a68b1501e2329258acb0b12aa254429387470d222c544a64ca58ed224f2585cb0b129a015c02c895512a2149c3a386b30bea1cf458ac769162932762d5875a961725544a885270e8e3274387873d16161dfe5ab893516e21dfc4a04c9d92a20254049864b0e4132163a5895498f72f4c10240f3814e03ca634c64d18b30c5c39f4c438d02197261ec2fb18b20be2605cccb065521be130867a81f703ec4374bdb859e0b44436421f89ca2aea0bfc45d02d6019a0acc159028d0396244863712520fb42798bdb01ca302c10f8c3d07b60da422d8c4318d22e5c2cb85cb02fe1372634c6d90b2611d2621c6db0c3e0a6c38e4c3d925218dc1f684f309122f6c10f8c0b091a2a8c496818d0b262e5c552886d013a12f2605c0e5125218dc1f684f309122f6c10f845911861584551892d00ce06342c98b97057a22aa072c9290c6e0fb4279848917b6087c20c85d519921f8c30e86db172e165c26e80df01ca011c0fa8038843f006c24b83b3122e135c30e86db043d30065f88565115a03dc5fdc3610e912fc63a5874706c603da5d7c48909fe17225d4c639174f07e430d4b979252004c008801510d92bbe30d861907ce080401f4ae9891e35945664ae189c602e4564877d8efa12a253bc0a714ed20764908013002a004440e4ac9833615242dd4ac18836355420b4a5982ce030252ac2b714a1002e0058d4e94a7002c6a9421f8016087a524c00b15dd291e0058ae08d37002c34d4a2d8016294a30ac00b0c2924360058d2c91f3) (ReplayFast.packedGroup 6 0x38de4ca8733133936de71a84251b6d38d629a83370e9938ce4d1881b8e6e277a1cfc36300cd00b601686c50d7e0e7c40d4cbb802232ea718c45d0ce92316033842d118938be0c58185069d2a4e24d8a929c5b165c2c98835802620d2715c48f15d22dcc29b4e298aaa123c47087470d2e291c0ae816715d214dc5b984c09c4f13fc70a4e258dc21d82401c5d50c32188431982048703200c1c04e238baa18cc30d4c2f825630ba710c2a70409387e1b484149c3716a470d4e1d925a2a8c2d485a71491386e2d380729c3316545bf4db98baa36e270bc0d9064138562ea863119bd384e1658201176a0bdc06e83209c2334a43408d3e9c1f0624164834f17b209e41324ded8b52169c70682031bda1c9c1658df10c4137b610182ff1bda135443f4e0d859a00441018c969c1700f417f4e09859601da27bc0e109ee1374571875b071e29ea703c36d1c0b30d44d94e038fe21f0a700c53d18a937fe36f875c97fb13b45fe4dfd83ee0bfa6fdc38d071e0052060c4bf121203026fcc1f705f9291631f8a449be70c546f94df78c7e36226fac5990eb536263758d889be70e3c06e82fc9be30fc401f4def81d237526f6cd6705fe325c6ea8dd71bd200ea6b3c38f1acd183e1f98bab07060e143074deb92821872519c5d5146537a61f886209bcf2a8c0738dd6923324b42768465123120d6008801510693796239818f0556004a6f1c6e50dc629226f0c6d90db62922607c7210e320a0416046178b5203a41c7807d176a185c60784df093201da6efc3f107e6004401f4ddd82c6068a440c0150022004c440460f9b0e0664307872509bd376e10188d909bd37663cc87870085375e2f085df0075375637586ed1491303e607849709bd374e1f484dc9ba30e1c3b04d998d9e36626e7c1fb05f537362998531027610b40334dcb8936127440d4dc987422bdc16c4dc786320c5c0234b5189de2d425ebc36117ad37163288505062e1d0a57cc50515f1370e1a883530e7226ca6e0cb0919f536f63b48dbc9b7f074c3014dbd8572344212ec25d002536ee376875c9b7318c41594db78e9a36ce1b18db186c2019a6d7c74b0e8e36b61b18a469b47107c5284da186c222c26cbc14700ce061c1b08d9584aa0d1a115c75d0ebe0a94239801082ff02ec115405580aa05fa600c05518012fc602a8bf0801701540054a5380aa294a523c055148d1a6e02a869a945b0154516461580aa1852486c055121923e602a88f891c301544704b1d80aa2c7246cc05511b1233602a88cc8d4b015435248c580aa2312009c0550025004602a8010802b015400a4c0f80aa303a458c05511611a8e02a86a2975701545d548ad80aa22b2349c0550d252c8e02a8b229153015445446b780aa1ada07bc05501ed226602a8898950b0154542404780aa011a53dc05514f5019e02a8066914f0154453483380aa20ca3f4c0550fd1363631b86d91b130fac30f4d8780aa01cc0088015002600fc30f48318dae20c430c83eb01fd170e18a85c29b0b1a4433c455380aa155c2a980669aff0c546234d7d861e02c265dc055002a32ea5c4c0550b4616945c44d7380aa35cc2d485a7002135d6265878e9ae701542d485a70026303c41d4d718eba250417f4d6f80aa22c435a44018b2a2b8c3ad82ab07222d040c084dd080217426b2c0550c761054208850f008d358602a88330ced357e26b84df09f603aa6aac0550936019c44c84290a6132f602a80151979253602a82fb0c3a253430d4d5388da350624a853903de14c469cc15f167134d604e80ea97b3063c5ec4d338e4e187448b82a90409158602a855d0ac2019a698c49d1a5b126c42442638cf619d415282629a3701540098011002a1ff268cc6750cf21794151826299bf01541ec8caf0bfe180c484845d050a019a669c7270e4a06346694cc388d20ed421b4cb3803610c41324c9d8c7a186a3eac63f0fa9325e07382fe990b074c6024c53803203b2614c6ed0ec1302627985cc9673061459c4c0382c2068a5ffc6310c352ff61f484d68a23011428841758a3a145c0ba8d96857b0af438f4ba9831602b25c0c4f509ad2dc6101861a96cf0a0c1a34b5b889e10e25a7c4e30aee16da5a2c9b1039a25e25a0c18b07212cfe29c853102be051259dc0610ae52ce60528144966701543af894d0eb5292602a801114912cc622585390a62057c22a857288971184225848a963f0da429c853102be11642b94b1b89d22d0258cc0b7061e30a20d3c1a5034e0584022811e961f059c1b54b0d862e0d3c0db820694f30e3453c4afd8b4e2aee373875a94f31ba43ae495985561bca4aac05500260054008884892a3105c20c845307b525360c58a7a9293073462f4945861a221a4a0c2a900e524f607484d880e70154039493180aa16a4607801300222e5c01e803b05fd241634089308de30b3448246ef80aa056c033456f8dde0204378456b8ad6018c2b74935861a35ca00fc025003d24c63b28d4092531d9c66149259196314a490c30d1661132e18684ca8be318ac2f848e38ece337a46ac47317fd22d639288b491431b6c5d4487f8bc2300a437c5e510dd21463708ca68eff13ac68d46d1859234e2293c2a1192d016e0d8805a87eb029469a439f8bba34ca199c0550026004400a881a856721fc0cc423b814a346210bc34905fe06145a280ec8333)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c7288a270c761d6c236853916ba0512728cd0116e6004469ac17f0a71340603f818716e614e21b3c2ab0eb50bce0b0845906d20fec4618b0b0032126c206817f06ce0bcc29c4cc78b5e02041cb42f3998e063c24d8397031e153c04085af07262f1c17984da998f126c00d80190b4637ec5ba4bf590aa2af425289cc97cb1cb44c28e5114050d9e0b088c308b20fec1b483c116160d9c513864b0ca2399a1b3c01902fe126c29c818f0eb2167c2d180ff1bf6188471b417f82be061c0a2416197ea0d9c0bf85f702c2331c1b08363066a019c226867a82c32fd40bf85f71cae0d9c0b08be5031e3a741e8884897cb0d9c5fa816115262b36533884882ff0d9c5f2848f02fe1d341b08363066e3404033417f97ca39b41b38acd02fe3a740b08ea482ff2b345f28e6d091e0d9c5fa816101020e241c18ea7081a0fec205817f097a34d405e8a971ca92b365f28e6d06ce2fd40b08a9314ce2b3403c807b066e1d344aa4be586ce2fd40b083691ca6214c5f28ea71d5211cc00a88491cc219ec19a874c9d5319d433c8725068614da753c2ab147601e25f2c5310a6a1c941a1867a86cf2fd41b385f71cae05845f2818f11aa1d1c4aa4cb7892a3a4a5f2cbf506ce17dc72b81611526191447e883b093a2f9400848fd830e01dc24e853286cf1d1c1b3816117ea23f4736848f1d4e004465b8ae89d4f05845fa88fd1d4b0f3c424436782c22fd447e848f05563a8c51d842d00f210341b384bc9cab34ec2d74367853a0a8c3a383671caa076a47ec3691ca63a8c47e8e830a6223542398b0b00ca346247ec36911fa005429b83db0e4a01941314ea38556304468c4ea18e9a0d841b183d700cd3a7e5338ccb0a613a76008846b10a712744294e9b89be135c27e83f49d3338d45144e978dea066274ac5a312a90cb619689b886cf02f41b3828900cd2fd672d8bf49d1b0d4c1964e8b94561cb450a4e8181020e425facbf5091e3a2c0b08e2b0286332c29883370e9a0d047368e951d1a3a041cc4e8d87123a3274ac383070e3a542478a270e560ecc46484ef1179332e5b983af00f524a64dc89fd12e20cb466589289d2b16344aa4e938b3a005400888bc9d1f2dcc2984cb782b632da745cbf51c56061c0ad848f196d2fd63a38bf49a5b22f44644bf59d162fd41b48e5302c23a3c69683989b3718f46cd4d2d9d1e289c69683691ca63a4c00a859d1c8d3a4e31d85e7105a12744244e9186821caa696c36914ce34b42984e8f86d2394c746ce8712a93a2e5fa836902c239d429b814306823a0674080789d130c0c4d14e8187661caa5fac16117ea1d1c1b48e53072e0da474388fd1d013a1e2d18e858a623a0e24d849d00f53a0623a895491fb005400888fd07b539fe041874c97eb1d1c5fa4e7d9cfa28a273dca130e5a28a25fac16117e9056e04f815a97eb0da473a85311cf610341fd8a270c762fd42c58bb697eb2fd41c94e7d8e5e277a73dc38d144e39e631d8e4a9cef288c3b489fe9ceb126c24e80789ccb39945054bf580fa020473584db0b5d190e03e80811cd6133c2d7416197ea05843218e6d00260e2424782cf070629bc7384e7394561d945114e719cb239be4d38735142d2fd60b086431cda2fd40094e6d831e061c5664e6b85da1d02731ce63141538d639889a297eb2fd42f28e5697eb01f4321848f002e38ac0ad8cb68c8705845fa8e350bb617ec72f8e6b002605040c7853516e6098433b86310c861bda735c2cf054e39a612d81c09cbf0e241c580129c6b2fd4167816100360f041ed836900ca21bc71a818f002603fc12d83891cbe19443258e671cc23492733ca2b141628744c68905144539962f68e63943a1a045114e5f831e004c1c18a271c66125472f4e618e4a397e3a683370a6d38d671a85350a62050424a80130712391a72ec72d140539465088905141d2fd600d80171ca21c942fb83db06d2018c5fa85309ca3394472dc6451c7d395e15582a30ced39460b0801b07b60da40318e5100ca395a72cc72d0e62267272bc74703be39563288a269ca33944729c18f030e14d2728c017002603fc0a282a30a6e1ca40e041b5871e0e340094161836a0584206807f091e005c57484bd02b7056c0a24e058bb60b2c3954cb7881a12f20b0ccb70bb617ec67f8e3e824338144c2411f823e04840b080c29c9f27dc4d98cdd12d539366db89de9c8726dc4fd8c9312dd38f620683fb09ad36de3998a12996f06d4040807f0036005c1ed836900c605141cb84758b4614d20dac1b50c9611d25dbce43176e278a23ace3d08e929a665b8a1a88eb06d432581b50c8606d400d83db00ca114c3278db708e60204160871e836b0b3c71f8475091e2ba419b813b068619441ea8067036a29a2725ca150e6a2692724ca2b13c215fc4ff4a6981020b1414444759c7e191423a42098412070223ace3f14d2006c1ed836908a60fec31d84750b3a1d1c7234bb78e5a2eda723ca2b1c8b1cbc4f04e438e662eda23ac86f0ade11d2720c9df0afe27f271ece3d15d138fe3a38a269b6f36dc5134e3d866e1d3c5134a698b4636dc51386450b4638f42478a690a6138f600d85a31b6e289c1c382cf01020f6c1b480650a6214d431d86510e4a0d0c1048d249c7738ec71e896109ce270a71ec4e309ca259a71dc9d5137e13a44b14e379c6e38e639b873513b1) (ReplayFast.packedGroup 6 0xecc19c8acd0ca20f441e086230c76399271fc9dd0e6e26826e5c209075e0ecc19c8161159a36543288d8b07820f447334db19cda28aa6cac64b159b08241d7849b00322b34513853719a239fa663ca290eca2882660ca290ece27f2566c209079a2b325e4c1cd12f52b3610483af093614dc09d8a271b621d321bdc37b134517de0fb82ac8a5f1194239871e8673126c6688cc11d860052104ce3f1b96155c0b08339159a14bc53385310a663a7c7848a7316e60cf45378361050602042fb8369081a194425e820914b206ec5e445f78bee191c104452f8e8e155c5668dcb06722ec429b833b0276214c0b0852f14de2a6439581bb198e2f9c1ed4cc7881a12f452c8bc99db6392a104c82d04112b3619c8dcb0aae05843a68acd1d3e3c241678d94959b14bc1678347037e1caa297cbb11e1d0ce671f8dcb0aae0584297833914ce14c42998dcd1e0a29cc0a08283159a19bc3b04acd8c9610cc2ab88490bca39a466343398e8e05842ab8bc9159a14bc78581610aae2f2478781610aae2f2471f8dcb08d619cc31d83390e552b363258e3e8a5f155c0b08b590e9a14bc5664f0b9e162122297c1610aae2d64787852f06920b444244f0f90a621225e4c86f0a5e3bca339c7270a5e19ca5acc2cf17910ce6168833900f22d62786c33d0cf53bce1678ef29e17169416881431b523a72784c5310a66113409d80669e0f05041a74f059b96155c6e683610e993c0e168872a9e030b4441d4eff88de11cc3104efd8bc2028a734c5e11cd207fc0094ef7859e3bd272dc2cf1075372e2ab81610e4a1ca4247849d1c7e18ec72d83691dee21bc761803d007601ec03b8dcb05fe3bea77bc7471ded3bee39a8b969def12547238e3f091e396c328864b07b6019431d81610e8e077c24e87290e4a3bdc4244ef98e6a269a77bc75f0eba168c60286f29deb01e403d80771d2d07c6394872503e13bce130834e83e3004c0f88e689ccb398c7324ef18282164429a4e699cd2004a777c6751d861bda776c6bf1c213b4e76980ec97e702045f94eeb94563ba639889a49dcf123c75b8e2b16e6056e03f815a9dcb267c39a8a0e900f3b0c6608806953317dc39545579532155c58e87470e92230c44c82830bee33fa337c66f0e552a6668085570782188c3288a989dc7280c60a8984820307340808c149dc30dbc4ce4edf939e27fc505898d13c23b760e68b1189c62c4254cc9bb141626340e68a991829399673b8a151446263450e8e6505721af456988710e09340632285579a0218c473d8d010c62155c7264edb85ee042417f4ed9893a3b4276bc0a50075323e64789bc951312545444ed586ea26ca769c18d030a14d2660c4331981331e12e8cc6970f05745c34cc78cee250466386f69da31ca417f80731d9600f2767c961188a25ea582c9c3160a259a3f3c7e713093b364be87e713b93b2e39481fd05fd3b263948c051ce93b1e15c898290ff066443f88b89d8b027401d4ec38cea0a9433d4c118dd23042760c07d0ded38261668e089d7f11b45b94905941224144c54ebd86f62642720ce411451385e17f82f71c2e00ea75dc4db0e56039c2f2803a9d6f14c429b8eb38312056a749c9fd12e213a44e64e9193622d142f94d01944e1d1c2fdc55511850d0e2d2895485e700440a2416185e63aec2fd849b075e0ecc1a18d0102c218bc4168e911ce11b2636486c50d7e283a364ca110d9228620b0c2f30bf60d0c24d8d0107660ebc75d816108b2194431d801b09363a447498e8b105a0d841cc8a3b1d661caa749c067027605ac1c98e709d23126c75b8e909b4f0e141c189548fb71f6c03d45fb9d76369c2fb85fb19fd369e0b084591d76103417983fb07b6123c2aa863b1b4e0e1c7254da79c960e0c7498bb694770a8c14e828887270e0c1648da686870ecc1d7849b0cf6395c51d83430a72063c1c94ebb82c20bcc5138eb997f6226268aca2f17eb2fd45048a1b1a2a288275bc3890b460052748ce910a713ad612c867a9a03063c6804eb3859e076a749c38510ee16740098e929d632784757c73713493ab62cf88769d57062c52445578b3e155a754c899144d3a8e291867508e61bda735ce6b0ece1d944fd4e6b94021da45124cfd931e33f44ba4e619402274458d897498df154403342f398de0bcc728c5fb0bee33fc3188e7b1a6b167c7264c6f85e617ec2fb840d07f618c46374cc7838201e2637ccff10ee39325eec9fd0ed228825a0c9cb0ed2270a321cc9312e10e4e239801485e70bcc0b083930a463a8c0c78643072e15540c78e948c8711644618b0b0036235400a439385e605841fd840d0816190c24784b90aaa154c1e78b410726331c5138bdd05560e5a5eecbdd18de255472b8ea300f239ac69a4cc799b2062c0c38077059a02b25a0c16105e6190c25c840b081e10341fd8555198e3954328875b05560e445a087410302394269ac7270a5602b2663c38f071a331c3738954998f2f744aa464386d2230c00c849b1a69155e24a8e3c85e70584179854b0aae3aa40c78cc71cc23aa40c781610aae0bcc25b854b091e0fec2ce84db1492190c1c94ea98aae058417984b7091e0fec26b8e611d4f18ec5db4e6d8ece27fa730c16105e639562aa8a268aaf058417985550aae063c2d18a2712aa0e3473c4e51823a0c722abc2f3091e34040b085550aae)) (q (ReplayFast.packedGroup 6 0x2cb27a6c43900c6156459c85329e9713e426b4dc19b822a9a79fca151e5e191479f4d1b8ebe1d6c53c838f1a353d265248011023d05be0e4816e9e7f3cbc7458f3f1c6e3a2c7978f370eb619444dd8a0b131a3c4449086e71cc53cfe24a8f3e9e8f288c3628a2a9d8301fc7604f1d9e3a25ca35cc45d0d712ace4e889e3156625d27a2c9dd13962acc4b7402b807e01ec0154f438d921af450f4f41891e152c28084ba9e7f13e42028f3d9666135a68dc6e71a353cee1888d4a974714345d14f39835e00f279bc64b1e5d3cd634b87468f431e845ee4f33891e155447c4e658d563992798ca6b197534e62988d390a713cbe73d8f2f1e1e3932797c75b1cf53cb635681d50c093cae23684389e530a0c1b24f278a9e1d6c7908f29093a2c943af80831e4e2562794c54f11f13c9e23685349e4b276435e89dc9d0301fc7404e6d871a1d82217c07f003210bc0a285389aef26cc4db8979057235da333c535051b199c3a3424f9cda3a420b7c3a107460a340b7824e9e4726644c98c5512b93c8603f807d0de5354e2388d529aef25e46bb899091b710cc46d4f0f9e1e1d7a788c75f05563c42787c2ab092a3c3c2028a7b1aa62922718c42d1c613c7e37987609e3b273c10f89e09b2336445134f1b871601dc74ec49d1d393c6622785389e2f2fc444c86a917f5148e1518d850a463292590ce7b164239326e8c6bb1ba12c862cf8b20801b27fc4d289e1001a25ca590c4951e12101468a875f0dbe3aaa179c2f3002a2c8278ac38d0eb93c4e59984d89e230e3c4aa4f0f8b3e062c202400d833a0032785c3890d4a01e2784c59f0eb5239624d88e49e0b036c01d4f0195623152777c8330ab63b7e3f4874a9dbb17bc00f85ec8463050c03d41f383e608c20e0c26103813b4e591874697530b3c1a647178e2e2ea407b4ea985460d22596c531165a14d2715c251068d36462aa88a9194a1d1c07b8b2302ba38ac6c84ea7802a20f2752cb371e053a4624784ba9753058c2e7454d85a215345d48010904320847484ae5892a050c168854d15ca0d3c2d0825f00211a962f282cf0d493a76168854c9d2328f423e81970b7939fe0208220997b004465e439f9cfe2f5c1cf481f903e11f273fc349068e04ec73f48e58bc6239273fc25900cd373644c8dcc9cdb36442838ccc9cd3039c1f2803e9ccb15643a3459180fe16441dd4e5b81b200ea202c4df080a13621bdc37b1451394621c88529b9704ec1b54d2d9d3a299a68ac5a314d534061a0842f0a71332e1c2838300250ab6167834f055a050400945f585a217d2637c435077e19d42388eee97cb21bc13081c1086619dc15486f68aa7126c2998531027610a4033454d8286299c6a183490a72154c2a6816b089e15ca520ca4100f52f6e394834e97ab0b245ed4b679cae2f522a6c54d18dd2cee5b381d8838b07140f2879e959b10bc00a44b780ca2cea131c28306d508262ec85db0075058625b863b04c605843af82088aaf126c00a81410a7108261048a27159a155c1d6855b0936098c1d78539167200640a28a891cf92b361048a270aaa153c44c84b704c6116429d81610782188c3f78acd07f60da45858eb5081a18dc26b8d14896f098c0b0875f04c612dc1048459159a0f6c24d8e3d176d2b361e88d0095330dd464747ef8e5214a46a1452194261cd44d144b784c612dc0b0875e896f372c13183fb16a22eda19cc03f0076137215ec5390672350c1688cca84c7098c31d87ef0b3e082422c8263096e192c15e85250a4214ec0b083c10c461fbc6c585a30b4a1d747288b0b07b6103432880190036005473b86e911321d243a0840b16820d445ba8301063239a45388769153129c64ea8d4b12cd24163b489f88fdf0824131864b057a39ac2a78e72896f08242a5855504c60af43258e76881f09e433d42bd84c6082429285230a4215d422c853b02c20f0415e89050b16167c2ce85a1096e103420783fb0c8a194431d84db16160f6c5248eef0032006c5388e8b0ab62f1c6ab82d30fde2f947304a7194e2102c44c4a718c46399225bc9050b3e162c10485250a42058425b8553079e155c6a1833905a234b2482c2bd04c60824290853b02c20f0431189051b1629c444c85550e921d741a8836104f21aec2ab8a4f0032006c1d98acd16ea191420686510e822e8c1808e3b1cb639a64ed89dd13ae25f44ec8681110d396e54c8e55094a20ac4178a630fee3a443998ee29cab25ec4e48e1113892a664c489cb140e3b744fd4a71920a05841318d8b041214ec1e0862314e239443288ede94e308242a981610a4a29c41e7855694e3350c19c82d11d4924167538262857b192c131c26314e2167c54c82bd07820f4473d863f143628844828a2897eb0a941508620959b168c2d28dbb002929c61048a270a9e372c51782bd04c614ec1e0862314e22fd215ec2bd0c6e39ea538c3d11531102e1b08a70857b082451388991532168c2d2840b002a1b7c15e426395320ecc00d82090a4611645278ec3159a372c72a826300c209e43a485729cab09647544dcb9caa082254cc20902c2155c22c85211b960f6c54c82d11cb5372e292855306723c046a14339859e09541a742098412006424d83af0766372c19c4e6786323b4a6e5c74d0a6e3344395833b0105365623986f4959b16342c880148673372c10483af1b2a) (ReplayFast.packedGroup 6 0x210c43987050e060adc15a847902f214ec2a4874b19f60d440de4179833a02dc78085bb0f5a2c6408281791bb11ebe41487af0fe21ee22c0cf1b09c62a6c405884310e63e1c3b48733141e3e2c4c2830d057238443158aa7110a1b0c360847b06a20d741af874b124a14ec2c04f8b958e1cdc4ce4f89856a1c127c3c73314213e165638e3e9ecf15d463a4a9b89c61dec41487af0fe22a6c7c287331286283c69489850f723d9a7c2c4e310522a6c3f887af0ef628444a58bef13121ee43ee896e9e373c6c4e34eb99d721d1a78dc733137d36a61c58f1a97b32f6416881431b513c6e0a08ef300fa169478d8ec9886a155a5ecc6e904be3b242f184350cf91ae625b86b8961f3b3478b8f84961b0b445ec8d43161e02b217cc2c905f22c3417f4f859f0a2eda579c5e315e53e167668b9d1a2a0d0c5ce875f071625527c1c07d028214cc29c844f17d212dc2b9834d02d215347c18439003609927c1c43504c201da7c0c4770b713dfe3b489dc9efb0e346ff4ecd9d9a39326fcc3151bf1148e2918dfe9e6b153c79a4f678fba25aa766cf671d9a163c5db4f7b95f625d27bccafb12d13b367b38ecd176e168c2d283331c6e0e346ff8a111272370c4d98353138e27dc4b5830f033a2bec57a8ac710121f9a7bbc7dd13093dd639b8b969ee3004400a8f709d9b3d9c5db8e370e66168c2d289ab11020d4c1c68dff1eea27544ee8769137e258c187819d1d9a2bea5e7c50f008a194460685af031a060c5e74f758e6a24e44ca4ecd95ea2b1c4048ecc9ee70c0c187895c9ee3004c43e4f6f8d7a2722333c66713c53dae1a98afb182a256a797c64d1e5d3d4e32587169dbb32a476e4f4388ae122a3e7ccfb0b7d0b7e3c687910ed61f3c05982db05be0c340e84f2d86e63a32785c0b90a9212a2784c0b909513b9e34681cf0bdd052e00b814a9db3005c7734e9185a23b6265bc5a1196d37b61c68dec9c1f063c7074cf18eca33c272bc6f91d21325e1668c9685471b8478485dd19f201443ad85a90545365e370875b0b1e17742cc875d031e0a8e07f862103320a8c33e8e5708a2330a3dcc30f0f71100627984008a9b050c2a64c71861e31c2015c03900552c1671d8b048297365c0a5490d8a02243277bc4e31ed53b9e1668f52849f15541274ed98e4e3bda6f6c6ed1bd9383e03e8e0e9263169c4984ae18a922b82520ce83148112e625c8ee691fb063c47e4d4189363b6248cc3e912312c662748b189a67006c6994b4f8a7a2d3a61cc59f1a8120c631b8830919b233461c4ec98dd23c2a748c6091e852ca62f08b2897fb12345fe4bff8baa2ffa27bc59509ed35be22e8d6e990b176c64248d98406236254cc32315312cce2c58b329c5b176c7964cb38aaa3a425c3c7251d9129de2ca8e2c86770204659417d86762e1a0acc17d02b113462688a7681a30ebc0684055850e01527b6c08901160e9a64dc69719353dae05c8549191916062c08f69832e16ea7b3c0831c993d7635087469eb71a5c2eb8f578bfe39a61eb861496eb2dd44db4d1b86ea1012684c4510d65312627c84d91cd2135a5bac3751a35020e041817f165b1cf427c8bb6907b153c5928747050e2e947ab83648e8b1d9c58d47178a1e1cf2333c76713a9020e5ba8f5d0eb61d7c155817f1ece30841c78717107a1b9c2a78b250022020c33347179eba1d7c3ad8f67071e29ec0bf873f1b8e0c5c610873d16ea13e41b68f2712b2119c20a83c1165a238438b83510a762d742028745135226bc4af8c550ed231245f547458e8a1ccc6e147458e7e0c043a28d4b0e6625aa596c75b08da2cb42ad8f5a8e8b1d6c3af895908da0db435d89c31caa258466e88e11cca1c5c40487450f96185474687251a113d9e0bf873d09f238da7b2c9931ec71cdc4df4b758eb61d7c1558b571a2a2dd41c788811ec31ccc1994b7596ae38da1dec01b077a2dd27aec17f049b09347a24f5988a217fa7a2c9e11e7f1ccc50a4f379d86016c33d4f2f86361cfa41ec83d0eb52cce24a84f509b22ccc5c04e499b6227847248d6b12e53c3e2bf8d6a91f3117422a872282ff3cbc79f8b1d02fd1c5e73288e10ebe1d6c47c874709361a5c5238f2b12b2057423a417f9e5e19140bf4405935626fc4ea8f5d12c505fe79f840502fe153c5928747050e1c5c1b28f2702ba199a0bfcf2f0ca210143ad8f0f02fe38da333c6670eb504860908e4395ee3b8a4a2c1cd1b9105fe2028f3f1e5e1d6c79b8f0f0ebe24e441e895908da2cb429d8b5d02fe24146e189450ed226ba6e1c76913ed25163b4835313ea2604340894496bb26244db8353061a3d120bfc4051e7e3cbc3af8f370eb624e441e895908da2cb42ac8b5d02fe3c3c1b686bb1a36390c6e18f589ebf26c44bc8e1113693d6679784050eb61aec79b8939107a1d7c1b68d1b1caa3c3c721898513ee25ac1868c709c871ccc6fdc9d712fa38444ed4b5d96ba3d6268dce43139520f63af838f05560db468d86e71bf606d441e8011103a21f400e8f5d8ed2324a7adc8c3093610ba7acc019093a3cac29c4b2d8ebe1d1c5d98b2c9eaf05740b183bb0a6a11842e74f558f063b3a7a9c0e7187910162028e709ea326c450689c513ea25a47a7c37519253d364fb896b1daa324a202cf2f1e7e2edc24a840509f2039c69c84d7076a11a401f82cb178e17947a64b2d9ca6))) (q (q (ReplayFast.packedGroup 6 0x369c2ac85fb0916213c01f8d649b4f020c2ee85e10bbe1c9453385311d3e00fc2258d6483e329cc04181f1113231ec3f7882d0e563a4431d83e71a6514ae44c87ef18f60efc295840b1b371bd46cd4d1d8d7e272264fcc9f140107c653980ed0106299c1cf863b03e21ca424d8ef503fe1bd41048b87068e0d840ef41ff8c3607fc0db8f071b0d33f6245884f007e00e420a4cab94ce14c474f803f0072112c20a4c7b8ab236cc44c855b106609647c54a73810610b64728bbc83e31cac298853303e23a421cfca730e520e7c34e842d0e9a3c3429a4a738e5637345398bed8d3e1d32472c31717d90d16419834483e30ed40a081798c3a250430c40ed8106175431780ed092a3474754872b05a23e646f8861d0c3232ac69981f908da10d437a40ed810618bc2ea81791d3a1cfc076839507d632447788a7f04020c72076c0830c5e05e439f8c9103e20c7474e862f0baa03b4577807d14a21bd20f8c17901063a7431785d503e212dc5f488e51f3618042ff81d307a23bd2472ce9d14a22d644aa807907ce0f4447241f19d3a020c31785d518f603ac0a0895503e207e475485310c3a0ed403c4c7b9d3a294454989551e2601e20bcc0830c5e17540bc807f01020e545c083eb1b72119c63d8b5b1aca299c1eb8ef11b662f4a63dc5d51b3e07d47424b8188da11a430c4b5b8ab222646d987ef105a31ea2a8cec91b5a17fa0bcc0831dde18bc2ea811911323ae43f783d11d221caa08cc0eb0276291c75085fe81d714d41dd844d1eb1020e07581790b1e020c6c5838b0eb629ec286850b0e7a1d04322864b155e120437385c90ba21abc2a88161034604642094aaf87160ab61c4895481d72edc5ab8179176e162c041850d092a13d426c8b811ce62d6c1f483e519fa15bc752803f059e1cac0df81bb1c5e2924156838301d635ec55742ad859e0ab41a3834f04fe372a67ec4951b4e39c25adc4950b162e0427a8ea919fa0f946248b5b1d5a00fa7d0c629166907c603e80811cea074c0f84f9f942a282c51185811319295e55c8a56916b22d45054f9d8f5201e2789c2cf190a1a92778ca4107a201ea3d4c2d10f513b263018c4b113a0b3c1a34e0b84760d3a390c7210b8b171439e4d41850a07725edc20917b614ca128c73713c10826533825b04a2154c03c40ed9d3a08240768d409b4f0b245798be51092050c74e85390866369a104cea9059220b42ec82091c153ae630182850bfd3ab616884a694a3251c0a08e9d1de601da4a3c07d00fe3b22286c54f164a3ae41b18db308ae29d42e785c91de214340d1417982f21254042859f09f23c4c756490f80fe3e0a467c8cf121e251c52848c7918e241c49f8a509f37117435a4f99807e00ec26f4307860e2d227c7c0e106323e3c62341f7857e07dc11c4f978e6a26627c9c72705fd3b661e88c4a9d53176c0514e5d9d520d3267ec4d909ae036c1f28209014622f266bc7230e320a7c1604cb781d22922042c17916ae0212655c4951d3614e25f2c2cf19ad2d6e24a84d709b22f941f48b5a88a706744b944078832105c229848a858f1cd44cd4085810a39c208fc9af1386259c1a98afa810b0b1c0bc8e5d023e39ac20389bd13a22804512898f12ea0ae41a9808519f9101e2038cb682431cb41ba8120880f101c3bbc72d138d101e7358caa823f13e424a80e106321ddc08f840709b5047e07083191db2047a72ec87702f132ae3968caa996f1cb44fb4cab9daa25ac64989b2858f05e427c82c6978b05a40624807862e2f12163c2c7100e3baa5adc3f5161714e45ad85328f5f13a43d74807900e0b1c7358179153a21dc557cb0b0d92397445aca1d144638444c64877862e2aba163c80702f212543dc8ea509f239c465587b9100e15bc0bc8495059220b43b882c7196e0e0c43b84d511693d1e72a89ca9617285c7c98a0c916b05e42ce8047092a20b475c8f430826116c5854877916a06ec17f43b3882e0ecc4a843b99c222612163c495105a0b2443b83b9117a06ec0df83e919960ab41a3827f058d32de2ce85a1002632da655c1791e8e32ac7384f958d022f027c9ca25131e287c72b8e109e8f35ec0bc421384262c626cfc55b1132291c0eb860097cb125426b84d9076a0fd429c4b678506077a3fdc0e10ff5201e6cf8e6b02f23e4c7778a0b142a288c775898d1e8e160433f88070bc617947ca4807859205e44038f9504c22f94437867703be10cc37b828316cd3e5627c84951092312465b838315c932ae1648cab01c20c64623859d199630f27c9c1791f2313e45654eef9dde3ae27c7c0ff05f5367e0bc85d71a3a324427c8d9e9f173e2c75a4ec3931e25244ba4ea399722552637c6bd1439201e24d8435100e31bc7618ea3163d3e3603180610d692f5630281610c0105e65ea817913c13e2e295834a82f305e43dc8ecc97ab05e476687330f72285257fc073002a29245cb8bd515fd3e1e6a182649e4b0ddc15a83a49bb30b2417b4d3f8c1a269a5bec7870f1a01040e58220961f169454dc38b0ebd22ee3828b7d074d1ee64708e651b6505e60bc8bb68e072b1c4cc45819a7e2fba0bcc1790a93280c0dec73313ad05e67a28ecd1d723bbc33f8b0f02f227dc39989d482f33c6c2c088bb126623ec4ec89dd13b618943b48f251bf638443288ac70fba1cfc4ca89631c760c040ce87af1016) (ReplayFast.packedGroup 6 0x20c02c85dd0bc2177c393826302860e6c0408e5d0bea2fa472843b38baa1c941f684f90766136c3a1810d008d0fde0418d8104b7020c31d825a87370e644e242bd94ea214a12dc0830146367415e846f04b50d063408934857b020c02c85d50bba17842ef872701460d04040846508e601ec0a18d2d138a230c15e839886830d0407f83450c3d0d061a08d870c3e01e415087a8868336541528f9c853f01f403b82d11389096e1f685ae80b3028c04180590c6a05f412d8aa5002616840c7818d176a2ef212dc0830146016431a817d1e2e1a4c12d86d318c60fdc462813b053e2a241f3803c853f15342c58d8684b7020c051805904b616847078bbc84b718d40be854d04b600f4008890f0f51096e31a817d0032005452886db05361c820bec46f08e6186202cc0a3010601640be82cf14de14b412d807d031e3bcc37a863b03fd05f6041829f0a520d04041829f0a520164051817d0282063c03b839b0c7629021cdcc7b073505f604180a30a521cac2ab803d14a205e42a783b5164a05f429b429f80b2028c041829f0e5214b4562825b00fa063c1a78ef3036e1bd46b4425b8026096c1a78acd8c761532562cd31053f020c77e80830c760a7a528c5af1be205e214fc29f00b2028c0418a4114a216bc0bc854d15ca37c2528ca41053e020c0518141031e2a2401e843519a22fa41a482c901060f9c0418a511a652a260c6818f161929462d0843519a214ec4e78bcf1c9227fa520c29f00b2028c0418dcb148201f45f9890f0a9a1ea46f84a41810601640518e970282063c1f38e91138b3e1c1a7458b8dca097c33e87a9086a00fa14fc82d0146162c5de429b853e0a6c30d490f85420a9430d40598146020c0408eff08de11cc30c863d121e1cac4168058921f020403f87291d0614b41008b3c909f37ec4ee46e39a3a272a34aca25131e2f0450644259ef227121fbc2590d2a19da051c0a3077700bc04141a998f22832076c3f70b95028e04180ed1e2e028c39285e10bba098c0a18a67046214e425b8081084a06a2118c143109e299a051c08301da18d41188aa5014601fc1dd40a38462028c66580ed1e2e0b3c04186350dc515ce2b989ce8beb018c5f3457393fe138c4f04231810603b431a86930ae61b645c086190a720fbc118457381da3c5c05180830c6a15340c5838502823e0c29c82d100ee0ed45448bbc835315cc132816b0be903b607681a90e4a020c2f085df00f6050c29c846908da112c2ea8a671186020403f80a3073218ec15ec61f03f635920d4c0a30352020c076808100fe0e6410082bc8a5711b42348b2883e309541a641a9814603b474185290e56340403d40ed810606a429587250bba07c40768143109f3c64427452b810618ec051852b19960b3c0d480830dc715347c186b9892a2ef2295c0830c7614aa2abc63b010514ae0d480a3010615342958dcb0aae1a4e24d849d0079155e0a08083121e14e41da8e908a5705044a38077093a14aa2a6c17901fe29ec30d452b810614cc29c8be9089e10d42b9803d02d20b4472e854c8353020c31d8083035217542ee85e10bbe03b42ac88c319f90d1615586f48353020c05181a9059e2f1c6658bbc835314a40d4834189363bbc77a41a98a5206a4395882d068214cc29c855b068a3bd41da8d9b05560a9c3104345867e0d146b080771b5514a624e8f02835300f424d872b0a560d042ad8539068a0ed46e540a381463c5c74e80830c6a098c0d4807f01020eee36c82b284c7177c2f0884883533c5c041863504c60b3c55281ff00261b4c0a08d4306920dac031816b077503be07781a90321098e78b8e9d010618d4131803d093614ac29483b50aae14e436d813b0c3615cc14d845d08aa1c7201ec03d007e1872295c5310a6605040bc83b5007d098e74e8a5104c61b4c3498199117204ec73a8ac48a533c5c25b80830c6a187430c86db128209940a08be906950af631d839483e3020c39285df0bc2175429440ed81061c942ef85e10bba369c31e8caa8147020c07681f1092a290415e8e9d0d722c7c371852b17be028a295c08303e2125415e8e9d0dc603b458f8a410d7214ac051c0a3096e3bd46f883bf089e15cc24f8bf504c914ae74e849514a22014216c01500263e6215ec08303e2290424a82bd07e63d2a15ec559092a0af42ee884f0dc50af644c8559092a31ec4168bc7109e0b3c748842d1be20af42958dca948312545338533085a1b8e2ef85e11f3110b6395882d059e37c474d41f1810607c421687270bbe178403d81431d3a299c6a18898885b07c4040807f01da020c31d83eb0566119c371842d1d3a290400d8a7f11863592520ce83163e2902216c6e3010607c4040863b072a10b45ad46e383e2020c040807f0c760acc37183eb14ce2b34748807b16622ef2566c08100fe126c5668530966308045948bb505ee11b473342099c2228320f8c0ed010607c474e82090e4a177c2f08529963e2cc401f80391ab908260f88e9d01da020c10486b90c76098c6e583e71d223bd439581ff0a52369437a42639d3a29444028015002600fc539420983e23a740418dad0c76372c1f38e911dea1cac0ff86f5170e2f6c104813b04c60d1a6e5c61d0c320aa437a4dad9d3a020c5288a930c7629cc01f86a50dca004a539cdeb10fd07c6076808314e607c42ef85e10bba)) (q (ReplayFast.packedGroup 6 0x3f4041831f19f10d062ee863d0aad0c7e05080830bba16942d18acc81fb02842cf80d917b23b3406c80fd144e099e374852281fb289c06c85dd0dd2288407e86230aae243c4c586770d2e244207ec0a1139a167c4ef8a2101b22f644dc89fd129e235c374857504ce080c5ff8a0901fa262c15c8ae106a60c3460a81cd0fe62bd45318ae7101217c411088c10082343c56240fd81fa0362133c59f1c6503f62ee863f0aad036605080d90dbe03f40418dff0c6a0a9c14e81f99522077630f83ff115503f62cf80fd01423b3406c8a270712102c5f840fd8b46169406c80fd0c5a17542a68dfe81fb03642cf840d154a14a400c8b9d01fa38cc101838d059a385a07ecaa50dbe0afc0fc8a4103ba21fc11a8233063e100c1c680fd04ce1c720eec6df03ba0a1438d40d981b223c405080830b3e0d044ee873710a62682478c0a1010616942d1862f0baa15346dd434191e2028406c80a30106167c1a08a05136a2f3c59b8986979f0ae41a981cd061a37241b68dba868323c405080d90146020c2cf834096431cdc4cc434196422cdc4298b5b06de1cdc4eb897d06a60d025adc99b14b225da59bcac70fba2cdc1b78b558e6e101259bc9990fba36ec4ae836d19252c864298bba91e3028406c80830b3e214c7b240d99a6a02842cf8a2f0aea1bb42fa8a1b144227f44dc89df139a0d4c57080d914122ffc1018e3281b3277c37686811c66080c06c87f30fda298c3808d29158a262c3118be90c3e0b341ee866b018e132206cc38d0dda23c457d898b12e22fa406c8df8958b253c48a86ed16aa17bc2f6898b003e025c5f44aaf86a203ca520c63f148114963a58b5b0e8d099e13d826688172264292840a85e7097433e413f803204fc1794a5d83f6362245cc4290a7121fe0fc85f7808a08d2206c6371641093e36b86370c3d07f61c681fd05960bfa0b0cd1f124503f615f85f681432b140b08a271e66058451381610b3e2f3c07e824f0b46169400886e9014239321fcca0713ea25a44c18ec71181028624785dd14be028468183f9081a1862127c161144e3ccc0b0859f179e03f41e78e4d0b4a168c2ee86e110fe2abc45c83fb14b903f659b848f01fa14cc0b0824e951b19246df466b871a37f207eca8d0b3e2f3c0b0848f0aaa364c7778eb7086a38cc66c80fd0e5619ac3a340fd814203f2234c6310baa3ae2214c469076a2c2a127c24f144d0516031842900ee0512655c3891c5531e61c581411a852f3e0b08bcf1c52289a5fac5d50e552f3e0b08a270aaa1d1c3a58bcf050e1aca52ecbdb14b9110e22384430b6d2fa631f81f90a52178430d4be787ce0efa5efcba50e992f6e2ef85e100f108ce31f8232979f123c1ea8451049e14da5e3cda9197507562ed81d50c012e9e52380670e9a0a0c3004b87871a37e25adcbb31a552cf61438d089673294c3a5413f827e2c2a59bc55515192cc62ef85e100ed2c7e5108b1d94362824586ce1113152b96376875a958b05846c84aaf8b4616940cc4a8d82c2289a544c6eb1975096e2ef825a82c3141455a816094b330545468d2894a334e421c8b0b00c62ce2520c1f90c3d0e8e0cd83a2922f0ed448b40ef828203ba429c38d1b751d661658a6e8d5f0734337c3531b910ef6186895a8687168c2d2801485cf004400a803882ff006400d82d3171505860b083bd05c229e40bf8b0f070e32e457f417f891e05841de8a79163a05fc3af8cb9068505fe53c838f0d5e1d6c0bf86e70e7e0044173866f167d1abe1c78e94877b05844298b0f1dde2f64751816110a63bbc35783bd0eb51abe2d18aae877b1b9c557416182c2168c3af83bd070e1aba369c5091af11abe7998e4a877b05842d186d282c3058457c86f30eb61d742d283bd0d5e14240058aae8d5f00444648aae877b2c744aa439187221d640c38539161600641de454b8eb61d742d2839082c3152c57c81608b173b8c4d9454b891e152c7a0858f1d1d05860b0875d07120e3442941618d760584284858b0017002c659458b8a1235e473b8c911481058615282ab091e162c4648505153e1cf43578161018129067318f9e9193123c2aa874b00162964260458b8f52162c6718852918b14145654853963a392a390c5a3009d1b4e0bf82928b172a7c59b41ff8c6a07fa2abc6e5174d0fde0fd8317129a2f0a115cb81076a05e2051c059161e016404180a30c6a2e7468a81ff8dae361a051c059010607fc1c383f7014608ac3d443f7870e2ed46ea875c8147155c0ff82e100b2020c05185a315fe1bb403c82030bbe186a0ffc0830c7601641fb85a3010607fc2c585f5002107fe2f082cf0026397c37681fe8beb0e246dd458b80b20fdc2d1859f010614a4296cf75110114a6376807907ce245a1fbc05901061434294863b07ed14a604180590a1a013c008450d871230a21fbc0830146178402c80130dd60aca156c9c31d9e272a051c0a300b2020c15687250bbe17742ea803f007201ec65588c3082a0e6e22a848a855b00f412d854d1852005212dc6eb07de1862051c0590106163c6c5804f0a1a0ab202cc083014601642ef85e10bba096c0a0818f053d096e1fb839b04b63c5c041863500b217742f085df0e4e028c294859d04c600441c18e0c8a5316bc5f988c908de119423981431a5a187c4e284b703f60b041c980550e390e6e1fb825b1e2e) (ReplayFast.packedGroup 6 0x289c390805f0b1e050479340dd81ba32ec09d8a268283017c2c7875f0a9e2e6c2368475066e2c9209dc05f0b1e1d7c2a781871ca629d42c840dd80be163c5cd82ab0ebd03661b38ae280bf028402f80d9010633e4370831f0eb5036606e805f01b22e243d040dd944e017c06c87a104ce2f7202fc0d90142017c24a859f0eb61d7c15581990276354c68a80a317b9017e06c80a100be03740418721028225542d28b7f1ced05066dd86ed054e0a7473b863503f10376513805f81b2028406e8141028a020c390885303fe004400a805e828b037406c814117ba34547be8cba828316945c940dd814238cc041872101ba050431a8a9116fe1b5c2d2854b0eba03fc14e81dc8283036407780eb8ed238fa02fc01300be3a9a06ec0a10146036478b8bdc81b3028406c80dd01062e0c05080dd0106036467a814101d603643af838f1d6105060a080dd0142028c041834301b2013c00a8013028a1c94566414580222c2c59f8011028a10e20a0c0d90ebd03ae05080dd010603643ad875f009e1b841188187028218bc2ea88e11cca03ac02a8614828308c40a080a101ba020c06c875b0dc2013c3af8b7f05ce126c24e807714fe0d542ac85fb09163592173c0d901ba1d7c118838f0142020c3ad86e1009e028c1a183908463050405080dd010603640278b7f01460d0c008807300260b9c206863b0a4618743928b3e8283028406e80a301b21d7c041875b0dc22a140cc838f18e63d941b68b7f177603bc0a0823086ab1d1c3a58b3d1ca508c6649895c82832d5439b89dc81df2c844ea40dd81de03740a0823108660fa461c423181de27f406e834301b232ec5c989a313720dbc65d80a1139a125425b8642828303bc06e80d90282354c3ad41ef8f963a320a0c0d901ba0d0c65d81990ebd03be06c82c301dd04de30b8d6681df289c4fe80dd092a0d0c06c835503de3aa407785a30a4103be06e84951d5203641a1835501de32ec1188137028220ec29c855316e611a20f7c0ef092a17dc0f78b0f0a4e32ec06380a1139a1254263897107ea14cc29d8b191e021eb22fbc0ef0bee0fa409b45f7892a0fcc1f88cbb02822c2a2d1c3f30dd6200a293cea51abd131e24a83f309f6135a25bc0df18f910b67cb89f6833312540c58187117207ba09dc0110859037605080dd02763b3437085dd033210cc46d867d0a4e0fac310419981ba04ec06c80a11d9a0d0c0cc8e32873f18fc30d4359836e08120ccce250dc217741c78198865f2d146bb413b81ba0d0c06c80a101de2f1c373843315063a0c7438539096e04ec0a1806706b220ea077cabb1976251c1c5832f01dd0d662f18e30865f0504779832f00ee19c43d4432f98f60e7a099c76b00121e343dd824506b204cc19740dd81ba289a13bc27704c90d565878f3081bb037472641378de632ec077c38b0ec1037606c8b7f144238cc07780d9014228bc1a189fd139a277c50d89b9098e0d541a9898b061a3bdc0c880dd19761bac6dc40dd93160c342ea8ce3071e1d8435d8e1301ba188c09b419186a60dc41248c0b186904de76c883a81bb05b415c8353122a235c06e880b101a1fc45bb8c7719f61c2a06ec16d0572175448a88d7074e23040c9897101ba2ed40c8883b026e3554523826919f61c2c43987f105b2070c5ea44c7898e28222abcc1915722c5a263c9b901422734304834301b229644c58177098e0c3c4b88df306d232ea263c35313fa3bdc48a88d703f60da465d816d071e37cc3b089710d7606746498afb06e21fcc3fa88650f66211c5408b19048a131c3e743559466102c2388355150910a651981fb081637cc542440b83f6388a1b4c1fb1bed0d562ea86331b3e03ac09b8309948e2f7c5d340ef81b203bc161c3870ebd03be3dc80ef07160d0c54480d916fe2884504830901b22dfc077838b05862c3450d430981b22dfc51080d916fe03bc1c582c306da10a44fe8a1b14121b0c340898b0572268c184891511ae32c449a880b10e60d741af8dc085870d0c06c80a10c7e361c159825b07d6046439283690fb504662f081f5072903be06c87610dd6102c39280ef0c6204643f7889881df102c24e849b0e5203643b086bb16fe0d0c5448141053e31e41a78349058606c40db836301de0d542fb8b1e8a232884214c9111315102e06c87610dd608c42148ea90c621754205803d07a21542214c0d90ec21bac11886bb16fe02841a18a8902822cc429c8b0b08521cac288835586aa2882288c3691a650d5631f8b1c868702841a1835501050d0e2ab89b901b2168c4ef8495014227344fe807d01020d0c736838d0dd2250464b8b3f0a220ed40f780c701c225c41a9821315f50d0e47886e9068523c62ab89b913460dbc06c85a313be125405089cd13fa01f4040887f14a2136427d864290ff006443f4511810229440fe807886d30da422585230a2210422a9c8990aa521fe1f28d5e8b47028426283551d9a155e06c83890ebd14a636f875a8a47112c70f440b8c92367c08c43558dda0d0e06c875a82370d543c740fd857239fa06cc5a30b4a03644aa80fd0b46169406c80130686004401f80a101061034039885103fe028c01c859f1102102c08d8524881b18bc2ea81788237292475380111ee215d429d855b1ad6355c061881d0632046a205c0d90b4a168c2cf852c81fb2e2406cc0a101b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f62ba883d0eb60b0c3af82ab071600ac3758f911c6d20f60518f91182502f605e8076813b2a1c71e84bf013a030241dca9314ce01da41ac2611751209e249849100ee1c9440ec3d91519204e2ef83f109ae164c2d5c4db0b56135a407c9750d7e25b23fec02b040a3bfa3f7c5d50c6205e60be81788fb725d439789628f9f21d438440799be2188403c80fe8f53186c1ca86f48f43265c29e899880f70fb426f4079831e2e1203bc07700f601e401547218db61b6401546ef93ce18ac4bf46358b4e16a41f68a4100551856617851c8b871b5c650440f881e17222c4c1af040914b61c6838f14ba00aa0d3c045189e03842e18183034d13962d485a7005512ce3248324893700ac2cc8aba88870fdc523856506c61d2a212c91f12461f744a74397871e00aa1b9c74b0aca28b219cc35305b210947b58bc8866725fc60a89e684c73dbc4e542199d021d74239875e83ff141465941ef897612f422d86ee834b155402c419589de0fb431d892d181a101a06cc59501b1064e22184a482f71af47d041718d2e175c67441698c66175430e4073948e1ab434b836317a1004e00983f6807f20cc3a6402d8a7a317a015c015197500765b482d8802b00b444080111ec1004e3f4849a80230054009801103fe00740158769005e3a9a015c02b1d4e142c0168881156a3d8201cc12d032a0dcc2c480cf03de05ea015c1ff00260054008803f007216cc01583330c7601ca015c5b303fe004c00a8011007e00e4015807380e6101a015c02b00e701cc02f817100260054008850510fa14f4287881d005a2204061c577163500ae00a8013002219144098651197a188c3048073005a16cc14681ff003a21243ad875f0e821bcc1b683010056030c46184b30ad228b41a882b9074220240acc1cd16bd030e0098011002a07fc00e87470e9619fc1a88934805700fc01c802b08261a745c74073805a20d43978880805b13e400980150022098c43e81ff003a00fc52488bd09ba1ca401685951d4e1da43a0807310da24c457f8f8f06da1ff4649881c80e7004c00a8011007e292426e802d0b2a3a9c0ff801d0ed222f424a817104c621f429e857500e635e458d881c80e70c041708013002a004401f8a4909ba00b42ca8ea703fe00743b488bd092a05c4131887d0a7a15d43948339007232f415c8849063a030c08e8193101e01ca061c0c302d20862039c193034a056458183a502c635343fe402d802a004400988bd106a07fc00e802d007e292426e85750e52098c43e833900e61d941cb886d1da20bec7c7836d06020c5c40e8757197a02dc4478895057220a43c183a109520d445328848872f1cc441a41ff96ae14b457c81fe84c713bc27241ff83fe2d5c44041ff80260054008887d03fe20d47a9881d149201cc01f80390e4218d453986150e4e3a9c13182ff0afe1d9c1cb8d6b0a762fc2390c83500260054008887d010605c42c3872100260054008803f007218543a28ea68e43020c0b88013002a004443e803f007214f475386158a161e820ffc1ff06662d5c399888089cb123445e433992aa32ec19c84e100260054008803f0072292427286b11a2e1c2c4868db30e420d92272c4e119760ce455a8333002a004c0088a49007e2a5c4408ea709ce207449c8efa867313840098015002200e443e83391102139440e8f490026004400a8039007e138465d887d067222042718ea70f420074272881d0c2a0c0418c831b172e32f415c87a90c8a18ec4098333039a07a410e87d90f732b4c57a88268f5332ec0098015002221f419c8881007200fc27084e31d4e348c4a847a18c96352219cc01509c200440098cbb117a1ca4524807306723a9c274881d15163e3c77d8332867300542708011002632ec19c8a77149201cc545872d06651c8605f81a102391c2e68b855f050e1d1a358c4851239190e2af84bc8c2b188c2708013002a004439e883a8bf713fc2af8cae8137026c28c45f780c209646b045af89e62b422aec55d179516ae26a818d02f116965d982668b470fb45a68cf708ce372a2cfc047083516465678ca101be378201eca3307e207ec31985d5072a102c64b803d05962ed46428cb68b1f17242e8840f82ca068a1d7c05502d6178c3028459075e103c0334571926e017c4ab45538afe15dc4d3805f132d054e0cd8153074d0d5e030857082370d5c08d454b8bc22cc45ed807b1b0d149e6478a991d79148e3878104898f157c59c449d933215ec4cb41f1859e07c224dc74b0d3e22b223fc1fb0fa911d63f88afb13a111762858aca886727c44ff853d139d10362c98dd287ef1d243a3836111590fd63b5835f0f190f8e31e873e879b177431e83f6872314f42524367970210e21aac18d05190d0e1738a26863f0f9c1e8841485cf019c52386b0854f1c9c39483be84630f3400a83e304610a362d5805f0b5d099e22e856c846311fc20a42138baa18c42ff41f98e8e115c2e941dd88ce11cc2e8419992ea084c7bd4145803e12aa0a0c05f1359037668b874702ce291a050c05f0b3a0fb46e5405f8142017c2c780dd0106028c6cb883d0e421d6c78880a101ba028c02f858f0106365c41e89a51666094206ec05f01ba05043738b9a8283017c2c780dd0eb61d7c3748cbb144e017c2a78b9b051a394a09dc6e91cd9037606e813b1a2a288209dc0dd0df2) (ReplayFast.packedGroup 6 0x16963af804f15ca0e2c015407380a218bc2d285d5128e24d462582c910a60e1c0398e688b4b36bc45886ad17f50296164838705861d742398f210de635c415286d1069e0d8c05281468ad700ac06f84dc881f0774233840e877b0c3c1de45638eee2742294ccdd186a256a23ec5a50a4911662d38a6a88ab126412e8822888f1b9c374802a881306d41f98b2887ff14942d2810487eb15ac4e8429393da00b44b7422d83ea1f5210ac9ad135238044af41999c363652099c4211b45043e2ee8cf90dc22e0c0c7828d043223542378b28820b1d245d28a5c810b192c04240e39152157c7698642819f305457b88e2810b038c5f8873d052613e4014850f010a1d44613872f135627544b186671e9d032e29e8d6a810b043c071873f010a03dc3a5873d0a1e0c7401484f905261384180835117e2053435486910cfe08b4065805f1efa0b041fa8549019e26a422a89b2819f0ce43fa8abd019e256c4bf89811c0225ea067c921039a27dc4f4896b005a271a065c8df1236255c5068a0113c6287c4de8975131e27445598f7b039a066479d8475016e0674223853d0fda1fd406580cf078e1ffc09987b315d6092c08282150f3d0a666c182991efa0e5a1c9c375135902b60568076821f121c0718bf118d2021407b874b02c6043c1c988a30eb50e4e16885c517310a666ff81bd85a21d7a087cb5704320e4a071c0850d521a4411686b7116206f438980e316ae1d743ad81bf053a0a3416080c918d20862071cb5701c631a45de40e3965a08b404286910d521adc5ab88b1037a1c4c07b815f0a762c4c548830105820a7414c829b093e1c9439385df0a96043c07141bd8e7e1cf40de831708fa021434886a9045a1adc0de873f062e2d5c44b839387fe06fc36b8e36837f1d740c7875a837b1cfc11680850d221aa435b81bf07262d5c44b8f53037a0ffe015828d0a5106f635488b10d2203dc0af88990d6e015429d867f063a1ce41c7875f0eba15d435d83ff037a10244d48455881225e44d789ad12be2fbc55c8e0088131ccc490897c87ff232c4a1890b13d2283c4d9858b029e1fb21c9cb2d037f021434886a900aa03dc0af873f126a06fc610873d116208b435b853b09f20e4c1facf7d0dae2dfc44b802b031e1d721c9c30101c70b4c612403b81c600ea169c2d314020ba639789d485a7309c76182d30e5e25244b141bf85920d241c2834d07260bac39081bf0c350b4e4bc895b12f60dd43b38c9283731cc44cf413f933623b44bb4085827e1d1c3a4816b0e7e1cf41fa80671b6609fc39185c709f2143c28283ff14ba017c042861d081206e4395869314fe2c9c18e41b985d206e4169440980be338c5de413f8e8e1d240b587250e7a0fd40338db304fe1c8c38d8be10b8e141458a83ff14ba017c0428c630e421b6c5988cd3027d0fd60b580650ac6159c22a8cd701920d92116c6410d420fd439f87470e9205ac13f806708b211545ca822d19ad0fd635086410e461cf43a3874911f205ac033840905062e5216bc4f90c760fb467984730b55003e0078c5d07ea0b5a3a7c55f0e9d2a263e38866950318c46e54a7796560caa133c74b04ce1d22539cafd14f229be5c6802a94cf1aec664440386362de20b8c1710805101e27c8645169a0fb46648467080d29960c7828c94bb1d1c61b874894a3176c0ec4a498baa2d4a4aac8ad0e8d25463a4874b0d5a22b2168c59905a1251e5b78ea8926b1cfc639831c926311cc14644f595c613d42ca838f0e821d6c1768a7b09b9100e2eb8697151e1d1c0b58067050633fa0b8c69d0e8e29d422c817085a3166c01542bf8f8e2002119c2d100ed0636237818d005507de0fd86391786373c0c5894d1bc217840fd86390c3e363401582bf03ee08cc2018d410e39184e068846d0ced180600d80171e72184c30048a5861a229248ec1e103d2269c18c80e105f61ca464483e5146911c600b8b2715de11c437a491189322fd2478c63f18b1212627c849909b10f163b783c50f1d20f6392867708da19ea411c725092e12543a2c6770cfa114421b44998932125c03b4703870636d2326c2b90c5608722b5c53d13e5121e3288ac3062e1cf423ec4f9177910fe3128ee687332c6c4b14187869a0d1c0c38398819b113c66140c9856631a47c880ef0e8a028c29d856b107a0acc7c8864d18d21be410688491c7603244cb895d0e063c8c05b8f73033a20944178ab10f921ed44208487020a16e4021843f133d032629d80a31c760c8c181873713a6258c70080b7033a209441787c90f6a1fdc58c810518d6032406680430f0e1edc0988518887f1e2c4118517087e108423e44878d221b543a48719090e36ca424cf2f05651d161598f9118d23d92381c95d0e8a269a159cf9105661c0c1598849107a14ec3ee8ac712ba26844ca87691ad50ace7c882b31c7122f65698ab11db90d0639b89dd0ed22c6a159c2e1014618f41f18f91177e0acc1a0875d0ebe36ec375828d031222f446dc2cf16de29ba45ec56b053e27142ef83e70e52187460f82290ada36cc245831f17661d221a0c38b071200ac37581191bee013c237846504b6200c11488c308290ace31e86e117060d042ee8cf9031e0aca45cc73713a922064f28b1b12c90146028887510fb0e2c1c4802a90eb01443af8dbb0b5200aa436c6e909c921265638f911ec9)) (q (ReplayFast.packedGroup 6 0x1c9451b8498843f0fc409c42158c6e120c38c4185842a061400b42159dae061400c40958b6e16ec22280948283253417b41199372030e4dd814109ea2644611895f0546087c4d48119005e26bc06189ad00be01644de85dd09163c3c4d540c3828218ec4d7873f043e26a40a084f51322308c4af851301860c0418b8b45042a171e05b8ab6818726ec27a89910c1a257c0a0863b0fca3d6c4d5805901850a8e0a0802f0d71043e151810e818726b410f89a90232050401789af0d6e030a27acbb90fca050208cc1191352087e616814083b306bc0ec4119843e14f44dd89ad00be26f40a080590bba0464245c63b092a02821d2c2cd0799087e0a0802f135d05060a0821f1352020c4d68645074a14f46ce89ae874b087c0418693074a26bc245884310520852245c21f010626b41d289af0d6e050432284f50e790e966918140865f0f647a1848b064a181c0328a50843f2a7c0a0c141118a171c4db821f136626c44bc862702821414312895f0e8230c418083a513222d1419789bb0fb20a4c57a8aae8c4b05044db821f136618941d286db14e61aa236dc5050e8203d418e421f843e1ae64d786b78b8e1da44db421f8c4a26cc10f89ba8d531ccc4d546258d5226ca0a0c9b30d5205044dd44f589c2143c27c895f135606743d84141810626cc042821f02820ffa1d2c9b50d7a3d7a0a0c9b11352020c4d689b3043e26bc29e8085136e1894459892b11e604143b486930cfe20cc4af8215029a13a405b830f033a2c6c414876d0afa05041d283c914a90e964058843074a3d9c2dd421f843e103427a46ad8a121d0a349c69313651aa639689bc8d2724e427ac7351321087e4dc821f1a4626c210fc0850bd2149410f86931321087e2af89a90a7602144db89b5174613d44af89ab043e20ac5318d2912f2142c3b84693805e1cd44d9466783f60b3417f41418b0615e40a089bc834f0c5427d81a68c8302cc16e440d881a29e40de45c7810a26ea2d4c1470e55148e29184a8814b017c05245298ed214a2156cb410559154e09c8eba8a9f125c43f454d85961fea14fc13d053d152e24b88128a6b157c5d740dd8abe037227ec49918911356164870289731b843c044939e6a0162166ca450271051e24882cc82730b2c0a34077827201da09ec13d00ed039e0738076817702ec03b4143828601da055c0ab00ed0b362498076813f027c03b4147859a01da053c0a700ed025e04b8076803300640a34017802e051a24dc3e909f61372207c40f0eb511564b7895b186a257a229c4dd09b616a42d3845488a314f47b4413b810201f4146813a885f114c4ff411d817e142408e440d94f20e3c24d43fd93c227fc2bb89f087771d7c3ae86e905a10d9e3148aa684670b3c119430989e6103216bc72705f606ec61e4159860a189c0ac42d3811e0e1c3af875d0b3616644a042bd85260d843f488b10e8d0a4e3a58569145908ae2ee86e119f2365c5c1810f037e0e243fe828d08d62a0a06dc63b159e0284060c0db1bad01e618c80e100f21ca43f0849880f30c6427e8c4f146a0fcc060818f00f21c9c7c740c18de2030203cc4fd146a0fcc627818f1f1e29ec16582cd00f103066f884d5176902760c7854c80e728840398a250e5a1cbc3988a1113ba268431d84f907da08ac54b848d01ce0af4050407380e6284439989dd05a601cc508873313ba12345108735134213e43b8898900be2b5c6188a9f013a281c2d385a9039a00ac1c68a791446029478a89b71282305464b87f30182298c1e08cbe80e728840398f9100e63e145104073944201cc282830880e72624510805f13da272c16b83090a1e142c4b789fb062614f41498b5d039a288c0398a0686132ad451042d78fca2882115ca210e6208ac3b889a085a7272c02f89ed144213e43f28a110e6a1cf43a08f911342191418089891916281c4b781cd005a13d44fd422b94421cb43978731142227744d081d58c76074e1f683b3164e1264050406380b2018a0d2c7210c3d02a64cc85531329028616b800280c7017c51540598142074c03185590a9e156c44c8085034a020c02f80590c5e175435685ff03aa08ac34980470e5602a420382d281531a4c02f80a9075a10bc6e540a98d260d9c03b80a90a710b4e5f9817d005636546e5861b075a382410240a18142017c243429b93f225b464989c8846b39ac5ba8a248143018c2a781d300be021473581a500b23d4429d83bd01420b4a115c5d51b3d018e03181d3834a020c02f8b790fba0c645de80a1810a0694041863b092a33cc1d980a082331cbc4d5406380c600640d280830e8e114431785d51cca291c39f8ce306ce046418e4063834a020c15e805f00b211443178309034a020c228862f057a08ac02f81d300c605f41ca853104021ae2031c085034a020c1158451057a046402380630776122c5a681a5077602140d28083045611440e982bd023218bc02f874b0e7e057418e853517e611c20e9c62f057a074a08cc085034a020c317805f0232074e349853702ba238208cc62f03a604640fa8a7f151a32741fe86f5053608d2228c085034a017c02c8524857b177c2f0807684571d1c04281a50106017c228863b0456245c2a58366845711b437a8f2b00fa2f6c11541ff82ce3ca20d2c1a503fe12e463241a580be0694051800b0e9614246d982bd1191) (ReplayFast.packedGroup 6 0x301437b41dd8016020a0dcc347021b0e141c1802a81f3020403e85b080c70fb42d18dcb021a05f424d400f9456287c51280f9141a003c4e880630a021ae448680c31af229644c740f9801e274407c8063801e018c0dc81dd090e263a0eeca17143e032c5128e6b03ba283439a8d3e83bb1a042c041238c8a0f6454a8115024506e64e880cb144a287c243898f008e09a4735820880c730b44e8400f801e06e40318e6b03ba121c12d8a0d143e28943408a17131e032c2c0425b83ba128450083f504b6304c737860d1cc1096e243898f1402128451282b91cde18344ba8e6118aa15d441784fd0f6a1e0c1658b19118236f4063835106a60db40618bd305fd07760658a25143e12840ee8a0d0baa121c12d850f0c1a2de45de8cc9080e0fb40868dcb08e6137212dca0107ea011c7308407182507762438e11131d06e650f800f0c8a032c3288a0d144a1a0431d8a17131e28345f78ad310e239ac34a400f80c627cc6ce8645141a032c5128a1f0d02255c46f891b0c76194450b898f1df22fbc18681cd1746213442b897514fa1fdc05b8c430c82108c20f800e819706a401780ca8353077406581b90ba21aec0d489e313aa017c4e9875b0e7a0bac63985750a0a26544b189bf0a7a0d02114c52d062e0b345e14217810201f4146850c8353032c2e886bb04520bac0dc8063045207740658c9f1826308c7358975035227441fa8d6a835306e40658487131e308c4ba831300e60ae40238e6b193e287c0ee8269035234a40e68a5910ae030c3d38783059219344608dbd03c20d441b6821684531aec2e880cb03ba3abc2a486730eb61cf43ae8505031e1cfc146808108de05f46c4825b08ca17841028229043210541598d5107b519ce0ee8bbc8a93077406585d10d76175456a83eb177a11763ad809d0eb90ece2828e1507b2051c0d7889e85d71d6c3ae838d031e1cfc01582eb08de187a14dc3190d59098e237875a83bb077406585d10d7622247c880030ce60eca0eec1dd019701cc0dc85d10d76152406c875d06da117435e86c901962b5c0c580c3120a0a6a065c07308ba1af44ed807308ba1af4364896d0372152402f89eb0d761d6c2ba85d10e7a036448989050a0a032c13146c98ba21c5a22ec5d10e7a143c0dc80730a921aec22e86c9014a062c4ce86e38e6e2762364c1b900e6152406c86bb0ba2244c6e1896b0e7a1d741b680c3192614144e346bf939614f45ae4673808e06520dcc0730d7e287435f8673037237142e886bf0ce61b2455686f1008e065437146f18ba219cc35f86ad063206e2339c6bf0ce61b8e39789da8ce71b2433981dd8d760772339c751101e016433986e30eca1afc36486f10e2600bc4fc471393b6161c06546f18fca1b22354c0e709b519ce4f686bf13d517462e8863b0d911746354863b1c6e191431d85d10d76062c06186a90de21d9c0398d7b1dca1c4c33947678d52194438ac4f9063a1d02389c6bd1dc9098e13189c68e072d6c4cf46a98ba224e456386a90c761914378ca03140a1af450346a98d761d741c380c306da036431d83bd0d5228644c389050dd3073415c866e8d5301cc35e867394b226122e8ca250c76152672b8a1688bb28546378a22881f0b24579848f105a336441d814309aa14dc574802b11fa19ca16bc2c901c2311c61e82d704c2332c24d8de5080311ac33e43bb94221dc44c282b90eca2e8c39e8645077a280c0e683bb06e6004c1a88ed51b910eee50887650d920e3e7088a0e865f1ca425d42d38c7e2afa145c1250a3909a61ec86450a0a106c20b8463065d077631d80030e4a036a0dac595181103c603286ab01e1037e56784fb01be1fbc26b418b8eb61d741c484e481b3142c54e80d882cb157c29240d983ba0e3c0c582d10dbe1ba406c8165036a276c4ee82d314b2030a0dac38f03160b44376805f036a1ccc4f441b5836a20dc285874106020e3c0c582d10dd21bb436f828b0aea036416980c31e7e149429d88ad0a32145c134812b025a38dc0b987331216250c0998a0e85a70e3c0c582d10dda03641698e3683bb11741c7818b05a21bb406c81dc836b0594285874106021cf4311845d071e062c16886e90dda1b7c06c81b5039a07764c2873312f906d63f8877b0bde19fc7318d270e91062e1c7875f01b2142c0148ab5031606d42068e36836b142c4ac8f211d022e8c207418b8ebe142c55a80d9070e38da085c2ab1d5503661c7850b0b2a1d0406c807f09020c240ee810b0b1d03662ca888901b221243af8e5f036a100206cc8890c76142c1c7854903160364015418b9e42062c1dd45498b2a1b7c36e8715005617440c08ae2871f068c017875b0b2a38da163c75d0eb60e2416841a39bea06fc78a802a82cb0b1c2a4838d05a21d6c1638549071a0e3c01582d10a16077423385c902ca2e8c0d1454995c606f42a442d3870e0b4c161875d15c60c642cd82d10b320a9435446db810a282a35cc55f1a2e24342858741098e36cc261811303f11ade39a8a02858f0b1c0178a028d530b247058d708d2702144d241bd9b7606f22fac5a50bea0b42295c5dd059220b4402814710de09842958ccb005638bc5da46258b2e24f2310cb2901ce0bd42ef862089eb18e40fd861e85e31c9c178448384063e4c6674445816e148a0bcc2a309b5030615184db09ae037c06081788547))) (q (q (ReplayFast.packedGroup 6 0x189c18b8301039a00d401687d911ee13bc2468b5e862f24543998c5711f50a7648a873311f61cd443b88ee84c70c542a6421b996a075c45842138b0e15dc00780d91205000e31885d507da000c30e8411113e06bc23384990b55061e31b88ab053a2b7209ac9bf0a7a2752044c8811381021e1c58349026a28b2036c26104b204f409a842b00cd01ae03e807f0372061a034c9ed010a27ba026c6e10bba1864131845c80970b241e64043809200846868042809301244a78089118a248a024c04901121092024c94f0426020c49b806900d6012c0368049009a2494187808712760364396895684270224491894f07c6084c0448923129e0c5c398892684270224491894f0c7a255c2b880d91276100c39f891f06020c5c043892715ae1cdc49941ef8932037e1f680de82c339a410940a180ee019a046c27b03dd015e02b8138811704e41e7832e8113253c4a980851296086c49d87690115021e0438089125e14f427484448117254c1d5895700be15c410d893b00d201ac025806d009201340508925010a252c314808b011202340b086bb01961d743ad8575076624bc29e888b0cfe1d2452e806514ea19e419a8d188767254c1d5895702c21aec3ae836d010a032c045806d00d601a402680490096141454f82930e82231c1a88301128905864a983ab0ae2086c49d806900d6012c0368049009a02844928085129618a41068d2110e621e43cd884707661cd44938939123e0c3c0b043b3811a2a7c62d892f169e24ca1d5c21b1276254c042894b041a1d443b183ab127e2a7c04f43ab80d201ac025806d00920134050892512a602144a586c50c523484439879b041a17a418681608437254c06c825b12ad03361e784ba8143253c066804b009a01a4035806d0092028446383ab0386307410d862b07e9086e025806d009a01ac0248069119e022c0468c810f3621cc4a980851296032c340870681430eac1fb83db0c6217540e1820d0116021c046894b129e2b5430e82a903c20ecc2c4892f013e0284306875101b224cc48f857112760c4c3b48b4f16c6086a1fbc0cd041a0fb41ed83f7129e24bc4a5893301160224046809f01961d4406c8571127614f42bb84e30b72210c422882916ee12941e082130cfe1da438443f7985a253a1edc3db129d0eae4a783ab005e24ea1d5c953010a252c3b48953010a252c0668059126e012c036804d00d6012403488cf075621cc43c877b108e34a449f862f0fca24cc2bb86a718550fd64a583db810a254a1d5c04b00da0134035804900d2233c37c80cb011602343848d210cfe1a043118ca3127d03364a983db019a3d6c49f40cd87ea252c06687690eca0eac4a740cd87b6253c066830106261d0c287891e819b0f6c1fa894b0c5617a42ee820d011602340b087d915ce1e6c57a880d10e630547b6870d1a4224ac1a8867f0d7617dc3a686190cea226406643f5810a253a1edc63b129d0f460748de2801f121c00743bb922a235c51f409d82fa0272062c3d3095e03121d5c95701b224ea1b9c05f11fd0d0624c8c86860b0f3c6a784be85d711e42bc85b685d317fc75c86b485af15f422842cb9dbe1d1a11ac7730f221ef400483ab02e903f63c8878b01f9082667c8e0f058507a605d84be8293006c2f282b281a30a0c0b38066818b04e439540a181420fb45938498813f316c0148e45001d018e24283d7083500a662d802880b7175c64d8697113a17fc309867a8053016c69181590052003c6d7853b1922304c174872f0732309a014c0c30c8a016c0148063008e348c0078159046a1cb43978d1b080e3d342b14063801e18343228e59177a1de42ea806280b7003c24980830146175424580c300e60dd43978bbd0c1a1012014c5d719361a5c79b85ff01a20f5c1e8808100b60aca007c0290c8a03140078f5b145500a606282cb0a0a28340f48a17131e0734512800f14560ae40a482eb10ae2fbc65f867f078200a40618ef90592027c3a684bb16ce0d8c392814704c2229c41e8208813f15a44588361013d00a64c7830d00520564165850503d2285c50681cd14020d4c60a8bb70fe62bd457388090c9a311416b409f859209645c581b9168e0d3441e85e5013e12fa175c98f141a0b2c0078a2b0fee305415e80c28293189c0e68555091e32cc0a483c1134e32fc207885701861fdc60a42cb931e0c3416542d7923a25d2165c98f141a07a44e88083005228ac0428a251ce2003c50083f5142e189c0e68ec30a1e0c6415c8bb7123a0b5c10e80c30fb22bd460a41e9818a263c0148a251cd628043f28c2d18e625d40f480a301860d4c23a880b188907a65008c1307ea39820eec3e7046505666d880851cd505260f48305039a056464a4103833a0c4c08140c5810a28aa014c02f1ce200bc50b8d231b3a192c515800f141a263c00980c3124219fc3a385650a1607745d1890d0e822edc01487250e4e17942f180c50c4a039c0a480ac856719dc33d846d086d00a66ce863b0052017406c8e8a805300a406c8d9d0c763a2a014cd9d060218ec32286230052142c06c83f7018639c449c817300e6096c48d8957001e263c50b89f3141a27444ba837305722b6c1a98475110e07343a387f3106e1a2c346853b115a298c5738279197e087433d83c703ca107430a425b8052367431d80d91ce2142c39683ba8413) (ReplayFast.packedGroup 6 0x23144e780d913fe017c21987dd12e6315441787b509d202dc39f8f91158e0c04006424d8666093412889a5041a036402f8c2d0fca10cc6118f1d1562210406c805f0fca0ff4616857308660fbc4ff42518e6a28543f2825087df18042178f81009d0cce1998e7887270e1c35243338c961944322833314e6180406588b4866718ec7a243078dda2b5c272861116a10a1e00d83ef100509f603e838b1389099e0ae818484af02cc05c84e6847327dc4ec81f98afe15dc007805f0025060e2af8167050e019c0fc84570b92060c22d84bb092237742e4818302ce019c08883650d620b1c5428bf8846f15a407b414b8ace22c42aa8db3029607c20a6c5f3078207a20a4c5671162155412b8148812322a451340898e4a12f2034c23704fa08e2027c6370dae061c6074013809e279c20d897f002603644f286c913da1da436d86c913da106c4bf82b9002603644f2876913e2013c4f38069057a0a4c0618351039a0c340488dc912ca0dbc618899680d327c400980890e960364133815f029a1d2433f89c10d9227b420d897f057227943b48069009e279c45f81cd061a05f41a9835d01861ce44cb83330ef61e6c3f885f1060e03f2199c9f1002602243a580d904ce057c02789e700d21b244f689e50ed2106c4bf82b90e9219fc0e6830d02fa0d4c0618739132e0d740a688bf101621cc5848b35154e10ac35d86c7031608ac4f440898d9227b420d897f0572004c06c89e50ed201a402789e706a2022433f81cd061a05f669e880b10e62212044c01313e2036452e8a75097227a43a3853b13ca1b244f68769174a1cd44cb82c3127215d404440698836013c37783328027004c061800f0e62265c4f883530026003c1c9817d13ca106c4bf804f13ce01a45d182b90eca25941898944802727c40be89e5001e01a400987650de105f619989f1001e1d8c027841b0c5e270435389970d5e1ab4378817d0a570b242ee852b0b521a7c10082611a491bc637c841b12fe013c4f386db93d61ad60658e1082fb05f400746af88360c344bf46ad801e0e4c061841b12fe0ae43b1804f0d5e279a353c731001d18be007862f0e62265a317c00f083618bc250872d03aa27a234cc72f001d18be007872f13a5106e7c889d30e6e2b1c4cb44179d7217fc20d841715521ad220bc5ff0836105c34c8cee8413371c231417d8e5a27a2062c89d1675027e7c880850246027a027c04f001e1cc40278997100e1a9a027c6ad018a1d7c0278397132e1cdc62d89d2818b03144cb86ad0baa18bc04e88750e6e274a062c6ad16860c042ea862f02fa027455080d9100e30844b2875d10ea24c44e98355176a082462580c3078203141a98d4b13811b2604289f08d5b316c4f4873313a51a9e4f88085153e00a2199c06913e102461a9876912fe024419942b38e8e1d240b58ba506ca297413c817f05650a9e15382328d2b020403e828c8d271b0c099468f9426370c0428a108ce70924122813280a7014c40a46478272039c61e446387b2105c20d84630f0a2b0466f463d8d761b143ae800e8c4f0f6c435868e8b230f6446e8ced0c8a2b0426188270b21048e46280851a4609a409180468c3304e417f421b8c9215a4523821a8b4f169c5fe4357891a3412032c06506ad18562ee882c8ae3159c2b8461392ce1da403946019ce6036473b40d181a21d2a2fbca3b1c5517463e785be88ab030c1ba88e308a916e626184bf116238b40a34123824609a22d5c5df17cd168e2d1862b11e9168e4c486271421164608a804685df04e417780ac872f0e341cb45898bae3cdc30245878fc61c845b8802a8b03065c23a457187aa341a2b2c5e50cf5158e0658c408a9b192410d8549904e342a287c2c900560e144e2450d8a0a289a285c0e1170e35ca280c9fd13be39042bb805f13dd0e8e1af83a282e32334323817089cf10441d543bb8db6281a11ac3f50755012602483ba805f00bc024823481fb012407e4095805e012404a4133809200bc099411b8092046a271c02f009222f21e2c049005e0f12257c049005e32b207dc049005e03ea249c02f0092292a0a2c049005e0512245c02f0092326216fc02f00920b7a243c04916f9121602487ae88eb00bc0248a5488db00bc024882088bb00bc0248c2e88a300bc0248d98889f01246ba414f805e01240a7401f805e012400f444580923182215c02f19f51096017876e801300bc0044411805e1daa203c02f009228f21fbc02f00921e721fac049005e1e62037c02f009201ba1f1c0490ee50f6e024879480a7012402943cd80921e421d9c0490f1d0eae024878c86e700bc0248aec865f1aec3ab431790de113c0a4429d93321da434989a0842719f423587448207061426d40c189f616441f6888309b6178478240378b26165c015402f805e245201ac6010c3900ce1f6863f0546290a018c63f07da13ec060402f806600dc14e88fb00621c040178903006a23dc2718212806b00d4616890a80630a7447d80310e6e23ba018c035121618ec6ce8903006223dc3d58035121600cc58c8c2311cd00c63d58035121618ec14e88fb006200cc6e2829b11d6239c017890309ce040a017c035005e242a109c4c90e5e084c1b9891a853b00d43f2890a806b1ccc47d891518b6245439988fb0e5a246c39a88ef1916239c06c890300be23fc483829d11d6)) (q (ReplayFast.packedGroup 6 0xaa050ced705fd01b612f825900da00ac213833b014105361bc840682930d1c1a783630309050616482a5055213541a3826705fd047620682c7014a1d7c37682d0803b055400e41158ebe29ac1cb4109870e0b2436e893106aa062430b40f9859e070206ec00d144d018e31885d5064a018c34b811480c7037409f83d90c6217540318cdf0a0a11a419280f91ade152408480bd0685042631883d901ba03e444f83e70212088c0b4411580c6143466f410980c6389c1ec86310baa0c9418f8be708c23d0a06ec6310baa0f6444f8c4b03661754395806387b2018c06e85b9153e289a06ec0dd091a141471940f98c62175407c832481bb18c42ea832501ba03e63508c2d144d0376394814100c6209c06e804701f2141419040f987b211a431885d50b72130c2b0841681bb018c1ec86310536141c2dc8a2680c7209c1ec84690c62227c0ec8bff175a1ca42ea83250962037403180f9017e3b6c34d8397068903e625a814700ea059c3a583fd144d03761ec86a30e2202fc2cf40638962209c1ec86310baa0c94031857f0d56011c06e8d6c80c712c4413863107b217540318417008e04543bc8a2680c718c441385d5064a289c06c88dd00c60c7408a81130212047434d40638962209c1ec84690c62227c0ec8bff175a123424781470baa0c9437a8f8d05d203e403a8063022215720a0c6310baa05041ec84690c62227c0fd81d8827f176c40e40fd828e12ec25e83d5017a019a037c06f0701036e30888a88153002c4d1401d885616fa005c0a90a0a1d0400e800b063902a607e899304b626644d280851342036c04187690c8a1cf427c80a9027d03f64cd801d00160c2c06d89771326257412d80830f423c8c0e685c681b71f9412d80a901b62ef402f80fd027f2664005895d0f422c6a07ecc2d132500764628993003a265412d80a901b62664005895d1ad618bc3d0401d8fca2314005895d1326020c12d89990f42036c58d8f910151002e00e85090da61cf44bb80db0c9632444cd80fd134a0af400540fd93421ad44cf400b803a14240058c73133a32444cd86d312ee073439e864b1342096c31189910e06248460a817f0cfe1fcc3a382b314c60524392814c81b7096c14e401d8d960074648899a803b269406d86a5010a268418d89770572096c14e8301039a18ac00e899106a605f433f8104803b264c4d2808513420c6c4bb862b039a036c352825b0f420ae414e8301133203d44578c73133a007407e85f31622215442b8ad3132a2af43d38871031612b411086bb017201043828c670f121a341d940fd8c56073415c83c7079203f43ec8809044201043c3878b0822190405987f30fea298c21f83cd02a6066c1af879681fb0f241e38ad3114a10fc12b401d8c5607340f2864d0fb22b4c57a801d0bdd036e4c986a5132e096c3d089a5010a268418d897705720a74180899901ea22bc4d3849d0052266c0e6862b0a4e08341918641027e0d741af82dd01b6128c1e483ab01fa1edc3ec87df0f9a211c28c82d70261036e4d280850636096c14e83010d4a269c014899b134225dc15c81cd0a4e083409f83510ca218ac2f98997134e264c12d849d0f42266442688550f922af47388519174204944ca88350932036a09fc9a5010a00a409f420d863625dc180820d1349149e4c885270cdd1a96041862f092a036a328c9a1133e158c708462f80be2ef2106c751010a268473887f315ce18ec531820d0c5e00a44cd8d290c9a1cbc4cf81e119062652317c751185a39c204cc5190a2e0264211841f095d1886316809c8be31194027c46f009d08de11b8add0be23df43af8d731c9908de458827f046e184431083970a5f14bc5354621846e3a04310802b031e2dfc29046218dbe1c6c31b85208c2336845f845c599822f742e285c90c220e1c719433587160e2401586dd0d2229ac2358679066a1d2230bce0f165e0bfa2e4c459173a00ac2728a9a8b8b2f7466085c90b8a1482308c5c919822f742f8c9a30ebe37fc272881a8b9333045ee8f7d0b92116453745c999822f747268b7f15ba11bc1cb8465009d11be5bf86d715ba13d423783968b8b2b7436b81bf16fe086407f828d049f0fb4127459389e6164a010c021004a08822c9c3ed0c6e2c9c2a584990d5116462c889391c6d16464e380f50472280c5088d7b18ae26142d183010b22202c43985930d762d940c58e068b270ae450a80d900be38445078bc10cfe1d2452e8351174a0e840c5886d18e916464c28a03039a232c3bd879b0fe217c42658c6b01f908e654f89c7047232444b5423998b603644fb805f13d214f411c8b1a8aff291c05f85b88a87107c2a18516834f069c131849883af075c65a45778056164c2c745739bda139210fc6eb0dda37bc1cb802b176a185c24c8d67043e137a204c39707df10241f984990c42137a1acc96b0e66258a199c423083e0914273425b801a036412d800e83ab1cb4007400d866613e4006877106b100360068a2b1dd20ccc1fe81d507dd159e65f84a31149116e1e48d1288af11441d5442f853e00aa20dc3f5103d06560238195125a2d3431d85c487fb30b41f7c00d1d150d660068eea8667003472342518a0a1642006c00d01b227fc02f825112e60ccc27c850507fa10cc58d89ce86670ccc39e425186661c5a126c2a106b10036199824d131a) (ReplayFast.packedGroup 6 0x14143228462802300640088e3700520064008800b00a2005430086b90e6a1a3a00ac07d002a032c7c880190022002c03987350772283a03ecc5b0032004435b800a80a3096c7c880110e2a01cc00c8011085a1da40088019001601f439a8590803330b4008800b0032096c03e80510b4a15d406484031172003404280a30022002c07580130a7a1cdc1cc40c9802231cc18e8c1a8033004400580190d4d0196648831d16850066008800b00a23d8a00ac25b001a006403e818b002a21b43af401980ca006405180110016032407c86e3187e12e2064c01100ef1cd4005406580320b2c06480650fd220cc03b801101b21cac24c80f9045638da07cc0111779036606c88330596057c3f48669069601f400ac6e70029036641980650fd201dc00880a50eba1d6c19f8401002901f6007801100f901de3938076814b003c03ec7310015019603287e9106620d40af82ca80cb00640518261062e1d1a025c259068e0d2c39382331d6a293c1da8102802b0e2c1c48014805302140064019857a0032008c029002200642078555001900660088059001900460068019070e00444728029057a0292008c019070e00a4164804b01f201943ae82c311620af4239818906c232ac00880a480cb00a407c81470096006406c806500fa0e1c16486d10e72057c0c282ff0542081c52f826481f3012c01482c90296003203ec16b06d5012e00c800d070e0364014875d05860b4415e83070dd624c41aa8bb51c1d00660148dc5001a021413d80f90052006402580cb00fa1a64427407d801a00a4164807d0b5200642ef80f90096051c12d84ef01ce2a1c26d8e0f19b50066006807d01f200a416480851b8a14140ed80cd00320d8434f8259051217dc16240f9801a00a4164807d0b52175409188dd0a0a1914104407d801a00a4164814b00fa29b4246806304a101f6014800d01f23bf42f0804b00fa021431d8471072a0e0c48781551d9503e60148dc500fa00a4164800d029609ec07c81d5140605044c240f981f22d9c5f681de828300340428a1101960e3a07cc5e501f104f62f282610cf603e434f81de80fb00a4164820103761cac2468bb680b7003404285a30776280c31489828053003402d807d010a096c0d482cf01460b2409e8b411e8e251c0a48085059e00a209ec05b00fa04f40528bb6827b01f402d825b01460b2409e814102930e1c3ae82c3031224c20a0c2c7001d04f605188da80fb016c0b8807d0366070203ec2cf0146016c10981710282081c09e807d05923084023823102921cac1c28bab0056119c20a83b111860b2a0a0c383028108c633285e3059e04f4610804700b6096c71d86bb0146084c0b8807d010a004c103814906da0e141c38bab0056003c13d8c1308ce1d5c20a888f112a0f0446188290f061d34582835107220ab20a4c2c902920bfa109cb6f19b105260518141059e04f4610804702e2016c04282c90476052477983490ce236cc39580a709a208c41618ec082e304f4051805b04b6004c026800f04f6304c611872f0fb6275415989be827b18ec09e85e30bca1c94167825b014624e4165853b178a05c4109805b04b6028c1c382ed001e09ec60987410e5e234c1cc89be84270b2c12d80a3059e04f439285e50bc624e45e2817100b60b240a4867103831d745db417185960b24056815f106628b42b68337067a29d417f86790282081a09ec2cf0146016c164872b16de04f4165817103670e1c5db417185920bfc6ac82071066097c24f413d8146016c5b7808504b6029c1db83b102e204f418c873b1b8e314c20982cb00fe0e6a0b8c0a300b62dbc05383851272314a09ec2cf01460b240a48dd904be081a03ec25b014605c202dc2cf014601f409e864500b504f609e8051014904f604f807d84b6021416780a30026074c03e81a9014a003c13d829f1e8d01f627c81d304b6021416780a3036607044168be50bc613f4073855307d2084c03e8385027a0be2109c25b002a29e42d641c1810a070424c82610416332c18b814105a21bda0d9c69f0fd2077c16e87250932125c13080f916b2332c36882f507d213740d9821285bb1fa441982c9105a2f9403bc5e30cda01dc1a642cf801a096c06488f101460b4416582ce85a30b2c05242cf801e1ddc007801304f60a7e396829e858f09ec12d80130942308c0e98c130e5e1f6c4ea82b3826a2c6a0e9c63b10ee074a14fc00d010a032c12d89f7141e15ec29e8b1b12d6183412d89f70a7a2c6c4b5800d010a28445018e111eed09ee12d81588033029402c82c9053e22c42b4814b06c216a43a485e704f60d340358018853f021461882c90e8e2ce45d9829e814b0214052404b809614aa14fc505185a130c14ec0751a9e179c2d4429b88ea0c0c1d38f2506ba08d213ec00f1451099e211841f09cd033645880cc84af1b0c7c4420b8bca082a05ac35f016a35f406b4223859220b452f85e10bbe0a7c0738ddb05fd045e07082c9189e137c1f8860f188e0bfc5da811705de04f446c420d8baa2dfc3108adc83eb1b5419a875c83cb153c78241d78a0e03320d2c3f30349070624c82611079052e2b4814a836711cc76085ac8313062413e4013802627ba07ec4f30b1d03360a380cd01f905fe32481d682fb1c940a381f5073d05a60e6864c82ab0b240dc8267069d054e155818f08e6)))) (q (q (q (ReplayFast.packedGroup 6 0x321c060400d841600320eac6eb03a904761c3811c8463144c2d8422f8a2616b2116c5130ad9005e28980168457144c5b742298a2610ea112c513086d004e29b8012843f14c400942158a66004a0a1c1430025084e2ad80128413155400942078ab2004a100c5a1002507e62c6801283ef167400941f5886a004a0f4c495002500be24780128047008c017409980460262010c021090d060e0c18d16818300c406041df89220c120edc13903ed0756040828683a7051c0f44027804e0f12012c025095d07060138492823b300408e41b9859206e20ddc6d9042906661548198836718fc29641b18c620c7a072c59301c9054e18a815280db098403641a98bc208b20c0c1811bb9054e07082630932054a034c0450c7e01a20a9c1fb1b9e0bf4393813907e237a40a984de832b14e4009406983f60b34169806911a22f0a0c8c63903f6388c3ba872703ed062e39385e10406177c07382fe800300045344189800217120c2c001046d0246000809082ef00042884173800214020b8c0010a150126000804882bf00046634159800229820aac0011d25053e0008bdc829700041bd4149800233020a0c0011c6904d60008e98824700047444121800239ea08fc0011cf90416000832c820700044944101800238ca07cc0011c9903d60008db681df00040bb40cf80022402065c00114b5030e0008320814b00044c5409f8002235a042c0011435020e00089de80fb000451740798002273203bc00112e101960008a0880bf0004329405b800228c202cc0010a4101461f483e5072e1862026c00113f900a60008a270d221d24652869103ea1b5402f816b06ca09fc13c852f1ac2178c51c8d84802b000450940118bb20ec4302400f844a08bc047400d8cee01b433a400b8002235c4dc8a1b025e04ac1334001809a000407a800e8003013401480150022030c000825b00e6002c1b7800d118a1012026c0010109003e00a89630fba003600a8001177a003c616800c801f013401480110186000412d80731dc226146e18c350472390a006c015000238dc006800100ca003c02f8015000200a412d801100a208ac23e401580220004005802900fa030c7c88015185a0dbc1818c5b00e61da40268a030dd22612026c00100ed00567c8800f09f20004005802900fa1f943a0831d00e61cd43b48590801f0294000c0290022030c000800d009a016427c8771002a003c04f812100e5005600a84a1009a020c00680010052096c0088c5b14e60ffa02cc0150052096c250804d0106004c03e80011916184c700882f0fee004406184f90ee2316c1de8338809b000400a84a103a500560008015009a074c4e3404d80020134075804d00b2005403e825b0022030c6e1823906a630c44b5819d061e23143f38af70b15013600a825b0022003c0ac804d1daa30c4014825b0022393c40587f1118a011c134858a809b00040148079009901660148072809b37140ca4015805201f4039876900521cb413e8ac700e6005461883bd00990056014872d04fa2b1c039800109f20052026c00109f2017c00986090052096c00880c3091a169c6188397008e09a4006805b0c7a29cc0b98cc50a4a14ec2b4830502720a7425f83c100b225a44c18a0506a6013440588090fe21f3416c82db160e026202cc0590bda213442b814f0fee30544c340598d0204044c3404d86a60fe200ac73d0c8a29cc0658e54800324e4000802900fa096c00a86010d1e1ccc7bf4015802a0004563825b1c7600440618083002601f41de8f1b0a7a03bc0fc8b1b06b1000631d8c230002004c02f800d00b20e947ad80ce8003144c31d801101860054014807d04b6308c71d80010a7614f421981350a82272c5a088b7182e25841a9819d00721cbc13e8229009a1d1c4bd8ecf0196272433f82b9101617440c887f1099610aa000c01504b6308c71d85130c7600a403e8011018600044e58b41137e305c4b08353033a1cbc2dd827d109608a47aa40019846005412d8e3b0022030c31d802900fa2b1c1de86bf01de1da400040ef92c602dc1a98c8c8003004412d8e3b00fa00a435f807d03f2004406183bd000200a41a98b1b15c2256c15c80ef101620dc42184550a5231b428c8b4f04fa0dc4194804d085625b434281cb0f8503be1a988290fe2129419c8c3b05b100566e28c3101f230b400a87331309005607c8047185a00a400a835900e601f400880c306a603bc40587f10e66162a07cc047185a00a403e80110186258c4be89dd06a603bc40580150fe230544eb40cf8022003c03e80c30d32258c4be80cf13ad03be3b48c4481b3017c00940c983361602051c65f0ce6197203ec25b01de275434c825b002203bc4ea807d13f2043c064407d8052096c051898113f60044061805f01de27541a980d900fa03d418e831314b227d454f8645138629c41e080c90baa312c5b7875881df096c01489fb01b201f4051898101ea0044061831d01de27dc396827d14e627e452c8c5b13e903be051807d01ea096c4c0802913f6004406180ef001e33c440587f1182a047c006812313e903be06c80a300fa03d418e80eb8ae6087c204876081b3096c39f8c5713aa18ec064c73313ed028e7c88ac704b603ba042c737001501f612d896700fa31cc4fb407d84b6259c30489390859014612d8011020900660d88276802b) (ReplayFast.packedGroup 6 0x4e40f081db0c16216c42e82b915622bd43e687a7095a31ac04c821c841f013406c80790a7a01dc0aa84a51562210407ac04d03122d2a06bc1e5002a1cd402c819104fa0364042820300e61a1434180f9009a01e429e809f0aea15f42bc8189021201dc0aa819d094a02d6412882f15621ed43fb88410b82216437f80b501ea0d7c57d40b582aa01dc26280850d7a01343d180b5102e1e8c10a8077033a131406c80790a7a2c641878b4901ae148c0038043041e0f7c305421580ee02dc03c410989f60384084849b03fa1bcc1cb876082a318a405240538a2e146421183cb02a2014a101c19104fa0004032820301ba3d740c28a4c840707940c8827d01b2000403280dd1eba29340b5822d01f204de2e48ba4824f094409b403b8baa18cc093840b03f628cc2ff86eb075a2a141cb813900760bfa01ac155006a01f20f2c00100ca19fc0b080dc8323050c00080650c62000403281430cfe06420ddc91117ea2c9c2698bb4834b07ec3d441918baa3d5c06e41278bb62e7a08bc5d907a617fa08ac48d189903fe21e80ff0881042624c8c4f09b212dc0f240358baa18c40f78cc907da00d2081c1e917e903fe11e8db3068d03d634286830755025608a81091ab5000607a81210bd20004250808501ea093407f811f012a05640aa4095823e013429e827d0af61a2404f8103104a2ac43e987c91082145c32b842103121d5c1be8094820714f425481350c6e08ec05b807681ff03d408f80ff023203d4081836d03d2049c0a541038bd2093400081e901ba03fc08c80f5009a19fc081880b108606240c8853b022e01dc5958bea832b0b2445083830406030c17b4117826a07a408b802b0706049a0c8c04d02b201dc5a5857518aa1c3c03d4159837604d2081c1e9018e20a43f880c100ee02dc1878b490bd612aa063c4a102aa030631b80c080f7013403b807b018e2c6207fc5e90002021407a827d049a03743448687009a03fc2ba81730af616142c1812106ea040c3f88129834a04d2081c1e9010a027c3ff886302520cac081835b08ad04a60f4832309420134042809f0492092c2038445076602e41ad8105024a04a410a81950092081c1d484391e560fcc0ac81911919040e1988663024a10740ca40ff810a17a406e824d01ea000407f8102805708040fb802a82bb14f43be8b4a81ff057409a827d0cfe047c1ba80ff0a7608d43f681a4846b2aac53b40ff809a06ec03b8c55104a2aac07f41db86020c44623807682bb09f41ba865902ba04d20ddc6370475057608f827d02ba069602681891926305403b8153014905763f687d303121d5a081c0f5024103fe5b5832a800317a406e807901ea093433f800101fe040c09041438e5a0052081c27d041200bc081801302b612ec0ae8215028613c4666415d84fa11ac0ae8721051a00ac27884cf099a0504241820309ea0bc406182fa82bb080408f4013843e3acc009415b97622dcc0ad8214820709f408c837504121d341a8802f098212f40ae8013024a047c2788077061e040a0aecbb11d7e0854603815d172103fe104874d01fe36ca0cbc5e10bbe02ea0c7c12305b5050e3978082824f20b411185e10316177c0fb81430a1d03fe13e872f0ae2020a000c1890bd201e407a827d049a01342bd80ff02320004093837d0eae22543c1827d06fa047c0908135031e01fc1f981a510be029403b82b11a21049e03c80ff023203d4093845f031f047c0908135091a20b408685df0bc2062c2174127800201e407a8127024105b60cd81970469049e2f480dd01fe046402680f504fa0624042824d0d121a1c340867f02da06ec093814b031e047a093c04d033609f42bd81890eae223444987cd108e16f420d804d04fa15ec0938518837719fc0b6857b013e0ecc203837f0eae224c423846c82db15ec04f853b0a821d341d98351080e05b41bf81970e421d5c0c88810800303d413e800100f203fc08c81bb00f106461808123061a064405241bb823e04d40c7c48d0237379c41640ff809a03d413e857b031202143448687013e0dd407f888d0eae1b3436786590cae076c19583310236063a07fc0f504fa0dd404287cb01fe196c1a9832a81ff03d413e804d0af6027c04286870d1206ec43087cd064617a412686630a3e0c9c07f41bb8f9a15ec36686cf0cae093c2a081ba849f1b3436786570a3604b4095823483b720043e38cd50377147c1d9818f825a101a07fc27d02320dd40c486890d0e1a042f4804d013e1cbc04180ff0a820f6c1d587eb031e2bd43e58c1506563a3405282490cb2092c15d875708ba22541d48121026a1e0c0ed83010741063e13e811906ea06240268809111a238c0a0875700ee0484628845110be05b41f9822e81ff0dd407f888d0eae196432b832b057e145a07fc7cb0f9a0dcc19540f58bd2093407f86d701ea020c11b805881ff19fc3ae81bf01fe063c07c40ff846e116402c80ff049d03d62f4824d0dae03d20c7cb7f15ba1a540c781bb005509461cb86eb0ae60fba126c08500e61a0403241378ae634dc3b08c29026e00aa0b0c6310baa0582102c24d040a19dc33e801b0d3a11ac112423b87da2c9c1a0423981b2169c2b884ed072e03343b0869f09ca304412982250bc619da11bc1151efa13920d2c63903f606920c1c503005e038a02ec18300b9082e3b28eec8183)) (q (ReplayFast.packedGroup 6 0x4c025811906a600bc026801d15ba2dfc36b88a9037e0db40c28beb0e8e01dc5918357011a17c4146401d805e004c02581190016202442087d900ca01cc05e80bb003a1fcc3f687c9004e1b842ee813b019e00e40528c350c9a0db40f08e2510a23bfc1aa80570e520bfa01cc1fb0071033e30481cd014a03bc01c402790ca0194039808514b2009c052401d82320d4c03980c301760072061c3711a5d0076032835305b2073c60a80a505b605cc039804d18da027c02f8077019e067400e40bd805e01340258119001620241a980a906de23a45f58077014a028e018810080171824009804b023201940178af50f9a218460a80a5001602ec077846f004e00e605d86e10bba04ec428817d00ad009e06c8083009a05cc66a809f0002021402f81b306d201dc333803906aa2f34051400b80260194025811906a62bd416c81c9039e3054052802f004e002c039402796fe1b5c31a808c80171f2c009804b02320d4c06c80a906de0cac082802f009a01940878119025604bc0968861013e0004042800b0492034421586c1080e009c1d9853f089102ee24681270ae6094409c876107e237bc26f408d95ba2dfc10c8a648097004c025848d028e023407c86e107260402046c04b091a03e4025848d005e004c10b808501b601cc0328147011a0fac43e8101176a0634161408d82022ca459386bb0c7e3844052404b802602342b884ed0b4e02ec6d9887d17ca0334030869f009502ee2b88db30b4e13b406d80d9027e08a40c88233079e0f9415340998592049a046c01301060234399808a811b00bc00980f901b601cc0328609042e023408082c9105a0e1c2f085df138a3b5c17f8c330cce078407780c302ee07342838b5f0fb21932047c5bb0b6e0bac23d816c811b02340ee8a5e811b085c06c808d0c2a1b842ee885116020812046ca5f1c4a08cc05e843110f9022e1808123061a03bc047401384fa0234045802f00ca04640268375023e004c2bd8099111e22543f88783182a238c0528077034e04d204cc1410eae048435d80ba8027047c276808b0412004c0a08099024102ee551892d07da321c6f380e916522c0411780e7008e246204cca5f027207d405e408b81160236246811e811709f408f87310e5a02a408d80148103108c210804880af336402b872a807f20b42f0882d0446177c1c1838501ce377c26f402f8abe079401782991a2e04743858747081a2e9403386b302ce13fc1ec85b8805f047c017803e80d7060c281855f0a6a12242e981a1033e03dc118874f010211cc0e940698abe13fc0ad403f83ca047c01f848d190e048201fc11f091a17ec08f877f03ca13ac24686251806157c25d83c1015e00fc034857504fa01cc032807702320c3c1a9837505b61fcc3f68af514c61f4c404875707421bec37e85ec80d303b426b403f891a00fa02fc31500d100fe2af84ff09760f3c1ea86430bf6022c6d9874d007e0af405f80bb032e038c09f808d00d60a14140848103f2087c2e580990226044420c81f300bd00fe25d83cf07aa00fc66680e283e311346d941b98baa20b20cbc197105902363a6808d037107962af81351a2e1d1c0ed81e501ee058c27f8d4683b71234275859503b5079609a855f0e8e1c2c68b80d909fe033402e84c30112006c1ec83d514a6086403386b3044a058c2e6859b088e0bca0adc4891a76174c0b1874a81c736cc119813f1a8a1d3201fcccd007e059c1b08075019900fe01f883500c20332017c48d09d6038a009c02f002612f2035c25503e201ac00b4013805e004c0ad84ba83b73cf426c41918b4e32ac43e84e51c3a3c7a048cd170122053a055c0ab138905361bb814c827f1acc03388b1097a059c3a640d18caa000404f865d0666197a05ec3cf0b5501c62ea8b60808b0114324807080ff17543f1401987b2192406e821b0a92006425986030d56034200cc0dd0436152409f85d9017a291c3a340018002064412680dd0cfe058407c4001800200640ed808100fe1204279830901c215da0edc0190002076c00080190322075c12681e50baa2a020f2c019032200040eb856f003200040eb8191049a332409041db83ae09f41f6814283af0e5c57141d389121c7c38c827f0c9e0b02072c0e5023d06460c8801900020a6408f41918032000414c8593024105fe00d85df07e212641df41718baa18b42c3415d89122db204cc3b519d5006633f8019049a03740b080588033000402c81351c320402000c67f000201940c8827d03ca037404c801900b1045e39a801480330f6406b864902fe04fc10d854d0966045c303874d03ae33343938ec503fe19ac1c38019069d035e07c83d9091a13b4702890901ae030c0ef864681af13b442f83e503a502d60b88c50813300040c8827d01b202140f28015040601cc342868301f2013403c853d013e016439a8099004a01dc0aa818901ae06742be8579042a02d425440d7809a01e429e809f031203d40ae88410f9a014a012c04d01b214f4042801500e61af427d80e1021215d4272817103fa0e3405284990c52136c1ee83e500a2025c09c81e103b6182c42d885d05722bd43e687a718d6145c10e8423004902660f28059032209f406c8085002a080c03980f9009a01e429e80d7041e042407084fb01b21af4272817103fa0e3405284990c52136c1ee83e500a2) (ReplayFast.packedGroup 6 0x16dc23b804f00262dfc080818709c900fe06c8575009a14f455887cd094a12a428c83c1015e049431b88310e4a1c9c2f085df018202b434a828d031a396c2328d8d17c610541138e208043036402680790a7a0624032803f0f5a1f64404884110e20184075808302e62b846b5802100ee017c0bb4021809a01cc29e818905d60b5c04f808302e635ac5a785bb00ee11ec064805f014a07341108021043a01041fa828f0f120d741d9406180e6036402680790a7a062403480610c4605dc08080cb00620a8c03b807b0aea03d2034c0b906be3232030c0a9009a01cc06c80790a7a0bac16b860900ca1d4408080690caa1b84030847b0d16319c386829101f5018604f829b033a01dc030803103c205a40524069813e0004042855704ae11d414d83f5033a008403b8031014900fe039860901b2013429e818900ca027c5588af500ba116c7008ca9094a01dc00f83c7007e0b8402f80a502ee305415c844f02321e243d2881901320104041817304421f5c3ef8701108e0b5c17580d307c2132201fc065003e2bd456980a9007e070403485ef014605da034c67f00021b842ee8677047a06b40f081e30c3618fc052402b802600ac033c01901f2004c20680190532068c790859509ee075c23380fc805700ac02c403f839e0d74079402b802606f42fa8219020216546b1810b0b5d009e41487928033068c0de86eb072d004e00c8027001600ac3508013006a0482009c121004e01340058079007e14f40a4827d0af6006401586a1026a2c6c03b8ce10c5a29240e183c1094a2ac442085b708ee1cbc041807f02a60294186801302320b2408681ba807f00640158135024200fc08f40638a8e064a01fc1e9020605c409c820101d22b62015c027009a002c03c802b0a7a09f42bd80190292050c08f8b1b02b201da015c02b024100de0d380a48057002c03c8019004e00ac03e81e9018d00ae00c8027001601e413e804d0282047c0f480370f5a202464381e9009a01dc03d88e303ee00ac08c810d0316065201bc06500f22ac457a80c11e1601dc18780b715b62d240528145035211fc2ef80968033048400c80370c623d6a01bc03f00c622343e6888f0fe21e6c4148065001601e40398027009a006413e80370a7a380428b811f00ee1074019803102ee029415c8731039a3054054821d02320d040f0813c806f018c44787f100ca002c03c80270032047c01b827d02320dd4094403f804e013413e857b02e607a40358063112a1e0c44687cb111e1fc40328609001601e400c86550292019c01b83a3023200fc1a98e8d031e09bc16c832b016605ba031c01900c601cc013827d0292002c034875715be0db40a5811900f2013408f80370a7a2c6c03b80e1176a0d02034c019004e09f40a4800b00d201ae013804d04fa15ec00c8375006e0462034c04d0af605cc0f48079028200dc01f406780660052031c27d0ea601cc13e86c5002a1aec3aa8027029209f439880a9001601e4026811f00c614f458d807707da2ca41a04063801601e4013804d0032052401b81e9007f00fc08c40478d2e1d1c547816b0bae19dc33a827914ea019a01bc2cb0426081c6d98a2c80330064090402f95920eac2a38ce4803300bc013827d0ac6000403981490e5e04d40418019014a0ae403187050e12188c23b823b006e011c0d8813880c721ec3c18cf102320b2401b402f804e09f40428563001601e4039804d013e0524032802f111e22445bb8f95014a047c018848500ed00be039800b00f2009c0a4804d04fa158c3978135010600bc08c837515be15ec0f4803f990e324c03b402f84fa1cbc0418135005e0fb431f81a9054611fc0fd85df0c3e00fc0738d950706199a013c121004e04d417080e480bb151478440578cf6089414183ae804f009c08f8135024213cc318854b027200da00bc5d71b660d8c1eb80f1002e3bca01bc63107da2c9c4884027804e047c09a812100ae0174372803680c30fb4653405d80ae0f442d740578bba0fb45948ccf093200dc521403d839a159a019c30f02460c3403b805f0149009e013811f09e6021413e807300ca046452c80a50282048423f83ed035218fc2ef80e702f1009e13e811f0242009c017c073010a019410580a4804f0fb42798033035218fc2cb80370a9605e452082331dae039c1528dab069d006e03880f080331754319840b007a0aac0d2400b8016009c15e8293174a006406c8029029e157c385836502ce058c27f85cd019a02242cc859b0036097411284470cf9009e00581890032157c68b870b09fe076c02e84c307b2131c0b283650912058c2e940198016057c0a48c01091201a42af84ff00d604541ab85d3017e041c04880f717222a5c1fd87228017002c031801500321cd406b80a880270dd41a982d91b921fb415787d3065e1c72005c0130016009c017804b846e03e2017c0270016004c017830d061e029403b80b501f100be0058027002600bc07c848d19b213b411c886d127a111a01cc12d1e5900be039800b00b6009c03280150026012c08c835301b200bc026809f0002021449086bd014a03e424680b500ee06742b884ed117604fc15b806103be04e404985e7035601d425f83c10bda213442b8a7d0fee2fdc58380b104cd009e02c800b8026002c00ec123061a0c3c052807708de017a005c00b1012))) (q (q (ReplayFast.packedGroup 6 0x14f40a78073013e00740008085000e04641a9802300120adc122802f10122104438801b074e0bac64680c30742067420380b306da01dc01884250073071c70182d88063036404280010752108c09c866110c61fc4265803108520292017c245056e0d4c55887cb10c209d4654832b038e0dc4040866080470b5c01c8aab107d0026009800702320d4c042800101b2002c03c80050032013429e814f00e6027c00e80091012210400d8c8d018602dc04780770aea05cc075810880370c3418780a500ee10a401f400981b2013429e809f15621f34430805d195200241b8813317ee145c00a80eb02e5001e00980d9010a002c03c80050032013429e814f05c201cc00e85e90ea20c8c16483870036008c404884110e20b5c175802f000e0adc1d383a1033a01bc14b8077047e021400080310cbe10a443180a50fe2132a017c3870592022c1878609006201da003c0070356002c00980d900f201cc0028019009a00740a7802310e214f42f4801b070e0b2464680b700ee00c404c81b9005e085c1d880aa80630214000801501f205ec6bf80a4805f004c1c3801d0baa10a43188550800f002c00980d900f201cc0028019009a0c8c00e814f004621c442082d70a7a0bac2f4801b00620e1c1648085013e00bc00380b319523234412882f011629f43fb86bd01fe0b7a018c0d9010a0004026853d0336017405c8ac9104a20bc0b98a7d02ae03ac28a8bf7002900be04280010a7a027c02340238bd201e406c8ab11c0201dc0118af5070e0b2426580a5085235fc07c402381b214f455884a9094a017443087cd070e0b2419180850002027c011802f0afa150c029402f81b200bc11e8247069e04cc145401b81b20214000853d013e0d441af835d0e721b44092823d0036210416b802f10c6219c43488290f8e32a425284a90082147401882d501d604cc3df81ed002900c6133851d15121982017c65f0d26198200dc0d90f9a218428c85751ba2197a00cc013001601e400e89510032068c1a880f90b2a2b8c27b81d700ee0604233830f016e173c29d8c8c800b001402c801f0201001600980d9001601e40548123007614f403480730ed216cc04f8085000a04641a9836f191a31c40598077001220244208c6d11d2030c1d082eb014a0fd415b802f02e600c402c400986a614f455887cb0f9a00e41958245049609241b985790915001604280010026036400580790152048c01d853d00d201cc3b4809f003a0c8c02c8101000a323405b80b300ee006c3fc8809108221c416b82eb00960adc1d0837705c605341fb8af1009e108c00481c704861f043e1404f82ea20dc41c87f110ca03cc13586608097013c0d581ee803702a40058079003a2ac457a804b00350016005801301b2007403c8073024600ec08080590ed214f41ae801b0ff22024420887105ae01cc3b480d90a7a0bac1ae80a906461cdc0808059000201a404f804f0356244411981d510fa001423d85c10b6e0e742ba8bcd0e110016002876907660a6c3d2814d080e067406a81eb05c9013e04280010a7a01a404f804f008f099c023805708f60f0c63f88290f89015e1d983e3080e1ef436181310cba2a2428e404f810a000429e8069013e17a46548825105e29f43e487f70c82013c20f8a670cb9013e3b483b307b60f8c23a829b029a101c3e887bd0d86095c0e88709042216d404d82e4808f02140008769013e002402483cd056a1b0c23d8708803700742ea8323010a004c06c800b00f2048c034809f156212941e080230356244411981d502fe08a4355801a80472ac425484a519521f340238c7f0045012e25280f309960f040e18d8f0149011e55887cd195212a400482670f7605d2020c53d095216cc04f817300c6014a01dc0590026013400e895102c2291c02a8163036a0402014c01d002629347ae816b005203640058299046e08b404a8ba48023007464d889b0bae1a5c00982c9070e1cac008803b16b207c4437403b814e0bfc2fc8d5880671a5c2eb80470e8e2554373827900ad00ae00e80130d2e1b8401d8ce6803f007400986e119910076009800b005600740aa807d003e08dc02c80c10e4a170a00fc04d00f201f40aa84e103120194039801f002a016c01987d910e201640d380e1014a0c340e682b9043a00840f08051007b114c43684dc8067005403c807d02aa2b4c02c81a7007a029200fc07309d20194075803300620fb405480a502ee073415c801f0fb22024438821d04422c240f081e7008221443c3800107ea11e4553401f839a1ee200ec013003e0074025805880870c3418780a5007e01da00fc01f061e01dc18680a50056007402c803f834e03e200fc00b00260364032802b009a007402d805900f214f400f87d91012210407c8069009a01cc06c853d03120bac16b8015009e027c23a8043007e0f3403b878b0082069c05281cd0441013e34583c914ae116a021c43f039e0d745bd403f8a7a067405b802d0a4609c40e680428043000414a8084803f004c00580d900ca00ac026801d00e6016c02c801500f214f45698ab115ea10fc02e8ca9094a138c00f81c10cfe000416c81ab06a20d4c08c82c9070e1ce4368808700da08f42238675035a178c0f080a0803b004c00e801301b200ac026800b00f214f40c4802115ba1b5c5bf81bf0aea2c6c03b803f1082) (ReplayFast.packedGroup 4 0x1540b185cd0c620272002c4430039000600e801301b2002c0008a4d1eba05ac002822d174a08342e480f8800b0004014801d1eba2934456828319c20162000c00b00f200742f4801300e6001400c814f000200ac00380090fb220244208871001a0044139826d00860adc02680d90a7a0bac08c802306a6005464680c3074200b416c80b306da01dc3f6800f038a00fc052401180e6002c009801d0bd2001400c80010056053c0268007001220244208871001a036403c87d90232005402182b70a7a0bac0118353191a030c1d080b701660db403b800f048200e2007c2b700920ea409c8733010603846bf82ff014a05440f081cb0439003606c8079009a04640068655029e01cc04f800f0c4e11ec5a78a730105003e03c804d023200340a7801500e6010c026853d00460d4c04f8c8d018602dc215808f00ee0d9c01b8172801b0d4c29e819b00ba02e409580268013004c0028019009a0004003811906a6036400e8697001601e429e8ab115ea1f342528e01078201dc2c4889b083a112c0e1851705b205cc18680450149001e00e85d70d2e004c164838717ae001c1b182e70026007434b85d7000e0e1c1648bd7094e00ac00880d90016003c062801703b2359c115400785921ce404384470019000600980d9001601e40028019009a)) (q (ReplayFast.packedGroup 3 0x4c0018a4d1eba05ac00080d9001601f409b822c80070004270801d002603640058003000e055403e80eb01c2069c00486970bae0012004c0730002002c003815500fa000c03c81a7014a0ae400980eb002a05440a780d9010a04240108575004a21c43e68542800f004c0338002800b00f41f2805107d235640db81af0aca226c22682248007000400e8013001602a4002807d0006007c08b400380b201f40aa84e10baa00d41f6800301be07bc3188cc90c3a17f43948c050dd606642b54005803a004c06c8951000a2e940198005000e004c0808ae31ac608644ac4007803a004c4a8800109c217540de8161148e) (ReplayFast.packedGroup 0 0x1ba00740018a4d1eba1a840b5800118022e440ae4001803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h32 h59 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z939,Z4146,Z939,Z939⟩,(R u100 Z1831 100),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3861,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),(R u100 Z2042 100),Z2754⟩,⟨⟨Z551,Z3962,Z551,Z551⟩,Z1375,Z2261,Z2874⟩,⟨⟨(R u71 Z720 71),Z4040,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1560,Z2389,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3690,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,(R Z4162 u60 60),Z977,Z977⟩,Z1866,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3900,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),Z2117,Z2790⟩,⟨⟨Z578,Z3980,Z578,Z578⟩,(R (R Z1427 u90 90) u96 96),Z2303,(R Z2910 u128 128)⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,(R u32 Z1609 32),Z2421,Z3390⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1009,(R u6 Z1915 6),Z2684⟩,⟨⟨(R Z468 u90 90),Z3922,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1210 u96 96),(R Z2168 u122 122),Z2809⟩,⟨⟨Z622,Z4002,Z622,Z622⟩,Z1466,Z2333,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z840,Z4114,Z840,Z840⟩,Z1693,Z2461,Z3456⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,(R u71 Z1988 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z510,Z3938,Z510,Z510⟩,Z1322,Z2223,Z2843⟩,⟨⟨(R u70 Z670 70),Z4021,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2368,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,(R Z4130 u62 62),Z898,Z898⟩,(R Z1769 u36 36),(R u121 Z2529 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z949,(R Z4150 u60 60),Z949,Z949⟩,(R u100 Z1836 100),Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3880,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1105,(R u100 Z2054 100),Z2760⟩,⟨⟨Z556,Z3966,Z556,Z556⟩,(R u32 Z1380 32),Z2265,Z2883⟩,⟨⟨(R u71 Z727 71),Z4044,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2395,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,(R Z4166 u60 60),Z985,Z985⟩,Z1883,Z2654⟩,⟨⟨(R u65 Z411 65),Z3904,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1155 71),(R (R Z2140 u41 41) u58 58),Z2794⟩,⟨⟨Z586,Z3986,Z586,Z586⟩,Z1442,Z2309,(R u121 Z2944 121)⟩,⟨⟨(R Z791 u96 96),Z4079,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1640,Z2427,Z3428⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3763,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1019,Z1926,(R u100 Z2689 100)⟩,⟨⟨Z477,Z3926,Z477,Z477⟩,(R u121 Z1255 121),(R Z2192 u41 41),Z2817⟩,⟨⟨(R Z630 u69 69),Z4006,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1477 u125 125),Z2342,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u26 Z854 26),Z4118,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1710,(R Z2482 u128 128),Z3479⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3809,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1057,(R u71 Z1997 71),Z2730⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,Z1350,Z2236,Z2847⟩,⟨⟨(R u70 Z677 70),Z4025,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1530 u90 90) u96 96),Z2374,(R u32 Z3284 32)⟩,⟨⟨Z907,Z4134,Z907,Z907⟩,(R u100 Z1777 100),Z2541,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z955,Z4154,Z955,Z955⟩,(R u100 Z1846 100),Z2626⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3884,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u121 Z2098 121),Z2781⟩,⟨⟨Z564,Z3970,Z564,Z564⟩,(R u26 Z1389 26),Z2272,Z2888⟩,⟨⟨Z735,Z4063,Z735,Z735⟩,(R Z1581 u96 96),Z2412,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z998,Z1890,(R u100 Z2676 100)⟩,⟨⟨(R u26 Z424 26),Z3910,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u32 Z1168 32),Z2147,Z2801⟩,⟨⟨(R Z601 u5 5),Z3994,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1454 u25 25) u61 61),(R Z2323 u125 125),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u65 Z824 65),Z4083,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1675 65),Z2434,Z3436⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3778,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1032,(R u70 Z1941 70),(R u100 Z2693 100)⟩,⟨⟨Z484,Z3930,Z484,Z484⟩,(R u121 Z1261 121),Z2209,Z2832⟩,⟨⟨(R u6 Z638 6),(R Z4010 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2359,Z3211⟩,⟨⟨Z868,Z4122,Z868,Z868⟩,(R u100 Z1722 100),(R Z2486 u128 128),Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3827,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),(R u71 Z2003 71),Z2739⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,Z1359,Z2253,Z2854⟩,⟨⟨(R u7 Z691 7),(R Z4029 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1536 32),Z2379,Z3320⟩,⟨⟨Z925,(R Z4138 u62 62),Z925,Z925⟩,Z1786,(R Z2564 u49 49),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4158,Z970,Z970⟩,(R u100 Z1850 100),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3896,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u121 Z2106 121),Z2785⟩,⟨⟨Z570,(R Z3976 u62 62),Z570,Z570⟩,Z1411,(R (R Z2299 u41 41) u61 61),(R Z2906 u128 128)⟩,⟨⟨(R u32 Z751 32),Z4069,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1585 u96 96),Z2416,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R Z1901 u69 69),Z2680⟩,⟨⟨(R u26 Z440 26),Z3918,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u32 Z1181 32),Z2161,Z2805⟩,⟨⟨Z612,Z3998,Z612,Z612⟩,Z1459,(R Z2328 u125 125),(R (R u59 Z3024 59) u60 60)⟩,⟨⟨(R u65 Z832 65),(R Z4087 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1682 65),Z2457,Z3443⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3784,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,(R u70 Z1949 70),Z2704⟩,⟨⟨Z503,(R Z3934 u60 60),Z503,Z503⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2219 u123 123),Z2838⟩,⟨⟨(R u70 Z661 70),Z4014,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1486 26),Z2363,Z3257⟩,⟨⟨(R Z892 u90 90),Z4126,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u100 Z1733 100),(R u121 Z2522 121),Z3509⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3831,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),Z2019,(R Z2750 u125 125)⟩,⟨⟨Z534,Z3958,Z534,Z534⟩,(R Z1371 u123 123),(R u100 Z2257 100),Z2859⟩,⟨⟨(R u7 Z704 7),Z4034,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1540 32),Z2384,Z3328⟩,⟨⟨Z931,Z4142,Z931,Z931⟩,(R u100 Z1827 100),Z2573,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z4147,Z942,Z942⟩,(R u100 Z1832 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3866,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),(R u100 Z2043 100),Z2756⟩,⟨⟨Z552,Z3963,Z552,Z552⟩,(R u32 (R u26 Z1376 26) 32),Z2262,Z2880⟩,⟨⟨(R u71 Z721 71),Z4041,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,Z2390,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3691,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z980,(R Z4163 u62 62),Z980,Z980⟩,Z1869,Z2647⟩,⟨⟨(R u65 Z403 65),Z3901,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1150 71),Z2132,Z2791⟩,⟨⟨Z579,Z3981,Z579,Z579⟩,Z1428,Z2304,(R Z2911 u128 128)⟩,⟨⟨(R Z786 u96 96),(R Z4074 u60 60),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1610 32),Z2422,Z3422⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1011,(R u6 Z1918 6),(R u100 Z2685 100)⟩,⟨⟨(R Z472 u90 90),Z3923,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1213 u96 96),(R Z2169 u122 122),Z2810⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,Z1468,Z2334,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,Z1698,Z2462,Z3458⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3805,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),(R u71 Z1991 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u59 Z1340 59),Z2224,Z2844⟩,⟨⟨(R u70 Z673 70),Z4022,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,Z2369,Z3272⟩,⟨⟨Z900,Z4131,Z900,Z900⟩,(R u100 Z1773 100),(R u121 Z2531 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z4151 u62 62),Z950,Z950⟩,(R u100 Z1837 100),(R Z2617 u49 49)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3881,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,Z2061,Z2765⟩,⟨⟨Z559,Z3967,Z559,Z559⟩,(R u32 Z1381 32),(R u100 Z2266 100),Z2884⟩,⟨⟨(R u71 Z729 71),(R Z4045 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2409,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,(R Z4167 u62 62),Z986,Z986⟩,Z1884,Z2660⟩,⟨⟨(R u65 Z412 65),Z3905,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1156 71),(R (R Z2141 u41 41) u58 58),Z2796⟩,⟨⟨Z590,Z3987,Z590,Z590⟩,(R (R Z1450 u25 25) u61 61),Z2311,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,(R u1 Z1647 1),Z2430,Z3432⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3764,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1022,(R u70 Z1935 70),(R u100 Z2690 100)⟩,⟨⟨Z478,Z3927,Z478,Z478⟩,(R u121 Z1257 121),Z2197,Z2818⟩,⟨⟨(R Z631 u69 69),Z4007,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2356,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u26 Z856 26),Z4119,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1716 u36 36),Z2483,Z3481⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3816,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),(R u71 Z1999 71),Z2732⟩,⟨⟨Z521,Z3945,Z521,Z521⟩,Z1353,Z2250,Z2849⟩,⟨⟨(R u70 Z679 70),Z4026,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1533 u90 90) u96 96),Z2376,Z3317⟩,⟨⟨Z909,Z4135,Z909,Z909⟩,(R u100 Z1778 100),Z2560,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z4155 u60 60),Z958,Z958⟩,(R u100 Z1847 100),Z2627⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3885,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u121 Z2100 121),Z2782⟩,⟨⟨Z565,Z3972,Z565,Z565⟩,(R u32 Z1392 32),Z2276,Z2889⟩,⟨⟨Z739,Z4066,Z739,Z739⟩,(R Z1582 u96 96),Z2413,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,Z1892,Z2677⟩,⟨⟨(R u26 Z431 26),Z3911,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1170,Z2148,Z2802⟩,⟨⟨(R Z602 u5 5),Z3995,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,(R Z2325 u125 125),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z826 65),Z4084,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1676 65),Z2435,Z3437⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3780,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1034,(R u70 Z1944 70),Z2695⟩,⟨⟨Z495,Z3931,Z495,Z495⟩,(R Z1263 u90 90),Z2211,Z2833⟩,⟨⟨(R u6 Z641 6),(R Z4011 u62 62),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u26 Z1482 26) 32),Z2360,(R u59 Z3228 59)⟩,⟨⟨Z875,Z4123,Z875,Z875⟩,Z1727,(R Z2487 u128 128),Z3500⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3828,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),(R u71 Z2004 71),Z2745⟩,⟨⟨Z526,Z3951,Z526,Z526⟩,Z1360,(R u100 Z2254 100),Z2855⟩,⟨⟨(R u7 Z697 7),(R Z4030 u62 62),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1537 32),Z2381,Z3321⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1789,(R (R Z2565 u49 49) u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,(R Z4159 u60 60),Z972,Z972⟩,(R u100 Z1851 100),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3897,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u121 Z2107 121),Z2786⟩,⟨⟨Z574,Z3977,Z574,Z574⟩,Z1421,(R Z2300 u61 61),(R Z2907 u128 128)⟩,⟨⟨(R u32 Z755 32),Z4070,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1595 32),Z2418,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,(R Z1902 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z451,Z3919,Z451,Z451⟩,Z1186,(R Z2164 u122 122),Z2806⟩,⟨⟨Z616,Z3999,Z616,Z616⟩,Z1460,Z2329,Z3098⟩,⟨⟨(R u65 Z834 65),(R Z4088 u62 62),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1684 65),Z2458,Z3445⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3786,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,(R u70 Z1950 70),Z2710⟩,⟨⟨Z504,(R Z3935 u62 62),Z504,Z504⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R Z2220 u123 123),Z2839⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1487 26),Z2365,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z895 u90 90),Z4127,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1744,(R u121 Z2523 121),Z3510⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3832,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z2025,(R Z2751 u125 125)⟩,⟨⟨Z537,Z3959,Z537,Z537⟩,(R Z1372 u123 123),(R u100 Z2258 100),Z2863⟩,⟨⟨Z709,Z4037,Z709,Z709⟩,(R u32 Z1541 32),Z2385,Z3331⟩,⟨⟨Z933,Z4143,Z933,Z933⟩,(R u100 Z1828 100),Z2583,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z945,Z4148,Z945,Z945⟩,(R u100 Z1833 100),(R Z2592 u122 122)⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,(R u70 Z1102 70),(R u100 Z2048 100),Z2757⟩,⟨⟨Z553,Z3964,Z553,Z553⟩,(R u26 Z1377 26),(R u100 Z2263 100),Z2881⟩,⟨⟨(R u71 Z723 71),Z4042,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2392,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z4164,Z981,Z981⟩,Z1880,Z2648⟩,⟨⟨(R u65 Z405 65),Z3902,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R (R Z2138 u41 41) u58 58),Z2792⟩,⟨⟨Z580,Z3982,Z580,Z580⟩,Z1431,Z2306,(R u121 Z2942 121)⟩,⟨⟨(R Z789 u96 96),(R Z4075 u62 62),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1612 32),Z2424,Z3424⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3761,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1013,(R u6 Z1921 6),(R u100 Z2687 100)⟩,⟨⟨(R Z473 u90 90),Z3924,(R Z473 u90 90),(R Z473 u90 90)⟩,(R Z1214 u96 96),Z2170,Z2811⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,Z2336,Z3204⟩,⟨⟨(R u26 Z847 26),Z4116,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1699,Z2466,Z3462⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3806,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),(R u71 Z1993 71),Z2727⟩,⟨⟨Z513,Z3942,Z513,Z513⟩,(R Z1343 u25 25),Z2227,Z2845⟩,⟨⟨(R u70 Z674 70),Z4023,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1528 u90 90) u96 96),Z2371,(R u32 Z3273 32)⟩,⟨⟨Z902,Z4132,Z902,Z902⟩,(R u100 Z1774 100),(R u121 Z2532 121),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4152,Z951,Z951⟩,(R u100 Z1839 100),Z2621⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),(R u121 Z2093 121),Z2766⟩,⟨⟨Z561,Z3968,Z561,Z561⟩,(R u32 (R u26 Z1386 26) 32),Z2268,Z2885⟩,⟨⟨(R u71 Z730 71),(R Z4046 u62 62),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2410,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z988,Z1886,Z2674⟩,⟨⟨Z417,Z3906,Z417,Z417⟩,Z1158,(R (R Z2142 u41 41) u58 58),Z2797⟩,⟨⟨Z596,Z3988,Z596,Z596⟩,(R (R Z1451 u25 25) u61 61),Z2315,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4081,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u65 Z1670 65),Z2432,Z3433⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3775,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1025 u5 5),(R u70 Z1938 70),Z2691⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,(R u121 Z1258 121),Z2201,Z2820⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,(R Z1479 u125 125),Z2357,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u26 Z860 26),(R Z4120 u60 60),(R u26 Z860 26),(R u26 Z860 26)⟩,(R u100 Z1720 100),(R Z2484 u128 128),Z3486⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3823,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1067 6),(R u71 Z2000 71),Z2733⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,Z1354,(R u100 Z2251 100),Z2850⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1534,Z2377,Z3318⟩,⟨⟨Z911,Z4136,Z911,Z911⟩,(R u100 Z1780 100),(R (R Z2562 u49 49) u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R Z4156 u62 62),Z961,Z961⟩,(R u100 Z1848 100),Z2630⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u121 Z2102 121),Z2783⟩,⟨⟨Z567,(R Z3973 u60 60),Z567,Z567⟩,Z1409,Z2291,Z2891⟩,⟨⟨(R u32 Z745 32),Z4067,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1583 u96 96),Z2414,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,Z1895,Z2678⟩,⟨⟨(R u26 Z433 26),Z3912,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u32 Z1172 32),Z2150,Z2803⟩,⟨⟨Z609,Z3996,Z609,Z609⟩,Z1456,(R Z2326 u125 125),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u65 Z828 65),Z4085,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1679 65),Z2444,Z3439⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3782,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,(R u70 Z1946 70),Z2700⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,(R u26 Z1286 26),Z2214,Z2834⟩,⟨⟨(R u6 Z651 6),(R Z4012 u62 62),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1483 32),Z2361,(R u59 Z3229 59)⟩,⟨⟨Z878,Z4124,Z878,Z878⟩,(R u100 Z1730 100),(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3829,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1079,Z2005,(R Z2747 u125 125)⟩,⟨⟨Z527,Z3952,Z527,Z527⟩,Z1365,Z2255,Z2856⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1538 32),Z2382,Z3322⟩,⟨⟨Z928,Z4140,Z928,Z928⟩,Z1798,Z2568,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3674,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,(R Z4160 u62 62),Z973,Z973⟩,Z1852,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u121 Z2109 121),Z2787⟩,⟨⟨Z575,Z3978,Z575,Z575⟩,(R (R Z1422 u90 90) u96 96),(R (R Z2301 u41 41) u61 61),Z2908⟩,⟨⟨(R u32 Z758 32),Z4071,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1601 32),Z2419,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,Z1905,Z2682⟩,⟨⟨Z454,Z3920,Z454,Z454⟩,Z1193,(R Z2166 u122 122),Z2807⟩,⟨⟨Z618,Z4000,Z618,Z618⟩,Z1462,Z2330,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4089,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1685 65),Z2459,Z3446⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3792,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,(R u70 Z1951 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z506,(R Z3936 u62 62),Z506,Z506⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R Z2221 u123 123),Z2840⟩,⟨⟨(R u70 Z667 70),Z4017,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u26 Z1492 26) 32),Z2366,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z896 u90 90),Z4128,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1746,(R u121 Z2525 121),Z3512⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3854,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R Z2034 u36 36),(R Z2752 u125 125)⟩,⟨⟨Z545,Z3960,Z545,Z545⟩,(R Z1373 u123 123),Z2259,Z2866⟩,⟨⟨(R u71 Z714 71),Z4038,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1543 32),Z2386,Z3333⟩,⟨⟨Z935,(R Z4144 u60 60),Z935,Z935⟩,(R u100 Z1829 100),Z2586,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4149,Z947,Z947⟩,(R u100 Z1835 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1103 70),(R u100 Z2049 100),Z2759⟩,⟨⟨Z554,Z3965,Z554,Z554⟩,(R u26 Z1378 26),(R u100 Z2264 100),Z2882⟩,⟨⟨(R u71 Z726 71),Z4043,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2394,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z983,(R (R Z4165 u60 60) u62 62),Z983,Z983⟩,Z1881,Z2651⟩,⟨⟨(R u65 Z409 65),Z3903,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1153 71),(R Z2139 u41 41),Z2793⟩,⟨⟨Z584,Z3985,Z584,Z584⟩,Z1436,Z2307,(R u121 Z2943 121)⟩,⟨⟨(R Z790 u96 96),Z4076,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1613 32),Z2425,Z3425⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,Z1017,(R u6 Z1923 6),Z2688⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R Z1215 u96 96),(R u59 Z2189 59),Z2813⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),Z2340,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u26 Z850 26),Z4117,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1701,Z2472,Z3477⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3808,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1055 u69 69),(R u71 Z1994 71),Z2729⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,Z1349,Z2230,Z2846⟩,⟨⟨(R u70 Z676 70),Z4024,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1529 u90 90) u96 96),Z2372,(R u32 Z3274 32)⟩,⟨⟨Z903,Z4133,Z903,Z903⟩,(R u100 Z1775 100),Z2537,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4153,Z954,Z954⟩,(R u100 Z1841 100),Z2623⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),(R u121 Z2096 121),(R Z2778 u62 62)⟩,⟨⟨Z563,Z3969,Z563,Z563⟩,(R u32 (R u26 Z1387 26) 32),(R u100 Z2269 100),Z2886⟩,⟨⟨(R u71 Z732 71),Z4047,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2411,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z992,Z1889,Z2675⟩,⟨⟨Z421,Z3909,Z421,Z421⟩,Z1163,Z2145,Z2800⟩,⟨⟨Z599,Z3993,Z599,Z599⟩,(R (R Z1453 u25 25) u61 61),Z2317,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u65 Z821 65),Z4082,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),Z2433,Z3434⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3776,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1027 u5 5),(R u70 Z1940 70),(R u100 Z2692 100)⟩,⟨⟨Z481,Z3929,Z481,Z481⟩,(R u121 Z1260 121),Z2203,Z2821⟩,⟨⟨(R u6 Z635 6),(R Z4009 u60 60),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1480 u125 125),Z2358,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u26 Z863 26),(R Z4121 u62 62),(R u26 Z863 26),(R u26 Z863 26)⟩,(R u100 Z1721 100),(R Z2485 u128 128),Z3491⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),(R u71 Z2002 71),Z2738⟩,⟨⟨Z524,Z3949,Z524,Z524⟩,Z1356,Z2252,Z2853⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1535 32),Z2378,Z3319⟩,⟨⟨Z924,(R Z4137 u60 60),Z924,Z924⟩,Z1784,(R (R Z2563 u49 49) u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z4157,Z967,Z967⟩,(R u100 Z1849 100),Z2639⟩,⟨⟨Z368,Z3895,Z368,Z368⟩,(R u7 Z1130 7),(R u121 Z2104 121),Z2784⟩,⟨⟨Z569,(R Z3974 u60 60),Z569,Z569⟩,Z1410,(R (R Z2297 u41 41) u61 61),Z2897⟩,⟨⟨(R u32 Z749 32),Z4068,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1584 u96 96),Z2415,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,(R Z1900 u69 69),(R u100 Z2679 100)⟩,⟨⟨(R u26 Z437 26),Z3917,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u32 Z1178 32),Z2154,Z2804⟩,⟨⟨Z610,Z3997,Z610,Z610⟩,Z1457,(R Z2327 u125 125),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1681 65),Z2456,Z3441⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3783,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,(R u70 Z1947 70),Z2703⟩,⟨⟨Z500,(R Z3933 u60 60),Z500,Z500⟩,(R u26 (R Z1290 u25 25) 26),(R Z2217 u123 123),Z2837⟩,⟨⟨Z656,Z4013,Z656,Z656⟩,(R u32 Z1484 32),Z2362,(R Z3235 u61 61)⟩,⟨⟨Z884,Z4125,Z884,Z884⟩,(R u100 Z1731 100),(R u121 Z2519 121),Z3508⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3830,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),Z2011,(R Z2748 u125 125)⟩,⟨⟨Z533,Z3957,Z533,Z533⟩,(R Z1370 u123 123),Z2256,Z2857⟩,⟨⟨(R u7 Z703 7),Z4033,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1539 32),Z2383,Z3326⟩,⟨⟨Z929,Z4141,Z929,Z929⟩,(R u100 Z1826 100),Z2570,Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z975,Z4161,Z975,Z975⟩,Z1860,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3899,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),Z2112,Z2788⟩,⟨⟨Z577,Z3979,Z577,Z577⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2302 u41 41) u61 61),(R Z2909 u128 128)⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,(R u32 Z1608 32),Z2420,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1008,(R u6 Z1909 6),(R u100 Z2683 100)⟩,⟨⟨Z460,Z3921,Z460,Z460⟩,Z1196,(R Z2167 u122 122),Z2808⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,Z1465,Z2331,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z837 65),Z4113,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1687,Z2460,Z3454⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3801,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,Z1958,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z507,Z3937,Z507,Z507⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R Z2222 u123 123),Z2841⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 (R u26 Z1493 26) 32),Z2367,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z897 u90 90),(R Z4129 u60 60),(R Z897 u90 90),(R Z897 u90 90)⟩,(R Z1768 u36 36),(R u121 Z2528 121),Z3514⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3856,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u100 Z2038 100),Z2753⟩,⟨⟨Z550,Z3961,Z550,Z550⟩,(R Z1374 u123 123),(R u100 Z2260 100),Z2871⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1544 32),Z2388,Z3335⟩,⟨⟨Z937,(R Z4145 u62 62),Z937,Z937⟩,(R u100 Z1830 100),(R Z2588 u122 122),Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
