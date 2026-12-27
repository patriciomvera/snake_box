import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2476771 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131956697071716) (lf 548869) (lf 548869)) (lf 15906250925) (lf 14765555860) (lf 3219847)) (node (lf 1712273) (lf 1396180759831953430) (lf 14966988961) (lf 3424567)) (node (lf 6241361941) (lf 105565935485086) (lf 1941613) (lf 3391869)) (node (lf 88255274414894044026257412) (lf 12175328513094859710530) (lf 1657386792662171696) (lf 13422362641))) (node (node (lf 1351813) (lf 12819243183) (lf 12765570287955625000986) (lf 3293453)) (node (lf 10182728842672787832836) (lf 172627486801962) (lf 1603336999258325028) (lf 3162439)) (node (lf 6375612447) (lf 869299194305118384) (lf 110016382146554406048989228) (lf 1089553)) (node (lf 2751782947) (lf 14027432139) (lf 811091) (lf 119856968712216))) (node (node (lf 368657) (lf 91882494582086001678942224) (lf 14832853197) (lf 3277083)) (node (lf 10268893331) (lf 68723570810925) (lf 15570878630) (lf 3424613)) (node (lf 10625473221738958618640) (lf 11953832472922519257092) (lf 139104127590605) (lf 16643981317)) (node (lf 128105521160359) (lf 14027448523) (lf 16980599003) (lf 139649252048936))) (node (node (lf 647215) (lf 1387141674136010772) (lf 1827035) (lf 3162411)) (node (lf 828750302635262088) (lf 4362592303) (lf 9150666052578913616040) (lf 3539313)) (node (lf 11208532131) (lf 1630403) (lf 16175194347) (lf 15704342535)) (node (lf 1417261) (lf 14027448525) (lf 1139548160517701820) (lf 138551351017536)))) (node (node (node (node (lf 1597575) (lf 131957099724906) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 1818774) (lf 3326211)) (node (lf 1812127763) (lf 101716973658265) (lf 14899970208) (lf 3391803)) (node (lf 12684861595) (lf 1441187619047702560) (lf 62129722712109) (lf 3539325)) (node (lf 99517413499043) (lf 129207314800843) (lf 132507192107217) (lf 15704342545))) (node (node (lf 319495) (lf 16040452267) (lf 999920078253801626) (lf 3244303)) (node (lf 12147925139) (lf 1548349) (lf 128108474179749) (lf 3342667)) (node (lf 6375596055) (lf 869298094524989600) (lf 132507057873101) (lf 12080021509)) (node (lf 11745435815) (lf 14027432133) (lf 8523817079) (lf 136349643374616))) (node (node (lf 630829) (lf 106114751766697) (lf 139103053766813) (lf 3178789)) (node (lf 1253401) (lf 139101174472885) (lf 16712016101) (lf 3457387)) (node (lf 106113677910169) (lf 13758963909) (lf 8855504637150434525356) (lf 17046683653)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 1144052860663447770) (lf 125356405981236))) (node (node (lf 1695879) (lf 103915996881045) (lf 1827023) (lf 3522861)) (node (lf 6107127827) (lf 8523358271) (lf 59930564976683) (lf 3473779)) (node (lf 12013854883) (lf 12101424440460528091144) (lf 140203907735759) (lf 16644104312)) (node (lf 3288703013) (lf 132505178579145) (lf 1720444884563640414) (lf 128656283091016)))) (node (node (node (node (lf 873787397950718084) (lf 136355548954736) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 66526426767385) (lf 3482023)) (node (lf 10403094675) (lf 136902151184553) (lf 7181475939) (lf 3375425)) (node (lf 12684861589) (lf 106115691421857) (lf 68726792478797) (lf 3441023)) (node (lf 125905692598437) (lf 1053962173398221003) (lf 132506789224625) (lf 16644186232))) (node (node (lf 1368199) (lf 1450033) (lf 1810525) (lf 3391763)) (node (lf 12147990677) (lf 4094074909) (lf 127558718357668) (lf 3391835)) (node (lf 12819112095) (lf 13356277955) (lf 130307900350637) (lf 13422362629)) (node (lf 26940786663461) (lf 15906480325) (lf 25233924214) (lf 105564391079976))) (node (node (lf 1679533) (lf 8855234388183685070992) (lf 16980353229) (lf 3211559)) (node (lf 10330573015638421438472) (lf 139100905971869) (lf 16175145161) (lf 3285391)) (node (lf 12953329821) (lf 1630279) (lf 1957999) (lf 10200743943)) (node (lf 7181033515) (lf 16040845519) (lf 208915598770236) (lf 138550545711156))) (node (node (lf 927837191354318982) (lf 846776247694688404) (lf 17114587295) (lf 3309873)) (node (lf 1286173) (lf 516127) (lf 131407546245323) (lf 3424633)) (node (lf 29139809902627) (lf 114912455614661) (lf 16040943791) (lf 17046757502)) (node (lf 7315365933) (lf 6107586627) (lf 140204511707358) (lf 139651399532616)))) (node (node (node (node (lf 303109) (lf 139654620758136) (lf 303109) (lf 303109)) (lf 4228243495) (lf 51133398278219) (lf 3178765)) (node (lf 12013756563) (lf 1116998273120764072) (lf 1876069) (lf 3522881)) (node (lf 1302559) (lf 106115557171361) (lf 68727060930637) (lf 57349)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 1085498367919390896) (lf 17046839422))) (node (node (lf 6198790635083801870468) (lf 62125695672361) (lf 1810651) (lf 3277079)) (node (lf 2080579607) (lf 35738221977645) (lf 15637995687) (lf 3342687)) (node (lf 14966579355) (lf 1613893) (lf 132507057823949) (lf 15704342533)) (node (lf 1333088032240467976) (lf 6376005711) (lf 16712007864) (lf 128654135607336))) (node (node (lf 647185) (lf 1482805) (lf 1826911) (lf 3408169)) (node (lf 101715631349911) (lf 1135012671898615964) (lf 15638012073) (lf 3408241)) (node (lf 2617548835) (lf 13490512067) (lf 69826572574799) (lf 12885426183)) (node (lf 129204361732267) (lf 62127843434569) (lf 139104127525053) (lf 125357211287616))) (node (node (lf 663569) (lf 170432221659174) (lf 17114587343) (lf 3473717)) (node (lf 2214830101) (lf 8523341871) (lf 1126030764565946538) (lf 3539321)) (node (lf 55528357437477) (lf 936859236700815496) (lf 17114718383) (lf 12080021521)) (node (lf 12684992683) (lf 1802436) (lf 1148555359906676926) (lf 136354072559706))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 14765555860) (lf 3227907)) (node (lf 1543675923) (lf 106115288703145) (lf 14832771233) (lf 3473719)) (node (lf 6241624093) (lf 139650795946142) (lf 62129722712165) (lf 3416479)) (node (lf 95119098552483) (lf 120410416455883) (lf 13577312605488510795824) (lf 14630469649))) (node (node (lf 1613957) (lf 16040468655) (lf 12765570287955624935450) (lf 3326221)) (node (lf 10182836931262867980292) (lf 172627486801946) (lf 1603340847750348836) (lf 3457353)) (node (lf 2080595991) (lf 869299194305118368) (lf 110016824881924623630434348) (lf 10200743941)) (node (lf 3154452519) (lf 13758980293) (lf 203417570787410) (lf 125354526933016))) (node (node (lf 630801) (lf 91882494649641645491191824) (lf 16980353243) (lf 3178785)) (node (lf 10671562903) (lf 68723570810909) (lf 130857454583974) (lf 3457381)) (node (lf 10625612834976808796176) (lf 13490495683) (lf 139104127590573) (lf 16644087928)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 17114816747) (lf 105565196386356))) (node (node (lf 9961593105864873607174) (lf 1387141674136010772) (lf 14967070927) (lf 3195179)) (node (lf 1269787) (lf 4362592287) (lf 1925227) (lf 3359091)) (node (lf 11476967587) (lf 1695943) (lf 17114734831) (lf 16107044871)) (node (lf 3020251173) (lf 132505178595529) (lf 139104060407996) (lf 139650862661696)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1622166) (lf 3350935)) (node (lf 5570224147) (lf 136901614280873) (lf 122060556337312) (lf 3440955)) (node (lf 10805813397) (lf 1441187619047604256) (lf 68726792478821) (lf 3359103)) (node (lf 125905692565667) (lf 129207314768067) (lf 132507192107185) (lf 16107044881))) (node (node (lf 581639) (lf 12819226791) (lf 1126021967399051418) (lf 3260687)) (node (lf 99516339658901) (lf 4362575925) (lf 130307497435301) (lf 3211601)) (node (lf 6375858207) (lf 1597507) (lf 132507057873069) (lf 12080685108)) (node (lf 11745419427) (lf 14832771277) (lf 991351) (lf 138548666662936))) (node (node (lf 9887797121271134814212) (lf 132503030833321) (lf 1810637) (lf 3227941)) (node (lf 18143619768341) (lf 139101174472877) (lf 15638241481) (lf 3309933)) (node (lf 10805829785) (lf 15369576645) (lf 9298240007368015970476) (lf 17046741118)) (node (lf 8560118009301034107016) (lf 16040714443) (lf 2072701) (lf 128654940913716))) (node (node (lf 1433759) (lf 846777897163571364) (lf 2089183) (lf 3178801)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 61030076801067) (lf 3252619)) (node (lf 12013887651) (lf 12101460469257547055112) (lf 140203907735727) (lf 16912449543)) (node (lf 4094042157) (lf 16174948557) (lf 1720444884563640382) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 138554572243056) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1794139) (lf 3514795)) (node (lf 12013707411) (lf 136902151184537) (lf 6778806339) (lf 3408193)) (node (lf 14832345237) (lf 106115691389105) (lf 68726792478765) (lf 3473791)) (node (lf 125906229469349) (lf 1053962173263995074) (lf 1085498367919587536) (lf 16912449553))) (node (node (lf 1630343) (lf 62125695688745) (lf 68725718605901) (lf 3227925)) (node (lf 6641530511650192507012) (lf 8389107765) (lf 129757741613220) (lf 3195229)) (node (lf 14966595743) (lf 13624713411) (lf 139104127639757) (lf 14630469637)) (node (lf 26940786647049) (lf 15906611405) (lf 206716307161176) (lf 109962437656616))) (node (node (lf 918828892453732484) (lf 12148170915) (lf 16980353181) (lf 3227943)) (node (lf 88520954929301) (lf 864795044384964764) (lf 16175145129) (lf 3309935)) (node (lf 12953329817) (lf 43435608825923) (lf 69826572574827) (lf 11274616839)) (node (lf 7181000739) (lf 8781650092566125297862) (lf 208915598639164) (lf 139650057355316))) (node (node (lf 139273) (lf 846777897163456660) (lf 14967070927) (lf 3375413)) (node (lf 1946378261) (lf 1040447) (lf 138004616011947) (lf 3449251)) (node (lf 55528088969251) (lf 128106595147973) (lf 140203773485263) (lf 10200743953)) (node (lf 90673421238059478307651620) (lf 6107586579) (lf 140204511707326) (lf 125358956118106)))) (node (node (node (node (lf 565253) (lf 139654889193596) (lf 565253) (lf 565253)) (lf 7449468967) (lf 51133398278171) (lf 3195149)) (node (lf 801725406134829203) (lf 1116998273120764056) (lf 59930162274341) (lf 3547567)) (node (lf 2214846491) (lf 106115557105825) (lf 68727060930605) (lf 1105925)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 1085498367650955440) (lf 92369177608216))) (node (node (lf 7379382255801213173892) (lf 62126769446957) (lf 14832853197) (lf 3490073)) (node (lf 2080563219) (lf 68723839311925) (lf 16040648871) (lf 3514795)) (node (lf 12819095703) (lf 55530236715075) (lf 132507057823917) (lf 15704563818)) (node (lf 1333091880732508168) (lf 7449747535) (lf 2039992) (lf 131952670539816))) (node (node (lf 253959) (lf 169328817643556) (lf 69825364451407) (lf 3424553)) (node (lf 101715631349909) (lf 1135011022027194524) (lf 132506789388457) (lf 3441009)) (node (lf 2885984291) (lf 13893181639) (lf 69826572574767) (lf 12886007872)) (node (lf 129204227498147) (lf 62127843418185) (lf 139105000063196) (lf 128655746220096))) (node (node (lf 1187977) (lf 170432221659158) (lf 17114587295) (lf 3522869)) (node (lf 4093911069) (lf 8523341855) (lf 1071986469458493610) (lf 3187075)) (node (lf 55528894308389) (lf 1044949476249747592) (lf 9372026984762365821102) (lf 12080783412)) (node (lf 15906218155) (lf 14765555860) (lf 3162371) (lf 138553095848026))))) (node (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 14966907031) (lf 3285391)) (node (lf 1812111379) (lf 106115288703129) (lf 14899970256) (lf 3522871)) (node (lf 10805813403) (lf 1581121) (lf 68727060930667) (lf 3441021)) (node (lf 99517145063587) (lf 129207314784459) (lf 1657386792661942320) (lf 15301640209))) (node (node (lf 73735) (lf 11745452199) (lf 12765570287405265141786) (lf 3162383)) (node (lf 10268876947) (lf 172627352436762) (lf 130307766132933) (lf 3490121)) (node (lf 4228112411) (lf 869299194305052832) (lf 132507057873125) (lf 11274616837)) (node (lf 10846892702916925472774) (lf 14832738507) (lf 2056371) (lf 128653061865496))) (node (node (lf 237573) (lf 106114751783081) (lf 14832853149) (lf 3211553)) (node (lf 10671546515) (lf 106115557138605) (lf 15973531814) (lf 3539301)) (node (lf 106113677910173) (lf 13758931139) (lf 9298240007368016167116) (lf 16912449541)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 17114816731) (lf 109963242962996))) (node (node (lf 1302663) (lf 101716973740181) (lf 17114587355) (lf 3260715)) (node (lf 6107144219) (lf 8523358271) (lf 61030211084331) (lf 3391859)) (node (lf 12013838499) (lf 1646665) (lf 16175194319) (lf 16107233392)) (node (lf 4094009387) (lf 16174948559) (lf 2089087) (lf 119860189937736)))) (node (node (node (node (lf 1597587) (lf 138554169589866) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 14899789974) (lf 3416479)) (node (lf 10109185061857406386195) (lf 136901614280857) (lf 14899871904) (lf 3522875)) (node (lf 12684894365) (lf 1441187618913386528) (lf 59930565189709) (lf 3383707)) (node (lf 125906229436579) (lf 981897982156300482) (lf 132507192074449) (lf 16107315312))) (node (node (lf 1122439) (lf 16040452263) (lf 1126020867820175514) (lf 3293455)) (node (lf 10537345173) (lf 8389140541) (lf 129757943210180) (lf 3260753)) (node (lf 10805829787) (lf 5570650179) (lf 139104127639781) (lf 12885426181)) (node (lf 783718705347707014) (lf 15906513101) (lf 1040503) (lf 139648178307096))) (node (node (lf 1417373) (lf 132504104607917) (lf 2072797) (lf 3309861)) (node (lf 10330573011789929414664) (lf 139101174472861) (lf 15638241449) (lf 3342701)) (node (lf 12953329823) (lf 15369609413) (lf 9298226494919463764140) (lf 139271)) (node (lf 1400875) (lf 14966972615) (lf 68726792364093) (lf 131953475846196))) (node (node (lf 1695903) (lf 846777897163571348) (lf 1826975) (lf 3211569)) (node (lf 87421711769747) (lf 69823350956063) (lf 13355938164705535475786) (lf 3375481)) (node (lf 801734203301724323) (lf 12101460473106039095304) (lf 17114718443) (lf 16912539772)) (node (lf 7315267629) (lf 16174948553) (lf 1720444884563509310) (lf 136352864600136)))) (node (node (node (node (lf 73733) (lf 139654083887216) (lf 73733) (lf 73733)) (lf 3154468903) (lf 52233044189259) (lf 3547567)) (node (lf 10403111059) (lf 136901614182553) (lf 6778806307) (lf 3440961)) (node (lf 14832607389) (lf 106115691389089) (lf 68727060930661) (lf 3506559)) (node (lf 125906229502117) (lf 1053962173398212802) (lf 1085498367919587504) (lf 16912621692))) (node (node (lf 1122313) (lf 62126769446959) (lf 68725718605853) (lf 3277077)) (node (lf 1237015) (lf 8389107757) (lf 16040927431) (lf 3277149)) (node (lf 10671579287) (lf 13624729795) (lf 139104127639725) (lf 15301640197)) (node (lf 1333091880732508196) (lf 8707854109071898132676) (lf 25233924184) (lf 119858042454056))) (node (node (lf 253969) (lf 12148170899) (lf 16980353229) (lf 3309863)) (node (lf 84122774184073) (lf 1135012671898681516) (lf 16712016073) (lf 3342703)) (node (lf 7084274890716363292816) (lf 1468216364241534982) (lf 62129856929871) (lf 12080021511)) (node (lf 10994736874783114616866) (lf 1712209) (lf 1711436585126035516) (lf 109964048269376))) (node (node (lf 270353) (lf 4228177943) (lf 17114587355) (lf 3391797)) (node (lf 4093878299) (lf 8523341871) (lf 131407411765419) (lf 3473785)) (node (lf 55528894275619) (lf 128107132035271) (lf 140203773485231) (lf 11274616849)) (node (lf 11879686315) (lf 1522266157645053970) (lf 140204511576254) (lf 128657491050586)))) (node (node (node (lf 1122437) (lf 7449600047) (lf 52232909905995) (lf 3244301)) (node (lf 1220629) (lf 1116994424494424216) (lf 1603340847750594628) (lf 3457347)) (node (lf 2214846487) (lf 106115288670369) (lf 68726792429645) (lf 139269)) (node (lf 8412526040113757855876) (lf 7315497029) (lf 1085497268139327664) (lf 98966247473176))) (node (node (lf 7379454313395251101828) (lf 62126769446953) (lf 16980353243) (lf 3195163)) (node (lf 10256524826167014998022) (lf 68723839311917) (lf 15973810374) (lf 3375461)) (node (lf 14966579351) (lf 55530505150531) (lf 139104396091597) (lf 16107044869)) (node (lf 1333091880732491784) (lf 6375989319) (lf 17114833147) (lf 136350717116456))) (node (node (lf 385055) (lf 169328817643540) (lf 69825364451359) (lf 3457321)) (node (lf 720660063086346376) (lf 1564735) (lf 132506789159081) (lf 3457393)) (node (lf 2886000675) (lf 13893181639) (lf 69826438324303) (lf 13422362631)) (node (lf 129204361715875) (lf 12396576851988690042896) (lf 139105000063164) (lf 131954281152576))) (node (node (lf 1319057) (lf 170432221462550) (lf 14967087313) (lf 3359031)) (node (lf 6241394717) (lf 140200686117039) (lf 1126029664986939562) (lf 3219847)) (node (lf 55528894341157) (lf 1044949476249731208) (lf 1974385) (lf 12885426193)) (node (lf 11879686309) (lf 1802388) (lf 3187075) (lf 139652607492186))))) (node (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 1818822) (lf 3293443)) (node (lf 5570207763) (lf 136902151184565) (lf 122060556337312) (lf 3359035)) (node (lf 10537361557) (lf 1441187619047702576) (lf 62129722712141) (lf 3473789)) (node (lf 125905424130211) (lf 129206509461699) (lf 1657386792527724592) (lf 15302008932))) (node (node (lf 188423) (lf 12819226795) (lf 1126021967399051466) (lf 3211535)) (node (lf 10537312403) (lf 172627486654490) (lf 130307766132901) (lf 3195211)) (node (lf 6375596059) (lf 869299194036617376) (lf 139104396091627) (lf 11275378728)) (node (lf 11342766243) (lf 15906480331) (lf 2048178) (lf 131951596797976))) (node (node (lf 630789) (lf 132504104607919) (lf 139103053766861) (lf 3277089)) (node (lf 711652314142883974) (lf 106115557138589) (lf 16175145189) (lf 3391851)) (node (lf 10805829789) (lf 15369543875) (lf 9298240007368016167084) (lf 16912523388)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 16846250203) (lf 119858847760436))) (node (node (lf 1433735) (lf 99517816152213) (lf 14967070879) (lf 3309867)) (node (lf 6107160603) (lf 4362592287) (lf 59930565173291) (lf 3424627)) (node (lf 11476983971) (lf 99135164195684672269221896) (lf 16175194287) (lf 16643981319)) (node (lf 7315234859) (lf 14027432137) (lf 69826438225983) (lf 125357748158536)))) (node (node (node (node (lf 1597603) (lf 139653681234026) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 14899789974) (lf 3449251)) (node (lf 10134659219) (lf 106115288604825) (lf 14765654176) (lf 3350935)) (node (lf 14832378013) (lf 106115691421873) (lf 59930565189677) (lf 3408255)) (node (lf 99517413531813) (lf 1053955576194228418) (lf 132507057660081) (lf 16643981329))) (node (node (lf 1237127) (lf 16040583343) (lf 1126021967331803290) (lf 3326223)) (node (lf 12147957909) (lf 4094074925) (lf 129757943210148) (lf 3342675)) (node (lf 10805829783) (lf 97322144410151951708749891) (lf 130307900350669) (lf 12885991488)) (node (lf 1384489) (lf 14832738501) (lf 2039929) (lf 98967321215016))) (node (node (lf 1679517) (lf 132504104607913) (lf 1810589) (lf 3162407)) (node (lf 10330573015638421454856) (lf 139100905971885) (lf 16712081641) (lf 3162479)) (node (lf 10805813401) (lf 8412634141899923931268) (lf 9298240007367613317292) (lf 1105937)) (node (lf 7181017131) (lf 16040714439) (lf 208915598770268) (lf 136351522422836))) (node (node (lf 1695919) (lf 828761849185206420) (lf 17114587343) (lf 3260721)) (node (lf 86871888846994) (lf 516143) (lf 138004750246123) (lf 3408249)) (node (lf 1351717) (lf 12101460473106039078920) (lf 16040943823) (lf 17046683655)) (node (lf 4094009381) (lf 8855378520966094717072) (lf 14093884494345342271550) (lf 138551887888456)))) (node (node (node (node (lf 172037) (lf 138555109113976) (lf 172037) (lf 172037)) (lf 7449468971) (lf 52233044189211) (lf 3383707)) (node (lf 12013723795) (lf 864792845361676440) (lf 7181459523) (lf 3473729)) (node (lf 8117414157133615939732) (lf 106115691323553) (lf 62129722662989) (lf 3539327)) (node (lf 6641602578041397330052) (lf 1679437) (lf 8892402629997261095088) (lf 17046683665))) (node (node (lf 40134926082057) (lf 35737416605737) (lf 1567303803656044572) (lf 3227927)) (node (lf 1677910035) (lf 8389107741) (lf 16040927399) (lf 3318163)) (node (lf 12819095707) (lf 111063963566275) (lf 139104396091621) (lf 15301910628)) (node (lf 10920688686960707141640) (lf 1695823) (lf 2040040) (lf 125355600674856))) (node (node (lf 385041) (lf 98968060313746) (lf 16980353181) (lf 3375401)) (node (lf 101715094462613) (lf 1135012671898681500) (lf 16712016041) (lf 3375473)) (node (lf 1335331) (lf 13490512067) (lf 62129856929839) (lf 12080701492)) (node (lf 96218878664867) (lf 62127843434573) (lf 139105067180253) (lf 119859653066816))) (node (node (lf 401425) (lf 170428463366166) (lf 14967070879) (lf 3424565)) (node (lf 6241361947) (lf 8523341855) (lf 1126030764565946570) (lf 3506553)) (node (lf 29140078370853) (lf 128107132035269) (lf 17114718415) (lf 11275477032)) (node (lf 11611234469) (lf 14832672917) (lf 140203706269886) (lf 131956025983066)))) (node (node (node (lf 1220741) (lf 11879702695) (lf 52232909905947) (lf 3260685)) (node (lf 29139004497941) (lf 1116998273120665752) (lf 1603340847750594596) (lf 3342661)) (node (lf 4228128799) (lf 7121298999747529801888) (lf 68726792429613) (lf 1187845)) (node (lf 1368103) (lf 7315628109) (lf 974947) (lf 105563317338136))) (node (node (lf 237585) (lf 91880723694654925561987088) (lf 14832853149) (lf 3244315)) (node (lf 87421443301523) (lf 68723839311901) (lf 15973810342) (lf 3391845)) (node (lf 14966841503) (lf 55530505183301) (lf 139104396091565) (lf 16107217008)) (node (lf 97318121824421) (lf 7449862223) (lf 16980599019) (lf 138549740404776))) (node (node (lf 647199) (lf 169328347742228) (lf 1576312102422429726) (lf 3522857)) (node (lf 828750302635278484) (lf 532543) (lf 136904835670185) (lf 3482023)) (node (lf 6644129827) (lf 1646791) (lf 13503521126143666798638) (lf 15301640199)) (node (lf 95669055742114) (lf 12396716465226540220432) (lf 139104999932092) (lf 136352327729216))) (node (node (lf 1450129) (lf 1396180759831953430) (lf 14967087265) (lf 3408183)) (node (lf 4093878293) (lf 140200686117023) (lf 1126030764498567338) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 1663051) (lf 1657386792662171728) (lf 12886089792)) (node (lf 12685025453) (lf 1605780) (lf 3195139) (lf 128658162139236))))))
set_option maxRecDepth 524288 in
private def p2476771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e32148c07f00fa17b41aa82dd0efe0c9414882a90eee174c483c17b0e1219ec12d49058afe1b5e385870d0dad240e2648786920311ac47f879908b223e647c85b081c302bc07048f191e21bfa47fc46b0b5a1e6247dc09d11f523f6054827085330a64057829e91f70ce41ff48f98dda185c385862e91ef1c44340c6f30d0123d62d485b091e71ab4478c6170e160a32477c23d037523b611e85809107220c13d48eb8aa617a235fc4910a06154c352849e8b6716cc306c6ef0c1a1afc24f48e98922127a34cc5bd0bb5185630a869891cf0cfc24e48e585be09ea471c50b0ba120b6416827a8c1f09e4340860f0e2217aa470c4910a0612722ffc6fd0bfd189e3138062813f027c12e48df85560c2246ec2ab04b5207e16f82788c33186402546f1903e1bc246dc2b30ba517f615985d08bf717f42fd48d98576174a369c0630abe18b435b86d285af21bc24f42d585ae013416a488f91ae21c429e888e91af177c2ee84571169235630b870b105523261f588c891a7025c0634871859a21c2468c567035612fa45dc8bb119f11442a085da917721fc45848b382a2114c24448b18bb617742298870914320cc1c648878be217d417f8834909b0d8c42648818766014c229854c8e47159c2cd471f80fa02042464449889215042a1844700a60b342ef44498bb6177416584478892111a350c2fd0ad617da32fc2c904d918461ae84bc8003004c38d871f0c22197c01e80010e4602d445984090d421ca405783fd08fe037243bc4d1097d211e05780de8c2309d405a887d0c2216a43a44611908e00043918289016a02bc30846a38492072a33ac6df0d45137e26f8674909b159425e48478d421ca2398c5e90e3b1c2c30b86ad8dda16c2350c2750b62221c3774643833e131231dc44d0696100a309c19f04f1184606f83fd08fe1022302c19f097d137e30683df8dde16c21ddc5cf06cf219c37f42758e8216ec000872304ea1ca400c801705260a54396872504be19d43068659114216da1aac5ad051b0ba42f6427580021c8c023c28d0b7501161dc83ba800302d400088b0802b0a0c43b4001802a005c26f874104ea16ac05a80b90e62184c0688047008a1c7400d80010e3216cc37686f50c2e184438586a305e617ac2f683bf0286190c32385fd0c0a189435086ad0c760d541ef836710991cc645888a50dda185c38585ab05d2220231dc71d0e3218ea317c2f30bd9182e031860b0c5d1a9646585e88cbb094c2d344df84ea02d432e872d09be184433c88ba8cbb02d413a84090816116443e874905d21a9226fc5b708160d4400d80150cba1a8c1b58731108e137a352c3510036005445786a50e6123362e385a6916f08f40de46a58b5a1a942f648a78a72014a32fc0b5109516e616485de85170a2c37c427584ea229c3a0428b8372185432f427585161cb445b82750b7122de05a88b3116d196e379865a9197219c35e428b85be02d445885ad016a0a2a464c5390b3922d629e88b4903b207433b48c791721962462c479118715dc2f848c186be12f2453c0b5114d227611580708c7715642ad80628bdf116c2ae85ee87770eec2f444df8032005426f889c8c2718ec30986f70b6522fe3818674917b118420448bb8032005c45d48b7916222dc00c8017081211642dd82870e52097c44fc89f0ce522ce05a88b29177097c448872891731c0c35f48b7914e1d0245ac53f00a51c5637b86bb8d7618ea352c6a50e2922ce2d688b190fa1d22457c4d50b6d22b61af840c91570d241fc467d8cfa1c34348428b881216ec2db8459113e0a2a423c19f108d22a630786f0914f104442646578de21bcc34a428b8032005c32b8673051522962d585b2914717b41df85ea90b716b417482788c7b1bf431e428b91421c94145885a9143006400a81bd047a133c39e489f8c2e1c2c2f6489d83721c9244dc34d00a5226615685d2912f184432e489588c210aa449c34507f121fe2a180528b73006400b80150b721c9443f8891850e16ea2dcc4d7052216e2447c4550bb522362e9888b8dde22263818700910f183433a885c90ff1ca443f825e910b0a1c2dc48838a6a19ca440c5ed08b2102243fc6750c1a19640dc487d88d61022430c8610cb921ee13c867d0c2e21e637685b490ef093c19448758aa212fa439c6ef0b6519ee30a867a90e30b2c029486f8d8619e2436c34b10d711341fc48698dda219e386870a90cb1bc437986da90c71a8c430c6df0de9194e375865290bf0a84343c6170d0d217600c801704bd216e12f872890b313242db48578dee1a961b586130d49215635186110dea16d2429c52d0b7e1772428c46d0919213e1af84c0909b1cc4425c35f0815212626785b6908f0d7c26a84c08ccb19043688664908b0acc12d4843858a014a419c3a51065210638587110c2e183c33986910d02097418480cb04f520fe25884af076214ec0294835879e20d241ec579079e01c241dc56109fd20e62d485ea906f124428584ec906b08bc0384833874e176a418c6bf0e061bba411c82300051b0e30886c2888f111c02946278c4e186e02586018c02186a2fdc5fb000520be001804b0bf61bec30c482d8dda14d6386867c8a6714d42998052905716b417985ea90531454413c2bb0ba120961af84069047018c2ff86fd0c4d20863138062903f173c40ec60f0e09) (ReplayFast.packedGroup 6 0x217c35a80f702020a8c4d9c25d0cee1a2a35ac4370c121ad24d8c705135f22a447a49ad8df223d2441c0070d3909d613a888310b926ae126859c9353139c0ea49a786960fe24d2c34707f1268e4af825d0c12021432080ea90bf257c0f3885f0ce513ae27581d493430754152499f89221f2a4cec7cb0aa61f32223c5c10bbe17742a184469183134446046b9892a124c2ff445f8c161ae422f499b82ce077a4ccc67f0e1e265e13d89110bd9265616f87e2932701cc03b81bc836b084c10d81b4932322a4345463784f6250c31b80bc931f0ce4259466581d619940ea498d85261e8a24bc4970b45262e0998324931300240028030930f14944c149858a6212ca1b7c03706dd260e26384ae93030d84262497f82f6137c12d497d82f6128a4bdc09d07f925e629985dc92ef0f2449049758ac212f24b9c553105525c6316871692df21bc12f496d89921f62300c6770cb6096c15882af0c01244622c891092d7259c344896987e6180a366c5bf0bba177c22b85328a47148c02586cc91f722e445f84a111f6097a4b3c49707e21a224b2c4b1095a08140cb49638f7a2554408495d92ba0ff24b0c3f90bc60d34438495f855e05dc12d48a18b7e14b4450892d0bb522862a185bf0bba080c0fc84b309f213f41a383cb114125761fc809d094a09744adc2a90bc5256617287d692af185438b4955847a0c1a4a9c2f705ea189a4a8c7430f2222c44054601837206f4107860104851e66074882e8e971d2c3cc880f11621f8a212c089084922c62df895108ae115429988b085270a4c2dd49518b7e176c2ef82cd0a6518de31b8628929f1a24387489f85ca227c368c2ab0da1246e1ff833108151dc616f82ad060d1db605882c704d91da6114822d02d91d960d584c48eb70de440c475789fe1acc0ef474f879a0f2419b4747806600bc205439587920e52390c7210e57203c28588068e43203c403871b89221272317c71b1012142c40043798b5a18ba0ccc34906f101ee136827304a6066200ec07b00391c6e28285150ffd1c363a1879100a51c0e007816b071a13fa37ec3ff02260fe237dc2550b4d1b9e0fa84f8868b0ccc1a286e68de7236c2e785150f911bae15985150dc620742e846e9806600c426246e789ee1acc2a746b182c61ac2372c4f9095e05ac35846e382f6211236fc26f04da080c0cc46d182f6096a35bc2df060d1ace27b81fb09fd1ac60fb819680231cfc00846af8e5e1ada353c7470d651a763a186b08d1f1d2c35740718e561a9a016c7210d39004e009868e803b00740164039803a00e201dc01d007500260048070800f001c0384005800a01c2008c76500211ade3ad80108d671db400846b18ed20042357c77100211a9e3ab80108d3b1d3c008406780ce0042032c065002100ce0198010806300c4008468f8e360042034c069002100be017801080971a3c02540038d1e000a031c6b700c5181e35b86068c3f1b4430f46098da21822337c6d10cdd180e37586028c971bac32546378dd618da319c6eb0c651a6e37e86b28d1b1bf435346638dfa198a330c6fb0cc1193e37d864e8b471bcc2d146898e061b92046c703011919a638186b08c631c0c344462b8e1a18aa0f9c69b03e518b634d868c865f1b7c19745a38dce168a315c6e30b45188e37485a287eb1abc1fa432f8d3a0cba0f9c66903e50236318808c80c718b4031461f8c56018a025c6230095187630e804a8c13187c02540038c12000a303c6070005180e3018002910f00cc44348d38b86246a41ec033107902f601380bc848701dc121424180ee09020a1c0750285050603a81408143005c05040a3802e028a11fc077047d060600c818082ff00640bf41a5805206921a0c01b06810f7603c83dc87df170c2d3403d805e234a016c02d0079094604083ee8167007c059407f80fe09420aac07d02a900e60168038807700b401d4835806620d2063c02f018d06b601881ac833b00840ce434f80460d3a0ccc0210331066e010819a832f00840cb4921874624824a6c3630989252e1c4856f09ed1b2636f86c89293096c33bc6f30ced1b1e38186c6928f14a429580528c4b1894031494588d617d24a1c21d043609e24a0c10104b9188602586b70c4124fe28285d0927b16541d6859a8cdb054419245ff8bfe000a300c04b0c0219b249dc211041e09e249cc09d04b924de1ab8406926b0fb42cd48a78a02161a2a3c53b114d15162a280510a8d24ce2e384f892630bcc151492f809e01342a44905920a20aa496c45108a6014a495c04f00a20b4a494c2ad0fb51b9637285a2913b00c444e4927803e008c1ff492583fe0b4a48ac00d001e2452312c6fb0c49248e437825a92430ccc1c746cf8df61b3a360c6f30d81247e179827a8d0b1a6c342491d813203ba48dc56d0be124661fb80dc922f158c481491584ae169a489c6170811244605a8408921f069c25f47018e061c0444c427f833e09fa486c4110b69242e1b084069213025420449038b7a17c2480c7130b0a1b7636f86dc91ff064c26684b091ef0b942f547958a0623a2314c62900c51dfe26384ac8e1723dc13d46f18a0a173a30bc0b504f50a1e14389010b761e42143c8ff08d611343ca879908b210c414388f90f210a462d885150de10a1e2db89030c2e0d54148877f050e1dea30bc70b0c2e1bfc2e78515099e)) (q (ReplayFast.packedGroup 6 0x240410a89a307ba06ec01b85fa8e8710cc21a89528e4f18b438445fb81d203940504235902202063bd837880470ff421889b08043008401187bf0e8602020e7c235060d05de0a9848881031eec04087b105560b942f687110cee17ea040c7270eee22c43dc88eb0e2219dc360844d02ee0fe43c387b68047008401180810e861dac3c988130fc20b9415581ce8e87116422682af08121d0c06984888e87113415784090912023c08580b28bf7142412e41778bf616da040c08110b220140bd84590b6e0bcc3a1817704bd1d0e04e84070e7f0ff41ff844b0e770dcc397c331069d180621c83fc8103180417980810e221a04366c91104f5020642c82f308b220ac2a980810ce614d4489460190b220040bd82f30eb605de45f89988047008401181771026275c3f0417782ee275c39782870c021f640bd83790e221b0433b83bd04b61f6c15486cc8e3b114c2ef46bf8912123c1e282508c0312642db89d712d917ee226895c82ef1f7444f88591001008e010802302ee2164402817b05e60de438886770d0222bc12f827b013a02d41fe83ff1236141e225834e82ef21641bc87110e1e1c4c38b86c10cee1a0436e801f115e18042a98177077a01f439a87e70ebe2634283809f05e609ec13c8619016a02dc0d085fb117a259c3f9460192f21ffa1dec17b0f29007e00f82871161008e18288130e7a1e2c3c6873f115e1fac45888090b6e0a4c3d3803706f21c4436084c9100205ec2488601067e1282010c0210f7e1dd43a987bd0f76008c3d882e505561c742f682f50bd6228c2a885530f7216fc1de87b70a5a13e40e682a1132216c21dec2ab0b621bbc45f863111ba0a84151817502fa049c4dc402380421c9c3bb87bf077a1afc22c80228d7f23e43de43bd80421efc4f083bd0f7518ee236846913110ef63938777089a21b41fc88b10f6e0ce43dc839d91c2232c475402180420ef20e7c9df13a500860e7863b0042205c4e487ef13ce1bbc37a86ed0dee116445f86dd0cea14d443386bb073a1eac0a98489091a0eac179827b04a202d41e1840c80431afc22c80210e861e4401146238d86188a011c44d004622cc2448485055e0fe40a980b3075200341a740218b621bb443389730b62008437788bf01011cde01280290ebe05ec0dc4081889a1cda010c5b10dda219c4b9802080fb01e44ee402188b21134010807d0102122a010c0210e76008a17ac2f510ff156c2f54023804622cc429c54110fd1c364c9817b0f0908e601087f50e7608e235fc8f90e1a200c0bd86bf11f22542386c7910e86214c405855311d61c4c36e87910e86113415780230a0215042a1857f0e1a0f5438fc10b091d008e22689608043214c2968021004612ca143c2870e3d007e00f8023089a100a143c07d01020a1c247463b9022204c2d886ef117e258c31d8979100118ee22c840706c611341fc8485069a09420e7c1cf0c76204c3f089c905ca195c4e941cf93c2073a4bcc17b0eb7097c284c09d055d11262df8978855f11341fe42398b8211220f9c1bd0372083c12141cf92c6279c47c897b0eb505de15781770472073c28481f290a716fc42982cd117525ee38886c1089a21b41fc895110061e1e19c88e08e6f1cdc0bd897b04bd1cde3ff87370f0e22c24b1c8f910210ef61de89ef13e61d9c3c787df05ca258a4f9c4590b621bb429a82f3122527be40887630e7a1e2c3ee82e5055616c437786ed117e18c4433895f11ba097415182a1114617ac0b88127010a03cc10b80630c3e20842ff86670c8207544b380ea877b0ef44eb88f90fbd275e17289d312ae17b21dec81111e61f721cec95f0e8a1e4c3b580370822027c1de839d0bd6156c4eb46478c8e050a4ebc03708b2101c2048351016a0db406783db0242275a1dec045077a0db21cec5e712a60f6c2bf839d06dd279e4e486ed10ce0de231dc2f30c7619ec45f86f90d2627ba31dc63b05e6279c2f587110e2e22a430a89ee93cf15442a989f10b62279a4f8c6ed0a6a27c24f3c7df10161b444f3880292c7258c15589df8d2a1a4c34886770c62219c4af825b0546277c150463b90221f74155897f100216c437788bf04ba027431d49f186be184c26249ef8b62258e3ef82ab12c524062ad8233120127b615a89eb8a3617424f4c2b50ba1240648085ea93cf16fc29684cb0dc927961fc89e386660e8c1a749e188b220924c7c16f131d275e4eb8820937f16fc4df49a982be26a24d9c431082e0ff4151809d136504963108667056604924efc8a30bd605c40938217136f20842a989b6903b207446d49d9903a0972092c845024a2762130c67704b9005e00b801904c1277603b858493b707342a8855b03aa199c31089330f112766152817103a9275e04f895f0c35275617289d3855625524e2c9c5084d274629284ac939f19840ea49cd898e14dc25749cb9016124440149c98b62205a283c3db0a0e15fa4e3c03706d5271609c842c9387041c04880b2938318c434949bf8a5a17824dec2b1128126ee1cf861a937320844dbc66303a926be29684b2813f0ac404f477b935e1c423a6c2b50ba2079c15040718ef60014004800700e11b9637285a68d531bbc376863110ce0a8c20b85ec80070e04354804b0e9a000a4d8c9b111b5048e091808901d526d646d843107f9049609289a290bf0acc46d85d1073e) (ReplayFast.packedGroup 6 0x288638285d08b7316f42dc4a1f892a056424f45b38922140c2d948778ac621da50ec5511055286e00680ee94330034059477b8ef620e250bc5270bb5285607e8308942710d4219861a868b0d1c1a247438c4a27b43a189fc9423156c17c8838916f00dc45b4a0f855a17421dcc3b9077e15fa506c38b084d282e3bd85a90bd928260f68306940f142c24f4a05815e0ff2501c24f0b29275e26689d694030b3429942d782f60b5c36849a38b86268a4e0c50309d91ade16f86b713820a824ffc25304de09ac25784b102220ec4103805290ff084443f49fd8b9e174c28c82b70c3127ee1d9811500a525a61f8896893f3159423483d293ef16fc29982d10bbd27d61f6848493e7134c4f7c1a9097d27ae28e88e693cf16f44efc57905fa17ca4eec24f0b39276e2f588a30242084c41049d9903e1f8226fc25504a61ba426f83a706660cd425e84c5035a23fc4ebc4d30a9d249e1f6848e8037006c00c84a2906316c441888e08c870bcc41582790aa2190a3c8c7910855139649384e48dd7249c375463b924e18ea20bc927082d214e49388528f0f249c3c34449924e1122290c9270a41111e49384469313249c4c448a1924e2282033c92700cd01964938064805f249c0174069924e01a2018c927006100ce49380328a8f249c2a3492d924e24b24a3c927128d235e49388d69103249c44048b5924e22d2447c927111d22ee49388ba90e3249c438483f924e20fa029c92700a514ce493853293930ec41a749bd87460e324dcc44d0bb51ba649386e883ef07dc0ef4747924e1d1a4dbc44d0bc517ee1dc85fa916322c42d849b3924e1544374482f82f205cc417481d903a21124d8c8bf11b9268e2b685f29343147c15e85d093230f942c948d388d6234a4c6c42707a213da090c11f024217b24bdc23d060e17444bcc8890d2508660a68486841f0864107496d82b2096a107c20f060d09fe05a827e92d716f42d342b98572096c4b1c1e9060d258626984be92bf194c0d2495d8c2a237a4a9c2bb060d237e16f88de92a3154c2f549438bda228c22f491b816a21f2488c2d704bd24064ec85d091f316b417d827b025217b2474c2c113d5236e2d682fb11ab02e413d48738d1221ca356c5ad0d5a0bcc2d688670a6a265a465c62b0dd922ce164827091632354376489f82fa0ae412d489b85f2250c41c488788d617c242fc1530651210e0bd860d8c1a16c214ac2950b751ec60bd892312f918b62d2846b0c591e9e11e86b68f2b05ec11e89490d2a0c1a3c8c3c908591e360be88e88f0f14c429780528eaf02bc136454d809e01342a646eb859e0b4402946e587da0dea365c57f10ca16c2355c193095d1a2e36b88ec8c6b04cc0aa46238c461272316c887080d180e09a80c68bf704ac410452187fa0ffc08a889a89cb1db442144df8b4a1d5a24bc44d1155105e0038009005d0f7e2b084be87bb13442c9427586720fe20b8c34d0efd057e1f5848e824f05bc4c14125811e02ca030c4b70b31017626f825c804709342cc40218042005c3dd82f30ea61c943ba82b300ba1ef401180610e1e0bd42f588a30aa2154c3dc81250e0a1bfc33b868705420a8c09380630cce21140ad81e303a904963a987250eea0acc2e884170a0214543da87b70b8e132437240238e4a1dd415980230bd901763a987250eea01742f6806107bd017615980238e221c3c33b88890c62236c2e889ed05420a8c28c851501ee188435a864d0836168c0af817f04b5005e0108023002e0494179805c80c30acc444863111b617444f684170546146407b86b480bb05c402e806082e316bc13a405d8dd60172030c2b307ba018438286ff0cee1a043438867108a257c15082a305ea17ac0b881270aa607543338063004e09ea1eec45b11460d9c42f4233873215fa092c01705e6049210bc68b0e221392092c78b0e7a1d8c15981250e0a1bfc33b868710ce211412e895f05420a8c2f588a302e202740428127042e18a403186030c02199c3fb81d5083e125a092c78b0e7a018615988db1366217a00bc2b3024a0bcc2f687110e1e1c4c44486310dba236c2e889ed05420a8c28c85150a0a005c02ec8590f09005e33b82b304ba21140b880f7002e196c30486210c3618d433386ab03aa0174030855b046608544d185fb0b0a06ec01b83dc846b14542c3412585661d8c39e878b05e617b4388870f111218c446d85d10e9a0a8415180f7073e1884365861d0cee1b8c422852102e2139c4b586b48047008411a82f3004604943c787670e820acc3c3845b08ba105c38286ff0cee1a1c433884512be0a8417a85eb02e226da20bc45d08b60acc46d89ed082e10cc21a82a30c3618b4410871705e91e1e011812505661fe43c387050cee097404e86008f0f008c092878f0e82217a3bbc5150afd049615985b10dde1bd43768889117e18c436e886711b617444f6801704b60bd44de85010a3214140b8812505420a8c2f586a9024e268c4ed8782824b26f415980170bce01f430c81250cc2105c4d044e5854213942f540238f161cf415982f3004619cc33d86870e120a8c46d841710bd008e40882b304ba0274011423580420acc11a82f30bda1c44387865b0cee22a4444863111b617444f682a10546146428280f70566005c422825d0b6205c43c7861b0c32182435586610c6a075402e80610466))) (q (q (ReplayFast.packedGroup 6 0x8ae01b885681332af42d88ab680df089c04c806f15520c0c115822f098a101445e406f95520c0c0378921045608bc21484c5121229c255ec5ab0b5a206255dc81b00421f424cec99d0fa52ae640d88170f7e1f442d58016956f206401087ce8133089c04c4ab593b609c2232c80f0a0a205204cc4650b8a0262554c06d12422aa2559c2ab05450c0603783008133169c2158427013224841998068956329c42054601885202443004aab80da2aaa54ac09107f91e5615d879488e711cc00480050e8d041e403880f11c22052048c091020d1e4631785d086e7062410442278f222aac0038227045e22741b984a912662a52555c13f026e10ac21485c712410dce1b98aa38b8e2aaa54ac00b154e2a8c54a4373845e2ac41b9876495631e44490806b001e002c1a7804f01de11842144aaf8c5e2014406850310252ab62d58807101e20c440a4aab845e089c27c4aa9827e04dc2144aa78b4a05b2552c06d00de0c0a083c10701dd1e46036806f060601b400585c50f222a8e077810707f92a86402881311c220323d8c2b30f612a7e1b984068eaf0a143ab4a9d8f9e16ac3e687cb10621f221ccc3990d6928de2d68a36941b171c5064a9b85de0bc441048bb83260a0c139471d8e3a22ea54cc46d08d21a3e003868e952f0ea41d7848e952b1e44490842c9527284c13844478886111c2ed852d10a604240888791085a248420040ab80a6276c0554a91875e276a541c56d15052a3e09d887c94eb0ce453a4a8d8b4e094c12a803294db069c5364a8b897a131426681ac951309541298a70950f063c1394a85880e10241b180c3082d2a0e2e185f89503133425f479981ca1e6253fc0af07fd08561af821494fb0d8c2034a7b845606b253cc825109611ec23c84168b5316f42d4491788d6245a1a5c4cb069529de39382a294eb10c41fc4a73848a070a4b0c56312c129c61b0803294df0aec1844a6d899a13024b1c4c50aca159c003468f800a0024347423792c608dc0de4a6b8ae215bc20b4a698aca159c20b4a67912e06ea532c5630bed298e1b08363000a00ca530c40f06c628ba52fca470e2a29760298a5b869a0fe238ac04f0216094424340cd806e16d438a80cc851700dc14585b494b307f403f421589b2130a0f6ca4707f9078e2bb8579082d05660ac821503c607b2509c25504a61a3a4eec4d313b902ae055826c93b70b1c1628052937702b402942bd8576083c183825b057206c40f6c1a5057a05fa07ec2bb0d2a1c1438889530612209c46c81ed13b603f44dd49fd889a16f42ef48d78b7a251231ac48f0c6a1212201c853094a044420145a991ae16a4437c5dd0bb611543754743877a21bc37145a98a7a1baa0f8c2ad05ca22645078309060e10cc21a81f10c36276a17bc5a90dde1bb4444886705ea27f417b855908b626a217bc2f70e8527f6376886705ea1bbc44489ed0bda228c22e86251042284c4fe40f785be03da52bc1dd000d28262268698853309ac14c82708da716a441c88a30da507c60f88a0892c707bc4b14a018342216a143c287140127ee14389fa93ff0a1c4ff46eb850e1baa31dc2870c75214e143885284730a1c11c4787850e1e1a224c287089118b6143862c8a430a1c2904447850e111a450c2871141001e1438006800b0a1c0024009850e00222a3c2870a8d24b6143892c928f0a1c4a348d7850e235a440c287110122d614388b4911f0a1c44748bb850e22ea438c28710e120f6143883c907f0a1c41f4039850e00e201dc287007520d6143883480a70a1c0294533850e14ca222c287088a11040294115815e045252ac5bd0b821ff2503c491140d294e102827091070a1c004888294a30a1c496854a89cb0ec41d984008757205417487dc85b3122424683ab04a103de2d580f70b610456143875704de1394101811505b1293e103820504e529364bc8a0e80f702ac142807a94971024047c08f018d292626084bd045a06b2523c2870896113c0294a4589fa13dc11481de93ef0a1c4fb85da86970a1c1a589a7095a12c437e83b3040a014a521c3c7066a0e32427c4d9109d29062bc85f8812b04d404a49f986c60f944fc4a3f82160552327c4c7097d19261ad8406857b193c324423b857a08ec18349cf82a6123207bc6f90c2a1bb429a86ef0c6222241568899141e27b413c82a305420e7c07b85050c32083c0ae89ce947b13742ce4873892221ca038c2ff05fa01c251dc2870b2a164c12683eb125a21c42f140c5818a019251cc70f105528de1798280817f02fc0324a3584a212121b3c8f706ce283a519c7050d821272518c1a7039123c64788a0e93e706ac0b64095812a03ba4c4c2870bea26242f84417850e001420b49c181861022353c287000e002400286a6931304ec41a482f845a0a1c4c44017835e005a010c5e500411c0e2d287028f1b143c3c646438b5a190a00bc5e5002d006600c882e8043096401049a98b5217a229cc491138105c629c81709337159c4f945fb80f217ea4a5c5c71295079e0f389a883ef08944cd416382c607da301c0950c051abe1438007000a002435746118c2228be14380050012001c374489d850e22724c4c0071311065e0cb84b2945b0bcc13c4a2b8576096a059c00b016528a61598900944f0ab43d34875833e21d2512c2ad141e25e43d349b182f626c2511c0af04e1) (ReplayFast.packedGroup 6 0x294e4fd8a528127024c3a34b1190621f22587c80d0922201256cc1951309210e125818f0395062e0c584ae906f02bc13946c7900a1f4442187be8b67204c40685b3100914e655788890d8e14e43c88929106e2b6229cc813101a14e44024b0d9016200c2858816961706a45404b09814a0ffa583c9e309fd29be13d867d14dd2c162b889ee866b2be419a8afa960715c427f48d191a2001a1e6c3cd07a212f2580c223043e12fa41acafb113a20d425f46c9845e15ea276c5530a06124427686c90bd500ce018803309812bfe0048007044d2bf626084bd045a15ea57dc4c1105e12f257cc3cb078e12f257bc3c309192b1606984868e632b14174873095eb00ec0e54af382420c22313c7390ec21e243134aed8e6a1d7c3c2862693ef142c3e5499995da1f322a5c04f009a152a467c04d032a20fa450c4b3002212ba12bc00d001e095a171c2e31565033620880cc80f70b1c03d40678716019a38ec5bf13ed111e22388a08e2b1c7446788708d9716b44cc43ab8bca0eaa121c077048501762d5805c8c1b16ac365428b88220a2a2ecc5ab0c19044e089871480f7013403d401784b2005a201c5d9080516ce2d585b2906316ac418497f8b5625fa421c5ab10850a462d5829095e316ac13d4aa384922a8a54cc53f0045285e2df8a1694a30ecc528491f8b5a247a2d8c5ab0b61171623085c4888f170422349bd88d62a62199c333137927ee10389fa92e301d403b830c91ef0b9447b8971156527fe12e862b0ce526260c689fe845308a40b184fc8b8b102420385c51311098613080fc95df247c3e04aed8f92140c3e54aeb8766153a1e0c82b100d0e861e083a104a12ba609d8ae7801a031a572c1fd04060c9253bc2ad141e0b7c53b430180da0c02084c10900a519961838309041a046c332439f87360e7a571c7dd05561f32034c3cf07960cdc0344ae189ea05b2239c4730b9e174c28a82ad0fb92b7e141818504e51036141840c95bb283c3ee4adb85fa17da56cca0f0fb12b360a8848a958723f42e84a91818200ba49bca7f126e0d0c555493794fe28145488756814324dc5554087810e0282491c9230941262e09f898a958314fc55cc2cb0bc5103e04a840e95470a0c0c781c2851b0a343e14a9f849e0a0c4ed8320951b052c04849e98a3e27a242fc28f10bd0dce0ed8372950701d403b830a87d30fa41da4a3f8dd617820dec17303790e7e1cf849c887710ec1da4a158df218543778889057e28542e9471382f6281a364c6c90e2528be15982a0942710e450246af8d5e20624e2c5690b3126562b485f687770eec2f5498d86ae0cda055c2850155220e0028882929710e41fc42438c4a19ac12148b18fbe0aec3e74863825e0b6242ec2f313291ec624183248e63142c3ec42278066089a374c3d10af5019e2e38066802300442308aa28d3b0e7c2e843ab8bda1a7447583aa8d5f0ba43ef46a7878a0f442cc469d86aa1f6a033c9c500ce08a4004468f8ad62b022fccac30f7d04b63ec850b0fb5004600885f9087213540964477900e206c40a87c108ee1f4a2fcc4c9002112a6036809088ef14543d840118872004223acaab156911962e985cf1252141444c87dc85ab11842134011802217042ed406f91ee1f0a008c06f00220b521b7c86306dd0b56230860112420f1c20341df947e122209ac0210f99026601087ca805b04f4016406f802201b44908477085204d445e406590361f8c2328a0e805b04d42144011953e131c008401389020c92008c5c700de2a7c2548065069a004c2d384cd1296132c12880110b8e00b404c86ed10ce14d416a8a2f03be0ff216ac571096a190c347402d957a215c32e8a13151a1ba434e85511161004e54f84a900de0194266894b09960d341288011129609440094011957a171c008809915722adc3768867090a1164016401180220a62033c5c700cd03be05681ec80cf0e244c6402d86f21e5c016406580de2a7c03284cb099a252c55e85c7069a276c1288ab701de10ac22c806707f903be4a5810905b607e44998571002603ba033c2a9013a044416d81f912661544398805d0fa501962e382d5129600442d3402d86f21d2401688148023094c12a8065002100b607b87e28023019c008401388ce0862008c883000e1a9c3578011002600b407b406f8bf201bc23a8a828ecb217439445f980de17142fc46e9945e1d9437441df8b8e08a41c28acd126607640ef422989ee08a427e4183830605b256bc5150bf917e623a85f895a715e40d484c48bf317e45698426953f2a7c56b83af09b20d3a56bc4d902592b560c7826a958f1184203412d869e0ea44f1812c953f2b1c54f412d88c204b2569c3cb12412b462d58730953f118454f84e0959f05344934acd94ae24ca0efc05303be029c0334acb82720242563c461158d2b262b38ac0958f134421c89e3069e10a40278095117904b62148487025a1802562c2e50fb52b0e0bd87d09583091c2cc40ef800a03ba1e9c46307a52afe3ed85050fb9105e09d841680cb169c32e825500c92aae1298aa984aa1d1a551c331080d2a563e686f10f9522ee4ed88ba80df10e40374909862a123247ec2b3055a1f0a239c8990fb110364ed826c844f00bc206406f80de2aac2e3890911fa089c555847292132a5421548fd954601ba15ec96d0579215e4ed825511f9)) (q (ReplayFast.packedGroup 6 0x11b42048391825e121a19bc407098a11ac37441fb80d20e1c2d284a5094e0f3c1fc894b015229441d981fb081a1d1c5388337080e0f241c8440d82da12e4597840a80d30d2c1c385a5074e0f343c383cf015201a4235840714e20d8c0c68a5f096201441fb8a34879f0ff45298a50879b12bc2568195069a014a1d3c0b1089e0ff2034c3870b4a0d2c0348747031a2624258834d074e12f425f8363034e06ac0028251053e11b423a814d07ee121a1d3c7690dd215ec1e7840680d3003c1a38068870f169c08bc6fb022d0cd649684850e3a176c1d68548863f2cec2034287879a2bea08bcb2d022d07262e382d4828b006c39a413f8ade15c4002406994e212f40348afc822f094c5584031850600c401983b1074e0ecc0a28117059209ac0c2813e837f154c4084117806200cc1d883b3028a23fc1418117034e06140b681630a8a13cc2d3416389a6093c0e241458152100208bc03100660ec41d3813e80670a0c3b689db165100c6141825304aa00c40198145022e06fc1a383b10a9a1c0c057826702c506fe08b8031028a09541298033050623fc2a2824f037e0e9c1d9898d080202bc1338af4837f045c018814511fe1514127854d04aa094c019828313b61c0c02980af108600ec4c681bf0669045e018814504aa094c01985a50506223c08b88ff125e07242a48703040a02bc2a482490396071401d81a906b2263425e8af90af617141c8411785060d1c1d8892f0a921c0c10280af02c500c62d2828309a61364266803107621cec1438117125e1c0c057800c820f1bbc37688b910ce0de408341179686045a143c4d9099a0ec41a784d30a8a275c1a28117096e02bc01d8aa2806300c40e4c3a704aa094c09fc74714e20cda018c4cd09b2134c12a82530b4a0a0c4ed80310a8a24bc2a487470e060924057803b154612e425b8337027e07241c884610886103c21541c9954a0c8209fc5c507221d3c481403193b6136412a82530506045c05880af00a600ec1248aa3035212e40188337070e04fc00241bf865204c4086413f829a0c7c09f8406828b045c1338253016214cc05780a9050600cc0b1814500a609240e5803b06b2263427884bc82c70ec41a1805300761a8a0a2cb0500a20e9c26f8337131a12ec01d81c8822f14a4582811709ca0a0c52788bb081a153c2b084de822f14a41418a4f0b7e14b42998287125a197c1398adf04aa1d1c0b1840106860cc458384c10ade06fc4178145022e04de09b831e8a53007c26684d30506293c575854f07620fea125c5610a520fac2cb41478ac2134c0a384be83ef10c42e741479032051c127824b046215842d5819f0ee219f429381f709f119f640c85ab04621f8c0cf867c8ee31f8c2df867d90361dc433e8b00828f134c2b088190b2a166c2808527128e0f941f6881b0fe2266c002814711aa067c5a985d1141e0aa43f1824f0b56217c19287ad05ba104443d48d589a60f7a3eac5670aca00123cfc35f15a629e234fc8710645155e1fc83fd069202c4029434186821f842de86ad0fc50d062d885570faa2d343ee85ab0efa1cb43778b55117222243f189ed0b8a170c3eb87db08ca259c21884350866012c34f89a7068223843ec4557969a1f742d5877d0eb21cb435687e30b8a16f42e187d70fc21f6c5a785050b621bbc37a88890dba27b42328ac3086210d42198a050c361e7c1ec85550aae23521ecc57f0b020f6449d88d5953623544104b5585e62d343ee85ab0efa1d6439686ed10ce25443ed85bf0b8e1f8417b87d696a71b9c3824b4d8d5a1f8c5a682dd0ac62d4623585f6969b2d345a7c6850df216c25a6c6ad0fc62d2e2d58b49923609ea5a3c92b069d1c7e38f8634835b05840d645e9815e0aba08ac5a5140a29fc1d78114862b009c014827c843b17a410e85ec84b311ac12c8a7d080e16dc2dd82d9096a135c14b83150bed11262df85df08a611225a2c3b107f12d0e058853296830b3c2ee4a1785e620e24dec5330bc126ce2de888e9107093c26e8934801316b40104007889a285a002c005000e00243a3426185d20982113c009000e0014441822708b226f44d98ad0923327f422682070d3106661f3819888ff11fc48c4b3f916a030605882ae805f030c06088d1005d2cf6202813d15f52cee1e68afb027a102a596c253007a29c45964a4d949a1dc2534c84b1182030c5344b39859214dc2ee488d911a16c259bc347080227ec259411f8df619743a38347023e2692510c94914412cd62e184f68e571cac40d4b338fe61fec28587f4966302c41fe4b0190ba09e2391cb010e45175615685d48e170d54174870a965f031c596c13d080d0eae2d683aa801b102c203813d00192cae09e808e96532b5402948ed89ae16da006c08f018e0ff40068455069d098615d82608daf23b436b882a871f2be41c74aff88f2101a381c9db150e014a27fc40901862bfa0b5c16b0b4a1c0c27c83a709fd2c9e34080fc823f1e1c2598195031a29141d28052823b047c08e827a964b1c44373c8a90b6114ae29586e70b292c8e100820706491c06218870096431bbc2d84b1f899a1aaa58ec5110a261872302c60504f12c6e29d859692c3069c4b04aff800a2bfa58cc167035921ce2d5887285b720fc0c88052821b0c8419389db040e043416d4b17855625fa58ac7790e1a1dd2589c6f50b61) (q (ReplayFast.packedGroup 6 0x16ac48a869f0e5602ec10e85ed05f6111421a888d01ea108c1bf89f8817718bc1f28459121627e41c983a50909017e1f28383078e10ea001c2dd0c5e134c34c85cb064616c4376853510ce1bbc31885ab0afa0f4c3b08789000609e40d1805f0da61caa02fc7ff0a3e0b7448a85cb0b8a0bfc5998005076e189c15b854c80071ffc28f873905ba16ac2e5891502320c0c2e28b330b62039c02f86ef0dda18c4334853505460a9c13c827b0b9a0adc0ae80bb0252108c210832d00050f4e2e582dd0b5624542b3872b0b8a0bfc5998005076e16c437786ed07a618c4334853501ce09ec15182a702521734274842287a7142c3c287350ebe144c2d586ef0dda18c44b3853504f2068c0d083d30f320adc151456785ba16ac2f288f506061bb4454811910ce14d410b88a30a4e0adc1e943238b9618bc2d589150afa082c19182dd05fa1cac47a86ed1152219c29a88a311f2111401f82b7042e120a191c5cb0ace0c8c39545678c5e159c5a8432391ea1bb4433853511f20c8a241c7610da50c8e31788f50dde22fc123820b00d624542808ac907d6248c22280f10a7e014c38582c506460c9414284810906292c1fe492391ea1bb443385ab05e6228a48ac51d0a221ffa483c8490c5d226e22583fc91071f544c888828b2b172c2ca85b716191656317850111360d8c441814d111e0d7c3d284090b96122406186c911921cac2088a47114a0934376859510ce2872464c2ff14c9226e280862f080e223e234846d11071f5400282470b291fa63768535123d118e205840701860a1a017c36106c600ba222c3d30ffe147c31343d38a26142c576438387ca0f4c23180230706111221dc43b00461116029844515991e963f4850b0fcd1c2e4fb87c88d931e9428587a28647276c191832102a20934029469f88de17da32ac46914f908b60a6822c8c0316fc44741438242050a29fc2c312822232293c5ab1135137622e82ed0bd9103e4a58a470b9206240ed8aa6880b22441fc83a70c6a0f461d483c2878b2aac2d3409582a202520efc35f158d01b6128806d078a077a19ec3bf04261892199caab04e10bae097808e8447093c1f684dd1106167429385370a7e22d444081dd959a05441e8898b064a08bc00241c3919214dc43889830bc6064449641698ab60bac2f540d78caa069206ac6b9093e12740ba833c81a70abc2d38915012e05940b485e5016a11341fc833908b21184234846d080a0a1c0028333007a13144b181dd01ae034c06a85510d92088c0e1860109c20d2434f81070b62103a300c5ad0bca1c5442e85ed0e2222a42d8870b0fbd00b645e8461087200b430048e1895e0f340ca80b107fa115c22285c88e4f17f43938a2e8d5700c435548d586be0c7a466c2af089a02b44d2885303f6062c052433780da0cdc06244f38b4a061c0d384af09e605b2422c13d14d5031e063809a878709441e18469080d09862d682608c1f16b4307425384a621123a3c44d13e903b62b68b34815302a43a340c781da1d1a052c0a50e8d025e04b87468017002c06348bb889e0ff408586be914f054435f486f94521f1a422c18d02d91b4619486d1064518462e388cd0cba2aa2297c81b0b5a2aea0e4cb050c2104162928531088a171c3c3852f03920e242308825085609440828486839314c422281c883bb077458140a78e8e029c1fe4611800a15bc30847eb94da2a2a39ec2c900621772368c22114b10d164f18345139213da12bcb2704f104d612b88130b6e135c3dd84c9100204d402388d30f9a202414ac17b0e261b1433d884484af16dc26b87bb0992200445781350b8a1fdc3f5878b0ec61cf42de804711a6169c4a282930f9a202412b82dd15c61f740bd84910da2248c16b867306720cfc19d850f0d0e2c243a38ab302ae1e6209ac047102a21bc14a813490f703f415d8948866f0d8419b486f8b5a205242bc7c305d21f4a12ac25304a9213e027892f147d210e1b084bc84d30444101826905a51c2e2d6870a8ee3067c58040d981b20b623b4c8290576241a3a7c06d029a11b416c471d847a14545264575852e16ea087c10f02620b62087c2d9021e05522b9c5730aea001237dc1a7109d095612a8a7114910036203840b001a04f404783fe8137026c3a346e9933e1f22116c2ff0649087e116821f0b29043e16c804f021e28d236bc9df118a251417f80048d471a8c2378a648d4711ac3504327848e0bf4193407b967201ec45a46998f72142c3db467d82a6123a32fc5bf1379165e36e88a68af70b242f1454d81ca0a8a2a1c5bf0e3a11244fd886e897712ec16782d110a6150a25dc5bd0975150e4968698897717742ef8543125911be23784ba80ff0c8c194822100fd14a63ea821489e30ccc1e584f88147033c06880830145139624a81a4867b17fc19e861a89bf13e41e584fc898315bc4a644bb88f60012253c0a70e8d11d64998a4309f5103e408880310321f7c40587bd0a061b5a10cc46d043110360d58769097d0f3e1b0831e866f102c59e840680d301a40b3c171098e233c1d3805280d301a42668387074e16940fd8051032a059c4c28347079e02a442b8336879f1d1c0ed840c83f7291c52e416783f601a426583870b4a1334028819509660d1c0b38475066f0a7c137416780a2169405483f70e8e10340b381d7066e0d8c12880050793) (ReplayFast.packedGroup 6 0x11fc204414780e601e442a836c826f1e2c3c7807700e601e42e1879711ea1bd436e88970cea161c4c983690a02263a048c87f047d019e048843900ce0cb440c843b0c221f4a082caab0065024621c8105100e0cb440c8091026e1f4c159897f028e1f0209bc0911662251a048c5c7112a04142e585c70122153c1c282d4812311140268205058a024409b826514362a4a132c139141a2a4a09bc5c704ca169a048c201058a293c048814d026d111619688190fa610ee2018b20857f0afc21a84330c410afe2e985cf057e1474310442380a6291c45544218a8e14ec077436f88220dbc2da40bb8b8615b405d441787ca20d2207c7670e82208a05dc0bb0be51036008888281770bf405d4403917e0acc49c8402880b1b9c34a4403911226d21e9cb530b9d0f2e156888c878f041445043c1824a212a1dbc825109604f400540ff90ca161a07dc0fb01fe03421d7c7b5002e1f1a1d2c0a507fd0c0e00783028727080c0888052870713c427e40c7818a031a1bfc9b10cb108de057823686330fac18c432d8646212440a43238afa00b218cc44b0c690c0e27c84fd07960e32180c4b102c22592176ca2712f2175216cc40d000900b601685b6859f1fdc2a987f4805b132426a802c852f101c205846d15cd0a4e26484ac84ff11a4002426f85921b44135423783be065429083ff04da0d1c55541df84de077c13941f18ab2116c56841df966e2aaa0ecc92d059e115c4968853032a07641388aab068e12ca0ecc92d032a115c42983f70965071e2358488832f01442a081968303214c2f140d38aea1f3c2d587c30ef21ca43aa81d901a61f442d886ef0dda1be444488670c2a06040f887d283031f0c2ba87cf03be16ac09040d381a603662de88d708d6231448180d910f9034e3e185750f9e0a4c3e687af03be07642d5879d0ef21d543e98857038e28042a8899d0ab615642df80d30b6a1bd437686f9112e219c30a85ed09ba1164031864d04fe1f1401b88b7046e23bc0c0819f0932138425f427f86be22b413f84c481a71f3c20887c5104a034c425429383be07642ba87cf00721e743d789170fa6071c14984110f8a0d7c26886e4852716ac2a882930f921f0c3e98a0110ae15f43bc87290eaa16d4376886711461374580821b0c521b4c4b4887285271dc432741df8aea2d3c3e741d98f8e15d43e785c510ae1e743e385ab03be22f43e280b5105a24320e3c5e510ae1dea09ac191038d036e0ec84fa805b036c0168407081611b4149808f113500b62db873f0b7616dc09a80db011a00b419c833107ee1cec4e4804f152e0ea426b86350632178c29782d908ed00b604e85bb0b6e04d406d808d12960fe437e84d706c612d41b0844b148e11340598297071a024c3a785a7000a17240ec84fb0a0214bc514802d0fa504d606d808d0b6e1014225844d05261cec1b084b9026a0ffa149c407081611b40478ae7069e0ffa09acaab0152103c2d340db808e04d42dd82af089a036c24783d107f104d62db829309ae216409a808d10ba14bc16c87e3100e1f4c3ca87c085b3002401642599412100c4fe408d90b20232117c46b080e2bdc16c41b380a6291c24283a907f103661178416811b22bc04685b701b211ac2bc857710fa218c00240d988d615ac2b4858d000a12340978408811b02344488047115e11ac42480d8821f145450740d98bee0c04087408d811a16dc26b80d90f5d02365a8808d01b322bc42485bb10fa11ac53e80d904b10236469884910fa11ac4cc813b120629f43e880050f9a0bf451287c2805b1f243e687af0a2a1de43aa8729060627a456185d10de60adc0d982f3052622bc3ce86cb117210c41fc83fd05da0ce44f1809d0b42125424984a3005a21bc2198799003202dc04641b38f9a0c0c3e485150ba20adc37989e90ef21d5439487cf0366077c3e382f711e906ce3d787c511ea14543bc87550e521bbc37a82f711721b7433a87c70d6a2b1c1cd83db06a2128c2c381b306d10c0e44482fb85e61b2a176c8b91112127453a85ce844f11a4324421d85da2bca10bc04f07d60ebc31a412d849e04b20aeca4713e904b61f68a3c81030f944e240038b96000c4838b0c8007000c2e580810e5604b4094c5ab0b621bb429a81219236239205dc46f0be10206001812d0e62020450a85b081032c9405d80030e6220e42a8812d0b960d542d588a3122a18bc040844508ba04840948b3314de230438587a50822284c364408180061cc441c8551025a0d5422c862f0416020446087a4810316bc0408a7d044d02ee45286ed0a6a149c00188a50dda14d42d587311146245447c844481031044364805f88da2702001c0030b29004623888c8800718bc280832300060044040845900be02ec3c485cb0c5e16c437688670a6a000c2e2872b0a4e15f408c82f3090502ee2e585b10dda219c29a80030b8a1cac29388a9122a142c05d811902ba11142ae83c082bb172c2e2872b0b560bcc15b82168177020422c862f0646000c280801100bf1f5402f80048103172c2d886ed10ce000c2e283790e55000e001862f0b960c8c05d800501021cac23d8a648103020419180bb000a04642e58b33000618bc2d886ed0a6a219c48a845914ca1cac22d814d0a4e111421a888d05520c942c8848c817718bc2b283b70b962ccc00183230b621bb443386ef0cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x15c02a8043007e01e402081b700ea1dcc0a9807309a613343c5822f15da01f43cb85b10aa61bd43c486dd003e0b52039c0750ee606dc00487750b621bbc0398785119a1aac3c984030ef101ce2d886f50cea01d43b9846306a202343c0807300f20da419c84bf02c621ac3c941638dea1b7437788b900121dd40db80750ee60a3c02c805700aa010c01f80410aa208d403e86270f16281c0b7816280eb02343c084110b5601cc03a890d0dda1bdc43386bb019e02d443e818105e61e5a0dbc77d05be16ac03b807506161a54348868110ce185c0c0c87d081206043cb419d87ca00120cdc44b02bd060622c85ec81ff0764200834d068e1bac199408d81fe1e2c046855100fb16c4432807c82c3140c30640ff80121dd429488770f2e0fb4046855101fe1df40a6885081ff16ac1748a8312ae17aa046c009042a1dd203dc12d044614f443840478a8215ea004c00900f61e3a004c0090efa011c3bc85b10df2185415589708013011c3bc808d008201640218057007e01540048627035e01ec3c780ff0f160584576823f0f2606dc0b2819a82c303fc3c580470ef201ec3c781610a6e10ec3c9416181fe1e2c03d819d0f1d03fe023877900f61e3c04685a5008201640218057007e015400486270302081438a879280f7011c3bc804100b2010c02b803f00aa002431388490f1621640c0404782c201ec023878e80f701dc03a807b052e1df203dc161050a02340d780ff00f61e4a07fc1610012010402c804300ae00fc02a8627040a0f1c2d8878b02de1bbc444830d13062bb407f88e2861b16c437788890a02174407fc2a9106d01ee2d2807700f20b242ee850100f603fc3c5407b8b4a01ea14bc2df080a0c2a0b5c34307f105860468aab06c20a5a046c147011a1e3a0a3c849005902360b0804100b2010c02b803f00aa0024313808d0ef2051c3c9823f02d61e1211fc17b0e26231c4c9416b808201640218057007e0154004862702d61e3c0a38793040a1e2c2638983096205ac3c78b130672010402c804300ae00fc02a80090c4e05ac3c7808d0ef2051c3c982050f1601dc03988970376067c11f878110ee1e5c180c8f504b3100c377423f80f20dbc2108772840b01dc03c850501fd051e0b5878f011a1de40a381b70f16010402c804300ae00fc02a80090c4e060410286ed10ce09643cb8553142d081647a896b0f2d051e0a3878b036f010402c804300ae00fc02a89cd15da05ec1e34147808201640218057007e01540048627028e060602c805700aa010c01f804115da1c3446383bc811b02343c7816b90920c8c3c540d1816207640c0408d811a0274068816b011b0024046879304e20aa416483a50ef9023602080590086015c01f80550c4e16c4377888904e20aa447185d1127e1e1428089830f15019e00183d2801306bc046800900ce22143c7807300f206dc45286f50dba19d4102835106da0d7c3c0423580ee01e42a885610b0a1e2a102c975097a08fc3c541b78f1e23543c0801d08221dcc09bc28502a60382033c08d00ce1e3c09b8785028e1e2c292819d930605860b783c6828f01dc03c83c70b6205bc37a8597095d04de033878f06fe1e4c03b80790b621bd436e8137046a1e2a09bc07700ce1e3c039808d026d019e1bf879310921e2c3be8147055a25c2004c37f0f2601dc02c805700aa010c01f8079008205843c5800915da14542c3837f0f26019c3bc40ff81fe16c2004c1610f1600243bc837f0f26023403b8079095e140420186d90b0d05860048161130e1e120b0c77906fe1e4c0b0819f033a100c32c419d82f601dc03981b682c302341ef40098ef202340d7805900ae0154021803f00821ac40048aed033606740b08051040a0c043c5856108ea130a180c37f0f26023403b80790a2a0e0a004c37f0f261de403b807500121df415d830d08061a4a149c52507462742004c1af0d621de40468009052627443c542938ef206bc358800902de0dfc3c9808d00ee01e41e3878f05260c042808383897e15442c1806788061b62004c16f09560dfc3c9808d07460f1c3c781af07061714004806687070e0c2e1800906590e8e2b0893309f60e8c5218974878f16c4430899286ff0dfc223878486ff150c1bf4147811a01dc03986950d2e196c36e814686ff007c3be8499035e1de41bf8b14828f01f443a81ba826f16c437a88970376067c1ef408d8082010c02a805700b200fc09b8aed00ee01d403c81470f1e133c3c583c70a861e4c28a8891011a1df419685870dc21854174830a878f06bc0a3878f099e1e2c020804300aa015c02c803f026e2bb43bc8b150cb2196c45f86db0dc61e4c22485bf00ee01e403e85870aa2140427c85db03f224b216ac2350f2508fe2a8807c828f16c437a8897026e06bc03b8073162a06ec4c9819f02de051c11f827105520b521d2c5b10cae25c216ac5ab0b4e0fbc2e385bf0f2e1e0c3c982f311ea1aa4446426586860ffa11fcaab06c2131420388450815051e09b81af162a051c0b5c0af0ee610443c0884b165620920a3c09d01a301cc03a88a50dee1aec06880af0ee504de09b84c90f1e01dc0398407081611ac236879714d623d426286f5033e299a09bc4b9096a06bc265801d0f02131c26483510f1e04dc0a384110ee6169c1b084c1047e05ac0b283c6847f029454883a507fa) (ReplayFast.packedGroup 6 0x2f605e82410cde18e222bc2570b621fe2224c5c504ae1fe439980f6888f061c2668a308723013c45d4321827a0e42098c24f0642005450181310fa90b9e3da85c50f81047637c86150dda14d4173811d06110e5616e89a2838f054c0e3436f8dde100c11f87c682bb1e8417988db0049018e0318670800f0fb4226848f0e8e001c56083fd02a22864029839506dd02061f6868f08de0574246824d029a0204002444590a602b41ff4443953224b220fc153089a066c56089bb07f901e6376853510ce1bbc51681a100f1103e00283e508d2273a202c63d03d10fa650c8b4687c70fe41fe806d8e3e0ea4036437b8cf61d6a1aec55b0346183a112c225163108165078a770e0a107c2d140d7840a035a181c455125a110c2df81db06050c8e1ae83e306f5095e191825687b711243fa43d9855a14544bd42938ab207a212bc8490fed03762d68256817f052c05f80dc84ff131c149419784fe292a059c04f069a065c0598400878f21c42f143bf9182209442584d10aca2cf21d2cb3f136d0e8e0b8804287330314204428985122a1a1c1c0a907f90dfe12a85a686df115429e834907d10a0616480310e7a178c2d284550065077e05782890326077a131c0b50501044e2048113024904d6100813483fb0564131404d809a2c6c0fe883e86db158c327436b8c6606421b4c41114fe1eaa19ec40b016a247a146c269096506fe14687d2807b04f401e402d805a06fa199c1ef062b040c10a41bf837e202a063c5a5018d0c36289851102910afe0f181488013002415f430b8012103a17bc00907310096012800912850356004802501a90b5600480250679095e012800904ad0b36004802510f50b2e004802507b10986012800904c10a9e0048b1c852f00242914243804a090a145c009004a117a13ac009004a1b4a137c009004a2a6a132c02500121e6207ec009004a03f207bc00901ed08fe004802505ed08d60128968803300940048018844700942fd4217804a1ae210ac0090d690816012860683ef00942ff41e9804a002441041e5804a002431441e38012009431241c9804a002430541c3804a002430f4063804a002403141bb801218220dcc0090c41012e004804a8323002430e41638012186a0a4c0090c3104de00185ce81bf037c1fc40f5948e155a06fc217069d033e2358824818713640e440a78fd216c2046c55115a101fe0a480c301bd01e600480250c6216ac415837905e6247c29388f9077e18dc031808b0112199c3448931054e07942754057859209bc03f80570b4a2d0203bc2a1054e03d4091405b80821d5a02bc329040201fa020caab015e0992014c46908da0012013c153124d0096013834b00ae1d4c0b186f5112e00a401281bb0462016c3af802700821dac00185150ec613442b0893480b7058c37a889700ae1d4c39b87550dde2224020876b00b61d440fb8a0480b7015c3a981630dea225c0128029037205bc39b8755004e01dc3ac80c900720d7c4258825033211b44ed808f007a09c202bc02709b22354013402b93161232013c1470ece009c3b1802b0dda14d40a387670b560c52015c8f5014e1dba013c0270eaa051c3b3804108761daa013c75d00ae01dc3ac80310ea6007401381370ea1009e00481470ece01dc014802500b6009c38c802b082203342da828b0dea1bdc44b86750d7606ec1b680cf03d20f6c07c807880af1d7402b81910ede051c3b380410ed602343aa83a711ea1bbc37a88890cea078c21882910de21d7c3b081c30b4a047a0f1c1470ece009401583f9140a0ce43a8841106d5070e1d380770eb2051c0fd82c50eae01a20c8c6550afa01dc3ac887d08d61d3c0f185f705fa0012046c1470ece0104180876a80af1d8c03b8759011a015c0a6846d0912066c2048407148e113c061813b06c20934192834f018a276c05983fe80af1954002875d011a01dc3ac888309a61d4c053876f004a00ac56483d507d6064423e83f906720da433a80568323051c3b3875f00821dac01480250056101c39d85b107f21bbc37a84311112225c33a85cf0372126c1b440a780ee1d64008846b14fa1a84002408d898e02342568347130605c403b8759110600443b7819100a6029c0b781870ea6051c3b38029004a06e443088f4832301dc3ac814d098e051c1268203119e0644194898b02ee0a72046c4c7095a10c41a3898302de05c43ae80410ed601dc3ac81470ece00a440e8755119e2c7c55580ab0ea60a2c3a84041808201dc3ac844d069602342f18537036f15044538852811b010403b875905960b340fd404180ee1d643af801f089a1d8402087630a0606da020c0770eb211340e185e310e2023402087528387140403b8759089a007c3b0875f036f051c3b385ab0052009c13e867f1172060613a871a811b01dc3ac844d0ebe007c3b08491028e1d9c0148027011a1d542dc876f146e1a144d6408d8ebe05ec39b88fb0cb101de03b808c82c7051c2d88766811b051c3b385ab004e239203ec24f09a6070a03cc6090c8d01de0a38b4f0ecd01d601f857913dd01ce26c835f08c5016623c899480af00a40138683146d01562688722807f11bc542400980121dd401f88ed0f1d00fe01f819f0b5600243ba81a9034e16c4376853504fa02d431d8408808714dc43889b680830fac4ee403f811a00243ba807700b2)) (q (ReplayFast.packedGroup 6 0x2224318874c81231bbc50a88890d3a0852046c2570ff2001c1e587d6810b012c412408182d60e0a033c00708921f5a031c00701061f5a025c46b08b21ff400387d704ae1fe42d588f2808f0aec15e80dc800f095c3fc80470ffa012c00384590119011e2358007800e1ff412b87f9008e1f1c36b8a5508bd001e003804700c61fec3fb8257010a1fe2031c063000e1fdc22683c7003e296c068406380ce140404087fb000e1fdc12b87f90096154402387c7060a16ac37786f50dda02ac45c86dd10ce054429988530fea1fcc1de88eb12a21e342c083b90256084403180908157140404087fb000e1fdc02585510dea1bb436e88670156122c1ea857e8157001c3fb82570ff216ac229892d0a662c8c3fa82dd12a1020600387f70096154402387c704ae1fe41e985b10dde1bd437688890dba219c47485d1058603c2003c04b000e162405587fb010210c405b848b029a1f5205bc04b08b202dc3fe856b08dd02de025855104ae2b443fc40ab8b12162c29e88b510e2114c0ee4081800e140412b83d30ff1001e00387fb008e1f1c12c82570ff202ac3f288f501021ff2003c04701561f941f680b70cfa001a05bc0ab0fca0fb4496824d09a21672055c04b0faa053405580b70ff611340af83c6816f1fcc025856102fe1fd2055c0ab07461fea055c04b04ae1fe402387c70ac60c043fe404b81561fec02580470f8e100c37782570ff223d45a887fc8157012c05587f7016e048c0cd80f30902163c192419b824602ac3fb84430bc622d40a8848e824702ac3fb887108a20fac29e85990636123a05bc0b710e211441f5853d09160c6c2cc40b7816e03cc45a858f0cd903ce1f58a3b078e16443d840b78886178c56688b4815703cc05b80aa81a31fd412b87f901a21fca055c0ab0ff6012c3fe8a550be502de3fa8257016e1fe2079c0ab003e1fea078c2570ff216ac39989a9107208cc078887f0b0103c60b182230c1902ae02380ab0f8d02de47a886912e5012e16e80470f8e095c3fc85ab035a1ff402587fb080619fc387802591f2149c01240858e660dbc033c25711ea1fe2025c1ad0ffa019c16e804b016e1fdc2cc8443116a2b3422c8084816f012c0d687fd05ba02dc12b87f901e21bb447a40f184ae1fe407885ab10ce14d44a885ed0fea11642df80f3125a1acc521864281e7178c24581510a6503c612b87f90b56013c22885e30a661fd45928950816f21c41888451091d012e0d687fd05ba095c3fc80470f8e16ac0cd804b055221c41f587f700ba23d437786ed0c62219c29a893111f20bd44518af101e61014091404b808e1f1c12b87f90b561ccc0dd81b10fee0fb43f286010086107c4db87f50fe61e8428088b50922104407888a50dde1bb445c86890a6a1c6c3c68af1067e0cec02580b707e906ee22883ad0bc506c62be825104ae1fe42d585b10dda14d413c819f097e0dd4262419b84ae1fe42d583e507c21fdc438819a835b06b42de8886835b011c3e387fb0157100c377845680cf095c3fc80470f8e0884033846f1206117a033c06705ba095c3fc80470b561ff40d681b10fee06ec11c8951075e02ac38841bb8ffa095c3fc806703621fdc1ea823105ba011c3e387330ff616ac47a86ef0dea1bb444488bf0dba219c29a88e90a7e161c50888a311f2146415f41b1808e1f1c12b81b10ff106b603383d5061e095c3fc80470f8e06b40d8c5910b1e28ec22f41ad8fe608c412b87f90fee23d437a86dd0b0e16142808515059e1fec2df85e309f207d4496419b91ea1bb4433895107b502ae54086810c25021612b8a0b0ff1019e03382210051019e18b848c808f066c04287f701561ff402382570ff202ec2b180110c5a004c0d8824708de1a7c189830f062e09ac24581ad0862193c03341b1810a1fdc05587fd0022004c05d87f50ac6011c2cd84d1098e1f943f9817f892205fa009c3e507d600144ed86a105fa091c009419b81561ff404287f7049e158c00884d3127a166c20b8a9e82ff095c3fc85b10dde22e43f989eb11121ccc3fa813711c60ccc50340ab84ae02ac3fc41618a3a058a042c2570ff202143fe80ab91ea1bb429a891f023a02d41428153108d021602380bb0fea14142be80850fe6095c3fc85b10dde22242e882a901560a14034415d800a0d8c54540ab8c5a09ac055819302a61b42055c25700d10216023808501761fd2042c2570ff216c43778889117224fc50381ef0109011e05587fb008e1fcc00f87f504ae1fe422680d187f20ce441840ab8ff60b241d287f6808f095c3fc87150b4a29540688195008e013c055811d0dda16c2068c2c901a222ca023c053125a011a0adc82510962cac1fe411d8a6a219c12b87f90b56149c0ae40e1815e07b4162828880b7224c1c1401582a6066c07089db002a016c00e411b92be0792075ca1f04f102f650f81a4810b222445c87330de212441cf831481070c1422b86ef08061fec04182dd12b2235c3fe40838556095c3fc84570df2185418486ef117e097407c808313a60c1c15c88dd0c621ccc1508ab302b6046c042820d0cca03ac31f86410c9606ec0e1817f07ae15540b040838556095c3fc85ab08b60b7c22b86ef0dda1be408e88bf0a6a185446e825d103e239415c8307041e06c404180cb0179117e21d87fa88b7095c3fc85b112ba1be2120c66b0481) (ReplayFast.packedGroup 6 0x1bac036804f00c501b6375845505a20f9c31a406380821bac22a82af00da0fe2020c063038202bc0208a2303b224b40c483ff06862a4442541d9940a0706031844d02b5049e17c832d064a0fe2031c44d00c503060cb834e80c7018c060865e80c727f40318a05055e0e941fc8339024e0034198834f07520f245258459020e16c20d5c5e11392065e198800c824f0fe415780b1074a26940fd8853079a0d345558195041a09ac1e181c10792049c0cb4155846a0792042c05b00a5018e2a18063010a02342de85a9089a28244fe884f0dd60ec41d68635015e0fea042c1ad00c606c42d682e9010a05ac4a887110d82113400e81ad03020472042c063089a28141d38635116a0fb40aa406383b2021404681ab0b7e26fc031805b0dd502160ec85bd010a02c44298a3f0bc20d3414641ab835a0a9c0b581b10b5a0ba44a887110d02244c0ec82af0052269409381ab01510a9e29b818a85271134280801d0bc60aa4284805c84e7014c49683fd02221782138c19509660fdc138422986862632084c2f90bb6177c1038317062620cc084413581622c7c26688ff069a0d1c02980a9034e04d209cc2f504520cb413940078b4a001c18b8139123909b617a82ff09ed07f62018a388393072417e8a45000e0c5c09c81fc838b2a5c1fc4187830e069c0e242318ab60a4a0e4c56f039107fe01484fe83fb001452b8b028307054c0c1854483a31a2451c418383a215241d6818283a715e458541d18492081c42f41c9860213da077c0ef03f5060e496848e824f02a41d3825303ae07ea072c30b01c60c4a030c30b08110076280816d030600742638983066a233c0c680a903d900760d6850102da00740c1818b02be06c40308151025608840e4808d01420b7c07281271455039628885130376140433c86730d0e0a8c15080e701ca139c27481d303a20c34153826503c608d41a98333065d07260dd85010b5a0ba409382cc831726dc15782691399060e00e816d035a1404094816b02be2824226808d0422088c4a887110d0226941fc834d031628fc37583a707062aac4708053031a09ac13d820d038202d40c1840903ae00a20c5c16d0a020074094815f035a2824046816b0422088c4a887110cee06c434087170c2a1c3c31884990256216c157809d055627540fe82a0803b05b4280801d0252057c05fc44d14b60f1a00ec50102da1dfc0b680610a0207241a68347098e220c0a681ff089e291c1fb82b9079a09340c5801d065202fc0bf41ff910605344478488839305b428081c9011a131c20641c9869a010c0af89db0256071e20182fa82db01842808231038e11340aa83c707d61214564802882ab282404689b7089a0fe4099c44d07fa027409980af009e1baa099c2a912560c841a78673066214d419e40618a020d2c11881c70e8e26e422689b707da16941fc848f07fa04441a483430266108c1e3839302aa07e40ff80a502da01842ce419384da09c40c981c8866b0d1c256433386721dfa196c3171596001a192c977124212a4189432184ba04aa117c2350321071e0d6816b0a060472094c1ad0a0a05aa068c003141d01c6095807102521f0a038c071038e1bb429a80d105ba1a8a068cb4b025501c63e6812b00e203442d8407185ba01c411787c506b62bfa117c12b06ca0c84208879d02a608ba190c12b0b56229437685351691071e2d8812a81a3235c37788890afa1f4423580bb152a10c40e383fd10fa034420383f9011e0dc4190413189a604c2191cb0b0fd50c6e20985c88633104c1c64007885a001a18bc427000d0c4e215800686231104003430f88ce001a185c461000d0c2621f8006860f10f400343038872001a180c389000d0bfe1c5800685fb0e1400342f98b82001a17ac5c7000d003e0078361149104c6141813081ab0be41ae406d87ee01b200dc01b01a900f6020803c809f013c18c42db8b66057a167c6c702bd0b0e1088aee857b2ab404642bb88de298215cc4db05b502160ec8084853f0da40af4015850a005214ec4d106450a6e2d68a2c85331334279428985061c0a12cc3410361095e2148006847310bc0034147828e0c2a119c147139501a60a380688463051c5864223828e1aba110c147116108460a38abc841b051c14c41f5828e2ada0eec147153907260a3829e8387051c3de41bb828e1d020d8c1470fbd06b60a3880a8337051c14d417f828e0a720b5c1471021057e0a3881682a3051c3f6412b828e1f3a091c1470f5104760a3880281ff051c27040f381520e0c28383fe81e3051c40b8805162e1efa06ec1c90da901665a880590ad60012068c87d07fa0fe404783d10641020e4f284fa80cf020c03340a18b8a001a01ecaab01420d5c01e40c7880e00f601e840a816f100c33f40ab894e031a048c3b3168902361968818810b100407f834d095628fa041c9e708dd019e2de89e700cd01de03b891e80cf17d417f88c30009018e2968303031a28fc1a689ae80972a242034007800e018c3e3400781061ff402580070fee021403387fb1232295419a4085800e1fdc04187fd0976019c3fd400784ae1fe42d886ef1112020c3fe85a90ff6001c3eb8733055a226416f80908107095c3fc80070fae02143f2808d0ff6020c3e385e90f4204742088878811b095c3fc80070fae0ba4399808d055a16c4048c6ef0122))) (q (q (ReplayFast.packedGroup 6 0x215c06989a109ba19544518a1514d207fc3e2820b04ea078c24889eb0291011600687cd0f921ebc2d886ef11121f4c39487d1060a01141e98431086610d401387c513d2013a022c00d0f921ebc2d887d30fa2000c28f851d00f6223400687cd0ac2140418287290fa201143e282b7009f16ac027407b801a1f3418287af0e521f442d58431086a009c3e2804f80f216ac2088037009d019e11f85b080ab040c24f839f03de0852013c4d1004e2b3c01c87d5053a24d41238004809f1bdc35d86ed10ce058c0c886450c66050c051404587da0f72021c169043a01060f48231008a1dda010c43b1009007e160817d1441005e2b188d309a20fb402a859b0b2611bc100888109090036033800d002e007c16487150b4a008449685d704e100860108017001a007c1a581b70af5008600b801f0592003438a85a50a6e15ec138892c803f005c006801f0086041a00fc00d0082113403d80b2801b024400b801f001a04ac08e8233002e113403d81c302f6007c00e83fd013a2442006c017089a01ec010841f009e1edc3d183f906720efc3f3800d082224341a8822a809f01ec00b8021083e04244d9801f089a013c1fe809d07f20ce403e87b90e4a1e6c08980990cfe1bbc16188a5016a1044205835f0f65026624888b9117e12743c6809f0a02031c2f1407d802e007c0bd825f0cf21b0c149897c809f01ec00b8021083e04244d9857d003e0c143e987290f5e1f2c3ce83bf0f8a013c01b890d00fa21ca043c17b092222e445f81110942096c12f833f05620dac043407d85e61bbc37a86ed1172225c4338535022217bc1f883f300fa09e413d81a3034202e40aa407d85e20bbc1378243037a07da03dc07b00cf005c033821080f7026403d807d002d031e00b82a910e2096c1cb8175045d01ee04c84d3002e01ec22680d713ba0fac1e340998266041c00b801f0042047406c808d003a06b4016844d055e0fe404c80bf06721164352871a8043036401040c3818613641af830f050d030e37d88ad0186180c06282ff047103062d3805786c2031a010c107004204943e08017060a1d2c40388150182054c02b87d3077a05ec1bd86c48183008400b844d003e03043d6841107fa1fc424b83c7125e02441e04125802e0084226801f018202643d6841107fa1fc409981248043041c010405780ae005a083c017089a21b40934099889a005c0a98183038a0f1a02bc28500ad008600b801f020e16ac22682af07f2027419c8091029602640108b108297200440487bb0f9a12440bd896f0941041e00b801f0266005c22682af07f20ce447a810708b205dc05f4113892227fc089862282670a0400b4127872207ec4298ab8824b125c42583c7125e0492060c44d002e0fe4060886d069a0e4442983c6818311341fc82af002e007c0488339018202fc22c81071149044e280895a8183054c2478a9707860dc41bb831e817f1954412811281231134502844d002e15ec04883f902b60302020c017017e0104466412385ae070a088c4910a1e05e424f410b8422088c2f54109860e0c2c08440f98a4e09d2072c30b080d037e10b823081bb03742af40d7916a113415783f90216272424783310b1212f2056c2b101f20972053c0e705c5029617081ce80db145c473405d85fe08a2027c7c508221e72020c4a50889005e06c844d0082013c00b805d0e8e0fb4247814f029622d44db83f913720b4c49281f904060d0c15786a70b3202944178aa680bb005c0278211089a0fe44d38339014e0af402e885d024e01b2053c44d07fa0fe41a180a5015a125c02985bf0a66076c27e84df0632018e185882480bb11340318017809e113400b805d011a0ff41fc80ad116a26dc0c5813280bb010400b804f089a0ff404e80ad116a26dc15480a700ba1f4a053c017009e11341fe80ad116a26dc13489cd008211341fe80ad116a26dc49583f9069e0cc420580b5014d005e02782110082113406f81b10446023409580170b7e0ff41fc80ad0cbe14cc169892b03f204444d284f909be13f42a8831901ca23da00bc16b037606b401689510c1e1c4438787170cee18540368967055623dc00b896d041e03a406b40df809e113402083fd07f202b406f85bf0cbe14cc49582d303f204444d284fd09be0c64128830b090e2a34189411193c613f206fc44d07fa02740208189009e113442e804107f20ce41fe809d0422037c1a68b2506f2116432a8251158a102206fc1dd0b62017437682ab15c6219c4a887da809f013c1088041022206c4111808d024604ac155884101bd04460278041055e027437387110312037e4f0837880c7269c1fc8339155a2c944f083aa809f018c22682af009e037c29b85e30726273206fc44d07f2065c06f406384221134020811104460234157806307f206ac4d2834d03a207042df89bf0a5a0a3413941c18256048c0d8884103810746020812b055606c20d5c3f9067201040d58127823a05ac0d6802d046613b41ce841d03a10446226812703b216fc15783f9041a26fc29689a5069a0444029828d83f213f426f8318841b0fe402081ab835604441f441ab87f216fc0d541d980820abc04e8b25038206263e981890fc507061d5865508b2044a0c4c2ab00b9049e020806385f21134157830b13860c4a020c0410dd61154502806280db049c1fe40638082) (ReplayFast.packedGroup 6 0x1bc47e85e712a90106010801f00ce01c402084cd0b561f343e987c30b621bb443381690df21854059872910ae20e450a823b114617b42a88b0b0646243c5318119009a0a2a010c43b00ce007c04f80210b621be430a86ed0a6a1bbc31888bf017212642d582df01b20aac3d388dd02b20a8203cc8150e9203da033c06700f2007c1a5807480cf019c063812b00f202ec0d6801f02d604743a181c300f71e7c03a40798422007400f8067011a04ac0fa80c703fa031c2a88a81033e02dc14d406780ce007c235882500eb11ac32a84070e9e001441e8ada80cf019c035c5b10dda021c03a406780f6019c035807b00f2019e21d872900ce1f4a03cc0c9004216ac072806106c20d8c54881ff012616c421d87d300f21eba049c28f099a09140c3409187a2121a03dc01f102a007c0e387cc80d70c2c00f8303017e0ff202fc12f001501360f88091057d00be28d858103d6174200fc02f003e158c263836d109a2d44547889c8087017c207402f803e00bc04a84c7109a0d2c1e7804d00d611b40ff84090076066c09780c5088e010c03d8165012501ee263807b09110136263884d000a266c021804d012700342d3404d898e213446887d5079e024c04b81ed07fa102423e804c812b007c263884d02e202543ea8005106a12fc123899b043e10840bf810c812b131c0a6846d09121024523807b02762b9203dc44f107d00be00f84c7005e0c2c1e7806102e20c0c301831304ae0bd41c7402f863e00bc030404384fe1ac44c3401f804204ac08e80430b3e01ec469816d003e06c404c8122803f234c00f81ac80f70844021c0210256031c00e8043080619fc09081b08087008400e88d3035a0474095801f818e00ac14a81c2803b0084046801d00f6008408e812b0362031c110816b0a2a28840ba88290dfe219c38486150e0e1b74021801f0cc605a4172872712a2075203dc01d0042031c11081b1011a04ac08e81bb0afa100c17286930e1e17b44a985eb059a087416a821302f605f4120403591f201ea00ec021011a00d4010801d004204ac06380950bf900d6010808d023a00d40b5808d0256031c56b809580fa1bfa01ac035004204ac08e80c7056628840bd8077038500d6010812b023a031c0dd851502d6025403b81c302f6100c40e82f30cb21c3c21a85ed0bd6228c01a845d036a07a204ac30306160bd42448313012a1022006c00d06350496006829e823700341a24115801a0452086c00d0219044e0068b0e8213003416d4107801a14e207cc00d0a9503c60068aa081d700345574065801a019206cc00d13b1035e006874481a7003440640c7801a057a05cc00d0fc102ce00687d0814700343d5409f801a204a03ac00d1035015600687ee809300344024045801a1efa01ac51f02c100ae26985630022093c2cd899b0339009e26883ed004e011452382070402166c3ea814d00550086006803500aa0084038403580aa01c42d886ef0806003401a85b10dde22e445f87650dda14d42be805500e216ac02480b3014600343778631117e22e40508b0f101a127c3c6816f02ea232c1f8823508d6195443e80cf080e1fbc0368191001a0d8423580a104ca0ac404f82a505461eac0e682dd00ea07fc5488a4109722a9a059c00d155e028e05d81210fc1012600680710f7e0ef440680bb009100d601a8055087601c201ac00d00aa204c01a809992c2134c2b18b510caa21f419b8834806b003402a88d3161e01c42fc82cf001a1efc2d886f5112e1bb437788d3101a143c286874501e225fc158803480ab003402086ad00a9024628c843307a5021e2d5807d8a6a219c1798996808f0ba40234049801a012203dc2f30536228c075811a80ef134c1e7856112ea2c144878a6300520e6202ac43b1035012607887e0808b134401383ed1356291a01ac00d102622e42d582970372124433884a103e60ce401a80450fde00dc043862a808b13441f6837c808300343e887290f921f4c02281af00aa010414885150b621bbc44480490ba1010614885150b621bbc44485d1020607c42198091052210cc2d886ed10ce284429a86f50dba1bbc33488b90a2a16ac0f781eb140e17642c085a1092623e402081e50d1a085c329838109ca09e413e85e70849015602287d300ee015442b800d0f861f2439487d10b5616c437786ed142a222443389a11072228c03e40558f9a134c12785b10dda01ec00687d10b621bbc44485d10552173c376853510ce22e43e687c90e520154374849111f2149c2b082f5049609d4295805305ba19b203bc7cd00ee215c3e187d30b5616c437688670a6a1b341aa4077808a06bc3e987c900ee003439487d10b620f4c3778433086a22244f480918b621bb429a88670dde22e42d581630ca20bcc14d852701d6069203bc00d008a134c3e885010006158450140458f92011400687d1052216c437788890a2a174439487d300ce01263768867142214d437a86dd0c6222e42d581030a2a0154248849511f2010431e86630d3610dc02481d505e601da03ecac30a6a219c285851d02921b3c293855e808b01142d886ed0fa601ec00687d10f9216c437788890ba20f4c376853510ce22e439480550922013a03dc00d0a6a219c3e487d10a16013e17988f901f1011600687cd0f9216c437688670dde222445c87d30e521f442d580450f86)) (q (ReplayFast.packedGroup 6 0x40098055000a000c00c802b0b6a1bb429a85ab00ea004200ec01b163e00c400e402b803601a4092887d0caa11ac0ff80ef068e2a44025819503ae27ca00cc01b0002004c02a8049000a027c2d886f70d761bb429a86f50dba1bbc31888b90006028406b85ab0056010402280ff04aa010c2d083f307e201b41f780d301d60424078811102e6006419c81f704ca29fc0518037059603ec2aa826f0545010e34481130ada0e5430240418002000c002807b0b621bb429a85ab002100ae00d80550822028c09280af140a11ac19c89e303da012c0788a5301d9004e0678002800b000400185ab0b621bb429a8099000a004609080b8800701ac000cb5300020104009802b0006016c2e784310036281402c40018036010400980a10056000c2d58501163e00240088abf05be16c415683cb142a1bbc37686f9111218c429a86150e9a0a8415188e504f2106c000820f0c56052433081e6802700ac02d80410026010a00ec01b163e23fc0ef80f907620d1c01d8053155604d4103819280270104015805b0026141400e8046808700741e940138082004c015805b0b621bbc376888910ce14d4039804f008608fc156872c808700742e940418036059c001403f801a00be1c3801a8057006c001802100d1009600d834d13b60d1c55580b10152014c0c6837304d60c7435f402180360a1411b401380360c0c50280690005004628c8511101100262b685c30049000e0098009000616c41e986ef086222e444485d11252283c0c087d8800b00442b1846b16a2010435082bb000a002c1b18a7b0989004e010805b00ea008401580128043002400185ab004201342d883d302061bbc37a86ed1172222436e8867028a00fc032892915ba154c4758107005e15fc20a82f6807f018c010800900b601342d886ef11720ad4001814507a610c400f831501fe0f3c1fc8397069d00860048043007e002400185b10dde222450780210fc500fe01f80638012010e00183d3003610c4004800d00b6197450280c101e500fe5a9801b0012000c02d85ab026e174421882a90206281401f85b10dde22e401088070fe20b9c40787ad0e42281c248833907360cec34484010032027404580cc804316c401086ec807f006c01881308013016c01f80090b621bbc4448473003b10c400d8a0507c5002600d803f11a615842be801d09c616ac42e80770b621bbc37686f9111218c443385350c2a0e9c4a3802504b2010c3a488070f82283c156851f001209e433382a1041e06840ea404390560de445184dd08b20374204821b04c500fe05d801b0086018c02d80ff04aa16c4376853510ce1bd433a801d09c6169c01f804f063e0d4403388070fe21f043d68291082229d44e340678b621bb429a80928087006c141805b00c616c4377888900ce170c2d38043022d019e02d80630b621bb429a8867003a138c027801f08620a441e9873500fd007e00d83a7003e19541418a0507f200ec1e88219000a06a4539404f809e2052031c01b00ce2d4c03c40238036018c011844b13b501e602d80790ba60aa4011c01b0ac2018c523824d00460dcc23e890b01e501e602d843100c7006c03b85610caa0ff41fc89e309f608941ef84c513021cec05483a90432295a012c01b09f20f141128980803b018c02d85b10dde222400e802508e501ce03c87e2804b10c417a830b062e0e84242400780362aac17f8025058e001a00ec5b10dde222400e85010b9e10c400d82f5140a0e1a00ec01b00c6016c17a801d01fe0dfa00ec01b05ea007404385a700af015c08240638036158417a83c51302210c17f84d3044a20ea02dc0cf0036016c031800d007a169a037c2f500e6030a02dc05b10ba16ac412884b027a04fc4f885b080b7006c49b805b0a0201ba02dc05b0696000c042806f80360edc037808080b7018c042805b007200a2049c23f0002247a014c01b06be20944258227033200a423683a708462b9c18c857101b5016e00d84d900b62aac1d3842306b208a425e801f058a092427a820880b7006c26c828300661db4225834907ce016c00f83b5034e2b84487405d80360bd402e83c4810f0bd402883110391021649b801a80ff145411f880680e3233c00d406f88620f4a033c3a7128d009e00d8027006204b202cc01b074e07ec02883c300b21194218863480b3006c2e1811e809b16c44458790808f0f2c3ee4043803602bc01f8a0514fe01fc21881370ae6046a020c01b050a054c19380428027006c1d3801508d621f431681b3058a0934116801300b2292c00589090dbd00fe00d82850229009600d82ff0271008617985ab10ce14d4012401f8036063c0c28a470109007600d80af140a0c2418882888037008403381b10256031c2018693003e05ac16f89d30386006c1a58021003a02340e984cd00ce21f432a803f079e00140cd803b088e031200dc021003a023405080c7003e05ac08e851500ce06c453b80e9025620a438286770e12185446f80ad0442029437f8687014e0b7c44f86810d8224043b4801b0c8a19440a080bd019609da00ec5e5003e00840b58067036204ac0dd80c70b5a088c00e826101fa126433b8681008e1a4c348888910ce209c46c88e902d2228c47c851902020afa010c0210b621bb437c88670c2a01043d7802100e21f4c00f87cd00ce1f0c05985ab037e) (q (ReplayFast.packedGroup 5 0x2605080078006002c0008005001a02340168007069600740e1800903621a2c0854009800e0084001803f0011001e0058001000600140358007001a08cc08e800904220234016897305e6253c1dd841909d90026005800300d60004003806d001a0014046802d05e625cc3878889127e0adc4f6821107760bdc4824007800600040d64005800601ac00580010251000e006800100d600140e18007036208f45268003000a14040044003801a01ac0008003000a070c046821105e6001c0d882ad047a289c06a86b70d2a1a4c34881cd0d0218c44338a0111ca216c49888a311f202d40cf80e3011201340a3832b0096013c04d40078016000c1a5802100d200bc028801900c614c42d2804107ee0092001c00d00d60004001811d000a070c05d871d0361000e035800d0002023408e80050386001c006800100d6002c002800301fe023408e8515001e0154108865500fa019c35e86ff0b9e10c41fc833907a2128c10c816f05b1000e006806b0002023408e80050386000c003c1b105ca0f62001c05d000a000c412884b010a11b401c815b00ae023c0228028800b234c00280470f0e00dc26683470096169c5828299015613bc0ae400580160004002811d011a005410880170362004c0038010802f01ac006806d06ce29dc47880e701d2037c102400789b22352002c00100de0234108806b001a000408e8015035e00140d8810f06ce1c1437f855b0d821a044338034800b004c0038031000a00ec043802b00660164029801f04da092402184b703950056006806b0002140428a804702390036005800102d5002e00584c700e201a2005c015001a158c00b887d16a204ec0054017801a158c00a80cf10fa2d445748066801b0004046800d000201ac0d882e5055a0efc36588890c62283c0688899054214042b08431039a020a006c027002a005c011800d00b6030403340238092009c4a38022802f0c2c181806107fa0bac2444015802a005c235801b007a101c225872e802b000400a808d036201ac172801b0e021b2a039c06b1466283a036c001037501ae00080c680d301240fd401b940a006a033c0f3003501961c1801a802b005400d406395b2006a02dc65d00350166082801a80af03d400d405584aa006a027c0a900350136129801a80972aac00d4049874e006a018c0310035011e58f801a806700cc00d404594a6006a021caa30035010655a801a807b29fc00d403791fe006a015c0b10035007e133801a8033065400d40138506006a008c01b0022007c523844b058a015c56a401181c2006a003c01b015e001600d8031010e00cc1448309000d000e01e801a8003) (ReplayFast.packedGroup 2 0x18005000e002c000800d00d600440078009003a070c176807503610046003800b001e0024218801b08d621f44d283f900ca017c04840098002001c005800f00ea06c4001800900da00140358001000e0544119811d08d6101c039836106720cfc19d806707f2055c52381e104ca29da007c0cf000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476771 : (runProg 6 (evenMask 217) (s2476771,get4 s2476771 0) p2476771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h29 h52 h58 h61 h64 h91 h106 h107 h108 h112 h113 h115 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2476771 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4149,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1099 70),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3320⟩,⟨(R u71 (R u70 Z345 70) 71),(R u27 (R Z1348 u25 25) 27),(R u112 Z2470 112),Z3575⟩,⟨(R u6 Z651 6),(R (R Z1581 u91 91) u93 93),Z2753,Z3874⟩,⟨Z870,(R Z1875 u5 5),(R (R Z2881 u52 52) u64 64),Z3991⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1144 71),(R Z2299 u61 61),Z3378⟩,⟨(R Z443 u42 42),(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R Z2565 u52 52) u58 58),Z3642⟩,⟨(R u7 Z695 7),(R Z1635 u128 128),Z2776,Z3901⟩,⟨(R u27 Z900 27),(R u70 Z1935 70),(R u57 Z2926 57),Z4023⟩⟩,⟨⟨(R u6 Z256 6),Z1186,(R u106 Z2360 106),Z3446⟩,⟨(R u107 Z504 107),Z1499,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3778⟩,⟨(R Z761 u48 48),(R Z1715 u42 42),Z2796,Z3933⟩,⟨Z986,(R u71 Z1988 71),(R u121 Z3137 121),Z4047⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1294 u25 25) u58 58),(R u112 (R u107 Z2409 107) 112),Z3517⟩,⟨(R Z579 u108 108),(R u29 Z1536 29),Z2699,Z3832⟩,⟨(R u65 Z821 65),(R u115 (R u107 Z1786 107) 115),(R u115 Z2833 115),Z3969⟩,⟨Z1057,(R u112 Z2039 112),(R Z3209 u122 122),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1105,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3327⟩,⟨(R u1 Z379 1),Z1415,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3591⟩,⟨(R u70 Z667 70),(R (R Z1610 u28 28) u64 64),Z2757,Z3879⟩,⟨Z876,Z1892,Z2888,Z4005⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1152 71),(R Z2324 u105 105),Z3385⟩,⟨(R u106 Z457 106),Z1481,Z2583,Z3670⟩,⟨(R u7 Z704 7),(R Z1639 u128 128),Z2782,Z3907⟩,⟨(R u115 Z931 115),(R u70 Z1944 70),(R u57 Z3000 57),Z4029⟩⟩,⟨⟨(R u6 Z263 6),Z1200,Z2365,Z3488⟩,⟨Z527,Z1520,(R u115 Z2675 115),Z3806⟩,⟨Z771,(R u106 Z1730 106),Z2802,Z3937⟩,⟨Z1001,(R u71 Z1999 71),(R Z3155 u93 93),Z4056⟩⟩,⟨⟨(R u71 Z310 71),Z1312,(R u112 (R u107 Z2413 107) 112),Z3534⟩,⟨(R u29 Z599 29),(R u27 Z1541 27),Z2710,Z3839⟩,⟨(R u65 Z832 65),(R Z1822 u52 52),Z2840,Z3974⟩,⟨(R u6 Z1069 6),Z2049,(R (R Z3232 u61 61) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4162,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),Z2243,Z3335⟩,⟨(R u65 Z399 65),Z1419,(R u57 Z2493 57),Z3614⟩,⟨(R u70 Z676 70),Z1616,Z2761,Z3883⟩,⟨Z884,(R Z1902 u69 69),Z2904,Z4010⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1163,Z2329,Z3403⟩,⟨(R u106 Z466 106),(R u29 Z1487 29),(R (R Z2591 u113 113) u122 122),Z3735⟩,⟨(R u71 Z720 71),(R u65 Z1670 65),Z2786,Z3915⟩,⟨Z952,(R u70 Z1950 70),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4035⟩⟩,⟨⟨(R u70 Z279 70),Z1212,(R u112 Z2369 112),Z3500⟩,⟨(R Z553 u28 28),Z1526,(R u115 Z2679 115),Z3823⟩,⟨(R u112 Z781 112),Z1746,Z2806,Z3943⟩,⟨(R u29 Z1019 29),(R u71 Z2004 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1320 u122 122),(R u112 Z2418 112),Z3550⟩,⟨Z633,(R u29 (R u27 Z1546 27) 29),Z2729,Z3860⟩,⟨Z847,Z1826,(R u115 Z2845 115),Z3978⟩,⟨(R u6 Z1077 6),(R u57 Z2081 57),(R (R Z3258 u123 123) u128 128),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4166,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),Z2281,Z3372⟩,⟨(R u65 Z411 65),(R Z1423 u91 91),Z2541,Z3619⟩,⟨Z686,Z1625,Z2767,Z3895⟩,⟨Z894,(R u6 Z1920 6),(R Z2909 u128 128),Z4014⟩⟩,⟨⟨Z188,Z1176,(R u112 (R u106 Z2356 106) 112),Z3427⟩,⟨(R u27 Z480 27),Z1492,(R u115 Z2630 115),Z3757⟩,⟨(R u71 Z727 71),Z1693,Z2791,Z3929⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1967 7),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4043⟩⟩,⟨⟨(R u7 Z287 7),Z1269,Z2382,Z3509⟩,⟨Z559,(R Z1531 u93 93),(R u115 Z2683 115),Z3827⟩,⟨(R u1 Z795 1),(R u115 Z1775 115),Z2814,Z3953⟩,⟨Z1034,Z2017,Z3204,Z4095⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u27 (R Z1344 u25 25) 27) u28 28),(R u107 Z2425 107),Z3568⟩,⟨(R u6 Z644 6),(R u27 Z1552 27),(R Z2748 u113 113),Z3864⟩,⟨Z858,(R Z1847 u108 108),(R u115 Z2850 115),Z3983⟩,⟨(R u70 Z1091 70),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z3263 u123 123),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3321⟩,⟨(R u1 Z370 1),Z1412,(R u112 Z2476 112),Z3577⟩,⟨(R u6 Z653 6),(R (R Z1586 u91 91) u93 93),Z2754,Z3875⟩,⟨Z872,Z1880,(R Z2883 u64 64),Z3997⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1146 71),(R Z2300 u61 61),Z3380⟩,⟨(R Z446 u42 42),(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R Z2567 u52 52) u58 58),Z3656⟩,⟨(R u7 Z697 7),(R Z1636 u128 128),Z2777,Z3903⟩,⟨(R u27 Z903 27),(R u70 Z1938 70),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61),Z4025⟩⟩,⟨⟨(R u6 Z257 6),Z1187,(R u106 Z2361 106),Z3469⟩,⟨(R u107 Z507 107),Z1500,(R (R u115 Z2645 115) u123 123),Z3780⟩,⟨(R Z763 u48 48),(R u106 Z1721 106),Z2797,Z3934⟩,⟨Z998,(R u71 Z1991 71),(R u121 Z3142 121),Z4050⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1295 u28 28) u58 58),(R u112 Z2410 112),Z3519⟩,⟨Z580,(R u29 Z1537 29),Z2700,Z3833⟩,⟨(R u65 Z824 65),(R u115 (R u107 Z1789 107) 115),(R u115 Z2837 115),Z3971⟩,⟨(R u6 Z1063 6),Z2043,(R (R Z3210 u122 122) u128 128),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4159,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3328⟩,⟨(R u1 Z383 1),Z1416,(R (R u112 Z2485 112) u128 128),Z3593⟩,⟨(R u70 Z670 70),(R (R Z1612 u28 28) u64 64),Z2758,Z3880⟩,⟨Z878,Z1895,Z2889,Z4007⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1153 71),(R Z2325 u105 105),Z3386⟩,⟨Z459,(R u29 Z1482 29),Z2586,Z3690⟩,⟨(R u7 Z706 7),Z1640,Z2783,Z3908⟩,⟨(R u115 Z937 115),(R u70 Z1946 70),(R u57 (R u27 Z3003 27) 57),Z4030⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1202,(R u112 (R u106 Z2366 106) 112),Z3491⟩,⟨Z528,Z1522,(R u115 Z2676 115),Z3816⟩,⟨(R u112 Z772 112),(R u106 Z1733 106),Z2803,Z3938⟩,⟨Z1003,(R u71 Z2000 71),Z3158,Z4058⟩⟩,⟨⟨(R u71 Z311 71),(R Z1317 u122 122),(R u112 (R u107 Z2414 107) 112),Z3545⟩,⟨(R Z602 u5 5),Z1543,Z2713,Z3854⟩,⟨(R u65 Z835 65),(R Z1823 u52 52),Z2841,Z3975⟩,⟨(R u6 Z1071 6),(R u112 Z2051 112),(R (R Z3233 u61 61) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨Z35,Z4163,Z35,Z35⟩,(R u7 Z1120 7),Z2276,Z3337⟩,⟨(R u65 Z402 65),Z1420,(R u57 Z2496 57),Z3615⟩,⟨(R u70 Z677 70),Z1618,Z2762,Z3884⟩,⟨Z886,(R Z1903 u69 69),(R Z2906 u128 128),Z4011⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1170,Z2337,Z3415⟩,⟨Z468,(R u29 Z1488 29),(R (R Z2592 u113 113) u122 122),Z3743⟩,⟨(R u71 Z721 71),(R u65 Z1673 65),Z2787,Z3921⟩,⟨Z963,(R u70 Z1951 70),(R (R (R Z3075 u28 28) u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z1251 121),(R u112 Z2371 112),Z3501⟩,⟨Z554,(R Z1528 u93 93),(R u115 Z2680 115),Z3824⟩,⟨(R u112 Z784 112),Z1747,Z2808,Z3945⟩,⟨(R u29 Z1022 29),Z2005,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1321 u122 122),(R u107 Z2419 107),Z3563⟩,⟨(R u6 Z638 6),(R u29 (R u27 Z1547 27) 29),Z2735,Z3861⟩,⟨Z849,Z1828,Z2846,Z3979⟩,⟨Z1079,(R u57 Z2083 57),(R (R Z3259 u123 123) u128 128),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4167,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2283,Z3373⟩,⟨(R Z417 u105 105),(R Z1424 u91 91),Z2560,Z3620⟩,⟨(R u7 Z688 7),Z1627,Z2768,Z3896⟩,⟨Z895,(R u6 Z1923 6),(R Z2910 u128 128),Z4015⟩⟩,⟨⟨Z189,Z1178,(R u112 Z2357 112),Z3437⟩,⟨(R u27 Z486 27),Z1494,(R u115 Z2639 115),Z3763⟩,⟨(R u71 Z729 71),Z1696,Z2792,Z3930⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1968 7),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u7 Z292 7),(R (R (R Z1291 u25 25) u28 28) u58 58),Z2396,Z3510⟩,⟨Z565,(R Z1532 u93 93),Z2686,Z3828⟩,⟨(R u1 Z798 1),(R u107 Z1777 107),Z2815,Z3954⟩,⟨Z1037,Z2023,(R (R Z3205 u122 122) u128 128),Z4097⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R u27 (R Z1345 u25 25) 27) u28 28),(R u107 Z2427 107),Z3570⟩,⟨(R u6 Z647 6),(R u27 Z1553 27),(R Z2749 u113 113),Z3866⟩,⟨Z860,(R Z1850 u108 108),Z2856,Z3984⟩,⟨(R u70 Z1093 70),(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3317,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1102 70),(R u107 Z2214 107),Z3324⟩,⟨(R u1 Z373 1),Z1413,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3579⟩,⟨(R u70 Z661 70),Z1587,Z2755,Z3876⟩,⟨Z873,Z1886,(R (R Z2884 u52 52) u64 64),Z4001⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1148 71),(R Z2302 u61 61),Z3382⟩,⟨(R u106 Z451 106),(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2579,Z3658⟩,⟨(R u7 Z700 7),(R Z1637 u128 128),Z2780,Z3905⟩,⟨(R Z921 u51 51),(R u70 Z1940 70),(R u121 Z2941 121),Z4027⟩⟩,⟨⟨(R u6 Z258 6),Z1194,(R u106 Z2362 106),Z3470⟩,⟨(R u107 Z513 107),Z1518,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3783⟩,⟨Z768,(R u106 Z1724 106),Z2800,Z3935⟩,⟨Z999,(R u71 Z1993 71),(R u121 Z3143 121),Z4051⟩⟩,⟨⟨(R u71 Z308 71),Z1298,(R u112 Z2411 112),Z3522⟩,⟨(R u29 Z590 29),(R u29 Z1538 29),Z2704,Z3835⟩,⟨(R u65 Z826 65),Z1799,(R u115 Z2838 115),Z3972⟩,⟨(R u6 Z1065 6),(R u112 Z2045 112),Z3211,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3331⟩,⟨(R Z391 u25 25),Z1417,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3596⟩,⟨(R u70 Z673 70),(R (R Z1613 u28 28) u64 64),Z2759,Z3881⟩,⟨Z880,(R Z1900 u69 69),Z2891,Z4008⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1155 71),(R Z2327 u105 105),Z3388⟩,⟨(R u106 Z460 106),(R u29 Z1485 29),(R (R Z2588 u113 113) u122 122),Z3692⟩,⟨(R u71 Z714 71),(R u1 Z1658 1),Z2784,Z3913⟩,⟨(R Z945 u91 91),(R u70 Z1947 70),(R u57 (R u27 Z3012 27) 57),Z4031⟩⟩,⟨⟨(R u70 Z277 70),Z1204,(R u112 (R u106 Z2367 106) 112),Z3495⟩,⟨(R Z551 u28 28),Z1523,(R u115 Z2677 115),Z3817⟩,⟨(R u112 Z775 112),(R u106 Z1736 106),Z2804,Z3939⟩,⟨Z1004,(R u71 Z2002 71),Z3178,Z4059⟩⟩,⟨⟨(R u71 Z312 71),(R Z1318 u122 122),(R u112 (R u107 Z2415 107) 112),Z3546⟩,⟨Z607,Z1544,(R Z2721 u61 61),Z3858⟩,⟨(R Z840 u113 113),(R Z1824 u52 52),(R u115 Z2843 115),Z3976⟩,⟨(R u6 Z1073 6),(R u112 Z2054 112),(R (R Z3234 u61 61) u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4164,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1122 7),Z2278,Z3339⟩,⟨(R u65 Z405 65),Z1421,(R u57 Z2497 57),Z3616⟩,⟨(R u70 Z679 70),Z1619,Z2764,Z3885⟩,⟨Z889,(R Z1904 u69 69),(R Z2907 u128 128),Z4012⟩⟩,⟨⟨Z141,Z1172,Z2339,Z3417⟩,⟨Z474,(R u29 Z1490 29),(R u115 Z2626 115),Z3746⟩,⟨(R u71 Z723 71),(R u65 Z1679 65),Z2788,Z3925⟩,⟨(R (R Z973 u28 28) u52 52),Z1952,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u7 Z285 7),(R u121 Z1252 121),(R u106 Z2372 106),Z3505⟩,⟨Z555,(R Z1529 u93 93),(R u115 Z2681 115),Z3825⟩,⟨Z786,(R (R Z1772 u43 43) u51 51),Z2809,Z3947⟩,⟨(R Z1027 u5 5),Z2011,(R (R Z3182 u61 61) u64 64),Z4090⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u27 Z1339 27),(R u107 Z2420 107),Z3564⟩,⟨(R u6 Z641 6),(R u29 Z1549 29),Z2742,Z3862⟩,⟨Z854,Z1831,Z2847,Z3981⟩,⟨(R u70 Z1086 70),(R (R Z2086 u42 42) u43 43),(R (R Z3260 u123 123) u128 128),Z4135⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1130 7),Z2287,Z3375⟩,⟨Z421,(R Z1425 u91 91),(R (R Z2562 u52 52) u58 58),Z3627⟩,⟨(R u7 Z691 7),Z1630,Z2770,Z3899⟩,⟨Z897,(R u6 Z1924 6),(R Z2911 u128 128),Z4016⟩⟩,⟨⟨Z190,Z1181,(R u112 Z2358 112),Z3443⟩,⟨(R Z496 u43 43),Z1496,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3775⟩,⟨(R u71 Z730 71),Z1699,Z2793,Z3931⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1976 7),(R u121 Z3132 121),Z4045⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2398,Z3512⟩,⟨(R Z575 u108 108),Z1534,Z2692,Z3829⟩,⟨(R u1 Z804 1),(R u115 Z1778 115),Z2820,Z3955⟩,⟨Z1043,(R Z2033 u48 48),(R (R Z3206 u122 122) u128 128),Z4098⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u27 (R Z1346 u25 25) 27) u28 28),(R u112 Z2463 112),Z3572⟩,⟨(R u6 Z648 6),Z1569,(R Z2751 u113 113),Z3868⟩,⟨Z863,(R Z1851 u108 108),Z2859,Z3989⟩,⟨(R u70 Z1095 70),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3318,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1103 70),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3325⟩,⟨(R u1 Z377 1),Z1414,(R u112 (R Z2483 u108 108) 112),Z3589⟩,⟨(R u70 Z664 70),(R (R Z1609 u28 28) u64 64),Z2756,Z3877⟩,⟨Z875,Z1890,(R (R Z2885 u52 52) u64 64),Z4002⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1150 71),(R Z2323 u105 105),Z3384⟩,⟨(R u106 Z454 106),(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2580,Z3663⟩,⟨(R u7 Z701 7),(R Z1638 u128 128),Z2781,Z3906⟩,⟨(R u115 Z928 115),(R u70 Z1941 70),(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123),Z4028⟩⟩,⟨⟨(R u6 Z260 6),Z1198,Z2363,Z3472⟩,⟨(R Z521 u91 91),Z1519,(R u115 Z2674 115),Z3803⟩,⟨(R u112 Z769 112),(R u106 Z1727 106),Z2801,Z3936⟩,⟨Z1000,(R u71 Z1997 71),(R u121 Z3148 121),Z4054⟩⟩,⟨⟨(R u71 Z309 71),Z1303,(R u112 Z2412 112),Z3524⟩,⟨(R u29 Z596 29),(R u27 Z1540 27),Z2707,Z3837⟩,⟨(R u65 Z830 65),Z1821,(R u115 Z2839 115),Z3973⟩,⟨(R u6 Z1067 6),(R u112 Z2048 112),Z3231,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4161,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3333⟩,⟨(R u65 Z396 65),Z1418,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3613⟩,⟨(R u70 Z674 70),Z1615,Z2760,Z3882⟩,⟨Z882,(R Z1901 u69 69),Z2901,Z4009⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1156 71),(R Z2328 u105 105),Z3390⟩,⟨(R u106 Z463 106),(R u29 Z1486 29),(R (R Z2589 u113 113) u122 122),Z3706⟩,⟨(R u71 Z717 71),Z1661,Z2785,Z3914⟩,⟨Z951,(R u70 Z1949 70),Z3052,Z4032⟩⟩,⟨⟨(R u70 Z278 70),Z1207,(R u112 (R u106 Z2368 106) 112),Z3498⟩,⟨(R Z552 u28 28),Z1525,(R u115 Z2678 115),Z3818⟩,⟨(R u112 Z778 112),Z1742,Z2805,Z3941⟩,⟨(R u29 Z1013 29),(R u71 Z2003 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4060⟩⟩,⟨⟨(R u71 Z313 71),(R Z1319 u122 122),(R u112 Z2416 112),Z3548⟩,⟨(R (R Z627 u69 69) u93 93),(R u29 (R u27 Z1545 27) 29),Z2728,Z3859⟩,⟨Z845,(R Z1825 u52 52),(R u115 Z2844 115),Z3977⟩,⟨(R u6 Z1074 6),Z2060,(R Z3237 u61 61),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4165,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1126 7),Z2280,Z3341⟩,⟨(R u65 Z408 65),(R Z1422 u91 91),(R u57 Z2505 57),Z3617⟩,⟨Z682,Z1621,Z2765,Z3886⟩,⟨Z892,Z1905,Z2908,Z4013⟩⟩,⟨⟨Z161,Z1174,(R (R Z2351 u42 42) u48 48),Z3425⟩,⟨(R u27 Z477 27),(R u29 Z1491 29),(R u115 Z2627 115),Z3756⟩,⟨(R u71 Z726 71),(R (R Z1687 u105 105) u113 113),Z2790,Z3926⟩,⟨(R Z974 u52 52),Z1958,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4041⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1263 u91 91) u93 93),(R u106 Z2374 106),Z3508⟩,⟨Z556,(R Z1530 u93 93),(R u115 Z2682 115),Z3826⟩,⟨Z792,(R u107 Z1774 107),Z2810,Z3948⟩,⟨Z1031,Z2014,Z3192,Z4093⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u27 (R Z1343 u25 25) 27) u28 28),(R u107 Z2421 107),Z3566⟩,⟨(R u6 Z642 6),(R u29 Z1550 29),(R Z2747 u113 113),Z3863⟩,⟨Z856,Z1837,(R u115 Z2849 115),Z3982⟩,⟨(R u70 Z1089 70),(R u106 Z2161 106),(R (R Z3262 u123 123) u128 128),Z4136⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1142 71),Z2289,Z3376⟩,⟨Z433,(R Z1426 u91 91),(R (R Z2563 u52 52) u58 58),Z3641⟩,⟨(R u7 Z694 7),Z1634,Z2771,Z3900⟩,⟨Z898,(R u6 Z1925 6),(R u57 Z2920 57),Z4019⟩⟩,⟨⟨(R u6 Z255 6),Z1184,(R u112 Z2359 112),Z3445⟩,⟨Z501,Z1497,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3776⟩,⟨(R u71 Z732 71),Z1705,Z2794,Z3932⟩,⟨Z978,(R u7 Z1978 7),(R u121 Z3136 121),Z4046⟩⟩,⟨⟨(R u7 Z296 7),(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R Z2404 u43 43) u48 48),Z3515⟩,⟨(R Z576 u108 108),(R u29 (R u27 Z1535 27) 29),Z2693,Z3830⟩,⟨(R u1 Z811 1),(R u115 (R u107 Z1780 107) 115),(R Z2829 u51 51),Z3965⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2035 u48 48),(R (R Z3207 u122 122) u128 128),Z4099⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u27 Z1347 27) u28 28),(R u112 Z2465 112),Z3574⟩,⟨(R u6 Z650 6),Z1570,(R Z2752 u113 113),Z3873⟩,⟨Z868,Z1852,(R (R Z2880 u52 52) u64 64),Z3990⟩,⟨(R u70 Z1097 70),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3319,Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476771 ok2476771)
