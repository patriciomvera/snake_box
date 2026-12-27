import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2470589 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792478797) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 3342663) (lf 125905692565667) (lf 125905692565667)) (node (lf 104466222637226) (lf 138550679928886) (lf 104466222637226) (lf 104466222637226)) (lf 7583965263)) (node (node (lf 647215) (lf 9372026984762366017710) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 3539315) (lf 32438613270563) (lf 32438613270563)) (node (lf 96111964126363120197550110) (lf 139653278580836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 51133398278219)) (node (node (lf 100615985504407) (lf 17114587327) (lf 100615985504407) (lf 100615985504407)) (node (lf 26941189365801) (lf 17046683653) (lf 26941189365801) (lf 26941189365801)) (lf 55530505150531) (lf 778321)) (node (node (lf 1302559) (lf 3391779) (lf 1302559) (lf 1302559)) (node (lf 12819308727) (lf 16107044881) (lf 12819308727) (lf 12819308727)) (lf 58829979639883) (lf 62129454227497))) (node (node (node (lf 1597603) (lf 139104127639781) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 3424599) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977629) (lf 12885606464) (lf 35738221977629) (lf 35738221977629)) (lf 5839151171)) (node (node (lf 1187977) (lf 16175194321) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 3506557) (lf 129205167022243) (lf 129205167022243)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 828750302635278472) (lf 139654890193088) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 13422362631) (lf 106114751766697) (lf 106114751766697)) (lf 125907840344261) (lf 1876069)) (node (node (lf 12819095707) (lf 3195179) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136297) (lf 119856968712216) (lf 66524279136297) (lf 66524279136297)) (lf 1053962173398212802) (lf 136904835915977))) (node (node (node (lf 1122439) (lf 9298240007367613317292) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 3391845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139100906021037) (lf 136352864600136) (lf 139100906021037) (lf 139100906021037)) (lf 14765695124)) (node (node (lf 84672462880915) (lf 2089143) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 10200743941) (lf 11611234469) (lf 11611234469)) (lf 11806208974138999439392) (lf 68725718556749)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 16643981319) (lf 3959840787) (lf 3959840787)) (lf 98531217785703672605851654) (lf 129757741613220)) (node (node (lf 864779649745649808) (lf 3359031) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614297269) (lf 125355600674856) (lf 136901614297269) (lf 136901614297269)) (lf 14832771277) (lf 9150666052579047833768))) (node (node (node (lf 630829) (lf 69826438291503) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 3178861) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738356244535) (lf 16107044950) (lf 35738356244535) (lf 35738356244535)) (lf 712777)) (node (node (lf 99516339658901) (lf 16980484285) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 704517) (lf 4228243499) (lf 4228243499)) (lf 4765294659) (lf 8523604055)) (node (node (lf 6241394717) (lf 3326223) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 12885426193) (lf 101716973625493) (lf 101716973625493)) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 93469629776035) (lf 3375425) (lf 93469629776035) (lf 93469629776035)) (node (lf 9150449853405433495704) (lf 128654940913716) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 7449862223) (lf 131407546245291)))) (node (node (node (node (lf 286739) (lf 62129722662957) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 3244363) (lf 125906229469349) (lf 125906229469349)) (node (lf 104466155389082) (lf 116560715481146) (lf 104466155389082) (lf 104466155389082)) (lf 101553901283135817486237712)) (node (node (lf 1695889) (lf 1974385) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3424633) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691405471) (lf 138553901154406) (lf 106115691405471) (lf 106115691405471)) (lf 12765570287955625001034)) (node (node (lf 819742003734659206) (lf 17114833145) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416605737) (lf 1187975) (lf 35737416605737) (lf 35737416605737)) (lf 55531042086981) (lf 663585)) (node (node (lf 6375612447) (lf 3309861) (lf 6375612447) (lf 6375612447)) (node (lf 12819292327) (lf 16912449553) (lf 12819292327) (lf 12819292327)) (lf 113813212455107) (lf 66528037642313))) (node (node (node (lf 172037) (lf 139104127639725) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 3391835) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570810925) (lf 128655746220096) (lf 68723570810925) (lf 68723570810925)) (lf 102157552558725185994768402)) (node (node (lf 1204243) (lf 16175145169) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (lf 9371810785588751548574) (lf 6241869909)) (node (node (lf 32437673631771) (lf 3162371) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 704519) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8412634141899923931268) (lf 13134568226422340206660)) (node (node (lf 14966841503) (lf 3522861) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023605) (lf 131951596797976) (lf 66524816023605) (lf 66524816023605)) (lf 6241755211) (lf 132506789388489))) (node (node (node (lf 1122313) (lf 62129856929839) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (node (lf 139101174472885) (lf 119860995244116) (lf 139101174472885) (lf 139101174472885)) (lf 5839151175)) (node (node (lf 46732801122323) (lf 206716307046456) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 12080021509) (lf 12685025453) (lf 12685025453)) (lf 106115691389105) (lf 121510733455517)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579237) (lf 17046683655) (lf 31339638579237) (lf 31339638579237)) (lf 127007486189767) (lf 61029942616103)) (node (node (lf 2885984291) (lf 3522871) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 136350717116456) (lf 101717107875993) (lf 101717107875993)) (lf 15906611405) (lf 61030211084331))) (node (node (node (lf 1679505) (lf 132507192090831) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 3285391) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356211759) (lf 125358956118106) (lf 35738356211759) (lf 35738356211759)) (lf 5839069209)) (node (node (lf 6641530511650192507012) (lf 69826438225983) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 15301640197) (lf 7449600047) (lf 7449600047)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 85837127663781805736280084) (lf 3227925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101167217803412) (lf 14227767313) (lf 101167217803412) (lf 101167217803412)) (lf 128106595131529) (lf 62129454243941)) (node (node (lf 55528894275619) (lf 3506497) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115755) (lf 139650057355316) (lf 34638576115755) (lf 34638576115755)) (lf 14966989007) (lf 130857723322538)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 3457357) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222026781) (lf 126456320278586) (lf 35738222026781) (lf 35738222026781)) (lf 941365585509941392)) (node (node (lf 1433759) (lf 13577312605488510992464) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117047) (lf 138554169589866) (lf 140200686117047) (lf 140200686117047)) (lf 12765570287405265141786)) (node (node (lf 88520954929301) (lf 17114800321) (lf 88520954929301) (lf 88520954929301)) (node (lf 91880723694654925561987088) (lf 12080021511) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 97926681115943859833552900) (lf 6778806339)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558581) (lf 92369177608216) (lf 35737953558581) (lf 35737953558581)) (lf 129206375243971) (lf 108807751488355205353373736))) (node (node (node (lf 1220741) (lf 139104396091597) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 3375457) (lf 100616656707747) (lf 100616656707747)) (node (lf 95509714816837451367415836) (lf 139650862661696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 46734814781461)) (node (node (lf 1812127763) (lf 811091) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 3539327) (lf 3288703013) (lf 3288703013)) (lf 1581121) (lf 68725718605909)) (node (node (lf 50031738740763) (lf 3227907) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 15301640199) (lf 3691421747) (lf 3691421747)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 4362346527) (lf 3260721) (lf 4362346527) (lf 4362346527)) (node (lf 35737953443865) (lf 98967321215016) (lf 35737953443865) (lf 35737953443865)) (lf 7315497029) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 69826572574799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 3539303) (lf 31339370061861) (lf 31339370061861)) (node (lf 139100905971869) (lf 131955623329876) (lf 139100905971869) (lf 139100905971869)) (lf 52232641470535)) (node (node (lf 83417800140907063963435012) (lf 16712016057) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 12482723845) (lf 15906349229) (lf 15906349229)) (lf 12953575585) (lf 139103053717661)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286613) (lf 11274616849) (lf 33538930286613) (lf 33538930286613)) (lf 1035941177349128326) (lf 13208364209916567371846)) (node (node (lf 3422871587) (lf 3440955) (lf 3422871587) (lf 3422871587)) (node (lf 101716973658265) (lf 102266661453876) (lf 101716973658265) (lf 101716973658265)) (lf 5436465223) (lf 61030076801099))) (node (node (node (lf 918828892453732484) (lf 132507192058031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 3441009) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823350956063) (lf 136354072559706) (lf 69823350956063) (lf 69823350956063)) (lf 696345)) (node (node (lf 30238247673875) (lf 1720444884026638398) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 15704342533) (lf 11745452199) (lf 11745452199)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 14832345243) (lf 3162395) (lf 14832345243) (lf 14832345243)) (node (lf 34638441930775) (lf 14630469649) (lf 34638441930775) (lf 34638441930775)) (lf 1044945627757707400) (lf 66528037642343)) (node (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040714443) (lf 1941613)))) (node (node (node (node (lf 1335431) (lf 132507057873125) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 3342673) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (lf 6107603027)) (node (node (lf 139273) (lf 13577312604388730732592) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911309471) (lf 139654083887216) (lf 105015911309471) (lf 105015911309471)) (lf 122610245001371)) (node (node (lf 6789122479188201341064) (lf 16980517057) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 12482723847) (lf 106114751783085) (lf 106114751783085)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558569) (lf 105563317338136) (lf 35737953558569) (lf 35737953558569)) (lf 129207314800843) (lf 128108608659625))) (node (node (node (lf 73735) (lf 9298240007368016167116) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 3490145) (lf 127005875314855) (lf 127005875314855)) (node (lf 139101174472891) (lf 125357748158536) (lf 139101174472891) (lf 139101174472891)) (lf 12544200348022960848916)) (node (node (lf 82814444134824463330082835) (lf 2089209) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 139269) (lf 7315234853) (lf 7315234853)) (lf 11806208975238779568176) (lf 8389369941)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873587) (lf 15704342535) (lf 3959873587) (lf 3959873587)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 87045020344130017658339344) (lf 3391797) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94300641436780481776779288) (lf 109962437656616) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 13758980293) (lf 136904835670185))) (node (node (node (lf 630801) (lf 61030076833839) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 3391851) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9298023808194401632412) (lf 14630469718) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 712789)) (node (node (lf 117108257235091) (lf 208915598639164) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 13422362629) (lf 3288719399) (lf 3288719399)) (lf 12953526449) (lf 1826911)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 12214255633) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436416071) (lf 13208364209366475784230)) (node (node (lf 87650737709102135901454371) (lf 3309885) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184553) (lf 12080300084) (lf 136902151184553) (lf 136902151184553)) (lf 6375989323) (lf 13355938164705535475754))) (node (node (node (lf 253959) (lf 131407411994799) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 3391859) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823216705583) (lf 128658162139236) (lf 69823216705583) (lf 69823216705583)) (lf 991257)) (node (node (lf 47832447049751) (lf 2089183) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 16643981317) (lf 16040452263) (lf 16040452263)) (lf 13624729795) (lf 139652943790238)) (node (node (lf 12684861589) (lf 3490077) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 15435874321) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 43435877294147) (lf 66527500754985)) (node (node (lf 95119098552483) (lf 3342661) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559979) (lf 126456051843126) (lf 105016045559979) (lf 105016045559979)) (lf 8781650092566125297862) (lf 62129722712109))))) (node (node (node (node (node (lf 155655) (lf 68726792478765) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 3424585) (lf 125906229436579) (lf 125906229436579)) (node (lf 104466222637210) (lf 139650191573046) (lf 104466222637210) (lf 104466222637210)) (lf 62127843418185)) (node (node (lf 9961593105864873607174) (lf 9372026984762365821102) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (node (lf 96114251527134608856825886) (lf 128658296356966) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 51133398278171)) (node (node (lf 100615985488019) (lf 17114718431) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 17046741118) (lf 35737416622121) (lf 35737416622121)) (lf 55531042021443) (lf 778273)) (node (node (lf 2214846491) (lf 3424547) (lf 2214846491) (lf 2214846491)) (node (lf 12416639143) (lf 16107315312) (lf 12416639143) (lf 12416639143)) (lf 58829979607107) (lf 66527500738633))) (node (node (node (lf 873787397950718084) (lf 130307900350669) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 3473751) (lf 56628003266595) (lf 56628003266595)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 5839151123)) (node (node (lf 1319057) (lf 16175177961) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 3539325) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551833759) (lf 120960977551514)) (node (node (lf 828750302635262088) (lf 139654890127552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030833321) (lf 13422878792) (lf 132503030833321) (lf 132503030833321)) (lf 125908377215173) (lf 57731139264549)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136281) (lf 125354526933016) (lf 66524279136281) (lf 66524279136281)) (lf 1679437) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 1957999) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 3424613) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139100906021021) (lf 138551887888456) (lf 139100906021021) (lf 139100906021021)) (lf 14295793812)) (node (node (lf 1220629) (lf 1892535) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 10201636888) (lf 12684992683) (lf 12684992683)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 92484965266054652776169490) (lf 16644104312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 98531217821732469624815622) (lf 1062977070777794724)) (node (node (lf 864779649745617040) (lf 3408183) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115288719529) (lf 126455112319016) (lf 106115288719529) (lf 106115288719529)) (lf 15906513101) (lf 9150666052578913616040))) (node (node (node (lf 9887797121271134814212) (lf 110620845065368920025317422) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 3195245) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244527) (lf 16643981398) (lf 35738356244527) (lf 35738356244527)) (lf 991319)) (node (node (lf 117108525703317) (lf 16980353213) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 1089622) (lf 7449468971) (lf 7449468971)) (lf 5033730115) (lf 8523604047)) (node (node (lf 4093878293) (lf 3391763) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 12886089792) (lf 103915996881045) (lf 103915996881045)) (lf 128106595147973) (lf 15503777959)) (node (node (lf 1351717) (lf 3408193) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (lf 100949364644900102929465414) (lf 130307900137643)))) (node (node (node (node (lf 548883) (lf 68727060930637) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 3293515) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 12482953274) (lf 1548349) (lf 1548349)) (lf 114912858317001)) (node (node (lf 1302663) (lf 62129856946281) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3449251) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (lf 12765570287955625000986)) (node (node (lf 1253401) (lf 17114833137) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 10201653272) (lf 62125695672361) (lf 62125695672361)) (lf 97926090784102505085681668) (lf 1585318752055590944)) (node (node (lf 2080595991) (lf 3326245) (lf 2080595991) (lf 2080595991)) (node (lf 12819292311) (lf 16912621692) (lf 12819292311) (lf 12819292311)) (lf 120410416455883) (lf 66528037642281))) (node (node (node (lf 303109) (lf 139104396091621) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 3440987) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810909) (lf 131954281152576) (lf 68723570810909) (lf 68723570810909)) (lf 1744981)) (node (node (lf 1543675923) (lf 16175145137) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 3441023) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751483038) (lf 6241869901)) (node (node (lf 50029859676187) (lf 3187075) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855234388183685070992) (lf 1106006) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8412670170696942895236) (lf 13134568226422340206628)) (node (node (lf 1318945) (lf 3178801) (lf 1318945) (lf 1318945)) (node (lf 31339638497305) (lf 136349643374616) (lf 31339638497305) (lf 31339638497305)) (lf 7315497035) (lf 132506789388457))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574823) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 3408231) (lf 26940786663461) (lf 26940786663461)) (node (lf 139101174472877) (lf 125358553464916) (lf 139101174472877) (lf 139101174472877)) (lf 5839151127)) (node (node (lf 29139004497941) (lf 2040041) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 12080685108) (lf 15906250925) (lf 15906250925)) (lf 12953575609) (lf 139103053766861)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 17046757502) (lf 33538661834789) (lf 33538661834789)) (lf 927851487757353094) (lf 61029808365639)) (node (node (lf 3422855203) (lf 3211577) (lf 3422855203) (lf 3422855203)) (node (lf 106115288703145) (lf 138549740404776) (lf 106115288703145) (lf 106115288703145)) (lf 8707854109071898132676) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 132507192090799) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3309935) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356211743) (lf 126458467762266) (lf 35738356211743) (lf 35738356211743)) (lf 8120885273)) (node (node (lf 7822122132367603810436) (lf 210015244632158) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 15301910628) (lf 11879702699) (lf 11879702699)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 10805813403) (lf 3277077) (lf 10805813403) (lf 10805813403)) (node (lf 103366241058964) (lf 14228267092) (lf 103366241058964) (lf 103366241058964)) (lf 1044949476249747652) (lf 66527500755045)) (node (node (lf 29140078370853) (lf 3522881) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115739) (lf 102266795671606) (lf 34638576115739) (lf 34638576115739)) (lf 16040730831) (lf 1071986469458493610)))) (node (node (node (node (lf 1335429) (lf 110016382146554406048989228) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 3490127) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311931) (lf 128655343566906) (lf 68723839311931) (lf 68723839311931)) (lf 1080978823360118928)) (node (node (lf 1695903) (lf 13577312605488510992432) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200686117039) (lf 139653681234026) (lf 140200686117039) (lf 140200686117039)) (lf 122610379350219)) (node (node (lf 84122774184073) (lf 17114734785) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 12080701492) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 6375596055) (lf 3309863) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813353) (lf 98966247473176) (lf 31339772813353) (lf 31339772813353)) (lf 129207314784459) (lf 132506789404901))) (node (node (node (lf 1351813) (lf 139104396091565) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 3408225) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557187765) (lf 116561655005256) (lf 106115557187765) (lf 106115557187765)) (lf 6241820741)) (node (node (lf 5570224147) (lf 811059) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 57349) (lf 4094042157) (lf 4094042157)) (lf 35738356260913) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 3260675) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 15301927012) (lf 3959857203) (lf 3959857203)) (lf 43435608825923) (lf 130307766132933)) (node (node (lf 2214830105) (lf 3309873) (lf 2214830105) (lf 2214830105)) (node (lf 66524816023593) (lf 100066832859176) (lf 66524816023593) (lf 66524816023593)) (lf 7315628109) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 69826572574767) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 3211625) (lf 57727649128485) (lf 57727649128485)) (node (lf 7084401006900703232156) (lf 136353669906516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232641470487)) (node (node (lf 83418980732527781374738436) (lf 2072701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 12483338298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12953559225) (lf 995415378645057692)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 11275477032) (lf 31339638464533) (lf 31339638464533)) (lf 1646665) (lf 13208364209916567371814)) (node (node (lf 6644097059) (lf 3522875) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280873) (lf 105565196386356) (lf 136901614280873) (lf 136901614280873)) (lf 6376005711) (lf 61030076801067))) (node (node (node (lf 253969) (lf 140203907735759) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 3457393) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 34638576148527) (lf 138553095848026) (lf 34638576148527) (lf 34638576148527)) (lf 8120868889)) (node (node (lf 30238650343447) (lf 1720444884026638398) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 15704563818) (lf 12819226795) (lf 12819226795)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 10805813397) (lf 3195163) (lf 10805813397) (lf 10805813397)) (node (lf 31339772698647) (lf 14630920282) (lf 31339772698647) (lf 31339772698647)) (lf 1044949476249747592) (lf 62129454243913)) (node (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834534455803985946) (lf 12214517814) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14966972615) (lf 62129722712165)))) (node (node (node (node (lf 1597575) (lf 139104396091627) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 3227987) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570860077) (lf 139650460008506) (lf 68723570860077) (lf 68723570860077)) (lf 5704933443)) (node (node (lf 270353) (lf 16175194349) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (node (lf 140200551866551) (lf 138555109113976) (lf 140200551866551) (lf 140200551866551)) (lf 122060556427466)) (node (node (lf 720660063086346376) (lf 16712081601) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849709) (lf 12483354682) (lf 132503030849709) (lf 132503030849709)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558553) (lf 109961363914776) (lf 35737953558553) (lf 35737953558553)) (lf 129207314768067) (lf 136905372803303))) (node (node (node (lf 188423) (lf 9298240007368016167084) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 3514795) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665325) (lf 126457259802696) (lf 103916399665325) (lf 103916399665325)) (lf 121510330671253)) (node (node (lf 10134659219) (lf 2040039) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 1187845) (lf 7315365933) (lf 7315365933)) (lf 11806208975238779568160) (lf 6241820701)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 15704580202) (lf 3691405347) (lf 3691405347)) (lf 56630687883331) (lf 129757943210180)) (node (node (lf 106113677910169) (lf 3424565) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 116559507521576) (lf 106115288719541) (lf 106115288719541)) (lf 14832738507) (lf 9150666052579048063176))) (node (node (node (lf 368645) (lf 69826438324303) (lf 368645) (lf 368645)) (node (lf 89464347790445215167578120) (lf 3441003) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9298010295745849426076) (lf 15301640278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 5839167561)) (node (node (lf 99516339626131) (lf 1711436585126035516) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 13422862408) (lf 4228259887) (lf 4228259887)) (lf 12953460897) (lf 6376087639)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 12215001142) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436416069) (lf 16040927463)) (node (node (lf 11208532131) (lf 3277119) (lf 11208532131) (lf 11208532131)) (node (lf 136902151184537) (lf 119858847760436) (lf 136902151184537) (lf 136902151184537)) (lf 7449731147) (lf 13355929156955920744490))) (node (node (node (lf 647175) (lf 140203773485263) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 3424627) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216705567) (lf 131956697071716) (lf 69823216705567) (lf 69823216705567)) (lf 12691900401952093700120)) (node (node (lf 84023517438318590189256710) (lf 2089151) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 16644087928) (lf 16040583343) (lf 16040583343)) (lf 111063963566275) (lf 139652943691934)) (node (node (lf 14832345237) (lf 3178785) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 15436226662) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 50032947060803) (lf 57731273269289)) (node (node (lf 99517145063587) (lf 3162439) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559963) (lf 128655075131446) (lf 105016045559963) (lf 105016045559963)) (lf 1712209) (lf 68726792478821))))) (node (node (node (node (node (lf 286727) (lf 68727060930661) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 3162443) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844155546) (lf 105565599039546) (lf 855787295844155546) (lf 855787295844155546)) (lf 7583965261)) (node (node (lf 1302673) (lf 9372026984762097385646) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 3375481) (lf 58827026554915) (lf 58827026554915)) (node (lf 106115691405495) (lf 131956831289446) (lf 106115691405495) (lf 106115691405495)) (lf 51133398212635)) (node (node (lf 711652314142883974) (lf 17114587327) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688745) (lf 139271) (lf 62125695688745) (lf 62125695688745)) (lf 55530505183301) (lf 761937)) (node (node (lf 2214846487) (lf 3178789) (lf 2214846487) (lf 2214846487)) (node (lf 12416639127) (lf 16643981329) (lf 12416639127) (lf 12416639127)) (lf 12175256455500821782594) (lf 66527500738601))) (node (node (node (lf 1089541) (lf 130307900350637) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 3277145) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723839311917) (lf 125357211287616) (lf 68723839311917) (lf 68723839311917)) (lf 6107586627)) (node (node (lf 1450129) (lf 16175177937) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7084410014100092207262) (lf 122060489179290)) (node (node (lf 1269787) (lf 139654621692096) (lf 1269787) (lf 1269787)) (node (lf 132504104607917) (lf 14227767303) (lf 132504104607917) (lf 132504104607917)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 12819095703) (lf 3260715) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542185) (lf 126454038577176) (lf 35737953542185) (lf 35737953542185)) (lf 5436448843) (lf 128108608430249))) (node (node (node (lf 1368199) (lf 62129856929895) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 3457381) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115557138605) (lf 139651399532616) (lf 106115557138605) (lf 106115557138605)) (lf 120960574849172)) (node (node (lf 29138736029715) (lf 139654621610166) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 11274616837) (lf 15906218155) (lf 15906218155)) (lf 106115691421857) (lf 121510733455565)) (node (node (lf 102815008776339) (lf 3178761) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 16912449543) (lf 1482805) (lf 1482805)) (lf 113812943986883) (lf 1892455)) (node (node (lf 1335331) (lf 3424567) (lf 1335331) (lf 1335331)) (node (lf 106115288719513) (lf 128654135607336) (lf 106115288719513) (lf 106115288719513)) (lf 14832738501) (lf 1925227))) (node (node (node (lf 1286289) (lf 132507192090855) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 3309933) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356244511) (lf 16912449622) (lf 35738356244511) (lf 35738356244511)) (lf 712729)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 14630469637) (lf 4228243495) (lf 4228243495)) (lf 5570601027) (lf 8523603999)) (node (node (lf 6241361941) (lf 3178773) (lf 6241361941) (lf 6241361941)) (node (lf 103366442524836) (lf 13422362641) (lf 103366442524836) (lf 103366442524836)) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 29139809902627) (lf 3440961) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399027) (lf 136351522422836) (lf 34638710399027) (lf 34638710399027)) (lf 14027448523) (lf 131407411765419)))) (node (node (node (node (lf 548899) (lf 68727060930605) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 3342667) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026805) (lf 119859250413626) (lf 35738222026805) (lf 35738222026805)) (lf 132505178595529)) (node (node (lf 1433735) (lf 62129856946225) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3473785) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691372719) (lf 131957099724906) (lf 106115691372719) (lf 106115691372719)) (lf 12765570287955624935450)) (node (node (lf 18143619768341) (lf 17114833089) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 11274616839) (lf 62126769446957) (lf 62126769446957)) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 4228112411) (lf 3162407) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552431766) (lf 17046683665) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206509478091) (lf 62129453998121))) (node (node (node (lf 565253) (lf 132507057823949) (lf 565253) (lf 565253)) (node (lf 88859811120685952352403462) (lf 3490139) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 95507501207548606221221916) (lf 136352327729216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933397)) (node (node (lf 1812111379) (lf 16174948529) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 3473791) (lf 3020251173) (lf 3020251173)) (lf 9371810785588483047582) (lf 8389369947)) (node (node (lf 50031738724379) (lf 3195139) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 14630469639) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8412670172895966150788) (lf 13134550210374361710628)) (node (node (lf 2214846493) (lf 3211569) (lf 2214846493) (lf 2214846493)) (node (lf 66524279119913) (lf 138548666662936) (lf 66524279119913) (lf 66524279119913)) (lf 5436448837) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 62129856897103) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 3424615) (lf 31338833174565) (lf 31338833174565)) (node (lf 139101174472861) (lf 126458065109076) (lf 139101174472861) (lf 139101174472861)) (lf 6376054855)) (node (node (lf 46732801155093) (lf 2039993) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 12214255621) (lf 12684992677) (lf 12684992677)) (lf 106115691323553) (lf 139103053766813)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834773) (lf 10200743953) (lf 33538661834773) (lf 33538661834773)) (lf 1035937878814244998) (lf 61029808365607)) (node (node (lf 6644080675) (lf 3359035) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703129) (lf 139649252048936) (lf 106115288703129) (lf 106115288703129)) (lf 1695823) (lf 59930565173291))) (node (node (node (lf 1679517) (lf 140203907735783) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 3375473) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956087) (lf 128657491050586) (lf 69823350956087) (lf 69823350956087)) (lf 696393)) (node (node (lf 7822230220957683957892) (lf 210015244632126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 15435874309) (lf 11879702695) (lf 11879702695)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 10537361557) (lf 3227927) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 704529) (lf 846777897163456660) (lf 846777897163456660)) (lf 936859236700815496) (lf 57731273498697)) (node (node (lf 55528357437477) (lf 3547567) (lf 55528357437477) (lf 55528357437477)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (lf 13893198023) (lf 129758144315562)))) (node (node (node (node (lf 1597573) (lf 110016824881924623630434348) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 3178833) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (lf 1080978823225868432)) (node (node (lf 1695919) (lf 13577312605488510795824) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200686117023) (lf 136355548954736) (lf 140200686117023) (lf 140200686117023)) (lf 122610379350171)) (node (node (lf 101715094462613) (lf 16980582641) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645491191824) (lf 12214255623) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 117111478853827) (lf 7181492323)) (node (node (lf 6375858207) (lf 3375401) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813337) (lf 100065759117336) (lf 31339772813337) (lf 31339772813337)) (lf 120410416439491) (lf 136904835916005))) (node (node (node (lf 1613957) (lf 139104127590605) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 3440993) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557187757) (lf 13422477384) (lf 106115557187757) (lf 106115557187757)) (lf 6241820693)) (node (node (lf 3422773267) (lf 679987) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 1105925) (lf 7315267629) (lf 7315267629)) (lf 35738356228129) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 3293443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 15435874311) (lf 3557187619) (lf 3557187619)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 4362346525) (lf 3195187) (lf 4362346525) (lf 4362346525)) (node (lf 66524816023577) (lf 102265856147496) (lf 66524816023577) (lf 66524816023577)) (lf 100344827939109294114947140) (lf 136905372803241))) (node (node (node (lf 237585) (lf 69826438324327) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 3228009) (lf 57728185999397) (lf 57728185999397)) (node (lf 9298023808194401697964) (lf 138552693194836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 47834326425623)) (node (node (lf 86321931657363) (lf 208915598770268) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 12885426181) (lf 1433647) (lf 1433647)) (lf 12953559217) (lf 1135028616763637916)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 33538661720085) (lf 12080021521) (lf 33538661720085) (lf 33538661720085)) (lf 44535120453701) (lf 13208337187768711561254)) (node (node (lf 3422904355) (lf 3178813) (lf 3422904355) (lf 3422904355)) (node (lf 136901614280857) (lf 109963242962996) (lf 136901614280857) (lf 136901614280857)) (lf 7449747535) (lf 58830516477995))) (node (node (node (lf 385041) (lf 140203907735727) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 34638576148511) (lf 139652607492186) (lf 34638576148511) (lf 34638576148511)) (lf 991305)) (node (node (lf 47832447000599) (lf 1720444884026638398) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 16107044869) (lf 16040452267) (lf 16040452267)) (lf 13356277955) (lf 139652943790286)) (node (node (lf 12684894365) (lf 3244315) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 15301640209) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1044949476249731208) (lf 62129454243881)) (node (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584825526706189451290) (lf 119858981978166) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040714439) (lf 68727060930667)))) (node (node (node (node (lf 1335443) (lf 132507057873101) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (lf 5704933395)) (node (node (lf 401425) (lf 16175194345) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (lf 999920078253801626)) (node (node (lf 828750302635278484) (lf 139654890193136) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783081) (lf 12885426183) (lf 106114751783081) (lf 106114751783081)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 14966595743) (lf 3522857) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023607) (lf 116558433779736) (lf 66524816023607) (lf 66524816023607)) (lf 981897982156300482) (lf 132506789404873))) (node (node (node (lf 319495) (lf 8855504637150434525356) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 3309923) (lf 127005875298467) (lf 127005875298467)) (node (lf 103916399665309) (lf 128656283091016) (lf 103916399665309) (lf 103916399665309)) (lf 14765695172)) (node (node (lf 10403094675) (lf 2039991) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 1089553) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11806208975238779502624) (lf 8389369933)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 16107044871) (lf 3691405331) (lf 3691405331)) (lf 56630687948871) (lf 129757943210148)) (node (node (lf 106113677893785) (lf 3473717) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 11274993704) (lf 101717107974313) (lf 101717107974313)) (lf 15906480331) (lf 9150666052579048063144))) (node (node (node (lf 368669) (lf 69826438324271) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 3457387) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9298023808193998979228) (lf 15435874390) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8120885333)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 14227767301) (lf 7449485359) (lf 7449485359)) (lf 7121298999747529801888) (lf 8523604059)) (node (node (lf 2214830101) (lf 3260687) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 12482723857) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7047094345) (lf 15638257831)) (node (node (lf 11476967587) (lf 3309887) (lf 11476967587) (lf 11476967587)) (node (lf 136901614182553) (lf 125356405981236) (lf 136901614182553) (lf 136901614182553)) (lf 6375989319) (lf 13355938164155175485482))) (node (node (node (lf 385055) (lf 140203773485231) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3473779) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823216672815) (lf 136354743648356) (lf 69823216672815) (lf 69823216672815)) (lf 1794139)) (node (node (lf 87421443301523) (lf 17114718431) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 16912449541) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1613893) (lf 778333)) (node (node (lf 14832607389) (lf 3211553) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579116744491030) (lf 15704342545) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 58829040083011) (lf 66528037642341)) (node (node (lf 125905424130211) (lf 3211591) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399583387) (lf 131953610063926) (lf 103916399583387) (lf 103916399583387)) (lf 5436465229) (lf 59930565189709))))) (node (node (node (node (node (lf 548871) (lf 62129722662989) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 3195211) (lf 125905692598437) (lf 125905692598437)) (node (lf 103366643761306) (lf 109963645616186) (lf 103366643761306) (lf 103366643761306)) (lf 7583965257)) (node (node (lf 1433745) (lf 9372022478413690945710) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3408249) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (lf 50033349713947)) (node (node (lf 819742003801809030) (lf 140203773386943) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 62126769446959) (lf 1105937) (lf 62126769446959) (lf 62126769446959)) (lf 55531042054213) (lf 6241787937)) (node (node (lf 4228128799) (lf 3227941) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 16644186232) (lf 105015642742935) (lf 105015642742935)) (lf 12175328513094859710530) (lf 57731139051561))) (node (node (node (lf 73733) (lf 139104127639757) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 3359067) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311901) (lf 126456722931776) (lf 68723839311901) (lf 68723839311901)) (lf 6107586579)) (node (node (lf 1712273) (lf 16175177905) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588751548590) (lf 1810525)) (node (node (lf 17044376608787) (lf 138555110064320) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607913) (lf 14228185172) (lf 132504104607913) (lf 132504104607913)) (lf 7822338331541218279556) (lf 59930430971941)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542169) (lf 128653061865496) (lf 35737953542169) (lf 35737953542169)) (lf 5167996997) (lf 136905372803301))) (node (node (node (lf 1630343) (lf 69826572574827) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 3539301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557138589) (lf 14227783764) (lf 106115557138589) (lf 106115557138589)) (lf 120960574849172)) (node (node (lf 29139004465171) (lf 2039929) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 11275378728) (lf 11879686309) (lf 11879686309)) (lf 12953575613) (lf 139103053766869)) (node (node (lf 120407194820755) (lf 3211529) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286643) (lf 16912539772) (lf 33538930286643) (lf 33538930286643)) (lf 127007083520195) (lf 57731273482279)) (node (node (lf 2617548835) (lf 3473719) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184567) (lf 131952670539816) (lf 136902151184567) (lf 136902151184567)) (lf 15906480325) (lf 61030211084363))) (node (node (node (lf 1417361) (lf 140203907735787) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 3342701) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823350956091) (lf 17046683734) (lf 69823350956091) (lf 69823350956091)) (lf 8120885321)) (node (node (lf 117110136348821) (lf 2089087) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 14630821978) (lf 7449468967) (lf 7449468967)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 6241624093) (lf 3195157) (lf 6241624093) (lf 6241624093)) (node (lf 103366442524820) (lf 13422960712) (lf 103366442524820) (lf 103366442524820)) (lf 114912455598217) (lf 1908841)) (node (node (lf 55528088969251) (lf 3473729) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064422427) (lf 138550545711156) (lf 33539064422427) (lf 33539064422427)) (lf 14027448519) (lf 130857723322570)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 3391821) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026797) (lf 125356808634426) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579145)) (node (node (lf 1695879) (lf 62129856913489) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 3506553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 106115691372703) (lf 136355146301546) (lf 106115691372703) (lf 106115691372703)) (lf 12765561280206010400794)) (node (node (lf 3825410069) (lf 17114800369) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446953) (lf 11275395112) (lf 62126769446953) (lf 62126769446953)) (lf 97926681115941660810297348) (lf 7181475939)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 17046839422) (lf 1515577) (lf 1515577)) (lf 120410282221763) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 132507057823917) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 3318163) (lf 96218610196643) (lf 96218610196643)) (node (lf 95509714830349899919622172) (lf 138551351017536) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995624981)) (node (node (lf 5570207763) (lf 8892402629997261095088) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 3506559) (lf 7315234859) (lf 7315234859)) (lf 9371806279240076607646) (lf 6241869853)) (node (node (lf 32437673615379) (lf 3219847) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827497287824) (lf 14630838362) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8412670172896167501956) (lf 13134568224772871192612)) (node (node (lf 2214846489) (lf 3244337) (lf 2214846489) (lf 2214846489)) (node (lf 66524279119897) (lf 139648178307096) (lf 66524279119897) (lf 66524279119897)) (lf 6241755205) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 62129856897071) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061863) (lf 3457383) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100905971885) (lf 128657088397396) (lf 139100905971885) (lf 139100905971885)) (lf 5839052823)) (node (node (lf 46732801187861) (lf 16712016057) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 12214902838) (lf 15906218149) (lf 15906218149)) (lf 12953575601) (lf 139103053717709)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 10201735192) (lf 33538930286629) (lf 33538930286629)) (lf 1035941177416278150) (lf 56631493189671)) (node (node (lf 2886000675) (lf 3391803) (lf 2886000675) (lf 2886000675)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (lf 5436465227) (lf 59930564976683))) (node (node (node (lf 1679533) (lf 132507192058063) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 3408241) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823350956079) (lf 131956025983066) (lf 69823350956079) (lf 69823350956079)) (lf 991317)) (node (node (lf 1237015) (lf 210015244501054) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 15436128358) (lf 12819243183) (lf 12819243183)) (lf 5570650179) (lf 69825364418591)) (node (node (lf 12684861595) (lf 3277079) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 1187926) (lf 1499191) (lf 1499191)) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 55528894308389) (lf 3424579) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051498) (lf 109963377180726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966972619) (lf 130857655943338)))) (node (node (node (node (lf 1204359) (lf 110016824868412175078228012) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (lf 5839167571)) (node (node (lf 927837191354318982) (lf 13577312605488242360368) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (node (lf 105015911309487) (lf 138554572243056) (lf 105015911309487) (lf 105015911309487)) (lf 121510733373595)) (node (node (lf 101715094446217) (lf 16980582593) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526761) (lf 12214919222) (lf 97318524526761) (lf 97318524526761)) (lf 125907571876035) (lf 6913024067)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 102264782405656) (lf 66524279136309) (lf 66524279136309)) (lf 129206509461699) (lf 128108608659657))) (node (node (node (lf 1105927) (lf 139104127590573) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 3473761) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115557187741) (lf 119860189937736) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293)) (node (node (lf 5570256915) (lf 203416228479026) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 1089543) (lf 4094009381) (lf 4094009381)) (lf 35738222010417) (lf 6241820749)) (node (node (lf 10404368998033204142098) (lf 3326211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 15436144742) (lf 3557187603) (lf 3557187603)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 4362346521) (lf 3375413) (lf 4362346521) (lf 4362346521)) (node (lf 66524279021593) (lf 105564391079976) (lf 66524279021593) (lf 66524279021593)) (lf 14027432139) (lf 132506789159081))) (node (node (node (lf 368657) (lf 61030076833871) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 3359083) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298023808194401697948) (lf 139652204838996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12617996332616565440534)) (node (node (lf 99516071190675) (lf 208915598770236) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 12885991488) (lf 3288719403) (lf 3288719403)) (lf 12953559201) (lf 1135028616360984732)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 12080783412) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 4899528773) (lf 13208364209916567142438)) (node (node (lf 6644129827) (lf 3277117) (lf 6644129827) (lf 6644129827)) (node (lf 106115288604825) (lf 116560312827956) (lf 106115288604825) (lf 106115288604825)) (lf 5302214727) (lf 13355938164705535475786))) (node (node (node (lf 647185) (lf 131407411994831) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 3359091) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (lf 598041)) (node (node (lf 47832446984211) (lf 2089199) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 16107217008) (lf 12819226791) (lf 12819226791)) (lf 13624713411) (lf 122610177917086)) (node (node (lf 14832378013) (lf 3277083) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 15302008932) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1663051) (lf 66527500755017)) (node (node (lf 88255274414894044026257412) (lf 3293509) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11584834533905444192282) (lf 125356540198966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040845519) (lf 62129722712141)))) (node (node (node (node (lf 1597587) (lf 132507057873069) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 3408215) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738221977645) (lf 116561118134336) (lf 35738221977645) (lf 35738221977645)) (lf 6107619411)) (node (node (lf 663569) (lf 132507192074417) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866527) (lf 139654889193596) (lf 140200551866527) (lf 140200551866527)) (lf 122060556427418)) (node (node (lf 828746454143238280) (lf 1144052860462170304) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849705) (lf 12886007872) (lf 132503030849705) (lf 132503030849705)) (lf 117111747322053) (lf 106993846205060452603936802)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (node (lf 31339772715033) (lf 10201251864) (lf 31339772715033) (lf 31339772715033)) (lf 1053955576194228418) (lf 132506789404841))) (node (node (node (lf 581639) (lf 9298226494919463764140) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 3375461) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139100906021045) (lf 131954818023496) (lf 139100906021045) (lf 139100906021045)) (lf 120960574849172)) (node (node (lf 10403111059) (lf 2089191) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 1187973) (lf 11879686315) (lf 11879686315)) (lf 11806208975238511067168) (lf 8389369885)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 16107233392) (lf 3959840803) (lf 3959840803)) (lf 98530627489893313900199942) (lf 127558718357668)) (node (node (lf 725166411895472272) (lf 3522869) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 101717107974297) (lf 119858042454056) (lf 101717107974297) (lf 101717107974297)) (lf 14027432133) (lf 9150634525732254580904))) (node (node (node (lf 630813) (lf 69826438291535) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 3539307) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564735) (lf 15704342614) (lf 1564735) (lf 1564735)) (lf 5839167513)) (node (node (lf 117110136283283) (lf 16980484317) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 14228168788) (lf 3154468903) (lf 3154468903)) (lf 1597507) (lf 6376087583)) (node (node (lf 4093911069) (lf 3293455) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 12483436602) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754491495030974873608) (lf 16040911047)) (node (node (lf 11476983971) (lf 3350935) (lf 11476983971) (lf 11476983971)) (node (lf 9150449853405433594024) (lf 126455917625396) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 7449731143) (lf 131407546245323))) (node (node (node (lf 647199) (lf 9372026984762366017742) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 3506547) (lf 1400875) (lf 1400875)) (node (lf 69823216672799) (lf 138553766936676) (lf 69823216672799) (lf 69823216672799)) (lf 52233044189211)) (node (node (lf 100615582834835) (lf 17114718399) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 16912523388) (lf 1450033) (lf 1450033)) (lf 55530236715075) (lf 6376104017)) (node (node (lf 8117414157133615939732) (lf 3277089) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091735) (lf 15704662122) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 62129454227529)) (node (node (lf 99517413499043) (lf 3227975) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (lf 5436465225) (lf 59930565189677))))))
set_option maxRecDepth 524288 in
private def p2470589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c4754e3f8d8e1a6a71ecdc30e5538ee20588e49c73349c3954e378b3e1a926b9c4671ae538d655889eb897625064a089ea9c6714e4718c8550ea138be37088ea9c5b246c5c14cc7998e290a715c3c106c938a630388909c4f181c44c4e258a721d52711c8550ea5388628287289c3f18844954e1d81ea386e23083769c3313f43224e178fe2239270ac7fb11ad384e11087549c231c3c3fe85090e51383e48a8b829c1b1c3c3f9877d0e51382e007898f125b2a544964cff99fe020a704c33106ed381e3ee87d90b561612702c7fb19a924f642a893c9c0706c423584be9c03032c1ac4dff881a12ea6fec3a9066610341ab4dfb9296018a544ccc9151137e6283872899ef117c200492b925633da6fbc42311b129ae066835890c7020c431895f145e29aa141c28305121a2c344812d0266160c2bf8cf291e3119c4784a059526281222bc4f70b7214b222ac45700d611524a1c8d9152e250c5528cd8889711342254df58b8616fc39d4df38b8a149a6f8c5c50a5937be62d876918b91e1e6f78c3b0f0e2f0a6f7c76d0ede2ee2685c6cd1a1537b622483669bd7039408e4dd1937e37444644dc78c7615d26c1c5230c8d2b6623b8db095772bc43fd8ae8927b11b447643739b060e3c57c802b00522aec45e88bb1172232c5668ae115da2c04198837306e20e4c1c88ac515aa245c48d8afd15ea36c44258aa51556250c49e89b7149a0d74205841915a22bb46e38ac101de2ad432786590cc21d5c3ac8add15b21da438a804d15d22bc4090852309a2136c39f840104f607f414f82469bc323546a2cd67152d2aee6c1838f1b8e2b045648abb1a8a2b826efc73b11be18f26eec7f11129360e57c8ae11bba2b246ef8ad51222246c5808af50dc200ac01488bd11762b3457683311096360a6efcddf1bba2b24015802906620d6c4db8943154a37846f4c6e11bc9379e5538a3e9bcb11b44774de3951628826f0c8b91601377e45e8acc9bbb2b846e38ac107aa2aec6a2c65915b92aee55d802501ca35141b38ddb859a0da26eccd47147d375e041848113b7257453489da9bab08243d5873c9ba714e43a845d58ba617526e8c9411521373e219836492c30f2c19384dc9273020c49c89609b9b10641f84dcb8c3e1b6c3454dc990be23aa6e3c66515c137164168070933b25044ce4999951626626e1cd67147d37066dd88d89b7f00b40158d5e9b7b148c39d4da5906236926ddccc7137536e64258db78e1a1d426dac70d0ea936ce386884b0ed21d4a6d8c6e111dd36be52089969b5b23ac6b38a309b570bdc04b4da99372278a6d3c63915b917562ea88ea93ab275421749b9953626e2520ca9b1481369641980709b47148c39f4da190aa1d626cfc51f0c7936764e08aa713c1366e49e8a8892e32a4c4b84d9991de17844764d97810604dc4ac8973952a25ca6cac4390805364e40287691a8536466b488ee9b1f21444754d8d92862a944774d8b887e100a6c4ca8d149e1d4a6c3c52500e1266e20988d8927f24fc4cd4d85906e01c26c1c35b136e250c55288ea9b031b644754d7f91b235f65438d7b95362a626bccd67136d35de26383649aeb122c66d493b9276292a6b9c6dd11dd35766ae899a9ae325044df444b889601c26b7ca87153626e41ad4d6d948a26f26b5c8ed1ad32a146b3caa7154935966a38a849ac72a245458a709ac31ab446c4d5f8e1a1cb26aeca751519264654189909ab70fbc4e6c943139935661998d57805600a41ad4d558a4615d24ffca8313fd354e38a88b69aa314c43a84d259a4a26e26a7c977134b29a44d24d4d866610641ab4d4b8e2e188445b4d4986620e4c110835b0eaa26dc6a3caa714913516320864306ce05f42e280709a871c343954d41888a01c269fc331154a2aac4a1893d136e27844e28359097604341bb4d3d85ae0a2a69dca05152627c269cc73f0e7a171c41780709a6f0a843f74d358e1e1fcc3ec4d338e1e1fec3eb4d31952e295e5538a569a5f1c3c3ee4d2d8b7a0b140384d2b8b7a1a8a694c25914922a9c4ca4d279482349654d8a869a4703e407b8cce938f271c527ca75149d34861ff86a49a3f078c3a04d1d81860d6a68dc4031a3306a434f4d1782961a7a68ac4890805291649f8a449a2703d41bb4d1184420dd2687c5c90fcd34363a0873b0f5e0832685c6cb00e1342624e84089a0f110c6704d058fd21fbc16885bd00e1340e27e86429a0321f43f44cff92b233f6031892f925e253267dc8450ea533e649580c919ef24a40074cf58b361fb2679c00f00c624a4549894a99e32a4c4944cef86ea33b65428ceb954e2702674c77d0e553396672895699cf0b142004ce595262852671c5190c793386414882700e1337e2cc8cdd8de21a6a66dc4330805336623b88ec99af201466ac42311ad334e2a28cd18b2a13ea667c225044e33360078083125a2a544ac4ccb92b2020a664c8d5198f24f454e4cc589ee1f9a661c3c9024133063b888c8997f1df44644cbd81ca190a65dc3a917d932e65f68cb787662eca65acc4d0ee23142659cca50c7a148c658c6630cea30d2657cbef0cce2fca656ccab17da0ea45e74cab872e0e745e94ca9995231f46438769192932a66548c770ee231ea654c76b0efa3212653c66318b53296651866f0cc6311a651cc530cb2318a650c031017a05b40a6808500e1) (q (ReplayFast.packedGroup 6 0x27ce54a89f29d873b0c6524f39817a05b40764f3183ba084a08cc04d02313b0e7618f2d17e2311c2a98249117622e4465891b189a315c628884b1c5e2aac5548a8b153626ec54c8f311896276c26d8f5893b73cdc5eb8f2d17e20cc45b58f39173a3cec1ca89da9e733cdc5938adf009a047c7a9827d02e6135c0fe80ed003e3ce2798c91b1e6231427adc5310ae53ce679c80229eb33d4c7abc66517393d5674088929ea701340904f498d5a23527a2c7b919493b0e7968b271e923d4c26a8ec31e893d4e7968bf11e6e2f5c19887b1164e2dac56f8f5318aa3d442058437086a01c42908df50e761cfc3f881e311ae2a7454589bb06ae0e545ce804d0ae93d267a38c571e92313445d8ca49ea710e47a8c4dd1d8606640844f4f858210027a4cf491e9b31447a5c91b19493d266258f2d17e2311c2a98249194a3cc642584b116d22b7448b8c55100a38bc5558aa9155a3cc45458a9b14ea27d45218a4d153229cc5418d431e2e235c44989af044e0adc1884f47922232927a2c109033e100a7a1c2250e321d4a4edcb6b15be102c21c8437086a0d5c62a807103c6148446b87f10e85120e426884f0106276c2414f4183c609f279fc85511d533963048ce501053cf615084009e77100c79784dc9e7302f42014f378412373a79ac1bd02453cce469891c9e63212c3868aab155a2a2c53a8a43149a29cc3948db9112216b4270850a9e5f065c0b581be9e5b22f46524e7f9122292673f8a489e5719846194f298cf22e72793c61f18913c9609f84029e47224c790c8d71e3f35ec5374f1d8a421cea78dc409080205bc6824f19871e0e5c5eb843309b937163f88898907720bc6e24839907201bc41d49fb952627ea78bc70d10961d4a78aca8b149a1d4a789c7811c893c4619c847707e13c3e66c88ed1e1b119c5f644a980da01ac41e44a78952024425346ef88fe1bbc4774f0b9d063362784c7571e0f29345458aab11d93c1618784670971152e2a585e70bea22ba781cd2506ad3c0636886cf00e13bfe036806f08a53bf630388450ee61fd44484efb8ed623246b287549df30da41b2817901d53bde609841318513bd61cc833908c20dd253cca79116d3bce0fe873c9b5701146d54ef1806200d43214eef86660cc45f54ee783de3b9c6f34eed9686025a775c8b918c53ba6386870f1905255e54989569dcf35b41ab4ee589ee167a6ecc7511bb21ca2771c031006a191276cc48b124d3ad65108e989c930ccc1ab4a2196de288476c8e489d3f048409180bb0211344e1988d129c933a7c5c18b6f1176392475a8eb78f663ada770c7fb11a93b7e18788989d3f2dbc75a86a716de22ec5bd8b8b1c923b7c7608b770e1a20147708e9f09fa33263948cc914853b865c588bb16f61a9c7248edf1da23a5674a8b8e9dbf2dec3b387731d6e2d9a74fc0a7014214c429c8e9e9dbb1da43944a1d9516287276dcb6f14423b663638ed78cb22daa76aca8b14853b4e2368ecd866237dc1c88ecc9ccb1c343b78e649da320146dc8e8b11a9280e5458a029d9f1c5442a8e589d9b2a747288376939327b44e44ecb803e02fc71b4ec9918e24726fcc70d100a37e2763c3d709b93afe54d8ebe9d8702fc2014a2180ca01a43698a211d313af60f7835a9d6f029c0508b09011215cc2ba85150aa1399e6b488ea9cc73af44774dc78f7215ca510ca2116dd2a963b48db91c9e23ba510ceb71d862dcc4848b8f0dba245c5b189151706238c05380a301421a9c30f8ec715562aa45528a8b15362a9c5108a2913c21a2c0928e630cc22d9c73385310cae03bc3328b4f0242046c4688dc69ccf029c05180a10ada15cc31d87b916a60c3c25f88d10246399a725c8431c953b1e6f488bd16b53ade7618b7312122e3c36e891716c624545c18eb716de3b1c75a838f014e028c050856d0ae618ec3dc812316a60ec45a74ec796ee14c445d8b7b0ed2212c6dc8ec59c9e23aa761c06500d21b5275bc06500d23adc36a4ec18f5a33c275fca9911a9398e22f84671cc53af66b488c89d6f3adc74c4ebb955a225c75cca7514e53ade5b7806500d2237c465873b0da6148c75ac66116cd3ace45d88849d631e5c6de4eaf8f5236f2756c2090f321cfa755c46711d93aa63f98ea78e1e1caa691c3771a460dd24adc95b01053a963c9873a947328ec51c4ea38fea2352750c01f029638da74fc56d16cd3a763638ca49a6334c43ec4e9b8cde2daa74cce93170d3a5e7478e959d2622e45c34e938cc62dba748c41911b13556349890392061f9a678c0a7014235524bdc00f19e225ea747c089010a1bea746c84b11d52a2665f88051511384e3868e129d17351c54b4e8991661d4a743c8d903de3a165518d7106ad3a0e4488e81954a39fe5538a6c9cfb22143f34e7b814e02843b387850aea148c5bb4e799a8a236273bcd4511d539d654488c89ce72114738c7150ea139be19883569cdb04943454d038186340a735c0df06d539a61ef80e507c1399e0db8b4e9bcf07bc6a149c19bce2702732c1ef0e59398e2018b5e9cc3092c4494e5f8f2a221272ec7f10e51396e066835a9cb308843a9493b844222dc3a9893b14f1395e2368de51cab0dd4729caab1ca32a2c4e24e4f955639365458a4c9c97211c3f38b7e9c9301a403286d69abf07bc6af4e478a6215b2722c30f1125390e42188ae9c83) (ReplayFast.packedGroup 6 0x273a4b1caa712c526d65538a26857b27b415e49a993da274a2f1ca3b0bc505a651d8168930728ec51645b594ea16d245bca81116d260653f88b692f329ec45b496394ee22da4afca7d116d1c7e51e871e8c53286c31445e39426178a2daca110b69257650785b489e727bc2794343936a0d0a15ec9a9057907664c081d892ab260c0ec416992f205a205cc9630171020e4af808292a32574041406392aa018a4a7c94f00c524de4a88062801f24dc0074935926a003a499c933001d24c6498800e9da31da47684d3f872a34fa241c84b090537663868dd8999f00f4667454b808e152a6fcc7731bf132ce4638cb2925300ac4944ee58e1a3bea6d0c7151b41379e1ee8f528a871dbc6f340fb807603ea18ac09d06290c4e04e83128373026c0dc40d38052034a188c09d062107de01581f683e700ac0f941f5805607d2115c03d045508a601e8228845b00f4116453f807e14fa2a0c03f0a85144601f85408a1b00b4286450b805a142a287c02d0a21012e016850e804f009c0254609813e1822068c02901a137ce1608f309be30f3c6e74a73814a29ca30ac3cb1e6d00d601a8df28c2700d46f84551808e15422a6c0470a99153e023854e8a5700d429540538082014a308c0a70c290cbe053861081d3029c3094031806203a2075c03101d503b601880ec865702941954329814a0ca20e1c0a5065d028e05181c2809f010402740518082014269ec2ab1a7906fe05181be820b010c08241078086041a122c045048908fe022823e8213010c0844527806a149a196c0a50659085601982148383028c0e04243808a090a123c045048d090602282408a5b00d42964529806a14a2297c0350a5d084e0198212841f00cc107421180660842106c03304193b0e0518f2e9d3f00c479c4d4b8b723b9222bc03508ad24a638687170e32003c0fa89291526261254cc8b3067607cc3954a73857e0cb2526c1b7074e12ea521c5990d35136626c8ca4938b1214462494b8b321fb226cc91b18a213642428bf10916315c22f88bb189a212c62386e111e62ab453a8a7315522a6c54c8aab151629ec52689c514860f645938b6b090e122404b85cd096209245b48add164a134448b8c551296312c79b8bd70662352c6918395173a3a7c0268f2a9aa73a044764cb58b321f9a2aac555112129762cc88770fcd29663308c4693b735ac46449bf809a15ca4acc5990bf1252e42587691e2e1c344028d431b72089c448872911ae0adc3038f5e89b31364619894b189a22ec7b78c5292973b0c3b9877718a2246c629488b94ea297226ccca5117613623f0c04d024513667968bf1189a13644458ec30ece2dac56f87e118a632d43b589131232226c6258c5718aa3d444a5840b086610dc21a8bd700e20cc4290874303c60d5c4df89ed15462ac446c86fd11d5252e6268ec30fc2314c3b58c4b09b232d444d8767164e2dac56f873b0e7a3c94290820700e11f8662684d91d861d9c488891b18a21da46258959063a135444288810bd617d42b9826d08021f8439e44d9994a22ec7968bf113b613541938c511f16315c26c832105fe222c761876716d22b746268cb50ee61da46298c331896245c79b8c55188e2f5c717833115562aa45568a8b153629d453d8a9914b229cc6a58f6b189e1fd438a8d531d463df444a87d70c3e1af44a58601140a16127b5cb2716d62b7c7c880711e4a1fc446a86ad1892050c2014f638fc61a8a792c73b0e7a145c0fe8f2500453d461c783971ec5276e4ed8ca49e9b0d5c4ddca8b13753c6654d8a5893b73b0c48d8c511e3230cc3b989da9e33246c6288ec312b2312c3b489db917631324acc91118ae245c62a888b1d861d9c5b58adf188e38bc5558aa915162a6c4dd8a9912b2102c21b843511ae01c43f88f1c92b30f6476187671e5a2c9c7a889da9117222c7a6494d9efe216c0418959152a25347be88031002018a445c8431d861d9c5938b6b15be222c18e832109aa3e2c62b884b108e313462788bb18a61e243be8c3318963dac41180710806100409f82a10fc6008c78c8f8d8a2e13ea7b5c40105423c643b282630e793c662a485471ed5222e761888b0ece3cb45f88b6b15be3e342058433087210dc26b843517ae315403883311f16315c4238c4f11ae2a7454589bb1f1e1e243be8f1906ae30cc62581e3104614843a14f8f9f163e3c62b4f9190461f9c2dc873a9f1f212c62688bb18a53e364218f8b18ae212c4238c4d189e3e2c4448ec316d62b7c45d8c53123a1df4625882111ca10043f385bb053201c40b884029f172224761891118a622fc65a4f898346100a7c3c81d103e01c27c2c2990801255e4ab80829f0716343f34f81858a0a92738c5391ce13dfe35f842b11b13df646b88d5085610a435e80629ef70ba417383749ef311fc7bbc6e511dd3dd6065842b06b13dce0b283589ed73dac04b4f7183ba10027b5cf6b0805254e0318a2f12a53dbe3338c469edb366c4644f6b828a008a7b4c7f511ad3d9e33a8c329ecb1ab46244f639e6e2f5a741c6071d0638ba51bca7314ea28da761cc471d863caa790cf2111213d867208d451d453d7e2708f5e925b24b40074f5f9126224418885ad1366142c4fbca2f13ed24be1888063125e26b24faca8313e93d7616d82d906e93b0e76183d918a60f5c7944f59853e100279dc40b0801))) (q (ReplayFast.packedGroup 6 0x1c2a811c33308ce10348114dd183de1e146e88e48a05707bc39850299376409e1ac9025818619027f1cab112822aa44e78aab13760ccc233840d1fc5365e1718d96a0470d641f884b9149a12ec05681550606034c4b4895a9fc302b47f050218bde352a38ec71d07e1407e1108e569ff3211c66c471d93522ac235dc6bb0d6e33f2318c3ad0a1b0ccc7fc44e786b622c4318872c8603139c28642bd89e22aa44e98ab105061c742bf85810f9624b44958dfb199610540f58301057916962788fbd0e1e1c4c496800f12fa28340dc870b0b4a173c2c3501d8c361874495497b92f606e280dc6271261398e23383b31cc540663968ccb0b6233f280bc9b906b6030c4e986411a061a9c458868aa02b20540318a66a0270a344d2896aa023181c4238890a01f2de459a8cfea01b0c54130500b83de340e52089b90e5a340c1ad50098cea3112803c71b200b18944f65003843e086c6665001881a0d62733ce6711913ffe6fe825309713ff639f873b059e08327fdc30f09713fe620a8ff783d60d5a7facc8d0c0e30f27f9c9790d121a2c7ee87170b4a173c09685871fe328146fd4fef8cb23caa7f6cdb1149a3fae4a08ab09fd337cc23b83930442394c7d64fe78f4e1cf27f2c30f074a12e27f1c35907e2293425d8155015a060c7f0c13701a625a44ba4fdf88ee0dda7eec71510aa3f6e4f68aa911d53f662918c449faf11ec23c8cfe9fab034c499896a9fa704cc6794fd192d2253a5b9cb730036005c00c8a1295270c3c5494fcf801e27e27e6c33313d93f2e7dd81349f9325b44ad4fc79be63f164f68aa89f8706e449b897e9f83003c5004fbf92fa06e27dcc7111f713ef62338abd1af335e44774fbb92e6332a7dcc71319993ede4f785869f6b3ed41d983a917613ed65db83ad17a53ece7d983a1075a2f3a7d9cbb1072e2eca55ec40d15793ebe7d78fb18dba1b8462c4faf98ce1b6c63a4fad86720dd27d5c2930fd53ea63568c709f4f17a42f985729f4b118420984b89f470a8478d4fa18c0a180467f4f9f98be318462e88450fb13e76073844706cd3e6e7cd8bb3076e2e527cdc3a307422e427cccbfb0ff62fda7cbc67517713e563568c749f270bd417c81e09f232ffc60b8df319393e3e1508f870fd13e2e7c387e69efb02542f787ef15360a8a7b7c5f30bde13ea7b5c1a7020d3d7e0db870a9c471c547114f518d5a31b274bcf0d1d2d3ce6233847717d93c364778df31e193c5e78b8f3799261fec6404f31992632646458f2f908a1f5a792c1a302993c5e6498e1319013bee7748ee78ff61ca274bcc051bca2faa709c70f0e512c6e58d8c8d0ff631ea6f9c47711dd36e66038677172d36565d78b4b8cee31125a3cc1117f20ce423b83ee968732045e68c8b1c26300a59fc5f7110a1be604886fa8deb1be404986f49677023c04586fa966f227445187e6820b069c0824b33966619d433c8b9a96672eac33b8c40965f147c2b64b2b8a2a15b257fcb0b15fd2c9e0d3810896471e043c58c7c80a702840294b1f963e2ecc1cd8b90963f0ec41cc8b9496371fd44028c78962f2bec5c38070961f19e45d14a8b95162c3c46a4b138c8605ec31e4acb9d2e1b145654b0f91ae10643568bda9617198c33c8b9e9613198c53d4ac7803a2b1a583ce9111aa20145ee4aff98c619945d54af797b2198c5f24af3883220145678dbb11ad2bbe036814c95d71c34573c22113da1d5456fc65506f12b6e3f38a9b10812a560ee8a9495a71e2c4644acf83de3532565c6930d922a6c0384ac781be2b0e1b48367059a083a55fc59b0b261a4c294863c95172a2c46a4abd86660e9455bc1ef06ad2ad6230839909712a9e2cd84fa95371f9c16287ee953306dc1d884c0952b0b041064a93867211841cc822106ea367425c4a8b8d5a3032541c1ed1a8528de3858a3711312a061988a9894ff1dbc7734a7d8ed236e2011caf7004529ee5718a7e94f32b7c53e4a7795ae29ea53acacf14f129ce57f8a7694d32bec53a4a63960629a252acaf314c528f656d8a5494772b2c51e4a2f958628ea516caef145d28a65758a2c944f2b1c5144a1b95a6289a509cae7143528462428d9493bf2afc5094041957a2842017c02f008100de55b8036804b00944ef4033806637ca04bc2eb14e5014e0178052809f00bc0274051805e0142013c0990072009a00dc01b012d006600c8096802f005c04b4023967e008a53fcb2b004529f6593802294f72c7c0114a79962e008a53bcb47004529d65a1802294d32d2c0114a639676008a52acb23004528f6589802294772c2c0114a2f966e008a516cb33004528a65878022944f2c6c0114a1b965e008a509cb09004528465838022811b0234011408b8116008a023c047004501160228022808301040114037806e008a4efcab50045023e04780228087010c011406393be018a007c9df001d262e4ef898a810728bc0414935945e24d2505ca2f141525465348950926f29a449b493394d224ca4d8ca69136118a6541862892632a0c4984a0f950629524c3ca83130d25b6541896c92d32a0c4b44949950625221a1ca950685281e54a8a6293df2a5450349a1952a26824b3ca9512cd267e549899e931b2a4c4c64979951625e2279ca8b09e52556545895493db2a6c53c495d953625720ecca9b03b102e654d80b893a72a6c51449cf9536) (q (ReplayFast.packedGroup 6 0x3ebc86cc6c71dc618f4320869f0d36030c0b680bd029a13dc2dc835901260214205859f19c2239286bcc61123230827b9c3331ee543566168919192a212c84050d3904223927b9c4171ee543462d98cfca19f19bc6314e018666105c70050cd8cde2eea865cc511096230c62650c9975a2e6448c8ba8a18f307448c8c3ea18b106c46b82af07dd430e23d8479199543064088a829fbf0ce47ef50bf88ce42f27dcca9d152e26d4345868902660fac2ed8fb912f10cbe2db832ea17b104c85dc1b7097542e65ab80170036006451d50b78cc6319a7b2c6b91ec942d684e8e90a167042c59990b18a46190a857c6410c86171429186d500a642b60bb8122a157232433186750ef242a43218523186942a65fb88c318ed429e63890a58cc63162851c6ad0dba3a446a288eea143161c5068063160a003a84fc18b016204da7ecc3331fb142763538640a1371c343b7872ca133063483b509798ae0ccc20c8dd11902425c54e89bb1fb30d6406186751fb2190a84bc4191ba2320462b8e910d4e425633a907f1889422600c8a26a07f01f41464d5b86ba02b406949a5803229a23e9c33308323a44353909511de40a4555471f8666106481f46298cfa0ccc20c871f153a2a5c4dd89cd1ace355c724850d06b20fc41f78db111da23bc0f280ad05c61b9409b897512ee25a44d280d3051a1f4c4bc8629000e365c33c8b848e3f0ccc20c8e9111ae1a9c35e8d5b211242544778aab155226ec4e78d5706b22b3c1f88937018602b44b580d30cf21c7a84ac6fd1d2140fe7bf8a9d152e26ec4e6903ea1272da456e867d0666106484888ef15562aa44dd8e511af6273c1bb8e9107e2062c35e9076a1231b846234f759efe36ec7ba4d978dc61b94199841921222a7454b89bb139a359c1ac83f107de23b40628d96a1231b8c372833308323a4446b86bd1ab633f44a98ccb14ca42444768aab155226ec4e7907707e14246199841910ba0b8c42983ef102627444dd8ace9ab70ccc6ad4fd19fa2034a847c6e1177942363318bbca117030c1ae507b98a631f438f852301860d740f19037191e211c64a87a90e7d40966318661188241fc63e81ef1f7f40941ae45b592a216d44b5800901a5339642a8c8692fb07ac1ae47d58dc2318a38dc8bd162915f623c847b0666106437188e912b6332c4988cfd207615f4400871b0fad15063e6828c89df22f45f8404b88ee150454e8d9b00962e145ac88c90ef2230c5bc404b88320ccc2a08a9d13760d640618e4903ca078c567850d1aae2a8451c8a971ace273454f888b1b3611e423b847b0cfa1c7c464804b0ef21e2c02f86bf018e05740ab83f509de2c544618b3489df19d4277870b0baa3392277cd9b11921d9c33186e311d2020c4ad89a712620a3438d897909de1f5c3f88ca51962316c3e5c5230e851c7e6298c7d0c86148c2fecc410cc2318a025c6631652106454e89bb1c920794567833306b214346ab8aa114722a5c6b389cd153e11e423d804b0d7a1bf483b8cfd1bf623ac1fa8ccb133e216c146404b8cf2119c23c847b009633f44be8ccb03721b8c2ea870a809719e4233847908f60ccc20c804b11d616d42fe885b0e1640ec7df45b592a2332c4b5903b01a602bc05689790fa60fd2025c6750cf211e423d833308321b8c38089511272332c4b589f92076034c400800b015e02b4025897907ea1f542da454188f211ec19984191d223dfc46b86a70d7a422483d89bb1b36355c724850d06b22b3c0f28cfd12a624dc06189fd12d61bf438285e30cf2034c00580af12f2000c2a08cca8bc7190462945419192198c33a87790a821c7c4a687cb11d6178c557508988322e145b48dd116ea19d483f8b64a10b042c57f507ba0f6421c842866315f1421e3318b40a10b2aac3708e910d7a1a9c20c88d71efe11e423b847b194a198c3308bff188241fc63e881119fa332c841cdc92103230c643507f8a4618f283ece490a1a0794679507b9d221a9c20c8c631ba232cc62d50798a3a18f283bc3330a1a0d6449b80ad20eb25dc09b507392a6269c146507186662a7454b89bb12f227341f883ef03ae1f4c146805d03d604dc064835c9ab714341578d5b136d41be067835ca0db0ccc8228359019204da835cbe310962f7a834c7130e2224b2833c61b0c3a24b2832c1df0545418e6d88c64a0c303dc495505f932e096282ec61718cd416e6188461180541664b18a3f0e55415e04c809d04c14156092869ea0a70b7417382589f930ddc7bd8fc901f5413e4ba897712622694824828c95af2b5c6d28ce1209d41464258c269a9f04dc6a7828ca09f30a44238c2aa09b1c3c62f504b912622441828fa0a093186c38d89789f7736a41ac49b199c2257614b87e88af3119c2bc88ee8d6f10340d884ba8af32aac4dd90451562250455489cf0666119c2068fbb09720fc41f78e4906b2020405681c9026e25d44bb8987126226c449b81f50a060c4c35b8579100e18144ae50478c2e25e2822c333082e410e06783589f772ac44a08aa9139e2aac4dd833308ce10341f883ef06b212e4056813705ae3eea820c01b002e011281fc35902ae0fc281ec7d90b561f7281dc97313420a341fa80ad026d40e640c9034a06f20943a050358f261cf2819c66318c940c64038605112140be38787fd0fb140660f7870d0a86218480c502d8372) (ReplayFast.packedGroup 6 0x12ec25c83591c920fc41f7850d036a0c0c05681e51dc7034c4b2899f1256401c14646f58dea119c7d788ee8deb012c48b83e318461b7437a4e7b98de35cc6154e1788ce23ba56bc04b122e2b5c5588941219238063328c20962f179c0744ad78756245448b8d5f066623bc4768d990dba1b945968b71184631bc20690c921c6214c4f28951137625dc7008359018a04da4d8c04b066639ec4d890631556394445e8c0107260dd411088bb191126c673d867d009618ac1998917122a1b1c4d888ed15562ab486389bb1ca23ae46158b170c82030c45e8bed07260dd41ad83590496102c70b889293631b1c02589170cfa18ac19983e310863ee445e89b11556431c4dd8b6317322fb41c986410186038c1ac8ad71c7526c63638ee311de1b6434d869f0c8218f42dc84f721da038c06c8ca1029a019c049808b1362352a7dcc04b122a245c7dc8c2b10963ffe45d8c269f731b1c33e862b218e438c477812512fb1b6434f4415866610544be4e7b809611dc73d86289f2f19846214e7b922e357e45e8f38962f1e343c08c1d20fe309237ac8bd1d2d18a645e8c0084a71bd434d404b8c52328c314825311a62e145a08af9123a0ccc3ea804b18e23ea48518e9108f611e454b89b51ace318c475861f0cc2258c3448fb918821f4463e8c8f15f7148c3d485b590321cea025c62904a62f240258aa91af63a443538419155626ec1999024809719f43148bc904a6234c490804b07561f54315838f170a2d0448e888908320ccc47788eb08f611e46af8e91153a2a5c55089bb139a28e481286c50d922c5c63182a90cc2310483d81ef06ba2bec4ab85b5142a017c0ae86090e152bee19288eb108623bc22f8b8715f6175442d870b191e06ac7c384dd1bbf0b0c3f44d5f8c522f2412988d31242012c1c987d511de2ffc20c83330d4e1af435f8c630cc231046af8a9d137640926afd07f18fa2e145a08af911ae204467e90832185012e6518bc90832234c199804b18e23ea48518e9108ee2a745ff89bb06b22b3c0618c7d1abe2eac1e290ae9abf030c85946298c520eb4846462984a610643378d5f15562aa44dd8d9b1af6353446488d703c61c9c3b387f10c522eec7cb87cb178118a665282531abe2aa46bd8e910d5a18a26afcd5f2119360e6d88bbc9abf32941298d5f0dba18a6852804b8c56012c38f862b009618a26afc62b083237441998df311de012c85386ad1d222a744dd8d9b06b2030c855497b8e822a543f64631952a1cf2129cca504a61f5481982531cf6423a129c631155a3ae455589bb0666357c7ff8bc919362bec5c38c71210a377c6438253074a30b448c8c9512f61dd442582a9082a07ac1858f0106ba225c44980c30c0e20246208d8318f9094e5c28b41193618ac55889411552273c5558e4d13760ccc286897b123230b4233840d0d6e408c1f883ef097239241ac8081025a04cc0f282530496034c71190129fe7267c146497b970a2d0457c8c9b155a3ae455489d3139e249464a84b10eea212c7f98fdd13da35644bd8c8f0e1a1c6438b86a70d5631f46fd895321a624ac5328817081604cc825847b07e13fce30f8c6292f72abc51c8aa913a62aac4f68d590d163fcc38c8717026604c44bd870aa1af1e4c415873c9bbf42145e48c631bbe0e4c86ac8c317fd377e638861f0cc2377c6204d598d5e356275ecc8f0e1e31f26efcaa9066627b45a08af9155e28e44e98aab13763af4353868b0d1204b409981310b4a31f43cb85231bbd43262339029881a29327ffd033211a39ee3188aab1b362ac44a089bb075a2324331878b075a435c86e840d1ffd357e6af90331935357e3188aab13760ccc3638e7b1792357c5ff83931d7a17f26afc6311cf618ac33e8bc9218e30b448c8c950d8e2ab475c8aab1c9a3b5463188c3190e1dd442590291abe31043038539112e093c3ab4d5f8c7a41fc27e8d5f18f940a655589bb066640a475ec64120fe030c75e8c7ca18f0e947f150298cc2310273dd08d1556366c33c86c71dc619f43158333075a3f8c81488c90cea102c3c2878b0c8218f486388e52192038c2918e7b1b4a31ea301c6030fee2242854d0ed0c813e461d68dd10f0a40ac2058e169ab304b434545a98d1616a4348463187c6436c47788eb08ce18c464d90d51f2118c6819863121191bd60d186a28c63329486d86311ab2222449290a90de940b67d0902ca1530eb43c588c9150e26e4475884b1c8237cc19986c71dc619d431e864101860d641ad840b03de239485485c720fe43ba6acd0db21cd06e60dc895112fd18c686d88ef194a436433c90e5075a43a43c588c9150e2a3c4dc89d3147218c48758d5911d62144720884311de119c23c847b218625444bf866316de317c62c8ae321e2054c357812d19c21a34879c5770fcd43c67d08cfd03721aac38550ef96ce30f422590d2a1db05b405e8030a1d7198c5b650d9875a0ccc1f190d921cd43a68438b28a1cf23bc872c66321b943663c588c9150e26e486c50dba1b61f52871c333081a29341f889cf13c543860f78c7ea1b71b8465290db18c9437e23b8ced8ef208844648ced1f59436e3708bbd0db20eb486d88c90f1643747d7833307c61b1c86c8ee30d3e1a6c31e8641136e04942dc816d139a0fc4650840b00ce23946d28c60a1bb119c86b50db8db20ccc1f18a871372)))) (q (q (ReplayFast.packedGroup 6 0x164c12a81e31ab5095639e87410f5a149a0aad0a308320ccc18088ef02aa1ae412a84159b763a420aac3ab02aa0ccc7ba90a315ba2c946cb4301875605541998f7508322aac55489bb1af6273c51282551a9a143474888d707e20fbc62881e50d7a1fd44a99077134e40fa02fc05f1abd09561d58a6a80bf11dc48d805f1fc213bc140871b04a90a0645e8b5884ab11dc2bc833308323a4454e89bb152e273454f888b1d7223a4140825506022034185870111290c061998e91152e273420c847b019e1b8c86189730dba032409b83f5153a26ec5128a9f111615f40eb862d12f109561ae825504a21c0444b857885030ccc20c8a250dba35341ac850d208a0794064857c845b36ec1ac41558ce22da202fc47708321f4c8038aa114721c1402f86ad0e362a5c6b388eb06662a744dd8a25154228e44da89cd08ce11e423b847b118e055430c8d5912f21a2435d902d09e21f440308fb72185055647589bb08ce11e423d833318a23904428815480bf11dc38d9007154228e43828a971ace23ac4e68a9d13762664233847908ee11ec20c833300be017403081eb082a409418080c90cda413c861893912b606e44b98a19129226443858137004e18241fa884b0616223c140822d04b5413e428885f17fa230c642430188ee0c02812c4770d720c068658bf080bf401c5508a390e0a2a5c6b388eb0666106454e89bb144a11dc812904f20c6017c067835d03ca07bc3368301205a430a180ca1d13e6419c4bc83010c71418e4758333083226ec512846708f211dc23d86bba05a1aec2bc504f88ee13ba812c6bf20491c165b486b90e0940b642f9012a04b1af435c8fd710a23142803c4771d223f8635c84ee8fa711dc20c833307561f4c54e89bb06b2033427747d386660eac7ba847908323a4446b86bd0d721ab456e8b69164a31443fa880d1fae254c42889a711d62aac55489bb139e353484c902480730af420c804b066618ac01c90070dba1b943708d5f205a413c38f87d3153a2a5c4dd89cd06b23f841f8504f874a3082816c3ab0fa60ccc1d58f750dba106454e8aa31376250451290bd16c22c746cb50078c56357c85188ef1552431c6bd90070fa500e602582bd0072246c8168a030dc21b8c37286dd08320ccc5b68b290dfa3a4454e8a97137627346b383f107de23b44298847010625444d38977209e04dc02e8157051a07941ae504f801202b420a828ca05b11dc3708ee29cf70c2c4068892944b00a4015835c94071b84630467b9bc6195a0aac951218628944d089ef0cf605540dc467b8e16181c302867b0c3e25e434484f10b0d1c1604f809b0e15157e61b850f8cc231620aec6ad1d2100e6025891b0c560af420c8e7b15562aa455689bb140635ec4e78eb91d223dfc46b86a70d7a40b4406880502ba00fc5598b05000e00e4598894f20fe27d4590850f0c0e1e342af415d8832235c40687f50fe23a4435e86a71efe0ccc0ae87d307de1904061835d04aa0944353864101860d740f2802b209e1c1444b504f84fe210c429828d134e254c3f48b7c82bb106446b880d1d221a9c7bf847908ee11ec20c83330c82030c1ac835d0056094481d825502ba225a81dc09f1f4140b6199864101860d641c985789cf737cc475891b1cf60576425901282ab0174199815d02aa0d74812c3f503ca0a32809c8bb117a2fe27f1c0c321393b8e45e8bf29cf737cc2bcc8bd17f90af602582bd17963b8c5dd908f122e2edc2068467161a2b145a8833311de2aac55489cf13a60fbc13f8579177e186435489790d120a0c2bb8bc50fda20845e0870d11762f0a2bccbb7161a2b145a8867d1cf615e27dec11f024205cc0e045798666103423388ef1552273c1f78ab112822aac4dd8e490d6e0ab42bc4ee3857a423c31582bd00962f2c48b8bb708ce2c3456288ef15562aa455889bb128243247de8bbf0dea0ccc2068467139e0fc4099812d07de0e4472b8e4906b20b7c0e782ad1dc53ef6315867d1f733f8c73dc3910deb22f45d942bd80961bd415e89b19362315256bc2171b6526c632c8c648b4b181c4258890857b0ccc48b8915136239ec15e8467081a0e9418784b913ca278c4f089bb139e359c1ac8e490a1a0fc447788ed1b32055c0f2818f0dba214c4238b2d16e240ec66542bd8666307c6118ad516c22c7436e86190d522b5c5558aa9155e25e44e98a390ce23564344868b0cda15dc0998131183a0af42d28c29184a20843d686310fd92b5e36e8ad69cf70ccc6288c6f167a2bd45c08c2b1cf61b7430c86a908ce10345548fbd139e274c63d83ef05061a2413f8c8d0aee20843f649b18cfa26c45558aa91562273c4a08fb9202625fc60f50238dc23082803c3931fd322f45f6497f8cb23082288c4ed0a211aee66589510d7625fc8164fb993760ccc6288b3d15ea30ac233840d074a1adc25c83591c920fc41f7850d060602b40f2904f20d926c633e833313622b5c37286e11842119c20683a5061e23b425c8853108e27944f189bb139e14341ac8e4907e20fbc056815703ca353a56bcd5f11dd26c661584671b62318237ac04b13621bd463986dd117632247f486288deb18ac0258917122a2b5c37a8aab15522ac44dd89411f72401c809c4671fcb10347f25007922e308c36e88bd17da3fa47ff4fb9939e0ccc6378b3d15ea30ac233840d074a) (q (ReplayFast.packedGroup 6 0x39027dbca4512bd3e860f7825c9f23027c04e88969eeb214c4764d85906a3612730d05703de2dd24a2c957128a009a67cc947135a009c130825d05b20c525c7c71513d92c4667c8dfa96071424403902a881f1fcc39441f7875a0e9461640c7818e2fa42078b0303ee2e3c48d8bd308ce2ec44778b11082310445ea4dbb876242fa588c91b17a62aa46bd899b0d722f5c35e86a70826235c4068ab112822aac7268ed508ce2d54564907f17ba18f440884fd19fa2c4445d8bdf0ede1c3484d87530496093425c4b1188ce2d5458888bb17be217c430909b199606c425d8251097907de0638be9171e07da6d1c305101a37ec35e880b11a9203635f84ed883a23620fbc40f018e2f8c5818be9176207dc208c66117b10c1620d825b901a235a0fbcb5516222b2420888ef15562ab476a89991ca2393475c8da31b7639ec45e8bcf067222ec5ef8d5b044238ec3ab87531f5a0df4276839f17b203e407b853d126a24b44c48947199607dc013830504b538ee6d988051cc2350a6d1c84b1b4518c632c8bd6882311dc208440f818e2fa45f38b03122e24545f18b8f17622f4c318840e9c331a9c71d463197a60e64208c8bd179d103e23388ef156225045568eb917620c3c5aa8b11159212e425f8411081e06c4318878d0c0e389c44b87f11086214c423884b10a22f845ef8ccb0fd233f454a880717ba1e5439e463188ce23bc558894117620c3c25f81b10972103c2088d97155a3ae4555899916aa2c445648bd50c6236ec44b86051f4233f44a3802704be087c6d14dbb8eea368e45d8bde8c632d545888ac91762214c4288631199640ec5ee8cfd0f02201c44c4d97876206dc25f4d5f84423eb26adc71904361d4a318c843108e212c5f08bdf10421e5c31887e89a3b13dc2dc8528971f1b845ec4b03818e2bda381c67517a9150623390ba818f00e45e680c70a823274381839312a11c0e5e68541193a1c0c64081ef159e26f46b88a4515463a4435c8c570d4e18f427e909b156b22ec64547038e0635c45518e910d4e1ae462b907f13d11c0e3818894944b246c64c4703979a150464e8d4d03c61c0c4f4cc450cc2319a4b9ccfd03620c0c665470994721c2a381c7ad1b4515061d6866f212d031e01c8c9f0a82031c5e689171862245464c830f074a103438489b913c61c0c2604709818e2f3448b8c31074a10341998359018622541718fae818f2f3448b8c31122a326418783a5081a2e3458080c7190207bc55e8781137a26e475c893f13c6098454c84c1036a319c38486611132009c40388091292253a063c0c7112b315c38fc65918cd031e5e689171862245464c830f081a031c4dc89e312e5031e5e689171862245464c830f074a10345c68b4916020ccc1ac8e49018607941718c750c821a9c46f8a2513c627844f489cf13a628e438f81b5025a031c6ac870b07e21894300846308ca333238fc3a5081a39240f2833306b218ac5c68b4916021c7c44a4a25979a25ce55a8951917a300a44ac3a5081a39240f281e306660d6418789b512c61a2c344813309e21cf483e89330ece18142d5896b146e1f4e0db80d28e3f030c3158b491602189c31286431266148c4b58c450cee034a37ac6611889150601c8c9d0a821aee3378c568c5b18142d888908a8300e45e68c9d075a327c2a08919186210346e88c8110561aec54389b90c591aee46486750ece36f4622462d979a32741d68c31081a37447ec8c808a8300e464f8bcd193a32642a086bb190218b43638fae8d7700e464e8bcd1932249437a8baf0e3e3eba2a0c039193a2f341d68c990f16232454389b91482327c3158b4916020ccc37a87d3190207bc6e8835b082e030c35d8c750a82340c09987110e263f523e9c039179a0eb464c878b11922a1c4dc83330fa6237c33a8c450a46190c061888f9a3e0d6a3e9c03921291c7e1d6878b11922a1c4dc8b8f16060ccc363871f11ca20d441b80710fa3038c171471f8d8e102c22583590a4a1c6e06186448c5b0eb43c588c9150e26e419981ef06b6030c520862c8e0b02ac07d46f5807219e464e46bb8d8e18b670c8f908afb078c68e4541937207bc1ad80c305c6405c63a42e38d8e190215ec6c720fd075e071864082ab075c2a0405f93760d62025c80b112100e602582bd007205545dd86b91d222a5c6b3805f1b05055601c82bd0096055485182e3178e360c48d8bb70c563ee2286c5b90d450b8e85182e31b050c066bd89c285c72b145a8841906662aac55489bb1af6273c7488f7f11ae0fc41f790c50d4e1af43fa8805129e24dc4a9898712ee269c1718137001202b40fa835c85c701f414686410392422a0aac04b0072017e23b86f480730af420c804b066600e402f90a302aa246c18086b91d222a7454b8aa31ca227346b3894107e223bc6cc88ed031e15f4171809d16c22ad41404301a146307c62483a50e3e424c2774155a1461064199815506021b9437186e10a1a1ae47488a9d152e39446b388ed0afa2db4171457d807600f41be871a85c70ccc54b89cd07de0b8c1f88a9d1376289404189511996269c4bb90710c3a419c09b81e520dd14368518c4909de0e4c38f90928603106419988ef15562aa455789bb1af6273c51c8a251d223dfc46b83f107de431438286bd0d723d943f8827f129e31444b487f5100a313c6258cf50fda) (ReplayFast.packedGroup 6 0x277c67087f11942298c2368a1299430e7465f8a87148211443be88bf145a350c0f1836b01c2447a509c011104228a43d18a691036008c1ce8cbf150a359c258884306de277c6708451104e20a4022804714c6212c516876514f6456c3339179142628f474b87a50db2083c34f8ca106d503ce008839d197e2a3475c877d02a6010c0178037004a430c4498f13061a289c81d80f3145e0f44070811e8f4724243d149e786ce0dac1e9820e8f47004402288bd14ea277c67084511036008c413882910421fc4045808d005e298c28384ad14ee0cb423689e706ce0d940b6820f1b1609ec50d87670f461ee45168a3d1096389e3038f0a93cf004422880231452011c017808f07aa0f4c5178a27041e0c3c3c0836b01ce14b4074856d1b2e28f471389e68a0f298c283891714d1141e0088a29008a010c3be8f81150a141c6b38a7507760e3422f8db114f5141e514877d150e2a145208d670a0e286c56c8a7a8a0f114428383cb041e0dac0b684cb1b15141e00884511452011401783671b9e3e740b681e3041e29e46c587311a86133c2838a2d222209ea7c0c8c90cde0e3c7ce8a7899ef00444ef8eab143610fc67b8821105233847c088f322b61b645098143080e1f8c68586a09f03004421f80450086117c2368d8b14ea05b41c6836b077a083a67bc011011a3e0467b88eca2f300445318a77011602344ef884b108e28b452a8ce1118629d4256846d1b16456c0a18a12a2ef108c46e4a838e1a45e4541905322f52a0e6a18a8322ed45ee8018ccb04b20ad467e5053843e414c3a9517983da45de0f38cf2a2eb0cc44608a74a2e707a419a835a882b10546a6517190f2441a8b7c6e71c8145b648a8a72a2d7107c0f8835ea2d310341998a7ea2cf1bb46e451658a0a008a8b1c85511d9458610b8278a2bf14c4772515d90861fa28adc6e711dd456638b87191261455e34d91558bee1f9a0c4c187031223ba8a9c30f08463c8a8a8cd7b13c5453e19b89eca2970b948a5514d83a2071c1ab514b85b212e28a4c33d0c3a27b28a3c0ab19e5451621f836a9fef1ac446c4ef18c0e225a571c41f1fed005624e84008027107c1ab82b109710046008801500262b8c77851438d723a428a0c98703e944fe2ee8750a27b0bec2564d09853e342289dc42308da0cc41c88aab156226ec728894106ae0dd489cc24b226f108c25c513586620e4423580f906ed410e21090429bff0e442308dfea267211c476513183320422897c8d90816448a571c65915c544b611688d6a257216c4ab419388fe0ddc0c988eea253203c81591278b5e235212dc42904b5449623f80f306ed448e36e88ef0d16117c0928402a24310bc49b89d6a23f19e451744c386d2130c1b5511d8bb6446e2718584a2331bcc34d5117961229a288aca4f151a33026c4c2210742362456951138866100249dc8450e2a24ea888c7a514791ade23286b6a21f11ec7bb415f897e057c25c510d908623ca885c31d05f9442611a848d0719441e14f87e89de33bc453c510588da0dd271cc78503de38e446451038352068c20251018e221c4c4954e279d72389a87fc5391ce543f6091811f0332070258bc571162e15d287dc0cf0a12140c67950f992c62a5a87bc5ef0d453a9e0f88ea6a1eb20944118070a1e30f54877c0e506cd439e3d98574a1cb14ec29e8ccca1c7113c2288070916f272445b50dd82861a8a27ac4f50aa1436e30f8978a1b3100c1618408a1970cc43b4870d0a8629fc1108a3f0846351c675875306f2120e1ba81910905431e2098a92a18722446b188c8a1770b7c0e7828aa167100c20382f31f0142be104873ca157108c1d281ef212942963c0870f108e1ca484ccf13212f2904537507b86ee41ec2358956a12b3b544dd872b210b22cc1ab4fb787820efc57f4ed18b4e142a71dcfb70e5137e6104882510460d941b4817900e127ce389833512f11bfe214881111ad1556389833513d91416402870d0ed2212c2aa88eb0a0a1d447688e4d14e21bfc44845059096155447587690e1a201428285dd1bf229c45378ed51af61ca446a84e113e627f4326853e93e716bc4f986330a1537e6425855511d61774282803f11da42140ca87690e1a20147c88891127228046fc8729148a2a7c37f88d49bf3177427086e10a7d155642587690e1a20145558aa9155a3b547268d7b1d72350c3948dbf1b6638ec46a88d71f22224c15b81c70b5e0b640b38cfd12a626b44c4831119aa07ca282c84b0ed21c34402850511d62aac5568ed51d7215543944505909637e44258769100a1414849c5591121141601f884b0ed21c344028a7114de29b476a8d7b1ace350c3948dbf11aa235c47682b70a0a059c8428cfd20f937e63b4870d100a3e445388a6f1daa35ec3948df911aa13f45b4908b8d4e18f2842c84b0ed2201417282db1b6629265248892a1070f346e7507d8bba0654665507b86ee0b941bc5077818a0cdc1ac4d878c82190c0be8d869a833e746a05071809a15c267dc71519f541be3c288c8a0db006400d80429ba30eb46e850638f1e2322752c5251d49413e30c868a9a4b34941ac504583920ab4146503f8efa2f020e6c1cd03e940b638b8978a04b2a5c4da8688a02f1974592500793522a8a535c3a714d53f862b184f50a513aa63c081ef1d513f664758e411096320a7dcce0d1b86))) (q (q (ReplayFast.packedGroup 6 0x2863fd870f1c2a1cac20581e306c9021e1d9906e80cb2d6c0508b53073201945c3906f1d1e2a12042c8091bf501a6236870d0ede0884783875280cb019448a8b8300d22d6c236808513c2359c47986e116dd02160508b53061e01a40328edb16b60e6423684b9081623943f889de80d301945ad80a116a60e640348aab1b3641bc5c38087010a2dea043c84b1c1d02165ad80a116a60e640348aab1b3641bc45d8b8680d3371c5ad406790362392032cb5b01422d4c23684b111ce029c0528b8b00ce019440287fb170601a45bf406580ce2e2c0508b5316b611b404388e7010a12c4256806516fe1c3c0448b83107e23b45548d7b1e32235c3ec840b082609fc2008b5e907f239c05380a5108621544578b7b0f362482044c84713bd0196042808701122d6c5c591fb16e6019c0508b53073211b441f8b830f023ad44ef88431c961fa42cd80651dae0c3c5548aad156235ec75c894111aa3b7c38384be93bf354c789483f96b602845a9806708da12c447380a7014a01a65a788af11962482033cb8b0e42019c034883f1d322d6c0508b530fe22dac5ab8085010e239c25884ad0e42277a5b5c39903de0cc42118e8519a9277e042808701121fc48fd8b7311ce277c5b588d7152e3a3e6b38dc79bd22dba5b5c40b08263cf45af4b4f908621944768b7b15561c343b78a2184423c524efca21119a277a510ca210b363a3c34d49df93be2b1c2bed1f716d502865ad80a7014a02840438dc717062d3c4218e93170e1ed445789150fe22e2c2be8b5707a609ec8fc88bb048d47ee3568de11d6d15f6236857d153a33528fcc0a5014209f40ed827a9eb709f413d81db04253b5e34f86d91bc9019604280651dae0074150814c9daf021c03389df02960a8a75bc6dd1bc92d3e74c8b5b08da23b46e38b831d6e2aaa2bece511376288405280a107220cc48c08b4f042e2dac13b857d0c812d3e72889bb014a02841c883312302085c13b827b03c60f7472d8b4e9d6f1ed445d8b6f16f61c347ad876d16ce3adc76b4f5b91762dec5b78e4d014e028433087511eb62d9a6e3cb5b08da029c05091f923f62e1c45d8b6f16f61b844798aab1c9a198453e8b670a62371a8fdc8890962239c4638924a3f3212c5bd88bb1d3147de32c8b6ea3eb091c13951f3884647c61988358a3df109c8f6c6c311b135061838d40a3d722f425651e988fa23b28f3caab11d5479620988d68bc3109425c45d38ba6178444851e383c6350a8f0c59b0d35477e18784c0a3bb0ad425c51db8296101a8ecc7fb0e55475e34487c711d53a6e50b860899e333c474d4cc9900a33228eace4d0ea1474e5278aad1c5d4746205835ea39f454425d51cd8d723a8a8e5c7731c5147260a586a2a38f3bf435c8a6f1af63a8a8e2c61f1f8a456a8e1c47d10a623ca8e0c123024202ec08451bf81ca19028dec72d11660d6a8ddc57309ea15d28dcc8230a361f9c2fa84faa36f0eec1b351b588262faa226c44d19c146ce21f8400a3631fcc3eb4adf916a2b7a8d7cbeb18363b3c60951ad82f600d400f80eaa3570a843f651a386d20d940bc91a2a3530d948d3c43b087a01c28d2c36906ca1cf439f81790b8e468e16880709a030a7c6804f7585b63dd28d0c8d511b2202c20e8dfaa33f100c204817d058601c28cec3d307aa013a8cdc983155d46662e4817d00e1406e312901aa32f1a44344818d02b63f2a8cac6450e720daa8c9ced5137642143965191901e38828c7cb5b0032005c00d8a74a31b23b46cc818905ba332a8c5c02d00561cc28c4cac1169a254a8c3d149067624c2533c06314ce204a8c2ccbf1a4e383287bd0f70d3d460e5a780190036005c517518186620e441ba517f908a2f826afcc5d1abe302a6a0c30d19fd00460088d40a1c70044871506d802241b26c2c0111b0943d600890f49bf300446fc4d878022361a820c01120813e3e0088f8e9f4700447d1408d8022023259dc01116753e2e0088f8a95970044565408b8022022a021c0110085023e008808e808b004402240478022011a780c0111e0120ee008883a9e37004478d4f8780223e1a77cc0111df136960088da4889700442254d0b8022342a696c0111a5934e60088d389a1b00446864071802201c2682c0111a0933860088ce09a0f004468350cb8726432a8bec5c70a5145ee37388eaa2f3198451e51118b7216727c0c16f02993c2e48b91169e070b041514cf7864209ca650c2c106d5284e0b8814e8f470e5c19885079e062322012c01113be20844148ce108a21e8c5348025194205ec1b3836b0cf2083c1e88a2e804b00444108a290f4629a44ef8ce108a2206c01188290fe2141c53b8f0b197e00443d18a6913be338401286d101e719bc53c402580222a146758a8d1d722a1c52088211452206c01187a314d21df44ef8ce102a620a43f88037008200942838a77118229d450990c311263c4c8188601060e0c346fd895301e62624540907a994300444ef8ce108a21e8c53487f1104220a440d80230a0e29dc7858a2914c6328453a8cbf19ee212c4618a2c9e170e3c1da836701c228ba67bc01114c61fc4410882913be338440d80230a0e29dc5428d6719ee29ea650c0110f4629a453187f1104220a44ef8ce11036008c2838a7714520e74509846d1ad632fa283c90d0a0d284e00887a314d2206c01188211452) (ReplayFast.packedGroup 6 0x388a96bc84b1236318296ac7f318bd365e1878d96a5a707ec1b24ff388c23fca14ec29d00314b4654388c8a59f242c63352cd921a3082965c23d04621f02964c4070342053a963c437086a01c2962c8e52587110c960c44100e14afe2bf8cfea57b0f4457f52bb86ca39a41b552b9809a2bfa8eec2bb23b94ade1cc833b0432441295ac9cf1e214ace1c783691f654ac6434886b002d4abe3f387ed05ea21a484452ad81b21902226c44d17821de463b444d8ed61e145e1406580ca11328ccc06523314676032919ca33f01948cf51a380ca468a8d4c0652351469603291a48023019400850e380ca438a6c2c0651b0943d603290f49bf301946fc4d8780ca361a7c7c0651f1d3e8e0328fa29f1701947c5401980ca006200bc065002d006e032801a9e030194780483b80ca20ea78dc0651e353e1e0328f869b4b01946d2444b80ca112a685c0651a1534b60328d2c9a73019469c404f80ca013a028c06500a101c603280709a0b01946824ce180ca3382683c0651a0d284e20384010342284a955c61b0c3a333a677c779044233bc46452a98ed607c46a182bb06ad4a9e3ce886f0a921d92952c70d0ed61ca2951c81b0fd54a8603286c90d8a01c294fc17521dd4a761d48cc0a5370efc94cc0e5251d476638791d8a52f0b341095295859e0daa4d2c06500362692776c0650de21bcc776529380ca0824857873f0b8e468a948cc9908da30aa934cd4719d649a445983789fe70e747f988c8a34f01948d3528f80ca43bc1b48011251b0b34945c17d08b14a268a891e4a50f03841e68366a50b1ae4770528380ca33843f4508980ca006c84452819e3e22427c4c171242935c63378bfe93ab06a47c444b3872608843b7870d03de1cb451f8a471a8e33ac4ce8d71014e1d541ba837920a609641ab835b0bbe064415984b302c6255c4ea527f91e649f672780a696a7212c5a98db2a4f71b14351527988da23ca93bc7ed0fce0bd4151527580ca006400b801b143549ce1ce8d22a4e30bcc151526f82f60d9a936c91b12222f8c5f488bb17be2f643308bd50f72245c5f3850517ba18c4935c0650a4641fc39d873f162617241678070a4d308843bd8754a4cf17b427c859ca4cb00842cb82a4a42b067c90a52638fea2f82930c1a924b9497e35888d4a4bb068434f525b8286101a92cc2990fd1495e42a8be0a3ff1edc8ff5255809a4702381c70317c9494e1d18bcea4a3104c7fb4985931a26128a5c93513113fce5488941150a33ac54389cf1af6104c19c899b23ca0c147d683f107de16cc0ad87f51bf6452c0e78ff2a49f0694060432f8bca0cba926caa919b1492e23b833906f9492607e808aa48f39dc46a5245818e2f42921c8d51a8a3792920c50517c548fe05a8134a47b3aac6a291e4a47708cc13c523993da2aa447a52379cee3b8291ac2cd080148ce6fd899f051548c642a8dd8a45f4794916cd451c2d218e42a80688bb7359c4da88ef11d61a2417485db10c53b9e3878ee6a4570ce4911522997a20ce45e752278b76167a70dc3911c35489630b9223a1f22352910cc0f03de2ed290fc391074a2eca90ec1a50949486e352869b02e2053290cc06b0dad485e60a8805181d485605f814ca0db019400b906ca4271c349094edd8e1a3b728bfcbe322fe2f7a909c7510ede1da45e352118bca16dc074520f88ae1a9434d81710b8a1b5a906c1ab1bcd482e0e080a302e6013408f520982f21172903c0650032006c00b8a72a40b1544901c5710ae616fc2965201809a09f28ffc04d04f547f617c857ca3f319c45cf457d80ca15f28fbcf6511a92bae3b78aeaa197201486551b9868a46c249dc775127545a61249168a14b1fcc8524039868a00e277dc7c51df5344e1ca8d129d4f1ffc753488180ca05b4038487f90fe025444051879166461a8d8c249018d45a647380c6a21320147914d898ef23622872c03f21c900e64738038a00700f480145898b1246e271cc3ad1c7106e604d81b8a01f2bb480750ff8e1e46c2860c3a522d12b8e1d28ae29d4b20b47524b038f022c0a7bec5f71ef938c638a8e30a0fb1dbc86050658ee643fa820c03f20f93c0e1e191089da3138c7684155855e055274cc2f120c936ae0ee8f0299e315c42f38574970f019400c8017003628b25bbc0650032005c00d8a7684732f2411c8c8696df03640604b6780ca36aa2bec019208101960328b7716de2d9c2be87ad1d3115f62be8b8716de2d9c0328cf116ed15f60328b7716de15f45b34ec188ee3eb22becec10af93be600e82031df142ae2118e6f872239ba808c46d044246025b7c66116dd3c5619b80d29cff181c3b988451cfe43fa783c6e11c813b6e3c690108e971d2c7174ed791f21a6a75ac41922593a563718dc89d2703941e883689d1f106446b4e4b84120f2c1b24e2d88da4602032c0651d29383e0ee820e9b8f10fc4724d519aa215b26a9c2a10fd12e2e072836a9707108c8558b7f953a235a5bdca8d11912dce1e880e50fc10b6e25d84c105b60c4a5b5c33106f12d8e4e9868896bf1c4c0e3872a96b7218447682e5014d01960328e9896af13f439449f793ee26ca5a7c01f006101960328b6311762d3c5bd4b539c9e23ca5a7cb4f122e2e2a5a7c06516c6141471649df9cf223b241fc6b911a901960328e98814f1c343a94065917a0192052c21503c1)) (q (ReplayFast.packedGroup 6 0x1f9c26689171db22c6c44a88ef15562aa476a8d7b0e5223543cdc6b918950e2626388e484d31bc4350423d812a08f487b83ff04d21cdc3d58793071109a69ad90f707f6239411e802108be13f43b382690f661ed43cd852900de16e48d58cdd0d361b6471981e3042a43c445e926926e613349baced51c9a1cb49b45269988a2f346498c9f1902319c6458c03175e14e477d822101ea0e7c9348a3e9c671a6c36c91ab21ee0fec4728e32a6e72aac477536f9daa39349b593689c671e6c26687b50f66117c3b388d106ca27a44778aab1daa39349b4936b188631946488e3319114dae2668e68a6d331e462d8c77187214e47184e698e5a3bec5f081ef178909a69ad90f707f6239411e845f09fa1d9c73493690bde46ac85b82690f6e1e7c658936484d34d6c87b83fb11ca4da42f791ab0ece08f473490b70db2117c9b78485099623bc5558d9b04d2078c9b58aff21de4dc67d988c8938b323c63e8ee7193509a613489c4a6df2394490536d879a43ba9b5cc8f18fa326c63191d91b8636c29b4c23d26b643dc1fd8e6900421a6c2c585290f3a27129b3c7fb1c71271647289c512414d966478c7d190e326c8b18dc31df54d8e6938f16a6c34d7c4764ce599ca323a9afcc7910aa31da734d0f70286024c0108cdd0b1614a42b487b7093601c424581c11cd14d7608d8afe9cd3190473491c121da07fc8d4535b847a008465287b30f4e14aa9abd357193d4d663378c4ca6af32745e68c811e6e38e45f452d387a64b4a99cd33918854d562668b1b2462425c7ec8aab1daa39343948c7926a7316c63b906518714b2e1e98364a12f31146498c8b1e2e425c77e5231963632646428c8d18f631849659230847b232c11e44b398fe2d145c48c89179630045f38331096549fe110927ea69f280c9a79351993e1b84632534fa1964d369a4850526971b8462d53498dc23172865cb8d16922f346408c8b17d2432c6014a03940632629a2cc8b184e31745e18c83174a3c1c7f58d96a6731984632531d9932321496c8c8ca597321429c8c3e9dd309140f04ed9992e327c6328c9118fe1fcc394875d9b863c1a266cee918f21c5463b438983c20e2412244c9a672314211eced9012608f439b8ca521ee148c29283ff07f6050c0f080710eba4b2c98e82d306421f02138cc6518aa197c5d642698d461d741ff81e0847b3b6487b83ff07f609c4010858b0a52050c03885690b32239427e823d0f7a07e4169826903c108f63d29343047a325c64d8c9118fe2f9c5e587f3265108f622f876716364d0457f90b7047a078c46193490faa3ecc65386fd151108f604a809305a607840e184c9099a08f48e05341991a2f1c63d8c9517c64ca63878e38a2670c841694271994a43dc1fd88e502860ffc76c809508be13f48d5869b0db244cc2b4851f00e24cdc22f91330db21d9c58d9341268a1ef40fc82d305fe09c419091a926524d2c4648af7216e329c1d48505184d4d2e5438a851482359c7ec8f16a68b2c6c36c845f0ece1e9457f934503c642dc9a4c8ef15563b543989347994e31f285bd0b719394d1600e81e105a608f40e184c9099a2c9c090534383fe1d740f053419932323463d870f11de4cfe6e18728a2671d9c3dd87c3046607840f191331962326a899d33d267e28fc6b38cb122654cfe58d8f1726661cc463c8c39108e3a0a899cc8f2266327299ecc610cc6325299dc8e50872249299cc65918c14cde64b8c9f193632447dc8c7ea66b312c62b8c4f18a23ee4629533398c6316c6308e0d18bd3b66378933311723b627abd3350cb23d5a99ad1f9188d4cce999858b25894cce35083fb11c94cc65f78bfd17f63bf45fc532f866233ba995d32b17c94cb664b8c2f192231fc1d49184a6572f3c5f18be117ba32ac8c2532997ca321c6478c7d192a326c6168423108a4422993c08d0116023c4d2866714f54c960a18179080d4c8e6678374a2cb4594514532180e2164c7c5531f8fd220747c3925ba34e496a0cfc1a5033e102298ec2f709594c6e0cf80bf02114c663be87f30e1e38ea98bcc890d6231aa22dc06d00de116a6b2c76b014e3594464531588e611d46655313843e21643a952e580324b92988c3270f3e09ea987d0f71a961a8a986c86910d641b2985c07121a244da91dc1fb24754c262e290d0a60f06ec3f053058cc62fca981ccbd01ca19042e28f0121c64c06102836c9fa704b47e94ffb87663fea97fc79724d54bf675487f321314bee0d1840913aa0b0c15252f988323a3c97bd00707e14bd66fd897102694bce20c8f688063190c5898030a5e30c7413952ef82020e32976c59b0fcd4bae6818a86a5d3121420152e78aee1a22972c0170036298a971c987129d4b862cd92769e470c3c79152df8036005c00c8a7aa31b137c2c3505593360fc43539054865b09ec13c82c70659451e292863c845735ec7a441c7838e0b7c156822a9b5b36b4385512b90ba44aa89bc0e106cd4346223844500e1261634f869b0286164c038422b845626140fa474d88da1d3438b914682c3108c4f28a9d155644dc25d8cd51bee0ad48c6816121a14b7625c8da906ad3e162208f84a29b45345cc839d172945361da83a317d9451e2118391066223b45558aa9156226ec7288d7b12820dd41bb8df719aa004c1ac914d02ca16cc8a352db85860a9a96cc8551d8a) (ReplayFast.packedGroup 6 0x4f5c261941d26c64eb43cc8702a6c72a1c5428d7b1ace23bc998cc1b26c6327a381c767274e1ec438193ff11de2aac5568d9b1d724cc46298c8f2826326a998d3cb11920e5c998541d8db21d9c3d58793274f4e9c0638eef17a146be60891af176950462dc84f70a4d5036608884b18294d8e6498c9925e62fa26afcbf31abe2ef277fd0d106d50e06a038d910e6e117c3b39363094e12ac04a8d4b281a1b64a0888e50d46102c0b7812527ae053400f88cb07020da41718eff2632149c47787b115562aa46cd89cf2832506e7da88c8a833305c5f2833307e1505e1698070a8234d8c6c894110f4e248aa0acc0b00722f62a09cc41190e471c64a5411a6c62482a07c0db01815036a039363095602546a5869aa817324c3fa8c98a6c724049b1540994f2196453d54078126352c9ce5405866610341f853ed82360dfc09153dfa70a4e6c9ef80391812304c6038c11238e30529efcbe317be2f545f091c717ad4e6e0638c1aa6eb30a48b18c26a6c7230434f869b0342352c04a84a49b2302949ef93ed261e052ca00869b1b22122c46594049b234f7c9f680a5261e052ca00869b07f623940a183ff24c2117c27e9407273612b4177808d0a2a146403882d31196078c36c876726c636443e1820526564cd44e24d918db21d9c3cf8d90a6c74dd49b24d9183c608448df8d9126c6326aa03c49b117a501659d94038a2a4e0aa00cd4b09ee023a9ffcc67188a199c64e5097993e425c64c5221a4422f429b4ced51c9a1ca49b453fd899a4d9485b93ab15563b549ea8b1b0e52329a7dccc13181e302c60b8c150dc23ee29f8c38f0776031c9f85257a4ae2f7a47acc9118022f9c6328c89175a21546898e5311e94fee601839717d14fe61dd8ac2a7ef19049eb930e8d3b4fac34e53f599224fce42a8c88a7e3304c6078c17230a30529f7c3d106cd4fb69ef930f03424fae9eb8640a7d3132c26893e782462bfa9f2c43911c94f8e10882d2a7c3005c01153df919632929edca690cba4b7a9d0c22119f54cd665d8bff072230b265dccab19754c669ec8c56938b4e849e488ef1556366c46489c4881f117c3b39335081e1e949ed440f88be103c06388b11166304c6078c1726323052577c6a30036005c577852ca7bb031c6044ed998fe32443878ed8a7b71334207d3d911de2aac76a93330cba31f4647840f19294f66633865d19394f5e05e9390a7ab31fc648840f192d4f4e58d88d6a7a3315c9e7c66d18894f362828c94a79719bc62a53c99e2e327a9e3cc1917ce30bc55e8bca847b19bc62540a5847a498400c93a9119602929e2cc2508462f729cfc1ff05a50296052930f07f6239411e92610032127424389209b234e7c6c88c9ea73f45349cf93a1150a363478b5363a78a4d8c6c8cd91273d4f1663e8c9d191e23bc6e191d8814b08f49308019275202929e1c48d12454f066408c931932300c9dfc39723094ef633c8baea6eb133480488ef26ea2aaa052c091014a00743209391261d4eee58d93bb18fd4e6e480869a814b08f4010939b014a1cdc85293b3003205240d4869d1a96164c15085270fd21e5c3d48884a7670bdc9d1c29b03c1429624e849f003102969cd823d0042117c27e87670a5a115c295806f23561a6c0d4801916ce0a6c243849d092e42949d187b90f664ecc6e380a4a7671b6426693b3277223bc5558ed50e522c6c9ddcc910fe6325a9d1c1a900321274243829b16ce24846e381e1042a1edc492539fa29a23229b1cc9f19024d8c9cf50a585361b643b3879d0f421e9499a81e103c64e8c4778aab1daa4ccc32e8c9518fa2f2464790a518594e8e6408c93193a1c3c9d153b9978231dc63c8bf7276f458c7278ecea76b321464190a5184d4ece5e68c9f1916324c64c8c031e2e088451f8d4719f54ec66278bf1183e312c6288c4d1776211c03453af977a021c610539f979a021c618539ba73e4e6c3d68ca4a75b031c9b88c16a75723bc4768a0310964d229d4c2fb05e61fa29d3d3a511de2aac6cd9371179245a460b53a5979a32745f483ad179a322c64e8cef18054e6e010852d08ae01b49cd53a38db21cb451f8d6711de1aea9b2d36519394e8651f8a451ace2a3447788c919394e7e010852700da16e49cdd39b273b06a40d0869ca73700740a686a2a733128c2508018a72f00e460c8bb5181e4d9c6095395a70a4e4e0638c1b181e30442828c14a72305b40a6538f8f5e4e36063938b980e4e263308c0aa70f19845ea5385818e30629c1ccb10bf938960638c1684d3319c6458e25188908f6134823d0126007487b814d02da1902706cc7f1c1a325a6e6c3331b9938367068c90a7032f7c5ec8be120ca2f52153c1e111820912134c02104d21cdc153858b26ff095465240ed823e04840b980eca6fb1c543a9537b9822309c5ef90291749433e30b90cea6f3314430b8c60a6ef313c38a8c4c8d43326c64b8c91179630046448491908a116e38a8d88878f124449342a784d21cdc11e80950126008400e8cdd095e12ac6528255078e01b4037814d0d4217dc3f382a703c20e1c48b806d0f5a1ebc029801d08b60d94076811f018e36e29b9c44b11c94d6e8688e3387760d92262cc0b0c2e302222dc45b098a048477c4269847a02540498021003a117c27e87670a5a115c295806d029a09a42558ca50f661e8435086d90bee))))) (q (q (q (ReplayFast.packedGroup 6 0x2440d281a11436257425153c385f606949e1511f917a24724a5c29712960062263d2a10d8e1ecc3db84c727d2129a263c4c710d621a4490848f24ea00649fc80c6898f25644ae9427124212342659275098e0d9c06344a1814a0bbc482925d0a2a4a84363863b0aca17147f086a709fa1d9c88f84a1092a124c47f87a127e221ec00c93ec91ff23fc43d8019094923fe4ac895d094b005c88b44a1a5421b1c25088ff254225742529427834a068425153fda00e0fba252d3a909494e6620c841317a5128e060808a89431a9c3b384a309420f1c3d093f110f64e649f653f192b225749f6d207002e2e1c0118a29243b1c34664511f814a0bbc48285650ad217147f08867198a14b4364863b12b2244c487911f2752129490e93c383364d72676cc191802322464d8ced17954e4e607899b1849447e25184a12732070400b89a527da447a17dd3a9095d0bbe47d82ef03520bec577c6fb012a22f425742fb85de06a447d80a505f618ec37d809515fe4e0c25584af0ad213449f648f5a7764cdc46a8a9d152e3b546b388ef27910bbe47d80a505f61b1c31d85c50d4e117c27e876705de2bbc3d987b90f4223d449183cf1f7343441b34aef814a24162e28d1d15de14a247ac0c71826303c60c87fb12090bbe17780a50b8a0bec47d86c70c76117c27e8767216e4e0c47a93fd1f721e9406393c321a24e4c9f88366a787149c25548f585f64e0c47d80a50ece13f436390b705de18ec22f879d0f6e13349b2939712422bdc47a93938a4e12ba47ac5c521a246da177c0a5012a352c57780a505f6171447d92a10d8e14a42b494270f661ee43d093c3094e0bbc179809108be131c26884cb05a6470447a81ff158e023247ad39318ca327c37088f4a84f0244a139429094d50ae9b68afea853132c26891c115fd509e2468920a84b3bb4a11c01b27b7006400b8b08a7ab007c27b8a42a73b22fc2664ed9a776103c6538729148a2a7c46a903287034eec1c04527812606846a586a4881f31f464d8cc919290bee05285c509fa115c309852f003e15a417d85270d4a06a4480840f0df6025448b84aa881f24040d486d90d9a007c9ce84ab095e112c48c840f07760d9c26880eb07160482293c0a50b8a14bc30984570d4e117c27e87670a4e32943d987a11db24eec48253b597864ed463b539d812a4d860d486faa4bb115c3098aef803e290e17d86a4920b133446a8a9d152e3b546b393c90e524d82293c01f05f624043524381948235ec46a93d485f705c40d0814c814b02941c0852705f61cdc9d48a430a3a498429189050d3a023c51e88cb264d241648293a91a2e261434f808f05320fec3f482d3113e1d6c4424905920a2bba521c38105f64ea429380a524ba06a434e8a430f5a145c1c44a43a4ba06a4293838105f64ea434e93db014a50443f385f7003628f45219326a4bb0e0417d93a90e6e149c05291e11a2e1a6c92e939ca7b72414293849f07020bec9d48737014a478468b869b273b29e4047859304aa4f6a6c8d1a706d50beea1182fb24c2149c9ce8d910d3a0e0405294250a2a023c37d54259a3a1a8c1ff87eca84724049ce5421a19632629e6c66b175d4e769308527070202948f08d17130a1a6c14c8d1d273a1fa4046808f1436501a9cec3810a4e2bbe4c2829915dd43de1ce88c895df23fc3f442fb8a4e0e040528457273a472434d82fb0fce241c2fb801b0a5629e40478a1b0cde269250dc7b30f42221217dc2fb198a0232293caef0a4e1474052852324c20e049d487370a4a286c7be8017147a49d487b84ab095e298c00890b9264e1ebc01c5327802e4c9a87bc52724c20e0457780a50e6e1474292890114374ea422f869f0d361c0c092814d0b32286c035816f24e223943f48a73108623fc25584af14c6004485c8dcd139e397e55488ec94871e9c72f452787022bbc9d480a5148606a47be801b0a4e1eb40d4801700360e22521c38115de4ea405291e10a4e1eb492e83890e07290c00b4527a8221c0c2934aef9b2202941c08aef24c23a7c9e6801727d643da9e6c0a507022bbc93093cd2842145459d54219a3a1a8c0a6806b24ed501e58489a4a79b02941c08aef24c2240474fd3eb0d3d36469d48380964f31f464e8c9b279a321a577c457273a14345248f7d0d35292622b8aee8e0701bc93b450d85f61f9a1c0c3810e0623941fd8441088614340384703814a36441c0845f0ece1c0c28e8523261e4f7c0a58a3d120a4c9c3d387950f5e22f4a104703814a364439b83810e06501c3b38ca50f4e1e543d787ad00a650448e48a49117a12b46f893df0d462c9c74f88cf023e3d5aa10ca7514c629540118a27145a505e9d08e4f22c529268e4849b091633745bb918f0036481c5c3908914aa008c9d0830f108a1fd452453df9a2e500434d4703812a0bcc1778d4b23921a8c04683fb0286146ca0b469d802e17bc8e4438981e629a21c0c38107120e04a038d910e6e23ec38185230a4a4f7ca1084af012a352c37d869ca84300449c752f3982e323c64d8c9525e62f92a0fcc9d283b4fec4645413a1a239aa008c3bb00220d929efcd910e0635de29193828e0723ec1c08d910e6e1c0c3d387950f5e1eb49ef83cf1aed4e9e6488c0119123b3c5e5536386664be2381c8fb280e3cb425780951a960e046c8873708be1d9c34d86a30db2) (q (ReplayFast.packedGroup 6 0x2324a218a8714823b9a082d4390db24fdc00884fd0ece4e0c2b4879d0f6e1334082945926ca147c9cb943728a24eb446491bf251f03941c7928ea72f4f24353945aa6cb13f436c9459099a184c296845728b601b4351943728a23c9490a88c9017a0e3c08f4105899a1b6427e944d0a3e42dc9b2810528824a6c8df5365a72e305c9b283bb018d4e5e266939728ad041685b9441158e2cec082838d03b60da431d80e71e4a4c3aa2bc38f138a23245438a851482359c475935f24ae0eeca2b943aa89b1334309852d08ae1a8c0368f25242a068c00e86fb012a0904490838d07765132a2dcc9d26ae46fc35d5459a8b24ef464e5459a86e51447cd88c8a8af215477d8c88a8ab2eaca29c67118a532ae6559335179d51465438a851482359ca228ee711dd513e23b8bfea89719d46035443983211dc6004ee7a88611dc7735439a7ee50e4a1f879d0f6e1334a1f856909fa1d9c907944b285a1a9c31d93c928822bfc1e6913182462b1c898811ea79332046498c9f2792331c770544da8824d5aa25d43f241e147c85b944121a20eeca16863b06cd512657b9447a37e2bfaa22cc1919123244600885519b13b9e7738c0ea887510c5fb4ee79dce304aa21cbfb1f32384aa20caf7018e4e5c60b543f9a3a14a42e2869aa87b30642338c2ea6cb305c616846726c950ee6098467185150e69fb8920a86f305c5ff847726c950d60f78be6a7ef242c9fb54338d8e184a9fbd38311821edc48993f6a8631bc43799424a85f005c0a653f7917e1d9ca1886f319da13f4652942f27ed50c667684fd0ece483ca16942f8d4e18eca174ced9832326c5e58c01185e0e842308ceca85f133477b8a9d1daa366c9a38efb0e5a323c5e281e3256641baa16c69b1d3e024c6a5542b991e4e4e3378c4e9def4e4c46c8ee11ded50a661f8c610cd22ea2a13d4271096211c6415427990a21546465417879e0d9a008c8cb00214fc62668a9d153e3b54445872918f231ec7978c76a76f1e9c3d985288943500c65243ff89ee1fb49d48cc507fe1a940d484a0881f31f4647870f081d09be5fb839717b9004665294030021029614c87ec802302942e28ca50d8e09bc008891d274b1eac3db8528802332946bb8010a09b1b8462f494ba6e223d654386e114824cca293c4ad0352149a008c0a500223294950826f0d4e1b1c4a5845f09fa1d9c3de88f505321d6c3f448f5a16e23d476c86e11437413462d494b814a3294363826f25420aa431d80110b8a1a9c22f876712961cdc3c98d911436121421a832505a60a649d293f1191e2f2464393b717fd4fc67d99371150e2a345428d7b149e359c9d388ed11de366446a88d924ae10aca0b86e527e1505e6418bc5265e2fea9f8d1631002217480753a598062fa419893a49297029465286c704de4a8400885c508be13f43b385290f3a286c2438489090a10d4192942b07c612cc9f8829912964f8a9f8c4cd26ca4d5c9b893b9150e29049b54a1b814a09bc50d8ca4a7cf1fb43f48599108623b4972426f814a32943638011091609bc9f387ab124d4f9e008849b014a329424f826f0a46014c24586c9038218ec2e287371b220f7c0918b32894b31945f38c011a262eb2137c0a5194a004424586c9093e070424d92a10d8e18ec2e286a709fa14a42b484a5059a0b049f893f904de4f9a9f8c7b727e20d9c20383e12636046a252cd9109492566378887b12b1129624f848b093612743b393f127f21e949fe829912961fa443d84a4a7fb133476c53f9917e1ef29f8c7b707be4f9a9e1d3a905321fa43f6859911090bbe1778c9aa71b023c4424d219a421fb28a9cc9d191e2f246438c95282e2ffa831cbfb0fea2ff2261c4cb1249129e242892485df323c5e48c87192a30b45f287f5108a454a008c0a50b8a0bbc39b801127524f0c9f890630f5e1eb412a863b117a129c261938ca7e300845218f7d0352006a9f6c65d282a319a9f4c6930fce17dc44253d59c5e302a9e1c8b920c54e069cc93fd1d21447e60b8e9117c9418e1778aef9aee3292521c01f0b36290a008d063223e00440d48aee80230bbc008851727054dfe629866d1881497633a8c42a23f2404831c0a527aa004278fce9117c63a8c5f049078cb63102286c36b06ca0efc075437f82f605f41b5401185de1cdc05285c50d4e0dfc291863b0d8e241c78f8d770022129c261938e8023148c39b80110f5e1e540638c131832304460a8c070a1a3a8a008c01112453c7e48380a506fe18ec17785230e6e117c3d587930f4e3c7c83184c3094d418e22f85231e3e17140088a1a9e3f031c6098c11182e2ed460d8bd1180e21541d688ed1ad2418a50dc6c71241241e1bf88b91aee0bba482cea3182519ce6478c9b1882321c64a92f30a1b3c7c77e44c7a7022f8a257cc91188631946449065192d0dfe177873706fe0292255c1e10119128e339865d173d0dfe2e2937e85f70efc1b442ef814a0bbc17d81a90d2614341bf8cc5094317dc00d437f85de029417d86930a1a06a425092a112961b1c31d86950b8a14a42b484a3098e1bec25784ab167629742fb87eb018236ac15f837f070e504c1399394898f241c56544a38352252c3d98901095e2cec06080ff15fd128630980211efa006a17dc2ef014a17147f089050ad2159492e863b0d8e4a8428a84a1098e447c9e182fb0126) (ReplayFast.packedGroup 6 0x36ee6098c9118522f146dd8ba6a91f15f4836838ca91b3a3c5ef544f8fea224a7f9cb8d1602306c64c8ff3193d454e60b944f22a5124664c8c9d1926322c5e684911805522e60a803917c55226609803917c1498e9318be2a0b7416c60d548798321ae460454859822119c61354838faa327282ed05d18ad52066aa88eaa64f4c9c51e54638f524e0a9ead4631d564f52a3fc03919b22f3a8abc59922ad0c6618c82d2a2ab16648aa5051a0a230aa958c3bd06c941d67778c1b1932327c5f48c03256241d40568a5c9fe730c47f98c02a8fb2cfc34d44ab8fd247f42558884a8f71a7c35186f11a9551e61f78f29831a04da15ac897056a2242251d45509463ca28efcc2723be2f0aa3bc3f507e20b841465475827a01c2a39c8f728cd51c600b814128d7515c0384aef88463012082caef020941d618288d711b20fd41f785b308ea24dc83a54619aae2b226afcc0b17e630842308d5e9e573cac623543780d6050404682a2a7b7305c5e48c87192a30b48638bfea6871ae46234ca1a5c607ca3e1d34317e1158e19c8bfe820b158ca1981050f86024c1298d4b0b26239422589250ac650cc3e1825308ae0b8c0498d4b0b261bcc6504d2581ee439252ecd2511911f0e9ed85632866041452e87bb0f86147c74f937311f2249205dc0bb00851f0ea1984570f861a6a9a1c461183d29769ed8563286629749a18e9f117e1bea9edd4370ac50bd63f382f50fd945961cb83af17293c966078cd917ed158e0828563123935566aa884b17fa37cc60a4d55982237cc5fc495983f209ca47fc017240e2e1c00c916525c9227e149946b01191f0e309852d08ae01b403786a31e4a007493b475ba7b63bb22b1c89f0eb61f0c08287bb0ac623fc2b2895909fa1d9c6528d5528c151be00c8b08a8c31bcc60b8c7d1dda326c6438c95243a21f438688050d4e51b4394864114d2291406f8a9f1d1e2f926aac89f11fe3554082889f0eb61f0c3dd85630aca256447f86f3194a147c320946100e22bfc9568b09053a07e400c946b845e0782a32cbf717ba0e5c1ac545d802e5172a30c0e315fd51769038b87003228a40119307900a4a9247fc10511fe247295ec1f903c1485e08d811f07ae070247fc105113e1d6c3e187bb241e15942b184fd0ece485c353863b25424874460945711fe4af4819921d15fe4d1c57b945d150e23241c79307266951765208d7b28b23a4440292a518214af610292bd06d1516660a8e9117c5515e43e82930fd150b60a3808aa43b31f464d8c87243a32529fcc8051d1d485e44f875b0f8604143dd920f0a3e1904650c8f728b11f0e3d28a5d26863474294943f0fce49ec0368879034650ba3adc89f020a13f43de93430f8618ec95088bf0f7a1d9c90b875b0fd20b0c65047c3913e04143e187bd2686147c27e876727f222fc90b864101be039c3ad8b3b12ba01c290bd385018e38946078bb524422f4460a92170e620eb46938ad2a7f3227c08287c30f7a4d0c28f86410eb651629a1ca5d0c2614b422b806f0fda094c14e927691eb331c747489f820a227c47a4ee7840a0d9259bcbf70a0a2ff2563c5051855227e48e84fd0ece227c35385c50a521e949fe489f913e329247ac10509fa1d9c59b8ee7273e1a9c31d92a111ea031c9c28c0f182630543878cc891eb1d9c3de9343081e4f2488b8ac7071e230c47a5343a68607fc4e2539fa85a4c3c9d68640a56717c46a549c585860daa47ac9c511ea2322773c7bd09fa1d9c309852d08ae01b4037869b0d46516c36c8f25003a230c10793191dce4acc4e24b37820a4fe244fd42d261e190437993d6820b227ca198105274a1edc2dc852b28b60b8a082c10528a2227ca19891911ca2274a35851f05c6438c0bc845305864a0a524cc0508da2faa44fc4fd0ece2cdca32889f0b8a14a49d2879d28ba041444e85c50c264a8431d87e905823bfa44fd465166e041427e87671492094c2c984571a3a4e943ce9457113e1f94a2e864101ce037c8688071273e022aa2bc1051492094c68e879d0b264e9422b8b3709fa1d9c320945d01ce037ca2b545d818e305c6078bb524422f4460883ad28c1292652493a50f6e16e4295930da8b61902958cc1b193e2fa486fc41907e9292659b810500221d9c86f884310d64ac443491fd261a00649728a2714d2292474f86d91cce0e3c1d0838d231d437e08294510f3a519459b946b0a3e1fa4320945b0b3251b4a2e82930582005c9728b8724ea289c53480c726b646fc53a8f9b21bd51b614e87e8a8d7115c3f3438383fe07841b48383048951a614b87eca8cf04f40a39457a8ae01c2a32cb371241518e6188e2f18415186464945f9a4e426aa2ec07105460374046545b8d364eb435154519a3a1efc43287e6966f244c082945b0b8a51449d288c119da04142e28fe10a5215944ac88670c264a844ae93a50c762cdc3f4869705260b04161836b28ba022c06080fd15fd517600b908924ea269485c8a2927323742a2dc10510ce1f9c2c984570c8223e4a2cc69f1d3e220405e945792ba022a914d3d706d53bbe7779228a8a31e74a26cd1d166d50ee62f943b1b6151061e68120a87311dc5f84105820a50dea199365194a4fde98782e3275b068c9eb5397817a0b8a9b2c69b285a115a56fcadf0ea93b9e60b8c7d191e326c5ff87fb1be6370c70949c5938a))) (q (q (ReplayFast.packedGroup 6 0x345c44f92bd264d00de08282ef130a0a64008840105de041434d85990d3e05244c282990fd247f439b803529fa0aa468b94f50ece10d4a568a7714d229cca0d8a87150a35ec6b380370f5223dc2554037945a02340208037006a28ec3f488430e421f143e0888910ce298c9f3846f1bee335447581950b66204c530895722ce29ea177ccdd28624cb4082950520421a8c0a194f5098e0bbc01a87670f7e239436c84fd0816110421c80710a3e4c64a3d8be5191e2f2463e91e7190d51eea0d8a871482133465794ed24ae1cb40f78bc310aa2f12996ccdd265a50c63db9382a6af320464994ef193d4cb626382ef006a0414a8290210d46050ca7a943100221d9c3df947b099a4d5c36c84fd08164cb4a7694f3191e53bc64d532da0421a8c0a1843526595416263810528620044a78829508021104a8254f3a8362a1c52084cd29da39a478bd4350e593376082801129ea0bbca1884c719ba408435181430f761d9c99d86d909fa4cdc78b93d3081651ee2008295265b01c428f8ca49e2f2a7454b8ed51ace3c5c76bd42711d53376a7994f0898f50c41778105002251ec0a48ed7098e1edc68e8cdd003221d414d822f063e0bf2263d43129ea23e4082801129e20a5491a84c69daf0414a1882ef29ea00d400887670f7a1eeca3d81491dae1bc400c822f0286329428f807103f252b2995cc8f193653bc63e4ed789fa1a6ca78857711820a540fc94ad0802085c2058441086a4eec9958ed7265a4fc49e942efa8c60bbaa82c4351241131e08288f90d3653c46a58295012a0a9a177c105286253d401a8011098e4cec17795038f624e0aa78c69b0d3e16e487bc14300e13b5e87b8bfe99572fec2368c2885df1d9c3e0852119561b6481086a3028601c414a8401081610d4a70942705de32be7da8e6699571a7c0a18071052a53c420044c7820a50c4a7a803500223b5ca3d814311821cdc3b385b91a9601c404a8295295a0a9c20082170f62102c2208435282232bc87b8cab11922a1c54689b9149e131c1989026a1ef323c64a90f7193550c6a7a8105006a00443b393df0db240848e48a69147628b452a95012862298c42a8e66aa03010c022838f072e0e3453a54ff82921022a28c79d0f3e5142a7ec10529ce2612a7dc3ad1ccd53d6a7a94f98f3a4e0aa7bcc8f18f22f845e28bfb03de1e8aa7ac105117e4cec48e4f559c82211c7aa54f3852a100422094f1886a247aa18c08d2861539e22088e4a95b0a540f05345a68a322a73bd4271ced4d1664294a9268924ee64c8bcd18060cc449d4d318fea34c47b451e783de07dc42a919323cd50d6a1a8bcaa65331fc5e58be726523242948d29117f952a6613846d17f15006a548c50a7733c643ec4f4f88463da21c4c2a1081100d60828011006a0e242e2863b25423c4e8d38f4f1b210e2646583888c272fdc612846d277114b6219936c8a5730943fd8c288713041401a80110c8246fc07380df1666147c8d380710802100c14a8291029229a40479422806b0414008852b0b8a184c01a91a70e6e1eb4200840306d6052c4408295071114ae0828011280247246e384fd0ece539c296852b00da32943d987b90f4250248d594f1081610cc26693bb295a1ca45228a41153e29bc9e98bcb1912325c6488c2f108a3c4aa78c40103ba5292a56c4cd277631dc63f8c7b1782309463c879b108a0c3c1c094aca9df3bec6638e14a9b7326c5e58c89185e2154a6d54ed98fa2f04612935f29b553ae6478c29010e2f12431cc5d177a308462f886317e553a66268bbb183e313c4318bf0a9cf3294a72c7ad2955538e7268cfa895f2aac5548e4d1af612bc7118f6919093a2e7458f689e1330a461e8c8318be2fec29c8f08a9c3327c6458c99179a30c4649940b29bf211479154dd908e2ff29d1d3a30031536e1d98e66a9b3219c99054d7a356023ca6ac7e705ea221287bcf69153a39346cd8cfb190e43dc6134caf995e2ffaa00c5b908ae469c39b8401080636440a5888105320a54a0053558cb231729a6c0c72912522c6078bb517a2301442392fc8df3025437c4dbb9b764f54a1d8e9710aa4d2284bd097267248c49a69354a9a70234047808b11fd53466448c7f192e2f2c6178c01299f212c03454458a0a303a6ddd44515562ac476a8e4d128246bc6dd8efb299d431e8638c9ea99f2fdc23b93b8a99b2ff45d98fe517d904164658104a9973bbc60c8c89192e2f2c5f38c01288608844258cd907263952784c46d1e115326729837ca98f2ec472c8bcea98b516c9878d4b2987024c9eb54c1a1a20d9273ec2f522ae39f2863cc1b191632645e68c31218e300a9c7c7ad271d52fe63b8bc3184e2af45ef54bd998e1ca2a5dd45b06cd52e63308c60a96f309c2308bf8a96b19845f754b3981252c632c8c0aa95f196462a54ad94de224aa55cfef186a19b462354a7a94e31329a1d34318c952a635c8c96a94f1ae464454a586d60d941ea80eaa9472eec77a8bf0a9431e5c9c1522da45a266aa25c0c72895527e4258eaaa8ff3a445f48bdf109651faa49d4931811527646483b321994fb69f693dca937244c6164ef584423bd2a4cc8d927322f446fb8c0495df4e645778bd0a92f2a145488d6712823c3c5da8c15180a2fac2368ffaa92b385c82888eaa92719746055445a74e393ca22549181ea3f7a7b3c66f1ecd) (ReplayFast.packedGroup 6 0x2a5420053fd8b3613ec3f385f529a94fce3b38a4b14de2a1c3a88891119215641d68c450f622f329f3cde111d94f2607f84a2a76f14c47268104a7534a8432253a58cc6317a9bacc9b1dfa323a2c7c69f0d36050c2c78070a6df518c48e535d992239cc64b534f8d4e15dc34d53458296345c86c84030d4a4a840be85bb0dad4cde950863c99a7334c047532f879a4c2a957c017134949a63d48cb0a20f21ac8834f59a7523d62918c45f080948662cc88690fcd45e63d493fe9d8b3b14738494b803a052c68b80df12961b141058d90a12f32f45994fe1a1b24a827c9c95713560c52784c2cd254139962ca801a9b7701bc90c450d86fe1432481cfb528362a146cd8d671205252e35285bb234e247e201840705e60a92481d37511da495c481916316f22cd457681611911240e5be8b3915e205846484737859a1172297c3a1265d04166438e31191d004601a88bb006a22fc0084037803605243524011806e3a7401a92af006e240c00881050a5e514448e452f8b8a13dc3528171242a007c0a681970d4e500c27e87670a5e15a43ce87a5081e247c9f694410945004601b80110e6e4a849b78737006a00dc2e2890300224a8431d8f130d4e13f46dd8767118602949e493bb081e4e0c3d2937112962a1c75f93369b7753e401a4907a27637a239bc7371207528401ac8cb006921fe6438bc918fa39945f24737a55e483a308cc2d08462f922fccf3920b515966098c1b1822301449e8bea8a9b2ef462e8c5f17e608849be4035806a329228ccc9317d2417449d4381977608845f842ef97c237dc614423b920e314a01ac03511724abc01b82ef0a321b1c36486a709fa1d9c11d8105003e13dc28a86a5029a024ca6a84cd267248c46648902847700d495780370b8a0bbc7f085190d8e4a8431d86a7002213f43b383e31e264f9c43f84cd212e43649e483810aca14543dc814b0d2e052455494d30bf23b5c14a88ff269e100411d82c905f90bbe01a80370a321b1c950863b0d924abc2e286a700221d9c39b87af0f5a14740298611020a3c5c45e887f21b2052c34b81490a9a4ce498d8dbb0bf2023418c82912746070420082170236102c9a294e105de2364a138a03153a538c7844dbb90fe15342fc801922f24b7a28cc035255e00dc2e287a7276e007c3d987b500a6347436392a10c761b2400884fd0ece1a949ae8f93242a05340cb811b1236146445e8dba9f27014c1f188bd02924c6c48d81c102363c4c934861310c61b847c9535d806a1e9c3d9944c9aef1c346e94035806e1b1c95085c5002235dc01a87bb0a2a041486c814b222e0a5420092c7124d00d6a0180350022230401b85c51aee18ec36481050a52467c2b481492636244c0e0935c806b00dc36386a7002213f43b380351aee1eec28a810527ce4ff278bd36f0149131e3fd8c24806b500c9f980370d8e35dc95085c50d4e004427e8767020a00d49d293e7099a4f2486c814b098e0a54200840b265653cca0d934b150e29049b58f16a7cf4a8414c93e6a7e7500c01b92a10b8a004408292c7080610040a58295222d084696382991e7a08449b453e7a5421fb49b7c69721b14da619292c705a54d5e16187eca69b322c5e68c931862300c60d93a1138e3bd2996d2c708094c9e7708c28a55f232c957531da69a4e6a960cc07177230ec5f78ef518394abe6529403006e1a542e28011233e0412441c4cd26d117de2fb8882a4531ae45f8516798a2318432f8ba886334b1c18c8070806f232c01b4f938c2612cc9b78aab11d6349c8b38f929f033e0491445199836327c9ab8413186112864728519258100de2508036a3fb23bc6938e4125210c661488318a3cf2ffc2368c2ca2cf495c42a8c890846309a7c9d4ef27e532e665c8ebb873a0e845db4d27985237945fd4cbb84a6455c17a801a94c73aec475490398b6198461c489f98ba12be3308c3a85df4c74a7094271fb212bc784403791960bbca7a8105006a00443b3803714c6240c66e85b922ce227c2559116920753d453182ef006e455c65d890329a932ee00881051a4e00da531c10505de32ec53193a50b721a8c1fe889d0fd5298e65d8011020a0bbc01b916714c653d401a87671f25459e8d5869907113e4e27e8cdd0b724b0c7c9886709561fa42638299086e01c27c9ccdd0d32102414c8071086e248265dc0370db20bbc082803500221d9c79e8cbb274a01b403785b92392094c5348a3b011a023ca8088c9150a359ca6c932125ca210c4754cbba9ea298c01b82ef020a00d4008876709fa3e4c2558913098d298ea818cba913f337434c83890db2102414c829f00e205e4531889f0d39298e5348a3b145a008c53195011096399a65dd46319753e4e36c8d272392094c3f392af14d228ec531884329f5349e34c84029a0305e43204cdd8d460ff43f64cbba9ea1f042918ca4913f069c06044ab8de6052c684869c806f0bbca7a8105006a004427e869b0d3e2614a7e85b90b320a6401b889f274a100414c81491a2e10d416684ab0292340400c89a5170e42e44608023197651746938cc0913f00dc01a82ef020a261414c869f02921a6c2cc94f5002213f43b384011a2e10d416684c71f463e4c00c44c794d228ec5148a2d144e506c0f7945e8083219c3f4403785de041439b80370f621a6c2cc869f0292261414c87e923fa)) (q (ReplayFast.packedGroup 6 0x9fc22f87d922c60e164458aac849f509c1278a1108063ed422f89da849f3ecca13897d1ccd07968d78e4f0ac903fe07f84a703ca03fc9b78385193a093c9cd8c6708e60efc9e6447398ce538ca1b87410416080c93b859300e24ea49b0424f979a327c60d8c9919161d9c649940b08e621147918c310776093c6bd8f691d46102c353847506cd093e4228a4b049e4df223ac7151e321f5c2bb945a849f29bc543944f049e2b4a0f2c38501fe327c9b78c1b193a538c3b38ff303ca11d46fc8c9d17d24feca0f8d1f150d11d63d88c450ece3fcc64f8c991916324ca0588450e2a11cc10483cb0ce61f5c2bb8cef153a2a7c7268eb908e933be7b48ea308161a9ca2d836c8ce7211452d8f191c9a29bc23ad0931ce511ce64987151932211464f940b17d24cc46bd93f283cb4dbc07f8c1b18060ce43b38385193a3fcc64f8c9919162d245808b8d0cfa2f3424883a10f8a23246778a8708ea11cc6bd81e50ce621344ab8da28d831b0c3608dfa8ce7322c11083a118360ce43b388c9150a33ac1bc8a8d149e2a1c6bd8c991b123d0c38b8c9918362d245808b8d1b4624ac0788baf079a4c2a0f2cc991836327c6018bcd074223245438d7b060a2a146b389cf1372322c19c8cef08e62c045c68be928fe10647478d4d1ee6202c0f2907320e903fea8180fe877b1a940b890f481ff4dd49b790cd182e326c1c28c95179200e45f286731562250407f838f077630b42098f0481ff19cc558894126ea43341c2936f182e00e45f28bc9077a3254a71943727fa1d04105820324ee29a42c9807101b605041b380c10816111c07f8c2d17560c3c23383b1097119ce8668385190e3254425948311d50ef69ba90cd190e0e1464a8c9b26de323c9ed87b1188219cc10483bd06ca102c745906518c54f6e1c290cd19364dd49b78c1700722f945e48c95191e1fd4643871510961d9c7918c2d07764f6c5548d7b1e323a8c7b487d70d4e102c2bb94baa7b71f5476b4f2388263c8a9bad0cd190e0e1464a884b26de305c64d94e30ece2ffc23b8cd915562aa47268d7b139e3d0c9ed87b129e608249ba87410fe247946168df9879637e29bacc41182e321c4258bff19b22ab475c9374a9e7305c64d8c95170a2be49798be5223e0c143e28e8f1b9a4ffc2d987f102b609fc3f487ed12a616644d3888505aa0a329edd0cd17fe321c1c28c9510961d9c9b78c1719b22aac72884771936454c5e4803927b608845f28fad071e0e7c5d5930ba9c650dc9854df9841237e43a050cda19a538ca47549381fe010aa47cca5289732f457f4d719ae22fc2a1bc7351046468a985c7412616082c101859924ed5056070836ca6171d04a6a820b0b264c2a9e4c7170ea1174e2e985dd14e23934718445b982230545da8c1308b62faa866d36f070a32c43d880c70ece1ec4a458c1110962ed45e883ad11922a146b38e2f28293b160b886a49a3f26e46bd8e8f1a9a1fc468f4d6b91021912517c8c90cea141e5ea839717dd0e2e5eb839717e10e169b794e31d8a20641c28c9d07161d04105820324ee164c03893a90d750e2e64f8c1b0f562064a718be9066610643a08c9d179a2fa41d6876703c6141a1c2cec510324dbca71944b0e82082c10192770b26166c03893a9070a29a40a080db01824f244624385a9c6512c76288190e82082c9b7820324ee164c03893a90f561d9c4629493219a080c105881924ee164c2cd8385071e0ecc1db8a2f103249dc2c9807101b60504060838b291d28be53b930b145d0e161058819040649dc2c980710b3623245428d6729e635ac47788430db21fa46d59437011a1a7c06d817d01820e141b354f388be119ca47c81924ee164c03892190b36523c06d814101820e141b384471241523e0458a77011a0eeca4753a981ce4ea2a25d36f0f56512c712515d93a22aac1f788ed04fe4572a25d36f0f521eaca2553ff88320ccc1f7526999b22ecc8dc8bce9d8b1ea49ff87a90ece49a476254ed8b4601c2a71c733006953865e18bdf23723042a50c419128551ee96392e8a6df4dbc48e545fa58e1a8c3f18406a8bb23bc4759291109652a2a28d42711d9339e21a8ce6a6df228c1fd51e7a3ce3272826d2a10d3d14be24f849b093a005c29749a584420dea34ec69d1a2d14be22f849d093e463c5c389a5211214bc85c43fb80224dbc1fd8741288241349fe8f171a16434c22180710b264724a6b4f17859a4f0c78b90d2a09b1eac44e8a950fd10fee82683fb094f1ec49ff43fba09a4dbc008874128820fec54a84912676342c16684a708014d8632e8c56a09b0fec9b780110e8251449b0936f00221d04a2083fb0f822a5499d8d0b059a08048ed8925209a29a29b0d36f00221d041fd936128a3081ca285361a6de00443a083fb0ece1f049b0820128a3342c99d53618e82510454a9427041a0b348ed8925209a023c045808d144e28ec1d68e670dc24b7a826ca95041a0b348ed8cd328061224243801a87f745e43d4876707f63b166438c8f188221543ea8ec518c522ae1108ecf0662271c88243fb8f5600449b7874128822a54a28820103b6342c47288a9113a22ac22180710b96162ca2e83fb26c21a7a6c6cd671b1a4d248b1904ca8bb102417e8149003151463d5936f00221d04a2087a9041a0b34472944d8d8e3d9aa20cdc70416342aa01c20d059a) (ReplayFast.packedGroup 6 0x13ac29f4a6196b22e241dd80a086830d041f4900309d234ba517c3e307ca3854a1e400b93de2684005434381622f0442a82ef0ece08f41a183b3076e30945d189dba6da32f44c9d0d10b8e00d21a1d34b1ccd0bbe05884cd11121d9c17788d306862df459c8af118f2320c5f08bc51c7207bc1d687f11192004454389b912fa313c4c989191851264e0f783ad11922a1c520872d0a0638e42d88a8d149e24fc8298a9112822a146b389b91326217c517847113b528be1d6895714c2205402e92a9066e2a0a4edd1dd102a2984532895712a6062421084ba932707bc1d688c9150e29043968503151a293c49f9053075a23245468a4f1ab61d443a98a851ace2a1c73388ed0bba0654820900320ce453a1a1c0b105de13343b3834317862f7c63b8e3903de0eb43f888c900222a1c4dc935912fb1b1c32288e501864742067c0cf08420d7a1a1c2ef12320d0a44bc33113d90d0e17780b10ece0d0c363863791461246008863c8687506c5468a4f1c462a146b3916305ca21546578e310bba00f449f8a871e3226e45208fb5099a19f411e8dbf09222d545d88bd317ae41047678d5b08ce38444d089ef20ce27b4005c343001616143eb87dd0ffe42ea248c2e5032a177401e8ea709222d445db8bbb12ae020c2368e111bf6264c06791730451124675382e50bba39848dc8e3903de1242177c0b10ece0bbc2588637168a2e246448c7f19222f2c9fa8be7075a23247338d65151a2a1410f8221149e359c4be8e308c6f0bbc25880b1099a1efc3b38ca50c6e31e46418be1112e2f124d6c9f90a15225e0f783ad11922a34527893f20a62a1c6bd8e39101e20445788b7d0962154c4448f7f062b254c4a789b312920c541308679004d18de26688970c6e0dbc31584cd0aa619f442a89ad0ff6276c5258aa91c6223ac3268bbd1c722f624edca411af63c6473491d91b7e3b8470a8d330b5e0adc0b38ed113e227e4502806300ee446a4d6c85516ea2cc45e08bdd075a23247338a8d150a293c6b38e31262625f68b185dd032a46e46eb490390be406244bcbc317be4d9c63b471b890a100231bd371150e290431b8bc317be31dc339c1ef23b118de9b88a8d149e2a1c7d984cd10aa399c36c8603178239645fb42ef816213343b3867d1206506c5438a8d14823c6452782ef1712322463f8c91287a30bc5e594db27ea2f9c7118e31286a0f8c2378ea71c721774248d0410e5a1ff44d089ef09c242ec2c28d2e85df1d9c058941b150e26e46bd8a411f6a1334248863718f230a45f08bc505de39a421181ef0d4e13f438d835e8c6f1d9c058941b150e35ec1fd8855195e1b649a586039e3235ec770934f1a6512463b380b11f6a506c5438a411af626e4248941b150e35ec1fd8855195e2a146b3934b1c5e4a146234491899a31e46148be1178a313c1778e69084607bc31b835e87f72f7c6138e0518ed0ad63378c5083170ecc1da8b9081ff215461440b1816203fca71818b056a20841fd8741025e4e6c10381fd1a1649dc2c99372856b03fc0c582b50892392c24844a784120d92248c0b101fe062c15a84a71232124215ac0b1193a0ad49cd87b120110ad60588c9d01fe062c48c8c991916324c422876707f61fc46c28143142212449fd87b12186181c622424f81be19120c5c925016245e2097c12f056902c607f94e328c6093c05888210e82062c3398c17124a180c063418ba9c603fc05888210e82518c127818b0ce707f410392771a16164c9b989248317538c07f80b110421d04a31824f124a062c301c449056b082c68590d28317208454a87ed0b264dcc36393ec825f0b34410820321c6164c93b40b1849e518c3b3867d284e02c41b7812f190e325460b8c8f0e2a062c258867304921ec4620860712fa2aac5548aad1c9a3c6475c81051c46180c44b82b50a6a14dc16c83111356263450282290b0a0a243ee497da9063b5a339c12f01fe02c40c584a7049e3892097c0b101fe04bc0c584a7877611241b28735041611ce68588e4825f03fca71812f0f623d9c22dc6c70c7907966468ff51121062ea318924825f518c12780ff0f820af49f640b1a8c6509c12794e30ece07946438c95182e454c6478bff08ee09243d8871519b231045558aa9155a394472689cf1d7204143a98f430c0614d429b80b108b61fc471340b1844e305c5c28b4115f22f940588607112e0ad418889ab135a255c4958cfd025e105ca0c40b18672501470d818b0162333a0f2c0ff29c611cc0f287b108b6361441b93a91ecd116e104874083cb11cca31824f01fe538c3b381e51b0a1cd441b8451275219cca13845b119235a42534673871e50547cd44a7a84e33646b841e5a84e19cc472840b0892525c0f284a71e722ac44a0897d1d7623224becbfd17663fec5f646739a16159610587408987305466c8bfc88e703fca31824f08e61ec4a2694e30c7a1ec47b344a79e1e1592239d4270ece4dc422d8a851ace49a2127d46301fe0fec6c288350e6a050c12791a90986362a127c0ff07f6361422186cd0286518c41087f10ece093c3d8847314222492239d42708e6321c64a8c41191e1c54303889114de29b478c8d670fb223b413f923088eb15dc3eb447388e62aac6cd8a2e88e725f476b424f81fe0fec6c284430d9a050ca318821284e1fc43b3824f190e323c38a84070806)))) (q (q (ReplayFast.packedGroup 6 0x84473385b11b9223bc4308c2508e2332c66a84231bee259c50386bd102607ac1848ae306be2a6478a421181621d9c18a8bc112062f741d688c9150a359c0058ca5018e303c00887bf1bf21b644908d1f108623b422f8211145f4a844c24903862a02c46528011197a2c3a18ac00b194a0c54363881b09210c5645183148bc3050ca2f4509a5420fa60738640862b240c05887bf001632943b3831517860fa40638bdf18220eb44648a851ace16c449043e9802232f433c8ba4862b1d9c05888890f7e002c6528df91206004418a83e90a12031c5da92c70b622aac6cd9371090a18ca2d8c8ef08be28ba284ccbd0cf22e421f4c76701621efc0058ca51206004432683e911920eb457b43e9818e22246fc83150962154c5468a85127e359c28488ef08be28bc9108bd1270a0eb45468a4f043e1c342868a87148236fc49f8d7b0bc241f41f48f7f0216254c2d8894e951f009c1304a2f9bf2205696386328c9b0044a4743e9945e384218ac315158a2c345a88bcb176e19e45c88cbd28363ed46578bb1150e366c42f886102c235ec2f0847113423dfc67f43158e1a18ac2a9864d018e506c7da8caf150e2a345428a8f1522217c4308a411af624fc5278d67147225046df85090a1a0fa45e98c2f03de3dfc89486ff062916c64d98949004e40321f4c8ef08be26e4520870d0f8a11c4665895712ce281c50a83e918322f9ca1a8e39213634bc2d883370c662054205805d061245ac54c80d287d329042f0907d07d1193665e864d010e19e45cc464d8e1a2a1c5468a85148235ec5278d671b7e14346e488ef08be193471385e120fa392c5b089fd1809392e7318e109c4f469c3194e0591021902481c0b10f7e002c6528df912064d226fcc81d0b26183c28f86c50b95240e451908f00221d9c4818aab1b3623241d6948f15ed240e00880b1001632943b38903010e23241d690231bf2523c9224df98022227468f490380221c34058800b194a1d9c5438a8d148235ec5278dbf0a1a087c49084b11bf2240c47487511cb24d4483e85e11c0a1b845b64e058bba065404189dd13fa1202481c70d151a293c2868a87148236fc49f8d7b11da381406393850a122f4483e8f7f0dca240a702c8ed10862a34527821f0e1a14345438a411b7e1b6465e8e0525420aa49a88e270cf22d32713cd991af617843728ccb19fa2034708c679172d37e69638d1f108623b422f86329a3f4b1c36c8df91a3e2614192829912ba4f8a68fd2c71a3d383e04d809d097d381634f91e1049e1914a3393909bf3469c31e8d1fa5420a6468f87ea80cf4b0c0334d71818e303a6b4c017211134be3868e390766021c5438a4113720d5c571909b084216c480a45d18ba21d4268fc697080d33be2c98a838c1e172a530d0e311c928be5438a85148235ec2f08d6720fa20346e48fd711dd27f64068fd68d87285430444ed8d8613b2319c4030802050c31949db99ea29e24d0c811084a235a4c9c4b112411bf63378b688ca31b8c3728ccb19fa1afc21388d8843f087c43080a68c9b117ca1e91a708023cf42018299041e22041b54633853201c22f0cd7b1482203c89392a48a1b00fc01e87548a132d541d68e6088630c242f042ef885647b2005c0b1099a0bbc0058c79272610c45e2876729d623241c783b7174e32f44c990ee88632a1c520842d197a19e45d3442d8ece13f472e803487d333f430486bf036a1c2a1dac2c11c1d0d0e284880f0e51002e17780b10ece002c5e18c7726920fa41da8c89068624644778c271556366c04343e98ece2a1c04388c9184e0edc5d289db26b10ed65768b3516f20d145208d7b23b23bec7708e1503da13f42d78167076a2aac6cd88c90c660edc6268cbd17490ed649b89d71bf623ac477885b22563f5c238842c8687246422f94a9290a10fc8d98d8b0296050c6d28dc71a161b1c160850c849b176488d400b85de02c43df87670cfa21541a1800b158a2d4484788eb1cce2aac7268d9b1c620d045e58919176e0ed41268b90868323ac5548f191af62aac76a923723b23bec70a8d330b5e0adc0b385d71fe2446a126d49d0d8e46fa005c855099a154c00583b3076e0d0448c8b99204623ac96c8aab049a3b543968c2109fa197465e8c1e86830e3c26683e906822e240508a4b1c6219345b643e9876e215447592d91556093476a91d90e5a2eb427e8cbd27950d061d083b310aa13342a9867d0862292c5548e3122c60d0451f8a4514ae0fa2218cd7b26a21bf477043e98bba19341f482e11a5e40f4274853f0b0a27bc4fe43e98bba00fc0ca808312b627744ff848109d614fc4af84e907d21f721a0ce231c62093432691d918c902865208d7b0141002e42a83450cfa23246b28e67150e2a345428a910442290449f8a4f1ace25046df8e310ca2234c48c800b00ae015404d8059013a2d645b0905709823aac0f1840b08620d944ec83bf0cf24622005d163032a177478c821b0442087c01e88552082256c1a089a113fe3aac275800b13d919464648a851ace458c5468a4f1c622a1c5208dbf1af621546b2821b0442087c73383450ca212c45308341832a177478c8221043e00f4041895b13ba27fc24084eb068227b2328c6d90cfa19443018b888ca306542ee8f191af600f4820895b134227fc27589ed145e002e0058061051640ba275c5dd0ca2) (q (ReplayFast.packedGroup 6 0x242ca188ca500ca002c3b3941b1f6a1efc54392a1130a26e42558ab719be1bcc53b8d71147628a45138a730846276a55bc59b1975276e8ba8ab68f7f002c433925880cb228c03280111a5e1efa43fc06b27511efe032800b0f7e37e4454891310fd22a6284807090ff002c03288671bbe23043f482c125750196451800b12260192079c99b1815019643f8065001619bc6258c4d183e30245dd8087150a33ac77a88c117e10196032800b10ce22a4036806b0286389c1a08d09093e1f9c150869d0b3603ca454c06511520c544ed48a9802222a403849db80ca004400588670f7e33bc03891a712ba0a643ea866f13b50196005890b12263d9c3378c1f18aa312c6dd86a700161edc5dd8087150e35ec4cd8c091fe60dfc03240b1961a310a032cdbb29b1002e0058065016232748339093219a4f6462b86c71bda2fa48a986410c7a13f42e394c5278220f42428ce6a19b019464e9067219a3384366866f18ae075c9de42d9949e3ae442780a705b2224a866d09320ce002c008916b00ca4c626c0d1af0b093546a2d864480cb0194058934680cb419c058800b0f7637b40328d51190e32545d590cd191e1fcc8ae88df1b0146e688d91af941626ca8aecd5100ca2eac833801122ba19c48c4c63d18a545763639452a19b3544643800b192a01945d58ded20ce02c43dd915d0fe233843668d818ce2314c425863d0c8215a487690cd1b021a7a8aed06700160044849915d22d71b1c322933b26e6164ca2d515d80ca3544a2a514f8c8218f4876930e9aa301945854ad7a42203a42f587e68fab0a648ed4065a0ce02c400587bb0f7a1d9c026909307ae2b5c6438c951096019464790910db21f5446f869b0aee484487f8a5b1daa39346a850918fe63b5c96c8f551556085c17f90908fab1f54008800b15ae32540328c8f0fe6321c42580b10f7a1eec0268767219a3cfc36c869b0aee484487f856d276e296a3eac00b15ae32540328c8f0fe6321c05887bd0f76419c84983d7009a1d9c68583210faa3b5c96c8aab042e424676a91e304e50bc617881df048d2b5e83980b100161ef43dd90672126453c032915d0e1a0f5c026916b0cde424431e851f085a20f451f8321059e351c56b8272a2bb002c05887bd0f76419c8a7806522b9454e008915322f318f4652515d802201348b5863d22b945ae363915d8cde42464258c4f0fe643348488f3e80cb02c400587bb20ce424c03280b100161ef43dd906721260f5c026915d19c206f409180e3194945768a988e520cd454e74e9066a29f002c05887bd0f76419c849914f191a1c343378c510d8e190431e80e30a3e53142168a3f1ace458c01a807108be339a8a7d14f00cb112c03286cb0b2600442e5860b29a9453e1eb804d229e239467081bd0246038c15a514f8d8e0ad2893ce4d1c4543363b38aab155a3b547268eb92199437616682c904e5433644885fb1aa31d9c386884b085a354284bc829012e0c5c94187ed0be22212785c467081a0ccc8ae4deda0ce02c400587bd212637b422483cb212e23942548365040a01c42e3948e9bdb419c84980b100161ef41e58ded08920d926f6d097079607ec6f6844911ca209c67088291ec6036ca2d859b1e153d8e0a18f630681425e1e584491dce342a79ac0e11e69424e0058924a11f03a42b65075953628ba839c66318b9419e005891ca0a732f48df930926d9410628f9336a05f08bc9785023806609ca80cc2a103c1405664b8c2f293e30620bac17302ea0d9a806cc510a0a3152804cc610a0a3192801c0af01a5002e00590b69ff737dc31fc6a70c7d3fd640e8ac49fe7083c0ee85b09fe31b1c35d4fab839248ca7cdcf871ae135b63968d6d1cdd3dce17984029e730a44200447594ae11d2791cf8710d63eaa273ca411372139c4f64f1598160ccc5ec4f059f46240c534881f1f0e166c95090dc9153164c4544ecf87a22eaa75dc1e928ed27f673189fc998f3a9c66386fe9d571af440788d4862b207c18a4e8b88763b9a731c8110836235a454c8a90b95397646a8e8f290d35ae950904d0d36164c6b54e4b8dfe37ea6b8d2191ae20062708c02125c129de53b8b771ae321aca36400ba862002a697c7b7212d347e0fc829705a532be2cd8a9a961f30444cd8c26961b301c4cd8c1c958b164c8d54a0782f601c243fc7b71ecd17869a2924f002d16c61a085930fd90d0692d8070862b10ec1918299040a0b4a005c8a3001508460c3870a8017002c008845b0629041650b82108017002c0588c7d0ece19f464d85b12906321c6478855170a2be41a088eb1c9e04122d8c00b0bc2389449080b10f7e002c2f08bc918fa2f9465294831bf218ac64d8c870e1a2e1457c85530ece4b1c2d88aab15523b546bd887f20fa3dfc894806313f2142c2728979066218cc2428bfe92073e8c9768a688bc30044a2583148687217c29e8750862b002c65143098932125c9574211999618240d8870a83d7203c1a18cc7107d019e83e8cc71341002e05887bf0ece002c6528df9062a2f0403387f11036207c7c38c7f254214245ee83ad11922a1c6bd8cd51d1e30942f08c0e80cf0c5405887bf001632946fc81eb0d8e29840338d7083d702c418a8bc118ee2cc45ba8ca50c56002c3e287bf11121d9c63f890317ba031c1d68c0f11922a1c5428a911af626e46b389411efe) (ReplayFast.packedGroup 6 0x60a723c83704021d022b2cd0b11be159271bc5f10b3d35c66418c2917f63bd45e24035806a32cc6b84ded8b9e0a1c8dc83109bbf316c63090ff18ba21146304d719ae200d49b29178806b3a7401a45958126007c2ca814d0d4905be869869f059a05bc0384d4f91ee1fa20c1c4b909760b5c0c18d4e9ae3002c47b8d709b7f2f743868bde9ae3333c01a4d6b96ee11848c74ccf999e3292687c2052561333e363869f1d3e478434d813d0b263384a334cb590f632d205fc0bf1d961a942dd869e806b00d456fc8f700150ef68f08dbb0b3647841de8e1093ef35ac350c207206d00d601a8041001623044fb8adf199e1ec43504ccf93ee497256fc03529c6010456f87c115fa27dc9e54adf93ee00d43d8925c93ef329401a800b00822304a71876719621ec456f8a871af6538c57e89f720fd2c2e38a8f2e93ef1a9c4fb92a095fb41fc573c6c9254243d481b82c10fd12b7ea47937093ef23543f887410416241678f890528b1240e2cc8a9a8fbf166456d46959a0a0b0c22c44d1833606940904491a35e0c421fdc3cb1f7100d601a8ca4878f4de434a8bfc83bf164c6874035808200d441c8011099a18ac3dd855300161d9c1e38c891832324464b8845168a2bf49dd8c65118230040ef8339150e2a345208f1913da293c70687d709ca188c7a18fcf1da10f1e0208035107200449dd800b0ece23040ef8a871af6422c46a41df9192523c57b8397260900d6819800b00821ef43dd81df124e0f1c01a907284d70c8426e4035806a21f4a11826b22321f7c248426b806a21f4a1192a10d8a0c840748b0b07ae01340dd812309ba18ec16882c30ada33d42a84035806a0fec8f0869f04a6065c0a3813d0b26022c0389467052e4af419082d104d613721fdc6a725421b1454d80e90b3615441fd8a9d1daa329c585870d009a10b42b643fb9206236420583210122347c3f4808b1b56504ca2c8b0709a100d674f86a725422a6c2cd855107f613f401a87f113ee2a7476a92a5194d27de01a89038fe22352268c66318150fee36280e907f50f1e4938495078e132c26889029147013472341df994a0104451883900221eec3de800b0ece077a1fdc56d009a2c2a0efc093099a23041fd9073124e12c431593bb1072154c12486a725423b6415481df14b629c454e88d5192e31fc60c8c91108a1f6444990ff050e0c444fb8ed083bf0c840498ed51b3623246538b0b071e190c6a1804d120603640f1827309ae334c0ef82d29207495458548a38082002c43d85991146240c56d4a278082249a481c5c90d35228e2cc800b10f61f9a020d46300811f6e3ed8c86913b127c9a2808a8f7f20bc41d8143209905ae0cb816b285d18de2dd86a4895730241c08fad17e10fee3df869e80cb1fa46d587408083002c485804107f60192055ceed10ea127478280b109550196005891300ca002c02088c1144e3bac9a288a3113a00444818ca500ca2ffc05583310c6d059e5208d7b1e32059a055c065191e326c0208c7d0c7a321c38687670d4e02ac770853d10ae475454e40ab8ff630b45ff8c870e1a2e1457c87670d4e02ac5738ee1244611ac5f28a9d0c42188c66793351ca2393456f4aeb8b3224047628cde95cf321c38686a71dc22a7476a842d291d2b3e2cc907481571fec5ff870d170a2d0457c86a70d8a3b849118a9d1546188476a89bb1ca2250469180ab23b20e3c0f191a8815730b45ff8b8515f22f9430893351d9a460425d83590156061466740418016242c0058913008124067c392188083010465247db9dea2ffa020c0410ece019464d8c7d182e30b42098e15153a26eca7784fd28622f2455e8637a91e2f92020c00b00ca31f464786371496270c4518c17193630b42098c870e1a2e145a08af90ece318c020827f11822ffc77a846106722f241f787b713a226a46208ed512f22a8c29c91910c42188c8f2880d1b6a20446fd8225125518de60b8c9b185a35ec4cd86a70c6d0196005891300c91a5619c89ec8c9b0eb456745af81f243921fdc3fb1949059e7708efb1c2a1fec8ec802d0b5e102c0b382b7080237ec13f8a050fb244743ed43fb8016240445180110c7a02c634a8fe080cb002c47c864d27061edc00580b1121601943b388c11bbe506c5428ceb151a293c5438fb507c613341fd8c771782316c5ee8bf706622b9a1fdcd7128362a146758a8d149e2a1c7da8aeb0d4e1a6c2bb941b150e3c646bd8a41099a39a41fd8e150ff647643018dbf005a16bc0b387db056e21645aa8faa9ae3506c5428ceb151a293c5438d7b1f6a35c46bd8ee115d732245f38c6518022f2c1988aea9bbf32445f08dd19852108ca7b4dbf9d4e0fec77d8e150ff634cc8ec8dbf0b5e10ac21187db10b207a45b092329ae331fc6128df717b934bea17801b1c6d33be732859e997731dc3cdcbc1184a3bd45fb40b181621936451864c8163002c48588a30022019465d8a871af602c431e93cb1dee521c3cd8a770ff62f848a18c4e816326e46bd86a71dee31fc6178c1917ce2af45e587b7016132ee3b39431283501964518064961b12747d1808c94ef4e6446b40658016244c0324a3b802e49d485c9089145210646e8406580ca4e0a058c67501611efe9eb864480cb1d9c03287b728362a146758fb50f7e002c46086631abd289e47d800a93b702f432147bf8016))) (q (q (ReplayFast.packedGroup 6 0x1b847ee50bd92360ef282ed08f07362e4a1dec3bd136137564538dd4877b0ef476c503781ae0d9a1dec3bd29553a66a0886d785ea36ac3f643bd84da00d445c83bd1d3252c401a826d11720ef474c8f5707aa22f436b812512fe1ae4209899b152e273432c88951e222fca36bc6d70d3d3a666048c47183e315c2338db1155639447ab83d5117a271e94994a2877b22e4a598923117209b401a80c71eae0f7402688bd206e271c40c83bd24321cf42a882070ae6228445687e91d3247fa4e3ceef138e1ae4a4c49c7953a2a5c6b389c720ba324c38a8978a06f311c83386a7206d1f0e3e18bf1183e2e741cd8c47183e2fc45ce90bd1b3a3872866ce5106723c444bc83ef213e0554113924a9c3b0ce41cd8e1ca127115c2b584f90bda1542847c391072a2e6236bc6a51b7616ec945926f0dad4226610865f173109b645c826ca0eb312c6998c4e84db3b641368a6994d22252806d00d18953b36766869e9f9b25e40b0405f80be0582587cfcd155109b648d826d1912322ca539485161e2a5c6b38db118b9401e166807084db26c448d826d200e521c9a188bd206f1a7c092871c810302041895007923609b484488bd0d3e049480390371835401ea58907512fe104c4cd90071e211c7635c922918ae307c3e183391bd2104c38e4887817a05b4075426d9eae246c3539089296209b41ea83dd018d09b648d8dbb006a483c13680c72956013487385710c1a22b42a8827d0042084a136cdbb251600d41b3836502f61b5c2e485bb0b821eec35293d7012602440cb8dab02421fb444388af04da0ca2823cbd917ce411c5e95089a0ce302281bcc9f18623204601905d206d41d632c8bf2a0cf315462b8c47183e411e370922ca06f266c386833921f13f863bd8bc09f9f31546048c5712862fc271bc01f1c6e1a927dcd3dd1f6b031ca58475d8eba3aa27d5c65918bd3e266058c1b181e2ed46098c050dc20c3c3f98f549ecf32049a58bf7067208841cc8e569e5f19645f84f1f88be344a782c30f25b93b669aa8c4c9d9b049495a4af387262bca762d48b19310bde17b82469d3f325c4258c9e9d3b31ec4258c809ce300cc149809723e937b62e488409a63011c047908e9a47509c4228c92999f00649f04107820e030257ec2c705920daa56fd28111a92a4e60d9445182929a65138a5f9896294632c8c5a944f402432c900c93ef03941ea91309393394c1bd404583b6011201ac8cb0069271ea1d885527a926a6a1c8c08931717b43dd48a998ce215462f47c1a4ae2fa225bcc3d10aa311224ad35f1901103e627885518ad04a61c98be4806b1d9c02080350252103c64a8c8f092a12dc3d88c411936321c4228c631ce239345388efc8f771a6c7c486a4896f00d45e48041081e125409494e300161d9c6478c87182e325463184b711822ffc11093a10672292c5288d7b13924bcc65e8bab0d4303d42d6c39f06f112de64a8c9b0fea1c546298c9b11821eea24ac1292a0600d45e4804100162434616840f182e323c64a87671182321c5ff87db138e4e82207c12929c600d460b8041192a321c005840f104224343a08c2d025e2f94206849517922a4c272449590421d0435081fd1a1649dc2c9816e881f00d409494e30016103c8f08cdf0d3e1a6c2c9849510fa4abc0a3813d14d201c41009036892b010425b87c10252538c57e8ca4881f289c01a812929c6002c20784b7182e326c43d887d255e12545e48ca50d4e4a8481b81e3059a0b1c1058be5082a0e3c1d584dd03762eaa25bc0350252538c3d889f726fd103e09494e315ce3292094cadf0251060e8f0942d0d3d04a601a80410f7a002c3b38183025224346438c9b096231f464a8c8f0fe6211460b82490cfa180c537889305fe103c353869f0d3615dc6998a5b11163b5454f8d9325e63da40f183cb08160db49eb8495032e1372207cc95191e211463e87f31126224464d840f1d4616b454e8a9f1daa222c6c98b0b1a6a0ac46f641298016010401a8c170ece32540c18c2d115231f464787f3190e21145c28b4115f204a434f869b024a15dc5858a5b14be3c647288e4d135229bc44888930c0223046318bff1ce60ce429d83f1096e348a454cc2d08c213964608bfe825300d433e87670082325460b87bd0492060c6168e9d18fa323c3f98c87108a1c345c28b4115f2326c8f2841322122a7454f932b1a6213941868ed51d72222c1448d9311222c2c2d684e30b9e446c506898b00c624e400781f308ca04a419b92f88307333c0c147bb97fe0ce47654183806a31f40208c951936201460b8c870e1a1ef400581830d3e1a6c092859311822ffc19c8ec5185a318c3dd8be511523b2c62948a9a1a20f2c74f88a9092a065c1354ecb8d7248923ddc03518fa010464a8c9b100a305c643870d1d1e2a7476a87bb085a4622762c3390826479423092f6830700d463e8041192a326c4028c170f7a321c3b386a711aa487454e8ed51b26078c0c189270796077ca6047bba08e318a272c307109e44220c1cc9b18fa321c0208c95100a1a9c46a8a9d1daa364c5f281e903e20ccc54f8eb90f8a1c343dd85530f7a09245a08af900161d9c33e88c105b225e427281830962318c86786231262003c4d789f9062239a628586051131060e5ff8be508322a8c4a08a97139a30b499a8461097650149ff81b5016e) (ReplayFast.packedGroup 6 0x1f0c32d88b9038e1b644e38c6718422fcca2e8aab1ca23bd49188bbc96a72edc8dc8bec938f19643e1465b838e243c48a88bd0db23d5c32d9225138e327c6178c0117963c347298ef4938f17e44e392010c2e25e455588ef1129196e99c92010cb6271e19c8bed180648a491646b997d22f9c35c90468f87071c36c91f5183e2f5c45c8c571c2e2aac38e89150f86312ca7288bd1ca2271c5ce47c3917a307c62b846718a21b645a98a5918663d5c91283808e3b248c0e3871d189622f43d38c55183e315c36c8e171556394437c87c317e20f5477a90e71776091c1048dd504e91c7660f8c550826315c0e386d9188e385c55489cf1af62aac56e8b690cfa268446b9067101a16cc4a98dfb134e22f44b88c1f0826394462b8467164a2b745f8871d0672433484f83ef1c3e073c92551f5a3ea3292927cc811042324a0bfc14102fd1d363a691048cb7185c4f68aa90cb6307470b8c44a3eb47d4a5988b9068a031c918d2311ead49165548e16a467089c1128d24a46352ac912c04d0f723e9c37d81a7033a379a587cb0f292928f600b801b003228f290fc391243b0e9c5ca4fd5872239bc1ac81e91fa9485e45c8922a41b170c074520191a64d0c633922d184147f619082071d8911962329404a3eb071c65251ed901207c46a150cd88ee43324a6c85d1299468618291a0a3c7013490b51dd91ce4eaa044c7f3011132d60a38cb4a2eb0d148ba51698d8e45a28b0c1a922c147562239286a3a320a40524d778eda35da8dcc775274146be1e893029a47222469151ad86ee03e407b9322a0973e448254f639ec601c28ccc8e723f917860a585e0a3132c6c9f8474d807a1d328bcc785170534c60178d30996b32d4a38517586664e028b5c72126d52a068c58a8085b31da416c4f93813a3e4a8b4d3f708b523fe00d88fea2c3024497d515d868a45a26b8c7191ae12bae3788aea843f1dbc10f515180de4da2789c06f1e25447631d94c4a2371c549894eb586663ad270dc3311c35444636481d69e4701ac7914b0d90fa2c32691c7451a4514260358508a1bf0ccc86f4a43948647822fcc3e30bf14176258905c849b169c1265109868a4cd2867c09524c9425e2d3911aa12718ec8d64fb989ee44427c4c2d123313b161eb92009d33026c04e84c09ce3208439e4d71909e088c3a94c13909a332a5a3c46f10c223ca455c6e11e7d1ade18984bc88af206490c43c7815a51da0e3c1c7295509b6410873b1d321cf20e3c1c7223a44241368035078e04bc7ab83d5098a342c47188df06ce0d9406b82c103fe33d43f4808d27190f1e884826d038e447401a8f5702de3ee2097c821025e1cf20b7c3c710421cec39e8521040e342c0b743c787ba22f40268917098a1b2c3668d0b11c6237c84b8d1f15ae39c42ba84570fd9071e45e8ed9223a00d41369109122e3d5c0e38895284e0f5445583c70d6e52ac9498b4718162fac6098bb50dc208848a84b479e1e2aac5548e511e320f5434d92930aee35c458587f11e3a29824e3ce5107aa271c60f46b7806a447445594ab098b1a6c9089092878f305464684c30e2a0f1c55444ab99164d343ba8bcc838f44247778895098a4474884826d122e2254a138eef1eae1adc2fc8f0f0e422aac5548ab1137639444e78941038e12aca55865918422fcc5ec8ef51c3637fc7628bbc838f309c5ef8bf9081a45a48c08e6f038e2d1a255ce511dde307c5eb8bf10956296470d8dff18663b16077920c973b311c60f8b9d1c3a2fc2262cc111816131486748ab84da245c88e9109006a342c47188df11563d5c45e8ec51ecf082c39e4ec587aa3b146088ee71f113b161ea88950992509c2668f0f155639347628f6718ba2fe430b833912f13d9e1ea88950992509c7878aab1c9a3b141b282051ece19644314ec5989a312c79593b11b66081402691609bbf17b42b948ab917a09b468588df122e447488480351eae377c8a9939b1d8a522406394e1180a2f445f58bb5243e1dd445544ab983e2f5c90f84aaa2a7081c39e4ddf912a52cc35bd427263a0f742668eef1e1e2aac4bc86b7009a52aa35bd4271e1e2ac44a084cd15520f1c78c8aab1c9a454c30b8c5d15c22db46f78c5f17b230845f98c5b1bbe029c84883910d6e17649555153989a311c6278c4b0ed21b8484851518eea4b627b3cc251ece2f027c4cc0f182a1da47c45131a762315a88ec91504d944666048c0b0cbe2e5a884c90904d936768148d9d1a2542fe7298fdea17b266c8a890be9d9b3b343bd8773178d3b3661f877517713846873820904fa09e418e8246877b300477a8bca84db26c401a826d077a3b341e78911217a439c8848c5d268631846338ee30153212c5948b6d15c2302c4a18cd9083610745558aa91c9a35ec75188d518be1fc440590af0e7a253c5de820b0eea39646ad8e110e2e29ec0548930a21300d413683bd1d9a42f432c8fcf879e244462b8c47117a3f3a70fc6231c3d439e10191a4a0c31d3c1be4fcf9812313456e8b69164a2fc46288ad910962aac5548e511c9a35ec6d1929317760e043ba8e591ab6492c38b90609d9b22f47664e5f90aa2e3c72f4ecd936252cc85e90e71d9a31749a18c6117e62f64633884b29413b3687c90bd21ce225432c8bd717e2314420c8ad910963f3c55486a71d9943e632c8c4ca1cf24441de50cf9826)) (q (ReplayFast.packedGroup 6 0x22c930888501b6077c0384a07a34e10ec2c98e3129a6052c50386a522aa53522d8c0650b62083c1da82cf059a4f0c20045b180ca0f4c1028e3129a6052c50385b107f2455437d94d513aa164c8d34a07908237b469543f9829626149a286a507f2164c50383669c63166c71888411bda171c8f082531cb73dbc37d4e318b3639f49fe82f527d2483a69fc43f1a7e377646683649a7f34fc10782cf27863e1269fc2051a33342c6e388271ec520b64168f1c9a1b22e4534ca691ead3426035820b1a7130ce8d380710286247a534ca6900ca02cc532882d0f4e1cec29094aa94d302cc0328341124529961ea897e8b13208c2c982f529aa39f49f485890d4a052ca6b4a598f5e29461e9929292ff469c8d48367041603840384341887e242423988bd0682237c36586cd1a165104a5291a90296476c4688d8b0522149c3a14341887e371c6c28835106e050c1a08d8b21660a6c68c84ac88e72084a20816f8e82004439e40b3917205bc5ec8c2118ba02cc6338473268631946fb8423153a26ec4bf88a9109631843d388190e7a078c45e8e6f17e525fe63293431bee131654b8d6711da11b4771447382de319c0598c4717b2308462e8b2916da2b8403283e3122a11cc4bf846d06620e442628c5f0e2a458c5558aa9156226ec72890491e3245244a090432302004c11382251262268c4a7828b2079131641084c511c6342c14c80a527861a5c20244c59042434c55b84c5258525fe0b78ee2928f1dcc77847078d4e12e425f840b0e0e377447244739086245448489471932509c4108472928f242448a88430e4221144258d23249e11ce23987e70fd2504414c82a11a1911ce41089090f5a39c439d85211e2e4b0c2394813a1b20a923e1c53b27911d363d385b482df19640b7470186620e443a68a6889df0cc44bc416f8166019462684ef02de2aac3e18c1f10261c020b7c06501663134277816f0f87212c380c8b918ad05be03280b3189a13bc60f88b90e021f0c6268c570eea2eec4098aa914b230cc728888918ae2f5c7ab816f117a4ddc5f8833108da0e444f6864b06ed204e3708ed88f87313445c8c571ca2307c5eb87c3117a2eec1d28bf107020cc488247c38166019462684ef1172296461987011112307c7ab8c571c9a39446268bd716d22b740b788bd26ee2fc41a187510a763bd2380c889124513be5eb8c1f18a2243c62b8701155637a4277470198a2243c48a8c5508461e9c4dd8701081e206439e81e30f851c06628890f18ae245462a8e2f0e022eec89d84ee8e03314448a8c55121e315c7178aa91af637dc35e8f7f19aa26ec5b48add0e42231c1248701102633f452988178cc21e42409c42310251c06628891518aa243c62b8e2f155235ec6fb86bd1efe335478c8e4d13761b842118b6915ba1c841f1867d0e02204e15c87c39cde13ba380c95300c6269c5328a0d10261c5496c8e31068642ec29d8e0681671f0c79580b314a1033e4a98dfb14ca24ac40b83371fb902ce795897f1e5619b40598fc918c2317469f8c6710963cac68480cf177a01a477144c58b262b1426240cf819e29c461a8c6118ba319c4258769128e3d5c380816f25aa22424a3cfcd23f113168e48a7a819f318462e8c6710961da45948b6d15c23b544cc89bb1c9a47b42628bbd074a07bc1878b031ab6426c1308503019e33f46fd89471256009c19b8e5a898b31746338c611c9a36cc10b8c350f723d5c02683dd244a09e413d84c5058e342a7e6cc6118ba1da4633804d07ba05bc8488c5e9f931964795416f8f7248940b74f2b816634fc6238c4d18963cac62b4fc7a132150a795cc5110961b843b4870d183e2da456e8ed9155639447268a7d068614ec2778ef5866211b41c891ac9db349e42774d3f92123422183c307112534260599216998b127c44e471d8e3a052c684489d82920e2404886f3113a2c362cd80368e3b21f414f8b0d0b361fba059c9150f8626c448788950e3a2b845b68b29268602cc623471d8cb2243c44a8c4d18961c3445e8c1f08462c945b48add17e21c741988de908da29a469f86bf1556188431189bb1fa902ce62e8c2118b637dc3868a9d152e39446b386711dc60cc4236839114d23de41bb88ed1b3202cc7e44b3791de23ac22f88431f4529a6198846d07223f3252fc66d1869289e6a28e149287196496f471d988e307c62a8bf118ae37a46a28df68d73402462d441b966e3002176d00d18ad09b65638c2480cb0194652425586723f1a0e3d2111bbd02a613e827905da091a032ced904da245c4d891f504da02a43e1841b1222071c59f89170df21c5436c8a690e3a319c630934318be212c92387f122aa53540328cc50fd2164c6d582548837246c13640a99db21f0ca5988bd122e26c448881c712362cfc48b86f90db21ae45b68c6715c22ca46238c6126862fcc804884b1286491c19c8df318b6106c20e87f110161fd45558dfb18be25e480e8065038a004405446b99222246c48b86b90e3b19647e787ad1e551ae644a8a27201a2fdc30b83391f8a2b6232dce4d0a9909b676c94b30cb61c5438691f50e3a22e4136892314be53940978fab26ed09b60e38bd70d72031c6df8be129ca09b46ead2251ead271e32c8c4a8f8718c45ec471d838e1b6448787c3122a1c7432c920118c91f0e5eb89150d71196e76c94b3117a) (ReplayFast.packedGroup 6 0xa6c148858f011936ee69f873b0b7a01c249dcc9312762fa235cc6b918b936665d28ba90a0a2e8a6aad4a9252211b46aa426d84da309a6aac505184934fe39f82cf0e75349e5868149268a0e240454b0d8122024c5864d2584160daa690d3bb1baa31ea686cc89193e2f2c6008c7f1d3e510c93f4cff97be2fa45f3924117b92bc673b88d494f72bc459c8b7d19fd29a65748b3116ea33fa503c04d1d8a09ec01981db252e10024f5c24704f50c7e18f89dd846a09ea4aacc9f077a394c74b43bd98320ef4617489d989e19c45d3483f9ee6101a3c6cc8917ce30bc5e5901118011a763fd8be08cb7196ca5488ee8cb73cfc69346518ae615c42df80e88c3b30145da8c0f00d22faa2f0cd551e1a292447945b1983e11745eb45898afa0cb2262cecd190a2f0c3c68c3a89031a94913869e88ff0e441cc8bb088e72f3c5fd8bed17fa4bf45d9445d8722382222bcbf717f61fcc5fe440f913a52a444e8f3f19550ffe3668d0b1b0a454a1fcc2cd04290d06469892281670b4422e406780ce2444033891b01660d0462d8c6718ba019c48b90088683019c48d80b300ce01941a08615177a319c48b8c6526863174630884b0eea0fe462f8ea3153a22f432d43f98c2a2ef463388bd0b122fcc7138a6508be2e7c1cf8472868302cc0338917188e4d0c0328bd912360d021c0ce5511d90d8611688d88683319c48b8c6518ba2ca45b68ae109620f8c630834118be1c543fa91c71d462a7454f8a971c9a222c6b38f9f1c82477417086e50dc6256c04189ff13ba12041988963255613ac6d04341922e31942c48c67102a117c244848723ba4b7c55485991af620fc3f891551a4102ce033891b00ce244403389170166077e32c82ec8167019c48d80671222019c05980651be2082c30a83410cb2077c62643418b120c569978f568167019c48d80b283bf31446278bbb18ae1dd437092d9117a0e02059c0671222019403388bd0cb2313456e8b6909b22f5c6288bbb18ae2fc41c0884b07261dd41988e2f01662aac23f847d1ca239345b58d5b1a4a1d5a059ce5523b9019e45c81df184231746238c6700ce317c45480b318ca29a462d84c5250902ce0ef8c5d00ce317c38a88a918ce308403280b3122a10fc1a08c6118b637bc3f9831517e6218c23692cb22c6078c71e43158fe610fc38a83c106ca078c3958a3f14ae36ec69a845f04fe46ca033c1df18ce308462e8c4716522db457080b300ca103c9a18c6506c2316c804870d0a0a221c45e8bf3062a2ef43b7806700d20e640f5885f10c20fe45548aaf1af628e48f7865119fa19b408243f988da3de46f28ccb0ca233f455181b5084e27aa18acbf308da317462d870d188e1f145948b6d15c20f8c12483d3062a1ed41fc866d107e490c61a8a9d152e1b943718ed51ca2359c476886112b625b41ff8979067a0cec7ab8931009a140c05481e30e5d0ffe23688b50c3a4aac1be9105073603ea1fcc5050e1a203c40883f915562aa450e8d7b229223648f7840b129e37ec4f38365133e030c0f183ff0c7225e4281918687ff25b4728846d116a186c498822506fa44144aa839b051e01f407d43f988da23b46cc8f791bca21843288ccb01062a8c67e89b3128206d421386b686c3077c63380650166103c61088bd14b22fcc5de839908da11cc3d384570e9a20644438a071a121cf496f814907fe29ec1fc8d1906c217821ffc51b07fe389a239cc5d044231848ee884b0eea2aac7288e4d1d120dd2207c91508e634fc23989150b61077e0598d0d03be1a7448a840f0cb231346258c4f18aa2eec487876f18ae53a445583c101422aa2207cd0d01661a7448a81df099a243c32c8c4d15ba2da460f8c4b18ae103c6278c550dc238bc3fd923715562aa435e86bf1daa39346bd8f191aee235c4d090750816253c96589f503c638c6768872e9bab31dc6128bc118fe31e43ba94de8d3b22e434e4a559a2e163c52a4b3b867a24c234ec9231a1a1a740598065087e4b4c6ea81df1675375634e80b300ca10fc96981df1a1a0f041b281dd1ba91a7634e89229bab46cc22f8659183e312c6288c57189e02245dd4dbb9ace5142695c77f18751a7603280b3087e077c34e814b23b6247c619c2c11bb91a7605981df1a1a1a7445e8b3b8cb244c2309cc7718f632045e087750c252276a1388f28d3b019421f92cb040a342c619891f1b8e171c2de81490d36396c59d41df80ca02cc0ef8887121e1a72443c2a1140e4c7c43480190292101c7fa91a68d3b02cc0ef8065117a221c503869c910f227403280b303be281c45e89151a1a50242cd888704a636ec107837f2642210c32c8c4d183e312c62b8bf100d22eea44ec0650166077c50388bd113a1a760a5869d1a323d5a34ec14b095a005c34e84031f1248621fcc14b012634642f0836323b627541fc45e1829603047b585e09a33035c07e80c0913b019405981df140e22f444e9408940f21ac14f931e913b166c05981df00ca221c0498253006e27548d385c5154e37542a74887803612b4480806d1c4d077e45c81de910b1c7400c90a511391f5621f8d190faa3e14046808b23d5077e68680650166077c2d8892285db0bb462645b18542007421f91b325a6101c0a18ce1294a4f0c7f941df80ca02cc45e8d3f0b62281c1b2836b07aa221c203840305320a7c2568e310126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a8431d91311b22052c0ff8b08802b47bc28f91a727be53c400a829503fe100416991a90916099c0e14dd5838e35be45c86c7288d228e0e3852f9172523a1fcc49d1e71099e13392bc802b375400a41c7a3de22e40e385230c7a1a9c95086c7117e23042978c8f192a326c6438bff1d462a7472691b907f22f22297c8f9038e22fc8f785230c7a4a84321852f16ae052c06c86a5242217b42b5856d0f62013a297d1ef038e148c32180c30c7a228c950852f0fe2418c9318397066234fc3a0876703c634c66b788c88a5f23e431b81c723de148c31e88b9114622fc36292a10d4e49ac18c87670f624dc42978a871af62374205840105360a44669c01b1a612d5e04a91ef0a46334c69f8201052a1ec415348a3917e1b1c95091ef0a46324464b8c890e2a21141fc8bcb1b12230460043f98f6234fa0e3c8f923de154c45c862b0cfa071c6478c9518fa1c3c3f983f9193622fc6548c87108a180c53788910c020ff4353869b0aee34cc52d8ed516ae18f21fec70f1d46332454f888b1a7634ca1fcc8b918fa2f946478c950fe61c3c5c28af923de1b1c34f890d08b61a6c6cf814309fa352c1fe92c30b9a23042008c63117e2ffc884845f1952321c1988729108a28fc6ec8ceb0a7646b218cc49f029243620e3c8b911822bfc45c88f907f21b1c4518839002222fc65484cd0c7647bc28a84fd27761b1436486a71a420c646f780931e7601348f1931b038e1a9279dd34126e22a1c5208d7b0e523a8c63c4def91f218dc6f74319812a024418c8637153a023492788dc9a43324464b8c7f17ce4efc60048a391460fe436388f9006223ec9a248a38c86036445f8d21118222e48f783f90d8e228c65493bb25421a9c6f78cd3268e2bdc14a8f3b091632b44648a871af645dc9934f3b880210d44934def87f21b1447c80370d4a37bc240849f1cc900de34b8149006e51ba451cca91182325c6448c91108a2f9c9dd88a3180217ec1cb90c29a4322fc46091ef07f21a9c36486c50d8e22e4654809501d24a84148849d099a4eec41c88a306322a7479d88dc86333b546cd88c904de32b418c872a9147325c5f38c011912228c1cb91148633078c18c48a3899a4eec90e8c8911464d724dfcbe70f4630021fcc8f90d3648448f788b90c7a13f49ef94f11a960a5404a85ed118222fc6549273107200441fc89bf15fd0fe69dd939d243a4dc41538a8703c60fe4520872f0802122c690527391721a6c8f7863d27be352c45f8ca9273a23042e694f1052a13f46cf890d258632b420088e51192117c3f88a87151a2a145208a4f19d61ca49998c7918f62ba45ba8b311ed62fdc63b8c2524e621143e152b18f622c2c5e48a5b1c9a46e2945c6f30de2433400c8d30a50f325c5f1841918294a065309281107934ee7688d3b212d38369dd8a411af623547065285a7763ecc9a08a8926514a0653090e3252927164e28c88a4ff151c27d5279a55a2bfa937c8b9288d134e26984d72381410647292c308824102934cc07181e35dc60549c5990a2f7c60893f918ed16564ae80950b32165404787eb01be36ac4e251e1a3c21a6c34f8593027a3e1ca33526590ce49767b98a2ea4b73a3c74887f10d4e1f9c8f0869f0b26519a92cc6c71052539a794cf2907e9495e45a83f0a4ab1fac15f88aea49f102c14d4ecf97fe1f6c70e8ecf17914906191820504f9476e95086a71a123bda71bc14b0c6e38dc35285e5115e0afc16491daa463080439e4d2d9b0a01c447282cd0e790ff61fe8d2d11c94296072836c8537006414d90a50801489e1e89292a43b31fc5f38e39179548563c48c38a41f1dfc63e5201992e1df463f42658642137413282d28e671ccc00851f9937235ec77b93c718fd2bce63e8c9b1792305c5ff8af317c947d606f91309ba337447708be09ba33b846e851ef91724e0a763c1bb1d8d47ae6478c7d0ff6326a8e3cc7f278a51928c3c42314b9458e5ff8c9b17ca11fc308912ca2ab4c3c31e51498f76167c240806d242944ee0da84baa263364421d82c1080d41d6198842320e905ce0b991c089eb13d432850cd8de21bcc00d422d884645dc1988391045928f63308a3ca16719945cd4d21a78a348284cced51b252b3e378887b159d424600b801b005d05ce0e08173211305dc3205075845a45da790c8451e41419e5cd8665186935ae6b59274a093413495090a8a08f19945cc501d81b2190a700ce01173140465d6866518c940363308b9aa01319945cb4d9d983230bc6008bad17ce36746324e8b87a63a2a7fad4bf18213fce2cd921a9fc321e43f745958d4a1a6c0b885949f9f17040744fcd9ca211727e4c091102539e673c88ea9027204c2044f9f98ce2fa46018d13175d3dce14c881f0fd13a8645d80668c6f052c31b8d168ec31d8445746378c6e3a82239d4dd08e53dbe3eb838511d93dae5ee833117ed3d8e97e8c809e57345c34d93df008e00bc908856e9e2f422460f4f0da0ba487225bc4b718752b1e56393c49deb17b42b54ef19b322eb2771c7150fb13b663ba8e449d9b322464f8c2f18022f9c5e58e9f08fe0cc4744c22107012b1e5638c269cef0cc47e24e5b8442212c1c047878f0e30e47f08c769cab23bc6a288d699570a7c78d44c79f3232ac23684c686530ca415f82c90801382616782129bdf467c34f40b3858a02cc2034dd59a2e) (q (ReplayFast.packedGroup 6 0x5fc0c18243028e346457f4243802e1c0c43d85952541060e8f780310a46147c01a8025002a23e4051842d02ff05fc42040a3803a1b1c0c180a2804b22e48f7803111f222fc01a851f0a2a005401282430116228c14b81ff054e3a4c57f4243806200d447c8025117247bc00a85150b7a51bc9574025802a47bc28a851f004a16f429180910e3a21f4046946d10820b441678f8106d618ec34f402591721b1c4868a6121c646fc670802501ce23041b5836703f60f820bfc2d1059e39aa051c0df0d8e243453090e3255a028c0bf8ce0806b230412188b90062163c45f84fd23de148c47e80150ad2241447a80351952252c421887b002e051c34f86a709ea4ae49b88a87151a29046bd8a4f087627124a5c24311fa22e4018856915fe47bc28f9111255a01c48f7851f0a4600544818adb002e1a5c249c0fd16dd090e45c824315fd10b665a94572099090e8f780310a46005443e851f11fa22e42c788c1012a03a427e88bf0ad2241447a80351952007488891bb00e20134149945704864dc416582fd150a10b42498ceb1976303a482c71d022d23f62c785690d8e4e5c34f442d89fa23d46548af720e61c3421691bb009a4dc45438663148231849838c64885b004421687f1148a2a3454f88c9072e30047478bea8f7b1e145e3458f91722bfc00a86f10ad21bcc00b887d15964ab22b4c0150ad2163c2decacf1295163e45c8aff002a47bc01885150b7a022c460858f198a15a445f88b90f7923d664a8c7d1936201447a48a3a8ea41323dec0350a4632a428f84fd222213d4038804d120a4dc45438a8d148235ec52789c50f7a210c45180c30c821a9c21dc43b0e1a531c39681ef244250d45838bc691474dc454389b91dde23f44518bdc91fb4dc45468a4f150e29047d98eef0e1a531c3968a5d24421064a1a47bd92ba1fc49528bdd181e496c63f45bd89f247bc018851f222201c445c85230b1e15a445f8ca90a2a13f400a85bd006a13d4017804d00322304482945726e21fc45438a411af6271495293468b7b1c7444294068b1f47bc01885690a3e145400a86c70d3e163c09e8ce128e5163e2b486c70d3e00c48f7851f002a163c03591112091163e0389259029915a645c91ef0062005428a84f90ad2445c1fec6f30de20ff400c45699172005401884fd23de148c28a88bf0b1e16f465486f30de2147c888864100e2030c2b484f5005e013400c88c1120a515c9b88fb30fe22a1c5208d7b138a4a945ee8c0f1d6a31fa2b4d1ef0062147c88880711172005427e85230a2a22fc2c785bd0de61bc400885690f7a1fc416782cb11fa23d664a8be5182e31f464d8c8711ea3b7247ecca9268e2c248398019045e4a941398a45071e2dea2dec6f10e3a22145848eec8b1f22e40188aff23de005428a88bf0de61bc48888ce1002223f427a946d005d14be7c49294806314bc45c8031203a2bfa08bcacf198a005a018c117006110ee63d8c0f160e31fa08bc43b0c7a163c00a88bf0d8e1b1495091ef1172190c2de803524d6045c4a5c0930b32486a08bcca9006a03a48dd856b0226013408b85310aa200842cd8a4304822a6c1c68843120a4dc45469073268e293c909490595e63252451cc0f18fe1064a3245bd802a47bc5678885198a334a2c7c015117e1b148f780950e3a03a401a858f003e162a2c7c015012a024438e8031006a47bc321856b01b23fcc2a8458b8aa215aa21dc63d087613e645c8afe88eb44246568be488771b1400a91ef0c86036494583fd90fa2b2a0e1d16524a62e4a00ad1ef117223e400a81c309f2323c64a83fd09fa148c28f88bf18fa1334654843b190e1fcc64d884519923bec3538a3f08ea1a6a27cc8b923de0ff42918015038622fc654851f087613f4a2386a71c1a2a1c464928f15fd10ee88e86c725010ff629781c28537324464b8b0b1911070e00a91ef1172070c27e852307fa323c64a8c7d0e1e1fcc14d92f3153a3b5439488bf19510ff68f781c30a4613f400a88b905360ff435388bf099a32a44608e0d150e23249dd8d2104de52f448243fd802a0a6c8f781c30a4613f447c88b90d3615dc4608d21117e32a48c493d315ee198c20c8c0a8537070c00a8267a23a0b8a0e1c8f923de070c31e92a1002a099c01a8d3e84cf1e5c69f41c3802a47bc2a988b90c5619f431e86a70d8e4eec0e18c8f192a31f45f28c9b182e4bcc20c8a9f111622fc6548c87108a2c2c79085cf07f9070e31e801511f247bc45f80350386484434b856b038f17b427c8480838723e435289db002a23e43dd86a5117218f436386a723de486c0cb88c10386249c011803083874a149a3402387ae3d4a00ac8f923de22e40e380150a46252c45f887f03862304133869b004615dc6478c95190e326c5ff87f5256236ea133d1ef0a464a84362843b06320fe45ab829b19a5008e47c8015038e47bc29188c1117e252c34d869f0c8a0524011806f08760fe45ab8cee80470524440858b0b7a008c10187408047163c52a8a75011a28b40118f2b0e2a21143d88d891ad1070e3638d851b8d00560e388f911724e740e18c9518fa099c27e8d6f1072326c00a88bf0d4e32a466442679172070c6478c7d192a1fcc47c91ef0aa618ac33e845b193622fc6548c87108a180c53788910c02422c1fe41c3838e23e48f788a30a2a147c6ea8839002a) (ReplayFast.packedGroup 6 0x1fcc44886010c0e34ec2de423d8b6212c436c80150cfa08f464f8c91192e31fc9008250847b16c437982b509221df411e4491847a17b425886d90cfa50ac128c8471c8216f438787f31cce2aac5548aad1eaa3b5478c8eb90e5643fc69a889104a20ac42e7909705ae1242379c6f30cc63182379c6f30efa329a379c6d90de64c143638703072e5122381c8c9150a359c72093a48de71b1c00a8c031926320437993fb074646fc5d746f3a30a13f422d46f191921d9c3c4926b18851b063cc92268c6f452c54045ed802a1aea2dec70f0fe64cfc72045b1802a24922cfc39b1755165619e892a8b1f006c6674569826e51da2b3ca6f1131124e1038d38889b2004401894e876f2edc1db8b988877085c1be441386fe52921fec14909010fe62d88bf087c352dc9bd4305860a1b048d04243909e090a1efcec50707076c123431b826e0fd218cc2c105490c3618687f911250bf60a18d848487089c053417f8ff20c2c449416b82ce32543de8c7a82cf2c8c81f8bc8829b045c64a8c7b0f0630fa08bc117241e310200ac8b90029051e2099054822f1df490a4015802a329205fcc851912473464140b39a72081c03840a3873a32da020c30f151d00de4108e710e661d02012c9fb0a7d005600a8913017e4a8400a802510ce1b247c3895d195e028c48580370166010404586950fd236ac7354041a3de005401288671172010405f92a10d923e1c0b380a3015502ce01b91ef002a009443388b9008202fc95086c91f0e059c4ae8caf014637e44858cc5022e02cc84880470c7615c201bc0bf2542005401288670d923e1c4ae8caf117247bc6fc80370116519c2498afe806f009400a8037014602fc0a386c91f0e1a9c0a641678c1a166492a414d802a219c48588c115d61fa46b590b924ea481c13f9174828f499400a40bf804a337c45c80a3006e005443391e10157508c95740a3a3de00540128df901461b2405540a3806e1a7c012871d01224faa01bc6f30de222e4a128025002a02fc9378025002a00dc05180bfa5421a4c7914037a3de00dc28a88b90de61bc43ad40ab9f0e51aa051c01523de00dc28a86f3004a22e457f92ad22223e6c04640378de61bc445c91ef002a01040128867121600dc31e86c925420ff457386931f0e32bc79187eb1dda15f490390911b560afc13b8a3a806f1bc445c8015004a242c055871d110a045c8668b08804b005448988c111722bfc47c8025006e1b2495086c523de028c28a863b016622e400a890b0a46010405f886d256621d443986a50f7605ac6f58b73071e33b48ed8a9d1ca2366c6af8147089a23220a3cc171d9e30b205fc025006e4a848f780a30c7622e400a8041017e18342978afd115d02fe47c8025006e1b2495086c523de028c28a863b016622e400a8041090202fc04888bf028e065c0458b7303fe0e0c96d836a817f14548a4863b0d8a4a8436481c11a5e046c297831b0ace22ba059c8b9234e23046c8913106320d9c10281ff029607041f0802f0086046a051c025197a13e201bc8b9288e009600a8913004900d6026811a804b13e401a80370d921a9c012911d23de145429188f911720054020890b117e23040b3804d0146024c306817f131615ca051c481229205fc0cb811a806b00dc9cf8025a3de00dc28f88b9002a23e402088c1004a1b24950863b05fa090c460801512164c6c08480b31c6d009647c88c107c647bc01b852309fa22e400a890b00821a6c34f8d4b0bda22fc0a481430c1a4c6c57f817f0ae6030c02684b3006a2f948f58bff0662009201accad089a23245438a41137245ac01a4037802a244c27c863d254222e48f78015008234fc46091ef0c7a1b1436486a7006e028c47c88b9002a010448580bf012622fc0b39071009a05320e3c1c70d49053600a863d254222e448586a7006e059c1918eef014647bc02085510042190c12380c304f609dc21d838f03c640cc77b8a9d13760d6c57b40bfa3de005469780bf203a486a01bc8f9002a05344898036829b22e400a91ef00821efc6de403791722bfc05188f9117247bc00a8041029a1b141ef82fd006d0f7e31b814b017e1a9201bc8f9002a47bc45c80410146053446086c90d4e242c01b860d0aea15ac0848af7268e01342a4817f2212030c21d9033089a23246be8dd0806f006c957803709010bf60a4849f233d053634d869f1a2e052473280bf0032167c02390910c1e2cba05fc60d1de9028e45c801511f247bc04a8091122618f436480a31182053400f80bf09024f5c121caff02ff07040bf414d814618f4364809111f222e48f780150082486c6dd88b923de0054020863d012223e4051921b0d9205340e388bf0d4e244c485816720e22bfa0b3c24307bd028e00a863d25420c6c353891310ea22e48f78041121619f445f849d11820a4417e82171a7e0fe42058aff0c86030c21d8cad014601349a381670ae110ee5f28c9b23d630b45ff910920e9059e298816687bf47ac1ef442d809a09da020c79d00810f7e5f28c1718fa30b464390c117910a9e3d4926a84871134a0d91f9150d060e1e4804d063d05fe8f183df0239059e772907281471134a0d8a8d127e2a1c4dc84cd195a53dc01a803102ce50d44df40359ed6471a018cb551cc22d42012d1631859005600a91ef117200c4291851f006a23e401280a3120a))) (q (q (ReplayFast.packedGroup 6 0x29261ea80e5255a407487883690b8a05f480340978066025c1394a438bd615ca10cc3a5061e07bc2368de50662395c55592dd04323b544dd8979083e1084581835b0e222c4251dd2891f4928b61e59292944b039c8ca49fb8b8a0dac1bf863b0da527ae19c89eb13f6197c5dd901f189927ee5d2901f172127ae5de901f18b927762c088570fad276e6bf88c8938b3e240be85c509ee4d5c03849bf9f121d024c5cb71002a2e324a5c6e10db6300c00a8bf4920b06d40ac84c091fb01c42dd863c91f3474c6e948f58b8a1b5246ed09516fd229603586d4910b19945d3487d993e1b74639487b9f2a327a43acc650d5a3162439d22918011fe65f691b518011efe2038401034244f23b0c45f08021ef207ec76101fa311a3ded05b0bf229223ddcf9918011e2679b8c9e8f072fd42368c228ec303f4793475b8272503a1f0c33107c11c0e64f8e9f11d51bee86c920908051bde6f2846d1f9a2aaa378c6dd17e917866188be9180647cc64f43e1881a3eec6ff42438bc22aac5588e4d12820d4c2fc83e104862f745528be286a730546078a7d1821090e1a985e11562250455589bb1dde17e41f08243184a2a9461546c19e1e2924476460f979e2e545f690c917d50d4e5d78ba517462ea45cb85f9154909a6773807084870e9c80041ad9fd640a20b4c66518cd049e1b783451902366c0938c9d0f065072093c3311902327c2a98e4d1376233409388bb0722108c645835906ae1c343b680c303c607bc5e687b518ce09a42e7821704ea190419192a0824f30c45128c9f0b7e320476a8805024e18f427e8edd1569049e64f8c81100a1dfc19885bf1c9a26ec76a8b8d16021a9c09388bb19161c342a191ed1dba090c8c884fd0c0e190c0618359085624bc44c8ebf14dd049e3538c9f190220143bf8e4d1daa0e4c45d8c8b0e1a364c8f68edd048646440f48353069e13fc5c68b491602237454f8aa10c0e3ae44488899109a0c4449789ab1256255c09381ad02d1173e86d8c74810b201c04245bf8cda315a241cc8b0eea300c110839306622e345a488d515be2a7472884831806322c1108b6a8afb32642b7c91b186114de10580708a6b20ac75745138a6a14dc66644db922e327a125cd4311262d7c158824b1941134e7b28c730d52315202fc42300bd0fee87880e511c6438c1efc51f0c8d09960d385f6842709ec13c83210425046602683d70e3a133c13d84d10af903560388d851e39011602683d70e3a0c9c9888ec50afa06ec02282cf05820b342688264808b013405d832707ae4c44762823307be01c410980d5008a151c28b856f114a173a06ac3d701aa04621efc06d00de183c109852110761d842b7411187ae01341ef827a817702ec1eb804d023e0fec07284d30222136c08884d30176008c0dd804d07ae047c07287a50d821c7400d920289b73d148dd85710ca216fc9208070822302ec02683d7023e03947a280bb004601341eb811f01ae0fec072851309a606ec37880470a8e006c78191bb0152384410280710c1e0442269c4d307f601343d285490ae6182c038820506423b12269c0950176008c0dd83d7009a1bdc3dc88bd09a6136c96989ea8def02ec02683d7023e039465246f183f640bc00c45f78dee005437d4513817601341eb811f01ca245c65243fb87ae03841c3c1bd0fc10bb664a8c8719f6323a05dc0bb01ca190c8df85c507f5002e00a800a81773d1405d40fd8c32185c62c40bb81fa0f5c02680bb012604040dd8e1116e60bb4010920485db0f5c05d81bb0fc203845b980fd02020134708809323760694054820506c601c44b085c10b862394088cca51222042617686590d7102ee2fb80fd07ae013406b80e102221bc405d83870ae215148368109063b0c744ee43878176144c868807106420e1a07ec3d7009a1e9438e80fd20da152438180d71186042207ec7a507ae013491d80fd034a06ec04587e10a8e03842b985710b7e434413580708e3b08dc18e827a870f1c7413d84dd070e091a38ec09501220c7413d8b6709b91c0e1eb804d0fc215cc2b881bd0b7e1bce868930100e11ae635c8c668de304240fd823104f117de1eb87e107ae135c1b3411981fa06ec08c45cf8f2e1cea2d8c3cf1f39141e3d6926a8247039c1ea929f024513a61cc82211a523962248c61918e90e8e3dc8a50856b19945d7425186ce46a407382cf00e108f65f48f9f175e39444f28a4c830f3a5c6a2949882db108c2368df702c22a8c4dd8e5112820d5c89c910482cf305c75a8be4822f045c0b38ca519361b1c00a845b05c645a4987933b02da36120b3c167056a059c08b8c970cea0af461f416782ce32920c2c187030a0dda0b3c1170db2005411e8c9f192239045558d9b180209443b8878b0f1232245e58c430a461bc4756816684a3005464f88470cea399c62183970746148c5f38cbd175908f608b86c71965059e97f8506822f16c411e8c9b191e005464e86d917fe12c433e8167022e32920b3cc95108e31f47208aa91e3234d487f8aad1d722aac72687f31952321c7aa903111220b6453e91b905560c4430084e91b01045e63e8c8f002a327464a86d91c822aa433e82510ece045c0b38c8f002a327464a88471e3243fc2bb86c704a61be437d85f70be61d9411986c708b6145493c808e84a318ac4238e4115523c6487f8aad1d72) (ReplayFast.packedGroup 6 0x2f143fd8bc0961317247c48b089a5f02943c685f11f7134a67278e589a4303848564d19a3361a2a673d19b0d1111463d68ce7196e11446674d17835217da4f5cb1f13d533be18784e893f727ec4724ced81b6022a673c8371ecd337e473892299a73c1c7408eda999f0f5489b4cc590323f9a65dce8111d532de3d680d4996b0f249774cb39f7217c43f444838c0e120a4e0c86910d6005a2e8c769109a174444846478126191a2dfc3930b7d1406496850119f916fe198854313823442093c1270b7d22de19c88b71f5932be3f485f10fd932b673b8de4994f17143214c3381c605f43204b8798ae2dfe28389e896ef1aa463a4b7398ce1bd45b7c7b90e3e315c45e8915122e2dbc45d8169009a05cc0498b2f09ea18f25b7c3dd02d305a45d74b67922e30c2046c08d0aa3238c6cf90e281db01343dc80ed1bce007c90580930aa21942125c76923da20241254b57987e310c61c8505187506862038401034212b2597cfcf2375127e425917a893b127c24e801696471b749234b118d92019a584c40319ce05c40384b0781ba022a581d2c708052bf621c8400958f108c56347038e06322222cc2fb06ce2b0c0ff8458837f05d40df4af38542101a575d0251e912b9e38b9004815707e405592bc8947128c97f8b32959f1cf439d820b0a4a01c2261c4c319312a962448400951f21dc43c801685e749c41798a818912005a53cc6a917e929d64238c9494e709a42e385c90c7909a61e58f9d21a209a22dbc865103a22bc2db87e6827b04f43514a6381ce191252acc530d6231c2438c87110de005a528cc05181e021c5da4a499822309c5fc8e1d174928f664d8e79193928863c08bca86570afc19548d1950a359c54389d323ad194e6b38ceb1be6194c7ef423f83b608fa41ed2a1237d1fae8df86430b8a05f436a416383d200248b9835702c63f423eacc31002a308a1e0d2a11aa10ba647582e911dd09463d88dbc83a3181c3568ade820f2ff45fb876917f103ae44684c0811b03ac3a2808d01ce041c03790f101d20744773804f119646ea0e8c745011a039c083806f01d2467446791ba81d71d1404680e7020e037c075808b03fe37720a8c4ab1931041e780807114522392075d0f10a2a151431e8f0101d63b9c02788cb0ae103ae28a919d11a215c2046d0f101120d9c1b582e30c82190c8ce8f010da214540ff88d1011613d40498151020d022621f891712122454075801d003e02243a281d104a2023406f836713ce0f048ce88d100de190c8fa8529028a13d4323c0950959022604488bb18b9022604481d1811a03ac21f80df1cd6082c7808640811b02347ab40899212093c0758915122e023421f81d104a2117c04482b4849f03ac00f801d1212245c750808f1a2e472412787d520410946075801d087e362c05e8f1313cd02267d78f57003e007406f8e6b06ce279c1e983c100de0b3c16091310c821efc09281450d4e12b404a859d0fd622140448665175102267838aa91562274c4a08089177e187c34540898112365c5d140eb811a3d5c0758dc704a2361407391450e72191a128c25101d6371c48a8a21145220f2510c3e919c1284e0738ce0882718f432085c7110109460758dc7087e01bc466825081d7023421f88df011e284c0758c331e0103ae20981dd058203ac0bd88cd06cd03ae075807106ce279c2e288d10e75023e3638ea0811b10fc1ea836701c243bc75080d714420d940ee82c1122e242445e808d01220a94670808b00e2024c48a85911d661f9a046c14f107e12b4201408b811e02340458016944310fc51e45039d1a31720e8c9151212245c21f8ad5163a30946188c2b14420f5487783651d42307c0f18c230d521b7430c866d1176309c828870d0ed223ac5558aa91daa39344bc89d30e5a36cc53e81d1209e1a2428186590bae14fc05a8fc0947b4b248d94a298b8e18f2510c9171c0125ee4028f4892ab1e143394943900610a446b49079002235247fc35b06ae058c15d91208bbb372442f85dd0ead163e4228ed88b1320844bd40ab857e09da017cce111c9006e11088ed07022aac4598a2080331ecc45d8382802f02ac45e802f0b1e02ac00c8017121e4b9200cc02f0b1e246c055401781564b7c8c78a5123062ddc2c483d507ba42e46b48907005e163c055801b0032005c8b6458994a229248c1402fa5be00bc51e404788da0e44198805e805f222405580190036005c023802f12aa222405589431176141c2c48b771222245c47f45898036006400b80ab1286141c51488bb170e222425885891ad222f445c8a55231d162600d8019002e00bc3dc858894ab533c9724a518cca4b7a524c01b0032005c017906d1f79250e00c801b002e250c53c495591a21942456c6e71096298a3c6c06b05324a0a1c1c04d07ba0e0a259d01118ca327c37089b12066198464d8c4312aa12cc06188bb0f1a01343dc83dd12460e0e0b98093012246ec45691ff070609f23c6cc0117ce0cc46178391193e11b45e5878d136e3b343d9835b24d643823c6cc9f19d622ec3c644b398ca327c3709011136240cc64d86611886255452483dd0c86327c37086611886255427e8523117612ca524c8bb0c8613f429184b3009a1f8408f819902e512ce5f38039096525560728643149222ec64483d501ca145428f8a7321e20da48d381fb12a9)) (q (ReplayFast.packedGroup 6 0xcc40c98d7b137227b42ee8bc70f72245c6308c971efe188431186ff128a02a4755894e815301345f1810b167a2bd44b4893101a607141ae821301520bdc9438263140d25160f181e91d8a24c419094ed129d1776198870d07261dbc8054193868235a463788bb00ce11145f18331032511161ed883d01ca11141b3419395520dbc1a083db117635a463780670a0e31ec00a8c990aa632140858b81167a0d140c98bc7009a1ee41ec8a0323ba3184717948108be210c59b8cab048e084a0c9caa91496270c4cb822107261dbc6f7821f0bba064c4a24d699ad2375463d4d698682245c64b86ad1bbe042c45d8c85117a2ff44888c99066212c45c08b3d15ea1c346fc8bc707261dbc0f784b7085210ac7068a411af626e44f684e72252058c6b44e0d8ede08844cb89c314962aa412c8193043e17747c94df99176321438687210682245c64b86ad07b622f45fe8ddf1222326436e8331068a1ee4630861f238a27b44bc825508be2aa45158a93140e13548914def84420e4c3b78fa09bbf37541a083db1222326463086e7117a2ff445d8c8517c602ec63d870d122e325c6fc8a930866475433e8ddf076a40dc6f74df984aa18648298c509bdf10cc2038aa5029d377e8418369182a039412a861918a1375628384c892e726bc16d436391a60d8a260c39909810d0645c83408ca71c34110839911b22a745518ed51c9a250483e8e591b6a12ec25c85df036a25ca1a0c3410ca516be386915b238a2aac19d833d1ca239341bd85af1b6905861cc833102c1370687d835e961f22e464c465398c2325c3298be30cb20fec62846538ca619646284653917a30ac5fe8391066222ec642850718f61c344848c992522280c8e28c6f05c6116c6aa80c30a3e102c9618359182a26dc3298b0e9b77058c70f4d5582261b1c17180e3005d05860f781608f830cc40f790588983108c1988e86896f37041ab416182c2108c7a644b393e227e44cf89571256018c69e86df0c4e3562239d2a10c7a1904987851f1101099e07290fc847b00543a28067115208f45ab826710aa2212133c74500ce2d5c00a82b5115108f600a88a90e8a019c1ec891b117a08f400c8d54847b00544548885117a1d141ec891b129600543e08495022612cc1248d230cfa12dc42c88570ff6262c5a4823d08e62ebc6018c3108d62a8c0db83310846020c4a08267136613040f88312896f22ec42a83d91236309c62e88bb002a21541ec8ea1096e12c43da88bd070636ae3328ba49aab005445d84b78cc212da5abc3d301ca46fc9f78f0906d10f6645d83d90ece1ee400a81130d724eec266824f284e2d5c47c8e8319090f66089801507b23a8445d81131aaa0a6c00a86b927761334315867d1baa154c4918ddf0d4e235454e8a9f152e3b547268eb91116359c6d58c99191632046dd8f308537044c9dd84cd0535377e31e86410a3e4c3c28a8881017a43b40458321009a37760fc827c9bab005408986b92776093c6e8c66116ad36263328d8a849f324c1278c989aab362400a81131d42248c969836704d2037c3628ce301152b1e6aa8ac71ca9370e68e8d4b0bca01346ef4d898816005445d811327763a84315867d1b12235c54b8d671b850f661ec89229b874eec26686b91b8636ac6404dc391ae2a7454f8a971daa393475c888b1ace36ac6498c9919163cc48328dbb9dba174469d4dab8dc23b5a6c4c11311764eec2668ea1053731fc0898015193e18ac33e9351192e32243b493f519223f642de8aab15522ab47268f191d72174414d88910c0e34ea695c8710ec9252e6c48b95179e0e9c5f6423d98622fa464f84230479184e4a58bf288e730c45f4878919a90d8e00a892284cf33542118f0d1d09044e0898ea0849f311473f8c8a822b05e4166836308a5044e089826708b5044e22d86c7122e044c6148915185600546188c211e0e2aac76a84fd261e050c6d58c250fe63b747ff411382261b1c239863d05c6038c6d58c7909fa00546498915191a317c37088bb099a3b5c6418aab0ed2198476a8729187a1fc48204113849e045408989150c2631ec38780151932093c5f186c718c2280c45d8ed7190a509c5558aa91daa393478c8d77187e367c96188e50fe2150c3eb8bc70aee489434d46138d8e11cc31e82e301c636aa239c24f022b1b1c8a741139b761b1c48b824f122a005431e82e309fa4c3c0a1814921da07046d588bb022622f408a8de71a3a1a6c36c8ed715563b5472693530fe616f476e8d2a822b184c3f98473276a11b476e8dc328a1044e171824f0d8e18f498790ed022604540a489170286070445e91c09b77093c363801517d218f498781431b5632045b98bcd25fa348c55a4dab8a4a3614962401b8e8a2f4c5d88be920d611b400d416d86620e940b64d9b88ee428a136c26d185d365e80a8c889b173bc45d74b9780722e5a5bbcb7718ad362682e908f17a5360636e8f3e9aff160495f48b7818e2ed2230c461116d35f662e92d918bd35be5f9861f17e935ae633861f18e926a64d48c56835b1ef46058b9f17b230845f981ad1bc935a680d894e8183030404541038c1e300a021c103008512462488c569abf22ec5ef83312025282e1e983668dd731743738c6a8bb31e043f98e4514da359c97e8f0717b109362ec828b134e282c04186eb049920b63d4882c9aa3) (ReplayFast.packedGroup 6 0x4e2460389c9176a26a46088beb04421dbc6058c1b0dc22b445ae8e511c9a087c48d8c050c3a4adc07c80f721ca36d24e4c7b318160e0c80449a998360c0460586e1117a2aac48d8e968c3b30445f58221183630143de8e9707322722180cc111526306448b8c1b1822305442588bd0c3a302c80489a912120c024d4ccdf1172306a474c7f10f5e1cf2180c30106a7302c3308c070a0e52ca180cc11183623a4606891506022aac7268c151096303c1a98db30a62085c1ee8c1124d201343dc857109ea025419648e998220054033874f11d2114c5e88c19183630145688b5d163222f45f58c0b008e1b84061909d030d114e88883dd02263554363845b05c64c34670811508a600441648e7104fa013468e48e9802a245c48d8c191526141c9c5474f96ae019a1bcc8b30e9e0de2404c3a5066211b474443018dba0c0220fc809083e07c48428ce8910341a4395872903d21402125ca73215d04e602181390181090e473824280c3018412541ad91ce06b21c1c91b070521f6473945c8ba31c342e84823802a4ff2378c0151cf90f861c883e0829f1c544ee40df8ed247b2045c0df011504fe09f808a827304e40454145828a022a06cc0d90115035e06b808a8297052c04540bd817a022a00fc01f029d007600e814e8a07013466140db8fe22064410806501b60654378921709a624447d788bd1362235454b8d670a06196426c8b228a0731842818c668e0721f438146f1832a0d04315806521ea208440c86f101c622e445e86411f5e248c99c86a70fe22e1c46a8a971ace52048ee845f16111bc60ca83410b4b120c287cc35098719dc5cf44838cca40321a0c7af24d50c064759495281906e60548ba8832b22f441080651172036c40c87f1032a06e41a0850706021fc440c806501b6208445c8195140e0d021bfcbbf1cb631aa180cc8b17d231d45e68c0318ae1ac4198839311aa0c0468841b9832a22e441080db103206e41a0cc9f17ce32246008bcb1d3e280a0dcc8b9104220642628195110212c403280db0fe2031c0dc834111de2aa45568d7b1d723d246378c6b0b4a30da1a0c0651f5d06e62418c9e832b06540dc845f110222e406d87ad06823ed44d44341a1ea208c9638f3d08063ff409f83408373141c0cac8b91042019406d90f502a620643f884c503724e6ca658a8b153e2a5c75c8d6729021bc40ca88e906fe11dc2618e7b15a22c6482541b9903243d444084b11172036c032815310421fc426281b9192e327c6448c731d3e143c62141b987c606e4241450f8dba32ec71441b9898a084c0dc8c3b186e212c0c941b983721ab428741b98c0e235456f8a971542212c429885111d2359c51c8b3517f21c2c7bc86770371120e64c8be9179a311443d848294070cc41c98e889103206441092168eb731743ba8bbc8e6b19945c946518cc24b022d8c6691741036e45c80da89f72c7c5cc8bb7073e2fb206dc8bd01b513263738bf3077b11b461040dd8eea3b7a06dc82301ba29948d390f501b6100c0b88a251ead036e06e80db1046299441091a7077a404440c8a59009e019487a87f108be191c90684c9053e1f8c25681a50eb6022c27d8d912352039c4678a072376365227dc7390e6a13ec2a7926b1ead132606d864708be208c06e8a651042469c808881914b2013c032882521ea1fc420387bf02e222043f78a251b22499c50387350ca236521dec2a104063cf49d981a081b703744118a65234e209487a85b1079e37c477c83670e72036c440808b080e100c3f182f309f61514a55437f8dba2efa18ad31718990376410806521ea20643f888bd14b20c543538f8902f60dfc1b38739079e1ef48638b13099203741de93e710961baa18ac065104a43d4411882110321fc446691a30e72298c52c83151405281e8ee84d31bc1280e45e87bd218e03747d783bc8cf702a48b343bd917a520472a8aa9081635ec667911923ca3c5a06ecc89077a394c6cb4065a1ea019450380dd00ce2c441f440dd9176281a032cb33140643d488880150cf601949cd8b970cf23892032c82514064a84032867b01ba07f411981e10fc64c3206ec8250cf6280c60492a121ea022c06e8640966722ec0324a03940601944108b3316fe22ec64d4b7f802a2dfc7508c9c96ff1fc4410867b1cba2a5c6b388bb182e2dfc6f990d496ff0054a414b3391762f92501c015104220647644065802a208440c8ec9002a208440c867b0fe2019464b8c99192a30545f18e8f152e359c50188bd2901019633d90f5166644440324b33802a208440c867b104a1fc46b492a1209241fc36c8b3316fe22f4a408aab155239446bd8db919563756a2184a4995732aca464d698cf60192692c47726c532ae425907f19562aa45568d7b1d723a3c8e58bd4995723ac66c88bd0c2530fe0778022828305040454b97972e2e4a604c59b0a3a0f02591cc0917ae315c4d484191ca919ee503867b1d41281e00a8821103224724a2c7f10fc61024203845f0816395233dd0f50286209495086a30fc6101c9928d868af318ec69292a08a4f005441f8af30a4d0d0628b808a824703941ea8053024632f44fb852521de401c1b442f781ca0bea131c67b155502a60548213a97230fa0c9c6ad164502a62bc83411ad231bc45d806722220f6c2838c7b088a2f8c642870d0c562e0459e8af506de)))) (q (q (ReplayFast.packedGroup 6 0x1af41ec8bcd0f0218f427e8e13147e290452b8a6f1a6634d473d944f112215dc4a980630c02269c5068585001a34f41f1930c82473264339804f193e324c3fa824f1176048a127c67318ae141c127867318ae324c64c804f193e1fd46408ee10d4e46fc5f48e8f117622f4a10424f8ce6013c64f8c571932093c2838c8107b225ec63a424f992622ec64c87f50247093c633404f98ae22ec027812316e62f32091cc8b18ce1bd464981ed122e326461881230a0e3202091c7f31f8e0fec5f4404f975e2d2c62b88bb03da32646498baf0faa2f3402784ab17d2245c0918f63186112ae64c8089122e22f425547d596de2d2a339cc930ce61f540a8d3cf16de22ec3158491122e22f46458151011224ea3eacc99239a327a339cc931932473433947a18cb2307a3b0c665172919ce00a8113193d07b645d81ed161e138645d94268427308c3568c2e81bb22ec06e81ed83da22e469141eda84e22e464540dd84261d9c3d087ad0f72509c26687612776037463d80a9191a32645e38c85009e216442b801518de22f45fe822112221ab40dc8b81167a154c61588d5036e2a745508ed51c9a28e439486651b6a13f429884e10a7e15b450085fb12721b7c38540dd8f5a4eec3d08761099a509c3dc876703da324c63c8c83178a0054636897b153a2a8c76a89410e56150c0f18be101ba2444715840b0f722f14614830f15322e9c17b8fab189d03763d08c830f722f143d68c79002a31b44bd8a9d153e3ae472689991ea213343b38cc909fa2fec11087550a622444614839901ba0c3c12f85fb009215b20f6c7ad27761e843b094270f721d9c4228849191631dc5e1801518d625ec54e8a9f15463b5475c89410ce647648bf81e303da1f545fc891117862cd45768c2707320c3c76f8e03207606d421391de8fab1e8462e8659189a0bdc6d547619912325c4228c908bdf21943f445e78bce20fc34f86a30bde005a2f3c1491a35149e42390fe8a130da41058d8706cd0b76448889905620b7449743c78db61b843ea435381a600241e342c9893e393c6d941238a461eb42ba85710bce0d4a07fc8a10ec900467f4836f01fe2aac0088c2081ff0054618806716662c6a008c067002232f482340119daa0dbc61380151862019c27e80110d4e18ec3638c2f0dc203fc2918c2504da2ccc5548d7b11b2102c505836b176e078c84d40ff86de019c60e866917321d3c0914011984e019c8df85091c9a39441b7801518622e6407a8669183a147c28a80710c82022c07f81ff180a2c64a48924b06ca468c27d82170592004413a40ff86de005461880ff234e1d840a18527080503fe2e385b916fa46ac07f476186de469c03890f125a60a545cc8bb709f61d8407a89a496fb147c2928c1d1aee3092599c65b1d2e23bc59b845f1c4e164c40e86c50d462adc0a54b1b90fa30c258cc38f07aa52445cc49fb9e02113c4fd4ad18a3a1d02512ca2513f73c0436388df041627ec3a04a259b8e28946c2401b97be2ec44738be30eea006a2d7c76f0442087c2d74abb8ce206e2055c2330155006e5e98bdf179e11fc00d4a938d6a253a3c4c84f18251a76205841908020c02230c22108c1194e54e8aab1ef225321bdc91b17ee2fec387816106f622ec5fc890f1806194c55488ab17e5194e5208d7b0e5214ae46a84fd21150dee5fb837b17da2fdc5fd81610a56243c45d8c0317f22fcc42a8613247a38bc91b830115521ab46bd8bf519aa11cc7458bce8a572fdc5f7876d20250dee5d9876f11762fe2181caa9115505864698b9723d62c644698b9723d60dec606878918962a4c18187fb16fa2ce460a8b3315a214ac55d8b1b06de11b4329869d02c200646a8465395a214ac4698c0d0f1211b41b78b9723d60dec5bf8c4b15260c0c3fd8b7d167230545998b1b1576301c07283d500320d9c6a891bf08161dbc35386529897199458f4c0d9636234c5cb8c0c84cf0f441334c3988e23dda173c75505ce1d4260cc3bf21dd30563308b1e9823473c46c4ad19636234c5cb8ad0981f036408f4b7f96fe234c5cb88bb23d5303648791ea98130c4c25f4c07901e200463c4beb8c1a15ca5e8c05126212dfe63b87fb19051eeea4884c79ca62b6224ac91b18490c0e181837b96fe196458f4303963e2c6c45d88b9092a234c3c488bd1c5e2aac5588e511c9a2504181891b003219845994303963e234c3dd8c7716ea2ba45988c7916362b7c6a882211236368461284c70a7a14ec88292b706f60cf449680f91262332c226830302bd2ed60638300964721c44574adf96462b7c8f58b978cc62c7a5c3c51f0c852c7e62f87fb18b52b7e56f8b1e96ff313c3fd8c4a966730f43fd8c3896472c7c9dd891b206647aa246c48d091e005a58fcb2317962c7c6174b239aa22c8c58f8c24964735443fd8c29163f0ecc1cc91eb163322f43dd4adf92364eea34ec69d17b92b4648d91ea95272e9c3fd8ba2862b22ec03388b91916322418a94270dd6491a528cbb5181e0c0460b8c19180a29448bc8a8717a235ec072909d11a92a2e4178eae94cb37ec04281f10e611f4e05787d294c7372442f913e940f1e940054a038f32002a4eec1e90e5927263cf8327065e22ba4d4c1e3096d0c0645d83008ddb1bb46c748098f5a36f21a9d20d1b790c061a983008c3b212c4044301917222f460783012966) (q (ReplayFast.packedGroup 6 0x4a8436484928747005412c87af07fe248a125c0150f3e159441382590f5e0e8c12593d08acb1e042b24827802a327448e879310473424411479f802a1e7c12c8c9d104e3fc448e48278f3e005412c8673193a4e6c35d8435a5421b2469f882f086a34e428e92310fab0b043e0c14b080d1e7e00a87990f821b1c95086c911761e7a38fc7af0015172600a85c917d21f54032871f193a013c41d8b11123630c4461839118051c7e00a871f10474a8435d471f802a17245f48733118e280c1ff871f1a7d1f5600a85c917d21ccc0b7820725421f0600a88948e6709645e683ad193917261c780150b921f5410582091a16096448e86730e661f047c485c50e751f563ea836c8b9300542e48c9d14b209622e4c17b002a231c411820b1a1601c42e485c5123a19cc39d4823871e0d943eacf8902dd1f0639991a71f124344946816e8e670e3c1b3471f8e66231c00a83ad179a1c7c62b92a10d921e7e1038d3912391c7e00a871e8f031ccc3adc0150d8e315c1ff825927b11c1e9ef90210d4519ce3c9800a8cbf052468a46378f3e002a314c59b24fe208a2f8d1ab04190a4e149816e8b9f094c2fb869a8adf358c44c45298846276a290c7970015145e0738d848a1b190432189c50a51139e4c481f489c320148bc404192a6253c4ec8949008210ba26dc87b11b2327a0bcc593104e1b2c66e413d82fa05e409e859b0181132606c8642895712ac60d44978042103a156c6c711c90a4e0fe820700e20504826427190d61fa4149932082130424491419591d60ab447641239746197c62d4109817e245c45d8108817f3a840918151017e09641388faf09a606546288f61189d06562708faf11d62aa46bd889d1d462aea0a8cea1043a05443d683cf21ce22ec0ca873d0e76082c290851721a21434038415191761eb40ca81508923351492f41518e7a054439d4461975230ac5fe8e1d18c111167518c5e855b13243c1421d8246248a0afc5f51485054654a85210a2e103a091cf571d423ebc12c87ad055a057c2708917117a02a48cc8aad15623ae44a0812302a2307c5f88bbb17ae11b41c9830f0e0d054605486a9177e31b40a88bda82471eb41568ea102be0964270812282bf39c44108a950e7632cc3f64123917a02a47508faf122e0ab412c919915562aa455889bb1ca239344e9894102be196445d812282bf03f460f8bf116d2313c56e8b2517762f5c6238c4908da0e4c1989181226a0c3c3448ae3043a057c6bf42ad88a23d5a12cc9e9055a27a42228be9117611846188259122a1ecc64f88bd08463204645870d179a1dbc0f78c03215635b44de84fd127e293c6f78b43009214c42b8425988c230c412c8c811176322c5e6876f088a2fa464c830f0a322542230c4db088a2fa448d8c991176322c5e68c8103de20146c98a45153e3a3c45e90ca84b322ec6408bcd088a2fa42308c9f04b20e945b34259979a32042228be91176315c033849108c2327c48a8c99117a322c386876f03de300c24b83310442139c3e0899504b2292c4468e5888c3019c63a8c8b03de15342308c988a9b15344bd446196922c045c68c8b0ede315c0338b770ade07bc1d284231bee2e0c25b8a9d10220cdc19a89bb1b82464a222c8bb088a2f3445e8c03191627a40b485851ad60f54618839919021c342308301112a167607290ef0c86147c8d3458587aa019c41e80e51bb643ba2a6d099153911166458bcd088a08844a844459902322c38681691236245c64f8c990a9a351c5e6876f0eaa25443868c9f123632644028c9f18ce2254324852d088a0c0443d922a8a9b20146458a3f152e3b747a484fd18ea32f403344a18c8218f40718ce10941142607285088a3308841c981ef0bba417a286cced282d12ae7488be8892f05fc601440f8fd21fb42f8859c86ff1b9c73c43158802126424b8016855b141c44a424f8d4e41fa05fc2ad0c5602fc18a82ad009e18ac45d80671eca3ec412743159d4231ca156c04f015207b42838ea118aa312462787f5032502fe02786190dba1aa405f88bb049e18a46488c8906623f72127c0a915e21fd47d5417f8662258a05fc1ed0dba05fc05f8faa82ff2f9c9318192817f02a445e88bb14b23b5c5558aa91c9a35ec8e680bf17961dd49d341518492044c027891702a2308c45e83a517ea1e0c19888bb06fd054645e8917009e1c8446981ed11761aa436e86190492103c5558aa9155a2ac44dd8e4d13a63ae44a0868b0d1205445c791b916a615fc2c187150eea143476c833516b22b3418783a502fe2414067415195da2de459a8bf92952309c198839307020c3c10e8e030026410c6bf41238eb61532027c1230226013a091cc931932327c0918a9f1d7205446228efd156905461278be902462a5c6498151179a0ab445e8507180632041ec83310e1e35ac4b142ad98ae324c64c8c9f0fea093c5f488bd062a300c633871506623b2a0a8c24f17d2327c6498c990fea048c54e8ed504923aa46408507117a146418a404f82a2013a127c123153e222c54e8e4d1daa2c045a48c93193207b445d88bd1916300c633871520ca46e46228bcd16de0e8c64f93bb19020f646998ee31b261da463a85cf0b060ab40e4833d0c6d048e3398c570246093c2838d94849f324c64c8673009e327c3fa8c57171a2c040f68c8112f63b8463a86a70d7e) (ReplayFast.packedGroup 6 0xa40b2893712a6253c4bb896b134e0d4c31780c913da10d40aa8b4927f6230c8ac8c8a82ab11e423d8155063510d69ff8dcd086a05522b2cd7b0832051c0ae88d91d1e16cc12d8f69045a273c4dc83330cfa3fdc35a8a5518ae2b74592893712a6253c4b589a722ba0a34724835d075e0d4a146cd7b0832236435a8e8f0b6608b44e78333051a15922bcd04527fd0b8620c833307e2437c17090448acb124c4f645298e1a316a26dcb4115f2333224acb8f190d0e963d58327078609f2146c6832036072486f415d91a600546bd841911b2051c7d4866310e9051e0a383a507c235ec747890f051a20140ae8c6889270ae49718126828f0e940a38d7b0832234c26d43a591760f840a380151902013c4dc8d7b08320ccc033864101860d6445e8e8f180620141c8857c851b05746374147851a35ec74787f1028e1e9c1d281e30e790e966bd841911b21a9c1d289b906663efa0a3c28d028e12546bd84191ac20a340a384931236308a249cd7b1d1e058420c88d90d4e0a341d289b906663efc6bd8e8f0832236435386ff0f8a16cc7bf8d61028e08b44e78333005607a43928953126e269c4bb9477024a1a7c36c8493117a139a249c47704aa4ffc05b849289cf246c5f644ab872a42fc6f9428d845a273c4dc8d7b08323a3c46c85b3051a4fe437f8e1503722bd46b086bf12a624dc45e89a712ee2ff47888477072a4ffc6a690770927411421ac07d026d0a3645d828d07c30e946bd841911b21a9c6b085070abe0ccc4dc8e8f0fe210d2146cd7b0832239c46c86bf1ac208b44e78c7715d231ec74e8f6904b6368c4b8899f117a10641f18bf71e4a3c4423b8aab213e4ffc728924b044a089c14643a59d4235ec20c88d309a623620e6c91b18dd051e4e78d7b0666119c6fb8dcd07c2073445d8147189a019c38684ab1891051e1f089b9157a239c1a283e3116e119c4e78d7b19aa0f84390816109ce0ccc0a38dcd024a37dc35386a3074a22ec4dc87b50e42106419988bd0c822afc06183830925139e6bd8df719aa1fc44e7846727fe09fc1d283e10e42058435387e90fda21a47dc863c8927487c1ac43e19af6335419989cf08ce43146fb85b3045a37340ad89b907c2355c4a98d4d27fe26240e4915d03e90f866bd8df719aa1fc41f083910d4e0ccc4dc8419117a2fc45fb815d086a2fd21f0c39111a618ac45e8872874b35ec6fb89cf08ce37340ad8cd50b664ffc19990c5045a26e420c83a5005202b44a9894f1bf626244d3896912e20f842738cd7092639241d380d324a218bc09b807d02aa27b2249c1c9092607d2273cc5114d606e2249cdf702b6119c1a283e30492522c7a78fe5208a278403e88531ace04dc33f88f087c335ec66a8df70b66273c2338dcd02b60ccc862822d083226e49ff8fe3074b0d641ae83a5074e00ac0e481b912a6335c273422d89262d840e68b69045a2e1404d8d7b1bee1a9c32080c307c20a02249c5290186124a294c22d170a01dc03a807300b2015402b89b91af61064199835906ba078c48d8b81117a2d641c98b51117624448078b8d0a0a2dd44748e8e845b26e420c83330926030c1ac83af169a0ea45b0839716b2016402a807500ee015c039822d14d20d740f481e3071e19345a888c7039a2da45828ab9139e35ec74788d91c2a1fc45cb88050e4a1a9c5c089ed064e14a45b886832036268ca3b4529956e18dc06c823104e914367b689e489571a0c4f64493839a2da46bd90b4845b07345b489b91af61064199822d16e23a3c46c87f10d4e10d632082b581860d740f1816e845b35ec0ae41cd9af6450a093c7250399013e00a804f19021a9c12c88bd1806049c64c8ea10d8e4a8464f8805056a2d5c45d8be91916124c76a8edd09fa190c061822d0869124e00a804f1902049c64c82591d420ad445d8b5717d21b1c64f8805254222f43538a9d22ee10d6618832118ce30c412c86f507ff1ee40268111012a2cba15ac01502d1049e75088bb024e22f415a43a38a2a2d3c32142b5802a09643da8c6707060ad2093c015009e3204645870d117a096495086c5122a327c60186a7188a1db463388cd04962fa448d812718622a741c88ee10956324c7b9829910861efc6e9850d1496030c4dc85e084971ed45ab80512481013e02788bd0746092c00a8c9d092624741ff85ec8747005498c80150496327c35385c9193a2f342b286bb150e35ec46c840b09264a842bc843507464e6a21ac4930aca4a8400a824b123a327c2e486a707462fa421a85288af31de43c785788d77232433786750ef2315c2bccc451d62322a2b2c24b002a247464e883b0d921aea294cc9d0a5230c2249c0150496124c3ca87931239092e027875b1186124a027c0150496124c027875b193d124e00a800b0e3e09621d1c20b0af21d0a027c3a3002a092c249856500ce013c9508065040e05ba2b2c0151e65124e00a88d304b224721d1c0150496124c64e83a310462fa21d1c0150496124c1d18c9c8927005412c83ff00cd0e8e1d18345002a19bc62b83ff086a4e6a1d1c015049630c421183a318ae019c9ec43a3802a092c6458c0325421b2454583ff1a72311412c8bcd03c632743bd87a28497005460185c90d4e092c61883a3193a24943c9875b193e209c5f4866f0662108c62b86c9135234e21d1c01504b21ebc1d18ea107ff))) (q (q (ReplayFast.packedGroup 6 0x2e04157c239075a09663c5825915a50a3646482599aba415a11cc8bb170905a61d0816883eb16ec3f641cb8766027404d88c91522250425f846d02d3230c5ac415d96ca19845b640eb80ae0164039807500ee01540ae8a690ece092404e809f1176230c5c28b5916da0e843338b650f3a2e044648a8d15223ae449f89411f2222640189057100a078c5c480eb06d6059632e866b16d203945a640eb8136102c22480eb16c105763ca8b8502b71e5c33a8b6482ab013c85b413780520eb4968412781161902087c3cb1b9d033603285211b79032606486b50d66254a064c8d911aa109c4078952816f050c2f34079947e2a5c39588d703c6102c965404f9176225412c8c67009e32041a086f4809f09645b980791932322c3b4870d18ce22543158b011692327c402804f18ea21ec6b586611f5e153457592231992138c76881cb117a27c42ca8c02809f01e4633889504b2013c31e86410cc2311428a851f02d2444405b80710642248a05bc7b907ba444402680d91bba01c2057c2b105ba0c444d58a0512ae161c09586df0d1901e603c8894815b0f7407290ef237e2d5c3218c3311e901e60b482590f6a22ec63388bd07061bd2028c91b122a2d5c88880d908aa3e1c03883231a3d00a61a2815d018e02b41248029005608b44e78d7b08320ccc6b08e8f11b20ae42d98937092625dc4f6805100f200240e48f28815b35ec40640519af6106446c8029139e4ffc6e681c90d0601e2021cd7b0832236435f8d7b1d1e106446c85b300520ae4015822d139e0ccc49b894f12a625dc4c389a70072092424989ed00a2010c03c800903920fbc1fa847b026d01e60148d7b1d1e0ae420c88d90b6608b40158953134e253c4c3893712ee273c19981f51c2a51dc05b813700fa06342bc4051800601e400281f51ac238542b44043805235ec74782b9083223642d9802b045a0a34549402993720ccc20c835d00523924064822d139e35ec74788d90b6605940878721015e010c49b8a6712ee25ac02883af13da1f341f783f5031a02b415a813680a308b40648d7b0832236474785b313720ccc1ae8029021e1c840b2804314ce02bc0ae8147139e32740288bff13da11dc0aa40518666051c057822d019235ec20c88d91d1e16cc4dc835d0052043c39081650086299c24a87450fe2049c724838f02b630b40288bab019a0eac6298bc904723ac45e8415b82ba051c64e822d019235ec20c88d91d1e16cc4dc833306ba00a4087872102ca010c53380af08ce397c840405182160dbc0ae8147193a35ec20c88d91d1e16cc4dc833306ba00a40b2822d008633f44e580511c9105563e693fe808726e4199841906ba35ec46c863513720ccc20c835d139e35ec74782af07ea02b4862818d11b205947248043075e034c4b289711ac204da021c9b9066610641ae89cf1af63a3c15783f5015a431446c81651c9205740a38c9d18a611dc233804301a6259c4e58051a2ba0ee2021c1271af63a3c3f8810f028e3abc19989cf218a057464e8467185a11dc5ff8479137210641ae82af07ea02b4092818d015e030c724838f045a042c1d5805117920e943d588c303fa1cec18f8c870a3a27b438c871709b603042e68043002d02be4dc833308320d746bd88d902ca1a9c74780c31c92051c11689cf0c5e02bc0ad82af218a0fd40c68683026e25d44b4815482b702bc31781650d4e16cc0618029126e25ac0aac0d3075e178a087c9b9066610641ae8d7b11b205940148e4902aa18bc057815b021e034a0adcd7b0832236474785b302ba08b44e7833312ca25ac4b889370dfe0abc8628c8107ea11ec341813682ab26e4199841906ba35ec46c81651d1e16cc0148e49028e08b44f68155075e03145a08c7d2202392a0aac33313da35ec74781610f8a26e420c835d11b205942d980291c9203240ae8147045a273c1a2815b18fa2cc46408a6704de0abc86288c307ea31dc05687190e2e24cc49a897712d6269c0aa82b59fee034a0adcd7b083223640b28e8f0b6600a411689cf06661bfc2aa893712a625dc4b589a706a651dc3588434824f032420c89b906660d746bd88d311b21a9c06186412801032611689cf137235ec20c83331d1e23647b4825b0b660324315815b0d6a049c724835d005224dc4a9896b134e043c1a9412782b6273c6bd841902ba3da412d88d91d1e16cc11686b50056254c4d382e10d06262406486a713720ccc4f6812704924574399902682b705741a291b1056a0c6c6bd8e8f100a106446c825b1ed2273c0ad42b59af6051c74787f1100a106446c86a7019218ac4dc833318e231f415a85e2819335ec11681470b922be40ae8c53060a267c4b882ef193a159420c88d91d1e273c4dc833322ba15f41ae862f019210d44f6815507e117262b28d7b02ba3a3c402825b08323da446c89cf0636172462b915d02b715f40ad90df05c207248a089a28afb00ac6bd8e8f100a106446c85b304b63da411689cf066624dc4a9849312ee26244d389ed03ea0b8405b857c8b930c6c0158d7b1d1e201420c88d90b66096c7b4822d139e26e419982ef060a254c4b8899f13120b8421a8359075a07d4004857d839251e221acd7b05de106446c8e8f139e0ccc31780c913da04dc0c68434863735ec20c815d11b23a3c2d9825b1ed208b44e789b906660d14724835d075e) (ReplayFast.packedGroup 6 0xfc37386571446293c6d08b3900062d043b887770ed62cf45908b3110323abc80b4003807e00f40568b2d0c3e00ec37386571446293c6d08de31556287c4e98d7b00f6001c002800315663a3459e8915168a1ab4344868b042a3d2446c8811101e05648504215815a2cb430f803b007e1b9c32b8de31556288c5278e8d167a24545a2803d1b42287c4e98d7b1566096206dc0ad165a187c3a2803d007600fc3318b41042a2d1436d8657143e288c4e98a4f1b6a1d543ab8b310e2a210c59c80db0471096601886ad1e922364344868b057616ac0ac8a6684731f9c35692e6842b198c5a08915167a02b4596861f007600fc4848b491f5e098c24f40ada10e00545a486e1015a378c5558e8d167a22f458a891b1bd22c72056c01516921b843a28067007600fc32b88b50cc22c8445e8b15015a246c48b8b3d0a0e2d142828b30815b2d2401e803b163a379423694c8813f0cec59d409d8cb2312204dc141018101de3b3873b195101d61508299028a04ec2c8807080e702440498315034101660dd92490045015e180805515562aa472881471ba9015666c861311d500ce0198e090fd100c61578b4d042a43ac5c2803111722e32018c25921d62e140188b51013e01545c0891b16c222f40568b5901362d5202ac09f171201cc03a805700ee015402c8239201e43ac5c28505051a027212cc98b21d62e1404f8b8916da01cc03a805700ee015402c8239201e0a0448d8b810a0a198412c4281847243ac5c2803116a22dc43a78b5513162d84140809b813e2e24211809b072211b415882b59fc63042158c09f1712108c1c88e991b5247ca04fc23921d62e140188b51042a027c5b8891702261b1c1578b4d0e9e355422992c311c20b8c2508ac501b10abe3328b6c813f08548758b85122a2e04039807500ae01dc02a80590472403c04f8b8d013a1da4146c77304b32dd42838b64813f43ac4848b84813b2db4039807500ae01dc02a80590472403c04e809f115908e6875823884af27ec322852521c60daa116c32707ae47fa0e5c7b124d505a62018165827e01c20aec32112b10266190823112b100c601890eb170900c60ae80991712059404c8b89122a0924473803116ea056e28380be806301cc03a805700ee015402c8031201e02645c489151702212c3ba8f9114e239343868e5905010266039807500ae01dc02a80590062403c04c8b810eea2db40ae8b8100e601d402b807700aa0164807815b16e2262c03385050a0e2dd20adc09d0136027c35686db146e1fc44028b751012056a04cc22d01320e6414040998132383c45e8b5908da243c5c6409980e601d402b807700aa0164018900f013a02644f289e11332359c0b4876f16ea243c5c681cb117a078c5ac822104ad072e039807500ae01dc02a80590062403c6628a7b117a24f45ac4169933201cc03a805700ee015402c8031201e027404c825f04420a02075c5150c7900c602b807700b201d402a8073006229ec04e809f01d6078c0e58a690e1e22ec5c2878502d22e043f98ce91482159a0b4c1691712072c45d8b8501d6078c02b805900e601d403b805514d21e1414683b312322d820b4c05700b201cc03a807700aa072c53488bb170a1e1407581e3006229ec8ec8a47133a05a20e5c1cb047108b648d8b6082d305a482b41cb83962d943c780eb03c605a414641cb91762e140e58b6c842b2da432c8b6c8397197497f8b6882b719645b440eb80ae01dc02c807500aa01cc0188a7b01d62d5445d8b8502b62e2410a81cb16e908561d681ef0f0a25546d790568397015c03b805900ea0154039803114f622ec5c280eb16aa0eb40ad8b8903962e043c98d39206a1cfc10a878f16ca148c37e421591762e140758b55075a2dec3f8805700ee016403a805500e600c453d88bb170a03ac5aa83ad02b62e240e58b81013a026449f825f042e19d45b28523254e2da44648a87045a2d746bd8e7519aa235c3538b6108161ac45b8865f02864e8c38341cb813a027c3c587f50561056e45d8b8501d62d541d682150ece09645c0805700ee016403a805500e600c453d815b0395085610a8b8104b30eb402b807700b201d402a807321ae29a40f78785051908561d6805700ee016403a805500e600c453d878b042a072e03b807500e6016402a805714d239846d78ea882cb24245c640eb847203ac1d981cb16c103ae075816516d903ae463809d01d61d9c3c587850f1e2e045ba8b650946469439e882d079a0efc3f8882b1b222d845ac8b8914762d72075c03101d62e241b5840b08922d842868e9881d7015c03b805900ea01540398a7b11922a1c6bd836b0816385446b8f6916ea1fc481a8b80806300c407588bb170a072e337867916d2414c5a640eb81d62d8445d8b850766072c5ba82151702206481a81e3051a1e3c5b28eaf0df9085604e809f0f16096456981e3151a1cf475c8dc483972d8445d8b850f0a072c45f8b8c80632d540188b8100ae0164039807500ee015410a8a6903de0aba10ac031170208545aa80eb013a027c45d873d170a1fc41d6878b056315bc5694031842a00c481c8b7480632d54124872111762e143c283ad0562357401842b1875a41ba10acb550492078c54a82b5042a0b3c15842b584922a545aa80eb056a0ae42da8b8085732d540f182ae856b078c39c82b18bde)) (q (ReplayFast.packedGroup 6 0x41c05b88bb007622e40278c5d18be316c63288a900f21b643018aa911da246c1de40799176317462d8c350eda02dc6328b1f117222a462f84cd020e00ec02788bd1afa3cfc1108aa91ace2ef46bd8f190c06246c03c8e151dc61be42058aef04fe068209dc0b71f2e00c400188b9009e1b8445d84cd020e019c01d88bd02c204ec3b387870492246c32d8aab15523b546bd84830e9e0f7453b88d511ae0c0435386bf0d7a102c9e2863d09fa370c39785cf03c600ac15b80951bf60684178827506460a940e28ca11c3e225a0c3ce4d0cd235dc5d1413b82c222e402786e11176041c03388bd1236196c5558aa9110635ec295412fa1da179a083c0b7117622e435c8dd1009d040e45d80671172040c037859324f6261437885cf167e17cc2e38d370c8a334405e4103917222ec40a84870912005c3ef859928f902de45d8067122a044c363845b1a3a1bc43518829082500ee45c804f117a22ec809803b180224545fe884b020e0c0405b8067122e044c3638f0f11962ac422d930d128213dc081812f02762afca1f41038602245c2fc8915179e040c22994cc816f22f401d8c01122a2fcc45c804f17ea1b9c45d81070602520455489d31ade404c3308d5917de0a0405b8bcf1e5e04ee45e803b180224540469012820f22f45f994b51172013c80988bd17e600ec60089150276023c5fa88bb01122f3c0a98d6f054602de5fe8acd17ee041c0c3408f8886023c05b41878062000c386884b093e2aac5568ed51c9a25e44f98eb901be1f0c19b903119e504ee45e803b18022fcc09d86a7030e00bc961817914f22fc431e851f2969061e00188bd0076300409d86a7122e2fb40448bcf202622e4027891517fa212c5f98acd1176044c5fd8bf51ade065438a8aab12f2393419b833520ca2fbc0c3810705421f0c7054187996e1eb40378d2c8277000c45e803b180202245e7891517fa2fcc56690131172013c0c3826317ea35bc09d86e7093e2aac726828d17f641947ee858317de0cdc19a892d131e245c5f682a10547141c79742a197f62ff424f8aad10962fdc22b82c90bb20b64114428d917a00ec600818717e622e448a88bb19c247443f394d500e219842f58bef0cb22fc4367851f0b95098e48a88bb0226023c67086f0830f22f401d8c01122a2ff480988b9009e22ec2bb813b00ce044c2c98159a4b201c209dcbf317ea35bc3738ce7093d00ee45e8bf3202622e40278263051a2ff4309828117ee0dec386803b030e2fd46b786ad027615dc7dc86891456274c4c1897915522a846d88e2f11b20f9442183011ee62c4c47e413b806222f40c38bf50d5a35bc01d901305022fdc3868263051a2ff41bd88b9009e184c5f98acd05460c0415c8299053e005c0c0813b1f1601c442185a31c5e39e45558aa912f235ec4e98f490d16204405a815925e904ee01d88bd04c60a345fe828106f60a8c18082b9053e005c1508299030e2fd4356813b05762364205840305e62fb42118bcf01ce279a15dc8bd030e2fd43568d6f1172013c1318a971ace26d4891817d1a010ae63f6889b0fdd0a8e45e818717ea1ab41468bfd1172013c309922d09cd061e01d88bd0502098c1468bfd06f622e402788d317e60aec0c388431c5e2aa46bd82b90b9e1fb435392a111b20a6415142b984c622f41408187051a2ff41bd89c10fca0ae493082dd29fe0c0216ec8bd030e2fcc42188b9009e38bc55488bb00522f3c2c28760857322f4131828d17fa0a041bd81870fca2fcc42188b9009e38bc5548d7b11a61a9c34b88d90816101c151c91b0ff1061e15d88bd0502098c1468bfd06f622e402786130fd21f9c2c9859b054601c44ae82c105860a6415c864106d61a9c48d818685730c04027808b01b22f3c0a3891b13c6183a151c031000622f4131828d17fa0a041bd82bb0fce166c3f4803b20262fdc38688b9009e2fcc56681530d920b7418082b9101e20446fd82a3038a387c32080e7179e3bbc4bc8f0b09cd0a8e364806b0546050437c869e85bb49741508265160e026a15dc03b117a0a04131828d17fa0dec45c804f0c261fc47c386c90b9e0ae4180814312890ae645e88b9009e184c1468bfd245e139a01dc8bd04c60a345fe828106f621a401d92191202240c2cc86c908261a8a0b4c02122f900ee0188003117a098c1468bfd05020dec43485cd20262fdc38688b9009e184c5f98bf51ade1ab401d8f8b0fce054c3f888d524462a5c6b389b51b620ba434583eb016a06347e5403b800600c445e8bf50d5a35bc131828d17fa0a041bd88690b9a2fdc45c804f0c262fcc56685770b2e16343448aeb13a6260c4078aa9154236c446c845f13fa102c1808f73007605a2140c8bd04c60a045f942938526081c0fe82650d3201c458380c08563022c88e82af917222f40d093b308010a3613188bd1172013c5f9901311a6222420d82818a0e52d2131c8bd1e5e2fca12cc77b1ba505b6018800315c22f645de8c2118ca05b45f941f583ba07d424b42398ac6305a10acc9d182e321c63e8bff0e1a0952104c0d706cd036e175832a815b231c837934680f7231c01e8ca4807f2ef43c58c60807b03949b68b8721a1000e874800311762cd201dc8691f45001e1e584a70f5608242238d38800b3414150869480072ca40018b491172421a001c0db015a2cb430f803d0076) (ReplayFast.packedGroup 6 0x11c0db82b481bb00c4001842308da0cc46f486e10cca2aac5548e5515822e8c5d289bb1ca235ec40788110e023dfc6dd8dfa81371ee45ec8cff07061cd203cc0571176019c01c85071172013c45e80790d8e026c1b194d0813722ec03380792542014445c86c7018e0c0414c8b110d4e015c02788bd1f0e3dcc15c910719ea210c4e087bf0d261a5c122819f08161cdc69394ad08be030406c89df202101e602b88bb00ce00e403280510a0e00ec45c804f117a231c32080c300f2026c04787bd23ba006c180803b117222f445d8aab155226ec7288ff50f36177445b408f9176019c0478158813700c400186b919fe534413686e10dee0dcc02340799176019c320805700a222e448a80c7060204ec4e0814924c21bea02bc8bb00ce00e402885071172245c02b8079018e0c0404d891b0205026e02888bb00ce00e40328057122e141c45c8079018e0c04963865f0c66121c00b859908be00ec02786a716224a844808903014a33fc42187f127ce322463f85bf179501e602b89171176019c01c806500a2141c01d88b9009e22f448d926d0d721b8403c92a106420ffc6c580f509560c04963865f0c66117c2438d13002e39444818aab221901e645c804f122e22ec03380390a0e014448d86b90dc2015c93687b9007622f431e86410206516c18094810b3211dc5558aa909ea39440a3804d0949015e45d806700720194134805680cb1b146cf40579172013c48b88bb00ce00e4283891b0d721b842c28d8b00a222f4032830100ae343463f8a21192d015e01d88b9009e22ec02b8aab1ca252441cf8bc3178214145e340659176019c48d89170a0e10cc6f88103282e0ed4950863b080e0b3c0ff86290295015e45c804f0dc222f445d91dd290238bc22f8df110860ed478d405180a2246c01c88bb00ca019c283805702c211cc01d88b9009e22f403c86a701360f4c7458ee70816236c54b8d670cb61b0411e9348813705846f0865b269602dc6f4886280f322ec033847300de18f4320930f0a2a447405e91a7052a07fc15740659176019c01c850700ae058402887b308e6044c45c804f117a01e41c1891b018e294404d80dd0d4e019431e40dd82c223540b68a971ace1b8432d409b8f6622ec03388b9117a02543068647048a0ca486c809b0ad614540a58295246a52b204dc60d0a8a17d40a588af059e52b203cc051123622ec03380390a0e015c0b080510f66133401d88b9009e22f403c8a9d152e3b546b3865b0db24d249a5809b0c8613f4394876f016e11b4476823d1b0502de1e38c20813711cc03583a321da1a7c3528481038e18ec2f2856a80f3235446b86a708162bbc097864080af00e402887b3022622ec0338507007622e402788bd19124d4463f93f511d62aa402b8be70bba2f2c1c1901080af161480840519176019c01c8507053622e402788bb0226019c01c85070d721b8476b8aa91af62aac4dd8ed510724eec1ec81ed08e601bc266803b117a014467f9395158e491c46b8331258e1a9c31e86410bce13f428a80c3017a0a5434e84cf05a6078c1ad872f07262f02028c8b91176044c03385070d7216146c440399176019c0288057022601e401c87f1105e0b4416282cf2672026c1b2836b119e0f3c69f851d0561026e0f6803b1172013c208809b080e0c0466c83e11551026e45c84110076013c092809b1a4a0c0204dc8b9082207b4027840108be4f9c35390a91172013c45d8d8d28a22aac7268e5103da4f9c3538a6d00760cc4054864120f202f4a56821706fa026c44f8cfb1cbe36843b986551869026e0f28c830ee630f201cc07900ae044c02888bb00ce00ec45c804f02de078c103820b05820b3404d86a700721cec3d380dd271e104499c8643080e100419880c321da117c0548d8d27ce26dc3fa835b07262f1201cc07900a205bc10382cd0582082c45c804f016e101c1808039082102de45d806700a2147403c816f040e080410588b902962ed204dc07900a205bc10080571176019c31e930f0a3a02f4320407980ae014445d8067254218f498785251c0901966a585ce80af014445d806700ca05bc02b92a1156e455c2e7859300e201e4073820301360504132904c80f322ec033805100ca015c95091570b9e164c55b816f052601c445c820d176a28bc0a18d170711015e028806502de22e4103820b058208041668cf50f822ed2028c8bb00ce22e445e810700f205a4434854f00ae207c02885cf014a1fb4a3483010dae0bc416182bf016e014c06389f706d6424c553808a816f1ed4466827480a3041c03c81691382210c05b88b9009e22ec3f2805102921024203845f0352102c34f86a713be3224632935118fe310c47581959c9e35da028c07902d21f9468e859b020e015c037886b108602dc45d8067007622e402788bd060211dc66c8aa91af618f432186a7032a031c48d8051293236720cac8bb00ce22f404581ff03c209141e9824a80af041c03c81691382210c05b88bb00ce00ec45c804f117a4a8412985931a3a1f943208071114621fc07193250db20c0402b8df317b22f545ef8187155505a603c81071176019c09d8195254207142e7869b0fce0f040b48f7c838b01e40838195264222ec0338d1d1625065640f8a9b0fd20cbc15f88cb115d04ee45d806724ba3dcc5659321028634042f340798276))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5428386308027245c01d801306720c04044833117b218c401d801306720c040448331117200446af8bd9009e22ec48a8be30cc22f5445e801b0f722f6c3328b93009a0f74283817317ba024416482170659004e48a88b900223ebc01d804f117a22ec48b887d1556004c07e8979011a3d5c0278faf10fa2aac72880fd01da03e40778979295602a402780cf043a006c13a870d043103e632c8c1f08da0fe2076c04f18ba311c6108c6117b219c4236845d0c3a2e7c52f80ef177a033e1ee80ec811b245445d8089011a033c62382bb08a2297a067c8bb21f22454044808d1172013c00888bd1f5e22ec43e8aab1ca21c344e38a5908a21942046c301002222f445c8faf009e22ec43e8aab1ca200ec78b80cf173a27ac3868a590245004e45e8915122e22e40088faf009e22ec43e8aab1ca2004c04480f9011a033e5248c5c811b2aac06789151ca2022418088bd01f211845588941155a3ae445c803b009e023442590670ee638a407d86610fe22e7c472839b0816150207dcaab13f6061c26140f9a37e238c878408d922a22f404640cf984219843328c1d07f62e62009c8bd122a245c45c80111f5e013c45d887d156225045568eb91552274c5558e511376234c01d80fb12f201545708c5918ba308463082bb17b22b9c38c870d109611b471683910a0e1d1c00982c5186a38a406785ab0d561a2202ac8bd117200447d7804f117621f4555803b01f625e402a846d29521c343308c250a0e307202ac8bd117200447d7804f117621f4555803b01f62ac44a08aa912f222e40088faf0076013c46380f900aa0dcc37b8ad480ab25e472889bb117200447d7803b117601540e98c2708ba03dc0e38c770a0e12ba0e9cde31ca21c6438b810701ee04ee830865681f322ec6df8507270d015602a839307222edc61386610e1a30741a08c2480ab344c31589d306ea0ddc0e980f901ee015461386610e1a344460e8c2506822eda02ac96500260b1402b80d306b20d6c206805518d61aac2d48689026a13c409d897680ab344402a40fb90fa2ac44a08aaf14722aac72889bb15520b0c07d861f18461e0c325845c81f72b8462c8c5d18423184573862708da38b422e8391109608940098107027625bc16280570c0a1aac6d68f5f036203ea162c42122750b0e5ec861f17b50aee2948c5c8573041c02b42b781ba015a10cc0fd15da1bac6268c2704322f0a13acc77184a2f0430e8bdc821b245445c803b009e31945ec8b9f072a246c610846d01e23b4c211810d182103c65708c65008e2f62064cc8918fe31cc5f3870d0c3e13ba04fc5071176131445c8011009e03c4064809e81e32ef45c886691771032637385b1186d027e283803b1172013c04f884b2851027e11088eb1556394472687531e861d5c459809f15c230d45cf839f070244941bc847d01e209d204fc2210a722e6c32785ac8007000c04f403180620322057c003006202ba15ac03109b50ac60188fc2808300c402042af80622992152c0310b5d0a8e00180310f110a8600180310ca50a6e001803109650a4e018800311010a360018e0c8507000c0188dd6849b000c018824c80c300c4030408580620212140c031000614020b1c03102c509d600180310a25011e0018031008d017e001803100bd09c601888fe843300c4001821884db00c422642638006387a125c0031fa90916018892e819f00c400180ce8487000c0188d40847b00c400189fc820b000c0188104840f00c4001931483cb000c0188fd2838f000c88041c5800600c489541ad80624aaa0cfc0030062176a0b6c0030062465a0b4c00320350566018800320f5051e01880031fad0506001903a801f000c007413b800624ca097c0031259044e0018930820f000c4954103800600c466540f5800600c44ad40dd8062000c4ab40b7800600c449c4083800600c4041409b806224da047c03112a5018e018806280f300c44a74067806233f202bc0311bf50156001892880a300c4001894c8073000c0188282802322ec03388b9117a00e4283805100ca01e42c2808f00aa026c00886a70c7a190428a80e7011601c47c3829703fe09c47744011917600e402b8079002222e4027803b00ce141c2c2805100ca023c04d88bd00aa13ec80880dd18ba316c5cf8bbd217a02dc03440dd917600e402b8079002222e4027803b00ce141c2c2805100ca023c04d8055202219945d18ba517221b84034922d016f210c09d8300802302dc008409b9b121ae202ac8bb00ce00e4028806500f2023c02b88b90f720f4c491805516224a844808f871d163b9c102869505860da44508cf50c76162a02ac8bb00ce00e403c88b900ae0144032808f1246013c45e85850a0e00ec31e86410a2a039c04580711f0e0a5c44392d312ba4af418087bd0816210c10b833900aa0e045558aa91ca239344e7837d07e2049434f86d900220e6c5cf8ba3174a1c343ac865504a9023e3638a6114260b8a03cc03100ae22ec033803900ca0144283803b1172013c45e80790136245436382e3011e030c77787bd28b6114c8ee8599129643b45558ab10d3e26ec72889410db217dc1bb837526f606b4121818128c248ca04dc0571172248c45d88bd1172019c01c850700ae01e404d87b9070640444a58e010062000c211803b1172013c23685070c5622ec06e8ae1173e) (q (ReplayFast.packedGroup 6 0x3b42c3411581ca3c04471810c821f01bc452410d87a24c02084c8df03ae338207ec6450a4a434207dc6cf1062147c54140f98db21b7471f8c7081db27bc08140d19d6e394c88240cf8a6e4d6a064c23121b902c636b8740815304543a0409f8f521f2a040c7151096174c4758aab1552393478c87510bae2c2a02ac1ed010100de04f8016804307ec087401181520154010814900221b1c8b0869e8023004400a8037124102a602a8b0d0b36094c9508299014a0b44881409f8932204a04ecc8f17c20e5c5fd403780aa008404e8489006d027624480550292166c129927b25420a64996408982c2235202ac14900aa1a7c363904d002a436424480111241015604481a9034e02c402a82528113024c1fe81a9016205248aa408194ea323a034cc9b1c2a31f202ac149080643642c98389027a01c201bc1491f91002e1f1843f088201a4005820d1406238447192c302f21cec383851b0295002e60b843f17ca01a40fe8bc9006e318c22188e108824b0c461800b0e760354292823a806f305c469805502de00dc6c2882b010101a6470816e80ab2ffc19883450492006c00a8c17193a078c034808908164b0c21c805506ae30b48f38c95136e4b743398d6705fe37d472188ec81130d1460b824900d20ab46514069952a20d441b88e100d20832040c8df022e050c34f4069840243dc203405597fe0cc41a282490036102c21c8c2d23ce3c12023c8031002015a01dcc6329061b6c00a8c70805b1a4434681690d5e01e200dcfb3179204a45ff40198406420a009c013003226c40098019117601a400888b9009e02243308c43007630bc6f48aab013a141c064401980d2022400d87a100220224009801b042622ec613808100d222e401d804f117a02745e983310cc2015460e88890a0e00646128bb703de0e4c3b785190bba0a3415984b68037020403488b9011200ec02788bd117611b46f48aab155239346bd802d013a011c3568df700362b245ef866117aa141c00c8bdd176211fc1524047813a22e4008803b009e2b945ed8df71fc6011a04ec08100260044054402d807622e402780691bd22aa46bd801300223ebc269922d248623646fb8425084e027445c8013011200445548d7b09a62364205830101fa274c5558a1d0102042c7d788bd0d161a2409285ab080620fc2568181013e04d44ba897712d2026c068802d1b4d027e008801309a603f45548069007622ec19e80f713da196407c8c4c81033d5c034866511720224009901100d200447d7803b009e22ec5d08b99174a2b0430f846d1bd21ab43308aa9216635ec4e985070d161a246cc8ba30aee1c344d08ee123f6471491688d9110a1fc4407833d084e1f9c02b89c112e2060409a40699172004c04480111f5e00ec02788bb15c2316462e8875184231942368de515522abc5588d7b147225046fb8bd9013e2e7c076839b036e3d7c7ab8677111212fc25d85fb186a0bfc15984270a0e1ecc62d88d50062203c3f889b300ce22bc50b88430c1201a4040409f8026319445c80110112308443a8faf009e00ec6f28aa91af637dc5ec809f015343c407287ea813f004c63288b90022022461088751f5e013c01d8de5155235ec6fb8bd907aa274c5558a1d18b222f445d80fd188e266c46a88d90d161a2418087f1081604942bb8403107e101c1b383650c8e12b406182c103ba06940cd94ab0c72247c6f384fd29aa1d341da4089917200440098faf1176022462c887518ca027c08580a91af6274c48d81b90d72033c07e8c4723ee3a8c344866d0fe2317c2bb8c3502a21f9ca6a87ad009a057a067c8b90022004c027808918ca3ebc45d8c5d013e042c48d81b9109623ac5578a39155a3ae45558e510d7202a46bd83db10ea316457084b10076141c0678c3517b21dcc303894706623dfc12d81d10e16202c158807d030a0e4c122409f8112027c5ec891b01db2e7c00988b911761ae433b8a5902b630d204fc089173e004c45c801110ea22ec1a2809f0ce2311c283810d0d7102a645c804f0022022445d8c5d1f5e2aa496b88ea813f143c044c013013e02241a288b9002200ec45d86611886246c3818aab0192141ca57409f91720044054809f0c3e013c01d808906623ebc33288c701da03ec1b980f70212127c48d81b882132aac55489791af6274c573871911aa23643448113085610a42d5807881f70224054809f01da187c01d83311172013c6cd830101f227b44c089791552260c54e912e81f3187c45c80111f5e013c07c8a1f15521d2c32b40f98c3e22e40088faf0076013c6bd89d311b21a2c20581252246100c555845f1ca2378c09d40ed8d5a027a05fc29700e102a633288b9009e22ec04f86ad017e187c00880131f5e2e943308c3b0a0e246c63b80a9100a491c5758af1108615dc3f38a9b15b637b451440bf9fde246c00988b9117602fc39081de817f22ec87c80891172013c008867b0026134c7d7884b1cf2106418089c7017e196426c409f80220274008855f0026004463988b9009e22ec635850718d214140e640898112004c45c891b079e027c330866518862eb405d80cf0211027e45c8013123603b4332809e81db52ac7ab80bb0211027e00988b9079e013c45d80cf1b322e9452c809e819f46fc29680e5194e4a62046c3b50fd1022648d801b9172004c45d8cff0cc2) (ReplayFast.packedGroup 6 0x18f4589804120e215d467885c100e203a4043876b18ba151c05584c8810f0c8c02683970662232452e8a87150a26e4675835b03c63b1413b8c21042e108c71692cf18c9017e5de878503de34c2020c64301862fcc1988397007a316c08585530ece01043db879d177a317415d822103de177428c8d49132e270c5258f5d04ba34445b58e59004e06442ef815080831d9c32180c30c7a2fcc1988397007a316c4638c61119229745438d7b13723c641ad81ef177a281c62c897b18ca3c043d28040807f09fc14c803f18bd010662e840b18c2231447b88fb121a30842068c0b0f1a100462f827f007f1fcc4228ee2807b148c83f864316261a9c061926b0f621ea45de8c6115a62a1c6bd89b900be223a008c8c7194a2bfc0858cb10aa6004404b8af7007a0a9c4448bbd18b600fc48c8c21275e2a1c4dc8abd1816242c5428d67150e274c4dc8a4118b607bc3c283ad18ce010440d88c318ba0aec84d8d0309fa22d431e897d0d4e238c024d12318b101066338a871372290462d81ef0f0a0eb462f8a1b1c721cb468187f109fa22d431e897d0d4e31647d788d0807f316c0f78785075a2b8463288c9150e2a345208d7b137224fc01f88c318ba0aec83e909b1a060cd419b8f7f050233e201fc42306be4214061872d09fa3fea01ecc6100222ef401e8c210766231c6588ca515fe025c57b8ad3150e26e46bd8049007e2b8404c8643162618f402086a718b6017c04382bd1e02391c06c801f0e82078c54a82cd1bfa101c605409998c200445de803d18420ecc4638cb1194a2bfc04b8af715a62a1c4dc8a41007e2b8427e85230a2a4ccc62d804109c22af4815864118ca302c3f894331a5e3c0204bd1bf1f6e142407290ef05f62b0c321817d03fe147c038403d918e329457f8cb1012e00f457b4097812e316c463804918c2004401f8bbd194a0eb40f7906f150e29044dc80990d4e190431e80c309fa46f204ccbbd075a41bc5438a411d52317c4dc81ef068a12c4570809909fa426c396873118ba22cc4038805117e031c1384099868a190c58980c306b60d7c78a840b151212149748f3d18ca116c00f80bc812f231c57f83c5009231840088bbd194a32c4291907f0a12190c58986a715ee030c1d68ad3150e35ec4dc805f010e0af47808e4701b2007c3a08a1103c63c541ad40879af61a9c2918c651d46317c066810f0e8207d4106405f9b0a43d42228c6480933184008803f177a231c6528aff1962040402f83c50376123c0908deb071a012457b8217075a2b4c546893f04be097417f81e303de137462d8523137e41fa02fc01118c2231c6528aff1962308402f852325fe41fc62e864316261a9c0728af7253a2a1c6bd89b9010e37dc632408781ca3c046c28e470e82078c6fe8c0b0932500a02fcc21118e2bfc0808c61002200fc5de8ca515c232c462d804100be2bdc8df8fb70b3a37ac877817511c6116202fc087150e26e452084e11d522af46328c5f181612643208f851e0101060438a8d127e2a1c4dc8a410766231c57f810b1962154c65280c301ca2bdc27081ef157a107c1ad835f1166108402088071c7100466588553118e2bfc65283c9009a017c3db87a50f62318462e8c5b002206042688101196a048408f8217046206ec07280d918422bdc26f83a91aca3b94426884f022e14fa008c15d118e3294321815d1962017c3d88c5b0f6e31843d282bb18ba1d9c0ad801118b209244638ca515c2154c57f866f01ca2bdc04b84b10132319443a880512f615345448cc9153a2a7c0f881e9069225e475c82d902d2189431389af020e0c444f88e68813301341e4863d0d9e3c040bc8099099105e66308c5915c2154c26f801f030a284478a817918be069c5208f19171e3b746a18b0b0c4e07a476881a9801e27e20d3c845149629bc73988910a6217ec595409781ca030c62d8c6118b201345708553184207041d4929d0a062a1c5468a411af626e44e98f191d72293c06f897b22e6319431e86cf1e02025ca4984df030a3b7416c85d1030e317c0bcc82902f1061e4228b0b1dc640c4449829b1da1061663087f10fe6317c0bccad70ada151493382f5002d025e1e4823103f2025c0f0415d9962017c3db8c610f62316c0ad8011118e2bfc02683c9194a13f428f851500e205e407280d915ee08c40fc827302ba0afc1658c21092e0ea48c28c5e82f30f2408f90fd0132524a02fc15b118e329457f8cb100be05ca0adc8c715fe32c465280e32112056a0b9c04d0792019400b8235019201c428f85750b8218f202fc8c715fe32c402683c9194a134408088c3196a048408f8c5d24d6085c11881bb01ca316c06c8c2115ee14541d4915f0ae100464638aff196201341e48ca52222281c02f80650022005c0b7c1010a05019602683c900ca01c46788515019208c4a498c0e819309e4163827a80cb147c305857480bf08d413d831700ca01c2008c8c71962281c6528aff222201341e48011002e0c740e040119962231c57f83c9009a00546338ca522222b8400881010376302c08f8c2104ce032423380c315ee3c5463283a900bd057e7d382650bee067409040c9809a0f2436382e308b61f44492851f0a2a369403880d9019223920adc3c90fc105464a480f4827b49f4476413b81ea26441144129873e3442091c44b2265045e4ff80f481db))) (q (q (ReplayFast.packedGroup 6 0x2304009890b193607b43f881fb002a3ea4911811d1e922a7476a8c7d103a2ffc1988be5234e05940e0c8bf190d05960098c630cca2eac0e0876f1792059465241c1802612c46a181e3038232920fdc0130022526a0fcc5770d1906fe0df91be83eb004c8a68bff0b3e30b20f6c0110026078457d8ca483c3004c2fe41df8026005408e8c630c3e00ec64d8fa90d1107761e487b7009a057a0edc1611e91075e0098ca483a70cdc0bb40758fd201d43f341d18026249a0e6c01315f2305c6478133025a05da0e3c0130383059495d41bf997a17140b28e93235e469c94641b983ca00b20d5c0292489069e00a811c805b00b4355868c83432aac1508e2e8337077418c41998662092a0c8c8e31e020a64202418b92e2015a0c2cf8300e106060d884710975002e0c0804f0dba047400986d90016239417e869e830324344848c2c82f30c0460b404f809e32720bbc5830afe0ae2075cf0101d505d6424830682e7191412b85250e7229820b7c0671d35003611481cf001a381a0b2c0e527dd0576472840105323c020adc3370225012e302804a823710cc1b583670796083a075c0eb023501d614f829900ea005c2c690cf02c905662438a80828b203c03340998776123426e81bf033202441c688c30131049e6718126809301248df4137808204dc0b940658f6e019209bc1bb02dd048e395834f11ad04862358102823f224c3168244823b004c853411b8c7a190428f8b0700e1045e19385b704d1043e585814f0b06061a07fc18b076d03ce0098c8680cb01940c1801681e3229c26e40e9866e04d206cc6bd120d03463fa81d0819b1b746b389b511de0ba474a868b031a0a0a05ec145080502b62ea80dd0d8502ae2638fde8133076c1204097879a4292043c917270501ee8a3844a80bf132c08e404181c6010202cc2c11e01003e4598335066e1cb400789ac80830f5c1c340118cc6004201fc24705e221ac3f4403d81c605dc3f04035809a0f4405d8041237d00464638aff194a32c4008803515ee46fc03d80e50c861a9c61084fd0a46147c28a8c5b007a31940248bbd275e00fc54381e31af636440794049809a0f44020cd2104cd00fe62d8bf318420e741248785015a2a1c5208d7b0e5a1cc44cd82bb14361fc460588bf234e3d646c883b5034100f662d80e50c8613f48df90e305c63c041b593ef0a5e078c1608bbd275e1e145438a410e5a103c50d403597e60d141988397007a316c01a8bbd00be1e140f780c30f4600fc63282e3008219040438f010da2286c6708d2f1816031c20692cc807f042c5f98331072e00f401a8bbd18b6017c02c80ad150a359c54389d314821e140f787a30816030c09b8955084600fc6058c5f1842318443289130c82021c7b98c670d4e4a84458804880b3316c62e82bb0442026201fc785100a40ac27e863f151100d60208bf306620e5c01e8c5b015601646308cbf150e29043be84fd009a042c01f8641006a317415d92a50e5a026440281e3042e3194780809707ae33da055c0c3007d01663db84fd17e60cc41cb803d18b6042c02c8c5d05761dac4648a8714821cb40f1803f0c820d543538099042e10b41918f0113b6319204cc3970ed623245428ceb151a293c19887551aca0dd45b58f7b0bbe0644382896d01e9016632080358d4e147c5f9805900e23c040bb8c650fc200d41eb80ef18423b4c45f8c6680b31e94026851517e60cc41cb803d18b60d14035805901920f5c610809718c20c8c13b81e3059e0b040fc92970132210c436887118ce4924236811b11da066c0cb8aab080a26ec6fe8c0a813322bc2b08764812f30845f98397197e2a145488ceb1282026401a80ef2636117470d845f012d0266610806b035607040cd81971bfe025e86c8c0a80b314541988397007a316c10b8233012e318465f8a8519d6016204bc23704661e9402680bd002e492408d81970181021e97588c8807f145428f84fd17e60cc41cb803d18b6025c01f8c5d013231843be9185197e021c52e8c5f150e2a140388a41137233ac8de81e3015618ec0668217046601665b580ef23c6016461088bf220a319a066c04d04f210b41eb82cb1842461c2068c65181650cc69740ab8816190401780d918ca08cc20c94ad181502665f9803f18ba0cc41cb803d012e013428a851f010e01c404c86410156036204cc51f17e60cc41cb808700e20c8c01f8c5d007a025c0268515013220cca198c591232308406685610662242c63380d1042e03fa066c8af0ebe15ca05ec54917d50266353832306620d14632810f002a319c07883611842102c20c822d1d8a302c11987d4810f038c32086a70da205dc63287e106c2108c04c403f86620e5c01e80970a3e316c3b5803f010e01c407186410da205dc63287e1230e02661eb8c20807f0cc41cb803d18b61dac3868745012e013428f84fd15c2318427a80930b9a232452e8a87150a102c52089b91e32340c67592a9254a078c3f88807100a319447286d10c763c048f1803f01de0abc033809b06ee05644eb8207085d025e28f84fd18b60e5c1988ae1118e1d9c3db87a5140e318462e82bb18b2330452e8a87081629046bd89b91e32340c95492a512f645cc0f187f1100e31944728f01007e01e40b489ec807f108420b8c21181600fc091404197e60cc41cb803d18b6190c061805f009a) (ReplayFast.packedGroup 6 0x26c047840b03f625ac4d3828b00120cd40e4835706ba0e9c069412d84661b744758aa913a6160403f817904821a24346812d0c4e06d409a412d8466160436e88eb1b5a2aa42ff89d31e32081c34687dd024a09fc16592c3080d04ae07d81fd007205e418b804f0dba08ec390828304661ffc3fe87f30fe204b40798f3f156225040c08241025606d40d882b682571b7479f8aa913a62aac72682411b5a09d40b78609142a04ac06e42758eda15646db41818476090435386af11ca371c0478067081607ec4d9810308e206c40c084bd03ee0c4a096c721050600e40bc8317009e08cc3ff87fd0fe61c3c3f88275025a073411d81b5009e1b744798aab15522abc5588ed513a628e44a0870b05fe020c05b89b3143218242a9855b0aba169439681e3050e07ec21081ef0d6d0bfe02786dd025704ac0dc868a825b1fc413a86dd0476090404780671366040c23881b111e62aac5578ab11daa28e44a081050e1619dc2ad855d03da1cb40f1812d050f10fc5c5412d847607ec09681ef181109d636e823b04821a9c35788e51b8e019c205810308e206c4479812d1c6903ee11987c7062e013c42e801310b61c8414181fd007205e43ff87fd0fe603ec0e6c8c304f103ee02786dd0fe223bc5558aa9155e2ac44dd89d31472250407d8dc70d4e1a240dcc61f040103ee36e823b048207ec09682c501f6019c526840b11ca19dc3538104825b07ec461827481f71b7400082c500ce01e40818169030238643444039862e013c11d8319062e013c11d846707c61b74390828304661ffc3fe870f04821fc44e789d3025a00e43e78323039a1a9c34288e508160fca01cc317009e08ec23386dd048208cc3fe87ff025a23cc5558f1913a6273c1f1872105060c5438787f10fba0c7c14382890d4e1abc0dc802d11ca019c26f813107da0f9c081803906361734871820705fe03ea096c9d3139e1b7442d885d0f921f1c09686af00ce040c0988691116a0fda0e6c68b039a48e2191c8b50d0e0fda18fc7dd0d120a2431281b8825b216c42e87c70d1a04c409682b6863b274c4e78d59025a495a18dc7fd0ffe01e4033870f07de0fc43e78287051204c40f28169020613fc29984f28073013c11d817908ce1ffc3fe870f048207ec19980390636273c1f794050f921a0c91c431b809e08ec18c81788073119c01c8319955235ca01cc333139e274c1f7940500720a2431281e4862f1c8418a890b050507360bc833f03990c5611982190fe606da184c2330fea086216bc6ab05ad0c1e39d87410f622a5216bc6af048501767398dd91496393452089d31e3229c439587d71a6a053c81888930b063b440e4805c8147028c10e83990489018653e8e4f093d00ae015889880bb0b5c030405b80ba016a000c3350001059645a816480eb354c03a43058cfa1b52180c67d0da5007633e801c803f19f400f42ff8cfa168208ec6a302390bf634d811c85f71a7c08e414b8296047217ac6c502390bce364811c85df1b3408e42ed8d2e04720a1c143023905260a4811c85d71b1c08e42e38d96047214dc5990239058e2cd811c81a3164c08e40af8ee62224469884501a2069c109402b805602ba030c2ab0535016e02d8060800300040b14293a3160a4a08cc7a5023108f6755823c822f1edc08b40b38f5602ca0b9c9fb02e501ce552807285c310fc51240458f4a011216ec06f22610b4e3d891fc85a30f2c37941838f6e060a01ac03503ad0b2e3678d9e858f20947b342c3a0660832137c26f036d0afe1c581fc857b4fec02742bba11a091215ccbe7041a0ea461742b5a84e08640798233036e3cfc1c28d34808737cc0218aa88027004c672409d80260272159c01308e9006e009801a82d7004c0b5403b802600ea07cc01301f101a600980688473004c11c42b180260ad210ac013042901de0098076855f004c75e42ad80264cf2150c01314790536009814c852f004c251428d80260bb20b3c01302cd0a0e00991ea8503004c184427b80261f6a13cc01323cd09de009861084eb004c884427180262c9a133c0132831097e009911e84bb004c95d425b8026389212bc0132705094e009933a83ef004c0fb424b80262bda123c01315fd09160098bc88483004c57c423b802630b211ac013124908ce0098c8e843b004c5ff421980263252109c0131239083e0098920841b004c64d420780263102100c01318c507f60098c5283f7004c5f241ed80262eaa0e3c013118906de0098c7c831f004c654418b8026264c00ac013002a32920b2c6890d1e063c91f40158026242c0fd81ed002a05940c58011193631f45e48be51f521304272418b802609240b28015023a07b448581fb117e12c44448011193631f43088fa911b22a8c4a0818a82cb07b448581fb02ca219c0db803580262bfc01a9382836f004c00a84b10022326c7d48aff036e102c46c8a97136a43cc0ef41b7983202340e3418b9182004c258861111b22a744dd8be5190e1c3457c8bff08ea0cc4737897903d207c40db8169036a25ca09ac18b0269059645f8015023a07b448587f102ca23040088013193631f46438fa918c608e438681c18c3e488a0b2c011002607b463e81fd02ca1c340e041fd802a047430f8eea836f004c5ff86250c4e186445a8af9096218445f28475098242ac12581e903e206dc0b4897282cb)) (q (ReplayFast.packedGroup 6 0x36c48e180f506e227fc28886568407171c2ba4123948235ec09140f1907606f421b80f080173fe4475800b02f100f6077824b072e0784077824b072e006c3d8926b007a0afa023c047040e074e3d8926b03ad072614d87e68363034417e419590864a0a096c22d0f6e0c9c17c811110de011204ac7b7064e02543068b23022103be008821c813f050c08e409184660864106803b1ec101de12c8206805b0494203401988fa0372003c39503d9000611987f1000206dc003804f005a03cc38a801906120864106884503ae243411d8047040e230410e8523043203cc128874100ee09140f18cee808f154c12b40198032001c489804e803308cc01680f30e2a001c02781a7003200040db87f10476075c485820d0d5a080401d861f12c6260454b898313362364330868b02f2102c10381250122027a016c007117e013a003c00703ad003648c820c800f00040db82330fe20654016820d061200340bc804700263abc103820101e61c5445588f915521dec0148245000e07ea023c179041a3a94023826903f600a4554820115b20306461821c808f40d40bc88e7008e080c06340478f26066c752817911ce08040638acf1a12022c8688f9d265e46dc1c781ed0f760872006c02d041a0c240ca8001036e00643f8800d0f26066c75292c725fe08cc1208201118608740238615064e02cc77981fb0a9604fc58381a108060304728845f091203bc21d8d2a808f4bfc75287930336230c9639035008e1224243823f1a56133c2a540478f2640d47b8819b2806100c09f8ace801b00b41068309032a00040db801904661fc407980130362080401d88ab15563944006852d0c2a04b40f68245008e04ac10e404784421a82006c8ab15523c646bd8aab1c9a1fd412081fb1efe3f74023826d131a28141318a0f0392205c38a8e231e860d0c111800c839322ac5558e4d043619246d041b181e6360455481b9171d066e28e873a805b065400081b7046600643f8802d0872239417586dd00f603cc0dc8fdc80f74bfc12b402d805a065400081b70fe201ec472402d82f2065400081b70466006478089fb03f61fc401680f303364574122419b8f32454a016c2eb0dba3c0415489fb03f61a9c120871510aa246410c87f71c822aa44e789d31e320c7c4f687cf0b0200b41918417028d065600081b711ce1fc411a8eaf03c103ee2d180fb2079060610380fda5fe03ca00fc2ef003d01f60a5811c803303f446081e100fa07f400c8001036e1fc475782348203198410340fd80fa07f400c8001036e1fc410e8239066207ec170820d06123abc8f7820e81f709fc961840081af0cc4039c8c10439006606b80191e5a08e200cc135000206dc3f880fd043a0cc40fd908308660f3400c897f041201b4080890d11ca01cc07d8090820303f410e833103f600040db8135079a25fc06b81fd041a0c2441680d281fb3cb406bc0d7000206dc09a810102f208e419983c503f643bc07280fc8203035c3f8810127ca0832080c001036e1fc40c040d7826a00040db87f101ae0bac17a81950a5a07ec0808331043906560bc823925360ccc0fd40d7826a00040db80d702f208e419983c50a1207ea06bc135000206dc3f8852d03f60cc410e80d7142208340c0c30902e33abc12b40d7826a14b40fd8331043a00ec10086a7116a08cc092868b13a62aa406b890d009e45bc48c821881af05c409286a7000206dc10688c1060a0c240278ea501ad04d60f68665040104b617a82f300e2082c8a882951b222b4404540d78026035a095c3bb1f3a451c0674101890a0bd417992c728f601c420082c1052a2b440a540d7916a1b7468c88ea803f0b8c038401d803e007406b4091880e20fc0cd40738122066c03940fb803e0b8a074c6170401000603e800081a719b4103407d8c56075a01ec65904010006390831505062464000402d93a63c6401686870d060c7a016c9d3139e0fd43e7828900590006390828303fa0c5c3f8800105d600f402cc64100ca016431e406585fa4eb408e4059a042352ca6182fa807b0bac472840b009e371c96182010076367c10380370c82013c06188c304f235e401cc1fb043a0acc8f84037846603cc00981951155002611982011156230c07940018e420a0c0fe8233062e0c543ff87fd0fe200e407d8009007a04ac16a8017009e1b7411d846f11e62aa44e981fd01d22ac44a08f19155626ec0bc82330e1e07b4000812d1b8e10fc5c58f01058201ca000c1ed05aa005c0bc823b03fa08cc1208281026a04040fd8001071e07dc1c68245040208c430f8e6d006d00f602786dd047611bc4798aa913a62ac44a08f19155639344dd817903fa1c3c1208093025607b402c813503f600041c781f7048a230c079807d040e0194221803d11c901f66bb8200800326ec3878001058a026c03c897702d2034c03e4135887e306202cc1ed03fa013c323812d1b8e10fc5c58059236504b610e86dd047609040fd82b3195a0004162816900f104ae085824681d3013c36e846f11e62aa478c89d3155605e411982410d4e1abc6e3809b00f207ec4bb86af0e1e01f434089f301a7074c4bc407d80fa1f741428169005a03a44bc400981f61c8414181fd007205e418b804f0dba08ec11987ff0ffa1c3c12087f1025616044758aab155226ec78c87dd025a1a9c35788e51b8e) (ReplayFast.packedGroup 6 0x86401380a9036e087411d8235021a46fc78086d111c60454122816b061e2e2c45f81e3058203cc386819509d1043607f810b89f208d207fc027043a08ec485804f026a03948df86a705d63c0436888e3022a3adc36e824515562aa472889d301fe05e413d886525060b0412e40ff85320b743df812503f24a8a013c1a3009e242c10c8001046602a40db821d047603fc0968f01089e091c08580e5021a09140b5830f03c2154c5c5864303c613f43988a47148226744a08a6f04c2380c76f8175004e18040a841a3843a08ec23680a9055e068c35382eb1e023adc36e8aa913a60804332861f238a07b4345823901ca049416e41a3840219948df81ec822323941f48da4815327ec0b982e101ce361453088e50a4a02a207fc11101fe0b2c2d241219b4a08d2088c0ff0d9e46fa07fc12102220e3c8718c1906ce0d940738071040a03fa090c23b022207840908245076207b417b80e518320b348718f0107bd048608881211e0204b68df82468243113c687411183ea46bc051410d889e0432051c0a3197208ea07cc0131aee03ca077c469024102ae2668241036e08cc00080f3108a017204ec8b507d61a2a036cd81009d008e07789190d9e01b404e8233005e243426b8439009e080412d81791186008c10e80ab187e095a077c44926d90276367809d1b3e081a06ac219009e3c1c55589790662030204ec91904321b3c2a9863d121a13f42dc8525009e03e40db814d0b79024e486804e808b145493f403f85360bf2019c07519b5006e0a181911f1e052a006c84304320154425809501e5001e159801b01de001c0198011048207ec1988093064e080400681a7057a04b433081d704ae0a9c02287b7045a044413780f3045e2464106803f013a000406a88aa825b004401d800d034e0af404980ef03f60cc4019800700360acc12b88b1008a04b411680f305e23f743f4823282f727243f3400d8566024c008800d00360acc0498327002200cc003817b04ae01143db822d022203cc1178715007e08ca0bdc0110566006c0038033012605ec079804504ad05ee049817b03ae0a9c12b417b8e8a00440fd80ef0662080430f897915562a740d182b30036001c0498913057a0c9c120838f04de095c02687b7022209f47ad82d503c60aa40d08f7f1d563a540bd41a38022080415980ef03f6024c48982bd0dce010a0c8c1630fcd04f623e8861044e04f20bdc08f00f2019c4d38103051e3de45558aa912f205a408cc22503b102e6014924c81270acc0088093009e3d1c12b801b03960044049804f034e008c05c40d584122aa2049c02311ce084a011c2b30066035422588e50346001c00d8257009a0acc1c780931e020c8401182c103921e9476240238566006c0038257012601040d1826f01aa00441c780230376046438682af25062a3c079411980220acc049890d057a0bac36e86a70346086407781fb0662080430f91c512f2070c12a845f145605e4736819080473c04225804d04d6008c0d291c081270acc48682bd057e0acc06a801b000e095c1c7817b0566006c06a82ef00e20c8447381a30896001c0198257009a004410c838f040200ec30b81c3012608540e48caf0381024e02687a50e3a024c00b81191d8d05ee18081bd02f5068e15980d50896006c003803304ae0e3c1698071037a23940bdc17b0fc10356037806d04ae006c0d187a501a9070e077801103f60cc404e82af1f8a39020d1c011007600440d182b30036095c01981c30f622434100820304a60852101c6171b3e07f20e4c2f12045070e037806d04ae035606a82b3034601bc00d80070066095c026838f1eb6135447241a38d9e075a076c09301a249dc08e82fd034603b20e0c299014a0564176932c83730a6c0ac40bd82d240b40894095a2e2354c3f3829b02c603440ac8017258e02f2049c877039101160228093012900f60e082008067001c019803d071e006c159832704ae01343db8f5b059e09f2003c0ef0386001c0fd40ed802e0a747f040338066095a074c6e70c3e1f14106821911aa491c9118aeb152e210c42988510e2215dc6b38adb0dde168c0764033856600cc4868011007a00cc0d380b981de07ec198821904de08344bd8a97034e080430f8963117e1c340794033857a004410c81fb007a09bc3f880ef00360acc1c780330172080c04e805509520abc10581b9009a1fc407481fd05d6367c31e807109fa0c841678e1304fa09cc51f87a5042e351c6d980f284170cc44f6896312be38ec5378aa9147e222c4498e4119b21cac75387d90a4e3dd40f4824c84070acc00d80ef007a09bc00882bd040600ca0afc70d10963f6a05cc2b3003603bc01e826f00220af40198219071e1d9c0af801b007a00ec10082bd01de07ec19882b3017227b4157820399c201040eb415f8402013430b861f03fa0bac020863d19c2057c6e182fc81732aa4720823319c2196402081fc806701342a981fb0662086412087f1071e083441c82710f4a080401d80b904122aa44758ad91b62210c0bc845f1f4600cc13e83211082170c10142099d9629046bd89ed0dfe235c7558f7f0c42018c1a789f901ef142c39740b9807608042828553066209041c788b10e221c4c1048d7b04561bfc46a88d71d563dfc03c86a706a2044c0af82fb01ee049405c42099162287c55486ed1ef2)))) (q (q (ReplayFast.packedGroup 6 0x208400f86dd0402187c011825a8017005c008804f03ae000c122800f043a009c25880010466054410c8055005a390400586dd05d500b65558aad1c9a3ae48dc8edb0301005e008804f03ae003c0018027002e096c100803b0872027c30f802319c220a446f824704ae03ac03580e3037a3cf498d805e8047027c013843911ca04843538f011552037c0524017802207ec0018245036e07bc027800104660abc0a8821902d638f47838200801f009c48c8017001e03fc7964017804e243400882010022013c0118233000201540078003048a08640138cd31e0e081c55489d31e32096c5088017024a042c6e5827f0d523b8c07e81fc80470044001825b002208040078821004e10e42428f8511ca3c040aa400f804e243400780270892075c9b68246801f0044100801103f6013c0db8003048a0864007875d0465003e02680110006096c0eb80270872121479e816c8007009c48c81d70006004410081cb0201000e00880270126004400182330002075c31581b7004603cc0c78201001e1b9c1198001043203cc42588e7036e1c340c7824100da198496c82b500ba16f40408f5515522ab40e782df055614ec4e98f191d72061a007c62b0022080410c803b0cc23c1c2de8081155234ec0a4400383ae004410c802301e6212c473818f036e090412480270962013401d800311d62aac5568ed51c9a3ae4053800f0fe2338416c81530e1a016c08f8728801f0bac01388e508960344055851f0b9617a4a6a40038022075c0db8023031e01342a9821901e6212c001870d0402187c24f82c900c22aac5548aad042e14f429d8ed513a63ae481889ed0402187c013803b0786003c0fd84491a1e3e74086400f8c5609040138333001e02140bc81e3141210e42429019005a00e447240038022000c0a0804e8007004410c802301e600bc1198845000208740c781b7040209041248027096200ec78392d9027a3d5415a8aab044a0aac72683110f8626ac4d7826300063f72017c011004e024c00881b70046013410e80f30402086401381d70076091c05d804103f60cc404382eb013e02a401740878c3e057a026c087004d008e0088027012600440db82570192000411982af03ae1e941008219004e3c1c5558ed5048e0f5c026802300822c5c03884fd06423d0439740c984ae1e94008802703ae091c1eb804d00460104670807115ae03243b1857282b708040aac65903f9054648c802682933c642934141921a009a09cc3cd1e6900be225802e803f0bac013813921a6112c29280d10b11005e0138a110216050c0a48d8504a6007c1768291052a005c0a585451f1903fe4fd8027089203fc47241399042009c1288086821b3c04017410b804e121457e409f85d6027a01fc03f05f6052400b409f804e10e4472802f013e0a6c3f1815915f90426311812e81bf15dc5b140c3827217da013c02703ad02ae17181b080e71ba42eb868880731f146708d070806049409f918d0d21009e0138039002208ec061890b01be148c05592ff01e608640008233039609142c78a711c9a46e403940dfa3de030e01c82570a6a08d2055c821060e353a042c33502b500e601c890b002206dc06180f30e1a009c01c824b047602ac0bc840d0666069c120818f0432080401d861f13da26044bc895f149629bc4c189d1148a356408480df010a118c173884f1ae2099c29d903103c90216386861f13da292c042410982621192042c1410212201c042806701ba0a8c29e8db682131c344c0898313da29bc5258e3b0ba2226416b82430b4e1a2207dc1b50fa502ae01c890b004e092c31582570aa6004411d8201048e030c055810d11c63c0414c810902ba32bc24e40c3917e00e2055c1b701e61c340c781a70c3e08641208001046602ac422853d0a76030c5c7895f12f238ec5258a6f148a222c16c8a2b051a0c345af8186818708cc10c80f3108a4bf4000870d04820cc419a8337043a041c097849b13e2263c0618a4b14de0a340ba82288187290478c8e1301f6142a02cc8071c4100e60aa8027002207ec11d810b02f210342338333036e090412b862b007608040638e171fda2aac55481ed1376273c13381250072471418e81330e1a1c440798199018100e601381fb047605e420682eb00b2047417d8641053617dc13280c3033a140c01c404582c60112085c10b02a90486477845f02b9042e0088257040200ec09081510c3e05cc55489d3021600b63538f0111c61a2c14c802c82e723bc59b845f02db3e140754121802200ec10081b7004e07ec11d83e304ae000411982af02422aac55489d31e3205cc30f89f312f20cdc0ca846f08e205b42c18581056105b60b6885b0fad065601381fb02422aac119820102e6187c4bc8337007608ec656821d13e62ac44a08aa91e323b54000824107c6154c31588c300261f643eb85830226041c4d189f11a7a3b44397834b069212e20b9c2eb0217042c123412180760482085cd9f0c824b0c071810a82a30bac11a881b11ca0454961412d8c8218f468e8064824323ac47781cd00250456068811d0037006c0a489c08223191468e811c821b367c08492c480d700bc579806b01d502a6367805901521902085c12111c9009e008802681ff145c0b9402781fe009c780844f1832091a07fd1bf021616942a8811081530344032402781fe) (q (ReplayFast.packedGroup 6 0x1c2013c94300ad007e6de882d1076050ca3d40198f5620642da8ef303361494059813f28f500367b981848007000c0068019117e063a00cc00d007200440eb81b703f6000c0068219003222fc0794019812620140d3897b153a007c54b89b5153e222c75c8ed5048218ac16c8d931dba07a400c8233015e043a00cc093034e25ec54e8ed51b2607a47268a9f1d7220142e885431dba0b6438684b1152e26d435682410c561f1400c82010152187c6e58ed109c625e405a81a88033181c02c84ff0055003600880930006069c35681fb036e09040eb862b1112005400082af01ae02249118aa30c4e18944a08913047609dc89684b703de07c40f48169020e26bc4b280fb05b5000e001802e80130134005809f21b2100c038817d007e04740b1829b0185000e008804f03f606dc049824103ae18ac01d82010032002410c809502d60534402877f008605e4461821d0662003411982af00063c1c06a81a10d7a1afc55486211daa35ec03486ff00c6015c4fc802d01ed003604a88c3043a024c0db8219100a080401d804f01c6009c022800d155235ec46b88d508161a9c01f89d50bee2a3c14d8d3700f9003647788eb166e117c0064027812606dc10c88050d5a032a006c8431e36003402287e3161201f2007c6ff1d563dfc033400980320044100803b009e07ec0db80930482075c31580270e8a01b40bc800f00be08cc157800915562aa44dd8d7b00d21bfc7558f7f0136015c4b5802d1186087419889ed00a20d6a004c01103ae024c027803b040207ec00c80270e8a01b40bc800f00be0abc11981b7048218ac17488eb10b6002454e89bb1186087419886ef12f2037c07a86210c46259408981e922e60d5c21580518cca400a004c04f007623ac0eb809304021d14036817903f6003c02f82330482014437780090439009e100803b009e06dc04982410c5603cc386876d004e00041198013115648dc5558aa90d7a1afc76a8d7b1e3201a437f8d3300ae018c01689f91c61009e03081790ede09143b6870d0ece080401d804f0126090431580cd1022203c393805b15562aa44dd8e511af63dfc04d896b004e087419889ed06b6187c8018f1f00a9009e013820680b712c4477845f00b601547bf842b0d7e187c54b8083096d01863b782450eda081c3b3804f012602e410e8027826e091a00cc01b0022080401d804f03f606dc049824103ae01843a2806d02f2003c02f8233055e006454e8a971daa359c8ec82e911d607a442d88c3043a0cc43778963020618840844019836e07ec04981d704021d14007805f0466331c157824100d23aac7bf805700322aac5548ed523b207a40134019812606dc75581fb03ae08043a2800f00be08cc66382411efe015c00c80c080bf22243e2805f152e359c477845f00aa1ab430f8090801f024c3f88001001e2194356861f00ea1f9c2bb868913a6260c5548aa111de236422f840b080501b602781fb0087024c02180c080c307ec04982410c5603cc386806107c601b40668233002622ac5548d7b011d03361f184b100be2a5c6b388ef08be0154356861f2446020e19880cc80bf23547a486a700bd01b61f1870d0962024c120800100da2a5c6b388ef08be016c02a86bf0c3e05fc066406d8126203c40887fb00020f8c38682411efe015c4cf806d043a0cc409e828f01062aac554897904c607a408c40839d2a1bbc06e406d9efe01ac407881107c62224315805d0d5a198403688d880b71fec1f1888909620154330805a80c307ec049817900c21fec42a808281c708dc43c8487053e442a06fc1c523d2037200ccf7900a223ac47686e3003102e601489c301721d24760407f80fe06bc0b7870a80b701ac36e86ad101e204474a82e902de016c0818a3101bd020651a8aab1d2a0ba404040df83121c2a048c9b5033e0634345400380060242065c00301d103260018304818b000c15c40ab8006062a054c00303bd0016001800480d3000c03440a780062b7a052c0030541027e00186fa812b000c138409380060832047c193198e1c347558ee11efe1a9c0478067134e021c36c86e30dca0bf408185771ede34cc172912714b5021e79f92d9155242ec9dc40838e1a0ccc0148419017229fc5258aa911ba298c7118b5b221e07a409d405b8dba359c47789b5101e2044356806300d628340818f79031a016c066406d813625dc03c86dd0e1a01b45198a4b1552298c5ad808191de05bc108810280db27d43868a4100da2b9c4f6850b13ba05a2036c9d3137229040b2834d06963b448de406180061c340fd820d048205e419980290832292c5548a6316b6443c07a8083020625a44d3806100da235c0b388dd153a2a5c8228979139a437c0ab900280db1064199881100d63dfc35f8a9706c212dc4e681571d750186001820d03f605e420c824100c201ac46b816711ba2a7406281f11daa0a4a035c8110289018620c83330d7e032c1b0405f801601540dc811c80bb0134005947a80b7189435685870d1901560058b03009b0bd440e811480831ab4066403980060742017c003041d003e3f8800f02c100b60f48723004f0d2c13189ec8047000c161401f885207c484a401b8006084a00bc8c3000d003e43280948017050c7c3801a800700440eb8027000611249b681348007009c48681d70022000c02780170016) (ReplayFast.packedGroup 6 0x11c42180330005011e69488ea8067008c36e87f11f0e207c115805915522cdc04c402180a2008402389c1091202440cb805c802f0044006804f0dba005c0fe86191e5a085200bc01102f2013c00680f3111200d41228033043a08e400b81ed00da01dc03385c5019100ce0088023048a05e402786dd0d5a03cc0db870d006607b404582010816187c6b08a9d152e25e46b389b5013a36c2019c0110046026c0db876f02f21b74356870d00ae064c4758e791022203c5558aa90816107476a8e4d13a6024c03c821f1ab61d440f1816900e6426c2ab803280af004401181790dba1ab442f886100ae19dc01940578022008c04d886110be06dc3b786dd0d5a1c347a4822b153a2a5c5548ed5136a443c4778d43013a020c07a40338022008c04d81b71022203c0198aa9155e35ec51c880d00fe01aa019c0230136203c408910f11de02b411e8147154206cc384400f8022008c0278233002648da006c01102b6003c050800d001d009603d8051090a4ba4019809e801f004407981b70e1a013c0bc800f043a08e402d81fd2956154c03782450ede08840308aab1552196472689791af639643aa861b00ae217c012406f810a3d5a02bc011004606dc755805680c3008c008809b036e1c340f5813d08ee443c74a88ef01ba02dc5008057153a39344bc81ad09d636d202bc0110046026c0db84ed1cc6015a02dc011001e08e410e8179009e03cc01a8245002e02040f640178022008c04d81b70ede04f41108477073e04a41c089c31ca2217c5208d7b155641f4755880d221e0ada007cf2d0022013c079800f002206dc122876f00b60184052820100fa08cc7c3801700de01d403883b5064a32bc04b401785ea005a03ec02300fa0c0a052c04100ee0bd4037409b80220902041c1e702d2258a023cf730006026402c8f86801b0084041804680073dcc0018d5302b2026402c800c807f026c01f40a1813e071a035c06b0205027e028871b076a024a041c2f5013d00ce761805c8057020c0158110800700cc0014035806a000a04fc1270005026e08b80028133046c00140978132000a010c0210005025604b80028093012400140939c66000a048ccdb0005023e16380028117306400140858176000a041c2dd00050206829800280fb0284001407b8a5a000a03bd1bf000501d69ad800280df4344001406d997a000a034d32f0005019e8ea800280cb43bc00140619f3a000a02fcac3000501764b0800280b70eec001405981ce000a02ac0e50005001e00381f280a710f400140518866000a026c3bf0005012e00180e5237e190c17982f50a2a01c46c881ff02960b7200ec003079a10cc0d38d750916444c1da80db06da137407081bb0039011e1348002808b06fc001401780063e1c00b400f800609a417a812d001e000a021c04500a6010a022c0030f2628b2021c00302720a5a020d36d000500b6001802d0fd206441da8eff01ce02fc045403f80062194539817a805b01bc17a80ec80533424001402780060394858401980060eec7ce80cf05ea04aa00bc0d100ca1b5c1b4400f84d20bd46cf4009800603948df82f305ea0b42003c3450007002401c8003000e230c0018007118200440798009012a056c00480110432013c4258201007619841038011012607ec02782011c5e2aa401481791af6148c0018007049e0062001c01703ae003c0d3801101261ab400480f303f6080430f8003061208cc06b87152445000e00180270022003c0d382010cc2081c0e5852320fe2c4c06490f500de16ec2f88740804f000c00781a70022024c356800901e608640fd824102f2097c1998029082a2a7454b8a6f03c626d4100803b0152187c3308dcb1ab215dc4bc8207026204cc38b87150e32148c05e812f046602c439f82a30fe21d9c3d888930096091418580788033004404980a511aa102c3f883070e35005e45f800f8036002600c80170032092c004800f002207dc0238244801300241258015034e0064266800f002203140ed80d7153a436c100400f92260026123802f04ae00240088019000e0e3c0e980c702f212140788eaf03ad002600880f304ae06dc0eb803b0402013c0fd8241012600640038553004e07dc11d8277048a060c0ee81ab02f200241198a27115500260048aa91af637dc35386ad007d00263868019000e222461c8b4711de372459b810301ea117c25a8009001e1ab430f8a9d152e2a844bc89b514720214344870b0af602b2013c553036e1c340eb804f03f609040498019000e009c15d80c70ede05e401680a70466048c181402d89621c341b7888900ba0334356861f0082203c4088a971efe003c46c8081068e25e2013c7b7026d006601680110126009c13b8019002a0004119824b01ae069c07987150402187c4b18a9711ad00b645f8018804f244c00c401f892223aa00cc1d7000601ec0eb802f0022000c0fd8019018e05e412280f3009e024c10080270466000400988ab0e2a064c555801f1c9a01da013c8191d5e040200cc02f049203cc027824101261c84444802d07c6080401d80190466000400988ab0e2a2aac5548e4d1af63c647bf80d91286009c3ec8067133e294c85d80871b4214e43c840198032071a013cf7f01b2009a016c0f3012605e40148aa9040222ac119881904a2095a00fc1c70f52007a015c2f305ea))) (q (q (ReplayFast.packedGroup 4 0x9c0eb400383ae008c04d80110006005400081a701e608cc356800511aa2a7c445814f154228e454b89b5153a39340db823b0e2a2224003821d040200ec054803d0cca19842bf858306760cf40f68207025e012408282450ede446a003c8c10005001648980038022008c001823b001a07f4002804f01561b740008013003d000e0088023009e0014005800d000e000a006c02300220014027800b000620640b8400b8002004c0c94007802207f406987a9105a023c0348f56800b00bc7a580030032071a001c0230022000c11d8005036e0804027800b0dce07f43588016800b0044011809b0402013c00586e70c3e00341f18003047603cc0db870d0c56001411980010026003c79f8fdd0d6a1acc5558aa91daa39346bd8f1901f2268401887d90fae018c4c489a703aa160c4fc80870a161dbc003872e800b00d40088023036e013c12282010d5a091c010800500ca210c205837e800b004412281b700aa0084032805f00a60012010c011013608ec027838f009a087413c8de91c9e0a92005c1d70022013c0068201048e00440db8055009600ac103800b006d005e055800e801b0044001823b02f202ac0088023009e0004009923c8007008c008800d036e013c07986ad0dba003c00b81d700221b740db870d004a087401082450ede) (ReplayFast.packedGroup 3 0x2304003c0010035000e156800183ae000c45f802f000600047528793005201c497f80428003091c008809b0046001c11d8009034e00541198001055e230410e86ad1e922a5c55189b51282011412280a3007a02a419e833b0b02160c09780ef086205dc21381b5182100260178007922600440118007043a01ec0bc8003009e002400586ad0dba37cc5548d7b0456236404487f1081621940468094801700440118009000e087403d8179009e11dc005803b1caa102c020400b8022000c3f8800110ca00b2004c0110046000c03d8007047200fc00082af00121ab401e40079186000e0088003000b08043308207048e)) (q (ReplayFast.packedGroup 1 0xe400880050022001c0798009001606dc3868003004600440008201036e20140d386ad0cca00f40f6801d0471002e12b80110402021433281ec8013) (ReplayFast.packedGroup 0 0x222fc00340018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470589 : (runProg 6 (evenMask 217) (s2470589,get4 s2470589 0) p2470589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h107 h112 h122 h123 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470589 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3651,Z878,Z878⟩,⟨(R (R Z1476 u89 89) u125 125),Z4075,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u48 Z2019 48)⟩,⟨⟨(R u7 Z297 7),Z2854,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3841,Z1009,Z1009⟩,⟨Z1555,Z4152,Z1555,Z1555⟩,Z2281⟩,⟨⟨Z506,(R u128 Z3247 128),Z506,Z506⟩,⟨Z1164,Z3937,Z1164,Z1164⟩,Z1699,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z686,Z3479,Z686,Z686⟩,⟨(R u123 Z1355 123),Z4007,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1866,Z2660⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z3719,Z907,Z907⟩,⟨Z1493,(R Z4092 u107 107),Z1493,Z1493⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z2893 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3878,Z1048,Z1048⟩,Z1578,(R Z2326 u125 125)⟩,⟨⟨(R Z578 u108 108),(R u128 (R Z3313 u112 112) 128),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1200,Z3955,Z1200,Z1200⟩,Z1731,Z2541⟩,⟨⟨(R u71 Z726 71),Z3519,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1384,Z4023,Z1384,Z1384⟩,(R Z1904 u69 69),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3776,Z947,Z947⟩,⟨Z1516,Z4110,Z1516,Z1516⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3038 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3903,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1613 u64 64),Z2346⟩,⟨⟨Z613,Z3339,Z613,Z613⟩,⟨(R u57 Z1235 57),Z3973,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1769,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z789 u112 112),Z3572,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1405,Z4041,Z1405,Z1405⟩,(R u70 Z1946 70),Z2698⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2824,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z3810,Z977,Z977⟩,⟨Z1535,(R Z4128 u107 107),Z1535,Z1535⟩,(R u48 (R u44 Z2228 44) 48)⟩,⟨⟨Z459,(R u128 Z3199 128),Z459,Z459⟩,⟨(R u7 Z1124 7),(R Z3919 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1644 1),(R u48 Z2388 48)⟩,⟨⟨(R u6 Z648 6),Z3390,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,Z3989,Z1309,Z1309⟩,Z1826,Z2639⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3614,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1426,Z4058,Z1426,Z1426⟩,(R u7 Z1978 7),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2766,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3665,Z886,Z886⟩,⟨(R (R Z1480 u89 89) u125 125),Z4079,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2034⟩,⟨⟨(R u71 Z303 71),Z2859,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3860,Z1022,Z1022⟩,⟨Z1563,Z4156,Z1563,Z1563⟩,(R Z2297 u61 61)⟩,⟨⟨(R Z526 u107 107),(R u128 Z3291 128),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1174,Z3942,Z1174,Z1174⟩,Z1710,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u7 Z695 7),Z3495,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u123 Z1366 123),Z4011,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1879,Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2788,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z919,Z3735,Z919,Z919⟩,⟨Z1499,Z4097,Z1499,Z1499⟩,Z2086⟩,⟨⟨Z368,(R u128 Z2902 128),Z368,Z368⟩,⟨Z1057,Z3882,Z1057,Z1057⟩,Z1583,(R u48 Z2330 48)⟩,⟨⟨Z583,Z3317,Z583,Z583⟩,⟨Z1210,(R Z3959 u107 107),Z1210,Z1210⟩,Z1742,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3534,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1388,Z4028,Z1388,Z1388⟩,(R u6 Z1914 6),Z2685⟩⟩,⟨⟨⟨Z141,Z2810,Z141,Z141⟩,⟨Z951,Z3784,Z951,Z951⟩,⟨Z1520,Z4114,Z1520,Z1520⟩,(R u44 Z2172 44)⟩,⟨⟨Z431,(R (R (R Z3074 u58 58) u59 59) u64 64),Z431,Z431⟩,⟨(R u70 Z1097 70),Z3907,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1618,Z2362⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨Z1271,Z3977,Z1271,Z1271⟩,Z1778,Z2601⟩,⟨⟨(R u1 Z798 1),Z3579,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,Z4045,Z1409,Z1409⟩,(R u70 Z1951 70),Z2704⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2835,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3823,Z984,Z984⟩,⟨Z1539,Z4133,Z1539,Z1539⟩,(R u44 Z2232 44)⟩,⟨⟨Z468,Z3231,Z468,Z468⟩,⟨(R u7 Z1130 7),Z3925,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨Z656,Z3415,Z656,Z656⟩,⟨(R (R Z1319 u89 89) u122 122),Z3993,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1841,Z2648⟩,⟨⟨Z854,Z3618,Z854,Z854⟩,⟨Z1439,Z4062,Z1439,Z1439⟩,(R u71 Z1993 71),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3675,Z895,Z895⟩,⟨Z1484,Z4084,Z1484,Z1484⟩,(R Z2059 u112 112)⟩,⟨⟨(R u71 Z311 71),(R Z2880 u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3864,Z1032,Z1032⟩,⟨Z1567,Z4160,Z1567,Z1567⟩,(R Z2302 u61 61)⟩,⟨⟨Z554,(R u128 Z3297 128),Z554,Z554⟩,⟨Z1184,Z3947,Z1184,Z1184⟩,Z1718,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1376,Z4015,Z1376,Z1376⟩,Z1884,Z2673⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2793,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3758,Z926,Z926⟩,⟨Z1506,Z4101,Z1506,Z1506⟩,Z2126⟩,⟨⟨(R u1 Z379 1),(R u57 Z2926 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3886,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1587,Z2335⟩,⟨⟨Z596,Z3321,Z596,Z596⟩,⟨(R u57 Z1220 57),Z3965,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨(R u48 Z749 48),Z3548,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1392,Z4032,Z1392,Z1392⟩,(R u6 Z1924 6),Z2689⟩⟩,⟨⟨⟨Z189,Z2814,Z189,Z189⟩,⟨Z962,Z3792,Z962,Z962⟩,⟨Z1526,Z4119,Z1526,Z1526⟩,Z2181⟩,⟨⟨Z442,(R u128 Z3096 128),Z442,Z442⟩,⟨(R u70 Z1103 70),Z3911,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u128 Z1623 128),Z2374⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1281,Z3981,Z1281,Z1281⟩,(R Z1798 u107 107),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z806 1),Z3593,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1415,Z4049,Z1415,Z1415⟩,(R u7 Z1965 7),Z2712⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2839,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z3828,Z995,Z995⟩,⟨Z1544,Z4137,Z1544,Z1544⟩,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨Z477,(R (R Z3235 u61 61) u64 64),Z477,Z477⟩,⟨(R u71 Z1148 71),Z3929,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u70 Z668 70),Z3441,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1328,Z3997,Z1328,Z1328⟩,(R Z1849 u108 108),Z2652⟩,⟨⟨Z863,Z3632,Z863,Z863⟩,⟨(R Z1451 u61 61),Z4066,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2000 71),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z3696,Z900,Z900⟩,⟨Z1488,Z4088,Z1488,Z1488⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2885 u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,⟨Z1572,Z4164,Z1572,Z1572⟩,Z2317⟩,⟨⟨Z574,(R u128 Z3305 128),Z574,Z574⟩,⟨Z1191,Z3951,Z1191,Z1191⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1380,Z4019,Z1380,Z1380⟩,Z1892,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z933,Z3762,Z933,Z933⟩,⟨Z1511,Z4106,Z1511,Z1511⟩,(R Z2142 u58 58)⟩,⟨⟨Z391,(R u123 (R u121 Z3026 121) 123),Z391,Z391⟩,⟨(R u6 Z1076 6),Z3899,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1609 u64 64),(R u48 Z2341 48)⟩,⟨⟨Z607,Z3328,Z607,Z607⟩,⟨(R u57 Z1229 57),Z3969,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1754,Z2586⟩,⟨⟨Z760,Z3564,Z760,Z760⟩,⟨Z1400,Z4036,Z1400,Z1400⟩,(R u70 Z1938 70),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2819,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3803,Z973,Z973⟩,⟨Z1531,(R Z4123 u107 107),Z1531,Z1531⟩,(R u48 (R u44 Z2224 44) 48)⟩,⟨⟨Z451,(R (R (R Z3181 u58 58) u61 61) u64 64),Z451,Z451⟩,⟨(R u7 Z1116 7),Z3915,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u128 Z1631 128),Z2382⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z3985,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u44 Z1804 44),(R Z2620 u59 59)⟩,⟨⟨Z814,Z3603,Z814,Z814⟩,⟨Z1419,(R Z4053 u107 107),Z1419,Z1419⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2845,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3835,Z1001,Z1001⟩,⟨Z1549,Z4148,Z1549,Z1549⟩,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨Z493,(R u128 (R u123 Z3243 123) 128),Z493,Z493⟩,⟨(R u71 Z1155 71),Z3933,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1679 65),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u70 Z676 70),Z3456,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),Z4003,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1853,Z2656⟩,⟨⟨Z872,Z3641,Z872,Z872⟩,⟨Z1456,Z4071,Z1456,Z1456⟩,Z2005,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z3654,Z880,Z880⟩,⟨(R (R Z1477 u89 89) u125 125),Z4076,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2023⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2856,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,⟨Z1558,Z4153,Z1558,Z1558⟩,Z2283⟩,⟨⟨Z512,(R u123 Z3254 123),Z512,Z512⟩,⟨Z1168,Z3938,Z1168,Z1168⟩,Z1701,(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u7 Z688 7),Z3481,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u123 Z1357 123),Z4008,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z1869,Z2661⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2785,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3721,Z911,Z911⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z2896 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3879,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1579,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z579 u108 108),(R u128 (R Z3314 u112 112) 128),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1202,Z3956,Z1202,Z1202⟩,Z1733,Z2545⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1385,Z4025,Z1385,Z1385⟩,Z1905,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z3778,Z948,Z948⟩,⟨Z1517,Z4111,Z1517,Z1517⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z421,(R u123 (R u121 Z3040 121) 123),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3904,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1614,Z2348⟩,⟨⟨Z616,Z3341,Z616,Z616⟩,⟨Z1237,Z3974,Z1237,Z1237⟩,Z1770,(R Z2593 u122 122)⟩,⟨⟨(R Z790 u112 112),Z3574,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1406,Z4042,Z1406,Z1406⟩,(R u70 Z1947 70),Z2699⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3811,Z978,Z978⟩,⟨Z1536,(R Z4129 u107 107),Z1536,Z1536⟩,(R u48 (R u44 Z2229 44) 48)⟩,⟨⟨Z460,(R u128 Z3200 128),Z460,Z460⟩,⟨(R u7 Z1126 7),(R Z3920 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1647 1),(R u48 Z2390 48)⟩,⟨⟨(R u6 Z650 6),Z3403,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z3990,Z1312,Z1312⟩,Z1828,(R u123 Z2640 123)⟩,⟨⟨Z845,Z3615,Z845,Z845⟩,⟨Z1428,Z4059,Z1428,Z1428⟩,Z1979,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2767,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3668,Z889,Z889⟩,⟨Z1481,(R Z4080 u107 107),Z1481,Z1481⟩,Z2038⟩,⟨⟨(R u71 Z308 71),Z2860,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3861,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1564,Z4157,Z1564,Z1564⟩,(R Z2299 u61 61)⟩,⟨⟨Z527,(R u128 Z3292 128),Z527,Z527⟩,⟨Z1176,Z3944,Z1176,Z1176⟩,Z1715,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3496,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u123 Z1367 123),Z4012,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z1880,Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2790,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z3737,Z921,Z921⟩,⟨Z1500,Z4098,Z1500,Z1500⟩,Z2117⟩,⟨⟨(R u1 Z370 1),(R u128 Z2903 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3883,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1584,(R u48 Z2331 48)⟩,⟨⟨Z584,Z3318,Z584,Z584⟩,⟨Z1212,(R Z3960 u107 107),Z1212,Z1212⟩,Z1743,(R Z2563 u58 58)⟩,⟨⟨Z739,Z3545,Z739,Z739⟩,⟨Z1389,Z4029,Z1389,Z1389⟩,(R u6 Z1915 6),Z2686⟩⟩,⟨⟨⟨Z163,Z2811,Z163,Z163⟩,⟨Z952,Z3786,Z952,Z952⟩,⟨Z1522,Z4116,Z1522,Z1522⟩,(R u44 Z2174 44)⟩,⟨⟨Z433,(R u128 (R u123 Z3083 123) 128),Z433,Z433⟩,⟨(R u70 Z1099 70),Z3908,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u128 Z1620 128),Z2363⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1274,Z3978,Z1274,Z1274⟩,(R Z1794 u107 107),Z2606⟩,⟨⟨(R u1 Z800 1),Z3582,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1412,Z4046,Z1412,Z1412⟩,Z1952,Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2836,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3824,Z986,Z986⟩,⟨Z1540,Z4134,Z1540,Z1540⟩,(R u44 Z2233 44)⟩,⟨⟨Z469,(R (R (R Z3232 u59 59) u61 61) u64 64),Z469,Z469⟩,⟨(R u71 Z1139 71),Z3926,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨(R u70 Z661 70),Z3417,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3994,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1846 u108 108),Z2649⟩,⟨⟨Z856,Z3619,Z856,Z856⟩,⟨Z1440,Z4063,Z1440,Z1440⟩,(R u71 Z1994 71),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3686,Z896,Z896⟩,⟨Z1485,Z4085,Z1485,Z1485⟩,(R Z2061 u112 112)⟩,⟨⟨(R u71 Z312 71),(R Z2881 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,⟨Z1569,Z4161,Z1569,Z1569⟩,Z2304⟩,⟨⟨Z555,(R u128 Z3299 128),Z555,Z555⟩,⟨Z1186,Z3948,Z1186,Z1186⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3505,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1377,Z4016,Z1377,Z1377⟩,Z1886,Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2794,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3759,Z928,Z928⟩,⟨Z1508,Z4102,Z1508,Z1508⟩,(R u44 Z2128 44)⟩,⟨⟨(R u1 Z383 1),(R u57 Z2927 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z3895,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1589,Z2337⟩,⟨⟨Z599,Z3323,Z599,Z599⟩,⟨(R u57 Z1223 57),Z3966,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1747,Z2579⟩,⟨⟨(R u48 Z752 48),Z3550,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1393,Z4033,Z1393,Z1393⟩,(R u6 Z1925 6),Z2690⟩⟩,⟨⟨⟨Z190,Z2815,Z190,Z190⟩,⟨Z964,Z3794,Z964,Z964⟩,⟨Z1528,Z4120,Z1528,Z1528⟩,Z2183⟩,⟨⟨Z443,Z3158,Z443,Z443⟩,⟨Z1105,Z3912,Z1105,Z1105⟩,(R u128 Z1626 128),(R Z2377 u112 112)⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1283,Z3982,Z1283,Z1283⟩,Z1799,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3596,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1416,Z4050,Z1416,Z1416⟩,(R u7 Z1967 7),Z2713⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2840,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3829,Z998,Z998⟩,⟨Z1545,Z4138,Z1545,Z1545⟩,(R u44 Z2239 44)⟩,⟨⟨Z480,(R (R Z3236 u59 59) u64 64),Z480,Z480⟩,⟨(R u71 Z1150 71),Z3930,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1661,Z2424⟩,⟨⟨(R u70 Z670 70),Z3443,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1330,Z3998,Z1330,Z1330⟩,(R Z1850 u108 108),Z2653⟩,⟨⟨Z866,Z3633,Z866,Z866⟩,⟨(R Z1452 u61 61),(R Z4067 u107 107),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2002 71),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2781,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3701,Z902,Z902⟩,⟨Z1490,Z4089,Z1490,Z1490⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2887 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,⟨Z1573,Z4165,Z1573,Z1573⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z575 u108 108),(R u128 Z3308 128),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1193,Z3952,Z1193,Z1193⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1381,Z4020,Z1381,Z1381⟩,Z1895,Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3763,Z935,Z935⟩,⟨Z1512,Z4107,Z1512,Z1512⟩,Z2161⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3900,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1610 u64 64),(R u48 Z2342 48)⟩,⟨⟨Z609,Z3331,Z609,Z609⟩,⟨(R u57 Z1231 57),Z3970,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1760,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z771,Z3566,Z771,Z771⟩,⟨Z1402,Z4037,Z1402,Z1402⟩,(R u70 Z1940 70),Z2694⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2820,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z974,Z3805,Z974,Z974⟩,⟨Z1532,(R Z4125 u107 107),Z1532,Z1532⟩,(R u44 Z2225 44)⟩,⟨⟨Z453,(R (R Z3182 u61 61) u64 64),Z453,Z453⟩,⟨(R u7 Z1118 7),Z3916,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u128 Z1633 128),(R u48 Z2383 48)⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z3986,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u44 Z1810 44),(R u123 Z2625 123)⟩,⟨⟨(R u65 Z821 65),Z3610,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1420,Z4054,Z1420,Z1420⟩,(R u7 Z1974 7),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2846,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,Z3837,Z1002,Z1002⟩,⟨Z1550,Z4149,Z1550,Z1550⟩,(R u44 Z2247 44)⟩,⟨⟨Z496,(R u128 (R u123 Z3244 123) 128),Z496,Z496⟩,⟨(R u71 Z1156 71),Z3934,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u70 Z677 70),Z3469,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),Z4004,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1857,Z2657⟩,⟨⟨Z873,Z3642,Z873,Z873⟩,⟨Z1457,Z4072,Z1457,Z1457⟩,Z2011,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2764,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z3661,Z882,Z882⟩,⟨(R Z1478 u125 125),Z4077,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u48 Z2025 48)⟩,⟨⟨(R u71 Z301 71),Z2857,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3858,Z1017,Z1017⟩,⟨Z1561,Z4154,Z1561,Z1561⟩,Z2285⟩,⟨⟨(R Z522 u107 107),(R u123 Z3256 123),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1170,Z3939,Z1170,Z1170⟩,Z1705,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u7 Z691 7),Z3488,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u123 Z1358 123),Z4009,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R Z1874 u5 5),Z2662⟩⟩,⟨⟨⟨Z35,Z2786,Z35,Z35⟩,⟨Z913,Z3729,Z913,Z913⟩,⟨Z1496,Z4095,Z1496,Z1496⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z2899 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1581,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z580,(R u128 (R Z3315 u112 112) 128),Z580,Z580⟩,⟨Z1204,Z3957,Z1204,Z1204⟩,Z1736,Z2548⟩,⟨⟨(R u71 Z729 71),Z3522,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1386,Z4026,Z1386,Z1386⟩,(R u6 Z1909 6),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2807,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3780,Z949,Z949⟩,⟨Z1518,Z4112,Z1518,Z1518⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z424,(R u123 (R Z3050 u107 107) 123),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3905,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1616,Z2360⟩,⟨⟨Z618,Z3351,Z618,Z618⟩,⟨Z1269,Z3975,Z1269,Z1269⟩,Z1773,Z2594⟩,⟨⟨Z792,Z3575,Z792,Z792⟩,⟨Z1407,Z4043,Z1407,Z1407⟩,(R u70 Z1949 70),Z2700⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2833,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3816,Z979,Z979⟩,⟨Z1537,(R Z4130 u107 107),Z1537,Z1537⟩,(R u48 (R u44 Z2230 44) 48)⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1127 7),Z3921,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1649 1),(R u48 Z2392 48)⟩,⟨⟨(R u6 Z651 6),Z3412,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3991,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1837,(R Z2643 u113 113)⟩,⟨⟨Z847,Z3616,Z847,Z847⟩,⟨Z1429,Z4060,Z1429,Z1429⟩,(R u71 Z1988 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2768,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3670,Z892,Z892⟩,⟨Z1482,Z4081,Z1482,Z1482⟩,Z2043⟩,⟨⟨(R u71 Z309 71),Z2863,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3862,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1565,Z4158,Z1565,Z1565⟩,(R Z2300 u61 61)⟩,⟨⟨Z528,(R u128 Z3294 128),Z528,Z528⟩,⟨Z1178,Z3945,Z1178,Z1178⟩,Z1716,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3498,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1369 u89 89),Z4013,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1881,Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2791,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z924,Z3739,Z924,Z924⟩,⟨Z1502,Z4099,Z1502,Z1502⟩,(R u44 Z2121 44)⟩,⟨⟨(R u1 Z373 1),(R u128 Z2905 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3884,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1585,(R u48 Z2332 48)⟩,⟨⟨Z590,Z3319,Z590,Z590⟩,⟨Z1213,Z3961,Z1213,Z1213⟩,Z1744,(R Z2565 u58 58)⟩,⟨⟨(R u48 Z743 48),Z3546,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1390,Z4030,Z1390,Z1390⟩,(R u6 Z1918 6),Z2687⟩⟩,⟨⟨⟨Z187,Z2812,Z187,Z187⟩,⟨Z953,Z3787,Z953,Z953⟩,⟨Z1523,Z4117,Z1523,Z1523⟩,(R u44 Z2175 44)⟩,⟨⟨Z437,(R u128 (R u123 Z3085 123) 128),Z437,Z437⟩,⟨(R u70 Z1100 70),Z3909,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1621,Z2365⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1275,Z3979,Z1275,Z1275⟩,(R Z1796 u107 107),Z2607⟩,⟨⟨(R u1 Z802 1),Z3589,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1413,Z4047,Z1413,Z1413⟩,Z1958,Z2707⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2837,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3826,Z989,Z989⟩,⟨Z1541,Z4135,Z1541,Z1541⟩,(R u48 (R u44 Z2234 44) 48)⟩,⟨⟨Z472,(R (R (R Z3233 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨(R u71 Z1142 71),Z3927,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨(R u70 Z664 70),Z3425,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),(R Z3995 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1847 u108 108),Z2650⟩,⟨⟨Z858,Z3620,Z858,Z858⟩,⟨Z1445,Z4064,Z1445,Z1445⟩,(R u71 Z1997 71),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2777,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z3689,Z897,Z897⟩,⟨Z1486,Z4086,Z1486,Z1486⟩,(R Z2063 u112 112)⟩,⟨⟨(R u71 Z313 71),(R Z2883 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,⟨Z1570,Z4162,Z1570,Z1570⟩,Z2306⟩,⟨⟨Z556,(R u128 Z3301 128),Z556,Z556⟩,⟨Z1187,Z3949,Z1187,Z1187⟩,Z1721,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z706 7),Z3508,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1378,Z4017,Z1378,Z1378⟩,Z1889,Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2796,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3760,Z929,Z929⟩,⟨Z1509,(R Z4103 u107 107),Z1509,Z1509⟩,(R u44 Z2130 44)⟩,⟨⟨(R u1 Z385 1),(R u57 Z2928 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z3896,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1593,Z2339⟩,⟨⟨(R Z601 u5 5),Z3325,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z3967,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1749,Z2580⟩,⟨⟨(R u48 Z755 48),Z3555,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1394,Z4034,Z1394,Z1394⟩,Z1926,Z2691⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2817,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,Z3795,Z966,Z966⟩,⟨Z1529,Z4121,Z1529,Z1529⟩,Z2185⟩,⟨⟨Z448,(R (R (R Z3179 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨Z1110,Z3913,Z1110,Z1110⟩,(R u128 Z1628 128),(R Z2379 u112 112)⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1286,Z3983,Z1286,Z1286⟩,Z1800,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z809 1),Z3598,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1417,Z4051,Z1417,Z1417⟩,(R u7 Z1968 7),Z2719⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2841,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3830,Z999,Z999⟩,⟨Z1546,Z4139,Z1546,Z1546⟩,(R u48 (R u44 Z2240 44) 48)⟩,⟨⟨Z484,(R (R Z3237 u59 59) u61 61),Z484,Z484⟩,⟨(R u71 Z1152 71),Z3931,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1670 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u70 Z673 70),Z3445,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4001,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1851 u108 108),Z2654⟩,⟨⟨Z868,Z3635,Z868,Z868⟩,⟨(R Z1453 u61 61),Z4068,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2003 71),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z3710,Z903,Z903⟩,⟨Z1491,Z4090,Z1491,Z1491⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z2890 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,⟨Z1575,Z4166,Z1575,Z1575⟩,(R Z2324 u105 105)⟩,⟨⟨(R Z576 u108 108),(R u128 (R Z3311 u112 112) 128),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1194,Z3953,Z1194,Z1194⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3515,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1382,Z4021,Z1382,Z1382⟩,(R Z1900 u69 69),Z2679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2802,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z3773,Z939,Z939⟩,⟨Z1513,Z4108,Z1513,Z1513⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u65 Z399 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3901,Z1079,Z1079⟩,(R Z1611 u64 64),(R u48 Z2343 48)⟩,⟨⟨Z610,Z3333,Z610,Z610⟩,⟨(R u57 Z1232 57),Z3971,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1763,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z777,Z3568,Z777,Z777⟩,⟨Z1403,(R Z4038 u107 107),Z1403,Z1403⟩,(R u70 Z1941 70),Z2695⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2821,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3806,Z975,Z975⟩,⟨Z1533,(R Z4126 u107 107),Z1533,Z1533⟩,(R u44 Z2226 44)⟩,⟨⟨Z454,(R (R Z3184 u58 58) u64 64),Z454,Z454⟩,⟨(R u7 Z1120 7),Z3917,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1634,(R u48 Z2385 48)⟩,⟨⟨(R u6 Z644 6),Z3386,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),Z3987,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u44 Z1816 44),(R u123 Z2629 123)⟩,⟨⟨(R u65 Z824 65),Z3611,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1421,Z4056,Z1421,Z1421⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2847,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3839,Z1003,Z1003⟩,⟨Z1552,Z4150,Z1552,Z1552⟩,Z2276⟩,⟨⟨Z501,(R u128 Z3245 128),Z501,Z501⟩,⟨Z1158,Z3935,Z1158,Z1158⟩,Z1693,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u70 Z679 70),Z3470,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1348 u59 59),Z4005,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1858,Z2658⟩,⟨⟨Z875,Z3644,Z875,Z875⟩,⟨Z1462,Z4073,Z1462,Z1462⟩,(R u48 Z2013 48),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2765,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3663,Z884,Z884⟩,⟨(R (R Z1479 u89 89) u125 125),Z4078,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u48 Z2028 48)⟩,⟨⟨(R u71 Z302 71),Z2858,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3859,Z1019,Z1019⟩,⟨Z1562,Z4155,Z1562,Z1562⟩,Z2294⟩,⟨⟨(R Z525 u107 107),Z3257,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1172,Z3941,Z1172,Z1172⟩,Z1707,(R u48 Z2450 48)⟩,⟨⟨(R u7 Z694 7),Z3491,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1365,Z4010,Z1365,Z1365⟩,(R Z1875 u5 5),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3733,Z916,Z916⟩,⟨Z1497,Z4096,Z1497,Z1497⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z2900 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1582,Z2329⟩,⟨⟨Z581,(R u128 (R Z3316 u112 112) 128),Z581,Z581⟩,⟨Z1207,Z3958,Z1207,Z1207⟩,Z1741,Z2554⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1387,Z4027,Z1387,Z1387⟩,(R u6 Z1912 6),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3783,Z950,Z950⟩,⟨Z1519,(R Z4113 u107 107),Z1519,Z1519⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨Z427,Z3052,Z427,Z427⟩,⟨(R u70 Z1095 70),Z3906,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1617 128),Z2361⟩,⟨⟨Z619,Z3352,Z619,Z619⟩,⟨Z1270,Z3976,Z1270,Z1270⟩,Z1775,Z2598⟩,⟨⟨(R u1 Z795 1),Z3577,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1408,Z4044,Z1408,Z1408⟩,(R u70 Z1950 70),Z2703⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2834,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3817,Z982,Z982⟩,⟨Z1538,(R Z4131 u107 107),Z1538,Z1538⟩,(R u44 Z2231 44)⟩,⟨⟨Z466,Z3211,Z466,Z466⟩,⟨(R u7 Z1129 7),Z3922,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨(R u6 Z653 6),Z3413,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3992,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1838,Z2647⟩,⟨⟨Z849,Z3617,Z849,Z849⟩,⟨Z1436,Z4061,Z1436,Z1436⟩,(R u71 Z1991 71),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3672,Z894,Z894⟩,⟨Z1483,Z4083,Z1483,Z1483⟩,Z2049⟩,⟨⟨(R u71 Z310 71),Z2865,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3863,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1566,Z4159,Z1566,Z1566⟩,(R Z2301 u61 61)⟩,⟨⟨(R u44 Z543 44),(R u128 Z3295 128),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1181,Z3946,Z1181,Z1181⟩,Z1717,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z4014,Z1375,Z1375⟩,Z1883,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2792,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3756,Z925,Z925⟩,⟨Z1505,Z4100,Z1505,Z1505⟩,Z2124⟩,⟨⟨(R u1 Z377 1),Z2908,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3885,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1586,(R u48 Z2333 48)⟩,⟨⟨Z592,Z3320,Z592,Z592⟩,⟨Z1214,Z3962,Z1214,Z1214⟩,Z1745,(R Z2566 u58 58)⟩,⟨⟨(R u48 Z746 48),Z3547,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1391,Z4031,Z1391,Z1391⟩,(R u6 Z1923 6),Z2688⟩⟩,⟨⟨⟨Z188,Z2813,Z188,Z188⟩,⟨Z956,Z3789,Z956,Z956⟩,⟨Z1525,Z4118,Z1525,Z1525⟩,(R u44 Z2179 44)⟩,⟨⟨Z440,(R u123 Z3087 123),Z440,Z440⟩,⟨(R u70 Z1102 70),Z3910,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u128 Z1622 128),Z2372⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,Z3980,Z1280,Z1280⟩,(R Z1797 u107 107),Z2610⟩,⟨⟨(R u1 Z804 1),Z3591,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1414,Z4048,Z1414,Z1414⟩,(R u7 Z1962 7),Z2710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2838,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3827,Z992,Z992⟩,⟨Z1543,Z4136,Z1543,Z1543⟩,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨Z474,(R (R (R Z3234 u59 59) u61 61) u64 64),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3928,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1658 1),Z2401⟩,⟨⟨(R u70 Z667 70),Z3427,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,(R Z3996 u107 107),Z1322,Z1322⟩,Z1848,Z2651⟩,⟨⟨Z860,Z3625,Z860,Z860⟩,⟨(R Z1450 u61 61),Z4065,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1999 71),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3690,Z898,Z898⟩,⟨Z1487,Z4087,Z1487,Z1487⟩,(R u57 Z2067 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2884 u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,⟨Z1571,Z4163,Z1571,Z1571⟩,Z2311⟩,⟨⟨Z567,(R u128 Z3303 128),Z567,Z567⟩,⟨Z1190,Z3950,Z1190,Z1190⟩,Z1722,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z4018,Z1379,Z1379⟩,Z1890,Z2676⟩⟩,⟨⟨⟨Z88,Z2797,Z88,Z88⟩,⟨Z931,Z3761,Z931,Z931⟩,⟨Z1510,Z4104,Z1510,Z1510⟩,Z2135⟩,⟨⟨(R u1 Z386 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3897,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1598,(R u48 Z2340 48)⟩,⟨⟨(R Z602 u5 5),Z3327,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z3968,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1752,Z2583⟩,⟨⟨(R u48 Z758 48),Z3563,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1395,Z4035,Z1395,Z1395⟩,(R u70 Z1935 70),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2818,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3801,Z972,Z972⟩,⟨Z1530,Z4122,Z1530,Z1530⟩,(R Z2196 u59 59)⟩,⟨⟨Z450,(R (R (R Z3180 u58 58) u61 61) u64 64),Z450,Z450⟩,⟨(R u7 Z1113 7),Z3914,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u128 Z1629 128),(R Z2381 u112 112)⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z3984,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u44 Z1801 44),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3602,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1418,Z4052,Z1418,Z1418⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2844,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3833,Z1000,Z1000⟩,⟨Z1547,Z4147,Z1547,Z1547⟩,(R u48 (R u44 Z2241 44) 48)⟩,⟨⟨Z490,(R u128 (R u123 Z3242 123) 128),Z490,Z490⟩,⟨(R u71 Z1153 71),Z3932,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1673 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u70 Z674 70),Z3446,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),Z4002,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1852,Z2655⟩,⟨⟨Z870,Z3639,Z870,Z870⟩,⟨(R Z1454 u61 61),Z4070,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z2004 71),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z3718,Z905,Z905⟩,⟨Z1492,Z4091,Z1492,Z1492⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2892,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,⟨Z1576,Z4167,Z1576,Z1576⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z577 u108 108),(R u128 Z3312 128),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1196,Z3954,Z1196,Z1196⟩,Z1730,Z2511⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1383,(R Z4022 u107 107),Z1383,Z1383⟩,(R Z1901 u69 69),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2804,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3775,Z945,Z945⟩,⟨Z1514,Z4109,Z1514,Z1514⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3902,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1612 u64 64),(R u48 Z2345 48)⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨(R u57 Z1234 57),Z3972,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1768,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z787 u112 112),Z3570,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1404,Z4039,Z1404,Z1404⟩,(R u70 Z1944 70),Z2697⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2823,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3809,Z976,Z976⟩,⟨Z1534,(R Z4127 u107 107),Z1534,Z1534⟩,(R u44 Z2227 44)⟩,⟨⟨Z457,(R u128 Z3198 128),Z457,Z457⟩,⟨(R u7 Z1122 7),Z3918,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1640,(R u48 Z2386 48)⟩,⟨⟨(R u6 Z647 6),Z3388,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z3988,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1822,(R u123 Z2637 123)⟩,⟨⟨(R u65 Z830 65),Z3613,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1423,Z4057,Z1423,Z1423⟩,(R u7 Z1977 7),Z2729⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2853,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3840,Z1004,Z1004⟩,⟨Z1553,Z4151,Z1553,Z1553⟩,Z2280⟩,⟨⟨Z503,(R u128 Z3246 128),Z503,Z503⟩,⟨Z1163,Z3936,Z1163,Z1163⟩,Z1696,(R u48 Z2437 48)⟩,⟨⟨Z682,Z3472,Z682,Z682⟩,⟨Z1354,Z4006,Z1354,Z1354⟩,Z1860,Z2659⟩,⟨⟨Z876,Z3645,Z876,Z876⟩,⟨Z1468,Z4074,Z1468,Z1468⟩,(R u48 Z2016 48),Z2760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470589 ok2470589)
