import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2470574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422362629) (lf 155653) (lf 155653)) (lf 1384489) (lf 15906611405) (lf 1941707)) (node (node (lf 1433745) (lf 13422960712) (lf 1433745) (lf 1433745)) (lf 1080961228892078224) (lf 118761551593620) (lf 208915598639164)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 130307497435301) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 16643981317) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234467) (lf 13893198023) (lf 132507057823949)) (node (node (lf 1450129) (lf 16644186232) (lf 1450129) (lf 1450129)) (lf 11363464594523139899412) (lf 999917878962077846) (lf 3195139)) (node (node (lf 720660063086346376) (lf 117661166649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 516143) (lf 6376087639) (lf 3440961)) (node (lf 3422855203) (lf 127008023060679) (lf 130857454854310) (lf 3342703))) (node (node (node (lf 1368199) (lf 1105978) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 114912858317001) (lf 16040911023)) (node (node (lf 46730922074131) (lf 10201563160) (lf 46730922074131) (lf 46730922074131)) (lf 12282282134) (lf 119311307448473) (lf 3178765)) (node (node (lf 1946378261) (lf 14362034262) (lf 1946378261) (lf 1946378261)) (lf 1441185969645944864) (lf 1585320401457250336) (lf 3539273)) (node (lf 88255274378863047984037892) (lf 12101532530700077006856) (lf 62129454227529) (lf 3473785))) (node (node (node (lf 1679505) (lf 16107233392) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 6107586627) (lf 811091)) (node (node (lf 117110136348821) (lf 109963242962996) (lf 117110136348821) (lf 117110136348821)) (lf 8120606761) (lf 12765570287405265141786) (lf 3211543)) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (lf 55531042054213) (lf 6913024067) (lf 3359063)) (node (lf 56628003266595) (lf 5436448843) (lf 136904835915977) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 14362001413) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 6376005711) (lf 62129722662989)) (node (node (lf 1695879) (lf 14362484822) (lf 1695879) (lf 1695879)) (lf 3557187603) (lf 52232641470535) (lf 25636487262)) (node (node (lf 118209782145171) (lf 12214829110) (lf 118209782145171) (lf 118209782145171)) (lf 8389107757) (lf 121510263619740) (lf 3457327)) (node (lf 6509830173) (lf 56629748359235) (lf 129757741613220) (lf 3424613))) (node (node (node (lf 303109) (lf 139271) (lf 303109) (lf 303109)) (lf 7315234859) (lf 16040714439) (lf 7584211047)) (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 12148048020) (lf 136903762043093) (lf 3293443)) (node (node (lf 972865490711134344) (lf 126457259802696) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341791) (lf 6376054863) (lf 3178821)) (node (lf 6644129827) (lf 127008023109831) (lf 1908841) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 14228185172) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 123709085556937) (lf 13577312605488510992432)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 3691421721) (lf 136904298930329) (lf 3293453)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 5033746499) (lf 141302345490641) (lf 3260747)) (node (lf 125906229436579) (lf 128106595131529) (lf 57731139051561) (lf 3375485))) (node (node (node (lf 1679517) (lf 1106044) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 51132995510293) (lf 2039929)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 991257) (lf 51133398294605) (lf 3162395)) (node (node (lf 4228112411) (lf 136354743648356) (lf 4228112411) (lf 4228112411)) (lf 97926681115943859833552900) (lf 59930162520133) (lf 3490135)) (node (lf 100616656707747) (lf 6241787981) (lf 132506789388489) (lf 1187845)))) (node (node (node (node (lf 1335429) (lf 15033171973) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 7449731147) (lf 68726792429645)) (node (node (lf 927837191354318982) (lf 15033573472) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 1540282755446259734) (lf 210014103650366)) (node (node (lf 7896026205551489900678) (lf 737338) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915929829532) (lf 6510338139) (lf 3359031)) (node (lf 123705863954585) (lf 56630687883331) (lf 61029808365607) (lf 3408231))) (node (node (node (lf 1351813) (lf 10201653272) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 62128917192783) (lf 7449927727)) (node (node (lf 5570224147) (lf 116558433779736) (lf 5570224147) (lf 5570224147)) (lf 3691405335) (lf 123709622509721) (lf 3449251)) (node (node (lf 50031738724379) (lf 117661971955796) (lf 50031738724379) (lf 50031738724379)) (lf 12819284126) (lf 123710025162911) (lf 3162439)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 57731273498665) (lf 3391859))) (node (node (node (lf 237585) (lf 1106010) (lf 237585) (lf 237585)) (lf 7449600047) (lf 8855446076609906966672) (lf 141303419363565)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 991287) (lf 9150593986187843141784) (lf 3244303)) (node (node (lf 12684861595) (lf 15301640282) (lf 12684861595) (lf 12684861595)) (lf 13624713411) (lf 8302034753247350751392) (lf 3260753)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 66527500509225) (lf 3473789))) (node (node (node (lf 385041) (lf 11275477032) (lf 385041) (lf 385041)) (lf 7583703087) (lf 12544200348022960848916) (lf 17181909224)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 11584834534455804051498) (lf 68725718605853) (lf 3211553)) (node (node (lf 6375858207) (lf 15436054630) (lf 6375858207) (lf 6375858207)) (lf 117111747289283) (lf 13134568226422340206660) (lf 3277149)) (node (lf 127005875314855) (lf 7315628109) (lf 128108474212521) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 15435874309) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 14027448523) (lf 16175177933)) (node (node (lf 401425) (lf 15436226662) (lf 401425) (lf 401425)) (lf 3557187605) (lf 122609976533143) (lf 17248944352)) (node (node (lf 1677910037) (lf 16107044922) (lf 1677910037) (lf 1677910037)) (lf 1564735) (lf 53332690001951) (lf 3440955)) (node (lf 1008894837821472912) (lf 98531217821735768159698950) (lf 13208364209916567142438) (lf 3309933))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 12684992683) (lf 62128917192777) (lf 16175194287)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 11437260579116744491030) (lf 123709622493385) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358177) (lf 53332690051153) (lf 3408201)) (node (lf 55528357437477) (lf 12101424440460528091144) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 630829) (lf 15301927012) (lf 630829) (lf 630829)) (lf 12819243183) (lf 5704933395) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 136350717116456) (lf 117110136283283) (lf 117110136283283)) (lf 434217) (lf 52232909905947) (lf 3178773)) (node (node (lf 14832378013) (lf 1015898) (lf 14832378013) (lf 14832378013)) (lf 46734143692867) (lf 9445746396616225063072) (lf 3424597)) (node (lf 1368103) (lf 1486230763086635074) (lf 128108608659625) (lf 3383707))) (node (node (node (lf 385055) (lf 12215001142) (lf 385055) (lf 385055)) (lf 132503030849705) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 11584834533905444192282) (lf 68725987057741) (lf 3227943)) (node (lf 12819095707) (lf 125907840344261) (lf 13134568226422339960868) (lf 3408225)) (node (lf 127005875364007) (lf 14027432133) (lf 136904835670185) (lf 12214255621))))) (node (node (node (node (node (lf 155655) (lf 13422862408) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 1695823) (lf 130857723052202)) (node (node (lf 1695889) (lf 14227767313) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 120960574849172) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860077) (lf 123709890928845) (lf 3195179)) (node (lf 1318945) (lf 8412670172895966150788) (lf 129757943210180) (lf 3228003))) (node (node (node (lf 1089541) (lf 16644087928) (lf 1089541) (lf 1089541)) (lf 11745452195) (lf 14966972619) (lf 132507057823917)) (node (node (lf 1712273) (lf 1015825) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 122060220711062) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 13422510152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 516127) (lf 52232909938719) (lf 3522881)) (node (lf 6644080675) (lf 118211393151171) (lf 1071984270166769830) (lf 3375473))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 123709085573321) (lf 1080995317645164718)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 104465886920854) (lf 136903762026649) (lf 3195149)) (node (node (lf 4093878299) (lf 123159664394326) (lf 4093878299) (lf 4093878299)) (lf 1597507) (lf 1585320401323032608) (lf 3162443)) (node (lf 99517145063587) (lf 128106595147973) (lf 62129454227497) (lf 3506553))) (node (node (node (lf 1286277) (lf 16643981319) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 6107586579) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120606745) (lf 1810525) (lf 3227927)) (node (node (lf 4228128799) (lf 15033401440) (lf 4228128799) (lf 4228128799)) (lf 55531042086981) (lf 6913024035) (lf 3408215)) (node (lf 56628540137507) (lf 5167996997) (lf 136904835915945) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 14362386518) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 7449747535) (lf 62129722662957)) (node (node (lf 1433759) (lf 737297) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 1540282755446358086) (lf 25636487230)) (node (node (lf 118209782210711) (lf 13422362682) (lf 118209782210711) (lf 118209782210711)) (lf 8389107741) (lf 1826911) (lf 3375413)) (node (lf 6509830169) (lf 47834058006599) (lf 1062977070777794724) (lf 3457381))) (node (node (node (lf 565253) (lf 1187847) (lf 565253) (lf 565253)) (lf 3288703013) (lf 16040845519) (lf 7584211023)) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 103366241058964) (lf 119311441764505) (lf 3326211)) (node (node (lf 972865490711117960) (lf 131954818023496) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228309039) (lf 6376054815) (lf 3195205)) (node (lf 11208532131) (lf 7896134315035445444742) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468971) (lf 132506252353737) (lf 13577312605488510795824)) (node (node (lf 83417800140907063963435012) (lf 116559507521576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623157) (lf 136903761928345) (lf 3326221)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 6644359235) (lf 141302345490593) (lf 3342667)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 66528037642313) (lf 3391869))) (node (node (node (lf 1679533) (lf 10200743953) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 1531274456545771588) (lf 25233924200)) (node (node (lf 47830433718291) (lf 125356405981236) (lf 47830433718291) (lf 47830433718291)) (lf 8120508441) (lf 68725718605909) (lf 3195163)) (node (node (lf 6375596059) (lf 15301836900) (lf 6375596059) (lf 6375596059)) (lf 112713432342723) (lf 59930162520101) (lf 3359067)) (node (lf 127004935774371) (lf 7315529805) (lf 132506789388457) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 15033475168) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 6375989319) (lf 68726792429613)) (node (node (lf 1187857) (lf 15301640209) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 12617996332616565440534) (lf 141303956250849)) (node (node (lf 7896026205551422750854) (lf 15033172026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685050028) (lf 53332690034719) (lf 3178809)) (node (lf 123705863938201) (lf 56630687948871) (lf 13208364209916567371846) (lf 3424615))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 53331750395977) (lf 13503521126143398363182)) (node (node (lf 3422773267) (lf 117657945423896) (lf 3422773267) (lf 3422773267)) (lf 3691307031) (lf 136903762043081) (lf 3482023)) (node (node (lf 50031738740763) (lf 14227816532) (lf 50031738740763) (lf 50031738740763)) (lf 12819218590) (lf 123160269275294) (lf 3211591)) (node (lf 1351717) (lf 1646665) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 368657) (lf 15033171975) (lf 368657) (lf 368657)) (lf 91277957943850287122169894) (lf 5839167571) (lf 141303419347153)) (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 3691323417) (lf 9150593986187708924056) (lf 3260687)) (node (node (lf 14832345243) (lf 15435874394) (lf 14832345243) (lf 14832345243)) (lf 13624729795) (lf 9445746397716005191840) (lf 3342673)) (node (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 132506789404901) (lf 3506557))) (node (node (node (lf 647185) (lf 12080021521) (lf 647185) (lf 647185)) (lf 62125695672361) (lf 1531274456545656852) (lf 17181909208)) (node (node (lf 47832447049751) (lf 12080611380) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455804051482) (lf 53332555767885) (lf 3277089)) (node (node (lf 10805829783) (lf 136355548954736) (lf 10805829783) (lf 10805829783)) (lf 125907840311491) (lf 13134568226422340206628) (lf 3318163)) (node (lf 100617059360931) (lf 14027432139) (lf 136905372803273) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 14027448519) (lf 16175177901)) (node (node (lf 663569) (lf 16107044881) (lf 663569) (lf 663569)) (lf 33538661834773) (lf 122060287959238) (lf 141303889133792)) (node (node (lf 2214797335) (lf 16643981370) (lf 2214797335) (lf 2214797335)) (lf 4228341815) (lf 6510338127) (lf 3522875)) (node (lf 1008894837687255184) (lf 127007083520195) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 11879686309) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 84672462880915) (lf 126454038577176) (lf 84672462880915) (lf 84672462880915)) (lf 105015642742935) (lf 136904298930389) (lf 3178761)) (node (node (lf 87421711769747) (lf 131955623329876) (lf 87421711769747) (lf 87421711769747)) (lf 516129) (lf 1585320401457348688) (lf 3424585)) (node (lf 55528894308389) (lf 99135754491495030974873608) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 15435874311) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 6107619411) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 11275305000) (lf 99516339658901) (lf 99516339658901)) (lf 434201) (lf 12765570287955625001034) (lf 3227925)) (node (node (lf 12684861589) (lf 125359358771296) (lf 12684861589) (lf 12684861589)) (lf 55531042021443) (lf 6913040483) (lf 3473749)) (node (lf 56627600613411) (lf 1486237360290627659) (lf 136905372803303) (lf 3408255))) (node (node (node (lf 647199) (lf 475153) (lf 647199) (lf 647199)) (lf 132503030833321) (lf 121510330671253) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 1548349) (lf 68725987057693) (lf 3408169)) (node (lf 12819095703) (lf 125908377215173) (lf 130307766132933) (lf 3440993)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 8855486620552901755048) (lf 12214902838))))) (node (node (node (node (node (lf 286727) (lf 14227767301) (lf 286727) (lf 286727)) (lf 89464347790445215167578120) (lf 5436465227) (lf 1941613)) (node (node (lf 1302663) (lf 14228267092) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860061) (lf 123709890928797) (lf 3244331)) (node (lf 53328528793625) (lf 1630279) (lf 129757943210148) (lf 3375461))) (node (node (node (lf 73733) (lf 1015813) (lf 73733) (lf 73733)) (lf 95669055742114) (lf 16040714443) (lf 1080994217999302828)) (node (node (lf 1543675923) (lf 1187964) (lf 1543675923) (lf 1543675923)) (lf 12617949348) (lf 123709622509781) (lf 3227907)) (node (node (lf 972865490711134356) (lf 123158724870216) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228341815) (lf 6376087631) (lf 3547567)) (node (lf 3422871587) (lf 127007486173379) (lf 127558852591782) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 13422878792) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 132505178595529) (lf 1974385)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 450613) (lf 136904298930377) (lf 3244301)) (node (node (lf 6241361947) (lf 125358687682646) (lf 6241361947) (lf 6241361947)) (lf 4765294659) (lf 141302345490653) (lf 3195211)) (node (lf 125905424130211) (lf 114912455614601) (lf 66527500738633) (lf 3187075))) (node (node (node (lf 1417349) (lf 16644104312) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 1744981) (lf 679987)) (node (node (lf 7822122132367603810436) (lf 117659824472116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 335897) (lf 53332555817045) (lf 3277079)) (node (node (lf 6375612447) (lf 126459138850916) (lf 6375612447) (lf 6375612447)) (lf 97926090784102505085681668) (lf 13060754226330580041762) (lf 3424599)) (node (lf 56628540203047) (lf 7315497035) (lf 128108608430249) (lf 57349)))) (node (node (node (node (lf 9518817198302440767492) (lf 737285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402121) (lf 5302214727) (lf 68727060930637)) (node (node (lf 1695903) (lf 1187930) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 1540282755446358038) (lf 25636356158)) (node (node (lf 6715326495144419672198) (lf 14227767354) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810925) (lf 53332690034775) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 56630151028807) (lf 1892455) (lf 3506533))) (node (node (node (lf 1122437) (lf 1187975) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 1712209) (lf 7584210991)) (node (node (lf 1812127763) (lf 10201022488) (lf 1812127763) (lf 1812127763)) (lf 103366241058964) (lf 123709622509769) (lf 3350935)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 4228309023) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 66527500755045) (lf 3506545))) (node (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 8265082710607389065360) (lf 13577312605488242360368)) (node (node (lf 83418980732527781374738436) (lf 117659019165736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 450601) (lf 9150593986187843240136) (lf 3162383)) (node (node (lf 6241624093) (lf 14362312790) (lf 6241624093) (lf 6241624093)) (lf 97322144410151951708749891) (lf 141302345474209) (lf 3178833)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 66528037642281) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 10201735192) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719401) (lf 1531274456545771540) (lf 141303956185305)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 11511308763640348606488) (lf 51133398294557) (lf 3277083)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 117111478853827) (lf 59930430971973) (lf 3391835)) (node (lf 100617059377319) (lf 6241755205) (lf 136904835899593) (lf 10200743941)))) (node (node (node (node (lf 1204359) (lf 15301640197) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 7449731143) (lf 13429734148748914294828)) (node (node (lf 139273) (lf 15302008932) (lf 139273) (lf 139273)) (lf 1482805) (lf 122610110881991) (lf 17249009904)) (node (node (lf 1253401) (lf 15301640250) (lf 1253401) (lf 1253401)) (lf 12685050012) (lf 53332690001999) (lf 3359035)) (node (lf 725166411895472272) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 3457383))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 11879686315) (lf 62127843418185) (lf 16175194343)) (node (node (lf 5570256915) (lf 10201284632) (lf 5570256915) (lf 5570256915)) (lf 34638307680295) (lf 119311441666201) (lf 3514795)) (node (node (lf 50031738707987) (lf 123159530176596) (lf 50031738707987) (lf 50031738707987)) (lf 516157) (lf 122609909481630) (lf 3342663)) (node (lf 55528088969251) (lf 44535120453701) (lf 62129454243913) (lf 3506547))) (node (node (node (lf 630801) (lf 15033491552) (lf 630801) (lf 630801)) (lf 11879702699) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 8120623145) (lf 52233044189211) (lf 3293455)) (node (node (lf 10805813397) (lf 16107044954) (lf 10805813397) (lf 10805813397)) (lf 111063963566275) (lf 9445746397716005126304) (lf 3375445)) (node (lf 8412490009117514285188) (lf 8560262142083443753096) (lf 136904835916005) (lf 3539325))) (node (node (node (lf 385031) (lf 12080783412) (lf 385031) (lf 385031)) (lf 7583703085) (lf 121510599237829) (lf 16712007896)) (node (node (lf 84022336846697872777953286) (lf 12214288438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11584834534455803985946) (lf 68725987057749) (lf 3227941)) (node (node (lf 12819112095) (lf 16107143280) (lf 12819112095) (lf 12819112095)) (lf 125908377182403) (lf 13134550210374361710628) (lf 3342687)) (node (lf 127005338427555) (lf 13758980293) (lf 136905372803241) (lf 12080021509)))) (node (node (node (node (lf 1597587) (lf 16107044869) (lf 1597587) (lf 1597587)) (lf 32438747488291) (lf 14966989007) (lf 15906676941)) (node (node (lf 1187977) (lf 16107315312) (lf 1187977) (lf 1187977)) (lf 29140480991253) (lf 122060287959190) (lf 3162371)) (node (node (lf 2214797333) (lf 1015866) (lf 2214797333) (lf 2214797333)) (lf 516155) (lf 6510338079) (lf 3350935)) (node (lf 2617548835) (lf 118211393167559) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 12752183462) (lf 123709622493337) (lf 3211529)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 499745) (lf 1585320401457348640) (lf 3457353)) (node (lf 55528894341157) (lf 12101532526851584983048) (lf 57731273269289) (lf 3424633))) (node (node (node (lf 1286289) (lf 15436144742) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 5839151171) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 991285) (lf 12765570287955625000986) (lf 3277077)) (node (node (lf 14832345237) (lf 126458870415456) (lf 14832345237) (lf 14832345237)) (lf 46734412161093) (lf 6778806339) (lf 3490133)) (node (lf 56628003282983) (lf 13758980291) (lf 132506789404873) (lf 3441023))) (node (node (node (lf 9961593105864873607174) (lf 1187898) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 797232803100295312) (lf 120960776315076) (lf 208915598770268)) (node (node (lf 118207768879251) (lf 12214550582) (lf 118207768879251) (lf 118207768879251)) (lf 8389107771) (lf 68725718556749) (lf 3506473)) (node (lf 14966579351) (lf 125908377247941) (lf 130307766132901) (lf 3473761)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 1958125) (lf 475141))))) (node (node (node (node (node (lf 548871) (lf 14228168788) (lf 548871) (lf 548871)) (lf 97318121824421) (lf 5436465223) (lf 68727060930661)) (node (node (lf 1433735) (lf 14362001425) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 1761367) (lf 7449862207)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 8389107765) (lf 123160135041180) (lf 3309867)) (node (lf 6509830175) (lf 47833655337027) (lf 127558718357668) (lf 3391845))) (node (node (node (lf 172037) (lf 1089660) (lf 172037) (lf 172037)) (lf 3020251173) (lf 14966972615) (lf 1957999)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 12617949332) (lf 119311441764553) (lf 3260675)) (node (node (lf 972861642219094152) (lf 125357748158536) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341807) (lf 6376087583) (lf 3457347)) (node (lf 3422904355) (lf 127008023044291) (lf 130857387475110) (lf 3441009))) (node (node (node (lf 79790579942186610048679940) (lf 14227767303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 132506252353743) (lf 13577312605488510992464)) (node (node (lf 46732801155093) (lf 11274764328) (lf 46732801155093) (lf 46732801155093)) (lf 3691421737) (lf 123709622395033) (lf 3260685)) (node (node (lf 4093911069) (lf 126458199326806) (lf 4093911069) (lf 4093911069)) (lf 5033730115) (lf 141302345490649) (lf 3244363)) (node (lf 99517413499043) (lf 128106595147913) (lf 66527500738601) (lf 3219847))) (node (node (node (lf 1417373) (lf 1015815) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 51132995624981) (lf 203416228479026)) (node (node (lf 7822230220957683957892) (lf 12080332852) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991273) (lf 68725987057755) (lf 3326231)) (node (node (lf 2080595991) (lf 131956697071716) (lf 2080595991) (lf 2080595991)) (lf 97926681079912863791333380) (lf 1876069) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 5436448837) (lf 136905372803301) (lf 1105925)))) (node (node (node (node (lf 1204357) (lf 1089626) (lf 1204357) (lf 1204357)) (lf 128104447385737) (lf 6375989323) (lf 68727060930605)) (node (node (lf 1695919) (lf 15033171985) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 1540278906820018198) (lf 210014103650366)) (node (node (lf 7895918115861830975622) (lf 14362001466) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810909) (lf 53332690034767) (lf 3424565)) (node (lf 88521357631641) (lf 56630687899719) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 1220741) (lf 10200743943) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 53331750412361) (lf 7449927759)) (node (node (lf 3422740499) (lf 109961363914776) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 136904298930391) (lf 3416479)) (node (node (lf 50029859676187) (lf 13422788680) (lf 50029859676187) (lf 50029859676187)) (lf 12819284142) (lf 123710025162959) (lf 3342661)) (node (lf 11476983971) (lf 8486466157489772093574) (lf 57731273498697) (lf 3359091))) (node (node (node (lf 7379454313395251101828) (lf 737287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 8855378520966094717072) (lf 13577312604388730732592)) (node (node (lf 86321931657363) (lf 11275026472) (lf 86321931657363) (lf 86321931657363)) (lf 450585) (lf 8265118743802991411352) (lf 3211535)) (node (node (lf 10537361557) (lf 15033172058) (lf 10537361557) (lf 10537361557)) (lf 13356277955) (lf 9445746397716005191888) (lf 3211601)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 62129453998121) (lf 3441021))) (node (node (node (lf 253969) (lf 11274616849) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 1531270608053633044) (lf 140754200363224)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 34638710399003) (lf 68725718605901) (lf 3178785)) (node (node (lf 6375596055) (lf 136354877866086) (lf 6375596055) (lf 6375596055)) (lf 125907571876035) (lf 59930162274341) (lf 3490139)) (node (lf 127005338443943) (lf 7315497029) (lf 136904835899561) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 15301910628) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 7449862223) (lf 16175177957)) (node (node (lf 270353) (lf 15435874321) (lf 270353) (lf 270353)) (lf 3557187621) (lf 119311441649815) (lf 17249009888)) (node (node (lf 18143619768341) (lf 15435874362) (lf 18143619768341) (lf 18143619768341)) (lf 12684984476) (lf 6510338135) (lf 3391803)) (node (lf 1008894837821505680) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3506535))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 11611234469) (lf 62128917192781) (lf 16175194319)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 136903762043033) (lf 3547567)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228358193) (lf 1843297) (lf 3375433)) (node (lf 55528894275619) (lf 12101532530700077023300) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 368669) (lf 15301640199) (lf 368669) (lf 368669)) (lf 11879702695) (lf 5704933443) (lf 9445818464107210014896)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (lf 8120623129) (lf 51133398278171) (lf 3326223)) (node (node (lf 12684894365) (lf 16643981402) (lf 12684894365) (lf 12684894365)) (lf 1613893) (lf 9445746397715736690848) (lf 3391829)) (node (lf 8412526040113556504708) (lf 1663051) (lf 128108608659657) (lf 3359103))) (node (node (node (lf 647175) (lf 12214255633) (lf 647175) (lf 647175)) (lf 7583703081) (lf 121510599237781) (lf 140754200363224)) (node (node (lf 84023517546404981246148614) (lf 109963377180726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11584825526706189451290) (lf 53332555767837) (lf 3309861)) (node (node (lf 14966595743) (lf 16644014200) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 13134568224772871192612) (lf 3375457)) (node (lf 127005875298467) (lf 14832738507) (lf 132506789159081) (lf 12080685108)))) (node (node (node (node (lf 1597603) (lf 16107217008) (lf 1597603) (lf 1597603)) (lf 1342097980676988962) (lf 16040730831) (lf 15906676909)) (node (node (lf 1319057) (lf 16643981329) (lf 1319057) (lf 1319057)) (lf 3557072917) (lf 118761685827734) (lf 3187075)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 516151) (lf 52232909938767) (lf 3375425)) (node (lf 2885984291) (lf 127007486189767) (lf 130857454854342) (lf 3285391))) (node (node (node (lf 1237127) (lf 475143) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 101553901350691461298487312) (lf 16040911055)) (node (node (lf 29138736029715) (lf 136349643374616) (lf 29138736029715) (lf 29138736029715)) (lf 12752183446) (lf 136903762026697) (lf 3227913)) (node (node (lf 2214830107) (lf 14228095060) (lf 2214830107) (lf 2214830107)) (lf 401441) (lf 12986944728738600452128) (lf 3490121)) (node (lf 88253503491431971867082756) (lf 12101532530700077023240) (lf 66528037642341) (lf 3449251))) (node (node (node (lf 1417361) (lf 16107044871) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 117110136316053) (lf 12080070708) (lf 117110136316053) (lf 117110136316053)) (lf 3557105689) (lf 12765561280206010400794) (lf 3162391)) (node (node (lf 14832607389) (lf 131956428636256) (lf 14832607389) (lf 14832607389)) (lf 55530505183301) (lf 6778806307) (lf 3539285)) (node (lf 56628540153895) (lf 113263389532354) (lf 132506789404841) (lf 3473791))) (node (node (node (lf 1302673) (lf 13422362641) (lf 1302673) (lf 1302673)) (lf 1080961229026328720) (lf 120960776315028) (lf 208915598770236)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 33539064504349) (lf 68725718556701) (lf 3522857)) (node (lf 14966841503) (lf 7822338331541218279556) (lf 128108474179749) (lf 3490145)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 16040960203) (lf 1089594))))))
set_option maxRecDepth 524288 in
private def p2470574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13144a14a1d943a28b446485c3124d28b62e785c111a528764b3892b0b92235a4f4c9e91252172446a49e98b5e16c446449cb873e167a3f3c4ab093d1e2e31a859e8f0f0794335475d8d5e1de429e473f8f7619aa39ec1e905811c4e3ee8a130cd51bf63d5873c8df718ec2cf46df8c0a160a2a5c54b02511ace286853c85670dec242411b93c21eea000c8210002046c3f68671056619ca358c1d905810ace2d4802b004a130c26584c9096e2014400881110121acc50240019042000415985a905b21fc42f785e30bea205440c881d13aa1e2435887cf1336209235ac2ed0cf90ace08d87ed0566202433a84c3099220144088825060e1d72176c9db0f910ace08d87ed004712dc33a40018fea2084000878b0cda16a408d87ed01d21fa43f38029004a008c15987f9057e0b040ec82ed103a1ad43f88277040a1bec35787570f0e2934027812701be28b235ac66d13950bb62fa8a1c856716a415982cd0fe217bc2f18a11102a2064400855b071e275407bca4b0b2d000640488210f1619b42d4811b0fda03a43f487e70052009401180010fca27a43fc80f7057e0b0436f81d90d3e1c4c1768201143a207413b82050df61bf435786b50f0e1cfc5268801009e04a452188110a961272521c81d005600945214a4d8b5217b42f089f2943b19b408d87ed01d21fa43f380230d2617cc0278129024e05540ba819693d316a407482cd0fe217bc2f18a11102a20644f488008f17046c3f68675096e293440446b38eae1d6c35786b30e721e2c50e83c094b7145c52c4a1d9462287252cc31f0d19295e28b8a2714ab27142454a538f7e1d92528c9a50915293e3ec8760949b046c3f680e9149a19d426184c9100a204450286cf144d293618c831f057e1fe2525c9bf0f0928c62d485db0bce27ce4f988188237046c174882093e7275440a4775871e164a36bc1cf0bd6102e30b85848813102420546ad8eea081e03e86ad0dad046e10380ef0ff203a408d89f31461292618082f293e727cc5244a1b887215024f9ca1b057e0b0418c811505ca1fc40f888191496204425d880513e61b3c5024a4b904a0c6433687e90fce008c3fe82fd0eba201425f804d10020e3c52586b90fae289a525c02b004a1c7c39b8341077a09ac2d78219039e2052524c2db0fe9286e33a82c113960b943f849cb8b5200ac0128a110bc620044e58818840f2024074811b040e19cc2598801095e20440158025059e0b943fc87f113ea19c440c85a90bea17bc40e88150872275450d83c0840f0b3c10387f9148f0c6415f4207948e12bc40884a9100a12cc400866d059e0b6c17287f90fea1fc416089f5040e20624efc7570f9a1de2103c02b004e277c40e882509ea11cc3aa87570eb21ae435786b10fae1de43e7868b0a861a0433e8627085a0bec3028659040e0a924efc02b004a10e42da89de948f1fa43f382cf05ca1fe43f882bf058207b424f849d084e05fc0484a45869e0eb2521c43907812906310806c8dff1adc37f4a3f8c2e196251ec62f0d1128ee0bf8263066527964f289bc93ab00ac01489d494730dec2c14a318056009417287f1058207c433888190b5217e440089cb94620e3c4e587968ebb13d43ae8a04946f263c3ac4a358c5228ce2ad8592946316a40ec81f10bf217bc40c8801102a0e3c517c55b0b2d28b650288049457156c31485ab0b2928a60f885a0944f145c3464a258742167a511c6891443276c3bb4a1f84c602423aec75d0d021ad43e946cf8d9e1f5a205c40b0d111c363e6870c943b10e440e4a1b8e7228663e68786942f17cc3374a1586ee11f2509c6b10f791ba63e286e8942317e433a4a0f8d1a105c34546eb8f8e1baa506c48b082a1a22505c62b0d11282635c87d70d19281601580271409281e1be806c940b114c2374a0385fa1a02500c37108f927fe1d384a293fb1a043dd89fb8f9a1f2a4fcc4a90ce927de254867293eb07c416049f38d261a2c314881c93e312cc33749e98ab627a24f7c5110d1927b625789c093d71ad43ae49e9805600a401285750f0e1abc39c83bd070a127a4f3c57513cb11bc4f1c78b0f561d6a4f0c7cd0ead277e31483c10d16276c39b49dd8f72276e3ec87d693b31ef43df87a693af139c34049d58ab615d24e9c73d0f561f0237cc7b70df1274631a85a08e2b1ae438a49cf86f60f524e6c5d50cdd272e1de89c98d6a1cfa4e3c4bf0cdd27163b287bf0fb9147e22d851f0726122a4e1c5db13831a4c33749bf8fb21e3a4dec3610ae926ee2ad8572937312a424e49b78b0e16141ff862300d926d62c3858507fe0dfa4d9c42904ce02420f2c7870f9a1eea079c0f301e207924d8c8b7018e23a23cac7ab0f2926be05e846c935b1acc3c549ab86c211aa4d4c8b7134f03bc063848d08da269636787609347030c23646cf8d721d52361c6cf0d47016c35186c28d3b1a7400649a1801a016c34e87c50d811c463ec8710933f1b343e2874c933b0c94345499b8c0e2666183867e932f0d8449241e583c607944cac00d00fa1a843e386ce93271b3c03e49918cfa263e35887ce931b040c24f498b83e216924c4c0d90901261e0e182a8930b16cc335498391da16cc477498185ce23124bfc0e101be01b4436897d859e21e24bdc2d105ba23724bcc97912d225bc2d5897292f325e44b285b312cd25e62d685bf12d9) (q (ReplayFast.packedGroup 6 0xc40ea41d38062074a5cfc5ef0ce92e7611a827e9737195c20f865e97330ed43234b9780920f4a5cac04902551c3e3df870e9727148449947cb8f961eea30dc6190c3601b2366c6cd00f92e4628e868c8d93016c3b986c8971f148422d848a971b19842b84b8b82ba15425c4c4e712652ba621c8ae915012e1e4fd8762970b12bc33946a18d420032396c7b70e592e0e3a7872b8f8e1caa33bc5f9099619da5c0c1ad03ad2dfe273867c96fb271454647cb8f9a1f2c33f4b7b899619d25bcc6270b3d27c62fc89f0933f10f44cf807c96ef144456b4b7586de160a5b9c5ef0ce12dc6303867e95cb181c5b5478f95ca1e3a5b7c5f915692db622d893296d7192433f8b6993f61e925b3c3790b0529063118a408e631f143984b6583e20af25b1c5c315152d86145832505e50cc60fb82c2865f0cc4045832e96bf16e41c7866b151e124259ec7cf0ef613ec59e868096bb14ac34647938f261efc3ee868a96b70eac20d84290cb12d660bf833296af0aa4152815b01c926d64da80330b0d1d0e2ad874296ab17d433847b18f62199a5a9c3b50a752d460e28584943f010450f4b4f88aa26aa5a6c4b3142d2d2e254847e957f05ec25146cd8f8a1b323cec957097e248a3aec6670eba122a360c05b0c661b043e2879c8dcb01f407a86d30f3e1b923b0cabf0ec1278e23589e30ae92d262f98ad4968f09dc3274af9814602741c2838f15f12d1613b864c947f028c0508635147d2c9e25f8b269687181c1b0867d168328dc23547598f7e1d623c4c7bf0f112cee59d87de967f179c33a473b8f7e1cea59ec1470a792cee3ca8592967316b42dc88951102129c5914b3790da040c43c469f8ab6181c34f47d786c211ca284c05d00c21f5c2844b07871e122c2c98ae38f2a1d9a56ac0a3013a20b404183d307aa0db41d84ac593ba1a22548cab10d111f5e3eb8895160e223435c80a3013e017403084e3114a141c2ab8a91113a181c33e87cf0f7e1e4c56288a115aa2b8c444849b0cea0e1451a88990bc62cd643882e505b221b457b8874958b1f5c44a8b0700ba018428386b90146027c2ab8a91113a16fc45284e30c0e1ef2548c69311420b745628a9095c722543498ad5113a22242e085ab15c51d9633e87650f9d2cce05180a10c0a2cc631a865895ab229444a8693113a181c2908ad50cf92ca60f585a08faf2c1c02e80610a0e14244528b290d72138c3eb8b30964716a42dc8b2296632b1445047d78146027c2ab86930fad2cbe18c82bc8faf22743eb887c965b17542d047d7863a280c3e487d90fae1a2c31488991657175433a4b29911a22242908ad5114a138c56e47658f7e1d942454b278bda273a592c62911392c8e44089cf814602744e74b21870a122a58fc7df0c9a1ea63d587a8963b04ac4364b1b8cd6046c2354a91952221d258cc5e914712c5e0e785d90b0d2c3618e868a960f2c1c02e8061161a228425d8508962b18a41c78b1394aa1a22588c4c711011b46368807c8f7b1ef43354b0f8ba6160a586cb0700ba018428484bd16170ba44364b0981d20482583c05d00c2141a582c4390316150a581c50d15252c062f5887095ff288429e4a6d85d629b44384afd8b7222623bfc7810efd2bee03f882d01be03640864af9879a220257bc09f013a130c5704af581d21242548c2d105d22a8443c886d01f6037c5484af383660a92578ca4f0eed2bbe2d4866a95db020c03f853495d718a43444ae98c8e2b9e3eb8ae58fb21e8a571c89915722202570c0df02552b7e17686808d73229428584e315a61f5c35c87c915bb1a0456dc2fd10f92b6631485b315af1c4c3444ad58f921ae43eb8ad38d1a2b4618e887c959f0c1c566c53d0d022b2e4fd877895931a643374ac7813e02745554ac5813e027416882e910f221b408184ab02511f9e08187e695870ce429e4ac1896e19ca55fc6b90f7219aa55dcabb0cb52af61018648957718142b84ab98146027455bc3a10bc212cc1e94ab5896619d2559c4390a752ac63ee8aaf8f7e1e4a556c6b90fae2962555c10302512aa61688878954f0e3c21c848b0ec21ae43bb853a8ebb1d8c3e687b08eaf1d743ab4aa588a60e3c4d2c361091626942354aa381460274041882d00c21fac1d88383079d2a8604f809d05d22a7e094886c953b0bec3404a5194a22a1254dc0ef0316123454cc7610d721ddc29e4a97818e2a14357c7570d5e2a563bc8a93831614f2548c09f013a01fc416812b021d2a3e52787b8951b03bc2464a8b84ee1922544c45308d52a1e050809d14bd2a16229846c8f0f1e1c2b94a6d8142027416b8a6c950707dc2d24a1b8316286a391c31d13dd1ade35b87229503145c344498f931e1e2253fc4390c8d29f621c864e94f7028404e821894f316b43354a7786be15c253ac357090529ce41587e90126030406289a08d431f1c3504a7183121b0e361807c94df1b0402d4991859621e23dec9910f7929b610b81f110f129ae2298a69818e11b2533c5c50d3f0d842b8428985121a7634f869c94cb0e3c2454a63860e1a023a1c3610ae2278c235468f863a1a3a18ac7c50e850c4e18a8067062529860d582a894bf07c410b4a5d87f60fe42c146fb87521bea526c3a7149a167c251863d0c76042c0484a4d803e0e9c2cf85a50c7a07ea525c95b095e2512521ca2d124a12bc4904a2d8966) (ReplayFast.packedGroup 6 0x31725c4c4f51711317646888cf063a316262dc15902553166273851118af298c62ac2ed0d1920a649c8629127500361ec874b00b620a40064c5382ce02b409c4c518ab616c42ba47718492087a280c5010d561dc2627c0170edd313600b87ae988b241c62288be886713e42194c4b833e089c10f40b18922122c05880f49893263c33f40a5814a117c2464c47885e1502622c50b0a2e2fc44a54c438952130c4594c4186f6162a61fc37b08f930f622f80ad091930ee1ba847c9873058c29e4c3781920a824d1c459134528362948a0c986b10542454c338a52295451e4c1d8a363072618c8ef0c5223b2617c361077930b62ee8a249857157c2ae86a09853145c60a41af835e0892613c103096a0e8424f4c2583ee0ea46074c2386c211ba610c3610b9211ac33089bc983f1b344c98a6f18020d8c2394c1d881214ea563c87910da2b1c4444c1b86c215e260cc4b3177d305e2658bbe982b114c2464c1189ee3042609c4530da530460c4853c981f006400a8040981b185c6034c0b8c3e1622604c0450781301e2e98584980b182421b8646980717542f3895d0c52257a600c4f709e61a8a5ffc62916192ff621c8b4497f713cc2194bf9956622f2231c4630d490e661a2839897ef12a43374bf5912e216c3614bf38ba2249a5f8c4ab17df040c24e4bed8a2225625f5c1dd03b62652219c4330a752fa62c385830486074a5f3ca5d08992f9608182be9773114c3ee87e10eb2294c5dc86d2944718a45118ab2936b07ec00f81ab13692f8e5788ab297c327143444bdf818e13942364bdd85b623025edcb15125d2f6621483aa97af17542cf4bd586ea0d525e9c8d305b223aa137c26f0c992f4619483270d852f3e08b853c979b23cc5e5c2d911b52f262618672978f04d44d04bc58d421b8407a4bc388720efa5e0c4bf177f17843374bbd8136025c2a04bbb899619ca3a4c6ed0e920f62446c88d0032005400b876a97731dfc2458bb30a752ede1b3800d0e5d2ece1a5840708da11ac06183b507ce2eca5dac2d911952ece1b387290e621a742b18396976321445d7c7690fb52eb616c88ce975713cc1b1846a8e8f0f6435287469753239c28688e4974f24d4499850d12612e962ad8952973b0b9c5c0c2dd11850b565c082d505c223725c0c8c30596231251aca35129e14844a14a358a22145c4a0486992c2139c4ab4865883a109c1e9486184c209940d8485d808600fc24f485590aa216618e868c90ab296447a4851864a1a32426c439008a0efa424c031005e0aa2422c5c30b9a25a2027c09d009d210642088c5059e229a420c2e5059a22aa41ec48102ba11f241cc109057d20b600d882c906b298c33e860711d520c602180410b4d20b606c882785520a9c407c24103a9201e25f87ff8bc219d23f7c4bf0fd717b433a47d989ce24423e6c1b913751f1e2d58a348043207c01047bf90161efa3dbc8070f6d1ed63fd87b48f67209c3d947b190261ec23d7c8230f5d1eae40187aa8f3f1fdc3cf47838fde1e0a3c0c81b0f011dce40b87728edf1fcc3b7476d8ffe1db23b5c80f0ed51c763f5871c807b00b401e47c580622e02048c2551739013e016804e809700b4025404d805a0132023c095006a011a00cc0190121005e00b8090802b0054048402190c200823dfc84d00411ede42480208f6b20f401047b390d200823d8c85500411ebe43280208f572114010479f907200823c1c83100411e0642e80208ee72164010476f906a00823b6c84100411dae42880208e3b20b40104087810e0082042c0850041010e021802080830104010403d807a0082044c089004100fe01f802080b71c7402d400d8e3a0032373c71d0dcd01f63b9807c8d531dcc35446c78f3e1b1a355c79f0d551a9e3cf86a68ea31e7c3a847498f3e1d222b2c7b70ac91a963db86a48deb1edc37a46e38f6e1b8a36dc7b70db51afe3db86be8e8b1f1c3a247038f8e1c0a380c7c50e011b4e3df86d28ed31f343d847278f9a1db238bc7cd0e2d1b2e3ec86ca8e4b1f643b5471b8e4a1c6a384c7810edd1b563c08768869b1eac1a642538f56094a333c7b50ccd1b4e3d986668d971ebc33345658f0615921a6c7270699094e384825280fb1b5403e46c78da601f202dc6cb00b51b16362805a8d571b1c02d400d8d560032354c6a900191a9e353800c8d4b1a9400647438b5e1d0a526c019149903ce01b80f296b7010c5ad469f8b6a1a7a4bfc02f12fd2d2625f8b48831b025c0c640cd804e03320dfc029037d070601481c081eb00dc07a41e78072079a1cac03b07290e6601d8398872f00ec1cb436780560d9a1b2c02b06c90da601583688877026c21d4047804a011a21fc09b087d10f604d843c8197009c0654ba38bda2ad25c0c23717012e760508b9c958f12dc5634a3f8ba628fa522c04314892e862f18a868763010c1d843ab80860eaa1d7c043075d0eb602183ac809f00f4027444d81461132228c0a308a1113e051844e81c700bc07140e5805e0392073c02f01cd09f6050827c850302841404195813e06520ccc09f0331012e01e804a8337027c0cd404d807a01324d9c0431365043601f810c821f00fc0874111807e04420fdc04103f5044e01f811286ff00cc1bf427f814209fa0cbc09f032d07fe02081fe83fb01040fe438380660e0a1c0c0330701075e01881d683ab))) (q (q (ReplayFast.packedGroup 6 0x157c34e4cdb80ca00b40188cd9842a086412b827e99af0b643b74cd584ee334e3148b6a8d0b0c1c3424cd185b61e0a667c66108dd33362aa866d0aa1332e2908a58999304ac0938173032d2a9e2298aa6998f28845594cc58fa61dfc5494cc386c60d6c4d04bdf8c0a181c2c4881697331b2c3e449a788a6269a597c51710a92b8e30983090d092af6252847e8c3f187c30e806c8f1f037c153472b891e15665718596891317cc1ea443587220e4c4ca43e988aa2f7a1dac44b07a50ec61a783b0872b073c2c243658a9e15640bb819486bf073c30f861d054a0aa40ad806c866f224400b80150f610ad60ec8b2e850f0c34309867e848f157c143876882e3181c2ad85ab0c520ed434581710b261e4455789fb0f4e19fc19b864882e318a41da868b048e0c6434485ab0ab6181c01d835f082605c43d387a50f122abc4fd89bb0ae22754515867d0cfe0d140ec83ed029a08bc1f483650e660e5424482b486cb0fb40ec819d06321cac350836508b20ad636982b5057a21da1f4c03b0f1d05c631483b50d12104c1af803b0d16091c0b885ab0ab6181c65486470d9a081c3a68735086a15c44d687d10cfa0fa429c843a886b104c1a283e7072a145c21d43b58c5216ac2ad86070fba1f6c3ef8789155e27ec3d489bb0ae227545158abd0cfa19fc654822f033a0fb40a686c90dee26640df435f8c5216ac2ad860706be1a243ee87df0f121ea45cc857086bf0e3c314835f086a1444445435f8c5216ac303835f0c920ed44ea8785135a276c3e8868b066e19fa1afc03b0c5216ac2ad86070f4e1e943d1878913f6276c4dd857113aa19f433f868b045e0d7c0a682470f1f1a8c66144358b56156c3038ca9111e221c3d387a50f1227ec2b8869f0cfa0d5c44184e3094a11f21dac03b0c5216ac2ad86070c8e192421a83b50ae21e144d689db0fa21a2c33e867f048e330c0a6822d0d45091e31485ab0c0e09341238a2b0f1e1922661c41302e2264a660c1f10429281e23f848102be281a65fc017003200fa65dc525147932c601780330909314e24f8427148915961ab847c89ab026c04a83c110fd0bfe290894485ab115426e421d816e038a0d4c28518ba2f2c18082d910de1fc441988d7063a06a417f856509aa236416a84c9095e13143468ca7141e229c46688c90a561484063807d043a1c1c3e787c90e1e1c541508c4b05e1159618082850f761ee450989fb13b6298c649868d09fa13fc351856489ab0b8c45384c718a50bfe46584bd0976229c17188d8835320cc3f8886f06020a140d48b9d11b20b543468ca70d16283c31488d509aa1f3c3e4870f0e2a0bc4179816b0d8e01f44c986ed0e0e312c15082ff018604e422a86d318562cac46947198a4223322b2c7190fba0bcc6538a0f02d6264a16ac7db13f6298c27588ce835320cc3f8886f06020a1429b82d511b206a42b287db194e283c26a87cf0f921c3c38a82f105e605ac363807d0dba1c1c62582a1014e05041a5c2db019906a646588330fe221bc18082850d1a1f743ed870f14a627ec38b8a630cfe324c17882f309c6051430686070a021aac36486c509ae04d436e86f70da606a40e086a505420d2c05e8cb11696046424888cc85ab232c3f8886f0a6e32ec346850b05aa0b8c4538bf1119a32f629088ce89ab20cc3f8886f09aa233a65dc301050a1f743ed870f13f61c5c531867f19260bc4179860d0c0e051435586c90a021b7437b84d70da606a40e082a105c632c2589c62b07162c4a65cc5bf11a5068e0d181c098a7232438dc5cb0cd51596180828513f61c5c531867f19261354179860d028a140210ec45306020a14531867f192613fc27e86070d561b1435186ed1326329c3ee87db14a61b4c38b82f105e6087409c8c530016123c1c7856489ab149c2928301050a298c64984d509de13c417986a30e36264c3f18ca6996f1b2463e4cb58f921c9426d4cb38e361f52658c13502620332657c46f195b27ac33343c38786308e1a783808d5b031c611452d8d5a14b2655c5310a5e303a654c09b01321932653c3270c5a1a2a652c1550ab11ae6652809f01461ae42ac4ca5813e028c2ab4ca3807600dc2474ca1887630de02d875285ff0a1417f8c36993f164c330848a993b176c33a4c9b9926326453784f90c1a19f264cc4fb192f0c143404c7188722acc219854109f631c2396c3690e5a1b1264ac77b167a10cc5374c9386062f3e307867e822f294c3ac8c15022e2a1255eca2b0c0e2af44dd47a18eb2294c3bf8a85179e3052319c7a10c65324625a8bee83b7158c0ed8594991f0d441fa83808d7f1afc3624c8d88aa11aa1c3c3871905322e0c4814b0a793226253847c8de71bcc0c64c878352087a59dc4cb0fd50e36317838d167628f2642c37b0901320e22e848a990309cc307864898ff2fc44434c7d8f32185263dc453091531e621c8c778c52191a3ffc4cb0ffd31d608184b7025131ce392877698e306143614c6f814e0be2636c4bf187d31ae30b85828de71b1c3794c638a820fa429e4c5f83f2169a1ccc045077e0e641e04bc3807600d45e18842944b175c5124c5d979a317447488e709ce317c6314c69860619fc11482f084df18b41374c6786520c9c4c94c658c261f32631c8e70e4623a262fcc5f0fb5318643a80150032005c3cf4c5f93f6280a62ecbcd05b2) (ReplayFast.packedGroup 6 0x22641c185e510e2027c04e80e905d62a7a1c1c1b7139e226424380a3013a01841e983d5069e29b41c14abb8146027c28585170aa22242536c0a1013e0274040807f010629b44368129025602dc08980df0e3a07dc630821705c221c24e7c1b71132028c04f809d0bae273c1e983d5110a0e141ab845315761d8c4f0846f017a29b458e4abb88a606dc44c809f013a123c074869b825229b443641b7890e028c04e869b0aca2aec3e087b90f2a276c52781b715ae220456a888508a6122c1c283d30bd22bac44e4ad7949e276c41580a30142024c3f4838f14ca124464f866108be117431386290c5e1a342cb889d02da185c5f58b010cb106de44a81b71a4e138c4488d2f11492b562c6848715aa17a41bd889d15f218a464f4abb890e19ac34dc58d0146027404185a90b7234a4440456580fe02040418521111906de69388910a2e2254693889114f21ee452787c10f2a1eec4f08a190b5a027c04e86691a6a21b469981b70aca03a4094456594f21ee452787bb143216b42ad80a30142124456b8af90c4e18a41ab8abb113906de2ad85650aea34b4448855b0b1a121c0db81bb10e234dc1c7888115aa17dc34d4d37949e276c41580930fd2122c2488597193e117c22e824f0c5e289c352816d0da134d644a8a790f72293c3dd89e1112234cc2b28a790f7628642d6855b010201fc0418575111a29e43dc8a4f13b61eec2d6855b1056024c3f4845b002601945bb87690916094407680eb034210d2699c88508a6122c57c835708d634c627a88a49a5f145c41580930fd229e43dd87b90f86284c4fd89db0efe2cf433e8a8108b2289c30986110c6230e43614d2d90ea34ae06f847e9a4f142424380a3013e01fc0418d269a530f4c1d883d49a4f14d42a84d2585fa23d2691c2c119c20afa690c01d01c9347615482a502b6347268fc2a9054a16142c3815b07fe3476122806c9a370d7c2c24d198cfa1a04306830514dd327e4df8a4f193d345e2b586149a1f12a423e46c78802057c036446388c2118a208c72709b60b54346841102d2029c0a082510d8e1b444c986ed0d4a30ac09b82910ed1267e288866b0f761ee43e18b7716361c9c4ed877f06c60d8416a868d183a14ec0b48251133d29de2ef81ef83de1682217c61114ed051e219853b0a7a10bc0a386c299b721e400b801500321ed266bc02b005215e2668c7ed10d61b22655c5a10b3e0e6c0fb80428f0721b400b8019002a1e0a641c2750d850d161a28c82801f003c6554cbf801e32fa30fc00f0c3d0d7e007835e940f003c5034c25801e3092607c00f181d021e0078086810b003c042403f801e00fa044c00f01110106007804090bb003c42e4043801e010a418c00f106129060078a408c37003c30d4b57801e2d5a4dbc00f136d01b6007806c99830ffc1c04cb18a421a225efc3f507bd268611e827e844b08dc112484986c22c6a411c5170a751f364dd87cd036a268240fc5f30fed206e08d846e902f17d433c480b8bea2702401c613061219fa3fbc4c50cdd1fce1c787af88b61434245479f875a128a358c45b0a42299234fc5270d1911662948a3c804305c4010406588b60192204c0e90d610196290848c80c7102421f40338d76011a018c5370d3100be0748a46805b0c8c36140138a421a32008c45b0a1a1232007c0130022003c01887b7005a11643d7402d8026004400788490f3e3344031802f005a2f24261812b024e32c40b9854d032d00c601987cf14a62abc509881b104600c4008800f00262124668879e8067004c008800f10921e7c668869f0f221d8c6878823006300cc008800f002621243cf87f700c600bc01682d90fe6200c01840338022003c00988490f3e1fdc5ef8817057e0af4074810303b2202c16c87f319821e040198a2b0bea207a018c065005a00c410882150bea3442409c4f51511200e15d8121024e05d426481968d3f0044007801310921e7c66b8d0f10461a7c4018cda8067114c019802d002600440078c29091e204c1c2838f0f5613141e848038026004400788490ce21e7c349881319f61eca34fcbdf102e004c007801119821e0450c85f50bf20084401869f0f6533063fb802d00622bbe2f18cc090372f7c40b87f7005a00c453c881b1a2e1fcc0f88aef0429345e5ef88171a2b171c335416588a6123a0b1c16302ca1a32688c25904fd338613181fc97bf004400780131a1e208c424879f0f6633840108d1117be16a42f785d50ede1e04689c62916d709dc1838b6a96132c242474d11806600c42c34d0f8022003c009845990920b743cf428f851e11643b447fb880e10fa3fbc7fb0fed34361ac89a09a170d846678a669a130e3c21e4ce1806600c46704d0781de3052682c35b08d5340e27586809a031154275846c8ff70b143fd4cff8fba296a67ec4ab090133ee27a8a628d7f1afc0234cf98dea0702209c4130b25315e275852118ad0e2e294838b091533de0b9811299eb178c33a4cf38d1a283c2964cf18c6a07ec2d04cef87da19f25e7c0a7026d0c361868bce951f2a3c2474ced89fa19f261cc51918711fde42487f699d70ca45c8414d829a05245424ce98c56146c3444b138a522c4a673c2fd0cfd33962868ab297bf00cc0188bde99c727ec671867c985b18d46164ce393c21da42b4846a99c3185c2c44cdf8b4a18f40fd4cdd8aba)) (q (ReplayFast.packedGroup 6 0x16ac2d78871113a22045a488851422132c4368add914a062c27a8aff15012b6e2d480a1013a2b6c45085c70b5a21c452f889895b716a433a84b3110216bc2e48899174221c256bcad115ad16562ad859495af2b5c44c855b008e1a2c3ee8aaf0b2a0764040807f06660af256bc04715ae21c45d088a10e261a2a56bc68b0fba1f6c50989fb1a2a22844528ac915b619fa564c607113a176c5994ab983560752554c60b14dd2a1e18f855b0b62077c3c98594808f21e40238061859a21c2023c87900c6224405180a1010201fc0418047113a01843138aa9114217d432c8605114a223427386b512f928fe050809d043206ac10b497d8a22296232ec0630146028434b865c80c321e44be8879063e1a2c023889d0bea21e4050809d01021f743f0877f15720b1443a8219042e070c0ff806111122a1c51f88849573018c448808100fe020c35c4a8795ee0b3c4364a3f94a617d44bfc4530d371a6c24540618bea159c0318891157201844428675096e229443684f51525011e43c804712fb0b4445047a396ee2232023c64500c6011c4be886d096e1b7e34c86728d73144444640478ace1ae4442887900c62244444851708a6011c4368a8d0d7b294c67f40478ace1ae44428063112222242298517040221e418f80930fd2045436f84cb110210e42e0836112fe1d543bb87a30e6e11ac2a083c1067e011c3058c010d7925fe03188910a2e276c527869114ca122c3138899070a178c2cf46b98c8a21e403188910d72220421c8061111225fc43684c30dbd25fe28b831f031628243bb854080c31424050809d0102017c0308d0f09522d2c1c0801f069e127c57d867503ae178c0ff82108d73018c29ac4bf0bf22b22031c0630d722282031c50900c6221451f8889169614d443c808100fe017c041806112fe15561628c608a6b28fc29a8693113a22941578555158d28fe04f85090146018c44284bb15da154235cc063110a027c04e82e905ba21b443a84bd15c1155669f897c8a6b018c44286b9094a01fc04180a3013e142429a85548e431a340b6848c8cdb114c58d4063914a19b46a384b1098e222444084530e421eec4fd86bb13c2352c03146bb861606de27f868080c71c843368d470962222422988a515ba22843dc8a0d13b606dc41580930fd2018c35d86a30d9a34f456b868b113218b444e82e705a221c443c85df150d1c863368d47098e220456e88a11a922bf433546bb861220ac04987bb0f7227ec4ed8a0d0cfe1b34309860f0642225444e868b147e18c444c40638cda351c26388810962222456e88a1036e229408a853701261fa435d874d14de0c2417382d110e2011c43c8063113235245b28a8714260c642ef889d04ea1c8464140638b720e3c33587bb0f821ee44fd86fd13b619fc1df860f00c5352e27e835d08d5351e56e88a1036a2a844444add95a22b720dbc3230cda2b744508d470d1a1f745298a13036d2b7604f866d0992142405185510a162b743464b11813e027402e812b025202dc0734add8fb627ec452808100fe020c44684eb15b906de6a48899036e22242588aa0836f19b422981b714ca2c426a4c66b05a20b9c2d48879150e21c26a3c08100fe020c293888c9907229429b80930fd21bbc537818d06120d02138c2711905351630782750c91350e30b88949a8317543384ce399c60d9a539c5db0f1519b6539866d0146027c284855515db121c576466d914a020403f80830cda13ac4464d3f8142027417282db10e221d45d0889902e222540e785ef04310cae316832b0d1530d6076852b0919105e20b8c34941b293c4ed8a0c9a7b20ac04983210646264a336c08100fe020c336888c95af20ac049845913262b4e1908a9f8c621a2a336c09f0a12028c5398487010601fc29a8551114a114c436866d112a0ba445084c50d2622045a1889c8cdb21b4539809f0a12028c243808300fe14d42a885210cda0ba4450466d94e6114c452866d1a762b4a539c86d114a028c04f808100fe020c4448509161622842578a9f0aa21a4c285889d111a13ac22a8ad7112a115427586750b5217b42ea85ef1102226443886290d121f743ef8759155e1ea4680846b03b632041ae835914e534ee3ee87db0eb227ec69cc45d08d534de5318d35946e340256bc8a5153e1a4c44e8ad711322ae45a188809a6721c433581cf0b520862697c1cf054934b631689929a4f17644c54b37945221c2550c2d115420ba459b433f867e29f261bc5c506c207925f5c2a9016e2d5a0c2c1850a79079633581e50ae92ebe04f809d024203ec5544b1d986e10f2562c60715892c06275867c95f31e543ef8a8095af05c44524ad586c22b162b88abb935a1f4433e4a9f895e1ae2536c45b175e004a36fc09f013a01fc36f469b870a1e2a0dac69b0b52142455d866b0f72276c52c88790d3616a433587b913b6142455d81b5005e1a3234dc1b7113206d4074869a939f0d5c2c1469b813e027434d46df825604a405b811288bb0d5c36f867c85d7181432c41b5810201fc04182eb036a22040db88990daa1f0c33585c50b9622541c1ca3f11390bae032888c836b06dc44c882b014602743f483b3139e22542848abb070616a42f285dd0cd621c444e87bb0f72286452782eb0922123456283850cc2117c22e862b079a0e5c1ab87330aea06d435042eb836e) (ReplayFast.packedGroup 6 0xb02071c01b01c5058e0238d42813f2d5c5f5801b1a45024e0318891010201fc04188a50c1a183c35c806311221f74674877b1056024c3f48b3d0a821a2435181631a59017e3e787a10fa501760318891013e0e0c44284f50cfa011c44a80a1013a1f3c509805d11420b9c699405d8f9e1d6402f805d0f7a21c417282cd158e2a1405e8317054d027e1c1888500c6224427a809f013a020403f808318c2142416c82c50d0a0b6c43888790f9e21b45638ba10eb2294c58884cb08a62a1444c8881017a0e3c58445098106020403f8c61075f0b74450438380c622440238895075e228459388810706020c040807f0f7a31842f7850915ba22645858b4b11120e3c24183750a2e28fc38e8afb01d2124453a876296170ebc45083831616011c44a8b258bde2b6a585c383075e22843de805d01c602dc57dc01b00c62244041808100fe0e0c1d788a10f7a318402388950bde2b74050809d173e085c25481ff11120afc18c8a270fb629d64fd8afd10f91ef602388950bde028404e8b0a875f01fc0408083075e21b43de82e318c1264628d8a3c875f011c44a83af070626440e2871d01a62eba4c8c083010201fc3de8c61075e0e0c050809d14ea034c38e821103d2264253ac083010201fc3de8c6115ba226403188910706011c44a80a1013e02740958219095613042d485eb11122204335889d071e1eec3e0843913f61bf41db8afb14e92c8e06f82a88f7b011c44a806311222c9456e889916461ef2592c047112a0e0c0e78b25166711e41544b2580c6224402388950706073c56e88990b0e16a42f585f10cd6227444087c108721ea463b43af95ba226403188910706011c44a805d003a0dd41d78b390a1211f42418c890956220433580e30f82073c3d485870bd631e444e43af808e22541ba86690706018c284847d09060ebc0e780df0b0e17c426843af808e22541ba8509090611f403188911112007456e8899010201fc02e808301c6130444083af0b722f5433583d70f761c9c44684e708b6143426d4afb89c61a12556caad0f912b761c18047112a1764050809d10fa2b744508ba110f22bec42887db13f62bf443a8b0b839e086257ec3010cfd2b761c18047112a1764050809d010201fc0418219042e073c0f8899118c12b6e26186748707011c44a887115b62b7444c8afd114217341c14afd90e22b6c56e8899008e225459388810b9e0e0a57dc0631122145c4fc888895bb011c44a85bb0b7a2284593888095b72cd4450806311221ef6040807f0106223427387bc95af06b40ea4ac9817a0ab23b2c9e114321d9253dc1e905791d965c6846a8ae70d8427a8ac4833b157c0ce857287630bec153424d8c621a2c1268594836b007407140f795be1a2a023c0631122028c050804715ae189c0da80f711122b6c1d88ba1113218a42ad889d114a17d432c8a7b0c0a06cc2b98675135a12a43e8888509e713d433e43b190e2011c15781b501ee0b9456340f7876221b43b284f3110206d456b8627008e028c050809d17422264314855b0b5e0e3c44e85f514f6196410b81b30c0a076407b85728ecb0b9443844f3890e06d456b8765100e13ca3b2c06311220ec4436818b0a2e011c56b81b5110a1d9431380631122028c0508ba10bf22264314889d114a196427a86050a7a2a8e565867c8ecb22140318891076221b40c58487008e2b5c0da86270ace1d9403f88990c5222742f98aa3003a007c0878d228ecb114c03188910a2e17842cf83850916294c3bd84f79a6214f21d8cad7036a189c0318891076222643b2889d15ba221422988a5159213d427b8b43070a22042f0859e95bb018c568c69917911d960318891014602842ed86590b3e2294302838509ee221432ec4c3193913de28b845309ea1d92244cb870cf90ec60da80631122145c2438ad701460274041858d0c52227445284f7110a13d45528881099617cc24483b107a513de040807f0106130c57b867518c217d416c887089e722645a48b24836b018c44888a115a222642d6866b0f861dfc3dc8a4f13b62b5c3138629113a1974318862f008e0abc415809309ee222428b81b509e62b742a08afb022a13441d9843d0e9a2bf43664afb80c6224427b88890a2e228456888990b5a19ac3e1877f008e0abc56b862f0c6218a444e86270cba1ee452781b509e62b742a089db15f62bf61918a2695f720ac04986d1040e1b8c3a98d0901612b7603188911056024c0c581870da21b8c058838f110217dc550c2e710e113ce2d6866b0f861dfc3dc8a4f00c62244415809318c6062c0c3886d0da21b8c058838f11021304442845309e61a1e1b18b1a89ef228458588a11542011c08180631122228456888990b5a19ac3e1877f0f76286456b86310c5e156c04987e9096a12ac4408885186e299c27b82310d0e34f46088bfb0d452b4645080631122011c56b862715ba19ac3dc89db010201fc0418ad10d721a3227bc36100c6224433587b913b61eec4f08a191056024c3f48afb1a1611cc23784f70cc21a3450789bd0a3a08c460f4afb813e027405e812095db146c6234add8b52171c59b4ad7808e2b5c2d48add1142171c2d685bf10e2226444e863514512b760238ad715b622245768ba110e2172444080631122145c3ff880710da2b744424aed808e018c4488ad715b6222428b88990b62)))) (q (q (ReplayFast.packedGroup 6 0x363e05b803e813b13d44ae4021802a1ef404e8017004136360e582a49b1724040b889049b130c7c47a4d8786020bda6c2c49f016e21726c1cab1161933de48e8325121120b6095882d19ee049a6c0c31d12390b2e48082cb11d535fe0bd886c9afb2a0448749fd93fa19aa6bdc93f08a625326bcc90d0352238a0aec15d1aef057c155417982f605e405d80849aeb280c48a4d6392d225dc6b1896e9ae70fd41a8837e9ae3245c31489189adf0b644794d6d921e06a44724d6b81aa02ea6b4cbeb05810e8e252849d093621b408483a30085359e1a783aa9acb0b7416289069ac705c44b94d6180d201ac18b4d51920a0b2445e4d4f8d1a1a2c6a786291aa1357e62e891c94930a14524481b903619aa073c127025205540734d5d91da356e16d88ba9ab324ec22989489aaf243c229890c9a87350c49b4d5592720cd44a342c791b6242416388f29aa7253428b89629a8f351c4a24d5192ba145c4a34d4f9292145c4af4d4d92da0e3c4954d499296145c4b047138e261a326a3c51712b5350e27a895a804300843b94d3f92e213ac4a94d3d82562e7c0274d33951211ac22a894083d7070c0f54d1f8972347a698c107094534b61ab8b168d7f12ac69541898312062c35f4cfd81be33f25e3c5d90b4104c60988bc696830d845a04d1f8bae1002426c8c112ea21344b14cb399660bca08fc483023e11f22a3c5470a8a11f268ec3a70085346e16085a71a17190431f886c8deb1bd43624d099482196267fc2fb13ad33a61d383a9002a010a3dfc019002a005c3df4cc78b9a23523fdc3bd0ff60f0265fc217042a08ec13f4c8980da0df423e4b5796ae039403381d4990f16840fc8080990712f4588847e98ef07241544c6583a22fd42c4439d873a1282561c2790cb12a3e2298a8f0cd50cee06d82a6866b13d419d83350d010cf65618a26866b145c19a833d15fe289a19dc4f50a2e1f243e989db0efe289c19d853c89bf13ac26f4c4f8952126a626c5f9097e19d2623c2e905a222aa61bc1c50b0d309609a8c2a97b316845ec85a4983f181453f42238446005a607c2e7119930062908b068d8f1b1c46985bb12c91b1e2d685c711a9011e02386c697eb011c68e4bd5808e347a007c047001d187e023861e86bf011c1af4a07808e281a5d9c0471849005e0238016802b011c00a4019808e0062520c0471481186e023861a949b011c52649b7808e26da025c04700950136023804c9367011c4d9406d808e01b25d7c5dd0c760e7c2d14ba1802625625c6c55b0b5a15c25c4c1570f1d2e1e023801918992dde02381cf1a352d363498b4c9693090459cc15f062d2cde29d8c8b16392cd60238019189d1e8e02382c10b4a1e8c2d04b27893a043605b810c9623011c281850500d92c2e3488b09956216523b6c047002e005400c876c8803011c1bd8c3f0b06161c41e8401048601b257dc7950fbe18a45404af783be16f42cb4add88420d4c1ef42c382120b0a430c1c510c12b56045808f07562b1e00e810e933f16b45bb84e508aa18a44cf46538aa6194c2a84aad82aa0652550c5d30b4129de2d688ec94eb09ac10b4a71820e0212411c4f50a2e2a9422987dd0fb61f843ac8a5313f61dfc5448a85091619f4340882306c605241c9861316390ae6192828b057128fe2298b4281f303e40424a21955a19f250fc17111dd08d611a827c939f050400649cb86c22b12452cb0d05da339a0f5c1eb04292286257849a913b109c03f4899834e087a44acce711230bb442c48898be613141e548858a1a14ea440c453173219f243ec2c510eb0b6446248719232181c48a486d808e005465f4831971224d4275894e8eaf062c3ab8a68905707b415e4199832e06640aa8049024d1ef60238017003200543d947a382f626ca3c0c35707a1099613280608cb7042c24e4061808e01822b9c661176515962d7855b15a913de2e08572886b00ec21a41a9852a06a21d7c81917e908962d88c64835f18f453b41ad8452321a0b1c25d035d028e0d6822481430f4420d83d4813b011c00b801500321e02041cb4311ed02064e58047002a006400b883080ff011c50f4061802e303a02ec93f18522532023c09d10da020c040807f00ba31841d780611102011c59d8894813b020c040807f00ba0b6c630409386f6120a02ec05d11422a840308881008e2254050809d039e17c410c4063857a0c64345405d808e2254030888100c6224459385ed110a2e8c59d888910da062c049877b0eb22294023889500c6224402e84f50c0a273c544409380c622442b284f680c3196c450882b10ea1ef443882e5008e225432d88a100c2024c2f3882b10ea22940b180a1014619643138063112221b45638af70f4520ae32d88a100c2229404981630142028c02388950bce1964313806311220b6c33a886d158e130c3d1ca81110a13d42298d3a80c3020403f80830aaa196c45087bd00c1196e049816300c6028c05086690cb616a434b865e8d1f139c501465b80c62244334809302c6028c050808100fe020c34b865b0c4e1e8a049c8a5012622844158899113a18a40318891010201fc041888d10fa14442738cc70d1d024e0318891113a10e4452805d012621e6509871a9057018c34c80471a8222523f4c18714e11e8651088228e3b1444273853a8d73278454445098922271451343838206) (q (ReplayFast.packedGroup 6 0x21b274bc5af137911461e983d107f2114271ace3512e12a762f78a9c9d273a4c1604e9592162ff44634e9380fe0afa748c061197d39ae735896d11aa173c4944e8f858a0b344614deb95be37aa39ec1030e793a3603f82c0807f00fc02082c089e7156c2d789e4813b053c70c896512da25c404e8607150a28dc27946cf89ea145c34686cf15093a2e3ac8a6a96cf24044b58d471d1622e2528c45314a1053e0a789388c4318845b34e8b88a613d454d4e8980ce07444db4bbd8bde2dda54bc51709ea114c5318a970f9e1f243e9875914a6276c3bf89a3194630a452c8e77177a1b926f7c3911bdd3a1e1ab8acb8bce31aa21bc43709f214ec56586848e5700ec01b80390e553a162658a109c2f385c4a24d8b9b162422741c4c50fd52ec61458bb088bb13d44f089fb08ba204a740c5f116ed2a760e78e670432085412b81fe935f27844fd8769153a26ba73fc5f316f539f64e28dba9cf716d43ba4e5985b622e25edc66117b625d26c3ca370cf9346617688508f57005400c80170f550fee1fd8450972f131c2258b96837b182c0de89ba882311542084b37804e2cda3e6c5b10f99335e6498d189867006c72c4025812e009226fc45509bd10460138410966f2ef459b4147977a051a3e6ccd70f9915ce01d857283130e4c6194025804a062269ecb3b1a792f7e2d6824c8b2b16c42ca488589ca22125d9c2851b0d2226225888886a307e45d9424586a22f7a023c245008d39e614284f51732298a73bc5191ceb061c29e4691864218c43484e73814e1dc2738c8e11cdf0b6c4574a8d951a240a5cdc65f17361132736c6e9027139ae73585bd0b6a235a735c92b0b6e2322734c8b111f20b4c4654e6783922f52732c4c90cf1398e2628a10978b0b14387c2cf115105be1c784530e1e294c36982a11b76123c2b08563018605bc5e24e6191f20b3c4584d8392ea394c6c187c69cbf132433a4e41870a10b41e54e1f82e606522b7c56f054138664b1895b1c3e257227bc4f70cc22d0a0a7ce19126d02e605c82a70552358472040e5848201b205cc0b9029e03924d7c665135e0a9a72eca97118132b62ad83611959396e2de88d29cb304246914cad995a11aa72bc5ef035139560d488ea9ca718a44ba4e518c52259a727c4c901b6064c69e4e2f802a38ba726c1b3017a0aa26e7cdcf123120b606f84c31059392e264867293cb0d8415382a5017a06cc4f24cb38356010252bc38f14ad03ce0798a2e910313d4440431b85160bf4673831b1965304e609894a9c932414723c2cd11ad39160e782a89c870ba44544e41848205440364dfd87da37f271fc1930aa138f616889009c7705d40bd81289c73181c6734e378cfa1a0417e88709c6b25b44b2809d0c0e19f2719c4f5127138c644b809510fd38be00b80190ee538b648b890f1216355c5324dff92e236ec49f4de9925e37a46ff4e2b8a7a389a714cce71b5136fe4a68dbf1406243a07ec0fd007d389e50189129c4b2ac43e3423d848208f410847878ab61e1a711c2dd11d9388626380db03262e5270fc17112bd2ffe4ba8bff123938760aa8157054d386e4568a031181386649d8171127d385e4a48171129938562608d2a9c270e145174e1188a623e219bc019066d383e00d80e49c1b220c1b084d49c17026c04b85429c13216446f409581360254443838f077d10be21786611a95381e30983030cfd350e6a18d749c0b0a1c5374ac983662b22701c0d10551380650189169bff280c48547b18f6e13d43d8402d864200b259ac62f0726164a4c7c6111bf6263c2794225844a263c401451b802a2cd227dc51b0a3a264c35184fb06161a022cac1dd0c6216526fec3f10ae133be4fd8a190c2233bc5c64ad7807600e42cb430f86421a2a0dbc30f036d08de11b8ad6805b1aec016414d89fe05343404dfb86c618442b84c6580d631926fccbf51ac20a926fbc2e705d2229a6facb0d121937ce27f84fd14dd37c60e7835f0b1103ee07d803e8afb15f430e8bf49bdf15842c9443f840e1d4c21f4ded86020a14178443f877a0efc1f3843e9bd71a343448dd50c52374a6f4c92f123e13d44924de7925e0e3c4a646b58d6a1a2a5c3c015170d134623e848301be13426f2c30711e1378e49a8439123d077e46581df11f1378644889129bbf130c6954ddd91fe13d447c4ddb863e241a6ecca59120136ee2298a6493030b444c049a791de252449d8dbb120a269c45e4dd7949e165c3308a649bab0c7c4824dd3863e240a6ddcdbb127500860438089010a00826e8c97112d625d446d8909150f18a45434dcf82e224526e6c1f90579372e3ee88549b9306a446188a905a623726e3c8c31b8b0b3446e4dc391aa0b644764d519aa223ba6e0c27715c9027604e89389b7f36544a64dbd91a20b3447f4dbb92ea13d44af409d813a25c2448c891140536e648d8db794060bb45864db58d020bf453188de9b670bf418388de9b6303fc4364daf8c4e2c322a9caad0aa536b648c81a911dd36ae4e487ac9b53247448984f51219369e18e89169afb2c346be89129b4b2c346c4868a9b471b3c4094da185e205a409c4a8d928e2a3445d477185ee1dc41794d9f91ee29944814d9d927224c4532891e9b372ef44474d9991b2365e16689069b2b250c27a8930837f1bd40df4b1b9036052c58d4d9384ee234a6c8c28b120d) (ReplayFast.packedGroup 6 0xb944674d099a12250a692cd251b13176c7624d6b84ca282205bc827016e2d5a692c5db0cea099469284c3141134c66ee89089a4b09946788d251212139c47e4d2584ca33c416788c109ce22d2684c94d09ce2502678c8ff059e22da66fc9db12f932ce00f8bd8995723f416788b498a72304167890897cf1cec6044a2597ce2892606c89111592f9e2ed802310812db6460890912b2062c2888aff12f92d6e49a899708d52a6e0c5853d0eee276c54d8a5911f52a6e0c581150a7a1ddc4ed877913f61dec3ac8b67153620ec3fc887711f224245068bab15c600b45134a25833628943ff88409683250c2298934944b099404085db144a36f40838517144e1f7434dca530d3528964a689451b2a24c44908b411b7d167628b8a27138a31ea24acd25121109962ed81fb8d2619c20cdc1fb1e0e24c2083c31d1b110416680846f017324bc1b0896a810302040e48c0c8103176c040801d020e1a4c0cd80b90cea3b1431a8bd7154232ac1d3834f074a07e4267804f0b063bec0c78a408173020408285db1be6314c05c41fb9e0e2db20cdc08106ea2b2a088c8b31526250a083c5db0ce104161a78aca8173337c6f940818bb601045de8081011602e40cd810519e102e6040808d0172176c7448a4100da160c1bc83ab0f15020605c85db00822ef4744810702220204520806d0b060de46b38b5b02a3023c13e41118b423ac431e8014820f37cc31d8ef48103176c02080b90b3a03545de85db1d120a9c0a880bb020e2cec040811104c63732083c3ab011e09f430b8b5a8173176c02086fb0172041c212801504ca0e8475b86170cb2195c3498be6820f176c37d8bbd1d12022c083827d03f606040cd8a2517ce342205cc5db008216842d2863d19d2041c16081810336290419780b8833704ec6b541818a6212bc24e40b98bb6160c1d08023193a041c254849506fe01a40cd80b9030107ee083859d03f634c40bf82be831f03fc0c780db0241314e5aa8651072930f62fa8674982b394c3444bf789c6343a5bdc4a918a626e2554ca45189d26ee2618ec88457182455442038d322fda0cec9bb0c9206741158203037d28764af8aeb12b92826418895912c6139449f4781878e013a1cec52f07391b8666e86148d9f0e143c0403f8a1a14dc4ba84e7007e3a14495834312762a94788896c8687037c2618b230cea082c10782bd16f604aa01fc5670a6e00fc568801f003625d4273850d12760d0c05e82a705520bec6598d03057a1f2418c8a0886872a1436787550632293c787403f8ace28744ba84e7055e045422d850d103a217c41380bd01be034449d803f150a0d0c3aa872509b61374542875b135a1d545278a51182a30f4206816701ea1b843a28c2b1bf60f62787c2bf057a03a4614893b01be3c3a788c5e31d893c3e530882696f738ec56f4a1d8b522dec50e4f0d9c9a11ba785ca8b1e132b9c5864735840e1cd42298c1509161b940058396879f0e6c1b783ce8d6724fc4a6895909ca1aca781cf071e0611b2783c45508a62502782c7cf0eb234ca781c83109ca2562780c1c303d2085277fc0e10cea0aa4153857f02be12125c4c0e109862e2409540258eb6278437e8779078200942a14ef79dee24f2379c2cf117d01864368061058105862ec8394827f058409f86f299db18346764efd85fa237a77dc0191d8d3be62f186709dcb1b542474df38ba6167a66bcc931be6335a76ac13905ed2f1e0f88bc682cb00ec01b816510951cfe3b4873e8b9b172c2e688c8997300941e04845908a25cc7728966908b211465c88d89da73b4c4b989670b8a24aa769ced51da624b277bc92d06c225a24cbc935132e256a76ac5bf1da93bd62ea84249de700dc3724ef18bc607ba777cce712193b5e76b89290b8a25926f1cde312753b6676c89290b9625b2776c95d126a24946dd89429dd724d454289429dd3012413c4ee7809234a2772c5c711ad3a8e46d860711ad31464b58c5111b528ce4b58a3312e125ee6b2897b11e130de2f88c3687db175c75143e787da0f9c29d4ee387360d52770c8ef0b7e23aa76fc04b079d095612a80a29dbb18141ca4edb8cca0bca76cc5b30b7224aa76bc5ad0b72249a121c27b0432090c32c4ed58b96249a769c5c112d13b464ba8a8b11b53b3e2e285c711913b361cd83ca832f07c465f415985b2229a0aac19702aa056423f4ecb8b862b12764c0d30901271e2f689c683df19040f74ec787561092762c1f10f462d92761c8f51d830b3c4564ebf921624642e788c696af2d5c4134ebd91b63aee17288c095bf38740cb442b95be1a22213c4270856167a75cc4c9173d3ade12d82570b41098612e82610b413ad645e82df11ad010602080430b492d9e49b8b6712b53ace3308ac49a8f24dc4a28d4718f510962d282650b3d108621284210b3d3ac62d084290b49399634985f51cc93abe75388c09cb716dc5454b6b8b6e2daa4f4c9e9124e396c4b24ead8d1a0bb6176867e9d57007c5f44ea9922a245c48c81711239384670888fa9c2f385c4a34ea7917622f40b888b89d4b181c2b24ea38b0e090c2c14ea19b16240a50fc8ed11e6287c4754e8d902a215c44986c29c57040c7468be484f309e40f682169c3713d470d818b1c553a7e46d8e9d859a242274bc97112d6156c74b4e9b8bea008a32fc65f0caa096c13e4e998216))) (q (q (ReplayFast.packedGroup 6 0x160c0e8837d00d926ce070850508fd22363208c5e884b109c21248798bb22dda15cc2b912a121b62888d1890bb1444492463f8c7e190401047bf9c7601fa269c4a3093a0e8426942b98b7e2552044c17f157d021e22d82b8810b021404480870041186633e85211a31058e31a806b0c3219641f9860302c627423dec1f10bbe27423dbc4c913851ed649e84eb12ad18f631e863b00411ece00784a28f6314844ac47ab90f21f723d0c9510b86233a3c1c96b0b86236a388c955129223bc45e895f12ea14340c584e7159d051e3b58146802f131c024801686cb32941b241959c3a06522c8c013138a019215cc52114aa004a0f1c28b0e220ae42c881e308c61b2a0ccc04917de040c5558177033101065e3804103e2349c4d9817b05811dbe2e2866a8ed71a24128868c8d7b1c0c35081350ee115562f88a388a371154600445186c222ba1ffc9df08d90ed6575894684ff2194228420d93be2d3a021c60716fd00f601184b702ea0e0c081820d0f021282010c0150f6a2e1a00cc23f04fd005e22585f707a500564368e9319b6146c0218019002e005401e8e910bde178c010433780ca14845f0406188b6148458a40438d7a005c00c80150ed6006400b80150aaa0ffc3d585f3007a010c25f83b5066e0f4c216806119b625f43f0877f0e3a1eca2aac06119b61efc00b8019002a010c01e83ff0f560ed419b87b70ede132c2aa87828edf005c00c80150f6e010c01e83ff0f560ed419b85f300c2336c1e9842d111a13943d0897c8d7b0ffc3d5801700320054021803d076a21b425985330941155607786bd18510ffe00c8017002a0ffc2aa8e2f0f621e0c57c8b250edd15562aa87830f6301841678cda8ee71a4c25d86788aab159c1ff84c3187a005400b801907fe130c42e806119b600f441685548a370b3428d43ff802e006400a87b707fe1dcc1b0806119b62c7c34987bd066e1ec43b58b5388aa2d4a58fcb55163d2d4e2358cdf0ea92c7e28d8af980c20b3466d43ff87662b2c00b8019002a1edc4468af918c2179c0308b770f7a13ac22a8cdb06ae0dfc1fc83ff08d601ac3aa865f13b61a4c4be833695f301841628cda8817179c20543b5898a17cc1da47b58032005c00a82d100c21ed256fc5210c522c7c3444a8592c628245b64a75871e2bec3e34a618ce619d42fa8698946f0b144794a2587fa2d2a430c4c314211f163e2809104211e6e05c8c8d12b11cbe51b8a6282fb12640be842488231044344417598ea2f940ba8ade8dc324cc4a78959141213da30aceb316850b0e02583d48083349c1d381f10bb23ac45e382c300820cc44308e98853710a41e9400b93f6278422a8d030cfa11ac119814907de29bc355805b0dba1cbc3cd86150016032c14d86e10ed1002e00580a919c518564f0845508d60fbc1b08614881f002c05384df05aa103c1ec46618c5216d44bf85170cc22c524bfcaf90ee91a6e2618b8919fa34ac1fe85068cbb22ac16d88dc8aef144444845439b121f22175cd2504ca02042ed8c9d0cba1a6c4bf8a3517da008c28888b51222020432e85db1a4a280c3ea86b70fa61dfc3e489db0f9e1d643c482fd063a099464e869b12fe008c259804d14c2062c17282cf0a860d04216826b14ea289448088f704320d840d9846b161a198431382eb0aed29d652f88c911a61f5c58680bd0c4e209c0fb85a094c324fc4868e611162280c18e82fd03161f5417286b711960d040f88a7492ff258c71387cf0eb224d451a894f096611545ad469b8cba176c69282650d3625fc49a893f1262008c458818b0a7a1de44fd8a03121925fe34d85db1a4a09944bf8de10bb60994692865d0d3625fc53089e10eb21de43e78dbf0046386a530c5db04ca349434d897f14c222444874a618bb602041328d25193a197434d897f004612cc542847314c202f43ed89fb15370ec43404a85950a0d844578cc51bd12a1645c8cc51ae929860118473017a1a3418c885516ca0af441c8a6116ad25fe4b1894d004623040c5853d0eee276c407c85912391a6e040865d0bb6349434d87ff101e24fc05c8a890eaa293c4bf49a59872121c63d881302ca2d4c18f8734901f176c0408d250cba1a6c3ff878b070a224440746b98d721d8a407c487122a242c4868d5713491a6e040865d0bb63494132869b101e378404082651a4a197434d8487150a384454d88aa950b176c04082651a4a197434d880f150a14f40c58c0c96cf2ebc4364a858cba0204692877713b61de44fd8681144e0bec18c82a516ca0af415f81ab016d203e24388c112c6242449f818b0a7a1dec3ac8a53150a017463d80bd01d20e1415482a713ea2a0c407469b890e0abc5b3869b059e230234dc69b055e35ac1678a2114b61d6445887db1026114c2b489ae8d37121c45b8b4116fa296232ec2650cba1a6c6788c9d0952099451a869b0cba314c692865d0d363bec29e88550fb627ec501818b11593bee3bb8d8993b6215234dcd89193a12a46928265146a3bec64e84a90d3623341728c428d37176c1328d25193a19742548841146a3c1c29e818b118222d422d869b0f9e1f7434083390d193c1e3bd877714a6276c3468319057e03a40328dbc9df737844b14d6b8ef61f7429e8a5b031622aa692cd6b1a4a19741328dbd1bba139c75e4ec985ca236a6eec8d105ca22da6dec8b51b2b) (ReplayFast.packedGroup 6 0x9b4495801d127625544ba84eb0e6a044c482896d0f8e252444d885f103a142c2928527093a03a448c8db703c618c436841e3940636dc0f187c8822700fc4b6826d1256007449d89550e6a1f1c4a489750226007449d895509d620b644889188f8f148473e80128e6b0c7448c41138a162fba00ec01d11de1cd41628904803b130c06f848104da1cd4072801d02251d7e5c4806c8227037c2618b230f1e261c0e5808506e22f8c036401d8986006c00e89bb1c0634ac0e783fd1311039606f804f1712044c0b9882d06fa1e3c07282a882e7391c56041138f8e130c5708173137633f4089473589861d7c39a88ef0f03037c2404735852a1d7c261867517921a643c087348ebf130c33a875f0afe2c8c3c0c8ef0bde305a3afc26d007e25d44b387810ebe25223c0c10316f51d7e3af852112a91d7e495896d071e16bc48c831d12aa116c00987dd14a62abc249840918011cd601f8e4b12ea130c4b689550e6a2524290847d09c622446e747358a8e2fba136ce8512aa25d459d84cb123206a4477867504da2524290889109c613ac49d80df170e12141e48b8884db132c01f802304aa39240818383057e0e7469181f316b23a4c25087811c7500fe01f86990e6a1d5441c8949022a14dc26489751a3a24ec6ac8a0d17ce33d446b87590f9e259c40186bb0ebe1adc3aa89db1136217c40e89191c6e0c7417e885909fa14ac53786a30d9a1bc4136818d068134762648da31d561cd43aa8a4f107225243ff80df009e255477e81268e6b00fc39a88ef0ffe3c1c2648cf5009e3474570854d1a5534763ff8f0717ce259c4ba892b1072252449d83611a3a2a22783c699007d3bf607480648e6b00fc39a89670baa397c34c4735852a1cd449d8da39d5636b260bc2951b591cd641c89490b1a045444d885f182e0d844ba8955060e114c2908c571a060c7c19183210f9e1f245298a0d0e69305e41c894908a611ac68e8974807f20e44a48bc91a82305c49d896712560d844ba803f11de296c725895e94b713d43978812807f296c6a089671072252433984c912be00fc4aa4a5b92ea20e44828d4112ce2f2449d8c1712560d844a486730992257c6d18a5a9c8f12dc695869b0a9a2b8241cc4b7066220e44824d1d89d6255241cccf51c8d0cc625b8bef131a347441c83309a3b12dc4c683a917de05fc71543319a3a12641984efb81be3322772c4bf04a93ace2548c3c989331242bc465d978a1972659c217042a32cc13d81d69d6323fc28b88fa9d57130c67a4e998eb211ba188c3a70b3d0a8e0ad824105460c4269bc8311a6d393672688c09b8323bc77e88c31b8223aa669c7a91cb50c26307830919a53a4673b8159115139de16d82e51185398645481a9115936be6d788de9c9b23cc16f88da9c5f2304534893e987302f47224a9d8bde008c61c8a9c914f244448688ad07d2237a2acc38f0ab22992356c6ad114d38b623284e5169e1d544ed8a4f0e4638b270dc95308aa24e26f4c95108aa24da6f0c8cf08aa232a6dfc45b11f936e646488cd14ca23526c5c8cb1b130b644714b5389ca2d4a6bac31d122102ee05d80849ad7251c290895285ff0bfc4a846218bd2188269ac6cb0f0a1d544de829f08dd114622888b09a4b148442c4ca1880a328266cc04d047d2a9e2868aa6847f073c0b08219047e336268cc6750ce212bc34c4c5b81b6316a66cc1cf19b109fe13f849a8ccf173c3334d0d8a22288a5fec0d50109297652e865e97cf13245954bd9898a12bc48f8061126128ee28b80e90a11199e7848bfc8caf2f9c3bd46399dca199a12ac6750ce617cc34c42458caa195c223824504aa180a2d2ceb10b4a2f646b38eaa8c6f18dc31c8020807b2f941c18a3b007932d665a867c99e3131434c4ce3917a24144a480ef0b21337e34580f70fb613ac4fd895516e22542510c8e711ba2394471852109d6288266dc2c511f92f8e06e815f08fd1f1e26180df024d109e1d48427189d1d1e046808f06650e265f187f28167156c1ad836300562abc22a8a2b0c521f1c3698ad70d1206943ed872705aa136c059840d0e8d06f60d285ab0ab613a4276819d19860e242ba419d8b5606f4305819c8713069414b81be851333d422a85c106c2080432285671c2e20944518867118225c4314855b19be1f743c48aaf0da615c42ba8a330342182c304838919b613b41158289037d336e1b08567053a336c50f4cdf8d121a2c285831f17de362a66dc7890eb215d4662ce4d08e13296495892f124e05c44944c8992aa1b86370895098732dbc026429d8f121d6436989bd053a11c261bc62919611d2673b853b026e10143a449a991d226a44a14c1591ce253c3ab88b495e3247c49989351262066c6728af114c930364708dbb11c91af625d8aab08fe30ec06bc0d70109089e6538a0f05e60bc40b582270d7a264a600c1711a9a28ba5f0cc1512e12e1e15482a7104e071c18b4601926a24cc6f1871c892f160c73381cf170e348c33a810f010a125c3008354975f34d45804b879a46022c0bd81fd05792df622a8d0108d6352c06280c11a192db631883270d152d5e2738cb516fd2c7e56e860295f30dec61b4acf9b7225da134c02103ea088c3208268957f0e9c0bec49b0a5e05f24c4c381131202120bec49f02fa126a555cb1119112956298849d02e615424efc61f0b0a)) (q (ReplayFast.packedGroup 6 0x19143fe887b05d6245c06e875513c21d6439287790f9e2cf426d853b0d0219f41f2840504662c7206ec91d08aa244c273846b0be60ecc32280dd0cc21f243e987250efe136c29d83e7068e10141b38b830879198648a891d08aa244c2738d3881bb247422a891309ce11ac6808465076619143fe887b17560d6c06e86bb15c629bc3748315081e1c9c3bc87db19762cda207c45509ba136c207813700f60f6206ec90d09d6115432287cf0f921f4c3ac8a530e4a1dfc680846b06ae0d841b1890b0ae6137426d80a70282198448980dd0a7604dc202843d0ea21bb2330cb4d11122c8448745738a22244c5a68521121d14766778bdf0d85146618786c30a2b0c8c5ae430f8c5a0c3a0c2c51d0309002e4f0800b1a01144e25a81988a1f24042df8904894f129c20045098a422242087c10f0175122e3038894886f113c20d852f093510c62588bee868b156c2ac42ed92c610e44ba419d85ca2c14468405980b20672073c33101cd0ace2328f02850705c4411413b890e1c6206cc5170a11021606c8084821f04ec042410982120212067c0cf0109034e069808481a30344042401b8036043a0b3c8b1116a340c460413d919e13ac46540f59ca633dc34540dd89ca39d206ac0dd0a0a0aca057c61f027a185c30280d505da15ec33080af01ea25c44ac893f129a394c2908cb10fba294c6dd8167125d03d62f78e5f01ea059e2628b9e81eb17bc5cf80f5127624e45ec893281eb03d40b38b57115e22ec03088b482cf03d40cd816702df0b6c473416789d614845d78d3b018e30c434440f5928222cc5d780c711c902be21b8a09015e24fc49c8933126a24c433e850d0fa62bc43bf8b3b152622c2057c4371412066c2f780f51aa619f43e787d10fa627ec3ac87a90efe059c08a8b3b08da11ac01383570b0e06cc1a28283129e214c474888f12ba2494162830702de16d405742839c161464286851512a6213c1418922868b25044a388871096250c49085130a1e0a0e2da8d4b04e229f20b3c19b08da26c45d48a6911662ea4534850d116903d621b8a0901ea19f4479898712c6253459d8e5c81eb10dc504819b0f9e1d6407a88f3130e2cec71740f58f9e294c3ac84371412066c141846d01ea23a477680c7167622da07ac19b0f9e1d64236802708d60abc3e9877f0f921c9452985670a760f9c559843101ea2cec49088e11252248c24580a5068a15cc3d784dd1cf21d2207ac7cf0eb211ac3e9877f07ce14f423687c90e4a294c60a8111196a137400880a5068a045c1ec816701ea1b9c3a54437803a1c42141c7cf14a628240cd8437050600744d344379dda23fc59d89a885071f4c3bf87cf1412159c559828316761972141ca530eb2282447b89210d0a23844008929108610dc141888113460d142b18bb695f71a645b94ae197ba23ca50ecbed17c1198617685ef0c2e34622bdc2ed0af612ec5cf457b85da2dcc30b8698876b25544a989230cc22502176c3b50fde185c3028e6b05da25c47298bff15ce3b42176c6170c3e0ed406a86050af635b4176852110fb239c0d4891085db36cc176883d8d1221646b8457b895220f42bd8674876b03545e680d50c2e18141da88ef11ce23b461888c311c62c0466987d0876b185c30283b5167621f457d8a1d117a2b844aa4afb92a62b8445d4a1d8c2e18a40d48a1d08aa2442570c0c7175d28762f68ba31d0628d45048d3b0d1121f630b8605127624e4465862916d50ed630b86051cd60ed449d89391a26232a1dac6171cd6013c43e861f0c0a0ed45708a1d16021f3c5298afb03522d5c68988c696af007445e4afb917613240c98c7502523bf44a34ae18c0a185c73580c7175e28764aa88cf1a26254a1daca090cfa1f3c3e887590f520ed40638d01143a25521daca090cfa1f4c3bf83b5151928764a98a1d129d2a3645788b70a3e2fe21daca090dbe00743e9877f0f92276c3e78a53096e353c51a8eed0d1209441da8c1d152d287663c892293771f243e989db0efe14f450e487d81aa3a3c43e88dc9313007447782db11791a16504898912e223b449c8f050d0926265048af1130e34cc3aa8759149e1f3c3428c0c930f25c44ac8963129a2a9c4974839817a03a4093482d92c6062c46047af96ae1cd653289228e332a346cf848d14ca03bc45746bd8a0a1af206ac0d50c3e185c77f857d09761b9634c86708c3b235417288ba8a3f22dc28888b481ab187c30e86170c0a15f45fa85810ce2346434c8e8301aa125e4ba894d12e22564030892e81ab2ef433886991d0639ac33a84c91a32066c733851f092e348c06a80e9054e0bec33f87cf14a636f437287191b711b96032894719aa252235ac2e51169147e73581071cd2147c2758d3f12aa233c48886291e15148e69f89388a3f1ad4724848f8c520e76481836f859a23521aecce312a90d6634c89cc856f258c6a989711ca625344978bdb15f639ea136c2d11209046e4028a05023619aa0f1c4531419044e1b78ecc807f12b41ce401d803a24ec136892b022613244af84b7129200fc4aa84e512da0e3c3d7876313c22a241ae83590a1a294c3ee877b0e4e294428684e508aa0b5426d8c1110b2029c3a440af8cc60e3c22a87630f2236ec28f848f0eea165c29180af056e093c37240e78206013c619817501cd044e00e8955127625d4275882d007e) (ReplayFast.packedGroup 6 0x231a0eac8ad033a0b4c47a419d807a113c0ce847919ea231c23b8718833b00f44038477009a22b422782eb04be0a9c154824103aa12ec0ce85e316ca344452f419d92162464489843906ae231c75f8c090dfa1df40ce41d585520a9c120880719ea2cac0ea801f067228941c04477900e3aac591878f009e09045c48d6100d9113e22784c30f01113e01e88ad0cc212a423b83390906021434181f1089d1a0e15e82c102f62b1a19cc1f7067111de01e880712160bac48c84bb122610e4254890f04be11dc15382fb02be244448e850d0a761de44fd86830d0a21c2204cb11038e1022330c03d115a15ce67a844e86730af416082c382f6006a12fc25f121e15cc161890d09761f6448e803d0cea175448a89c31232181c2f0890b0b5233d446384e30ffa21ec41f847d1a560d5c456891108b613c42778b1308360ce44d682fb15e615e212fc5730586243425d86610fb200f42718d0f04be0d3c627849f0a5e14c46858c5f0ed9097e25d86750baa17846878c8f157a02141c08cc103ee0fe415e82c114aa0ccc12f8d0b0c051f6601e82c3121a15cc25d8cf510c11a162ea89de8cc300f4161890d0ae612ec67a86608ae7244c3ec891c8a3300f47558ec0887b173c5a341d38356074a20dc7d10fbe200c28c433984ee2b94624867f0c5a06e43e786a314a630d44c942c3923a13ac48840dd8a52282a01ec2c3121a244434280dd0c8a244420d88ad007a244c0c5851115fe10f201ec03d1d060ce22a9c4c50ce9106e19c8b3b0079037601e833912322cec1618911121a247427583390ae61154456841b12261d5c06e88de88370ce4207c693103d0ce61618911121a1a1419c8919081e242c1618911121a00f448b841b1226220448788a70aa6039e25b80e6914f24344888455115a2c14172877b118e1d644538889987211b220dc2c312222434444841b05f6340c48e441b881e106c19c89191216244401e8917054a34bc0e488c71a460b94456810300c2243a444c7c913b6103c19c8919122200f448b8629186e1a2c4878319095e2f945cf8749915a113e17288c688370b0c486891108aa237c48e8a630f9e1d6453488ad089e106a19cc03d0bce0ce40fd891286cf1cbc535433985862444486891d09d61d2428883670eaa27843ac89db0ef21f3c34683390a791d2648582c3121a14dc488891d09d600f42f3891711be36d469b87cf018e294c45687f30046243a207c8f5081e1d2219cc3391a0505262728ab30ef61de43ac89fb0e4e0522440c4e5154d103e440891312160b0c48688f51222245c288840f12fa24643ee875906cd2206761844f0cc1208e7438a88881f139468642c3881e231c388803d0586220441184bb07a2246420789170fde3bfc485804f122201844878e47155601ac0e88c65086e0a94154837516f608e423d8085021606c40ca81f30aa214bc3b64881858612ec3394409844206c21e8c5e713810b0e01e83d10586179c33a84c308110b0e489840f058600f220dc2d9118d0f46207803d167612fc1bd85ed00960f541e8841b15960fec51c48618e22231a411c661081f00f45cf8c4d164a102645684bb122612a4487891712162474488818b056b139c079c50d15321fca01ecea9081e03cc48984bb0d26205c75480f312261a4c20784bb118e285c48b8915056a23d401e890f0ab6242c1c78af70f2e1b54358891081e70ad420780f31216198447a88611d8103ce01e890f0a2e0ad447a8917122a156c3fe887b0b5e0e3c1c6840914a62abc248838701e5102601e890f0a2e372c15ac03d121e247448b840f122a156c3fe887b107e0ad425d84bf1226242c28b85af071e25fc1c686310d0e294c5578491081228ba3d7c2db11bd1a1e3e788030a2e1f7464a85150d990ad675486730d261ebc01e890f1d52245c20786730d26244c28b89150b62244422d8ee51216295c15a8344807b3aa420784a90d0e1d44254803d0f5f2984463403d8e2200f438cc2e511591c4616c88de8d0f3aa42078eb30cc3231c16688f4881f243448884550cc222b4207891309ca14440c587570a7a237c3bd87770eb2276c1b3883c881f245c488890d122a1c444858687121e12bc2074711898a103e3a8840e8cc324344888917122a1c4425b87190f5e244c272897d0cc21f744638759150e008c5a789190be6242a3d7c917089e231c54389190ea31a4c3394749858a237a38cc711096e245c47a891d1b9e19cc73f8e9b0d26039a388c917121a244448a890f0d0e242c73f840e8dcf132c25988ad1606243a343c521154a1a16275891c8cc3154c2fa866115b62432330c9150aa624442888e9b1cfe38b44854553889e244c488891d09ce19843e785528cc324442278913122e294c75485ef1676008c48587f3121d154e6da867d1c6e073c30285498bde1612227c917123a39942648b9f1b9d1076227808d083a154a161c911122e246446385b704ee18a421e87df0f52193474a842d0bda2cec25f837b058510f6288883c881f373c48e43ef9bfa1a1a1f3c5c10c1606e460d400f870610c40f6800e84ff12cc508804b18322adc2f083a104fe152445040dd81ba24420a4c7fd08aa13942368681029211ac33e83ef10f608cc53783150dd2136c1a3840e86cf1154272846b06ae037448583611596245206ec53708aa24741d9891309ce))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec28881470eb2340403480bd054e0bec68187d30efe047429e41478ef61f3c3ee8146805712a425984b7095e077c0fc822703fe121c21c85110e3a1dec3bc87770eb21cec4fd872713b61a0433e80430466183401584611bc2115434485cf06d218a431587290e620e62015c2fb0056137426d8143068e08d4441872c846b10e41f48d01017a0a9c43988c300b601142e7874b077e10341ec422790ba247c4578a930ef61de43ac89fb07d2340434088e1043b02f41d841ff83fe22c46f1893b119618042e7865683ff1154235875513c21d644ed87790f9e2a340a3c6810cfa08cc0c285111566217c40e814683f312bc4af81f9090e181c52581df007a36dc6018d1883f312bc254893503be12cc33e87cf0eb207e44a7845516b61a64601867083f312bc0ef867d0fa21ea44af8487148623442e78a8a83bf12bc254883083af1a6477c41b58bca297a0c0c2a903a2281c153413f819a0024739413d986e2ac4515410d84c208d432c40e397d2161c2c181ab0ca22cb2048c3750b11023662e803c80d325545ab83e911dd019e07b84af00322e1403385450a0614144dc8c4f043a308c2404067803203dc6878abd00ce0d3c1c0806901c6363c5bd818119d23bc400c889880cf03dc00c8abd1a1e323c25788a1093e0234297853100d2019c010810d0c4a0e0400f81d70cea013404881ed04221f1412d8602812322342fd408d836a038c6c24019895e19cc25789b301ee013400c88a1093e14bc29885450a8e008455e810d0cea02342fd81f91b9a099c2d3408d83da20ac12c82110396070c0368371021100662578675095e03dc026813d0a8e120423e8b110032196c046813f0bf502366c6823d03da07a41d140198a062b742578b11009a2c9c046808b027e17ec1d681cb003e07fc108864300320244301413f874e166c2048084827b03dc1e1834f00d6140c1fc8abd010a04f4297853109320eb474985e305020cbc134413d895e26cc4dc8e1f199903de25788810ce6008c07b8d2b19fa037c2a685450a0634f41e18c4e81ef220401185a9095e19cc00e813f173e2f9c727804f007a089c083854b051207240e8857f01fa01b41ee8355070a123c74f8da50fba1f6c55789fb10c216640ef82fd01ee340c09e828b859a23f2144c881095e04fc5cf8be71c9e013c11381071d3e02bc15282fb062e074460582391ae6180c31380f7027a0b34438422782060afc1c187470f7d04fe01e813f004617ec0078ea10516053c2d4801d022a329418e828905fa14b466f862912ca216c40c889712a6218429183610c0e157c2ae87c91bd631244ed8715044d003e39e800e851312bc243896b05122562296c31d05fa337c31489650a46272a09fc0230662041c2f1803d0b52007408a84870a6e14b448088f7118a125443b883b121223e413b8e390c0e0d8457287cf0f921f54315862d0f121c5435b85710682198c09f82f28a5b0b3446988c90fe221bc41988db11963a8c71c831b06c2225445287cf02d618ac3168789132614b461285709103220438888a70bc6287c25782c51d42196c218852f1c55229e4408899807a06a43fe4881895e2e7c0278b850a96040c01e81a91b8d152e2a5849c90e323f427588f884cf099c6bf486192a624e42d2c4eb140507d62d28861011e022c0fa8ec71dea0d3c5f44861936a169240fc4eb16f91ff63fe8b9d11e11ff64618dc5143e1bbe1988e9080af36b401e8bcd1caa181c62e8ce70a6e00f46d68e550352239446185c310e620dc3e487d513b61c5435b8ca71b66370418e82770a2a18ac1a086cd132639dc09f86ef0e060bcc17a818d00ae22623f4c5e314511f665738cb08f5f0bac0f88cb28f03142c627476d943227ec2b8867d06ae2fda3a4c4eb00151c861918b908e330124780844b098e2e5c1ea834f01a203ec093465b8a62196a2c9c597049e164a212c0d3024d040624f849b02021092373c10313e91a1629587208c2b24fc5608e4b129a354c5048aa48ae7037c2618bc917121a4c664445d93ba27ba209c53b0a7a0fac3f4425f947a18bc20941d58f460af20cec52706461a320a4c3071a0500f601e81490bc2075412f819d123a21c433e87d30efe244422e89130dce19d222ec03d0d0a05220cec91d02922cec456803d0bc207540ce890d04be15cc48986150966243c22e85171529185634c8bbe8ae73a0c0a4c61511ea00f438c8331115a052425785728293244c48e891103aa2464485819d121a14440a447199216075448c819d121a097c01e890f0e32244c28b8ab30ef61ddc3ac8a5313b62a2463d8361070a24545eb862715011c660ce890d121618546ab88f503aa246412f803d123a2d0c48a85d51cbe3b143a44711895e19d2342c5e10aa5185648e81d5123200f4342819d121a178448585d5122a0d842d4825f0c291a1676086710cea132434c81d583aa327401e41d58d0a132c0ea4685923a00f42ed819d121a097c2c6887b1216075408a84c9096e244c4878d570e22245434287cf0f921f4c69d875914a61dfc5138a0d0a2e0c844d24711922624740ce890d06c2204c3ac87cf0d0b247412f803d05d636d20eac8ad007a0bac3d7419d833a237c0ea82db1159198625d89c283ab00f475588c70e22067601e819d03aa3aac28cc7ff01c9113e588848483ab067447a81d50a32) (q (ReplayFast.packedGroup 6 0x1b74383813f0ee213ac0b341b78346058c16e89728347058c28f87170e1a27ec180828515fa1a04186860507e2181c0db8465038213c40d182a1004e02f435186ab0d921b74383813f05c6046416f886312d221a446c855508c624b44a5845b1626319c2c841a383821c5c4fd8301061a1a0457e83f10a3e13c401486c90e0e092426b86f7050a1da416c81a2838309f40b18956836f27ec28f81630a4a208449e8cd70e021ba40db835306021a0457e87170e1a0a1416c81c1064e0a82292c35304fb27ec57e8607061a0c0434087170a4a0b640e08145176609240cf8cf90e09070601489fb15fa181c180868107e20c3428f8717050a1aac364827d0dda1bdc38387690382092405a819f1b41059e4fd81b706021a0457e8717050a119c0618769027205a40b3452593f60c043408afd07e20c3428f87170e1a0a1415082e3004e052c35586c90dda1b74383813f064f119c061876902ce06b61938329035a3b520b3cded1492059c0d6435393f60c040b1868115fa0fc4186851f0e2e1c341428d0309e21ed440288470d561b2436286dd0e0e0b641a982a105c604fa1a9c9fb06021a042788afd07e2147c38b828506a61492296cc4b1bd90926180828505e62ecc1248c4a8a4b09f43b4446389c62af43da4421926e13ac4a843f38ab625121f1c863104226521a9c4d708c6067c5d9427d84621bd40d1421b8bea1dca0b3c0790271058e38b89fb050a266418e8a630c0a37b4524821b07c614ec0b3816304fa24e42ad8525126509f64fd8a631332181438b831d1bda086c1f1853b02c6292413e8285052a2eb42968dc284fb0f8c2fa8eb30ee60f8c2fa828513f6298c4cc86050e2e0c746f6821b0a76058c524814507e231a428f8a19052a28d468488590fba294c5578adb189a3574738838f0b5e1ac42ad859309220e344ea884f116a03b436141638bb618d44e8878b0c060d4c58f842100d6058c1f982570caa09f43498a091d66201c1d5416793f60c042328cfb05b6340c4fd8301175a253c73281668a770f8c4fd8a63052a0b6429d854511963a4446984c3167d15164fd8a6313320f8c16d86450e2e0c74524814507e20a1463485f50a8a399456d8a088a8b334463e453b85b627ec2328cfb0a76151472c88b70a8f1a4c5b945459cca282229dc2d9052a3a4446988d109920f421f1c9fb14c61c5c18e8a49028a26641f88ded050a31a428f870d06020f8c01380a70d921b1453787070db61ba416d80cd0b4a119c09c8079035a1da21f1c2a105b20b6c014819f16ae1b244cd83e28a3f1c344fd8301050a025c04c851f11060b7444f8999063a298c2a286050682138c44d871f1336276c449853b017a0a8416c81b30a9221ba2a2c51f11060b7444f82d910de17d416d877310d6150e2618a608a772d2c4438013111514b62ad852589ae1da2281c6070a05148e4e98e3089ab1f0437e84d48a3f27ec53184eb1115068e2b581a28a130e0c6708be488eb0e14547418188f611d40c045038cd6276432744df8abe0a4436543e38dee0702059cdcd1b620afa054c3a70b4d02760598699013a12cc339409d8166282434c83b1146a0dc45dd85a90bc23abc0a78e1909be02740c580bd13762a6c05443378a8638da059c0b30bc20dc20dcc2ff117224046838944825f2304484894d01de0cdc4ac40b38a6e0ec41d9814f0166137c0dc86890fba1f6c3ef8aaf13f61c9c3d483e3104a219c45188db12d625644b88783146609dc54584610c9a1824305840708761d343a786cd0d4613b409782d487c71aec67683e3112625444b288d3102a364c6f484eb0b6e0c243268ca109b506e60a7811d0c52386c69f88d512a6206444b885b12ca181c0dc83e289bf053c4aa897509d61266448803c816702cc247c8d705ca2d5a230c5950c620c843c943e18c222aec6fd40b38a160ec40a7853707661034230848f1a7e23544a98819112e216c4b285c30a4e149430383e30f9e1f443e487590f521c945458b470c5a1b344c9874d08760d8c1f084df1c3602ca247c3b1029e18a40b8895109d611c66db803c88c313141d88971007a25ac6c183850935103670b82ff1ad61484204c17112b10f8e0b886071a7e19f21a4c67d037332d43e4872509ba181c33e87c913b61f3c3ac86890d1a1dac315816913261d1405983e306b60f62059cecb08e2029c61540a9904a236c4b5897512b225c408e8a1d08aa156c3ee87db0fbe1e243ac8aaf0da602cc39387a918a228cc0ed847109ba136c60281b90692103405489ce813b385c51a809d15d628240cd87db13f61f743ac846d1dd624fc4998043126d0f762758508878706a401e435d9baa0d721d8c5ed06e10de6224837907a90e665c9893086e319c4678867486d32a241ab853b1c8231ea087ca71021d09562598254869f09f40358b1e868f037c0c0421d9a060874680432f817a0a9a144c4c513850a063ec864c84e71ae463d4269924225344988b431289098628a89c5186908d62e782730c1e29f2113c385171d07fe50c89e11e1a15d20fcc7d10fa61ea43bf8a7d04e631c20a3c4c317123bea08ece5312e101a62ea8582805700ac46784b70d6900ae0fc81df095212bc25b84b3044e00ac28f88bd11622acc3bd87790eb227ec6808681017a0bec1538e60805712a425984b7095e077c0fc82270056) (ReplayFast.packedGroup 6 0x9444381a3113e02544378521038212ec262888310fe13ac0308aa51136151c44941c18382068c44f809510de16a42fa82488383068c44f88a300de01c4029807300a201540db83af012a21bc5cf86791d1a1a4c0e0425b81de0c7c2c84099914601bc038805300e6014402a81b7075e068c44f809510de21ac04c888f0992399444d8171173e224a04cc025110e068c44f81b710d6026444585211106228c275806f00e2014c039805100aa0ebc04a886f012e026c44280f30ef621fc3ac8a530bf2132c02488130d9e31ea04cc88b0346227c04a886f0132226c114c5f515b50266451806f00e2014c039805100aa06dc1d781a3113e05c404c88930b6a08a2124c099113508a63f7887e81330094443806f00e2014c039805100aa06dc1d7809901362b7a012c1a3113e025443780250452091e2548a6084530094447888311161394705877913f6228c501887a804b00940d1889f00de01c4029807300a201540db83af012a21bc34984af1146226c5cf81711d1900960d1889f00de01c4029807300a2015404a886f13e22dcc4fb887f1d1a220c4458025170a223a012c36100de01c4029807300a201540db83af0b5e025404d84e5004a2d3a0e0c171113506de04a886f0346227c2f181c110e619c417586990346227c04a886f038221cc175889b0bc619d4451809900e601c4037805500a2026c02984c9098a336443f8e8d0c0e17040db8dab0c9d070604a886f0346227c2f182c510ee33d40f88ef9038213242628693009a297c1148cbe8383068c44f809510de33d4451824703821de2114c25b0fd10716286888a8347068c44d82d110ee0714447807300e201bc02a809700a2026c0298229110e145c2a0877b14260a041d7866b0b520922140c0950f7a21ba124c1c5111e025c04d8229110e145c2a0877b14260b74439809510de29e45bb889284530b4443b82e910d6071404a886f00e601c4037805500a2014c1c181f1075e08a42dc851310fd08a6168887705d221ac5f28319038a223c33587b913b627bc44541a383460b4443b81c5111e0254437807300e201bc02a809700a2026c029888b0492221c28685410ef6294c00880e913ea08a2124c1a305a221dc174886b012a21bc039807100de01540288053070607c4114c985075d068e168887705d221ac0e2888f012e026c3e1877f0a82382c285888b09ca14340d141c5838a0b4443b41c5838a0ba443541c5838a0b7443941c5812a21bc007819f038a08a44498b77012a21bc2d485d90a4619aa0e2c09510de067c0e280bd001e221c441845300e601c4037805500a2014c26380490502206c1ab82cb1d1a0b842fb824885c3014c02a806f00e201cc028809510de131c02482cb1d1a1c64124c89b0492228a165c5f106f2073c5fa858a8503025443785a90e32226c2d98ec5112d0716441809510de003c443807300e201bc02a805100a639147468229038a0aa2114c88310fe1714335836109a907160e581c3098e0124710812700da03a407d844906d60f541e685a908e9067e06f8b230396320a04ac095033d068e63f8882812b02544514177809e051a0aac4c317e231d40bb8154812b07144438095113601bc038805300e6014402a81a3075e16dc037807100a601cc0288055075e026404d86290502222a0e2c095113601bc038805300e6014402a81a3075e08a40b88893174603dc0e24229812a226c037807100a601cc028805503460ebc2db809b111e18a465487ad0efe1c74445409580de01c4029807300a201540d183af0402026404b82d910e60b94166886b10ee39fc43f804f0b7a15cc441888b0452340c3e787d50e761adc1a0831917ca0252150cc6d141109f61b6847c8493026404d8502848f223c6cd8e0b0a2e077c44341a38346067a0e2c2e510d5068e0d181c5048e0bac372424783460b9433a84c910d508a617e887a838b0b6443941c182c621ea0d6c61718d618d430183f515ba1e2a0d1c8a3033e014c02a806f00e201cc02881a31d1a16a404c809b0bb6226c303864f0f4a27ec0d641b790fe12ec70641ad99ce21ea0d1c5d5033f0b9c44f4169909e32c4425416792b22e3c4a6414b8b7219aa09fc13f09e213bc364413f8d0219f418586110d9104e60368b11142903362c1858506fa07140e686bd00d902d651a836880f30bac0eb402793f62bf4180868107e2009c11880290346147c38b8285063a37b4524819f028a1b243cc80b50ed2135c03c40b58462345a03cc02713f62bf411883010d020fc428f80290d921c1c35586ed0e2e0a143b880b5027201e40b4852c817f276c67540a782420494263804e804f1c3414283010542009c0d1851f13f62bf434083f10296029c2b38cb7050a1c5c4fd831d18d102ae08480ba814f1c341428301054227ec340814b004e029c23380ab069627ec180868115fa0fc428f8717050a1b6436e86e90d5608a463482f70652135c09c40a78e1a0a1418082a113f61a040a58afd07e2009c0b1851f0ed2029c17180bf10c625a466e8e04814f0a143b489fb15fa1c3418082a10d02052c1f881b7004e068c0b1851f0e2e0a5409f896910ae32dc17082cb045231a45c087bd05ee259405385630ac21a9c35486ed0dba1c1c0d68d03019904fe4fd83010d02052c57e83f1004e147c38b8285050e091c35586c90dda))) (q (q (ReplayFast.packedGroup 6 0x40c42580350cd500c6001885b03e21794018839f006e20bc3d180b2806f00141748862806b1ee45278b8f109d00c6001885b0bca262a006c5e5074212d408040058006216c00288430bc2154c001885b000a210c00688370ffe20bc17280791065003600288430006216c16d87ff105d0016002882f0062000c42d8eab10660b6423b8836800b0014425800d0a42213a006c005109600d41d98037007612443b386fd05b620dc0068853178617040d18856801b00c4001885b097633d40064035804a001442580310006216c42f866110a6219c03b8075006e1f9401d851709221d8c52989fb0ef61f742198a81006a215c1758b3d106e0a1c360403590ce000c42d8081028620da018c005109600d401d8847007e20bc018885706c200e442981650ece1bf41de85c90b8220cc732885e8073211c018885706c20014425803710ce204c0798754806300e441b8847000a212c001885b00ee01d46a0803110be1a4c4338a9710a500c6001885b007e20bc2ea80311cbe214a018c6450006216c0188d4081e7293c61440398006216c01f882f17ce214c040885f0baa0ecc01c803501e620cc13b85cf17862f543a081b30dfe0812079c5d516ed00fe1d980050006216c08a804d007e17545958d41099e1a4c17282db106608fc41b403f90ae06dc4238361000a212c229800310b600d401d82eb10be17041de8737149e328a002c03f105e0034001885b000a3be201fcac1000b0014429803f10ae03cc25484b7096620bc4218867108e13d4001885b09ee217c17581b785b620da079c00310b606dc42f82eb106e000c42d8cf501e506de3228699000b000c42d8693095e06dc41986750bc203dc00241b7800633d442d414382c600f201fc84f0006216c59584af10a61754011882f13f2211c5d18843007e050c3ad86fd034620dc16482df1076010441941a38006216c01a803b0102217c2e78439106634b41dc414389ca1154001885b07d211ac41b835701022c5c42f85cf106500fe001885b0baa27e44238b2b095e214c2728455004620bc5d1803f1076050c39c89e107d211ac41b8357162e0b4c419414390a6000c42d88430baa00d401d83bd17860d5c635885e807f000c42d804110661754011800585ca20ba001c03f000a000c2d486708007000c2ad814310ad06662f38670800706640798ad70286215c3cb89c9007e0014001884b13e2210c001884b007e001401a803b0345066656b814310ae1e5c4e48003109600fc0028035007606644f88843034727dc6178846833300fc41b8ad70286215c3c88a19000a000c425858d1066068c41d8673033227dc25981b3108e26f442141a3800a000c425803f15820b4c4174199958227dc04f4143800a000c425803f158220bc5b9800c807f218c01f80af85a220ea01fc0af0006212c04d814310a600fc18c8be4828714bc218403f807e210c2dc866b0f72276c4f7884e815f05a401f88430b72001401c8035007602bc429866b0f821bf43ca83bf178628bc2cc842d10be215c31386170bd61952057c0031096026c258865b015d00fe001884b013612d401f814282d30b9c41941438136000c42584b505ce0664419403f8006212c0818005007e02bc0c885310252155c1e284a0815f000c715884a81370ba44174005800a218c001884b05d20b9c168882f106620ec007869681330b744314005800a215c001884b007200ec04c885f0d26214c04d8a2f0b5e16c44218b6f1065026e3ca87df107e1c8c4274099800a06dc42b4007955e28ba002c867000a20cc001884b007200ec003809909ce213a003c0051066000c42580390076001c04cc8530d26217c31485b70b321e543ef868b05ca0b3418c882f17ca20ea003c84f0a2202642f385ed000e217a04cc0031096008c4178005001b0b9441940058bde00145bb8836800b000c002884a800f288c42140058bde008c16d882e8007026404d800310c616cc2dd85ad10be20cc42b86170345000e01d884f08b600dc29084930ec61c9c4fd8077000e001400187e5015e214c43384e709b613740b48b7f0d02184c3088143001905a6427845b006e00ec290849314a61f74057885315d6219c3b1872713f61f940e040af8076213c22d80370a42124c52987dd090e05a404c809b0b1a189c314885f0d2602bc42b85af0fee210a057c693015e2b2c122840a8133213c22d809b0b1a00e401a80370fca00ec04c886310ce148424987630ece27ec39386fd0f2a28bc2cc88570c4e02bc2c183570c52217c0e088530d261954216844b0776210a0e0c02509ce2dfc34084db09ba08cc1f28143196d0266427845b0131068e1ca82dd106d026e2d4809b10ae156c395845b109d026e04d88630bce217c2d48039006e00ec31485990f2e1b540d141b782e2219a0d1c84f08b614842494165890e0592079c2d91065026e427845b0b5202663b08ca2812f1374177868c812b30544994083975223a2039c4eb195501c63d8894c80a7014c484406f906a266c2104055941225346a9893f017209ca029c083120101466268ca4804b222c04c88a3004a221c037807100a601cc0288055036e0ebc0d1889f012a21bc04b809b0382223c0e284e70a7e1dec3bc80f30eb227ec43f8c4d11061a041f482b305f60cbc43941c1914601bc038805300e6014402a81b7075e) (ReplayFast.packedGroup 6 0x239c02f8933016a17d456d8500841f19a4491879d1421006602f893301c62544626892304363acc00c89f912b225544a7842d160a22d40a38cfd01be377c10783fd1aee141a216c6071545086e02f8933016a086c4ac840b946a126205ac05f1266038c4a88955016a12ec0f040b58d3202d2185c30b046502d602f8933189a248c4fb8ef90ce62d544a089530976038c4a8894f14ea255202fc9590816253c02f88b5085a25542fa845712a60bac4738a630f9e1f4c3ac8a530efe11cc49184cb001a02d2239c959085a255422b895305d6239c53187cf0eb2017c45a80e312a20d84699833119b5115e21689550bea102c02f88b501c6254422b89230046250451a8aa488af10b44aa805f1cfe22d205ac0b5128110b602f88b5085a3a14491442d8816119407186e08817017c0f388b4843333d44a941e79cca255426480e312a2078667a81858812254a02fc95903ce239c0c28923142212cc4a084c5129e038c4a88a3503c2254c17589550c0e017c33e41e183ce239c0c28923142212cc2628a3508ca066c4a780e312a2156c4d78a94830b079c47380e312a2203410c895516aa0bac3498953129e156c2b285af131e184c0c2877b0ef21ddc55789fb13b6097c20f802d0e421a2c3188244830b159430985af0ab6263c0c58361030a2a4c576840b08e611ac06080c508ae08141408245064218c40f08b090d15102e3aa875913b61f3c193802d153d0866071895106c2170430387650ef208642058b05129d102e0718951095e28fc4a0421981c6254461e8cf512aa3a944a941e7818e038c4a881e712461f5c397895883cf25643978a6b16de25020eec26f15ce329a0b7cb3b096e2e7c027815501cd038e0f3895902de08640ee89550bce1a4c4a7840b0102239c0718357058a23f456d83311266296c4a0440b83ba25542f38219085a008c205442d83ba25542f38adb0431102e0f3821903ba2554349894f1aea250451387dd14a628d40cd8b3b0859077610c816f119e25640f3880d0c8a09dc34c85030816254c2db82d91d06239c49180f709ae2504499819b06122c4c58a852b04ae0e3c3ee87db0eb22abc4fd8d4b029a166410281dd0489140e0f386450d3208643148be712a5102e5f3821884af2c3401e42538d260ec210cc8b51b2a05be129816f11ce073c281804d0816073c2f782150432095c4d082a48a0705bc4738b9f039e079c264840b0d3105be0b789330bde25642808b9f004613244a0819b129e282451a8a630f92276c506876b152d140616d88b482df17bc59288b516ee05ba24ec2cf11f9094e74288b502de3a1445a85ef12b231347418ab51a5e253c5048a3505f6062c56641e792b22dcc0cc81e7005619ca0f3cb7303320ec46a083b5129e392c6de41a7834a069c129412384921be40f340f9832203e409141ad8ba606b20bfc49d05820afc24f817f113913ee25d875089ef042469144d789860d1a0bbce7f02ed135656d837707921d7a267c533155111fe042847e896b22cc50d892089431c3c46e449181be39120a8c65f17360544226447589760f42233c8c311c2173c4774463839e33d45998b16847b07a411e4047808e120a224c5e91881106e16082bf03b2106a21fc0fd093910d67368204883f200c35d820486d31dfc1b4429b883e0a6a143c287049110b639a89528843239422d88e687e70fcc4a3441b86322c2a209cdc90079104651f8964881b0d844de8571046206fa1fac8b105b6238a0dec1bd14550dbe1b7831f07ea0fde16688cc87eb0b3446788c90f8e232a1f4c8cd119e235446b806111910f9646a817111a50f8e70b8521081a255209fc97100e204746f38a9114650096012813e879b00941f143c5804a32da001c003004a1d221dec003004a33ca1ddc003004a104a0fcc003004a07e21dcc003004a106a1b5c02500061a1a1a9c02500061472005c003004a002a02cc02500b106f60018025037908ae012822a8697000c012881e8693000c01284108677000c0128cc2837f00940df432f804a335a194c0251de509c6001802504e100b6001802500590c9e012800309f50c360128003087d04c6001802502610c060018cdc8507009414142f7804a000c4cf42ef804a000c3e642e3804a326a170c02508690b4e001802518e10b2e0018c2a859300940018bd08587009428042b380061a82143c0030d490a06001869c84e7000c01289928493000c01286d0848b009400186cc840f000c012820680fb000c012807c80b7009402d423f804a1b12119c0250d4508160128a6e838b000c5dc41c191aa234c0b888d6836f009400181890a4213ac658868d0ed60674103874b036e294463d82730ec60d6c20841b7804a000c2ad852109d6163c1c883e107b232d426d86130e121f4c01641a3871e29420b4c5bd0ee90596472814385b22332080c8e105b22322079ce290cf902be7678bf311a5026e30183f7163d02662638ede80ef25644b5893f08aa02e44f1407585820af472582c2807f364448d403b923625bc4b489070ab62ec201cc33b00d900de4aa84eb127500d6012800309d611543038348806314bc2988020800b07440c085888007001443180af000a218c0b4800310b600c42ec8b77006a20da018c8570006216c01889f4806b001404c4031800a218c01888430b8a026c00288630076)) (q (ReplayFast.packedGroup 6 0x12a40d541a3834625c40e384bf090e379c0ee81d903ad077616082bd063228ea0ebc1a312e200644b581c7097e24bc2d785170ab6156422d8958838f010446081ab8a6e298476441a38356068c46d41ab9e2204fa0d1c05105d635ba09fc04118a50146028813f11b501460d184bb19ea01420d1c051027e075c46d413f80823aea028c04111820144764405b8876016c3a94051803204fc1d98050827f006424b84a900ce2982020c04115b617d45e48699003201047558adb0bea16a474280f7027d01a65f7898d0a160e14712868880832f3403489710082130c00c80df1646001c41381c703560e0c16082bd129a01c4074831908b62e843ee8a530926379c77284d5089d01a60208adb0bb60cc423b801900ad01060208adb00320b1c07285f31ba1010628c8bcc80330104034801909762caa00ccd810032253449f8069008201c45d087dd14a631ec1c28bd70c4e068c5f3812e834700644a6893f00e236045d087dd14a631ec1c280690baa010472f8d271d7901a60ee8019008201a423a849680d336040ee801912e22534497893f0f8e001a020c069118201040d18b771d91068e5708069808201a4484867115b61a640d182eb1d8a357a0d1c0191af624fc4a681dd125e258c6a989711bfe295c0c4800714121d8c529831d06460c840d187270ef609cc26e86eb19162f3a034c31f146e01044b18019129a0774497867109ae1a646bd808114ae25c2020c01903ba179c2ea82b712e9006602085e70046230476480410bce27b44b18e9b118227e449f801914122fb422a8a930eae1dec4798759111101060ee892f12ea07840fc820f0baa01a401180411509083e4b1897114122fb4511406983f201a425b835880d325d40ee892f11b6173c0fc896305da2304022820f0f521bf442683c1070a0d5c5eb80690c4e307a107c97503c207e40ee892f0efa07f64b18a0917da2aca0fcc4af173e077407b8ebc83c312a44ba81dd125e07844b186990cde27342f7811d11b6199c48e41e7895226cc55584f706ea31920f0c1dd01ee23044fc85ef1d9107765d18e83167625342f68963105a1fac25f893f0d6607743bd875910460dc20eec4e30541065e0d581fc831b0b940c64185879212120bbcce706361f3c26c86d282e7012462d8efa82e31b8c12440bf873e11141e940a1809202fc03680a106da038c0f480fb0849038e10a823b042d02fe1bb844107a902562fb8718800f001c07180bf129e02543d0817312a9025600388cf012a0b644734095817e253c04a895502e213ec4994171812a255405f894f04ca254c349840f1246065c071895108ca19cc257819b09e502560bb8171012905de07189510c0e25620b8c1850c8a001c071895112b205c443e847712a502563228197007a001c0718951126621f40ee892306c2025445a895905fa3124564817683bb1914003809c832f001c467828b05f6001c071831303ba065c15e8241157107763a382fb017e253c00380e3062635840cb8237054609044138ab9003e0b041ef826703ba1a4c33984af00e9077607186250c05065e00388cf055202f417288b501be05da04fc69304ca13ec725809e82ef24cc071895112b202fc4a780071c961a4c4aa809d01ee181c491819b0cfe0d8474c87ce82e7001c46780e312a217242d889230512254a05fc537000e00f462e80bf12aa00644998537000e02540bb88b4817f00644998537000e233c07189510c8a25640b889530d320b645e088e7124610e4003804f01c625444ac817112a6181c3d08019126614dc467880d007a05cc4a08a3515d20774315819708ee22d40fc82d305c61ddc05f8244832f08d45b48e0682e710e407189510c0e001c3d088cf101a12a40b988b5008a065c4fd867d1926326427184f90466077423e835707821cdc39d89db0f4e33ac53f81df8c5609ca0cbc04508721ce43bc87a5077e29fc11a826f070a10543c082d28033006447e8007059a233a039c2fd0079006629b8465003225640398185916a02560038d94805700ac36f4073800e038c4a883310046254c0b889550be6039a00cc537128228d400c892301c625441b084650a6e25645048aa514b632244a982eb11cd017e3ac8a5306d100664a080e312a2203400c895312b20a0c6ba8a2680331ffc2f0853708ca19c451a819b14121a641758094800f25640718951030a255430380070032282402f8953126613fc27e880d03ce33d40ef84c51282066c491804d0b822c4c1dc89ad183606cc5778072830b017c4a985e3000e0064504895901c6399445a818503be131402687af0939061610c805f800e0064504895901c625440b889550d262d52003c007116a2b6c2fa89551d56254c071840912a1001e08a82db11ce3134026849d000e0bac2f18b6514be09640cb4007893a017c16d88e7041e006427180e312a2254c2ad85af030a25041c78007055206cc24183570aea1e143c689bf149e272451783b703b214e457a82c0800f254c02f82db11ce0454626804d041e12740c2894112b20e3c07189510b5e156c29b880d03c217d47808a35010a25fc1c686830c62001a0f0c05f189a0ed40c2c0e312a2254c759895902e22552003c1d9000e0daa05ac537048d017e0718951129e12ec02f869303c2255202fc4bb01c6254433785f50bc606144aa40198032) (ReplayFast.packedGroup 6 0x17542f3805500ee238447288ef01030184476407780be01542f785e7000e13ac72b81490f9e1f243ac89db033a115423689a3019202040a1405580be179c003805d001603dc02a81490f9e1d642f784eb08aa29a40ac405580ba017c2f3800b01ee17bc2ea85a9000e1fd447088c3115223bc4768c3100aa095a02fc00b0e22002c72f82af000e0174748807709d6002c5b9869300be017447088e500c23b1447640818a42276c3928a0d027e1374375813680ef13ac22a81490f9e1f243ac8a5313b6067453484eb08aa22cc4578c57071601944d18321065101c62ea81f480bb002c262805d07a20ec2031c4a100c622cc455831f18ad018e2758149058a1f3c74588fa80bb002c207803d00ba06a4731800a80bb002c2328063098a01743fe8cf5143d018e232800b098a017401e806311d623bc4728607112a148400340638016131450883c280bf2524477801d06ce22f202eca11013901662628a11169a027201ac8e1018e22ba011c0970079002e00580070a2213d424c400b806a002c01183b0806b008c70c802312be256c303800b08ca20c401a8a2d099622dc02c88e91b0e29aa02cc02312be256c30384651062002c01a84b3145a132c02c88ff067219f43e787591dd602f403c882680b322dc51a84891a0d00d6003802312be256c4088059146a00d467a88d080b3008c031800a8047002c2f98ab508ca20c4205400b801623a401189b108ca34dc0034023822a119401184b700b223fc53080e680b3002c16288e88047002c02f88e908ca250c51a8b41060e20442328007106234dc62b80030856030c191831f06421d8c20b832900c9002e03b800b010201c2005c077000e01644af85e700162ef46ee400b88ca20c40038811022a008c02e800b0ec501de14a846500ee2574003883112b624942d7855b07c21154232899710222d6c3a189e3195a1d543ac86130342276c3e78cbb033a1aec20f81bf08c2091203bc2eb00e3257c02fc059000d017651a8eec80b3191434c84eb08aa24945a1895b00be257402c805c80bf11542758b431a82256a02ec92500c2250a02cc64500b223442f78d1880b30804322802a80ab1f743ef8759155e1ea40ed8c81069501461b283f90839010635688c88033014402a840f008224fc038894d12c62fb4504800708aa00644b5805100aa17cc02f805900ba289c0748a4719ed01c602884b303460152031c699183101560288055096628440208051013a2f3202cc7e10efe1f740288041127e016429e84cb022e230202fc76314a627843ee8a8908da0d6c1a440598fba017c3f0405580e2203c4a6897500321f743ef8a530f52059c02a862b0726101c4b8805911b61e0c5a2405980a23c44742812e80ab00644b58041127e253400387dd0eb201dc6bd807100c6294c0b383850fc21dfc3ef87a90f1225d402883b3104a0154119860b04ea01644b885e1015a0e5c398874d16f22d8c32588db087614dc272853d0d3219dc41640ad8eb21e244a6804100a224fc00c80ad12d5015600c896b008224fc4a680070fba1d6403b8d7b00e2018c52981670fbe1ea43c4897500a20ecc39980550c1601641cb80ad86b6157454485711412398c3c1405992ea20947298059027901de1b184e91511018e3ed87270fba1d64276846d0282137202ac94d000e1f74529806501d21f7c03880411af625d449f801912d6209410280631182015448480f106020ac43694063840a1d6413080eb04e209cc180862d06421b4c0d3833b023211ba02ac051003225ac02a87ff12e101564ba8e530b56106a028c041127e00644b58825125e02e402a82af000e1154028811501ea018c46d804f0b9204744ba81ab099203dc4a68071162601dc1f380ad09d213b41198205027e1f743ed875914a607fc23780a5060104fe0ce876b04e502b622a8a890eaa276c5278725033a1dac03284dd015a0ca208ec05501ea018c0278051125e010449f801912d60bac4b886150d26258c504817517da2a944a640f591e6018c5e5407788aa1e1407a878c80c701540288007125e010449f801912d63c444b8855b0b5e018c08e81ab0a3603dc4a6406380a224bc020893f003225ac732896314122fb45528e9b12990146020893f000e115402a8019017224bc460806311e63934063846f0eb626b47888051052e3a5a031c05500c63c4475e406380aa24bc020893f000e115400c80b912d625c42ad85af09e607fc3b187790f221ac44a68ebd00c60aa46b48beb02b6383c0ec81ed145e0e143d984a312c62824285882d0a79018e75e8007125e010449f897100aa00644b585af017211542ad81ff0ec61ac44a687db036601dc50484af0cea30f4105811d00c503d652789eb00ca20e4237405581ea04fc26484b71aa601044a6801912d624bc49f800714120154552838512e229cc0d5c1ab12e904fe07a8909037a12bc09f894c837b010454240f581ea3a7467a88da835724fc504820d03f903d60d580f511b506ae48482010082001c00c893f017219cc33a85fb0d262d4c4b140f5987a010449f800708aa00644b589710ab624244128975023a03d43ee87db0fbe1e243ac8aaf0da60a3c3d481bd0f3504fe003825b11810146020893f003225ac4b8855b000e11546574041827e014402084fb12c5068e2f986748083010446081a3129a)))) (q (q (q (ReplayFast.packedGroup 6 0x23e425d8cf4808301cc02088ff0976202c5cf8ea08083010402e8908808301cc48480770952010403b8081121201cc54e8eb3120201c44824081989a01ca020c04111b901de03a88ab031601dc29b80731d6223ec29e877b14a6313409d40779b7e23ec05a807280eb01d403b88dc80eb01d403984d70102146407285f31d41020603984d71202037c03a85a9098617d467a89051206156c695848109c60d5c562890880ef01d403984c310ea17bc2fa8c4d19ea2404482805511fe01c4484407595b601ce47c800b121101c647b80070872181c29b800b11f2139c02187d10fa61ea43bf843d160a33944628c4314c101964bb890905ae2302031c7bb13f6339c488405f895a017a030c4f109de30dc31487dd0fb61f7c55789fb0e2e1c9c3d48def03b6324c10281310e020c5414084e105261dc41ec867b080a191a02fc3a10bba2a0c55f8109093d0176273800680ab008c00c404b8bd20dec25c844b00a60f540e6804a80a712e45888c3e808b036c4db4041804600f401bc29514c23172017c253138d008e01184bb0ea20f0c01184bb1422008c25d880b005e019c1f1803d107a058c3ed402f804600bc2f7857b019900be01184750785008e0058939004600bc0058037052a01042f38d788083002c46589330a6e397c4588041127627b4207893103360e6448f826103121ac41c785bd008a1d9c36a87e10dfa1a44186404180160a543228d78806f002c4998041006e2f645cf4041852a002c73283f4805f002c49c8937029e00bc0208e6511620804349855b055e205c26284af123e24c40cd83990b5e09840c4838f068a2c1c3ae824f034a048a017c00b1769008e00589391266298c3e78a53005e159c0a78693081e247c01188171769010616288f8805f002c49b802f1d06247a017c00b126e298c3e78a53127224cc01183d100c624ea011c4af0d6224c200dc2750611002e003805d0036002c01180f7095e00bc22a80410f9e1f443e487590f52276c029892712ce22e40828d4b018a015467a867512ca16a47288cbb033a0c3c6a28e8c80ab0b94469405380ba006c22a84eb00a633d402a88af05ca232202ac4eb169d014e4d58ca4804700bc00d802300ba11940298949128a248430385c106c2001c0cd8b0109d61f3c3c48759198a306a029c05300aa0c6415f80e9000e019402f876280ab001c009805f0fb5014e01780530016132400d80551c2e23ec67a83f680ab001c275801b0a420cda029c055005e01742328007033613ac13480530a420c7c34685910fba03bc3ac88b908a234ca02ac01b003a0d72017c023005e01545de800b17ce210202ac02300ba119400d8bbd0016001c02a801d01ee0dbc47b890300c223ea017c00709d600bc2908498805f002c02e802f17ce006c00e80f7000e13ac4a380638c5211c2017c02308ca006c5de80630baa3464003819b005e01be45982e5119900be2ea84eb00be148469d87630d1a00bc03240638046006c5de806311ae0b9445e4063800e017c0118bbd0fb61874314825680bf008c4f089fb043901560118bbd1081006e00586930332006c00580230d26392c5aa826508ca0154257805f013e065c1608075016d017e00586931c962d5442040558ea2002a020c0731a05006e0058693170a022c047800b00461a4c7258b5508ca01540208e93003602da020c05d00161a4c7258265000e2d54020800b0046099402e869316aa27a40038e4b00be1f3c3ee8d0305f6018c17f8dd880c7115403189e50ab60fcc6e9801280c711544008929036e248202fc00709d6115402e84650f121d645298a3108da11ac0dc84510ad20d8430980c1018a1b4c47b828d067501560fd800a808313ac22a846516022ebc3e787890eb2294c23581b908a20d6c1b183610182031446482ef125100d60c880ff0251008e02e802300be001c22a84eb00aa00d403188b8806b015400384eb08aa00d4005869316aa017c02e806f0f9e1e243ac80411cde06ec610406f8292001a02ac00709d6115401a800b0d262d54322805f0046017429b87f511d6238445488c306c21724022846b0eb61d6437e87cf18122c0468183eb0c261fec185874e806b008c02e805f000e01544958035124e181c5d74055800e13ac22a805500be008c03784eb08aa23ac5a188ee80df119475a806f16861f3c45c875914d1015602e805f00aa008c78880071d4e287c22a84eb00c7031c397810480bf008c02e800b0992392c349801d01ee017c67a8007194a385c27580610821017e02e800b1c961a4c07b802300ad015600580630d26015400580630d26017c011805d09921edc40b89e9073a2f4c003855b08aa13ac183868102021f3c1b0829c80c7008c02f898900ba001c22a84eb058a014a02fc65d004623ac005846500be2624303805d01ee288202fc00b11ba1a4c02f84c9102e3a3a02fc00b0d26015633984af00c6001a011c00b004612bc5cf805d0046002c25783d101ee0154209402380aa001c275845500ba1194005807700e2017c1e884c90102148409d876314a627ec39387dd0046340a040c05f00160f442648055000e01dc47288cd05be22ca02fc055000e01dc02f816480ef002c75c806280bf015402e846500e2017c00e8d5080bf0174003805f00ee01840804077858a240a02fc08111c10156003805d00be) (ReplayFast.packedGroup 6 0x118c466402b85d603342f180050055033617580050dc9032e3ff80cb05d609fa065c019001601e4002893117820bac34c4087803a001401e80190d32002c6a0848b126d01e600380370a2e00f400c84e7112101be42c803c80af001412a8024806f001402b88d105ca00da02bc00500ae016449a80678016006202cc005048d015e002803d00b2006451a80570dae23a4030c85900bb009c3ed4057800a256c00c800b126a28d401e82fd1286015c4ae8811189a24941c7831d1d5a216444880870c22184c3ee87db0586294c38b81451db6299202cc057000a2bec70c4057800a00f400c8a3510b21f6c013807911d100de01b8005116e00640058543126900de00288b70032002c49a84c3007a015401b88e880ab2b6c2618005028e037c591804f054e2d240c240258032015401285e713f10156005800511960b3402080e700cd009600c800b009e001401288cb05b20b34471804102ea019a012c04f000a015434d861d009e001402a869b00ae00943ed80071bba1c8c01e4025807a0c744fd804f000a1a6c25489e9007a00640bf800702160164347803d0ab61db430889fb1c0e28644ea80070e2e00144688e2708c20bf401284e309e21c1c687820506ae133c2ba84031896091409982f480b3234c17288b880af00140654055811a001600c800b007a001418e82fd00b20154471805d05d62ef467a893b126e12bc02b405d8032002c49c800700ba12bc2628931005e247a02ec0190016202c5cf814e80ab016400c800b000a015416d88b1099233d202cc019001600144658d89000a006400588cb00ba0164030806785ca22c2030c0f70d26392a02ec0050032002c4658805007a24c417288b11cbe392c2d486931276017449c80070732066c030405d8032002c0028e4b0d2624ec01e82fd063a2f9c49b80578732181c756400589761d44002402f871e021a002c005005e12ec67a8c4d173e019c70b402f807a006425d8005173e33d46268023800e0c7400987db13f61f745298ca5010e1ac46a68e3912c9001625d803d004600bc00281a900de36b402e84670fea121c01e8019000e10842908b2b1862015c476406f800a00f418e802f004612ec066806f0cea17546a68087000d033624384bb0cea17541f4406f89ae00f400c84bb0cea16a42ea80070a42116c17287ed11760186314805780c236da00ac013000d0016002802f00ae230c00a82c50081005625d88cd1186015432d85d502fa109c1a880150c82168202bc02305b2239407b8e90800b00bc01184d700ae00140374057805e135c420400581ee12ec4d98aab00d610dc002402f891e008c0338019007a0c7417e802f119a234c7518cbd1d5900be01e801905fa0c7425d86750bf6019c172805708ee22e445986071d5a14840034023897600640178023100e123c1f282e51d5e2c8c3c780df1692090426a8484804700bc40380190046287a002c4af13662aac0e8865b0cea2cac2be819503ce001411081b10aa207cc01840cb807a21040728c5c80231f743f08a530efe0044088402b80560062064c19b1b39031601e891a81872cf46318204818307dc41389ff01a101ce11f833b0db601ca05cce0706a502d63dc89db0f821e5405a4007800e2562051c6170c6a2a840d6825d0146301a05bc4a5155502d631480dd071e1dd42cc8563024502b61c78033848a00cc1864097897a0d1a047c27d08fd01d6103863280c718441194007812e01d403180071265022e500847e800f001c4ab82e705d2233c0cf88b480c7001c4ab8063016902066538245065d018e488846500ea025c14a800712ae203417382e9119e22d40458941033602044a8806312aa025449183610b8a19b458d866b09fa1eec3dc8a1909be1ef45d2840c8103073c7228df9017a16245bb83570b52206a03ac00712ae01d417388ce80eb025c03a8951039e001c4ab80ad14120a9417d8b770b5227f203ac00712ae159c04082b900ea023c47e4081800e255c0568a090cd61eec4fd8080815b001c4ab80ad016b0b4447e40ad816a248c0038957016e255438d87bb13f602b404b84910f1e254417d8b70816f025c0038957016a248c36b89510b8a1ef44a9855b05d222d406f878f164609040d981e506ae2ce424140b5812e001c4ab809d015b0ba445a409f8ab6097c1a9409d898205cc70a4097800e255c16e88e6812717c4200408f800e255c2e385ad119e1ef44a9408b800e255c17382d1119e003c47e40819406244203ac00705a2255a031c00712ae181c2df80630cd501ce2378b1b0195019603a80810bae28e4039861f0802130425f8d1f094e181403240758bae28e430b837b1dc617fc03a406595f2035c049810700c9020603985d7147217f45e3407580e6175c1bd8587073601d410485a280cb138c51a806518aa19f203bc63d154101ce2eb837b147201cc4ef80e1008d01d668f837b0bae28e41e78ee308320fea039c5d706f60fb42c381d30bae28e42fe85a0808f011c153407185761e8a02ec1a9118501060208075118a0b94455404180ea22ac020807711fe01cc7588071120a0bac48488dd060e062c02e8acc80e32424322807711fe02044808071001623e403b85348103002c47c804108c601d432e407380e62414484800b1d6623e2039c0770082178c322820300e501de02080190016)) (q (ReplayFast.packedGroup 6 0xff4283815d02a6072400e4183819613d4094417f86ea160a0bec6af08d505d622a84e507fe2a4a060cbe502460e0c0818b59018103562e688d70ba224aa029c42307bd012e02580d514822c62025c04b00a6188c22440938972024a0b9c4551732340a078c98101e101de03f807682e317740ea416f83ee07520b3c64907d61932091c38304c62f92004c5970b26048c004832882cb00c42184163833e02720acc4e70aed028626080a082ab38f40374139897204e20a4c5ad0f0d026604c83ca805300a40df414780620e8a05fc5dd017d035626080d48227175c08941438bee3ba20a0c26d019d04fe28780d68237046c06c40fd9dc20232073ce2300f1038e4c1808c806b0124263803503e201240a1405985ba0162041c0490bca038a02ccb9d00020ba4454814111ca020c07e80e7027e2384024814300b2388a0a1c5e513ea038c13c8b66827f050409f88e482830ba445488e9173a0004289800111c20ba44548be505d222a418c8b9d0002040c4fa8e2302961174003413f973a0004243808301ce04fc47681410f721dbc38d88eb11de18f45e34141890e2e740008a4f0842123407489f4827f121c0a587b9149e108453240fd890e020c5ce800103b207c471180fd11c216e41c7866b0f821ee43ca8dd681fb2e7400081f11c460ba445484870106016602c8ad911dd039e0738e2305ba38243ee8a1301fa388c16e82e9115201644c288ee81cf000416e82e9115203fc4fa8b9c816316e40a5838f0f72293c64f80b10c5e18c40b8405980b2000446f8e09063a001c28580130e46239421888e880b300640008b9d0bee3ba471187dd01ce284c474851300b2239430b8b19066a238a071c1f1036a038c6888b6481cf05040008b9d05d222a471187dd0fb61f8c50989fb0d6e052c4708049098e00d4630844305d222a42638b9d0092006409f886511be36cc6da831d19ce138c302854f0aa2039c0c1865904d60d020a0c001173a0ba44548e231b5e1f74509814b11c20124263813f006a0a6c630413f8bee17c450f40fd8296238200ec0fd00390006000897a827b0004422413b8002352201fc001007d04de00084d2825f00041e6403b800200ea094c001159d04760008ed28233000477b41178002365a088c0011825042e0008dda820b00046f241018002134207bc0011ac903d60008d6281e300046cc40ed80023112075c0010999039e000869481cb000446c40dd8002258206cc0011041035e0008906819f00044b940cd80021a5a065c00112ed0326000892c817700044a540a5800224f2046c00111e1021e00088be80f300044b7406f800225a2034c00112f1019e000896112ee019c288800680cf000449e84f51122031202ec45309ea1a0456687cf0f92062c0c3875914a6276c506846d091a029452c876b0651016653c805785ba23aa02ac4831c2a0e02028c95d12e2139c70040418ede23da01ec2d1120229e448140378b8a2122008c0110d7d00ae2fb8ee6804b17dc02484c71a51008e0008c470de6241a00ec0cf01750066000897705ba23ca008c78f16922c8a005c2dd1c850016000869500a100060008041058a00ac000804100462f1400288eb164a015a002c0010082008c00588e5000a020c01288ef0056080401b8bc51d0a238421c85c11c1229d43ee87df0fc223b439d87a90efe3aac2a088e3067e0d845fd860b1971002e00c800100820044011800b058a238a008c025000a1a644fb400180ce0004011801d002200f449c4011803a0004012800500aa017456d816f002201642fd405d8046357202ac001004600f678886ee803b00ac0008023004a001402c893b11c618a416d88b102de12dc0348936802300040028adb02aa0f1c3f34001804a008c002805500f2000400e806712622e9c008891f1d0a362a008c939000e00dc0028a090711000602a8005007a01e4003819b00ba0a1401b8669146a01bc42c8d5b09ca1f743f080110da61dfc000855b038a044203cc05d00aa019c037803700aa019c4988517004a021a037c2db1161017602a802300af019c4714055804a0014568802b1e220152012c03d0046001462e8019001600f40118037004a238c18e8c59000d00960128f11004a3aac00c8eb300ad0096012802b0452015202bc023000a00f451a84a100ba215202ac005004600646d9803d006e298462684a9146a01543fa88ed115223844728e09063a062c52b838f0fb61f8415a866508be03644fd87170efe03b464c8c6905e610cc21a405580c200f2015c00500460232012c019006e001401e8a090aee001a011c03d0046001c02a8037000a0064504800b11620bf40c585111599008e01180051dc9008e00c806f004a00f4015805716e62d540118e1680df27dc012c02b000a1a640378059004901be01e801905fa001451a806f0fb627ec01b89d7000d015e01e8055006e001c3918019006e001c0158005146a18743f0877f0fba294c273811108b61fcc6dc82e5115d015601b8055000e144402b88550fba294c01b802b000e144474280050032298400584b70986032202bc037000e1444002803d068601e400c4055800a015c51a8005007a006402a80799412224202bc00500562b0402b8698805701e401b8005007a006400580cb005624c451a847705d622cc4a484b50ef227ec71c82e5128a) (ReplayFast.packedGroup 6 0x4591878f01be07245a48d2301cf120c1ba80fa81c7075445840058002025c0e78e811c8a162423c800481a700042d485bb0b662ddc46b40c7905237d2061c6d7000102d60e288048143041449485d111a900ae314802a81270a4c140408d87e20f12045ca190ed2276c527806189be16b42ad8795166a0a4c34283ef16da06d4063405989fe325a019c0f3122636a419383ba804f25747198e00804b00040e581c31622022a00cca1913e627ec48b8913122a22b41268cef10062644390818b064e0914061400b852a000600580c50016023406580270fb60b64072800100320b6c04386e701760c7400a400b8032009416e88f311de00045ce800b0106238438d87bb0f7227ec4ed803311d638e446f403385ba00646d78bc6803713bc2788205026200ca00cc019004a033c03c862900361f6c58680c4803703dc0464019800200640308059004a06dc07382dd11ca1fd407188ef1862054c471866b003606243dd87b913f6276c676802d805a1a2a030c2af00b2009416e8a1f01c623b447781b705ce2e7447280930cd6028447040598002009402c80cf00f218a406e80610163060c0524061855e0374065808d05b603b403040a18f72276c0b6830f016900d61d280fa80671c043b8402b8c1e1924116867e804b00940ee8001004a1ef45ce4025804a02340ae819d004a02ec03c808d030a0b64072802b021a00cc05280c901ee1d8c0c38006806717ac30b817f01fa161406981cd190500ae0128079033a02ec046806f018a156c18e828514da001a012c00b05ba067447288ed030a14dc00082af0c8a04545ce82e7004a0434470838f0b72052c0b680b10f821ee429486fd13b62b4c019402585ce2e7408a82dd033a239447681850a6e00041578645006a23ac0de802511c219ac1c7816d01621f043dc85290dfa1e544ed8bdf0065009625e80250bee0284282802a80c3018406241b99aa625344b8892f016305b4058419d800206140ce81b9011906760db818483370c142788680830b01640bac0dd0196001c0ac80c4829327ec64c8ceb013d050e2738934824f18f4643410d8bd2112c2638025002e01242148379048601b40c9819a8097129423e837d18762af4025852f148a0f7c30b86370c06088c6c2402588960092082c5bb0b72232207ec5eb16a1017602e80a48057112c2fb8049005602844328e3e81ef032c01380c480c7184c03140e993f6381c2d6855b04be33bc1a982c90d3d031e33282930d0a0b841038273171e1d2c15983db069901d652789db08b614846588a0d0d0a1dac03a4057889617740864037949e276c22d801319621a141c5825100e900d6063803501ea00040638037027a059c08e4037806a01bc06580c7019e181c052808d020a03dc4cd81190f9e31243c48759053e333c2b8403580b2074c02b80c7006a0b7450f403585ba031c47980fd11de181c000800b173a0b9c01a86e711c219ac0a98361006e1eec58d84fd143227ec0ce40c781d2031c033405d81ba032c09d805d017503a602c80c7829201bc0ba80790ab6029404680c7019204642d780e903be34d2074c5af0ab6029433282970532279a063c175029201e4052808d00de06140ef8001014a02340f3855b0d961f2406585b101ca031c657856d1331031e05e80c7010e131c02480170286049c1c280bb01d218e20f3c0cb014a156c365870b0f921e1404681e7195e04142b7867e83cf156c065829f0aea11a453141e589fa0f820c2c285018905b6295871302da2d7a0a4c149126e05d449c88e3127e16b40c2866a83c30754003414985ba23ac0ba81bd11da05240dbc1b7000107560ea866a805307945c682310051052647987f511ca054c33581890f761f043dc89e113f61e544ed8a4f029a1a141a98613029208bc33f41df88aa001a0bac17503bb023400087bd05b203920edc4eb000d05d60ba81d385ba238a0bac2dd02e900c631a85df03de2ca4018417591e61fd40ba81150c8a074c0ebc7bb0006001a0cec19d0cfd075600187ba83a723ac3358d150b8a230c4708035000106163dd8027121905f616780d682eb002c046815d85b6021a0a9c8e308a62392096c2d111f102ae06e80a509ca11540c5817502ba05f40a980bd0ef20d5c08c83d70e4e06142ee83a105aa2a0c09680aa838f0e0c08181d91c26128a0e2ca05101106fe2d688b88287050c0b241bd94ee23aa0ddc2d111ee171448041b985b60b64043800f01c906de005800f1739059e2f28ec481ef0b6c07b82d9036e021a02dc16700b506de04180e4836b0d6c143405b80b619320d9c5370779068616581a480fb0d84507830f0b96114c28a8b1b103601f4139824504561c1c60d8a671896198c63782ca8053068401441b191663494456408b811601b20d6c1c303d229ec160821102f60964199404180820b443dc88fb11fe276c59741ab82760b44758404185a2010448041a98422084c2fb804c834f387452041998752167a018c4b10062066421f41a58c5a077a0d1c16b04e60ef409a84d905961b4a0cec5710af2157c1178028833701242f88443098e2e544328b8a833312c455f41978b6e16cc072419587220a02025c4310096129455e865b1876126c55683ad088e15420c3c5211b7506161d3835482bb2a4c06e415389b631cc29e401d99fa0dd42558cfd1a56))) (q (q (ReplayFast.packedGroup 6 0x9a010c9810062008a00bc0011c42186c00b400d8002007c04a898100120334006802103560114020885502c21f6c30289fb01e500860068981004618d400085df06222ca406880211ac20a9a010c5df0066008432a403383321132006c0011302025401182e90c8a003404e81ab10aa1f743ed8759016a001c001812c803f000400487bd1bee007c01985d3017e399c01e804f006a02cc03b80710322063c0538a4100da03441b98b0e806b00042e98e670c761d1c6f98035057d00f600085d31cce112c26381270226064407f80d1024900ce00480330f7a007c6fb802901ce045401e80af004f009c003403d800217742638104803f000400480330f7a37dc00f85d3017e2f5401e804f012629040d3858101b604ac02380ea807b174c0738df7181e019405c401f800200cc00487bd01ce303c6fb80b901be1e3c59188271ac22d2400f81f702e20e040804033801200cc6fb803797ca048c3a38b59020627fc03f403381fa2d944fa80a90e8e099a013c0090b1a191433587bb0f72278405a8003006d002600080091302041c019802700c61b5c168803d11ea240c3fc88fb1202384447c87bb0f821ee42ad808a80c70004011819f1301009e0008095020e26040d588550e261f6c2d489fb008a009c76e80f2808b00040118981092202740204033800202540118981006612c403185eb039e0e547448045055a26dc30282fb1672064c0868eac80c700cc4c08023012a00e4174864505a200f43fc81d711f100e60cf800080670254019806300710256168890880c7000436b898080730b4424a8903120234c42d689fc806700440114009806600246fb800b181e00a40738001011e37dc03180950b5202842dd8e671d12112c2638621118e01b401c80db0326057c053855101f6142c0a18605112902566fb81150c8a046c17381e11195018e04786c7023619ac3dd87b913b6018a047c2e711a9018e4fd89e108b20b9c28a8ad3118e232c469827319ce0534031407385ce232a014c00101be1e3c59182411905002e09181648013000401982af0402002c4b882e91182067c04a800f018624fc6bd892f129a379c4b58ed70cd606240b68a8f0ab61f043ca80088017000407480e30016023c01485ad0dae03b2014c0010cd61eec3e087b90f2a276c36b82e913c202d44fd88ad116622e44588e07013d002e00080e301d208040198645022a02540618ed70016054c014400b801619ac3dd89e1016a1ee44ed871713f6286448b8965125224e44a38da705fa2c34703842f08a6078c0a68515075e137c039824b05260bc2014c66b0f761ee44ed87c10f2a1bf45698029126e251449381e3015900a60058ad30e2e27ec50c855b19de097c087831d05fa216409080ad126206cc35d836102d600a417940ad8a6e1454056412193f6200c4f080b5123e248404fc14d0a2a027a087c001121a355c485836103fd038e0618033001e023c0878033001e03a432280070cd61eec50c89f305d2038a074c0010066067c36b808f01d2043e2d680ed85d222e2074c0010066067c01280070cd61ee44ed82e90361023e17488ba80ab00040cf84b9011e26cc0f481c3027209ec0d440258002067c252865b13660094152831704f606a40f481ed028d00ce019805501cf0b9c46d405580660124607805501730b9c4688335119501566fb80ed00a90226073812080ab0004028cdf70f1e2c8c5a48d6101be209c00f8054809337dc284812317ca007c3a38b59020632443cf4033800200cc4b889631b020ba4024893f00a225346a9859d0e26379c2d68e8112d5014601982e9118225c4289812307062f9449781d9066616e40a580890f820e143ca8a2f018625aa024c00111820abc36b8011013a3b5c0dc4033800200cc02480b90dae009a024c001000e1b5c00c8ed7013a0ba40df88ba8033000433587bb0f821ee43e18a13143227ec3ca89db0efe27cc00c80e919fe1e3a019c001000e056436b80331dae144c174810f116d00ce098866b0f761f043dc87c3143227ec3ca89db0efe27cc02880491a86389c3098611197609340a4803282b3001c00882e9115a056445b4027804e1f3c3e48a5313b635f40ae8d5512b905762d6858f1a8d009e01385ad1a8502e6000866b0f7627ec01380b90dae350a05cc66b0f7627ec07989e1016a1f0c3bf87b9149e276c3e087951432156c3098611049a097c0198149128624d45a0806180c21cfa00cc2e9003202e445b4011802200020a9c66b0f761ee44f08a4f016a075449c89310d62247a074c9fb12b6244c0cd80e882a3381c04f40b999d627ec64c88bb0fda22e44c880b8828717a45ba40e981d22572087c8bb11720bdc45840a9800207c44fa86e7015201340d681088093012433e4093819a29740a8401b89e213bc1028093003500de48f803712610086000861b0c6a177c0d786fb16520c440108bfd021d04c62758142821b142c329407f80022f941c181f700fe03440bc40f98f761ee44fd89db1c6e043400340bf9d12000202bc44b0bba18d4598878b00ae3adc1a7404989d63bba00bc001089617742638049002e07ac05f839b0262034407c41318c7a2b0c010410d89d624346928930820b049c0b7819101fe0494068839b0f1503f60f8817080cb0004032809d01be05bc41340f78002037c2608c8481db) (ReplayFast.packedGroup 6 0x322006c009018a001c0378005001a035c01f800e8023002c01a886d0085003e01a800b007a229418d8895026604d40d08176801b000c0b389f516ca07c40bd8d1b0c7e1d1c19980a91ace003c56a4005801600d400180090c0a181c010806e8007002c0048079000602943148018800700240628009001a0044018808705ca039400b8003000a00ac00f40118016002401a80790c522c343f0877f0022032406e84390e3a001a008c0090016003403c86290022029400a802d01ca396c3d289fb006a2c040034015801200d40058011014a005429b80790c520ecc006860f005a03940cb8009006a00f40058277018a04a417e831d161a13fc01187df0fc61bc43d486b700b60d0403d818c803300d4004800709d604a200ac0110016002403c862901620372008c009001a00b407b802501c90036001800901e9002e0018009019d000e00580a3001200d401e800d01ae001c00880a50c8a042c00a80bb199616443ed80ef0005005601a800900160044052800709d630b408c8c8d0eb21f3c50180c4801b00d40048011014a001c275800d002a04646c38c8c802b00340038019006a002405d800b01fa177400880a509d619f43e787c90fa61d6452989db0efe2a241ab80150896089c04c40158022005200cc009001603f42ee80070022309c02f83a1010e2a0c055850b026e2934084400d806a002400880a5000e13ac005858d0c8a1ef403380e5001a046401c803701762a2403a8754802b00d400480a501ba13d405d813b067a0172008c0090022021c01d80090022021c0be87bd0015004601480408017002401a80070036031400880a509d6224406180670a42039405d811700160092008c009018a006c03c8011063a2c343ee87db155e27ec38b80450176002400d80c301ca045c00e84a5002a196c31b401180120314003801b00f2185c58c80c9063a004401780ba8023002400d80c301ca185c313801d094a009c03580110122006411c8603163e011a00ac01b0c2e009c0088091181601ac2528b190cb6012c23d80150472026c301804780a6126a00ec009003a0092022c009006a00f417e85670c8a185c0618b1901ca03240b486631406339c63482f3028a0232011c035007a13f427f8232803700240118087003600ee17280e480730024012c2e5010d008e00480350036039402080c500de03c400580bb005202941ee8035007a002405d845300f216c42ad81e508c2031401181291122280c317852b0f9e1f443e482070222137c3a5829305c204bc1ed835b0699008e0048035007a01e42d8855b03ca02ec230822509fe08cc011852b0a5209ca011c035001200f405d80790ab6216444a88910fba184c30884ff14a604441028c7b05260a440ca401b801201e4037801b000e00d400480a5018a0bf42ad817309d611546818293052204a444887cf0c5e18c429387591a0a04ba00dc03d006a002402080c5063a0bf403c806f0ab6001c01180bb08b614845368013112a224401d82910fba1f6c30984e314a61c5c02a801b070e0322011c041007200940114041801205d201ec00901b100d600480ca804f129401380b68067149c196868c800321e4000401d803a0002018c097000100b6740800080570604000402793660002010c1610001007e6f8800080330a94000401786be000200ac2ab000100460e88000801b181402b4009801200346fb898101ce00640108073002e007c00880d5006e009c6074011803e005c00689811bee004400c807301ce309c2eb8c0f08a60c7400a81db1a75009e229866b02361eec3dc89fb13b6293c0f186850101007e00682e7118d005e0068011003201cc004802101ce023c00b8629003e303c3358ad902361eec3e087b90a5227ec3d489db19da00ac016401f801a01244c04011800200344c08df70012007c0608009001a04f400c801101cd008617388d6803f039c17381c08033000400689811bee037c591878f04822d2418b8157003203dc63b804f011100660008051001b0004006801f003239146978d6102b63484010837f1be100860008e810031007e000800d004600640e78e451d0234bc6fc809101c20134042823d062d00660068023001200640f88b6513ea059c3a3826702f602a456383ab1a3500661748eae801b000400c8879001a02540048141003e0b4409f401f82aa181c00f82d109290066000800d001205041688ea112063a0431488f70f563692006c001001200343738879010607c45b289f5023a0c643a382670b4e359c007866b0f761ee450c89e10e2e276c05a8019123a25ac49f892f129a01f44ba40198002002443c811d002303e4335400f80022c8c3c78b49023d00360008009002200340e78e451d0237e405e8ed90b120d5c33587b913b6031c0ef881a801b00440048ea900d2053c00c800f1c2e046c0064019802200240348ea90cd60c743dd87c10f721c4c4fd879513b6142c0108d4e80230004157811500120044248819f02c604740dc8019000d005e0698cc6801b19ac3dc8a4f13b61f043ca87bb1432114c006896b002e25c2006c9fb00b20032010c00917ca0c643458e35038e394200fc7cb0cd5005e2ad8060801b01a450c89f313b627ec0f18515010225b40a8896680130004004801f130221e400f8009001a00844c08023012a00e400b82e90376)) (q (ReplayFast.packedGroup 2 0xc062806f00020394003831d1c721f244ed80f1000b0b940098087006e02ea000c00300020024005803d006a001c0378005018a0034052845509d62c043e787c913b61c5400780d7007e0c9400886190656267442884df0066283c0d281a30e062d8417c8303043d003e00580350012000c05281671686) (ReplayFast.packedGroup 1 0x407880350012000c062800101ca0c74003800b014a16943e489db0009002e00480410002039400580310049002e01a800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470574 : (runProg 6 (evenMask 217) (s2470574,get4 s2470574 0) p2470574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h58 h59 h63 h64 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,Z951,(R u70 Z1951 70),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨(R u71 Z302 71),Z3992,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1215 u96 96),(R (R Z2167 u105 105) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z507,Z4070,Z507,Z507⟩,Z1488,Z2351,Z3517⟩,⟨Z735,Z1742,Z2586,Z3763⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u117 Z1037 117),(R u71 Z1997 71),Z2791⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4010,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1294 u58 58),(R Z2221 u123 123),Z3319⟩,⟨⟨(R Z574 u92 92),Z4103,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u63 (R u32 Z1543 32) 63),(R u63 Z2394 63),Z3616⟩,⟨(R u1 Z800 1),Z1780,(R (R Z2642 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3952 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z2038,(R u117 Z2845 117)⟩,⟨⟨Z425,(R Z4030 u126 126),Z425,Z425⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2264,Z3372⟩,⟨⟨(R u6 Z638 6),(R Z4123 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z868,(R Z1825 u44 44),Z2659,Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3972,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨Z466,Z4051,Z466,Z466⟩,(R u28 Z1390 28),(R Z2302 u61 61),Z3424⟩,⟨⟨(R u7 Z688 7),Z4144,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1707,(R u57 Z2502 57),Z3716⟩,⟨Z911,(R u6 Z1909 6),Z2681,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R u7 Z1967 7),Z2765⟩,⟨⟨(R u71 Z310 71),Z3996,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1226 57),Z2181,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z516,(R Z4075 u126 126),Z516,Z516⟩,(R u32 Z1496 32),(R (R Z2380 u109 109) u126 126),Z3540⟩,⟨(R u32 Z755 32),Z1749,(R (R Z2592 u113 113) u122 122),Z3778⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3939,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1067 6),(R u71 Z2003 71),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z376 1),Z4016,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2252,Z3325⟩,⟨⟨(R Z578 u92 92),Z4107,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u63 Z1550 63),(R u63 Z2399 63),Z3632⟩,⟨(R u1 Z811 1),Z1789,Z2647,Z3829⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R u7 Z1124 7),Z2048,(R Z2881 u64 64)⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,(R u28 Z1378 28),Z2268,Z3378⟩,⟨⟨(R u6 Z650 6),Z4128,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1653 1),Z2469,Z3666⟩,⟨Z880,Z1841,Z2663,Z3873⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3976 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z2135,Z3052⟩,⟨⟨Z474,Z4055,Z474,Z474⟩,(R u32 (R u28 Z1394 28) 32),Z2334,Z3441⟩,⟨⟨(R u7 Z700 7),Z4150,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1718,Z2547,Z3722⟩,⟨Z926,(R u6 Z1920 6),Z2685,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z998 u92 92),(R u7 Z1974 7),Z2770⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4000,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1234 57),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z525,(R (R Z4081 u93 93) u109 109),Z525,Z525⟩,(R (R Z1528 u93 93) u96 96),(R u63 Z2385 63),Z3572⟩,⟨Z772,Z1760,Z2607,Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3944,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),Z2019,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z383 1),Z4021,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u28 Z1325 28),Z2256,Z3333⟩,⟨⟨Z590,Z4113,Z590,Z590⟩,(R (R (R Z1583 u93 93) u96 96) u127 127),Z2415,Z3642⟩,⟨(R (R Z840 u89 89) u113 113),Z1798,Z2651,Z3835⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3962 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),Z2061,Z2887⟩,⟨⟨Z450,Z4040,Z450,Z450⟩,(R u32 (R u28 Z1382 28) 32),Z2274,Z3385⟩,⟨⟨(R u70 Z667 70),(R Z4133 u109 109),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1673 65),Z2483,Z3692⟩,⟨Z889,Z1849,Z2667,Z3877⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3982,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1172 32),(R Z2142 u58 58),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z490,Z4060,Z490,Z490⟩,(R Z1450 u61 61),Z2339,Z3470⟩,⟨⟨(R u7 Z706 7),(R Z4156 u126 126),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1724,(R Z2562 u58 58),Z3746⟩,⟨Z933,(R u6 Z1925 6),Z2689,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1003 u92 92),(R u71 Z1988 71),(R u117 Z2782 117)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4004,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1272 28),Z2214,(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨⟨(R u28 Z530 28),(R Z4086 u93 93),(R u28 Z530 28),(R u28 Z530 28)⟩,Z1534,Z2389,Z3593⟩,⟨(R Z790 u96 96),Z1772,(R Z2619 u59 59),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),Z2028,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z399 65),Z4025,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1348 u59 59),Z2260,Z3341⟩,⟨⟨(R Z602 u5 5),Z4117,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1590 32),Z2437,Z3653⟩,⟨Z858,(R Z1821 u44 44),Z2655,Z3858⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3966,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R u57 Z2074 57),Z2908⟩,⟨⟨Z457,Z4045,Z457,Z457⟩,(R u32 (R u28 Z1386 28) 32),Z2289,Z3412⟩,⟨⟨(R u70 Z674 70),(R (R Z4138 u109 109) u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1695,Z2487,Z3710⟩,⟨Z898,(R (R Z1875 u5 5) u53 53),Z2677,Z3881⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3986,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1196,Z2158,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z501,Z4066,Z501,Z501⟩,(R Z1454 u61 61),Z2343,Z3501⟩,⟨(R u71 Z726 71),Z1731,(R Z2567 u58 58),Z3759⟩,⟨Z942,(R u70 Z1944 70),Z2693,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,Z1958,(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u71 Z303 71),Z3993,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1220 57),(R (R Z2168 u105 105) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z510,Z4071,Z510,Z510⟩,Z1490,Z2366,Z3519⟩,⟨Z739,Z1744,(R (R Z2588 u113 113) u122 122),Z3769⟩⟩,⟨⟨⟨Z35,Z3934,Z35,Z35⟩,(R u117 Z1043 117),(R u71 Z1999 71),Z2792⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4011 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,(R (R Z2222 u105 105) u123 123),Z3320⟩,⟨⟨Z575,(R Z4104 u109 109),Z575,Z575⟩,(R u63 (R u32 Z1544 32) 63),Z2395,Z3619⟩,⟨(R u1 Z802 1),Z1783,(R Z2643 u113 113),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),Z2042,(R Z2857 u127 127)⟩,⟨⟨Z431,Z4032,Z431,Z431⟩,(R (R Z1374 u89 89) u123 123),Z2265,Z3373⟩,⟨⟨(R u6 Z641 6),Z4124,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1640,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z873,Z1828,Z2660,Z3863⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3973,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨Z468,Z4052,Z468,Z468⟩,(R u28 Z1391 28),Z2329,Z3425⟩,⟨⟨(R u7 Z694 7),(R Z4145 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1710,(R u57 Z2503 57),Z3718⟩,⟨Z913,(R u6 Z1912 6),Z2682,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,(R u7 Z1968 7),Z2766⟩,⟨⟨(R u71 Z311 71),(R Z3997 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,(R Z4078 u93 93),Z519,Z519⟩,(R u32 Z1497 32),Z2382,Z3563⟩,⟨(R u32 Z758 32),Z1751,(R Z2593 u122 122),Z3780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3940,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u71 Z2004 71),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z377 1),Z4017,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1320 u89 89) u122 122),Z2253,Z3327⟩,⟨⟨(R Z579 u92 92),Z4109,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u63 Z1552 63),(R u63 Z2401 63),Z3633⟩,⟨(R u65 Z821 65),Z1794,Z2648,Z3830⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R u7 Z1126 7),Z2054,(R Z2883 u64 64)⟩,⟨⟨Z442,Z4037,Z442,Z442⟩,(R u28 Z1379 28),Z2269,Z3380⟩,⟨⟨(R u6 Z651 6),Z4129,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1656 1),Z2471,Z3670⟩,⟨Z882,Z1846,Z2664,Z3874⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3979,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u28 Z1395 28),Z2335,Z3443⟩,⟨⟨(R u7 Z701 7),(R Z4151 u126 126),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1720,Z2548,Z3733⟩,⟨Z928,(R u6 Z1921 6),Z2686,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z999 u92 92),(R u7 Z1976 7),Z2771⟩,⟨⟨Z315,Z4001,Z315,Z315⟩,(R u57 Z1235 57),(R Z2196 u59 59),Z3307⟩,⟨⟨Z526,(R Z4082 u93 93),Z526,Z526⟩,(R (R (R Z1529 u93 93) u96 96) u126 126),Z2386,Z3581⟩,⟨Z778,Z1763,(R Z2615 u59 59),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),Z2022,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z385 1),Z4022,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u28 Z1330 28),Z2257,Z3335⟩,⟨⟨Z596,(R Z4114 u109 109),Z596,Z596⟩,(R (R (R Z1584 u93 93) u96 96) u127 127),(R (R Z2432 u109 109) u127 127),Z3644⟩,⟨Z845,Z1799,Z2652,Z3837⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3963,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1132,(R u57 Z2067 57),Z2899⟩,⟨⟨Z451,Z4041,Z451,Z451⟩,(R u28 Z1383 28),Z2275,Z3386⟩,⟨⟨(R u70 Z668 70),(R Z4134 u109 109),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1679 65),Z2484,Z3696⟩,⟨Z892,Z1850,Z2674,Z3878⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3983,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1176,(R (R Z2143 u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z493,(R Z4061 u126 126),Z493,Z493⟩,(R Z1451 u61 61),Z2340,Z3472⟩,⟨⟨(R u71 Z717 71),Z4162,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1725,(R Z2563 u58 58),Z3756⟩,⟨Z935,(R u70 Z1935 70),Z2690,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,(R u71 Z1991 71),(R u117 Z2783 117)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4007,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1275,(R (R Z2217 u105 105) u123 123),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u28 Z533 28),(R Z4087 u93 93),(R u28 Z533 28),(R u28 Z533 28)⟩,(R u32 Z1535 32),(R u63 Z2390 63),Z3596⟩,⟨(R Z791 u96 96),Z1775,Z2630,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),Z2033,Z2838⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4026,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1365,Z2261,Z3351⟩,⟨⟨Z607,Z4119,Z607,Z607⟩,(R u32 (R u28 Z1593 28) 32),(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z860,Z1822,Z2656,Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3967,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u57 Z2076 57),Z2909⟩,⟨⟨Z459,(R Z4046 u126 126),Z459,Z459⟩,(R u32 (R u28 Z1387 28) 32),(R Z2297 u61 61),Z3415⟩,⟨⟨(R u70 Z676 70),Z4140,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1701,(R u57 Z2490 57),Z3712⟩,⟨Z902,(R (R Z1876 u5 5) u53 53),Z2678,Z3882⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3987 u93 93),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1202,Z2161,Z3178⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1481,Z2345,Z3509⟩,⟨(R u71 Z729 71),Z1733,Z2579,Z3760⟩,⟨Z945,(R u70 Z1947 70),Z2696,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3917,(R u1 Z10 1),(R u1 Z10 1)⟩,Z974,(R u7 Z1962 7),Z2753⟩,⟨⟨(R u71 Z308 71),Z3994,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1223 57),(R Z2169 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1491,Z2368,Z3521⟩,⟨Z746,Z1746,(R (R Z2589 u113 113) u122 122),Z3775⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3935 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1051 u69 69) u93 93),(R u71 Z2000 71),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z370 1),(R Z4012 u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2250,Z3321⟩,⟨⟨(R Z576 u92 92),Z4105,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u63 Z1547 63),(R u63 Z2396 63),Z3620⟩,⟨(R u1 Z806 1),Z1784,(R (R Z2644 u113 113) u123 123),Z3827⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R u70 Z1103 70),Z2043,Z2859⟩,⟨⟨Z434,Z4033,Z434,Z434⟩,(R u32 (R u28 Z1376 28) 32),Z2266,Z3375⟩,⟨⟨(R u6 Z642 6),Z4125,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u1 Z1644 1),Z2464,Z3663⟩,⟨Z875,Z1832,Z2661,Z3866⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3974,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,(R u32 (R u28 Z1392 28) 32),Z2330,Z3427⟩,⟨⟨(R u7 Z695 7),Z4147,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1715,(R Z2511 u53 53),Z3719⟩,⟨Z916,(R u6 Z1915 6),Z2683,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3921 u109 109),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z987,(R u7 Z1971 7),Z2767⟩,⟨⟨(R u71 Z312 71),(R Z3998 u109 109),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z521,(R Z4079 u93 93),Z521,Z521⟩,Z1499,Z2383,Z3564⟩,⟨Z761,Z1752,Z2594,Z3782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3942,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),Z2011,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z379 1),(R Z4018 u93 93),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1321 u92 92) u122 122),Z2254,Z3328⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,(R u63 Z1553 63),Z2404,Z3635⟩,⟨(R u65 Z824 65),Z1795,Z2649,Z3831⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,(R u7 Z1127 7),Z2059,(R Z2884 u64 64)⟩,⟨⟨Z443,Z4038,Z443,Z443⟩,(R u32 (R u28 Z1380 28) 32),Z2270,Z3382⟩,⟨⟨(R u6 Z653 6),(R Z4130 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1661,Z2477,Z3689⟩,⟨Z884,Z1847,Z2665,Z3875⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3980,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1168 32),(R (R Z2140 u44 44) u58 58),Z3095⟩,⟨⟨Z481,Z4057,Z481,Z481⟩,(R u28 Z1399 28),Z2336,Z3446⟩,⟨⟨(R u7 Z703 7),Z4154,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1721,Z2553,Z3735⟩,⟨Z929,(R u6 Z1923 6),Z2687,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1001 u92 92),(R u7 Z1977 7),(R Z2776 u53 53)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4002,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,Z2201,(R (R (R Z3312 u96 96) u126 126) u127 127)⟩,⟨⟨Z527,(R Z4083 u93 93),Z527,Z527⟩,(R (R (R Z1530 u93 93) u96 96) u126 126),Z2387,Z3589⟩,⟨(R Z786 u96 96),Z1768,(R Z2616 u59 59),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),Z2023,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z386 1),(R Z4023 u109 109),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1333,Z2258,Z3337⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,(R u32 (R u28 Z1588 28) 32),(R (R Z2434 u109 109) u127 127),Z3651⟩,⟨Z849,Z1800,Z2653,Z3840⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3964,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u57 Z2070 57),Z2906⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,(R u28 Z1384 28),Z2280,Z3388⟩,⟨⟨(R u70 Z670 70),(R Z4136 u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1687 u105 105) u113 113),Z2485,Z3707⟩,⟨Z894,Z1851,Z2675,Z3879⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3984,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u32 Z1178 32),Z2154,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z495,(R Z4063 u93 93),Z495,Z495⟩,(R Z1452 u61 61),Z2341,Z3491⟩,⟨⟨(R u71 Z720 71),(R Z4163 u126 126),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1727,(R Z2565 u58 58),Z3757⟩,⟨Z937,(R u70 Z1938 70),Z2691,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1015,(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4008,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1277,(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨⟨(R u28 Z539 28),(R (R Z4088 u93 93) u126 126),(R u28 Z539 28),(R u28 Z539 28)⟩,(R u63 (R u32 Z1538 32) 63),(R u63 Z2392 63),Z3613⟩,⟨(R u1 Z795 1),Z1777,Z2639,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),Z2034,Z2839⟩,⟨⟨Z421,Z4028,Z421,Z421⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2262,Z3352⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,(R u32 (R u28 Z1599 28) 32),(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨Z863,(R Z1823 u44 44),Z2657,Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3968,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u57 Z2078 57),Z2910⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,(R u32 (R u28 Z1388 28) 32),(R Z2299 u61 61),Z3417⟩,⟨⟨(R u70 Z677 70),Z4141,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1704,(R u57 Z2496 57),Z3713⟩,⟨Z905,(R u117 Z1884 117),Z2679,Z3883⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3988 u93 93),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1210 u96 96),(R (R Z2164 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z504,(R Z4068 u109 109),Z504,Z504⟩,(R u32 Z1485 32),Z2346,Z3514⟩,⟨(R u71 Z730 71),Z1736,Z2580,Z3761⟩,⟨Z947,(R u70 Z1949 70),(R u125 (R u117 Z2728 117) 125),(R Z3911 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3918,(R u1 Z11 1),(R u1 Z11 1)⟩,Z978,(R u7 Z1965 7),Z2764⟩,⟨⟨(R u71 Z309 71),Z3995,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1225 57),Z2170,(R u63 Z3231 63)⟩,⟨⟨Z513,Z4074,Z513,Z513⟩,(R u32 Z1494 32),(R (R Z2379 u109 109) u126 126),Z3524⟩,⟨(R u32 Z749 32),Z1748,(R (R Z2591 u113 113) u122 122),Z3776⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3936 u126 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2251,Z3323⟩,⟨⟨(R Z577 u92 92),Z4106,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u63 Z1549 63),(R u63 Z2398 63),Z3627⟩,⟨(R u1 Z809 1),Z1786,(R (R Z2646 u113 113) u123 123),Z3828⟩⟩,⟨⟨⟨Z162,Z3957,Z162,Z162⟩,(R u7 Z1118 7),Z2045,(R Z2880 u64 64)⟩,⟨⟨Z437,(R Z4034 u93 93),Z437,Z437⟩,(R u28 Z1377 28),Z2267,Z3376⟩,⟨⟨(R u6 Z647 6),Z4126,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1647 1),Z2467,Z3665⟩,⟨Z876,Z1835,Z2662,Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3975 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z472,(R Z4054 u109 109),Z472,Z472⟩,(R u32 (R u28 Z1393 28) 32),Z2332,Z3430⟩,⟨⟨(R u7 Z697 7),Z4149,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1716,Z2541,Z3721⟩,⟨Z919,(R u6 Z1918 6),Z2684,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3922 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,(R u7 Z1973 7),Z2768⟩,⟨⟨(R u71 Z313 71),Z3999,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z522,(R Z4080 u93 93),Z522,Z522⟩,Z1500,Z2384,Z3566⟩,⟨Z766,Z1754,Z2600,Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3943,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),Z2016,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z382 1),Z4020,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1322,Z2255,Z3331⟩,⟨⟨Z584,(R Z4111 u126 126),Z584,Z584⟩,(R (R (R Z1582 u93 93) u96 96) u127 127),Z2413,Z3641⟩,⟨(R u65 Z830 65),Z1797,Z2650,Z3833⟩⟩,⟨⟨⟨Z190,(R Z3961 u109 109),Z190,Z190⟩,(R u7 Z1129 7),Z2060,(R Z2885 u64 64)⟩,⟨⟨Z448,(R Z4039 u109 109),Z448,Z448⟩,(R u32 (R u28 Z1381 28) 32),Z2271,Z3384⟩,⟨⟨(R u70 Z664 70),(R Z4132 u109 109),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1670 65),Z2482,Z3690⟩,⟨Z886,Z1848,Z2666,Z3876⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3981,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1170,(R (R Z2141 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,Z1431,Z2337,Z3469⟩,⟨⟨(R u7 Z704 7),Z4155,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1722,Z2560,Z3739⟩,⟨Z931,(R u6 Z1924 6),Z2688,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1002 u92 92),(R u7 Z1978 7),(R u117 Z2780 117)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4003,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u28 Z1271 28),Z2205,(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨⟨Z528,(R Z4084 u93 93),Z528,Z528⟩,(R (R (R Z1531 u93 93) u96 96) u126 126),(R u63 Z2388 63),Z3591⟩,⟨(R Z789 u96 96),Z1769,(R Z2618 u59 59),Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),Z2025,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z396 65),Z4024,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1336,Z2259,Z3339⟩,⟨⟨(R Z601 u5 5),Z4116,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1589 32),Z2435,Z3652⟩,⟨Z854,(R Z1820 u44 44),Z2654,Z3854⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3965,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),(R u57 Z2072 57),Z2907⟩,⟨⟨Z454,Z4044,Z454,Z454⟩,(R u28 Z1385 28),Z2283,Z3390⟩,⟨⟨(R u70 Z673 70),(R Z4137 u109 109),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1693,Z2486,Z3708⟩,⟨Z896,Z1852,Z2676,Z3880⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3985,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u32 Z1181 32),Z2156,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,(R Z1453 u61 61),Z2342,Z3495⟩,⟨⟨(R u71 Z721 71),(R Z4165 u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1730,(R Z2566 u58 58),Z3758⟩,⟨Z939,(R u70 Z1940 70),Z2692,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3932,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1027 u5 5) u53 53),(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4009,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1283 28),(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨⟨Z557,Z4102,Z557,Z557⟩,(R u63 (R u32 Z1541 32) 63),Z2393,Z3614⟩,⟨(R u1 Z798 1),Z1778,(R (R Z2641 u113 113) u123 123),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3951 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),Z2035,(R u117 Z2844 117)⟩,⟨⟨Z424,Z4029,Z424,Z424⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2263,Z3353⟩,⟨⟨(R u6 Z635 6),(R Z4121 u126 126),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u28 Z1604 28) 32),(R Z2459 u64 64),Z3658⟩,⟨Z866,(R Z1824 u44 44),Z2658,Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3971,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R u57 Z2080 57),Z2911⟩,⟨⟨Z463,(R Z4049 u93 93),Z463,Z463⟩,(R u28 Z1389 28),(R Z2301 u61 61),Z3422⟩,⟨⟨(R u70 Z679 70),Z4143,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1705,(R u57 Z2497 57),Z3715⟩,⟨Z907,(R (R Z1900 u69 69) u109 109),Z2680,Z3884⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3991,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1213 u96 96),(R (R Z2166 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,Z4069,Z506,Z506⟩,Z1487,Z2348,Z3515⟩,⟨(R u71 Z732 71),Z1741,Z2583,Z3762⟩,⟨Z950,(R u70 Z1950 70),(R u117 Z2729 117),(R Z3912 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470574 ok2470574)
