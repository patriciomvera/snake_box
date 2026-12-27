import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 5436448837) (lf 3424585) (lf 141841429446674)) (node (lf 14832607389) (lf 123709622509781) (lf 131953475846196) (lf 14832607389)) (node (lf 12684992677) (lf 1612349146650951718) (lf 12684992677) (lf 12684992677)) (node (lf 499741) (lf 141303956054201) (lf 499741) (lf 499741))) (node (node (lf 1812111379) (lf 14027448523) (lf 3318163) (lf 1812111379)) (node (lf 14966841503) (lf 123160135106716) (lf 131954818023496) (lf 14966841503)) (node (lf 8781505959783715651750) (lf 136904835899593) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13624729795) (lf 3195139) (lf 13624729795) (lf 13624729795))) (node (node (lf 1237015) (lf 1008921229322191048) (lf 3342703) (lf 1237015)) (node (lf 3557138469) (lf 1843297) (lf 3557138469) (lf 3557138469)) (node (lf 103366442524836) (lf 15906676941) (lf 103366442524836) (lf 103366442524836)) (node (lf 125908377247941) (lf 3244303) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1261038684136980488) (lf 120960776315076) (lf 3219847) (lf 1261038684136980488)) (node (lf 127005875298467) (lf 1876069) (lf 127005875298467) (lf 127005875298467)) (node (lf 8120639543) (lf 1974385) (lf 8120639543) (lf 8120639543)) (node (lf 1035941177416278210) (lf 3424565) (lf 1035941177416278210) (lf 1035941177416278210)))) (node (node (node (lf 13020446866) (lf 14027432133) (lf 3342673) (lf 13020446866)) (node (lf 4228128799) (lf 136903762043081) (lf 131953610063926) (lf 4228128799)) (node (lf 7449485359) (lf 130857454854342) (lf 7449485359) (lf 7449485359)) (node (lf 516151) (lf 136904768684216) (lf 516151) (lf 516151))) (node (node (lf 1220629) (lf 13893198023) (lf 3490145) (lf 1220629)) (node (lf 1297089471455674396) (lf 794719) (lf 131955623329876) (lf 1297089471455674396)) (node (lf 11879694508) (lf 1941707) (lf 11879694508) (lf 11879694508)) (node (lf 55530236715075) (lf 3416479) (lf 55530236715075) (lf 55530236715075))) (node (node (lf 10256777044239291965458) (lf 696403) (lf 3482023) (lf 10256777044239291965458)) (node (lf 125906229436579) (lf 123710025179345) (lf 125906229436579) (lf 125906229436579)) (node (lf 1499191) (lf 1957999) (lf 1499191) (lf 1499191)) (node (lf 47833655337027) (lf 3277079) (lf 47833655337027) (lf 47833655337027))) (node (node (lf 87421711769747) (lf 1761367) (lf 3441021) (lf 87421711769747)) (node (lf 3288637449) (lf 130307766132933) (lf 3288637449) (lf 3288637449)) (node (lf 136901614297269) (lf 9445818464107210014928) (lf 136901614297269) (lf 136901614297269)) (node (lf 1477224663142137864) (lf 3424567) (lf 1477224663142137864) (lf 1477224663142137864)))) (node (node (node (lf 1679517) (lf 15906611405) (lf 3359063) (lf 1679517)) (node (lf 6375596055) (lf 136904298930377) (lf 1835104) (lf 6375596055)) (node (lf 11879702699) (lf 132506789404901) (lf 11879702699) (lf 11879702699)) (node (lf 12819284142) (lf 7449862207) (lf 12819284142) (lf 12819284142))) (node (node (lf 5704491029) (lf 16040845519) (lf 3539301) (lf 5704491029)) (node (lf 15033704604) (lf 778327) (lf 126458870415456) (lf 15033704604)) (node (lf 3691405347) (lf 7584194637) (lf 3691405347) (lf 3691405347)) (node (lf 55531042054213) (lf 3547567) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 118209782210711) (lf 680003) (lf 3252619) (lf 118209782210711)) (node (lf 1368103) (lf 9445746397716005126304) (lf 1368103) (lf 1368103)) (node (lf 11437260579666835849238) (lf 7449927759) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12027664488512367419458) (lf 3375401) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 10537361557) (lf 1540282755446259734) (lf 3383707) (lf 10537361557)) (node (lf 1342097980676988962) (lf 129757943210148) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 4228276251) (lf 9445818463007429755056) (lf 4228276251) (lf 4228276251)) (node (lf 1044953874296258756) (lf 3359035) (lf 1044953874296258756) (lf 1044953874296258756)))) (node (node (node (lf 1433759) (lf 7449731147) (lf 3539287) (lf 1433759)) (node (lf 12819095707) (lf 190221015138330) (lf 2031736) (lf 12819095707)) (node (lf 16040452267) (lf 132506789404873) (lf 16040452267) (lf 16040452267)) (node (lf 5033730115) (lf 210014103650366) (lf 5033730115) (lf 5033730115))) (node (node (lf 117110136283283) (lf 12396644407632502292552) (lf 3457383) (lf 117110136283283)) (node (lf 93469629776035) (lf 6376054815) (lf 93469629776035) (lf 93469629776035)) (node (lf 11363464596172608782372) (lf 13429734148748914294828) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 125907571876035) (lf 3293453) (lf 125907571876035) (lf 125907571876035))) (node (node (lf 2214780949) (lf 186922681647124) (lf 3449251) (lf 2214780949)) (node (lf 6912663591) (lf 6778806339) (lf 6912663591) (lf 6912663591)) (node (lf 104465954168982) (lf 132507192058063) (lf 104465954168982) (lf 104465954168982)) (node (lf 127008023060679) (lf 3195179) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12684894365) (lf 122060287959238) (lf 3506559) (lf 12684894365)) (node (lf 3288703013) (lf 61029808136231) (lf 3288703013) (lf 3288703013)) (node (lf 1548349) (lf 25233924152) (lf 1548349) (lf 1548349)) (node (lf 1486230763086635074) (lf 3342661) (lf 1486230763086635074) (lf 1486230763086635074))))) (node (node (node (node (lf 1335443) (lf 7315529805) (lf 3457353) (lf 1335443)) (node (lf 8117414157133615939732) (lf 119311441764553) (lf 1490998) (lf 8117414157133615939732)) (node (lf 15906218149) (lf 131407277777063) (lf 15906218149) (lf 15906218149)) (node (lf 4094074909) (lf 140754200363224) (lf 4094074909) (lf 4094074909))) (node (node (lf 10134659219) (lf 14027448519) (lf 3375457) (lf 10134659219)) (node (lf 8191210140627843104918) (lf 121510263619740) (lf 117661971955796) (lf 8191210140627843104918)) (node (lf 7583703087) (lf 136905372803273) (lf 7583703087) (lf 7583703087)) (node (lf 111063963566275) (lf 3219847) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 5838659603) (lf 1080978823360118984) (lf 3375473) (lf 5838659603)) (node (lf 6778363941) (lf 193520556818512) (lf 6778363941) (lf 6778363941)) (node (lf 103366442524820) (lf 15906676909) (lf 103366442524820) (lf 103366442524820)) (node (lf 954875284611965122) (lf 3260687) (lf 954875284611965122) (lf 954875284611965122))) (node (node (lf 1269787) (lf 120960776315028) (lf 3375485) (lf 1269787)) (node (lf 127005875364007) (lf 59930162520133) (lf 127005875364007) (lf 127005875364007)) (node (lf 466997) (lf 1657386792662171728) (lf 466997) (lf 466997)) (node (lf 44535120453701) (lf 3522869) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 598025) (lf 15906513101) (lf 3375445) (lf 598025)) (node (lf 6375612447) (lf 123709622493385) (lf 1638472) (lf 6375612447)) (node (lf 4228243495) (lf 130857454854310) (lf 4228243495) (lf 4228243495)) (node (lf 516143) (lf 3113068) (lf 516143) (lf 516143))) (node (node (lf 3556941843) (lf 16040714443) (lf 3514795) (lf 3556941843)) (node (lf 123705863954589) (lf 6510338135) (lf 123159664394326) (lf 123705863954589)) (node (lf 16107577516) (lf 130857723052202) (lf 16107577516) (lf 16107577516)) (node (lf 55531042021443) (lf 3449251) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 100615985488019) (lf 712787) (lf 3359091) (lf 100615985488019)) (node (lf 125906229502117) (lf 141302345490641) (lf 125906229502117) (lf 125906229502117)) (node (lf 11437260579666835947558) (lf 7584211047) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 47834058006599) (lf 3424537) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1946378261) (lf 1540282755446358086) (lf 3506557) (lf 1946378261)) (node (lf 1333096278577676296) (lf 130307766132901) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 16644513974) (lf 9445818464107210014896) (lf 16644513974) (lf 16644513974)) (node (lf 114912455614661) (lf 3473719) (lf 114912455614661) (lf 114912455614661)))) (node (node (node (lf 1679533) (lf 6376005711) (lf 3408215) (lf 1679533)) (node (lf 6375858207) (lf 1008925627905638600) (lf 1867876) (lf 6375858207)) (node (lf 11879702695) (lf 136904835916005) (lf 11879702695) (lf 11879702695)) (node (lf 12819284126) (lf 25636487262) (lf 12819284126) (lf 12819284126))) (node (node (lf 5704687637) (lf 53331750412361) (lf 3359079) (lf 5704687637)) (node (lf 11208532131) (lf 778319) (lf 131956428636256) (lf 11208532131)) (node (lf 3691405331) (lf 7584194605) (lf 3691405331) (lf 3691405331)) (node (lf 55531042086981) (lf 3383707) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 100066162565266) (lf 679955) (lf 3375481) (lf 100066162565266)) (node (lf 6912532515) (lf 9445746397715736690848) (lf 6912532515) (lf 6912532515)) (node (lf 11437260579116744491030) (lf 7449927727) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12027736550504854511682) (lf 3408169) (lf 12027736550504854511682) (lf 12027736550504854511682))) (node (node (lf 12684861595) (lf 122610110881991) (lf 3408255) (lf 12684861595)) (node (lf 11611234467) (lf 127558718357668) (lf 11611234467) (lf 11611234467)) (node (lf 1414164371881738282) (lf 811091) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1044953874766045382) (lf 3350935) (lf 1044953874766045382) (lf 1044953874766045382)))) (node (node (node (lf 1695903) (lf 6375989319) (lf 3359067) (lf 1695903)) (node (lf 14966579355) (lf 123709890928845) (lf 116561655005256) (lf 14966579355)) (node (lf 12819226791) (lf 136904835915977) (lf 12819226791) (lf 12819226791)) (node (lf 6644392003) (lf 141303956250849) (lf 6644392003) (lf 6644392003))) (node (node (lf 117110136348821) (lf 12396716473473078771788) (lf 3309933) (lf 117110136348821)) (node (lf 1351717) (lf 123710025162959) (lf 1351717) (lf 1351717)) (node (lf 11363464596172608782356) (lf 16175177957) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 125908377182403) (lf 3326221) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 3825475607) (lf 186922681532436) (lf 3473785) (lf 3825475607)) (node (lf 56628540137507) (lf 6778806307) (lf 56628540137507) (lf 56628540137507)) (node (lf 101167352037526) (lf 132507192058031) (lf 101167352037526) (lf 101167352037526)) (node (lf 127008023044291) (lf 3178801) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 14832378013) (lf 122060287959190) (lf 1474612) (lf 14832378013)) (node (lf 7315365933) (lf 1612349146651181126) (lf 7315365933) (lf 7315365933)) (node (lf 4094074925) (lf 25233924152) (lf 4094074925) (lf 4094074925)) (node (lf 113263389532354) (lf 3162439) (lf 113263389532354) (lf 113263389532354))))) (node (node (node (node (lf 1597587) (lf 13758980293) (lf 3342667) (lf 1597587)) (node (lf 1302559) (lf 136903762043093) (lf 109963377180726) (lf 1302559)) (node (lf 15906349229) (lf 128108608413863) (lf 15906349229) (lf 15906349229)) (node (lf 12684984476) (lf 140754200363192) (lf 12684984476) (lf 12684984476))) (node (node (lf 10403094675) (lf 14966989007) (lf 3408225) (lf 10403094675)) (node (lf 6509830175) (lf 1826911) (lf 123159530176596) (lf 6509830175)) (node (lf 7583703085) (lf 1080992019110461640) (lf 7583703085) (lf 7583703085)) (node (lf 1613893) (lf 3227907) (lf 1613893) (lf 1613893))) (node (node (lf 5838725143) (lf 1080987069898670284) (lf 3408241) (lf 5838725143)) (node (lf 6778429477) (lf 193520556818464) (lf 6778429477) (lf 6778429477)) (node (lf 101167217803412) (lf 132507057823949) (lf 101167217803412) (lf 101167217803412)) (node (lf 1026932878649893058) (lf 3293455) (lf 1026932878649893058) (lf 1026932878649893058))) (node (node (lf 253979) (lf 118761551593620) (lf 3391869) (lf 253979)) (node (lf 100067236438178) (lf 1603340847750594628) (lf 100067236438178) (lf 100067236438178)) (node (lf 8120639541) (lf 1657386792662171696) (lf 8120639541) (lf 8120639541)) (node (lf 1477220814650114056) (lf 3359031) (lf 1477220814650114056) (lf 1477220814650114056)))) (node (node (node (lf 147339658756124) (lf 14832738501) (lf 3391829) (lf 147339658756124)) (node (lf 4228112411) (lf 136904298930389) (lf 1736788) (lf 4228112411)) (node (lf 7449468967) (lf 127558852591782) (lf 7449468967) (lf 7449468967)) (node (lf 516127) (lf 25502253116) (lf 516127) (lf 516127))) (node (node (lf 5704425491) (lf 14966972615) (lf 3391845) (lf 5704425491)) (node (lf 10805821596) (lf 6510338127) (lf 126458199326806) (lf 10805821596)) (node (lf 434227) (lf 1941613) (lf 434227) (lf 434227)) (node (lf 46734412161093) (lf 3482023) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 118208171532435) (lf 5839151171) (lf 3391859) (lf 118208171532435)) (node (lf 98967590576290) (lf 9445746397716005191888) (lf 98967590576290) (lf 98967590576290)) (node (lf 11437260579666835947542) (lf 7584211023) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 56630151028807) (lf 3522841) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 4093878299) (lf 1540282755446358038) (lf 3539325) (lf 4093878299)) (node (lf 1333096279248781320) (lf 130307497435301) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 4228358171) (lf 8892402629997261095088) (lf 4228358171) (lf 4228358171)) (node (lf 128106595147973) (lf 3506487) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 13691617436) (lf 7449747535) (lf 3424599) (lf 13691617436)) (node (lf 10805829783) (lf 190221820510282) (lf 1884262) (lf 10805829783)) (node (lf 16040468655) (lf 128108608659657) (lf 16040468655) (lf 16040468655)) (node (lf 1597507) (lf 25636487230) (lf 1597507) (lf 1597507))) (node (node (lf 99516339626131) (lf 53331750395977) (lf 3408231) (lf 99516339626131)) (node (lf 11476967587) (lf 778271) (lf 131956831289446) (lf 11476967587)) (node (lf 417827) (lf 7315693645) (lf 417827) (lf 417827)) (node (lf 11953940561512800755778) (lf 3178765) (lf 11953940561512800755778) (lf 11953940561512800755778))) (node (node (lf 117658348609682) (lf 1744981) (lf 3408249) (lf 117658348609682)) (node (lf 3691372583) (lf 9445746396616225063072) (lf 3691372583) (lf 3691372583)) (node (lf 101717107859607) (lf 13503521126143398363182) (lf 101717107859607) (lf 101717107859607)) (node (lf 127007083520195) (lf 3424553) (lf 127007083520195) (lf 127007083520195))) (node (node (lf 14832345243) (lf 119311441649815) (lf 3441023) (lf 14832345243)) (node (lf 11745452195) (lf 129757741613220) (lf 11745452195) (lf 11745452195)) (node (lf 1414164371881738266) (lf 203416228479026) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1044953874766045380) (lf 3547567) (lf 1044953874766045380) (lf 1044953874766045380)))) (node (node (node (lf 1695919) (lf 7449731143) (lf 3391835) (lf 1695919)) (node (lf 12819095703) (lf 123709890928797) (lf 125357748158536) (lf 12819095703)) (node (lf 16040452263) (lf 136905372803301) (lf 16040452263) (lf 16040452263)) (node (lf 13356277955) (lf 17248944352) (lf 13356277955) (lf 13356277955))) (node (node (lf 98966516703378) (lf 132506252353743) (lf 3285391) (lf 98966516703378)) (node (lf 3557072931) (lf 123710025162911) (lf 3557072931) (lf 3557072931)) (node (lf 103916265447589) (lf 16175177933) (lf 103916265447589) (lf 103916265447589)) (node (lf 125907840344261) (lf 3162383) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 3825475605) (lf 121510599237829) (lf 3506553) (lf 3825475605)) (node (lf 100617059360931) (lf 6913024067) (lf 100617059360931) (lf 100617059360931)) (node (lf 1515577) (lf 16040911055) (lf 1515577) (lf 1515577)) (node (lf 127008023109831) (lf 3309873) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12684861589) (lf 118761685827734) (lf 116560312827956) (lf 12684861589)) (node (lf 11611234469) (lf 1612349146651181094) (lf 11611234469) (lf 11611234469)) (node (lf 499765) (lf 141303956185305) (lf 499765) (lf 499765)) (node (lf 5436448843) (lf 3342663) (lf 5436448843) (lf 5436448843))))) (node (node (node (node (lf 1597603) (lf 14832738507) (lf 3178833) (lf 1597603)) (node (lf 2214846491) (lf 136904298930391) (lf 126456051843126) (lf 2214846491)) (node (lf 4228259887) (lf 131407143297191) (lf 4228259887) (lf 4228259887)) (node (lf 1564735) (lf 140754200232120) (lf 1564735) (lf 1564735))) (node (node (lf 84672462880915) (lf 16040730831) (lf 3440993) (lf 84672462880915)) (node (lf 6509830173) (lf 6510338135) (lf 126458065109076) (lf 6509830173)) (node (lf 1369155862660497452) (lf 1958125) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 46734143692867) (lf 3350935) (lf 46734143692867) (lf 46734143692867))) (node (node (lf 5838921751) (lf 5839167571) (lf 3457393) (lf 5838921751)) (node (lf 99517413499043) (lf 141302345490653) (lf 99517413499043) (lf 99517413499043)) (node (lf 103366241058964) (lf 132507057823917) (lf 103366241058964) (lf 103366241058964)) (node (lf 1630279) (lf 3326223) (lf 1630279) (lf 1630279))) (node (node (lf 221203) (lf 120960574849172) (lf 3416479) (lf 221203)) (node (lf 126455515504802) (lf 1603340847750594596) (lf 126455515504802) (lf 126455515504802)) (node (lf 991289) (lf 141303419363565) (lf 991289) (lf 991289)) (node (lf 1477224663142154248) (lf 3408183) (lf 1477224663142154248) (lf 1477224663142154248)))) (node (node (node (lf 1417373) (lf 15906480325) (lf 3424597) (lf 1417373)) (node (lf 4228112407) (lf 136903762026697) (lf 1753174) (lf 4228112407)) (node (lf 7449600047) (lf 130857387475110) (lf 7449600047) (lf 7449600047)) (node (lf 4228309023) (lf 3113020) (lf 4228309023) (lf 4228309023))) (node (node (lf 3557007381) (lf 16040714439) (lf 3424613) (lf 3557007381)) (node (lf 15033704606) (lf 6510338079) (lf 131955757547606) (lf 15033704606)) (node (lf 450611) (lf 7584194661) (lf 450611) (lf 450611)) (node (lf 55530505183301) (lf 3514795) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 118209782145171) (lf 5839151123) (lf 3424627) (lf 118209782145171)) (node (lf 125355869642914) (lf 8302034753247350751392) (lf 125355869642914) (lf 125355869642914)) (node (lf 11437233557518980268054) (lf 7584210991) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 56630687899719) (lf 3178785) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 4093911069) (lf 1540278906820018198) (lf 3359103) (lf 4093911069)) (node (lf 1333096279248764936) (lf 129757943210180) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 4094058523) (lf 9445818464106941382832) (lf 4094058523) (lf 4094058523)) (node (lf 1044949476249747652) (lf 3522871) (lf 1044949476249747652) (lf 1044949476249747652)))) (node (node (node (lf 148439304618014) (lf 5302214727) (lf 3490135) (lf 148439304618014)) (node (lf 14966595743) (lf 190221820510234) (lf 1966192) (lf 14966595743)) (node (lf 11745452199) (lf 136905372803303) (lf 11745452199) (lf 11745452199)) (node (lf 4765294659) (lf 25636356158) (lf 4765294659) (lf 4765294659))) (node (node (lf 117108525670547) (lf 62128917192777) (lf 3424615) (lf 117108525670547)) (node (lf 11476983971) (lf 6376054863) (lf 11476983971) (lf 11476983971)) (node (lf 1482805) (lf 7315693613) (lf 1482805) (lf 1482805)) (node (lf 11953940565911115702338) (lf 3195149) (lf 11953940565911115702338) (lf 11953940565911115702338))) (node (node (lf 117659959279767) (lf 186922681647172) (lf 3424633) (lf 117659959279767)) (node (lf 6912598055) (lf 6913040483) (lf 6912598055) (lf 6912598055)) (node (lf 104465954168998) (lf 16175194343) (lf 104465954168998) (lf 104465954168998)) (node (lf 127007486189767) (lf 3457321) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10805813397) (lf 122609976533143) (lf 3473791) (lf 10805813397)) (node (lf 95669055742114) (lf 1892455) (lf 95669055742114) (lf 95669055742114)) (node (lf 1414163271698956314) (lf 25233924152) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 5167996995) (lf 3178821) (lf 5167996995) (lf 5167996995)))) (node (node (node (lf 13825851550) (lf 7449862223) (lf 3440987) (lf 13825851550)) (node (lf 14966579351) (lf 123160135106764) (lf 126457259802696) (lf 14966579351)) (node (lf 16040583343) (lf 132506789388489) (lf 16040583343) (lf 16040583343)) (node (lf 13624713411) (lf 3162371) (lf 13624713411) (lf 13624713411))) (node (node (lf 116558702747794) (lf 123709085556937) (lf 3309935) (lf 116558702747794)) (node (lf 6778298403) (lf 123160269275294) (lf 6778298403) (lf 6778298403)) (node (lf 101716973625493) (lf 16175177901) (lf 101716973625493) (lf 101716973625493)) (node (lf 125908377215173) (lf 3211535) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1261038683465875464) (lf 121510330671253) (lf 3187075) (lf 1261038683465875464)) (node (lf 127005338427555) (lf 6913024035) (lf 127005338427555) (lf 127005338427555)) (node (lf 466999) (lf 16040911023) (lf 466999) (lf 466999)) (node (lf 963883583378350274) (lf 3375413) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 14832345237) (lf 122060220711062) (lf 117659824472116) (lf 14832345237)) (node (lf 15906250925) (lf 1612345298024710182) (lf 15906250925) (lf 15906250925)) (node (lf 499757) (lf 141303956185273) (lf 499757) (lf 499757)) (node (lf 7315497035) (lf 3408201) (lf 7315497035) (lf 7315497035))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5f409682b3056a11942348463067e0fc427384d9018205cc2bd80bd07450ce61dc83388aff0ac424741ed83da06740e2457d857a0aec00f457b83160d3c1ca41ad835a095a2bcc2fb06e609aa298c31707110ed619983b506620e2a199c181071d0186030846a821b05fc199838c80b31054207855b00b214c2084c109021a03b22bbc17f071915d607680eb01f2049a2b9c0d9029515c616f80d305f914ee130819f040a071221dc24904ad0f9e27a83e6839b0d440e6853b0a1d0496092833306c90ce621d833889830a24260454f82c6153c06083b68adf0b5c1ba456d86760bba030c4290a6901260c484ce8057018401580488137026c01341e981c60c3a0e9c00b03ce074c0f4456b862a140a2a7c12d005d13160c1847a897306340c584bc85cf0cdc173442f825e153a101c397031606341c7838b0586084c0bf8203098d07f606c84c506ed07de0fb82948307058c24884b903160634096817d08ca11a4231846b067e0f142738429085e030409d80bd030600ac1548213058612f41db83a103fa094414a44b9855211b623683968307060c25c802e8ad306fc130456783760982236c56308e500ce096817d006604ec1d8846d08c9087615b821c8acb0de422a856389ea1192109c2ad04250c6618c850285b30b6c16c83a08ac30aac2ad455181b215441ca40b7816e03da1f2c3e708e605341cb804107c9157e0ee801e8427084c1614461851211822aec34b0929156e123826c8ab30cec2a9455786860bd22aac00b03d1154e18882f08a530d5c18440c1825a0302129c493062612520e9c19703a5090612883f4846b035c06984be82f708d416141398a520902060c17b018204e2032c25304a2019425f4551886e052a2a7c189029912ae189830888e30c741784467831a062c263446186360e0a0b2c16508f5116615482b10955052e097814a844b089411681f288a3046408e80b8889f0624241444d8906112e0c48396887b099403f82608843031426c441d828a050c08080ce88370a3c18d838887e70c841c442e781860b9a006c3f30019005e2108016874b10f41d2400188a200021ecc46107b10dd622c837487eb119c22643cd88ce10721ddc47107750f16238841a87870fd41e64375889e0dd21ddc44b06e9005e1e28016874b0f0c00b400d87760032000c3a500010f860ee830e867f11641f0433d867a0cfc00a43bd877a005a0c1c183071d15361578396805f00bc0c1813a8773003421083b887430e84000446f88de0d92288c5190719036e06d82df05f9110e15282788867110c219445f86ca0e3427a8444868f0d1c28843fb88be0fea2a5c4c30905064e04e80a109a906460c980190321150e23484270a860e3a2a4c1df044608bc1b64547828a050403e803e8a8b082c120444d889a0dd21ffc25707fe0792266c249099913ee14484fa89770a1413143bd88be0ef2217c12d02710b9617284bb085d142e19781b10716142c12b440f88b2103a2a0c459085d0f2e22c83ca8a77150423b4509865e142429d838a880311642004283850613022a1c06f05890fbe1fa83ee8a8310e417d444986260c2a223c449088d0c7e18f850c8a7f0d2c0e7853d89920e4a1e0c3c1002d10ae18882ee885310ac214446582fa0e3a1d4c3a908ca0e2a29dc4d708c511be237844388e2110a22bc45706ed14e606282e68a6f076418d828903e514d611b82c28a67052c21bc47507d311641f4441188b210da1e3c3c70a610ece1d98410882f011c13643af875e105a298c24704b114be070830c835f06bc17241a9835207240f243a188c20e82263c4c7002d09be023826e876b0ed400644578976115a296c03304b114ae0e7826a887f005c1aa83c5084210fa294c20b04120bba290c1dd0a41149e186835b01c914960eb83088a47034407544038892100a290c3590611147e19682ee8a3b0344185451b87161466273846289930efc135441588b210521e3c4c904d5085623884108427084c10a43a7802e0e9c1e3417582fa05d228bc18702b114560ce81e08a2705a41c44511868a0052287c35107250f5622c83d48a1b06fc17744b989720f82285c4b9081d14261a582d705f50ece1d984230589141e16b834b05f9141615583968a07076418445018236007a27fc169070d0ebe1d7845d06f1085610a839289fb0a94274c4e9072510b6233842c89f70c8c1c143ab8756115a10fc397043e0e5227cc43905fd13de0e0801487af05a40ac43ad875a0f5a1bdc37b071e115427ac46708c913ce142838889e30a141c344ef850a0e0a276c3130711138e144838287cb0a9413d43d187a203aa1f1c4e307c90ec61d883e289d70a1c26d44e989d20de21ffc3ff081b119c20644e988a6139e238846e89cb073417d43f187660fc2271c3b308a60dea10ec26b043a0e4a270c28f07050efe20a845908e90e8e00b83bf07460f6407844df82d2056a26ec31709b70e6c1c144d9825a05f409c44d788e210ca173c2d705cd1356142827a89a70bcc178820f068e005221cc449087113460148258899f011c0a644cd8362095a265c0d90295132620883b30815131e1df83b7801a0e8c1db439f800200341cf845f076913160a5845308e20f92261c189072913060ec8278897f000400b83a108c20efa25ec3bf002d12ee1c584b9875611a225bc1610905) (ReplayFast.packedGroup 6 0xe6c09c404d862e14840078019009a04a4050809b014615ac09c83d8804b0c5c004830b061a0d241ad855f009a026c051834705de00940d28098814701a4222409b857a0532012c31705de0764290800f027207c4012809b0a6100960268285070209cc0e18011016200940514099809a061c0c98099004e00a41ca8475081e096c24640a1809a0c1c07283fd01420f5a04dc5530a42032409f8009013608ac00f81d906b6044c116409b809a026c13d449b89360f0a054c2850152135224dc01b013e145409d41ef83aa06e40f74419862a0bba1e3c44d0a32129a0c7c24b031d0c26188830880d704bc0354371862608aa164c49b0951040e18a8102822307540d140b5822202d2122c0cb0aad08b609c836c84530c8427041a18452068411540cf819e107208ac22d0919044e08a81130615046616482cb0705045e08b8119061508ae18682a1061108a61158229061108be185822f061908b6247822d090507ce28883968127024c24a410385e6040c17741f186e20da408a8128835707cc0f88209048904ce26f850107ad04c6207837504ae04cc09881aa848f091c1e3400f801e032c26943f3863a15b2053c0a705890b8e171842686df0a441f940938126124a073c0b301cd08ce1b7854506d5082e1058244833f038c2af40f7833e03da082c10504650616064820e820305a41c2407185a60b3403d8047812a02b201fc1cf008d00960128143028a06140804025804a01c401f426f89a2050a0a8c0e701d1011e06c826f008e057c0a88418881302cc0044053800a014a080c10100e600521f7c49307160cbc24b43db80ee01e40a1415187de054215ac2b506670cdc2bb42b58666119a138c0d706a609c209bc4f5026d08ee00982b484030bac1a0807c83cb0e9c20481e503ce080411d43bd8a360e52093c3bd07b6049a24dc4a5046e126a259c533098512c6010847a894f05f41c74489890e0e4a23ec47d0725121e2ae849688ff129c251852b093511f623e834b0896122223ec44b090d024e049849683fb027400f416182c207f203fc07f0102051a236c02108f905f60be847a88cb0e7427f445f804211fa222c035004d10ce0ce81de830b0044009818488570e5c1ca842b069610ca0bac12d02e910ce25882ab095910ae25782ab0965101e25a81cf09410ed610481c285170a2c1da43fd809a09fa1dac315042100f61dc8263076a00f207fc36f06d203fc09443d9868e0db20e0c015038209821dac01100ee090c16740cf8a8e00fc00780ce85ab088c0ef42b5819601f417a409785aa025c16642b381c6055a086c45508a613d4273857b056a04341a682b3072504360c6810d07690ad622984e70af6115427a810d072e087c15a83b5877a0ed207ac0f5003d0f3e1ca821f087d0f2e19d832a87930e6c27d43c38046014a08ec11d01c90ee614d829d002908460df856905de0bcc21e8211020600521dbc229034207ea1d4c31106150e9618a830a82a70624097815287470a1c13c439987ea11cc1cc434589ce0f141cb8393052a043c10c843e8543047400f429f80a209ea136c29f00220a82017c345005d02de08b80b6818708a413640b5816a030a1cfc525003d0e4600180c90a8d0b0e15482c2849b151c126800302b10dce234838a85fb0cbc1c5410b86a60e54085827185ae0bf2136c1a103c1023e1cb808f04d9093e1898384843b0854273821c847311d4239840f09ea08e412b424d828a008c2a340a5814a0b1211cc1a50a3e0e2a0acc15b0472056203ec145028201f4126420f828a050417882f300fa083c126c1050029065e26b8215072209ac138835106e6093412781968723135c10a857886fb0a1413042338422020400a41af866a06ba037c17b05860b14119806f098d0d96185830903aa03840044363899e15cc25640fd85620e4a07bc20503f5030e07e80f6817f030c05f839e86330c8c18c433f8692147218cc29107050bfe0e7824b054e09aa17dc24b056214aa172c2b5072d0b8e20a85608583092c158826c856f010428b408b85620e5a044c08901160e5a11cc11b01cd08d608e80e6834f069c1cf422d808e156a10dc21b05f506ae0d58000831f0a9c20b414d850e09ea048c18f029a02441cb4137866a0e2a010c137004107de0c6854c83c7092412c402b856e00aa0e8c2a70a6901ae27a806b0715072e1ab831880d710341fa82e304ad017e035805e83670b441be82ce832f0bfc022823482ef06cc0d5839e82e70a04131410786860d0400a40f1849214b204bc0970159024e284832f020e024a074c16902ad024e1a581730726086c078839501d2024c16b832f06c60ef41d3840707fa0b9410d819704020744155823882e70cbc28d413b850a09e2078c0f1065e041e1d4844481e30d2c16b832f06c6078c17240e986960cbc08581070a0e10cc1b240c184c6099404084f6817b0acc28740a984fa08b428a402f838210aa015c34d039614f2010c4c50042125c015816302e500ae0b180210722062c0c4818d092e05f409682c108ca11a419f84d902760acc15884b9077a0e941e783c90a9e00bc19880a9017a0f2c01540bd81d2117a035c3c308310086236849702c6062c0c6817d025a11942348463067e0fc41e284e709b204ec0608393017a0d3425e83d901e205dc0358021076e0e8403281f682e7)) (q (ReplayFast.packedGroup 6 0x11e0498287008e0e240a681dd009e0df40b981c5027e0024104815b0271013e1438513058e13540208483009e0fba023c287008e0994130832503b60c14063c0c70011011e0f6819d00260a6c10481730012011c15d82bd04ee0784099812b0322037a023c2870236135402381b2829f122423a83e9029e036424a411f823e07f204ac2d3012a09ea10dc05303c1083615e829e83cb13e41f5400582d20012047c2b9011d029614080a482fb08340e241578a1e0d4410d413b86a21392070c28d09b903360b480e10199031e1dc80c7027503360ab84df013b02740014097851a0df408d809704120122059c0b30199054e1cd8318827703cc05c4129863a136a085c2a707660bfa052c1dd04f1028614484610a6e0c6c0ec80a105960e8a044c1370216131a03bc2af01120b12034c2af014901560838128809f11a423183e909ce130c19f81528093090c11182bb04f100e60978048801300e4004403d80d2002201bc04f0011000e0018054806b07940c2833b020e0794116803506860cb403b8037045e00f203bc45f056205f201ec003051a0a740b9822b027600f403b822300f908be19d8035065a0a940bec17d0a221222116c035098908ae142843d05d20e220f2c03508f600d419d846d065a0e2c234840f01e1061619081e4806f0a7401b415182be120a01fc495091e120c01f848a80fb0b3c1c082d0806b041c1a0833b065a08b4100807d05da08b41018185045605440ac80350082050c0bc838d08d21054160848e845b05a4115c44f090e0ef2091c57b024611ba113c01f06ba0e7a112c4370995026618d809881ef0a3c07b40998132140a0b1c16308f500ce019847a804f009c004409985120c6c0ec84c104620262101c389070a0a1c1ce40a1814209e20d5c289064214dc0ec856b044e06aa0fdc035001107ae0f583b483e30cec238406380c6109a0f2c28f042103de1c4838706460e7205ac36906d608f407b80b50655077e003800308120c0c17841c385220e720e0c35d07c100de146814104c6159c01b8008835b1054207802f03c611fa0d4c4a505920b0a0a8c2ef02d206140a881590a26015400482750652068a0a8c16902b2006404e8150834f09240f18257035a00c401681a683270d4c0c5839482c30edc195412185ba090206fc01f01be03d41af812082b7037c228830a829b076c0a5c2790576026613e809904f105061dc81c08273007c15e827b012a0b3a094c2f105de032c27b411b80760a7413140ff86be007a06ac24b01fd033e273808a81230d6c1ac801e804b12dc1bc8025021a125a012c361096e120c227812f019e046c17b802506ee114c06a84e701220f3a08ec0bf00dd046e25b83e2815b0f6c056411381660392087c08b077e0b0207fc2b10992022a067c4950906113c0978160817f0e4c087839681630ac422640af82d2050a051c28503b20c6c14180a1844a06aa04fc00b03c9026e14c81ff0715020604082a2813309dc04f822a803700140b4801a810712ac08e830c80f70b34169807b015901ce158824b0a7d012e0028169062e057400884910552012a02dc46309ce1132025c48306ae0c2c22680d1009611d2002c011000a0aa4248400580b612340088491000a102c206840f09ce109423480598a86080a002c059091e001429882890876124c0d8848a80b30044248800500b601cc241848d01060b1405380590135020e21184e7084a13d41c7850502f2061c0a080e907ae02cc0114073829201ca02dc011092214c4142848f000a0044298841b050a020c22c84930916002c04c817b058a029c04d83d5080210540d482c10082010c02d815b017e148a04dc46908ea080a04cc427084610542738397030e0f5c02082c08107123c22c80738496120c026c04d082d008e20e8023019d018e20085548037006c0028317092612341248529038e0764245800b03620ffa026c41508ea112a00dc02f00220c5c2478491089e0aac2828475082a09ac0e3852880230c5c1cd81010022001c1c2815d06ae0c2c06880e502260dac196848300960dca008c31707360e0c14884eb0036077c16a801d002100be12582490945006e18b8528800b0014064855880230d6407f4005862e00440028073073600bc00d851306ae12ac1b281db0525006e008801b03b6004400d819d00e60c5c17783670752039400c834705e6071c017839b013214c409e813f015e09b404180630099006e18b801a813301cc1cd83170022026401782928133075400d402f80e6004418b800f005e06ec00a82ef087a00ec1c08267020a050a039c011062e040400d819d07e5013624782b1049609ac20983cd052d012e1f48025889e052a00dc5270611004618b80090022006400d80a3009603941ab830a8037004400d8025062e003c1a3801505de06f40ef85288023009418b800f009a01cc0088347002a0bbc0de84330a9200740944073861608bc1ad801e809b0c241ac837080230c5c0048011004a0c1c026816901ca007408b81fb079501361838035062e003c0a18073004e01341cf805702360aca026c1df003a04a419d8548804b0c5c0048521004a0134115801f054207640898099065a0d1c01a84eb0466026c1c08275028601cc013409b862e13ac0cf853102ba026c0208483085e0f9c1c5409b857e09ea04cc36d06d6) (ReplayFast.packedGroup 6 0x142c24b4007802a0064003815100220a1c124844f090604bc1f2840d09ea018c1c54011802a00641898010802b00540b48255000600741898203005e123c00a81690626006c158823908260e5c15b82c0803b000c24b8255002a05a40068003049a032c1c88007091612542438033050e0e2408c82eb072a0e4c0c382a501d201b413c401b802a103402e4019801a000c2458483092a121c06d81008023092411c80968007005400380110492000c094831d050e08e401e83490069000e0018007002a004412a8019050e006c0a2816901ce137c04e80228037001c14380568033001c00a839b09fe0064001823d003e0214124801b08e6124c03584828037113c10f854b002a001c008801b06a6125200dc01b06c20f041d3844106aa0924249848305ae04c200dc015000e0044234847507160e3c07d844f092a124c2a58181043e0cd41a984c68033000c00a800700220e6c27f8249001a00fc00c82bd0129006600f82bb00f5000e00c801d002a001c008839b001a000c14384ff00360a941d1821b04f5006e226824908e60f3400d82968007006400e801504aa015c0b481330006008a02bc00d04aa124c24581b10876102c10a8056807f113c01f40338916123c0398494802b058c019400d800e054c12a80150961001e006836109220924154800709ce0f141cb8393017e07dc14a82970432019c0b884bd0776066c1a282df0741001e003840b08c60e3c253817902d209ba006c4b1000e003423a8473081e017627a80e2801b003412a801500ba001c22c8169072e0334149818709da008c1eb405d800e05a400684590922095400a80870856020c0c384a1096a12bc20380e9021603fc126800b032e034402e80bb07a1021e12a8459000e11d423981ad09ea037a041c42b0726061c1a583d7093e12b402082e30a6901b60618138801b001c02984c4800f1244003847309ea0e2c1548249079a0a540ff838f01f60a5c03684790852020c170808d033200341fc8087036902360038475081e10ea003c491055209240418099000e095c0d283f308f9001e248800701060264124808d00c70cb4031408d85520e5c124838b08c611ac1e28429052e023422582f70552092424285350689026615482490816103c1e2846901560e3a043c5350181020e248800701060924154849309161334205840d081e0f142128469052e0b141c5838f010e03ec08e408388e613d41c7838b01f611e421483cd08ea103c12482a9052a0a5c0ff806d010613342454083893a14d419c401b88e613d41c7847502de12542b78492800f120c2488007055211342278495025e11d41f4813c800f095404c80070036020c22c83c681070c6c07881d90ad6020c186836703bd026604c845900b6095400d83c6823311d423b840f0822111c2b88125034d028e05182830a6e0c6c08c4115850a046c0b48141022a06ec11d4123869e048a0a2c1690022045c12640df81be0e3a029c05308c9047e1be811f097504fe1cd8185000d02061888080827b057c2654139816e0cac181823480e301040a782a500e1047e24d80a8822f0a341cd84fe822b00dc0ac41078012098a07cc0f9024d036e06c800b02be103c1ea841101d603b406d80f9034d040623a84c280bf017c16040ff839e091a072c32b040e058204ec4df013a03a2067c1c101fd02d6065807d05e9029615d80a4806b0e6c01a83f3016a07c2060c38b071e0a5414b80fb03fe01b419c40ab852e05b41cb4061865e0182040c33b010215b2050c327061502061ab832b040a0edc294407f851a04a203ec25f04ba030203cc2db026a0eea02dc05b07dd005600a80a106360404063841500af123c1588114807b15fc1c940158126001e2588321020204e400381ab091a116401782390899001e19081010272005406482f102b6041c113807f0156047c19080c905e20cb4179800706de07ac03e82a50a36113200ac3210202113c148814502720dbc04181d503b2075c03c8081028e015c0658015007a007c1af811702c20cb4247844f0716033c2314081827e07ec08382f080af0544013804100ae006407283a50692152c23a83e9085e120a03cc179027a020417982f103d60cb4083807900fa0a940f94145847e06f40fa41018202070c289413982a204ae2278483092a121c2a8411f81060c34255832703bd03c619084e281c70e3c06f81e2815f011402184be80c7095c0d2806280c30e2c154806080c70c4c1774053850a0a24071848b00c612a4154800b01e2103c1ea81e300a600a40b480af028a05e405d838f08c611ac2738429072e0b140c3805d0a4603a2078c42708d211d40784063850a0a2414380e30916018c134823705520b0c21384250846100427a83cd09ce0e3c1c582fd01f60cc408f825104920e4c0db834b069a0fdc1fd81d2823f0a5c14a806d033208dc006800b080a079c10b81f881bf00a406f4063823e0b2403181a8823f092412b840b081a103c273842508d203c61c7838b01f601a4154811c81c70a1c24840df82f202ba060c145019603040a140c788ea025e058848e80a703c4240404789620a1c02384ef012e13fc14d8325009e07b40ed8305018e0992027c287074609f415e83c300a607141324047850e011c1d1827d05760af4163801f02e60f0c0b48513064a038c159811f061d))) (q (q (ReplayFast.packedGroup 5 0xaa402d40038096000c006839d09de1232002c00700260014241804b002a008c24b848b03a2109c20a818e802b004c00282ab00b50016009800d02d2001420d839d049e124c24b80610915004624a8007002a0c74279800d0022131200ac495001a005421284730926124405e82a909160e5c0bd80a7003a119c2a082e6802b003421684f5002a124c24582d7092206bc15a82ad0399005627a84930666004c154838f072e122c23a8479082210a4138806900dd004e0068490802305a401a8482801b000c246828d001a03841cd838702ba004408b8483089e00dc00983e9018d004e241812f06c5004600680e10065003624b8011091600a4146802b091e004c0a8800c80270a34106801308f60054189814b033e033c2244013851a046c0a08013009200ea015c2e10562092c2588073009a094c289848280530044023803d092e123c245849301260cbc258812300160ac4125804d090605a401580cd030e10741eb80290082017a015c24b00560ac406a810f0392010c02280af097a00e416c8135073100f624b8011051a05741c48325008e123c24984b102a2033420e8009032a00f40c383d700820b04209803f89ea0fba01ec32f02460ef401cc34d021e092c04580af08ea04d416d83748023004401c815d007900e60088039007b106c0494039896205a4241803d091e00e41f48475016100f600880a3012500360068287008e12c408d81410026012401d8055048a120c18980a9025e047c038837f00f900ee143811b0282032c10681690a2613b410080ad022a02d407980b9059e03742be400d850e03841cd800d006e120c27f847a806f01fc1e480e10292062408f829b009e071c24a812f09260b5c06c81e5027900d60a4815106c2062409784910916036409e800b09660fac1f6835306a20eb421480eb01da01a407c4033801a11ea013c213087d000616f800080470c54286833b062a0844019828f037e0bcc286802301920154193803b04ce041403a8143004e0c2c0aa816a80670a2c0df83150a1a07bc08882210415008e18a81bf02060bcc059831501421432010c31503b2014401b81b90342068a00ec42708d211d402c401b883e11a404d401988ba10a422984e700ed00560c1800d801a0082008c13f0451003624a800700fe054c249848b00160034146839b070e057406282d70ac604b421083d3086a0f7c075813b04e20fc41dd80d300ca05d2006c00d0736054c245828d00160e1c0ae807f0926031416b8361066e158c0c5818d07a610d4077813b024d00361cd828d070e057403f84930a7210c41d88420800f1234001c00709260924001800d0916) (ReplayFast.packedGroup 4 0xde422a840d0025006e000836105ee072c1bc8453002f0094247401384ae1232000c0010017125c0868376800312541b0802905c2002c246824906f6115c1bb817f0302115422983ab0672139c00d80bd0062064c033816f00020f02005c02906760d8418f837708a6139c05e845b0872100c1d683ab004e122c0188193002e0f740058013005615d424881c705f20a0422184e88053124c0148494800f09240f18079005a001a018c18d05c900862b58021069213f2010c1d9062a14bc010827e804f12542478027091500ae04f800b01ae04241804027875e0bea00cc45d0852114c27382a9072602fc00c802680530ddc22984e708b610e422a802903020dea014c4f506660b5c0ab81370112119c1724025842a139c12582b101fa087404780bf087d00061248000803f003423d81650ac90006090800107e900761ab83a8802b007c04881e880270aa400e4011804a0032001c00302d50036001849880130024083817d04c9001e12b8259006205da002c53b0655000e00684c5000e000c002844f090604bc0a8801305521254112844c800b0014006816901ed0016002801500060a1427884ff02ba00440954015800600341ce8011000b003422c800300261254247848b05fe105400e4003800a123c025800d00a6000c189804b0026)) (q (ReplayFast.packedGroup 2 0x4400180010026007c1ab8281014a046c106833d002a076c00480f501ca0012009c37706c2000417b80190921000e000801b0046000c017837908aa13d41c5832d083206940094003803e000400d831503b215ac186835f0042044c001820e80430004010801b803600961bb803f08a9003e007801e8027) (ReplayFast.packedGroup 1 0x681670016000c0008311001e020405b801c80070094001837708a60d8400082f7002d000e1bb845509ea000c229840d09260ccc003848c8007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 5 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h32 h44 h46 h52 h53 h58 h59 h63 h64 h76 h84 h96 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u12 := (R (R (R Z4019 u32 32) u76 76) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u29 := (R (R (R Z4077 u32 32) u93 93) u96 96)
  have u45 := (R (R (R Z4093 u32 32) u96 96) u109 109)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u6 Z1918 6),Z3654,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z679 70),Z2250,Z4059,(R u70 Z679 70)⟩,⟨(R u70 Z1100 70),(R (R Z2619 u52 52) u59 59),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u62 (R u29 Z1491 29) 62),Z3097,(R u62 (R u29 Z1491 29) 62),(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1988 71),Z3756,(R u1 Z373 1)⟩,⟨(R u71 Z732 71),(R (R Z2378 u109 109) u126 126),Z4109,(R u71 Z732 71)⟩,⟨Z1158,Z2687,Z1158,Z1158⟩,⟨(R u65 Z1679 65),Z3319,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨Z474,(R Z2059 u72 72),Z3825,Z474⟩,⟨(R u20 Z856 20),Z2435,(R u20 Z856 20),(R u20 Z856 20)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u117 Z2785 117),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1736,Z3385,Z1736,Z1736⟩⟩,⟨⟨(R (R u12 Z552 12) u44 44),(R (R Z2164 u105 105) u122 122),Z3868,(R (R u12 Z552 12) u44 44)⟩,⟨Z939,Z2541,Z939,Z939⟩,⟨(R u20 Z1384 20),Z2859,(R u20 Z1384 20),(R u20 Z1384 20)⟩,⟨(R Z1795 u67 67),Z3566,(R Z1795 u67 67),(R Z1795 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1944 70),Z3696,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z694 7),Z2257,Z4073,(R u7 Z694 7)⟩,⟨(R u7 Z1120 7),(R (R Z2641 u113 113) u123 123),(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u63 (R u29 Z1547 29) 63),(R (R Z3102 u122 122) u123 123),(R u63 (R u29 Z1547 29) 63),(R u63 (R u29 Z1547 29) 63)⟩⟩,⟨⟨Z421,(R u71 Z1997 71),Z3762,Z421⟩,⟨(R (R Z763 u8 8) u32 32),(R u63 (R u45 Z2385 45) 63),Z4119,(R (R Z763 u8 8) u32 32)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R u125 (R u117 Z2734 117) 125),(R (R (R Z1210 u72 72) u84 84) u96 96),(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1696,Z3331,Z1696,Z1696⟩⟩,⟨⟨(R Z500 u3 3),(R u57 (R u45 Z2070 45) 57),Z3830,(R Z500 u3 3)⟩,⟨Z880,Z2466,Z880,Z880⟩,⟨Z1322,Z2806,Z1322,Z1322⟩,⟨Z1748,Z3427,Z1748,Z1748⟩⟩,⟨⟨Z607,Z2170,Z3876,Z607⟩,⟨(R u20 Z963 20),Z2579,(R u20 Z963 20),(R u20 Z963 20)⟩,⟨Z1405,Z2906,Z1405,Z1405⟩,⟨(R (R Z1825 u44 44) u52 52),Z3575,(R (R Z1825 u44 44) u52 52),(R (R Z1825 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u70 Z1951 70),Z3716,(R u70 Z278 70)⟩,⟨(R u7 Z704 7),Z2266,(R (R Z4094 u32 32) u96 96),(R u7 Z704 7)⟩,⟨(R u71 Z1139 71),Z2674,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R (R (R Z1582 u93 93) u96 96) u127 127),(R u63 Z3231 63),(R (R (R Z1582 u93 93) u96 96) u127 127),(R (R (R Z1582 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u12 Z434 12),(R u71 Z2004 71),Z3783,(R u12 Z434 12)⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),(R u63 (R u45 Z2394 45) 63),Z4141,(R (R (R Z791 u72 72) u76 76) u96 96)⟩,⟨(R u57 Z1231 57),(R u62 Z2767 62),(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1707,Z3339,Z1707,Z1707⟩⟩,⟨⟨Z519,(R u57 (R u45 Z2081 45) 57),Z3854,Z519⟩,⟨Z898,Z2485,Z898,Z898⟩,⟨(R Z1347 u59 59),(R u63 Z2823 63),(R Z1347 u59 59),(R Z1347 u59 59)⟩,⟨(R Z1768 u3 3),Z3508,(R Z1768 u3 3),(R Z1768 u3 3)⟩⟩,⟨⟨(R u70 Z664 70),(R (R Z2195 u44 44) u59 59),Z3881,(R u70 Z664 70)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2589 u113 113) u122 122),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨(R u29 Z1440 29),Z2911,(R u29 Z1440 29),(R u29 Z1440 29)⟩,⟨(R Z1849 u68 68),Z3589,(R Z1849 u68 68),(R Z1849 u68 68)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u7 Z1974 7),Z3724,(R u71 Z311 71)⟩,⟨(R u71 Z726 71),(R (R (R u45 Z2301 45) u46 46) u61 61),(R (R Z4099 u32 32) u96 96),(R u71 Z726 71)⟩,⟨(R u71 Z1152 71),Z2679,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u1 Z1647 1),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨Z457,(R Z2033 u8 8),Z3789,Z457⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 Z2401 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1291 u58 58),(R Z2776 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1722,Z3378,Z1722,Z1722⟩⟩,⟨⟨(R u12 Z528 12),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3861,(R u12 Z528 12)⟩,⟨(R u20 Z907 20),(R u57 Z2496 57),(R u20 Z907 20),(R u20 Z907 20)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2838,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1780,Z3519,Z1780,Z1780⟩⟩,⟨⟨(R u70 Z673 70),(R (R Z2217 u105 105) u123 123),Z3885,(R u70 Z673 70)⟩,⟨(R u6 Z1069 6),Z2613,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1481,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z1481,Z1481⟩,⟨(R (R Z1875 u5 5) u53 53),Z3641,(R (R Z1875 u5 5) u53 53),(R (R Z1875 u5 5) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u6 Z1921 6),Z3656,(R u65 Z31 65)⟩,⟨Z682,Z2251,(R (R Z4064 u32 32) u96 96),Z682⟩,⟨(R u70 Z1102 70),Z2627,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u62 Z1500 62),(R (R Z3099 u122 122) u123 123),(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩,⟨⟨(R u65 Z396 65),(R u71 Z1991 71),Z3758,(R u65 Z396 65)⟩,⟨Z735,(R (R Z2380 u109 109) u126 126),Z4113,Z735⟩,⟨(R u20 Z1170 20),Z2690,(R u20 Z1170 20),(R u20 Z1170 20)⟩,⟨(R (R Z1687 u105 105) u113 113),Z3320,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩,⟨⟨(R u12 Z478 12),(R Z2060 u72 72),Z3826,(R u12 Z478 12)⟩,⟨(R u20 Z858 20),(R (R (R Z2456 u44 44) u46 46) u64 64),(R u20 Z858 20),(R u20 Z858 20)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u117 Z2786 117),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨(R Z1741 u66 66),Z3386,(R Z1741 u66 66),(R Z1741 u66 66)⟩⟩,⟨⟨Z580,(R (R Z2166 u105 105) u122 122),Z3873,Z580⟩,⟨Z942,Z2547,Z942,Z942⟩,⟨(R u20 (R u12 Z1389 12) 20),(R (R Z2880 u52 52) u64 64),(R u20 (R u12 Z1389 12) 20),(R u20 (R u12 Z1389 12) 20)⟩,⟨Z1800,Z3570,Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u70 Z1947 70),Z3707,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z695 7),Z2260,(R (R Z4090 u32 32) u96 96),(R u7 Z695 7)⟩,⟨(R u7 Z1127 7),(R (R Z2642 u113 113) u123 123),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u63 (R u29 Z1549 29) 63),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R u63 (R u29 Z1549 29) 63),(R u63 (R u29 Z1549 29) 63)⟩⟩,⟨⟨(R u12 Z424 12),(R u71 Z2000 71),Z3763,(R u12 Z424 12)⟩,⟨Z769,(R u63 Z2388 63),Z4124,Z769⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),(R u117 (R Z2749 u113 113) 117),(R (R (R Z1215 u72 72) u84 84) u96 96),(R (R (R Z1215 u72 72) u84 84) u96 96)⟩,⟨Z1701,Z3333,Z1701,Z1701⟩⟩,⟨⟨Z512,(R u57 (R u45 Z2076 45) 57),Z3833,Z512⟩,⟨Z889,Z2469,Z889,Z889⟩,⟨(R Z1344 u59 59),(R u63 Z2811 63),(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨Z1751,Z3434,Z1751,Z1751⟩⟩,⟨⟨(R u6 Z638 6),(R (R Z2191 u44 44) u59 59),Z3878,(R u6 Z638 6)⟩,⟨(R (R u20 Z975 20) u52 52),Z2580,(R (R u20 Z975 20) u52 52),(R (R u20 Z975 20) u52 52)⟩,⟨(R (R (R Z1426 u76 76) u84 84) u96 96),Z2907,(R (R (R Z1426 u76 76) u84 84) u96 96),(R (R (R Z1426 u76 76) u84 84) u96 96)⟩,⟨Z1826,Z3577,Z1826,Z1826⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u7 Z1967 7),Z3718,(R u70 Z279 70)⟩,⟨(R u7 Z706 7),(R Z2271 u76 76),(R (R Z4095 u32 32) u96 96),(R u7 Z706 7)⟩,⟨(R u71 Z1142 71),Z2675,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R (R (R Z1583 u93 93) u96 96) u127 127),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z1583 u93 93) u96 96) u127 127),(R (R (R Z1583 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u12 Z437 12),Z2016,Z3784,(R u12 Z437 12)⟩,⟨(R u65 Z821 65),(R u63 (R u45 Z2396 45) 63),Z4143,(R u65 Z821 65)⟩,⟨(R u57 Z1232 57),(R u62 Z2768 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨Z1710,Z3341,Z1710,Z1710⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u57 (R u45 Z2083 45) 57),Z3858,(R (R Z521 u67 67) u76 76)⟩,⟨(R u20 Z902 20),Z2486,(R u20 Z902 20),(R u20 Z902 20)⟩,⟨(R Z1348 u59 59),(R u63 Z2824 63),(R Z1348 u59 59),(R Z1348 u59 59)⟩,⟨(R Z1772 u3 3),Z3509,(R Z1772 u3 3),(R Z1772 u3 3)⟩⟩,⟨⟨(R u70 Z667 70),Z2201,Z3882,(R u70 Z667 70)⟩,⟨(R u117 Z1037 117),(R (R Z2591 u113 113) u122 122),(R u117 Z1037 117),(R u117 Z1037 117)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u57 Z2926 57),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩,⟨(R Z1850 u68 68),Z3613,(R Z1850 u68 68),(R Z1850 u68 68)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u7 Z1976 7),Z3733,(R u71 Z312 71)⟩,⟨(R u71 Z727 71),Z2366,Z4102,(R u71 Z727 71)⟩,⟨(R u71 Z1153 71),Z2681,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u1 Z1659 1),Z3307,(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨Z466,(R Z2035 u8 8),Z3816,Z466⟩,⟨Z845,Z2413,Z845,Z845⟩,⟨(R Z1292 u58 58),(R u117 Z2780 117),(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1727,Z3380,Z1727,Z1727⟩⟩,⟨⟨(R u12 Z533 12),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3862,(R u12 Z533 12)⟩,⟨Z913,(R u57 Z2497 57),Z913,Z913⟩,⟨(R (R Z1372 u89 89) u123 123),Z2839,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨Z1786,Z3545,Z1786,Z1786⟩⟩,⟨⟨(R u70 Z674 70),(R (R Z2219 u105 105) u123 123),(R (R Z4050 u32 32) u96 96),(R u70 Z674 70)⟩,⟨(R u6 Z1077 6),(R (R Z2615 u52 52) u59 59),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u29 Z1486 29),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u29 Z1486 29),(R u29 Z1486 29)⟩,⟨(R (R Z1900 u69 69) u109 109),Z3642,(R (R Z1900 u69 69) u109 109),(R (R Z1900 u69 69) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u70 Z1938 70),Z3670,(R u65 Z32 65)⟩,⟨Z686,Z2252,Z4065,Z686⟩,⟨(R u70 Z1103 70),Z2630,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R (R Z1531 u93 93) u96 96) u126 126),(R (R Z3100 u122 122) u123 123),(R (R (R Z1531 u93 93) u96 96) u126 126),(R (R (R Z1531 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z399 65),(R u71 Z1993 71),Z3759,(R u65 Z399 65)⟩,⟨(R u12 Z746 12),Z2382,Z4115,(R u12 Z746 12)⟩,⟨(R u20 Z1176 20),(R Z2696 u84 84),(R u20 Z1176 20),(R u20 Z1176 20)⟩,⟨Z1693,Z3321,Z1693,Z1693⟩⟩,⟨⟨(R u12 Z481 12),(R Z2061 u72 72),Z3827,(R u12 Z481 12)⟩,⟨(R u20 Z860 20),(R (R (R Z2458 u44 44) u46 46) u64 64),(R u20 Z860 20),(R u20 Z860 20)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2791,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨(R Z1742 u66 66),Z3388,(R Z1742 u66 66),(R Z1742 u66 66)⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),(R (R Z2167 u105 105) u122 122),Z3874,(R u45 (R u29 Z596 29) 45)⟩,⟨(R (R Z945 u67 67) u84 84),(R (R Z2562 u52 52) u58 58),(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,⟨(R u20 Z1390 20),(R (R Z2881 u52 52) u64 64),(R u20 Z1390 20),(R u20 Z1390 20)⟩,⟨(R (R Z1823 u44 44) u52 52),Z3572,(R (R Z1823 u44 44) u52 52),(R (R Z1823 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1949 70),Z3708,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z700 7),Z2261,(R (R Z4091 u32 32) u96 96),(R u7 Z700 7)⟩,⟨(R u7 Z1129 7),(R (R Z2644 u113 113) u123 123),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u63 (R u29 Z1550 29) 63),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u63 (R u29 Z1550 29) 63),(R u63 (R u29 Z1550 29) 63)⟩⟩,⟨⟨(R u12 Z425 12),(R u71 Z2002 71),Z3776,(R u12 Z425 12)⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),(R u63 Z2390 63),Z4126,(R (R (R Z786 u72 72) u76 76) u96 96)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2753,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1704,Z3335,Z1704,Z1704⟩⟩,⟨⟨Z513,(R u57 Z2078 57),Z3835,Z513⟩,⟨(R (R Z892 u66 66) u84 84),Z2482,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,⟨(R Z1345 u59 59),(R u63 Z2814 63),(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨Z1752,Z3439,Z1752,Z1752⟩⟩,⟨⟨(R u6 Z641 6),(R (R Z2193 u44 44) u59 59),Z3879,(R u6 Z641 6)⟩,⟨(R (R u20 Z976 20) u52 52),Z2586,(R (R u20 Z976 20) u52 52),(R (R u20 Z976 20) u52 52)⟩,⟨(R u29 Z1431 29),Z2908,(R u29 Z1431 29),(R u29 Z1431 29)⟩,⟨Z1828,Z3578,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1968 7),Z3719,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z717 71),(R (R (R u45 Z2297 45) u46 46) u61 61),(R (R Z4096 u32 32) u96 96),(R u71 Z717 71)⟩,⟨(R u71 Z1146 71),Z2676,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1640,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1640,Z1640⟩⟩,⟨⟨Z453,Z2022,Z3786,Z453⟩,⟨(R u65 Z824 65),(R u63 (R u45 Z2398 45) 63),Z4154,(R u65 Z824 65)⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u62 Z2770 62),(R u57 (R u29 Z1234 29) 57),(R u57 (R u29 Z1234 29) 57)⟩,⟨(R Z1716 u2 2),Z3372,(R Z1716 u2 2),(R Z1716 u2 2)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z2117,Z3859,(R (R Z522 u67 67) u76 76)⟩,⟨(R u20 Z903 20),Z2487,(R u20 Z903 20),(R u20 Z903 20)⟩,⟨Z1356,(R Z2829 u53 53),Z1356,Z1356⟩,⟨Z1775,Z3510,Z1775,Z1775⟩⟩,⟨⟨(R u70 Z668 70),Z2205,Z3883,(R u70 Z668 70)⟩,⟨(R u117 Z1043 117),(R (R Z2592 u113 113) u122 122),(R u117 Z1043 117),(R u117 Z1043 117)⟩,⟨(R (R u29 Z1451 29) u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩,⟨(R Z1851 u68 68),Z3620,(R Z1851 u68 68),(R Z1851 u68 68)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u7 Z1977 7),Z3735,(R u71 Z313 71)⟩,⟨(R u71 Z729 71),Z2368,Z4106,(R u71 Z729 71)⟩,⟨(R u71 Z1155 71),Z2684,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u65 Z1670 65),(R (R (R Z3314 u96 96) u126 126) u127 127),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z2045,Z3823,(R (R Z468 u66 66) u76 76)⟩,⟨(R u20 Z847 20),Z2415,(R u20 Z847 20),(R u20 Z847 20)⟩,⟨Z1306,(R u117 Z2782 117),Z1306,Z1306⟩,⟨Z1731,Z3382,Z1731,Z1731⟩⟩,⟨⟨(R u12 Z539 12),Z2154,Z3863,(R u12 Z539 12)⟩,⟨Z935,(R u57 Z2502 57),Z935,Z935⟩,⟨Z1375,(R u117 Z2844 117),Z1375,Z1375⟩,⟨Z1789,Z3550,Z1789,Z1789⟩⟩,⟨⟨(R u70 Z676 70),(R (R Z2220 u105 105) u123 123),Z4052,(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),(R (R Z2616 u52 52) u59 59),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u62 (R u29 Z1488 29) 62),Z3095,(R u62 (R u29 Z1488 29) 62),(R u62 (R u29 Z1488 29) 62)⟩,⟨(R u6 Z1909 6),Z3651,(R u6 Z1909 6),(R u6 Z1909 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u70 Z1940 70),Z3689,(R u65 Z33 65)⟩,⟨(R u7 Z688 7),Z2255,Z4071,(R u7 Z688 7)⟩,⟨(R u7 Z1118 7),Z2639,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1534,(R (R Z3101 u122 122) u123 123),Z1534,Z1534⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u71 Z1994 71),Z3760,(R (R Z417 u89 89) u105 105)⟩,⟨(R u12 Z752 12),(R u45 Z2383 45),Z4117,(R u12 Z752 12)⟩,⟨(R (R Z1187 u8 8) u32 32),(R u125 (R u117 Z2728 117) 125),(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,⟨Z1695,Z3328,Z1695,Z1695⟩⟩,⟨⟨(R u12 Z484 12),(R u57 Z2067 57),Z3829,(R u12 Z484 12)⟩,⟨Z876,Z2464,Z876,Z876⟩,⟨(R (R Z1320 u89 89) u122 122),Z2792,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1746,Z3390,Z1746,Z1746⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),(R (R Z2168 u105 105) u122 122),Z3875,(R u45 (R u29 Z599 29) 45)⟩,⟨(R (R Z947 u67 67) u84 84),(R (R Z2563 u52 52) u58 58),(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,⟨(R u20 (R u12 Z1395 12) 20),Z2887,(R u20 (R u12 Z1395 12) 20),(R u20 (R u12 Z1395 12) 20)⟩,⟨(R (R Z1824 u44 44) u52 52),Z3574,(R (R Z1824 u44 44) u52 52),(R (R Z1824 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u70 Z1950 70),Z3710,(R u70 Z277 70)⟩,⟨(R u7 Z703 7),Z2263,(R (R Z4092 u32 32) u96 96),(R u7 Z703 7)⟩,⟨(R u7 Z1130 7),(R (R Z2646 u113 113) u123 123),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u63 Z1553 63),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩,⟨⟨(R u12 Z433 12),(R u71 Z2003 71),Z3778,(R u12 Z433 12)⟩,⟨(R (R (R Z790 u72 72) u76 76) u96 96),(R u63 Z2392 63),Z4128,(R (R (R Z790 u72 72) u76 76) u96 96)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u62 Z2764 62),(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1705,Z3337,Z1705,Z1705⟩⟩,⟨⟨Z516,(R u57 Z2080 57),Z3837,Z516⟩,⟨(R (R Z894 u66 66) u84 84),Z2483,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,⟨(R Z1346 u59 59),(R u63 Z2815 63),(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨Z1754,Z3469,Z1754,Z1754⟩⟩,⟨⟨(R u6 Z647 6),(R (R Z2194 u44 44) u59 59),Z3880,(R u6 Z647 6)⟩,⟨(R (R u20 Z977 20) u52 52),(R (R Z2588 u113 113) u122 122),(R (R u20 Z977 20) u52 52),(R (R u20 Z977 20) u52 52)⟩,⟨(R u29 Z1434 29),Z2910,(R u29 Z1434 29),(R u29 Z1434 29)⟩,⟨(R Z1848 u68 68),Z3579,(R Z1848 u68 68),(R Z1848 u68 68)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1971 7),Z3722,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z721 71),(R (R (R u45 Z2299 45) u46 46) u61 61),(R (R Z4098 u32 32) u96 96),(R u71 Z721 71)⟩,⟨(R u71 Z1148 71),Z2678,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u1 Z1644 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨Z454,Z2028,Z3787,Z454⟩,⟨(R u65 Z830 65),(R u63 Z2399 63),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1269,(R u62 Z2771 62),Z1269,Z1269⟩,⟨(R Z1718 u2 2),Z3373,(R Z1718 u2 2),(R Z1718 u2 2)⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3860,(R (R Z525 u67 67) u76 76)⟩,⟨(R u20 Z905 20),(R u57 Z2490 57),(R u20 Z905 20),(R u20 Z905 20)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u117 Z2833 117),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨Z1778,Z3512,Z1778,Z1778⟩⟩,⟨⟨(R u70 Z670 70),Z2214,Z3884,(R u70 Z670 70)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2594,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨(R (R u29 Z1453 29) u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R u29 Z1453 29) u61 61),(R (R u29 Z1453 29) u61 61)⟩,⟨(R u45 Z1857 45),Z3632,(R u45 Z1857 45),(R u45 Z1857 45)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u7 Z1978 7),Z3737,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z730 71),(R (R Z2376 u109 109) u126 126),Z4107,(R u71 Z730 71)⟩,⟨(R u71 Z1156 71),Z2685,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u65 Z1673 65),Z3317,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z2048,Z3824,(R (R Z469 u66 66) u76 76)⟩,⟨(R u20 Z849 20),(R (R Z2432 u109 109) u127 127),(R u20 Z849 20),(R u20 Z849 20)⟩,⟨Z1309,(R u117 Z2783 117),Z1309,Z1309⟩,⟨Z1733,Z3384,Z1733,Z1733⟩⟩,⟨⟨(R (R u12 Z551 12) u44 44),Z2161,Z3866,(R (R u12 Z551 12) u44 44)⟩,⟨Z937,(R u57 Z2503 57),Z937,Z937⟩,⟨(R u20 (R u12 Z1383 12) 20),(R u117 Z2845 117),(R u20 (R u12 Z1383 12) 20),(R u20 (R u12 Z1383 12) 20)⟩,⟨(R Z1794 u67 67),Z3563,(R Z1794 u67 67),(R Z1794 u67 67)⟩⟩,⟨⟨(R u70 Z677 70),(R (R Z2222 u105 105) u123 123),Z4053,(R u70 Z677 70)⟩,⟨(R u70 Z1099 70),(R (R Z2618 u52 52) u59 59),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u62 (R u29 Z1490 29) 62),Z3096,(R u62 (R u29 Z1490 29) 62),(R u62 (R u29 Z1490 29) 62)⟩,⟨(R u6 Z1915 6),Z3653,(R u6 Z1915 6),(R u6 Z1915 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2470577 ok2470577)
