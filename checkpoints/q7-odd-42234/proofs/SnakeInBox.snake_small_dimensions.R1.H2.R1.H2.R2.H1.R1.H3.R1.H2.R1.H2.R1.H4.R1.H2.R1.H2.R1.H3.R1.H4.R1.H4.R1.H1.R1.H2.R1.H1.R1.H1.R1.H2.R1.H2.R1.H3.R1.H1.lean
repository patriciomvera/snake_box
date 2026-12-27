import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128653061865496) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286629) (lf 14027432137) (lf 61030076833839)) (node (lf 10537361557) (lf 105016045559979) (lf 120960977551514) (lf 70377133670460)) (node (lf 125905424130211) (lf 5167947843) (lf 576514084926259232) (lf 3227927))) (node (node (node (lf 630813) (lf 100067638165556) (lf 630813) (lf 630813)) (lf 11879686309) (lf 1053962173398221003) (lf 16712016073)) (node (node (lf 963870386419851410) (lf 125359358771296) (lf 963870386419851410) (lf 963870386419851410)) (lf 279253966913945638) (lf 6241689621) (lf 140203773485287)) (node (lf 6375596059) (lf 68723570810909) (lf 123709890977997) (lf 576530578674532414)) (node (lf 10847144912193109418018) (lf 125358017413317) (lf 9445746397715736690848) (lf 3195179))) (node (node (node (lf 3422724115) (lf 119858981978166) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 15906513101) (lf 130307900137643)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 122060287959190) (lf 17248919761)) (node (lf 1297054836638056472) (lf 69823216705567) (lf 69825498701855) (lf 17249067257)) (node (lf 22542605918217) (lf 127007486189767) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 1946361877) (lf 136351925076026) (lf 1946361877) (lf 1946361877)) (lf 3691421747) (lf 14966989007) (lf 13429788191944845393964)) (node (lf 120409073885339) (lf 136901614280857) (lf 1117012018962432152) (lf 2039989)) (node (lf 11208532131) (lf 1597507) (lf 140202833862815) (lf 3211529)) (node (lf 8560118009301034107016) (lf 468418346611146760) (lf 495452590436827174) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 12175328519692063703115) (lf 128108608659657)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 270246767524986916) (lf 712787) (lf 69826438291503)) (node (lf 12684894365) (lf 104466222637226) (lf 68725987057755) (lf 17249050813)) (node (lf 810742502202319010) (lf 55530505183301) (lf 123710025179297) (lf 3244315))) (node (node (node (lf 1679517) (lf 117659824472116) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 252219172996694036) (lf 138553498501216) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253416822489110) (lf 6174572564) (lf 140203773485231)) (node (lf 10805829787) (lf 139100906021037) (lf 139103053766813) (lf 140754603065566)) (node (lf 100617059377319) (lf 47834058006599) (lf 6778806339) (lf 3195187))) (node (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 139654889193596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 123709622509769) (lf 1153052362330144976)) (node (lf 123705863938201) (lf 105015911309487) (lf 69825364451359) (lf 17249018081)) (node (lf 97318121824421) (lf 127008023044291) (lf 15906709733) (lf 3178833))) (node (node (node (lf 86321931657363) (lf 1753174) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 16040714443) (lf 15906726061)) (node (lf 120409073868947) (lf 1116994424628641944) (lf 51133398278171) (lf 138555109966004)) (node (lf 1351717) (lf 6644342851) (lf 140202699612367) (lf 3260685)) (node (lf 10994520702001000833058) (lf 128107668906183) (lf 1071984270166769830) (lf 3219847)))) (node (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 129206375243971) (lf 15638257833)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524872212) (lf 6107619411) (lf 17114718443)) (node (lf 14832607389) (lf 104466155389082) (lf 68725718605853) (lf 2089087)) (node (lf 1026919682631073957) (lf 112713432342723) (lf 141302345474265) (lf 3277089))) (node (node (node (lf 148439304618014) (lf 128654940913716) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 7315497029) (lf 59930565173291)) (node (node (lf 119307280507029) (lf 136354743648356) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 52232641372183) (lf 16040960233)) (node (lf 10671579287) (lf 1135011022429913244) (lf 1135030266232520860) (lf 140203706269886)) (node (lf 127005338427555) (lf 56630687948871) (lf 6913024035) (lf 3277119))) (node (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 5302214727) (lf 68726792478821)) (node (lf 50031738707987) (lf 101717107974313) (lf 119311441666201) (lf 1153052362061512880)) (node (lf 123156108116120) (lf 140200551866527) (lf 123710025195735) (lf 3195139)) (node (lf 101716705222821) (lf 1035945575462789314) (lf 15906676933) (lf 3318163))) (node (node (node (lf 98966248267922) (lf 1884262) (lf 98966248267922) (lf 98966248267922)) (lf 3959840787) (lf 8781650092566125297862) (lf 15906676941)) (node (lf 1286173) (lf 34638710399019) (lf 414381199000682522) (lf 16712016089)) (node (lf 29140078370853) (lf 3615931174303144902723) (lf 8265145767599913156766) (lf 3211535)) (node (lf 102815948431523) (lf 128107668971721) (lf 1908841) (lf 102264782405656)))) (node (node (node (node (lf 11275534473) (lf 128654135607336) (lf 11275534473) (lf 11275534473)) (lf 11879686315) (lf 129207314800843) (lf 16712016101)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 6107586579) (lf 16040911055)) (node (lf 4228128799) (lf 68723570860085) (lf 68725987057741) (lf 69826438225983)) (node (lf 56628540153895) (lf 112163609419970) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 13825851550) (lf 102266795671606) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 14832738507) (lf 495455339819909162)) (node (node (lf 119307817394325) (lf 136354877866086) (lf 119307817394325) (lf 119307817394325)) (lf 104465886920854) (lf 51682885550102) (lf 16040927409)) (node (lf 14966579351) (lf 34638576148527) (lf 53332690034775) (lf 70927023808609)) (node (lf 1035923583082487970) (lf 113812943986883) (lf 59930162520133) (lf 3342661))) (node (node (node (lf 1677893651) (lf 123157785346106) (lf 1677893651) (lf 1677893651)) (lf 11879702701) (lf 7449731143) (lf 68726792478765)) (node (lf 102815008792731) (lf 136901614297257) (lf 136904298930329) (lf 679987)) (node (lf 3422855203) (lf 1144019321196298414) (lf 123710025162959) (lf 3293443)) (node (lf 128105521225897) (lf 44535120453701) (lf 495453140528414790) (lf 3244397))) (node (node (node (lf 30238247673875) (lf 2080894) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579221) (lf 1513254010252525640) (lf 9298226494919463764140)) (node (lf 4093878293) (lf 279256166205636634) (lf 122610245001371) (lf 2072701)) (node (lf 10773132750418941878306) (lf 111063963566275) (lf 53332690051153) (lf 3326223)) (node (lf 129204361715875) (lf 8560262138234951729288) (lf 66527500755017) (lf 119856968712216))))) (node (node (node (node (node (lf 548883) (lf 138548666662936) (lf 548883) (lf 548883)) (lf 1053944579064430763) (lf 58829979607107) (lf 57731139051561)) (node (node (lf 47832447049751) (lf 128656283091016) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286613) (lf 15101206733) (lf 69826438324303)) (node (lf 12684861595) (lf 105016045559963) (lf 122060489179290) (lf 70377133539388)) (node (lf 99517413499043) (lf 55530505150531) (lf 576514084792041504) (lf 3277079))) (node (node (node (lf 630829) (lf 102266661453876) (lf 630829) (lf 630829)) (lf 12685025453) (lf 1679437) (lf 16712016041)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 279253966913945622) (lf 6174687300) (lf 131407411994831)) (node (lf 4228112407) (lf 11658617006051033448476) (lf 139103322218715) (lf 69826371108926)) (node (lf 96218610196643) (lf 1630279) (lf 9445746396616225063072) (lf 3309867))) (node (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 14832738501) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 139653681234026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 118761685827734) (lf 17248919729)) (node (lf 1297089471455674396) (lf 69823216672815) (lf 69825364451415) (lf 141304358969569)) (node (lf 3837174995301750325284) (lf 127008023060679) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 3556974613) (lf 138550948364346) (lf 3556974613) (lf 3556974613)) (lf 3959857203) (lf 16040730831) (lf 15906726117)) (node (lf 102815008776339) (lf 136901614182553) (lf 1117015867454455960) (lf 2072805)) (node (lf 11476967587) (lf 4765294659) (lf 122610245099727) (lf 3178765)) (node (lf 1400875) (lf 119310502125765) (lf 128108608413863) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 100615582834835) (lf 119861129461846) (lf 100615582834835) (lf 100615582834835)) (lf 270246767524986900) (lf 745555) (lf 13503516619794991923246)) (node (lf 14832378013) (lf 104466222637210) (lf 6241869901) (lf 16980484285)) (node (lf 1026915284316102818) (lf 6778593349) (lf 141302345490641) (lf 3277083))) (node (node (node (lf 1679533) (lf 123157382692916) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 6241787981) (lf 1925227)) (node (node (lf 252215324504653832) (lf 139653010145376) (lf 252215324504653832) (lf 252215324504653832)) (lf 105015777091735) (lf 1761367) (lf 140203773452495)) (node (lf 10805829783) (lf 139100906021021) (lf 139103322218701) (lf 140754603065534)) (node (lf 127005338443943) (lf 56630151028807) (lf 6778806307) (lf 3227961))) (node (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 5436465223) (lf 129758144315562)) (node (lf 7969822190145161560200) (lf 66524279119897) (lf 136904298930391) (lf 1153052362330144944)) (node (lf 88521290514584) (lf 105015911309471) (lf 69825364418639) (lf 1157564759124410592)) (node (lf 101716705222823) (lf 127008023109831) (lf 15638241477) (lf 3211601))) (node (node (node (lf 99516071190675) (lf 1785946) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 14966972615) (lf 130307900350669)) (node (lf 837756402579759250) (lf 1116994424494424216) (lf 423388948615282762) (lf 2039929)) (node (lf 29139809902627) (lf 5033746499) (lf 140202699612319) (lf 3293453)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 127558852591782) (lf 92369177608216)))) (node (node (node (node (lf 145138219417609) (lf 123156577386536) (lf 145138219417609) (lf 145138219417609)) (lf 4094009381) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 118209782161559) (lf 128657222615126) (lf 118209782161559) (lf 118209782161559)) (lf 12685090997) (lf 5839151171) (lf 16040943823)) (node (lf 8117414157133615939732) (lf 1548349) (lf 6510321741) (lf 70927023726687)) (node (lf 1368103) (lf 125907571876035) (lf 123709890961569) (lf 3178789))) (node (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 7315628109) (lf 61030076801067)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168982) (lf 51682885648454) (lf 17248936173)) (node (lf 12819095707) (lf 1135011022429847708) (lf 1135028616763637916) (lf 2105473)) (node (lf 127005875298467) (lf 12027664488512367419458) (lf 7181459523) (lf 3309887))) (node (node (node (lf 84672462880915) (lf 109963645616186) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 6375989323) (lf 59930565189709)) (node (lf 10404224882845128286226) (lf 101717107974297) (lf 136903762043033) (lf 1153051262549885104)) (node (lf 1335331) (lf 140200551833775) (lf 123710025195727) (lf 3219847)) (node (lf 128105521160357) (lf 1035945575865450695) (lf 15369543845) (lf 3342687))) (node (node (node (lf 98966516703378) (lf 1917034) (lf 98966516703378) (lf 98966516703378)) (lf 92484965266054652776169490) (lf 1712209) (lf 15906676909)) (node (lf 4093878299) (lf 33539064487963) (lf 122610379350219) (lf 16712016057)) (node (lf 55528357437477) (lf 13356277955) (lf 9371954918370892693662) (lf 3244303)) (node (lf 129204227498147) (lf 8560262142083443769540) (lf 66527500755045) (lf 1245208)))) (node (node (node (node (lf 13423018121) (lf 136350717116456) (lf 13423018121) (lf 13423018121)) (lf 11611234469) (lf 129207314768067) (lf 15638241481)) (node (node (lf 118209782210711) (lf 123159932829786) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 6241804357) (lf 16040911023)) (node (lf 6375612447) (lf 68723570860077) (lf 68725987057693) (lf 70377267904606)) (node (lf 56628540137507) (lf 1026932878649893058) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 1204243) (lf 1490998) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 15906480331) (lf 486447590205374506)) (node (node (lf 101715094446217) (lf 138553901154406) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 122610110881991) (lf 17248936113)) (node (lf 14966841503) (lf 34638576148511) (lf 69825498701915) (lf 70926889590881)) (node (lf 1035927981531660455) (lf 118210990497987) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 1946329107) (lf 125356808634426) (lf 1946329107) (lf 1946329107)) (lf 11879702697) (lf 7449862223) (lf 68726792429645)) (node (lf 120407194837147) (lf 136901614297241) (lf 136903761928345) (lf 6577340466)) (node (lf 6644080675) (lf 1144019321196298398) (lf 140202833862871) (lf 3326211)) (node (lf 8560081976655523119240) (lf 468418346611163204) (lf 495453140528414758) (lf 3309933))) (node (node (node (lf 30238650343447) (lf 117661166649416) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 1513262256791076940) (lf 1957999)) (node (lf 6241361941) (lf 279256166205571098) (lf 122060556427466) (lf 70926889492573)) (node (lf 10773348923201055662114) (lf 1613893) (lf 53332690051105) (lf 3195157)) (node (lf 129205167055019) (lf 8560262142083443769480) (lf 66527500754985) (lf 123155503644696))))) (node (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (lf 1053944578930204834) (lf 12175256455500821782594) (lf 66527500509225)) (node (node (lf 10256632915856673923090) (lf 136352864600136) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339638464533) (lf 15101206729) (lf 69826438324271)) (node (lf 14832345243) (lf 103916399583387) (lf 1810525) (lf 68726725247036)) (node (lf 99517413531813) (lf 6778560579) (lf 123710025212113) (lf 3162395))) (node (node (node (lf 147339658756124) (lf 1474612) (lf 147339658756124) (lf 147339658756124)) (lf 15906250925) (lf 6241755211) (lf 15638012073)) (node (node (lf 18143619768341) (lf 128657893703776) (lf 18143619768341) (lf 18143619768341)) (lf 252231819058266134) (lf 6174687252) (lf 131407411994799)) (node (lf 6375596055) (lf 103916399665325) (lf 123709890977949) (lf 141304358756543)) (node (lf 100616656707747) (lf 47833655337027) (lf 6913040483) (lf 3211569))) (node (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 15906480325) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 999917878962077846) (lf 17248886993)) (node (lf 88521357631641) (lf 69823216672799) (lf 52232909938719) (lf 17249067233)) (node (lf 3837174995301750325256) (lf 118211393151171) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 3557007381) (lf 139650460008506) (lf 3557007381) (lf 3557007381)) (lf 3557187619) (lf 13893198023) (lf 16980484331)) (node (lf 120407194820755) (lf 833265998702641304) (lf 1794139) (lf 2072757)) (node (lf 11476983971) (lf 5033730115) (lf 140202699612375) (lf 3195149)) (node (lf 58827831894059) (lf 128106595147973) (lf 130857454854342) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1376296) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 129206509478091) (lf 16712016103)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 252230719546621972) (lf 680003) (lf 13503584176538449985582)) (node (lf 12684861589) (lf 855787295844155546) (lf 8389369947) (lf 16980353213)) (node (lf 1026919682362613922) (lf 6778626117) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 13691617436) (lf 125356405981236) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 7315529805) (lf 61030211084331)) (node (node (lf 252219172996694024) (lf 126459138850916) (lf 252219172996694024) (lf 252219172996694024)) (lf 101717107859607) (lf 52232641470535) (lf 140203773452463)) (node (lf 12819112095) (lf 851282596235411612) (lf 139103322218653) (lf 140754602934462)) (node (lf 127005875314855) (lf 56630687899719) (lf 7181492323) (lf 3277117))) (node (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 6376005711) (lf 130857655943338)) (node (lf 1269787) (lf 66524279021593) (lf 123709622509721) (lf 1071986469257216176)) (node (lf 123156108132508) (lf 140200551866551) (lf 69825364418591) (lf 3162371)) (node (lf 97318121824393) (lf 963883583378350274) (lf 15638241445) (lf 3342673))) (node (node (node (lf 99516339626131) (lf 1835104) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 16040714439) (lf 130307900350637)) (node (lf 981871590655615122) (lf 1531963) (lf 423388948615282714) (lf 17249018089)) (node (lf 55528088969251) (lf 5570617411) (lf 140202699579599) (lf 3326221)) (node (lf 102816082665643) (lf 128107668906181) (lf 1071984270166769830) (lf 98966247473176)))) (node (node (node (node (lf 145140366901257) (lf 125355600674856) (lf 145140366901257) (lf 145140366901257)) (lf 7315234853) (lf 120410416439491) (lf 136904835915945)) (node (node (lf 100615985488019) (lf 136353804124246) (lf 100615985488019) (lf 100615985488019)) (lf 12685058213) (lf 5839151123) (lf 16040943791)) (node (lf 1302559) (lf 33539064504365) (lf 8389402717) (lf 70927023726655)) (node (lf 56627600613411) (lf 125907840311491) (lf 141302345474257) (lf 3227941))) (node (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 14027432139) (lf 495455339820105802)) (node (node (lf 101715094462601) (lf 139653278580836) (lf 101715094462601) (lf 101715094462601)) (lf 101167352037526) (lf 51682885648406) (lf 17248936169)) (node (lf 14966579355) (lf 1135011022027194524) (lf 1135030266232406172) (lf 70927023841401)) (node (lf 127005875364007) (lf 12027736546106405347394) (lf 7181459491) (lf 3350935))) (node (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 7449731147) (lf 59930565189677)) (node (lf 10404368998033204142098) (lf 136901614297269) (lf 136904298930377) (lf 811091)) (node (lf 2617548835) (lf 140200551833759) (lf 140202833862875) (lf 3227907)) (node (lf 128104447385737) (lf 1035945575865442498) (lf 1062977070777794724) (lf 3178861))) (node (node (node (lf 98966516727957) (lf 2031736) (lf 98966516727957) (lf 98966516727957)) (lf 1482805) (lf 53331750412361) (lf 16980484301)) (node (lf 6241361947) (lf 34638576115755) (lf 122610379350171) (lf 16711884985)) (node (lf 55528894308389) (lf 13624713411) (lf 9371950412022486253726) (lf 3260687)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 57731273498697) (lf 109961363914776)))) (node (node (node (node (lf 13423149193) (lf 138549740404776) (lf 13423149193) (lf 13423149193)) (lf 12684992683) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 819742003801809042) (lf 126458467762266) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638307680295) (lf 6241804309) (lf 17114718415)) (node (lf 2080595991) (lf 68723570860061) (lf 8389369933) (lf 70377267904574)) (node (lf 56628540203047) (lf 125357748953282) (lf 9445746397716005191840) (lf 3309863))) (node (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 14027432133) (lf 495454789460115498)) (node (node (lf 119309428007061) (lf 139653412798566) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813353) (lf 122609976533143) (lf 17248919785)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 69825498701911) (lf 17249067261)) (node (lf 1035927981531652258) (lf 127007083520195) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 3556941843) (lf 126456320278586) (lf 3556941843) (lf 3556941843)) (lf 11879686313) (lf 14027448523) (lf 68726792429613)) (node (lf 102814874558611) (lf 101716973658265) (lf 1117015867454570696) (lf 2072825)) (node (lf 2886000675) (lf 1144019321196232862) (lf 123710025162911) (lf 3350935)) (node (lf 8560118005452542083208) (lf 468414498119122952) (lf 468430992672604198) (lf 3342701))) (node (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 14027448521) (lf 69826438324327)) (node (lf 6241624093) (lf 270248416591036442) (lf 999920078253801626) (lf 68726792364093)) (node (lf 95119098552483) (lf 4899512387) (lf 576514084926357584) (lf 3227925)) (node (lf 129205167022243) (lf 8560262142083443753096) (lf 57731273269289) (lf 125354526933016))))) (node (node (node (node (node (lf 141841429446674) (lf 98967321215016) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 10256777031044749778962) (lf 138551887888456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 33538661720085) (lf 1008921229322191048) (lf 69826438291535)) (node (lf 10805813397) (lf 105015911211163) (lf 6510321755) (lf 17249050845)) (node (lf 125905692598437) (lf 5167980613) (lf 141302345490653) (lf 3195163))) (node (node (node (lf 1417373) (lf 109963242962996) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 7315497035) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 136354475212896) (lf 18143619751945) (lf 18143619751945)) (lf 279253966913847318) (lf 5503483924) (lf 140203773485263)) (node (lf 6375858207) (lf 103916399665309) (lf 139103053766861) (lf 140203773386943)) (node (lf 127004935774371) (lf 56629748359235) (lf 7181475939) (lf 3309873))) (node (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 15906611405) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 139654620758136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 122060220711062) (lf 17248886961)) (node (lf 123705863954585) (lf 11732412989545260630046) (lf 69825364451407) (lf 17249050849)) (node (lf 3837174995301750308872) (lf 127007486173379) (lf 486445941139210276) (lf 3342667))) (node (node (node (lf 10182836931263069331474) (lf 1638472) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187603) (lf 14966972619) (lf 15906726093)) (node (lf 120409073901723) (lf 1116994424628740264) (lf 52233044189259) (lf 1876149)) (node (lf 93469629776035) (lf 5570601027) (lf 122610245099679) (lf 3244301)) (node (lf 58827831861283) (lf 119311039013063) (lf 130857454854310) (lf 3187075)))) (node (node (node (node (lf 13020446866) (lf 109962437656616) (lf 13020446866) (lf 13020446866)) (lf 7315234859) (lf 120410282221763) (lf 15638257865)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 270245118056103956) (lf 679955) (lf 16040943847)) (node (lf 14832345237) (lf 103366643761306) (lf 6241869853) (lf 1153060608667254972)) (node (lf 1026919682631049378) (lf 11953940561512800755778) (lf 123709890961617) (lf 3211553))) (node (node (node (lf 385055) (lf 126455917625396) (lf 385055) (lf 385055)) (lf 1433647) (lf 6241755205) (lf 59930565173323)) (node (node (lf 252219172996677640) (lf 128658162139236) (lf 252219172996677640) (lf 252219172996677640)) (lf 105015642742935) (lf 47834326425623) (lf 9372022478413690945710)) (node (lf 14966595743) (lf 1135011022429913260) (lf 1135030266232520908) (lf 1153061708313116862)) (node (lf 100617059360931) (lf 56630687883331) (lf 6913024067) (lf 3162431))) (node (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 7449747535) (lf 1941613)) (node (lf 50031738724379) (lf 11511308765289750265880) (lf 136903762043081) (lf 1153052362329948336)) (node (lf 123156108132504) (lf 140200551866543) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 128105521160359) (lf 1035941177416278210) (lf 128108474179749) (lf 3277151))) (node (node (node (lf 99516339658901) (lf 1867876) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 16040845519) (lf 16980484325)) (node (lf 981886983952621714) (lf 34638710399027) (lf 423388948615217178) (lf 17249018073)) (node (lf 55528894275619) (lf 6644392003) (lf 140202699579551) (lf 3162383)) (node (lf 129204361732267) (lf 128106595131529) (lf 130857387475110) (lf 100065759117336)))) (node (node (node (node (lf 110512261243017) (lf 126455112319016) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 118208171532435) (lf 138552827412566) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 6107586627) (lf 17114718439)) (node (lf 2214846487) (lf 33539064504349) (lf 6510321693) (lf 70927023595583)) (node (lf 56628003282983) (lf 125907840344261) (lf 141302345474209) (lf 3309861))) (node (node (node (lf 1695919) (lf 139650057355316) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 13758980293) (lf 495455339820105770)) (node (node (lf 119309428007063) (lf 128658296356966) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 47834259308566) (lf 16040927441)) (node (lf 12819095703) (lf 1564735) (lf 1826911) (lf 70927023841377)) (node (lf 819750800968704162) (lf 12027736550504854511682) (lf 1876069) (lf 3195205))) (node (node (node (lf 29138736029715) (lf 119859250413626) (lf 29138736029715) (lf 29138736029715)) (lf 167129056133164) (lf 6375989319) (lf 68726792478797)) (node (lf 87421711769747) (lf 101717107875993) (lf 123709622395033) (lf 811059)) (node (lf 2885984291) (lf 860289795624386718) (lf 123710025195679) (lf 3260675)) (node (lf 101716705222793) (lf 1646665) (lf 1892455) (lf 3195245))) (node (node (node (lf 1237015) (lf 2064508) (lf 1237015) (lf 1237015)) (lf 31339638579237) (lf 53331750395977) (lf 16980484269)) (node (lf 4093911069) (lf 279256166205636650) (lf 121510733373595) (lf 1153058409375531192)) (node (lf 55528894341157) (lf 13624729795) (lf 1843297) (lf 3293455)) (node (lf 102816082649251) (lf 8560226109437932765320) (lf 57731273498665) (lf 117657945423896)))) (node (node (node (node (lf 368669) (lf 139649252048936) (lf 368669) (lf 368669)) (lf 15906218155) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 963857191877664914) (lf 138553095848026) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307680279) (lf 5570600981) (lf 17114718383)) (node (lf 4228112411) (lf 68723570810925) (lf 8389369885) (lf 70377267773502)) (node (lf 10846928735012546469922) (lf 125358017388738) (lf 9445746397716005126304) (lf 3162411))) (node (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 14832771277) (lf 131407546245323)) (node (node (lf 101715631349897) (lf 136355146301546) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813337) (lf 122060287959238) (lf 15906709713)) (node (lf 1318945) (lf 69823216705583) (lf 69825498701903) (lf 141304359002337)) (node (lf 1384489) (lf 118211393167559) (lf 59930430971973) (lf 3227975))) (node (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 97318457409704) (lf 14027448519) (lf 13429720636300764741676)) (node (lf 120407060603027) (lf 136901614280873) (lf 1117015867454570648) (lf 2040037)) (node (lf 6644129827) (lf 1144019320927797406) (lf 140202833862863) (lf 3178761)) (node (lf 8560118009301034123400) (lf 468418346611163144) (lf 495453140528185382) (lf 3162479))) (node (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 15101206735) (lf 61030076833871)) (node (lf 10805813403) (lf 279255615845777434) (lf 122060556427418) (lf 70377133670492)) (node (lf 99517145063587) (lf 55530236715075) (lf 576514084926357536) (lf 3277077)) (node (lf 837765199746654370) (lf 1663051) (lf 66527500738633) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2457642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b42f04a0f8bee283a53cc21b14f1290e21b8a42955f132c25f4aad82fe06141004aab822214d4554c02b06692a9e20c84fa954b0f2c2f74aa388de11843684aa18d96118c3694a9f802e0fea54ec41908e12a6e15f8908951b005c06547718392179a3b2ca8f0d0600c43b887e90eca2a3432c865700492a6609a830a952f199c334802c952b07d4184476f8ede00c2549c21f04012a462aa872c94cb0eb45324a13875a284a547c51b06421c0a546c7010dfe0c8418f851900492a2e11f823d05412a261a28a878a821c7a542c0fb05151dae01287d10ed52a0e2a1849109652a0636a85c088831b2c22086d08ea31d440034a7f8bbe01dc1d1871b0a6e131a53ec31306111ede3f487b694f7013c080807294f3058c0c74a77802e030253ac165061129ce0cd85b10bb529c631384cf0ded29be33e871a94db11e4471c8e30061289e29d8a2694d707f41844a698aca1cc2532ca650bb1299e28486fe94cb1b5425b4a6386220c2408188f68ce319cc33847bb8fce1eea530c1ad0561297e134833d05f1297646e883a86b706cc15c435986b600cc1ac4a5b875a12e251ac51b146a1c0a52cc3450a9a1c7a52bc3cd08be11b4366452d86962492295c52b0a5a00b252ac02900560cb2529c13b06b929462208486938316944e04a4f8d3e0d3c3954a4d84b61a7c3684a4b8916241a524c3550e59291e1318261107129162d285a7116d1dbe3f3876e94870dd420f47df8fce1f7a042c031010a1dd43f087829483098c1444a3f8ca21bfa51ec1930bb928ee34785e494731a843944a378b4a17dc5064a3581ee15fa519c5ad0cfa28224c6c67b131928c613082c1054527ce005805113e528be00583c9013a131a516c67b0c8d28ae0ba828c94531cf449e4a278e721c6a512c1a70bcd288e33d871c9443169c2e147738ee600c250fc3ad096d16d62da86da943b002c07489f2943701dc25c4a19892227f250bc34d0e55278e2d289e2942b0cdc38f4a138b5a1762508c3370e55283e0ba8928941b05d42e24a0b80c60a32504c1990bb5281e13086da940b05d41444a0381260322500c489139127fe24484b493fb01fc25a49fb8912128a4fcc489094927de0d985ee93eb06cc2f549f3883e140a4f8c41f0a0127be33e85d893db14f438d49eb875a17724f4c67d0bb50e261c485c093cf194438249e58ca21c024f1c1990bb9278628b89df891a123c47449dd8b4e194c1c685c091fb09a436d47518fd21d423a9c753070a23f2478c8f10061276e03f84b693b318f431b84270809017e02f828a92a3018c4a849d7891214f425947638ec600924eac1751255274e189870293a30c6438149cf8912271a4e6c5150e761bfa4e5c6510e9f17fc4e0474d8e9e1d324e4c3ad0965271e03184a4938b018c14549c38ca227061c585c08fc700c434587770fa21f8a201c403080223a23e1c7e70f850cc61ba8437073d0cbe1988027065d26fe0d681de937b06c42f549bb8d3606c42f34991879626424dcc447005a14b433c49b788860e624dac3c913621794263869b0d3226ce04d8038936300341e489af8bca17ac34d81b6935b2284265888e9357110c1cf49a98d361b424d3c2c7002202ba4d2c9a51102180c40b49a58bea17dc40743e789820f9c26348fb8a5223ea4d1c46908ba1b424d0c4d70b41267e1e085e4933b12142d1499b8786130a4ccc60f0bcd265e24283fa932b1b4c12386c89327068c0ee49918d3217924c7c6110bcd26360c985ee9317064c15049898d22246a4c3c031068e1dd43f087b092cf0eb42ec47d3889a259a3bcc7d30ebb00c43ae8778930b0c6417c498386260c2a4c0c373079d25fe343871a92fb03a418846718ce200b2472c67511c925ee2d285d892f316942ee4977835a179a4bac34d061525ce2b689718d561ca24b7c3c30bc925b6344871c92d70aec1594969849e00e24b3c44f0e35259626484c092c7154426045e18cfa17823c2c7e70f09258609d835e92bf132c260495d8e3e116c38e495b8ab61cb24acc03101aa1dc43c3c7e90f0d255e25984590e3525562a1871e92a7157c48a49518912129a4a7c563129b1064281494b8d2e1caa4a4c3c9098d251e0d682b4928b1ce429d871e9287159c263494185b20ad249fc41b0a0524f634b8728927715942634939875617623cdc7e50f3524de30786970bd924d636c84a692670ec4259845b0bb124c61d184b28f7f1f943df492f8b5a1b6a496c26306320a22495c38b0b8924a62d285c2924f122c36d492588da2472491c1fd0c992486347864c923f1cd438e491d84a600e248dc7410e5124662d3863c922f1cf439649158e7a244e34e8728833b066c0ce88d591aa001a488c3510ade1cc2487c73d0e51243639e872a921703a427f490980fe0a8a483c38b094524160cc82a09207111c32249018e7a23fe348872a91fb1d4400348e7800e05dc47348fb8a4e00b247cc34f062123de323864d045610ec01648f58d22191a479c16902cd23c63b888ef804a1d4c3b2474d8e9a001a476c41b0c9523ae03288e9800e239e012874d0fce1d8a471c8e30edd239633b802c91c71f9c3e448e18832237e2b484fa91bb0cf438e48db878612fa46cc41506f1235e18384fe91ab00c43a887e90ee1234e3b8803091a30dd432248cf85ae0322466c1ad0bd5232e41d82c11049) (q (ReplayFast.packedGroup 6 0xff25e6c3af076223525e5c37307a92f26185821d062108d611a815d03d12f1e097814a978b0d341844bc389fe140c08884390059239e0b788e697830c7c32e8700977f16ac13286da977b23bc5db4bbb8ada1aac3984bb9826202725dbc457024e234a5dac2a304760a925b0c1ad05b2077230fc61f002e0fe22a3c54712fd1e9643a816b8f4a0cfc1a08b6102d52c5e1648b1697671a3c2f34b2989221b6a3d2c1a10f331b7443b41a190ea0b240d08b17165221da0d0c877067a0cfc18a81a116511d4e4e387fc83430b2413181750c020a3402e849f0ea61b6c3cc87a50b5616940d04bb1891613b20d0c1a104ae070a5d7c157041607aa0adc15b02f518b617b862d0e392eb628289d097570f941b9839a974f2e9c4694ba98912018c59a47798ef2153a5d3cb410db52e961bb846507992e8e02e8b40974315742ac8038973f0e1c1ed4b5384c60c5c5a94b6f8f4601145b748db8992236a5cec3ad1737176436a84b28a37146c5ccc31d0e052e5e51a8af50ec52e5618d8700972719643804b9183820f725c7c4d115f52e362d881950bb52e2e1ba843707352e261d683da8927122c25143a5874a124a5c3c03d010d08c611881c4970b098c5c24b5b82be2d6a5c2c2c71389124e24984b29707031c064810702992e0624484b296ff2c744ac4b7d899e236a5abc2c700be2d5a5bdc465083d1e463c884fa96f300441ee4791826a14020a0c1410ed21e425bbc1b50bdd2dd60d782b096e7066456c4a8584c62a125b8c60912dd2566131828b05f20bdc02e812112b12a1618b8a8496df07ac17f405f84c60c5c02f4b6d83c6191a5b5c31b0e02083c17b4b6986820cfc4694285850a20925b3c65d0f5d2bc61348af096cb1c7c19f83410e061bfc2be8b2b063610b44784b63886a121a5b0c50d13a12d7e08e804501a92d762d285f70b892bd628c8af496b718c40f54b598f1603525abc28911dd2d5608c857e8c6718cc0f54b5380ca0a3a5a8c4d315f50a161428b4910d9255e2a58956969f152c4bf4b4d8dbe21ba5a5c6210ded05ae1648263063227443808b0b14822c74145843302d6017424e87630ece1d5436d87850eda16cc06a81eb05f92d2628a89d0965714fc5954285850a20925a3c5a71061016e3b788d3161a2cf425284a3071a0e143b1805b0ea12d16307896e96872cf4251475396821b6c2e2826f0ea52d062d585a90ea10a16436828510ed2cf6246848f0ea12cbe0b281fe95cb1d5408e878901a90a161428ae4961f122444c4ae5903e2b9436e88c695cb0b245728b0e850b1b745978b3d10362b6c3718b410e3e205416587eb0a6e14f44088093098e13041d184d1101e17fc1c583db0af2128c25486d5050a24aa5a0c2cb0fd60aec19b82b300ee024c4088b3f8a7a27fa59ecb2f0dba2cee16488749673158c01c499b89a2266a59bc3cb00712cd61c584a69667033427f4b318716180c25186d5125508ce119823d03850da61b486da87031dbc3b988d30ec62c341c08b2d0ea92cbe36e880d10ea2ca4572c26302ea18045848ae4965b123c02e84a4870312341c084a2876b0a8c54583b5010d2cae3e9857c96531b8c4374b278716171a592c5a711252c8e0318b21871612a258fc1f30c8d2c76131831700ca0a2a58dc637084e18f258cc01107c12c5e0ba8a40962b05d42e3495984722562589c46714852c462858ae0961f1b8c45a4b0d8a2e144c4774b0b85920a26131828896130a3424fc6d5093e1712583c5070916271a582c48d091e1d32581c51315e92c062458507120d2bfe24c875495fb198401287dc8c0b181443f43d987b215f257dc09309812be624b86da95ef065c0ca88d495eb11dc2be466f8cde1b22579c09305650a2618a817105112bc619e82a295df11b41e64aed8c0e1792575c341067e23c2068c0d111d11146276845109d52ba613186da88a312cc25a8451023a1b6c06982650eaa1e22228c5a50b56001a1dac7810ee5001e22883b5000e1f02573c6dd112d2b9613186db051a29042d485ab00ca017418a874d0ec62b8e2898ae1871a128a56fc48b09692b7640682c910492b6e56d82c30592208256dc8070582202256cc26905412b5e2b6856f00712b56230846b07f52b4e0fe8a6295a321243288844959f09341288166836306c42f74acd952e1912565c03708ce19343e281fe9593183c2f24ac788d60f524f4c5ad13d12b16560885095870cf441d4ac1956620ea55dcabb157f230c32888b4957b04d40754abb91862ad445a4ab9948a2ade32885c0956b169c2e04ab3867a1c7a4f1c85d108e09a419e82f6925b22d440f88bd13c6213a3f4c0330ae51f9e35a86bd0c891f9610c86468fc300a407544af8db6177425782a48f6b058c3da47d782ea24b23e8c84505b61ff23e2c645043e19323dac21b03111ebe0b989288f571cdc4f640258f6a0092003c7b5000d00c63e880308eb31f443ac47698fc21da23adc7e10eb51d5e3f087568eab1f943aa47a98fca1eaa3cac7e50f291e063f287808efb1f943be42738fd209ca3d0c7e90fad1e7e3f487c48ef71fa43d047778fd21dea3bac7e70f5d1db63f3879e84e71ea413940318eee00c23b4c775006100963b680248ecf1d9c012475b8ed20092003c75b000d1d663ac80068eaf1d5c00347558eaa001a558c5a7124d27062fa89c08bc3) (ReplayFast.packedGroup 6 0x289a674c13119d11b062ce86c10b35352e2d2874e9a93085c6364d47963e003a6a2c0df001d0f6e2ff838b07b5350e070830e9a8307d43234d3f8c4a0fea69ec67d106133263128cc89a7704ec69cc13309fd34de1aa8353007134d63b687629a67157c4894d318c4a1b4a697c2590d9d34b60c98c9e9a5720a44108d29891223f2693c5a70e9d025e04b800e9a4b00e44dd800e9a4704dc0294d218c9e11cc3644bcb9796347e0eb80189a3b0cfc4b64d1b8d921bc622e8b6285530cf413482a88113022400746ed8de21bb42cc4d198432097a68bc6f503bd34563068d089a27133c64e4d11834e0772687c09701ca014a686c5151961342e0da85e69a1304ec2f385e508d625a2683c5530071341628686fe9a0719f45044d018e3e1c6c275823f08aa1f8a55bc5a7156d33fe370882499fb106c1e64cfb871612242d285f50df7170437d84a299f30eb44bd4cf7979e0fec1b989aa99eb188426a83f299e7208c134882099e310e420f4cef90b605d44054ced8a0613ec08280ea99d7009c29a4ce980a203aa44dc5150a1a226a673c48d02de23aa672c3310a0613ec08284430a69338e0d482b099c305340a78107002e031a531c1fb14c5337e086833499bb0b6418881650371336e2d28c3699af0d4c66b4cd98d4e1ca266bc6a90e5533561df84be99a71a7401c4cd18abe1584667c69f00710fe61fc83fb087a0e7a666c74312b6132c2ad84c10e5212fc665c1371249332600b81de998f094401c4cc5813613024c6c269131930061638c00938b0b2c4e24ab984ea3312336c62b157114c632a866c8a5f14bc014853088a312442284c6f8dae31ba3bac3210ee9331638882848f5f17dc3d7400786d6001a565c46f159527be2d689ee96cf17dc5b34c778d3631da661c6a10bdd2d6e1078b5a965f09245974c9d88ca3272499c16312652ee60288bb8933f267c01c4cc187822b2262bc05118ad32fe42686dd109532f6134892e99770cf456c44758e0615fc10b8c2b08e932e61ba8398996f0d341584cb581260b4c15a4cb3801603aa658c7370dfd32be29f897e995b181c2f34cab82c6062a654c1fd0c8d2a0654084a2994f00341e649998d2e2662652c689123e08ec64f4a9b84c22a6a651c64f0b85027e04f8c229943145437f4bcb979e2f2c1fd4583886610b42c14c9f8b4a176a504c5a50bee282264ec377079d326e38f81230969326628f8702870f14741c384a2992f16e41c74c9582ca0c42649c41b09f5233630588cc992317fc4954935859627140318934991f0ae40e782b2991b03a41874c8b8ca2170a3bec77d00cd32260748500990f0fec5e583fc8f3b00c43ce819e990b20e44328a3310bd308e15a8c230565320e0fe864a864f0c94193802c99030d3c354873098ff159c07284fe95ff111c088802c892f125c57f4c7d8c1e0f0c2648c7b8bca12fc34d8ba098f309bc36d4a278a76289c251838d07162ec438f8b2b0afa047c11f8a6c98ef184463ac1ab0bcd0e2632d83888eeb0c6418f83470eea1d8a23acaf50afa15fc23a80f711e131ce43b8c718e6a21e2637c26d04d61d52636c0250fba197a4c6c33d11ba26341504c6b91222dcc42a4c69886e1072633c10301d524ce10d81fe91cf0e341c288e6881324cc1d7837188120dc20e1c5a518c6318411981c298cb12dc22b84b498c324a43d78c6083872bdc46981c3042223ba119c1970466176a631c17318c305b44744c5f8912129c0ba8c5d070a0a3414886d704ce2fb42e18755042e1d9a62ec16f04ca0a3262dc06314552f963528be498b31a843954b1980222c6460d83dc98af04c404f4c558c2225da515c6031455314e1d684910a7212ca628c5670981313e03b82b8989b01f42a289fe980b15546024b798bee0eb41c58b78989712145e74c498a221c0a2a4c5490e3d311e04d82b8988712446214a2b82ea28ac36b892a988b19f438e437f86fe16a42e24c438a8612d2620c75f002530fe2488539096930f62448a1e987714544fd4c3988321a4c3224b618c2a2d8261bc4890db530d604984cd098530ce24484b6986313ec617c46f0c8930b635385690e6130ae08c811b0e3d30a639886b50e59309e04984cd12c530961a687309847093c0dc4c2184ce1b6a60fc1b90571307615882b901260baa136c26d091e1b6a60dc44b08f52f6e1c58bdb0e9d306628a8702982f14142cc4c158a1a1c0a609c48b0a1a12922f6c1ab0bd9304634b8730981f07ec1884c0d88ae1762605c1fb0c993026129835e91f307ec47c4c078abe30163a287288753152c1d484b298070cd41854c0180c628aa5ffc69b0492179a5fec3450546049438f4bfb885e1bfa5fcc3090492080203dc34500f60a8a5fbc287093d2566542895896931cec5a447ad8b4e1b6a191c75b0f5a0c8a5fac0e70a06190c1884a8786822a1a5f9c48b09492fc639f872897df10a421589fa97db03f407c89f897d705bc59e4be986321c025f3c34315161c725f2c1fb0c8d16e62dc86fe8b7b16f42534be38d1e2d122dcc6db0b72128a5f0c6990bcd2f7e30081750b851e4e582879302f12f762d485ab0e992f6e36a84a697b301945ebc38d070a23a25eac48913f916260a8814b0b1204b43964a21825e0532336c177144119ae336866b00592f4e01480270cf12f462fe85dc93b70eb44ed4bcf8c42))) (q (q (ReplayFast.packedGroup 6 0x17c4734818b007139a619884fa9cc70404198833704a60d3c122850109f60c0c731870f0e6614dc733c71f10f1399646588749cc7394c1bd85370be21b3c39988f282030cc4722810106ba397e1988e451cbd3986310818a9cbf237c01c4e5d84c630da72dc7371cb321f44518a011119062e29b85531c6d040601983310732140408084fb1cb20d643f083ed048a094c01b8e531c9e0dec02785f10d9e183c31287330e8e382c2b984c3055633a4013810303160a64412828510b633bc2e24e5980661c94659c70f0dca29540818cb3073d04061988e5909f5013e02781009cb309141298e5306f61b3c2f883370e4a1ccc29b88f29caf280444c4e55916a222446488bd157e27023f0c39d0742002c3f04e5387d610f41d04e51887a1b3a199c02900560cca727c3e506e60e7271cc8b5106e207c45e8abf141d23ce479871f119123ce38f8aba8e43121c36743998e4200341cc88f30b9e393c01c80e7027613f452184131c71393e1278e4d83ee059a723c34f1c770d4401c48f387321c84006837b073e0cc41ce843d09f6183c09d8039048a0d3c0fb896911e52476181850091e70cdc641891d11e6391a1ccc3990c3638ea725c2530496191a724c81f118e20dc164881f117a24144274e3b801a0e7c19880291c7538967058e249c8f382c2f886cf0e6638962e28e2511690e660068399005210dc71dce3b1c8b04ec09984fc9c7700240758500820304040754e179c2e231c71d88c893d7226445e89eb1111390e4158737106d390646488c113d222ea4c2c263130938fe2d685da9c7b122442a47218b961c8271dc73b115538e630d83988e431c8401a8009001a0e7c01480eb0662140271bce271c2e1c7a71ac8c3119219b445a4e339c1638b2718c8af111e22b443f8e2f875a27ba716c5c50cda20c40ba88189c2f38b470b88c49c5b1cd439c88a89c3338646adcc711ab5386670c88c1188a22ea70cce191c4638ae33688729c5322fc62288b89c4f2aec4644e259c161c742e28e23915e19f44564e218e8a1662390c00d0e42387e310861907391c862e587209c13232470488aa8e4300341bd85f1073e0cc41ce802b087a183c31287209c37386c41b4d699ad222ea70ccc710e39384670888c88e43320c7058037066e140427d83070a6e154c2b4846f0e42059c0b481910dca387c70c85c51165387e2e288b48e43382c19b819304be385436786e50e66209470d8e1d0e4227a445747218e4219f450688189c3b205c50688ac9c37207c50688b49c331c7c39a8e178e6e229a70ac25f1c271d2c3674d69914622e44178d6911213846463881f116a2afc5ef8836946f22cc45d881d146e20d2707c8c9112e14f44544e0d914614f44484e0b948a22bc2d688ac9c1314542514e078a2a2282702c5a70b89380e13082a09c0309844824dff8dfe37f628a886c9bf7172c1cf4df9865600b26fbc02d08262b326fac6470cce2a5c6f9c3271a8537c609b8131062137be127835e9bdb04c402880a09bd722ec286889c867717cc64f433986720cec4694de9824a02b2340c1970d02176a6f3c093098d37961c589dd19cf24ac59684a919ce128a6f1c6cf0d92090410c861d04bd3786189870318e331c443a4ddf93f6128c245888a9a2305fc68849a1890a2682305c6a10e61034630585e6819f033c0684da9878636a26eec24f036d376e2ad8a289bb3022c1754dd7826a0c4454c821d040137563c280d2921b1a7c4864dd386aa00e25f8c55f17e137366df856f1b9937460d28c469aef1aac6bb42b7811e0ada4c7c697131d373e1e4800e9b9b36fc2b68038988f0d546234dcb879637261a4834b0071371e66385ea9b8b36ec2f74dc3879217ba6e0c2450d9d2476237813b123936fe04c84c69b7b18446654dbb8d321a6c01c4db98da21b24112825e9b6f1e543b34db5883607fa6d9c2d114c136c6168894698370f7460d83e09b5f0c4c14c4dad85a2338a055c2cd002202aa6d5c5e7036a267a6d4c6170bd1369e22f83cc9b4b0a6406081090299354e2ab8d529b471a545f7c25b0d992e7e5f78b9e95731ce455c4da1949e334c39544f18a1a13c26cfc6c70d7a08b26cec4ff09f603846cdc4130059366616d82d900312a561948a949b2f1fcc162c2c510752f1e2d18bc70b310bee17f82fb04de09c418e831b11d12bbe2f38aef0bd507e60fc80389b2b17bc2f386090799364e356872a8d8b1b142ce4d918c12267a6c7c32b065200b26c6c71d12ba1f8a6c5c6931b131a5401c4d878c8a192c1268d858d2600e22fdcd85102a17ec4564d858be6180440b4d83842e0c8a6c0cd8111661b744584d818dc61b7c4624d7f891a123c0ce4d7d86120c2c0fa8d7b81c200b26bcc60f0d3235de1e085e89aeb1a5c4cc85e5078225a26b9c5a50be61702501c2d71405322e2d38c8a9ae30b5c5794d6f8ad235b62b580389ad719444e04d698e7214f424485150f562a3c2bf89c716561c7c615823f0281359e28a8a3e9acb00b447d840f09f5332e15a85eb1996179a6b1c4691ac3140c49d84fb1abf0414674404d809a027254cc13b153131be637876683ff192c322824d03fd357612581fe9ab731cc4624bd183322f426acc46506ee10726abc52509fd355600684170401354e209802d0a4a354606d84fe9a9f18542f34d4d8d5a1cc2513c5070916) (ReplayFast.packedGroup 6 0x1c6c777867d1176224461d88a29ddf23044498c3b11491c9639288c09ddb1e944194eeb9cde21ca774c263125d3b9e42f89e910b93b96028800e93d7230c45e85ad13d53b8e431851510b138265878e08986310646184d4784d20b0c6a34ee183f2059a617c419185d3b7e20c855309f508162e582049dbb13fc2808569148527f644889fd0ffd07ae17e82f9046e07aa76dc56b013e30a276cc2e701813b5e1d68bd09dab20f44e488469da714544464ed19b6e05e273fc4a701f6128a560ce7f158222644278bd5100939fe73f88389d9f14544514ecd8c8a09343254ecb90b623744224ec982fa059a763c6a91d8707bc3234eb981ca003a739c73109f639a62348a429cb718941ce4e259c2e0a126ecc31905f9351e19e890499e707e4323420593560812506c00903fd08161028a0d06621e42677c791082600cc65984ff0272155c0298d471c2932ce06d80e51a8e00b2506cd8b1419307e15c82b11bb2003a4f6c87910d227b44364a4789f6396c2804a0d86621912496c8971176272444343e5948e33ca102c205135639a41988501026a0f943a38cb287cb08144d58e69073a0fb41cf83310a0200a455e860f00763894705862507ca027c1bd85f1183e24b473986e5141a20cc44a8a47186d283667782850e7220944508a0d102539ce67484c2925b22d443288c7117a207c427826903320b0c36d85c5091a24b464f82a102da1d4422c8338983f26ac1988501073e00a455e8009026a33a42618573006e307a72dc135009d2ade3728284840b38942f88eb9040a183c6ad837b1c4e14dc75f439b8cda396c38d42059c4a3ae476189ab013e0dec1cd80290056081429b85f11c4e356c479c8f3156e3af2102c5510aa6290c2ab85370be23b1c3148501157a00e4004825b035208146ad82550cf61c6c7394ec78a0233a401c8ec5836a0ae2761ceb91c4a0e741f683e507d618944d5839f06621404014802b19d204d42618573006e11bc70a4ec1894e122444788970cda224a75fc71b10e621bc33e866d11753af6431833d10992ade75d833d156e216a75dcebb10892ade55b885e9d7721245688ab49d7326ac7344cef90b633bc42f4b8b97160e6c22184fa9d5705d441a4e25813e3894614890d1add38961ce83ed07d63aac1f28ead1c493aae2aa87451d3f26ac2cc4e25898a17c443b837b1c4938de48680389c4b21cc3368d85911e381c4fd472598322292262c60f073904064378a3f10e5027e04f8619013e040422184718c420e820c5c24b048a08b204fc5cb013d03ae42282c11059027e755837501d604040c588fb013e0aae0fa864a813f062c075810111f614a429184430742189430783ef07da394c755837306ea0dec39283291d7217c423884c506be0034005834b029a1b9403982ab05d6027a238c337049609146e0822d0e6605a4712418b8202110c1d0860f01d63aac1ba83731ca63ae41f68505066e0dec2f8818b19ca140c29280e7060e0c0c01688ed1c1612fc23881691c4a3a7c2e288b088e3367c1168dc10d7211c401c418b81d63aac1ba83731ca63ae4080837b0276062c7258d8511a1062e09d83370be2062c71b80389d730d3c1a880390ad23ade34e84709c931874312839a8e4b04ec3924b25964a223a59cc84f106e098472444c596720d7c09b813b09892ce61a58b39097d3ad62b28ead124a1ca2759ceb110ed2a762b486a715393ac643a8eaf8e7621b2756c565097d3aae0808acb959626aa754c13700711c9e27987270c893a46005841b1d213a9e41b89c710093a96292802c9d47122444b4ea18cf617ba74fce9d0e6a27ec44c4e8f80c60b2c7474e9d93f6225a749c85500fe1fc2075c5cb01d52b2e30d89b681d703ac0808e9309e63a3409d89ab001a2b2c01c4e9b826e04cc74cc053001d3a5e18c88249d2b218c42688bb16e620726e0c2531b81398643b873710d939162f78e0a8e4b00d40998a430a0503ae08083311ca626ac00580eb1c8a140c392813b06ba094c12287070d9d39160808443074226ac7298331066e0dec2f88e451d2604ec74a8e6100713a563108e37848a094c01b813b1c6e15cc2c386ce9c6f14dc19b85f10aa238da749c10113560cc40058e9181d6140a722c00b01d6140c392c13b0e4a1c9c2b48dc1007103ae082813301d504062e58100873307d447a410187320404198864b060e14021ccc5cb07312a9e5538038873304041cc8e449d1f098c1454e45866239147468039159613ea746c2530c8904062e581009cef242c73b84fa9d1700e42338c889d13311442e8263063218b45f44e879182213445d8a3310393a1626384bf09a62ee2741c7351d03225c45d8a01110d321642e8c851015341e6838e16997310dc65c4c6b907e31ac4084e7f9c7a21544fe87f08557030c15580ca9cfb21cc73dcc4510e139e601b83569cef0dd40074d3d9a7a20ba73ac8971536200a739c8b51132222467c88bc99df208c6778e049ce30f140074e6f8cfa21c2736c3730799399e4608e5b8cfa22ea48ec3eb087a121a080c1010662396c27d891d0e4a1ccc29b83371ccd39ae50088949c3722d446185a71c35398e2808e5f81d2003a48ec91d0e1d396e7318e6b1cbe0cc4722833706f617c431086230c1a00e427d85630aa614dc3708a371c6a396c38f4e6b9cbe0cc4722833706f6)) (q (ReplayFast.packedGroup 6 0x166a12ac20506ea002c1bd8255052e14043c8843718ce1c3c2e586e50fc21ccc29b85f10e7a183c1ca43619d0610f214bc29706c10e464308e291dda206a1b0c3910aaa08141ba8565086e09540058501157a03c4014836106f617c42e583a10c1e18947058d8509fa38ac431881d1152225c74e817302da144c3b1874d04e230da1c8c37b040a09541ba8791086e14040058abd0b96009c1b985f107221844713839b0e9630c401b869b123a387a1cdc5370aa600e434d8b7711e50e4629b8ace84ab08141b98375013e14043c880e104aa172c729839b0e661c3c194802d0722131451087090c221c92384c709144321d443c873910d91c2629b85510d8f219c4348a0110e10e6e102837504aa1e4404f839b098b15a471b439b840a1314015837504aa172c72984370f220dcc006809f073618443638a210d3617bc12187090d9d28863848c308e4b1d1c71746c78e1e1ad45fc85ee898b172c1d0860f073510f673588b8873708141ba84370a6e21cc43c8e6f0e350e563128e1084ab095414bcd5b0aaa3aca12ac20506ea1404070843704aa15942aa87910ad200e42e5853706e6027c1bd869f14420e543078611003a17bc12481b51bda13f426e83090dd20a5c18980c317aa1c921cac5cb0a6e0dec2f88e0b1b0a05a41ca83911d0213f43368b12872b00b40f68259045a0c9c3744255840a0dd421b87910a0210f412a8607072a0c4c677439584aa183c30386b506e6003404f8309074200ac10082490bdd095636386b501c214dc04f837b0be20e5418285cb0dd20c9c1c8874b1e1a154401c8b1304aa38d40c9866d1c810e5604f837b0be20e547138309072a14dc1bd85f1098a0e443a5855116260e6c71ac8ad10fe37ee500888e898b14dc1bd84c500592c4e44188b71402224a2e7c6fd095113160f680390ac6154c777439586f6173c1ca8f0d005a00e40f68d9e887b08141ba84370a0203843c88373013e2c4c3088dfb098a0c9c192843d1c5f30c434d8e1f8d9e090c2f74e1d90760b0c4064cef9c5e21da618c03904be30c2262c30919de09042624cef801a33bc1004dfb8b961ba2677c039186208641844c8383da0c22618c46108de1b3a589c5cb0a6e08141ba8437159f0dec2f88e1b1c6913160f6824d1ca200b221bc79118623b3401c43eb8e82293a102ce1f04090e76485800e840b08141ce8dfb07d6392421b8b8a87d737ec04f8205073a2b3c64185cb098a18a41f58b129907320c27c8eda96272e2c21b8d8f19de2c4c0074cef971613e418881f503f6190c016810d001e33bc7454dfb873a081404f8a6b073a081404f8e63086e35f25c5c501060a192a589c56b01d223e47454acf873a08146ce81f509fe039c27d8419013e0c244858227001e2b4c567803888471a44398439d840a108c2e58e7717161ccc6fd8b130f2238743878329073a394c31281911b4a00dc237825f0d9d38765c58edd1ab52e2e2e58e5b1715386e775871a9c3319f44394b8b971614dc2628edd0b96108c1bd85f11c23386c6bdce0b0e363c1469e85c51c3a05d433e88189717131476e82051cee172c7058423013e0dec2f88b8b1af618940f883090652089c7088f131c32064c7834f139c163c147168eab0b8938667058e111c321c642ed8e1d105d3c46244892e83a7069415881d302cd3b761028edd01ce39dc2e58423013e3c442b48e371dba03846b781f706120cd4015839e9e23027c7394e77840a39dc5898e629e1f24d44004f0d8a6e158c2a98eef1c1135ee27d84ff086e35ea6fdc4fb086e37ea262c60709893c2e235846f0bdd3c1e0f881669d573aac40e4f019426219a76dc1fd062138be3808c8990de194443944239596108c1f685cb0739296646488bb112e230471788868847172c1ce86210b960e7430785cb040a1b9404f8f0119120dec2f88423001e320c52c8e171db613ec3c885370ac600e40fb83090626389c782839b0e493c16711871a9db71b941bd8c89001e320c70b8e2709f614dc7774ebb8cfa1eaa6d2c0391c9a2b3c12186ce9b0f00e40d78e4c94b3172c04f82051e0217c41bd86e51912108c1ce800f1906382c1f78e4f11be3b6c756803903ee0c2427d8d8502d229626c2c5c509f9296675984fd0a6e0c4c01c8e4d035e028414b82931b4a29645eac9e5109a225c5ea880294b33acc39244fd9b0a22ca211c5cb040a1b94729839d1e020dec2f88d4709fa18947108d870846382c64481690b8a3c12211c37b040a3c0437285cb073e108c27e839d0c4a394c6c38e2109fa351c64485f11ab63c1471384fb0aa6003c01c8e4d035e3c1c2448e0b10ea3c1c73f89571d0e19b42e08ebb116e197452c8f09994a23c2783c8911022224c681883e9e0b356c70588ad102a22d4007888f115e3b0471181530e3630dc2a680410d022f344f744fd81ce155c27e4e4d9c9a00e2710c5551c413c0e3488df69e03172c19847e9806e1fa277fc1b5056108161028eff0c420e7277fc61904093bf676988969d9f3b3c45d4a918e862a4277dc3a313dd3be64fd88689def21f444688a31426229277ac7031de73a5c4284ef1811e00e26a3c55109f51f3e46188bd103e222442788990b5a3b5a3d8c85f1032351c424454f8cfa16b44f789e90e3608ec22b81270ed21f3c3d8854f068e259c40787a5104d39ae73588849ddf) (ReplayFast.packedGroup 6 0x2fe627c8bf586f2003a5eac5550aca15a41e98537179203a427c8379001e07c40b3830903260c4c58988710b5a17745c5cb8b1d6621a438183ad1757145443e48df9d16242a400c0391002237a5c9c61d03d21b9c5c98a6315562eac19b834d104a3994438880d1c0220ea5e8c56912252eae18584f518512e4e27e85550e8a30a43948a4f06a2334a5c5c887075a225a5aac70311762074443884d0b5a2f420f4c6e303d11646074859112152ce661387f2959f13fc27d80e1081e00b2565c0e912162f24185850314c6044421c853495872f24517cbc306150fc62cf83f10b3907a630e861b03d230e448e8a2f007222f44448ac30a6e159c72b4ac38dce30e448e803901ce2b0c5fa84ff06162f240888df695870cdc1a58b38945f28bc0f4861b0c3a14dc48e8ac303ea2b2c2ab856715323a041898e17123a30e4381871b0a0a19ec5c58413090e3852565cc39123a00e2561c6470c9619ec27c8ac302760c42561c5371a0e1c6a560c111061d28be3738d5b03d2247461c861b0c3a17c45178039022a039c27f85030a0a104c20d8ac1117620744438835112e3a741d689f9091230cc596837d00aa24b41d4807715ee014c70785df001e354c33d8b1e958314140738703062635f4187833703ea1c7c4348a630a7a21b253ecd9d14c714847524a2f8c3611d461c891d0072039c2818c9d097e131c04884e2923b392c1b04475987211d419b8e4b0e3a00e433d81370c8a1eae64e84c688eb0d8401c80e717ea355c5e48df686c31a5453141e990f21b9c23a81e90a6e186c1b087ab0e361c7c58988bb110220bc448823f0d0612244ff83870246247428f88f113d70c7c5c9491d93f21c0c032831f11e11eae3d5871a88eb186c0f485370aa2385c373847491e70c7c38144758e361c7c11f8d3d08ea19f445d88a30eca3b3c5aa44758e3e1c6c11f88c11106229428a84751941161e20a803889fb00ac67541e98be2186c27e81e90dce21e470b88f314b235a443485870e321eae33e8b128b0f1eac77b41e989fa186c2f8858709f60ffc70b82ed10f239f44388e1b0e32049c43985ad10ce27bc4f4863d0c6a0eac11d815d041e07a401887a28b0f13f430d861d0be21b9c43c874b1c2e161c48e83371cf92476555830b0612041429a802b087e378c126820114ea30722c3ce17155614147438e7d1c3621cc37f833710e21c6409385ad10ce161c32b89e907560e9c11d84e50612078c31e84050f9f1d743e345918a0610e4193830b061e092c10044fd9ab613f22a7c54f188913f627e861b0c3a164437388f3066e1f3a479ce7d10f11f3e47985f10f9e27ac0c9891c91e717c473e88f3123a064c43889e911262c4c38c809e923b0ac415c82eb016e02cc14b48f39cfa386c438871904aa3c0443945918dce13f427f80e70c36351c64e890b0c3a17c426384bf00ee1334175809d0b9a16440c982b1060e0d240b388d18072200620a800e8b23164445c88c713d222fa2c8c801103e222441b859110092006400883113d220ba400c8d113d2220c40c85911001234640b88810ffe164603180aa8b1f089c19a44fd9ab621dc2f880730c3a186c2908525005a13f4434858f07460f441e9800d006e21cc0dc859111a20ae403b8c328b1f14143818873062616442c748d190e61f3c7378f0110e1163e5e480e909ee0de418481f1001d13f6373861b0a421494016850509fa3274439858f0b230cdc73d88788b1f161453e87028b0f27bc43845858a0603a40f881ed001e0f141f644fd8a421494016861d00e612fc26385910b1e133427e81371b820d7c01c8099055e173478388d9001d13f61758505179203a427b8bb905620de400789d314e90fb601c80e70a05081625f84cd145d01ce10280730a0a0dec77c4073840a110c2e5807307420fb45d584be88e32b0c43c43ef803a3b6212ac8111122224c41f81991c7d07fe4fd8892813f38fc2ef83ad110501ce0398205088618642384073840a027c29181ff144201cc0ff8205013e110c2f885cb0742183c312853706f621e43728d7a83ff081404f852311f615a42b5873d123a00e434f8d2e813f0814221809f00e614dc1bd85f103fe159470b85cb0742389c3078ebe83ff0814221809f00e614141bd85f10b960e843078e9d1c5613f204fc555040a110c292802d0b0a161c479807306f617c412c86cf0cf6172c6ad85550a6e1c6c713407384aa0034005820509e614dc221809f06f623444768c2f1d9a19ec4798abd007215ac09c812f159607fc013853503fe009c34786e30dca0e840398a2107da0fbc31280c303720ae45604acb8ad614dc0fa88fb1c2e1c6c704425595960816102825506ea13ea55ec5630ace00e2479c5530aae00e23f0c81d11663004401472584920ac2262c515108510de28a88a484ab08141ba843704aa188430c800b09891b161428862898b0e840148abd0a0110de12a86dd040a09541ba87910d8a131421b87099cc221e221bc2550c1a188430c820506ea10dc3c886c50c460dec2f886e11caa14dc78946c58ad20fac01c44c584aa1b7410283750aae154c01c8ecd0aa2095430686230c4218641bd85f10a6e1b847058a37098a1b64716887f111e272445644c59c1638b421ecc37111d0e6e437886910e233ec43343959c321c6a12ac20506ea095427d42978d8a)))) (q (q (ReplayFast.packedGroup 6 0x1c6409385d908ae1a061ee87788ca70044437454f8cca12e40fa832911da32340078a6b18722474187854b826600e225cc8fb1b39042633285230e8e121438783f10b32042426b84ff0252052a258c51d13f610c437f44ad8642326223dc7bf05dd113601288ef0f9a234c23c8c2b0b010fa610d8caa868f27fc61b84890246011c259829f00622f343d9826f068d0f7e6868515146a2d946c187028343068443943dd8a9a234c1d588ee80b7150402d41c5920a066413581c48757147c5f6870285df00140ca83b30bb909ce1c6865b0b8107162ee82a7096204940e241a190e2068400886290be219f413982ef0e361b9440e838f991619b451f89e513de32946228213085e03f45de42ef94de382c1eb89e913de311433e812708ae06640cb80310ee61ecc3df834706da0bbc36d436d88ae12b41b683b285df09c417a8af706d62462139c1a10dca004440a81a10c5217c4272827507ae22cc33e8e0b0e3627bc3408a33171a311422b8bb7024e1edc59e87730db61efc1c78273179a0bbc60c8778871f22cc0018041076612ac4fc8ec10a3a0e3a0d0c1a110e508ce0ba82c90b8a0e141198b8d0bb2176c38d871d08ae049c5db8af7167a30820d0c1a110e10e4626b8317825203fc0a54289890a13242cc425793de115c4f4853113ba3114093823b177a00c44698b1d00ca1ecc62e8347167a281a0d0c0110be227a4622867d0e3627bc70584e510de209440685310476115c3d28bdf02ea0682118c2350c7907a65318598838b016c3bc41a1976e1714329877b0f3e0d8c11a84051231050e241802c823b155c27f40118dc6004208dcb331309022e045800e815f131c1f484c080bf0414281405786322fa43278056802321e437380108087037c27f401183d2010c331861d002223146ad805e81571d743e6839080bf20cc43082630632206c3d2805785ee1c740f18a2c802307a40218663187218ac30d861d0be202ac70b88250e721cd445d8863103a221c13182c90512046c0088897075a015c33d87150e261a1c323892d09720e940f186d5092a0bfc2ee811d15ed015e1d68b9b171a259c53285df0e2e15342a585af032e00c45b78af680230b24144888711761544613880300be004433d86870d1219140d0841b193a04546df88188023004425582c909ca015c39180af015a1de41d5844d07bd02b609280ac815f08bc0cb80390bbe026c1d1894280af0b245c6805f00220a2419f834103420eac1ee83df0bb210a42d78b570ece1d543c78057028602ba0d0c01105921d74018876f0f9a1e9c3c6847b04ae050c1d381c5134e015c57b411b909a3af448240ab89ca046c42881a1046222ec40b882f063227443d282c901561c72118c29b09ca08c440e880f100e204418c89d104c62d3c18b867b0c8e078c3d882fd0e322da407a8a5b0f0e2d7a18bc3ad0e3a259c2ef833f068216c43ce4231846219ec34386890c8e078c2a7871f104a098c16482890f620bdc17f8887112e0c5c09083ad173e23c23d8c31904c60bda2a7c7190f4a209c500882884631c743d28824834313943d8867b0c8e078c0d088bb105e0c644f141a18f622b6c34381a1103a201c4048319067a2dfc55941a195b60f940d0890505ee208418c8e9483430cf42a7411b89ca12ac08d88bb10c6207444388350d8a068416485771d2a309c40180110e3a1c7c4ae86890ef230ac6f4411b823608c4417885d0632098c7128c27138a1ffa118c11b095613941188e250aee154461387eb100219ec322841b193a36fc263809b103333cc00747eb900e1fac18c8e8e90031c743d28827067e0d043d287ed0022200438d42318536214c41182310cf61a2432386450836327440c85370aa21c7c42c8ee30afe2bd438181190ee920666df84c7001e026c0fc42319046202c16488530e361c741188ee31de908c609384ab09ca15dc61387f1002208c4400c7790fa60eac1ef4231832e08c208dc80102362172400cadb1c4a15443d8867b0c8a327425f84c7099a01dc5dc8af109fe2eb441047b18e3a2374404854f8f4a208208dc3e515b612ac4058839033224145fe82a5068601dc53f867b0d0e19143b4841b193a1e0c2618943098e33cc2a8800f09c600ec0518086815b046c056447b80220e461ee83df085211ea021c6e700850bc618d831d05e22c6c575404383d2187430d85f11ab6010c45e88c710ca2324461881f106e098c18c82c9051624bc24e89d08087139402188bb11821b1474385770536153a021c39109ca1ec414d8043104620c44178e250aee153a021c7b1053613940218e2513a215dc40088d70a9e206246bc3190f4a0b2448f80ab8e3e25744ac404390a62174405885f1dce19f474489ef0e36284c1d18457074e14dc093885515ee099c263892f00ee024c02180ab0fe11ec664287b1106220bc4108a33100d1ec63d88801902e200445b47b18f6219f474488dd0f4a2022400c7a51d11172610f830883d317240f445cd9756221a0ddc61b0c3a07a45c985cd0dce2e2c1a7834d06a206ec46f8039100215a446b8166971701cc2f88c290ad215ac5ea8b8b007239340fb8a750622038419a4b8b8ad215941e98c1d062615542b28537066a0384188820104922e2c15c8c3180ee30be4ff8868971714dc5aacb1310e23acc5c58b5517023bf260ec30b01d2) (q (ReplayFast.packedGroup 6 0x15c13a834784c605bc24086db160a10cc3ea866080af221c45d85a519221ebc10a838b10c618ac2728057115214fc2a081cf15c639fc57e41cf8db2123c3c9815502ae327c38c868905fe0bdc3b480f316b1015e44388bb0b4a324410a862b09ca15dc1a38681005a10cc0788afc8087113408a81d90a6e007c31281bf0be2073c021857b0a0a3b8c516851509ca228c3cb826317821c4c02b457b8e061bfc10b857a808707640398537068e298c01680430a6e283400741cf822a113429b801f0d6a073c4f18a2d89fe13ec06f8d9a93c714dc31281d9001e30e41e789e3141b35444f6cc390f651e5e451887d001e169438a838b02a61d3c495865d02f21e4c3cb89a79cfe1daa321c8531dc621744e089a70e05073e00f8625089a045435a827503b214dc2f88505039e1c0c37f82170cb6269c18e886d0a7e15045068413193a13dc016810f00a6190c7848e0c8c87023427184be83b300346da41cf889a1414381801f0c4a045435a83130a6e003c0bf8c39079e278c0148105021e0a6428181cf03b2190c0b349e3987200b42098df70c9619ec0fc850319d2250c4f649a78cb6214c4acc38b09521f6607c8d828d6b01cc29b834714c600b4021853714c6324c0398347005a18943ec800f12b21ad435b85990b3e052427049599872324c039834719e632cc6ab47d994c6324c6a38edf1aa6003c3d9c0390d2a33ca08ac011022a21ba2bdc7030dfe196c3d9853f0a8215ec4e8831d1e1220ba3d9c85913a220aa2bdc8230af6217208ac027089a14dc00f8625022a13f43d98e0f09fe13ec67487aa8f6713f4649801f04ba00ac31287d909fe13ec07284191b161eca3ecc7d91dc6003c0f98b1f1d9219ec0d28a5c8fb337840be4115822a1f6400f417d801e05f40f9822c8fb314dc64985f10fb2003c0f98b1f1d9219ec0c98c9f10e11f6627f8edf01ca00e46c58ec2822b0824226862b003e18940df85f10a0a045446b84819176221c41a85a507163244251816f091e12343aa8b0515021f643af84a90cc2018c240490580260f8246bc5051de9045627285f1003e06fc312844d041215dc13a8681030a09746f0822d03de30e408a46819176221c43185a5071632444fd84a30db21e4c0aa8157193e1c6422d868905fe04843bc4115807204544388ca50dfe196c340871312b9230e0728c390071113629b8011003e1894226864f0cd21e3c40cc7af11651e3e327878e8f5f22ec6a58886889b0044226886e8af72a3c784444d8be2007c3128537089a15ec6ce85370f921ebc0fe81fb103214d42098e5f0a05206608780e10a061064400c00f0fd72b2c69180388f5f1fac3d785348fd7038456047c9883630e448e83ec8f7f00a46fb47b781c2140a321c4190c861ece2438e128f5f104c32547179be600b22bdc4fd0656324c485857b110222ec767882f0716128c3818bf7095115ee0fa800f163e3b2433d8d2c889b21c429b801f14fa14dc0fa825d11da1134485800f02fa2c7c0b3867b0677064c19d444d83ea23b4282844d10ed1206009842d07c111364e9822d191a05f4007434789061c5a195c32504ba07d40c2822c85df038427f429d81d22b2c4a783110ace07a60fd80388343099c47541738d0e0ec42ec401f803e21d202dc29d0db5007e438801f00220684314805b10de1994039834707ae17c40f481731026169438d897f0e3e1a2419b82ef0a26145c372844d050a0824405802d065635f20b9c1e90be20f5c38d868902e50d1e33284130902149c224417392fe169443682ef0a26145c372844d0f5e05cc10b8b5d09422b74148882485df15fc2be8c2b0ede1f2423c838d085a1702119cd7d152a37e20f4c6650a461d1c24281090e1e155c2a98d890d9e191c120822304bd016e008886f00b62032054c97f15d61c7a02dc05b003e004431483d70be202a20e1c859032f2bac056c51f173102a62d2871b0d121a1c38f834710ee21b438a82ef07bd016e00f85f100b615440cb85a512fe02a438f405b80220684314801f0be2065c2d2897f0e3e21dc02d80a9868e21a202dc71f066e25fc2f884850f4e0f5c25581e905de2b143c68824803f00440d086290a6e194c0568109003e153c55b885c803f14dc084801f0a9e2adc405401f803e0b243728824803f17c40cb85a50a6e04241eb805b003e008c10487af02e608445ae81c7070a08cc29f854103861dbc247875f002a0164252857b0db6011c05442338dca0a1425c885880b717c42d28537021219941eb805b0dca0a144158859046612e433d8d40815b02b443847a78cce01cc38b40ad815a20320f4c4850992258c04d8d8b0f4e19a435e81e8815b02b432980110c5221dc5b385f107ae016c43647a7897e130423dc3bf0776026440c405b832e169429e853f0a82016c23d87728f1f1bfc2828d9c815b00443148653034202b443b4197832e1a2464f478d864e35f21eec4330b8102b638a85f1194a2d9c2bb84e50e261c744ae867b07ba1a0405682c3059a21a40e2cb39107502b65b385f10b4a13940e280ad10d107060fa802c815b04542d28537099220ec61384bf12c61fcc1d183bf077602642ee800f015a33cc0e08ca28e2f199c209852108911c5632d8bfb1ae50bbe2d2827316ce05d425685c511de1d8c3b383850f7a0bbc5828c210ea91c4e2d28273194a) (ReplayFast.packedGroup 6 0x8cc2a885530aae1c7c01c8ac5071e0cdc0d48c4e871f0e3c52d886884671c6c38f867b066e08cc54a87be87bf19943a3832b0473363c3874179814e004c00f801110de21c42f88625047205e41dbc62b0dca1c7c4bf85a50df221445b487770f420edc1f08866876f21f4415828707160552010c7770f420082053c0a710e9055636d8beb0b89029e0088013003e21bc2f8862502aa14dc05382391c19029e29b82390be21894053434790aa098c414428790b2098c41540a78b4a18ac37c80a710ce1c742ec8c9f19f21b9411d8829111a32445db81770eee1e841ef42398cca148c3a3832b0e1e30e427f8103005a087447b86b70d2a167c094803882ab14dc255815511020e2c1a388a30a7e08e436a85a9094e128c2bc83db076e1b943de8ba3105d08e62a0853f071614dc2a7885d0cca32443a7821504721c743728b69105e2c340b78b42847314dc315867b0e3236341178239050e324c27f84fb082610646598038850f141425184a90db20bdc143844d8dca20ba0aac5370b4a12ac272834710ce029c38e85d9193e049c11d84570ef20e2c648874f02aa08544698b3d161a128a053c8670b4a18ac37c845b0d1221b42a08c910e9e08543b4875d11a62c3405343e18b4a32443a7821507bf2c3401040a78efe1f74010c5a5071632443a784a3095219842478b3d004211dc2c1816f07c2029c03341798cca1f2425c832904ba05e21a3c6650a461d1c76f870f192613fc1e78103098e11d467440a994de220a009c0a90026007c31280110be20d1a1cac65d0b86084c38043479e0a065c70583951102270c45b41c3947e22da0cbce670e3502a643a862b0026004400f8625037e17c40e1844f089a02a443f88b310b620b418c8263138a1ff44e88ab31402381c4228c27111d02a6315844f0b4a02a444387af10c620d46488215068d02a605485a512fe0e2c64887150e9e1c7c32e83df032e208a054c853104e1c5402184ad0151113e44088ad117620bc5e084ad0e361c7c11f83870ec61f7c3458459089e0f6a1c3c3890daa0e1a226c625089a21fc459871b0e3e19ec19b8ad31402223c14e800f08361f14322864d03f62af43c7444d8c5618940df85f10b4a113444387af106a0e2c648817702de120421986610faa1f6c58289a6889b189443387150b4a0e2c648874f042a20941efc4ad02de1d8c58286db05e309fc25341c390ee0044437887105e209d4009844d12fe173438f87150b4a1d3c32e83df0385173622682f100260cac2e6802d01e225fc38f85a50e2a1d3c32e8aeb10a11736104897f0e3e214438a8196889b007c1c7c62510cd0cae24187a685e3004c00f817d0e361c7c33d83370f7e1e3212bc38b0cd9004e00988748463327c105c23b0e39067e1c58ce682fb19a4195417983ea32340be405793d227bc622823b08ae2edc1d381270ee61dec3cf879b13b205740cf833d046a195410585c2808719745ca401380860044705801f0c4a17c42728013115a388c43f88af116627a44f78a13188a08ec22b83a7024e2edc3bc877b0f3e145468687030cb2195c17884050461004e02180111c16007c31285f10026193c37e87ae802700440218e0b003e18942f884e504ae015c00988bb1182221c43187af13d227bc6228c910716277432a86808027382c0df80131c1609cc13a838f0c8605e429f85410a36359c68688b70cba3c221c7c2751c1606fc2bb838f1916279451f82130b990e3e2bb8e0b110632443a782150e25015e02180111c16007c31281bf0be2015c45d88c1110e1ebc4f489ef188a32441c589dd0caa1f2a02bc0570027194c2268515110620c43a78bc10025015e13982ed04ea015c0bc8d670a2a3434441870307161f642e7417991460e3c452405784ea0bb402b851f02f21136328874f071e22020bcc2730a6e298c485888319221d3c10a87670f2a05e40a98acf001d095e705820904ba113412b88bb1182221c4318c91071627744f489ef188a1a0611d815508ae2ef43cb8b6884af082470584e504ae1ad43c988a30d02229235ac2090e260a0628a810084af082470581bf09ca15dc46886b50ca6004c2e18be90e020a0442f825710b923462bb820909ca1c4e13a8e0b037e04042e6c5cd0dfb1d3c440838f1105173628f82730ca21bf445b888310be1d8c3b38713194a24ac3b68795175e05e413782f6889b082470585370b9a15dc27e844d0f2622ec460888713d227bc62289dd12560e2c3e5c23b02aa2ef45db8797967a39fa3c9c5150ca511364858325030a08b40f881ed0899173627285cd1176230452c84ab13d227bc622823b08ae049c3bc45cd8412382c0df84e50b9a194c35a80130e02170c2e0827b09361b6a009c6510cb61bf4441838b0a3e24d447787610f96004c60d46b5905e20c4340c7131889194e51f8703110620c4495838b050e12a22e6c2ed0a6e0c940c2822d03e207b402b85051216113627f84fb01ce234202bc275147e1bfc38188830cb62562021c5370022010c32786bd0d7e19a454b8057116615ec68688a080af010c3338a970cd21afc35e864f089a004400f8625037e17c429b83a10af6015c3d786ff17d23b8a02bc0570dfe173428a8d4b114515ee531859f022b03fc27f40438ca60454039844d0c56007c31281bf0be2010c45d888710c6169464887af042a))) (q (q (ReplayFast.packedGroup 6 0x7560808e07086e359c43640af815e1eaa0c5c01103161af40ea8a9701c223e414ac6911ade1ca20eac18b0cca193c0ea887710a23a5c38041e986322c5a0ecc8fb0a4e0974390418b80221a440f4818b0c4a0a541cc85690ad600e412d86cf065a121c0f781d887331a44394429580221a440f485550e5107a600881d50e7a1ba20c6c34f076d062e0ea80110d22062c0c681e911f624043238d3b13da35720f4c1d50dd106360ea818b00223c0c0708011031a15ac2b4869103d2191a0fccbd11c8e1caa0ecc0291e0506360088c29129a391a0c5c0110d22009c0c5873d17a21ca4395856b031a13cc387821d11ed06367468038831700440ec8691163e063419781f917a21ca4395856b031600e20fcc01107c213f40ec832f0d222c7c0c68d9f03de35bc6148d39154d07661cc801083ab004437284090d22076435e854f0cce19a454b86bf0c9e0a5431284dd08ea07e440c870106260754006817f07a22a7439587290ad625a477041d587ea153c434872b0e52357429b856b13fe01dc0ea814f022613e432641d585ba075406343f580da113c52341f98cd21af4348872b0e522f442b584f30c9a07e46ae41d583aa0a6214ac5f100221b94204869103b21af42a786670cd22a5c35f864f0c5212cc25c8517001a0e7c43b870106260a5400c84df07e90a56037829508ad15ee395857997a234da22bc29905760b4c22b872a852b05a4655864d052a1ca429b84f910ee044c09f85790afe21b22bcce07125221c228bc54f0a2e006426f8579073e0fd61fa88e107a9145e28b8579883619346ae872a8a9f1594394451780de003c06f805309fe01dc0468537185d12e637285050dfe21da259c667152e11d6070878d11f20ede1a882e997a200e20ecc2e900221a441db84750052009c0ec84b3001e01b46a2800f09fe014c29b8565186112ce4f6856b196613fa23ac2e900223c0c3488b1f18721914763841b001e230c01c856b09fd0ede17480110d220edc014802701c21e3438b88f906a219140fe88df089f106c00743b780221a4478181f51be90ba6372840909fa141400882e90c52113c27183b703b230e41e78ead10d227ec433838b10dd113e27e82dd076e0764227810f0222042c14c817f03aa032c06084dd089b023400742e9881213f400886910c4a113423a810f022230e43238645195613cc14c82e9090334dc614447589fa3c0c008444d8c4a102427e80110d22113432386451e0632ac279810f02220a6461482bb05a6115e19b8871107621445b9880c876f113c0148105021e04441db81091afa1c9c61c87c91001113e27e8f02889b102427e80110d22247461c864509e613dc71d8a2e881300441f0c69118090f7e2d2892911ce17021dbc1fd1a850e9e36c84a4871f135c16e806f02922a321b6c0551b5d015e495817700ad00460088878865b1b3c5b186488657169436d8b6704e635cc138832b070a1c1418e8c608657169436d826f04e209cc28f87630f860cac3a6866d08110cae1c2849b060b1b6c138826f0e990bbe0f881831b3d074e0fa830e839f09043674011802221d20d0ca0f1171055633e86348213350c070802184960c2a00fc5050e09004e47e884a8023004c51081090aa200843728537003e00442f8886f10e2209443485a50912068443986c70c4a12cc56e880d075e1b6c5df89dd02a906862d286e5104a0f7c574885082ab14c40d08c5e8213004c51080210dca007c00880130e6621bc4388109039e21cc195862902aa074c387832d02062f0a0e9c6bf0af623920aac5a50dca20942f8890b05de05544728d65090613fc27d870f001e039c18283030816074c6d2883b1cca05a413080a6865720942f88625090a2b7440685990992135c43487f300c6277462f41cf8656199401681cf0e1d042643887330be2009c33b870f065213fc27d8ce9021221cc33e836d10ce32742638a1310d10db624283f10b3204a426b814a821319dc3878329004e13fc674821d1926042461c8647079e1adc34a84c70b3e166401c814709c1073e08184fe82f3362c323415585de00b2054c1750592029e58486da803f004c00f80219ab6004a00fc5231441004e43a8011014e004c00f80210a6e3c1431285f11c1621c429b80a90df229bc5898c910e9e154410a88a50dca2c0c0bc8830815302a4440402180220084437405784c605bc0cf89e10db5008643880130be2004400f8625014e008402b80a914de382c37c838b19221d3c589864f042a1b9427d8831193a05544528b0302f319840cf87db0a2e1daa0aac7470e1e12fc18984cd1e1d015e008801f014e382c2f881bf0c4a219c272805710e5008670581bf09ca141447d852304120db443786f9037e13941c7815514de1c7c4bf8883114a217c0108b6882ab05e41c58c910946015c36c88a510be055429f854104ea073a1b6ce0b05da0db44568e2310fe22bc450871d1c7e1764537853f04760e9c5db877b0f3e08d44ec436d871e0db45378883114a2c0c0cf86e510610e3e44088b713ba067c226436d82f20e2c25186d90dca055402bc67d00ad05561c584a9114a20c40cf806302aa11dc119c761120905e6441887d188a27bc4f4853d0a7e15044ee823b0eba1dbc3b187c107660db41c28e7e814f21d40538013003e00440bc886f10e2189411985f1076e) (ReplayFast.packedGroup 6 0x67c45a85a510ca188411683b7161e1b845748836845b004c30c80a91312067c45a862111120e2c46488650c46207c4558515045a20dc1318319180228144fd8805057a22645a8884e833f004c30c819f1166169400986190c42218c311822d106a120413184890fc2225c269825689032ba441a419f8026186443780130c42067c1db885110d212242d283d086732de43f9425582c2003a0cfc01301522624311862104aa067c39b881310fa216467d888d0dc2095c721828709a60c6450282c70ff5067e0cf825484af0ce4260419f802602a44c486230c4217c4370828510163b8c411885316ce1694139819e84ab004c30c80a91312188c42d88a10e6e0a14116c6e1002502a6009822d0152188c38482550dc21b1212ac0130c3202a438481d4845b004c30c86210be208b40098619015218842f883b704aa225c464888711660eb4733897a84ab219c12a825710e510261c58e3287a30cac36d43b78996258c19cc4bf193a1a02195c26319fd095671888b4815f220c33e88888153004c3a087290d3e2f44057872d1ba6186433d8e0b0c4618842f880a9065608b670588b70af622ea054c67b04a9004e00980570e660e64008401380ae1ccc00980a90c36382c00880af07a221a4103c6e5040d02a600980a90dc618a2054c6250151076648a80388153004402b83d110e2004402b8733015e21a400880570e66004c054861d1c1617c4204822d03b219ec195c96710cd0b0e44b873b111905b6426873b1085004e008805700260f442408733015e17c4272868b0c36382c0b6885d112234a4423416d8b12382c1db8e0b06562154408883f111e09a436d826d0cda322c1b38255058605b43a8867f06710cae4288e0b1a522b44422880909120caa2c4c863112e22ec460884d0b122072345c87110e6004402b83d109021ccc05785ad0d16215440588531dae20e2345c05700220f4439980af10d212e641d85ad1a510f4639983d08903004c30e8e0b0c4a004402b868b090212e4431468b8c3a382c3128733015e17c44608893110622bc244838b0df5120630e8e0b0022015c39980af09020f440dd44818c3a382c312801100ae1ccc2f883d1090215ee45689c311011206009861d1c1618942408ad1108a1d3c41e448180ae1ccc00880af0c4a18741348f1110f6272c4474013917e004402b8733015e225445c85ad10c212242bd869d0902004a2bdc57b197a212a340c4fb1abe140a33bc82514161fca330cc3710d1195601a8e788ca7169443843dd885e0f72321c46d08d22fd231aca631aa613ea2e7c46d1ac5014602889f30a0610e427f45cd825a04dc06444b38826240a0ddc863112e34a4426411b912e273c41a405790ea015c30e861b0022046c37185cd0a6e15a42b585650aaa12cc2e781bb0ce203840c58039069e0c2c1898b54896712cc01c45cf8dc6173a2e6c057023600442e685cf03761ac439445cf8d7a06ea2e6c6910cc632043e48647187207f401c847586a22b2c007411b80ae1b8c008811b0aaa015c30d85650a6e3a04373886710d23bd45008ece8237015c3718011023630a20ccc5151de9046e02b861d002217c408d80af073211d445d88631182207444b83d10b5a066442645898b5a066223ac0110236015c37384748b0710e428142c398d62044161883e88eb11d446b84fe8237046c43b454f8dce20d208dc01100ae1d1419b86e7104a3bd4282811b1dc5152e4e888508a2f35bc27ac34f121913ce27a8bc889bf063439644b3923a2a5c07088f880bf106422b805f11c10bbe19282ee895f1994725449f8e7a0e6222bca971871015e02b8874887b1a7c39543b79126217c6948848840f0f9461b41998586066413484ae83f322346b3889683170d346d0405780220edc0c5856b0ad2015c66781f8831700441db805718520d445e88ccf0e51045621b88c081eb221c1c58e9c80af062c00883b7022a015c2aa80a98a46102202bc011022a062c02b862501ea15942f88e0b0dca21444128263087a098c61b82630152204207ac011076e04540c58e0b0e521ae4103405780220edc08a85f10316382c2728629015e115c29b85690ad62c4c66781d9093e1b9407a84b300ae1caa259cdfb1159015e24f80f500ae12ca07ac87b1cba209a02bc057074a27fc26f83370e1e2094189826305ee0be436d81e7009603d457244b38966219a26fc64f0e9d12ce41285311bc9015e44688291606015a24fc85d10aa214c71e89c883b323ec33b81d888af00441db8629022a062c705840911f60974103422d806a00dc34e83570e5d081e20488fb0dca19dc2f88bd10e5230a434f852711f600e409983550a0639941f2841f0db60034103870d045a20940b4828d093e21ba204cbd10e5230a4358869f0e1e1b9452a84fb1a76161c20f40af8aca153c5e88c290d3e02bc01c4115876e062c008840908ae045428283f1820221da1e8cbd107a10456242855507e2388426b81150b11115e00883b70812115c2aa85f1096622ec4598887112e33e433d87288967004420485550316040428284ff00220edc25984088973216c42f89cb10a512ce2aa847597a21ca4614869f0a95115e4ad854f015e2f44667440983160cb21fac69f07c30d4c39543d18e5230a434f8dd2815f159409b8133015e140a1dbc18b00221cf43a2832d90ee)) (q (ReplayFast.packedGroup 6 0x37fc77a864f1dc611c43d881e302f115ee56288c8853b1b7438486e1032e0a7446141c781260b6c0e3429d8dba1c2436f810d032e0b542b3856305b200e40d482b1065a00e4384887711ce392a140c25b0352077a0e3c81915e5065e08681970dba33fc37086df0e12071c29b85630ace0a7470d8537103e0a0214ec81d11910a0614e81c3001d071e46886dd0e121b7c370810d0cda133c0cb8847038e0a042bd48d18dba1c2436f86e10cda0434267832d06c22af4423402180420c3a40fc41b157a1a54605429d942a0a7240ec81f00710d861a483608dfb1b4c364824704bd0cd64018835116620741638886834722cc443838b146d065e43c86df021a19b446886dd0dfa1c240d1853710da0a040cb41a38dba133c370833519aa12fc26082e30f7a0eec0468039001e096c0d18cc891a3043433684cf0dc21b7438488470ac6159c47b8876908f211c66a88d68dfb133c16c88d10dfa21f466a89b28cdb1b8433648df8e061c0408a86511c0d20e674285028cdb1b7c36e88390cda21c241cc6dd021a237c2b18567107221c247bc039123a239e3278dfe9073219c43788390071237e42388de8c33186443748e1914622b445d8d67116d1bf646882d91282131c37e82b3034a140c1a5896901d239c246fc7b711af1ef401c45f59166221c2fa892a91a30b6443e8abc8cdb21dc336886e90cb12fc2608c9d10c9230e1428850917b140c67884fe866b130466a80510669222616c8a7090fb0d2467148659772140a113c2270321209e25f8c9d09f50cd62608cd50f7a0272115c22b066920664b482b487d32ab41f4475f88321402086c6e10219071e4648e67117622cc40e8a09109905c65e48200802b1d7c3b1801502e2071a403c56b06a21cb2086c6df021911d61a880e71db600cc2b584750bfb106c1f644db95322f2466f805288af0acc66e82b883871c7c38d83370cf62b4a086c8690dba33fc40c8827021a1184235886508ce14dc38486eb100e070c22b8c3901c2193c28085051bfe22ec6c085fd1382136c44341c38e12070c0cb48658a6e22f444c88ab161e232428a8a011d4e222426dc4db0c420fcc1bd89fa904f21a436e8819021a1bac40387b710f21c2446186dd03871c2443288ad1d9e070a3dbc4190f6e115a3f4c8ab11922afc650410d90321b74375880710fa15cc3f48a99026a04e409d8aab06222f24280833500520434029882690fb1b7440c87090dd6201c3de88790072211c43e88c39cce383c38d487d90d221c4432c86d1d7621ca430c261186d211e48e8669152e36745558108907320e44e0481f916a22f440f8e39141e20e6327891c8f7b00cc07384ff0a0610e455584fd0a6a0c3c08787bd104f209c20f800d0401209e20d81fd001d20663758807102f0fac3a08bd11ada1d041f5880b9c761cb2403c87519fe1f8443a44af895e2432400c4d513391fb63a48621090a26523f0c7d110e21b7c3f047eb8da2294436547e18b4a21ba3edc353087b1d0421e47d9893a0a2a3eac6631c951f4642882630cc11f2e26b8485153d019603284a48f931cdc5b247658d0a1d923e0c739144d1c5639a87148f7f15dc55c47af82761eba278c48b09e11d9639b87648f7b03a43f54205879208123d7c0331bad1e9e2f98ca480bf15a402f47a18aca35823cdc60f1ae91e5e1318dd88f273a44649478f890a33d23c6c1b5166d1dee13a8e648eef00dc6aa437586ea31a23b0c22b15fd1c9e29e8a6e8e43245469b89168e27198c61c470d9c161b6a37ec4c11a26131a362c9fd108d15ee2bd88a28d7f1b4c550848685ab1b7436f82d48d631ca43968bd10d3e1ac2357c1e713b11a2e26c868a837b07840ee825b03790b8626c82e10ded1a2e17186f68af3195439843b7821604f216fc749090a0b7c37b43398e92135437b86bf0d5d0b563cc86c50d161d2400982d5099613041db848505bf1afc2d08599021604ac0a542d58d161b1400982df05aa0b6416d833910b6208c40587f1058e214c26a85790d5d0ce636282df1b320b6c16c82d50d160ce44568891105e205c3ff82c712a222041bd84d518950ce636282df05aa3a5c16c829b06721f444168b8510290ce636282df05b61a2c009833919fe15e435786b8867321a436282df05b21a2c26a82d505b61ae43f6882716f2201a16fc85110e221bc34586c5067221a42d2848905be0b8437dc3e50db51afe3a484851342166405f8cf685bf004c35f82df0d5f1d2424285a10b32042c531814b006a00cc5e586d30da219a435746bf8e922a4448d869f19fe0d5c096859d0b42141424289cf0d7d0ce634586c510d2135426c82df99b60f9413482df107a0ce440442c7858e316a362c68b00261d2437b84d90996135467f86b910dd1afe3fa86290fed1ae643487f31752219a2bcc7490af22a4235bc2bf0fe51ad6134883a8d63133c01c8133026e1eac281468b8d16246c34f89890e822f4439686e10f3200e409984ff0a0a214443788731d2e279a345c86d10ee1b8433fc709033119b64338d6b10e518a62d2838b0bea33e45c485c10cf6348230cc86716461fca2fec897139e200a2c4cef510ed0af615e88b48af722844558813114a340c42140a98bfa2052009c0130dba02a215ec889161e241a08dc11b100508b676588b4833f0e2c44440a990e2004c30c80a91312) (ReplayFast.packedGroup 6 0x33b42c382ab001d13de1a9873089e715a44b844db866a03d4281444f8d4a31d2204c1ad05b20fb66658a6087ab106c67643a18d4a19321cdc817015d0b7e073835105bd06c60068039079a1ab40d84361869e364a19cc34f1a990c3647d8aaa85bf00cc0b841ed937600e2057c0af013e183436e833503da00344dd80390aae039c09d8a991db61b8455582d513e107b604f80af0c1a0cd436e86e1061a1a3c15e8df701c207b42ab82df001e106c3c88aab153107b60eb81ed00710c3604f80af061a00cc073813b02e10c3630686e1066a1b740eb830d001e00e45ff897c861b183419a81d7001600e4186869b17fe04743a486df11f21b2a19ac46b08de1792186c5731b9e043216fc1390276136a0b8c171062107b635281fb0c9a25f4227411d848e090c2f340af823a027c057860d0e921a6423f80f50da21b241128a6309f5060e0c1871683b7223c4228a9b0ff906be1e58aae815f047404f860d05be02bc00689bb0072039c45e40af823a027c16f81db001e207c05781ed07da290c1bb878f035d07b6306803303da075c18441af815e027c306811d05be076c0d785050bca04342f5869b01ce1b7c1858cff069606dc4808618815f027c306811d05be076c0d785050dba0c4c36f80af10ed0b7e3478a7d057b07d4334864682f3322c0bc421f9b9e2aba0edc0e9043e242a08ec09f0c1a047415e89bb03b600d45f081b306bd0b560148aa8857b027c30681db0d3203d42f28503078e397a0edc6dd023a027c30681db03ad0aae234846513ed08ae0f8830e843f160c50e41db8dc21ef20ebc10d12d224942f3411d813e18340eb89910239075e36e8acb013e183408e8035006e1a645f0899f0bca0f1c00781a702ca29d418880e10c1a1d8452b86e10455047604f860d023a26ec0d1c03901ce2b0a08ec6dd1596027c306811d001e06bc0d1837707da140c34d80e10bce14d41218447087e1b320d7c4fb09fe039c0868377001d0476565811d152e003c070893e83471b7427e809f0c1a17ac2f2869b198e080407386e115560c320c6c3c711b105e65938882823b05e45f28038821b17ac66385e481eb11a423285e4813f043404f87430aaa2a440c682d4813f043467f809f0fc2154416a409f821a027c2a884cb09821b7c07a862105bd03d604f810d0aa22abc26586df0dc21b744138c9d0a4a298c281858501ce03d443289010c92047207ac10d013e15445578c9d0a06039c265882714c61614292850507461b7c36e8b5102961d2432485a11c1611fc01c80f5069202a41848313015e22ec4648e670bb1027e36f86e10dba04343a4809f0aa6155c0d781a309aa188424286f7190e1ac40eb82e5017e20042798a6283af188435888d703ad06be086809f0aa61d240d184d50c42121437b8d99190d068e04f85370d8d03d63698038813f1b7c37086dd021a0aac0d7809f01ea047605481a311a238e207ac09f021a1b7c0d786dd05561d2437086eb0c46240400d80f5023a0cdc40282bd0a4a298c12e839b0cf61b2c114822b043e076c18780e71bdd0af648086230e9213fc073831706be37bc2ce825b1a2d047648086230e921b7c37086dd1586039c0708317023a00e423f866b0b42298c37a825d03c208a4550411d84b620643658441103a19e207acd81110e225c31488ba813f043436f81af05561d241ea811d08fe027c19b80f50672141419a82bc867311fc01b874909f61bb42348db8866b3bac1cd40f58dbe1b8436e86eb066a03d426c8c16813f043436f81af023a0f5401b876106720acc37586dd0dc20aac23f87490cd6141407a809f15850ce63a486f30dea172204fc0a900ee315c16d82b10326027a07ac0f51b0106be3108338823b1b7436f810d023a00e41a48acb15861d241e9840906c20c5c62b86f50b42167415c848309ee06bc1d08bf488130f54155810d023a00e41a482db16ea308c158807703261b7c05486dd0dc21bac2fa809f813e02a4204888f187a22b22face0b1b0222ec75585f487ab043408e87490dbe188c3698901067200e423f83d501d20c5c62b859f1282148453181a50742097432186d087ab13fc2818a6304ba268a1b0cac318ae0aca155c6df0dc21b7408687b706c229f40fa8669055623b448e864706620f5433d878f0c6a24040d18879007205e419b839a92031d24311868a8c6b1edc01c81790c6a0cdc0fa866910ee191c402867b07350d860868361023a00e2369c2d910f919266c58a970c91075e31081d700721b44369824d11f32f4c47bc22b06111ac660486b106bd235e31081d700721a5436848059132213c41b8a9b100902a64d2887f015222b2468c871101a21cc519883a815f21cc382865110dd027e440887b015e027a335c66b09b216621cdc39b0e391d8612f821904460c222e4c47f1542166453187610b91211e114818e906b320c016481f94c62b3a40ec22b190520660198037049a331c188830903b603842c746b1848a1b42335c59f062e13fa2fec1f50cd6192a0bcc17901ce2b2c76d800e82f300cc01a85fc823b039c1a58bc914c60472086c10d02f2159416a86dd0dc220643a086b11d6a1cb240cc0350f7919b6031828e8af70944326429d906a21341308835109a200c0cbc2bf141505e6086819705aa14dc37086dd053a1c2436f8cff0ace0cb4384857b0e12))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c26083d514d213e40d1867b040e382c0f083bb117a03940078dd10bf6176443841e19c161a9427181e10af2228c45d8b49105d15e636985d8853b017c02981b100720f54534872d09f21acc1038013034615e43d089431cd2024409884ff0a0a0cb42ea86e702d23bd414e457980a6017c0d8803907aa068c53484f9040e19ec1d1864910e2382c2c185d889f3017c02981b1007230441eac137026618a449d42078362014c10380388347014c48b405f90ea017c0d1805307aa13de20c86a70fc2140c06f8acc89eb03540ab82fc87ab13d41ea805f10ee21b44288b490dce209227ac0530362068c27a8dd30845112e4348871091220ec437844b10a113d61ea805f10d2122443684f910ed12061f288cb054220ea21ec165036d0f9e6e9860a80bf068c02f83e706a206c401c43e780a6108c0d143d580a6127c0d143398b4e218210dc7670ec61d5419c80811769076606a82fc837713d443941a3834606ec6fe864303a906ee0ec8876834706ec0d88053184a0d3434e81a2837706ec10d886910e212241ea848110bd0f5643885ad05bf20ec42882690cc1086e434883b03b206ec176887110da21dc43985ad0a2a198413087030dfe2fb421e420785be039c00688bc837707640d88053040e15e434b873106ae06ec3038586840f21a40ec887300a61a5c398833705da21b443b883b0a2a359c38189f90dfe21bc07c8657195a360c0c9877b1c0507660ec80530e4107fe10d820083b307fc0ec889310921b9441882610dc607e67058c3683b321a40ff81d903f216b410341f989121b940fc41d980a606c439e880703b10ec60d680d083c3023c0f043398ede1d340408c64848b069c5f041b180a606c404f86ad123506c643a805306720ec436386a909ee06c44348a69066e1ca435e8013048a00cc01b885110ee37fc32789ed1d1a1b341ea8b6307ce01dc0468d970d6a0a8c41d46bd8dda1af472546c786720ec4324832c8d4b2164431885f1ace216a1eac03307aa003a0d8c3b1067206c4324c87710da1454321c6e71de912064398cbd107506c60d8805306720ec434f84f710e2120443b45838be621ba240c489090213e628a886f10a220ec13485b88903216445088430897169447e443d8cae360a19cc0530d8d06c61d884ab006600dc0298d4d06721ab41a9824f036236540dd8d4d049e00cc01b86ed133219220ddc1d50f6e06ea1d8c0530d3e243a0ffc053145106c600585ef06ee33b20ccc3cd0bdd014e0298d6e82131854227407d813e1aa42b585690aca093c12581d7198619343098cfc80e7145451a89f9170227fc2be857f089607fa029c565045e14dc084805310e221dc436851510d201cc51a83b100fa27e2029c4af00a504260298109074615940d841098d5215ac2b4856514762b24324407d93fe07fc2bf40538d3e014c04f8d150879014e2b2886900a61594084853709f20664039887113fe21cc1d88489045e16b436d886d00fa14542bf8a3513f207fe08b80a5028101f60238077045e218c0dd826f06a62f34159807d05a6200a0ccc4f900a60424244887110e616b4240819903fd13e6439805302121b9424481f909eb16b423cc85115d220920fcc82f10ba098c371870c82131594434853702120f5c1178b8113fe21b40fc8515187615f42bf8429089611e408b88e283f313d443b41098aca21a408486e50aca014c29b84890dce07e21ecc6d3110217fc45641f9962639644968d671c6904262b28053021207e443b858910d204547678515091216b40ffc2870db507e602980570d3e15a439e87eb048a2432084c56510d213d429b856500a639641a785650ad20f4c29b8489125a145461d870306f61a94189810880a715a42b2856b00a6181c08683a3036314dc03940538aca14dc029869f103201ce5c0886880a7205c37285650a6e014c43481d513fe1edc03b85830375014e1a7890d0aca14dc029888f114221fc45984890a2a128c1ec8b8080a715941a7890d00a6220c08a838b03fd014e1a7890d0aca07e42b28569069e15ac0d8869f00e6190c02940738aca15a41a78a4f0ad606c434f86bd00e6014e244853713fe2e0403b83a309f203a40298055094e206e1c5886689f3003c2f78379049213e4188481987462b2240bc565102e20641a9890d07e23bf424481d50f6e120240cc56507ca21cc43785a70cc1205e1a7890d0dd1203e0d58d4e900b169c57445ed8c2e17b2376c033006e075c30546c38d861bb23dec1ad1aed18a63de8502834318a441988b10342206a140c2d7002e0a023f3c017190d1f8601a841919d91ef62328377117910a621784290af9120624088628f6f23042d388b28e2f00641fb4109821220d2379cc9309f613fc20980db152e32ca376c2410c8d078616982b2830b09740c281e08da717cc2fc887e8d8f1a7c1a787308d4b0b542b4856b0d4a0d3c01080e917f20c2a114c25d03c208a436646a5807207dc72383088557159401b83cb0af236fc155466b81ca22f2324c6a10c92106c1e68cc312d2092462c86bd0c8d19261d087e7049631620c6c18d0071190e736810c8c6b121c3664629917e22c432888c48c4717fc300880e8beb06ac06843f3877a0fca2e4c681083e22f40148ce88b0f1cc409988bd0a060ddc2f245798d5615e22c2c6971235160e1a98ec48557) (q (ReplayFast.packedGroup 6 0x173e2d78af88b230f2463d44098986102425f45878c12043619a810c8af310ec6ac85788b0b1bfc464457b898e13041e184e28af318fc2f245738d1e199c36684350c8915c62868dde89c3199c24186c8884f2cbc5d9436f835a18445d942f98b3e167424284e082bf0be417b84eb0e0a057c1b78427041e033a2b5c7f7102221ec163888e8ad315b42b783c30bda00e22b2c85504d220fa2aac2d315e5145e34b8b4488e3135c00b8470811b0eec04644fd80ce21e21b1c751167a0d8c25344f986a60d543de803889ef005c57d8093140604bc670423f8e3608fc38f44f38072157c66c44df83461b6a25cc6550e5611bc39644af806e0d7a24fc38b0fe9120628e86570dfd10a621484a288eb122c4974141965605042bf4471890a34fa231c48b08bf1434483443f89aa18844cb417f9d421c6a088c1110a650236268801705ba0244046817f001d108e28a88c8881702440468d24881312f409c810c87f3133c1e18613097e0cd4086813909850df603084a48557266c5a280911b750a762cc85a10216052a033c01310d5000e2458c150dfe128c10b80f908621d8c3ad80250efe1ee43ee837d0006019c13e829d05561b6a001c0030082325a1bec48b094610c41c5837d0cbe0a740338041007e1b6c31784f0853b128c2188b2d053a1d321f7c53d0a72213c009884087d3223444b850911150f361b989ae83472c3c00981a2878b0f346d3803707890f9e2388850854f2b6474982a687ab120c37e43c58d3236e21ccc50d10ed0c3608e89a8828b15744af406f811e051403780c086072f2466f830a85df297442842e99136227c28388a8859b2bec15a82b30aba15644b442af84c2249a155cbdd0b66197a14ecbbf04ca16d432f42958c2a102212bc0f5083d081e597857a83f304e40d841e1877a0e4c1fb41b18ae2004c2b94011802600420d1c48b0912222a0bfc00d02fe1b9c4c9803903460efc1fc41a3801e02840cfc17f034a07720c6ca61035a332a0c4c46308de16820c1c6e518e5046602080f911d103a626080910071039628689ce81bf046408b82a2816f067c45a405790761fcc134805680a719a43f286ca8027004c2aa80b700a60e6205bc05317a2014c06f80130aaa02dc4ad83d5007102de439886901d2039406f8053016e214425c8870816f02dc01c40e580a603920b0c34d0e59054e40682cd0fe503a606f8053100e0ba2072c0130aaa24f206fc0130aaa014c34f872880fb1ab439440538e8a004e009873300a6037c04f8c590d421ca403e8d6e81bf037c02980130e660a5206fc0131d6612bc029c0130e66014c2b287290e5a094c1ea82e880a7004c3998053013e13cc06f80390ad6161206fc7331b261ab468a891a80a7014c759801280a7014c0098733016e2f441fa8038816f15ac524405380a61b9405b8a290dc621a470580e4816f1b9402980b701bd0396244847881bf1b8c43483e503f102de00985690ad600e434f87331b26093c65680b190d221cc43784890b4e11e2029c0130e66145c26f401380a6004c2c2809e80bf0ddc1e64057921221a2009c87500be06c402980e502a6015c2e78a69016213dc05b801301d2037c49d87a11b9a024c157845d082a003c0d1816102ce080c10c81818ce61b320b0c5d303021c5a06fc0530b9e02dc009803503620efc23283c508be33b427d85030d0213f44db80df0ce21b342ea825f03a2072415a40e980ae014c072815309ee0cb205bc035055502c6029805f01ca062402bc0e500a6015c34e8c2480af0394058871300be02c402b893b00ee039405b83370dce2094518883a80af054c072805f0362014c1df846d08ca0f2c1e2845f09f6140c02b84fd136e03840f086710baa1b340c0825e8163039402f80b10d4e10644a78c2d124603840748307001e2a5c47640b78d3a29a2058c05f00a6058425f893b02a63394072803503621ba446c81e10012027405b80b10306102c27d843f1d6d060e193829907d2060a0b0c1611c16054c072805f0362014c1d183bf08da11941e2845f14d213ec281805709fa038418381e10a6a111c366825f0dd205fc0b3819311c21b4c2ee416180be054c0298ce501ca00d40d88bbb07961aac279818d127612fc0f080091b8a058404e85e50dd202dc05882ef05320c0c5e141e18362014c007890b09fa08042c8830d191906262e7865514d1054e0728053122903960d88053007203940a983550845054e072815300a606c401c818908ea108c09984ff0dce14142c441a389c6095a0a9c189036200e4072847510a2017c02981b1007203940c4842308ea068c09984ff0a06104c29a810f01e221c40f0815310ee21bc6ff86b50b4a1b6c32e865b13bd07863c98d0f001d068e07280530362017c01c818908ea182c35083e7066e04dc0968133168a24ec260850309fe138c1d184130a0a14d408781a31a1e373c10386e710ce09540f0885084ab17fc4374207834e263a0f0c01d01820aec41d880d10de2b641c58b911661068e24083ef0326263a0c4c053093e039602981b100be00e410383d514d21cb40d184f900261acc14e809b127613040f0857909fa06241dd83e3117a17540728255057106264c083cf09c61b9c2ea800d1ae206222bcc09b12760f5463f8e730f2217541bb8255188d078602f8053036200e414e809b1276) (ReplayFast.packedGroup 6 0x1b843a187b910a221bc0098711043e03dc36e8cff199a1e64395872903460c6419b8537059a169444e8deb02bd0b3638884de81ef1d0c3dc83e501ee0cac42842bf8e520f842b0421f843e1d0c68a8728843f1d0c395419f86a6151207bc74301ed0396370821f01ca1d0c0cf835306aa15844b88038833f067c07284d509961b7c36e8cff07a20d841a782bf05990d862658361112d0f4638881a300261bac41e8841108a117c65f434f8e22132c0d184d509b2004c3fc87fd093e128c28686dd10050b361f283371211087e265886901ca087c1a98355007215843a18912843f1b7c26587110346135426c821f10fe22b442289db0ff9087e265819f10a21c440d184d500261b7416685a5069e087c420884d071615c210fc4cb09b213540cf88510e22068c134821f0e190d3e47e883c859b1b7438881a3002622046f58906843f262429b82cc833f03943a1834f06a21a92072c3eb043e135436e87e901ca230445b88830dbe22bc64489c081cb1fa40cf84d900260f4444e8cff0dba22ec07287fe87a316b442887110996068c1e8419f843e132c26a857710f61fa444887ef0dbe067a1f5c74307d6126a3f7c4cb15cd1fa63a1862f9b26126a1b0c4cb0026222c26a887b0aee143436f89ad0716377a0cfcc890c5d01f603e83610ac1031e28680028117005c0cf848509ae1f2c1fe837300d6022c06345dd8aba331225ac5dd047a176208bc0290906110c5e340f787d615840b040478a7214243818217092212d407b857f0db613b408b80470ec60bcc6ea47e1890a34c23eec50d02011ef63a287b9949e1ede2b087288bd318440d685e88f4f1a64660472f9dd221422dac0130dc20e6c00d88c284d709ac2da46c585ae1b12086c4c3097e024408646f598ee00e2205c3c90796102a362c093128d1b0e2a68c9a8d77322443b442b8ac21cba076c0ed02620022076cee5026203b21c1c97f0d0e3032119cccb0561008e011843308560e0c58a82328d6f1a1c49c46b38d1e2ecc0298b2e81f30c8c07c8c128d5327e42518b2d17b11a2e25280630005048e091871e88cf119c339468182de136c5df466b84c21eb232fc625149918a61ee8ae08b9336cc0d68dbc8b2f1c543d388f08a8b0d54669417f8a6e12f40bf44f78a8230ac2bf40038006304a279c2d709a213da146c26700ba0a3226dc6d50db2029a122c24519ae126e2b0872c87072d042e185c102de0e0a211c0d71d310f362668afa859b12ac1664247801a0f32071c2470d8503763508644801f037400740d781ae003a04cc0e3001d01c604c800e80d301a4007406b80d6003a01dc03b001d002e005807081db002c07640ef801603ba004c00901d90276004809c814300240504409873221aa1f9c017119d0fbe2a283cf810627fa196c89f115214e444b42d9891621aa166c6c51daa12d44e4807f0fe9091666b835509e5087e3a1872d0e561aa42b042038a8621a20efc4231155077626084c709920f3a0e8c48912ad07261c983f283571b5437f849b0b8101ce11f807281ef03dc07e857e831f024c16641678276075a057c3ef107d013e23e83fa8037027c30a8167101e25dc00980af013e006c0d58039031e185417184d90d16154c07a84db09f61a040278597018906ae00d89010026006c0d780af0dba004c38487e9158a075470741678036027c00980af0dba19ec4808dbb02ce06aa0d7c4d3012231420d5c70905de1fa20b3c2e300af023c4a34051899e25ba00dc09f00ae06ac00d8b7d1b52159c6dd401b813e015c14a861500a2096c16c8051003607240e8825b002602bc12e82030356059a028c01b0356027c02b861503be0144006824503da159c00980af0dea17242604051813e063c265855112c6087c0d78050831f004c36e818e8357027c02b82950c2a069c0d582d88393027c02b82950c2a096c0e481dd034e0b6604f80130dba19ac4c88dcf05b210220e4c013013e015c30a86dd0392353c35d86f705b3132c0c7c7090659015e370809f0c2a004c05786290036015c16c81ad16c226fc32f8221031d015e02b88230d6634aa02bc3e710761adc02b4629813e004c05786dd0f6e1c2426a82950c520f9c15d80568f6f1b743d0809f0c2a004c057832d09aa1d2424286f7052a1edc33d82ee8f6f179c0e586d08f43004c43c466b8cd600e459b83350f4119ae2b3866a8f4303d441c466b801600d4335405780ae21423c9c3c90bc901f6396897100fa38ea2adc55b0e511e464e384a3093e1ff23bfc56d12251d564e387f28e2f14ec537471390ae1fc458388228cff21dc33f886c8ddb092c5bb805f07411ad64a98dd30d691b4e41088090fde0b1c41e456b8ad620a2363c9530d6a0fd46e946bd8fe60b1c41246b5921a158448b46b3968e20b2356c72b02761ca2355c7f3101a0b1c4334095812a003a353c25104861b2a267c4cf0c260f0c5be846f08111a9669980388d3f135c2d14673827606c2036c06d001d15862af85608cd311bc0d845618ac200e2330c46b027200e21f6c1ad0c220fb215bc2d7056d197e0068aee825704b409582b8895f00d425743838ea20e0c477464d8d462a9221dc6470c9a10ec20e46498692303a321c035006e0d7231fc30f061204cc1af462f938226b20cbc261032d0e76649839c860729ec18146298e662d2a2e9c1fd061d))) (q (q (ReplayFast.packedGroup 6 0x50611f8a350281051617b82ff01e62d7a039c73900e504366448a66821336ec6d540d98c2e0f0c268810c81af1cac3948e4b15ad02ee307830c810327fc04081d10e3e08fc14f8ba68123190c1ae82530dd901d60fe81f501320364208802c80d300cc01a80bb0c7d014630a8a3b0dba071414a8cff00d2014403a839b0fe621a420489ce80eb21441f380cf1cea2132028c06907920f2c0848039052a1b740e286150d1e2ecc0d38097028a01441cd856706c23ae41ac84b3076e14d2028c6dd012e0514384868f00a21b84174887701221304377807501ae2b3454b8d1a80eb3a6403a8029090e239c36440918dc233fc36e8d09026a3a64181854a80d30e8c0e281090c2a0b8c34785e7034e24040f58793166e134c0d78091098204d40978e99019201a40e68acd0ae635620f5c87910d2275c43641e984060e6c17741c58c2a1a840e241d994f2211c32341c58e820faa0cac51d15c103de3a287bd149e1a7407b400f801e00b20bdc2b1073e0ae20b5c55919a9056e56b866881f71a5c1f540e583262eca06ac68f0cca012e32386cb00a6090412f403f971a06544bc8459076500be21f8879087e033c638803f037e12b4017403f80960c64067843f18e21c0c13a8add01f605aa017c0cf087e31c45f483190e0610cc01f821504c61d6c0ad878b0db603541a080e5005e000427a40d586321c0c01f87b1130a055c274802e8097033c43a402f807e2fa410a83190e0610cc3b587a30ece1e543ad878b04c605ec4f281eb00960354017811f08dd05ae5428263007e0c643818be90866056c3ec86da81f700fc39a8be9042a0c64381843304c607a40b582c9150a18b463640e5807e2fa410a83190e0610cc19a80e4807f10fc0678c71007d03ae06080c509ae007201fc26306320a3c5f48703086603ec07585b703b207143ad8c6d0f161b6c31882f705fa047c01f8c1501a907161318319051e1c0c07d8be9148210fc067820f16d60bf408f803f0a1a19b406a87890f520714463833d059d07161318319051e1c0c07d8be9041e0bf401f8b6b023e143406a87870cda1964520843f04ea0b0456e833f0fe61be41b48879081221cc0e2836f16d221a45a7887086d3145419b86f9115622941b78b691d9e35c45a78ed2867f0b0441d42cf8f4a0b3a0ecc26306320a3c24e870281d7098c18c828f0e06127413186db17d232243158319051e1c0c07d8433148210fc0678275067e22c445a8c6d01d6083c5b58add06de0bf4456803f0b6216bc3ab87590f161e8c60a81d8867f0c6438180fb17d210cc1318bc1177e1d6c3b5878b0f4607ac28684ad06321c0c5f48263093a017436d80d5023e0da20ecc33f06822d6c0ec43698f6226141b48b5a866b0c64381851117d210cc1318335088d11be5d787b0888f056c36d443f863210fc327870500261be4204443f888e1a5c21f801304c621c416c892e88d31b2436585e70bca11fc242811d194e06da223c43f08461d1413182ed0ab60afc009886b10d2124449786db10e2169c4a5886f0e5212e409d8969195910fe211831904c621cc3a286910c8e078c50882f68847033c37c8eb300260c641ddc6f905d21c0a19ac4e9092e055c3cb415b842a36dc0ad40cf819e21e419a86df06321be400f82e90e0a27443278c890e661a44395833716da1ec219ac0cf0f41059e19a816686d300bc06a40cf819e027c38883190df2098c13a82ed0cfe2d34306874906d21bdc15d828b0fae018c40689010fe50da626a84cb09b21ae2067c3190df20b64204886b0e0a2d34328865b0cba0c641318ae9177e16a42dd80cf03d62d4c69a415b8b76056a1b3c36706d10e9e01580270a650e7e16b8c568657061c33885d484fb09f41d342e1889a3a62123c5ab18f1081e77f8ef10565080e38d820310d5064604b842283130cac32341178122051205fc6470c9611a420e40bb9b920c2205ac6210e92121405d80b50056111437e40b58176045c26a86210e921bdc24280b51002166405f814702922b5421f803906e61fb4338839e816b02ec26a86210e921bdc08b82db090a1b7400f86df1356091c1b9809f087e044405a80bf098616842378037031236e205dc11709aa18843a486f7090a1b743c78bcf017e168c2d0846b0dbe111c05d830d1b7200e434785570a66009c5e986fc817718843a4848509aa1bdc08b8bcf017e168c22386df0f1e168423580b501760b6c17086dd003e027c6ac81110a66009c08286fd03222f4c23783bb0aba3a6401c86b11db6081c770446f8a6e15d40198a991b7221e433d846e888f00ac22386fc88df0f9c3914117890a1d2431084d5003210fc1fe8373022e1b7c1cf445f89f236ca1f5c72b07c3342439443d190d6142443b43618c2a04243478991157a1bcc01c435580da3a621a9c5390a7a13f21a7c3ad10cd0cae5ff8d190d990b367578702813b0f0c5b88609099e17ac4d78165059a0cac46d84c71772027409b851714420a14188885086570b3430485eb135e05944de8b71099e2b5c19a8587157a059c2ae813514420a14188871310b10b364cd84d116e2182404884bf08de371a03ec73f00f903de2b0880a81cb14443b3401f8dbe1b8407b8cd10f321d0c39680f704a603943a1869d131200e4644812d06a21674779801e843f0c4c18c830910a1057e1298ea881ef) (ReplayFast.packedGroup 6 0x7dc01b824d049209046128cb700520c2c3de831900e21b9c25e809305aa0bac210861d06f20e4c2e886348053004c1a6813103ee09346128241006e3b940768029084203dc18c84bd06f20e4c2e885cb0c6907de0b88201004e03b2098c34d00260a2c0fb8130851737c40de413183c603dc1458c250262026c669413190ee0a2c61281610e66004c14b83e902610a5e33d8077002621ac56f8c3f114a04c4273863d0b5a1a5c45141318e060c4c4ba869d026200e2145c0770a6e2b5c009886b15be21a2129c537002621ac1748bb0837b0c240de8310843f006c33d88c506760ae2007c00f0c8d042e00b86250026121426b85610b4216641fe810b088614ca030c4a3094a01845eb41ff80363acc2c4401b8dba006c43b416382c607fa107c50710d902f6533886c813300d40198252808b024c57d84c70792372c57982b906b602f415680990f1900064ae8269008a00041da41f98daa16f205ac73d016907a63b2871a83af262c32641c78476261a01ec03d0ea107165e28c2503f62b5a0e0c7390e4d06f60818008836f2f9c6c6418b8e7a252a055c76f188202aa0bfc4850e8a0cfa0a8c6cb0b161b320a0c35d062102fe76281b502fd01ee0e080be80f32bc403d8079033901d61308be6801f19140fd81f500ea00e42068777001d04ce31b86390b66109422982c9080904be2d283830b2d030e1a6869d0cd207e409a80c28107020c151812713fd047e39a8957096223c2068c6970dce034430485e50bea364409b86e30dbe399409983bd023e01541a883e5104a083c145411f834e3a6208bcdbb1959044634786cc81eb13dc0a040cf8b4a2ca2065ca350afa1bfc38187c9085a360a05ac0fb0169030e3d78c95057102d63328691066a1ca2054ca290d2e252c2f4846b1a6d027e1e1893680a713241e1860f13ea164403884c280a3100428584ea803f146432b8cb0803702d400d86df1912219c4378873025e0444406401b8dbe1b8402880b5003602a467f886710de203443885a513a9006e04f805100361ccc05a80cf003e21e4347860d1766179437b83a300a61364265805f12422cbc1cd886b150615aa02fc0f500bd027e02880cf00361ccc05a886710de203404f82db0d79027e306868f0bca13845d982e509b2014c016814906d2191c490857906ee298c1e285510d81014602880b5013e21ac245850d10ce241c437401b8dc2006a015c02b07a9006e05a80cf19fe006c26c812f0e92030c065860d0dee0b6c08f84690bce045c327824f0492087c380411f819e007c061801b0e921364065860d0dee0b6c43c867b03d1045e2f385e5036e00341e240cb819e02d436f801b025e0074061874909b233fc37c801f013e21ac286811f05b61bdc0648101022e362c01b847f02862a5c0a480cb021e168a0a1c6471a321b3a08bc0c90aea00e408b81490d2a2a5c72587250c8d045e06582970b420e9c08781428193051c04780c88187006c67f86df0186027c43581170126047a08bc0c3013e21ac067801b022e136467f86df098215640e3811e8187033c00d81170e9202d4097801d09b233fc37c860d132236ec63d81d70072179c205830d0d4e13042c6864f01860c0c5f48850825f033c480801b99fe1b7c097801b10d6122c2868753025e1b7c00d886b0a1a122c05a881b094504be67f8b4d016a1aaa088c38b0c062ad205ac6df016a054200dc01b013d02d606786f9016a0e6c26a81c5090a1d2437081110b32168414e83a7062e042c0968c02822313540e287490c421bdc0c586e10736007c2ba8a99025e0b5408888008317121401a829d1546347c56a40b5873621ac06783f9016a0eda08fc48b031621c205ac749111202d207dca4f0efe2b5c40540cf8dbe047c07d80cf19fe21c4009886b0916062e171886e823f047c07dc0fb019d047e067811f19fe033c2118850823f1d040c58160819f06f414d886d10f21cdc28a80cf10a20e6c435848b0a761c7c38d823f09d613b408f8455130d06f636f886d10f21cdc0de83c110d60e6c428809f0dc20d842da43c18a2a21bc5258866837b1b7c0de809f10d60ede37083b390e221bc245882505c716940ecca07107506f636f8613037a21b443c87370a2a1b841428851073607641e083bd1a1a193c6448be517661a3c0db81650875076651d8100837b21b443c87370a2a1b7c0de8051020106f6436887902a20e6c435853b19fe1b7c39b8e1b038621e439b853b1c361c6c33d82750c4e0ecc171801703b206f21d9c48b0a2a1d520a8c851019f033c67f4107820e05421c6c38d0a1627ea1cfc7d314d90da6124843c81f71d0430680fa86c30144142435d820603b202ec05d11d5006e028801a809f0f040274129825204c4064435395aa07e40d8812f0191022e312808a867f183c34b80bb1b71062e1a687db031604e409a8456866b1cac2338644863300dc01981b085ff01646314089828e022406142fd8cea1c3a167c7cf080d0b263e18762855b0ab474c429f932236ec685803884a7094c01c429588c21b32147c3270041094e1a58170841f3bcc43b4203889a13020a0c737028107ae1c5892b0b82085476841cd90da0d4c43441c5920202d20d7c6230c0a2052024c6cf1b82097a022c26911ba2acc19e8af117ce2ff422d83b50062012402287a30db6297c17f820d0c65)) (q (ReplayFast.packedGroup 6 0x14141e8887303860e720a6c0030051004641280c110ce17e42eb82cb0fe6006c15d8537039a024c26383a3193a05340088877059a0a0c25282b50daa28f2008c0c10bae14dc41281cd00360b2c3f9809315ba131c64e83a310da219c2fc872110f227bc29d887310d6199400884fb11f6149c12e87070d7d0536282820f01ff13ec43540c195ba189456e801b104a0b2c3f984f3038a06a44128add003611f416587f309e621a400b81cd057600d42448b8107460fdc1bd89fb094e1414107805504f221ac06086db029a03fc2d6875f10e506a60e58add003606a401c8add0036209416587f309e621a40948877005e07dc1a5885083ef25ac00d41ef8696075e01788508397209416587f30576006c56e82b509e6071603b81cd185d04ee09d846b0071070656e801b0352024c2638ad7157a21e44a2886a827f140c435412995ba006c15d82cb0fe6023c094894710e104a600d82cb0fe6023c01a82bb025234dc159412980360b2c3f9808f10da00cc15d887909121b8c43785a50f8221ac57488510382071443940c98c4a0a0400b81cb019221b4279817110d20d4c0e681d708e611f42c08039027e023c2e681290279075e00b8625016a0fec01a83a314362e0a064c6250502005c06484850f961d1c01c846d08d61b2433782290b3219944dc41cb8c4a0a0400b86b509e60d4c39041c58cca30e401c834b056506f653e886a83730f345d081a90361042e31282810e8a042a0d8c09305ae0ad200dc01b1cc9069600d857a8343006c17c4011803600420b8c01b1441059600d8c1e82c3006c758415b80363aca0a7c01b1ab5050600d8b3a826b006c26e413180360baa08cc01b114d044e00d88be81e7006c17340ef8036212a076c01b0e95037e00d888481bb006c44a40d78036138a069c01b1171033600d88b080bf01ac53b404780be1792005c01b0dd1000e00d800b000621d2005c6650e7a002c348890f01ae0cd2001c01b0016000c009886b0c5603b4077886f10ee3acc1e880f301a621c42d285f301ba037c43480cd059a09ec023892881bf1a444e981c481bb006c2f985a5002621ac388883b0ef6098438186ff06420c7c32d87630ece1b6c3ef8497033629cc4bc845915161a32069c01b01e6002c076869101a614dc0e68c250c1620ec3bd83371c8e09840eb40d3803603cc00980ef07a2002c759887701da0bb4348886b02261b64248849910d22f8c43382cd06260c8418f8a67038a2e5c327857f10761dec3c280dd01be034c1ff84ee8227006c00980ef07a2002c759811310d503ce077800b000621bc07980ec8227044c32780dd07fe13aa089ca6710ed03ce00d801310ee3acc1e886ff002621ac176887707a2196c32e80f90599011e32d804681df002c43640ed8036000c005801310da21bc43b8eb310a20f4416c82470946306425281950b72038e1c2831b02310336594886880171a4400587450e55002e07b800b0e8a0334348865500f621c2067c5a90b56086a03dc013147204ec2b089690496330c1d083770875002e3488003019a1d140058e4700f502d631287e680f7156c41d801310d62144437886904d2033a026c01b1b2e21d2005c691180d000e00187450d22002c3ea87b68017000c3a288fe80071a44331864507fe002c02680b500f6028c00d801305d21c440d18eb310d6000c19684ea80f7013405a800b0e221b9c0d1801305d21d54412404d80261b9c37180e280171a44331864507fe03b406b873d0016013412587310a6e004c43582e9091613aa026c6910cc603b4322804d026a004c56b89330e6201ec1ba80390baa04dc30387aa80f71a44398866301da191402684651bce1952026c911195207ec01c8ad70261002e331869101ae1cf432280ed0026002c39887d501de0d341a88307060200e40a7841708ca1034263852f00f6013408940ef8d22198c06b873d00261b9c071c2e903fd002e331869101ae1cf439981390c8a03b4009886b0c5614dc2b78ad70ada053c0fd80e303de03cc30d86cd0a5e10d4373841d005a0cbc00580ef022503ce1ff80f310a20ba44e8887681e7153c2db8141059a1bfc277886d042e03cc2be886708ee31b20a0c5090dce20aa09cc01b10e904d630d801309a204d421a845d1ab20dd430f85d50dce1ed209ac4d10d9a090410c825f002e0fec1fe83bf06e904c620b8465089a131a076c66311e903363a28244805303340148733142e05845278138805300a400980f705d20fc2066c34d057203b41ad81b502e2033407b869704a63092076c01b069a0acc15c81930052004c435813102ca29d40d28311037a0a4c09a8c2502c203dc33d873301da0682098c141069a0ae409881b88283006c014834d05660ae4124830905261ba209cc1390ac2056a098c34d00520acc16882b9034a05040e58c8f01ee04c43d78ad701860a540d8414197a62a4c47b4131803603dc759834d057206b4014801310d6309409880bd991202f2098c8b3043e22ea076ce0b0bf6176c45d810d114500a60988bc5069a00a415c824902c629d4549887700261c4407b8141113606b464785d506f603b40d184a2826304c443b414183721a5c5768c2508d61ebc01c4131803603dc1898eb300260eea076cad70982309426383e30d3a2602014c34d002600a40a083088053006c098834d0026) (ReplayFast.packedGroup 6 0x327418c814b898e13345dc40098dca1b8c067800902960666439886f066a20920a5cc7d107a211442488210716169c2ff848b094e171413f892680131d1c0fd8201065a0a0410280e104f2002424185990b3e13340a540cf8dc60c84372834907ca0f9c00d885110de21a441d8825019e194c16f40cf8cca1a3c32381e30332122436d838d163a0bdc1f78315019d0666332868f0c8e1d1c0fd82d505ca1c3c359821d0c1e2cbc0cc434986421b9419d83b3067f19943a381fb03e208e2041c3e500360bbc4ae8869010620ea19dc68f0cca1d1c5f282bd0a561c3c6c7848309c20ce6308814286431b8c1904335891619aa197c5990b3e0e44140432d83f60a5a190c6e510e621bc434883b0672209218fc2010799071e09381c68633080425f431189121c743618861038d0c3610d803886130f0c2f68ba111b50c1e1c288d485e30bc4495403d89120e944ff8b35048e00f2040c48901010c0e2458b1086030c042b28bfc860315341e7408381062a2c3f142c18a1e0df2156c201055905b60c5822b02da34dc23e833e84b71cf45148697045618444b98ad70ad2096c3f5422b8e7a252c51484b90ce507c60e5800f050501a61a5813c801300b46c781f100120c2410084af083e03fa004c1f1045601a4004424d849a0b0217cc71107ce073438f42eb84c62142174c1ef01fd0b9e03f8c428553072c325419d833a1dcc1548781010d0b960ea864485c70d0c4b642bf87961792101c4cd17420afc101402783de009c16442db9b76179216ac6a305a90b6632282bd039600b2074cba101d1003e0738d8b001d0b5e2e085c70b56084c76842d583de1912165c0470f8a0a7407f42c9853a0b0e0f782c1843603fa15fc4cd0b210ace070828285630ebc3a642ad83f603fa128c50517e607ea121c2790501067e396819f057d04c624286cf0d92088c312825e81671d1c2428dc102621f843678251016504c63a384851b82096c12180b3890a1d1c37282b9056204c4059869e854700e46dd8b76806f00dc23f86990d9e1b24111861104bd088601b80350d32181c6c88aed07621b341e3825f044226dc2ea429f8c0e0a7a14ec1f703fe00b214bc0e7043e0a0214ac47f0436167a10cc21904b218fa149c3430edd095e1bb8b7a8207080407f8281020633a44b284c706ee32741e5841e83db04fc140843904ad058e01c81ed17fe058a13bc9b104ee26d20b1c2790621030e39e87210186285a019c03302c601a2145c8d30f3e169c48c89d9000a0dac4f785e10bee1e720dacc77069206d409882b084ef08a434d8d0a849f234c119cb3d0db5035e06b84be82bf36cc6d88611035a190c04d815f03da370c03842298482078401c420b875e2e020ddc745085506a639f862e8307143c5eb407b8d421cfc5f8807b18b1052639e81a90e41045e4b481168283183c1194123836608ca085c067030503260948038815732d4127855480272094008801b15ba0b2c3f98013037221a2009c01100362b740098871104a0b2c3f9828b057612ac05588670c4a005c23884d7090a321c23683b9158e0324114810b10f22e043f9847108ca11b424284d7002e18941fe8543024a12240168123072e160a092c14903fe166a091c7f309ae0a2c4f784b710e601dc1f98149159902ae008801b104a02ac07a80f703ae21da055c011003620940a082cb002621c456e87f3051602ac24485f9029e1b8c43785a5125609dc36d40ab8bf215dc0dd8879024a1b541c184b5015615340918a5a824b17e44e48a1f0752049405586890416177a0ddc0670006124407b81ba85170e8c61a8471069e21a2067c6d5019d00fe2fb803e80e714f4039400f9952003a054c73d015101be169806e804f009c2fe400989ca0022141c50110d50a0627f886a84f73ae443542799cbe21aa129cd4510d5093620a886a849714a443540db81b621aa070c0e110d5039e073886a8493103c43542458a4e21aa120c56710d5087e2ab886a8437154c43542018aa221aa0ffc52510d507ee291886a83ef148443541ef883221aa0f0c56310d5075620d886a8397104c43540cf8dae033a011c42f004500fe002803e80eb0b0403a41c98df2237a0b0c16103a907160b08ef483871cd425841c182c237fa028c48b00a1022e169808a81a305b4068404f8c1e013a0d8c61708bd063e30481c882db185c27c416b8c1207820a6c4cd031d04ee3128280825313240b540f58e7a1b1a06ec00310f103060b680ee80af0b0c06e401395ba006c00982bb00362b7441282cb00ae1fca009cdbb18a9004600d8add104a004443881ad05961fcc62a86c51b7621a415b812903de21da008c82500360044399815b02e20fd4009886b00061c8456b887310d216b424881290db619a41318a1710a1004607a8011029a21a2008c01110da030443385f918a62e7409d886b0d0e1e820a6c82505961fcc4368add003635c40d88337038104ee008882510da030443385f90596006c14d83ad14b6314c4e4886b0daa125400984b510f2048c04240f58022209406085d705961fcc56e801b0576327407a846b07a6053443e813b1ae10536428802f10ee053443c873d03530fd456b414d829a386a07ac011003603d443b872110f229bc439814d8cca1c6c33d864481eb0044412886d0596006c37c802f10a2053443c80f514de)))) (q (q (ReplayFast.packedGroup 6 0xc0a486970152285c0b681af00ba006c43940378012000c00480670e221b94412804900a2122c70586db006e0f92028c1a31c160762024c00900ce012424586e5007a209439e818b0d2e28a401b825b0efe1ab41f280f312d2027c00e86db1c8a12ec25e8b8310da141c3c84049807a002411580090dca209401e801100921b5c0c58a29066e391c1a881670f4e3c2c308813503263774079801d01422e0c0ed82a10da50126004871103461b940ec8824807b002407a8009000600f4372800900ce382c02483e5124d01260048037007a382c37280090e22068c07b86fa807b00246ed800900ce122c03d807d0dca0f940d486550e7e1a5c51486ad0a6e25a436d8b251262391201bc73d01f500ae2af85611a6e36b2009c5070a76122c27b8d01006e128c275823f0a8e0d9416740098dc6004c004813910f221bc3e0886c80271b8c09c8013001205c4015803d10f221b4437885100a221c45438d1d0dca00444128263009101461b78ab6807b1994007803d048a07c201ec6491b1e0c2c187834b03ea00e401681ef04960aca015c879001205c43728011005600f41f383e510da21bc41d882510a221c42d282a115d22a1c6578d7e807b00ac00481710dca0044009886d10de20ec412887104c200f41a18345009316942f98caf0d02093a01fc28112c20c2a01ec6650e3a1c7c33d853705ca32a4121824b05b100ae00481710dca0044009862b0bae00f41f382ef158a020c29b84ab10da20ec4288541005500f600986650d1e19140e582e5001e2f9465482d91b1e0c2c4b0824b048500de2898428804721b4434872710e1004e3718139002621e200dc0370a62169c3408b050db6099c5eb84a704fe381200ac48f091a1d8c63187bb160a24ac01f4013802600540048171047e21b4439886f041e0144580857d09ee0e7a009c015001205c470d8023053621bc43985a7001221b400a81710e3e1c6c11f867b0d0600f4434801b0dca00441428013035a17fc6d48866807b08fc24486c3167e2e0436d8ae311a6261c138826f007a02141b1839f014a1602011c86f002a20ec43985a7001221b40b8871b047e2a24341808111a621a43728011104a098436d8b3d0d0205bc2ff86010cee219c06c880c8037005400481710e3e0cdc3728049017e08a200ac009002a14ec4364015801205c400a853f0a82006c705887310de21c433e85f30bb238fc73e823b176e008c4c3828b05ea079c11940239afe016a00dc01b002a150429f853d0a6e00240b8887310de169c3728011104a008c38e806510760114024847916d2123459e879f0d5d01962d3834304c21da43ae88d30db61e0c3e3848d167a27640b78c5d02ba065c5c382a480470044412886f10e6169c2a0853f0a7a14dc38c86850ed2234c3c180231076011402484790f7e098c59e86c502de19da011ca3104da01dc011808680932144022c045034a06d404d8dbb00722d141e580d6806f2774032402b95e2000403b80238146069200dc00903990056004886c8027209454387bf04c62c7434086c5070205dc33b40098272002401586e30dca1d1c011801510de21c44288825002617cc2d28263014e1a04574817702ea2c742458489160a1d8c40681fb10d20f740dc82010512186200ac6e30dca199431587470df20cfc48e848b10de21c441280130be616945df86db0606017402482670e1e0f7c1898d8f15fa084410a8483125617141488867070a018c098874d0fe60054349801b09ae02d44064023801200ac37186e50c561d1c37c833b06de035456e85f10c1e21444378825101a219c58e817516160b1c5938b31051a008c57e402b90f21b8c0158e0b006e052c01b802b1c160bb4372887310de21c441280130cfa17cc24586db0d0214c402e80b104ce27a4201876d046a2462058c05d06060196298876280bb122c2878064809314142958251094608241c2805c806f00ac70580090e8e07ec01b8201055a0a041e683ff062e167c241804902061c3c327887102aa21ca024c1fb0e8e033c11c40378dca00ac70580370fa2209201bc02b001200dc439886f10e221a4433867d0be6284a01bc1fb0e8e033c3878d8f09060cb4197821b016600e2015c009006e00ac372821d10e500de01587470dca07ec102803704020ab41e6828104ae0c5c263829501360a8a01bc02b0dca02c2015c6e50056122c439886f104a169c01b805310ce0e2c2ff82f1124d00de2d386e5104a122c4348037101a18040ba87ad04ca099c29885c503061aa201bcc55006e0d2c6dd40378e8e184462a81ad18ee36ec2f582b9056e05ec0958661179214ac0d0402b8dca1d1c0fd832d1b763154067870f0652363c01b8227090600ac6c382a30092178c727816504921122067c32d03f6239438580e100420c34140400982721b8c067800903c61b941d9401b8992199448e812901d1002600486e50cca033c3a3868f06762f8c32386e30d6617c430883690bde0e8c428801b10de2094433880d071605d426d8bbf14560dfc58a8b0b07b610b402e414b8dca2144412848b15d1002600480cf0dc6052c37283e5033221145588848843b21bc4288825091620120a5c7470dca07ec10082ad0502081412b814b097d081652a82fc80131b9437180cf0012078c705883b055e20920f1c74703f6080415682810512) (q (ReplayFast.packedGroup 6 0x1e43d1878b06ce05145d785c4809305c4438886f10a221e443685f300860032023c275001500de10081bc806b0d042a4403383ea0a72014c297058600e2013c54d06821c7a006c51b150e04ba005c027005200343a286970016181c1f0862e805f1a5c3a2817f090a034405d842a8053003401380f7001a20940018067091621c43978872804f02a4006882500ce0464031401f80ae03040e68a190ff5003600688248037040c00c400d8206003403180a88033028c063400d8016006c303800d003e009c081802f0052087c0738019052e04fc28281ff174a32e408d87030ce2175418980328033039c10f80350016121414b81f703fe0a74338813f006e0064050816b083d00de303825d030e044452185d4805300bc3038dbb005200dc0ff829d0ce201240348038806f00a46dd8065004e181c10d8036805336ec303848500520a740c0825904ba1d843d3811680531214023801902d600a2023c6f51af2086c12681a7048500be0138607005e087c0738047052e04fc0ff8ba5197219c42ea812b006728ec0194047828e039c10f80350c0e121426b818f024a166c33881f7053a2f241a580470222107c09f402f8c0e36ec0178049007201940ff829d0ce201a612c86cb0b2a1b32032cdbb0c0e00e401380370162181c338811d02a10126013860708fe086c01b81ff053a19c40c08221008f088c10c4037808e03fa017c48509ae063c014c7a70051009e30382011322009c13b802901ce0a5c0f681ff0d1e198c16c40298c0e045c0b140278c0e2644100805b18ee00e40738297027e07fc14e8cb90655006e09c8879104a007c1768103004e006c43880a910d221cc0e185ad0cfa2d3c61b826504ce12b44f583110ec60ac42f0401b90e202a40138103003e0bb400d802f0536219c0148872803700340138103005e0a6c04288730e06006c2408c4514de08bc0938774805f386c256883b10e639f41308075090227ac4978bbd02aa1d8a013c00d0016007c0178103015212b43318027123a00e410f800f006e0a04022829d0412019201bc0270072087c01b40458c9200e410f8147011e01a201bc8690fe6273c2828036805f198c013800f04020a0409f81ff053a075416c81f51b1637c40ee40298bf216b41c1814e803f20940eb80a88027080416180ff193a0754263809b0f6601c2006c13910da007c00680a90bae05c4017400d90f202a400f80130016056c006807310d100360768171001a027441281c10c9e029c014400d8c0e012414f82410019004e43c8171003e02a400586070b6e056c009882502b6002c0228099019a02bc43940998c0e25dc46685151b7614b438180e713050116547836f0a2a23cc0324013932231dc1148039008a039c140813f0a0a03d421c80d701e220946588703042e004c014c83b005221ca006c0e7013200340f6402f819600bc41b40af89ee00a405781e8819b131401484368197142429d871b047e13dc59587e303d2032a024c00f0c92033402440638a1a122c345401f803e04e2017cb07018d007e43c886d005e05c400f80a880931924024803901ea0d2c185401f801616dc4e688250a2a1c0c1898217165613dc17684ad04fa21c40398869002621cc73e85ad0cfa1c5c00f40138c56004c636800f085a10c42e9857d095214dc02a8063027e1fcc0ea82e0805f00bc054815b8a2a07120aacb050336178200fc92f0052007c4c3848d0f8608dc4ec402f905603a40178858803f2a3c00f815480532a3c4f5801f0051008e011887282ab27ac3b1414f988a29bc0e389e8814f1a3c5f28645014e1bc419c40298ec62a243b2871b0e3a14fc1494009801200a20a5c0090d75052600481de828700242c2413580120e62098c0091d45046e004811a8183002406041158012045202bc00900ad04ae004858e8253002475e41198012056a089c0090665040e004814e81eb002455540ed801203b2079c009109903be00488ba81d3002445440e18012232206fc009112d035e004853481ab002433c40d3801222ca067c00910c5033611480c383de04fa05fc735016b02d418e8c48816b1cd402185f30b4a0e0c38a859715d6152201ec03d12a902ce36c82710d862f343ae88d315061f1c1b88750814f029c36440b1808e0aca054c00910ed012e3278c890d1e191c322804b0c1e1bc40e78142814f1bc432240a5867a2ff40db40a18d1e027e242860f0311021e242860f0d910216282850d04022e3c03e40838d1208c2040c9ef13d2311411d8bcc801f038454b800e80fb080426484850b360c5c140407b8e8a1a5c001860f09ae121405d86d10d92158411289b90b3101de3478611089e2894101406590d212240e181d10d8623bc46980751075017610084c080170024005405b8402236a009c7390025006e264801a80a309a42d28d1d0db609b4246819c809308a401b403d989a261a01bc2e90502039c01c401b8bba0322008cab3131a14dc5d280fe80131b8c00880090006044c00d80d3007a1b944128067006e052406182eb08e900de06980ef04c211d200dc009007a0044066873d03161a5c356806702322c043cd80de802300dc01e801110de0024372882500ce0174245800302921c8452280c30a6e1b6c131828704ce0d1c42e85071602082c228401190de002401b86e5007a004441280670e7a) (ReplayFast.packedGroup 6 0x54c05480a310f2040c018801d00b201543478035040e02440a3808f00de0ad40758a9703660b940354035843600d2018c00b0576183c26b87a70212048c1038147011e0cdc062806b077a288c2f24015801a02a4434807110f10036005800500020aec006815315e602ac3218a530126252403d400d82be002a002c00b020600341f38879000a1b9c225400580161b9c0058001002a387402680a9099a06fc162887110de17cc063800508e21894046805c802b12ac054801300020b14428887110de21b441d85150e3e13dc29f8050801b040c00082bb009200540a98879029a21a4054800b0dce21c45a7885110de010c00640158152002c081801510e221e401885f300d900c600586e710a221bc0188868802b002c37388710b06012443c8871020601d443881bf002a0016433804710a221bc2d2892b070e010c05686b7025e07ac575800502ae1c7c09082fa802b005426488731df60c6203ac851016a21ba039c86900e301cc4364049809202a2036c6e710dd0126009804880b31cd40634031808600c201ac1ef027e0ba40828acc800302a400586e70001009e2888034800300040138055991221cc4338d2710dd014e12a8866807702dc55d402d9c0e2eac6938114804b381c2ff8baa800300040018103004e0094437804300b10096429846310b500460058a970d1e184463b8991144a1e4c01c806d03210006005810b004e01e4016864f0e020004042857700762a5c012883b03fe019c428801110f10096078885100160c4c0d7831b10ce21bc406838b070e2f6c593802500aa05a43e6829916320b4c3f9402d8076000403c80270d1e19143238ba500ea000434782e50076009c3228ba50396191c16a8079010a27dc151802d012a087c1408e990a0a01544378b2110cd00ee01d800b0216019c000862b0bae214441d805310f100ee0008079004e06bc042831f0076193c54b80f110ce21bc3f9880d070e01c43a7403b8016000403c810b004e021442882010d1e0b54322864705ca072c01682810a0a0a7443787030dfe07cc32d831d10ce203401d8b31120e1234631402d85ca021c0168ec303e609ec01c408785ca036c6798252810b019c076804b038101ee0058555196a06cc4b4806b1d3501e6005810b00021a3c033802706de184406e835900f601e45628537059502063478611059501ee308868f0bca1e4c63b8a25166e08a404b827b098204f474c82810172164c083407586d217ba038cbdb164e16a417f405384d20292017c1e1171d009e00580010c1e01c4242802700061a5c3a2817f005e02ec18480870da206c403d8561037608941ab812d13720682013c10300ea193c37f802710e6004c3ee8080804f0004013805310760f9c3078be301ca0a9a013c0750c9e040c682800b00e21214029800100ea0aac26b80270c9e040c6828a970206049429b8ac510f101d60058001010a040c03880a100ea002c000808500e2028402d80278dce32240818873004e1bfa042c103010a193c04c887301121bfa04dc00b090a135c37382dd002e06141fe844501a90266005808500a60f9c08180710002175c3158be301ba2a5c1c782ef10760a9c11e83011b19021600581030dce0214644887302020226286808182060004038805b004d013e00584850c1e135c16e801708e2344402783bd010201ac044408580e21214000860f0222097434784270c8d02066dd8bef0071014e00586e702060004038805301023224080850d10e6009e43c870101fa214418d8869004e122408f823f0d0a0794099408180fa040c34780810a1a1bfc327809e8103183c5d981b3021228ec1de809500fa087c13d80a105023a640878a9680fb002c0d682d1028101c6005807100ce000c08c80759a0a1b9c644407180e201d403cc17105f221e2038c00b01da00040e0864f00e2183c347836f1a161b2c3f2825e80eb002c0008be300e31b9c0b04001800202a2034c745090a189426b8471002e197c1fe83730ac23a7a015c7450056067a000c0130002019643785f310e1000643880010006382c644806709161b6c428826f10de04d46b982731826038c382406380ce018608c80bc806b0c7438240018002004e373800a80030004081803501de033c07080d301be16940988c37048e004a01ac87910de21c408180010b4a17cc1ca885110d200c601380ad025d004e2f985a502e609c436186291a3a020418380b2801b009c05685968003040c437887910e2004c0188851095617cc0218001001a00d441d4031802612ac07780cf01c2034c01880f30b4a15dc13486db091600d619e8269006a2aca02cc059018d00d65f3895d0069015e02380f9182900d65fe87788027004c0544015863e018c03e81ff152d004e437887910e2040c01a871510a2015c64480bf0be61c5402b864f0b4a0e54255806100c6004c2828703101a219c18e8015120d018e26485dd063201746c5847a80c3002c2d282d100c2219c009838b19221414254816906da1c0a030c4c90c4a12142ee8da301910166245850d1826091c02c806080af17cc2d283950e0235cc18e83850ec606ac1824035809202a2000c035017e151c422822d04d20cf465d80010b9e01e2018c17101de033c07080d301d203cc09485f30b4a09a417189450e3a25746228a8719762bc401887690002))) (q (q (ReplayFast.packedGroup 5 0x14081802f006a1bfc080864f014100d60008505003a3224380803310de18044064033991221bc014c02910e500be000802f00631c0c0808313005b003c016801c805f011c2fd800105da141400e886f1912382c1ee8701072a147c191401d8016003c00e402d80660c3a00bc1030146031c43c8023005a21e400d8017004500a602385a70dfe03f400082ed07ba0e541914023805632244e6886c802f0004039800b05a62bcc0178dc8800b02a400d80a902060014011801700a600040128c89037e040443780470a3a1c0407e82d7035605e41c58385094207e4109883d18de1b6a012c00b02fa003c14e801d850600a40e5828e802f002c00282dd002e189400e84d7090a11c40c283fd06e60a741988025158e03fa012c20101fd008e0058001000a06fc081831f011600c40118035004a00ea01ac00b05ba1722012c04719121c0408080fd1c1638c413985c3072a1d3c0d58ed1110622040ac892e8047002c0be800f05920112002c023006a21e4081802b000a0094080400580020bb4002402b8002004400ac00b001e00aa008c1030002003c008830f00420c2c19b896106be247c09f81370cf6005201ac023005b040c43c8027005900c600582dd0be206341ec402d991200b408040278002003c3248011004d008e0118878802b0754320801505b1008e0118c891a1a21b2011c00b0002003c011802b83fa174c19386670551008e0058001001e040c01182dd00220084185896106be04b409f813703aa017a011c4f300fa04ec02381030146008c44c88b50292068c0a183ab0cba16e44fc81950ece01043be40238022008c013c001001e0c2c19b834b0e3e00e429b80c28023002c0008313064e0b340e486670a0a07c2002c04702e204040e48e07175603f421b85a7072a0e24191400180161b9c054800b000a00440018c89000201340a9802b000a019c08c8d048023002c37380a9000a000c02a8011006200140338003029602a40bf8e0b10e62144286848b004e1c1436d831b04e209bc179840309e100c6002800300c602a2008c011015200140018054802302a40028067000601a4030400d80060582002c00b0dce0004006800502060f9c43c80110062387402680a9003a0b1402c871f0a6e020402a40318016000470e804d003a02a403b86e700a900760058611071e013c54b809a8023003443c83e70206001407682f9001600740008e1d009a1b9c00082bb1446002c3088793144a01ac008811308821dc414c40118c2200c436886c904ba004406a4031857e121a00ec0011c3a013406c82f8802b0d54005400d80161b9c00580010576001400683ed002a) (ReplayFast.packedGroup 4 0x404380850506260064002c00502021474644870101fa005c2eb800105da21bc3f9883b10d221cc006807f0912169c106826b096e09b4003863a8033005c03e80090be200041e1801901ce0b6a007c00f002d0066010803e802f004c00c400b80120004315800b0a1a031c2498c151a0a005c21885bf1a91006603280098026002200bc48b0581002600480a88017005c005802c8013002403380010023000c01740098206002464480110e01005600288790fe620ec1738868802300cc004c02900320024000868f057a005400b80ed00961bfc0a480270021006600d8009001f03741b78001004a00aa004c001001e006400180090e66019c07d80f70e76001400f4019801e019c00187dc801f003c081886f1c16322400082ed0dfe1c041ca83dd01fa0032007c035003200040078023003a00c414e40358206006c000800f004600dc018c00b03a5008e43c8103004e008a017c0f700c1006608180188053040c00dc50d0dfe122c286800105da1c0c25182170862015a00cc00510f21fcc43482e7000a000417688790fe621bc43488710a8e020c01e400d808e0c8a005c325001500160098005000203dc054800d0009005e14e801c800b004c0548103000a006c00b8019000200c443781af0002141400e8c8900521c0200dc01b002e)) (q (ReplayFast.packedGroup 2 0x240d783d7002e21e439a800b19122734080800d0a0a143402d8005002e00242f88001052e0422006c00911421804409400b800e002443c8735035e005c5f1800b00e5001e0098001000e00440334007800e003408187dc801b001c00b800906de00545f18052800f0024029800f1912040c00b83d700fa) (ReplayFast.packedGroup 0 0x1390152004c0038001000a019c07b8003023204340064005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457642 : (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) p2457642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h42 h44 h58 h59 h61 h96 h120 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),Z1860,Z2662⟩,⟨⟨Z490,Z4107,Z490,Z490⟩,Z1280,(R u120 Z2049 120),Z2819⟩,⟨(R u70 Z664 70),Z1456,(R (R Z2327 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u190 190)⟩,⟨Z875,(R u42 Z1698 42),(R (R Z2460 u44 44) u176 176),Z3425⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4048,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1095 70),(R Z1902 u69 69),(R u120 Z2690 120)⟩,⟨⟨(R Z526 u67 67),Z4140,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1344 u59 59) u155 155),(R u42 Z2135 42),Z2843⟩,⟨(R u7 Z701 7),Z1500,Z2357,(R (R Z3236 u59 59) u191 191)⟩,⟨(R Z924 u3 3),(R (R Z1745 u66 66) u106 106),Z2486,Z3519⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4068,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2736⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R u120 Z2899 120)⟩,⟨(R (R Z760 u8 8) u32 32),Z1550,Z2392,(R u120 Z3295 120)⟩,⟨Z954,Z1778,(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4087,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u57 Z1220 57),(R u71 Z1993 71),(R Z2777 u56 56)⟩,⟨Z616,Z1417,(R Z2273 u106 106),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u65 Z821 65),Z1640,Z2418,Z3352⟩,⟨Z1003,(R (R Z1825 u44 44) u164 164),(R (R Z2620 u59 59) u179 179),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R Z1876 u5 5),Z2676⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R (R Z1291 u58 58) u154 154),(R u57 (R u42 Z2067 42) 57),Z2824⟩,⟨(R u70 Z673 70),(R (R Z1476 u89 89) u125 125),Z2332,(R u122 Z3197 122)⟩,⟨(R Z892 u66 66),Z1705,Z2468,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4053,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2697⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4145,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2847⟩,⟨(R u71 Z714 71),Z1516,Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨Z929,Z1751,(R u57 Z2496 57),Z3555⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4072,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1148 71),Z1952,(R Z2750 u125 125)⟩,⟨⟨Z578,Z4167,Z578,Z578⟩,Z1390,Z2254,(R u120 Z2906 120)⟩,⟨Z778,Z1571,Z2398,(R u120 Z3307 120)⟩,⟨Z978,Z1786,(R u122 Z2578 122),Z3689⟩⟩,⟨⟨⟨Z448,(R (R Z4092 u32 32) u96 96),Z448,Z448⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R u120 Z2783 120)⟩,⟨Z625,(R Z1426 u96 96),Z2283,(R u122 (R Z2998 u106 106) 122)⟩,⟨Z845,(R u1 Z1650 1),Z2422,Z3376⟩,⟨(R Z1025 u5 5),Z1833,(R Z2643 u113 113),Z3868⟩⟩⟩,⟨⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u6 Z1073 6),Z1884,(R u120 Z2680 120)⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2076 57),(R u120 Z2834 120)⟩,⟨(R u70 Z679 70),(R (R Z1480 u89 89) u125 125),Z2339,Z3211⟩,⟨(R Z897 u66 66),Z1720,Z2473,Z3472⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4058,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2707⟩,⟨⟨Z557,Z4150,Z557,Z557⟩,(R (R Z1370 u89 89) u123 123),Z2188,(R u120 Z2886 120)⟩,⟨(R u71 Z723 71),(R Z1530 u96 96),(R Z2378 u106 106),(R (R Z3263 u123 123) u125 125)⟩,⟨Z937,Z1763,(R u57 Z2503 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4077 u32 32) u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2758⟩,⟨Z599,Z1403,Z2258,(R u120 Z2910 120)⟩,⟨(R (R Z791 u72 72) u96 96),Z1576,Z2409,Z3319⟩,⟨Z988,(R Z1796 u67 67),(R u122 Z2584 122),Z3756⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),(R (R Z4096 u32 32) u96 96),(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u57 Z1235 57),Z2005,(R u120 Z2791 120)⟩,⟨Z633,Z1430,(R (R Z2301 u61 61) u173 173),(R u122 Z3092 122)⟩,⟨Z856,(R Z1661 u161 161),Z2430,Z3384⟩,⟨Z1035,Z1842,Z2647,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4043,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1892,(R u120 Z2684 120)⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,(R Z1316 u89 89),(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨(R u7 Z694 7),Z1488,Z2343,Z3231⟩,⟨Z907,(R (R Z1741 u66 66) u106 106),Z2482,Z3500⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4063,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u70 Z1940 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z566,Z4155,Z566,Z566⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2892 120)⟩,⟨(R u71 Z730 71),Z1545,Z2383,Z3270⟩,⟨(R Z947 u67 67),Z1773,Z2547,Z3641⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4082,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u120 Z1193 120),(R u7 Z1977 7),Z2762⟩,⟨Z609,Z1410,Z2268,(R u57 Z2928 57)⟩,⟨(R u1 Z800 1),(R Z1582 u96 96),Z2413,Z3325⟩,⟨Z995,Z1800,(R (R Z2615 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z477,(R (R Z4101 u32 32) u96 96),Z477,Z477⟩,Z1272,(R (R Z2034 u8 8) u56 56),Z2804⟩,⟨(R u6 Z650 6),(R (R Z1451 u61 61) u157 157),Z2317,Z3158⟩,⟨(R Z866 u2 2),(R (R Z1687 u105 105) u113 113),Z2437,Z3390⟩,⟨Z1043,Z1849,Z2655,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1054 u69 69),Z1869,Z2663⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,Z1281,(R u120 Z2051 120),Z2820⟩,⟨(R u70 Z667 70),Z1457,(R (R Z2328 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u190 190)⟩,⟨Z876,Z1699,(R (R Z2461 u44 44) u176 176),Z3427⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4049,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1097 70),Z1905,(R u120 Z2691 120)⟩,⟨⟨Z527,Z4141,Z527,Z527⟩,(R (R Z1345 u59 59) u155 155),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2844⟩,⟨(R u7 Z703 7),(R Z1502 u32 32),Z2358,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z925,Z1746,Z2487,Z3524⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4069,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2742⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,Z1384,(R (R Z2220 u105 105) u123 123),(R u120 Z2900 120)⟩,⟨(R (R Z763 u8 8) u32 32),Z1552,Z2394,Z3296⟩,⟨(R Z973 u148 148),Z1780,(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u42 Z437 42),Z4088,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u120 Z2780 120)⟩,⟨Z618,Z1421,(R Z2275 u106 106),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),Z2419,Z3372⟩,⟨Z1004,Z1827,Z2630,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),Z1880,Z2677⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R (R Z1292 u58 58) u154 154),(R u57 (R u42 Z2070 42) 57),(R Z2829 u56 56)⟩,⟨(R u70 Z674 70),(R (R Z1477 u89 89) u125 125),(R u42 Z2334 42),(R u122 Z3202 122)⟩,⟨(R Z894 u66 66),(R u42 Z1707 42),Z2469,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4055,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u6 Z1920 6),Z2700⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4146,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1354,Z2170,Z2849⟩,⟨(R u71 Z717 71),Z1517,Z2369,(R (R Z3259 u123 123) u125 125)⟩,⟨Z931,Z1752,(R u57 Z2497 57),Z3583⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4074,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨Z579,Z1391,Z2255,(R u120 Z2907 120)⟩,⟨(R (R Z786 u72 72) u96 96),Z1572,Z2399,(R Z3313 u96 96)⟩,⟨Z982,Z1789,(R u122 Z2581 122),Z3690⟩⟩,⟨⟨⟨Z450,(R (R Z4093 u32 32) u96 96),Z450,Z450⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2785⟩,⟨(R Z627 u69 69),(R Z1427 u96 96),(R (R Z2297 u61 61) u173 173),Z3052⟩,⟨Z847,(R u1 Z1653 1),Z2424,Z3378⟩,⟨(R Z1027 u5 5),Z1837,(R (R Z2644 u113 113) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4040,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1886,Z2681⟩,⟨⟨Z510,Z4127,Z510,Z510⟩,(R u122 Z1308 122),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨Z682,Z1481,(R u42 Z2340 42),Z3219⟩,⟨Z898,Z1722,Z2474,Z3488⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4060,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2713⟩,⟨⟨Z559,Z4151,Z559,Z559⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2887 120)⟩,⟨(R u71 Z726 71),(R Z1531 u96 96),(R Z2380 u106 106),Z3264⟩,⟨Z939,(R Z1768 u3 3),(R u57 Z2505 57),Z3611⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4078,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2759⟩,⟨(R Z601 u5 5),Z1404,Z2259,(R u120 Z2911 120)⟩,⟨Z792,Z1578,Z2410,Z3320⟩,⟨Z992,(R Z1797 u67 67),(R u122 Z2587 122),Z3757⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),(R (R Z4097 u32 32) u96 96),(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1237,Z2011,(R u120 Z2792 120)⟩,⟨(R u6 Z641 6),Z1434,Z2304,(R u122 Z3093 122)⟩,⟨Z858,(R u65 Z1670 65),Z2433,Z3385⟩,⟨Z1037,Z1846,Z2649,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4045,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),Z1895,(R u120 Z2685 120)⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1322,(R u42 Z2122 42),(R u120 Z2839 120)⟩,⟨(R u7 Z695 7),Z1490,Z2345,(R (R (R Z3232 u59 59) u61 61) u191 191)⟩,⟨Z913,(R Z1742 u66 66),Z2483,Z3501⟩⟩,⟨⟨⟨Z368,(R (R Z4064 u32 32) u96 96),Z368,Z368⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z567,Z4156,Z567,Z567⟩,Z1375,Z2201,(R u120 Z2894 120)⟩,⟨(R u71 Z732 71),Z1546,Z2385,Z3276⟩,⟨(R Z949 u67 67),Z1774,Z2548,Z3642⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4083,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u120 Z1196 120),(R u7 Z1978 7),Z2770⟩,⟨Z610,Z1411,Z2269,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z802 1),(R Z1583 u96 96),Z2414,Z3327⟩,⟨Z1000,(R (R Z1820 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z480,Z4103,Z480,Z480⟩,Z1274,(R (R Z2035 u8 8) u56 56),Z2806⟩,⟨(R u6 Z651 6),(R (R Z1452 u61 61) u157 157),(R (R Z2323 u105 105) u125 125),Z3172⟩,⟨(R Z868 u2 2),Z1693,Z2439,Z3413⟩,⟨Z1045,Z1850,Z2656,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4031,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1055 u69 69),(R Z1874 u5 5),Z2667⟩,⟨⟨(R Z495 u3 3),Z4110,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1283,(R u120 Z2054 120),Z2821⟩,⟨(R u70 Z668 70),Z1462,Z2329,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z882,(R u42 Z1701 42),Z2463,Z3441⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4050 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1099 70),(R u6 Z1914 6),(R u120 Z2692 120)⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,(R (R Z1346 u59 59) u155 155),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2845⟩,⟨(R u7 Z704 7),Z1512,Z2359,Z3247⟩,⟨Z926,Z1748,(R u57 Z2490 57),Z3546⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4070,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,Z4165,Z576,Z576⟩,Z1385,(R Z2221 u123 123),(R u120 Z2902 120)⟩,⟨Z766,Z1553,Z2395,(R u120 Z3298 120)⟩,⟨(R Z976 u148 148),Z1783,(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u42 Z440 42),Z4089,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R u120 Z2781 120)⟩,⟨Z619,(R Z1422 u96 96),Z2276,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u65 Z830 65),(R u1 Z1647 1),Z2420,Z3373⟩,⟨Z1019,Z1828,(R (R Z2641 u113 113) u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4035 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),Z1881,(R u120 Z2678 120)⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,(R (R Z1293 u58 58) u154 154),(R u57 (R u42 Z2072 42) 57),(R Z2830 u56 56)⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u42 Z2335 42),(R u122 Z3203 122)⟩,⟨(R Z895 u66 66),(R u42 Z1710 42),Z2470,Z3469⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4056,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,(R u6 Z1921 6),Z2704⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4147,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1356,Z2181,Z2850⟩,⟨(R u71 Z720 71),(R Z1528 u96 96),Z2371,(R (R Z3260 u123 123) u125 125)⟩,⟨Z933,Z1754,(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4075,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨Z580,Z1395,Z2256,(R u120 Z2908 120)⟩,⟨(R (R Z789 u72 72) u96 96),Z1573,Z2401,Z3317⟩,⟨Z983,(R Z1794 u67 67),(R u122 Z2582 122),Z3696⟩⟩,⟨⟨⟨Z453,(R (R Z4094 u32 32) u96 96),Z453,Z453⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2786⟩,⟨(R Z628 u69 69),Z1428,(R (R Z2299 u61 61) u173 173),(R u122 Z3089 122)⟩,⟨Z849,(R u1 Z1655 1),Z2425,Z3380⟩,⟨Z1032,Z1839,(R Z2645 u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4041,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),Z1889,Z2682⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R u122 Z1313 122),(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨Z686,Z1486,(R u42 Z2341 42),Z3220⟩,⟨Z902,Z1725,Z2475,Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4061,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u70 Z1935 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z561,Z4152,Z561,Z561⟩,(R (R Z1372 u89 89) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2890 120)⟩,⟨(R u71 Z727 71),(R Z1533 u96 96),(R Z2381 u106 106),Z3265⟩,⟨Z942,(R Z1769 u3 3),(R u57 Z2506 57),Z3613⟩⟩,⟨⟨⟨Z421,Z4080,Z421,Z421⟩,Z1158,(R u7 Z1974 7),Z2760⟩,⟨(R Z602 u5 5),Z1405,Z2266,(R u57 Z2926 57)⟩,⟨(R u1 Z795 1),Z1579,Z2411,Z3321⟩,⟨Z993,(R Z1798 u67 67),(R Z2590 u113 113),Z3810⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R (R Z4099 u32 32) u96 96),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1269,Z2016,(R u120 Z2793 120)⟩,⟨(R u6 Z642 6),Z1439,Z2306,(R u122 Z3094 122)⟩,⟨Z860,(R u65 Z1673 65),Z2434,Z3386⟩,⟨Z1039,Z1847,Z2650,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4046,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u120 Z2686 120)⟩,⟨⟨(R Z521 u67 67),Z4134,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1333,(R u42 Z2124 42),(R u120 Z2840 120)⟩,⟨(R u7 Z697 7),Z1491,(R u42 Z2346 42),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩,⟨Z916,(R (R Z1743 u66 66) u106 106),Z2484,Z3505⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4065,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z569,Z4157,Z569,Z569⟩,Z1377,Z2214,(R u120 Z2896 120)⟩,⟨Z735,Z1547,Z2388,(R u120 Z3292 120)⟩,⟨(R Z950 u67 67),Z1775,Z2551,Z3644⟩⟩,⟨⟨⟨(R u42 Z431 42),Z4084,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u120 Z1202 120),(R u71 Z1988 71),Z2771⟩,⟨Z612,Z1415,(R Z2270 u106 106),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u1 Z804 1),(R Z1584 u96 96),Z2415,Z3328⟩,⟨Z1001,(R (R Z1823 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z481,Z4105,Z481,Z481⟩,Z1275,(R u120 Z2043 120),Z2817⟩,⟨(R u6 Z653 6),(R (R Z1453 u61 61) u157 157),(R Z2324 u105 105),Z3178⟩,⟨Z872,(R u42 Z1695 42),(R (R Z2456 u44 44) u176 176),Z3415⟩,⟨Z1048,Z1851,Z2657,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4032,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),(R Z1875 u5 5),(R u120 Z2674 120)⟩,⟨⟨(R Z496 u3 3),Z4111,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1286,(R Z2059 u72 72),Z2823⟩,⟨(R u70 Z670 70),Z1468,(R u42 Z2330 42),(R u122 Z3196 122)⟩,⟨Z884,(R u42 Z1704 42),Z2464,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4051,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z2693⟩,⟨⟨Z538,Z4144,Z538,Z538⟩,(R (R Z1347 u59 59) u155 155),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2846⟩,⟨(R u7 Z706 7),Z1513,Z2363,Z3257⟩,⟨Z928,Z1749,(R u57 Z2493 57),Z3550⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4071,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,Z4166,Z577,Z577⟩,Z1389,(R (R Z2222 u105 105) u123 123),(R u120 Z2903 120)⟩,⟨Z772,(R Z1555 u32 32),Z2396,(R u120 Z3304 120)⟩,⟨(R Z977 u148 148),Z1784,(R (R Z2567 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4090 u32 32) u96 96),(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R u120 Z2782 120)⟩,⟨Z622,(R Z1423 u96 96),Z2278,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1649 1),Z2421,Z3375⟩,⟨Z1022,Z1830,(R (R Z2642 u113 113) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4036,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1067 6),Z1883,(R u120 Z2679 120)⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,(R (R Z1294 u58 58) u154 154),(R u57 (R u42 Z2074 42) 57),(R u120 Z2833 120)⟩,⟨(R u70 Z677 70),(R (R Z1479 u89 89) u125 125),(R u42 Z2336 42),(R Z3208 u125 125)⟩,⟨(R Z896 u66 66),(R Z1716 u2 2),Z2472,Z3470⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4057,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u6 Z1923 6),Z2706⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4148,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1365,Z2185,Z2858⟩,⟨(R u71 Z721 71),(R Z1529 u96 96),(R Z2376 u106 106),(R Z3261 u125 125)⟩,⟨Z935,Z1760,(R u57 Z2502 57),Z3606⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4076,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2753⟩,⟨Z590,(R Z1400 u32 32),Z2257,(R u120 Z2909 120)⟩,⟨(R (R Z790 u72 72) u96 96),Z1575,Z2404,Z3318⟩,⟨Z986,(R Z1795 u67 67),Z2583,Z3754⟩⟩,⟨⟨⟨Z459,(R (R Z4095 u32 32) u96 96),Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R u120 Z2790 120)⟩,⟨(R Z632 u69 69),Z1429,(R (R Z2300 u61 61) u173 173),(R u122 Z3090 122)⟩,⟨Z854,(R u1 Z1659 1),Z2427,Z3382⟩,⟨Z1034,Z1841,(R (R Z2646 u113 113) u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R u6 Z1077 6),Z1890,Z2683⟩,⟨⟨Z513,Z4130,Z513,Z513⟩,(R u122 Z1314 122),(R u57 Z2081 57),(R u120 Z2837 120)⟩,⟨(R u7 Z691 7),Z1487,(R u42 Z2342 42),Z3221⟩,⟨Z905,Z1731,Z2477,Z3495⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4062,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u70 Z1938 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z563,Z4153,Z563,Z563⟩,(R Z1373 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2891 120)⟩,⟨(R u71 Z729 71),Z1534,Z2382,Z3267⟩,⟨(R Z945 u67 67),(R Z1772 u3 3),Z2541,Z3633⟩⟩,⟨⟨⟨Z424,Z4081,Z424,Z424⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u7 Z1976 7),Z2761⟩,⟨Z607,Z1409,Z2267,(R u57 Z2927 57)⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),Z2412,Z3323⟩,⟨Z994,Z1799,Z2594,Z3811⟩⟩,⟨⟨⟨Z474,(R (R Z4100 u32 32) u96 96),Z474,Z474⟩,Z1271,Z2022,(R u120 Z2794 120)⟩,⟨(R u6 Z647 6),(R (R Z1450 u61 61) u157 157),Z2311,(R Z3103 u123 123)⟩,⟨Z863,(R u65 Z1679 65),Z2435,Z3388⟩,⟨Z1041,Z1848,Z2651,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4047,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2689⟩,⟨⟨(R Z522 u67 67),Z4138,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1334,(R u42 Z2126 42),(R u120 Z2841 120)⟩,⟨(R u7 Z700 7),Z1499,(R u42 Z2348 42),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨(R Z919 u3 3),(R (R Z1744 u66 66) u106 106),Z2485,Z3517⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4067,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2729⟩,⟨⟨Z570,Z4159,Z570,Z570⟩,Z1378,(R (R Z2217 u105 105) u123 123),(R u120 Z2897 120)⟩,⟨Z739,Z1549,Z2390,Z3293⟩,⟨Z951,Z1777,Z2553,Z3645⟩⟩,⟨⟨⟨Z433,Z4085,Z433,Z433⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1991 71),(R Z2776 u56 56)⟩,⟨Z613,Z1416,(R Z2272 u106 106),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u1 Z811 1),(R Z1585 u96 96),Z2416,Z3351⟩,⟨Z1002,(R (R Z1824 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨Z484,Z4106,Z484,Z484⟩,Z1277,(R u120 Z2045 120),Z2818⟩,⟨(R u70 Z661 70),(R (R Z1454 u61 61) u157 157),(R (R Z2325 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u190 190)⟩,⟨Z873,Z1696,(R (R Z2458 u44 44) u176 176),Z3417⟩,⟨(R Z1051 u69 69),Z1852,Z2661,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457642 ok2457642)
