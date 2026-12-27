import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (lf 1053944579064430763) (lf 14027448519) (lf 16040960235)) (node (node (lf 1695903) (lf 1916935) (lf 1695903) (lf 1695903)) (lf 11437260579116744491030) (lf 999917878962077846) (lf 811091)) (node (node (lf 7896026205551489900678) (lf 1916968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015911309471) (lf 123709890928845) (lf 3162383)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (lf 7896134315035445444742) (lf 13134568226422340206660) (lf 3342673))) (node (node (node (lf 1089541) (lf 10200743941) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 5570224147) (lf 12483436602) (lf 5570224147) (lf 5570224147)) (lf 434217) (lf 119311307448473) (lf 1925307)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 97322144410151951708749891) (lf 6376087639) (lf 3244315)) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (lf 128107132035269) (lf 13208364209916567371814) (lf 3277149))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 6107586627) (lf 7449927727)) (node (node (lf 86321931657363) (lf 1917073) (lf 86321931657363) (lf 86321931657363)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 25636487230)) (node (node (lf 4093878299) (lf 119859250413626) (lf 4093878299) (lf 4093878299)) (lf 117111478853827) (lf 1008928926440472734) (lf 3359031)) (node (lf 99517413499043) (lf 1053955576194228418) (lf 66528037642343) (lf 3359079))) (node (node (node (lf 918828892453732484) (lf 12080021511) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187603) (lf 120960574849172) (lf 13577312605488510992432)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 139100905971885) (lf 68725718605853) (lf 3260675)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (lf 56630151028807) (lf 141302345474209) (lf 3211591)) (node (lf 1035923583015338118) (lf 15906513101) (lf 132506789404901) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 3288703019) (lf 14966972619) (lf 68727060930661)) (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (lf 12282282134) (lf 136903762043093) (lf 2039929)) (node (node (lf 1677910037) (lf 100067638165556) (lf 1677910037) (lf 1677910037)) (lf 860289795624386718) (lf 139103053717661) (lf 3293455)) (node (node (lf 53328528793625) (lf 125358956118106) (lf 53328528793625) (lf 53328528793625)) (lf 1646665) (lf 130307766132933) (lf 3473749))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (lf 1433647) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 10403094675) (lf 14228267092) (lf 10403094675) (lf 10403094675)) (lf 8120606761) (lf 136904298930329) (lf 68726792364093)) (node (node (lf 50031738707987) (lf 117659958689846) (lf 50031738707987) (lf 50031738707987)) (lf 111063963566275) (lf 6376054815) (lf 3277089)) (node (node (lf 3422904355) (lf 138553766936676) (lf 3422904355) (lf 3422904355)) (lf 7969930299079227113608) (lf 131407277777063) (lf 3375457))) (node (node (node (lf 900799099506311300) (lf 16107044869) (lf 900799099506311300) (lf 900799099506311300)) (lf 16040583343) (lf 1531274456545771588) (lf 132507192090799)) (node (node (lf 117108525670547) (lf 16644186232) (lf 117108525670547) (lf 117108525670547)) (lf 4094124077) (lf 14967070923) (lf 141304224751857)) (node (node (lf 6241361941) (lf 15704997946) (lf 6241361941) (lf 6241361941)) (lf 117111747322053) (lf 1585320401457348688) (lf 3440955)) (node (lf 1026915284114751620) (lf 7315497035) (lf 66527500754985) (lf 3506535))) (node (node (node (lf 385031) (lf 12482723847) (lf 385031) (lf 385031)) (lf 3959840787) (lf 1540282755446358086) (lf 141303419363561)) (node (node (lf 84023517546404981246148614) (lf 136349643374616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1135011022429913244) (lf 68725987057741) (lf 3449251)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 98530627489893313900199942) (lf 9445746397716005191840) (lf 3408201)) (node (lf 22542605918217) (lf 1695823) (lf 132506789404873) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 16040845519) (lf 68727060930605)) (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 3691421737) (lf 123709622509721) (lf 17181909224)) (node (node (lf 119307817394325) (lf 117659824472116) (lf 119307817394325) (lf 119307817394325)) (lf 516129) (lf 9298167940976408625308) (lf 3195157)) (node (node (lf 6509830169) (lf 136354072559706) (lf 6509830169) (lf 6509830169)) (lf 12101424440460528091144) (lf 129757943210180) (lf 3408215))) (node (node (node (lf 1613957) (lf 12483338298) (lf 1613957) (lf 1613957)) (lf 7449468971) (lf 8855446076609906966672) (lf 9298240007368016167084)) (node (node (lf 46730922074131) (lf 14630920282) (lf 46730922074131) (lf 46730922074131)) (lf 991257) (lf 9150562459341049888920) (lf 1711436585126035516)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 46734412161093) (lf 123710025195679) (lf 3408169)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 8560262142083443753096) (lf 130857454854310) (lf 3490145))) (node (node (node (lf 368669) (lf 16912449541) (lf 368669) (lf 368669)) (lf 62125695672361) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860077) (lf 53332555817045) (lf 141304157634800)) (node (node (lf 12684861595) (lf 116561655005256) (lf 12684861595) (lf 12684861595)) (lf 7822338331541218279556) (lf 141302345490653) (lf 3547567)) (node (lf 56628540153895) (lf 6241755205) (lf 62129454227497) (lf 3285391))) (node (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 12617996332616565440534) (lf 141303419314353)) (node (node (lf 118208171548823) (lf 12482723880) (lf 118208171548823) (lf 118208171548823)) (lf 516155) (lf 105180088500219139439820828) (lf 3383707)) (node (node (lf 6375858207) (lf 131955623329876) (lf 6375858207) (lf 6375858207)) (lf 127007083520195) (lf 6913040483) (lf 3539273)) (node (lf 32438747488291) (lf 7449747535) (lf 136904835899593) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 57349) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 1543675923) (lf 12080783412) (lf 1543675923) (lf 1543675923)) (lf 991287) (lf 123709622493385) (lf 2072811)) (node (node (lf 972865490711134344) (lf 126455917625396) (lf 972865490711134344) (lf 972865490711134344)) (lf 4765294659) (lf 6510338135) (lf 3211543)) (node (node (lf 123705863938201) (lf 15705309280) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077006856) (lf 1892455) (lf 3539287))) (node (node (node (lf 581639) (lf 14630469637) (lf 581639) (lf 581639)) (lf 11879702695) (lf 5704933395) (lf 7584211047)) (node (node (lf 46732801155093) (lf 15302008932) (lf 46732801155093) (lf 46732801155093)) (lf 11584834534455804051498) (lf 52233044189211) (lf 16980484285)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 97926090784102505085681668) (lf 122610245099679) (lf 3195179)) (node (node (lf 55528357437477) (lf 136355548954736) (lf 55528357437477) (lf 55528357437477)) (lf 120410282221763) (lf 62129454243941) (lf 3391845))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 131953275011216) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8389107741) (lf 51133398294605) (lf 3187075)) (node (node (lf 12684861589) (lf 125357748158536) (lf 12684861589) (lf 12684861589)) (lf 8412670172896167501956) (lf 141302345490641) (lf 3195205)) (node (lf 127005338427555) (lf 13758980293) (lf 66528037642313) (lf 3408241))) (node (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 14630469672) (lf 118209782145171) (lf 118209782145171)) (lf 4228341815) (lf 123709890977949) (lf 3244301)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 118211393151171) (lf 6913024035) (lf 3342667)) (node (lf 102816082649251) (lf 6375989319) (lf 1080992019110461640) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (lf 1053944578930204834) (lf 14966989007) (lf 15906726091)) (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 122060220711062) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 16107044904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015844192430) (lf 139103322218709) (lf 3211535)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 8486430125394151096454) (lf 13134568226422340206628) (lf 3375445))) (node (node (node (lf 73733) (lf 327685) (lf 73733) (lf 73733)) (lf 15906218149) (lf 101553310987325458780586000) (lf 130307900350637)) (node (node (lf 3422773267) (lf 13422362641) (lf 3422773267) (lf 3422773267)) (lf 434201) (lf 136903762026649) (lf 1794235)) (node (node (lf 50029725442067) (lf 102266795671606) (lf 50029725442067) (lf 50029725442067)) (lf 13356277955) (lf 6376087631) (lf 3277083)) (node (node (lf 2885984291) (lf 15705342052) (lf 2885984291) (lf 2885984291)) (lf 128107668906181) (lf 13208337187768711561254) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 15435874309) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 6107586579) (lf 13503521126143398363182)) (node (node (lf 99516071190675) (lf 16107044881) (lf 99516071190675) (lf 99516071190675)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 25636356158)) (node (node (lf 6241361947) (lf 123157785346106) (lf 6241361947) (lf 6241361947)) (lf 125907571876035) (lf 1004422578034032798) (lf 3178809)) (node (lf 125906229436579) (lf 1679437) (lf 62129454243913) (lf 3408231))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 3959873587) (lf 990910679573102740) (lf 13577312605488242360368)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 139100905971869) (lf 53332555767885) (lf 3326211)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 56630687899719) (lf 141302345441441) (lf 3227975)) (node (lf 1035927981061849222) (lf 14832738501) (lf 136904835916005) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020251173) (lf 16040714443) (lf 62129722662989)) (node (node (lf 270353) (lf 16912449543) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 119311441764505) (lf 25233924200)) (node (node (lf 2214797333) (lf 102266661453876) (lf 2214797333) (lf 2214797333)) (lf 516157) (lf 8265136760400524181660) (lf 3326223)) (node (node (lf 6509830175) (lf 126458467762266) (lf 6509830175) (lf 6509830175)) (lf 44535120453701) (lf 130307766132901) (lf 3490133))) (node (node (node (lf 1122437) (lf 12214255621) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 10403111059) (lf 14362001425) (lf 10403111059) (lf 10403111059)) (lf 8120606745) (lf 136903761928345) (lf 208915598770268)) (node (node (lf 10404224882845128286226) (lf 119858981978166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1613893) (lf 105784551419033653416149022) (lf 3178789)) (node (node (lf 6644129827) (lf 15705358438) (lf 6644129827) (lf 6644129827)) (lf 8560226109437932765320) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 237585) (lf 16107217008) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 1531274456545771540) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 16912449553) (lf 117110136283283) (lf 117110136283283)) (lf 8389107771) (lf 14967070875) (lf 141304224751841)) (node (node (lf 6241624093) (lf 131953878499386) (lf 6241624093) (lf 6241624093)) (lf 125907840344261) (lf 1585320401457348640) (lf 3522875)) (node (lf 1368103) (lf 5436448837) (lf 57731273269289) (lf 3309933))) (node (node (node (lf 647175) (lf 12483354682) (lf 647175) (lf 647175)) (lf 1482805) (lf 1540282755446358038) (lf 141303419347177)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 1135011022429847708) (lf 68725987057693) (lf 3482023)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (lf 98531217785703672605851654) (lf 9445746397716005126304) (lf 3424585)) (node (lf 89464347790445215167578120) (lf 5436465227) (lf 136904835915977) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 1319057) (lf 327697) (lf 1319057) (lf 1319057)) (lf 3691421721) (lf 136903762043081) (lf 17181909208)) (node (node (lf 720660063086346376) (lf 119858847760436) (lf 720660063086346376) (lf 720660063086346376)) (lf 499745) (lf 1826911) (lf 3227925)) (node (node (lf 87046200935750735069642768) (lf 138553095848026) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 99135754491495030974873608) (lf 129757943210148) (lf 3424599))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 4228243495) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 46731190509587) (lf 15033171985) (lf 46731190509587) (lf 46731190509587)) (lf 8120508441) (lf 9150593986187843141784) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 15704965174) (lf 102814874558611) (lf 102814874558611)) (lf 55530505183301) (lf 123710025162959) (lf 3506473)) (node (node (lf 93469629776035) (lf 16108044400) (lf 93469629776035) (lf 93469629776035)) (lf 1663051) (lf 127558852591782) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 16912523388) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703081) (lf 121510599237829) (lf 1080995317913796814)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860061) (lf 53332555817037) (lf 141304157634784)) (node (node (lf 14832345243) (lf 117661166649416) (lf 14832345243) (lf 14832345243)) (lf 8412634141899923931268) (lf 123710025179345) (lf 3391811)) (node (lf 56628540137507) (lf 7315497029) (lf 66527500738633) (lf 3309935))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 12617949348) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 13422362664) (lf 118209782161559) (lf 118209782161559)) (lf 516151) (lf 105181121531399715726917660) (lf 3178761)) (node (node (lf 10805829787) (lf 136353669906516) (lf 10805829787) (lf 10805829787)) (lf 118211393167559) (lf 6778806339) (lf 3162443)) (node (lf 1342097980676988962) (lf 5302214727) (lf 136905372803273) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 1812111379) (lf 12214255633) (lf 1812111379) (lf 1812111379)) (lf 3691323417) (lf 136904298930389) (lf 2072795)) (node (node (lf 972865490711117960) (lf 15704948788) (lf 972865490711117960) (lf 972865490711117960)) (lf 5033730115) (lf 53332690001951) (lf 3277079)) (node (node (lf 725166411895472272) (lf 131956428636256) (lf 725166411895472272) (lf 725166411895472272)) (lf 119310502125765) (lf 61029942616135) (lf 3359067))) (node (node (node (lf 1122439) (lf 14630821978) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 6107619411) (lf 7584211023)) (node (node (lf 46732801187861) (lf 15435874321) (lf 46732801187861) (lf 46732801187861)) (lf 11584834534455804051482) (lf 51133398278171) (lf 141304224522429)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 97926681079912863791333380) (lf 1008928926708973774) (lf 3309867)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 129206375243971) (lf 66527500755045) (lf 3424613))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 3691421747) (lf 120960776315076) (lf 1974385)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 68723570810925) (lf 68725718605909) (lf 3195139)) (node (node (lf 14832345237) (lf 126457259802696) (lf 14832345237) (lf 14832345237)) (lf 1630279) (lf 141302345490593) (lf 3227973)) (node (lf 127005875298467) (lf 14832738507) (lf 66528037642281) (lf 3441009))) (node (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (lf 103366241058964) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 15033172008) (lf 118209782210711) (lf 118209782210711)) (lf 4228341807) (lf 121510733455565) (lf 3260685)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 127007486173379) (lf 13060754226330580041762) (lf 3178833)) (node (lf 129204361715875) (lf 7449731143) (lf 1117020816129425608) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3473789) (lf 286727) (lf 286727)) (lf 1053944579064422562) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 12752183462) (lf 123709622509781) (lf 679987)) (node (node (lf 1253401) (lf 16643981352) (lf 1253401) (lf 1253401)) (lf 105015844192414) (lf 123709890928797) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8486466154191170060422) (lf 13134550210374361710628) (lf 3391829))) (node (node (node (lf 172037) (lf 1089576) (lf 172037) (lf 172037)) (lf 15906349229) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 82814444134824463330082835) (lf 13422960712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 991285) (lf 136904298930377) (lf 138554170359994)) (node (node (lf 50031738724379) (lf 109963377180726) (lf 50031738724379) (lf 50031738724379)) (lf 13624713411) (lf 6376087583) (lf 3178785)) (node (node (lf 3422855203) (lf 131956697071716) (lf 3422855203) (lf 3422855203)) (lf 128106595131529) (lf 13208364209916567142438) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 15436128358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226791) (lf 1744981) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 16107315312) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 14967087323) (lf 210014103650366)) (node (node (lf 4093911069) (lf 125356808634426) (lf 4093911069) (lf 4093911069)) (lf 125907840311491) (lf 1843297) (lf 3359035)) (node (lf 125906229502117) (lf 5436448843) (lf 62129454243881) (lf 3424615))) (node (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (lf 3691405347) (lf 1761367) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 15704719384) (lf 47832447049751) (lf 47832447049751)) (lf 851282596235411612) (lf 68725987057749) (lf 3350935)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (lf 56630687883331) (lf 9445746397716005191888) (lf 3342663)) (node (lf 1035927981531652230) (lf 15906480325) (lf 128108608659657) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 7315234859) (lf 14966972615) (lf 62129722662957)) (node (node (lf 401425) (lf 16912539772) (lf 401425) (lf 401425)) (lf 104465886920854) (lf 123709622509769) (lf 141303956185305)) (node (node (lf 88520954929301) (lf 109963242962996) (lf 88520954929301) (lf 88520954929301)) (lf 4228358193) (lf 9298167940976811278492) (lf 3522835)) (node (node (lf 53328528777241) (lf 15705260122) (lf 53328528777241) (lf 53328528777241)) (lf 57729259987013) (lf 128108474179749) (lf 3539285))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 84672462880915) (lf 14362484822) (lf 84672462880915) (lf 84672462880915)) (lf 335897) (lf 9150593986187843240136) (lf 208915598770236)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 46734143692867) (lf 123710025195735) (lf 3227941)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (lf 8560262138234951729288) (lf 131407143297191) (lf 3440993))) (node (node (node (lf 368657) (lf 16643981317) (lf 368657) (lf 368657)) (lf 3288719401) (lf 1531270608053633044) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 16912621692) (lf 99516339658901) (lf 99516339658901)) (lf 33539064504349) (lf 999920078253801626) (lf 141304224686305)) (node (node (lf 10805813403) (lf 136351925076026) (lf 10805813403) (lf 10805813403)) (lf 125908377215173) (lf 1585320401457250336) (lf 3350935)) (node (lf 56627600613411) (lf 6241787981) (lf 66528037642341) (lf 3342701))) (node (node (node (lf 385055) (lf 13422362631) (lf 385055) (lf 385055)) (lf 33538661834773) (lf 1540278906820018198) (lf 132507057856721)) (node (node (lf 118207768879251) (lf 12080021544) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 68725718556749) (lf 3514795)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 98531217821735768159698950) (lf 9445746397715736690848) (lf 3457353)) (node (lf 1400875) (lf 5436465223) (lf 136905372803301) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 1712209) (lf 68726792429613)) (node (node (lf 1450129) (lf 1187880) (lf 1450129) (lf 1450129)) (lf 450601) (lf 119311441666201) (lf 16712007896)) (node (node (lf 972865490711134356) (lf 123157382692916) (lf 972865490711134356) (lf 972865490711134356)) (lf 1441185969645944864) (lf 53332690034775) (lf 3277077)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 12101532526851584983048) (lf 127558718357668) (lf 3473751))) (node (node (node (lf 188423) (lf 14227767301) (lf 188423) (lf 188423)) (lf 7449600047) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 46732801122323) (lf 15033573472) (lf 46732801122323) (lf 46732801122323)) (lf 11511308763640348606488) (lf 9150593986187708924056) (lf 17249050861)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 55531042054213) (lf 123710025162911) (lf 3522857)) (node (node (lf 1351717) (lf 16644915320) (lf 1351717) (lf 1351717)) (lf 1486230763086635074) (lf 130857387475110) (lf 3228003))) (node (node (node (lf 1286289) (lf 139271) (lf 1286289) (lf 1286289)) (lf 97318457409680) (lf 121510599237781) (lf 1080995317913796782)) (node (node (lf 6641530511650192507012) (lf 102264782405656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8389107765) (lf 68725987057755) (lf 141304157569248)) (node (node (lf 10805813397) (lf 119860189937736) (lf 10805813397) (lf 10805813397)) (lf 8412670170696942895236) (lf 141302345490649) (lf 3457347)) (node (lf 56628540203047) (lf 7315628109) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 1433745) (lf 14630838362) (lf 1433745) (lf 1433745)) (lf 12617949332) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 100615985488019) (lf 14227767336) (lf 100615985488019) (lf 100615985488019)) (lf 516143) (lf 123709890978005) (lf 3178765)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (lf 127007486189767) (lf 6778806307) (lf 3195211)) (node (lf 102815948431523) (lf 6375989323) (lf 9150666052579048063176) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 1187845) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 62127843418185) (lf 132507057873101)) (node (node (lf 3422724115) (lf 12215001142) (lf 3422724115) (lf 3422724115)) (lf 8120623145) (lf 123709622493337) (lf 2072763)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 6510338127) (lf 3162395)) (node (node (lf 1008894837821505680) (lf 136354475212896) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 128106595147973) (lf 61029808365607) (lf 3391835))) (node (node (node (lf 1237127) (lf 15033171973) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 5839151171) (lf 7584210991)) (node (node (lf 83417800140907063963435012) (lf 15436226662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 7449862207)) (node (node (lf 2214830107) (lf 116560715481146) (lf 2214830107) (lf 2214830107)) (lf 97926681115943859833552900) (lf 1008928926708973726) (lf 3391797)) (node (node (lf 88253503491431971867082756) (lf 138555109113976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 129206509461699) (lf 57731273498697) (lf 3457381))) (node (node (node (lf 1679517) (lf 327687) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 120960776315028) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 103916399665325) (lf 51133398294557) (lf 3219847)) (node (node (lf 14832607389) (lf 15705112648) (lf 14832607389) (lf 14832607389)) (lf 47833655337027) (lf 123709890961617) (lf 3342661)) (node (lf 127005875364007) (lf 15906480331) (lf 62129453998121) (lf 3457393))) (node (node (node (lf 1695879) (lf 15435874311) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 122060287959190) (lf 9445818464106941382832)) (node (node (lf 6715326495144419672198) (lf 15301640232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228341791) (lf 139103053766869) (lf 3293453)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 127008023044291) (lf 1876069) (lf 3211601)) (node (lf 837765199746654370) (lf 7449862223) (lf 1117024664621465800) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (lf 1417261) (lf 13893198023) (lf 1941613)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (lf 12752183446) (lf 119311441764553) (lf 203416228479026)) (node (node (lf 18143619768341) (lf 16912449576) (lf 18143619768341) (lf 18143619768341)) (lf 105015844126878) (lf 139103053717709) (lf 3260687)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (lf 8486466157489704943750) (lf 13134568226422339960868) (lf 3424597))) (node (node (node (lf 303109) (lf 12080021509) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 101553901350691461298487312) (lf 132507057823949)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 3557105689) (lf 123709622395033) (lf 2072701)) (node (node (lf 50031738740763) (lf 116560447045686) (lf 50031738740763) (lf 50031738740763)) (lf 13624729795) (lf 6376054863) (lf 3211553)) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (lf 8560262142083443769540) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 684626317392527492) (lf 1916933) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 99516339626131) (lf 16643981329) (lf 99516339626131) (lf 99516339626131)) (lf 4094124085) (lf 14832853195) (lf 210014103650366)) (node (node (lf 4093878293) (lf 126456320278586) (lf 4093878293) (lf 4093878293)) (lf 125908377182403) (lf 53332690051153) (lf 3391803)) (node (lf 810742502000967812) (lf 5167996997) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (lf 3959840803) (lf 52232641470535) (lf 141303419363565)) (node (node (lf 84022336846697872777953286) (lf 131951596797976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1135011022429913260) (lf 53332555767837) (lf 3416479)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (lf 56630687948871) (lf 8302034753247350751392) (lf 3375433)) (node (lf 26940786663461) (lf 15906611405) (lf 136905372803303) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 16040714439) (lf 68727060930637)) (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 450613) (lf 136904298930391) (lf 140754200363224)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 4228358177) (lf 9298154428528259072156) (lf 3178773)) (node (node (lf 6509830173) (lf 131956025983066) (lf 6509830173) (lf 6509830173)) (lf 12101532530700077023300) (lf 130307497435301) (lf 3359063))) (node (node (node (lf 1351813) (lf 12482723845) (lf 1351813) (lf 1351813)) (lf 4228243499) (lf 8855378520966094717072) (lf 9298240007368016167116)) (node (node (lf 1220629) (lf 14630469649) (lf 1220629) (lf 1220629)) (lf 991273) (lf 8265118743802991411352) (lf 208915598639164)) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (lf 55531042021443) (lf 123710025195727) (lf 3309861)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769480) (lf 130857454854342) (lf 3473761))) (node (node (node (lf 630801) (lf 16644087928) (lf 630801) (lf 630801)) (lf 62125695688745) (lf 12544200348022960848916) (lf 131407411994831)) (node (node (lf 117108525703317) (lf 10200875032) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 1810525) (lf 141303956250849)) (node (node (lf 10537361557) (lf 138550948364346) (lf 10537361557) (lf 10537361557)) (lf 125908377247941) (lf 1585320401323032608) (lf 3522881)) (node (lf 56628003282983) (lf 7315529805) (lf 62129454227529) (lf 3162479))) (node (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 100615985504407) (lf 12214255656) (lf 100615985504407) (lf 100615985504407)) (lf 4228341815) (lf 68725718556701) (lf 3547567)) (node (node (lf 4228112407) (lf 15705210964) (lf 4228112407) (lf 4228112407)) (lf 118210990497987) (lf 9445746396616225063072) (lf 3490121)) (node (lf 32438747504683) (lf 6376005711) (lf 132506789388489) (lf 3408249)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 53331750412361) (lf 13429734148748914294828)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 450585) (lf 136903762043033) (lf 140754200363224)) (node (node (lf 972861642219094152) (lf 125356405981236) (lf 972861642219094152) (lf 972861642219094152)) (lf 1597507) (lf 6510338139) (lf 3162391)) (node (node (lf 123705863954585) (lf 126458870415456) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077023240) (lf 129757741613220) (lf 3490135))) (node (node (node (lf 319495) (lf 14362001413) (lf 319495) (lf 319495)) (lf 11879702699) (lf 5704933443) (lf 1957999)) (node (node (lf 46731190542357) (lf 15301640209) (lf 46731190542357) (lf 46731190542357)) (lf 34638710399003) (lf 1794139) (lf 17249050845)) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (lf 55531042086981) (lf 122610245099727) (lf 3162411)) (node (node (lf 55528088969251) (lf 16913350780) (lf 55528088969251) (lf 55528088969251)) (lf 1486237360290627659) (lf 1908841) (lf 3375461))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 131953275027600) (lf 119311307415701) (lf 1080995317913600174)) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8389107757) (lf 53332555816989) (lf 3162371)) (node (node (lf 12684894365) (lf 123158724870216) (lf 12684894365) (lf 12684894365)) (lf 8412670172895966150788) (lf 123710025179297) (lf 3178821)) (node (lf 100617059360931) (lf 14027432139) (lf 57731139051561) (lf 3375473))) (node (node (node (lf 1695889) (lf 15033171975) (lf 1695889) (lf 1695889)) (lf 12148048020) (lf 119311441649815) (lf 9445818464107210014896)) (node (node (lf 118208171532435) (lf 14362001448) (lf 118208171532435) (lf 118208171532435)) (lf 516127) (lf 139103322218715) (lf 3195149)) (node (node (lf 12819112095) (lf 119861129461846) (lf 12819112095) (lf 12819112095)) (lf 127008023060679) (lf 6913024067) (lf 3244363)) (node (lf 129204227498147) (lf 7449731147) (lf 1117024664621465828) (lf 3506553)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 1812127763) (lf 12482723857) (lf 1812127763) (lf 1812127763)) (lf 8120623129) (lf 136903762026697) (lf 1925339)) (node (node (lf 50029859676187) (lf 136351522422836) (lf 50029859676187) (lf 50029859676187)) (lf 6644359235) (lf 6510338079) (lf 3195163)) (node (node (lf 1008894837687255184) (lf 138553498501216) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 128106595147913) (lf 13208364209916567371846) (lf 3490139))) (node (node (node (lf 1368199) (lf 15301640197) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 5839151123) (lf 7449927759)) (node (node (lf 83418980732527781374738436) (lf 1916945) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 25636487262)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 112713432342723) (lf 1008928926708908190) (lf 3424565)) (node (lf 88255274378863047984037892) (lf 981897982156300482) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 1679533) (lf 1105960) (lf 1679533) (lf 1679533)) (lf 3557187619) (lf 118761551593620) (lf 13577312605488510992464)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 103916399665309) (lf 68725718605901) (lf 3227907)) (node (node (lf 1302559) (lf 131954818023496) (lf 1302559) (lf 1302559)) (lf 47834058006599) (lf 141302345474265) (lf 3162439)) (node (lf 819750800901554310) (lf 14027432133) (lf 66527500509225) (lf 3482023))) (node (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (lf 34638307680295) (lf 118761685827734) (lf 9445818463007429755056)) (node (node (lf 7895918115861830975622) (lf 15435874344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911309487) (lf 121510733455517) (lf 3326221)) (node (node (lf 12819095703) (lf 15705227350) (lf 12819095703) (lf 12819095703)) (lf 127008023109831) (lf 59930162520133) (lf 3260753)) (node (lf 1053937981860438178) (lf 14027448523) (lf 1117024664621449416) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2445774ae995d201dc03984fd0a0614fa586c09301220a64158889d112203cc245811894e303cc5384b0b861e152a584c1bb0b052c1e24b8692960b1bc43f6868a8cfb025c04a86c90bce19f2581c6370d7d079e0f386609603181c2c046e98bb22be4374868a95ff025c0488afd86ee17ac24983ae95f7124c34a4af98842152257bc81115eb1fcc3e24ae991821a645744af38d322302578c2f10d3a228230dc61b11812bbe079811895d32ba402c80550a2214b42874aed86c61084234878f0de21ea42a447858f2220043f246e78dce1e12575c43306c6278619a846913c21122574c07700e613142a14ae781260244572c2b115c7046444846e98dd21fc2570c2c50d5d2a0e5418acc95bf03840c8846b15bb1e3c37887a90a952b6e0c8854a95b3024c048807310b2046c07f4ad795021fb256ac0e108d52b4e129866095a310cc2244acf86b60eaa566c43308952b2e0ed85b49593076c2d94a1f8d3a1a6c45088b10e9f0bc450f46ef8dde1d3a563c5190d7d271e4e387ba958b108432f4ac388421992560c5bb0d152afe1998580957b179c55dc6c90d212ae60578276956f215c40e8087016202dc4ec46db8ff61b6a37bc6f700e12ad60e585a095671bd40294ab193921fc2557c433155b02e42254aab8566225236cc3350b011b5e36c86d695530d8c2344aa785aa1aba552c3350b02285c22447d380e2190c38487a50fa5276e07989da8d8b0bc436247738ff21dca174c32507b20d5a173c2e900b60b9a551c1ad04ed2a861f083df0b211dbe1bf876e953f04c42664a9d87c60d4254dc37d153616bc241864d0c9603ec0424a9b803a0df42d785b30c9a077a54cc995091e25ea54bca9712ae123c4a94a97892612944bc4a9587c60d5a549ca93152a23cc2e88958952b17742e788fc952726944af85d712052a46548895b0bae23fa548c5bd0b7e23ca53fc3750b5d29c6245847e94b70d34526c4a11385292e33f823d0ce91b9e37387ab0a9529263f7868a9427204440dca3f0d151db63ef876c8f7b284c34547b98a660dcc240476f8c9616ba3a1c6070b211cce2ad81188e6314542a54717869a118a375ca150fdd00064268001149a208434886eb0d251bb60e582888dd716dc0148023094612ac2548497106a20cc41e88370dd628d2000c0010542208a15ac6ab01d3283c3fe4021892e1a52000c827109a00043de868d0b6e293441080db103a206c01380230042292441582870512072c53f88491046094c0f587310dce1e143dc8a4b0092045c0688a5a800320dc42687bd0d1a16dc526882101b6207440d8027004600840008819149220ac074828705121c5c0e586d90e860ad453f884904a607ac39887330dce1bb43dc876f149620cc024811914e220f42ad847c94e32124014802314e1292e2db85f10bd6292a53fc68d149a208406d881d1036008436785f30092046408b815502ee0672524c29510451ef652688210d2a125c53f88368dd71e143c486e70dd61da43de8a4907312a3e378880b151b14645454a4994f62922545c2f30d852a2628c8a57150f27fc2344a858fe61e4a541c9e108d12a06406878e94ff293441080db14fe1a5425184a9106a20f451a89dd14ad29fe17682f3050e20aa53ec9f50f6d29ee2db85e70bda292e4218a0d107d28be1b1859e87df0fbc52547a780520094517470b8f4e1b9603886e50e1529e616782ba94ef0bb41434a758f0a20043d54a7386460e0a538c421073129be31380608e6b1bbc39a4a6d8c3219e2535c63f0d7d29a60c18245060d286650c89f294cf14743634a0d8052009c5064a65869a1642531c9c70f0d298631c8a5f8ae2167a52ec5710b45296e51a883494b315c431c85b90b41295e28c86c294ab0ddc2d74a538d7e294650787a8949f091404246e98dd21eb2526c2ad104527764ee880a94970fc435f473d90021cf2524c4211091291e296847c948b20043dc4a438be61a3a520c377090128fe37487f08e3b1fe438e4a3d8d860ff4360470380e204b4381871f8ff61c7a51dc6090b72160a51cc6f110161b0a51ac029004a28d251bc34f00c128d6219844c94670b2c3574a318c5a0182517c4e508a128b61be848294571fbc3ffc8010ffd28a62448694944f122434949fd805200944fe4a2589121a3a511c5e30d292886249868e943f145c3614a1d8a72120a50dc48f13ed1e2e376878a9433113450bc7bd0fbe1e2250ac8010f09284e3608a118fda283e406880a941b15c42c247458de21d12505c46907f61afa504c37713f5281e1a683b0940b178c3474a038dda1dba500c49f0d1d27fe3c987f310211d8e3f5876293fb10d422649fb890e11fa4fcc5e713ef1b3c34749f5901a1f024f9c3350b09160e2b8858293e3122423e49ef8b2a164c1f2862900c127b62ca859307ca0d424f5c40f049202124f4c7b910021fba0eac0e501c607523e3c7df0f8d279e057844a93cb1bac3de49e3866a11224f0c9dd0f1d277e05a844a93bb1bc43c149db892a11fa37bc7030dbb014c36e86f68daf1b5c00549d98016014c36b87f90de91d06406874093af0be436049d58c12274e16a86ac93a30ddc23d49cf866a255a0eac1d303aa273600580710db61fec38149cb8e0601c24e4c6ab138f1ba440149c581e611fa4e1c0d108bd270614c82af11dd26fe14c82a51211) (q (ReplayFast.packedGroup 6 0x1b863e886e08eff1f443bf457b8fd615ea36fc7eb0dbd1cb63f5872c8e271fac38947758ff61dd239cc7fb0e711c463fd87108e6f1fe439b47098fe61c223cbc8010fc91bfe40086fe8eab20043ce474790021d1a383c80d0e0d1d46406879a814b1d44052474b8ea21d2a3a9c7b30f3d1c363d9879686431f7c19046878fd21a1a384c7e70d0d1c1e3f186868af71ed42bd43218eaa0c8237fc7530641029638680a480e31c2403846fb8e0e01c2029c6ff00a51be637c80528dc71bec029400b8dc6002a370c6e100151b7e36f800a961317042e489028f9f15c43e74aa58b7a2a9254dc0171535075601a81d495df01045c046d98b861b62211c5bf1611064e0458192817f009405f41bd804e06f20dfc027037d039e01a80e686d300e41b4436d80720db21b5c03906d50cee014833a867300a419c433d80520cf2022c08f0845008e0118044884f023c2134425811e109205ec02501792a762f88afa952b125c5774a6d8bc229b2539c04114e500c60188a9c870f00c454a438580820e1a1c0c04107010e0e020838486ab01041c1404980620d5201dc03b009110b604b842c8863025c218442f812e10ba06ac02d01a9035e01680d681b300b406c4255812a095212bc09504ad096604a82588337024c0cd40478076011a0cfc093033d27ae02089ea81fb00f407e40ff807a03fa080c03d0201079601f81e483bf00fc0ef4103807a040a1a8c03106a10676049819c83c700fc0f141e1807e07821abc03106ad0d4e018835286b300c41ac41c9805e07220e3c02f038d29f61ec8a7c85d300c41744bb786fe16d25dac677080a19fa5d9c38b0cbd1cfe3f9873e976314844b347018e0201c25d7c51f0d851bf602987a50df92eb6290843b08d12eae26a8966965b10845968ac68fbb1f743ef87ae97530d6c23d46db8db6002a3adc7eb0eb52e9e31c8ac6974b1df43acc7fb0eb12e8e31b835b0b5d2e865958660973f13543554b9d93fe2b525cdc0e90d592e662558694972f0f743194b1f8a2e2c7a5cac513163d2e4e1a18590965318245c647c196521f025c8c43b12cd2e3e350896e971b19843568b8b8ffe1f62537c34b0b2118c63148a6e8c5f18bc02f86308ebf1fe43af4b898ba22b4a5c3c26305f20aea5c2c1db05190c160bf818313e10c0e182807f06052b5e2e383630d162b5c2374b6190061eb42758b610d5d2e0e29486c296bb1a0c40586c08f8b2d743e24b818702100420786788a0f1424283806096ff060c1834b7d84ee09cc0ac80d696f70b2c4a449ed93da00c42ca4aa58ae22a923f2c7e50d0d2de61c58548949f00fc52749e3886a278a5bbc4931485096e12e825b12452dd6244845c96e715c44d547018ff21c0253ec32507811f3e2cf8a7d0b011e16343878508d11bd602986430dea1fe43e74b0580e2039c38387d10e351e3e582878e942f112450b858496e3094c33249c98b021eee4e487ba966f025c048835b06c62cda5b7c619118129b604b80950c8a29b25a7c49f169d1e1e3f9878708912db630483350d562dae531844896d31fcc3c34b678fe61eea405c80b10252d962f686948ed71fcc3b54b63890e27425adc097012a181c5ad4b61828a152a5afc6a311412d763f988110d812d6e46086450cf5202e3e3859e8db315c430486d88d6f0cd4228450f80aa142e34f88c0871b10840c8854e80ab1bc404b809300aa01641c6880b0a16143c35b856c96b30d8c234859f16af1f1c3ca4b55812e024442c8077075e0ec41a083869677284435f480b95e6202a30dc097012a186a405c80b11922c3644a82ad0542224457388988fe3182435588030fe61fc42e6868a9017202c45c838d00aa016428686f1012e024c2b68b0d118a173446684cf0c122ac2586c6cf11920a661528b0d05311e4e355879310052c7604b80950c0e2cec33c480b871a2bcc02a80590a1a143c4668b1d0de2133c4058b0d1191202e04b80930ada1b3c4054b1785da0a12405c8c510162c5a5a8c5e30b61202e1788a330ffa203440586c10c72288c45e4b1d916222b42908b1d16a12d4e35088a096a32bcc4668b23899e2c8a3c9c7f30f2611a25a7c5f1140f025c0488a06969b0d6c2344b4b8fbe1f725a4c11b11212d1634586eb08910a6614c8898967b17bc53246258c4a025c04a86c90bda19fa1c6c05500b22cf41c688ad090a2d125a3c2f10d810e3659e805500b20e34464849b168b2bcc2874b438c720d8c5a0ca870d7d2c0e58185ae8e0b1c14038438d916214841c64ab195621a2a515ca2b0d152bc62f08590871b2cf445884cf1682140c45482b11122129c452843b071a1fcc4088af10d850e363c387930fe21124234838d0d152d0659e805500b2143c24e8b3f8562224259ec05500b22bcc286461b8c6e186c33d4b3b8c8a230259cca510a951ec63d987b0966f0ea445245a7868e16442d38328966b06ec44a4ae7812602442518b2695b30b3c357429985320ac4573889d112203ac0688ad8966706d41394b318c721afa597caf70b492cb632f8b2b90162ca640687d6964f034408d4b2581d21aba574c0e90d7d1bc657488cd0a26133c58d880b0de21ff4591c6af11821a8416588a0964318e42e08b1f94261afa58ec7fd0de2202c58dc6c316330bc458bc8a1162b1a844604b1385aa2c462a58b0f8d5e1ffc3d54aef8126) (ReplayFast.packedGroup 6 0x1a042344cd98bce1a52668c80f0ffe334451947d58a2e1f5266bc2d109d62acc274860f0d5513ae27582d30d5d32ae2108af9083615342758caa8eb70cf43ad86f899ab1eb45b0841b15650b4616886110d59041e5428b69187a041c56641e794b218240f3858299a70b443564cd189aa1f5664489128c871f543214bdf99922f7a0e6c579039a1682667c32507b20d4a666c43508910d761ae8cc09997063c0a4854a8e531ca40c94cc9990e1e82663c1ab03e5331625587e69987318c4444c8785422f641788c8718f331e447c480b8b26165c2f8835086c318fc1b0880b14d5330621e8468997f1a7c4bf4cbd84a218443304419811e10623e5c7cb0c2d32ee34f89aa99731a7c4d94cb7886611a265ac4210c72197a659c5eb14a91fae25587ea996303cc24b8118995f124c4e84cad8ea21ea2655c1890ded32a624f8c6c994f18642c84ca5990a0aea26bc4d7024a12fa651c5dd1869328602183948e531bec3944c9f83ba16d264ec1d70509326e0a780a901a90db6021839706da0e625e9c03900662f4c4364c998bca295264bc2c70575325616886ad041a0ae25f5c63d17d5324e17e82fb1395324630a87e2991f1b0c17d82fd0d5e1aac2a483ef05a20f3c37b4c8d8e9e203c3ff8a32991722640098017002a1e92644c69f1235223644687fc975713945d54c8789aa145c56c885581d21b0a005c3b50ef2014c42a800a990b05a404f812c990715c42df8584845f08bc0f947a1854223ea278c4f10dc61e82640c0150f3531fe00a87b298e724dc63988e898fb201c3d8854a883713a420d4c7b8346082c0f94c798d3e240263bc46f08d202840734c75938e1ab204cc099087e11aa639c5130a3230644c14c718912128c46d4c6f8d3e25ba636c34d08b531ae21f809f08d531a61a3845a98cf1a7c4da4c6582ca152a631c69f1331318605d826e98bf125c60b49df8872277a62ec4ab179d282e2938a0a98b70fec2344c598a4e2a1c53543ef8a3a0fba62bc91d0c72246262ac5e914a9314e2ba85730db5314628c8c3c989f06c40fe47218dbe05a4390812c989b312c0ed84830a6e30e2625c1db06fe30e2624c3350899311e19a85d708921a044f943ef87de1522622c89d11222a544564c43987a22b2620c3350b0d30fe2498bce987b10cc2354c3b88661c2261cc017002600fa608c5950b2206b46084c378c46165a61ac043073130ce2f0859298631a7c4db4c2f8c16107c32f4c2d8376161a615c9bb0c7226c2381c13f04621c0a4edc37713b530a632285ae984f178c2f689970c72266a612c639168d1e1e19a8786984710dc21c86d698431a644404c1f95f2239a221c4430dbd1d8e0218705072e0e643b1836d86320db260ec8bb10fa1bda60dc5df12b130662458c1781e611f260ac1cf039a273220dc41b0a91304e2ca85911823088c0e34c0f954210b2606c1790a7d302e07982869813094c3314c07936610844ae4bc78866204440a8b69150a2f1c3844c0594ea1122601c7b10a91294e31c8a5315f130060ef801d035a27b25ffc9ff0d7d2ff605c84d108952fee5a1896297ab2f741508bd497f3103c1c04bf78d3225725fac69913652fce34c89aa97e3178c2d74bef8bda164a5f6c34706512fae127866297d31a644d14be785fa0bec37b4be58d3225fa5f1c5e70d212f86251869297bf24845eec69912352f6e09489d897b30a845ebc90717ab1a644804bd388420e5a5e8c49f179f17ac34748b1811e022c2a640859162005c009801501092f1e3d88469178e15225e6c33b00161d725e3c31f07da112c22480b507160f2c5e34bcb84ba1e5a5e4c69912dd2f1e19d87570ebe1b5c2bc836a978b203c42f4bc3909e1e5c4074bc18d3226625dfc03907e60dac0058764977b264c5ddc69913192ee6271833708911dde1da86df0eed2e062b887968e23272c38880bc94c30abc15288ec911b283c42f48899112261c29089789113145c28c8976910b100c20683ae8833107c20c86f6853f0a7c47782b311a50a7e14f829d119d21fe1218247036521ee0ec85b490eb17a42d7486b808200f423f485990b22522429c85f10a5219e4808863855a239242fc2f10d852166427893290a72a2c4914831906226ca427c2f90d8514f62108043072d00be03f8540805b00bc01682768a7714f4040853a9097060407f484586820ea2420c5d10bb6269a015c091005520ee41d88ef052e233a41dc2ad052a234a418c609134520b622f815b08b520a607c828690030064400482580ba04e240fc041007e16d23f2c1af0fc920362dc88fe9003032c3fdc27704ea1fe611081c88fe7127c3f5c5eb0d291fa624f87e78be21a523f2c219038d1f8e0dc85828fbf16e4530401f9096007a3e8c82d0fc51ed642987de8f67213c3e847a590521ed23cfc8450f651e7642087a48f3720943cf474d90621e72042c83b0f3500ee40f874c805700ac01d40478056011a011c0890066008a00bc0170109005600a80848027004c042401f910a007a3f1c867003d1f7e446801e8fa3222400f47b590c6007a3d9c87f003d1e9643d801e8f3f217c00f479d90d6007a3cdc875003d1d3642c801e80f701ec00f407980f2007a020c041003d00fe01f801e80fb01f400f403d807a007a029c74d00a5002e3a6800a80e31e9403846fb8fa21bea371c7d10dc5))) (q (q (ReplayFast.packedGroup 6 0x18dc2da41fd843207f24ecc1c904f11f8e28c85488b07160c3f181b713b1350e2528bce9a83185416b86ac9a7f1b2c252868e9a7b0d8c69dc43b0a2a11a269cc6390cc534de52289f2892b03cc60b8483092a0d5269ac0fb051929ae2938a6a9a672a1462846f388761bca698c11301b63142376c0db0dd91bce290846a80471bcc0114a7781b629da697c2f70ded34b629086c29a57145c2a547a588761454235479b89ca2b420b3c5d50d150596219846c805b05940b386c2802303cc2488a46801f09140f0400d801e0034008802d0f361e92694c25305aa2e32693c3ed084d34960708c3c9a47136c3574d21886a136c2254d1f90222a3268ec2530842198a68dc4e515b13466245845e90ab136c2908855154d0d7e293835f08d1345e0ba81029a2b123c23e4d1383be16d2688c09b0255319627686aa821309ac084422d845a1c025d7c51b18c90bf617e8bae94cf18ec533414b8296051c5664d0f8c76147435f4b418a4e2d02686c51515f1342e3ff8d0b0d5531563228c549a1728543cb857f089134262d9864d03bd03c6078819c9a0f15cc2ba86d68f370a843cd4d058c722e32680c56b0d1a159a5d9c52115152d5e08d811702ea0672576c43315d929465288af8962f06443738aae8f83168c06f8c148eb30cdc19789d88d67185416b86b28db3121422e46238c461884030454781a209d2233c46d07f32d5c2d143cd8be60ec21c2c36506ce27321b4c2e105c6018219cc43517f90c36191838485b729143ec427f82f2066a115c289050a029c18080fe842315d412f870883cf072c58b41a185b6185435641718c1215c42dc863903ce1b040b8859f0f862bd43ff87db0d5a0c3433041718c72079c360822b05da1afc2dc85710c1200e436c83f902e21f6c3ec8b6715ea1ffc2c18581141a296435586ad0632072c1e8814b04220f340d0876106d2119c13f41a187a2072c0d082ed0eb21b6c19c843904ff1c2413f828511350f3601c8d0082e318e40f386bf07f21b6401c86c1045605c42dc85710c1228c432f87010dca1dec3b287c10b02279440286ab079a151c02247c187f20c641e583690a3201120f3c6390b7215c43048811101e204c5b38af50ffe2d2c2c18581141a29640f386ab0d5a28c410881a107a2052c37e872f13a606f236cc6390b7215c430486d90d7e20444098b6716962ecc2c046d986c60d6c31c85b90a261f0451888ab0fb62d9c51f86d9114e1a2c4638d03891211ea3e0c6390b72182468186610f8228343db89e5141e2014360830d0d59340e01c86390b7215c430487db0fb21f5c5b387ff141e160c2c08a0d0d561ab436082110666052c1158d018dba34023e0c0390c7216e42b886090cbe198420e838b0b021edc4f28a0f100a1b0435586ad045634040a5820f0db908ae31c85b90c1208cc1158a590f821982680c3f902e2272a51bc45d08be057451b4cff802a005c01e4cfd8a4629aa67cc6450b6133ce34f8a7d099931e623f840d14e52f66195845a89e30d3c57844b9811e02241cc88a2859b14844bd42ab886a12fa0f8c0a701a9042612e87d517b20b3c15088931046217448182f102120b3425c82ab120a31e4254848f094a1b0c17d8a3d119e23dc47985290a4202e403881f10e76200c3fe873f0e8a09bc63d82b889730b3c12e87ef0fda28fc3ff8a0f15b20b4436184ed09de1b7427842ab8556233c2538cfc859b23d424e849b119e0aac482410990ba208c44982cf04ba0424530890518f21b0c17d86c1147a18e448088ff0972200c3fe873f0e8a0ae415d816d0df601c44e587230e7631ec13782cd016a04b421a870918a6288c47e4c79901e1ffc56c874b89b631e23a4c52111ed13c63a4881105760bec51e816d1395042642e882311260b3c12e854519fe2414084874b101e0bec51e89010972200c3fe873f0e8a0ae415d816d0df601c438a873b18f609bc04d813f054602fa25cc85d1046224c25c8cf8821323d442e882311260b3c12e86c31022203c39f8a850ffe1d1c56c86ad05a20ae415d84cf0286183c30484f10dc61bf437c84bb02521c543978709035606fc36f826f063e02bc6798b75021211bc47b4cff91ea208c449854519fe1b0c2898901137e0aac4678c1911ee148467c4cff859e0974408880f0e7e1ffc3a38ad90d5a0b4415c82bb0c1e18240a186e30dfa13c438a872f09761c240d581bf04de0aac6794b418c760d7c5a045cd8b9a23f267ec8f319f717643454cf98d3e23e23a5c2cf04ba1ffc3a38ad90d5a0b4425c82bb0c1e15ee0a184f083e310cc167825d15b21ab416884ef09da182437186f90dba1c8c4e582fb1022203c54287090e8e0ae415d81f1025a3214004846d06c615ea25cc5250a460b3c12e8ad905a212e426f84e105761b743a589cb102e0bea3e5c6fd0f9533de3fe8751097933d63a5880899e704a409280be99e31e2c3434cef886623d2676c39d06460d4a675c4f508b91c2e05c8c488a571c2c2954ce98d7e18e44d54ce78a6a14cc61c4a31811e023433142fb85f618f4360462b8c5628c2672c1550add1bc66728093012e1bc42b74ce58126025c2b64ce3807200d42364ce1808a31860298780859b09741668c6099bf2fd44dd4cd18d36263a5efc491182d274624689d08fab332448a8bdf0faa0bc448a8cd10d8533761b18cdb8b3e) (ReplayFast.packedGroup 6 0x59c4648af3119a2c7435589d317121ab42728899118a0b1416588a919b209cc13a88a115ce12240e481ad04552c7630488c50bce2c7265ec1ad039131863068ab298b70bcc2b885bf03a21f142d0461b8c722314364861a988722745ecc29511292dbe28b8a8a80ab01545b788c880ab015458688a896df0154454809301220ac4152889111321274593416f8d8605bc2354b1b88662d1254ac2d909de1aba02ac05516bd0cc627683310891015602a8097012601cc03b850f0952159c5b782f305e222744508a9516352d7e5af88c896df024c02a84a90122143c04b85670a26046406d86c31022203c5428c430ffe2304049850f012e0154254856715e6233403a807300ee14b404284db14662d4a5afc2af11292d665b788b896ab178c34845439a160cea21ec3630f821d9a02ac43d00aa025c049850f0a8615aa59fc6c30c122e6a2a1c46500ee01cc285854296371a8c2a140dd855a225202acaf3119a01cc03a807700aa136c06e4ab781be14a4235420f8c221ab4107866087fb0ff462d4a0b9502283c50546f185ea1904360405580e601d403b80dd012612dc02a8097087a119403b80730a86159c57988cd0866224437888b90562232425286cf114a2db446246f1912210f404984b700aa025c232807700e6150c2b385210de20ac446446f1887a10cc57988cd0d1a2d2458d443d91222bcc4668097012601d40398077115a143c59f88c9091e10f42b386cf0a2614b4462808509b610d437888b9086a136c34a85b70be2178c45288bd112a18e435f881110262da457a8b4b1a4211240e68cbd06620cb455b4b499022203c5b487ff16770ea42244b37954e2cd65318d208de32bcc466843d0d9e231437888bd15fe2db44524ae585961ab2571c69f01092b5e31e89ca955709dc0538b7c831306242a549e98d1627a42c246eb8dd61a2a536cc610849272630489c8940f136c35547f78f8e204c563476188662d623a1c19116711bc6365817111991ba65408aa88d9b139419a89c8887b123c37840598d9a016214cc3810b5d016614c88a900b2229421e84f78d16177c44a443f823604640538102887b10cc3f68a8108d6143c27b43a986561d0c3554233918a29b446041b7899e015427a88b50a321ba206ec50b0109016606e88bd10ae025c048881d071208cc45c850f09ee01642db85e90d16225446287ef0fda291454086cd08de11ac59d835b0d0210fc21e863b07520dac19587610b0a06dc36d46cd912a024c04880db05662b8a02cc233012e024402c83af07620c8c14c835689ef025c04985130a32159c45a423381ba22f404b80930122179450383af076222a41ad832b086608cc3c88a15089a02bc5558b48846710cc049809108da036c57240dd88ca025c04884f704661b343fa87ed0f8e283c54080dd158222943fb88a9086611a41ad83af0bde2cc44624ac19502283c42b8087103a0d8c554846f19b61a0421f843d0c7e1b0c2d1816f182a225206ec50f01b91fde2cc846516aa17bc1a688c5166e18e466d46cd88ca13dc345423388ca13dc34582330fd913de2cc8097012201dc2db85c71ad22292119c9f5141e146445a807300ea01dc29080850126144c04b856709ea22a421984f7119a133c293852910ae021c40e868b168a1fbc1958a150ffe2cdc22586ab0d5e051c1e982150dba272c32085a504661b0206ec8b90d9a22d428c88b90d9a22d456087ed15021fbc50a8a450b7603744488d6b0ae22f642c28b3516bd1b3636686f081bb22e456087ed15021fbc50a88b51ad62f6456087f70f621fb450787ef148a28fc2dd857110ae021c03a8073103a01dc2c0858504260374042869b119a2b1c0b88b610c2629ac52b864100a61b743c089cb02de00b456b84250a99037656087ed1502283c3f785bb0ae2215c043881d087634b43798b1f0f2e11a411a80df01ba06941c24d6b80ea01cc03b88a9086611a459b832b0892139426888cd0d3602125afc8991647034422e46cd8b761a2c34486cd119a2d7c3f787ff16452d7e3f68a0f08ca025c049807300ee159c28985430d860bc45af4d69875e0c341d846cd8fea1f1c04b80910d9a23143ef835b06c622941d785990afa1b342fb4d678596248a6b2c289001e0a1a6aec27704e605646ae4d6384e6358616e82df00c1357e13b82730b2616540ac83e51abb08940304d5b8d561abc30782d315651f064fa8a8119b611a4237863f0d0210f421f87c099b727d45408cda9ab3092418480810cad355e244845a9aab0f9c0ae806088871104221414d899a1a8c0b9814d02712afe3aa84bd05561b0c1fb816b013604fc11a86fb0e0a272c39186df18a604ac1338796882f184c55f4145883615242a58417028a1bda3e8c89d002a004c00b87d09aa713d436c4d518052009c2c34d4f8b6216bc1b881db0081138e20f84e30fc5063e0c784e70a9533060bf80fe86d30e8c018431986323302006c00d06d1339e0068ce699ff003467f462b801a18aa311c00d0c4528de0068a36989700346254c39801a30e2626c00d189901ee006807a80f3003403c403d801a00f203ec00d00f900fe006803e90d700344354041801a010240fc00d103d141e00685068c6300343184b7d801a2df24f7c00d13dd018600680609a9b0f941a94d4b8a421afa6a4c3d9077d351e0a881389a8b)) (q (ReplayFast.packedGroup 6 0x10445654c09805a141c3194b778d9e2dda5ecc02d1ac12efe1108bab82ba0baa13dc225044609ea5d3c549199629b25afc02d002e3202366c02d051216cc36685b096b72e2c32f4b5988fa03f605380fc96a7091c0ef4b4f805a14042828060963f006414480a70ff52c363638af702cd1d3601680150026005c3a64aff805a0d3463685910b2a20b41f3822300c12bce3e38813174d2b9e28c8b428243101c19383be814b1b7436d80b302420292571c01b01fd22460bd889095af05540cd4ac18bc216c2558c37308f529fe5b48ad094a3139428c8aeb08662044407881516d22a143ff87b115a22b3423486ab0d5e1f8c19b814706ce18545364047805a011a140c2f904c60a02527c7d51215287e35580e9151527ae0b8891c842f085c12a48cd820e152a464c13f001523165a380e915c92306247847a915b0cd445648bd83ba16c20f9c40d00e506a60d481f29173223457247d3941e1d4436186bf097a08d41fb87d2916b0d8c456c5bd0f9d22a62f984a5074d229648582631211228628a8548913b0a3c44cc2a111dd22564a5860912892246055813890af00b40098cfe903b2eac4b484db130d1e7e0c886e715591b360bf89ea8cab091c02c465381f611f202cc02d00b118962de86cc8a1f194c04186548a17173c621438580720e1227bc037182913c64218c1c841b189c27841fd863a2efa0d7c5bf192103761068cc6812f08fc6274095835e07f2049c02d002a004c00b879e81232db4492408594fe01de0168013002e005440f4075818a02b2039c02d149d016600a8c3880af25d46288984805b00b45af40558c6e2b1a016c057117200b44528895198a35c201dc01903862df2016c895055a015c45c805911922f6401685ed00ea226401d88cd01ba025404b86790c6e015445a8891188a2b9c039407580b223245ec803b119a00b406e8095012e015c45c85ed0cf218dc02a88b505461a544488c45094601ce56388a909ca10cc5a44059807600b406e8055012e025434480590b6e1b4c33f405980aa22d401d88cd0d12024401680dd012e025403a807300ee1b4c33d8b5b0c6e196458f8ae28077015445a8057117200b431288c900ea01cc03b869b0d3a0214450851710be204451f84f6805b01641c48055116a01d40398077118a207401688c9007622f453985c30c72024c466869b143e021429f88110a2e2a1457a8cdd1a0622b2049c02d119200ec45e88c50c72015445a807500e601dc460869f0d420214450851709aa2944362402d80aa22d401688c48077015c45c8059103a0d1c049838900aa01d403980770a1e178c2c988570daa1a6434d86570a7e2fc42d88381035a142c01d485780ae22e440e85e3161a1a3a40ec055116a2314210805911520cac02a88b500ea01cc03b88c10d3e021428b843509a230142a441b78a2e13542a4402d80ea01cc03b842119f628fc57988cd005a0242043ca1515a1016602c80571172024c2c8405980b2232404388ad00ae22e42f188bd0b6e17b4462889506c6015445a84210a3218e466d87d71811016602a88b5010e22b41c48057117201d403980770d1220742f088c51182016425684b3036e35a46458c8716a5024e46080571172181c30f8092903b015445a88bd010e22b42db868b0fea1fb43e3851915810ace4ff8a56810f015c45c8087118a17b42f088c9112a0374159829d11222274079881b0b2e06b46b2481b81e60a2206ac01901a9037602b8b58810f021c4648895052a225423280dc84672df455580191ac9021e2db881b010d024e04888cc810f024c02a88b5084201d4039807715e62334016c60f0c22230434f80850a2e015445a88111a1e1eb442b8087103a2d842a686bf0dba00b456b409395fe024602a88b5046622a427286ab16be200c5428b6900aa22d40498091112a0ab414a8891188a2b340578d308a172dd405389f08467015c45c88950a162ac445e8b4f1192176c1194b4f912a142c55888bd00ae22e45a788a50bba08ca586c895094635c2558c057117217242e588c9169e2292285cb0d1192142c02a88b500ea01cc03b808509aa2ac26b8c2ad11211b362b886cc9adf10cc5b64d6d835e07226b5c0af04f535a606884609a1700640d68b7c98870cd427289c8963b02bc58cc2c504e92c5600d80d495ff2bcc4664793964a1b0230dc4e50d55015e44a8c4304fa2d7c02b80dd855a311202bc05701ba2242115c0ff1ac9015e02b8b5f0c6e015445a822b117a186c46288c10f2622a42198af3119a2c74272830d16da0d6c45285eb0b5d1e4e02a8be10cfb1a6436a461b80aa22d404b80950bce19f433c85af119a181c1ad830d11520f362518cd8861b146421984e50f2508ae5af8055116a14642328057012e024403b85990c72186c46288cd045622a42728aeb114a12ac2f983cd061a0eba115c07500e601dc5738c8b0542225202bc0571632015c2db822b115a2bfc44a85d7114a17444628055116a146434887eb0fe61b244488b1511512bfe57f8056962b23340c884e516722b1a115c22b15ff22f42df889484572c544648aff04552c664648b158baa2252115c8a50bae225202bcb1900ad059e2b885a080af015c45e857118861b044088af50b42072c58a807500e60c1c1424057912a310c02a88b50afa015c3608811101e204c51f87ff1696) (ReplayFast.packedGroup 6 0x38c671785b496eb0e8c6ea830316ea17fa717c32307012dd65ba84a3051202ac07f4e2d9b7a01fc6ea845d0476091412480831b5e0c0c7158485093a38b400d80ff051138b6712807a9c57389c33d868d0da538a65bd88309c4f0e841ef842c9c430b9c1134dbd8d4636f2152c2a5051e24da6decdbd1c4205f41834e219b7a0ba45bf84cc9c2f0d8c6ae4e058a260bb42db8db29bab02a47024dbd9c2e38841818e0b048a09242da8b730d36386c17482ed065616dc6de83a31c4e144c361880f0ffe26dc6fa88311baa0b14599483190621ab2713c4cd1b6a159c0a68e2581560a226dec5b706561a6c7058245049216d45b9807f05d20bb44128dbd0999388e03f80831b6a11d42a04e219c2e1a6c1228249047601fc0418e1b05d236bc2f9867b06b22094367805f1c2a133418182890392150413980f30faa387e48582a311a9385e7058245049216d470b85f69427284c6eb4e179c2e387653089b4904b01241ac801b1049386e1d083df06b1385e124869b047601fc1748daf05da386c02e805f1c2a387470b84cc9c3b04e405489d89c371a6c174835706b2006c1d183a10cf61b4c70b8e19829a159a70bc5b71bc1385602e805f05d5382e1ce8323009136be3518dae9c1326dc6fac8310d8620444078b670ffe16043568ddf85aa245a6d7cdf519e6005412080731b5e16340d94dcd88e60e02679c18302fa33ca6d7c69f1b5d36d636a86929b5f36d403f8245048237341d181b3003237d453e8e091b5e0cac6ef4e099c1213326e6cdaf1bea29f403f801d00320cac1a9805d027213346ef8e0a9b5f09246d7839d10f536be6fa8a7d049201fc00e801905da0cac2db835300ba0f7c7058139036a133434d851310f60e042968dcd0bce38446d74dcd8d3617fc11d82491b9936d63518db49c2707e40d94e11906226da707c171136536d66fa8db50b1a382c34f8a7c9baf1b0c3608dc30c7237126dacdf51c1e0e7400e832b06ae0ba4706805d1c16006409c84cd0d3e36d26eacb7305da375a6dac513002a09240da85b710f62dcc6ea85f31366268c2c28db50f6d375600a887b16e606d42db8dd49bbf06d417685b70a26377a6ebcdd714721eda707c01d00920d442c683d91c17382c706c18302fa1332705c01500e609040d94e099c0a1172700ce010faa381e4a2894702e2252a702c14f0271380e34f8dee9c031f544a74c158106020400c869f03b606cc60a820100b604e4266840708162b2a53cc25d14f137fe47f82a1123137f608b811902aa03626fdc91d1bf30a8c4734df792e210cc4c04df58d4637ce0418df181020c1a6f7c7d5129137b6219897e9bcf24fc219893c992300741a88c911bcd37ae00e8019099a04e402e83511bd30e8c1ce847a9bcf06cc02f82009bcb2dcc6dec513136e20c46de4de38b021aac6d4cda912d537862898db29bbf37745b98b671bad377640886c29bb72d9c4d18b731bb3161448d81bb1201375e2c289a29bab268c4f489b49ba713942244dd18d16269a6e7c2551b9b1b4c33d4ce996e620c44d98dbb19d1372e4838939052224826e4c9850a32267a6e3cdc502e236ae6d5897a9b8b265c28c897c9b87260428c899a9b830d8c4bf4dbf935a0d8c4af4b7396e6268a6d7c6c310222d9c6d74dbd8d8636ee4088da596ce36926dcc97f136a1a2c3f68a0f14ae26626dbc9830a3226726daca0f19d136ce3618db1902236b651f8dac9b5f161c4d14dad8d1626d26d5c519132936a627289949b4f16ac0d94da58b02268a6d1c4f5093210ac6758da195ae159a6cfc17b0156040a6cec9b109b6262a6cdc02b0235366633d8237042d365e5688449086a25da19fc33f07560f5c1944d9584d21c1a6c9c0f7090534662458b2297b7034468c4125824a2f6a5b5c33516d536462f28afe8a7b23ac4dd853d133d33d614185b4956333d415d4487890e2ac26c7c5550aa2116a6c6c37d008121165b18487080621126c5c23b0cf52fb65f6858d1555362642b82889b0f194432788568e5b1cb437c4d858c6219e25c6c2531719360e1be837f002601026c0c5db11fd349e1ca8d27073135fe6bf815b169e035a6bfcd7901ae35f6030834f08b535e602e81551af135ee175805d02ae05746bcc42f0acd35de5be80d700b607226bac7ff173d35ce2d881dd010935c63ff8b1996321aba6b4c49d169e11726b1c1c304ed358601581189abf071463f85968ac700ac08b81130ac612b26aec4330f0935560668274862313941888d550d5d2c2e5858a569aab146418583131672295a188c4e50a321ff44038a0f0f62295c188854a9a63136c2604d0f8ce219ac1134cff8d221a4c25585f8980b0ac4472427f8ade09fc2b248a189a20cd460288a099f7086c1004ce783ba0a1266dc12918a52fe62d88bf90b65331e3038ac483f707ec00a4c9183b617f2337c66f0ad1322e15788f6990f0d8c3c24c8184ee26fa2ddc5bb11fa17244d045bb8b76175447f402d805a355263fc02d1ab931b60168d62989f00b46af400d805a0032626c02d19cd18ae016862a8c4700b43114a37805a28da625c02d189531160168c4c802b00b400a4013805a004a00bc02d002d141e01685068c6300b43184a9b805a2a6a4f7c02d13dd01860168060988734b44c944fb805a13fc27d80609873055c2a34c1d805a005c63f4c15881a)))) (q (q (q (ReplayFast.packedGroup 6 0x356422b8279039206b400c8139010227ec7184d5996ea01fc6e789fb9ba227ea27fc5b70da600446ac83a3074226d46f78de1099e0e1c22c84fb0d1613fc3f787ff1ca637c6178894e9bc326d46dc8b231809374617889489b730d5c174805d099a22441434d598022333c1a985fb00ba017c1ef83e3099a224414685a903ba373a6a2cde9199e0d4c024805d07c63854266889108fa115c13a8dee968b13d41c347f188b21fc258dc9bd120e0a7449c47f196e6394c4018b67147e37442c289b5036a32023dec08114f9004635180108f3b14bc20943699a060da423f456d8bda17cc1a9455d92de25fc58d89b489971a2c3fa876d1202257461a88e486d314dc42b430982fe215a008c69f00210a4e491890b0526235211dc45306d1004626584c5002108ae4ba843313090046115858d0996133c195823b00360c8c1a183470d36157400885e3061215b471f87b31c7a2b445b488030f3915b623d848f1bdd0c26267830304e608cc13b82c518be02bc72e880316d225bc6f6844e80231a6c2c683e3065616dc3f885fd099e0cac2db856d090605fc0088d59061201cc2da40118656133c2b680111bdd15b62a9856d1c7a042458d890e80230bb40088483050635143de8db88fe3133c3da8511060609cc3f8801116f91fc67288ae110062da451f8de08abb08ec265869b04560d1c191858d07c60cac2db85ed0fe2133c5a2855d0abe28ac509848302fe0c1a6dcc90511d20a9c48f4b4588f628ae4da8a2b0ada28cc4ba8b1b13091fc62888def0f6b056c0ae8278847708ac26587b504750c2604083088f6b13d422c858d04ee37ba3cec91b15b2252211dc22b0b1a132c1f185b700620da4405839d074217bc34d823a8adb24f46f38b4484770f8c3ce815b0a220184368856d02ee2b5c1838245048208ec11382e7018606cc03d479d88f60f8c1768db909f21e7403047b3927a0424487479d8da215b40bb830704ee090411d8e2084571a7c115401f8f661e743da87f1003d36960bf817d015a01e26c5ca331289292623d83a307c60d64229847a8457132c262822a942709246c5422b8996369427e845309ea284c72d8a130456132c1f18da508a613f427a8353003a36d42f3800f060e0c0c0bf8288942708ac26583e319da3694229847b08b213d417685b714920d046f88a13060e0c0c040817f02fa195c56580ad103d37c66d28a490742132c2db84fd09ea13ec22c82ed0da613fa524c4cb1b4a13f427a822b09f611645248df11c4d397635789b694930bb42db86d30bfe13fe4fd867b043a087c13c8dee8457132c1f18ced1b4a13fc229847b08b213d403f8249048a292400d801d068216d4181819d0056046c1154a498996369427a80831c4e0f8c676845309fa133c19583531492396e2f98db4949316dc5244e4f933214644bf4a498476091412486d30cf6393c524430981060c2272cc92f1caf0a5447e4e4f8b6a2dca524ce4f1492392e7088e4a9c9f269c4de89c91371369634d8da49bc31a2c4b98ad11305369626583e306b2133c176832b0b6e393c6d28de09c9f0cac26583e305d2382c70d838706b20e8c26785b71c9e395c6d2c5f30bd6369272bc47b099e26dc1768e571c221aac3fe8a0f12fe1b0c36085190c6e104c00b81770da215b44cc4e5785da16dc2f489fb003a104c00b817f1aca0c0a72ac7ff1ca72dec3574e4f89960f8c1ac8e0b0656133c2db8249048a16d472785f31b4b26dc7088b731b4939464ba8985163626f26d2c6ab1b4a200a727c9b51c9b0abc4804e4b8ffe1aac4db44cb8d3e1a8c2654e49893637ba723c9ab0c7226ca722c68b0fea1db4650c95d120226ac4bf8ca111c9390e361880f0ffe26644db86af1c8313944b74e3b937e26d2704c65700ed36be71f89b50d161fbc3a38daf123538161ec832506a10de623e837908f537d64a38639129536be53c89488beb1a2c2a9c94d0212247a265c69b1bea382418380831b5e08ec1208245049217d42c68e05068e0d341a7807b1c4611746e684cb015a11d42da85410aa6126c2fe4e2381960324173822700c138166fa85131c120c1c12283030bea0bb470285ed1c4638ea71fc94f0212248271ec93f0212244271dc28901b638e64b786c310222a1461e897e9c470914181852d1c460a22702ce051be938ce06380ac99430d8c6504df59c1237d2712c923052a23c2704c08114fa38326fac3030bea36bc1838083048a29f42668e251be9325e12e8c969beb0c1c0418a7d099a37542c6807b029a04e41a1834502a209e470e85ed1bde10bc6804dbd8bda33ce48d8109129117d6351869b0be9284e50989b496eb38e426649fb8c6e36c436047cf86c61f3a1bcc0f906f201022facdbd19e636bc176832b0b6e0c1c1818083049209145ba85131c6627ec2968e370bea126c2da8b731c1211741448b23019603fa2fac0831c6e0cac2db89b70b6a2dcc2fa8df507460d0422e80cb00f538de1ce8e2e93f7020c2a08e370bf20e741a089fb01f201ea71ccdd508b938de2da8479051138ce679830716ea08ec1248083060638ac2a98e331c6b1b3c3494e3399e60c1c7028b748aa7154c2aa867a9c6317a47184e2b9c4e1504715867b0da617cc2f38a7308fe03cc4334e2d91fa0ab44704cf3810233ca5bacdbd010601fc1228a7d099a375422e8e2d16e9) (ReplayFast.packedGroup 6 0xa4c008858d00ea0a7c68c8866853f0a7c2968def181608ca14fc35100ba38146f584cd1122120c146835501060782149c01f00ee1a7c2db82931cc226d42db832b0bde178414f89010552246a14fc9b51c8a12745914293803e01dc2f783510d3e132a088ce1504e501de03a869f003e01dc088829f052515a620683548ac714b42428b7514fa101c23d429f936a33cc68c829e85270a4c1a884cb8b1a38544da827314c10e76147892282230a4c2c685b702220d3c4da8d59073a0cac265856319e5132e20a842f07fe2dd424e84ca8ac71b442b284b188ae09da088c35107be26d473086d1073a0444679439d8a261a2c5088852822315942b584b1022209da149c9b50bca391c2db8a9e81b3275c499407780ea1a7c00f801101b20a4c03b85fc871f2b5c2b440778b1a00441c780f9007a305453e8e0910fe01dc23c847716ea37aa1c7cdb9188a0a32149c3a3073a36cc6f4428b871e266210fca0f0403374436041e59296042448e40ab815600f206cc01f0022163434f807501b217f42b181e5182a1fc413b8cf283cb17f46738e0881b301d434f801f0b1a00442db83a30742179406c410d8faa250a06cc6d11cf615942b785130a5e391c35f8811147e17d4139815704fe09dc08680c3051600fc0eb805880eb01fc00f82010bc21a7c0408a7d0aa617bc2c680d91922079432c8cfb099a14c47138dcf0da619ec6cc821f036609cc03c87d500ea0a4a67dc07f03ca04dc03c81b319f609cc71d4c91810229f42a9856380220a1a06cc08114fa154c1aa8a1d06a20f7c06c4173929e250c272893c81b301fc02f805d010219642a98e151b9e14c46f084cd026e05cc139856701b2158c2584b9585e2251a54fc9330d161fb450789d71291154e0c08c908403007c008869f04020d342fe808114fa0d3c217807f0cae16342db86d104ae37842a98d590a72133454f811d026e05ec0308079090611f42d58457172a1f547338dae9ab3356472f8db68aa702042a983810b5634d22a9c07f1596154c102813701ea388c0564c9182f61332100c08114fa163464885fd06a20f7c03f805f040216dc3688de11cc214e4266813702f601e46d384829bc314c473c84cc992332442f285b70da237847328e6f1ced324603f858d1cfa324403c8e7f81ea0a1a73ec6d10b6e0e8c1ce85e51cca39ec29c847a9cf739dc4da4e7982e615aa73bc68b0fda283c6eb82af05e223c26e0c9dd0f350e3e4d5895d180e37041c742bf91b20ab447a422f857e08bc15d4e7587460e842b34e738b6e39c64da868b0fde2854736c9b712fe26643cd896e9cd725b44b28aa912a139a645888b29bc324146d8c295126d32064bc84e512c9007e34d801e8e5b1cb40de487b8b0e198440fc25311f901de03b887b103d1fc6053803c803f1a7c00f45f789ca265a174c13700f1080e49781711269007e101801105d2007c5a285f7050a37822fbc5f70bfe1fc4298852f1c1207746f0401f803e37ba3dec40b14f9007e17485ff073a0e8c2fb801f098a117459180cb1cd6154c2d48284803f0ba42ff839d074617dc6f487bd099e116427d801f0b521fec5cac1c10366086c13c401f900226d400f8553038232023dec45d1646034c0658e6b0aa616a4146889101fe1ef426645539596207a174c3870b6e39a431b82e91bde154c5ca8e7085d317dc73485a90c6e0d5c1c382e90a2616dc6d842e980ba0ba42ff84cd112226d4146829f1ce600640548e6c9cd30e1c2ff839d0bee16d47348def1ce214c4297807703ba26fc2a94e718bfe1fc636887f09c33207c43d8e190a6214bc00a4e6985d20e1c2ff85f71c2239a473880a9099a26dc28988b9129139c61ce85b506ae01741748387074a0e8c2db881f01ae076c7388e73030205e408c4e7385d20e941d184cd029a224408c4e719baa13342898d589cd317dc2ff839d06ae39b400c8e689cdf14e46f44e6d80be072470a82789cd70a7c4da4e698b6a2a8c40f42038d3e080a733c2f31245399629887f090d711fc053886a9cc72bdc5a348a59baa09e212dc25b114939864da8e5f8d161fb472eca0f1ca325fc4cc8dd114ad38861438285007a075c42b42038d36080a6f0c9b51bc2127414f4de1853e2c8c4df4db19b621afa6dcc1dd051936ce29b853908fe20a442b8c9d10d5080e10184b98b6e12e217cc2f912650a76499829d1201368e50789e99ba21b0a25cc5131ba236ca109c9b516e61a2c3f787f50fda28fc522876d141e12e436189a313d216040138213136e22044a4897f135626645358b6117cd35664fd8db29a2f046c4008d17022d27ee49982f912911fc61d183a10ac913fe6ac89328407004427f8b450fe2368c1d1839d074217a42b385650cd219c44fd81e386ae0ba402f84cd029a104c0b980190026078c101824a9b472d14667835300920f7c6cf849d1075367e266856702e62dd26a2c485148d1fc63f883a30742159c6dc89fb93f6387258dc2f1128927ee22e80cb164605343de8da28fe3333c1a984cd00ba0f7c448828d0bf62e142d585a903ba00fc2098137002513fe19585b71a8a13fc4fd83a3074a17a44da8b1b1bde0a7c6cf84cf0fe20e1a6cfcb2306ae0ba470a84cd053e367c13a80c3029a04624fdcd4506a6012402e805f07be0f8c70a89fa9ab32e1c4a449fb999e13342db8def0bf6)) (q (ReplayFast.packedGroup 6 0x28740e4828d04b638541398b4484b71b3c6f042278bce17b4192801d0d46006c0a68323065616dc681822704b601fc2a981e1051a219c5a2836989462c8a12dcb750946078a113c49b044d06c6351825b0a26311434f8075002217ec0d889b712920bc45bd8e42836317ec00e832b03620da42f58b730a2616dc2b789ab1c8e32744088af5156a0a121b4c35900be17e40e48e1504e60e1a0d8c5fb06d2006c2c68343005614b4289807f19e606c414380db12920bc471c41b1887e1a4c2ad81b08bf70da41a385130bf6203c3ff8e29136d0da628986710da20da454f828b914a007414585ff0bd62df60f082848bff0cac4db8e1106b233cc02f81c904e60b142ff86ac953f14dc29c8016914b00742f181e1050a0a2a1b4c6710646007400d834706820da436a86d10bf2344c5f0884b050d0da629c848906d11b4620886568ce709d467946718a5e14c400b466f925a139449346699c8226622ffc80316d239b2145c323003a344c19585b7193a20444078b670ffe26dc1458e1116e6378a145c5b706560d0c14545fb993a339c22b44b98972246a2b7c9ab1bca268c4058171192112e6616890084b71a6c622869f0d46096c03a85f30bda007425c835900be38540e482731bdd12e603a869f0972155e2518866897301d40088c45003a0c9434f825b0d46179c2f68513065616dc25c8693050a0a1c334867103c2154c0418e2a89732dcc4d188531022219c5b38b231bb1096e622869f002201d435186cf003a006c12d85570d25096e2f3852d0d9e17cc2f68513065616dc2b58e1b06b215bc02f84a90392212c5be828704b612e22b5c6cf09ff126c34944b996e612e454f8dd8897325644b5897b1c2e268203acc45065616dc25c869f0d3601d42b584ff068237a473844ff8bfe15ac192869b0d3e1a8c266801b06460cac2c683471ce6120c2a984fe8ad7006c192814d1cea17fc192869b0d3e1a8c266801b029a0d140988081085e1b442b541318b1a08146794075988a12e40088131064a007434f86a3099a006c19185b700ea17ec2a98a1d1cc117ee09c805b039213fe1028dee87472394151891a80eb0c9400e869f0d46133400d858d0bc237bc102807f0aa607841468074840b351c4524131988a006c19284b9029a089c1d184b9188a006c192814d0262007434f832300220814040807f0aa628742fd84ff1c3615ac3348e31050e077a27fc227093a30144da42278cde159a102c4cd0d46375409c88251aa6016c6b48a3f050e20ea098c011188a006c00e832509721a7c351858d068a1784266811d029a16dc6cc807f0262154c10281e100c20a344da8227058a1a2c3f7874709fd089e1138d0f0ce536666a38dd504f23872339c6730ad512e6351869f097135663ff8b7b0d59351627285f49a3f0bcc49b4d19951624ba67dc433155133a64d5895d12fe26644d98e4715e628ba64ece470d7d2b9e4ae89b315ce2662648c2f31269316e17989308bef17dc4b84c458d46012221ec8bf110225744d5884711ca240421e8ca0982b0bcc499487b941e115e5458932887f12a45be41b1887e2df2088ce130029012634d81b1003e0124088887b0bce0d5c2f583530bce115a51fc55301fd21ee088801f009221ec51f8e02968b1f546ed89431246347c49f402f810600ba51fca3f0ad92a7e3df8a03194128fe70a869f0a8e219a43dc1b110f617e24fdc69f136e26cc6e38ce890ff26dc6e28dc310fe05c44bd487f9b8a14640b8899488af385436a827508ae1a4a43dc1110daa007c1d18692901726c44d489bb120e24e4264c63918b512c60b8894483c71a7c4334111803e01240d88011065616dc5a2849b03c617ac2f38ccf06a60f7c6cf84b10a5e38dc08883878bce0d5a088c49b19d61a7c6cf852f0a6238242898e110222032c70c807b0c6e21fc0da88531022204c5b38b4b0b0e21ec4d241e3803e012424d8e35036217e41ab801f0092126c67581b1168a2c8c1d0832b0b6e1a7c7088b731c8e13246cf85131b761afa024c1e3003e06c402485f306af1a7c67941e3803e06c402485f3074636d400f81b1009217ac2f983a31c16386c00885b706560d5c088805f04b21a7c28781e313f637920f1c38703c6159a088c05f050a32f408841b18d3606c23cec9491c8e2d1c408828b8ed60a2a11dcb69089906c600f85ed101606c411d856389ea36d2258c52d1b3d06c6258880b003e17b434f8e49036225241c1c10904af23b414a89088363007c2f6880b096216341a7869f05ce004422e81b104ae37bc6a280fb0ac5095e2f685e30a1e17c46f783830f3906c606780c5050a018401f8c9d0362095a3cec45d069e17c42f68c9b09922844266879d0a620a1c0538e20899329f426483ff81020ffc6d04a11885e02042018b74912324cc446c295120112c62c6880b0d3e12c459188669017007c2c6880b0d3e36f42c6811090af2be44ae425784ae089a33dc25316510aa6154896c8cb332044c245f7937613944cd42a98bee26c200fc69b18ce007c26785b705521a2c3f787ff0bfb1a7c72945f5911a28ca265c69f12910aa61578906853f28cc0748b46853b1abc1658aa712150a4e16582d5121501de0778856803f1a6c34f801f00eb0a744da401f803e01dc2f085ef00ea1a7c2c6801105260a7c2b18def0d3e007c03b85ef0bc2) (ReplayFast.packedGroup 6 0x2522052ce470c0e184430785971292211c44088bf120225bc4bf81c31bda0d8c5a08d6501b611b43ca8799150a1f1c40881cd145e1b043418577014a324a5aec03b1ac92b9e674897f0d022b9a3e7c4a9019a06646cd462582e21e744af86251335084e5ae8c30829310cc19a82130f9e1f0c306860b02912d7634f8b5d134530ee252869296bb1a7c0b18e0e845b18e44a288b710f220fc58d82cb118a2d1c14f8b5d0c22183c408880f09de2bd43a38ab30b4a08b415c4467850e036c2334b5b96b61aaa616c29512692ae647a8295124d2a260da8ab8896312c44a541638d3e058a50cc0d10946345a3e0c4a90d251a1e38686868cd71edc4f9458b866a09d413980af036a28622b2c1ad007d15766d585f4840b081410385f4887b0b2c1788369106e22ac438867312c90da61b18a88835f33bc47b4163935626dc0b1866b0022131c367868d0b16116c26781af0667394c72e87fc835f219c60c889082c726ac4db85b7098e17cc2f68565185a268c5b98a2712ba25244238881117e25fc4cc851906c2058c3ea836912fe14641b18901117e220442388e5087a1f0419987b70ffa06bc2ae84eb14ae2acc4088a8515ea11bc0b380df0e0130b64d585650b1626da336cc5f0465162e26385ed0be625bc5b985b71492200c5b38af514f6156c4d1895d129222fc5bd89991ba219ca2b2c4c70b1613d424d856508b619b4008458b898e17b42f985b71122162c558c48f0d25052650a814915a1162e4ae89a312de2dcc19a89010b161a4c2548233194206d469b87688b170a8448d44678b16119a0a4c149089913ce4838295127105260a484f285df098c1658ae505de2ac2612cc3b1305308e4a58ad311e1307649a8295120530164cc819111c92fb6110815100c12e360bb817f02312dd635586af05962252339c57109ca1abc4018b670a1e1ff43a28b69066a27cc312844908a21854342843705760ae409f81a30ce52d7e45d867111452d1623087fb04ee070427d4b018cd226da55ac947127e24ec6f38aa8953f1ffc526c9b7149319a47294a2b936233ec4ba4a1d935227cc4ba413180b604c22cfc963043e167a4fdc54b138d27664c28659146624fa076c0ed0079271e5198942914b305c40d8c0b0a6e14e4039427b84f613ea00fc6d101a2293400f84fa8f4705c44cd44f380a61e8c279487f937630944a7415582aa055c13a482591aa28cc475479d92e205c44ba471b930205c44c246d189422c8a00fc27b003d19ce5598c231b2a1b5a2a7c433124d105e00c80d6840f254c28c8956831b023c045854e82c70d8c26784fb040e0634408880f102a2a1457a87ff0f62337423786af0a9619040b18144831b0d8c2b883610d7e1b0c42782fd0c82105c37d87910f561c6c20d854b18ee06345f34417948a1ffc20b855c8ce3023c04488ab06c60e5a2aec55d0bff185466945fb836a35aa2cfca331275144617a85108b17072c142407586020bfc03a456f835e271c6a0456d8faa25122b1c01316bd15762758be682cf073c32081668ab700e401b85a28aa716dc1958b01003d086610c8d6c8a232a54697414b89de052c357450f866e184c2c044c78d3e131c4da436f81f20dbc02044fd80be357a158c2af0562233a263c69f1c991316065846089672d2c4d98999180e197a248c4ef09da2aca21fc2cb171903ae075803c884f162c3108c7e874315dc2cf413181a604c21acc6e50f020d621c3c2cf04ba0ae21acc395072e0f2c21343418b12007a15ac6c30d7e324431c8c5a843f258c102c95109ca255a100c96306c6261200ac30105fe00520d8c2b50d8104c627d846080eb004c60e404988b6118406884b2802300441f1801f0092179c102845309fa158a024c69b003e01d400884cf0b6e1a7c35184c700920c8c0d88a49026213d473041b1899e0cac2db834714560c8c23d84830bc20d1c2c683e319e606c43da84910a2106c61918bec803f1a6c00f801107c6087c1a081b10d461a7c2678e471c96203c10043418b6e0cac10f801f0022133c1f1807506b237a4351869f1455087e34d821e851714644b2421f851600441f1801f03621a8c34f84cf136e394c723821f0ff90a2e34d869f0d46163400885b706820a2c4db43419b5a200a145c4cf053a2b84139425b853e2532113c969084225420e8c8f503a2249a00fc01f002213d427e807507c60cac2db825b044e33b468189fa84b7007c00884f508b20f8c2f6856d003a1a7c35187fb1bdd084e2b88a2e803f0044229807507c6007c1138ced08f5007e00884f509fa133c19585b7044e1a7c351801f068226d44db868b0fde1ffc35589a30c26393c1094227868e3112102c5e30bd60d620d8c5ed0be60d620a6c8f3052a2492098c32b0b6e157203ac4c500230044622801b003a0c9419180750d3e1a6c0d884cd0d46089c12d8131029a08142f58de90a1e380443f813900fe0a2a102c825010201fc2a98657070e17e20a6c323064a006c19585b70b1a0d0c2f18def040a154c50e879c82631a8c266814d1a020e841ef842f1c360204098425b844e0c9400e86a300360c8c1a3834104b504e609c8dd51a8e016c4ec425b8bf2096c040807f0aa6195c1c3c2871a25096e2668dd51a8e19ca113c325003a1a8c2668323065616dc2f685f30bce089c41283591c3601fc2a9805f03c2))) (q (q (ReplayFast.packedGroup 6 0x13b4277880f0ffe1d1c64a83870dfa1cec06e42c9896e144c2a2857b05921a7c6e8897f1aba257258dcb1b12f625646aec6c30dff27fc67d42c994860422130cce90a2609844b6897d0592251a163c69b136109866748d5b0a5e14c428982c7127e379c3a6893d096e1a6c130432d8c72357a130c229113e20bc434894f1ad624ec1b18cfb1aba30243c88a8504be098450a881106621b0c17b86e513961de436d83b7065a1bfa6b5c94f094a290c3f384b0948712943678a42858f1a6c1634d5f8b8628ba39fc4331abd0b1e6748d5b0a260b1a21bc69f12b90b1e12e8545096e15ec16488ab106e21c44c285f505e20b1c27684ef10be2044407873f0e121ffc3a38439086e111c64a82b904de1be40d186de9abf1e5c5e24a4b8d9e17cc2158a4a8af70974453883512ea0b1c2fa82f11172217c1ea880f0ffe1d1c2bd4d5b9992132a5fdc68117f626ea102c9a91b5208144ca4d5394c61aaa6a8c0e9109d3526257869287c30f8421846598d4e19642fa4d31901e2d1a674c0d718cd2afe21a8abe974f00945d345838b7e160a647c2d11ab531de00c8c7698b310d46984c4b9162323a55fc025157d2e9e4588ba6828b22c40a245839aa2160a450c433114130261b38c5882b7056c6bc4845998a366a0b3c5bf02cd0dce1b9884487cf0f9c60448a9885622a25e5c1dd18950c962068dcc844b0c946a4402d844a00b228dc51b176b062c2a540d78d36035a1b7c49308fa0dbc23d4b978cfe2ed42164ae795ce172c2e1890295cf257c2e288f281af029406b8695092e078a570c69f15cd1576570855c919b070c627421f8a32233206bc21f01ae02946748bcb0d2234dc34a80a9094a157c2668e050d3e13f45cb859099d3087c0528d3719d2387a697c2a3121533a6674869f1a5d34de25486949a5f042448d4ce99796087a64bc28f052e2342390c29711a915e648485778546234a273c29711c9087e06b821f136225d44cf8985086637c41b4896309ce15dc49c44e7843e267c4d88985129e372442f8811150a015c06d8975086637c41b4896309ce035c6628b5c8aef0a5c66288ea89cf087c4ba8985086626c44cf888b10a2253c06b857d096e248412e8dc91be2217c408880f178e2a14384874709ce015c2bb8579192e027c390421f843e19ca199c6d50d21087e199869f043e250c49f85191ca227fc55a421f814a035c199869f096e1a5410f899912fe029421984e51692394210fc96912ca254416582f10a3239441b48da3101e1a143fe87a90e8e33a4275841b192a087a66eccdd1a1f24a4678c29511ed33762728a330ffa283c4018b690f360cac2c886191ca1334e0e189ec97db24fc28c8de71692214a199c0a517da318c34f84e506652fb65cc82be8417237c46d84e519b90526493829711b1035e06b820b029223041ad848f135226c44a780a513ee1e664dd84c51cc61f7a0a4c20b12ea26c44d480d70a8a029425b87a7137616e40a4822d894a1a52105c20b01ae123c678420b97da035c669820b134226944bd843319e212944ac85c30459082e5f68e0719a62fb46878799135a25f44ad8609059610cc2e783351ade2b9427784ed10061ff45b38a0f0e8a31042c0868316822e5417d88b9057214a410584f08f33343c5f6869f0f31345e4988d13852a23fa687c0d7094a33c6052869499a72fb4370c6e112d932961ad8415074d32160ba819a97db035c5e5c0a50f4f1b3c348457b992a15ec15d47a392320a8c471479d933e26543d189968a17142c3408b6c8dc31e744b540d781ae318a339c2a919a50b26219885f1796203a06bccbb014a035c34a84930d3e26dc524880316d2268c4b787a712920b2c1788672815302a413a82771c2a2fb20afc22100c1035e25b80d7129e214444588cb12ea26a44c28dc91be215c4219885f1022203c40a8b69150a1c243a387b11772015c234826304ce09a40c780db06ca0d9c49c828705121b8436f82450e461be41838c850592057c15e81ef0e09035e06b84e518dd087e41a88a715661c7432c851910be203c3a38811150a0bc410f84ab057d087e32c821f1cd60d8c3428ca508dd035e34f8332815302a40a780d693cf0aec384816d086614aa339c95d110222fc2de86728abb1a144f38274887b244466e8920840b08142ae85bd087933a6674893c99df0a5c4754c3b8ae20cd461d4ce992ea259466ec5190be9334e4a389b11b8a17d2650c2ad11b1324e2e588fc814b1a6c0524c7781f2359262fc91705462382622c4ab0d2530ee6788448942310cc1b448ad8d9630ea1abca111b3d029665d80a506ad1e667088e4713461c6c0b8879d12be36fc456435782c60d5a116c36316862d04294822c8293214446589bb1352258c4c284c5029119b608489168c4b38444db86251345131631c89ba88db18e44d243b985462482052c0a506831a7c44841318d3e268c707880a814b0294263846d068204c427e84fb00c2355c262845b09460bac13981c31aca00f41dc8a3e88db131c05281630d3e18bc00883790bf2127c6da437989ea126c22d421391f60a5449640a58d3e26dc34f8891098e029410985f102c6317c336803b038a359407c846d18be123c1bc8d7b1afe09d2236c1630d3e391c4a48b01053d029634f89b70d3e131c10985f10682058c2db889112ba26cc72380a5118a) (ReplayFast.packedGroup 6 0x4f60b0813d0e5131963078c6499270b2c4854c8f802e2a7a420c5e10b5d12461688491191d059601c803502ca21c22ecc5d90bb623ca2eac19111ad17362e689b90baa26922e6c8410b9a2412644c961066a269a4e7c969139e265263ec5e3081531be01a8b0498cf1a346b0478584c61e125f6c22712e12f364cb896912ae33ec4bc4bc392d22b344bc45d58baa240a52fc9070c12240a4dfc9a91906241a1e8c9a914be26c2152c2a5137e247a111c5e504450f2e1e883cb0a912e561b883289713011c1d54237846e02522e3c5c70b9223ca5aec02b022529f62038a7d0b22016c1ee4b2593762b4c4834b1b8b1200422e9c5d30baa23ca58bc371074d2b9e19385ae95c30a844674aaf8ba22722062c0c508bd09ee2518b2301a209ec25189c300221a52500c5f114012a7e1c0840a93db27b460981c700be0d42548c6cb0d1d27ae4f5897e950735dc3fd45558d22155434a4a4f8c0e16447084a4b82aa0672524cb250d7d287617989389423103420885ae93f71abc3048dde847b08f411c85b0848708fc12185b093df0dfc46049eb9ade257232bc2490cad27764b28969151a249a020c03f008216ca2dcc96b0b722652458cc4112b922962d985af048e195a205c5b30caa16ba203c40b080e16ba207c5b1081e16ca2bbcc970aed035e08680930a5a1a8c06b46258c4a23aa0b9c5c515a5024e08686890d46024c0b948259522256464989a08d2f2e6c361467f803a304a1eec2230b220f74030454f8a9e24a2196c32d12f9189647188e702e22382111c59504461642101c2031261016602c8d888a73246449089eb122d14de4ae833512dd11d64238881117e1bda1d1c83f10f222dc37b439d81e61a5c605413189ca20940c889fa821b043434d86a301ae144c429869f153e203a086c10d073a1a6c09886a301ae14e429b85130d3e0e8c5b98625046606d438d84750d2a16dc2f989e91022203c5b387ff149228742cf43a38bda233434a84751ac90e7635183a30faa0e7452743a38d3e04c41d18625892e22921d7c67f0cea08f412a4341875e0eb41ef8430821b0d04098869b0daa043421ec4930d25043634d86a301ae144c098843d092e11d434f862516ba043238dc71b051104360868dfb1c8e1b6c64e881316961f5439fc93b1a3a23c238dc073050d1b6e57389ad11fe17744ad46258c4a26aa259c4b310251a5e0398288807b00f401f828882631a2435181308ce715c42de858a85531b843ce89a1135a26c41548609159a298c30d446d88da2b1a337c4e50a321b0c4ee8acc8cd72da455745b9925e26a46d585b911c119661808e7e8c6710cc54146278c4e29ba02dc05d00b618ca2dcc43309ca2b7a2d0c05b038a27ba12fc25f1799146e28c84e508662a9c58b88030ffa201c5b48a85141e1ec44ef8ce318a22a2c28d88b1160914c635089b287430d941d0452f92ba172c48044678bda329a21bc5ed0656329c4db4419854223d21d4c60d08310d9e69987ac865b1c6c4bd4203840624e20b9c4cb02e632ec06b8513065a0d9c42f8811150a0b1c1d482c70d0225944b88b4312a10cb606b851306ce217c4088a8515ea0b1c19683a9886e33ec65f432d92ca25c4196895086cf1b3c164c5ed0d210b1e25287e682e732ec644869b197e05cc637843301ae144c2a282c710be20444098a850e122d2c67d826904ce0b24428888b135226ec26287990b720d9c1b286db120e1df41298b890cc6182c02242c990be203c3ff82cb0d3e20c2163cc6f01ae14bc29885130d9e0b1c34887c10b6e17cc34f8233036a2c6c6d1866b12b90b1e17884330d86098440887d112722a1445c8cfb0c0e292c49241318262319a130c263178507562728a150ffe0ea43cd41738d3e2dca098c1310d3619ca098c4cb026209840b9869b01ae15c428986d518de075434885b70be22b820b9c57101ae144c0178b7f02e61a6c63781d50bda0b1c5088284858f15c40ea82130bda33742794205852a241a0eac9a91a8a26520b9c90f0d360b22098c261026225b44cb894701ae144c4be8467058d04c606b82610262242c0ea893f127a250c6f3869b129e05cc0178b7f050e036c628855d0f21075649f893d1286227c4178de701ae144c4918205129618e417986c710222a1457a8c5108d20d9c1b281d511e217142d04205927e24f44a1889f105e035c289865b0d36253c0b9885314a225142f68bec82630984637813101ae00bc5bf82050faa0a1414381e100322a8c425810f087b1a4c34d86d48417036c699881082630984637869b040a035c28986d5041610f425586970be204c22aeca150ffe15743cb446789ca10cc5198803100e2da454287090f6228d43cd8acd19c60c641348267031e152c36b81910e1e02f2159c19118f9081606b869b005e2dfc28982c90cde0a1c06d8205130a267c6f882b300ad081614380db050a1964219873f08d61e443ff859f06c6119c2db85bd040a284646681e08e7f17cc34a84ab15561a1e0d681e08cdf144c105843d0af717cc5cc443d85e210f44c2899f1422258a21ec6590e7e098c2bd420b841633bc49c420b84161964219843d0af719bc2fa443d84c61a1c56a42c9922a2484272843c84c3319c049cce91ab60984265869b0d0614bc29885450a2612dc2bd82c9108622ec04989b104522e542fa88b90d86)) (q (ReplayFast.packedGroup 6 0x31c2192c5e7041a0c9c66c8abd079a122409c883b11120c942a5819111d6237421d8381100620441f8c6af061e1b0a1c0c54b150a11a41ad8c2918090c963d687a9150a283c36182ed050e036c3798ade85330fc44cf41df8f5a20442a58a8d0322234a09cccd9079a179c1068013053229fc40084890fe604e42d885af0aca0c941c08273010209dc3518d4708aa133209cc489003a16bc2d8832306f6077c2a08801168a115435181390999077e400848900fe077c51f845516890a6666c84890fe6179c5b58ae7080e0a625b5c3cd14ff1914433432794fe0f340f18b6a807f16c42d781db064e00fa51fca3f1c1a0a1a5b5ca7f079a2af41068adf16ba13540424b5d91f60ab446f4adf91ba2b5615688f894ff2af41068a7e814f1fec0538a8294ff0c5c34f8b00949b283c5b7492d8ed630d23dec6a111c91e1e3508932835f179c0d78021107519661ad8c29136d195646f8297125916b64b489cf08910fc62fa894304271a844cc41af841a004c0d786a311121a7418b821307e225e446f892d12d21fac54589cf14fe20421f8c213035e1a8c009869d041a0c5c0be888907e225ec4b288db12521fac54589530f0e20421f8c013035e1a8c10688890d3a084c32a88651056226c493892f1272234c49587eb0b5a249452b8ac7066a228411a82f707e21e6c3808b6919aa200c6a04655951a20ec2d6c8150f6220445428b69041a0c5c009817d0bce1fac015846b08d2152c06d835b030e30a408980af131a03d44b74213835e1a8c009869d041a0c5c0be8889042611ce0c8854b0f52283c2398a8b125111ce0c881050a961ea450787ab0ffe1eb45b485b915be2194415889b124e24e45058bb90d66144452b4213841a06bc351817d111225e4496898705e62b5454288111a5906be0d782130fd620ea0d7c473035d169e4bc843312d111ce14a854e8427083400985e7157a0e6c10981370a32295c408880f150a1ffc234835b185229321cdc98512f632044b2895316d627621a5c51914ae27fc65b420d8bce1e9a0cfc521196d06166b3893882fb061467d8964826f0bc473340f59a421134020c963066a26a200bc2f31255004e00985e71199004e2f3801300362f8c367813700821a5400b8bf11582353c1be832306f60774257802b0b22323c0ca8630802f2f8c36780130cce005a020c01301ea0df400980f50646010466c40f58bce03d2020cbe30d9e179c009817d026e12bc00d85910c62199c0668ac103be01fc0818040830b33ec5c8417d86e203d209bc0130bce1684106834700c21644097c0d3005b1184016827481ef236c56d89788027179c009869081eb3424420408591d60ab448340418fd6292c5ae401381ee179c0208013010201fc042812f01ea077c2d885b30cce0e042c8839b19b10216009807f01021b2407b85e70082168431880610b220d2c1ec8381185216cc0ef8659026e1a92009c0f70bce01042d081010026021431880610b220d2c7178aef02a3020c12a40138b62103c3268012820321043258c7c810b179c02080f70b5a031c02e86c90bce1684511827517b205445d580ad02fa33140428101048a339a0bec381064a020c20384cd04aa1a9430c8aee81ef179c020876f02fa03dc20580130caa0ddc11e81850c62031c66c847704ea054405641858cf219dc3678c0e81ef179c3b785a100fe03dc12a85a7033e04bc64c8c0f1b0905f62f380410b6216cc31b864d1b0603dc144819f025e18c42c88185065605f2097c12f1c65067e29a8d14830b179c2c883770ede00842d08c0f075e1b2466c80f7091211cc1a8805d033e061409a80a882fb03dc01082ed06060c140c1817d0d3a1a8c23e80ad091e0c5c3de8969133e261c21a8b490d811ef605786c1102220545b487b108a2259c46c81911a55169e07b85ad03be35846c940178c8a179c2c887bd0c9a192c2d0832306860d1400b85b3005601840ef869502aa35742d38a9b01f635860c182869abb03bc6ae419581de06546aec0cd0225169e2d38343095d04de07a8137050e02b470680c707c601826adc4c50d7d305636186a1182931e628b8af898d72d1c73386c098c3133c6ab4c3d891231e44f84b9994e6340a062c4a3018928e63058c608e3306b45fc439f93362cc44cb4317903a264c4cf84d112e905a61cf802a81cf341c30b403d97ea15f42a2803d01ce1b545f040e7803a00644dd84d50a2a25c407380af04ea09dc16285651a460a143fe82ed1471039e566866f0f060bb45408d5a807b15f45cc8bf51376135413e81050876145442488830ff602bc06880c312e200f456683170f061d4425e84bf159a1e244f28783150218cc61e8c6b07e605a407387190eea314c28783b48d7702bc3fd400d8a8e034435d800d0692118a6adc287050a036c628897101a2356a087c10f050a356e55187fa9a8b12dc25584a312be25c419a84d11b2d2e662db8b99152534ce544844c960b2b4c3b2cb2b168d0dae3728765086630f42348b0500120daa1d5c37106860eaa537c0610c5629ba398c975130a264c268873099bb33ec66e844a99f710d4219897699d32a046284cdd903a13444c9433f86e20cfa65fc0d30d2a09dc13a858d02ba118a61cc0d3094630e408d40e990a603a414e4cbb898e2c6c6ab80d6991332244b94729887e24020b0c1c50b25) (ReplayFast.packedGroup 6 0x9dc13a87fb03820baa301c96912ce2fb40db44778b22233451f8d650d2a03fc03c84770652180c4334a41966a281a51fcd6500fe05fc5be4a3d89aa33dc5cf49e78d3e0484302425b84b626f2125c05903b207ec328824a93c30df44eec47b0a6606020fac05f03ea2f64161418188fe060423d49d9969e35f2469c53508fa05d42b348858b2616440e2834f00c121d6069850508b9214e46e859f11b51fe628b8d508c3b145c4ab44b5932a145c4c444838c9e194402c4281971a01ca03ec48308fa0ddc25a407b88760a0203cc07900fa01ec02c43d78c8a017c30e867907ae1a84302809719f11936326864b00b11fde62684828fa314844c9437586ea21d23e6c9890ba223e23a0c9a90ba2241a38ac98f13022474473899b137614540c884d51625167622d845d0692034c03041458e22051213fcce504fd066e0aa819a888734b44ff86f2850314845438d2c83a7098c3a082810b3a074c22187068e231afc11a86c28e070a8447c46e3866a235a35bca75089519be598897c8cb322141a0465595f2185e53a89e28b8718245cf45b98042125c0bb80f302d212022cfc6f30a422ffa2b1c435089229343c140598ac6016414a87d08abb1a844db454f891a2902205ca63154d060623c81810815150e28b879e8a830cbc239cabf0d7d0fd6350894081e3122461c80d1022e03c408d41779962302c0bb8a4a87a7259c4c38993062e142a136c6a11319051e5f88b530b65039e02383b080131ffc50a84351a461aac2248215028e0f4c55986e300a61c543ae87cd07ea002405e826d01ce1e5a004c009013a150a1faca15086a11241e983350c2d0e6e004809b18b20aac1fa83b48703300c40a43278c72170c10385190d022d0a192c52108762d0a145cb1b06f1081e3fb8a2e835f128c61c827b17b62c8c1f1850c827330544294131980a152a087c7fd141e214a01fc327041a004c2f38cd9157a04e40878131007e081c44481c90042145c46e81af1281081e34f8abd136e179c098820700420a2c159c8d5055a23c2145cabd0262179c009820d064e336409c810f007e147428f82070042124c15f84b714660bc416588030ffa201c5b48a0f0e8a1ec40c681af10b6238446b8335089211445a3868508720aec38182b8835f004c09c85e7064e28cc3fe8a0f10062da466c802109260afc15681af11e623f435b8b47015e18dc3fd81db0b61081e2f38013041a0c9c66c8abd0272043c098803f051604c455e820d021e37242f38013064e336409c803f04d60acc08287eb1b56147c28e8519040e22ac43889d9127e0e6c19a88030ffa0bc4165868508722da45078745168e0aec15c8451027e08c438842b3957a083408785e700260c9c66c8139026200fc28c821391b6077e15688f6807f144c4cf8969138e250c40187fd05962da4507874503be12dc109897917862b440578b47139e18dc3f5865504ee02a413a8221175613343fd8019007d084e5b482f112d222cc43b84930b5a1a043428b47147a0ae411889e683bf25a44448987092610d42d64131821e1a8c35081310425072628b89928263145c4c6410f957a04e42f38327041a043c098896912ea259401088d90322152c3d587ff146625bc350893c8263043c0098abd0bce3364193820d03be0e042f38013041a0c9c66c8abd0272043c0ef81c9142a2da43d588030a960acc4ec802102610ace2f3820d021e0a6401086a118090a66350897e8393179c009820d064e336455e8139021e077c0e4897b05321a8c6cb8cdd066a02bc4a982750fd60b1458780f6853317d449f41c98bce004c106832719b22af409c810f03be0084249829908a207240578d71101d0a6614c86a3064a0cd447082b313110c9646b895505670644690854b015e35c43d5429985320cd446b82b30b3d0a6647082b31b150726010844908a210d405786c305da0724429828510522a8c54141c98d4609d413b801705ba101c0e441df933e2614010849311d601040c8854b0f5a1ea45b48a0f0892217c21a894f0d46264a087c013157a04e42f3832703be1fac087897500822b443c18a810cb232da087c013041a0c9c66c813903be1fac14c810508ca166419288030ffa201c5b48a85141e1ec41f78ac714ae39a411a82ed08aa2774087828688ab2ebc2328cb70f3605945bc82f306d50c962f38013064e04e40ef87eb064a394c614835b0bea1152043c0870f2111562328945127624f46f389e0864b179c19381390d5e0b1413a80af0d4225bc56686330f060d6c5078b028533119441e8877116626544b485a7139e17d456889430f062da43518a0f0ea2282c40189870d8612f435586b3079214420efc013157a04e42f38327041a077c14c8325070317d44a18213841a084a192c013041a0c9c55e813903be1194192854f08e6234a192c5e7002608341938abd0272077c14c83250a96064446c8381080f076c1e6c6cd05090e0605387fb050e02bc176866e864b04e400983270f52283c3d587ff0d5e295c16282ed04e60a1414381ad014d0a66475899f127225d40c8854b0f5a2da45428acd196e02bc1ad827704ea2b243fc41df88ca09f42dc8cef053209f40ef8297143e2a345b488d9101e1e6c219857f0ab90a6623288df0b4e2e74545413999b2122455e8327041a04e4444829919b2122419288f7055a))))) (q (q (q (ReplayFast.packedGroup 6 0xf4254802b086226942b186cb1376257c58d898112e237dc19a8ad1089a136c057898f02361a8c0cc8a4a807b2a342b18b1b1336370c59b868d0bee269436a803d12e224743f58b1b13021a744a582f110be1a6c1a58811131e091c5428b7981b61bca2fbcb3716362a344cd803d12e21fac4af8981066a3514568898f0d3617da59bcb1b151a266c01e8df712e224743f5895f1302288c4d2802b066a2b4422685f7015e2d5c1718274807b24743f58b1b1302128c13d8a230056263c4d2803d14312a3615089028ac72c6c4c08be116aa31744b889a512be0cd454689bb0ac6247455d87c113352aee272840b0f35158e54689bb0ac62d544d28c5d12be2f844b883351636260444188490d2612a44cd85f71b861e6c01e8783142a2da44c78a0f0f56200c5b086a31896252a546c56316aa269458d8981119e2aec01e8cd08ac724d45aa89a517c231744b8895f066a2a344dd86930952158a546cb1b126a2d544d28be112e231744af833513021a4c254899b1b822a3258fc971131e26ec4cd84d51186220c4248a15001233722b1c99b0ac63342078c497164603c42b08b269637240c4148c2c95c314c40f24abb8d3a079255cc01d06fa051a414c497182e271455d882915712aee24b89c506fe305c0c1839c9573363423c8b84830317ac0c04ab581ae1fa434a869b0d262ad42f686d4956b035c14586cf0bf12a0e0688b5694cf127c11b4a5598ea161a2bccc970af106060c08a54942712944fc42e58bc60582138c159044209c41724a0383d226ca467c1e91626266a44ec81d166d19ee48e8c9311da19ec48b42d78c220b5c682485790962b84468484b85460ab4476480191a2042446a476390ae2052374c96f133223944c6833912351b26471898b132e2ff448c429b8bba203c3b4842114ce1d8a0f4c1e90d920a6c583869309120afa14dc1e917921ba414d8bd48f47246c208c2a112010a6e364829b17c22fa434d8abb0bce16dc20886931002126c34c8b1b11122dcc0e5878507f225fa3c2c8ff055a238a1fcc36307f22aa2374cabb0be62fda14dc29b0dd11c2e29088f88dd307a455c429b975e0a6c55d85e717e50a6e34c893315761a642f9895d0d3a2aec2f384110d322fa434d86e916e61c2c14d88e48e1723e447b88f106c614843c246e98d92289c0f481488d731c2c46742e1850e0a14425801903c107a655d85f317ee2fa434d8abb0bce1b2434e81e913162dac1708b070f4625dc1b4898685c31a6c56f41e9888a07a444e83350d3a2fa455d85e70b6e104436486e905c22ad4349823318ee123c0da8a83035a0a2414280fb060e1a645b9858b142e161435c84d10f7e284c46f88fb1406105461a4ab58dd220ea170c6e903d2227441d844517d22aec2f385b7082208cc34c8b730b160b8465e8b1f16351ba644e869d0d362aec2f985e70d922c1c37487a38d921f02374c8891782111426889e30f06283c540874f156907a620881e90adb245c15088fc83d31b240f48b071576179c3d18be90d9207a458383350ae215b447688cf017211343c187070d3a2de22b6c2a117b907a65f4869b1576179c20886c903d226244bb88f91316244c19a82a70376237464187c10f6e222437441e98d3a2aec2f38be90b6e10443648b910a422e743e0856d03d237fa5cec7a318be07a655487950f8e1db43c88a4506c60cd42b88b9d14ba0e544f981e916f1301647c8bef852a24aa5f4c69b17d22fe40be86c9160e0ab45f74c03931610d44b64bff931210d44b54bf991f210d447a4bef91b210d446e4be997d21b245134be98d922f8434d869912fe10ec56f4bd9855a23725dbc2a112252ebe25186c90d252eae47988f7155223fa44ec41117d1095e44e8256973b15c46434b9192222df615088f692130a844874899913224222b1c4d10ac52de6478825d11d92dae1788940815b02b403c4b53926626645b7898c968b25f4290898a859b0b344c444118bda2aea0c0c4930bd60ddc65784110301189e2f78626966b1a8448046e38dc6236258dc28519820a223eec52110bd1d9668687dd0ec92bb61f58ce087030e0442f4aa18a2a2bb232cc6950d22123c36a44058cb211ea1a0c4930be22bf41bb8c99080a0d0233bc5dd0ced215e3d8885694df00746694a698a2e294a3a1c74310bd091e1ad80211302233434e8dbf17e216cc1238699114a02041838287028d18b6063807882c318b40b0492d95420eba3b2c5dd1a3910c62548a2287570eac1b88431080a2fc233fc61917dd19de3b28d1c8c9317c453745a9925a1eb211bce5b0d29089633a86770852089411b8604881f103c2d98bf91c5e19fa2b2c01d003215942d485928c8f191c32480588b73302c40d8a690b712c4e36587c0961f33dc3554a1f894a1b52508c8e7126a260407084428fbf244c4848911121e148426d8a1e8eef193c5db455b8946034408b41a786fe284468140a38ae20cbc19b802915ea10d452c86390fbe1c242ad86bf034e203c3aa82ab097a028c1f9877696071eb43d58b690ffe03d458e8d2295cf257c4b1895902e2256a373c1910dcd0f4e4c783d3131119564d6895b0caa268255fc95f13c6269255ec6391a952a8e24d89d908ba31a4064c0c900f12a1e0b88dbf14b929fe3678a758d423272531cd5b136129365428b6902fa2f3466e8e6a9497) (q (ReplayFast.packedGroup 6 0x12f42a486af0d560f241f5821514d90e6e0f4894f086a250c26a84490be60e2432d839b0d661ff440387510f6212f42a483cb06360fac19d8ba508491ace4a2894f086a250c26a8b3a873707a44a78435128613542248d21088a0e2432d882f113e2ee4197877f152a1acc559871d0ee60e6c3aa87ab101e33f45d3439b886a12fc25e839b025601bc1da477f927a136c21a865b10061ff44038b69150a1d443d88d2108920cac19a8337127620b425f84bd013604fc45489430a0a152409583eb084a1dfc39148a996ee22a45a6893e905b145c4a18b770a4224fa37bc82d0dee21fe17b8b82905b18f417a86c08313147c0c44009942a0024690462383d2252a284c623110913ee2c98885038a034c22e850909f61a923dcc42f080214cc23d43f98ae20fe23d9c99f084226ea0e9c82903a515de13585768277111466e40cb82e2294203cc0cb00f104ce0998078826b04d403c40f981f201e2060c0c100f1030e06180788037006c09d4019803204ea07fc01901fd1c5e15688f28e2b23e426d88f48a0b13445da40cf819e141438b46db9326267c28a89848b13007c38a44c58392298a12bc957064a25e208cc98f131625541938976818f04643f486190c3e181c36d86a1018e26c4262887f16562c92063c6190c461a7c08c86a1018e181c12b8e3d0b121484337c913021225022c4c29317360fd635f885f1be9095e244882d0b121a5208cc61f018e186408c86a11c7d046634f80c70c32181c08c891d1226246462b88ed121e281c4028b4b02e5046634f86190c0e046466282570cde0fd447387b3131d19be4c587b311c50fd634f861f0c3218e4084866f086a0fd23d9c0b9148119be2f88a9d058e222418b8b490d7d095e06386190d421eca08cc6190c0e1b6c08c897112da1ee447a41198c321b6c01582570c3e1a7c31186070cde22d449a8a0710062a1408c810913861ee435088f09387007c473411991c612a40cc8cb102322de44be4935931e23e43dc898a916b181c34f80b914820a9c47c466f862e1aac401880516d22d2c33780b91a4222d44c7466f862e1aac40387b10cde233a45ac98b116a261a467c8d711be11dc60f466f862e36d400f88070f621ff45078803150a125c6eb8889179a1afc11a866f07de146a45accb512a90e7e3fe8807141e1ec42a5839e84af031c12b47b98c7234a23c6c01f1bf51d261298b8b15851bfe05780db022d1bb64cf819111d518865548954818f1a8406386230c3e186465f842709360cca23bc8df0a2e2372063c61f0d3e188c31086190c0e109c63f858f0d22196436a82c7018e05264dd89851362264c1928962818f1a4436a82c70db61a54254865902fa23340a484771aca031c06d8275058a1ab44018a8515be1bb43a48baa8ddb1bcc4be898104a634120a4c6db026e052437684db1b3a263c47c89410c722c12376c1b1183a1bae31c8d168c5b28444c745f7933e37244d884c5130a258c5fd8af31abd158e49d8943064e24fa127c2fb049e2e82240c8350dd628d20bac62d04e902962198a0a807b0d0c58b401f820a00f44d6801f12be029406b898f02ea125c254898113360d8c69d879117ea2c7a0bacbf502e9074e079802b18ee05dc6fe4175807a029406b898f12e226ec26d89b302ea17d4350894a82eb00f400f895f014a25c406b898f1376136c2408175126a26cc4d6855b1302230c44188490a26148c292847d01b61a844a5829f03a6190438241d394660a7c0e987fc82eb00f44d6801f12be02944b880d7131e12042ad898113761a4c36a8175007a26b400f895f014a25c406b898f0ab6260460584db0bea252c180839d0a66305a2adc5210dfe34b2240c0a512e200f406b898f086a007c4af89ad05da0bc4648828712961a4c06d80f30daa26041b1852108e227fc53f41758a26305a052cae1003e0294062415f98720182062c0d1005630e4062810314320d3c2a3815f04ed040e0788b06818b156c2518b2702ea03145ed8102814b128c0528a8d13862472052c4a30d2a02942c68ae1048f034413b40a5807a007c123898109461a542db8be112be26b44d280a50ae21b2c4678dc319a226b421d836903ce0fe2052c9a5007a007c12389810656257c4d680a51c22391c45a40a5803e00f425186951376269412389810d420292123c0f31879029612385130a420292123c95f135a0d8c2de894b05e2091c21d8d2d10222a1457a84710dda2a1a126c4a30d29091e34f898e803f14c400f4169895603cc6058d65002a1ee411b401f9296042448e84ab007a1a540b4898f003e035a0b4ccdf0d4e3314255894b0212247434a8169130214842fa84cf09b625c40688a4b08c60e9461c416999be1a9c255803d004208dc60e80f310360a1c3dc8d6503ae2dfc38d848102d22e32052c0a5131d00f612385630daa2c6c1238dc3007a1e0c507869d10be252a123c03d0f06283c2b18b1b1302166408288c31106151436589bb048e25c46fb8a0b0862240c12686a3131e148426d8d2d05ee1f4a126cb69100626946a08a950f1a1bbc3c18a0f1186220c424894b16ea0bc4165885f09da14a455986dd0e021c9c12681930629091e2548ae1007a1e0c5408b1b13021fac13d80d10056263c5bc8116807b158c546891d0fd600f4254802b048e0d2e59385611645091e546891d0fd6) (ReplayFast.packedGroup 6 0x15466288d5005e17ac14e819d127a03c4159894305ca124c49f81d50a321eac56d42e58daa2f3a159c2c700ab0d84491802f00aa20a4159405592760a744a5819d127a03c4017893f05ca250c28c8af90f5a1ea45b48a85141e2b4465b833506b6251402a8bf085cb067449e893b1bce0a744a580f1005e0eac365894f16da25142f182e487571dfc0ce893d1276379c14e894b01e200bc5b68b5512890b9669b82b280bb33142f182e50c922334023805d05c60eac0ba43f98bc60cca116c5eb04590d861fc8401033a24f401785eb1276178c4a283350b6e0a744a580f10d0210d44e483608803067449e802f07f217ac49d85e3128a0a744a580f112922db42ac43f98e420a744a580f1005e00843f5893f0d2a24ec254894308421f8c54787a887c307543d543cb89522a4214ec29d19b200ba14ec29d09560f2a14ec1e9129e00bc2f3819d127a03c42cc889f12760f2c08284a9092e250c49f8de707c2251414e88030ffa201c5a48b69150a1ec452b8a0b0a320bd422a43e1928607a44a7819d127a0cd43cd8b6910060a760f4894f01e200bc01f829c87972354017803f1a5d0b8624d89f8833b23c4258802f033a0b841d6c7eb01890e6e5a7846285371f8c35e829a85c320ec0cec02f11e2132408bc7f309462f8406882470a8e00ac08b822118722c9c0778061033a1b2c70a41e783b6079a120c379169e1a940e082e083cf0a14144817f82fe03fa078c241127e0eb4078893d0936141434986cb129e00bc34a85e3128a27e44a586090bd624ec2db88f1099e20bc44f886908b62c8c19588d512921a7c4a0843b09c2137c5a0839b03ce279416283b19666161a120c3ad01e224f424d8e250a0a00bc2678d57129209041918d0308fe14cc29a8d87193e1d32120c49b0d2a178c2f58d57199e1b6403c83531a9a076c1ef82850512234c18382411b0e1812146cbcb05190eb63bf894309aa02821d4c1ad038d0e6e40288131a821bda1b0c38f129d079e1298b2914aa1ab431e81b910061b745428ab7139503c63bf84db014100be078893d01ae25041b0839b0cb603c406b89410752235401789430322145c59c8934805f00bc16381e68753079c662802e873700bc0f3894b198a03c406b8941127a07a44a784db03ce20b421a88d50752250c3cf839b12150ea652181e686c3136c3bf41e786c2252c712893b01e2035c4a0893d128e0ea44a181e7127e0acc0e9c49703a50ea61b0894b127603c406b8941127a251c1d483ad058a348c4a786cb0d260c94247893e875b38942828361129624ec07880d7128200bc4a38273038623c46b282ad11aa03cc192893e87531ff45078e2506c2252c07880d71282251c31c8abd0d8224fc1768c0b05650d8601785ed06c21e9c4a1436181e2035c4a0893d03d2253c26d83a90a2e10943c18a1516d2283c3d588030d860d842a543a9927603c449e854501ae25040f4894f09b600bc2f6894712160a7444e880301722a1446a8d3d004224fa1b0c30f1a45079e2688aa081e323c4258802f03ce0d84712849b040e252c4a387e90d2a32fc49d802b05162504192893f01e2276402f81c509fa1ee41398277068e30f410d845900f203ec0d9819b03ae159c299874c86c313fc0f342e183ee06ca103c5ed13ed079e017820705c217b434a84a303cd0b86103802f128e252c170856306bb122455a42e192861cfc0174207805e331424f834d0be2011c1d883ad08020f2c1f08a6483cf235424d8943091224fc4a3893b12921a644a7869f1282064426a80df8a2a2b7469e40a189962502017ce250c4624fc20181e9129e251c1d489450ae220bc44f8869005e126c251849f1286235449d85190b7a0d8c10383610c82079c5428af508d211bc1ae8a5d0142037c27b88f083cf200c6a085191022335443f8700805f23c4311893f0806251c1d486930d9e250c28c81e9128a16fc01789410876299c49d836903ce0fe2017c4030752188c34986cf03d212c413d869502c600bc5bf82e08c47100c1d484891c4a38d447884b10b72132615688d489630a8448544038992251a1d4c93d01ae250421a83a911aa100c4a184d10a2e06443cf854b12161eb43d48b69141e10941fa440381ae251c4a0893d128a188c49d8403127e123c71a84b1129e17e45484623894a38d4264c4b10efd0ea606b893d1282251c4a283a9092e188c3b0894309a22dbc40888f116d2132401089e3129617cc49d4761928e23c42648e351295188e1d48497128e248c311894f09621a4c2bd86cf03a5188e58985b90a0b22d448543a9928e035c49e8941128a20bc434893f0a42100c49d84ab0d2a15ec47885b7129612c41fa863904a6253c4088813102a2c4c57a8b4b0f62250c0b38c230cc614140c783a8885f145457544038a4215c42de8aeb0ec2136c31c8623129d0e3e34d8940810310bc0408403071d1cfe4a08947129623c42e282530c7224d44098b4b0cc61cfc20a85f1198a127c1a680e6926b145c1fa48b5854223c2454c37f08f51dfe2ac89488d67173c30681b91881156634c894e880b124c0238c3f15fa17ac1bb84050ab223021cdc445007e035c1cd8940884b10d4268844906560e6c49d8335128a0f2e23389488737151421a81e9129e0e244a184d50cb620bc44f803f128e0e6c3c18a1516d21d443d5880316c2))) (q (q (ReplayFast.packedGroup 6 0x48e2b98681117e211c440805d08ea1b944e5877918a60ed409184c088bf257419a838b12de2eb400c897e87cb391c2f18e11067a16dc4d989b713462574480898d13321d242e1436d894630e4541433d8bd6391a184c5e315710436182814509120cf4401876b091e0c243538497092626cc1b683e502190db64d1853706d911062f185908777240c15689c286db2404603895d1946239219ec6a30bf905160a288f9092e2f620a2c309060a122424784970926117c0a2847711ce236457c87ad0f562da43ff88e51a421abc05782c504ea1a8440041458912124c24b848f060a0c2422f833d12e2145c0a28b691a4207d40578275058a348c40387b10216152a0a2c7ad100620440a2433d8912124c24b848f060a0c2422f83bb08ca108428b81b70f5a1eac3d48b690ed61ffc3aa8a0f0d5e1aac2e182150c1e11e42208bf9086a1afc2ee833d0c7218ec3ab875f06d911e61628029097e12f40a0831b08f2229c3ad447988420ce469080af04ea225c4768053008617743bc839707e60ed222fc61d12a2235c56d87ad0f562da43ff83391a421abc58e890c87770eec46c8bed12e223d430185dd0b510eee21a84490f0628545b48a0f0f56200c46781458d5e1aac10a81890a2e2be4441884902890c26247899b06122664232860915320c1435386a1005e0eec14f43e58bc619621ddcc270cb10c26247848912d20c1435384930d56200c5b4830913321a7c4c384350b5a1b5461386908613123c18286ab100a2d2c4cd8465152e23ec2ee8ad2860b12242478669091e122434f881c860709dc0e28a3704e90a0655e8af714b1085e12182170cf1096660985950b2206b43338b5084970d1c2cb42418d421ba20fac98f13860ce448e41d1896200ba00cc16d0032215a07ec55d1c7d03c658a80d510d500662478693091e05b400c88c108fe14cc29a855100b21b6407e86950bf2077467382490b69006624786950d96123c43a816d03a2363c22f837908b627c400c824b071e17e4078837d0b5601640fa807905fe0902125c379091e21d44f8801916b20c142fc81f5969e1b2c1be85ab00f207d412041d18b6e1b2c0b6832b19da0c8c02f850107be0f9436c836100f2074428985330a6a11e41aa871b0b56096412586a1022238440da8e2d0b0e21ec3db424b8606092c35241d1891e21d44f88c851a0105b6247852f0d2600840b68b2317b603442b085510a0221146768d0282db14bc01085b7091e1a4c365801f02da10c43e7802b01ae14ac0178281026e224428a8309038607142c680ed00c20eec194835b0dd613cc6358811101e2bd43ff84f70b4a074416587931a462fbc38a43098a5e123c34986cb02da10c43e780d7005614ac140813709e622440638273058a0bac0e28c370436381430286370f261c5414a8308850303cc143881b1be60a02295c48f0d26188c079851482db14ac414816d0c47188c3c3465398822a2422746238d4222322b1c6a11345156626d89c882db05b4295c5f9004105b6010848f0d2620a409b86cb005e16dc00f810508ca15140b6892f124a23bc0c2889b10ca24e449382530a0a182419a8b2910061ff4404863b0c7a2d9c3a286ef0b020c54341813d057505b614a88fd11e6208c449885d120e23d452f850505de0cd445c88c5100605b431d863d16ce272c2958cdb0b01150e3508e108a5f123c0158ab10a2a03cc29786a10f4514be1c1802e8a2b1ccc23e43099256136c493424984920c22282c60915c913de4c584cb12d9139e3ff8ae48997136c51944c992661a6449c41d9881e1324041807f03b22a7c63e832318251326600840e89631a8448d405183ca00bc71f866d0c121f540288ae483532d9c5b48581089a02c468340518a8a00bc0f2866d0212244447685d1112e21843fe8809141e1d1437782fb052619ec178825310fe18ec18a87011396212c09e87250e720aec15e819300a206a2243cb2b1a9511562898d02885f29143ff85810d560cac63044258af600ac0bd87a2880717cc34a440189b600221cec533090d0e3e29a865286eb139c4994179881a05e41ce436180220de2172c5330a6a0162159c64b06e904d609a82c2853b1a9c049422d81ae00fc351821f8faa00ba0b7c52902dd024e04989b6815725d458387c1130a1b6c18b8aea8127268c48088671c220abc14a82a1136a24cc48d803f0af626ac297802b12ba024c17680ab12de05ee06884a317c230e43678b56815726ac708844501ae263426d80ab0d9e05dc2ad897e81572c1c3e0897f085e2662049c9ab16e60a1460581cb12fe0d8c2d187c3148a285404981b5197a08844f9854712dd024e13b8247015e024c4b7817d18910066055817b003102ae055817b003506764b78a07131903c624288a880bb149417b86c280ab0b54691402f80ba00bc116805480bb0674159894f01e2017414e88950d56201c3d88803005e01543f588d5127a250c1728493043e24fa159c02f00aa0d84159838e86c31b2c6a142b39286067449e8435096e00bc02a87eb11aa17ac34a849311120174017805506c2248c14e819d127a03c408281910f3e152c48587ad080a079c5b486bb0895017602a829d033a24f4078802f198a235415984010d96250c02e890b0806250421a854288071a6c159440180aa00bc2f58690875702e444e42b3929e) (ReplayFast.packedGroup 6 0xb3c34c88cb06de22cc27282ad031a223c3d5802103aa22aa1a0c03f068222ca1c3c69911960c74167803f118622cc2e885dd116e228c1a0c7eb008e0d0445583e5114e13941f0818c86df0b3c15686950952223a04bc6a1012d0c761508896824318640908ca6860718042d841218c8a1a7c30283d9024230a2167c699119609bc026804f00c60194033804b059e0e8c2db808d011e179c46186090cca1f643ff8ae50d42227a16cc0fb1b0d0b3e2f1826f855e231a12ec8731a9621c212ac25509c2137c37e42558d5e1aac16c86130df908e650782fc83db044c08a84a70055068e07c80ac81bb25ac26d8988817f15c44bd40a3910e21344e6406d8936081a013c7ff13a601b42be829d0d3e1ffc55389d30c0e1d1c178838703da009c036857d053a028c53c825d04d61c0c6ff84bb1701028e2f3864519f230a44f3805f07ae08e412a406d804e09ac150806d11ea215c47e84a316c901b63ff8d1b054209ac42b88fd11f612a410340278ffe2a9c3a382f114f2050c4e983d5070e097464a83030e7a0b3c013802501361bf437c8ab30e761c4c38e82a3017e132c223812d00da03743cb402784de0a8415180270346270c37e89d501450c0e1508892801f206c0078c0a855311642298302837f15d4133870681471cbc0df407799ce01dc143409d81461b5421e80a3063a0c5c36a850111120c6462285b70bd61894370879d06de0aa40c880af073e2c6404e410f821e2dd218ec31d01ad0f1665c84e28147028c18ec5eb0631047e16688e1125e34944bd40a38a8a14041c480d70dc2028c1b7831d0d7e2044407881315ea1ffc3aa8b4b078a214444588cb120e26a44c989b10e820f441298ad302ce198c305860d07da01143bd877d0e021b7426e811f05550f1654a8c6507e622dc4c489a111fa20fc40f8bff09b6171416b866315da12f218ec6e1185618e46018d9d11fe262c42188bb10fa2684304831d07e50dbe37080d7131e26ec26d89bb0bea14c401740a381460eea0b3c1670c820bd43e241698c261eec28740a38a26140437080d70a8a0e24262851502d2367447f898b108622ec43e89a10ba21494291860907e6200c40287fd16d22d2c3a88ad316e218f438089cb0ef6011419b83c518b2300c05141698a021b8406b863902e2262447e84db02d20a541014169853e00bc1b781691a160a141768543036114562528501136214542ae802e8a2b26a45d48798898b0cb41668b450a4205c44c943f382e218246ce86aa878f1aac18ecb0f0ffa1d4425f86090d561ff4507880316d21afc36187110c7605ac4e5877501460f1c19783b481472abc227809b18a502764288907135226ec4c989b11856131421a85711022203c4098b6716d22bd438480a30eaa2d2c4df83d1039a113c25f84bd185e06e418e83f3013a232225ac79d096a145428b81c902e2262a154c32d11120aa4598831702fa203c3ff881116d2112c5e1897512ce170c4b5452b9a9625fa28ac98f0a2e266a285c4db0a4217d2280c1610be20c62271cc910c590d0e5d8896486331a4450f869482c31a740b042e395a20cac2a48ca5196d097e40a87b110222a145b48ad1146a138c18c89df04be2f1a0bac5f1144105860b0802f0faa17c469f41618be2058432482e304e617c40ba83430b2217c435a869082eb17c40b081c30c920b8c0ba44ff84aa017c4f344f78d3e2222273c0d1060505e65388cb102f2305a260cd23163a3482243c6a1005d11e6243866288ef1b54500445f88920cac2204087810e32da1f2c49f1b210f2e4a9898512ca2db44bd438d92ba26641c688e483131b5450240119366219c008896f09460f92008c011079625fc0c4869487cb004434a43cb90ce00440104189888a219c0c489b7002212ac254895d13322c04210850b0fc60f844d1436190fe27fc55b433d8a321f8c2a5865d020e200c30d42518bba09443088ac28313219c008824d0d36263472380110c6e25bc43383cb133213440c4897f0fd625746038d0d11421eb44d18a8517e206a61ad8bac831325bc34d898d0022391c43383cb1332134428b8637105232cc3b18b528023062400881a913321b2c27f41a99c8e062400885eb00561514433836d03510a6e5228a151a6616120c4c96f1202218c008869d005e391c2f5869b131a062436589990a2e301c26883808313391c2f5895d00221a6c4c685e313461f045838999031225fa0d4c69d19e5062660388a08247134455f40119c8e178c09189a31c2218bc19e85b7136626dc4ae89010c7a18ec008899906c225bc3518335005e0624472816d12fe27ac27684ef16f622e452a8529037211d20c4c6a3005e257419a8901117e211c4408043031225fc29688c106b60e54273876883130cd46b7843309da13bc0c4880316ce06a43598ab2831310cc24882d10e0206a45f385291bb900460918e470bc6268c4db833d12ba18bc0088e110b3215146038189099e19a42ab845a833b20144038b4b0f622b0c1288caa831326cc31e8901117e220435588070ffe1ec40ce88e515f2062414d419d9366142c4b7827b0d4633ca091ce470bc60cf42db83e5134638444d989b712022634150863b0c7a246c09186ad033a0b142a38862824726cc4ae8803100a1ff45b38a851696283c3a88b71083a117c2c085870372048c270805d08e9)) (q (ReplayFast.packedGroup 6 0x263c26d89708017012c00184db086a18241e34007838a0aa42cb400380062172002c64d1ae5000e00182af110d000e001887d000a21b43f5800a800b0014003885b0066000c43e885d0cb60e240488871006a0a84430827b018a21cc08b81e10b3d0016025809110e200cc001887d11060b8443b81e9111601ac0348035103200e428c846f0f222a143ff87ad1022106c563800510f200fc5b0886103421bd2002c7ff03d2222c001887d002600144304033812221c4019803910de00dc43c833502ca1e543b683950bae217201bc03710c221bc0488871000621f4035806916aa031c44181e90d9e222c28d8876818f000c43e800710b6178c0638d3710ed031e32d800310fa02445aa887110de00cc01c85450842031c1c8832b08821b5430f8880818f00d46748766806f000c43e800710b610c443b80131106178c1c480370066217412985dd17a6313c3b881b50e6a07aa048c00310fa001c42d882910ca0a5442e4005954e009c26a8091005d000e002800310e2031c583800a800b0014063c887055e2172002c00510f200dc01c80c711061b3c43b888101ba063452e40dd83d2222c00188710b321f0c3e387ff10261a84434885f0e9e28cc2898873060a058c34a40c7800a21e401b81710c72296444587c70d3a204c5a3886881231a8c439400590ba00dc01c8005111607a434e888310d218e42e28b2f168d001642e800310e200dc01c8005018e133c00188710b321354272887310de32ec048400590ba000c438803700720014063c8770d9e220c31c85c50b4a1f1c40986c1055a0a54176885b18162192002c00310e21664002887306ba035a048c003145221c2002c517012217b42f880051105024600188710042002e42d8007855a2172002ca5310d9000e0488003110e172442e4003807205e4439843b006a14842388a8510221e443aa87ff00d6001c00280031032031c43b8b31110607a444584d5097a12fc06e8b9f0d5e18543098141001503760bc8873087600d401c852108e22a1440880c710ee2cc444181e911161e443aa87ff103205ea063c03902f221cc21d80350a4211c4542881108ca09740bc8881012203742cc86370c72220c0638879031b16fc42e40c78d9e031c233867f0d420892048c17910e610ec06e8599006e00cc01a8819007202444438c211116148423887910f2a1ffc3aa876d0f8e29742d288790c6e22040638591065618e4441817b10ee1b3c33a841508560e4c436417b809613545cf86af097a12fc10a83c902821f2a048c17910e610ec04841798d3e220206ec599006e00d401c85b701ba221c0bd88790ae229743e187c9148a1c340b2886f02f221cc2a9837910ee14642374179807200dc2db817b10f229743e4870d006a05e20bdc0dd110e16dc01b80390bda17c4441817b10ee2f4c3b389f51502168c3408ce282f7037444385ed110616dc01b8035007218e42d287c90e1a0594437828b10e605e621d852108e10596232816481bb1a242638873087616dc048c78f19c5023e25f82b70d8502364c781e91321022e3e8898480c7018c49c408980ce275406e406793f61aaa032c5c312b1018e048892e8097224c025826e809f1a64008404d80560db2025c04b11961a6418e404b80c6019402680670096013c16784f10d4e022c4618179112e022404e81710fd222da044c17b1156022c461806300ca0134033804b009e0b3c27885c51146022419388b28113018c032804d00ce012c02784f106c60234044808f0c7228c423c87db115e1dac06b837906560e4a0bdc08b1186018c032804d00ce012c02782cf09e205ec0b888b7153a05b41e8417b82f61dac04588c300c6019402680670096013c16784f10b8a022404788b30c7205c451888b70fae1f8454e8a0f0f62228c35f81b7072e144c457835b1a06035a0bdc08b1186018c032804d00ce012c02782cf09e21714046808f02f505e604588c300c6019402680670096013c16784f10b8a0234047817902f71f6c69c417982f600ac451808b1186018c032804d00ce012c02782cf09e217143b5829111360a9c0c6817901ae19c460b816d196227142068c0c82f3022c461806300ca0134033804b009e0b3c27885c502f61dac451867100c6019402680670096013c16784f10116230c2e28291113606340bd82a7005605e2153c76b059e2d7c24b818d854e223a0bdc6a7059e05ec249849f095612940c688ab114e035c44783170cd61eb20bdc08b118605ec3f388b683c31a84008417b80c6019402680670096013c16784f10b8a023404781bb0c1228ec16d8664829f10d4581408b80c6019402680670096013c16784f1011a022c1508897055a0a54447889b0af6228c01585cb02f6229c06b88af029e348c40188090ed61bbc18a82ed181619c20a7c29511360ab4447806300ca0134033804b009e0b3c27882c5061609cc2ad88ab001e06b440d401b84e609d41428287035a078451f87f1047e0b0c351814f00350b3e033806500c6013c025804d059e11d218ec04d00ce013c032804b00c611d20c6c8b31cd2063428c830511550b3e1378699063a232c046806700ca018c027804b011e01341b788b3007e230c1c382cf0746182433287d90ffe14142e1889f0d4622ba167c36f0d32232c18e82cf068200ac1cf88a706da0f46156888e873f) (ReplayFast.packedGroup 6 0x86624489bb0326258c0fc899f0daa281461589070cee15744a7420b891221d44ec843d068e13f20fcc19302da02120c9ca9d0326331447585f10d220b1c36a80130771064e2f88193094a04d43474193998a26142f8899f0dda1f9c24f80d712ea1cc40c987ad16d20c6421b8ad0839f18c459e4193899e32a418b4171855a064a0b0c3a508c50466661851909ee25fa081cad3158a23ca00bc0170206261c0b087cd0232263a0b0c8f9176e040c4c38161131e05c42b5896682e305844c78103130e08344c586cf148625540e7801713121114349848f02fa19ca0b0c1f902e205820fcc017131218245de417195be196c13680171312263434c899302e219bc4c581c78fd6071a0b0c65b039e09b40178103130e005c4c489670cde07e44aa833515aa23743e086cb13260b2c52a85fb02c107e632d8bbb013907c631e824e839f23e45f782c504da005c5dd82e703e2073c1428221197907c61368df3058a00bc0818987002e0b9c70a81cf043209c411087fb197a007414483bf049207c43678693091e00e20f8c0171312264c47c898f0c6a1f343048605002210fa0e7c8f904ee02bc15688dd01a205820cec6cf041a15ac3e0823282c3259c00b89891326040c4c387c10d9e263c04e816d0c1225540be86ad066a08ec401411991f2005c4c485d70b7e2554509898a82071514136802f0faa040c4c7808d12ce151456a834911b9040e04689670a8a23e400b89890cb62eec4c9817113161b541508bd1122626343508955084200ac00b89891776264c0b8898b0c121f3404689670a8a23e441c802f020625dc4448b2d023218ec0b081c711ba067415b82db0f5208e412e41c7822e03120b0c251171617fa081c421002e262430487cd11f220e4244810311ba010c0b087ff0d560b4427584cf09d2078408c845b06560e643b3876b141e1f6c17e8ac50c760a5a0b0c04308421da43d587d9072e2b141288beb06b60fec22a82b6811b02346024159963a1aba046c545088a02340ac899302c22b7a0a2c1451b69058600b8989105200844c58171131e17cc0e94159811a15140ac869d0b722b7a0acc1e903e102362a28977111202344aa8bbb002e262419a84450a8a264c18b8aeb15760f4c4c5803f1225032e5b48a8505c502362a2888912ee005c4c4883902b2262c0468993019607e452b408d93161a24046863903d223e400b89890b7e1a741fa820b07a105663f58ade82332fac59582fa802f04640b0899315be05644c785ed0d9e261c00b801312260964195828f125609344148967157625da00bc159131e17b456f81c70042005a0e3c159131e17b41268ade802f04640b0899315be05644c785ed0d9e261c00b897714ae2044542888902fa33141ec401785da005c126802112ce0a1c4bb80db18a207543c8415995be23e40b08993023220e432d82530daa08740e3898b0b8a0a84163891312aa05b420d897712ce05f416b898d16822d0c294815906c620444078b6915ea1ffc198814b0b4a06840e7825c843b04640b0865b0daa2b7c31c84311315071e2188ade82b32d1c24341358d9e1402080c8750a1100562f683e5002630cc3f281210d4a04040ac81db034e0f0400a8d348203004c61987e5038e088410e8101060204d2080c5ed02020f0457741f984da2daa0b0c69d005e04643658689011a23e40b08955009e19dc4c3404f83d2013a08ccbbd059204640a2869282330b242808b550232261c3e08ade83e31a7433741598e32164a090c5e10241035606a846081e3016417f8c9b01e203240ac81f9058503c607881f1051a0d52223c1c518d907ce23e8289050e11fc0c181f2887b03e46b2442d80f228fc571441b8946139a1a4c57b0099057e1268349074a057a006c49f03d2003467f440d8a7e2e621d7c3af0ba220321d7c9030b7e26b20a8c3af172e054421643ff91da24342ee891c87831dbc32688bd00b10d5e27a835707fe0f021abc4f506ad100634f83ed802226d21f0c29d0d550f46144828703960f421edcd41152a0682171c7b105c50f66310898a87af244421d8912817f02fc4be43d185da2c321e3c25d03410e8e68982f319e20a5447c88f30ab623d21cfc8f711f223fc481832511e5095647f817111f9012e02582548147012c051425f80961f2a001c00304bd0e56001804b08010676001804b03390026001804b00110e4e0258a388723000c025847286d7000c025836a870f000c0258758827b000c025813c870b012c396436f809612421aec04b18dd0d66001804b0a210d06025800306b10496001804b02490c9e0018d068197012c065431d8006012c3e9430b8096000c2c142db8096335a167c04b07090ade001804b19550aa600186de854f000c36b42978006012c4e5426f8006012c382425d8096000c38042258006012c37241eb8006012c37d40718006012c03840538096014a0f0c04b0db906860258ab2831b23fc47e8171120505fe2f686311109021e02580031812148426d8d4b0d861c4402e86e50ef205fc3198cb7010e15043c8417f8096000c2b8852109b6166c1b28169076a2c3c25e86150ea6201c288417986c618ca0b2c5cb145d058e47680dd804e34c2063c5d3183623f2048c60507b6279a035c4a7171101a65a784990b3900e614482850f8205fa01bc297138500d66aa80608067)))) (q (q (q (ReplayFast.packedGroup 6 0x145c38886bf0d8610d42728b9f147a1ff440383f70ea21ec425f816b052e1c7c091884f089604b604d813f0255048e2cc8517086a249457c831c811f145c21a84e50f062da43a888030d56023c35740fd95f205ea047c215097e050425e83c90d861afc388808f02d60fdc01786a108e901962728811101e20545b487ff0f62048c57c8064816b004457483e08103004c0a68e590012139400980fd011a02d440387b10ffa1d144018b690d4604dc0178081066a0fbc63582fd08921144342843905960aec15c813f046204b438f8296820f00fc3ea40fd8102139428b8d1901fa278c50a8b690f56200c1f8854a81fb2dbc492408189ca203c3ff80b50102005a05ac4450d5e035c3518293007e2dd2040c4e50a2e17d405a802e8027002400980810cb6111406b80170a2e04e4074c4e51022203c40a8b690f6227f42a58191072902d6272880f01571ffc35083e0810311143538501013a080c29c8577003e0a4412a40278d420a72009c5eb001213940098501007e009c08c8b9101d210cc0ea86a316921e4400b86bf1746067a013c5eb02ea0ddc64c81470b66199c2b24013830217ac2cc838900121a9c22284e50232004c087809d0d462e442b68589002e05f42e18609100628f43ef830d1482084401280b503f9004e2cc844509ca1a2401f8b910ada03a421986a3002e022c0cf87a506b60004614829d07c228f43ef8a41100602d410881fc80130024009850100261a9c3ce8027002e004c4cd8995107a020408c800b11f5020600980090d4e041a013c01300121a9c08380130d4e11140558008802700242f98afb0026266422280d7103a04642fa84868027009c00b84450b4e04644bc865b007e24541d58012804f0464351803f005e009c48a4009801203f2013c0271789004e16a883d088a005c40e889d10aa0e5452480b505ee0bcc17a879107fa0d7437940098d4e0694004801307f100260d2844501ae005c040899b0bda2d7422280d7103a005c41e8105004205240048790834b09ac22281c101ae265c00b881d132a255c2de857102d210d422289cf107a16b45528a1718761e0c5b48615034a283c4018cfd00ba2a541ed838502ce09720e0c03f133602046318016829304645e640fd8f422452040c6a70cb61b5426d843512ae2db44ca80fd132e020412b40fd886a136c5b68b551329020632d80810bc6027e35383328103111406b86a70cb6051202bc04103d21b2c02b8b13010a03f404f81490a06126c22d845d04fe0f7c040414997ee2f7401782f116261b2c0f4869900221a6c00b81490d26123c0e0803b16aa359406d844303be214a0e0c6cb0d321a6c349848f02fa005c0f4801105e214ac408896f0d961a4c24786990d36005c4bf8d2d16562a145b486cb0d2216dc349848f0d321a6c00b81e900222c4c5d685f903ce1fec057844d066a0e2c40f866282931a64589837481fb0214020802f03d20422065c6b911e5027e02086991405021634e804080af22b4020c0410196015c509809f010a015c0208513195e372204fc057008203f40c0822a810b010404f88eb0956267c06580fd00ae00fc49085990be625d40a489a903822614664894f0d46005c18b8389011602146a5871102de2a2c1fe836a813f032c02b803f0771015e02080cb148603f44ba80d7002e10d402080cb0be605244d4899f062e07240e089850116027c02b8a5701b60bb41438a1c8383010424984030195041e36a8c3e819703f4020809d038102ae351809d00a1027e40a87b11022010407e8975010a152c255810711d5022e3c88a85142a2044568844b065e0e42042c81101962052020c0fd12ea05244d4885112c60104279827d1862005c21a8085020a0704483802b0bae02ac4dd8201095205b44c2808b16820814359809f09b213740f081a1043220444078b69150a0a6c2268099064d086602e8711052d027e21a8ad10f06283c540875100ba1c4437984bf013e0d72055c4f3038200ac0428c3112c603f44ba8149135200fc4d880ab0d9e267c18b817703922bac4c24205886a1edc3df8a810f161bcc37f844c840326ec4ba83170c2e08720fcc181003103f607e8084808b0114029878081fb03f40e0c9210542241a07ec1f9136203f4251814904f6034412380170ff607040d6881b05120a144c2808b01b60bb421d8c4310222a14238820114ce057c1cd41f981fa2f8412684a30bd6179c414802b0daa0d2c0a4855d00a103f607e824d0292372c06285f3101503f61d6824d0bce03f20c9c49b144505260a485e3040a34dc0424149832607e410289b7043201b434f8148843315746f8819303f226c44c2896312ea035c2ad8016840b02140fc89850326086410289390d22093436a8975046600fc12c87d5081e0cac4a781db0d4627b400b831706462b445f887830c6e283c6a5423383f208ac4ba89850326258c4cf8dc91362035c51583691812005c18b8791150a0bc417b82f502f21d543d68297097e1c7c6658d10843307e40c985ed0bc617dc4dd41f983f217b4010808483f3064c4b189bb043207e4119899f1362035c18b81c914a508ce0fc8233092e0622119c9bb0326258c48385dd03f2267c3d988eb008608cc5a5876d0a7a0e641ad832b17e2110431b8cc684671ebc0c98963137608640fc8c31043b267c18b81c915f1) (ReplayFast.packedGroup 6 0x1a7c0548a7d099901762f184db00a614845a487910d8629dc37940558072015448182ad11cd015622280d7002e014c40787850c722d1c01787bd055a2cd2029c043142a1ffc260403b80860194222803900061f0434885e301ae005c41d86930076123c51f8d65073e2b8c06d87f104ea0b146918803150a1bcc15688da8073000c36782c900a6000c02186cf0f8208342228055091e01740ce8687051200e4053405d80061b3c3e0883a80ab38d4001405380061b3c558807f0106000c02186cf0f82111402a80530e3603fc053405380ca000c36787c1088a083406b801700a6000c021820d00ca1b3c412844501ae005c3e0805d1006204469182c500ce0b3468c4067886a019c2c58571017e316c6964067886a20cc4ad808712a5017600b84db086a01942228b6716d22a1453d844b0892047c371857f066a185405880b70e122494132838680ab1e9c001405389b610d42228a071482200c5b38b69150a112408f86e3065e0cdc19a80b1016e23cc185895a80870194353805500ce017400b843509b6010c02988e10172102c07a40538086017400b84db086a019c02a806500a6200c5b38b690196020415188d6810306ec6234053802e136c04083e08087017400b84db086a014c001865b00ce01540328545104e245c48688d111da0cd42eb804308921e245b4876d100630d41f08a071a460f3c30a8d270efa0784169848680bb014c00186cf088a0172029c05500ca2a4c02986a3005e079434f8089853a0044394405380aa019403380170112257c02989590c122902044c01709b610d403380550112136c21a891716da2472044c4451bf202245b6880311c22da4556408195b2121a033c06500061f04367816d00aa1a9c033805080bb2f8c06b40558102005c032808f0bc617b405e8055121a244448e83251231015604780bd0bda020400b84db0212015440187fd16d2283c02e84350896277c05d808d16f902f604785ed00ca000c055c16d10ad023e0018d3710ad02362908a0f0ea2282c10c84bf0e3e04aa040c065088a035c351869f0bc600bc040808d081e076c60889ed06462fc431b80dd12350236001844501ae178c69b86a3005e1a7c50d801110020ab40b140818006019422280d70d4600bc2f1808114360e0a040c5e303b1019600184a500ca081c280406580061a9c2228a43013a020429c80650f19020600186a7088a290c04e87eb10ad019e351801709b62e4429086a101690196150825480532ddc04e40258052009422740318a9203dc20a8acf196d004e2f1801107c22e2c2db85e3053a040a004cadb1385000e001865b002600242728031002e145c2fa802f00ca0204135851709ca03a4361871100ba02343d5854b07de0c3c1378d230e26019a046c4e50155020601f843509ca17b45a4826b09ca145c2fa802f0d861c4402e82ed00360b14691880700ce1ec438783ef04b9019e21a88030ffa201c5b487510f62112c25f8adb031e026c05e40658012139401880170a2e17d421a844500ca2a9c16a87fd1492283c3a8871100ba12f425f83f703d61c8c096889c80cb139428b85f503a100c600184450459000e0098009088a13940188119011a019406b80030afa0204408806716d207d40478cc50481020600480130062046404680650006111406b817d09ca327435f8c5701b2111406b8803100e2da43d881f515f218e44ad8cc50d91000e22280d702fa005c13e86a709ca14e41968081016a0e24001871101b2200c3fe8b69150a282c0fa833902de2af41b540d99a36121a001c44501ae1a9c2728811101e2da43ff81f507e6000a047c8150f622be44a980031219019e046821e80cb027c00485eb0bc600c408c844500261a9c272808d00a21a8c00b806502fa166413e858900ce0f2c35f871110061ff44038a0b150a1ec40b78af9067a0daa046c03100121a9c272808d1022203c5b487ff0d5e0b1413a80af089604ec34f8dec811b00c422286a7013a023400981190012023c36186bf05da18dc0088287050a01dc0ed869f01d6005c29d83bd06f6104c5f88415029e06da047c6c303ce12bc1768a23014e0a1a046c0130062046400486a7088a139406b8017013a023c046895f135a270c4c080df021605e2047c44501ae046400486a709ca20444078a4d0ffe0562046cdd70d7e0bb431c828712b625f406d836715f1020627286a715ce019432a8aeb08d900c6222803101ae1a9c0a240318d4e02040a2800909ca1a7c01880b48103002428b808d0d461a7c01780110012139414f4031821a00c2029c90d0172235a018c6a70311004e222800900a60234351802f01ae041c22280810012014c046869f0d4600bc06b85e309ca1a9c0088013149e0be40d840138012014c04686a3005e1f54004808f0232144c22280130102014c046869f0022035c2f186a714fa1a8c0178a6f0612051c1a8803106fe0f0c26682e900b208a406c851f0a3a139440787ff0d561abc275821508e9023e0048053011a1a7c35184e510b23954407405380121394047880f0ffe1aac28b84350eaa12f41e486af042a12fc0a088150f6202042be812300520c6c029875d01fa0cea091c08f10222da400484351ba5023e0048517086a0204272808f0246112419582b508ce115a091c00900260204047843509ca048c303845e8247)) (q (ReplayFast.packedGroup 6 0x1c3524019877600e400c80570d4e0054017868905e20b2c01d88f711fa297c34b88c508021c2a01dc015005e015c16582f109361a542fc8a9300321a9c3448295055a094c0328051022e238446d860916521a5c1f68521010900e624d80570d4e005401d80390fe60eec12a82ad0c4a091c2a380d1177e08840af8462810b1a7c00b403980761fcc02b86a7007214e2003c48f10ea27640e2838f0d2a288c213819b0416001c0fb81b30ace075c1724079802a00bc41d80c50fa900563508901002a0a5403240698082000c15f40278a92152c21085d4802b1a8c00a8084803701040f489a3136625fc14089aa802b02ec00d8015004e1a9c03c84b50f3a1b545f086a100d101e6013801b002e02ec35084251332145c034c017053a35d43d584d50261009e35086a70036005405d802708ee005c4cc851709aa1a9c36a8be1193a20543d8838d1365009e05d85ed145202ec2f6824d002a009c4668d65085a09d416f817e804f02ec2f680b8802b006c35380170176009c02d85e3049a1a8404f803f016a046420781db18220d1c00a86070c5218c40648133133202b426a80db00fe01e416286b11006201c54287b10de603da013c027017601a42f380b9849a215a05ac5e7145202ea034c01b002e1a844cc84d50a2e02d2013c02700361a9c05d803f0fe61b545f08a2701720464350801100d2036c14382ed09661b1a034c01710a6167c0ef401b803601a42b18193017501a601c8069096202ec24d80cb169e2a8c6b180d313b1032e02f844680d3158c00dc0bb002e15ac05d86a1019600e42be849b0d4e0ebc29c80d90d2a0cb42fc838f00d20e7416e805905fe006a065c57d09360b8406580d512fe0366008857d053a14846a580b51022203c2678b670ffe116c356832b058a0ec425c40d585c207e2065c6a70afa16dc18c8a92817f051402040318062134407b40bd8f5a1ea45428a0f175a2e8c35f40bb8d3a01040018b8e806313446a58811102a2da454287b115a20cac01840b98b6e1a3c24f8a92816f13444b740b1805e2532054c1db0ff628b406140958c3219145608121047e1a8404a8c32814f12144ec402386c609740118340814b1274273408f844a190a046c61303c102263bb8acb19ea1fda041c0a502de020617d825d06dd005e00b8991055e23e203cc0790585016e2f2834d0b2a020402d81ad0105016e02d85e5069a304c532812f0c61021e3268ac080f3090c0ff405b8102179457f849f14ca016c315834d0446141c23080d30549016e2f2834d14ca021c02d812f0a11016e2f2834d0b2a070c1118a6507ce016c23083dd172a01e2043c5e515fe12841a682230b2a29941d48c13010e0f9c02d80d4810f17941818a64810717942d98371069a299457f84a10af2233403c802c810317941e6834d044617942ca8a6503b60ea457f84a1008e00b40698079067e018203fc2830d9901b608488ec80cf191433c406590762264033806508360eb406285f3001a080a033c24d00cb249c00184c880bb123402e406389c2137c55e86391022203c4098af50ffe1d1c3aa8b4b0742073416881a1024a1cdc3b982a7098609a411783b50d520fac32f405d86ee17a456489e101f211fa02ac997198a106c06b895b12da262c00184d10a2e26c434e81e9128e26b4210838080a700e402b40438bde0d3424c842b01cd00ee09a8a00807300e424d8e3500760424243403b935600ec14e89d310062d9c4d18423120100ee01c806d021200bc35084108073000c20c40338a42002a001c039008601943538445000600ec019848f02da014c00b80d70d46291c296802f08f627bc549869f06fa004402a805d1006204441889d7058a061407c827502b6105a02ec29d008601942228b67116206d45554055853a2a4c39489a480a7019401c8003006605b401d805310062da4716806500aa1c5c46b405589b6278a029c4db007200ec1f086a116e900ce01d8039008601942228033130225ec4a980630c12173c19a801702fa281c26d880316ce2da43294033807600e403284450866014c00f89a511ce257c1b0833500ba005c0198d970a421e0c575831c80a7015403382ed050e036c0298063002d014e37980530f21019e03180171a5a014c4074063807600e403286a3005e1a7c549808880ab00ec03286a700060154031810509521a542db80670d4600bc09b8d0f086601fc497882b124a06144778609066a35bc5a081f109de13b4040407f80061a8c01781371a1e010c13580650a8a01fc72b40818d2e295429481b9078d01fe304826308660b2c28288b9118a0bbc40187fd1012149c294863d027a2d9c3a281bf0dde097415c8295062a05343958209037a3102033cd0f002e136c01c8521016a1a84087406380aa00ec03286a7088a017400b817d09b60f2c031852105e61b0c221881101c22da447086e31b2d017601d80390d4600bc34f829d0022231202ac039003e0f1201dc03b00aa000c218883a80ab019422280390006035c00b883b003e05b41d1892512620c94494403b888a00e4001803b0862035c00b84db00aa14842fa802f00a6203c53a40558006019401d84310072007c0b6844501ae005c26d897d0c720a7c14c802e8077010c01d86a7088a00e400180550bc6288c2aa86590abe019c00b817d00ba084a033c5e30d46) (ReplayFast.packedGroup 6 0x44ce403b8002213201cc001126d00de00089b880630004369402f800226f2014c00112c1009e0008982804b00044b940218002247a00fc00111d1006e00089ae802b00044d34011800226744de80110a2e0212008c001002225ca009c43309ca1abc58888030ffa06440c58b69150a283c505844b08d60264545871106b9004627285f5001b1a84058400988c21b441a94007818202b2001c9b50003001c014803b000e00540178001004a00240f4857b0082009c00180d7062e25b44a88a33002e200c5428d3d00722592004c0250002007c6628009001a0042004c0250002007c662800916e600ec0038015005e035c00b8013000610d428b826100ca16e400d8c9d039620441448a8501b631444bf401f8012000401d802701ae005c05b8001004e035c00480250076001c00a802f003e00844448c070701007e004895d000217e401380d7002e009400f803b14d20094000800700a9009e0128007009900960048866802725bc004c01300121a6403440138026001c34c8a6680271a640098a270002001c36a803900270054017800900761a7c00b874f008200ec00b8001000e04643c288150f62204454284d501ee10ec69e8bab055a235a008c0d109460934003836d002a0e942a38277177e118a004c00700121a7c4448699000e0054017804100960c5c2fa4009800e000458380510cf90006004804f000200240f480110bc60084202869b002600ec00b8517000e005401786bf102a1ec401284d10e86233a012c03112e1004e2f180150d32122451286b509f5004600481e917ea0004004803b002a00bc008801300421fac41485b700ca275c408880f102620545b4875516961ec408180270d3e005c01884d1004900c64a8867711e9009628b843515f20aac130802509ae256409483270725009e34d896f12ba005c2688c788027219c34c80088023002434c8052800300045f28009800200540208003001225940e382128013002401f8011000e0104001803b017e1b543498a27060a25c434f8012802300fc003833280131fac004803f0809002602080030002001c4b28bd1007e1b52000c03b000e0054017805700c6005c0008041062e000c01f89711466201c3d88d0d12a21fac02c400188ca015c003800103d200242f186950a0212ba004c46500ae00040f48063002e00ec28c801112e200dc26880650012079c3d68b690d762b32008c05700020afc00885eb000200c402380268063018c00b803b09a2000428c88e1017a2b6a013c063002e119402b800102fa00ec26885eb0a321194003808b017a00c45d184688023119402b800100c6005c01d8519057e134401387ad16d2365c71686e3066a1c5a000c00116aa07a400f87eb00ae018c00b803b0d3200444b7895d09a210843b288a111f9000602b800708ca1fac0f4801f00c605f400b803b0a320054017868900da019409b885f04c201ec221880f102a0c7c1ad80db0002038c07287470f6201e40c38c670d3222941f48313013a107c26987e2813b098c5c382b903560aa409281ef04dd01e62a6854b09a2089a036c1e90d321fac00a8063002e00446a5859f1022036c5428289050e2eb40ee8df3060e00ac1ad8657171a1a342d7406380ae00ec28c803f00c61a6c00f8007002a00bc02086d500062d544b586091171018e34d805980ae00fc2328007013a1b546a4405780ae00540e381e280af014c00b8015007614640178699008213542fa4053802a071c4334051800e07a401c8493046d00ee00388fb055a00ec00388df0082000c4b48015005e012c6648914809709342518007002a0db40688247005609d45df81608077001c5e0403983d2010401d80390bda28a201dc003000e23d414a806503a6328201cc1e90082000c0158007007223d41508295121e01940bb8ca0807307a40158007007206bc3c281e90056001c01c81af00a200ec40788670d3e005c5ae80150e9e00ba01dc015005e0bc43ff802b000e06bc2448825002a00bc020803b0d3e07cc00b80fb1c5a012c26a8a32809700540178571085e184c3ff85ff148a283400b8747000e23ec4e381670596012c26784e10e76355c0d0832b081a16141f48c7b04ba049c15e4051800e01e201dc29d13462dcc2174039800e00a600a821e800f015c001800711ea24240038057000623d43538039005232840b686cf0f8100e60038057000623d441a8015005e259415688d91a6e1f042db86cf12e225bc01c80d712da005c1a1817d00a100e602b8003000e1f043678971002a00bc16582f108621a7c4b58343167d001e24d8e35000d00661b1807a800f126c00a802f00720064003810900a6079403683ff12361a7c4138465002a00bc02b801707ae14845118c5700762462029c007003200e402c805307750166232849b00b2040448040598bc60a2c1cf405388360054017805709361a542db85e30516005c290843b055a208447180518c7200ee031829e800f006424d803b000e005c14586948077006401c805111da00ec14780648077126c02b86a7002a23dc476803b00a60e3c2f189dd034e2f2c02c85b10ca21a92028c039054202ac4884007896e006401c841b00a2001c10940518032106c41d403b89360de41a784f518d233ac00a816d0a5a1a7c1ab400782da126c02b86a7002a21d44ec805f0f72))) (q (q (ReplayFast.packedGroup 6 0x3040b380b1007601642fa8a330c7e14a440188050ffa089402881bf0ef209a41678063076e0cbc190403b800a008c016801b0b7e15c4060802702ce15bc27781e1007614a429382968077008c002802d004e006c2b8885f117217d440886150c2613bc5428051034232dc1348267013100d60118005016200fc03c802e80631a84045402f800a034a016c0050075008e002802e8043121401180a6800f001c010402b814a0082011c8750041007613c8020801f07140104005800a1a8472640098c0e019c14e4005800a0ac44e0810d00120364057800f003a008c05b80730056322a011c01d001e27041588023001202bc00280d9021a276c2f28c8b086600ac2ed82f1005a1d2c5a4402d81922402015c4330d1601b43f787ed0ffe283c5408082803b0abc478400f801202bc00280d9021a043c00e8639001e322c3458b2100da1fbc3fa87ed0a4e1ffc5a58a0f18ca03b41ac86c0801f003c4e04023804227041588005004602a40028001001202bc06c810d19161a2c03684330fde1fb450587ff141e2a045ba810702de02040504023821a0abc0c640098042270415880d1048e151c11080e701c6055c00481011ac600ac07e401d96123602002c9c10042008c158801d005a178406f88cd000a00ac0188077010e01fc0cb819503da18c403080c3068a2bc2018c0210bc223343258df3108201f4143400580421784466842b094e001401e819701de030c08a402d804601ec00e82b101ee0434082802d018e00d434587ef010a03ea016c0210bd210ac25382b3000a101c03b819701de060c17681150ace030c26783710b5e30a431b809303610076010802300f60ac400e85e101be313c024802b006218c406a858f019a046c016804a8093178408682b11916040c085401d804201ec011810d19160ac408580d10a8e091c3fd80e501ce00740ed80ad06a6012203dc023056201ce60580a31be62dfc0798a2d00e500d601185990cb61a2c3f787ed142a036c1ca80dc8047270407f82b1013e322c07b810d0042043c158808d004616dc07a85c9119a168421584a70c4e23c40308035019a06640ae81ed0ace03ac28981090c0e22e2011c2b1011a043c082865b00da1a2c3fa87ed0eda283c53582af0de223d401180bb11e600842f7842b094e189c04285a113d20184289807a811b043c2dd806d0d161fbc3f68a0f0119043e15788fe811b1ffc50a8a6b055e21fc37888f111ea23f414b8ae50296023204fc0a3013d008e2a2887f004503fe07f810d855e2f5a07fc00f191603fc085c2af11f60c4447a40ff856203fc00440fd81fa044a004c0210562151c12380e701ca03443fd801d0011003e158800f0146302c00e8df316fe1252084c5ef172500c6018892d02a103ee14e8d5881bb254406e896480e70084605881b03b601cc0618da4808f282405580fb0906011a06fc5a10041019e21585e90c8a019c61480df047a13fa083c4db127a1f744b241038042016c06884070ff5040652d802081ff0084123854701a2070c0738d6501fb11841a380ea81ef008406882470a8e08846b440db81b620d207ac5c712b6177c47f40f184e60082076c639041d03a61ea825e80fb0dec07540438c1e10745ad402194c2008200bc48508b60d3c63486d9008614cc00b8a7300fa1864323860503f621aa009c013004902260db8084802f022400b40bd811202f2003c089000d004604480108127022404940e781122efa02cc08900b103960448e1480630224018402f811200ba071c08905d5023630a808c811f2a04507843b0a42352c505816f0e22023a06fc42b0bd2085a06eca81141e10ec6968d4b02de0d7c11a808e818b021414e4013811200fc01780690026009a060c4ed02d102ee34583950fdd02e63228ac0815f0abc47a409d807e00942688435032202e406080bb013a02bc3d5832b00ae0ecc3aa80c50bd20ddc1558ac9023a068a06dca35106d03661578902815702ac06c865105c9036605582d90a9d02ae1bb8c9f01b10116055804481b30b944e840d78a262742044c6990115015617f80550c9e0dfc0444045808a198a045ce4d0005011e5048b6306ee276c07d8acb011603e4023837281ab055431840d3810a000a067c0b101971a8400140c99a5a021205fc5c50b82010204cc365054d010e5ef8043090a1b641c78c6908f62b5c1aa84290acd005e00b853305ca14d402184850db2116c6348a73017e21ac0eb80990222070c07840c586fa0ca2060cadb007d027625e8cad0a95001e5ed834709162f6c59183e3013a1ed40a981c3000d02fe5388569183102f601784e500b102ee3738448817310d426886b715b502a660580a3103603cc5bf80a8804300841508040816f176448185df12bd01d6204807c8087010c03a81ce816b270401c82950081021e0398086815b17a41e640ab8cc20f3c33140a390360914605407b833201ec2b3409f85ca2f7a04ec4b70a19026625b86a4811712dc29f407d896e0efa00bc52d002d01ee27c801680f31354646406b80d60e9a03ac4a1019d00f62f2803c80db120401d400781da001a000c0010b9901a60008db680cb000403e40638002028a02cc00104b5015e0008c8880ab000403a4053800236c2028c0011849013e0008d1e80930004024404d800231ca025c001095901060008904807f) (ReplayFast.packedGroup 5 0x2c400b8039001e213c06b803e802f000c0028009005a008c0128015008202ac01f85170015004600380230012001400180b1002a18240008041002200a404282f10a0a094c40287fd1696283c05a82ad158634b400f803f003a009a008c0090046000c00280b1002a021417885050ffa283c05a8d2d008e009a007c00900461fe42e140038012001400d8003004a18e400b4003800a033c0028035000600ac024400380120014011801b0c722d1c40a87b10116000c014803f08420222001c0050012006c31c800f004a000c02081730fb21ffc0118005140e034a001c0050046002400780250022151400d86390712000c3088041017e1a840028023005a002412980b100b20b2c1788b4709de012c40988170e4e2d2c3778045062a01bc0b840178046001400180850d42136c02c4011801e0024002801b0c7200fc01280310179003e002803502020122006c0050046002400a802500ae1562004c007000a00da003c005000e00242f080df0006048404b80b880130014011802d001200e4017800f004a196c027800d004e2ecc221880f01c20e52006c023000a001c0078025005e136c0018c5500ae33345b4880314660032004c023000a003c012802f09b6002400880571aa63332008c009005e00440118005004e001c2f4800f004a136c35588030ffa201c5b48a85141e1ec4568832b002e10ac0d4806a802f003c00b4011800a001c2f4802f001e276c02e8377003e2b2404e851300ca2a6c07c4009804600140078025005e136c00385990cb6000c00880410012015c01e8019003b0014605805500e500660138ad1011e1e0a00bc023000a009401f84e5004e01a45858012801f00140018007012a001402480f7000a032c05a8005004602c401f810504fa01342fa88b909aa0312003c00500061a840028023005e02c4003802509b6022c2fa80110a4201040138053013e00ea003c005016200d400d800f05e22d1c408880f15ea1ffc3a3808b00a2009c002802f006a01040298007090a005c1c78646801f0014058802f006a006c0018619167a00a4178800f0032009a007c005000600d402086190c6e00bc00384850042017c007824b01e2086c30289e700c1005e01a86190042003c1258c3700be121459e802f071e005c22c801d04360244302806180ea11ea003c005000e00ea028c005004600b4165857d0cb6186459e8041005205943418a3315ca325415d814301d1012e011802d09da13bc0f040358062001401a8049803e0ab4020403d800a00ee156801e806b00140118041006a02c400a80b5013e009c07b80250a16008c0168005004e10cc00d85bf0ae2)) (q (ReplayFast.packedGroup 3 0x2c4020800705e20214000802509961ff45078d2d055a009c00e801e800300140038041000200ac01d4007800a02c40048005004600fc00380290842021426a85170701001e0118005000600fc000805b010a009428b82cb0996004c3fe8c99141e18dc36240018d42001c002802d0046002400a8609000201040588011004a003c0148057010a10d426d8a07001a200c3fe86830ae615d400581f116ce2da43a285230a4a1acc620844f04ba01c4031809b0166068439d804318f61af4160400f800a002401680230022009400a8041010a003c0198026801f002400280230006004401280150c12021450387fd141e) (ReplayFast.packedGroup 0 0x8b0d4202d401180050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h53 h58 h59 h63 h64 h84 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1054 u69 69),(R u71 Z1991 71),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z312 71),(R Z3969 u53 53),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1348 u59 59),(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z525,(R (R Z4043 u53 53) u84 84),Z525,Z525⟩,Z1572,Z2366,Z3382⟩,⟨⟨(R u71 Z730 71),Z4128,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1794,(R Z2562 u58 58),Z3696⟩⟩,⟨⟨⟨Z35,Z3903,Z35,Z35⟩,(R u70 Z1100 70),Z2028,Z2785⟩,⟨⟨(R u1 Z383 1),Z3988,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 (R u28 Z1386 28) 32),Z2264,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z586,Z4061,Z586,Z586⟩,Z1661,(R u63 Z2394 63),Z3445⟩,⟨⟨(R u1 Z795 1),Z4147,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1837,(R Z2616 u59 59),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u57 Z2081 57),(R u63 Z2824 63)⟩,⟨⟨Z448,(R Z4006 u53 53),Z448,Z448⟩,(R Z1454 u61 61),(R Z2301 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4081,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1721,(R Z2433 u127 127),Z3572⟩,⟨Z876,(R Z1901 u69 69),Z2652,Z3784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3947,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1226 57),(R (R Z2168 u105 105) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z484,Z4025,Z484,Z484⟩,Z1525,Z2339,Z3323⟩,⟨⟨(R u7 Z688 7),Z4110,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1752,Z2477,Z3644⟩,⟨(R Z947 u84 84),(R u70 Z1947 70),Z2674,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R u71 Z1999 71),Z2764⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3974,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2252,Z3052⟩,⟨⟨(R u28 Z530 28),Z4048,(R u28 Z530 28),(R u28 Z530 28)⟩,(R Z1586 u127 127),Z2374,Z3388⟩,⟨⟨Z746,Z4133,Z746,Z746⟩,Z1799,Z2579,Z3712⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1110,Z2045,Z2792⟩,⟨⟨(R u65 Z399 65),Z3994,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1390 28),Z2268,Z3178⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2401 63),Z3472⟩,⟨⟨(R u1 Z809 1),Z4151,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1847,Z2627,Z3758⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3931,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u71 Z1156 71),(R (R Z2138 u44 44) u58 58),Z2836⟩,⟨⟨Z454,Z4010,Z454,Z454⟩,(R u32 Z1483 32),(R u125 Z2316 125),Z3301⟩,⟨⟨(R u6 Z651 6),(R Z4085 u53 53),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1730,(R (R Z2456 u44 44) u64 64),Z3593⟩,⟨(R Z894 u84 84),(R u6 Z1915 6),Z2656,Z3791⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3951,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u57 Z1235 57),(R (R Z2191 u44 44) u59 59),Z2890⟩,⟨⟨Z498,Z4029,Z498,Z498⟩,(R Z1530 u96 96),Z2343,Z3333⟩,⟨⟨(R u7 Z697 7),Z4115,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1768,Z2484,Z3653⟩,⟨Z954,Z1958,Z2679,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u71 Z2004 71),Z2768⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1377 28),Z2256,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z566,Z4053,Z566,Z566⟩,(R u32 (R u28 Z1593 28) 32),Z2381,Z3413⟩,⟨⟨(R u32 Z758 32),Z4137,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1821 u44 44),(R (R Z2588 u113 113) u122 122),Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3912,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1126 7),Z2061,Z2801⟩,⟨⟨Z425,Z3998,Z425,Z425⟩,(R u32 (R u28 Z1394 28) 32),Z2273,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z610,Z4071,Z610,Z610⟩,Z1704,Z2412,Z3509⟩,⟨⟨(R u65 Z830 65),Z4156,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1851,(R (R Z2642 u113 113) u123 123),Z3762⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3935,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1176,(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨Z463,Z4016,Z463,Z463⟩,Z1490,Z2330,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u70 Z667 70),Z4102,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1741,Z2464,Z3620⟩,⟨Z907,(R u6 Z1923 6),Z2660,Z3823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3959,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R Z2196 u59 59),Z2903⟩,⟨⟨Z507,(R Z4034 u84 84),Z507,Z507⟩,(R u63 (R u32 Z1538 32) 63),Z2351,Z3341⟩,⟨⟨(R u7 Z706 7),Z4119,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1775,(R u57 Z2490 57),Z3660⟩,⟨Z1015,(R u7 Z1968 7),Z2687,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z2019,Z2780⟩,⟨⟨(R u1 Z370 1),Z3984,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 (R u28 Z1382 28) 32),Z2260,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z578 u92 92),Z4057,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u1 Z1644 1),(R u63 Z2388 63),Z3424⟩,⟨⟨Z778,(R Z4142 u53 53),Z778,Z778⟩,(R Z1825 u44 44),Z2594,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3921,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R u57 Z2074 57),(R u63 Z2811 63)⟩,⟨⟨Z437,Z4002,Z437,Z437⟩,(R Z1450 u61 61),Z2280,(R u125 Z3193 125)⟩,⟨⟨(R Z627 u69 69),Z4075,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1715,Z2421,Z3519⟩,⟨⟨Z858,Z4162,Z858,Z858⟩,Z1883,Z2648,Z3776⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1215 u84 84) u96 96),Z2161,(R Z2858 u127 127)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,(R u32 Z1497 32),Z2334,Z3318⟩,⟨⟨(R u70 Z676 70),Z4106,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1745,Z2469,Z3633⟩,⟨Z937,(R u70 Z1938 70),Z2664,Z3827⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3965,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),Z2214,Z2908⟩,⟨⟨Z516,(R Z4039 u84 84),Z516,Z516⟩,(R u63 Z1547 63),Z2359,Z3375⟩,⟨⟨(R u71 Z721 71),Z4124,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1783,(R u57 Z2503 57),Z3670⟩,⟨Z1041,(R u7 Z1976 7),(R Z2696 u84 84),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1055 u69 69),(R u71 Z1993 71),(R u125 Z2734 125)⟩,⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z526,(R Z4044 u84 84),Z526,Z526⟩,(R (R Z1582 u96 96) u127 127),Z2367,Z3384⟩,⟨⟨(R u71 Z732 71),Z4129,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1795,(R Z2563 u58 58),Z3707⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3905 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),Z2033,Z2786⟩,⟨⟨(R u1 Z385 1),Z3991,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 (R u28 Z1387 28) 32),Z2265,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z587,Z4063,Z587,Z587⟩,(R u65 Z1670 65),(R u63 Z2396 63),Z3446⟩,⟨⟨(R u1 Z798 1),(R Z4148 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1839,(R Z2618 u59 59),Z3749⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,(R u71 Z1152 71),(R u57 Z2083 57),(R Z2829 u53 53)⟩,⟨⟨Z450,Z4007,Z450,Z450⟩,(R Z1475 u89 89),(R Z2302 u61 61),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4082,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1722,(R Z2434 u127 127),Z3581⟩,⟨Z880,Z1905,Z2653,Z3786⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1229 57),(R Z2169 u122 122),(R Z2884 u64 64)⟩,⟨⟨Z490,Z4026,Z490,Z490⟩,Z1526,Z2340,Z3327⟩,⟨⟨(R u7 Z691 7),Z4111,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1754,Z2480,Z3645⟩,⟨(R Z948 u84 84),(R u70 Z1949 70),Z2675,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1063 6),(R u71 Z2000 71),Z2765⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3975,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1373 u92 92) u123 123),Z2253,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u28 Z539 28),Z4049,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u32 (R u28 Z1588 28) 32),Z2377,Z3390⟩,⟨⟨(R u32 Z749 32),Z4134,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1800,Z2580,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),Z2054,Z2796⟩,⟨⟨(R u65 Z405 65),Z3995,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 Z1391 28),Z2269,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4068,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1693,Z2404,Z3488⟩,⟨⟨(R u1 Z811 1),(R Z4153 u53 53),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1848,Z2630,Z3759⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3932,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R (R Z2140 u44 44) u58 58),Z2838⟩,⟨⟨Z457,Z4011,Z457,Z457⟩,(R u32 Z1485 32),(R u125 Z2318 125),Z3302⟩,⟨⟨(R u6 Z653 6),Z4086,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1731,(R (R Z2458 u44 44) u64 64),Z3596⟩,⟨Z898,(R u6 Z1918 6),Z2657,Z3816⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3952,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1269,(R (R Z2193 u44 44) u59 59),Z2896⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R Z1531 u96 96),Z2345,Z3335⟩,⟨⟨(R u7 Z700 7),Z4116,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1769,Z2485,Z3654⟩,⟨Z974,(R u7 Z1962 7),Z2681,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),Z2005,Z2770⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3981 u84 84),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1378 28),Z2257,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z574 u92 92),Z4054,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1599 28) 32),Z2382,Z3415⟩,⟨⟨Z761,Z4138,Z761,Z761⟩,Z1822,(R (R Z2589 u113 113) u122 122),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R u57 Z2067 57),Z2803⟩,⟨⟨Z428,Z3999,Z428,Z428⟩,(R u28 Z1395 28),Z2274,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z612,(R Z4072 u53 53),Z612,Z612⟩,Z1705,Z2413,Z3514⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4158 u53 53),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1852,(R (R Z2644 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3936,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1181 32),Z2154,(R Z2853 u127 127)⟩,⟨⟨Z466,Z4017,Z466,Z466⟩,Z1491,Z2331,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u70 Z668 70),Z4103,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1742,Z2466,Z3623⟩,⟨Z913,(R u6 Z1924 6),Z2661,Z3824⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2201,Z2904⟩,⟨⟨Z510,(R Z4036 u84 84),Z510,Z510⟩,(R u63 (R u32 Z1541 32) 63),Z2353,Z3351⟩,⟨⟨(R u71 Z714 71),Z4120,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1777,(R u57 Z2496 57),Z3661⟩,⟨(R (R Z1027 u5 5) u53 53),(R u7 Z1971 7),Z2690,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z2022,Z2781⟩,⟨⟨(R u1 Z373 1),Z3985,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u28 Z1383 28),Z2261,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z579 u92 92),(R Z4058 u53 53),(R Z579 u92 92),(R Z579 u92 92)⟩,(R u1 Z1647 1),Z2389,Z3427⟩,⟨⟨(R Z786 u96 96),Z4143,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1827,Z2600,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R u63 Z2814 63)⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R Z1451 u61 61),Z2283,Z3200⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1716,(R Z2429 u127 127),Z3524⟩,⟨⟨Z860,Z4163,Z860,Z860⟩,Z1884,Z2649,Z3778⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1220 57),(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨Z474,Z4022,Z474,Z474⟩,Z1499,Z2335,Z3319⟩,⟨⟨(R u70 Z677 70),Z4107,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1746,Z2471,Z3635⟩,⟨Z939,(R u70 Z1940 70),Z2665,Z3828⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3966,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨Z519,(R Z4040 u84 84),Z519,Z519⟩,(R u63 Z1549 63),Z2360,Z3376⟩,⟨⟨(R u71 Z723 71),Z4125,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1784,(R Z2511 u53 53),Z3689⟩,⟨Z1043,(R u7 Z1977 7),(R Z2697 u84 84),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1056 u69 69),(R u71 Z1994 71),(R Z2749 u113 113)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2250,(R u57 Z2928 57)⟩,⟨⟨Z527,(R Z4045 u84 84),Z527,Z527⟩,(R (R Z1583 u96 96) u127 127),Z2368,Z3385⟩,⟨⟨Z735,Z4130,Z735,Z735⟩,Z1796,(R Z2565 u58 58),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3906 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),Z2034,Z2790⟩,⟨⟨Z391,Z3992,Z391,Z391⟩,(R u32 (R u28 Z1388 28) 32),Z2266,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z590,Z4065,Z590,Z590⟩,(R u65 Z1673 65),(R u63 Z2398 63),Z3469⟩,⟨⟨(R u1 Z800 1),Z4149,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1841,(R Z2619 u59 59),Z3756⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,(R u71 Z1153 71),Z2117,Z2833⟩,⟨⟨Z451,Z4008,Z451,Z451⟩,Z1481,(R u125 Z2305 125),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4083,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1725,Z2435,Z3589⟩,⟨Z889,(R u6 Z1909 6),Z2654,Z3787⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3949,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1231 57),Z2170,(R Z2885 u64 64)⟩,⟨⟨Z493,(R Z4027 u53 53),Z493,Z493⟩,(R Z1528 u96 96),Z2341,Z3328⟩,⟨⟨(R u7 Z694 7),Z4113,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1760,Z2482,Z3651⟩,⟨(R Z949 u84 84),(R u70 Z1950 70),Z2676,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1067 6),(R u71 Z2002 71),Z2766⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3976,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2254,Z3095⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,(R u32 Z1589 32),Z2379,Z3410⟩,⟨⟨Z752,(R Z4135 u53 53),Z752,Z752⟩,Z1802,Z2583,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),Z2059,Z2797⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3996,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 (R u28 Z1392 28) 32),Z2270,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4069,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1695,Z2409,Z3491⟩,⟨⟨(R u65 Z821 65),Z4154,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1849,Z2639,Z3760⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3933,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1168 32),(R (R Z2141 u44 44) u58 58),Z2839⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,Z1487,(R Z2324 u105 105),Z3304⟩,⟨⟨(R u70 Z661 70),Z4087,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1733,(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z902,(R u6 Z1920 6),Z2658,Z3817⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3955,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1275,(R (R Z2194 u44 44) u59 59),Z2897⟩,⟨⟨Z504,(R Z4032 u84 84),Z504,Z504⟩,Z1534,Z2346,Z3337⟩,⟨⟨(R u7 Z701 7),Z4117,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1772,Z2486,Z3656⟩,⟨Z1004,(R u7 Z1965 7),Z2684,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),Z2011,Z2771⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3982 u84 84),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 (R u28 Z1380 28) 32),Z2258,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z576 u92 92),Z4055,(R Z576 u92 92),(R Z576 u92 92)⟩,(R (R u32 Z1611 32) u64 64),Z2383,Z3417⟩,⟨⟨Z766,Z4140,Z766,Z766⟩,(R Z1823 u44 44),(R (R Z2591 u113 113) u122 122),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3917,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),(R u57 Z2070 57),Z2805⟩,⟨⟨Z431,Z4000,Z431,Z431⟩,(R u28 Z1399 28),Z2275,(R u125 Z3186 125)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1707,Z2415,Z3515⟩,⟨⟨Z845,(R Z4159 u53 53),Z845,Z845⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2646 u113 113) u123 123),Z3769⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3939,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1210 u84 84) u96 96),Z2156,(R Z2854 u127 127)⟩,⟨⟨Z468,Z4018,Z468,Z468⟩,(R u32 Z1494 32),Z2332,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u70 Z670 70),Z4104,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1743,Z2467,Z3627⟩,⟨Z916,(R u6 Z1925 6),Z2662,Z3825⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3962,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2203,Z2906⟩,⟨⟨Z512,(R Z4037 u84 84),Z512,Z512⟩,(R u63 (R u32 Z1543 32) 63),Z2356,Z3372⟩,⟨⟨(R u71 Z717 71),Z4121,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1778,(R u57 Z2497 57),Z3663⟩,⟨Z1035,(R u7 Z1973 7),Z2694,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z2023,Z2782⟩,⟨⟨(R u1 Z376 1),Z3986,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 Z1384 28),Z2262,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,(R u1 Z1653 1),(R u63 Z2390 63),Z3441⟩,⟨⟨(R Z789 u96 96),Z4144,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1828,Z2607,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R u57 Z2078 57),(R u63 Z2815 63)⟩,⟨⟨Z442,Z4004,Z442,Z442⟩,(R Z1452 u61 61),(R Z2297 u61 61),(R u63 Z3231 63)⟩,⟨⟨(R u6 Z635 6),Z4079,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1718,(R Z2431 u127 127),Z3564⟩,⟨⟨Z866,Z4165,Z866,Z866⟩,Z1890,Z2650,Z3780⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3945 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R (R Z2166 u105 105) u122 122),Z2862⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,Z1512,Z2336,Z3320⟩,⟨⟨(R u70 Z679 70),(R Z4108 u53 53),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1748,Z2472,Z3641⟩,⟨Z942,(R u70 Z1941 70),Z2666,Z3829⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3967,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,(R (R Z2219 u105 105) u123 123),Z2910⟩,⟨⟨Z521,(R Z4041 u84 84),Z521,Z521⟩,(R u63 Z1550 63),Z2361,Z3378⟩,⟨⟨(R u71 Z726 71),Z4126,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1786,Z2541,Z3690⟩,⟨(R Z1051 u69 69),(R u7 Z1978 7),(R Z2698 u84 84),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1057,(R u71 Z1997 71),Z2753⟩,⟨⟨Z315,Z3973,Z315,Z315⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2251,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z528,(R Z4046 u84 84),Z528,Z528⟩,(R (R Z1584 u96 96) u127 127),Z2372,Z3386⟩,⟨⟨Z739,Z4132,Z739,Z739⟩,Z1798,(R Z2567 u58 58),Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,Z2035,Z2791⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1389 28),Z2267,Z3158⟩,⟨⟨Z596,Z4066,Z596,Z596⟩,(R u65 Z1679 65),(R u63 Z2399 63),Z3470⟩,⟨⟨(R u1 Z806 1),Z4150,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1846,Z2626,Z3757⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3929 u53 53),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u71 Z1155 71),Z2124,Z2835⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,(R u32 Z1482 32),(R u125 Z2310 125),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4084,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1727,Z2437,Z3591⟩,⟨(R Z892 u84 84),(R u6 Z1912 6),Z2655,Z3789⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3950,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1234 57),Z2181,Z2887⟩,⟨⟨Z495,Z4028,Z495,Z495⟩,(R Z1529 u96 96),Z2342,Z3331⟩,⟨⟨(R u7 Z695 7),Z4114,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1763,Z2483,Z3652⟩,⟨Z952,(R u70 Z1951 70),Z2678,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1071 6),(R u71 Z2003 71),Z2767⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R u28 Z1376 28) 32),Z2255,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,(R u32 Z1590 32),Z2380,Z3412⟩,⟨⟨(R u32 Z755 32),Z4136,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1820 u44 44),Z2586,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1124 7),Z2060,Z2800⟩,⟨⟨Z421,Z3997,Z421,Z421⟩,(R u32 (R u28 Z1393 28) 32),Z2271,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z607,Z4070,Z607,Z607⟩,Z1701,Z2410,Z3495⟩,⟨⟨(R u65 Z824 65),Z4155,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1850,(R (R Z2641 u113 113) u123 123),Z3761⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3934,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1170,(R Z2142 u58 58),Z2844⟩,⟨⟨Z460,(R Z4015 u84 84),Z460,Z460⟩,Z1488,Z2329,Z3307⟩,⟨⟨(R u70 Z664 70),Z4088,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1736,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨Z905,(R u6 Z1921 6),Z2659,Z3818⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3957,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1294 u58 58),(R (R Z2195 u44 44) u59 59),Z2902⟩,⟨⟨Z506,(R Z4033 u84 84),Z506,Z506⟩,(R u32 Z1535 32),Z2348,Z3339⟩,⟨⟨(R u7 Z703 7),(R Z4118 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1774,Z2487,Z3658⟩,⟨Z1006,(R u7 Z1967 7),Z2685,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),Z2016,(R Z2776 u53 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 (R u28 Z1381 28) 32),Z2259,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z577 u92 92),Z4056,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1640,(R u63 Z2385 63),Z3422⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,(R Z1824 u44 44),(R (R Z2592 u113 113) u122 122),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),(R u57 Z2072 57),Z2806⟩,⟨⟨Z434,Z4001,Z434,Z434⟩,Z1431,Z2276,(R u125 Z3187 125)⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1710,Z2419,Z3517⟩,⟨⟨Z849,(R Z4160 u53 53),Z849,Z849⟩,(R (R Z1876 u5 5) u53 53),Z2647,Z3775⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1214 u84 84) u96 96),Z2158,(R Z2856 u127 127)⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,(R u32 Z1496 32),Z2333,Z3317⟩,⟨⟨(R u70 Z673 70),Z4105,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1744,Z2468,Z3632⟩,⟨Z935,(R u70 Z1935 70),Z2663,Z3826⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3963,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2205,Z2907⟩,⟨⟨Z513,(R Z4038 u84 84),Z513,Z513⟩,(R u63 (R u32 Z1544 32) 63),Z2358,Z3373⟩,⟨⟨(R u71 Z720 71),Z4123,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1780,(R u57 Z2502 57),Z3665⟩,⟨Z1037,(R u7 Z1974 7),(R Z2695 u84 84),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),Z2025,Z2784⟩,⟨⟨(R u1 Z379 1),Z3987,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 Z1385 28),Z2263,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z584,Z4060,Z584,Z584⟩,(R u1 Z1656 1),(R u63 Z2392 63),Z3443⟩,⟨⟨(R Z791 u96 96),Z4145,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1835,(R Z2615 u59 59),Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u57 Z2080 57),(R u63 Z2823 63)⟩,⟨⟨Z443,(R Z4005 u53 53),Z443,Z443⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1720,(R Z2432 u127 127),Z3566⟩,⟨Z868,(R Z1900 u69 69),Z2651,Z3782⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3946 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1225 57),(R (R Z2167 u105 105) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z481,Z4024,Z481,Z481⟩,Z1513,Z2337,Z3321⟩,⟨⟨Z686,Z4109,Z686,Z686⟩,Z1751,Z2473,Z3642⟩,⟨(R Z945 u84 84),(R u70 Z1944 70),Z2667,Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3968,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1333,(R (R Z2220 u105 105) u123 123),Z2911⟩,⟨⟨Z522,(R Z4042 u84 84),Z522,Z522⟩,Z1571,Z2362,Z3380⟩,⟨⟨(R u71 Z729 71),(R Z4127 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1789,Z2547,Z3692⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),(R Z2699 u84 84),Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
