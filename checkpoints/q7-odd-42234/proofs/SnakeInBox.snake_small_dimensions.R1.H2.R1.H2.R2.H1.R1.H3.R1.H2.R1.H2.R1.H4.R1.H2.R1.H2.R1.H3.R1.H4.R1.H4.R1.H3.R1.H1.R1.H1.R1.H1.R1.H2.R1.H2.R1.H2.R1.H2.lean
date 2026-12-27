import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2464015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464107210014928) (lf 155653) (lf 155653)) (node (lf 3615787041520735256611) (lf 98966247473176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 51682885648406)) (node (node (lf 385041) (lf 3326229) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 116561655005256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 123710025195727)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 44535120453701) (lf 8121098345)) (node (node (lf 12684861595) (lf 10201653272) (lf 12684861595) (lf 12684861595)) (lf 1368215) (lf 7449731147) (lf 132507057873125))) (node (node (node (lf 873787397950718084) (lf 17249050861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 105564391079976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472877) (lf 51683154083866)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 14228062292) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 15101272225)) (node (node (lf 31337759301641) (lf 3342703) (lf 31337759301641) (lf 31337759301641)) (lf 106114751783085) (lf 8560226109437932765320) (lf 108807751488355205353373736)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 53331750412365) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 141304157569216) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 12080300084) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 16980336845)) (node (node (lf 5570224147) (lf 3227955) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 59930162520101)) (node (node (lf 7969822190145161576584) (lf 12080685108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 129207314784459) (lf 495455339820105802)) (node (node (lf 53328528793629) (lf 10201735192) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115739) (lf 123709085556937) (lf 69826438324303))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (node (lf 2066251531580122365960) (lf 128655343566906) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356228129) (lf 53332690034719)) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 15704506474) (lf 7449485359) (lf 7449485359)) (lf 8412670172896167501956) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 15301910628) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 13758980293) (lf 68726792478821)) (node (node (lf 106113677893785) (lf 14630920282) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 102157552558725185994768402) (lf 62129722499121)))) (node (node (node (node (lf 548883) (lf 9445818464106941382832) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 116558433779736) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 123709622493385)) (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (node (lf 25841543503907) (lf 125357748158536) (lf 25841543503907) (lf 25841543503907)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 10256524826167014998022) (lf 3277151) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416622121) (lf 468418346611163204) (lf 8121032745)) (node (node (lf 1319069) (lf 12080701492) (lf 1319069) (lf 1319069)) (lf 35737953542169) (lf 14027448523) (lf 139104127639781))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 119858042454056) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 14967070923)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 15033172054) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 9445746397715736690848)) (node (node (lf 252219172996694024) (lf 57349) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607919) (lf 1663051) (lf 132506789159081)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 12416524441) (lf 53331750395977) (lf 7584211051))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 11732696719070832476190) (lf 15101239453)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 131956428636256) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 12885991488) (lf 50031738724379) (lf 50031738724379)) (lf 31339638579237) (lf 129207314768067) (lf 495454789460115498)) (node (node (lf 35736342732825) (lf 12080783412) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205571098) (lf 8265082710607389065360) (lf 110621361578709332567638062))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 12483280954) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533920) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 16912449656) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 6644359207)) (node (node (lf 837756402579759250) (lf 16107217008) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 1712333) (lf 68726792478765)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311931) (lf 5704925204) (lf 508967238012370992)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 125354526933016) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 123159866671304)) (node (node (lf 1695889) (lf 3277083) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 138551887888456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 53332622835744)) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (lf 62125695672361) (lf 119310502125765) (lf 62129454227497)) (node (node (lf 1302559) (lf 12886007872) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 13893198023) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 69826371108926) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 122060489179290)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 983126) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 6778806307)) (node (node (lf 88520954929289) (lf 1187845) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607913) (lf 12175256455500821782594) (lf 131957033337000)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 101553310987325458780586000) (lf 8523751535))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 12080627764) (lf 1384489) (lf 1384489)) (lf 12953575599) (lf 16980287645)) (node (node (lf 46730922074131) (lf 3277117) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 486444291670442020)) (node (node (lf 10404224882845128286226) (lf 14228168788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 12886089792) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559963) (lf 6107603027) (lf 131957436268718))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 119859653066816) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 5839052867) (lf 57181181886502)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 846777897163456660) (lf 1941709) (lf 68727060930637)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14564368581) (lf 132507192074417)))) (node (node (node (node (lf 1597575) (lf 8389492796) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 138548666662936) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 1794139)) (node (node (lf 1433759) (lf 3293473) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 15101321425)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 128107668906181) (lf 66528037642313)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 16040714439) (lf 139104396091597))) (node (node (node (lf 188423) (lf 141304224686273) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 15101288605)) (node (node (lf 3422724115) (lf 3244337) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 125358956118106) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 7181459523)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497287824) (lf 113813212455107) (lf 59930565173323)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 123709085573325) (lf 69826572574767))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 12482953274) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299262110) (lf 1826911)) (node (node (lf 46731190542357) (lf 3244351) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 15301853284) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986916) (lf 7315529805) (lf 62129722712165)) (node (node (lf 106113677910173) (lf 14228267092) (lf 106113677910173) (lf 106113677910173)) (lf 104466222637210) (lf 5839151171) (lf 62129856946257))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 131954281152576) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 69825364418591)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 109964519030918) (lf 7584161893)) (node (node (lf 4093878293) (lf 1187847) (lf 4093878293) (lf 4093878293)) (lf 1515671) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 52232641470535) (lf 141303419314385))))) (node (node (node (node (node (lf 286725) (lf 9445818464107210014896) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 47834259308566)) (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 13422477384) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3277139) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 40136939708425) (lf 7584161865)) (node (node (lf 1286299) (lf 11274616839) (lf 1286299) (lf 1286299)) (lf 104465954029718) (lf 6375989319) (lf 139104396091627))) (node (node (node (lf 1089541) (lf 17249050813) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 51683154018330)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 17248821457)) (node (node (lf 18143619751945) (lf 3252619) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849709) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 53331750412361) (lf 9298240007368015970476))) (node (node (node (lf 1368199) (lf 141304157438144) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 119858847760436) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 16980336797)) (node (node (lf 3422773267) (lf 3277107) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 14630764634) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 55531981545509)) (node (node (lf 7969822190145161560200) (lf 12482723845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 120410416439491) (lf 495455339820105770)) (node (node (lf 35736342749209) (lf 11274616849) (lf 35736342749209) (lf 35736342749209)) (lf 34638576050203) (lf 132505178579145) (lf 69826438324271))) (node (node (node (lf 368669) (lf 3195149) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 131953878499386) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356162593) (lf 53332690001999)) (node (node (lf 83418980840616371454885892) (lf 3195205) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 16107110512) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 15704342533) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 1679563) (lf 59930565189709)) (node (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 1744981) (lf 508967238281003088)))) (node (node (node (node (lf 548899) (lf 9445818463007429755056) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 10201251864) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 123709622493337)) (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933327044768) (lf 53332689952801)) (node (node (lf 10256777031044682629126) (lf 3318163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 62125695688745) (lf 468414498119122952) (lf 7047028777)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 66524816023605) (lf 14027448519) (lf 130307900350669))) (node (node (node (lf 565253) (lf 8523726942) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 123156577386536) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 14967070875)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 15301640278) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 827491)) (node (node (lf 252219172996677640) (lf 1105925) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751766697) (lf 58829979623499) (lf 131957033566408)) (node (node (lf 10805829783) (lf 15704342535) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 62127843418185) (lf 69826572574827))) (node (node (node (lf 79790579942186610048679940) (lf 3195139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 131953475846196) (lf 11342766243) (lf 11342766243)) (lf 12953575611) (lf 16980385997)) (node (node (lf 84672462880915) (lf 3277113) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 15033368672) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 486445941139456068)) (node (node (lf 50029859659795) (lf 13422362629) (lf 50029859659795) (lf 50029859659795)) (lf 31339638579221) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 53328528777241) (lf 12482723857) (lf 53328528777241) (lf 53328528777241)) (lf 270248416591036442) (lf 8855446076609906966672) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 109964048269376) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 69825498701855)) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 1032312) (lf 7449468967) (lf 7449468967)) (lf 5302198343) (lf 7449665575)) (node (node (lf 981871590655615122) (lf 983045) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 15906513101) (lf 68727060930661)) (node (node (lf 8264866511433774596240) (lf 15704342545) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 46734747664404) (lf 508966138500743216)))) (node (node (node (node (lf 1597573) (lf 6577340466) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 128653061865496) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 123159866671256)) (node (node (lf 1302663) (lf 3178785) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 13422805064) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 53332622835744)) (node (node (lf 10671546515) (lf 3195245) (lf 10671546515) (lf 10671546515)) (lf 62126769446957) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 14966972619) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 69826371108926) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 11275272232) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 15101288661)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 16912449622) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 876643)) (node (node (lf 119307817394327) (lf 1089553) (lf 119307817394327) (lf 119307817394327)) (lf 7084346957107568115856) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 12819095707) (lf 983047) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 101553901283135817486237712) (lf 7584211023))) (node (node (node (lf 6198790635083801870468) (lf 3260675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 105565599039546) (lf 26940786663461) (lf 26940786663461)) (lf 12953575583) (lf 1008926177527169180)) (node (node (lf 46731190509587) (lf 3309885) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 131956697071716) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 10404368998033204142098) (lf 704517) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 5167996997) (lf 129758144315562)) (node (node (lf 87046200935750735069642768) (lf 13422362641) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399583387) (lf 5704933443) (lf 131957436039342))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 97318121808009) (lf 123158187999296) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744829) (lf 69825364451407)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 5839118407) (lf 60480119423014)) (node (node (lf 4093878299) (lf 1032197) (lf 4093878299) (lf 4093878299)) (lf 12819308695) (lf 1695823) (lf 68727060930605)) (node (node (lf 2885984291) (lf 983057) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 14564368533) (lf 141303419347177)))) (node (node (node (node (lf 1335443) (lf 1024060) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 10201579544) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 52232909905995)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 5570617411) (lf 17248821471)) (node (node (lf 13745439023113) (lf 3162479) (lf 13745439023113) (lf 13745439023113)) (lf 91882494649641645491191824) (lf 128106595131529) (lf 66528037642281)) (node (node (lf 2080595991) (lf 704519) (lf 2080595991) (lf 2080595991)) (lf 11511056563710483300376) (lf 16040845519) (lf 139104396091565))) (node (node (node (lf 319495) (lf 141304224555201) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 14698586317)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 7181459491)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 129206509478091) (lf 59930565173291)) (node (node (lf 14966841503) (lf 1032199) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 123709085573321) (lf 8523735147))) (node (node (node (lf 368657) (lf 3178761) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 119859250413626) (lf 31338833174537) (lf 31338833174537)) (lf 1581121) (lf 53332690034775)) (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 102814874558611) (lf 15033171973) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986900) (lf 7315497029) (lf 68727060930667)) (node (node (lf 106113677910169) (lf 704529) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 5839151123) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12885884992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 113263121064070) (lf 8121032805)) (node (node (lf 270233571774644244) (lf 1105937) (lf 270233571774644244) (lf 270233571774644244)) (lf 12819161239) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 3422871587) (lf 1032209) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 52232641470487) (lf 141303419314353))))) (node (node (node (node (node (lf 286727) (lf 8892402629997261095088) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 51682885550102)) (node (node (lf 385031) (lf 3211543) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 119860189937736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 123160269275294)) (node (node (lf 47830836387863) (lf 3162463) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 44535120453641) (lf 7584161833)) (node (node (lf 10805813397) (lf 11275395112) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 7449731143) (lf 132507057873101))) (node (node (node (lf 73733) (lf 16980484285) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 50033282596890)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 14228111444) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 15101206689)) (node (node (lf 252219172996694036) (lf 3187075) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751783081) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 12953526441) (lf 62127843434569) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 141303352131776) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 123157382692916) (lf 3154436131) (lf 3154436131)) (lf 11732417495893935505438) (lf 15101239501)) (node (node (lf 10134659219) (lf 3309875) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 59930430971973)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 11289668610479358230546) (lf 129206509461699) (lf 495455339819909162)) (node (node (lf 53328528793625) (lf 11275477032) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205636650) (lf 132506252353741) (lf 8523735119))) (node (node (node (lf 630813) (lf 3244301) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 12483231802) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738221944865) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 7449944135)) (node (node (lf 120409073901723) (lf 15704563818) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 15906480331) (lf 59930565189677)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026797) (lf 46734814781461) (lf 508967238281003056)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 119856968712216) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 119311307448473)) (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 6510329936)) (node (node (lf 87421443301523) (lf 3342687) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 468418346611163144) (lf 66528037642341)) (node (node (lf 1286293) (lf 12483354682) (lf 1286293) (lf 1286293)) (lf 31339638497305) (lf 14966989007) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 8523726910) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 125355600674856) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 14698504347)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 15704342614) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 7181475939)) (node (node (lf 88520954929301) (lf 1089543) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 58829979639883) (lf 131957033566376)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 62128917192781) (lf 62129856929871))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745435815) (lf 12080578612) (lf 11745435815) (lf 11745435815)) (lf 106115691405487) (lf 16980385949)) (node (node (lf 1220629) (lf 3309881) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 486445941139456036)) (node (node (lf 50031738740763) (lf 13422862408) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 53330676293661) (lf 12483436602) (lf 53330676293661) (lf 53330676293661)) (lf 279255615845777434) (lf 8855446076609772716176) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (lf 292766964886405152) (lf 52232909938767)) (node (node (lf 117108525670547) (lf 3227975) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 16912466044) (lf 7449600047) (lf 7449600047)) (lf 5839069255) (lf 60480119652422)) (node (node (lf 1286173) (lf 1089656) (lf 1286173) (lf 1286173)) (lf 101167217803412) (lf 1679557) (lf 62129722662989)) (node (node (lf 8265006124671624773776) (lf 15704662122) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 46734747664404) (lf 132507192107185)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 119311240331416)) (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 14227783764) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 6510215200)) (node (node (lf 711652314142883974) (lf 3244397) (lf 711652314142883974) (lf 711652314142883974)) (lf 62126769446953) (lf 128107668906183) (lf 66527500738601)) (node (node (lf 2214846487) (lf 13422878792) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 16040714443) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 69826371108926) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 15101288653)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 1032278) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 811075)) (node (node (lf 119307817394325) (lf 1187973) (lf 119307817394325) (lf 119307817394325)) (lf 8855234388183685070992) (lf 12175328519692063703115) (lf 61030211084363)) (node (node (lf 14966579355) (lf 1106040) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 101553901350691461298487312) (lf 7584210991))) (node (node (node (lf 7379382255801213173892) (lf 3293443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 109963645616186) (lf 31338833174565) (lf 31338833174565)) (lf 12819325103) (lf 1135026967093543068)) (node (node (lf 46732801122323) (lf 3162431) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 15301804132) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 10404369013426366930962) (lf 1089622) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538930286613) (lf 7315497035) (lf 130857655943338)) (node (node (lf 87046201075363972919820304) (lf 13422960712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105015911211163) (lf 5704933395) (lf 131407344681134))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 125357211287616) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 69825364451359)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 98530627489893313900199942) (lf 60479716769830)) (node (node (lf 2214830101) (lf 1089662) (lf 2214830101) (lf 2214830101)) (lf 1564857) (lf 5436465227) (lf 68726792429645)) (node (node (lf 3422855203) (lf 1187960) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 14295802005) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 8389492796) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138589) (lf 52232909905947)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 15101321377)) (node (node (lf 31337759301653) (lf 3285391) (lf 31337759301653) (lf 31337759301653)) (lf 91882494649641645356941328) (lf 8560262142083443769540) (lf 62129453998121)) (node (node (lf 4228112411) (lf 1106006) (lf 4228112411) (lf 4228112411)) (lf 11511308769138242289688) (lf 8781650092566125297862) (lf 139104127590605))) (node (node (node (lf 581639) (lf 141303419248833) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 16980336853)) (node (node (lf 1812127763) (lf 3162419) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 1876069)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187619) (lf 120410282221763) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 1106046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 132505178595529) (lf 7449960527))) (node (node (node (lf 630801) (lf 3211529) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260913) (lf 53332690034767)) (node (node (lf 46732801187861) (lf 3309887) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 15704457322) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 120407060603027) (lf 15033475168) (lf 120407060603027) (lf 120407060603027)) (lf 252230719546621972) (lf 486432745389113412) (lf 62129722712141)) (node (node (lf 123705863954585) (lf 1187926) (lf 123705863954585) (lf 123705863954585)) (lf 103366643761306) (lf 6107586627) (lf 62129856716849))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 138551351017536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 105785658228184424664121374)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 113263053914246) (lf 7047258185)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 1564839) (lf 5302214727) (lf 110016824868412175078228012)) (node (node (lf 6644097059) (lf 1187966) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 52232641372183) (lf 132506789224625))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 109961363914776) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 423386199232135190)) (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 122610177917086)) (node (node (lf 47830836371475) (lf 3211615) (lf 47830836371475) (lf 47830836371475)) (lf 1450033) (lf 44535120437257) (lf 8121032777)) (node (node (lf 12684894365) (lf 12080021511) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 7449862223) (lf 132507057873069))) (node (node (node (lf 172037) (lf 140754468831420) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 11274993704) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 423388398255423514)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 14630469718) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 17248821409)) (node (node (lf 252215324504653832) (lf 3219847) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030849705) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 3468267126628559306774) (lf 15301640199) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953526425) (lf 62128917192783) (lf 1957999))) (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (node (lf 10846892702916925472774) (lf 125356405981236) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11732696719620923932702) (lf 16980386005)) (node (node (lf 10403094675) (lf 3178809) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 59930430971941)) (node (node (lf 32437673631771) (lf 12885426181) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 129207314800843) (lf 486447590205374506)) (node (node (lf 53330676293663) (lf 12080021521) (lf 53330676293663) (lf 53330676293663)) (lf 279256166205636634) (lf 132506252353737) (lf 8523735087))) (node (node (node (lf 630829) (lf 3260685) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 138550948364346) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533936) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3342661) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 16107159664) (lf 7449468971) (lf 7449468971)) (lf 4899528771) (lf 7449894983)) (node (node (lf 120409073868947) (lf 16107044869) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 14027432133) (lf 68726792478797)) (node (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026781) (lf 5704925252) (lf 508967238280806448)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 123155503644696) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 123709622395033)) (node (node (lf 1433745) (lf 3244315) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 13422755912) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 6510329888)) (node (node (lf 10268893331) (lf 3260777) (lf 10268893331) (lf 10268893331)) (lf 35737416605737) (lf 468418346611146760) (lf 62129454227529)) (node (node (lf 1548445) (lf 12885426183) (lf 1548445) (lf 1548445)) (lf 66524279119913) (lf 16040730831) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 8523595838) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 128654135607336) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 16107044950) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 6778806339)) (node (node (lf 119307280507029) (lf 139269) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607917) (lf 58829979607107) (lf 128108407095464)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 62128917192777) (lf 62129856929839))) (node (node (node (lf 79791760605864921497911300) (lf 3227907) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 138550545711156) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 16980287693)) (node (node (lf 29138736029715) (lf 3178813) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 15033417824) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 468429893160960036)) (node (node (lf 50031738707987) (lf 14227767301) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 1679437) (lf 130857723322538)) (node (node (lf 53330676293657) (lf 12885426193) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559979) (lf 5839167571) (lf 131957436268750))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 12885606464) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 69825364451415)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (lf 4058562945784431853606) (lf 47834057990211) (lf 60480119652390)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 103366241058964) (lf 15906480325) (lf 62129722662957)) (node (node (lf 1335331) (lf 16107044881) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 5704810516) (lf 141303419363561)))) (node (node (node (node (lf 1335431) (lf 1024108) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 10201530392) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 123159866572952)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (node (lf 10994736881380184383522) (lf 119860995244116) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 6644342851) (lf 15101321433)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 14966972615) (lf 132507057823917))) (node (node (node (lf 73735) (lf 141304224686305) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 11275321384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244527) (lf 16980386011)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 123159932829786) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 811043)) (node (node (lf 119309428007061) (lf 10200743941) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827497320592) (lf 12175328519692063694914) (lf 61030211084331)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 34638710399027) (lf 114912858317001) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 3326211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (lf 12819325087) (lf 1135030265628426396)) (node (node (lf 29139004497941) (lf 3211583) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 87421711769747) (lf 14630469637) (lf 87421711769747) (lf 87421711769747)) (lf 33538661720085) (lf 5436448837) (lf 1941613)) (node (node (lf 88521357631641) (lf 14227767313) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637226) (lf 6107619411) (lf 1974385))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 128655746220096) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 117110136348821) (lf 3293515) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 113812943986883) (lf 1908841)) (node (node (lf 4093911069) (lf 139271) (lf 4093911069) (lf 4093911069)) (lf 1515687) (lf 5436465223) (lf 68726792429613)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 118761551593620) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 8389492796) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472885) (lf 51683154083914)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 17248821465)) (node (node (lf 18143619768329) (lf 3309935) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 12953526453) (lf 1712209) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 141304157569248) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 14698586269)) (node (node (lf 3422740499) (lf 3195187) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 14630715482) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 59930162520133)) (node (node (lf 7969822186296669536392) (lf 12080021509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187603) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 132506252353743) (lf 7449960495))) (node (node (node (lf 237573) (lf 3227913) (lf 237573) (lf 237573)) (node (lf 57727649128485) (lf 125356808634426) (lf 57727649128485) (lf 57727649128485)) (lf 35738356260897) (lf 69825498701915)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 15301640197) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524872212) (lf 14027432139) (lf 62129722712109)) (node (node (lf 123708011454623) (lf 14630469649) (lf 123708011454623) (lf 123708011454623)) (lf 104466155389082) (lf 6107586579) (lf 62129722695761))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 12885934144) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 105785658223678075989245982)) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 1646665) (lf 7047258153)) (node (node (lf 10537361557) (lf 10200743943) (lf 10537361557) (lf 10537361557)) (lf 1564823) (lf 6375989323) (lf 110016824881924623227781164)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 51682885648454) (lf 141303419117745))))))
set_option maxRecDepth 524288 in
private def p2464015 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x316e1cf848c98b312ec3654c578bb2212262ac3431025314e3b0881698a303342f74c4f8ba617545894c4d8d5a1d8c25f86ca989712f42f74c49819a0db2623c7611031311635687590e1a1b2a621c1c901ae0492593c00d114a212e493884a909b213425b8b2698830734591cb23011530fe15e82b708d9229e2d787e290a3022c4388851114e091a61ec7490e8615542984c3b81ae0d6a5cac0db172930e61c58c3786760f8c1ac486190c201a261ac75b102d30ce2e78c3181b617a2617c713184530b619f8848963310d41eb484990922c62615c43507c21222614c4ed0bfd309e1fc881a984b036c1ad4c23897a1b2a145c28b051e188430f8149029e14bc2958b12906310ec41848f1924a23c2216c4a70ac2137a215c42d00ee10aa610c839183e193c5bf4c1f904e19445db4bd38b8a2f4a5bfc42316fd30762b585670db5306e3258b8f104e19345bf4c198ac6152a3d2c57100fa19343d24c178ada136a60ac56d09bd304e6058c118f3e2c92607c6e112c13036605879b1649302e4138421164930261c68c07809204aa592c643164930161d881e70281300e30786a89803107c1b54bff8cb220ba5f1c189176d2e1e198848497031d5c36d4b798cb61a3a59bc9630ec2257a57bc2d100f924a63d888328deb2fb44a7405f92d6254c02f839907220e5c49d893f128e0e1457b83e116f1017e5c3893f12a6041459b897300be24bc0148027004a0d745c6812b101e24a40ea8893109221b446a8b81088a0ba417686f50bfa20aa494c92f125219945d6882b17c21f1c5ecc08b088a2f2e439891d11b52e1e4a98105166e251c1cf897312d604040138025173604ac4a78bcb16ea257c5ff8967170e20e441e8be2970f06fc4a3839f00be24bc5c381d5112621244368b81086a2f64245833112752e1e1cf8bad086a0e0c11f8b8697ff04043d88b7b105610d42fe838317eb08fc3794be392e625ac4ad883f0cca2eb441584350f762f644b18bf312752cde4b98029004e00945f1893f06ba0d7c5c6812b101e0f8422f83f91286073c416896f12b61ec459b883712cd2f8e4b9896b004e00945cd812b129e073c4ad8bcb17c6191c4b74be3903600a4012845f08ca2fd45f14bfd84661c9436e4bfb8f3610944134bf98d661c045fbc4ed0dd92fd64168b750f621eec4af896712c62fce11987250f021b725dcc57917712fc61d58ba0970b0eac5c24905924a24125f7c32509052fb601580270bdd2fae204836896f30da45bc823317d32dd44af4877921a2166045885910ed2cde498802b0052008c59b882703061d5c2b8807d0da21e7c4af4be78bae196c3104be582ce18c25f1c26912752f863e2882a97bf1e5403e4af7870a2bdc49880231736253c5ba895f04660da420d841d00fa107c26c896f17bb1b8c5edc75710312bde3838b9b12962bdc4a74bd9805200941cf8383047e1c241324bd789ae1b6a5eac79910152f4e3ca880a97a31e4c4134bcf87c22f3622583d8976f1e645db4bcb8e0e2bdc4a54bc98f622f1e35586ec978b13b45e1c6ab0de12f065cd894e971b00a40138b8c96f31bec5bc4bbf85fe027a5dec4e30dd92eee3348693177315ec4154bb78f3601f257bc6f70df61c244af8af712752ed63dd86f4911724944454bb3905e161c4164bb18116054c4378baf924e22325d6c665105d2eae2688b8b8a7212aa5c3c39f091625cc5c38665127620ac1988b8a975319945d3c7b110552e962ff858510552e8e3db882a97430cc42454b9f882a0f625cec3f906bd2e6e015802717292cde4988023166d2e6635986ee972f136403e4b958b9e17aa5c9c3e910352e4620783d8971f1e7c03e4b7996f2257a5b0c02b004e2d825c6c33b06b92e2e3d889669713197c4174b878e1200a40128264970324bc494882f105a161c5c04b85866212325c1c3e307892e063e3808a96ff108403e4b7d8052009c1ae4b7b8f6220b25bac6ab16e92de6119836896ef132c0104b75805600a43674b7389d61bb25b8c6ab0d9d2cde1ee88270c9a15c459b4b6f9246229a5b6c72309ae149a5b5c789104d2da627985ff16cf161c37648ed924623b25b2c7bb10592d8e2eb866d09e617fa5b0c5d10bd52d7e20f882696bb13cc35987bd0dd92d6e44888b1923a22c25acc33b07de0d625abc56d00f92d5625e86ce96a71aac3664b518ee21dcc0344b4f883601f25a6c5d110252d2e16d82909693124c2a98531098623c449288e0968f1b8436e856f0f2e01f25a2c6e10dba15bc26d4b3d8b322cf25a1c6ad0eb21d0a5a0c20b06dd2cfe35687610e812cf6181809e96771524153802096731ab43a44b37859201f2580cb0100192cd61ea8630966703342f44b3184161b8a597c18f07b12cb625b86ca965712f42f34b298ae21d32593c84b00192c46006821b16212c96320807c8acb1d3c3aa82d50aca01f2591c86f164301a458fc84d10c52c763d486ee9637212406a8b19908e003258bc5490ea52c5606e8b13801a2c460348847124a2182587c70d0d992c36436892511f52c2e16483d68f1f1e443c7807c961310241ec4b078ed62c161fc8818960713dc2a184aa9603022c425892710dd2bfe437808a95fb129c3a64afb8752050257cc0f50bed2bde26b8af584661b82579c70114952bc63808a9e95df2bbc56a86f915c52bbe37d870115a5) (ReplayFast.packedGroup 6 0x7ac0be83d896ef0e0408083a5154a2a544cc89510f622f2454d882b0cb219943378a99152e20ec5518d6309c613b45408b771aee35e659d8d789aef26644ec8d771af330d454e4b778c1e2dda6bbc11501920f7c31882a50a8e027a5bbc727021e01441408523044e2dda6b1cd630dd92f2655287b1074a2a54355882b0cca2a6441d8bc9154617e43b588130d9a2064105834d17d628fa6bac4ad1ae7167c28f4d718fca082c183827a9adf0f8440c4d6d8ed620626b5c409081a03f26b4c6ab0d662a6c54e84cb1acf15142554d658bae2a5a6b1c80d0c05358641e85c71011357e4ec89510916120c41c83e1081a102c551881900fa1d5c2e188049aaf27644a886651aae2a646aec1e5107a171c6adcbdf101535661d28d589677059408983df167618c26acc23317d5355e4ec89510cca19bc54c8a97107a121c206840b0c6a01f26aac9d912a21bdc57886fb0e121c1c54d8a2515020cc4241840d08162f7c6a9c07d1aa3135436d4d4f847e04041c14d4d8916120c41c83e110362a8a0c0c3df07ae06042b24bdf8f2e2f7a6a5c317011621b445a48e9924a23a26a4c6ab0f621bba6a3c711190d351603c80770f41350e27686049a83206c69fc1770d1d34f633c882e9a7728ac5648acf14ba0c5421d84669a73115c59e4d3785fa0aaa69ac6510c9e01f2699c64b0c9a01f2698c65f192134be2bb85fe9a5b01e403d84289a5716bc3d487030eb61f8a694c6fb0de1349e1b68369031603ea692c6b31025348e53083e914ed2d165a28d2180661b8268fc6ab1845347611386dc977f010c5df4d1b805e00cc2fb4d198ba22caa436c92510d93456253854c9237249448d428993ba21bc31e89d90b9e18dc4f289f513d225e405086fb0d5634543098117051217a43768b690de2180c2ff82eb016a199c431c08b021221cc48e888885132774437863713ca18f44ec85cf1a2a184c30884e31a3227444f485e7097e02ac05884ad0a4217a44fe80cd13d213c42798117015a02ac33286010d1a1a3c08080b5038e073409c828907521cb2144c4ff0d5625e405089310fae1ca42d989c511f623f44928927108e21b4431887b001a022c03480df0482084c19e828904013466437863d13ba18dc4f28d150c2627642e780ad015627f43328601020217a406683a70271345e19d83589a2b27644fe85cf0cca17fc66e8ccc9a272794688cc6713b9343e3d38c669a1b08fc3784d0b862a1faa666c0b10156138c2768ccc9a131be43654d07985620b2682c0db0bdd33ce1d8848299e310d44164ced8f5227b2645c1cf0d2921be34b80b1015a01ac03789e110de322c329865519e21aa2645c9e11916191c4f28cf319da27c2681c0b1015625f404885250a4e132427e4cf39916191c4f289e119e627744fe865b1a0620aa679ccf3191533c6411882119e1340e05880af0f4e201c3c187bb13d934062eb8cff8d56204a67ec6f91791322e4f089f913ba27f440b881b0eae0f846454cfb8f621bb267cc04904c933de3d3882c99eb175c6144cf39042208c4f08cf193fa2774645c66f0bae322a64dc5d70cb617fa645cc8b0c4220bc0a284350782326a677c65f194533b64fe8ceb8f62337a674c66f18fd339e63f89f099cb13b42d7850899c719bc2ff4ce18e462f5a66fc65f105521be43789dc99bb12b42f34cdb887620b266ac43516f5330e391880a96a31ab4366487190e2022a437c9e110de19bc4fe488d89da180a437ccd513c2175c34f8979014224c44fe861f0c4220ac41785ff0c020bb42c281a1093202f4045886f124e223443188f319b6276432389f91986205c40d89f102e62d4266dcc650bce05c42a981510a660f0439f881299ab2784035806f13ca194c66a89dd0c1a275466cc5d70cb630a266accd513f9335e39289c499ab27944e089dd0c2e13fc5d6865f10560bb42eb897901421a3c34681c51772022c437886d124e249447988fb0c3e17fc2a884990b6631fc2994cd38bae1802668c5d702021802667c5d70cb61802635c01d02ce31aa666c51f13a9332e080860499930fbc40d4cc78e461aac4f446978d2e024404686850c661a1a662cba713e1330e05880af1056205c3d38757100d33063b58816997f0f842414cbd81ea050a65dc757102d32e63d48cb78d661bb2640c4e3190132c60668cb0996b03bc1b74cb388be1a3a658c4ad0bed32be10c8b52995b32a44034cab84321b3a654c7a71055329e3ab86ca994b036c1ae4ca38b5e1a32650c21906b1327e21a882e993b0e9c0a04c8b8c3e204c41585290e7e1e9c3a689ec8d2f1964048808d13fa1a1434386970c6e18ac64589f913a220bc40d843508760f8464dc3d9139932661f183c6992f138c2ff4c958b9e30a2645cc9713b227746458c95138202bc0568c6501b627241cf848d07c2107c40d89f8992b02b40558c94992f0244046869b0d09325609d8c93819a3192648c1cf0d1d323e1f0881a991b08641af4c8b93b2196408089dd1913173c3004c87862a1f92642c7a71009320e2e785e699031e9c3764c7f8f5620aa63ec6ad0eb21b3263dc4bd0bd531e63898b5498ef12b42f54c758cca31b2639c1c50d2531c62e7881298df197c636c7bb105531ae2a6863098d31eec3764c678cca20aa632c5cf0bd1318e2d787ea98c313b43784c5f881e273262ec7bb0ddd)) (q (ReplayFast.packedGroup 6 0x27a010c9b1004126364ce8020931326640104985932200824c0c9b9004125f64d2802092f726d4010492b937a0082493c9ad004124964ca802092472624010491d93020082489c9a90041243e4c280209217263401049039342008247bc97d004123ce4bd8020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a008246fc92b0041025e04b802080830104010406991be01a2006c8df0019220646f88808117242c04548559216215246ac90b11ed2266485889890cf24744334857923a215a429c91d10a5231648e890e90e7248c439484f9246213a44fc923113d221e491888690fb248c43e485f9246217a45ec9271179230e49389129183249c47948ad924e22b244ec927113921ee493887a90eb249443a48bf924a2352455c9251155228e49288a29107249444145e1920617821a2c8c3068922f645f834490eb22f41a2487391820d12435c8c50689022e43a808a90cf21cc045406990d601a2432c86500d1215e4338068801b215c006485590aa0032429c8530019213e427800c9b9b15c403e4dcb8d5a2d3268fc6fd1a3d2f8e0568be2981b20e46064dc980523722694c6ab1a51310e1c48c4297f31ea45fc4bb58d662ed26a4c6f91a9134e60228d38995f1bfc657431b814e0c6a18cc0a706310c76053831c83a302940e841d5814a07520e9c0a503a5038601380e081c7009c0714317814e0c5a110c02904410876014821c843f00a410f410b8072042a084c0390211091e01d824689eb00f427a44c38056130a5a4c02b1691130601584c0898b00ac26245b1815216c2026c0250099012e012804a8b6b02a42da45b3815216ca027c025009d037e01380de9ac70b146b14c178066305a60ac033182913f602284fc89f3011427c44fb808a13ea02bc03f00ad173605885cc8b9302c42e445cb8162172a07cc02f01f103ee01780fa81fb00bc07e4335815e0cd2199c0af06650ce6057833883d302b40f44053807e014a02ac03f00a92d2e1588b4a83d702b40f54b3d808a2cf208ac0410229136e01984da81ff00bc07f4337815e0cda0f6c0ad03d9093e021824e89bf00cc26f44dd80661372270c03309c108f6018823c847300c411c423b806208ea11bc031046d05f6056817c9ad300bc6b44d158ac23452216c0330859372635586b50d6e211e006821f108e249444d4dc7839e0e242344dc5831e195c03d8432808f112c0234dc380a205026e0c7ab105936fe2a387529b7b07942464dbb8f06209a6dcc5470e9936de401858f101536d602885249b67151c2ce4d4b8cd6352a6d8c051028536be11882849b5b369c54c4dab91e214c26d4c3db050e1d0a6d3cc671529369626584aa9b471e2c3a685610db536860da83d89b3f175c54a4be397c6209a6cec7850f0e01f26cdc78f104d366615083d690db21b40454d978ada1b8a6caca9d196f13b465b4d938f0a15043a64d918a1a143c24884c49b1f19ac4174d8d81ae10041ad4d8b8802206a434c069121621a26c4c66f1b0f175c2ff4d85901a1b2a6c1c7570dc536063ad88188ad7200c2b588089aff07942444d7d8d562a6a5e5cbcb0115212e425800c963f0c5c0348b1f116d239649188e49af70a941eb4d7987c20f5a471c92711c535de20788269ae71d6454e4d69818e05fc07e4d63840a08f26aec0510271356e3b58d6e9aaf0b141eb4d5598ce2a626a9c4d50dbd2c362d98b0d0115353615383d6979319644154b7784160d6259dc4cb0db509f62718d72808f27644a883a5152a2a8455280470dee2bc437d87071aaa0cc454d8a811aae09f46ae81bf13b2254454c86930b3e05f41ec840d08fe356a0bec1a902fa07aa13ec33100a207841428bdf0462354a023c3a5008e0e0c11f8aa5152a09f454d8b3b150213b437886f3101a1acc3d387b10bfe2a7454f86650f020cc43928a99107a200a59dc27d15360e940238383049609345528a950e4e2cec3d387b10f762a7c54e83311aae35843c08a99100a167c6a681bf0d252cee1c1823f13322764377882b0de61964332866f09c62a6454b8b3b013e077c0b281bc96771acc54e899912a235a42a38be5004109f61d28047070608fc54a86ab04fa3184540427d8d560e940238383047e2a9454a89d912a235243778a9f0f4e1eec19887291ac22a7454c81810cca0a846a681bf0d26167c404880508fe1e141ec817d00f9011e1d28aa102020e0413e86f715e21bec3838d5506622a6c54081bf050635640288047147e28241c8812884fb0e041d289d912a22ddc13e8b3b153e0cc4392848b090a0a0c0d58187081604c403e8bd303d52cee13e8b7702022a9454a87b116762f245408d5f89da358a59dc7b1152a26644ec8951105619643378a971826357c6bc8aa284fb2ddc1c08101074a2a9454a899913b2254454d8b3b153e0cc424584850356061c204840b00fa09f45408d430cca19bc54c8635152d09f6394828304fa014411e801b02292cee3558aa5152a1ec459d8bc917ee2a0259dc7b1152a26644a8882b0cb219bc54b8d5f03622cec1ef8a9d1ad70a1c5a14d5f933204546bb80c917222a8a5e4cb77074a2a9454a8951021e014441586651532079c30784871ad6050a5bbc38102020e945528a9513b22ddc54f8331107a2a64332882b1a861e9c54087290506357c02881ab08fe) (ReplayFast.packedGroup 6 0xed42508e011c622b045668a4f156628d457685d71c9138c67008e311562255455a8a2712a627744ed899b14820e3c38a821913520cec5378e2d06b220bc4158aad07da0fac22184410d5a1f043668aff0ec62c82718ce011c622944522893f130e271c52185d71c8a337c4098341068617fc300882f0b0a068422083c110e2189c24c884e9c63380419d8e311c962b0c4ab899f13be256451489e1157e08644d4838f0e2a29c47168abb0d9a0d6472ac82f10561f043b187651ca70fb4728c4431c9f11045914e4b867638f62eb88129c6338c470086ad1c7a392c4ac8a2913c22aec71689a914e138f671e8a369c971ab472589c5127a28bc7168e411441392610c89a91c9139364b689f51c5a2b72725c9a904322034724c82f0bfe38dc3004e31867625744f28a2b156e26a42eb8e309c8f0384429887e9c8b27244a086ad149238b4721ca3b1c8310ec5d64e3f829e2c4a71ec9a91c7138ee43e88649c6f0684719803d088220ac2c28867112e188434781491c6d38e64ba89fd15c238b453f4e37877607441c68d169c6b02f43134e33815202943494e3194e638b45638e2f8d5a204a716c6510c9e38363c78b7f104d128625084351c1938ae4f08019002a005c4814e1b8676386a713c4c3001a239a70fc49d0bd2179c06a85010aae387a706ce0d1c4d38a619d88129c4f38044178a689c1b3804706882f154938367008e0d105e2b0a706ce0d105e2b62706ce0d105e2942712c28b0e85388e0ca80bd02de0542710c7651331386e2eb88130bce319430f849701aa154c70d8e1f8986238435b88489c3b110421d8e129c3717fc280868c9c3311044314e1790ae225a708c33b10260d7468b86af0d62037406a83eb10922184707c4bf0bcd38362e88e069c17175c703c33b19fd334e54b865b152925fe2e78cfe8943380470b84a115422b2c5198ad5157e293453289a914f60cec10c89f3136638441c283a7194a285a250ce171c02128452e8a571316272c51c8a5b14b2174466f8c650c42187c300882f0d1a037406a8e0c8943385c7008e0708b612841c283a7105e20ac221844119a60cec5c6897f145628b451289c31306289c51485d71c1d25fe415897f1536275c4cb8a97152a282410c85d70bfe0d744098585019e1abc705497f92fe036c1ae821918ca2aaa4bfc97f137e283c7098a0c9c2f38045758ad912e626ec4fd8a3714d22ad45528ac314a208642eb838f0676179c40984bf096e17a41ac86210d6202dc0b883eb162512862508aa1159628cc4d989f315aa2afc5328a4d1352384453d4e1591260742708c9a9043220bc22184411c220e34709c5d10d1a1a3c5dc8867112e07440b786209c231a3c0df848707c2345a250c4a114ba295c4c589cb14b629642e88cdf0bd2188430f8601105e1a343478175016e38360cd81510aea0bb45d78afe894312847068a2b145a289450e8a2714520cec2eb89831276270c41784430882383e40985e90c42187c35786b10d1a02dc2ba8b009c1b0e3c51f8a451486174466f8621105e05342208cd28943381c417882b08861104669833b171a12845168a251386260c5138a290bae17fc30f8601102616142f385e9092602d4705c6b11601334e51f8a45130e271c5218a410ba217fc2f4868f0c4218042c28175016e046457f887b01bd12864178441088620ac19d8cd3134e279c5628aab1572175c2ff88130c3e161434684a10e7e154457f88c10a65334e19d871504320d641f08487090a06fc1838263047e0e0c0808e0b152e334c54a4e0b8d1e2adc55485d10c01381e7038e099c120e541c58a1c9c1328841c78a3a9c0f20bc21d8a6d144228ec53a8a6f14e2173c19d821906b20eec31049a987c626a2700ce011c062adc702c66f1551380e32f8665154d38065678ab50cb62b0a6ffc29b0ea137f62c685970a4937ee15381809bf325ac56589b313e62b8c50b868f0d1a072c0e28df78b5a169c5914df581ee10741b54df3873201241344df195b21c5451b4def97be01f426c86e29bdb36743a64deb813a164c3aa89a5055137a62cb8593095531763598c5c9bc7378c6f3cae10ec22b626f2cae115ce1ea43a04de395c2377c56c4de18d561d843654ddf8d5a1b2a6b1cd6315b61d845694d21806234826eec59b0fa6376e04c86849bb300c4017836c9baf025c04986849bab1fbc3f9874c9ba706e408a4dd18f522b1a6e7c7110e362b5202bc0ab00ad358e3ad876b15a132860c685f6936b1a5c31d89b498370b0c3a749b1803626c25c8ccc9102e1dac5234b598e9e26f6371899d840a26724dcc21916b126d6314863f134a01f24d8c0ef135b0db41b582d1047126a619d8387194126963a682c90ea926860e7839308d9267616282369333085c5a949959076306a4c8c6fb16e900864b48020931b25544c6498992a226224c2c949130926064b8898092fb25744be497b92da25ea495c9751255249e4b28926924b253449249239282248a48ec9391239244e4b08912921f24f4487490b928a242a481c959120524d62258b9091ef24d447b48f3926623ca01fc02d007d00d6496803491bf008c46f409f8062358a02bc02d00ad014e016805280ab00b402a404d81460132025c0a30095013e051804e809b00dc026404b806e012a027c037009d006600c809e802f005c04f4015802a))) (q (q (ReplayFast.packedGroup 6 0x29c1344efb8cca2ac2776c7b115c51b4677c86d08e2f12f438b85e7101a2d52368c33b0da20d7274bc2e105d6098a368ceed13e626cc4fa896d12d61b4474b4ef98c3200a410c820d042a3afc7798ef51def3b7c7788829088611045f08ed69deb24b44bc8c13134d3bc641786690cd620b475f820d00520cec7784ef39266028460989e69dcb18647724ef19dc63bac2e985e71ddf125c4094eeb90a6213c448887102a63baa776c96d13ea304c56a4e118676270c4e2893b127a260c6098a2d1dda0d7470886d1901a1794368875718153bb64e2893d182628b44c1893b13863b0c1098ec11dbd3bae17383cc9dc3084c75f833b1dc63bac1ab8ee09dd717a42f78e8b097e2182774c86d10c212fc2f74edf9d7e20ac416866b0cd2110476bc86d10e221842598ee3109d3b2e76b8ecb0cca3b7c5374ee78676086438a8e931c213b9675f833b104e0f841e383c517623b8e2ea80d50bd112ce2e984b30bcd3b7e1f18d171dae3b2c335843b105a085476f4ee1878e2ec41e24edf841a0f8c21d833b0c323afc1ad80d5078e0f140a982e7112222c43dd82929dbb179c76ac4ad0dc53b2e19d882f0886110421d89d1139e263c75f868f1db607447658ed49db7224c4368ed997721a3276bc33b0c32270c4c18a2108760f8c416882f0cd619a475f835b078e0f1406a8bb096b7054c5ad82929dab209c1f08c249da71ec453c4ed195a61eac5684ecf94ee1eac53c4ecd8d5a2ab2765c7570c862524592878f176e1e7c53b8a7914ea1ab410c87110d993b2614f874e9d8324f44e28c0d14621eac7604ec787c63b160e384689d870fac49e89c50676086c1598a2d078a304c21d8a209d8338345174ebf86760fb4750c0dd06b539562508ea11caa2bb275ec019002a010a72ace550cca2aca75cc04904cd3a7675386b91d393a9e3a185550e91395651a8ae91caa2b5c3848aa3146a0e3c4178441088620ac74a86191d4e27dc4db833b1d763ae41ac835b041a3af43dd8ebf17c22bfa75fcbaf115a0a4c1e580b702a53af64178441088620ac4fb89b702e205d43dd83cb0d220a4c5dc88ad15fd3ae6417844108860f841f68eb89d771e9c4fc89710f762b7c4ce87550e9e15043c6863f00f93ae6417843510562f8453e896f13ee26dc57f886d1642224c3dd8adf1d6a1b8c3ab87810d1e2b940df85ad09120c1c3f54eb59d6a2a8a75bc78d0dc53ad625684d70d1e2a440e885a91cfb01242874e5595d20e3c4158e9512de27dc4db87151d5e39541f68e7c9d4f0e3c4fb89b7087620b441785870cd63a9a750cea90c7a3a845504eb38eda3ac62d687e29d4b1ab43b187429d0708643558caf0f8e3a0a750ca25071e265c4eb895113b23a843358669164a3a9c53684211826209c54d87570f22086438a8ea49d4f0cec21d83e31d4d339e67389ec9d5f086468b4ead84321b4a755c7b115c93aa631e8aa497630b9c5d84ea786b60f1c2338dc708d202dc0b7830901c221f44384ea596a22a72750c95113b23a8454d8c131d47390c5364ea192a2276410c89a914da303454f871118fa2a74706c6410c8638325e4c7a717913a7e33a86731cee3a7635d884b1d3a2bfa727c5d10bce188430f882f105605342a985811c9d3a762208e9b8f8620b274cc7b115913a5e10c8e109d2b0e3c72fc33b1cbd3a4e1ae8e91901a17943674e8f841a08546274e8d8ba230c2745c5d30baa2122744ce4314753a1e2ef884e9d0b08643558caf17c23a0e3678aff0ab62c82740c1bf0d1d39fe658880d0c4139f610c86ab195e1ec4367855b1c6639ee3bd80691231395610c86ad071e1b3472a8d169cf31c7c5444cb18d9e32c41ae4e778d7217744094e7583a21a52739c33b0d66204c2ef85dd1ce21bbc3df8871109e0a3c10682009ce3090c1208b009cdf07343474e6d865e167c4034e6b90da2382734cc6d158d399e2d4868c9ccb12b437086db05a608da731c7931001398618a84669cbf0fac718c21506b11cfe39f8d349c3b177c2ee814d1601386e56d85af15151cfe3cf882705a20b1c371874f0ea613442ca8c1889433804250873f1c362a8c5608acd149e26dc4fb8ab315da173c70e4e1b8d7a38047188acf12e626ec55a8aa51586386c5284e319c0238c454a89db13362a9c5208aa90ba238762f48621105e036c0a68e1c9cbb31b45244e319c0238c272bc5cf1a4938c67188a45148631bc66f8a490f4e395a718c33b1cba175c7184e5d952e396e2e78e309c2730c47094e578f121d3441385631cad0a2e14583c49cb3175c6924e57831e194a725c8531111390e21d882e8e7f1284700873f1582293c5598aed1c73175c19d8e319c62204a39fc73f14a229145218a411c8627244a08e2d149238e45258e498f56337a71cc9411392308239fce0106761cfc5758ab51586175c40985ff1c7230e410586b315c21e2427686e309ae2a4a722c31518c538e62eb833b10261acc71c473f9c021cfc4ee8955105e20ac21d8a6f1c5a38de3dd8aac8e7f380439f8e319056203437385fe8e7f0cec40985d712b22784417882b087629c471687bb1575128670083b5094238c456b8a4715b21cfc55c4e3586161fa239fcaab0bae0cec56289e7134e2584516895f13d2204c2ff8601105e20ac2c2849d0342110421d887114ea38dc716820d15a2213c39f8e349c63) (ReplayFast.packedGroup 6 0xfac6fb4df9905e10ec2208443071a37e4770caa3129e275c4cb8aa114da3a5441c8a9f18763c6a6fcc38d105e10ec22084431dc22ba453d88391cbe045c6fc4ef1841a0d72770c25f09423c2a3f3c619067619ac3348ef1146a270c49d8983146628941c880db0bde3afc1ad835d095a0f8c1f5820b144220e451887e7105a1eac7708a2f145a3bee3c486e28fcf19a4335844110523d844368df7164222d42ad83170fcd3bc63328ef1152930ee19d83ed18753bc630c825f1df620b40428ae91b8e29ec41c8ae30f72186412f80850cd619a47784e759cea0f12778c9b3071a036c12f8aff12d60cec1ae820d1e0d021606d838d0cd219ac19d8f0b010a3bc41ae4efb8cd619a42208efb1e17036c1c6833b1d2a2e341ae820d1e1600e401b8126800b09840028a351d3a20bc415843b1e07288441c87b1146100161308005116320bc415843b11622a8c53688391e9122c6719882b105e10ec4588edb95d229ec41c8eec9ceb0a1c3a748b1905e10ec2208443071e3a547918b8d1db61a3c34689b7131e074441c8895135e16b459040058cca2a5413088b104be0012458ce7504bf02a40528694800b19947b186690cd60cec78183e3070e119c1e283c706120c3c30c8ee302a6224445888671a2e001401d825f18ba0a4a781c6650c322ac44a9899b1d870e3c7618f029ceb39d43328f6395623c8e1c78ebe9ceb199473a806100ce2ac44cd838f1e4539d621d84410cca19a43358ab312a6266c537883910da2abc6fb88931ce938d63dc8e349ec3110c2208afe9ebf168c274850c9ebb2ee42c2850c9e3b1ddc4cc42619e3a09847adca51138e261c49f8a451eaa3d666a08f57905e1104221881b102e1a3425083f10ab22c8a7aac66514813d4e2af85c89ea3073c2344f4f9392005400c80171245385671984a10d1e21b40ba8e149e9b135c2fb4f4b8312050a7a4c7b1153d3d1e29988f900d225dc006419b833602f40a94f458dee1b827a1c1a1032e04a27a0c1a50cc62bfa79fc6ab0dfe1b3a79ecbaf02a53cee00b890e9e7302dc0704f37802e25ea71dce3b01c13cd62c280c18c0a17fc06081089e6702d42ed86009e632c842508afe8e771cec1494025804e009402f81269e5f135c36f4f23887611042218f229e5b00f401c86049e5708345894f298bb602f43004f239cbe2c8457f86691e453c9e44881529e4b001c00585e09e47225457f8bb903a21a4a790c1970d1d3c7e19d8ebf06b603540a94f1d999209825d2c67717493b662c285fe981719dc5f044a18cd23b62130c4a104c229445278c0b0c7a28fa605cc0b14993c6e6fb868c9e3312fc5914f17976e209a78ac7b114953c4e06c812a982330444134c0b948a28746058f11975a2902787c86d15fe3bfc2f485e7097e12dc43080d310953c3677f85e69817293c4e489410886110421d8a3b1826291c38a8c0a9e1721b457f8f091dfe17a2784c0d901a22184259884a981727244a08c13148e271c4c386191816303470687571496292435687ab188a31343a08c7f096e15fc2988eeb91822bfa426cee510261b3c1a0884c9dcb1ac4357884a9a7719946444261894209845668d3b0c7a2a6276fc7bb158d34ee5158acf1dbe29cc21d838707c63abc56289e313460ed4416882f1dca1e4c69d4ee58b0e0f8c772819908d13b7e4f2895d18262b1410c8c0d181638345648757158e1c445a84e558b0e173c33c88130d621abc77543c395921eac5634261894239541e18a3515da098476f8a189e0f30c477fc5d30baa212a77cc4ad0dc13bde4368871109e12cc4304edf81b60e344b789f7136e0cec30c8ebf1cbe0d741068ef69d97081c1544261946a09841c78ae89c33110c70c42618c3228d457489f7136e098453e843b1d8f3bc461c4261822e25bc4fb89b708b63b0c68b896f13ee397c22d89b7022e3b0c781844108863afc76d866910da218442d8ed7074e10d419d83e11d82204c24281fd060e09842f384b900993b0e72f8ebf041a3bc476f8443088220a476d4ec18b9e2aca1e1ce5507861282277c0dd01aa2184432884910be0904026826487870f0c2774dc787c6371a277ca3709de2baa725c6b315c138462e78ab489df27f44fd89bb12e625d419d8619071e3b9c75f8e5f15b2304c53f83e318720d6c10680d50da213bc7638153078d13be1c7833b13fa25d44fd89bb12e63b9c56c8c1314fe0f8c1ad80db01aa30e41068e5f1d7e10dc21c8ed7156a198c2e786010bfe04242778e4a8da3223c448884f0966215a1e1c6d11c2228cc70483c3105e3a763328a268787110422189c5127a304c51689831276270c19d86431d8230346058a310eae1e3c3868a2f0d5a204c62286cd16861f8c41585e506a63b0c1e1868b02f637da708c6d1071e0e1c53d8efb105627d44b68643181a302c571878f0f562b72368c33b0c323b2c22d8e111df21b445be8ebf1cbe345c1ae83e101aa036c77f8ef31dea3c0c221844107723b6c3348665105221b44308e9d15562dac4b289dd18253b6e76d8f0583a21a3a781c33b06ba036c06a8e5f1d7e2df4416882f0cd619a47818ed710da2bfc42d8893116a21845d781d102a61a541e685a90b5a07e4026831b04c13c0e17082e705d609841e6826302a61c7c4478f0190be013277fc33b16fa1c5477e8ee7006e00ec1324efd8146)) (q (ReplayFast.packedGroup 6 0xcec1ab80d504ca054c0fe8df89f2f036c2f54f9595663a541c7896f13ee26dc344866f15823e54709c66f0cee0cec75f8ee31c253e563198aa29f2720bc21d882b1da620ac41d8eaa9f2308643b6835d0d9a033c7724f8f89da3e36376880d0bfd3e2e3dc882c9f133df47c3cf8310c23e163b888169f070fcc40d4f8191ca21927bfcd411cce21827bec3f11ef71dcc40c4f5b895a320a130c261093a3d6a7bac2e105d6099a7b8c2bf10313d563b488189e230e4c0e7846a84c312745228a4f14a20984788843b147620e45258f55174d3b9e3b787e49dbb1adc12086ee9cff129c2b084dc893b332424e4d9789da142233fc1cf01c112760028a3713f626ec4b98aeb071e1274552867f1dce2b62368c68d03321a5233fc00515da2bac24e82610cfe20e453f86d118712cc66cb8e7e8da32a9410587931c223b7233fc00515da12743688acf146e2bac5528f231d2a0cec130884508b6208451b8ae70e360e3c7b88733166219fc6924b31871e27ec4dd897306ba2cc42f485ef0ab63a3a7b8c6bd146e27ec4b98ae11eea19fc40985e7092e12b4371899d0e9e1e9c5b3886510d2239448b84c30efa229a5b3c5ad0ab61f8a33fc0db13f626ec4b9880d0b9e17442e98f710cfe16bc2d684ee8cff1a540cc81d11126241433f858316cd3dc61068e8f1d1616b44498f709eeb0d742f78ed584163b527b8c6950332074278fc6bb10252cc64fd89bb12e60d742f785e9101a3a3c2a98de48da300145678a3715d62a944fd89bb12e6098459888390f2629fc347868d038e0cec1c783e306b603547918e9518720834368820b1dba30e410683e31e463a541c7833b0ba23a3c78f85a1078e10dc76b4e7f8dc61b743f7872315fa136a723c5d10bcd385e35c884e9663211422d8ae7159e28dc5758aa516623c8c74a89fb12e62ad44418c8896633c8c1c789fb137625cc19d80db1ed60d741f18a7f10722b9c70b8c30893b00145768f71000a2b3c51b8aeb15da0984598883914fe178c4dd8973192218f45618ab507c60e3c19d85d7102630e41ad87e70bfe0834799849d1c8d32c62728f68966300145768f71000a2bac51b838f15ce1c6c57685e3137625cc567833b1eea286c5988ad904323abc1ae83ed0c7a2b0c6518a930c1a39fc658814f0d5e1ac47234f779e66391a598c005146e0e3c5738acf04c220846518a9309ae286c306833b0bee0334598835c9eeb00145678a3715ce2bac1c78e951eee3dd27bcc1c50d1d3dde4b989fb18760cec34685a70b5a01a447c8ab50bae17fc409861f093a1acc2994f7595da3dce31e8ac29ee318f47004f6f85d20b7c1334f6d8bba1ad44094e7f843218f473f8ac29e0b2394260473b9e0a074a0ffc1ff0e75325e2e78c969ed70e346124f698bb217fa6fbc0a91bed3d9e09f8141030a07b279ac5cf0bfd3c0e5d38ae49dc3135c76dc7231d8f1e0436d4ebb90963d82002ccc900093ad6371899d0ea538e606e8c649c2f3a3c2d6868c9b8f2b743568ad491071a3c346819503a216b470b40858876371a002c005010a2b344418e010c7a2b3270ec5ab0eba1f8a70ac049181204a4067810a91073b1c13047e782921882042c261010a20bc415843b0fce3b6a313c5330c4d1f9e0428e15146a3874559838f13ee26dc417843b0882110c41587e70d1e074444988831e6a21b270ece1504c220fc04280051c3a2b0471c8ab29c3b28d41c78c3b0bc63a544b789f7136e20bc21d8441088638744154e858092142a70ec70917c21eec7428f6110ce2b7c56b8b21112e1e0475a8ebb0dc53856042882b105e10ec1308f03000a02141308e1d1c2a098400280851c3a3b827b2c1d11e0b219c44b4ee1905e10ec770838f0882110c3f38e331eca219c44b8f049ecb20ac2c28bbb03a2224c44180c11ec938761c7882f0876110474a8b8d187638cc5d38ee10c7a3d9c5f08f6116421a342a8861f0c460eec70e820d1a2d3cb6081884b0bb2204c24e85fe9c2b0e3c7968e951c662e3470a4f6794e220e455e40f982fe031c07c4f6594de20e45574f2d9e5a266a3f3c82f08761104221833b0fcd3d8e3f187e905760c5a770c9af1072263a042c0051c02199431e8ab2800b09840028acd15960214763c82f105610ec53988391d31021613080851c012ec619d835b078e0f1406a819f1761021630c8a2b1532278c4ad89a306763c8c74a8ee3010a29cc41c8ac91d8e20b45d987b91dc23c2e33c8aa89dc33bdc57f8867175e24240a9867b079a173c0ff88129d8f18644f1895b1346384c33b8aa89c2711042218ef710ce242433d85cf11631adc40940859dc63a54791833b08760f8c61c882d17660f141e3820d05ce067c77b400584c20014042882f0886110421d88b11386260c5148a250ba2384a458c82f0876110422188b1071a3b847468f0b157d38564178441088620ac3db8867112e10ec19d8ec70fcf38541f6835a810b197c335866912ae267c4ef8a2915822a5c55f80851d2a3c8c3f384410876219c53888971072074455e8df70d293c6e5d38a309e1720bc22084431c662f847854ec783a237dc3494ec395fe22b41494df985260f32042c6690cd63c2c22080848fcf0e3c5c68ec71d85001619d8261000a1f9c4178443088210ec6fc8a35138624ec4c18a33144a28841c880db107228c475f835b0d1a) (ReplayFast.packedGroup 6 0x12243528cac83ab10ec21a803704c20ed44b8864714fa20f40ea8a1903ce0e9c24582cd0c9210c20eac38f1d5e2b5c4fc896f136e10ec220844306761a2408b805316da2a4438f804918760d644158f5d041a219c3198889112e2b040ea8f2d1c2925c621d843512e2191c736ca7d143220f47e24971822e0e3c757843b06760d6c41580cd0f4e191c4b889f914fa2b5c029883d16da17dc54886490c8a12b438f80490a1e2f7c736807c9f230cbc4034b6d8b8e2db2796c5d70c0217fc79685851ec13bce19d8f911de60e3c5be4f91936e191c4cb4ef387720eec221833b1de63e447b08621101a177c2ee884b041a39c41004f9190560eec2c086229deb0c6c131410b910a225408581d502493bce7618fad15453b0e323863315810a4e1e281f305660a4a756c70d145939d63828e558f62384a729c76b0fc500de66480369c1b173c5124b1b8a26129426e41538e22054a43bc8770cf5054e10c8c7c806f0cec01b8a351386260c5198a3102a6288421d83e3105e2e3c4168bb30f4e1eac5178b1b145a1e2473a4b1b87c60cec61c83c5078e084c10d819f1d85054e01b8a3504c220ec51881531636289a6fcc8fb0b612c6e4c1893d127627144e18a35067619e433b866f1452304c31e8a2d144a173c4098b8f15fe3b8c7724153946209840a98a268e7719347df4153907624f44e2833b0e7628942e78cff145a3e9c0a9484d895a03342f5473b907624f44e28e2d02a731fc517403784c2054c426873b04c237e401b8f9515d100de1308ba7006e3bd455841fd8eb21f8a01bc1fd071e1c6c70680371f962e3c3238b1b0f6220b42218a951d2a0e3c19d8b7d0d123afc7cf8bb90b06142425e8aaa806f00dc01d89a70432099258dc33b16fa264c5448a8104323ab41ae8e911636204a706c6471c1a3ed2709c0a9014e1fa2706c38f1d2a0cec5be8a951d7e3ee25c7c4411f1527863ce8b8e83fb0e3c74a833b16fa1c6c34486770cde3bcc7e58e0d03fa27843d5882d1c3a384c31e8f911f9212f46224e13871e2ae44cf8e531d5d38361c7871b1f9619bc74a833b16fa24b44b0895904323abc31e835d07da254470980d51caa20b24f0cef30cde278434481fd1f76383431b8aba9f973bf410c89e69c1b19bc4f08e0c9f930cec5be89a71c253e461c7882d086a1c6c54d8eaf1f220f845048fc583ce0e9c2434e0d9f8a38347e3c2190e2d38367068ab89f8b383454b4fbb8c7a38b455d41fd8cde0e3c19d899313a62a14544863d04322a041ae80db03f93bce31b838f0cde27847dd87ab105a1af477986771d2a0cec5be871b150a267c70e8e511e463f0e3238a9693c318dc4f04fbb9f662aec4b28c129f6f12e42844fb39f4e3e863c4803100661b8a34bc6971f6d3e7632389509bf32b8c5728a8d1bf23e7456982190c8e1c5c54f4b1b8d5e1ac458d4f9d951a1c7c4b489f113de259c4d78fa718262b6c7d98abc9bf32abc54682e718512136130884d02a73c040a98ae51f3a29f2426c73b067609847d0884d1bf225b44fa8ae90c9a3eec56a8637157e191c55085d11f7e38bc56e4fbb8c9a3ebe4fa896d13293bd63378637157d37e61308df9071e3a5419d8b7d0e3613fc1308ef51f5e3afc7dd8fc304323ab477e835d1642036c748885d1026013435786b104ca00ec58d4fc39f5e0cec4b089e90c9a18dc55c85d110263efc7e0c6b315a13efe6cd8fbd884234ca7ddc38f04c23ebc75f8e9506762df47da8fb98ba2204c339895513b6266c4ee8fa7155a1eac74f882d029e394429586249f6f02b405886a89f6b25544ee8c13154d3ebe1c7871b1f5e086475783e10c8e27644a8864d1b3631f454e4faf9f5e191c54d4fb38ce619d47394faf8c8e27644a8864d13293bd61c7833b16fa1c6c27f86890cde3ebc2e788131dea086475686af0d623bf458d8fb1807a00e43014ef58cde30cc77981fd1dea267a0fec38f1d2a0cec5be8e131b8207f2779cef313bd07f633786770cf20e3c74a833b16fa1c6c709882d0f7207f27d7c6471f5b18dc54b4fa98aae3942426cae315ca0e3c4b389af08b613fc19d8e950c8e2a7c7d48ad304321c541ae80db1d220354426885d116e01347d5c26904ca0b7418d4fa98c9a25a44f889949f432e9c7d04e5f80d2240258dc33b1cbe3afc1ae8b1b10c13ab625f876d1d593e9e5b58fa5884626527d1c7590d953e461c68c3b06762df472f82191dfa0d7406d89971ec23e447284fa195ca2abc19d882b05ce17fc373881285cf173c2eb8a9f0c7a2af20a9cf011f32054c72f82e716f53e7e4338aff121219ec2e88b211ed712e42f342e788763daa0a9cf0106762b8c4d7896713de29e421d83e31cbe30e41ad83c7078a2ecc416820d033e02dc0b882e70116219c57f884b116622441498e7702a53e665d38f989f3b10ec7cd4f999c8629e27cacf951e053e4e2ad8e7c8e7709847c98f990e762102780c38f070e29ea39dcf9d105a1ec439d41fd90e23c040fe4f9d887629ec1c78e951ed729bc21d898f139e251c344866f1c263dac5384f9b87c639827b5c63d14d91cee19d868915c626bc4f78a79071e10ec1f18f6b06b60f1c1e28bb3105a11a40ba819f05ce1cea7b5ca7907c60cec7b58647153d3e6641d8ae91f2b2b946fccf9516f507f657f88ad175e3a541c7833b0b9e3afc5d8881318ca)))) (q (q (q (ReplayFast.packedGroup 6 0x10541b75071926624b401186f10dde161457f8b21097e3cfc1078f0ca0df0c54836c5af0fd138c61fa8e30a0d70fd41ac9069856e119a808c06307ee11b48088318a0cf0fdc0e68468a0cb0a941ef50638b061bb2830c2f90e9d417e15583dc9e5708547954ea187ee3a8282ec67709d217fa82dc82f176621da82cc84b1d3d415e6138980a0ab199461450539dfe2bfa828c7c110d9413e5dc85b09e8b00cc0188f44a09b238442d804d01b61302825c839104d41263ba8816a08f02dc0a8504587fe3dea5e8c3b117a1410e01980310e4a1b7a820c65f105e40fe3108435207b05141ec503b880a40e642b88d0a06f20e45c34bd1805e00b45e8446f86da11bc1b75035892614c2790c6671e4140ce42b88d10805303e37b803300621c346075031809e049a817c40f07ad40b60178031083e0dba815c40907ad40a617b8334a04f110c6c750258ba217a2811c46b02ee119a810c5571905407e80d8469203b05d4632501b82f2319280cc7e908c61a5280bc2131dfd405633b8ba2a0270fbc40c50118b5e1a52807c24d08a20e0a806c21b20170fd41ac4fff894220ac4178933125a008c41482ed1a823ffc3475009854a1d3a803d005102d1b0e36185ea96a31c545a8500590261afc2f3500386ba1b242f7500183961a527ffc19716452d4610c8b509fef00b40188ff69ffb1c5410c86cc9ff706ec0da83da9ff304040df81389fef0cc41424ff59d16226c10e4ff38d5e1ac44244ff180e600b40188281050a0bcc19b4fef862a098a7f6c7b10fc93fae2768cb88fc31f841344fe9828604fc0d581ec9fcf1e0c3a64fe58b9e2caa7f1c6f1020a39c27f0cee30436084c7efc0dd1fbb12fc25b8b129b9b0dac1b4882701e20b4c6e64fdb8eee207e1fd881e9fb3086c5a84fd78f1a1e2c03e4fd581ea0daa7e9c4f109e62c027e8c425084e01f25abc827084a109c5ab4af7904e1b740c78af69f9f10d41ec4fcd8b8e14927e4c4a509f93f1618c846c9f7f07545524fbd87b20f7c16384329f770f6416383de9f730b8c0fc82909f6b08cc36e4faf862a1c6c3f44fad87fa07242364fa98d9a3e9e40783589f4b154c2604f9f84661e343c5836906da062c03e4f9593ca005c00a897c9623084c5884f5d87fe3cb63bb88189e471ac478bc33d10253aee35586f90f623aec3764ef3807a3c5a75dc7b11056160c779803d105a3aec0d286f90d561dac70987e310da216447d88ef0d96160c248855709ea19942d84f1796423a7a779c7b10df21aac3b587e30a021b2a75dc2e91a913abe1d68bea9d3f160c736c1a515fd393e2ec84e50c053866067833f06b52e5e2fb818f172d2d3e6fa8b4e9b971c9c0288522963b1acc58e4c1f802e00640204bd183ce050a4acc67317c1108e1c78eae8217332408541d58ba23492085c43b006e0cec13081d502160f8421189b713ee25bc53e8ae9071e0d641ad820d019a25645518c2501aa286430781e7074e015c5488ab30272173c0808c890c0619dc2728eba92b33a541c7860b143230ec60f442388760cec4ac8a7b08462f445508faf15aa27d44b68837181a1cec55f8dcb15b92f464fa896d184125661c7833b07c20d6c5e880d501b610ec4ac89cf131e28143078a6b14de173c2768c0b1c32180a4acc38f06760f841ad80d51e460d641068b7d1d2a110422184210c6e21bc699892d1266256472786731ded385605480a30a1e274a5e8c43b17a132b6339882a97a3191c325863710de25445bf8a6c821710ec221843506761a245e889b712de2ba4736838f1d2a30ec60f810b1545307e4b789f7136e18245488ab30e3e0124276850d0a162ee47d44bd1887610d419d8bd114f6191c7798aa097a3307c21d8e951c2a3c8c1c7833b16fa20dc21a86a10c6e19344378ee317a229c44a489cf131e17447278d9b10263a7c53b4bd18c6e21bc41b8489065e34cc5e88960983f20dc21d8cad1292274460f8a6c995b20dc21a86470d4218dc437895109120cbc69941d5887610d401b833b04c20754656896d13ea2ba453d8fbd1de720dc7e28a1701b60e345e88ad51ce708641ae4cad887610d419d83b5071e32b41f08c251ce629f450c883d03ce0e9c24582cd031e10c2739c38f07c23abc21d8e73106e1a5c53a89611f7939ce41b869706760e3c1f08c2508760ed43c9864b0c6e063c7398a710852174416382d11a4a29dc75b87530e9e165460cc4a7183139ce5bf802d005e24e40f383a7028532b61c7843b086a0cec6568eaf184a39b441b8bd114ea3f145084cad871e10ec221843506761a241f68cad136e25bc736810b81b60d7410680db1dc630cc2f48eff021532b66568e15871e0cec10c871506ba3a4467f4cad906e1a5c5e889610c9a3c5a5e8c83717a12db62e8862083ab10ec01b81d512da27d45748aa1184229ea0eac43b006e09841c781d512e22a8c4ec895114da19345db8b6d1d5e265454d4b6d95460f841f683eb07722db454d8837087629b44a889d9129e265c4eb8829181a1cec54b8a9d0ce63a947284b6d906e10ec536895113b2253c4cb89d7088610d47d98c13153a2a5c3398d33065e1224352880b0dee39ca4b8c6470c662b043378ab283ab10ec01b81d5126602844fb89d71842273a0eac38f087610d401b82611de63abc0ea8aa313b225445368a9b0f263e9441b8d33065e) (ReplayFast.packedGroup 6 0x176433c85db1ce1418631e883b12a234ec4ae4965802208fc7e38c5d12c93fde3948ff69f8f3f1c127504d8aa2258438a8933004608648248f5d1b16098c43488bb06360b8416f882c9fe318f44c44fc7860241826cbc48709061fec41f49398026004400787ff120618f466489808fff175c82644b3860e20121b3c4b10d5e1b3a03ac92d00460cfc19e884880e3004c008800f129225ec259807100423fc403a890e826708fc69440758aa22584019802d00260044007897512aa1ec467e84ed1f5e138c49280738b3e1482038c07300e201d46ec8429026501d603a81338022003c0098031005e0d9c49184b312f615444b0813312a200cc01689550df61ffc4ae89391b2e2494293860f186624726cbc55112c204cc4a880130022003c4bd8955096600b40188fc709da24f4694823f050124e62a889610b3e171c4a684bd1b2d1ffe099895100260044007895512ea00c401783671272248a03ac4b300260044007813312a201cc0388033005a00c46ec897512aa10cc2e7907d0f4e1eec49387830e9e1d341e782a500ea20dc4ae86651a7617fc614810109c624941c18521049e1ffc14240758022003c0098dd9124612cc099895100ea20042c489390a96424e31b895ca0fb15444b080130022003c4bd86ab0df612cc019802d0dda138c27689250a42171c633895ca09b19bc3004941977216d2259c02f006225044b686f70aa225840998951129224b4011907d12d2413449e8729129a12f435586cb16aa0afc10985ef01aa036c06e90930ab212cc28788492133216c0255093926624b40118b2110c22174424804b09ce142a826c6f70aa22584499892d004608647e38caf1e7e12fc25b908d067e0cf4424884f09de0d7c1fa83f710c913be2a88961096e12fc10c8933125a008c06d904d09de0aec134508d8aa2258410c8933125a008c1ae8e3101b613ba7e3c5511f8e258283ec5510fae1cb43eb8013001e1bdc09989510aa201cc019802d00621cac83e909502020e0413d8307066e25d44aa809d01321ec469d84fd022a1fa44ae859f0c1e147a83ec7d70aa22584039802d00623d14849827a9ff320446184939805e00b43328c331a761a3c7fc89388267004c0078011129204cc4c08011001e004c6ec8c27124540b621f8b228267191c0994f9d8cde20ba099c013001e00444bd8133123a3764491894912ba255461389810c7a240c727c65b192104ce008800f0026376449185e3129201c4017802d0266050c09f81ab03da2f467ce9056826715444b086ab0df6004400780131bb2248c4a4896d126624b4017802d0046182c306895d129a25542768d290dda08fc1758133027204047278d430c06196c33386630bb6240c438863d109e26041fc907e826701c409981ed035a0e0a4b6c0130022003c1c2897b1bb2248c4b6838b129125b60098011001e25b44c4897b070a3764491839112720e3c49e855112c200b401886fb0d562f44306902d129a25541988d0d89da343413d4bd1801e004c008896d131225ec1c28dd912460e3c49e839112722f444ae802f005a050c0df8955212e1a3a816c0130022003c4bd855112c21aac37d802d006218344a6872b12aa13b4686828097a3182c5e8496d92da0e14017803120fa40b484650978cca25d284ac55112c20e0c849c23f1a9225d2846c3850022003c0098031005e0d9c491908d212320441a5c34b0bd1423e5d6898ca05b004c008800f205a248c6478981081e251419d908d8aa225843558c7112a940b61f080130022003c816908b90362602840c5cf0c0541f64a4838b12830db44a050438b361d327d0c197033220ba7a2c2f5066d15462a8896c9b070e9c0f384828aa300cc0188d83002600440078551121e3d1484089492116008418a90430fca1ea44938fa120f9410e8408949002600440078551121e422c01083151e8a00bc01883e106de248c1fc89811f42410a845d0811292004c008800f006600bc01886e30eae1e4c4c08819160a0f841b78940a1130cfc409508180260044007908112d200cc01886e30eae1e4c40b8980a10f0f842078d17128942063eb8011001e004c843892308b615444878f45006600c437189750eae1ec43f180372101421e017803121070e7c1b650818f62420418587e4a10324cc496882d1772348641581a517b1154601980130022003c0188551130a42040108d210e4e25344aa8bf9124e3e843718cbb130142061d287251fed410e4b287a90fc91546008800f0026410c491838b0aa1410e0178031181f0e841b645518026003c008802f006215441f0836f12460fe41fa83f707c626047d089650d66410c0108c0f0f52420437750438f26410a840c013001e00444b286b31266008c37690832102002c0fd81f90e863a9c3a488130eae21842be904311e20084298861b174e25d2840c251210242164528246a1070ba44168974a10324cc01188ad16423ee47534551806600c46c18550915f0ba4457507f83f607c41ac48af85ba119a2a8c013001e00441288933005a008c018907f0042303c40c89811f4225943d486b30fc61f943a087430dde0c1c186831303f208fc123827b16de15441d483a1115e219448e892318763ee283fc0130022003c821879320fb20644c0507b8aee16d283cc1cf192241de34a85790b6541d627685b2a0e7)) (q (ReplayFast.packedGroup 6 0x21a448b8779200e0d3c0d2880f01720edc37686ef0b0607ec174808b10d513be5b484f1061314d425142598d5601c4019813304b109f630185830c0100ce5a98999006509667388aff04c60aec590413384863a5c377411b820a18040cc812480eb20ec39d4071842e00ce1078b12805f084c19e835c805b0e941c140238cde390a009c30f134100460d88114801f003c0098011131a15444b0896d02662524008800f002601c401683a1124625ec1d4891d005e254406d80310df609443558933125a008c2e78b690bd612fc25e84b70066084c03a83f7203e310c0e48e1908da041442582df15fd01d6499892d00462184590884910ba040c81840338aa225840188b5306be25141ae403187ea086c1af402f80260044007898d001e004c0088031120601c401683a9123a04cc4a4802f1c9e2572018c0130022003c038802d0742248c09989490c7a415a017c0130022003c038802d0742248c099894900260044007864720ad00b64aa80130022003c4878133129215444b08033005a046c4ae802f0bc6173c03a891d0c26073c2778925006217fc13e86928063255408d909712b900be00780130022262408d895d12aa243c099894900e225b42a889611266008c12c89030c7a260401781170746248c10c8caf07f21dd43bb835f06b2362c19f8e3a805f004c008800f121e2524038896d126624b40178031123a0ecc0e7869506de32445c9857907c2199433389a108d20c245e5844884b3004c008800f12ba25242eb865b1852249468d860d1922247208dc1331292004c008800f04b2240c08d898912ca2f44491496580260044007802f00620dbc1f086472115046e2a8896112aa175c0098011001e243c37f813312921aac4b68075123a046c107897b16d224f44b28d290dde31942a889610dfe24cc496802301a23f4c18482ed04ce048c23549658aa225841078217126624b4011824304ae2bfc4368f0912d1046e2a8896100260044007890f1e7e12dc37f86ab00ea24744aa85d7026625244b68b6912ca046c632496592aa15444b0893d0bae004c008800f121e1bfc3558b69126624b40118dd91ce124f6082893c82370364132826302363c6449ec671191101d62a8896100260044007890f0dfe04cc4a486ab00e225b403a42598aa225840098011001e243c37f813312921aac038896d0c66254412c8075874625ec4918ffd0432259479f8b5500e909664aa855112c218640098011001e243c37f86ab12da24744bd8d2104b21bbc7c08975127a083c132811b18c93e062a8896112da04cc4a480130022003c48786ff12f6186448e82591fee255435586ef1a42173c5b48c891f023fc40e4907112eb1f1c4ba4ff7861e085c1314ff192aa15444b080130022003c48786ff026625244b68933125a008c09280d901a23c64235826305da083c7e94f198aa22584499892d00460c3c1848f1919053e0633c897484b334844aa80130022003c4878133129225b41218241127a32247c081c3034a04a412c846a9f03090c1208933125a008c7e98dd981a2319249ec933125a008c49e4d2192aa173c2a8896100260044007890f0dfe1aac5b48933125a008c3018d290dda041408182431ce22bfc25b84a311821b2c2aa87350a6925a62a889610b9e17ac25b86ff0d5624cc4968023024e04ac0828103039239c41328267042e0c2483844ef8dfe13b425e8e8480eb156c25b84ef00ea42324b2c55112c208646578f3f06be0d74160894587ee25124a6c3fd103525162a889611266008c2ad84b700ea218249cc675105d04ce0078013002226344ba855112c2004c008800f00e20e7c49183a7123a24cc4968023127220bc41582ed0266240c2eb87ff1e4617fc49ec10502063f4a099c55112c2004c008800f00e225ec22d839f12460e9c48e83a5121e0864355896d1ffa302c49c8f3f0ab624cc0118133127a04147d08d430c0a322409284f10982035c7c04939802600440078071073e25b41d283a7123a116c33b866f0cf2240c099c55112c2004c008800f12f61aac491890f1ffa086437d8933125a04cc49e89390dde20b41218bd892731ec449c493d8aa225840098011001e0b047ae835f1302036c7f84939926624b43e38aff11861eec2a8896104323cfc2ad80231d061dec2fdc40101ae0d7a099c0130022003c4bd855112c21bec4878923126624b4011810b18763a54741882c80e315444b080130022003c0388dd912ea255449186ab026610d42258945067620bc40985cf0bf624e44c441338026003c008855112c23764491895512ea01c4099893d12d220e441e898112ba19947ae90491ffd24f60998013001e00442a8896112aa25d40388ebb0f6242544c0810110764184700882a8267004c007801112f63764491895512ea01c44b6894d1302259449e813300421ec484a81010ffe20ac4818665212525962a88961043232bc3ab9087104d2536009800f002215444b0897b0df63764491895512ea01c475d89690266243c6578d210eae04044b28382826715444b0802d00623fdc198894d04f613b40994d2192ea2554009800f002225ec6058dd9124601c422d896d1a4215444b08ebb20993486008800f00263764491855112c225b44dc897500e2116c499892d048641f43758d21105941f64aa8975126624b401186030c0a) (ReplayFast.packedGroup 6 0x27f479990e712f202845d287e110d9439e08e90e30c1e27544ee89fd13ea3ccc86489f9022e1a24050893110b6224c47d886103a60fec872839500961c1c27688190a1a1dcc4a050e587f6206415d846ca1c727f4870c9f509522772799c9fd087e3ccc41750dd815a02ac03581430282031407e4f3393fa19e44ee4e2d861a38b2666c77306261f924e4c0df03a60664799473b815a02ac6668c650c060334080813a8d2f187c40b85290eae1d3230ad007098504764fe85e3023a1a5c4ee8615139227c42e790c90e7627e2663c43519ed1cee4bc80b1015e028449885e90bce205c3ab880b100e1bdc66387a70e76204a4e4c9c113ba173c86489f913ea3b645d285e3023a1a5c30a84ff0d12205c40d87710582406c3d887011391413e7cf8468921b2164486867c9ef70fec7bd4ed9820a19e43004cfb8ee6206415c87e4939325e4050893100d22c844808aff209e41c43f441a78b0e3b620aac22d06dd047686e89dd0b9e270486489f9014224c408e89f1107a27444fe85e901a203642f3881b102e2e4c2ad82c110ae2c844488155034e25e40508c0b15fe1f8621e87c71059069e08286791f4210fc0d3411d93ba173c4e090c913f2028449885e90bce30cc40d881701b212b42ad89c905821d5c3b5806913d2239c37186db041608cc37b89c513fa33ec27680490c06143408e87e099f71bdc2618497092233ea86fc66f174d437630c886ea1b71e0468150d9895a2e0286bc1fb102543561f48818a1a70fec23350d18af2161c3f150cf8f56336a866c6ab185d432e21d8b7aa19318dc43750c78e36321a862c4ed19f9430e15d8466a18318f443750bf9906276285ec16707b942ee3b086cca17321f406f50b7926202844328979216e090442750b792f20284498886510c2213c455833d052a080285ac61f0e6a20aa859c1751cbf397c2d950b191fa16ca611c70f18453bc619e8ef0a153214c1a24d03895a1b6a662c3990092049a254c0b1015642cc85884a919ae275468189d90b9e17fc27185250e46331266bc979016202bc050893109da30a43028f8d101a176c2ec87a70f621eec3e2882f0de227c44f681a10f0239c466b8804895327a4254828913ca42a44fc4d039a061c8c26b89f1199a1ec47c650b1a16242ce05880ab01221bdc38384fd13a942c633289e5011a023c048866f1c5618cc4ec85cf0c6e27e433b867912f2028449885e7095a33342f48817103605e42ad82c116422bfc857c7c70de60ba441650ad834221c2855c5b30d2542a63328979014224c46a0881718ce302c5d687770eea1f1c7908b229f93199464845518d9e203c1ae44a9a14e27e475d86fb12f202c405580a11262024443788170c661d5c3b089d913da173c2f485e70aa212b425e87a713aa12a428f44fd8a4a3f2429344a989fa12a43a650a78d7a0a22852c8a9048d428e69484ed13aa352439489f0a1431e2c267874d0b3212aa84fc44b213a05fc584509d873e0daa84dc3311005425e20a83d6a12b1d643a05093803a03ea847c2a70ea541f61b68369031641f2846c36921171044209807ca10f0db41b486dd0dc2062c2b7907d85aa01f2838c2df1f1541861ec83df031e0b1c03e4fe39f1a17fc30287c5101a17642ed8fe298471d6461150578ae2063c03e4e878bba3a1a826c341102540c632f8cdf0bce12fc25e8b6d105e1284346819d05da2c327ffc64d1a4e2edc7f8c417104d31663ba8c589fc30fbc1ff8445117e21827ebce670d1a1a3c2d1817716453f4641c833110153e7e4168bb31f420b8457f4f81805600a43694f69926e26fc4344f1980d224643bc4f098d823e9a783c9c1002e006400a891c9d7b16b44964e6d8f522922727c519182d38b61898b2296af12447b4400f801e2d5a5a7c00f169d38660078fd0983f003c60f49e1801e27826fdc00f1fad366e0078d9a9bdf003c7164ded801e3e7a57bc00f15ed2e5e0078b969823003c6084dd9801e3af26ebc00f1bdd1cfe007873e9b9b003c6fd4095801e02526cec00f1bad34d60078dec936b003c4da4093801e024a020c00f0081025e00780968087003c0214045801e01125f1c00f17c534ce0078d3497bf003c5ef4d27801e34ca0c0c00f030134860078d9c9a37003c69347a5801e1e925dbc00f176d30860078c209827003c6094995801e26525bfc00f16fd30360078c0c964b003c5924b47801e2d1a03ec00f00f9159600785648f1f003c3c74c4381b6073c017812b1e0e21740274bd1831e060c1ed4bcb9fc23192588c66f105525d6306813a92db0ab416b49518ed62d4a3d0c00f008601043d0883b125625444be4961858a0aa23d0c00f12c2107c04a87a112da0eac19a82cf104d25b63d0841f001e23dc1b4836b0596063469a8dcd01f51e86007841f073e23dc4b68d9b12c2209c4f085710f420b4c1b4496d883e062462d4961883e20e44b0879b104d25860078961075623dc41c841f104e2edc3c9818d04720dba4b4c18903d5258641c841f12c20cc419788270f26259611c836892c3003c41c841f17c612324aec5791cd925560c6836a92a30e7c1c18435211d25261058b5280eb003c03a4945963220b2499c679087e20ca496c6650d1921ae25f84b716211cee40780b9105620b437686ef092207ec17490588aa3205c40d882b105a05e416085e70ab6))) (q (q (ReplayFast.packedGroup 6 0x1b6c68184d713b1213642680a113d2335c4ea84d7023a27944fe89dd19da27e476d90ef21ba27c487a89ec9db702844f48cd713aa1b6c391911299db02844f48cd713aa135c40b8edb0eae1bdc36d484d88b604744f280b1015e21344fc88170eae27f442189dd18ce1e9c3d8880713e1213605089e919ae275442686f70e4e1c8c4e289f1062a33b4889c9f108b604744f289fd221a277433287b1082a20c44e64ced8eae437467687e4909b27744fa89d9023a279466b89d5016202b405585cf13fa12a43328d3b0c2617fc08083a309c614844268138a22302844f486e1109a0db2681c0a113d2205c3ab8d031905443e00d822d1a35443608e910b908a209a620c1c71881412e20f904aa2133e847eb51078cbe1a32882c11d13ca24b44ee50bf93ba430485f40cf819e0d72876d07121d9335e4fa870713fa335c4ee510380920e4c1345101933a0f5a7f5c7031fd543d63328c7ea1bb02844f487570f12437266bc11d13ca02844f4866519ad43be05089e90eae1e4c86e50e1901a17a286ec81713f12e8e3348ba2a16f00740b4473b8122023c0468f4f1dc6205c4fc8c331906270439d89f113fa42b625685e3014227a408e89e512f201b4498892d1d7a19942d78c7f16ae27b4261878911c21b8c856884903de08da39dc11d190612b42e785e3014227a43c986db0e46184439d50ad814227a408e86db0dc61c9c13b861121b9429e0808d3aa07303d47fbc3af06d93b6e08e89e5014227a44ee89fd0cca335c63389d50f621eec26b89f11db627b2050c0a113f93dde10282389ebf40e42034bbd977a147a799c4bd04163a0e2f780cd06e13616153874e98fb11a423682df0631317e37d8b52964f36142f3449d8d6207c43664289964e091a06bc70d18f902864fa86fb0d7a028414489f88143035c048808f011a43bc7a78f33138a32bc10c8f3f0ab61aac62f89c1023a27944bc80a11262362c7ae8ebb1e46204c4308069067e2124480849106ce1bb43e28e830b660714335869281af0244047808d21de3d3c79989c5195e08644fa8f3f0ab6317c4e083910d5604cc08e849d102212541ac835d0582035c06790b7214e1d844fc4f338122023c04690ef1e9e3fdc4e88f331ebe33244fc4f5f874a02bc0568f5f105e20ac21a87b1091620e44f84f5f823a43d44f24f33823a27944e684a113ea0244047808d21de3d3c08e89e518be27041c88f3313f23d746c582511fee27444bc80a112623ddc7af877500d221a45908901115232fc1f08f0921462bfc0e2866b0d2620bc2d98f430a0e141436786f10426091a851c7c7105a0ba487b4f7793f23fdc4e8876b1ebf20641f08cbe9e673fdc4e8840f197d34362d387b70fc532fe05780ad074a112c2414c5f98be27744ec8091011e02348778f4f023a27947fb86650b9e32245d6882b174a25fc0d082ed06763cca62fc091011e02348778f4f13ea04744f286bd015e02ac03690e10c1a27744ea8665197e0e141c789c51ebe317c0f786b1047a34327afc5db1851317e4fa8091011e02348778f4f197e0e3c1c2811d13ca43844ee86650c1a275465881171fee27444bc89311092212c42d804b1ebe3ddc4fc8bad12f202bc05680a1086a3d8462f84829eef0244047808d21de3d3c08e89e5014224c47ae8f7e997f04744f28091011e02348778f4f21c22774332860d13aa32c47bb85e3022e440465f4f77823a27943328979014224c4408833f067a2eb44158ba50c02213c17690ac997f04744f286650122023c04690ef1e9e3fdc4e886bd015e02b47bb90a3138a127410c89cd06b2112c65f4f778122023c0468f4f12f201b4498820b047a0d641ae81ef02f23dda851c9f5015e02ac142827b047e428a880cff7074e2742796c3f11e5943be7fb89d1214e27e440d83e1073e3fdc4e8811d13ca02bc0568483086a2eb44ee5075875a3f527fbc11d13ca27d422d8d130f4e1eec4f687b113e243bc3e387c512f202844ee8665095244047fb869320ea045c30b84ff0b6623ec881886ca0eb04744f289dd0cca27d468987c50f8e1ec44f8845b0f4e1eec4f690ef095244047fb869320ea440e21f8baca0eb25e4050887110b2221c480907501813fde37d811d13ca25e40508931039a073c0e3887110da221c43080c10dd613b44ea8729138a0e547fb5101823a27944bc80a10d1e073c0e389c110e2221c06084ed13aa18344ec90ff8b9e383a87ec2bb058211b287dc5590d2943e615c83189a27047468950f78d561bba87ac66513b943ce3b086ad188e1b341f0820b06d143c63b78860a1df047405880af101220143c18842a1db1ee43f450eb8c1632f2874cc070631439e2eb90c98cde30a2799c97901422f62437c7571add047608e89d90c6621ba08ec11d0b9e27726c1c82f18570684300411d93fa277479989d1219227e461586770cf204744f8883d016202bc056881710361d5c1f08807198e122208ec9fd023a27748738f3313a243244fc8979015e0284498881710360b041f0901b10c221b45c789cd0896360a615d0c913f227744fe90e712f202844988c2b13e2405440b881b105620bc30082c120361ee40d08b22985727f479989d1219227e441e80af015a206c615882ea1cf43244fc88170ab6438e64189dc9e6743244fc811d21c6183c4ee89d50b9e25347b589dd0b9e) (ReplayFast.packedGroup 6 0x45267be8f86a28f2e3c7be882f176619d47c3c86d1f0d451640783c485470a8c00b51438d6638a28a0c3dd036605aa89fc40d081601f289ec89703a544ee20c841700f944e62958b22a26f105c6994fff906e3ffa89aca2722670e54537513189da19bc54250c38582430a834c2bd20d144be3e587cd002944b637d87091459415e56b8715146901ae0359056a0c301ac830507d80d641f2846c06b21193ffe0358ffea10f01ac843407580d601d2007c06b001d2d3e0358b4e9c3301ac70c49e180d627826fdc06b1bf5366e0358d9a9bdf01ac6f74fb380d63eca6f6c06b1bd92bde0358af6972f01ac5cb4c1180d630426ebc06b1bad1cfe035873e9b9b01ac6e64d3580d634d200bc06b002d00560358014803301ac00c4d3380d634ca5efc06b17bd34e60358d389a4f01ac693418180d60602690c06b1a411e9603587a4976f01ac5db4c2180d63082609c06b18252656035899496ff01ac5bf4c0d80d630325a3c06b168d014e035805280ab01ac02a4b3d80d62cf203ec06b00f9159603585648f1f01ac3c7512b858240ca894c55b10c9449e37d821b16a60b041ac51258d561bec365512380d618fc31d807ca22f0e8c07a9116a1771ab485d512180d63864413911f85a60dba79bc06b00323cda88ec84b16420cf44ae511b80d634cc3d1511980d608cc7da86e10ade41f2845c06b2115445e0358fd506da2d3c88ac2d1031e10ba889c87b1129444633285cf18ce362c3478c31094220bc7d082ed12f1034e47d88fd11fe21b4590824501a6213a886c06b0f1e1d3a592c06b16494416035841716493cee03580191e7536860dd8da0a1df01ac322864900f9438e3a9874d05fa0aa2773c3131dcd43760358017002a006448550c180d619043218e191b3542fe03584d70db61b84650857105a601f2856c01f0a8a0aaa853c06b0a8218e403e50a1803a0452818ccdf0ba21ec48184c69836231a284ac20b05ad411e0c281e8a01f05e45904fe182be0f727ecc2a10e9d3f4e3dd8a4893db1ca44f64fa5843a091c451889a9ecb0fec7a9c31308cd3c762d584bb0a113b6e0f386a89d97189430f819f208d3a7e394880a9d1f0a1c16b4e71865e1232736c06b10060cbc6934e31836e032a70fc5891ea5043608680929be7077c7a74deb84c228e26eccebb1495344e06181509a231d5c68f4d098b2e023a676c2d107ad181e33c882f0342181a673c4ed0dfa2f1a66bca5f0432287a65fc0770cad31a60648168983f01ac00a8c1e977f1aac5df4c258d563422611ce6d14952efe37686ff0df228c2598c5d304262c524fec5890abe172a4fcc42d0c62060c2b6865693eb01ac00b8019002a26024f8c051050927b6028828293d30c04046c06b011927964068e1e93ab0fe44ea410b868e042a01bc251006d27761c88c24800b0d1c00249518df225424ecc7651fb11f46035817f00f91f3e3e7809d0fa1220e719888293ab10047f0410b84a2042a038c02900e121ae014886a93a300f47e949cd868e00da4e2c0291d1d27063c08b30933300ec73845398a7242824bcc0a51ec92586356909492bb0e1c71849318dfe266247bc59b1bd522fe38f8df2909b1acc634473b8dfe3c722c5c6ad184512a6054895c83ff00f474f411d874a403a058c4931f4902be15a81fe815b0be476540ab840a2582050c5230b16149a048c06b002e005400c898480230324008408f80d62efa046c0171bb101be5518aed1a762aca035c06b13f901b611b86e280d702844f48cd713aa01ac4fa87230e4e024404784a880d701ac048808f011a21347a7806d071627d2036c9f5023a279403689d91db601bc4ee406d823a27940358091011e02344268f4f126201b44fc8cd7015a02ac4bc881106760cfc05789f10e760d7c06680db1382277405881390752271438d831504d2098c2368467009a22bc0e3885b0bce22fc8568448816304744f2810111ed02be08e89e5016202bc87788050f4e34444fe4979814227a44bc89f121de1b6c25690e292f30244047808d109a3d3c49883590e771f5c03689f900d60f8422d910d0eae1cea498c9dd014227a4105811d13ca1b74037d0ef13e243744f690f513f901b6048808f011a21347a78c2700d727d466b89d5014227a4036806f00d62714393893113b23b6c87790dd21821e8a498c9d100d6271405089e919ae275439389cd13f2344c4f88091011e02344268f4f12f202bc0558931074a1c0414189fd047e1ec437786f3101a387c88249cd8122023c046884d1e9e33244e68c8f197d01ae673806b19da27e27fccff9194933b667689dc9db7335c4ea80a117ae27a2035cce7218201ac3ab89d90e77213439d89dc80d702844f4806b0db5344e05880af21de20e44054ce78122023c1288cd713aa02844f4872313fa12a63e989dd014227a466b89d5023a279439189f1109a43d425489ed0a3243745ac48f79a7627f2426c84d014227a466b89d50e4627c44fe87b11a2521364fa884d13a2335c4ea80a113d204744ee89fd0952339c26b84cb13b23b6c30985cf11ee0eb4116911099cf04744f289dd0cca02844f486db21de4374673406b814227a466b89d509ae12b408e806b00de42fc32b4edb93ea27644ee884d13a204744f280ad015612a430983ad01ce429c09c4d03819a0daa676c8170eae335c4ea80a113d2)) (q (ReplayFast.packedGroup 6 0x4a0c1b9829f238208a41308a5914ba294c5018fc914d111ce6d98ec9250649fc2288f9123ae4374239836b04c14a0e0db9282a51336cc76489f5002a244c943ccc100414a161f783e914754a0e0d980cb01254a065329231972629ea905ca5f172629d28f2d2310cb2479431e920aa347482440b91a2a4ff11644219169860645a2939d15d06d548c68f2863d0c6610d425686f72462479473f85170dee12b431e8633224617d4394927324de15b493ed15d213949ce6f18435108649ea73fc56d1cfe49cc26e527b99ee201c16582cd065a0dbc937c26114c2297c5338cd7217548b600e84a724e1483e7e08fa3a4123e8a68ac09b0366345431851e5895a10b490a8c15003a49bc8f2863103761964592922d003211642cd920f24370cbc90d522d8c6e06ec916527999062a6a8f2c435095a1bdc8f29274a4ef482440b5275885a3054939c01d24e349bc3184fa3902e3e8a937c183036605a2936d08b06dd485e56a8aeb242e2ba2935c3030e992ffe5ff892aa4d3133c933c375211945de5328add22ee2ba2932cae115262b9c5fc8ab4a4c7457465a4b4f873e2d3c1b45245952628dc55a924514351cde39b926196ca497e5458a2f155a4914509473794d22b845768a9314a22ad419d83ef10321acc27686ed0e6e0f12926c82f14d24934576524795ba491c574525d95da496e5708c3515cd49662e6859ca4af158425384daa4ab2bb45bd8ae4a2ef2b8c8bb8a4ca4a71ec4531525194ce2bb451a8037149d493e4168a69249b2b84573917714a1492e8ae836ea49329644e68a40a48f2a3c5658d2b15c549162768e84a487009449b524195c21d6c573523f953a2a545408feb153d48f65378a6b1fd629e264cc33b193148ee5528a6915c22ad4528833b1cad0dce09d837302852e365c68942a4732d9453b43b382760eca919c659246548de42188070e5548d632c8435246712b48f1520b886a12b49054cd799ae28e2918d2031bc548be1cf89aca45b0274342522b8f762b7a914c3af06d5489e28b85670b91489621582d6a44708ec16b522195b22b843568caaa43f0054010520f886a483a90ec33b18e1486e41c8806a433082c13d52179d762b8a90ac5170ace1382909c07900f610ba908c22905ad483e4179206a41b196421a920b8dee478a904cd6315ae2b7c3ac8ae4a40f2bac902cad915c231145735203905e20b43d891bca4030c0c17d874ea3fb3f048fe51ff907a201a8e7d1cf15d547f636791cd15b147560028a67143e297c8ea8a60a3f7098453351f994d2297c75d8a62a3ef47ac07b822900f9318655a8c61152547d63ad87e4a3e72a7c2e78aaea3e31acc54e51ef94aa29648f38c28a3db374413091e6a3d745748f4c39f06d1479e52c85cf14ad479632c91e3905e378a8f0cfc123b5477e5688aab15124776276884ca3b71b3c6f08a49043228ba8ecc659193d475e23b8475100d47563b08ffca3a7474c5b28adea3a720b48e48de123a329dc6138a48a39f2d9456e4de39bc62bb28e6cfc1105a1b3c8e451cb8f762b728e4c7bb15a1471e2f38aa4a2db2bac5768a7f14a238248b64cab995629428e2c6cf15b132ae51b8cab15b1470e1998843100d47061be8208a2231fec88851bb952246ec57251bf95da2acc3328acca36346c455551bd95ce2abc3328ac8a3772acc7f58adea37313b45464fa395ca2b7c7d18ad69f831aac7e051b7a3722ad26e8cdd115ca2bb45598adf21ea2b326e8d1a7236e46e44168bad1ba146e66418aa4a36f179c54f51b5956219945654b5195b628c45698ae316a2292a8d9cadf01ae2b5a8d8c665158946be1b4836f075e03ea8d6c6ad0d9d46ae54d8a9d153e311455051a995622aac5578c451559469e5578c35155946965208a4d149629245fc8a3ca3472ba45728adf188a2b5a8d0c41900f9467e03c8019002a060c8cf91a120c2242a8d0c0150032023460f919f172633241c18985073e248a8cfc18f031a005400c837506d63d3c6648c271216112c4c2519d80fa150469a4fe1a1163f8276dc83d1db5466e11f91998df643da8cbc3ab06e126563268994838b071434781a30251465612191938f7e1bba77ac2411de9459e00b9166a3231dac366518f88a2122a8c6c4bd189a2cc65aa8ee30bde2cc42f3518b964a10843218637126a112c0b2848509120e9c0f55189900e200417882c30e4a0cca8c3cc830bce1744553455f898e14842af84aa996701f48ae8cb29807171c60151858e4a446286cc7e321b214228c1c22f06e1460646e84489c7f052471f517f872a39828bec1b507be368416382aaa2f7222c0a85179874e0e0a8bbc3ef1b0145d61268382a2e70c9413d517182220e0a8b7c5490e9945b61fc8468a2d70ea402b813aa2d30bd44035167802a00644954f1383923c4a8b2c89f10c9458e2a490e2a2c3006400a8017131941ee285907b0a1d0cde141828105960cda68dcd1b01f601dc11c4cf9873233e28afc2cb06690bce1798334a0a31f0c8284fb7a0423eda659c0f106d51fee332881b19662eb23f9c7fb0fe60b5a8aec41d083601f28adc54100f93d461cb8f50a2b3105c6cc5157874241f28aaca13072e29da8a9c8271627193c70c43c9879a0f241a0834307e60fc458951518c9234828a7c7b1155d452e1128368a28f2e3c8a3914b229b1edc656514b8886) (ReplayFast.packedGroup 6 0x2c9431b841718220dcc422847b05ae0f5434d4373867203fc73f8d1508e21b641e886430c6e1344265801d086a12b437b8725181a015c0f692690c2203f41b99261236d0f4619c84710db203fc73f83d1099610d42259269234a473c9329255184e48e2766c75b14f11a6e318865925190f4623886d901fe0ce473f8d15094a129c2b6910b0c7201f434d863107aa0f4416b87fd1d99442e238856d01fe0ce473f84d1003e195c03b815f031e417e22a905e88e303fc19c8e7f095a11c4885863d234539fe253875324022bf41ea8631037639fa885c47101fe12b48e98b250c6e105c396910b2352011a8d5d1ab2353320c8d451d388e2473625686f7241d45a654d8c831555425690491a90d9649e2238c339094e03fc23891230a3611c4891833909921cbc19684ad01fe129c31e84350dee48d46f18631239a0f541e890949f9329d423bcc27148d11c619c84a701fe11c459284770a370a843a9447788e203fc59286430c6e15b427087290a36146490a8339094a129c2568c0d082e1bdc23b801d08ae07b400c84350dee209c3f7837506fe16740a0865901f60dac417922088ef10d417d82f505ae082c8fe447181fe0ce4253801d095a1bdc23889f90c6218e41ea8b1708ed3b363f982d722d21fc4727c59d003111de1e8844b086a47f423b820b250511c619c84ad037648349008afd0f96006219cc0ff0ada10d419c86330c7a448c2388dd11b7e480c92e4dd18e4a1ca426e4b71955a1994563447188e20ce45b88dd09a2b06ec68a4dd188e21cb26e2cecd15552dc626b873088e303fc22583390c7a03fc2fa8b7109ae18cc891863f08e212b437b88431b8a015c21a845703da0dcc922926105421d4c2a391611ba202426e2c09d244e45a25b8c0ff089615b426e85170a360ce4891863d0bea18fc319847101fe12b437b884322d22dc421a845703da0dcc6e282a10ea6151c8b0809122ce37467ca8fc91e0d37168e98de296e3448c845926d04160b1411483dd02ce2dc44894db394f629346138ae8867303fc2b684ad182a305c36c87270e460ce431c807d1b6636fe90082a10e9e1d4c2a387d29b6718dc9338435089611de9458c8314de29046138ab2867330542b684ad08ee0ce22f8cc8313110ce62f8920109f20ce21bec1b7183d0ce622b844b06720df432b8dc502be18c41ee8547054e467c4fa44778ada1cdc8468657001e11dc42245f1886a112c42285f111ef2c9420b8c108be337448f98b7b236d0df6592910505420b5a0f4ca77186a29e207fc0ff240207a400f922511ee06ec00c41e981fe07a4319837d037626d4239c59b0d0907a623880ff08e6480436c856d095a305c28b87270e4613e493886390c6e01f40f482ffa49e320c9248ab483d347ac17f81e889f318a43a6859b0fa511c62f88e4e86fb03fc23986d90ada49c426b85f50be2448c900843503d24a4439285cd24fe36fc22c83a5065613e41bf837d04f6015401f813d002a032c2388db3028a0b5c3d3828725264a5452e8a69252f319c52c529586760f32949d20314a14a4621a826114ba29a45d68a58a4e31b642b684ad182e1c9c391846f23d61cdc4229270a51f29946648a4ca5132e4c5365271a182195a912c01d0a9249c28bbc26114d132766188a1a81ff11cc91284d1003e03fc0dd86d90ada12b464e8b250c6e1a1404e8459055a304c5bf847b05ad327600e8435193a45dc9444c9d803a06ec21a872522ee327434dc6810d361a648b48018a2ef1cdc8bb528d905e2a4c5678ca315cd493631c807ca44b489431e84730c6603fc0dd86590db215b421a8685013a11645a78c9d0e4a4932912c0ff08e61b642b684ad182e1c9c39192250c6e11bc916c00f23d62112912c659086a49341ba92249d833b0455140ffa45a03fa945ca9d16ca2a92944c42b23da3324943ca4b186a2922941c36f06d20e8c07d52759036299c5518ae9149e286419d89dca2ef45dc07d83a3244b0da464791ed9546320c559517786de323c823cadf16ca2bb239bc18d24e903fe23980ff0e6e18f431985f509ae1b6421a8731181e45dc90192648e6f03fc23986d90dee1c9421a8633193a15b45a78736993b09845308b6514d11cde319863d09ae015c2f885f50c7e10d425681e90e6e34540f6837283d30dd41b640ff88e61b642b68435095a305c727851b0a2e1c9c39180ff0c6e07a46098b7f08ee0da4237c2610857295c8f385e683d321140079203247503fe2b681e9031a195c03e82ff23d603f407f80c503ce327217fc8410d5206b4823845905fe0bec17a82d70856039c104809483d315b421a84ad23da18e403e81e9086a11bc912524f94ae2a944e68a3ea44b49549278c23102e3324929924083d3210435481ad03d211648e082fb05ea48928f6c65723da49d60c7836ea4d70e8c1b451e5991e0b5a8e0c3a306d939fe2cd801888e74794239862924d606ec73f91230c6606ec6df88f70d0939fe60a801f11ee0062239d1e50ada2c6c73f85190a36145c93a86330c7e17d431e9123099211cc8e0927f8136026494187d31d91470641f91c1060611646df91d7002a151c396863106560e94634813f02fa1234917c2c70ea5475e4899287130136fe14f8dbf002d4706900928888e7448c31e86330e5211cc3e687cb2382114c86e8017245e09828e0d27f035a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1964256882b236d4c866ea8826a63b18a48218ddb263618a426e9043003218f458b9123058a0b0c16382a1099213442fa81af15fa1e9c32c80ff1baa1cbc2448c0f26394c7e9848a68a63b4a144158aeca63718ac2b680ff20c2058a98cc29d07bd48f691e8a76a62f0f5c1788484a62b1b6426792a3a27e4a8c03e531386521222988c331074a120a987cc5d235148ce2568de30cb248cc6f0d2e31bc2206a986ce1118514c2e3dd92fea6132e4c53f5307947e08645125305907e39fa981c40b25454c0654f8c83155d4a8e14c92a2860b093418252ff95162a7464a8aac84df0a6413782d6a5fb0bc41eb52fb85860f5a2c6c58d0b36201a97ccc6d145d3ef60c58fbca5b34b648ce52cd8f7628ba6f0cfc11c2a477c41586cb0d9e37841768777005226ac5568a8b259a2b1a97bcfc125c2476c97ad1a30d9d4ae695c91b6a5e713b4614880d0de14bc641486f2a5df01040218385070511c64918913121e11c4493426f84de0c128d1d1a314694ade95b91689c2f385c43852ed984e29e2975c3f91b014ba614e807ca5cf0a9c1ef4c1582c603fc60a856d0bea448c6abd08b1aae49b2972c40920e9339653a876114ed30560b180ff0ada305460b908b07b2059c672413786de04dc1b452e395da2acc56f91dd15214ade7d186ad256d4b868e4882aa5bf2b1c96ecc6715594b6e8518b22a5b31e9c96bc82b22cd48b684780971bb71d3426e87d299cb1b6426a908b07b2057c94142ff813a376a0b1c1630db20bfc31e8c170e4e1c8c31b863d095a11bc31b856d24590bfe2b681630db212b437b82ff0e461c9460b85f5224618cc67252d3a50a299a672c2af1c2a3394925826122ee250c4c58a5514ce297452c881b18ce2eb433287c7259b3c847eb4ce5a59a299c5768ab314fa390456642ff82c61b6407f84ad0dee0bfc60b87310bea448c319883f25a60cac67292d5991e0e9424252d3a59a339217fc56d0db212b426b872723da0bfc2158b9323d64b465368c8314dd4b3e5438aa9196e2b1a966cc8f06de4a1640d927ba50a49ec51c52cb99b629ea95fca6114aa1eec3598bf714b141566ce905523ce483453785cf14d9415695f92cb241a295482a8a58a59729bc82a8a6aa14b022c35b90a4a5930a1c67b874ea58f3b4c41552c593321bc2961c9cd2583336c51d52bf94ba483453952bd8f761acc4268c5d105600f41748583034a219c48488db0cf611145fb8a23021628f295dca55087629aa95cc82b0f764ade55692b599062a72933c82b24ce20ba959c08d183e0e0a958caa51c2217aa957ca63139a292a956ca61139a2922064c0c900814aae1308a5ca5532b843598c60a52b298452a929514c546d68da8aeaa4cb49945754e119c222a9286ed0dd10864aa286ec7a70f9a024486e8cdb22cd4aa68c4874ea3fb47f466d92a7a52e2972952c29b25470c8416b52a18082010c01650438a8e410a94fca5d0cca296294eca51071629fa94dc3a106d14a663d88020a52b3fac52c529394ba29148a18ac6a5231fa415d87e2a51b332452c4ce595ca2b345598ce5152149fe27686f2a4f70fe45294b7d96fa24fa938ca9518522a028e6cb1d158d459603b815d012a0aa2885ce3313c539fe2428489076205f26eed1650439058e88581629b7303140204b9586e620aa0b1ce7f02c51a6e54d84f98d362a8a26ec74d05fa1d4a0b1d1cd02c613745ca809909f12e560b191cd09ba37746dc868497231dac892497595662a8c5278b95143113760b184dd13f217d48918975172249be5728ab3159a2ea45764975845e303a0f6c975027e0ec40f6526381321f4a5c8d2631722330452f526394c6332452551cd82c64732930c22f06d148d675d8a7899af0dac13b836e8d373aec54f44dd8e5a058e885869b01fe12b40b1856d182a448c73f8dd1065e335c8ae84dd246a1fbc1cf8484a46b335c764809324c60b143a744dd8ada457460a9123065e39fc34d80ff09ba1fbc2448485075a25a226ec56d182a448c2fa874f058a492a1bbc3ef07950a8e151874e82c71a6c256856d182a17d48918e7f09ba374428b9261246a058c316874b19ae0ddc049811301950dde114820906ee0db20b1d2690126058c31881b9019549a614f8752a46b210c91a5261908648d43e6912f0f96005c4c089851726242a91acc1b100d47f653f91e394de319c5394cd784c2335a8eac01b21c5335e52f8a1f19ae3cfa88bcab318522a426e9c8491efd36765568ac723522eb234dd10b1cfe1a6c07f86f7246a1ca432c84ad182a134c9308dd31b3a445c9374dd39ba629948fe839f04c1374e7e091d523c5367693789b11b3a374c1c182030bea0db28f1d1e310563f4c1cf92678f7646a2930c4ad1bc548d632c84ad0dee13746f1854f1f823854417882b23921b3c3658029057e48ac6f089ab14c22ab45638c0b1a82394234dd2350d361ca473f869b13f2134c37b926f22ba0e7c2fa836aa46b39fc91a524594be10ec53a52358d3627e428b8843095a1bdc6f185f5224649ec1ea922794ce10ec53e520d8f76336a8feca6514f6474e21d91cea353298421d8a76a3470864527510b8c7a305273fc63318293456691881a8d3715b426e4471843246b21ead20b1036314c69143d1905a0dce3d887bb15b50ce6340859c81ff03fc21a8339094e11c436c84cb07a2) (ReplayFast.packedGroup 6 0x4048bc8a1a98d331a45568ac70cca4bfa634c7bb109a317496789751056160c4ed8953144e2a545418a410cd6305677184e7133108361068b1b867a27e61208200938301ec65f432388e21c8c39283b50dee27041a3832312e626ec5528ae1146e4aa45498ab5236e1acc12084ed18e212bc84080bf21510c8e37b87250e4611c407f832292db1cdc9414323a5c6206c1f089c110860c8c371822d12da060c32b856913f20f5c21a8455105a1e9c8e149f99a6e46224e0d2e3063e1734971925f12ea20a4985497598ce4b3a4b6c6310ac6422c3f9d05f07b11b6695e8b648d473e4403e45cda39e382428b928b13f625cc4dd8ae1146e4aa45498aed156a29447088a7f22da25343598b6904862c147b58c29033221b486188608a2f48e44168fd316ca309c56f44e182ce2c22238c6350c7201f439280ff08e244fc23bc6e3089608d4880447181fe1c9431a8639064601f2237c2d107b50c8e3718235133a0b441eb8435208e10d48e88b65063f2944137cc2714fd05a600c81650c61058e5498acf20da2b9a07fc47102c610b42b684df24660c8c3188643003a12b407f8169013609bc6ed91aa84df11c40b1842d0ada137c91983230c62007432180ff02d2026431b8b2504de2c5c163932084df138439484df003e12b437b8fc1055a11bc0078e190fe6082c367916881ff11c40b1842d0ada137c91983230c622c9490a8b1b01fe105c28d816508ee1cb43e7859d00320c7c137447788e2058c216856d09be48cc191863102ca2c9420b9215163603fc41387ef0a2d10ae11791ae864715b4238816309be48cc4fc8639085a18c400e84e10a324854256832302d2026c0d486a9085637546ed442b8dee3f0484a883d0b990c8e2b6847102c648cc4fc863900fa10b425686f70a363f047d1856d08e2058c216923313f218e403e851b09c203fc25686f70e520c8c89f832f107a12141cf91ed23c245a2191c4710ada058c2708729085a137c91989f90c7201f428d801d01fe12b437b832321160f5c162928286470c8c8f643b394f60fe45264323a5a2478423b41638646058c00e842b0c86129c919863102d2026404d8637164a132c00f86d908e215b435183b31bb62114007905524750ece238842b0c6e0c8c0b184cb0c2215b436c801f094e2c9400e8643246618c40b4809b01321a8c0d48c6901fe1c9402b824f070625b407e83b292db386494146a3981a2dfc3988ddb065625b22f8c81b23d910ae1918163094e48cc318801d030605a404c809b0ada01f423884cb003e1b6425685f10e62376c15691ed08562e4c968832b23c917c61918163094e48cc318801d030605a40d484710ada01f400f86d901fe12b42f889c115fa2c5c3f882c7091217322f8c631030605a40d480990ada195c03e84ad055a173441e832f09160b5c8ae83a7191e25d22e6d1ed08562e4c96845179ba20f5a289ca990b5e2a02191c3230db211c4919856d01fe1a8c59286430c6e105c60888452546173428985171bc61f3c72784cb095a31ac2f845cda4ae136c2e6851b094a1f3c318859d02ca0062351c56d01fe1a8c03e815f20c11a8e191923301fe1a8c28985171bc61f3c60a8e4fa652167260ac0ff06461a8c2658de3182a01dc23886d9246615b42568c6b23da3b3495185f18be2059498c80928be3005c2f891608d4711c42b680770cae0c8c91980ff095a495c26d87310a3600743e78fbb1c9e05943518ecd23d91a8e25280770ada44fc98a832b00321674351920f8d4a1222766c81b102e4a1c8e883f91d990c8e36c8471246615b4391925709b6007425286310306059403e8e4f0646105c60887f90fde37443f94e4f8db2422c941432388e21c8c92b856d2466136c318818300fa146c0b286d901fe12b437b861923da483c19187a71c9e497e5208c2714dd393e95a8cb719062a0219ccb990de613b4545432388e215b491986310306195c03e8165094a0c8c19c80190532479219cc5bf06710c8e3fe83231c9d483e2b686570d1201f439184db094a495c39284ad0dee116c41e832f227e4c5424480190d4a079c2ce91b70f4e497c70a92bd105939fe6298ac69bc31acc37844718c7a03fc25686f708e24c9439584c902c637849074de3a652146a6e8c2991c9d11c631e93250c66448c2fa856d095a1bdc2388dd109921cbc73f8fc11bc64b8c1ea881723be1d843678ac7155a29dc1058c67184e49b47e94e7f894e2bf458b851b0f4e0b146078e7ea5eb206c1f48a689cff4a148fe8aec9ba318f499286330ada03fc25686f702c630546e88de11f82378c97b91b123c24bd26f0d12305424caa238c63d264a18cc891923301fe12b437b8471094e1324318872f1cfe378c971881723be1d845638aad0cca37845d64e7f865e2c5c6ea82c71cfd11c699291230ada03fc25686f702c630546e8913f04760f641eb8167053a11c211dd13f0542353411d9326a64b18f407f86f709ae13440b1932526564b8c996cc8f07ad4cae8918753265318b47dd5327865e44fc16b532589a218cc891856d053a0a848308167131a249c4be8c7512554c7689f83daa5732b3452e8b9314e53f5e0cb8fd6a46748cc98e8659095a4ae298dcc53149148ce98e863d263618cc9195323959a29f46488a18a467132426886f7246537866f08de2a63b4c6c57e87a7263a)) (q (ReplayFast.packedGroup 6 0x2c8418d854f117e32cc5094339905a0ce46af84351a9d24a630c87bb109a2d94415881b0b0600f435987bb076e0ee469287491d4e17e424d853113b623047b046d58daa03fa36cc6f70b9a1c9439186d9121f29a43d18aec8db3186448789f714ce2b7c8fd87bb0db1243e30c890f138e28e45248fd304c21b6634486d8921f332495f46d999b61b623d1ccc914a1173619187570dae17343d1878b1bf61e340af87371616057c0c790a707b210d4487881715ca46fc4944b0ba27e2f324dec40b16151e8e2e68323137a15c43d149bda4ba33b416482d507ad173619186d70dee1e0439287230f2e2f7c2e687372246429c634490f95da29fc5828a508b9b1cdc89186f70fde10d42e647ef82be2cba1e9ca9109da2aca191c0ff06460f4c3718bd111ee150c5928dbf1bc5150e39287ef133a1d3a1e9c54307a6243c3939264921f0c8c07f86e317a20f4c4ce8637164a0b4460883d7089621122a1c32301fe1b8c2a187f984622c922a1c32301fe1b8c1e98731121e1b8c5e8899d06e608dc1688c11217a18dc4228543012e024c04a897d1056167633291608a87267411b82d1217a26f44da844f089a00621e9c32301fe1b8c1e98ae10d66243c37b83231ffe1c9407f86e317a229443918a93159e28dc4ce823705a2304485e863d0ff21fbc4958aa51dc616746f485428b3b26d422b845522cd150e247897313f615cc2a1859d09c61bc455a8e111332199c6144c15996e2ac21e9c0ff06461b8c1e9890f84562c92237c82f16ca2dc21e9c725064603fc3718bd1181a26747ff87230dee08dc168863d217a0f4c4878ffb0c5637a400c845508dd2f4611a8b2487a703fc19186e31ffe303439187250dee08dc1688c110c7a1fe43f783d3121f249c49288f311be243c4c2897d124626244268c5d16ca10fc2508c1487a708dc168899d07a626d45e88cbf8c5a0f725e8c45502d126d611b82d122010f4e2a1859d09c60f5c21a882f109a2dc2191c0ff06460f4c4da8bd1160624ac7908ecc936b423c15389b50a82151c3a7822b00fa1f4c0af920125cd2f461e9832301fe2f443718233046a08b47e38f2116063b3465f922d012e024c04a90a7224615048cf865697a30f4c1918bd11e43410c3148dda997f2c0c766922d130215042a382a71e4208225e8c3d3064603fc3718b031d9a32fc4c0922d15ca0a9c11585410f6201f4416843517a132fe07f832307a61b8c5818ecd245a32fc2a08547054e3c86115874f00fa1f4c9008bd09d9b059c8f086311b7e48042a0854700fa3c8400a4cbf81fe2c0c4918097012a48b401087d30a821ec43a7882d0542267421a807d214e09dc0c78189184e365c4c24b038a9212ac3a685991bb526d684782a70412151c3a783010fa50f4e191925d07a603fc3718323046a448c8538b95237e46f440b8cbf0eb629dc56387fb15590f4e191837322da33c4581872706460f4c91990a7248d0f4e5818727064603fc37b9233136a089c1e983d707c2206c8f243d3a3c20f4c318856320c10f4e0af807d05560f4c04a82f10a7a12ac85384e3260a3b3491ccadf19722b92919cb0301fe485611886e2a3cb2b7c5728a9117f22aca8f0c1671f760f643189123214e063c8bcc5630cad45b632c8b94a2d30a1c1eb4b0386462c0c676c37319e12c0e4da8323160626741eb83e1214e0dcc40d8bffa37e20aa581c99d06e60b444a249bd9606025a4dac0ff0dc50c8e07f86f70e4a1c8c19189bd15262ffc32c8ab509da3e3461487a7136a38425ffd0952012459c0b28bff0dc608d411686310a82152403e90611e4224aa5ffd0952012459c0b2845725ce1b8c237c99d08de08da4decced0646402439280ff137a1b8c11a822d049e2ffc0dd81b91b420d841c14bff8cb2402484a8019002a2ffc21a92d902be104c1ec5109875a32ca4dec9bd17921d3a790c1b71e4142a60c783dc9e6f005479b4ced864603fc67686e3046a08b485481650c62150422b9060a153402484a89f522c20064853919f1f2a199496c4f21831a032a69bc5cf111933b61919009212a1c9407f86e3133a1d3c3a987a7105a10d42a0899d19da05947908d3717a2195a804c7cd2011429e31a924c99db267400b8ced046d42562a387cb0e993c860b2846f214d0c8e790872315261c9451b8aeb15c225cc4fd83230cb21bdc82a8ab5255213b46a1823f02023e346588c290f7a176c4cc8195020a068450d905f14fe45b41ca846907460f847ea505f889645e27ebd12310361a3c1578fd6a0ab19649868ab49f4711349894f2186461c8c39286f70cb2393e415882f17c21eec4f5896315162ab45178cb109da350c7908c2892eb0ffc7aa447787fe206a238c82f10560bb4891881b0d1e0abc88443238e4a03fc191847115da11dc7278a5088ef448c613881b14fe0f8423b447188e20c8c39180ff1c9e1bdc4ba92e29e43068440685db258925d68918817055e3e8c4f589ab12c62a2c5568ac7175a19944ba8f2118163dfc823c7c710d93e8e3dd884d18ba2d943b3897510560ba44ed89531482362c7794e4f8dc608d48914dd19f76448a69bc3db05a2448a191c7230e4a1bdc238832318d232fe204844b073e427c58483d717d60dac6cb8167046a08b407d812d055631ae17c838298d331a455292a915262ad45288e11089608fc27686031862) (ReplayFast.packedGroup 6 0xf8c0f8835b115e02ec14440d381a6150c75540d3867229fc2a18ae7146e0c5457583950e6213fc57086b30f5226ec4b989fb02ba1bdc5288faf0fca32e458e85590aee1d5c3af83231bc629a48bb83e11c520cec7cd86890c66126c1ad84390b62034c5524543867205743c983230e4a18dc8bb87930daa243a19cc6d502ba36fc3c486e30ff21b540ae8dbf0f121b8c2a18d4f0672116c03a8bd1164a18f415792af249e09844a18a3914ba479c52c85e91862199469d80dd11050ce619c8de29b7f150c0ae8dbf1d9a304c41d91b517293b366df8d4f14ca150c1b992ca9b7f05746df8ecd1e430e7c20f8bd106d13b362a18dbf1d5705746f18e4f8c8238626f4ca5719b629b26dfc15d16ee36fc6f44deda58228e26dfcdbf02b937a62a18d4f02ba1bdc39884ff1bd2304c41d92ad255e098452e90f514b137a61b98e091bc64ab4957882b07c2384c1e892c3034a4c3c174898b143e294c35986ed062a3ebc2c187e508da1564436868b1bf1378e6088637108936fe36a92151649353e0ae832316ef190c4f0454382ba1b543c98543121f2f4437145cd8cca29ba2a1c15d0c6e1e4c19187250daa150c1308a6114ba1eec94b45438f261b8c2a18c1106730b44592415d82ba2bb42e6833924ba243c5348b77073e4c225bbc6d516ee2c0c3718235045a438c495854100fa03ac0c7836a95f31e8c534415d8daa2be46a7815d074233b20aec15d1a9e1b5419c8ae90b9a299457187b115f2293455889f3136625ac4168c0b1ec2404c3ab87730ee21b8c5908227046205b48ad90e29a9f2be40ae83390b9a29944e68a4d15c61ec436a8cdb105629ec6df91b495f30ce40ae8ae90b9a2be2691c10313a12be65328ab115c62b7435987b113e626cc4b5882d18162cbc6c048db875633b23c5c60d15f1057646d83390daa05741d0878b19db08cc6f686e28f1708cc94d83e10e4e1b545ee91ba82bb348c46d85cd0672057236bc10f00810de64ed899b10ed057636a8d4f02ba2b943d8882d1056489c6df91be82bb1b540ae87a706f22c0c371874f0e9a08d411680ab0a8201f436b80951f3203ac93e46d7905233b490143798eae1b5c3c590d523d63b4a0aec6d5105a336c21a88170eae2c0c3718235045a438c2a0854700fa357c0ae83789b7f0e7c5bb8cec9a9f1bdc1b983d1172a11042218d4f12de27dc51a8adf1dba1acc4268ab30bf231544e84d4f972a110c22083730dee353c70988171efa110c220875b1356258c5568c0b1f0d353e1b986f713de259c5188adb1dba213455785f913a20d0c6924d238b9a299c46d833914c61ec436a8a5918ce297465d8ced8dc608d48534b778dae1e2c83e4b598d6a1bb246dc5cd06722d64676872724a2236c1308633249e27344c3893f138e4944957924916ee173c2208443174a452246dc727255e1b543d8882b105a069495787b1147220b44e5898b128649246058cbb208a1b8c4ce8d8b0e9e1d4c2a387d305b22bfc4338b2111b61dc4582844499db173419c8b590e62353c12886f716ee33b44db89f715222b9455987b11816348a5bbc82d16ee0cec78a4ced8b9a0ce43988d4f0dee33b44158cc91e2933b612888291992271c4c38a3d19da29026a7c2510dee295453187b11396262c416882b034a29642768bf70cee1bcc35b82e910a133b633b8d2296ef20b478a8eab07de404c3ab8cec96b3173419c8b590e4e2ddc39391a5199246ea5bbca5514c629845fc8a5896b349449568c35255d0ce62e686d50e460ce43c08b5915262ddc3718235045a438c2a0854900fa24ac891815d01d62a9406581011a6e2ad25bbcaed14d21c943c086d514a20cec1f786e315d628dc528838f16ed2d6636a8b5906721e0437182350b9a08b4871854100fa448c2a487231a9e08d43c0822d21c6150403e85491b7e20b43d3874f0156459404a837981d6063c065837906d536fe21a843b0f02438c2a0807d212a15246af80eb02ba429c2e480cb06f2044c1b5841d21b9357e0498985012a0e7c9594d4f94aa242c52b8a5902ba03ac2768d4f01952d662e683390f021c945ac8d5f15d11b6642c89010db1357e5268a6506760fbc519810b19db4b241e24b598b9a0ce43c087230e4a1b5437b8ced16b228d46648a1c9a4713b44168bf70de6110422190a496b32d646914d4f82024202691c82d086a110c21d810b138e24fc51e8a3b148213b45fb8c0b1abe1bcc35a8101047e26641c18103074e2802676c9431316272c5338a55143e28e452c8b59071e302c2768bf71abe20b441586f3101e1ad40d182431332022c05a88dd06b60fe42224c69871e0e645004b598f4e2d6260ac39900920414302819902511b66285850d0aae16d219cc6d90b9a1c8c39287d70dee0ce45758a6915da2b8451b8a9325522ad41218cb70f7a206c55a84ed07c20fc41f483f314fe0e7c1b4836b041608d40668c1518d2286c7ea8aa51c2242040d18c2898d304146624c1594fe26ec4b989fb15fe022c59088bb0a9e0c6c65988bf14350ce639186f725c61b642e687230dee0ce456e8a8f0f763052597c3f107e60ee47538e5086731c8c39286f7067224a65178a230f7632dc51343398dee1c8c39287d7257e24a45568c0b1c9e19e440d8a8b12c626ac4f583e107e20fa41f98d23073e0da4105823506721f1c0458aff1176))) (q (q (ReplayFast.packedGroup 6 0x304c487c787214d0ce641481a50dde1bb41218eab0b0613c443b432381a61cbc3eb86f706460ce45688a2f16e2243c31e8adf10561f1c5f08963135627ac27f873b0c662b1c6a0904923b701a459091bb92022bfc2d98fa10d25329e37b84ad194e03fa8d2cb210b660734348490f945e2b447e0890f181a29dc7218a61234a20ba762cb211ebe3b1457f51a5882a10d484b8b9f02be059c9418f77858a3dda487ca9d15be20bc41587c717c2258c4d589eb068e1cec752915b22d22b1c4f589ab12c62f84417882b0f8e1cec752915b121e29da8b6cc8918e2173c0d080bf0bfe022c4e888dd068211128b4c8171a823d5c895881aa2b725348164b71867228bc0698ad112c626ac4f58fc10e5e13fc37b8b710c6e30345638a770c7a2a741ca866b0cd21994880882d0f8e21c44768f691e1e455e8618930a2030e543358669105210f476e90d710e224c410b82bb0582217c13489a100992dc656f8a2f0dee44043198b70a203428c39d8963135627ac54e8ea522022ecc86e8aaca203258c4d589eb10521bb4556858321bb19e457f90431641243e39d8cbb121d435e3358f0ea087406c40d4f698016090427a86f09d4b12fc3ba86ca9373073434a48d38afe40d219cc32301a63f0439784ff0dee1eec19c88d31056270c4c189b9181a2884623c7bb233221345b28583087a06940458871115223b4123849b21ad26e66298a3491a71eec7e084ff11a60e546238c0d1056273c1a389b8988f0e146368c4721e627da623c3471f8213fc4dcc61916ea31744dc884c91a71eec1a38619233220ac5ba884d188e205460689b900b60164052805d0146029c4e78efd08da336c10583e1080e272c839836911a603341d1812b1ed126e65b281a50b060904121803b0f7607fc4388ea5115a23b466d849b1372204a623cb65109a2dd43dd91990482090c4158347188e116c86e8ea5834a160c121803b011621c446e88ed088a126c8218812988f18646238c5313ed311e0d28583007607fc43888ad11da126c4098c47137326e403382911d49126e2c185f9093613d286ec9f7214b0e7c879504386860efc4cc84991671311e1da83b7188e489a4dcc8c1115a26e219cc7bb0646034c7e086f70c32279c5168339181a4b84426919516ca160c21a81ff248a230484b82870e923a9c24c85308673034c51687bb06461cbc37b8339105618cc8d84339868e13fc19c4ffb907a22f60f38c0286732a6c56b89a713ce257c3dd8fc1105621348ca8edd16ca160c0ff81a51dfe21c440988ed067222f41db881a86732a6c00480b918ca13d2191c0d31f821f5c37b8323102a0ce44f589ab12c62b445248a2f1ffa0864367863d0ab62a7425b8c2d055e2c92616c38f0ef6244448b886901ba3bc4616835c9f3708641c786cf096e3ff42ad81331f0e1f147fd843f1f353fee1c7886d12221dec0319127067e09627cdd0c30ef6244448b886d10d23e841fb84689f0f08641c786cf096e04cc755cedd0dda1bbc415882d0b0606940ff89991dfe42226a7c0dd07ee0d7a19cc323181a0ce22a1c84d0b0631744ec8c4d16ca06941748ef301163afc46e844486730c8c06986f70c7a31745b282e90f7620ac4268583007638247e086190a862dd419c89c7143a28ec51f81ff1dba10ec62688ad11823bfc40989b9917a002429887410e921d947dc433985d206942c1803b13b20ce44e18a2510da022c62688611152037401782468673276417485831f96042c7fe821906711fe67dc87488a873f042a1432381a61bdc191845b0ff226dc4fb8ad715be28d49158a4f1056466412189b910991fe6191845b01a63f0439784ff0dee1fe42f18d4f13d6258c5688a49145e3ff43bb877523b62ab47558f219b1601a45ab8ecd91ce1302755c6650c662b1a6f1c82b0dda20b40ff84911b7f238c2604d4f9f82314c3dd89e7134e28b4523882b109a46544dccb650b0606940858bd88ff33f043fc89eb1356258c5688a49145e2a741c78ffd04321ddc3ba91db13722c6e09984b71635243e60987a7121d2c6e6c58ee310d22194459884f052a2c6a609c83d0b8e2dde7c890a6921f20ac3768edd105a160c0d28f0e8ff33f0462985428dab112c1eb45438f76257c4f38a2d148e2a6c5558c710b9e20ac19f8ba50cf2317442684f11331145e22591688647034c7e086f70c32145c19189f715ae2b7c9138a7d146a31b49158a4f18ba21348d183b5087a27647fe8583067307fc3678763115a23042488fb90a622ce2191d1d10646034c3dd882b0c660ce2191c0d323a20c8c3dd882b0673314c8d8432381a61bdc8e885170d1218643dd8c5d109a20ac1748583034a0de45e088171036314c3b389e713aa291a144d15724264a6a0aec395072e27fa0a3c7bb14c1034e19c815d0daa034c609883b028e1e2419186e317a21fe48bb414782ba034c790833902ba034c6068ae715c21ea4609883b159e116c4dd897313f61bdc5288d4f14d245dc19d82510e4e2a4c2d78e1d02c64a4465c8b1d09d60b7418b88b5116e21b459083ed028e07041e381a50d25034e19c8aeb02ba1b5453f80d30f120c8c3718a6904162f4461c8a5081a7057436a80d3051208cc5bb86e285130ce406987271526094457086b30a862b9c53f8aeb137625cc37b8a51253a32e458e84e71a9e29a461c8e290676) (ReplayFast.packedGroup 6 0x210c3eb882b0be21e9c03d87850a82170c811d1c3100e0bc43a84b778d56085c06983230e5e18d45bb8385072a0e3c1cc92f722661a0c34092b32046273a899c63525a244cc4e352f794da28fc504883d22ba079c246832f214d4ace9599023907a171c41587a70c72408a959c98f14de02442e78ba505b23224409882f03424aca968c6ab0dee4934919882b25a21e9c5b88a6ca5a320ac5f0882f0f4e2dc45378c890b9e068440992b390e202fc4438108a04734843514f9ba2ba4acc58445f188b61aac9268b750e6620bc7cd873b0be12dde06983230e5e085c5bb902325a229b496ccca916e14b4637b92330d5649345ba882b17c220bc3d38b7122da29ba965d08b25930f64959c3d702be403a5bbc6350dee2ddc8f250238dee390c91986ab249a2dd431a90231546295c824873b10562f8441787a7086a10fc57f8b2102da348403e8ec91f760a840b38b171311408e22d86f70d5649345ba86350e661f5c811873b0be2455a811c6f70c6a1f5c7cdc45b24661aac9268b750e662f8441783390be31f447cd8a4e867341248ad421781a60c8c39783390be218dc10b8e9d9d3a28aa2e6c82d0f8e2bfc4368b21116a0c6481142178c6e085c1ca8c0d0b99085e31b821725654b0e6068a6ca3db10d421d92bd14ad44060e790fb0d2a155c8924eab8cd648cc355924d0cd22bfc46188e316ea1dec590912516a6073426084910dda1bc4414825308d5085e31b92790dee48cc355924d16ea18dc27f8eab00c6019c498821705763cfc13484b722024b04334866b04b221b42ea885b009a03442f4510192621aac9268b752186440495f4eab8dee18dc27f8eab23da4b066068a72a3db1bdc27f8eab23da12fc6418aa8a3db1bdc27f8eab257e2ecc8f652bf886a10ec52e92bda2b22c928f6c6f709fe3aac91986ab249a2dd48f68aa89d2f3a5c41682df05d2098a95ac20f0d9217bc2f38179189d17c619c80d306461cbc27f87d70dee17c449d8983138628d495a8a2b2092205c851877724f94ad6512868913861bdc30c92b50dee428c82486891386260c49d86191fb648ec5d990dd144d4ad65108b71214e1e9c157923b1059435e8519049129a3f6c91d886916422ecc45d8aff0632066423545f18be20ce406990d70e5d4ace54c92a98cca2a52951c8fb02ee4a2e2d986948b9b173453950d78fae46fc93c873b20921bdc91986ab249a2dd427f90d7153249f6334866b15fe21b459088fb0b66206c92ec1770d29435e39d90490dee48cc355924d16ea13fc30c925d1d5748cc355924d16ea1994334866b21ae3aac43852798152029492fc69513c5497691d8bb321ba2aa27c3c6690cd62bfc609c94d164117c6069872f0672196419186f71f0e0d1c31a91330be248cc92e8a7d0fa20e54609525d907a45745b887f10f961f344fa924983be316a919c2430f8e43da3e8c435244e422c1eb8d4d07b20a8411c87d106dd304e355924d16ea455c559867715462acc60991ed8cf2407c5914c13954612fc8f645f18dee304c2f851338b8e2ddc1ca8399139e48cc4df4b778dee3bf41058b7723d6273a5bbc0a7014a2ddc2354c13a0921bdc851873b0d5649345ba86890c3248ec4168bb30f4e43748948fa116e244cc5b88c1314dd403e150807c98271cec37b86ab249a2dd427f894d08d22c8443083e911d63da4745881310ea02e42f44b77814e029421a843b08da272c1f08c1307ad17c682490a30e762dd434486ab09fe18642f8882d0f4e2ecc4eb924d0b8e2a5433c8aff164205b4690894d16ed17c64eb86ab249a2dd441481a51dba1bb42c181ff10ee022c47184f113a217e446e8813068611144eb873b16ea3bcc26083fd0be13e1e37b86ab249a2dd439987d723ca403c5278aa31f0e3e6c3d38b7114f9403e37b86ab249a4924807524d807a00ec37852498c321a2439d923b17661aac75290a316ea13fc86e8a41248f1aac752873b16ea08646c586cf1642218443284b711d63da47459089109d48ee3558ea521462dd441481a521ee1bb401d8583225147964e3838f1f9544a686e8876a01f1bdc85185c70d5613fc51f930713ae3ff482486cf0eae378c3d38c2716ef29b441e8b768673034c191872f145a0ce476dc637236106ce3c18b250542105c58b90bd1226353484a900907ba06cc00b433995ae0ce454d89a713ce257c894880d248e3b6c56286690cd6205c40d85e70bd22bfc160855b201d3b6e92386b70d6a203430c923b23ca3b6a923c2d90f8e20b421a8441087a297c53a84091612427c1cf81651a424254959523b8cf22aaa76dc5c70d122a6c4d389e712be196427f887710e2219c91688e5109e225c0318067098617ac0688a1103a6183c76d8a75072a4392894d129236148ce3078edaa253186437b895f13ce269c54d8689225220b43e38bb3155648b415790a6a1a70c3c869522d9536269c4f3895f21ba49e490ac55b102d44a641481a51dba1bbc37682430b0607fc43b8eff13a2204c05c8c6486732b5c54d89a713ce257c37b8a470672203435a86b71b16205c771881b0bce213c1ff9128a3cb302c5554c138542429a19cca9b134e279c4af84ff06722b146c586650cd219ac771881b07fe304c3e388711dee3aae4768f6898273b7437782431ded0ce64d389e712be18643448c2714ea0ce441687a716e3)) (q (ReplayFast.packedGroup 6 0x46d432c8a4d15d218d46d9883d16e2429c3e587cd04763cdc53281df07de300c93a423ba49208ea2f8c43d22b50c8e10b80d301fe1cbc191863b0f1618cc2f88a6516ee365a639c0691642240463952c98f8a13cc3764c7395fe16cc6394d979c8629ec8ae882f086a0e7c6fa8d9706d607ac0d591f70132093c1c14b778c6646d22f8c63b25962ddc3e587cd08ae3cda191c21715d2034c56a8a330e5e1bdc5508323259229942f88be10e761aac75292f793e626cc4b591a5105d17c610b80d315aa28cc5748aa10e5e1aac19185f115961cec9648a650dee3a944f989b312d619a4335923325a32bfc7c18b20a593102496492cb16120f5c2a087d102ca0a9484a8018a5934254924c44d089e3cda2f8c63522ba20f48538b71065e1f2c3e692491e6d0c8e5198a7b0be20c8c811ce4314c90c8e1918c9f259601ec2a085c31952210c8114e9d88ae115479b469195fe16cc0e38690864718d419145f18be218d48da47d1a11e059c4bd45f195d21cec55086ab0dee1f4456586690cd63a942f88cbfa59633c44f989b312d61f1c57f8b2102da195a3e8c3230be32e4c5324323a116429c1508b17217a0f744bd862d211d085e19182171d3a085c31e80d30fa232fc19182170c66098452f863b259217c43d3882d086a08ec89152c981a61f4465f9211948e2b5c8f2cc2714e932fe3e880d30646085c3198ac515ae269c4f3895f0c7646c46a0882f086a4b2c7ab8a5e969f0a7c90847d1842e18f419182171d3a1bdc06987d70e5e085c65f86330fa228d45a78a2a9f3720bc21a92d0969f270c4c1893b09fe350482490a317c2476c15791228fa31bdc06987d70e5e0c8c10b863b197e03fc3198b4f04c21f5c31d87d109fe4794417843525924b448fd92330d5649345ba8f9aa5a318ec93e52c994ba49f689f92c8969f1bdc07f87d109fe457435586f716ea4934919882f086a2d3c566839f1d02365a5a7c82f17c2412439d8b4f22163e6e39d904917c235048ed4b4f886a3e6c4f18a5d1ca205b41cf8b4f00fa26c41628229162e25f23e8c7d1146a28ac5108c9113fe1e2c6138a1c9827362c59147d18d56178c27f87d104c2382441587c50f8e2dd48f2924d182629cc51d8a7d1b1641247ae91da982720bc21a86ab0e6610fc57f887b1186304c5668a67149e468c7fe8f3f25a2156c19f92c90ef60f84031830f006226840704c13a0921cec60947d18f161aac5ba924d17c220bc21a87d12596412439d927d139e4694529527d9c8629746488a029af3448c40d82a11af132fe10b863b0646085c65f8e9d8f0e448a65fc2170c6632fc74e4f0b855e01f2755d0491fb6428c7c34cbf8d56034c3978323042e18cc3eb86f716ea49349198cbf08b63aac78588290dda46fc39d904924fa278c951c66513b549f62c181a5011623748d284449e1748cc355924d16ea448c15791bf24f22ecc27f904910363c2c3358aff10da4a8c5904f0b94ba0fcc5908f0b15fd3aae89f85f10f4e378c41645f1a27e17c265fc6f724661aac9268b7501a61cbc10b863309fe1f5c65f8a7d14e6273c39d904924f932fe07f80d30e5e0c8c10b86330fae1bdc65f8eab25b320a48fe4eab872a455c9618eab04c247ec6138a389d57178c39984ff0f163aaa961c0a5014e11aa755c39524661aac9268b7525862b3450c91011d554b0e8248b931f0e297265fc3950646034c37b8cbf014a029c8f2846b2116378e21a92c8997f1bdc91986ab249a2dd4069872f0646085c31985e309fe32fc21a88292592422c8df873b2092378c7c38f3f0432291265fc323042e20b43d38fd922452dde84585f1a2460a8465f8750842f085c06983230e5e17c43208b7725b142ce2f3868d0aae4b0c85952d9905e303421a91a124892dde27f87d70dee18dc5bb92d914493cee00a8f3aa5b328ac4e189830d5620ac5f087c7248d2dde31b86f716ed4b463558ffd072a0d644ae8f3f07ee156c73d52c38f8a4b062bb86eca1672c942f4868f0d1a0abc85952bf8aee1a325bbc64116ee4b0c7218a57105e10d48d04b7789fe2ddc88586ab10561f1c92692be96ef1aac41587c716ea49348858b76a57f2f8435587d72582491e347868d1f4221b447d85b3097e15643654b77905e2f8427f843f16ee4afa8d0d2c922b246825bbc86d10b60e54592868f19220abc231804d1e1e083c13445f1842e034c191872f09fe1f5c2f8895f13ce269c56b8b77158a350440b881b10562f8434682c10f8e15648ed4b778c6a2ddc96c8a7496ef390c52f882f086a323c96445f1842e034c191872f09fe1f5c37b85f11276260c4e18a3516ee28ac6a09049102e428c5f0877723b52dde5bb92d914412dde4e18983127620ac3e287c71fb60ce441745f1842e2ddc8858b77042e034c39784ff0fae1bdc2f889971546253c54c90491a821cec9198be123b544ce5f08e51105d364e47d85b29af744fc6bd45f1842e20ac3d383231b261bdc069872f09fe085c5bb85f122661aac5ba924d10561f1c3e2882f22da0c8c559882f086a1aac9268b7520921cec9239169148a3e6c959ca5d234b3e0c72851338d562dd4926882b0f8e1f14417916d14fa29cc824924722d117c65bb86ab042e034c191872f09fe1f5c37b8b75249a48cc88585f115462a647ed904917c220bc21f8aff10da23ec8d245f188b6) (ReplayFast.packedGroup 6 0xd1c8e1516f95462a443558c79130a0afc25e8a6713ee26dc4b7861922de2b34334866b0bce3c9e40885d51fea07c40f990f710521f1c1e683c510ce05cc793516f95462a443558c79057e1864344916e996b09e414d86f7233e429c40d8817058232d2151d0950546005a8cfc21704f20a6c8b1919f10360f848ead1d50a8201f40c6873704ee0daa8b1c01f22c5467e13c881b0dee085c39483470536429c40b919f07e61dd416083e1243219a43359225044a1cdc91bc225235d489601a88f311be4b6a90cca8712b62a644f189a312fa12f443081ef1d16179a8cfc77514aa295c52e89431316272c897c4bd1d5617bc0bc912a85471f341514e31907a2e1214dc27901a6085c14d8ad72362297c7188f0f9992291a718c633065a01dc1178c8f24160a7e1d5883d170a44a41b8912f01f50a6e14d8633053e46fa640c5490956320469a429f84f20a6c31982af042e1bdc14f8cb59036205c3ba8e310cd219ac65a8cc907e6271c49f898725b532d64a18cb49c6329746648a44996b28e44c589cb1e1d0a7e1178c8f196a0cb403b80ff0dee0a7c2a484ab1a6a138c3d38bc685370a6c4e0429f845e323c11180951c61088e111829f05ad0a6e15782790e66085c39482510fae1bdc14d919f238725bc4db8a911546293c35584bd18f2179c10985d50ba6213c7458b27122a216c2f7877b01b6470a8e7c04b0a1d467e1968659250a206c41e83e1233e1524912909509ba12240ef8018a33f4a14196919f03be1a9489791ff219a1f2c3e68016a33f0cb4942883d10360f848cdc3a5091944be0ef86a5225e47fa894c3b103ce1232866c90b1992248a14dc6190dee085c128872904f20abc344834722de08bc1968c8f219a0b5c14d9095225200628b7c96f136e27dc5488aa314ce1aac25e8c791906179c4088ff503e207cc87b88290b0e1f1c1e6819f10ed43361178689065a0abc32c8619191e0b5c14f829b1c6243343188547002a44a60c89129107a077c5c25129a2524a2452b5129a2de1aac92690a316ea205c3ba84bd1c2a44a491d8bb2a2df29545c98a6aa19b031c1b74e319216024c04b803f00862e4c13d83ab012109e606982170e5209e43ab8787224632ec56b89859522433455142798cb2034c10b874b04f22b5c4c291230476466c523498581a609e456b82170cb21d2c8b78a47233e206c1f08985054e0a944898e3102ce195c2a08630930b261485e865712261504847519b80f6466a8cfcad70c6a429c3a5919b8542309c40d8a7507c24c9c85e8223122545be17f91b0a153063403e4279842e1ca437b82790c66448c150919b0cb2448c11d832d054201ec157874b2152059c8f090bd0c62102c2a388430b92201c22b912ea15325f4491803511be23cc4c086690cd64124787cd8b25b509e637b82170e5245bc13c86ab249a2dd432c874b21520a9c1528e310cae15043188167124626244be892511e62604334866b18f2428c7ae82131e1d38c60c6815f0c62151c71889810126467a718d1e11c620052854c985239e195a4c2c15f215109e632c82790e97152484a900902d109e610b916f13821d2c3f8827504f226148e9c0792339261603e908b031a0dc23a5c6ab042e1ca432c916f13821d2c1d580470812261415391d30a822f94492803f0086486463c51d38812255403e49859fc20f5c2a0843519ee1d423a5d16f1382474c15282a722de210c37b82170e521aac9268b750cb227043a585410ad218c440387cb13091d2e03e874b02be18c23a5c0d30a8e1d2c2e49236a3a73f848e7c5410ea526160b381651f2a27d44798eab13093f867f0807ca2df085c39486f705fe429c355863505420cb458b91cf22dd466e1118ec904121e9c8cd516f85422c5c8b751cfa27e2cd4023516fa2de0abc128896f136e27dc5488aa314fa293c63c84bd166a0e2c10985e707c220447458b271d42277442d88612387012c2ac850ea2df45bc8c5ca6d184e28fa8b7cc8f166b0b5c85e820b044631e449242ffa14e08ee208832d054208bc16b4217842e08ec3cd8b24842f085c11d8cbb15d108ee10b823b05fe2cd4852ca6523a63e6e6068a7a966b085c17f8add0f762cd44154d97964a0cbc8c54b779cde1a34590857711fa1a4259ac21704763ffc8da42ff8476303410b823b05fe29ec81182170476190459a91a10376115484a8f36966b085c11d8641166a468217fc637236908ee10b823b05fe0c8e6368adc85ff034c56a8ae915ba1d8451986f705fe29ec1918caf14990c8e8528adc85ff2b743dd8cdb14ca034c37b83b515622b5456e87bb15d21cec35589f3136619dc33c91cf087a2bfc45682ff1dba0a4217fc7610e8508ee10b8a330646293411d8b7705fe3e6c5328d9704c13e6e17f821704762ddc7cd42ff81a61cbc10b832314662b54526823b14f626a4532863323760bfc8e18685037645ba8e1c8430a8e1f2c2de858d0ea20b0c8e151bb966a47845b887cb0f9a3cdc8b7c1651ba12dc66e6916f12f52cd622b84551e6e151c3e58b350ea108ee10b8323149a2ba40698ad50d5628cc4f989b312d61cbc27f87d70dee2a8411d8b7115963a9439d8d8b1bc72f84415806916421f1c8dd4b718646034c397821704762dc45268a331b2f20bc6cb810b14c9365e31a913f1bc620ba5b8c2171b652c5619f8b148477)))) (q (q (q (ReplayFast.packedGroup 6 0xb26bcd123055e442c8248fd7256534464179227221611c495c4cbf9d1228e24c9c29f04f21bdc4c986ab194e2dc4415882f0f4e10d46e6898102ce37425b8c63f1901264e14f8279105e10d46bc49858c660a7a4bdc0a90146276c276850c85ff09e410b872915220bfc4bd8a3d199229524bdc72914aa274c4c9894b105e10d495d8cbf1eb22a1a17fc2170e522a4414f82790fae0bfc51e863320923d746c5894b13a62a1c4c98de289c3112c93e429f8e6609e406982170e521bdc30c829f12d626cc4f98ad5151e2ba45508be109c2293425e86ab16aa3a947ae8d8b0426218443288f11d1614d4409833f109e139c25144e195d22a842708aa10d56299437b8be11d4a3cb497b44e195d21bdc3948a8f0d562f8425e8b551d4a1b2c15f875713e626cc4b5882b105e1e9c3e3843522b62dc42708a7a853f09e406982170e5209443eb86f712f60a7c6f987330d5626147518d1114ae332451f4d118d562f8425e8c79005241246178e15249a20bc3bb8d11234a28e2751c94b1326274c52a8a3d20923cb46c591329d0731644068f6a853f1ca414f8df395122a6c64a8aaa853f1ccc39482510fae1bdc355829f130b2a445518a4f18f2086c8e1429f8d561ca43eb86f7130a41245ba90a3249a2f84417910b053e37cc0238a99147e29b46a08f5d205937ce4178be120921aac25e8c79185e0afc19c8d1122d2291214fc29f1501261635587290dee18d48518be1105620bc4c2924d0f4e37cc023918a9cff309c5364df3886a2dd482486ab097a31e46178e15057e1d5c19c8d1114760cc489f883d23fe0f5c24485bf054a37ca688cd8b04262184745881313170d442f54985947a10d44e9899312963d7419c927d14d525ee399827901a6085c39487d712f6262c4db89f715ae2a44551898514ce1aac5f08c79057e20bc21a92271ec232fc4618acd1cce1dea4c5c97b04f2034c10b898b068e1ca44af89e7134e2a2452f882f1c8610d49228cbf158a399c8b44cbf8c6a39fa4c5c97b068e09e437b86ab1a222f844c5904916ea428c926882f221632fc52b8f2d234932fe41790490d5630bc3bb833922d24aca4c5cd1112f609e410b87290dee18d465f807d02da2f84415882f0f8e10d473f898b1d46295a4c5c6ab097a31e40149049185e385492687771ca2262a65fc2af17c220ac41787c7086a32fc4c58e43131e273c4a390492349262e4a1898b13960ce45294cbf865a32fa688c6ab12f60d1c13c82170e521bdc52a8d110c6a390c4178a6b086a39fe19883ab107a45742424d119502274c4c9894b150e2e4c7529168997f0eac20d883d090925ee10b823b04f220ac41787a7086a474c965429fa48e2a1a13cc0d304f22b54574829f121f314c56e429f84f22ba414f890f251e196489187872375243e14f912304f2085c14f82ff14ca2ba40698ad5055e18cc565904913e626cc4b5897a85ff08ec891429f84f22ba417f928f04f20bfc5328aa115d2085c3948a8f01a62b544f989b312d61bdc65f8acb121e09e437b821701a625ac4d989f315aa1ca45478ae915420bfc5328cbf15960a7c8534cbf8d563a9468f877712f50a7e13c82ff15d2270410b822f065a01dc14f8a6485ff09e45508ae9042e1ca454780d315aa27cc4d9896b0dee0bfc52686ab1d4a1aac7ae8b31897a2cc2627c5ef0bce037462742ff84f22a8410b8729151e034c56a8d11042e1ca413c8a8f01a62b545508ae90d561bdc7528d1f0eee0bfa11dc787047525ee334866b1f064694430904710591f4615090bd044625ea17fc6590e960bfc56586690cd632fc2a087d10c610a7e6478b93053e29ea14dc0fb06e109e606982170e52094437b861904f23f0414d89e7134e47245448b2f15a10a6e13c80d31f82085c39482510dee186414d89b713ee2b7c548922b165f31744268b6505d2160c0ff84e7034a21c44608b6f187a07e4123429b853609e45978216982710449304b2fa2461bdc5978c12996b29846648a4898270abc62989eb1356258c5309049214618cc73f86690cd64b42597d12318a62cbc15789eb1356258c5249049214618cc73f86690cd6304a597c41107ab08bc94d429b84f2034c7e082170e521bdc30c829b12be279c4d391c915122b4456b8c5d109a2d94174858309ce07fc45688c1102e206c3b48767165e14c43fc429b81a609e47e082170e521bdc14d8f0d1f8232d46298e831f822a2c63c820b07a90a6e13c80d31f82085c39482510fae1bdc14d896f136e27dc56f8a91154631744268b6518f212f4787429b996a3a0c75283b5068e0a6c73f8c53102e2fb44f589ab151644bc40d429b8d120ed430c8c5310362a2c1f08c7904160a6a786c96f136e27dc56f8a911546299c63c84bd18ba21345b281f10b063c347b04e8398a62a721eacc53191e0f545458a9d075612f47414f0f85d207c478681fe996b314c40d8a8b153a29245aa84bd06ae17ba14dc34718a6205c40d89eb1356258c5458a9d0eea12f42f780cd02f20dc4895838521ad09e606982790eae0a6c40b8ad6853709e43c38757042e1ca48918817130909e614d912304f2034c65a8a5f15ae3c3c65a82790536085c0698ad724160eac40d83e123aa458c489822506e2063491b4cb5853609e439982170e5209443eb86f7224632d45488aa30d5631e44c282bf22de) (ReplayFast.packedGroup 6 0x1bdc4dd897313f61f5c27f8729146e0e548ca8b77135207341f386951ed211a24d4c861164221b447e81c7251516a656786f7154a29a453f89bb12e627ec528929d22ee0f8c19d8ee3135230e475f872913ba21ac1098a931db616a4627496d95d60abc534881514fe25b480bc3d50e5d25b656786f7154a2b6435589bb12e627ec3eb84ff0e5228dc1ca896d097e44048e285ef1436082c06691c092db25b473781cd07ce1a542348579086e3da621c8b0c92db21a448b877b164e1b3425b820b00e202cc4b64ec5968206cc80b8d4e8d232b8437b8ad9189a29444ec86ab137625cc4fd87d70d21353e0d98ae114fe034c56c86ab15d626ec4b989fb0fae1bdc31e8641164a190c31b8aa5055e2b3c6268ec514a24a74348cee3231a2a4c3948a37244208648ca84b716ee353c355886116420964474884911fa1a443338f689d8b1bdc0d98aa501a62b6462682af076a20541a3902d1d8a0f641ee8435058a42341c28469039e0e8c50d4ec58366034c56c83b5154a0abc57586f7189a0d1c81686ab028a059c762842b0e5d3b161a386f7055e0ed44dd897313f61f5c27f8729146e0e548ca8b771d8a07340bd8469019a10d46ab4ec590c22c84762886d11fa06943484b778f7a1bb42c18b76a05b1aac4dd897313f61f5c37b8f5f1cde406c0bc81cd0bd217bc34a84bd0af216cc54988fb0e5223a47458f69146d405e3c1874b164a3e6e7cd8f58968306cc5768c8f16813f5e40d8aec9f3718b40b3926912553e566478aec97cb158c8478be512552d060d980d315b21aac5768a7f15b21bdc7938b93168229a2793caed1e1b379c40b4b4195da3c343ab8d21031a309c3668b4114a13c36764874b1e4e0a8c786892b0a8e2f92793c1651e4e448c7acc2a107b93c9e0b283d907ba06dc153892b019618c40c691789e1b0a8c8b3892b054a42f2764c639214e3484749ce9305421f2c3e6916702ca0f72749c2a10e963b2485e892a85f70bec1ec4dff85a641f26f9c0191f2935e669087cd1bfd2cbe89f844d09110a7e749881284f3006c07d4217875608bc13d41b384f206cc10b90a50366085c56e829f134b46d4636429f9ffe09e210bc2790dee034c10b872903660a7a2e6c4bd1c290a7e7e082510c32190459286370c7a0abc59791df102a09443eb8619249a0a7c8858c6d105e2f845458ac7153a29846f98f60853f493414f8d79249a12f463c8e150bce2694408924d16ea2b1c53085cd0cd219ac1a38f26965f3f041da8b2f13ce47245448ad1158a20b45cc86ed18da19a417484e703fe3a8e45688c11d1f3ee461e4b2f96ea4934597910b18da2a2c5638a9d1cce12f463c8b310bde082c52480cd24d92cbe926829f165e35e654e89d713492cbe9268b75097a31e470a85ef0bce082c066881120e617344d2c7bb165d173625e85ef158e292459880db1db616a62d4885d239d0a7e4e98a8b150e2a045b2884d18ba1994334866b05d2216447784f5093612dc2f341b384f217340d9829f134a35e214fc2170366173413c829f1af329947218f9a853f3a8c59241b38b9a09e414f81b2934b1e0c59286290a350a7e592862910561e9c4d241b38b9a09e410b80d3053e06cc52f8e431d1d0a7e37b87290c7a1aac5ba924d053e18dc8858b25055e1ccc40a87d7105620bc5f087c7181a4aec6bc8e431ec229cc5368df390f6230c6f94d79a21629745298e671cde40b22e6c0d30b9a2b5413c82170cb219045928ea314ca3c344168435087635e453d4f0d8cb22c9431b8acb0cd619a432086ab13e626cc3e38f0d15fd3c3e0e780de9e1b3a8c5328729151e18f455084bd136625ac37b8993149a0cec76dc813202e1b3a751c32d0f061d2c20b87d08b9b034c13c82170b9a3b6a747cc0d14e93a261f1838b08cd173631e85cc9bc7296419d8a40966b297419d8a448bc32a0c3328a868b9b18dc3c180ff0e521bdc2e68b350cca3f9454c45cd966a1964355829f249a2dd432086431902173441686ed21ee069417485830bc212f463c8e150bce07c482945e1886a47b46bc8a6c8b9b2c9419686ab249a1e0c39986190f4e20a42c387c71d92378c335825f164a0abc355924d16ea20543eb861910ce216457f887f123237cc52b89890166173451f833b1026178425884e70d9614242d4877a8b9b2c94157864104a21f5c70c822f181a0da45368385075e17348808a089be71aac9268b75097a31e461785e70bde1dec2ea8eff00ca16a487d82130a1e048c06f4de394ba278c54c8877097a31e40cf85e7041620441e383cd07c23a3a59ac6590d560a7c3998a87166a2a026e8c85911de126a59aca550c822c9459a882d086a4aec6bccb7f074a40da59ac2af0cd619a44e986ab249a2dd440a87d70f8e216457f88ef1232264c51e833b1026126c77f8bc303e21274367855b0ef5264e70c83d4853f1e0c3a58b25082e0cb41508223166a42f44c442798dee034c10b872904f20a7c971899323bd34462ed88129327264c68884ed1a8604044268bc3105e08fc21a8383005a0e848e84d1198da2ab24c9cc6d151526163bb86cd08e30af440c42ff886a0e0a14fc29f04f2034c10b872905fe257c4f389a715122b5c319847115890bfe4c982ff053e09e410b86f7130a20ac41782ed086a1aac5ba924d17c234446bc8ab309da350c5e18101047e)) (q (ReplayFast.packedGroup 6 0x9c48ae8482867300cc19c8f030c6613e2124c24922e513e601984f906722b943d889f7136e1aac069872d04a233f46a485830546173c33c878a8b53183c2d4478b905a204c17481fb10a116a61d581e700a2050c28f80f10b3e17043f4807d060e085a19cc633036600cc19c845b0dee428c4178be109f23aec4d7896713de1aac8b682a2867300cc27c8ebb13de1a2437b86192092428c19c86ab105a261491d43399d7626bc4b389ef0d561f14151898521b90bfe1538208836700cc069872b0dee06cc17f85a90e963aec53c8ac90672309c52543399d7626bc4b389ef0d561bdc7558c91194e1e2c50a42ff836600cc069872d05fe484401981b30dee0ce43a5cae50c5f1ec45ff42ff8dee0bfc2d4c95f13ce269c5698ad7158a29d43d88817199a20b44158771087a3e1a17fc6f706722b9456687b11a9208fc03791bf020220cc1d082fe86733aec4f78967135e29e45648eab17c20ce20d9c6330066034c37b81b30cb216a435582a3249a4b2419ccb750d5620ac4178ed30f621f1c4f78ae5130a0ce20d9c03301a606cc37b85a995a62b5c53a87b10b522aaa0d9c1b300661bdc27c86ab214e0abc15185cf190600ac25f84b718ca4934355862f102627dc527833d16291a461c58a008c5f3aec40d8a7907f2292a0d9c0d3036618bc9058ad68c5f00cc27c80d30e5a0a8c1d0862e830b06140c3836a8c5f429c632822f189118a65018a05219628522d4ca9b0b9e2e94666882b105a10f491641b381a600cc39681b306ee18d41e8908b211a49b421a83af23c20f640af80fa86ef08bc85342a3955e3aec55941b38c7218d4853908b045e0a8485e91ae806700cc31e81b305461ca454990550e950a8e0198c0d006618f40198637054600cc06981b315b21aac2d4896c854706cc53f80d315d600cc31b8acf146e0e5437b8aa515b21aac40a89bb12e627ec3eb82a314a232ac10c8ffd0ab612dc1bb8733257a30b421a915686ef2bac51b83950d210a8e019874b082a2c943148d4f0f36146a019c74b0cb2034c0d98ad90d562bac4dd897313f61bdc30c8aed00661ca454982a3159e18bc4748aa5135229a46a08b4f14a20cec7ae88131efe222c55a8c611a8632c42ed819b109207e41bb49a995b21aac5498659156a31846a1823f020224ae1d2844b070523a625e8c79103617bc10583e1019a0d5c8cb8a508c5f06cc5768a7f0c5e4bd23d1c35b01760382317c6f70366034c56c874b0cb200cc3948a9305462bac5678aed0d5629fc4dd897313f618bc528929d07f23d7455a8c61185232c483f85db1ba518be37b8ad90cb21ca45498aed0d56316453f862f224608ec793462f959e2bb44b989fb154a39bc25e8c2719223f6c43291c70bde21f42c2c5d501bd0a8e0d9874b01a61e8a019c1b315da1d2c0698aeb0e5e28dc1518a690c5e00cc4d88a690b0a206a019cad90dee1a0434185c722ce23a431989bb12e627ec5528e110d56204c7529125068612dc40e83f3006518be0d982a314d24c2457642a381a61cbc27f81b3146e2bb43a5865915b21aac575897313f61bdc31782a30bc624ac52882191ffa1dd43bb86cf1e422ad2495cad908122702151c3b50e96034c0d98ad90d562bac37b8aa5194e314c57082a314a20e3c58d42a3881236844d4815f02ce348464082a3125526a62048bcc91d30ca43ab8de70f9a47fa317c0d30e5e13fc0d98a3715da1d2c32c8ad90d561f5c37b8a7f194e1cec3178acf11d2324450d878b135123a632c86ab12e627ec5528ea51cde1a3459088fd0b6615ec960462f94fe2bb431986810d06459c55a8a370cb21bdc5528e11191217fc27888e90c6a26a4845862e9353309c52848e995b21aac75289bb12e627ec6f3894d102602fc019462f8c6a0a941ee8fe10c5e057c6bc47a38d021a0c8b386290c72429c6bc8f268e9726a460681b315da1d2c53487a3168223a44d48b4f8756448c20d9260968306cc5a088e90e9629a44d489b181a606cc1308aed15b21aac37b863f22460cbc20d8ca718a6205c5708757190226c45a7892a93630e7c4d84b418c6623a60d9874b14d22bb43d181b3154a1d2c5348aed1352034c56c86ab15d6206c1f085850e520eac5bb4585954a1bdc7c18ad90d563a944b989fb07e22184474881713761cbc51b84ff256a471425b8b3104820d0476e8bc3200e16142e784f496633a2c62a88488e9706cc57689a901a61d2c55291231e1a102c3c38e928e9706cc5768c8f03661d2c1da8aed1352034c56c86ab0dee329c6298ae11636112c5e68d4d0306059c64092ee96372b6437b8c530d563a9452889bb12e627ec7ae8b3115261ca451b8cab04322c6a3a5c1b315da26a40698ad908121d2c4e0c6ab0dee18fc8918ca718a62b845b88d211f351d2e0d98aa51352102457680d3168227043a54b7795263ccc63c474b8366034c56c86f718a62b843558ea5068e26a422d8b770e522a4c68f87770e952dde4d480d303661bdc56c8a370e76314c57086ab1d4a0d1c22d874b90360ed44b989fb206605b4690874b02da2f9403e4b4195da3b2478649a98366034c56c86ab168226a45bb85a89d8b10e457f45a995d618f43208b250c6e386415785a896ef2d0488289a9968218dc762896d836629a45678a7f01a62b643558aeb0dee18f45928aa5055e16a44b68c4d202e) (ReplayFast.packedGroup 6 0x3b8c43588111d41027e0d98bbd013d18be355862e813f06cc31e809e8c5f2d4c43586ca813f021455080ff00661aac4748a4d0366034c396809f0fa22994314d21d1561027e4c98033010a2b8c0d9884514f627f45f240858dee034c019872d0e5613fc0d988e90076027c042454398da2a72171c8a3048d027e3ab86190c7a2c9431b82af0f223f041b982510a86027c31782e3153228244cb89d7129e2a74023839114ae31146868b7b1ec22d9c61d8b208a870dcc52589c7148a292451f8b27189a25843f28cfd172a2d945d1903520e223040ff409f86e6214454f845b0a850216019808501a63f0401d88e903661cac27f872d0dee18f43208b250c6e0dcc128809f0c5224741718a99132e275c54e8a570eb20cec6228d2516f61f8c68684951ec2155c6df491d938e261c67e891d1a91027e1b982512276027c317845b008e150c171cb751c26493467e8d4912fa284c3ac8c45168631b45b28ee3093a12dc17190588a8727bc4b389af142a2b6c1c88543105518be1b9885116ea384c9268cfd124625f4536862f153925f61c880db186200bc77f8ba711d6126a491ca050c5e284a04fca4b1492035c413820b108a0cac04f491d923a20aa314c9ef135e292c50a8a9f14c60e4406d833b10260a7c1ad85d507da21ac2f740858d5600ec47481b301a600cc39584ff0e5a094437b863d0c822c9431b82af16ea49340428b7f06562c0c3d88d4919fa384c6d682231056160c48e86291552282c52c866b01b60e445c78ebf1dd118a66198665141d088e1508b17044502163558637249a190431e884513fa2c6c31487b11a9233f47098085123a32fa042c923153229b40428a56924730cc4be8a6f010a296248ec583148a28e43358b8f0f1737443c542238656088c1508047161a0b5c48e892304160e447fc4b0394962a7c7718b02968328e41c88a02961b0a8485e4b0393de26bc5258a15153e0e4406d8c3110220a7c2f7820b10d60b5c61d82a114c527f6320913b104d26de5928821065612123e8c40f164a0cac58187d0931b082c04fcd6b05ad00ee04f89b70f62034c019872d0e5606cc01d86370762014437b89fd0c1a35246d6823f131a1d645638aad0cca34ec4198101086a00b24fec09f136e034c019872d0e5606cc01d863700a227f43d886ab08b6094437b8641164a0abc709924d1a922d042cf85cb0fd21a342b982dd1a9527f65638759169d027e4db80d300661cb439581b3007618dc02888e913fa183458687b10dee352411f8b750d56027a4c6c7b11ae22d4a4becaa9148a480c2e784351c52468452e409f8762116c08b8b25055e1e44195822304f6027c58b898d1aaa2c544be498d931a480c21a810f07052c563328d3b18ca1a3c0ba888292fb25f45548a45217a173c7148a5c93fb26dc06980330e5a1cac0d9803b0c6e0ec402888e90c822c943c8832b1a922d0411f89fd0b9609ec2c7809f0ea126de01980d30e5a1cac0d989b700752c363208b7e936f18dc4db91bd105526de31b8ac912ce27bc35584ff0dee26dc3068a9f237a47cc85949b78f8e1f1431b8ac9076201444d789ef09fe18f454f89b7020234ec55749b7827e050406681bf0bde1a3c34a84bf0cd62c3201dc993007626dc4c7c9a515b900ee0198b15131e1bdc069872d04a21cac27f88e9136e3f04428837303662dc453b875900752dc612883730dee13fc4288cdb0c8200ec89d875914c12c5606980330e56183c4c786f70e5a094427f89b71f8221441b9805103662dc43ac8a771682336c2e0913b14c1263e01980d30e5a1cac0d988e9136e3f044c98845104e1d5c37b825109fe21441b9803b8dee18f459282af185a00ec4c789cf128e29b453b8bcb01ad00ee27f86f723321f8c587803b015200a458a4c2d948a292487a8a4097972c9c5e58a6e962b18bc5638aad0cca24b44998e6f106610f46fb49b7836600cc4db8ae314f62c548828be58f6226c25dec6430f1d2dde16882cd04f52c6e53c8a4b16360f8c5314b7181a600cc395860f0e5a01445a7c7b10dee1f8c2cf8b418dee1aac3d88ca7177926de47481b301a600cc395872d0dee18f459289b7162a0f8420b82cd0752014413d8b1b047e352258dc9ef12ce26bc53c8a4b153e298c355838b08760cec14f881304263bfc8278e88962b00cc0d98637108a190c6cd49c18b2a1f4a4dbc033036618dc4228b250c860b446cd49b199b629924d4c3ab083e498459249938c6e06ca4b6c60f075e03c40f18db091d306cc01980d30e5a19044c98b2490a30dcc4f789af14f22b6c623882a8c5f311c63645a9845e01f20d9c0d3006606cc56c837795da330457341b38066034c0d9837715a613e63d891b110550dde06980330dee1cac27f81b306ee3aec317437793de259c4d78ae5159246f455786ab209235044c292c92146476a19cc3510d9d0a6e930807c84e33aec56441b38066034c19c8ad30f6220ac19c80d300661cb439581b3155609c4523829b142218cc6198a9a85370ec4307805103ce050c0a080c50c6618e407e42718672034c019872d0e5606cc5558ad30f6209c43198ad30f622b5c555882d086a19dc32c829b14be2e3c7be922c85370eac204909f06ee478414d427187561bdc31981e70c1e014454d81430282173c06681010bd6420425684e3105a147c2d484350b82))) (q (q (ReplayFast.packedGroup 6 0x934141519f95ae1aac8cf42fb85f60f728d0c7611491467e37e8b54a32f174c2f7806911ce130a8cacbdf0db5172e29285230ace172a8c8c89b043d329e6538a4aa31b2b646248c66a31710d4419517d839e286a441c88300f945e63ca8d50a2eb01dc11a8b469ae31e546b851738b8614828b7d08b211a0dac11a80f100f903fe37180ff0db941b6381906ca2db3eec155516b92ba1df25acc4f116b145a642488e11e4d3ac63b88eb0a2cb072c34751638df24292231c6931066118c3f449b993722c82773c30d0fc905a62a481689d7b173c37c85ff09e63af4727893310da3b9c430515b905e20ac21a87a71b99455e4128358a2670a8c555469b8d362a92897d23514e944861d59118a2371c9c88c4f0f9cde3c3c34751059026323c5994cbf997e294286ec3a922e9435e56c878915c1249600a8019002e2492866cee30c5d42f6195823113e136d630785c71b6942ce21c8c9897ab170c5ea50ad81ba17a2852c76f04362d4a4bec80d12f907b602881eca13f1c7c67c508f8d120012827c1bb209d421e2e88624985b1f5c616507d8826427a39fc63d0e7d416641b8bfb1a4d41563258b7e84b31bfc12c4f579c663d5a808c1cd20212ec62c38bb098e738cc63941ed8c1a07b27cfc0a71f3d279601e89e490a31be44284ff580523fd2829c44d262d413e04c917ca08f01ec89050358df6428a01bc347006d3aae35b8eaaa05b1bfc9194d5f812e357a6abc07b1aad405e35991949ff345ac09e4ff78e1a464278ec70f1e3939b641e8e6c842f0cac10b420d8d6e08327f0c15f22c93ece3cd921a9f4b15c488d4ef1871e3bc2469c55311a53e6e1cf8c009eff02748564f698aa640d27a0c83b1f6501ae16a806a9e672c844308aff1d5621224f8c3b113e13c9e5b384c29e430294053846c9e1b1e2436e4edb8cce3b260e3868e9d571ed412286ee9d271ecc57f4e4f887a1f1c4194e378f024252706c7890db6352e6a586dc9ba73f04409407389c601ca6dfcdbf14c5374611a86dc9b7f336c53c4dad901636dc2e44da184664a6a62bc5db18ad35e611690869ae315b436d4d6b89e22ed26aac20b06e1353e1198ff6968b08b45a24d4ba4ae137626e80ab0ea5347e922882c9a1b138c2cf851c999b202c40487870fa909c65668ac504e22b3a07dc0c702fe03ea599c81116660daa655c5710ad2202a4aac41d12a9329e5238759149132063208b251c320b4c4134c119c9e3042630ccdb14b1315654e8aad1a762b1a627cae50f622bb2624cad30f622b62623c09b24c5310e5528ab51866286a616c3730f522b825e5c017243d2ef625e8a92844700541114b75841631225b8c36904162d525adc20300852d3e7068a2696532c0c6334b1b9c6e2ad258bcfd314a12c5654587bb15252c368e48ad896072a743dd8aa493fb0b2c1688488936f08c416b482581ba20924d9c5950a9926a61198c0e85b729b46388a6e8327119c23482db03262d6a4c9c6ab148d263631c8dfa930f08c475b497d8d6a1adc42589d11e8217fa491c017002a433248ec565058e10ba0dbc1ad036e0502451c8a3062d23a61d5927291071504594472d8656120a171c97b13a5088e00b8019122506ce3b2893081a726b41b68229224500ee1d8848a806700cc01d80d303661cb412886f705c6116c1118ea915ce2b843d48ad90eb22bac4dd897301ae214490387e5163a12dc15b831703e222d445b8849113a3b8c10e422383662ef411148518f6a43dc16e87e4844706cc31e803b11d20b8c01980d315b22bac0d9872d10a2294450d8391154a036c01789bb12e627ec3208b25186217bc5bf82af04463a2c25f8a6918762182428c8e905c6264c069803b036600cc5738b25055e2b3c37b8aa514a23b8c08b845b15b21aac4dd897313f638442f385e9096e037455a8b690fa2383c3178b2110c2199c368884915fe091487b47d191063222368c7b50fb21b4457f42e38076264c56780d315b21aac0198ae715d606cc39584ff0e5a094437b8a7f108a1f4457087590f522144528929d188a2c3c8cc87e30416084c11f85ad0fca32e4183830d0922247426082e311c124764dd897309fe09446218a1b00a20ea413d485195ce2b843d48ad90eb22bac1a380d70fca2c74186831303e23e923e8ca7f0dee430494e8bbd0fa1209606a886a8fa33aa456c8ae7218229444dd897313f62c944fe8ee3055e29a475f8c390f2321ac31782130f171db4627403b8366034c019872b09fe1cb412886f70076279c4d38ad30f6218dc56287911f822b444268b1d18da2d945d1866b05d21e2a3c8c6f701a600cc39681b300762b4c56a87b10c6e2b1441288510fa228445238391134e279c4af863d0c822c9454d8b7f055e1e4406d82230bde297c5b38ba3105a3afc7284851a18226a4422482581a600cc0d9803b15a618dc56287d108b6045c4af863d164a2a6c1578b1515551f4656987b1108a29d466d8a5f013f2ef44fe40858b82147a01dc6f701a600cc39681b3010a2b8c4748a4d0076285c04f885115ba1d643d887d114f620944168435074a26da451c8d511752146019808515c6027c0d980d30e5a1bdc4288641164a2dfc1958add0eb21aac3668add0f622632428c0850dee00cc0d9803b15c623a4526809f15ba1d6450b8a7b0fa327cc4d9863d15420e245938b531862) (ReplayFast.packedGroup 6 0x316a602c12f0c1a183c4d4824903d9159e08783b101e207846ae455f88a633ca291c33108571a6c632856a84931ca4019824886ff043c02883b102720c948d9836513e1010e1d880512572010c03e424984e21a3c8d28cd280870ec402883310b8627b429084c7008504be08783b100a204fc602812f1b86033407a81bf06fe157c1248523006610aa291d1af085713f429185cb0ace4ae403e4249821e370c02883b1027e039c2af81db049210ac022455f80a204bc6ba80330abe0cac03e85b70ada149a2afc10f00a20ec409f803301ce04bc14189f10406010c11784f70abe01f26bac37f021e370c0df8051076204fc07380f5019a30148d791c3251235d28e1c3b100a20cc42de828313e2149410184f7008546be39387291aeb35d4138868f234a2a5454b85fd193509261128249002d0dfe1bf810f00a20ec409f80e701ea04bc23f87a11b86076c27b842b823a00621bfc0510762043c09f80e701ea04bc23f87a1083e4dac215807c86f715c4329412f876203c4096c1e11b61043e1bd80330e521c9c1d88111021e46bc8e180cd01e204b41bf936f26d204bc256869b1b7217aa9b4c5bb0b82307c2289368825f01441d8812f06f6043c8d791c301e204b41bf87290e4e040428f84e326d90dfe20f928304ea0dfc241536fa35e0dec01987290e4e04049b752b789ee147a8e1d1af06f600cc3948727025e04041d880511b623e6c0df81e71ae946be09780f50bee15b44744d7584e246bc13891c3256e35d46608ab29aeb42042718c831aea1a529b7c69b0ad63804644536d8d3642042b5536b898e15a428f51af952a333c54b51a58bd236e62e885cf154d11fe112841f235d0dee08881ed025e0ec402880e701e204b423f8db906f6148c27b8c1f064a469223fc01f08fd0dee6dc84c722ba01f4195837aa6d34574396807ca6cf16dc29052b7957a2b246678aaea3872ae45628ccf155501ce32d8072825f0ec409789a90c1a183c08092b723860dc41f0841f04e2206c03752b786621ca48e189f0a4ef0ec460051c38466082c306812f0c1e04041d88c0123861ca40f651c38ad61a6c13885cf0c0201bc69d91c323790dee141837b090546ce04e8099064a0a0c04784828adf45748c1807c8ad744cc55a447f808210b6112824b050107b61d8805106d60db4474822503da0a0c192847d0272044460f810f008213dc2af41ed83da01441d88381027107b61d8836d04d60894105836b083a106c20488e91802446402881e703b611fc1c081ed049a02b404685b7085a14842cc85650ad6485c93b91b2885b12b4216856f21c6202c57792b6a6cb177c40940cf87220cfc06740739906326c34684ad00e5163e2c7859b0d514d8e2e88ac2a6c3296c8098a42a6bf37ec3718235045a438c9aec56300f94d6e2ba8740a6b30ebc88d4bbd954a2ef456c533ba6762a8260dc7871836200a9abd235214d0b5616782d509112f2e00c8bcaa6ab156c641535391660a429a8c7670ed22192493c019002a005c493534f94420e645024d2fa1a234bc3f1403b83b600ea2e4c7230b914d363cb8804a2af455c2f3534b95be2b943808b98a6930e8488c5347858a0aaa9a2c233075e0da299ec4f326794d0e189875f0fc94d067098b9b0fca1f8c8108e2ca67f042413e533d8cc63cd2987c7190e36288a939c0cd20e53ab625c8b229b9f373c571930f15a5373e6e78ead14651c3e3878ae315a61c4c546470fa4e61c3c547533b951e12f456a52738e1a49ca99cc70115914cde5a3823100f94cd654e8c35153d4cce01c8862a663173c6a08c651e6a32247d8868d0d1e15dc9984187890a122c89f915d05aa061c2185331832a04644bc532f94a638a451d532b8e0e2a1a994d1f31a494c9e810868ca64b1ab47145321951a30bc56945138a262a7a98cca99150e3254554531795323194554531597be33827e5c3a900a246ea193c9c71f96270a182c32706094c4e02884fca61f1c54518530d95ae3cfc51a511f80d6447a985cbc715ad370e1d88dc2a61308b43714fbd9f7a0f62982c5570d194bde56f86ad15ad4bd60298520978b2a445598bc515ad4bbe11a8eb6a5c716bc948906d0d56466475986ed05ba2184275886ca5b72aa46738ac49f6b4ad438387090f023ed451152d18e021c1c5464daf865636ba95cc32d045e0a12642c59f190908ae11586dca56b1bec3838a88a5671d5c86a528b865a0a141698804a5130ebc88c527da27e0f6293acad7149e3ff451a52738e322a22387c70f15a949a65728a35190e29f28d9d1b315c9498e5338c9914f933ce0ed8cf2a4932b7456a876115d1491e3898715144548ee9368411058a0f7268dcd1b135945b68b683dea45b48b454f523795ce28dc6a38ad8a46b0a843c3874e9da33b4456c4e6194fe398451b52338f562582916c7ab15390f0e1e18acea44b2a6c5558ad923623cd2910d13f090d47568ea8a18a43f1acc3a1521d8e0a321a90dc81715d948666bf8bdea3db0a940c051e189da1c2c4264b2f94be29a45318ebb14cd0c861908b2ea3b70a846fd8752a3ab285475d8a10a3a713b4381884ca3a33e84234416982d205948f092e7012505a604c809b02d1473e10c829ea38f2b9c3b58ad89bb329445278dd9148d47164b189ab13d62c8a4d3c95f134e279c59151c392a22b628ddc327234b)) (q (ReplayFast.packedGroup 6 0x88c4c48e231246142c47980350f8a1f1c4148871034232248b04e23a2ce116c00b8019002a23cc01a8e23105a20bc5d987c710e219e48b04e238032005c00a84351abd142e8b38019002e00544798035105a20bc5b28bb30f4e1ec43e38927179621c433586751be64d5c48144e197c21f142c186f28447138479b823d1e761c248b3845b0032005c00a88f311be00d460f808d1d6a458460591c30896417c6af8f071e9e3b6494188130d56088c711892521ce13b402489030a1600cc7325283901e0cf419f884f133221c43e386eea38745848b3892308b6006400b801522a6357c6f984351f3a470a491c01912453ad62708019002a005c8b3916109e217fc3378665120618cc6f944e19d6a13842ec91609d6b176c8b044e1a2ce4a0c4178435047a3cec75a892708b6459c00c8017002a357c8b08f4f0bae042c481890b0c761382941cf37047a3cec38491670032005c00a88f311be458433c880d181617e49624fcd8c123f3275ad167047a3cec79b870918da21342fc916091071e2475a423d847a459a22cc6250aaa205a11ec23d0122307c046888313ea116421a92b8a4ef175c337861f0bfe12642994459802e006400a882d253208f4048888313ea309c975845925064a8449392771be63d3c11d90a6a5d7220c4fa823d0122307c04692b987060e8491752a196ca220c4fa823d0122094400c8017002a23cc46f8035183e023421a843f087a0e0c1c283a907423c1c7a7916107f22c149758c0b0ece1da44368861116a072463e4883847a024400c8017002a4ae401092a10876242c8b087d30f6220ac337890311061fbc49352b9a4ee37cc11e80910032005c00a92a1235f10ec8d752a1a4ee37cc31b92839c563e748b05277847a02442ce8c1f011a20bc21a838307523244783522f984e3d3a878c4151b4108f611e8df322ce006400b801521e24a828ebc4a112f21a3a11ec23d22c135862e387290a4908f68b38019002e0054917823d130201d43ea8ccd00422e9c33786371205333619887291ac108f6917801700320054046881524ee00fc8eb8331107a171c394828304fe33341d5823ca4ef48bc9418c0b24ed4a0e3938f37002e006400a892725060c1c19880210f561c048fa5277a45e1c9c79b84ff0d12006400b801511e6237c941830706620cac01087d30e021ec47c287e91b461f942d8807d0ee623f40b68b20a45f24949178019002e005401f808d00664ae45e5833124ed4ae63d8882d086a4a82941c019002e005401f808d24ef0e9414150b39f3a38aa0a6c14d216548be8738e2a827703cc0f1813aa44b171c28f4e23812e024c04a8e2300421ec40498097012a319c4158df30cde470e31989029c47135c39190bf1d8e18244938c751be50d8600c8015002e38ac60f808d1f3a20ac21a87a707063f643d88bcb0f021d3460c854b1d8e1b8c03c872502d608dc1b083d8832f1a241da91671be638ac66f8b8905da197c00a8017003223cc01a84a10d1e065c57f8baf22c21ffc2eb8e230c4146ce03b82a1221936ee41c8dba9fb31e347ec51af9ffe242a441c015002e00644798035087e10f48b08f370e021acc415867726861bbc5ac8ea315fd1fbe21a81810542220c21a87eea2a7006400b80151abe43c621a90bb975a4582843c7a724693fce06c85e89bcf20441c8835a9aeb15b41b787370bea194a6b2c0cd01ea17a45524d5180d6063c371856d094e48bc03e461580d61b8a23fc715217510ae2e8881b102e179c16081790ab6218442b806910fe239c48c8d510c2a037c1a7842b08fe204a30ac009017218526a8c5d10bce156c25e84af0ef210ac06f80b9016e204c39c90868857179c2ad8ee308562122679c009016e421c5b68cd38afe14ca062c9ad018a346a602caa90b9e2a6259ecb3d1b722a525c5cde715d92dd655c8ac10ec22aea5adca91097a2b5a59ecdb91ac92bd65058aa9192229ba35cd13b07b1159e3b690f08abf08d403e452389ce13ac580451996a61f9424e82b704a6377228ac827082e349a288c8131e460d7c19f884907ee218223fcff30d721de2215cf23067a3c7c3bc41ed80d6454a09bcb750bd504d60dc8684825f114c59e410f80fa27846a840438ace04bc306810f0086107c09b85190a2a04d41ea807c826b0ec4600811d01ce11fc3d08135083e0ec40f643258a7e1d320f6d28304ea120c2298b8b003104de021841f0ace04bc306810f076201440f6832b064a01f493b80e708fe1e84124813704d60dfe229838283db010c1d88c010ace27c4117807d076201441418043083e04bc073813516b646cc2af8248808704bc307810f0762010c06689a91aba06fc0f68729006609c4700868e8493131c00c84f726cd010e1d8911b021e01441d88249037e04e4073812f0c1a0dfc271842b0ace0ec4198872913da010c4f8801f16b50dfe097860d0c1e0ec42884249825e183430783b10492138c1bf89a90a2310ac19889ed047e14445588d29155514462888c651541144629186fb24490dfe09782490a221454271860f07620144073813506fe2bd4602822506ca011427b80190abe0a0c198883f08a6121a2afc26b0abd3016306860f0762014414089f1047e0cc4577852397864892124d359025e301409a80e70ace183430783b100a20924291828313e2080c1b28043107e) (q (ReplayFast.packedGroup 6 0x463e24192fb25fa0cd28b3c9ff03ce28748b391710916121c18382cd066a40a451b91711462273450f840f146a47b438087b123ea28ba8b8c44b146e273450f516793fe079c8b38e719ce2349a8b3c9ff03ce287451a9167090e112c6648a1ea2cf323c51a40fd831603f400d824e9ce3108473851618652463a8a9c6b7102607ec37851499aea1b8a8a0c84518210dee1bd88269a8b109c6a250c9948219945284f4b81e23d2a5a2c01f168942ee1998804a16703c41d1836a801f04243c48b6b001e063c9af459d8b3a209a075c0eb012542963cf8dd0a0df157c1b45065890e123417a8334a077158c2b688829fc30ea48b840e3825204ac05a80e28f9b1f2c3e680148a2300c41ae802f06be0cfc1fb8fdc870f0e1c10c86ff0d5632bc367803106ba156c25b88110a211be637c87b325821f8a388c6bd0fae48dc51b857b0e22342a7e6cf9d155d3ef642584b516413cee3a785950ea53cde22a90649e0f41bc53f45198df242943b785189d6b29045288f15162135166a288269ccb2b3c53f8ae70b5e322a71dca3d192a29024dec3d9137a060c03e40ed81da024a715c66b229135a66b48fbc9c4706140f54df3854e0f726e1c7c7088220b26b9d07501ea457426985f69ac34a045744d5f8dba1b6c11a84d900f9348e169823897972f2c55c4d1b889e005213ac27509192f2e3868abc812b1eac57140938126025204bc3ab1bea457414d4095812e025400a4ba1977a46da57bd0391435262689f844f091126060f3860f1b85249e41d8b7f090d249657f90491641244e4158aea92171c2451049038c1e01446b048f38f262ff246fc213000e00bc1ac81791c7523664258eff092217aa39cc7390c3d207e41582ed105d1fbe1d88ba08f431c9c5eb47378ba2432228ac5150b3b19344f043618f121b6c2b68af6847b19346cd422380ee01ec3294197882a450484b4109882a209c5b589e10f3e060c39b822d0fe5024632f8e42807f2a243ac8a8a806b35cc54d40198ece205a00bc35d06b205e4160903a802b08f479d8f370032005c00a88f3006a1c248b38223012200fc21d843f087a242c8b081091622240c0cb859d0cee37cc42c890106c226048d780210fa63ebc90e87ef0ab2249c65b85b086c3459c1118091007e10f421f8019002e00544798035087645840cb867715fe23044568f37047a3cec384810916222d6476e8361124e1acc61e8291056a207a1b0c019002a005c01f8435044602448b3843b1216458408481970b3a37cc58889030c6a4b2c9174197a5ae042600c8015002e00fc111809122ce10ec4859161087a10fc47980350f8a1eec3d8882915fe249c5e588c1021238ac1b08913032e37cc8d79277209227d2084c019002a005c01f8435044602448b3843b12161eec49387a70f622f2c91a8181233a01e47f09060808b4c142f3403f8032005400b9167008a00fc5bd882d21762f2c6f9810922c23e7448180330f421b9c2768c71124a3f344c447a1802a005c00c916716f620bc4168bb3217604248b08f9d120600cc3e388f3006a19e457f8df31796011401f88df0f4224942e38fcd09fa26243078c7121023c1c35b86b50206212a3d0d1671e6e08f479d822301221c2441687c71766006400b8015006a23cc4178b7b2176458433c8867112e3e74481886d1be6237c49187a10c6626223d0c395203e3edc0e98861061e11aa084d161002e006400a8d1b13123cdc11e8f3b0e12459c41688d90dd642ec6f987c716f62f2c5d9882f008a23cc01f80351f3a19e4840890310ce02fc01988890212248c3d089249a373cdc11e8f3b0e12459c41688d90dd6204400c8015002e42ec6f987c7105e2dec5e58bb3008a23cc01f803522c23e7433c86031206219c05f8033111204247e689251247012436c48d9901e3cdc8b38019002a005c11e8f3b0e1242ec6f98b7b1796011401f86f111b226248b08f9d09da240c49280331f99236679b880f047a3cec38491670de2006400a8017217637cc5bd8bcb008a00fc8b08f9d09da240c49280330f43171c285cf5b0a41088e3d080170032005411189810a16242c207916711b22dec6dd8bca91b31e8400b8019002a088c4c0850b1216103c8b380751be636ec01087d30f621fbc66f8e2a8f43006400a80170a16242c79b823d1e761c248b389270f76405c41588d916c9142e79b823d1e761c2400a8019002e088c4c087a11e9e0e3c8b3908f067637cc285892702162d948b3450b907637bc7a0898912261aac8e7422388b6459c11e8019002e0054111850b1246357c8a9839f086a37cc4168b6522c21e9c3d889271f3a2f2c481883d006618d460d91090552346c3c0874e8a17459c285882d16ca1e9c3d88927179642ec6f9923522c2429c859450b802e006400a822313123cdc11e8f3b22ce116c47988df183e023421a850b10561f1c6af905f1e9e3c1c63480db22c23bc464485cf0236348c79a450ba2ce20a428588d9834a0ed422d8019002e00544798035088a2374045867722c1142e79b823d1e761c2476e84350a16005c00c80150446262422d88df006a090c37786b51abe213c7718f4e8a17005c00c80150446262479b823d1e761c248b3845b183e02347118f4f12460ed42858e651056069446c82430dde203482f8c311e0d236646c84449ccb459c00b8019002a) (ReplayFast.packedGroup 6 0xc0c9b9503d822e429c775c9f5102a3f0459b8b751036174481288130bce05e405c834f097a037c56889e710fa4d424d5c31908d51cd61f0903c893f016440d81730c46188424f85810e6a14cc4d58eeaa72729843b08a5ea7231dd43b38ad0a71f200c6db87d4a71b2244765538b865e43ba9c2d38b1589462e8c58ad10eee47128c5c7690ec2269a228c665271646c2069c45101a64e141c2918aa7171d84563518ba3164e1e6478fd4a3172ffc7e08bc50b9e44126c1c7610eee27ac5914ce38cf2360a5ffcaad0ec22aaa228c0d31b2e11448d04bc5953a1d8454d49f595161d8454440d3946a034c5278451871e4922069cadf270e4824069883d17162b3463a8ab281a748241c29385270e492456f8b8b01a6114408889f522c248ac0f38bfe88a3095482b8383047e317212ac45108a60052069c0d3270a4e1c924905704aa2e2c9048adf19c62f1212ad20901a616f45c59385270e1d5c08082551566200401987ff16e9338e559859b117a31d45664bc5956648242de8b8b070a2b7c3ab8801245600cc5ba866f18ba08fc8c5838284ab1e9c2cd88bd17fd034e1c293851522492482b8a35156613b412a8aa301ea034c5ba85d719c62bb212aca91178a09548cf5387a71628d49c38a7ca717365c9c5938714e94e2e6cb876114ee4e1e1ca9248a34346845235385a70e365c9c2938994261d845085387946a28649c2c39924914e0e41e915d090e12140f280c9865e01f200dc0c90362006a064c0c903620072620c68d0d1e156462049b98f661f644dc86d08cff02ec33f506397c21f14831404b897a1c4c40686cf185e086410d82131d16216c43085590bde143c06d804aa7031f145b9537f874e260a9bec675087e20ba9bdc1e7107a1fba7efcc650bce3b8c7ef5379834220ba9bbc1c308d507b60f692a08a031fa42808cb8a6eb084c14f8f22a6e7079c1d3848aa6e3161c170886ca6df1744310861f19e605440438532a6d70cc42e3872910164da63c187930f361e929b3c2311a4d485690a8c82a6c7253400c88610be241444164b23a09240d459152e38ede0fd410d8fa7161d34f621f8d3c9fdf1ee47dec43d10593de63358fa10d1d3b963358f78885710ac812429f901a204414f4e179dca1b3436582131f791ea63d4921e8e8b1d143a387af0f5a385a0abcb5709850106020815701953ed628085e69e671bec9714bb1a49a3cca37ccebf17611466033851883fb1aac37c416b8e1a07f2077cfb525a1024e077809282b7056c049415782ae024a0b0c16101250396072809281d303a404940e781ce024a0b3c167012502ce0598092803b00740b5401b803605aa08ac01b02290e4e1c98feea2ff287c529917f14c54d7e2e88f6aa6af17442ab85e6a6631e244c68ac10f022acc57290df15d92bee0288afaa4a720ac7cc9252a5fb033481252fb819a040409f4209845a082296bc7051a1542d624692d7090d26364c687890f0232ec9374e2b974e19a45c78e2a990335e4075836a98032acc79a8aa2935f062424449158b9e2e92327c60d217d0b0e3848a30832f197c5ca40218586292c20f83690416300440a8ae31022203c4d78967032e298c1a1834119022b2497d864f1a6618f493080ef23ee0abc11a8abd14620084569848f0e2a213c57386cd0d9e245432f855b216a1dea640cc01083e0da441d8c80a5f72a7c1618a4b180203349754197819a20440cb85e9153d065e0c68d330c7a03bc1628196a5d720442f442c38676298c207844b126a40bc0a28fa510762b2457392eb0586120c0df91bd0d1d4bae5928d33157a2a7c32f8b6c9f4b112c20782cf104d320620f8827031a32044f082d30f1e15c43d28fa50ca50b3e2b88487090a0624167807ca5af0bd48af52c5903e4cc2431ca8d23721a2408b89ef135e2b9c8de8689185218142ed8be12406207c0d08862a58303d48e052b9a26e4a863288d9a884f109c1b552999d1a2a7a5a5c8e111ce22ac436884900d22d2c33085df0fcd3b7e07a8fe892d33b7c56741ad891a12140d689689c8b29fc5678a371c8a2a4a940c6650d253fc6699879f1fe13ab61858ead1cf948de8978a7ca3ab475450d4fed8ee63fb2917cac5158e1d645644e8194963a0452351f59a4a2a7289cc52d22711a863508e70a39f2f8c24651c3956a175c56151af944630a4513519d813602643ea5179943e0cec50e516794e210ec52d40cb8196024a78dcb3d1025044e534833b14a10106089804082ff4d8c55240c7882a41cc1ee80c702fe065a740ca3d0b1628fa46ac57f052222cc46a808b0cea234a4c1c1e7107a123217cc72322f1081e8b3820704c2287a103c9831452459c5158e090896289c32d85d7040e40bc51a881b0c420f840a283da840f0e14704844b144e260c51482f91e36081c7404f1b9c12112c4c183851e350be617c8e809e3728a4513824f1d030e0c08087ff146d365e51787611459260e8b38e0904c2287c78d8d97146a323c7049167143a098450f8f1b1b2e28d45138a371456260c740863b22222892740ce0922ce098450f844b179a057c78d8a2b146e0e14513866500fa0cbc7408482a2e3134437149bd8ae201ac4de4d979072365a78dd167145628dc51386651e35459e50e839113fe38241c281e722ce20f45189171146e273450f8a27231e102c85390df1451))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c224938507ee3a840e684c108da0c34808444996ce154c9b2417b8426086c3568759076a0cfc1a8834d02f64e145b384b50aa61ebc42a93530e8d05ee3568759076a0734234846d02f610d41868145033a0f7c224828711ba1d143a1858101154e16356886910ca22cc427849312c24d963a387af05214b5642b88651122213c2498eca9e8f1a342d38f470c3d4b0e0bb81790255493600f8f709d3f1d9c74f51d18462448a8d0ce01174d462e55e865f159145ee2e0914989aa149a686cc83095a1a346868f3481573c343c484dd0db6306426a84cb013a02ac7b850479e6e115c00a4b1f81ea2c7a7d3c1df13113dc63a787530b2a152a775c3d708ae115400a4b01820a040c5804edf91c6130a751cabd0f562aea09bc1370d9d3a6e10591e89ccb39945494e93896e1b3a73ec0eb0195363e73e8d8f14a139f63eb845b0c6e2c9442290471cbf03346cbcc651569363e3ac86ad13f626ec1fb8b0f1dc621aa6c1c3ff1ee23e9a431c8631591358e12a80150e5a09345bb4cad887a3a6a5cbd37d10da41446564b1f86da08d45cb836a856f1f8c3f582b705c22c7a69fc66514fd3396336867110e132d6299861e980f13b45354bff8c764b2a5e2cd33084a34cc11a836f1a6608d432889e10bea1b8a5bacff11a6618f441082352291168632e85a10d1901b603d879d00d92cde3da8e9286fb0c0c1be49f5941a036c54b49ab902e21de40a8877249103e607c85f690ef20542598b8a8aff175c33881050c0113ae1d78ede8967023c67284eb13ea3f046b1881509661bdc019872920c62dd46cb937d129a39f2259c4eb13ea358c43b93850b8e023c6728fc10eae20542bf8d9701a644b45ff90631cfa10fc7d0882d08d61e9c259457f90ee4e140478ce50afe0e5c5e2938890ef023c67287e12722128443b87f9887e363a2bfc08f19ca1f847e08b37272226ac37d8ad113ce47243b48b6518da336c21f8bff10c2462c77988ab0afe1fe45da4bff811e253467249ab84a23f048318bff011e33943f08b372722358c3eb92c3129a430c590918b116e3e844d54bff811e33947e090630fc24e4421f8876978b13ac4fa808f19ca358c1c2838b234210b6028842d0b8e183c6da8527094a039c36b813e92f716643ea4877929a462a175c6f105d61bb22d1c43f23a113ae27f881524924ad40478ce51f822cdc5ff897b249a2fdc5c58b0d270234f43bb894d164511461d18fd4811f205492485a310ee161c275938908a22054047938513ea4e445c58b0d206a19ac8c58d8b1f06206c8d0939302f24b946258bc490ef3f0422892b513ea2fdc5ff45a388a24ad440a89f51f822e2c9c08451256a2054047938513ea35045c588771f82493459b8d8308a227d4603882e89d73f0422892b5102a023c9c289f5249a2cdc65a84eb1716168c6a0882f1b06301e0d08d4317fd168e22892b5102a023c9c289f5196a2e2c81a876109d627ac7e0924d08b62cdc6b187570cbe19ac5ba8d830066072c7c1881b0d2a05e42cf85a30f4e20141988d9701a6301a2d1d24d17b220b2275d3851f8213ac2d186ed0b0e1a3265ac815011e4e1422889f5256a2e2c43bcad10ed2279c7e08b3727224e048e48c5d109a31b45b28cdf05d2139c77981ff1f063a8a228c45117fd127e074813e88a320545c584ff011e4e147e08b372722358c3eb8451093e3504964881f18ce38cc8c591c91f421ddc72f8692893f023c40a8b8b08a21bec97042178cb6206c16085d70c0234fc347825f102618840ca80bf10c20ef48bd413b907a0cc410b408f9ac620f422d8fc10eae20545c5808f1b2e44b4926906310ee27d42e3813b1f221e9c415882d0dde4b541218e7d00b23e0c5ec413b9ac6023c43b89f50b8e44b440a8fc11716418c6cb813b271220f43ab90ef178a32d473e92d51056127c77552d58eae069433a882d1dd72dd43d3803310013a7e3b48c6d16ca3bcc4264e7d9f82493459b93912316360c80b8ad0996b43bc5e2881502da01f406c90250c6a2dd243bd12d102a034c7e08b8b20c649346cb813b2712358c41e868908b62cdc9c8875709fe01243978cb5060e0cbc19488bf04ce07c41218e7d10021e9c415882d17ee1bb40d2918b00b2148c43b8bd906864d9273ec2bf0b3e17142df8e7d00fa0054364816d0322269a65acfc1102a2e2c8318d63107a4e443ab880b10064e3c2e287a705b20c0c415882d034a462c6c591a1073e4e0a047cd63107a1d5c1988eeb03be079496a8217011e27d210bc5c71d3d023e21a8d63066220545c5813b0eae13fc02a882d16ca1e9c8ff85c50b7e01f400a808f089a085c65a52d59ac60cc441e92d49dd7358c198883d1dd64d461d2848a9dd710d46b18331102a2e2c3ab882d0f4e47fc3f7c5bf04a904ee6b1883d03ce3bac5e2813b117a43bc19787ef191e44a23f7cd630eae1cbc40d8803271e0f84181848882771d5c6b1883d0cb23bac5e2881517161fbc41587a7027640f67c890ee8277182c41e85c50b8e16fc397805710060cbc194807d002a06e409d47ef902a2e2c6b1883d03ce196464f87ee9dd73bac32c8815207a2dd45c5849f8ba24e44415882f103e2db430f819d0b02127c8c5503d8cb2358c41e8757102a00cc3418681171600541948ca910053bae08b8d63107a1d5c45e8eeb006640f4197938f1006) (ReplayFast.packedGroup 6 0x1dcc3b88aeb159e27ec4b989bb154a05b4380827500662b0c0bf8fd7204a19842f3817910ca2c844728b3704ed09d63ab844882db2b3c573921b013e2bb407f87730ee227ec4b9868d0d1e1f7c3ec81bf02da294413a8a1b22ca219447291b704ef13fc793849709221bb213ac09f243603fc56c8757107e010c1d691b7095a1b8c7ca90b482db2b3c552897313f613fc0b68d8b08b61f4455a416d81b617a46c5919682c73b2c2f384930a6503fe5758acf15262b9c2d78719013e20fc90d8aed02c612b4287850915b21dcc3ad87710eae116c4fd897313763f5c65186950b0606640bb886110ca215c478886d113e225c0e88049024628dc2f78aa501fe2b0c75584e7043e3a1c4248533019e18940a7903281ff474407f416395da1dcc3b88757159e2bac54985af0e322b64576845b13f625cc6518695037e066440d83e102ee219442b88e5112e07440b68aa50e3227ec4b989bb0db61b8c1058163146e012445f850d0b063ab20b6cad912e6178c6c886db0dc6012451b816384ee09d2058c03317ad027e04f921b0162027c5738aed0ed62b643b987710eae2a4c53f816302da00cc224c6db095a46da0b6caa515da29fc4fd8973158605fc40d85e707d20ff44308865204a222c4728ecb0926130a0b1caed0ed62b643b987710eae2bac56789fb12e626ec26b87a117ae1b8c51b86f70066082c1ca83151586206c1fe82631372090c7d785a71bee198462040b1813e29fc5758ae701622b640b1875702da294422480ff0dc63f5c1f08d7488932b3c38c8a7f046628dc7838aed0ee61dc456789fb12e626ec4dc416d95da0fe47eb4163813e486a058c377013f21145758ae7159e027c0b180b1152605b435e8449154a2ef49038e4721822b0a224cacf15d602c45498ae7108a027c0b1816d0e3207b4570875901ae39141058e6515ed05b65348a7f13f625cc4dd8ad9001e30445708ac3185a05b435987190ba2391c3768ca3102619841a083430a020c34291416d978a2a92058c163013e29a44228aeb15ce2b3c4b989bb09fe05b40588ad9001e2b845e28aa502fe1c043598c2d0bce204c3768341068612448b440b182da058c53f884508922a940f686bd240e2b845758ae70e1a2b0c27f8acf02d62b843568ae70eb227ec4b989bb185a37945cc88511d662d0c9a187e5092602c424e8b4a88932bac573870d013e29a40b68ac309fe058c1a38a7f159e27ec4b989bb0ba2179c25b85e903de1124407834316620034425887911de15f4787865b0cba12d41758afe8afb198476444b589ea15f42c1861e889305b4561837b8ba233fa0f7c6b1209905b60b1809f14d221145758ae7159e4504860863d15b22b84552870d0eb21ab4366920702da4bac717816b03de07c458e41ef8baa12dc4b989bb001a23e40f7416b8b4e1eb40b541ef95c21ab457387590c323da46f2416d896e1d6438686ad0d9a082c53f89fb12e626ec06685e51c5e0d041a1836f06da212c1f08385074239840b687111d89058e04f8a6914fe21145758a5122ee4a740898163154a30e40f7873f15b218f45618d01156907be570809f108a29448bb8aeb253a044c0b18aa514d229fc57381ef15b21ab4409863d238507be12886bd0c7a2b0c57083e312e626ec61687012286177c2ee9343173241fc423416384a229a453f83e315d62b9c4b989bb0bc630e41ad820b01aa058c56c870103de05ec5708c2d22864d0c745919082f72dac1b08efb1aa205ea0f7cad904161adc0f88b1d0dde2b8486b87a706c23bec57e817b8e4e305a0b6c30d115e10dc3d7828d05dd058e53f8a6915d63afc61c8ae713f625cc4dd870d25c61e42063c78b164d027e42280c715c2027c95c817f154a2bac0b18ae715b217a40b681ef14fe05ec05c8cfe82db4ae4552816d01ba366c20a8a5083df29fc1c2929d072e10541b58a1b01e20dea0bdc09f257205fc56c870d154a2b3c2f38ac3076a27ec4b989bb1c1e17a4066817b07c2209c1bd81831be607bc971937525a907be1f083b5102a27ec4b98a511ebe41cc5cf82b91a4610d4235922922f905ee0bf8aa50bd203342f389fb12e626ec0bd8a51082a41cc413837b04161d5c0c18b0f173e1ac421a8f531fb905ee971915710220cf47ee85e682c7031c5708845076a29fc5758ae713f625cc4dd88f70f121cfc5b58361001e2b0c552817f07c244ec37b8a51253a153c2b1856d0bce3b8c2f4874d11063bec06e87a70e4e082c0b1835906260cf496a40c7959e21141da8a7f15d62b9c4fd89731376031c56c88f71fe204245618aa502fe294477185e901ba179c0bd834f07ea39dc40986bb25aa214c2a9938c82f71c047f88aa511ee05fc53f8109253a179c52885e901ba3b8c56183b513f625cc4dd817b2276153c0f792d50d763c5a0f7c733185a4d0a0bdc8f71fe22b0c53f8acf13f625cc4dd882706f61d5c3cf81830e660f6417d83dd086a0aac143846708d207bc1868313038e44e43a240c78e6629fc57386bd02f6294420a8d45104e15c403e82d3223e0b2484680c7212e0f741c2863d086a311407d84b5075e39820bdc6ad0eb21c344fd897313760e2c6228b0f02f6112225acd8f1d51112635683b513f625cc4dd88130892177c2ea8ea9158511261c58c450d5a1c3440984950eb22c3c109821b1ffa215400688b31176)) (q (ReplayFast.packedGroup 6 0x42f48bd90a880b3016c02e807f0102020c02c89a713f6097c4f184b3064e271c22589cb199227dc41d84350162270c1d286fb16f627bc19882e30f322edc5bf8dbc85c702c44e1813b05c512ce02d805d00fe02040418059134e02c44e183a5064e271c3a289f7098e12cc41e89ee8e8b0c9c4e380a70e8a17362e689ee8e8b02c44e180a3014a4dec4df812b01b630844eb44b380b6017403f8081010601644d380b11386131c66489ef13960cc4242848b07c244fc0ef88190b8a1d5c60b84b2864f02c44e183a10e8a0c9c93c47458e8a49e242ace330cca27ea3a2c0b113860e8447b8745137e02c44e183a1014e028c052812b019a0dac05386fb0162270c1d083e11bca27bc42a8e6492db0e8488d48f793a61c1c1714745a236279a2e6c7011ca9131e3868744815330746d640a7814e278c4fd92a32216029e1c280a7015217344df8391072e271c4e784c710aa27bc38087e890ab131c05889c310aa27ec4fb88f7011f20f4198882d086a2fc49c1848503be0f843e68819011e24be3928bd291ef20f405889c313f621544fb8331098e20b421a9383090a17141f08bdb100d131e05889c30f4e131c4f78ccd13a61c1c05889c3098e27bc3d38ccd13a627ec041808100fe017402c805b1c2a12b43dd89eb19da269c25e89d7117b191404b485582fe1ba61178d268b9b17344f78701098e384a2e6c385064e271c1c589cf0162270c041808100fe017402c805b066220f49bd8983086a112c12a83e113f6272c42a833b0e4a00cc4d389df0d5638a41e3861d105d0c9e05889c304ce0c9c06689db18ca275a263c7b113f50c9e4eb80b11386276c041808100fe017402c805b1352269c26383272381131e4eb89d30e261732193c22f044a183c028896d027e01f408086d70b82131c28f84e32101099e81c8129845e43ba058c9db13f6029405480b12502278a058c07f0102016c041805900ba27ec4ed8129238a47844e989f301620e644df8395139e27ec1338c6d13de19647fd412993e602c41cc89bf072a273c03a89f703ce099c4f7883d070a04a421a8c8f090d099e73a89fa825327ec4f9870911ee27cc0588399137e0e544e789fb0e1220f4171882f0cb222f2058c9db0162273c73086e913ee27ec4f987091e420fa44e58ec9138e04a405280a708d620a421a87bb13d6028c13386eb1e6a36244eb8bff13bd02c649789bf13e61c2477e820b1d52033484189fb13e61c244ed80a70146099c09486eb125e26fc6c489df1d520b8c3dd89eb04a2271c19380db0162275a497c9db13f627cc7308709125e20bc32c80a5014e11ac4e7866512ee278a497c0a7014627cc38489fb1cc21ba44fb826702521bac11f8efd041610d4414892f139e276c1d38ccb070504a64f9870913f6398437489f71dfa082c415865913b6319c4f18129137e24bc4e78977907a22f4171492f9e423b241f0926b138d04a602d805d13e61c244fd8e610dd227dc4ed8b591056029c051826704823bf43eb8977014a24bc7548129016a17f442486ed109a226c48886ab0ef208841ab88189cc33bbc4fd48f79caa27ba374c6e9138e39ac05189f30e123bf410580a506d20dbc1d180cd1cc11ba64f9870904a2029c05180a501520d1c13383270dd220dc92f46e993f6094437489e3211e272c47b89df0cbe442a374c9fb0c6e3ffc4ef89cb13b6175c6c486e91c513bbe73a89ee9813036c6044ec987f23c82762c9fd046d3aa605180a5073204aa735c3e1083e399679089ce9cc304ac4df4745814e02a43a24bd19e1a2f4485287890db613740558d3324ad39161638d269bcb0f8405380a91e42273c20f874513ed143605180a90a1936be33b8673154d363e83883169aeb2bb4915930a9acb1aac7fb4d45a0ee1a3a680c1df0d4a305e3e691fe98230eb44c14b4b824e0654095498d87562faa058c98d01612c9e40d881707fa1dd44344afd865601f257bc6db0dba1364118864900f926e667a8a9290d704e409e860f00ad21564c1884780d636da3efca9f0ed62a6a3c8c6ab15551e2e392909a850b1c9419883a505091d163b587ea8e23135c30485f68bcb1254777450f907637ba280cecb0bd912d640d823307c24a6a24bc3a301f5112631c90a723b60a843168547208e0f7a1bbc709146d0ade02a8dae84ef0d3c975416d8d5605b213ac2130d9d07068b28103176105b65758ae70e1a03fc04f8acf161e1b2c105816d04ea16bc2d381c114a2027c0bf80fe8383070471c8ab483832a947b9861900ca2b3c4fd89bb156a38045ab868f098207044288e6a84eb2bac573870d0fc61fac1708063161e082c22d89fb12e626ec34a868d039607048688a1b01162bfc45d83171ffa083c528841f075a0dc407a8d651dfe2a920b6cae715d61c34587820b0d96027c22d8acf13f626ec0b680670a9e155c75993050d2a1fac868819905c2022c45d83171ffa47ac528416d95d62b9c38686cb161e03fc04f845b159e27ec4b989bb02da0864109821b056e218413a8aa510d63a2c84442758b5e25cc4fd886511ca178c26084910c7a2b0c64d8ab482ff107c8f4416d81fe027c5738aeb14a2107c74d8b0e81ff0ddc5738ad9243603fc0b6875717ae00cc5618aed159e25cc55a8e012386350431087730eb61dc410b86b50d6e3ca47a3416d81fe2b64576921b15ce) (ReplayFast.packedGroup 6 0x1e2478686db09b2134431e8f71058a34ca006c80f067a0cfc367800d1d993d2e391864e9ce70e3c739412d876204b2275c051075e3d2c2754dfd90d222ea2dbc88710e106c60d481b1028115a602883a9035e0054126828100fa134c2b48526893f044457d41af80a20ea40d7807d01421324140824b0dae127a140c28105960a0a0d7c4d30b6e149a09acdfd026a1a140d7814084fb0ea46d84131952e2a9c59e81010b8e183c0988ab90c061c8c2718cdd0a3904c659e8aa702022afc54b89572102138c13e86010cb23fec5388131106e2b0c5608fdb1f0f34f44a68b228263171c30786a9026248942569186885b1ca421643b795822b0c54b83b7150a12f48c343b794e2079c54b8c03154e2cf432c891519c6401c417881f10360edc5ec4f61a3fe16fc2e28fa700293d7e03d832f0542493491147b78f6e278a683cd0713c5109e0c684269eaf21c45b782469ea7236c26c80969e8f23b44384d0980d2239a0ddc1bb1a111d567bb87549e533ca4299491790d2245c3be4f338eb229d20b9c7270ca227840b94c0f844a303a798c3af23053cae16b8d32821b043406541ad9a660cbc0d64f299182278a6a7c0f51a9d3c3e26c8f0e9e4f1c949a4455f8abe47aa5bbc24b16ed37e64368df8820f041c4244f219486425c52d4f198f6243444154f178f6241c43f24bef813a0e9412a8bee8b9b08cc1d085cd21193c3e3ca86de9e0f25cc3dd89629dff08944c6443382ca3eec1ec818f08653bf6575919915b1025604a8adc9def1ed47734ef385a208a41d1899e9ddf1da43b388609d5f08b47574ee9929a2182458c8b1109d3b5e7bb874e9d93213c4384ebd90a6224230ac56d0c293ab642488609d5312f45aa86cb057e377274fc86d10c12c9e89f848480b3016459341c180b23c62063c059038100e602c8039018d3a2e01c805925a9012e01c80590095339601c805919c92c0601c805916013a1e02c8e9e9cf700e402c905a988300e402c8c40972f00e402c8b969cf3016401c8fde966f00e402c8b369c5700e402c8e2a9ceb016401c91389cd7016401c8eac9c2f016401c8e169ccb016401c937097b300e402c8bd89647016401c8b22885700e402c842a9cc300e402c936291ab00e402c88d48a33016428c48d9807223622b3c0590acd395601c80592199237e02c88de9ca3016401c8f2a870f00e402c83868a4700e402c85228a23016401c8510924b00e402c89249c7f016401c92829c6700e402c8fdc802f016400b4923807201644914e2d80b200e47994ddd80b23772486c03900b22432713c0392681389602c933298af00e462b4bb180b22ec270ac0391c4d384e02c8e7a9c0f00e402c8ebc9bff00e402c8e2c966300e4598482580b200e441246d180720164368462f80b200e43174df780b240ca4bec059007225f26f2c0391fe931ce01c8c728be300e402c85f09b93016401c8f868db3016401c86d88793016401c83c89b7b00e402c8e3e9b5b00e402c90509ae7016401c91469aa701648954d3f80b23d7a683c05900724472681c039222133c602c8039206132d601c80591c49307601c8e8693ab01644ea4c1780b200e47f14c0d80723e7a038c03900b201c212cc05900720962254c039095107fe02c81fe97ff01647c449d180b227425f8c0591de52f6e01c8efe964300e474546f980b200e437c4aff8072016476b49fb80b200e477449f7807201647b049c5807201644e249f380b200e472849ef807201647984979807225e24f6c03900b23bda4f5c0391bed279e01c8f56801b00e400648538072214a425c03910950a2e02c80390515213e01c884e909300e442449e38072016457f487180720164438486d80b200e443648598072016442c486780720164433408b80720164045485780b2215a434c05910d101a602c806890cb016443249df80b22c82430c05910c1266602c899893b700e46e449d780f637fa4e9ca2d1d7628c24e7ca731a7e29ba237c43508dd0f7e67883de939714a430f49c797be357a372c0590072302c3378b1118da207c9be885911f23cd4355866f0dca13c47528cb493871c2c5fb49bfa48e39e451649bb8c1e4bd20b6c16d15b1268e52c8f3514ad267e073836a93372a7c87a8a94932f00e440f8d4123ad25de513871b155d23de02c8b9b11ed24765598c65154523de80d912a914f340c8124855a0ea1e6620d90ee8e8b18346b947118e32229a2e6c7951aa500e601c899a8acb1594153891c82e73cbc1188d32807b016440b881b0c3e1884160855502e63c6201cc5cd007200f44dd8711134619943024711807200f43199081132d17364cf85d71f6114368648a44898f0a9c150816102b214fc03e44b381363baa193c3270f0620e45af8ad516d60d845bf872520750c9e3c18839104e103c5328c0d157e20e46f78aa10ba21e0c5af8e0714990b8e2b1874c84bf1ca484d405980b227ca095c40f1b7502c66838818814f2dfc41340a38662028a052c7252241028e1d889ec8107103c4de882681031c9c85f407f82b601f202ec563227501660538327138e01644e792791e423b241f189f7139627ec7ff85cc80b3276c02c885513c5016602c8327138e029c05180a500ba26fc47b812b019a036c38889d680bb276c02c80b11386016c4e9870709da143202dc1e7074a183c39380511b62))) (q (q (ReplayFast.packedGroup 6 0x2afc38983850d563164128834712ae045c9728fd50736296c1f088cb1f0620643bb885683530e140968d65150a2afc7938ab90e262b0c88e8a5b0812112c9888b090352388a6b2c12d157e3594506839714e225b455c8f1f157a2b0c37d911d14b6102422583d9223f05f4988511d956e2afc4ab911b9f063cb482dd0271fbb1aac8318b229e3f04b44b6911a9acb010c275c60d09d51b1e0968385157e0e5c5388d5917d62ae41058d64825b2afc521838b071e0e445148a0d1e3e1b1c5388a431fba1834096849f20b62af42b4872722372ae4888cebb158515a6306812d093e15a282dc60d0e52416a24fc1db093d3f7655b8a8519922a9c5618e01175a12846a1881f1fb91b1e55f8391141a0e3c514838b14e22a9c6648a5b08964dec55e87010d8e2a142768ac3202a1ec45d3882d17ee1bcc33c86b722170ba47ab46c7957e0e2c538838f14520e445068f1f1992296c225937b157a1c04305805b0d8e2ae486bc76b06a71b341a988189f870ba43794f3d9992296a79cc33113053c7e54b8aa710360d5463249db868e309c11b8a71066220f47d189891b6e0052484c1791bed1b1e355808115711aee54b80d5154e1ec44ed86ef25921aea360c0dd1f851aee0f88f5689030f8c19d83b5157e0e2c22d8ac322ce336c7218bb308d2119c7d08e6505c221e44338909090219ec1ad86f9193207340e78f3889031204277cabf0716296c19d83e306b6116c56191670cf2119c2348c9902ea303405b8f3c8903296c7218ac288fb11f424083708443206415f895710c223c42e782211e3e1d8436386c10bd6204c0fa80b909de2122110c2bf10d222840e0822103ea1aec6384f1f92ae206415f86c910d20704450822103ea3c7a6b6cd8b12ae2a9c6dc9187242a3194432834f1026179435b884e9a5f2a9c6978db91c1e255c7ed886115863fbc69e891510d934be80d8d6c91a3069c697440590ae070446888170809434e0d28c88a19b2e9490a8e9ea18b0ec40728138a18339fc55150b5a24638024f4c7530e9e311c2ca89e8a14b3de42508bd8932f3de44cb4e518116460239cc61f0a561ce2090c1210db1379e3838cb686c71ab471e41c5838a0d8a39cc8170e72085a5e1c6ab17860bac7ab4d8d902e34163ba86ab042d279e6a0868d102e206c4f385591aa5312e5d78f7296970754550415d82ba4d3a000c009000234223a3c9a9019a2cf42f5450392ae2a5c55f80db18962ae41c8880d1022174c2ea8de71b1a0d741ff8503157a341425c87471ca21c9451447478416255c25684b90dbe219403487570f02213c47c8abb03e61d0c3a385811ed1140e54b80db157e0e44408835d1bce0ffc6c685d50ba620344ab87191f0a34144ef8865109e07c437886ef0a062d2c59b4d059a0a2a5a44bd0d3061e0fec21e889708d93ae61cc8eb8a12f079c1d184090896121c41e918ea1133cb441587c513e620ba330ccc91ae6290a2d0c0670b423acc3b685ad0fd61a3434a82e10cc2073c18b9083811622ea83bc72309ae18242e390ef0a4e08c4029505b835e3f2c00a5051a6ce3c32823c52b0c3d40e61cf85c50b7e09549c14fb39f66349a819c33122511fd624187f5090d40c637d90c320d22d4a808c83d0e4a0cc490c909a82a30cfc0a8500184623cba7fbd37d12b221b21b3c3671c7d3fd652480db14253fb642788f49fc719bc3558c17205a4b2476c861f09e23ca27efc3131fd907760ee811102813a067408a489faf19bc5d28e2d0c422ebc0a84fb18292037c429887e9f3f14cc7654f9590fa21c2684cd0909853e2632f882f103e1284310819d17b131462568c509ee702dc0b881509e57437c5544ee587e627ca766c7410e8614b4297828d051e204c1a183bf109620d433a89e282c305841ec4e2da6fa207c4f142ff84960bfa44bc89703a5364e5dc8d929bdf21644804d9390da364a44bc867112d33be2d889c180d224024a2c203049d129e25386da8d171a2c2364863915a278a3a8c0d501ba3ab2287ce1f0ea10d8e4368eee83d737bc410872b1a6607ac162817e83d71cac610850f083e1944699907510c63e6c3a78753188e16540f58015254a0bdc1b1848290c730843a7875324022702395c50f18423dcc31e8ff50e56103c7b9850f184234cc15088631d322512431cc210a1e3e7c6f788631ee61cac207863d1a660abc7c482a1104233bc5428a0d12ae3f5c2d787b11dca1fa4716830715723cac76682310e6133be6778fb09f13259c5468ac9142a462c55e8f951cce3b944ac91650f8e3a7a395cc210a1e218c7b9863d0e56259c5468ac9142a462c5318abd171212848b28e6713e60abc699472b9ee61cac35e8fde8e57143c7cf8f731842218c31e8ff508b63f8c7d88f8904c201543958d3306560e94141823f19de3a648cc8ac49feb2b2c5718ceb157d3f8e55b8a851486296c2d787b1006e20ac5bd866b0cd2110443692910fd222d46c74fd78c7a2adc5428a0d0b5e40027d8cceb150d3dce31e8fb090c7143c61088631fae2b3c5498ab519b23dca431c863155d3f5e7eb8fdf974e143c70091b100663b327ebc50f1fae17845d34fdd83422f627ebc7b10d7a143c96d87b1218a337c31e8aa69f632a4c2878acf15863e9e66c8ab49f3f308437b8ecd0e1d3e565648abd19be2b9a7c4cceb14b904b6079812c9d9b) (ReplayFast.packedGroup 6 0x4bc54281270f4e3fec32c882b158511ee54b8a0d167a30c214fc12f150a04ec51485c7107a191c6938a9708420cbc40586f70e462ae40478a4304322afc1c7829f18624dfc506412f825e2afc55c81270f4e1a24561882b105a069438986ab19ce40d48318378825f2afc383812e88eb0cc4497412f825e2aec09387a7196e2a9a202c1a5076f0ba41bc412f8d7a20f43eb8127011e290c22d89570e663d043e68ac103be332452d844f10360f8420083ff080a12246a6854f0fe20cbc4ed86dc824f023c5218127025e2af41db8ac108f619843548abb0f02332423a8a5a8f53171c39188008d53049c0978abd08f619848088a29076e2b040478a4308b62afc6648ac30d431c2480b86b320c62d9463681a517b119861db8ac11356023c52183b71582049c6648a5b08f6198423ac3d71a9a11d43a64661876e32ec56044c780fe1d3223dc3e1076e206c56043b7824e04bc55e9055107a3ecc1db8bb70fee35fa1dbc83d1cda1ff4907412f88f62aec1db8ac1011e290c0978a29132a054c55c412f874a0edc56081270c9604ba23dc3b700ea2b021dbcac3076e049c04789570cc2296c6e688170eae11e63a6874f10360f8423ac3d900ff0a9415084c7002a14ec7bf807e876f2aec3ad8127011e36049b083e107ae0a1c3d4412f90762dfc493848503ca2bf2093c08f148611d45608127076e2af42df85b91e79049e23a8ac3025e2af4560808f12ae1984093412f88ea2b04097808f23fe1d5c23c447588f611d47d98abc88eb2b0c21a9055107611d223dcac3086a11ec12a45b9889a346a23dc83b0b7e16e455e8b7f08e904be561812f08f6335455e447b85ea023c52185bf0ffa1fdc00a8e6d089e3cf4560447988964d8223acdc1047a2aea097c12f157a0ede21a8b7b158504be09791d9158504be23c847508f6023c52186a90d422b0466481278896296a047cac3024e2af441e83b7207204bc198808f23fe2e1c5d58e31086a07945b28d21157534ae02484ed19f3248c3e38f6f105904be09783b699271c2455f4bab86620eac242408f8756023a5c3c3e122ba20642e2875723fd2d7e3ba89de91b73d840f28d20824f0edc56189571d762dec3d88ab9105606940938a5b1b5e2e42093c3b70812356484e9097024e1d1e07d8bcc876f2b041db817e88ff416455e43b795822654183c83b00ea2d7c16987a48357160c1bc41a992ae279c55b412f824e2cf46478127152e17a4066909c824f049c5068c8f20e9049e1cf8df5145206a454281ab041604bc8ae855f00fa427455c8f7705a608a40668127012504be55f812d025e2adc51481a9150a1c7c02481ab041609941798ac3117e0b7408b89570a9e206c183834708b60f8415c81311bee277c2b9902713c50bce961881a83570e7c0d541a9873e06a40d5cc8f06d106a60d48c8f213906a61058abf025e2adc5148365035247dc116854f15722b0c23f8abb035610d45d68aa683572b0c4ab8d4d14b63e0c700908883530d9408b812f073e37d404981a90abe08d417c81ab04aa04c48af82f3013242841c141ab89ee2eaa0d4c4c9041604bc55f811714522ae411c847f05962aec09884f71acd04c61cf82550906388c0d58099128a0e0a097c39f1bea28a43cc8fd5213a0da45068053019a082c32291f70abe01f40498d2315723ddc1658131024e2a142648cc1157a40e48ff9225025e4e0a093cabf0e2a0e7c096804919f211fc11f8127157504c655f8715073e04b4304847f150a2aec0248cf9047e049e0938101070609542a28752825b04b40d48131152e0db45388abf10aa28341cc88bd14510db655f8395072e28341338a288263178c0968385157e2e1c1db8ab902620e64514823306d202941f08abd1b021d1c55d84ad11b504c650685e3167a2a9c0988a8506da296c4ab8ac3122a3dac8218ce31b8621b443083f1103504c60d48b87076e2ae41b68a5b0bc60e144ab805b154e2cf4561891519c604c455e8b91971e21b45ff413183ce178c0988c9310d50ede5c381a9025a2afc1db839919822af481c8ac314520cc40d4883d025a0e140478cbb100d023e3d3808e876f2e1c40a85e3035228341db8cc115790ede22d883d076d2e1e40a836d0bc606a40968385157e29c41ca8397145228345538b3d170e34bc55c4b87846626a414480cd18ee1b8a1b6c5e3035204b41c28abf1a562e1c55c823306da03344b68aa7167a2a1488c87250bd62af42568bf919da2aea5c3c12d035234ac1c28abf172228341cb8a710812112c6608abd107a2e1a5c8c12d035234ac1c28aa7172229c4697cd2f157a10b47f28a8497232afc09681a91a56010c0f38409150a38c425e8b91157934ae55f8a2907320e54506909714e106a6647812d157e06a45148399141a0e14631c36b08a203348d28a96835304b40d484b5157106a655f86fb03511b1e4808d448353205c3b587750eee2adc0d48a97157e04b41c2895710360f8436386bf097a2b0c81a90631ef2364c92e8b228d8f179c2f780cd1aaa3a420d4cd65150a04b41288ab7157e255c0d48abd0e32353c50683970d8e29c452d80971f063df42a788691176318c55c8f531a562aea631c5af0ed6394c63182e1062d353e09683851a9e3f546ad8ab8835304b455f8385035229c41cb9387141906a60d4845b025a3c9c55c8d65150a)) (q (ReplayFast.packedGroup 6 0x10f421f916702ae290c097864d1a4e208c41086a70d3e320c6328ee3055e3eec8ac83d7095a033436089f500363a8c16286df1ff22bec48a86f714523b744f6412f82ae290c0478a71158610fc21e8253157e0884553812f1b72255c55c826325c61db423389df110a278c6198ee3267d0fe639386da84c7055c521808f158629c421f843d04a62afc1108aa7025e36e43eb895715722f2c97188d107f2278c80d845d13be40843f54157811e2b0c8b38253154e10d46938c65019a355a097c08f025d049e0478127025f04bc8b38ac2824f023c53881571582098c6938417084a049a233c5e701ba1b2428843f9957e094c0478a7104422a9c97185e31f52086435d8c6484c7055c5608d27086a08843eb808f1586459c1eb91590b3a0a1c55d8ea316862ae20abc08f14e22a9c40d83e107fa0fec1f483f908ba296c5218253044210d46418c3518ca2aec0668d4d07b20f5c03f8817095a08844ab87570ed61dc455c89df10ca239436d86e30e9a1bdc66b820b0f4e28a413187e904d20ba4254850702ad08861108ac2856310fc1bc422184422aec158808f04a629c44ab8aa7122a34f473083fb1ea908860478abd08ce2ae43c082b114e208845fe8c271485088655e82b1011e29c4129894d08ce2ae43c0812d157e1a244ab8a290e121f845538db9184e485448a8d3d219a225c1fd830f21ca34ac1108a8504d21c8c0918c770db5119e158808f157e094c5388957129a2a9c5618fdb122a34f459142f7867217aa158cac1157a2b0c04782b11ffe459a158caa7011e2af45618a71105e11fc5218fff09dd094e54b82b104a62b0a158c08f14e22afc1c582f684a7119c3d8882b105a119c3d886a9157e094c54287191dba023c538843f087a1f5c1288731152e0ac455c868912ae3ebc64385a50b5612a43ab837911c6270c2768b59101a203c42584c50dba223405a8e85041628341ae84e514851aa6233808f14e22dec21f8abf011e29c47f78253150a1c64553855d8f6240542768bf70de61adc7ab453789da134e43690990db1119e0478a71157a0ac455c84d314523c9c2338a4289a7023c5388a970c8e2b044a684d289cb182c1d18b1e89a72afc1298a850e3e2af42698a430562023c5388a970d12255c40d881707c20fec2288a0d00921394432806911ca24044a08d9089cb1c7c2ac8f9289a7023c53884678902296c7ff836d984e2b02158c2b1191e0ac41298a85011e29c440d8ebb157e04b438990350d564e048248fdb152e255c1fe83f9164621944348a43087e3e8443e88bb08a211ac50683190092038a158cac10562296c55f8253150a1c4c7ff8abd0d561ec45fb8aa68563094c5428abf011e29c454b868912ae1204521836d09a60ac41f48ec2856310ec3898bb31c86336c234846703323034170886d1cf6230444988b503a61aa4272886120d2430c15891450d991396170806709760c6462287dd0fb63c742ae84e50a6d1aa63898bb3062a34aa269c08f14e212045218a9706da10ec12983e708d206fc0e48a0d0c160e8c13380571979094e54b825309a62af455c91111d85134e54b84d30eae1aa43cf881715811aa68778a9689a743bc26b808f14e22afc23d8a29072a1b8c304808f14e2082c11a8a430c8e3d3456080cd173911ee393900084a72a5c30485c704a62ae439184d70a4e11ec6498a2900a243bc83b87971e5d11ee39184d71d8e2aec2e386090a3a138c4268ac284a72a5c3238ac11036023c54b864715822afc37d86ab08f613fc538895707c20fa41fe83fb07f2296c52188170eae1dd4430806911ce094c36784c10012002c43a85e484a711445068abf0c8e2b04047812d0df61aac3048a7112ae082c94d836f1452014c07b84d3244a138c56186f105d6418c1298925087e4dda269c4c909a6140a23dc6bd1355108655389571b72253486642f786da290a16ac3a3173e03ec839412f811e29c455f8385025a0e541c58ac11452290c20a86e906d1049e521848114b503e68b1870102a61d6462287410fca07f442888a31ed1023e561808f025e10845608abd102e1dac55c847b19aa0b5417b80f90ee21aa489f812f157a049c3d38b7b1056206c0978abd157e023c52181a50e02079c09387a712ae0e9c8c789d5154e016c17491310de51aa62108ac1102e04bc55e87730cc22a5c0478a4310363b8c6b6466180f643ba281d00f1ee103e6047812f157a1d6c55d876b08f633543b88773024e023c521869f191e140c87782a10a360f6c2ca8c1901f10bde0478a43024e04bc55e84211582205c3ad8abb0ed62ae423d8cd50ee21dcc16a82f7191e140c87786490c8a0a8428d83db1ee2165460c801d130e3adc04c81df22be2622281ca0d12ae2a5c4fa85e90ba6140c2f78d8b1a110bde0478127025e2af42108ac1102e1d6c55d876b157211ec66a82d503ce323c244848705ee0ec4814915f0a36165460c8eb688f73cf4521442190760b546938421104d0b563ab8817158204bc55e8abf024e1e9c0478a4308b60b540f2878f13c22aec55c8bcb02a631fc6e089d90fca43440d282df2106363a16ac757102e2b0441d812f157a1934693878f05aa2aec14fc4351b8104be0979369158232ec097c29f158204bc542813b0b8e20f40478a431992296c330847b21de0cbc205881710161c8c7af88768cc3) (ReplayFast.packedGroup 6 0x336c58884350cb228e400d81690f9a11246ec484190822c5c42948419042210494348539482214c00d486399c228f2429cb1114a121065248a3b072e28047048385253a2c5c520884110a6379c51e4853806601446da85c70c1e13f42cc928b214d21065208c75148920865278ae9071629f23fec7010ddd1b9603e80eb249623a411c447995962ba45508aeb12d62ac48da8e6f1726299423c801b10360fec372854f10c2302c3fc881f10d91b9622d83b3193e4b2a23ccaeb17262994417843516221e9c8ad85cf0dca2b543c084788fe302ac64547dd8c3e18940cf8d128fb713c45ac82eb0f911ece39493128f5f1ca4028860f09f91d0e7e08743145e2b447fe8a48898f131c3a7479f8f9221644904779872e286a3b8cab3237e17fa182c2a508aa0c12395c5e70bd203647194719882a2dd238bc3e11d3500fe01f8a8c840b08149a346d190c60a42127c2a5049d1a7e4ac8e2c8d2b071c21f84688a5714bc2958eac8b2b00a43eb821b0426086467f85d1183a17742ef88b91096214c43f859514d229fc1f18c7d06b6073c0e680e08b2b197c5c4882b0f8a38b44fb8a5288ff1d4c3a785951dd50db61c5900c85af0cb416b42b98f5e3b9a100c2191ffa39cc1ac81790acd02ae4ef90b0803702ac53882b91486006c1b6407f8f021d3c670874d1c3e462200dcabf015629c415c8a4307161a7c561801b156e1fe425087e113c622b403f86ab08fe1ccc34a86d1067a084c100912705291b465618abf015629c415c8a430d2a255c00d8ab70ff21f8403f86ab1a522a9c360c9d1067e344234ac47f0e662afc03f86fb00362adc0558a7115860ae452187f90fc212844388887102a255c34a882b174e1bac3608f57154e1b0e60b80c08d831bec355838b067a084c24e91271cde1b3c354c55b1c25158637d86ab0716449c818821b067e20a4367884b09222f1a23fcabf00fe1bec00d8ab7015629c456182b914861fe43f084a113c622b434f8abb18da276462e8fb908fd0c0e12381f9001630f203fc01b1572380415c869f14b62b0c417882b18da2e9c21a87a715762af48ad87830e9e3f9c03f83d922761584036cda30e4a01b215cc0ab14e2006c55b86a9141a073c55f83971586255c15c843d06062b048728407880e1a3a181cac3057210d41a3869f14b63c845cf869510561e9c63687b115762af48ad83028d2b006c70042b980362adc0558a7115861fe43548a0d0d3e20bc4168bb30d2a0ae45604695815629c400d8ab7039e2afc1cb8ac312ae206c1fd846b05c2101e6e490fb102d0ae60558a7100362adc0e78abf072e0d1c40a846b08d20b8473282b9116a233c47d840700ca05e434a87dd21d216ca35dcc8f08a11aa63548ac1015629c4561801b156e1fec55346a987461a7c52d841518c50a6e70c90b305351a9e1d18e19216641ba34fc0ab14e2006c55b8ac31c06390a326c60d1e9916ae38d82688b4b3b7c4f1459d901a1b0a2a2ce330bcd14460e3812708d1141e38b8d45009a11941344503a60a1302273c3d7054234ca254c33f109d11fe55d86b31586006c55b866915761eec4168ea70e9221345cc82e9093214c446081fe815712a4055430380fe3f9a111c6ef0de61ad427a41a99642179a01cc4bd0d561bec63c821b042600e2055c1a91486296c19d80ab15721aac78d85031582308455e847f158502ae2838503158206a45218a5b06762afc00d8ab7158609842738a850e4e02ac55d85110e022af441c87930662088c12f938f17aa0c0c5bf89af00f914463dd86b310261bb46368dc3204e12847a3849a89cf06a455f801b14b609841288ac30a0e140c560845b156e13fc38384e7157638343928dc3204e128455e808b0f6216bc45d8f62862f4a4418b450794b6140c56081a90a0e2a143958abb09cf2afc00d8ab70e0e1acc561826127021eec62e884d16ca370c813825113ee3d5c0fc84e7118230f2283ca5b0a062b040d4801b02e60982281c1a9148612a479e44ef85d22f62262c74d1c3e2012254c01b1c022b0c1da801b08b62adc4178403903e4292131c7b30da105de16088cf11f62444201806502f205dc1318778890310241b7836b075608e2131c5ef097a35120d4c26315820d1c22d801b158638040d442639586098c55d8253157a11fe00d91a0884302d442542639586006c55b8c75154d094e20f8dba84433cb4591412f871604b675080dd25d5023e25e804b0bcd006e0978a43025a2b0400d82631571006e00d825321fe2a9a00dc47f157e094c553808f14e208843eb842117962ae4097812d1582006c3448957203e349c6418c65055e12dc4ef8865112a21f42408a29062a11ac4e480d1024601c41344481825a2b040978a431a4e109621283d488ff2afc1298aa7011e29c40968ac1025e290c1ca8397145228346938c65084a03347984421825e290c0968ac104c72b0c00d8253154e08846e08abb1a4e320c25692ee825f04b456082631572192c0974263811e29c455f838b04a608845538db912ae4b8c0abcf231cf104be0478a710442120452d812d158244ec00d8ac31b822aec3c4864d1a4e140c15091db0a8a3baa096c221003604b40478a7104a62a9c7b28ac31a7a3fbc21041278342434a00dc01b0442049c3eb808f1081006e129808f14e208845538127086a1f5c2f189571586)))) (q (q (q (ReplayFast.packedGroup 6 0x175c39c492f868e0e4417a8cc9143116462bc902126ae0de204dc7e50ab21fa2019ca6f011a382451d8391140a00cc04d8385125e29ac39480511206183c2e384fd0b324a2c53f859121de3cd45364591940a240c2c885990b8e183c02887290a4e19bc3198a6d0c72173c03e895709aa1bec53a4957940a183c04d884d0c0629dc0808afb03c634d2497c08d14760e4450280331e02382404d87070fae1a2453f892f101a418c17584d3128319e49bc8d42925f1c1c614888d20ba068c85784d286971bc41758f57000e389204dc4e31206301c5374033806629ac04d84ed14dd026e51d8f01006629ac53c870114de0d2c614888d013619dc53f409b8346026c5fb86f30d6e3d5c174882d14fd0d2e40686ed01371ec453f403394760e445028e09011a0e1404d803314de183c02881dd002a24bc25689410696135c536908125f617aa4a0ca790e02203440882db09ae29fc53a8ed3178d24be2dd85270e4e0d2e53f8a7519fa29e204dc08d14760e44502860f1c1229e42718a6f069625044978dcb013525062fc8ba714fd24be1a584d714ea12b453c86ab0e0228ec367834910250d2e704808d14760e4450284e314de183c53685cf06961aac53a8cdd1b950d2e16d8a3b14de29b42e7834a8137026c53f471d86221c7228cc6650a310c766c7831c80c3018c0304003867a000a3eec8110fb923a633292c48d0f112c47444c79b0a131a32ac07723b5186630c86868ca7186432a454b8c32194a00ec6190039059e30c854a8037059c00d463b8c76006a31fc63f0035190e321801a8c5b18b400d462b8c56006a0afc15f003505960b2801a8c7b18f400d453d8a7a006a320c64100351a0e341801a8d031a0400d46398c72006a31bc637003518d631a801a8c6718cc00d45478a8e006a2a4c549003515062a0801a925b1f5c57748df804e3a2a38ec71d1cd514663d88e0680c3018428c40038006237a493c381259d24967c08e16924345fc53248e9874e463a471c3f11dc906be30681ae919f0e946b148a387164b8a44bd34b15d122569908ae2910f49d457448858e4a4cda43ac5d1208d210638f8eb88ea3009c3a845cd8e4617323d9c9bb0a39017e02f8b00885b0e8c21647a5907639c23c6c02b1c651cd60148ddc8c6301ec91d46058056385214dc3a305350b3e03582ce8b9720ec9b545b78e4e42f22b7c3ab0add142e3948fca864301ec19040ef8dee03ba26fc977156111263c68dd088671bec5754381a6562b2a19bd33915950bd65a08a6485034a74575424da2aa2b72113d05715d1081e6f88aea83af26444b541b795e22a820d8caf3149905a61038a328067382451d8391140a0234537824d0c1e01441c2929d00660e0c080908114da020404dc647246d00ce21a82f5050600cc7ce801a811b05a41c58a6f013605a41c5808d14d61c1c7c781b10f8a29fa0d8c09b02d20e2c0468a6b0e0e0e442768d43185220342ed82eb253a4de471240e599b229ba04dc1690716273a046c169071638244e7808d0e5206da046c1b1070205a41c589cf036e02340b48e090b7a0e2c1c88a0514de01444e783850136075a046c1b11c12093404681690716273c07281b7a58e29fa072c1690716273c53780e5104233240db845714a506de4108cc914a610cc00d85d710361cd431041b182d20e2c7048391140a29bc1c281b11f9606dc1c18227002a039422b88211992294a113c3851c1205a41c58391140a06dc0d88051139e29bc04d85bd03af3d9c3068a6d0b9e17fc271850a837b2c9400d41b783623f2c0808111183e16f44e78a6f1912137c3068a6c836301441408283139e29bc19b8f45013a43740808c890c0a29b4271860d0b9505a651d8397140214340d88169147906c652081b1148a0e142868d4302020e0c21a8bad14a106c6286823f036228f438392f2836328ec1cb8a010a1a05a60b48a4b174e4a7209ac631003503961c58391140a273c5398191013238241c2929d018229ac09a860d14da173c0728a750d5633c400d8e2914a631d443a8a7681831c1c2768f8d01821f143e385b681cb178c3928a7318ea29dc6b887251e1a089c7638111266e075c0728611031a3fe2072c4cb01ca357209ac7291f9601442248a7314de04d44e784df0b3e16f43498015037e04440db81b10379137e02887290f66149404d84e319963d9a224c7291f9601440ee85c71b6a20dc3d2801482d338243948fcb00a20e140b484df089207742e38db5106e3d3c3d2c5991002398c94587830f4911261c28e0902d2137c94e80510e5229148648a41089231d452487831a1a28fc42087b30a4e026c3e584c91ece361436b48418b3e24b226fca510c1e143472e860d147e183c5228e090e523f2c1c284df1082291c678801b10eb1e0c84a801508ae4af2420c0510e523c3476382f9044e132c99b86d701ca062409c44df8c1e11262868cbe82d328ec410929d02d2183c52287fb148105a694e8a3b02d228e426f843b00363e745204169a53a28ec0b48a45148243245d684610d1d05a6420929d1c121ca47e58051070a07742e38db502d229047a7928b09ee112421a8f9d10a7429c00d44df908238243948fcb00a20e1465f850d03ba171c6da8f4f0a4e13dc31a8e370c66137a224c3851b9a1b5c09f80e91ad105a63d38a3b1082290494e882d1056) (ReplayFast.packedGroup 6 0x35945568aaf1acf433c52c4d658cde3e7472191a919d2298a6b1cb891f3a2aa26aed12515b1008e5018a0b0046286a6adc3951456289c7208a1e9aaf29fc1ca8a369aab29e406b8a749a9f2bac86f8ab09a5f472c6734d2ba7164dca615c1a51855346e66f863c904f44dc4134d1394ea26bc36543c190220f043104d11956219bc41a4d0d9c522992684cb890c79007e00f809d0a720aaa67fc63510a6457419787871a021232672d14b0125335e2a087529613131c5844ccb8a921d32661c58f1ec132f62a08dda96cf3cec28dc2a10a3616e4316931c936f2d9c2f7432b8656102c15089b69967079c65485b910a6102c3964ca98a8e1954429467b811219ea651cd8b13bd1ee689f81608f6f1ee43db4c8b99161d3264fc8e9148105de1f9817699271d3491a8c8b8a8201f2643c1650f9a131a18bc5af062e41b2642c82b190a1a3263ec81715d1318e7f68f68983f19e45c847f597be078420687f4831b183c0c68db0983332a43a64c0f8b5e1c4c22d8ca3181b19ac33488290fd24a4483890830639301e32f899697ef362c59145d58f4e443217ec7b10e021bb44098ba70ba6173c2ea85830cd60bf2382c7050e0228ca063c65b018d2f8e1a3838f02d111ee0b9847a97a7292c2868ba697972dd41c88a1b142a2ea4507447b8e4e11ec85f4b9d8cde18ca23dc609173a11ec07f90b517292e763ab8b9c95772aec5714b9d81fe205c8df8b9496eb2ac41c88a0a96af1c9c3274b47985a2b9a5a0c5b907b12ce627888488293052457580950c022ba45148a0d956221d6588863690633fac56e47d5a04a18da0a4ca29029218dc575869914f6472c3ea866f15611f56418877f9ffe29922b9c14507b9052656e86990ae60522352c3a322dd15ce57487670ed22bac2b98a7b12d62b020a4c14915d514568268b30892f01ec03b865282931a943bf814915d22ac434c8a7b14522b7428a863510a6309c40d8b93149a0f8453282351d3a49b41b484971f7514564b5866f10360ff4777881f172d052635e8aa115621a6453d87d714522b744b58815106e18dc693851515d60abc532866f08764164526833b10ea05223bfc6a515422ac42e78a2915ba25ac9248ad51b8e18dc3b1876515d619bc3bf8a0c8d4b28a431986a515622c4457546a5a3962baa34cca290d322a84877832f0c8e492432486330eae2ac42eb8aeb0cde2ce435282d1168d1a6634c8a290faa2d0441e8be2968328a43ea8d27065e18dc2e88699107a2b742448c5b089629348a18a648d4b20f44058db70d4a2d023ead2490d3228a43ab8b57151e2b743598ab116ea1f543928a33173a1e9c4e14b9d907a3e4457590e710a52e1e31c807c96eb20f42e285bf0d4a0954244832f00fa18e48738aea8fab2ac441e880b10020ca43ea8aeb16ea439c31c4b57a49228a441e87570b8e1c8c3d4880b06522ac43ea87570276171c2cc85259eb61eca27ec5250b3213f23c5c13b00aa46ec9c746998eae28a434c878b15d62ac40c791cb16ea2d5c82a924896eb16fc41e8db710020cc4197859900fa18d42b6866f0f662dce64a8a8e96af1c943918a330f33270c547478b8d662b7234ccadd0d662ac43c585cf0d311e2e5148aa10f322a845ab8a6514522934323878a96af28a434ec645227d1a665588a290eae1a64526841f207245749248aeb107a18d43378b3917a6200419487d48d332bac5588699145238a4532913f0d3a2cf66198a168d3b20f40f38c03151e1cdc31a469994522cf49249055107a349c34e86991f660cbc2cd8b4184aa122259ecb3d0e461c945198aeb23962a3c56e86b313862ac259ec757145220f45a08b3d002a0ca434c880a969b33245324b418b7e166c4004b3d907a1a0c8ce8aeb15621ea455c4b398e46262223ac83d08e92c9655c8ab0931330a454740c98c6a18e4064883d1b6e202c2dc920e8eff3ffc514473d8b8e330a1e6c725107a0cc40ef8bd3131105262e8877f02920f3439e86248f1733245744301a51e2ba213fc83d20661c94198878b00aa4e3c180827e963f0be48ba8cb293f30a3c4fc4b17969a2a8255dcabb159526ce265810f0b130784862454d8e4a3472253c725094e057c36d856d1109129e39281350c861904253854d136601f42c4832d26992c0621a8b64894b418436e86e302ca006c3168727094a496400a4afd904e190489d4af38d663174964824506051b4617286d095e3134436d4abf8a9e2afc7534ac3984e29ea560c5f116c91c6638c841506d60da407d82fa957f0a1c89d83d68eff01a448c877e957b197c4f34abba1ea2ac255cd0e7151d2ade2e19148954f190403e42fb87ba0bec10244b38ff22ecc4f14099813208142594a9793c623043568b39187a002c24c884d176a1bfc7ab4a859b5a20b2538c8270c822dfa52dc5cf1561290e63a8adc9453263c5754a0d94ca276c297861e93eb13c479a49db90262db41a08dbc93ab03443c649c984f2303a4ddc823166526be53c8f3314ed26464c88aae8e3f4c3c518871f15192646556875b1565227e556875915551ef601a8a9e8c032b743ad8ae2820f175c44d889f10da33943008b57020d0bf627a88eb11de212c755885885af1acc4579192855b1acc3de8b7284571c94196822b10060ab411882d6855b0bf415649778c924c524abc60901011a5e2e886968e73)) (q (ReplayFast.packedGroup 6 0x1dbc58cccef0fd126d63448e7a912b159c39f48638ba2383a39fc5b11bfe1faa387c7b109d119fe3c78c8a89d300fc00184e914c619fc3c48e0d19b61e9c3a692571df6082c61c8a4b0e0708cc398467f800619fa274c03f0b1613a233fca8d153e2b4c25e93008b1710d42b9d1591a4d13a62948636882f192c14d403f807e105c57091a907a1105e20b926489cf19c40cac195191110664d88a7a882f00fc20b923d1b0e370220bca791b960f44573429f8b623eba01ac035153628fc3568b0f0436084c0f64211862a4534415867501363ebc7f78df882e70a1c90f412f8d5a1054587820b06d20a7c16a403f807e2b8c5478703007e2bac5718a8f15622b743d58cb6807f49949688003007e18dc718800516c205cc274814d14de2a0c556935f025d05ce557814d86e62c42097cc7f1b8206943d58210807f00fc5758ab115c62a3c8e98adc807f4b44932803f06e6000c91e923f082a18dc2e88b111b422a0c5568aaf144e21347da8fae81cb349c3ea808f846a49ca01fc3b500061c3c072808f1f8248fc93291df007e082c83980cd0fa900fe38786cd18f200fa047c0e5029a105c7408e3302e6203c3568b7d14ee2a2c54e812f011d105e072870f1d0205344af8a7515a22a245558ad315363b4470e8d3d122a08467f7812f26863a7a0b9c173007e1ef425e91aa82e71c3c366821b042605cc0f68a8b185e2a720f6cc7f1b821eac86881a51c4505ce44a8a9e829b2ef490240e595aa2b745478ae30b162a82002ca9d153e33a454a40038006191c00280e50f121cfc6708844800b191c0028acb0c7a15cc54740e5800a2bac3238005131d01b68d98d32800b07b43238003029a28ec53f806d14a60014072817314d503960a6864714e6039431e406d829a191c0018ff1108a29cc53f81ed0c7a337c5c48c6f0f4e10d453b8dcd09ce44ec26c806c829b000c58c879319c2105c431800316321e4c3eb81ed0c8e02342f1863d083225cc5678a9314d245dc089870707c609443928d1d06b62bc40598f6d187205341058f0d15c2349416b82ad10e2022c43e884f117619fc1088fc4883307b432380030832024452a8cd914b110660468b3514ba0f8c002872506b236d41058f0c882f000c58c879319c2342431e81ed0c8e000c58c8d711a3617544178ddd02de456c21a87a7082e44ec20c8dd71b461c944da4d1b9ae2345c63785d49a2f2ab467a8a8a89530cf42544d098c7a191c6c84319a0d60c62431c64700062c640f68793148a18f44318cd914812c663238003013e211439f8ff1163210ec6848d6c963329745308a630f56346a33fc1cd0cfd16561fb85668ae733645584503839a2de2001c0030a062b640f68113050229445348a7f0c8e165457545038a0629ec0018a650c8e39c2295c4e31785140e0f68647011a000c31e8cbf1ac637745c692450bbe140c5298e0b14dd140e17688291c864df452c8c9b0bae2c62001c1ed0c8e14ac04f8acf14a2000c27f85e3156a18f42eb8d710a0615cc570450395d6326c2eb87d715b225cc3568f2310260cfc5b184f11096212447e88e10d1a140c2d987631ab905be0b7882e8ae74ae469988230c420a842b9452b8c7a07b43238d631bba345c2958de316360bb42eb8d8918561b9c8e48f071c7b3c8c3604e178932187a6f1ca4118ea292268bcddd05da256c5398ac5155229149be85d71b122c6679186ab0d81165604f8acf1872165431e42c985d23bf2001c1ed0c8e0b24001863d1632294453f8281022629a456c8acf07c6165468b4b198006191c73982c90c7a000c32381ed011a32fc5c68ddd1ac64aec92282ed1052177c7338b190b2a0d641ae81791a6612847bc82af1d3d2c664088c291bc5177e70b8a728007191c31e80030ca214ae31e8d33082e191c6b1816f886a139a001cd33055e18f432381ed000629444b98ae115b22b3c55a86ad1ae2175c71e833d067e2f9c30f868f02de14aa001c647131e18f46998417055e191c0f685e3011a37746b18829086a36f408b83d9028a188431188110bbe175c2ee858116fa29045378aa915062aac7168e670006212a328cacf0bab3e9c54942c98c8e027c42282c90c7a34cc3288d6525420b1c2ea8ddc904f408c53d42c98c8e211404f88270c7a34cc0358d6305922c62739ca7b14ca39c68da8e429cdb28f48738a409cd72ad456c811306c62b8265fca410cde32fa348c033072e1a42011c0231409398e53290cb15c5394e7299253105238da72eccdb1b96157452c4e53962220b4537843b14b138de5bd85289c670e2c0194e31948229445248ce91495388e3688b4296270d0c42541ed962607b270bcacf0876297270ac1f50e69381e53b8e0394e631d45374e01887637c694f92669b972b9c21d8a629b0f499421d929489d345345498ab509d219b46c345299f9a2b9a0f6c4510c8e372c0f6863d108a2bd46dd85d70cde377430f87a70a523f9a6e5c4511b953776588882b0cbe2aa26e8c6fb15b1372e323863d1b7636d4323863d1b7636f66dc8af49b772b3c53f8a1b1ae232426dcc5d71ac619bc81f4af5955235c457a4db5a4ce4b646b14d099a12027a6d8cd710d19041e083821c9b5f20443124d91959e363e5438d81a1ce2aa26b8c65b0cbe2ad26b6ca5d0786336a6b4ce431d9e20aa6b2cd6514ee29bc6748a789acb) (ReplayFast.packedGroup 6 0x2ad45528e1114fe25cc01f84ff0d12013c21c901f010a28dc3558b592062105c1d082b9026d02163868d47062a1d7a027caeb0e1a25cc27f868903323afc2f3901f094629442568437062a21c451b885f009e3c4c5e38a1b09c6183c14d80510109066663c876d1c4d06565348aeb00062b9c3868ab5154a384453f8973007e13fc34481a70f6a087451b831509460ce421c846b03320652251c3e7203a11b219cc86d0b2a019c44a421d94d21aac5758ab5154a38444b9821d0872407c8188339082f044c63843398d561c341d08137096e0ae625f851510c1087612886890f6a2bac3868ab5154a38440d3897309fe21c4436885f009e46dc25f88951d7e3c4c10e8a50825f00d453f8aeb025e0a7e1408d57072e087620b8a1a825f0ed401a8aeb00062b64573870d156a2a947088a7f12e600fc27f868905723bf43558b6900c2087451b831504861d740978338843b2bac3868ab500c21aac7088b6912e613fc344821d14a20a7c18688af07ee1d7219cce51203e165215cc3b515d61c3455a8aa51c2225cc27f8689034e1ed415c8a510c6e08744318a37062a02544368e51203e225215cc7b50d562bac3868ab51c22069c451829f956a2a94708897318e23c8c50683392561087620a86e92535025609384e708d500d604a803514f6299466d8eed006b025401a803f00060ae410e894714da29e453a8a6f14a6173c38681ef171e338c3558bc713a20d0c16d421d9a3e1ccc5778dbf18c213fc0018bc10d1237a469e8b1110563fbc80a85cf13c6022c43686ab0a6a227445488fb0ffa204c10e831300ca0a7a15ccc491da6025401a914f00063d245e087331a7a494c33786770f62173c53181ef0f8e1aac4f1881311820d0c4e8884b096e128c15c9124843b21b447d85670e7e12fc2c886d30d961ac410e475f8ede1d7604d8b188b2b278c43689df0ace12fc612458b92662c447f790150a6b278c46088710d56173c79188130d8212a425b84a30d960ae62aa8534812b025415c40c393a2030c31040959dda0ed4001809514da29e453a8a6f0e1a3b4c3559199259211762e7882d19c613ba20ccb591266173c48a8fef13c621c425488130d6e3b8c425431383f6091a04ac095057300d42c5882c840321b41008f57093a165483f42b18bf238f204ac7b1155e21d400191f315a62a7c01a8aaf034e1ccc69e87c713c62304557863721fe49da01ac035007e1a2400182b9012a2b8456c8e11022638ba04ac09515de117427f8313083229dc4d782b08833106454e8aad149229848d48e3307c620bc33785578df2336a20cc31309fe155a189cadb23e6292c9928a62857300d401f84ff0d12000c1a382b915d625cc53f8ae1154a2b9c56c8e1114d21d6438686ad01ae38bc1a09207189a12dc598889b11f608742d887ad26b508763f58d0b0626087215cc035007e0dcc20c8373000636fc3af875d05711d7e1b98aef1f82251c5378c7b05b6294c376844306820d0c22089d08ebb0dcc3ae8cdb14c11d7657783731b7e13fc34485578eb20ac204aca7b012a26c215cc2b915a1119e25b8ec888bb29d47688cdb14bd0ae69228dc085631eac4158c450fc615e42ab85b111f648cc6b288f111a5041e19e8f5681f34dd40f64035807e1a240018107006a055c07c8ae115ce1d6456c4157913e2aba07cc10700061a2401f80350292329c71987bd135e13fc07c815702922b44768875f0eba24cc48a8fef134e278c436901b1d42037444e88fb06be0cf42d88faf043d055e5cd85cf0eb21dbc3b68467122a3fbc69e91c481f32e6c2e78adb15a61d940ab4035876a13fc7e08aef006a29ec5758aa115aa2ac45268add0b9e2b8c04a8f1912d624cc7f788711026377c25b84a8806b2bbc7e0803512e629fc5708aa515ce2b647088ab5185a2944140920523322c3c46881f104362144611403595de0dcc01a8a6f155a2abc54a8aab14823c646588b7b10563c5c2e882b0806b0dcc5778fc11782361c3f2803514ea2b4452382b91266370437686ef1c661b0422e907e806b0dcc5888fc1006a29dc07c8a3a9b0f0dcc7e08adb153e2b4c5258c0b18e2317c415833d043619e490f86d116c932c679189d903d9308e7178a0d896e0cfc254878d10e204be093901e806b1c3409780350b9e1f943f18933061a408465849258e1a035c71781f503d900d601a8a9c825f48b4611870d114634f43db8c6501ba03544924107820e2bac04a8a0c820f2bbc7e08347000618dc69386f5055e04bc53f8ae1154a2b9c56c8e11156a30b464187591a8e035c3768e2f03ea13cc4288106825f000c1b98cdd16222ab444f812e99bb2c44557412f825e2aaa658c8d11bf1325e32c8c9698f73b3c416489591f6225201fc03f13172bac4c58ab08ae710542b9498b95c61c3e86f86368ae7349c23fc2a108fd13a6409898b16a900fe2748003154a384466e803f0ae61e2436d8731130e349a2b9c00309d22ef455285e70ba218da274c4e90c6e3b4c5888a6e8843173c6588c8918f607bc21044e9807e15cc387843d087610fc27480030b16383452a86f70f62397412887308ae71c3c2748573007d34260af807c8ae710ec21a87b11a1215cc52f8a591fca29526aec4a918e1346e4368dff0ace1f92684c00315022a6c6738a9499171a0c00a470f8e1e20b263cce271bfe))) (q (q (ReplayFast.packedGroup 6 0x1a5466f8cdb012a37a45318943147210a409682af058e0b4479d817b0fa6248416c89eb20310b263c48b6b031e1d3c3a682c726b90a064ad8a9915923a64522829f1551055e01a801d108a027c0018157128e29b45398a7914ea3b4c6788109147607b641580391a921aac0b5c66b0cd220b417e82e906762f620abcaef003a027c001816b011a2fa414081ed0592369c0ab8a47105619ac334812d105a1f841c385ad20310e1e4d38dff25220fd434541578006007404f816b011a0a040f682c902ae369a164caef17d22a7c5698a4b10561aac3769375105a1f840ff8bdb0ac242b47078bf083db007404f87b102d6007404f8f1500063d243d38035011a0a045778be915a633c41648f9903da298a164c7c70f8a19ac414937520ce40c457f428195de2fa454c8ac91d322b145228fef26ea1aac8cc8b7b20c620ac14f9163087e0de42ca819501ba0e1a0b5c035003a211404f800302120a040b58f4919bd05ae250816a8503007442280350212027c74c8ddc83f31e243a7874d133a495c77d41eda36607b20abc035003a211404f870d19be042404681f90e1a3acc5f68157106639bc21f843d1a35055e5f6815683f319a42d38462805300ac01380290aa224fa0f6c6430cfd05ae08487f90122197c8128b6d189638b20abc0bb2191042632186411c32366a01ac01d013e263c00e803f006a007404f88450212065c04a82808213007404f837319b600d4422800312b62b1c54c8ac9066e47346b69343105a31fc7f78cb90d66042421a843f0b0607fc0468a4510e222b455f8fb917e21d247508499095100d67e08aef003a027c1b98003006a29b453b8a7914ea26bc689816b172a2d0c4b08d551e2e1ff41da81f90566235201ac003003a027c1498aef17d20dcc01a82c902ae2ab456886651cde14620abc37319b63f04577882b268643d48d881570ffa12740f642c999b62b1c5628c05245e4d0c492429395922b6c63a8aae82d7251c5398ecf14ee29e453a8a5302d62d0c8138b8f105a0efc14789e317b638ba140c09f1ada367414090f51acd0a068de8d6914c502ee38688a31fde1fe45d1937513c62bfc5ed90ac812b2bf432189e0807f027c76791e2806b007404f8003153a266c54c401d8006007405d8aa1006a025456a803f20b2293453286ab0c5102ee01a80bb003a025456c843320b229441408003154a29fc4b987330fae205401f8a6902263afc1b68ab51caa4d5470941939856394417682c88177007401a80bb012a41647ff819314ea294c51d86ab1c52173c5374193803a00d47ff80bb012a4164399863726fa1f844ac89e3115a064c21d8cbf03330cec1f182931871064e2e8905914be28e47918863033102ee04a90590e66000c5368a3f1c662a6c6be8fff14ae10ec19d83e3187238a47218c9920d20f141ad8213017618740b88192806b000c1c98aa5003a18dc2e88fff15c200d40898d2489bf068c26944a3843217443568e2f067a0cfc4ec86cf047a1e321c9c393003a3ffc31b800314da174453b86b320b24cba1c9c03f0c6e499c3378aad241a296219cc6fb15550c365558b0d16210ae64ec8860847b1744856421d955a19bc97f41999a4e1f542f382af096e1d420b3ca9521ce2a020a6c6fb1099039606c89c0812b18dc82c8783106e3ffc5b580e51a5a025469340e5906e391411e409b8f4e1ea458a40998df6291a04ac2d11e761d4c6a8816680cf0f8c37c403f9ffe007201ad059003b007401a8a7b1cc62baa01ac03f006a00740338095050238cc78a8dec812b25b40ae864b0d4d00760338035007e00743c4821d0ae605a47048f01149900764c58067006a00747198a4b14821c3c140401d870a1054878836b06d2057407882fb045a02644cf801d0c6d019e4c58035007e13fc3448003029a25cc53f8aa515ce2ad40728a6903321c0431b8b63057228dc18a80670946025490e8faf01361d7486185b1086e37ba15cc72712da3c34528820b186d019e3da8b630e020c54251809510da224c47d82b900ce0f9439f846d057e074c1348393023e1bac84042b990c210649aa92d6833305340728a6900062a9455a8e1115ce29fc4b9803f09fe1a245708b470d661c0458e8d2516d22d649a1834106860ce4425830d062a4212072c003029a2a9455a8ae714fe25cc01a86bd007e13fc34488150c6e0ae439980e5033229443808b630f4e2d6410e8a37062a431c7d7809b0b6223f447f88c3095245aa15ccaa51c222ad431b8ae712e613fc3448ae1168e1c046928b59163a2d8c9a182b9067110668108cee8673026c3f4875d0b62407c47d812705d221b215cc1fb12e60c3418a8a37062643c44528a51067e212a0a6c14d1ca618da14fc701083108462ab882e829b00d40a6803f09fe1a2431b81990f4e33745888a6f042208763939050834f2a7c53690cb14ad05360a68a7714f2069c537414d807e13fc344821d029a18dc86f8aad0f56084412887ab0ba24df47f7882b0ce621c45b786b30e02349418986ee8423137c1088a26829b2abc0a68636843b000c54e8a95153e069e6748636833346cc6934195a6fa25647f78f56825f0694277404f88d643e42344035806a2bac53f829f006a2bac0018ad915ce1c3455a8e11009e1aac5b440858aee15e479a404f806a2b64097819514d22bac0018ae70e1a) (ReplayFast.packedGroup 6 0xd4673792bf033108be35586fb068e418c0ccc6430c823c2c0eb4067806a004c1968733003a0d44033822f011a0d848138dc305aa2ecc25988ad0332291c81881d686c3297c51c89432062419c37d937517661fe43f08afe845f0d440338035002600741b08395072e0f141c28013021200d43c18cdb0f4e332c3218641104601f41b4822f1de605721e2c32d143e280c1c9c64105350d861a3832d06c2409c16a8dc317662eb4321864100fa0abc55581d790da21e40eb89fb10c2383c880858486c34a7c417421187c60842033c351003a2b1400e8003006a004c1968a5d105e336c1b0808d00ce29121b0c1090c861904411807d06c20e141ca8369045e28aa1b0c6ab20620d841c3cc0510250d861a183411022256c4dd872b0746283a1a8c01d00062a64954882e865b1e0c643864122760f7415082958c8601f210dc21b1c1e0a5216ac1cd07ce11a214ac7351c26317a10dc6ab164237944888c5f0d9e12fc3bd41938d561bec250937510262f6c4f1415784363a4c254401380262b74575801d1349004e0098157003a000c0c9829514fe2a945708acf0ba229a42f4857d019a1acc6928e2902260d0c4d48a370e12405c6b88c910c3e1f9c06f852d1f290a5600e81931b6a004a106ca9914da024452b41938326004c0018aa5003a2b3c2e88ae114fe25cc1da81571a4a15f41068a511ae2174430f82810a5e12a4447420d8ba217a4066857d15c234944b983b521e210545999073146e0bec1d18709028a286c80b8b6d0c4a3fcc73a865d061e39447884193876a004c0c9820d18de29dc146c65f0d3e4df45d782818ba20d82106c013003a25a400e8ddc8327004c00e800315322c0c66f408f8e122892009c01d00262b846ce83b5003a004c5638003153a29dc5708963006a055c5568665011e292479a8e6f09e613c42768a8b1c9e3b6c19689e310e228bc45684a912ba0a541068afe811f190464886a51425004e35982810326055c01a80031c222ad40478a69002623cc20b4013803a2b3c53f8973146e31c438483430682405c0098edb13a23cd2009c6670cc60a343018e251fe627b41f28012811f0a040c98ab5003a2b3c53f8973006a055c047808d14a204b499e82d51e6a32542788a93065a28dc38490171db6278c43884a912ba4c9c4ef432d8e461e4c68e8351209e1a1423985bd100a0cb40de42d5a67a04b41da89730cb2199c1a88a370e12405c7288c71067a0cfc3608aff21020fd47a88e24811f190c3208c65011e01f2140c19302ae00d400e82d5011a380c1c38c6d17da196428683510f762d943f08435034a2afc1c98aa9144e19a4096870913c621c44ef884d1dba217c14043938cca31c4515833d0e121b0442642d5803a0b541c989cf24cd0e4e16a801d070f38045b242d582ae007400186430c821a9403e8719046a2c0416a43518f26129a140c3f512ba0854187833f04d22684291804c8327000c552801d153231d454a4157803a28a40018157154a007456c8ae10d5a29fc4b980350326174468c8863102617a41a8808d14a204b4140435181722b3c53f85d10fae0d1c16f8e6f1922187c1c3868c85bf35c456742c9839a05e46a2846d08d223ec16f886c8327000c0ab8aa5003a2b3c56c8ae114fe25cc1c98e6f0326023452882818df6071e14089d90d5a4dd41a841938726055c56c8ae10d5a064c0018aa515b229fc01a83851aae0e5c50d829b0df6384455a81371e6a12b45de84e30e5201448b9419382ae0e4c5708003154a2b6437d8a7f003a2b3c73786ad12e6384455a8813191202fc0c98a69078a07bc0e384210a89064e00e8003154a3cd42788c89017e2b3c99e8ad90df631341a38a7f1cde25cc40a83b50326286c2148a3703660b2412c4193820a064a1a8cb2110260cfc3c685eb06a246b21c9c15707262b82214c415075e48a41b480f10c8216a2210c765187e2d4a1c9c003154a2b6437d801d159e1ab44b98e11156a204c33383c503260234286937513b239e20c9c003154a0074567933d14fe00d440a8347012a064c6ab83970726286a1e2c6ad0df64cf4409834306820a3484082eb178638940d9872a851b13c44e8884f051a1efc47a8c3c83272b6437d8c4d12e6064c818901f1a7e218416b886c87270ebc4dd43878a5a16cc06f888112010d862f48f7316d9055e0ab836118da29da1b0c15725c200740ab8003006a1f5c7e085431cd231b47278aad18aa173c99e8c951c1e0b1a164cd3f0a210b1e3fc88131b2602fc34981cf1c49046640f85cf19c634ec79a88131c1e278c5ec83430682108471288d91b26046434942b99b261a4a0abc01d02ae197c7024281989a0ae20abc1570cd619a4332801d139e2ab45558dc50f761bec3768b9916ca1f8466d818f83fe022c54b88ad118222a47dc81b30605055e00e8ac7158a1ab40018a73180a2aa433b867912d21bec376881317322d9466d87e103f607fc54b8f57115a06cc148409597f606f201ac157003a027c415809502ae00745658a7b013e197c66d8a650c82190c89d8035003a21146cd417b887e10f42ca4157812a2b8c00e87b1013d025601a801d108a027c0018157001e2dac0c782c90f4e0a045398a3b19be02545298429211e0b440bd4281803a211401a815705921e9c1b086f70006003c046878916d6063c1f0809f0502)) (q (ReplayFast.packedGroup 6 0x2e8c5ca887110b219945b788f9155a0c0c6a441ed807205441b992a700720dcc0b98003089640bc1438b4325b905ce01c8151158a2b1c1e1922f148a05cc52e8b3512b62aa406b8e2f042617642ed884b202a27dc41641738006112c0b9902e8073054427c815100060d6c1c981ed04c20944386845b17d20c5c5d386650f22432419d803905f90c5e51f8ba3171e409c43888ed10da22d43868f491afa20ac67e8317093638a20f6c39306b60d84001845b1472295c4a181ec82d71ec40b5882a87270d6c675863c86c333ac147435b82a229141a88a5d15521aac67e8ba70bf238a21a8c1511e560a3a196c39114250c3600183a5081e112c49a817d02be1cb4553430794120e4451f42f795a246c463f42df8cd62f6216ac0030896456469942c98b5e30320f6c7b103d90ace2e8904082df05bc31e42958afe2f6207cc75913b203e2147c0030c8619043c7807d05422d9a146c7b11bb905be001840f02a234cc0b7865f22b23354564428198d205a20a8c003132a0542122d0df148108f61b981b7153a47c451f8ba7067619cc33a88130c362c745c78749051e3d5a117ca631472298452b87010d662e9c2e888130ce619d419e8b1d22160f420fec87103af3b8c427419985d221020a8c00300ea2bbc323800310763f040a88e1115b22b840cc8a5115ce000c714815314d228dc1d28fa483332b9c3ac8003129205fa0a8c64706e608340eb8199148e29246538a41039a035c7178dc1168607f40a841999f822bbc0cc830d0c6d0666001883b033202dc31b4199800638a40cc8a610107112c04141d795a647cc0eb420d8122000a0ebc003153e292c56d8e2f00420e9c6188a14839b28fc2e78a4083331d64658415199c607cc1df82b30da1035603a8002816f17446cf4091860e05fa033c2811dc63af202ec813006b0cfc3c682f6803b3db445840138ea216741ae400f92fe2ac2001c003003a00d4009800f00ce017453d8acb15422bac05b8ad50cbe02445328783105620bc3d38435039a075a05bcaeb149a2b2c4b580b7076a197c9be8ee303310176033801d001e00d400987830006054455285d10bce12b406a86db1df61c944ce917711063cec02e8eea81ab2a945678a510ba2179c81280d514fe15f44b98ad9104a30e416f81998ba2179c25b8f231d7a0a020a8c00300ce0074007803500261e0c39981510332197c5c4882b086a1e9c0e681d7025a08320ebc4c70d71073617c8da30e4a07e20ccc0130006007401a8783001e019c0a8895b14e62a64522937d0ba208f477185e7095a1b6c3918725150e28ac4ac87e126be12bc6834151811a1ccc0cc8151025a29b20a8c65f17124df4048828d147e2a6c2508c910d1e38b40e6845f175e21ec355815110221e8a0a8c62102a2204a0ccc95b14e62a645228ac526fa17447918ee30bd2179c41284b71872213c44782811532218c522823d0ba23c8c539937d12b619cc3f08ff713c615844304067801e019c575801d159629ec0cc80b781222992033c00f002600d400e800300ce29fc5528acf0ba202dc6ab839717e6286c56c8b2b15260144394807380e62ad205bc00f0006019c552801d159e174401a80130f06179c25680b70db61c8c2ea40b7801e000c0338aa5003a2b3c2e88a7f0bce40944b9834700261ccc01a8ad91c1e12dc0cc8a6903de075c30f8b6d0d1a15d429980b71fd9075e2e885e7096e383c595857d204a25cc3eb865d05921aac4098515017221e447d907901bd0666001801d00ce003c5529025019a10541b583a31b75019e00780130e660074001806714da29cc096c65f0ba23de402285e70c3e207c4ac84931e51019e007801d000604b40338003003a003c09681990bbe358a0ccc00f0ba2007420a85e9019a0dac1d18dbc825b2a645c48091086a295c5cf814517ce2a52033c0910519003e0098035003a000c033832d001e0664130812d14c9066619687251c1a0be43218884825b000c01a801300ce0cb4007801d011a29a45298a5d14724a7c52c8edb1c9e295c096894323ce29644d191ef008a4cf4278872313c621c42548f0d13be082c80541099e1a08c40de400f801e2f443918dd50a82495c977829480cf019c00e91b500ce2bac01a8013065a209a033c06714ea00d453f801d14e6000c35586fb20c629b44a387d70212273c08c8a6e8213007453f89cf105d019e01a8013065a1ccc3eb801d000620540338973154a2b645348433021202340898a5106da3a841f1835b01aa18bc7098e111c1d042600e8067159e000c552801315b210cc01a832d14d20d1c0eb8109087210dc1178e6f06a20664346857b178d08be1968a69086e10e41a38ad908661aac39987d7102a190c320807d055e08bc5e3858303fe21b40cc88c311f601940e6877b185e3512117c5870f3d075e0338d57072e0e4c50d410982122a940eb88231922286c1d1821b9cbe0daa0ebcad9086640c41968a6905aa0d1c4b987830e661f5c40a81d71dfa2f1c2c1822f0332090c122821a83af04243d38ccb0c861904411807d03ae0b8423581cf14360e8c779836883af161c1a381d7045f199c55a4067806a004c196801d0006019c21d85df248a10f421f894314ae08bc0468a3902af04b435586fb20c64dd40c9887102ae2bfa117c32d0876295c21d832d087e10f494f8e6f045d) (q (ReplayFast.packedGroup 6 0x18f4552806d038e044c5348973143604241c880db194a27745708b471d7e34944db82bd163a21840f88b2080db07e49324039800a05445678a51004200e4549872700da2a942e88c3114360144039406d818a11ea01cc00502a23e9c5674021800a2b9c56c8151159e00e455280030042045c528897308b62ad4708870d267a458c3558e0f1c723b8c2f387d1096e199c5d84039800a2b9c56c8151007218f400281510006008455a8acf199e04040369177081e112c0f6905f1a9a093a036c151000a2b3c00181eb0c1a2bec0df8b788043001456c815115ce00e40a8800514a2286c0368aa51d1a0e4456c828f02260082036c151000a2b9c56c8039000a05445678ad915ce0b548bb81130c7a294450d83910e1a25cc12885a1156a175c2bf8c9b199e1aac8938b6909e2031a01ccae10eb205b2010c16d01b6400a002c151000600e40368021178a3e6c0bf86a7019a08b411a80e7022a19048128004822b1e7419281730379043e4538a98804301b401c8003021e05bc1d3816b004204549948ada822b1e240e592af022a07e20b5c10f007205440b581c7032e098494f8ba6832f00e4087816b00da06ac001416b82d605bc087803902a2000c22d819704c2056438f8a55143e16bc71a81f714c231fc6e08ba305bd065e0b7815102d6043c01c800308b609440fc8373045e20ac41692d1032d08be001844b126a057c0f687cf13c206f4320862b04624c0c14e84a483f31e240e582f682d705440b7810f007205ac56381f9038e2cd4359838683f305440b583c3124d05ae0a8810f00da00e43c481cb02d629741288115171e0cdc74c8a87105a110c2ae8aa883ef072c3988e0c83971e2400181bd0c8208e20d5c5b7037905be31e810f80da000c087828d153e17440b78adb074e0084692416f82a20a34564810f153e1ccc096416b82a209841a88a5c822b000c2db872700a2347436d89b309961b5a087c151021e00e408a81510f120a6c4ce81730e9d045601c8151018a043e1b98ddc80db00e4001806d02fe08d40de810f0072000c0368f9b019a40945e28a9e80db043c01c806d022a4abc0acc1c702b10456087816f00da054401c8109052501b60a8810f1592285452580390cbe3a344158a9f00da0dca087c0390006043c0bf8235051a06f2087c15102de00e4001845b03f2043c1308115035613fc0e392ad147229743d5816a838f000c49a81ed02ca06f43168299053a005400d84f71b4906ae08a815102de043c140924304c207e401c871f02b24ab49278a3914ba280c50f8a550f5631fc5d18c090b5e19ac0e5871d0fd10566001893503da057c4ce89e10e621b7208ac151021e09840fc8115255a392452e411582de07e4001840f022a337c159922c822b05440b781c6821f07e40a8816f0072000c22d825106e6045411784ff021e06ac0ac893f036228fc5248a390d662e9c17e866b0cd20d045cc8b8f1ead05660b5833b047a05641c889dd07a20fac1f68443088232945c68ba315fe07dc17e4159926e0564509423d86762a740db83d123ea2e9c22184410cca19a44338b991e4a3d5a0b5ca611286295c38086b302d62e620d5cac715320cdc59a8a5d0d662e9c5bd8c71088611040d586ec845f04540fc837304a205440b7800308b64b44173830d07a22e9c0cbcc0d0b5e386c289894b147a295419d81598d660bf208ac03903f209440a8816f00060c5c087822f047a17440cb9292821f1c9c00183a5081e112c49a81ed02fa2fbc39682ab021e092c0ac811500590c5e1b9845b25a2337c5638a45153231fc6e085d10d6625645cc86751c5213ba0fcc15102de00e435e828d051e0424130924f147229745018a1f01b61c6c77881f909fe1ec44db85ef1dc630c424a860483f3287c38d8a3901b6250c39986bd102a07e452a87a7181216bc38889b703964a4448b4109851e0c5c3938108862f1e2417bc1bd0c8619044c3925709b61d346ed8c470b3642dc09a428d82a20a320b7c16f0c790b9e5638a8716f62fe441581a5239a0ab41db416f85ce197c0b78b9485cf05bc0a883c31bb905be31e80390f1203145e2829b133a1d3c3d38cdf02dd0a6e0018efb09ae07aa0b7c039178a03140b7406d818a2f14957863d00da1e9c66f42398a36151c32a41c7941e29147468a9882df054452289cd02de2972062c78900061e840f540398072000c0e383a70189071e01c81c700060e7c06241c782a200e450a8ad31592259c001845b102a292c1c882391b9e28c49578261043224d40a2829b15b62d443b180171022071c54f8aaf17ce18f20e3c3911fe6071a14dc28f05aa4a6211cc00300720e94062c02115a62abc35582e7102500e6062815105ee000c01c817f018a082c0a880d7158e2ea455640c580720314001817f1f36107c0a890b308a21e3c14d8f77047208a43a98563221108e67bb80e7047201ec3a9854b0a910a6e001841f21661e3c0bf8f9b02a20a6c112864101ce0c940b9c7a71bb903160018039073e05fc7cd815102e60c5c901843519d618f4062864304f103167bb8d23018a27a41c1431780063e6c06681511d324c5c6ee863c82e7000c01c841f07aa05cc001841f07aa05445548ba70cde06f20f6c003089640ba0b9c7b119be06f201cc15100720bdc0b9803902a207b4130825106e63f0466f8b8f204e) (ReplayFast.packedGroup 6 0x4ad456b8a891556477c39991e50006257c56b85cf181613b48a980b114221cdc6648a5f107a044c819812b8c6a44fa089c00312be2b5c2e78c0b09da454c0588ce3012a3dac6c587d717c6360c0e08816812b0bac04a40b18b9e3dac69b84ed1b160e447cb8103095e212402f88611b060baa000c07500ba2b64000912d00062b5c61389ab012229d2000caab000613fc56b895f0b9e362c05886b50d6e0004508812b242a360c034875111ce130c2f540019b16173c1c88f97242a360c00040b18006173c56b8ce31992302c4af8c33012a1f843e3845d0ddd02562e78813067e0cf43608e252101017603a809500974ad405886ab256a362c5f4805d1e46173c0258a828163000c7608a9116b61aac274409580ea025409581130df602c2095ce3317c63fec48180a303764dea08ad37500b9044e001809500ea044c1c2882117c63ce4035813a8227000c35586fb15663b04576809500ea4dd440992c919c60394128852b1205039600186ab12de28d48d18e931c7d025604a807481632fa4058409580060254576897314361bec1c880b0812b025437d8d8b17d23d740588b750b9e302c6718b2281634dd4355805d9eba362c75288611642017204ac003143230cc5594075948e01d45284091907a04ec1988ccd0eae34843d387cd03b202c2041c6cf224a0afc70a40758006293c49f8a41039a302c8218ce316461ddc2388c5e80db338c866403b881a01b2002cfbb10a5000e0018083132a020c1068003010620ec01d8075000a28cc0898a4c800b000c03a8c21000901d6001808300ea02540028ad5149a0014571803b012228ca04ac003010601d404a40c59a02122204ac0951b8e03145508a4d0ba2020c714877e812b025406240dd8b7200540ef8486812b0254041800303ce0e9c3d24095810600ec04a8a2d145e289435685d110263ffc8bc409580760a040418fff012a2b4454e8a4914c2284c10c833b1949025606e8a091402025450840dd81063ffc06e8a471d1a2a6a06ec03b05021f5c041868901ba13fc38a8e210052039451f8a390ba238bc0f783430e55039638a8e210d5a086425186cf0d9a295c3b1833b187639dc782886481bb1c5401d82811c4200a406e8a3f147a174462684bd009241ec07285ea81bb1c5471086ad0006116c10c84a3022a1b3c5408c3b0976037208ac7151c421ab4001845b102a128c10c86cf15021b3484f88bf097612c416e831b002e12a445c41139842393456a815315c5035632f881f214a2e2204ac7150945020e00180d501060e7c08980031072025482584270ae2152a089c003083e20e483a81ac81070354041800310721e4c08a803b1bd603540018c2101aa020c0a2812b000620e43c98115018a00ec08941458256000c41c8793022a03145548b351cb22b1a095c003107200ec5b5903b16fd044e0958ae102263efa095d08f028e337a08acd7700050376434804911763eaa041c00301aa20e4041811501ba05140958e6a828b2b145638aa9166a0d8a095c03b0006116c6b8826114c229642eb8ddd105e1f0c3e08c2b17b1037600180d51842045409580b70076051456c8ab514a22a94103811318ca03748028e54828b00ec955803b0006116c130816d14b1045606280d5800a2bac054cae3014f1ec40ac409182a62b7201dc00300762654001809100761e4c3928fd110720cc40548bd5014d00ee08a8ab5022a02440018331074a2bac56c86fb02d620e42eb803b1f82035420f8c5b02a22eac0c48aa504aa2edc0a28db70e522a4a06ac09102e6175c08988128077000c19888391842094c06a8aa514a21f34229803b193905b633784031f3905ae0628090828b05fc001411582d605b40a28091000605bc2e580c502ce02dc95a8fc102e60e9408a8aab14b22a0c7148a4102ff107c5b8411582d60514048800302de172c062816702e61cdc52a905902ce39b419d811482df02440b58145018a05bc4b48b0d19e22c0a0b7c091018a05fc0b78cdf1b0105fe0488003074a0cc4001883902fe32ac5bf417f800620e48e740c5800620e40624145812205cc00188390f0603543d3814514e1035606a878300060cc441c880704be387c7f3417380060e94207844b206d051604880d50006094c0b58cdf028a2a620b7c72919be2a1a0b6cad500060e945588091064e2b7419888390f76339c547872917aa2dfc81b848d04aa36dc0c48bb682d702440a8cc21000502460028aeb01220014001816b15ba26540028aba81230014575800502d62b74048800515622b8c3238150812300140b58add134a001456a8003074a1aac41d8fa514ca18dc0018b1706760244526416b800a2b8c3d880d502b346d44154151a1ea2b2a054c00310721e4c054414599be2b1459a837a822b17446e94109865a292206bc1df08a6122a062ca710f3606f2036c5b9091100867088812800b000c002802100da03145528f9b02fe033411a9025037900060008604818f0eb40f080f1028503160368bc5004101b6001802102a200145738ad91f36033403680739b2e2a92036c00302fe082c7cd841f08a203dc06b8ae10f1e34cc21282c500730b2c79d8130804300140a88021007245dc0ac8039000a05448bb8003126a05145678be7156900e60108005000600e431e806d035600140a88021007229445738acf0e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efc5bd8d49105612440d28e3f04022f6200bc0030e6628d48d18f3f0ab61aac83190a3149e1a242f187d7002e29f4018937d0c6500c642c89190ef60fd418790fd0062018c0918268802f000c5278a3523463cfc2ad87330fae05c44b7845b002e000c40886ab20c628d479f896f156606cc1e98a910c0e0d9a0d9c003156625bc2f184ff001a12440d5cd890c6505c6001896f03563a54709410b80063cfc2ad86ab15da418c851896f245635d456f882b105a3b740d98759034a042c5ec86c102e20de20ddc33b170506ae1f6842282ff05fc4004195800629f4533922706760f8c66d8e431d12168c1708e65116a0c620c9c74f1836200c178833283130d3462b881282ff387c3a64175902e1d5c64240e182c20052031c063042a0c3c4ae835f08da0cfc0e9911301c104569be811482e3000c9be896f02fe0fdc7848c8d06b21b3c05c817102ea204419e8daf08d21884249843d0ce63b220bfc00326fa25bc7098861022b36b47de8b96807710d46bf402983ca00ea009c65f1a81003e19480148003000c00092170006000434d800300022bbc007801315ae2b145238ad3208a362c7c280288177174400e402980062b4c56b881712be277c13188eb15b246347bc8b7b1746269c1749071004341b411140138002003c01480210026000c1c5827101fe23a42b5401380522bbc009402180060004007802915de2b943559163004215ac7608e391e46204c19f878d035500860018acd15ca25bc07f80bb004103e606d842a8053000c5278cc11495003e0018001001e28fc54d8aa3153e2c1c3b58a6d1afa3ff451280472026295a007c003001e00a490840e58be2277c8318bb909c2229435b8faf048d00a6000800f0d12000c6ec802925da2c1c91b8a7e8053000c5778dd91c662fa49ba8c4f15ca2bb40108cdb1056466441680f90d561f84831843f0b160de4100819504a20392007c00308b600040078aef0052257c56b8ad315b231245d38d8b199241147c2882d10d2069446e804b888a00d6416907105d21fa43fe89e50de500a6014804b001d00a6001800115de003c22d868909fe00d4014895f15ae2b4c56c8cc91b1641147c28c4916f6277c41581a511ae1114044c08920e21d7201ac0030002003c5f1839123aa183c0f3849f1302014413e856b020203342e7936d0bd6138c256851f0b76170400a88cf00fa062c5f7402995de116c009802180062bbc5f48c4f15ca2bb4416930b1056458c85181a50b06165475f8bd8801f000c6ec80018042003c0008aeb08b62a84526800315d246d455885cf18163324417881f02ad00860018db3001f000c0008021147e2a8c6648a57001e0624046400f8006008451f8aa31536000454c800f15022a9473f8003154628fc7ae8d8b129e41246648a570e26011c51293071d2e3de44f7402180020084000800f009600d2009cf5d002600a408a4013901e004a01ac003149e24fc5228a51147a205c25e8f790eee206c2f784a102f22c8a007c003000200d4046800f147e2a8c5f1804702ef332452b400f8002003c010ca4715b2000c5558ac51a062b5a007c001006a0234007817702fe4244355802082ff00d4000800f02fe1bd437d8d8b1ef239543bb84a1164505fe4ad86ab180a044c55441778006116c57686fb0d5646fc7608ab3122a20bc71490a302af338c5ec400f8006023422d8a4f148a003c40b4035800600d4551800115322a6c51f84ff0fae2a9473f8003154628fc6c59049129e3d744ef88b710ca217c6648a5708b6011c51293070e2a3a5c7d5804d09422c8c3358c72806b000c00087d702ee00d44af8ad7158a332452f8c271b1629d440d89ab102e0f841ff87330eae07042ac8ad9220e321c5e64035800205fc0bb8035000625bc5768acd14fa1f843fc815682ff00040bb87d702fe00d67ae803516fa004c37d8114806b203c40886fb006905fe001896f15da2b3437d90a302fe3de40c9417f8df6116c0bf4013901a1ac43578e0f002505fe0018bed1022203c01a8aed237e2b34559882f122a04620bbc003149e24fc5228a4714a2205c7bc87771036128400783fd1645003e0018a4f14a2128440d8a470eee1d847bc893f0fae02648518b2310da05da000c00115aa1aac5508a4d001e2a3c99d817f14b6204a0d5c3490d9d05fe37e86ab15422044274400f80022a845268ad502fe06ac00741ad855e214a0d5d091154105fe0bf800115aa003c5504197997604ea0bfc00300022b545268ae91eba00045268ad5154205fc37f800315d2362c19f833d102228cc56a8aa10f1a17ac55888111542033406d8a170c1e014448183a9027e138c080860282ff2b5452680031562173c355803515d1054e4268c5d16ca0ba44e84035a6ea204c7ae8d8b006900060008a9b1afa054c0bf8aa48313011c5f1417f8006253c51f8aa315022a540b9c6fb20c63d744a08bf682a7000451f8d7d1536054c552416f93a22f0a0b5cf231eba41243378d8b10c22c8c30f88490932181a0a9c003154613fc37d894f20923d740a98d8b152a05462ec85db02a1054e0018aa3129e044c54a415180d221844738849098209d2089c6fb206a418c7ae88131e46338c19f89d11646180c5e18e2504320e3c2fd407593562b5a02ec6f50855000603a805d15b20004089414582be348464341138006) (ReplayFast.packedGroup 6 0xc89942df8006467a16ec00324c50b5600192688597000c6ec42c58006313a159c0030d3509c600182708513000c14442b1800646fa151c00323f50a76001922a8537000c90b42998006445a14ac00324110a4e0019226851f000c909428d80064942113c003044d01be001806e84fb000c4b7427580062b7a131c003107d097e001884284af000c5744253800629f2127c003149d08f60018a18845f000c551421980062b9210ac0031599084e0018aec8403000c54841d980062aca0cec0030cad0626001843082eb000c217416b80062b5a0abc003146905460018a668227197c41787750eee01a400988f913c606740ba8f8880eb000c18040138eee2d7a006c00d148e004c0008ad315de2b646248075158a2aac083d0df0c6501d60018b7b15ae20ac0d2904512be12846338d8b1d62269c010c86520e20ba447680208027000c00692110006003456b8a471992004c55585d715b219bc41587c50f8e3e74555845b02ad00be41e81d88027004c00bc6330001004e001800d15ae3f240068ac50006003456b8ad90fae291c4af8d8b0026205c23b8c6f0382156488340138006003456b8a471992297c000820d000601d2006c003001a004c07f80010bc637643a5800301fe2bbc3558be920923d746c58fdd0ad6044c4a081508027000c009800d00021bec5f48017063e2bb200bc0030df61aac00b8a4f148a28ec4c287f90121005e00186fb21461aac83187d7020e2b3453e87f913c62acc00b8c750bb2176c017884a820f1bec35590630fae178c4c290491b163f747d081070cd61fe43498a6f128202aa031cc2714e5004e001800100c61bec3558be9130a004c664816b14d2362c8248861156a08045c586cd1032084c0c4420190d2247c43286fb0d561f5c39982010bae08360a2863b161508064098b690fb612a20bac5dd0a66188a0b5c001001a1bec5f486ab130a332481a81751b163f74335816a83f3051431d927c82d705ac41741758bc6041e37d81071551004e03186fb001a2fa422d8a51148a05d47c18a391356206c1f0801303ef05145e641ed8cb204d20f5c6fb0d56418c8248a45130a14345208d411fba07860348fa11282240485541d38a8e04d20baca4514a21bec35589851fba409c8248df7103505ce32f817480c7000c0068a4f00062bb437d90a3159a1f5c5598c75175a005c2ec85db00c605ae22d90a480c7000c37d90a30d56418c4b7902713ee212c1098c5f0d9e156c03140178d56204c791833f00062bb44b78ab30ee2338c4e8400d8006000400b800d1bb2330401bcae7006e18ca083cd8b20923d740b9403780062bbc355906317d205ac151400d802e000400686fb17d20c7c01b8632809f1bec85190490d5626140838fa1087e25346fe804e820f1bec048c94d1fb900de37d86ab20c6428c8248985038e28ec0b58a6e801b0004319809114a200dc006801700023324534810714362ad435586fb066220f412885d71e462da42bf8bc3074a13b406b8a930f9a3332048c6fb006e003400b800117d218cc37d86ab130a418c0e580911b1605ac59181910cea1f34417843503a507668ff8f610b8a35ea0e9c331107a29641d2830511b6122a048c0911cd9072e7c181bd9e5a1bec355906320922c8c4f98938820f20f434e9032806f26ac00bc0030d561bec5768a4f12de003412880012146418c00b803714fa06f45728c4f16f6352441581a5020e08020dec00314fa1ccc527896f0fae00bc55986ab0df6418c8518d3d037900be00186ab0df625bc19e8213005e0db41ac8b530d9e05e435441bd8df61aac3608bc280c7000c4b7885910e22464254806282e3454409d403780061bec3558aed214625bc559803715ca313c67e8b7b105606941584037806e18ca031d1270ef500de0018ab30cde2c442eb87a7199a445a00bc00315da25bc9158adf1aea20ac41681a503fe2304559906310e22dbc5888af30d8100360b88063002e000401b8a37225a2fa439985e30c662ad410c89510d5604cc8248f5d0bae362c4098861001a246c5b187c8806f000c000912d002e018c0b880370ad641247ae8be90bc6362c0b94037a25a2fa400080370d56418c0de41738d5605cc0a88112837b309c0de8a6e806f44b45f486ab20c6072c3e680370e5e32ec00741cb9eba06445fb400f907a1f3440088030b7e003a0dec63302d71aac2eb8813067e05aa0b8c003002e44b40008dd9132605c40de8a40838f3fdc77441bd94a2418c81a8a1d0e7624fc0de8f87147506f683186331f3a10d441e845b1a562f642bf8a0083570a547ce4037907a00da0b8c003076a005c8968a51132637640318733000229049428a1d02e23cfc25681ab147a06ce8738632835718240d98053244a138c0d54171a0c640d439d87d70d12083c0b88a3d09da34a44a082570db105c681a9049127e05c440981b314023b640858b230d920fcc40c41b3907a3fec8ec8d2a82e3175c319410b90220d0c67189d110b2278c6c488f90612212a031c01700c621dc7e08ffd18a628ba031c87714a2292450e8fd3233220ac3a18243048244944988819167e20b41dc88d4806f45442e3903c80633fec69590ef04aa1e1c197858c801b1aac4e18b590019005e00186ab15da468c51a8a4f12de44b43448001110e3cfc85190630216005c5728037189e)) (q (ReplayFast.packedGroup 6 0x1c243508d8b0382156c87d85e70bde203406d8357026625e2235c45b07ce2a6452b8a250d422a7422d80d501c105fe076817f15d611ac53d837b131d11ae12b83e7084610c634c881688471e041988acb0e4a46d4642417f81da0f9c35e817f154a084c567897314a233246138a6914fe362c18c881b05820f8413b82c715c2384469242c78fae1ccc0e085590ab61a342f386590ba20f6a0bfc17f08c61f5c076817f037f06fc211825300df1f84022c4a103b20ac418b806f1e6a325441580450dce0b1a211c3e70d7a1f5c40b8bed1ef2206c25082c1084628ec4a687e11cc221b40e088790ab643ec2f385ef039e1612211cc2706c323a453741bf86c228fa0bbc177045d05fe07683e70fae116c0bf83b5008e2fb40df8a45042a2aa46028d8b242a245420080e112d22b1c4ba8d2508ba21946b584a881c31e040704401986610aa070c44b01c106fe076817f008e2fb41da845b07ce1f5c225840d0842205c474881b09420b045208aad07c210040978019262201a438381bf0d8d103622587330f0204b4070c0e1028a1e9c585882b0a8207b2070c14525ce1d3c3a68c9319960a942a3840d01c10f6e0a281350a8e2d020bfc45b01da05fc1e283db07eb28fc64f824e87b70cec66481d90562396c11743c594ae05444748a5882ff291410a8cc914b903b61f3817f149a2bac56580ed04c229941e2825f1562290c5588acb0f02338403f8a8f0f9613b474e8c9b07e90f160bf83e7149a03b41308a6515962bac55891b51486080e3c0882b040620ba076cacb15d60f1412f8ab114861e043d080ec878b2b2c57583c51562107c52142859b1600641ed417f850a05fc18fc31f042505fe142825f02fe09841f384230862118e5228063042910c62188e0708421fe421b84a10fc21c24433888908c611ac4b18a8b155a13b433286c288c7135c391846308d731d46138a4088c729245c08b048863097c03f87a7105620b432f8425886a0fd2211c42307cd0a160bf83e7084a084c567897314a22ad451b91771b161c242188ae10d66006480b8439050a2a4c27682ad1bc208fc231886d07b5118e2768667182a350c50d810120bd10e610b8816850b1c8c14244318f0233845498cd9041910961f3817f04c2116c2178431084a2a1c2138d81041910961f3845b085e109421b87090d42258c5458aad09da25043328c17018110de5178c75144d10963c084250c7608e4219c63f00f910c61f3817f04c2116c26b87231d8e109c1f3817f04c2116c217872308b60354142442fa53e2964415882f103e2f840a3878119c229544a08bd8838b071440b4429825e09d2213cac70d4228aa212c65f0f022e244158203a2b610d43d39235098e08dc6eb840d07b105fe1f3820304be05fc5288a451482319c3d3807f1fa505fe101817f082f09bc109417f8406097c1f3841702fe03b4210417f882e080c1f3825f01da309c70340ed8e4a1e0476386dd02fe347457884d904621f3403e80ed0081108e8fe8df10f4e01fa20bc20307ce1c9426b8ec7082e10861588c6d04e9105e39284d71d8e381c582875719c1080e1f387250662080c5288a451482319c3d38fd30f023384262420386620f9c392820304260ac4636882b04ea1e9c3c08ec7100a3384256859f04020d6c3838508882b18fc31d807c87b725d4430420388b60f9c3928cc9082a107c065820309ae1b8411890b52486105c5678ae1156a1ce4142cbd705f22f7c0af8b0a8407032c20f844b074a0cc439280550c2e0a0c8dd82850406081421084d909a244fc442815b07b510863928ca12329032e22583a50e4a1fd468e8af10dae03a406586db02b61364442441f8e4a1e047638d1d15e21364442815b1615105e417881f214a39a220accc9082a1c9452e8a690e0e295426b8ec7028e4a5a20ac33108b61c946648a5d14d212840978a610f023b1c68e8af109b22f5c44280ed00821f34262412f96ca31b40978c5c87db20f409d8331074a112c322818687cf00341f683e687670ecc40d440f956218cc575866f21de421c48943ff8896079c32283a724410fde04e87cb1ec10fb60068ad504ae243c0068aeb0536003456a8a4d07ee0fb46578a3287db0034558800107da293441e83d314ca18cc3378331081e34840f2840d23350fde0068ad515620fb4000875707ee0ffc22580c5907a43bc197840b0189103e0068ab10bae0fb409d898887ff175c3558d0d14990fde00b83ec878705241e143f58c76051483043ed83f200341f343eb82922c121f3ca4d14f6309c12b43e58ff2128472789e31eba412465141f9801a0a6c0068aeb15962b540fc800087c7272c3a643d39992095a0fcca4d04ae01d440b8257029225ac6c5844b02271d841da845b022607e21e2cb4d04ad044e32f84a1103e044a001c003092d0f0e0018c7c877f000c32943b9800630021dbc003125d0e4e00189908717000c781438780062cba1bdc00308f10db6001932286cf000c9694363800649ba1b0c00321810d7e001856486b7000c1e940ff800603fa1acc0031ae90d46001891c81a7000c069434d800644521a4c00323a90cb60019254864f000c91b431b8006358218cc00324350c5e0018ec0861b000c2b5430980062e2a182c00324710c060018896830f000c0c342f780064bda178c00326190b9e001930a85c3) (ReplayFast.packedGroup 6 0x34946c484f309e238fc093883482c320f423a813b066244fc5ef81e52335026e07683e700ea025401dc03b01da113c1f383cd03be1c8c41e881b102e0f843ab84890f520cbc8ce8d4d02c208dc26586de80771c8c00784ff107a116c1da803b102e1d5c04d8b11155a1a84513403b907a11d409d8331199a44fc5ef87a7007620b203ac075032a06e40cb8191012a08ac1b3827d049e094c149833b1eda30e40dd82dd1b8625640f9814f1d910d9e11581b908d63324115c3670373065404a80ed037224fc1278a39045628fc22e8a40893f0fc41f981c088bb48547ce8c0b11c6206a115c3e712ee39b20dcc19701da02541f3822b1992125c22e8cc903be07641178c651866033411e860f1ff606e41d3813c88bb25dc664849684571f5c0a8845d07ce25dc24a419780ea02540cb822b08e7125c10943a5a1ce0762115c197012a126c1ed809501da08ac942433f8e0e2952115ccc9107a116c1f387d708ba1924877881b17be0cbc1f0822b0f9a34048ff87ef091108ae1158472832f025407683e70e4625dc0cb8213049e076419f800f07490cfe0a8833b067d065e04a80ed07ce25dc27f86bd032e294451c8a41147e19bc90a8f9d19063cd422084430923302c27885a4832f036c07683e712ee065c248449d902e206c1f98dc31d0d065e391800f08b6065c239449b9cda294224bc1d921ce080224aca5921ce2952235cb93147511764a1835714ad0f8e743881687bf07641d2c2931f390cfe0ec822f1cae09d206dc3db0425032641e8475227e40ca04ac0ed07ce025406d8257149a032453d83eb000b05146548e9d000903261f180db15d6293404a80ed07ce0b1c56e91cb01921acc5198ab10f322a84558832116790cf626a84cb227e2c2c36a815f25d2006a06dc09507c603b41f380db042629441378aa50d120b1c57080c90d6628dc3848ab51c22405c5b4833d1526325448681a311190cf61908c4281b702541f180ed07ce036c49f8a3f049e29040e6904319c604e451d87e1074904e61da845b058e292406486a11439036e04a83b507c6036c09c83df04fa094c11781d904ea302c3598c71067a0cfc3f08d3d02a627440458709176a22a418943df9cfe309c4a38a6f14ee485435987bb181631c419e833f1b1625d422e886116722ed215aca6b056a29da09cc0ed07ce04e404a42e58b8e1eba09cc781028a18e44298c9305421e9c1ef40db87ce03b404a82c701920f8c06d84290163015c1da845b08c62fb412e87090d422a2c55685cf09da34dc48a9153020203f40588a1281fb112c41e81e7074e417c8b0813901fa121a12ec25d1251036e1f380ed012a0b1c064832107c613fc1da845b08c61af406d82e50d42319455642e588c64be49668a27169e28bc33c8677105a17ac3598bd916920b943a44321907a3fec0f386810d06214c190801488c728943508a9c858f1e0431a823910a50ad638386b30423418c09740c988ea1c9489f863917be032204ac095032b2be41094095812a01d20a3c83d0e4a0cc406b800e812b0f8c07686890fae051c04a8491032a093a04ac3e7012a093c117820103b20c5c0a8835b0e0e3edc75f8429192a417433c815104fa370c23589e302ae3a544ef40958d120f9c3eb8095127e28fc51c8a41039a28f48218dc3242a13b46058ce3111a1c1c43389e310b201b48a9889112020fc40cd85b51032142415a84af16260f2a04ac6890fae0a8c6648177171a1e048f391ef14aa2964231905d111a19e438384ed0e4a04048a982c7074e02c40f3886b012a0334407835d1daa17aa0a3c3e301da051c248824f04a608bc0a882930421124693d8491127e28fc51d8a391482073421d894d1032370c861806c892333241b3414787ce051c127831702a211dc8a18274828f0f9c0a3893f147e28e452081cd08f3410c6718dc3074b06b48664147999220f422d8477028e11cc4168475066204ec1d28435030d11de41e87230f02003c36e81df08a627f442944739992287c3508a6088e31c94231446b8f0220f439283312136003c3d381df105a10d49a844638f02352c7634431865e214a214c20103b20a746f38274884f1c2412ec70714450656129820103b20544149819506b6370c69e8e890e0e302c61c825d0db10f8e31980ec87b7332453442c79992295452c8a1f14061c1c60584ed1282012467c42a39992295452c81471bce2982007c781001d06fe777881682ff2a744748aac81db0f9c076817f04c206fc12b8a4d15d62b0c5508257086229940708aca84ef1e9c1f140e188b603842e88f88837f09dc18f827708c61f5c07681bf04ef05fc07683e70d7a1f5c22d82a3154a084c567897314a228dc8bb87091b16205c40d82c107c209dc1638ae10032349480b8eef13be2c844e288b71de90a8e22d817f04c203b41f387d708d60a8c522821512b6297421380e106af1744618842a854703b40bf826108d6116c1f383570546055c2508709081a10a21abc0ed02fe0984235845b07ce1af43eb881717da206c1f0835708e228744f386a10cb2197c1ed8a4888e3206c1f082c117da1af43eb8d8b058e362c40d83e10582128422d88e917da1b544ce84710bce2d3c3508aac88e31d5c35e84ad0ab61b7c0e086f7025d036e06d8ff508db1a844ff43579036205c16084a11ef22fb41308a1f1472))) (q (q (ReplayFast.packedGroup 6 0x38cc0288a110d561bec1c8823d070a20f45f1833101ae0edc62983530896284c3ab87cd005d014641e833126f640cc0f38255108e16fc39280010c16163c03591fe808300a40208a4d15d62b2c5588075142e0e341c48a3314f601440468c331541023657582571992299420f8add0292472c40c921f07c2145a028ca4d005200041c48a7b04ae33245328051148501d60208257076601d402091b515622b2c575808d151e026c1308a4314ca080c64a8aa081372b2c2118a42811b01d402091b515962bac0148385011a0984532844b0fea338455080e10645023627f845b0d7a045c57587d704a2028c1ce823f119623143908c5d08462b7203ac041236a2ac45658aeb149a095c0008075151e13b45218c9b19922994212882e80eb2b548da8ab115962bac526896b04ae01d41f28a7a80eb2b54355800115962bac5268257005206340b482610dfe299402880d306a5014622d816d0419010601483850fae0234020893f14a229148648a4100a2291c04d828114020cc4392807500aa28f414184ed0e0e25046a1823f105e040c378881f12f901d6014804101361f5c5288051148e0a043928a41148a036c26b8ec700e9036e5208a45049e023422d88e9060d026e5208a452192294408b809b018228f204dc7d714a201445238a450052023422d87230c9e0fd2028c24f127e07aa020c029011a0e4408980411416283c50d802900a201d663a810880a319940148be30e4a0cc43c08c848083044c0148be3072202343eb804100a2036c03a8be3072203a422580470282026c0bbc2b103b2080418b8c2882832aa41c08a87158e25a465b409b81364cb45f6881b050e0d5463285e90bde2ab45418b1b101a174c25c82850e9212846d540db80520e140468be3022601441c880410c22036c3c087250662112c26287cd0222076c7f0814104da1b7206dc11300a200a4046839117c601042384051805202341c88be30226010406d805100eb2a94708817715c10146014808d0226036c210802917c6142c04680a30496044c2db80db055601441c880410e4a1f5c03a844b008e026c1eb916d227e0594124801a80eb00a403a8cc914c2479c0bbd0911a49036e5f18725072201043eb817704262a940da80da82ef1e045f18725066227c402880a30b6e0e440208195042a08bc206822f0e66092c056812d02ed06561c88be300822f8c39287d7032a011c0dac09b067a3b1a0cac45b023905de66b84dd00fa152436b8588823b3324065c3c514b901060658f4b0082036c074c2a3032d01067a580cb0e4a0cc43c08ec715e21b742a684d90dae03a41188885023a0aa402087cd0a1e05da089c02917c60e440468001032a06345058a0f143608f449b8a110cca1aac37d882f06a610d41db8d41022621da0cad2b5032a2b641098acf15262ad43558cc919b20d4c534820d0611065695a8391032e06548ef88771f820d4a0cbc2b103b2030410041959992116c0c8820d01aa363a0c8ca59253e2954060c94101810636394856882ef1e043e6880482c33e0c82d40ed80920712062c65b0e7101d60bb8a3e805300a412b8a4d00ea2b0a04ac3eb04ad01d60148aeb00ea025407683e7156219bc0628aa116e603265508ab1149a2cf439185c7107a2bac5268ffb03ce03240b0844f036a063456e814923964674359880100d636a20c6c44f0e461e049738ec50dbe135426587b882c33fec30787230b8e2ac42eb800f0c322b740a485970a3a12b412b8aa1169617b41a7881c818b02540148ab115d603b41f38977157100a604a8029018a11cc24d826f184e03f653790e714d50316014809501da0f9c35e84ff12ee0314528824f147628fc520866f242a3e746418f35087a10fc24840c5882e25dc062827d04a60764117866f1f3a302c1dc882b087a10fc27886e71aba21c2062c7d712ee031207cc7230b8e183c172890300a20ea42cc917b251601f40f1818c818b309c4a3835714d902c62ad83fb038100ee2e8881b102e0fec1fe87e112b24df40e389e30ab615545d78500805301d404a80ed0d120f9c3eb883d0052294455a85d7007606441e68a370e1202c4549805709da2d8c446810100ce286c1ff80fc8163175c2e3872312ee2a946418c31095a286c3d98c971ff500ee55a85d700762a4c3838b63111a30a4080867101622a946328c43019a079c06483a710d502c655a8a9309da1a243eb8161032a286c51b8067924601241218f750de500ee4bb8c4312ee2a9439185c7156a3fec06486190b2e1492014c075012a03b41f38029049e2904873803b147900a603a809501da1f5c0338497005202c406290e71296100454040c592a60d5c54a40b187ce0f3422d83b50372113c3c080c480530254033807501da065c24b83e701f200a40584197812a019c03a80ed07ce065422d83b5032e06e612e86a1155a19bc68b41978f9a48d4877419588ea107c89f864908ea2f7c03e823104fd058641e860b03ce191489f90ef1f461e5c1978cc3002900a63e680290f021d34263853b161500a63e6883d002a16e4194802917be00ba07cc7d7008e026e2e885e9004e03e2033c0ed107a01d41da809507ce1c8c4bb809b04fa08bc0ec866f02c21e04007813b0f5206440ab87a70e123b745ac806682c30f9c0ec866f12ee08bc2e8827d053a09d40b081570e12) (ReplayFast.packedGroup 6 0x28e0d288d7120e19ec222409b805e001404d893f14a228e478a8b7b1056110c52086771721026e017800f0d12116c3808cc9208a2e3452c8a69202a1ec45bd882b0cf22f6483882e90de613b46c5875c806f1c043d88b7b105619d422290ed048602247b785050de500be22d8005149600bc1da8037142a2abc5738c0b013600145578a4b013230cc54f4081876a0b648f68bd919ed00de0028a4b006e00bc4b3800f03ce020454f835702561a1a040c005001e079c34e8686806f0014525800f08b602041c88a15006e016c9688a8d1992298c5738aaf1816439c097809515b500de0028a4b001e000401b8ad2810300145258cc914c6020450a80a3008e30cc55740a3800a2b9c0028081142a292c664845b155e302c04c809b83561f1c58840998c66003a040c00501022b9a04ac3b1196502060408117000a292c6648a63001a0944007868900b62abc8f992d1151a302c8dc89410c06134c08087c717ea24aa040c005001a003c3058081151a06cc55740518cf2110c417402190d221944508020801f003c0144021843e033c427400f800a03fc5e9800501fe003c22d80950502098402890452406490c0108e99066e28ac5078aa9105619dc33c8bd91b160262010c00f08b61ec46338020813341c417488410111008614087050f622dec415866b0cd241146c58eb1248600845ec405184c2001407f845b15924abc06a8aaf00a223a454f4095800a003c5e58251000a03fc007845b0132332482292032486026c74c8337155220ac04686770cf213fc04a409b801e00149219203208a116c6648d8b17461c043d88ba71d62319c33582c913be2f6447582e904450266002845b159233248de84032405003e002800f06c500be6648a62801f003c00280ff005e2f8c5e9402f800a03fc007826108b60264522895b1d322b2419b8a2b10562dec55486790cee2f6471a82431ede41143798505005d026600280ff17a6003c08b845b1b16026400291bd132d02668228ba30e0a1ec45d38c671d6219ac4a98a2713de01a471a824311de16bc1114051800a46f45ca882b0f4e0142018cb7b0431003e00280ff17a600a400280ff04a2116c01883b5001e256c74c8aa915920cdc5d3808d0cf219dc27f9045240602565ec802f9b160222007c02900620ed4017800f000a03fc128845b012a4b44046920305da429204ac45b09fe2d5c0239091000a23a4557895310360bf41aa90e0806300bc00280ff022e116c0188b57023900c66648190805f001407f811708b609c4014830d0cca265a007c00501fe003c1b98421172a46f461a92de801f07e400280ff04a2116c014800f00624b4404687a7005d0236901882b034a46f42f082c91552157403ac4ed1f8501462258181054218ec020cd09161500c6002800f24060ed422d84ff0e4e15a40238d8b17da00c4474802f155e42943d390451f0a0ba44ef88eb09421c041114031800a2fb46c58e9915522b2419b8c05208a0224036402f902e1d5c40d84c7179d00a60028362801f0944002845b001e4b446648a6314ba29545bd82c9174d003e22d87270ad20472002c029070a01040188a4d000a285c1c68389146629ec198883d001e051c23a87250f1620f45ef818703ca0954423848c801f01040188a4d0052001450b838914f60e345198ab115d62b540078a8f1a5e00a41c2883d0662035c52682570f9a3324532844b011a1e14017400f800229340148a17071229ec41e838d14662ac44b58257070a05c409d83ed15ba0bd419d83ef0c660b3c2eb866f086a0a2a002c0311562293412b80410052003c7808a7b1466014403a83eb154225ac12b87d7199210040028a6480eb0254392878115ed01460188a4d0052003c7808a3315622bac020800115aa026c5478d2f00620104526800104ae33242078a64801f00c45588029070a010403a8051001e015c04c8169151e1c2c2768aeb0146213456e40a3954229344b582570fae332420082c714c9026641e81e722c2182c32281dd0286005407985bf0b1e2f7c351400f80520e14020807500622ac452689771542173c04c8a65001e450c56e400f8e46183c4bb81e7001e11dc0888003027a0be48544099808201d44bb803101920c8203ac041107a00c4526825700020ffc5a64031808200a41c2807514a200c41408691066220f404c814708ea1c94084808d16ca10d42458485030e07940c4813b056d0266014804100621a441408075148228045288001148e264c04c903525922e7434480290fae31b45248171147a13b44a081211a8500c603a8a511482010434480290fae045c01880331c120e5405180f9147a13b43838941018219dc3f084d2814700a40188033072a382408b807514a2290402086890fae00045238099013628f42768941018219dc81a84d281370b943948649035d00c608b807514a2093c520893f00821a2401487d700a205a438480310136073451f842b1816410c09c8ce31472370c4f18baf014619647fd8a3d09da3dac69b86d913be38940cd825b07e20d0c97883c6814701d45288041105638ec23b8fd28137045c4bb8a3d173a0302018c04100ea29045288001173a01d452380010082045c528824f1482030451e931b107a00c203ac04100522f8c7198051107a0cc41c2807508ea0edc046c44b164d01d6014839117c6)) (q (ReplayFast.packedGroup 6 0xc348f98f8300d9012e00086fb0d56261481a81610096072c40b8877073e20f467f404b95522a64602804a81471bec5f481cb0d5626140b086330d561bec8318aa900a23e0c591409b88b60e1c4a18a5914d21f5c35586fb2092261481a92c90136028c8f3804b14ad028e000845b10aa280c0d58632813729644a18a5d253e2eb46a081e117b10266003881b12124092043c001207220f41cf80d70eae21dc040c7cd100d018e40b8a5d14a63724620405b8252000201bc1cb14e900ce000863b012d00364a38a7514a629fc53986fb2235001e1a38000800b25347bd806c8003000412b800707650006003831f000a001c006800104fa093c1298219058a08bc14f81d8801f069413e806913be2fc448c89e319721df48684001800a001c0008e330066290449f81b114963c547ef8c0b1f0a17c44164001801a018c02d800f0d12309c5bd87011992000435e8007128e29bc53680372086028a031c005000e24fc0d88a3b14963c547ef8b7b087a3e144a680e4801b003c002800d058a25c4415400d800a00340078eb50c6500366138005000e018c4e68e33001a1af4007868914f200dc3194063800e38cc006800f12ae309c003800f01fa18ca014cba91561008618a80211f5a1d72007c029000a03fc5e9800501fe003c0038063000e00146338c271da5016e003800525d9003e0028aaf000e4114554895314de362c7f787f9001d001e002800715d62b8c55890df000e29340028ae307a62994558808100b62a3c020883080b7001c526800515c62bac04383d315620a6c040845b01322b7402d8705202a04ba02dc00715422ac4526805b167902660038a4d07a6299404080418c6a44fc02082a10da902562058d98810f001c0408ab1000e0014575810715c502060038aeb000a02a201ac4431271008601a804905e6008203acaaf142a14a42eb866f0afe2e9403a4021a02a01247c2802113be1edc4f1882d20e20662010c679004101d640f8bd88097410c03640358ee60c4440c82bd117d00be669936e80433d0c417400f9746003a00ed14d001f3e1474f4007805e001c0028219049e008411e8391001a003c1628213105620b40d281d921be405400e402f800e00bc002828c805f001c010823d03b200bc0028219049e0e44006800f058a084c196882b21be40540d2801d84260ed410c870108b60072017c007049e008411e8391000a08640a88251001a1c04007868908b60b14109882b105a370c0d281d9202a005c4368201116a23ec4ab8075045e16442d84021805e0ed400280070432093c0108be3001a1c04007845b058a084c415882d034a07643379015003b04bc00e402f800a001c1468021800e0764109802f0042001410c8701001e016c1008bf91282437c1969015003b007413a402f800e001410c8001001e076408382128043001c109800702a200840ec80050432003c128805b002e0802010c00703b205ac355824f0676001410c82c50426204c38082e70bf220aa003c007001e00bc38080050596294461a8a490042290478a8ba7048a19e433b801d10590086003802f14a228e4520893f1816307c5d340178e0225046e1855c800f00bc3808007001e00145f1838f0722005c010803512e6286c55a85d700962b6402d9265152613b467a888d16c6454c3388101069624ac35a823f0de61e9c3da8fd903fa033a025c701009500d60038021002e2f8c017800f0102437c61a8953155a3aec3d883b50e02116c415882d12b219d401a4081805e005c3d8800516220b8203ad291063a1fa200bc00707222f8c00780050042005c50d8075012a016c9324075802e001c017870115b2012e35590d6802f001c0108be3005e003c0258017001d00861ed8007005e1c0400780050f6200849468ba70cf219dc5f1845b19920edc02d882d14aa01d45ec4021999247e2003c005000e3ad4003802f001e2944010809a803b10d41da845b01022f6478b8757003900865bd8435186a292400688530c6a26f411c401d9952376c00a854102ca2c2a003c09b005e003c04c845b0d12003435e83b5006e362c3808f85208a112c55a89730bae277c430886511ae22ac4788007146e00745ac8edd0952213c69282970042111c043866d13c60c2c12182ee810f25cc3808cf516c6278c185875c8043175c04386710296189a00ec7a7185a2cdc33881810d2e0a848778aa4800f362c82287011f0a00344b98869114221944ef85d70d7a09440648b5909520074003821f00420d7450d80b500b6223454940c98f4e30b459b867119ea1a5c5498957008d00de6c587011f0a411461a87b116f6437c8a6882b034a254c4ef886110d2219446b89e3111623c44508eab05d200dc60e87fd043e203c35a8f9f06b902660648973156a035451b802f208a1c0404d800f089602645528d8b1f0a21940708edd16b2075a070c7a7185a060406dc2a110a50326017809b001e2dec1da868908b618cc37a87011b16028e82280c901131ec441581a511ae028c22282e924fe022206ac00f005e003404d804b12e62ad412890450e021af404c8aa51f0a03545ac904310d2219445084a918e21adc3a8821f06b9035661680951885012e5bd87b11056069438083b50d7a116c319804717da032446b804a806b2f6478b8757006a0cac067d0ef008d03268228f851945) (ReplayFast.packedGroup 6 0x145c981708303000437b87090e024d2451841719f0629e45378b7b1f0a3df480a89f2800b294c52c91e714c61f8400240ef804a01dc9298633237a1ec48fe4077804a4c7c000802500ee1c1c0b8833f01de06320b8c0770e121bdc0c080250122064405e8a21143e4b3466d40bda692000203bc001030201dc3eb802501221bd40c48bf3032205c408b81951726370c5378a6b14da302c02884ed1a6e3edc8218e25011621b443080bf017a22cc1f882db015f0f2c0578818832b1a240128a5323de29648f38a571a7a1f844a68677219a219c89e90e4831306043448077004a062468a926718161eec3598c5d16ca19e46f48b5905d2216400c904311f23a1c298874083230004391844910a5063658a8cdb14d5062601292671a2a1acc62e8b6520c610120c0c025263e0094048825f0301061e5fe80008303000440b91fd0eae1e9c3dd8d9d17e61d3c3a6819323121c8c70f417792da000203bc63300ed05c634481711b862e4c5378a21140a29ac605805109da248a0b8c68914a6287c5018a5514b234f43f0804909da021660586d880ef009498f8091004a097c8fe87a70f7601fc6ce4025804a084c03b808502d30b140a5c82b0cde0762095ccdf04290216012807701220214075821302ca125a075c22f04260854637812c810b02440a38025042601dc10a865f0122076409e85d7053101de0128213012201dc162882b02520ac203bc00101220094064812b000202940508176804b02440128077010a2a9440d83e10187000472f909c810b051c07f4077800200940428091014a28dc3eb8a690d7a01da042c025012202140a38acf156a04f46b889b8810b0004061802515ce29a47be870101fe1a244b9809102962a947c18f8517fe277c4828ab501d613fc2768c951a6e068c31a8b370cfa45740428da10e624362075c0250122030c0a580ff15ce29a47c189731efa3e1443288e50c6a000435e915d0abe47ac84e822d019a03ac958848f0985052e31980fe818700040128091014a28dc3eb8a690d7a032403bc001154a0e7c4b9881b102e0f841f983f1213a0da459980cd041617bc2f4855b0bca203443081c113f22cc2012c14b004a01dc0618091028e1bd46b98aaf08ba2a7a0a5c0250c72000404880d50049044e0008d5f0e061b8a012c07708b6044c6ee8e99180e00940674113800201dc13180c3012203e42af863b0dea050c6fd811282872e548de8c351c562b1a03bc0c3012201dc0a1814b0002050c052839f02ca05b4213816882db255400041698002157c37a814302ca1af40b4849d043905a62a787d70e66206c24f881682cb000481c839f014a1c8c084805302ca01e420e8c812706132c12a84f70a41059600080a50212014c3919039107a2f7c2af87a90e7a135419485211d8e25ea0a5c091028f00041cf8df50c8a157a0a1cd631bba20a40a18001014a116c05080b7263249c45f680ce828700046ee8d6310520e7c6fa855f0a9e206c1f083bb08a2188c921858111c504f6000839f1bea4c5203bc09100ee04f4094c639025104f60008091014a109c06480a08273271c00040778002024403b812b8c720352094c00101ab18d42af407780020e7c04880a50186116c06480a100ae184406a8781023a443c0908077083a438c84e854901d5048600080f30abd047600080c7023903560858bed01a90476000855f17be044e079856d261103560a0849d02fd028639181090c26014c55b80010212014c391839f22ba157c8f58c810996149c05080d50db5042e54a8b2915310426000839f0e462c7a083c3f110c207044718a8481f300041cf8077083a06146d0906481e701ec6fd854121c503a603b910881c30da400040d58fee04c2067c00715790326000839f1bea18ec2af40c3800e116c0488a590186295c90a881711ee206a044c0a913be0222051ca5714b2410c22d83c514ba06b405140c394b2030c31990df092a25dc53140c388b64a7c5d3842f14c502a63d88cfa8147001c000894308b637dc40c86bd0fae02940e086a1143d024601c809104fa0544109816b03b2094c3558e4307be0ac431980a2812300e498f8039241600e437d86ab206a26145f480910396058405480b580a23e0c7ee40a994de2aa41f4843b0b4626d2048c0390df61aac4c28be914b2294c69e8090807300e40b586ab03b2084c0a8827d0102028e11783170137204c0f786fb0d564b241a18ce31c1e370c0a984670215020601c816b0d56076410981510102175c3378f9d0782204a040c0390c66012e00081d902a2084c0288dc3073e37d40b586ab04fa0ac4210838b105634843d3804b0bae362440981ef0185012e000863b012e3b5c8f5403988b600e456c8a5f1556257c0258a9b11d211742e784791589012e01c804b00022b64555845b010219bc1cf8df510561e9c8e48c491a4220f481c903c8103001c555866f12be279c562404b8072116c319800712be2b6456291b113cd00e604d86ab0df62fa44c2804b0072384455281ef10263e0c1a18544807300040258ab50df62fa4355839f21e62b8401c808115ce1dac4a8871710310206000839f1bea20f481c8d212716035c040403980020e7c8798ae11bea03fc5678d21209210e431d915d012e47ac03e84511eee00e2025c6fb0d5626145f4809b1d7640d4051804b0566)))) (q (q (q (ReplayFast.packedGroup 6 0x8f41cc8157014a05ac355821304fa116c3eb82150942012c063822e809700040508005023208f41cc8157014a012a08cc0a102a20464100821302ca0e940c141658142054408c8131822e065c10941198002045c13e87d7021205ac355811910aa3fec0c1822f03b20c5c32c89f5000e204c6328b6d06860d047d8411982d61aac109827d08b60854061822f0942031e0ec82b102322eb2061c7450001028606381310fae0014061811d02ca028405b81670732289c33791ae8143030c0988165000a047406380a1028e05cc0d64165800a04c4061811d00a6031c05087d7070a059489680d317d202ec1cc8a2d0396287a069c00120721824877864508364e0c8f5909d04aa08a42fa92b70125030e00080a1018e04c43eb8005070a045c42a81e701a606ec0b68bdf0abe059c55a8a93154a15b437180c306ca21ac0808d3682cf1bd4215816683771f5c5d0805d152a2a0433780c081a7000406380a110aa02dc0f38131107a00141c28c0302121964069897314d22ad456c8aa50d5627d40dd81c70a9e20741f889da838f00040f383bf01e2334443541bb83ce20f460186590eee1dd44ed412183ce20f4601916101ae260c00a806b0b19034e08481e7107a300c32c8005102e0e143ab80d301aa158c60c40d5800221548ae9383077e09540788f3b1eee0dc2063c0010262028400283850c72060c08e8121086203540009039107a1cbc04380c6824302840b28431024106b651683991421060e000863510a645741978c1082ff1a0464541738df612545f481ca82df20bc02e866f152904c609880a0818f20641f080c68263000405283310243021c40b411d946e0e6450d40c79012331c24240b5917a0002050c45b000a028405a80c7027a19446c78107980e033c1cc893a818f44b45f480c71ae2205c067868d156a2b642ac86ab0871031e5628a5d1f0606ea05ac0010142029405a8973159e2ad46c68ad8816b000405080a50662094422d80b5158a29744ad8aa90d561bec2eb866f102620bc60581ef0686110c220816e816b05cc06786f717d102860008005070a02d40508a370732286c06380c90212384455280570c2204747259104818f29a451b8f83000a0e6450d8ad9030a1aac39d8e11154a46dc0d688128143000405a845b0fae00141c281310d7a032405081bd221e0f14051817f0032041c1cc8436814700044aa81208143000405a81310192028430880570d7a116c3eb8117018e04742af854f01460504083c6f51f06409c4cb8669020d04c605a845b000a44b45f48183037a04c41e281c70732446c5164131800a02d40c183850c7600046fa915d23d601f47bb832f05a604c479d89aa830702d48968be9030a060c6028ac514ba2aa46718f83033b3cb47ee4183816a44b40c28be9000a0e144d5818300f201ec3c285411a6a335c3e680ad02220dfa0c1c00122ba060c2a483691de644220c2c001000a114496083e122ba3ddc40c875719ae034a05ac001014a06145628acf14ba256c55486fb1e5a02d20c2c001014a00140c28ad914d22ad435586fb1f0626140ce80331436384455291b703de2754632419d8002001c4b9825108b6045c021839b1526232462c89de830b00040528331000a0e140e680331356061403c807b0f0a15044e490e2830b00048ae819d0a92151c12a836b09060f540c282790dc9067637a818388b6001c0ce818303da279a0e6c00704a2116c00281170736231c466889900660f148138f8303a22eec6e1886c820f205c083881a838f409c7c189371422128411041c58e462cea0deca2b0732283a0ddc1bd159d06e62de87cb100906d682181b2803b4df400e41b38b9e01b20ccc0010332206c1f092fd2139068e0cc8b61034506c607f81a3180e256a04bc097000106664a78198835f03ec2b74199954a066452b41ad83de0d0c3c641a381fe033c52e8d73159106666b98a9e832b1dcc40b418d800203d4326418992ce10ac54f417183aa08ba09ec13d014103162768b630189053e0008725251103be43681be81db461400040c58afe019a05dc42b1411024650980c5141501de156901701d900d65b0842a80630004960845105a243ba012c26700010016012800504260a4c0188035000a084c01283de806b00141098025052605440488035000208bc3eb8253042601dc0ab870916ca370c7218cdb176609d43d3933119961d340ec82b10a821994028819104020d6c26d8d3712464c240598e2480ef1c9405e4035800a084c012829304a6054404880010fae084c79381570e122d946e18e43176609d49988ce103b20ac4100835b0cca0144272892304790016012931f006a001401280771726250c531870116f63e147ef843d038d01de52989471ae629e201ac025006a4c7a01dc30f057e09a201ac025012200d405d8b930122009401a8077007602ee0008a53128e29dc24e8709096a288203bc001006a02447938077172600144a18a61143e205c38487690ece405c0e34077812200d4002802514ee1eec66f807712ee29ca01ac7d7000a009404886bd0e6603bc01a8b93007700144a1803b14ad00d6529894714da174440d881707e20fcc0e0845912b200d46e1814f077a02ec43840ef81221e040028ce100ee2e4c3c08ce1092901de002802501f90016012931f00ee009407786f5034e) (ReplayFast.packedGroup 6 0x65404c404193560014020805080ab00041d6840924c2214a028c001000a116c97280810097012c028805480c70004002840903ed0156000800525ca08bc109845b076a425c0ec82b118163224415882f03421f1c5ec40518002001402583ad0812112c4d580951a9a2592025c001000a4b940218409075a3ce402387d7022e04c402e8bcd028a26aa011cbc10855005e25a8000801b1bec54d4005800a005c01180510096003402a81611aae06043d89135174e2f0433c867717223e14054882d0be2294a028c005001a005c01180511aad015653c8395146101460b08327072a274a025c01700c6008e0008017001a00141c2802301420144025823313523684147818b02ea424c166808d00aa4b4426d827b19da08fc62e824c811b00044b6804a80a30004002801700460e140258233135225b46d0828922e203dc02a809316ee05d2025c005002e008c006803981420c9c1cb83488047000400b800d0072008c11989a90512033437184ad256217bc0d3402380720944006838715de008a01cc0a5002f02740288005002e03a40658039001a0234025811d0dea35cc09440e9800a280c1cc8a1e819700140068017013a0234025811d00a2116c0de80cb0dea38aa04ec00d013a084c01c80c306c607641c5866f0c69027601c80c3013a014408940c3800203a42af409d800200e4028845b001a03fc13180f90abe01ec06186f5013a032c0a18dfb1ae632f204ec017001a027419a800d04c603fc0028385240610d4647848481872a7c56488e9155d023650a83991461020607f8271061a0acc33288e9071501460008005070a37d4040855f0cc200040408005002e014408e81bd070a37d42af804b08b6041c31d4051802e003400283850186015c04683630002003400b8005070a030c02b808d00a2098c398845101f221bc6af408d8002079c8754051801a0d8c08b800d08b6005c0d88184802f0004128800d00a202340a882130432076400b896d0401023600080ed00a236848ae808d022700340cc863480a30944006838715de03b4011c2b317d20c342e780510426008c0b54051800e173c577904300a22b6457389510d56383c4c281ef0e6901465778be9122a01445c8819d15a503ce00085470c7218d40d7813481db000445e808d800203b4006826301fe094422d8005070a04dc968816d1b4203e48ae8113221e02341628373034603ca089c4d90ae2044a0b6c007026e003496880ff04a2116c1388be9061a023433289e7058904de000896d000e003407f845b15de09c45f4830d0cca279c1c540ed80020034021811701fe03b46d083e11036065a076c001001a010c08b80ff08b609c40cb8c07039902be00081e7270601f41be80f110d5026e73e80008097055c1cc823c80471aac04d400d80960014006802302ba355c89a803102c20004002815d070a03b405786f7084e1c246bc917505f2288450f807d01e2078c43586d725660712057c00502ba03b408b87d71782302c05783950fc228940dd842b026e288a057c00518162f040ae80ed022e1a243eb8a5314da28846e180510856173c821808b10ce278c4598891026e29ac2768d371ed61b64712819b13be096c1a183f1015e1bc209bc0010e460be48ba8b8681db2f040028c0b01da0e5469e87e1143e289451689e321aa410c00940ed9816294c53a8a6d1e5a370c028904920863a7a011c001001a012c002838504a2008c1098253072e08f4133842d01da08bc10081d906b605ac95a8c0b12824204355834a8047012c0028385004604dc050816d0df603b401b416d800a0e1407686f5000a05cc1cb8a5314ea29bc5368f2d00a205b20b9c6f51406282c5028a1114123cb40b9416da0863f7209bc00100460944006804b0fae00141c28117085a03b495a813702ce2e8209bc689026e2ad456c8a931c222a942768d370d5630a45b482eb09bd04de37a816d0fc204dc54d8aab151224540dd4137800e1f8400283850d564124831813708760fa472181ad03762a544da894d097a067c04183c683771a2469e8536835b3f6c37a8a81150605ce8218d3d1fb904de0008a5723ce295425e813682db29ac0038a5314ea29b43558b551d063cb47c193811fba3aa44f9800b03e620bc0cf83c880470004006804b000a099c793802302cb1bec01bca11072e29d2011c001000a012c006826701423c9c3198be900460e5c01b8a5281431de453f400d8096001400680a102c3094c1ca815681430014025800d1aae018c05041198e9a1d3c0c985410a8e17248c440a1800a44d46ad8a7311d229b2031c001000a02840ae400d80960034109821505262eb40ec400d809600141c2800d00c603b437d920a80c70004025931f23fa018c3dd920b17e63672031c8170dea1aac3bb87752146418c031816115522a64602809a801b000402580051e4e029400683971436280c5078e411415029600080a188a20d34960404b800a0e140508213023208f41cc8157014a080402581d921ce0004198883d01ae40e431c84290f9a348440340a5800202840028119047a0e640ab80a502d61aac37d83310426054413e8385009620f406b813b199a1d5c3d387cd04ea02d411781d9062e3b3435580c782ca19dc59680c682cb1aac2ff84f309e2031e40986cb0e820d0c1a08c628097000405080050232)) (q (ReplayFast.packedGroup 6 0x279a0e8d0970001073627280008397215400041c79dfe00020dec55f000106ee7988000836340ac00041afa13a00020aac155000106b62e68000835313ac00041a7800e23da0d1c98d000106868f48000833f1124000419d88a20002049c0930001066e104800081cf039c00040e3800e038a0cccb45000106564eb8000831b26a4000418b800e37da0c2c23b000105d6609800082e74a6c000416fa4da00020b6d10f0001059e0038d5282a3422c000414fa0fa00020a6d08d0001050e00388728283001c1a2413f935a000209bcd59000104d65f5800082632e140004119873e000207bc0f7000103d607a800081e303c4000411386de0002087c371000104361b5800081bf001c06f410988220002083c41300010406204800081f308d400040eb845a0002060c233000101461d5800080830e84000403587460002018c03100a2084c01a849680630004020800501f200c2020c0510062010410a80eb031a080466c81d880830014018801f00a201040984051800200c43eb811700a225cc06081010856139455241018182040401840c180a200d45498acf000a00c40838fa70181041e00083a3154a206c1f0821a80a300d4018814f084e014401a80010fae045c35d816680a300c402881018002001407cc6350d49036e5418b1b155a20ac156837881972a0454a8b031b2902ae00283b5056901460008035000a00c40a78057003e0e8c35280790a9e1e5405580c10c223fa406680cb028a3cdc66b80db079e0142065c6f50216050440b87fb0bd22ab43b4880d0195036e0008055028a039c1ec83651aa10306000863b0d4902ae00f811714de273c0608a6a80df1e0408c405d80021e0480484492175012e3848a2a806b00c401a80048083000412f935900821e0402a8145038a0464073810d0f990106000872305f245d4845807d02be03c40aa87f2806b000417c86a4806300d40188041040205ac11783171655010601a8031003e05ac020816102ae084c11384ff003e094c08b8005076a0c5c0ec87e10d562e94671886d10e2204c42d804d000e0764117827d06a2320c05c84b7133221cc0fa82648063000401a8041042603d401880570096182c3198001074604fc08087ff03b1012e01a8131006300c40008005009603d401a80410426085432f83a30842456c4d64035815600d402087d7022e00c402e912d003e045c37a842b103605bc5368a9b07f610fc03740ab806a0014055881a81972ab48318ac0815726ac1f0808d828a036c1ee4035803e1f5c08b8035011a03b407c408d8fae010401a89bf0156032c00f811715b228dc53f8d57011902ae000800501ea000431f863b135601f40a28630806b010400f87d7022e001427f803512e62b641038a3714fe355c5679049011a012c55a8d711fb636c42eb85030c3e15d4055408d959e41244b98aa506323f6c40d894d0026218442e88fd0a0e1b2410781a8806b010401a80ca80df0ff47ee40358fae03b400f8117225a00d4037407b86c229ca037cbe914da289454d8a990ff240b439d904900f63f72025c00101ea18342fb863f0c76132403e926d0452006c318404180960104109806f011a0004133822f0ba207643378298811b0004216806f8082084c08b819700de0106000804b0fae045c0208267011a017400082670fae045c0b3408d808210b400040418002012c1d787d7022e010440d803507c23f5455240418082012c083801f0fae045c01a808c820f00041d7938681f300d40468aa481db1aec000405d92e610ac55240418002012c00f84eb09fe09443eb811700ba0102025c005009605ac10980ed01d209d407c800501d210a207cc2131206138c0a640ed826201be0008215003e13ac117821304a61f5c037404b809600144d580e9800208ec42940558002051402a404b809600140398ba1019702844d540a58002089417f40a1800a051479b809d991e0142046d2b517d229b454d8a81153235f47ed904927021fe48518b2300f7372473740738002114431d908a80ab0a9c6f9908b0f0a335a025c001003e13ac39484ff04a21f5c285804100aa374412f89ab000a05140258001000a422c2e18005028a1e142a08801179204d202ac007022e2fa402a8ab515b2384418c90430eee401c6328e0f10ca02e485c4055991e26ac028c005028a012e1ec843508ae20bc00a865903a50106536894f154a2a6c54c8a950cca013c417904908c210fc21e82b8803f00041d6800508120dac06692e5008208bc00f902500a1007e0008041000a4b9411783ad08120dac0669025003d01060008005081201049a290970002012c028800508124b941d6845b022e03fc603810e80a300041d68005008245bc31a8001075a0014204804106d63abc073916f268a01ec1b480ff04c6419482981db22be0054242853908dd012e0008041075a0014204836b019a4b9408b87d70212007c0b38072803f01040028109003d010e00283b51526288c3508a8a803f000475783ad08120dac8b7807b01ce133c29e84ab0daa007c27d404180020014020909700a10106000800525ca011c02180410402012c0b583ad0812023402a9025019a0dc410582de811b00041098043040208641288215181e0cb2020c0010096010c00292e5008e116c08b80410312174400283b51982179c4af8a890972) (ReplayFast.packedGroup 6 0x76a01cc733000e084c015822f042a04b4031402b800e00ac01bc213058a20ac0ec8b9d056100ae0158037000e084c14e814a806f001c01582f704ea05ac00283b504260a74415919921460d648318b65034a063a015c02b000e084c399816b000a0ed4355801704a6428c831937d13c6219c460803702ae07642eb866f0ffe204c05f814124ee187c107855305e100de0158005030a43bc1098001042a197c1b64017802e00da015c03d000900960008005179a1b5408c80fb1eee043a00fc005076a118c55240079356007c000802b06921ccc003803902ba00945f4830d0afe00b451b8ad9238e2b9c18a873b218e3e1459b8fad13bd00b62bf85d7000a0ed43ff866f1b122e940818e2d1c2e187c460853300ca3f5a00fc02b003e00ac0038001000a00b45f4815d0c660094000834904e2027c026c1cf21ca1f84203402b8e66001c000804d00b602dc034802b129e282454d8a25152a41247f140698002001c5528a3715b225cc50d811d156a320c63286ab097e12dc06c80d100e21b34099893d16c6004c4f1405b800a051402d8063000e00040ae8be9009a02845528a3715b2286c5678a7f156a46dc632894d0d564cf476d910118e212dc05c825880b7214c0848f58809b001401c8007008e013440b881b0eae0f8423f90ee80b30aec15f9102809f000451b8a1b156a0314549404d80022fa4002881710362bd41f08db915b2341456740478c7605140a883dd07b23ddc1ba80e0807b18ec0a2815107ba0a842194039800e00de0168004805f28dc0678a2a805b040436a8f77034100ae2e88005076a00b440d85e707fa0fec0159025102e156c034885711f222447658493005d002e07d810c800f26ac003800b003f007c1864025864e29fa00fc2b32086173c5f48005076a205c40d91c726aa059c1608d3d174a17c40d98f8b01bd002e01b800717d21ccc12887d7003e00f40008be9000a0ed401280b7204a206c05d894d07f6179c40b80d10ab6237c0e0806910ae002c8a9900711f222449b78583007100f61288007006e00045f487d7003e001407480a11c222b6450d8ab514fe2b3c8db85e91fe63f6c7078b2b13aa1ac45b487f0803f00045048a6d154a007c54d40398a661f7201bc9ab000a00c40008007008e116c0168063010205fc42980f30b720252016c02d102d00d608081f6806704c419880dd03ca34841fb4031889a0a940d8402d8ba200141da881b0bce0b04015855b0131005e002805103460404000844b179a0044016826b0906016c0be4007902e001c3b58aab0ed61f5c8e3918d21be18cc138400784a2000400283b5002e001c50a896715a6471c03a801f872e013a003c01710ee00040028185000e007c01b87750d5600941cb8937141643bc10b8a0e800f005c00f802517d221dc39985e304a200040188ab515b2286c2eb87770eea1aac02c8b630afe204c48f87db129a004c432800713c6239426084ed05d500c6128804f1556175c337803c804b000400283b514fe281453a8a6f12b2428c0d5401f90ee00140c28757000204040288331038e025c0ea81e3099a14fc19284ab1a722f34043911e802f21dc1288001002e2b4c8e380330072259c0278a78802f00140c284148003005c000801f0062009403c8025000200d40188219003e094c0eb82011dee094410981d91282157201ac001006200d4000816b004a00c410c801f04a6084c0ec8073062e2e947f78d3d10e22dbc0268079858a0b52026c251004a000401882c521ee317c0f88246804b00040188035004a00140f08001042600c41c58635056100d60b48212804b00040188295004a08bc0b58219003e094c08b8213006a05840ab83151fde076418b89151a7a21c442f85e7097a1b2402685aa806b00041098031052a0094117816b0432007c129825103b20c5c48a8d3d1fde21c45b785e70d7e204c162831321ed009600280350002007c07a819d020e01cc1098025027e0d7c3d3814a804b0004109801f022e00940d481968047253474f40018002205a00bc03100f22bba000c083004600140f0854f0002039c3ad877301da02dc40d86f5002d03b60738a9521be2a92073c031022e0622000c0050046078431a80008107008c0e680008047039c0418031052a1d5c002830d238e008c33780f510561e9c6c28035027d039e000801f006218cc18682b3238e2f042e7912f122a253469e80df0ee63fbc86640df95a61ddc59140838062000401287df0106008e01887df022e0c348e3866f174e008a041c00100620014186863510a631940a880cd037501e696881d700af1c04161403f8c7618fc0b780f900f9005e08b85e902f201a443288f910fa33cc06f400181da007c0188117013e005c40b8001031237743ec9106802f00c400f809f01da020c0c092030dea29cc5648e9915322aa421e8cfb0369000640b801f006203b401a80050106078400b800100f2133c26a80570c221cc47f4819901cd0006018801f000a027c90184350106005c0f08757000207bc01f87fb072507be01a8fc7197a0e0c29c86d6810700c400f809f04e20c343fd912e80e701cc0024007800e020a000d309000107b667f800083d72c2400041e79b4200020f1cce500010786352800083bf2fcc00041dd88fa00020edcbab0001075e9ac800083ab120400041d3800e))) (q (q (ReplayFast.packedGroup 6 0x6606480068023004400c8007000200bc0ae800503ce0e1406086150299004600c800700220e140038001000a057406081e7029a0f8426c8bdc802300141c28001020204dc09a844b179a1b54018801118d6081200ec023003a2a72011c115037d007640d88170162391a00cc019003a2fb401191a72086173c0159265248203fc5738b4709fe1f8c468868919f61062015cbed0bc60f4448a9215005e07a402785f11ef62b6a011c01d17da178c00c8007000a0ed43998039004603fc55a8e1115ce29fc4a68f851ef6218444588f1005640945b181628057001c002801f8c6a007c22a845719520052011c007007200745f68019000a0ed401189591036205c8128e371c8e0b040bc855b0be2062a011cbed004625343f0802b1f0a02a43d880e516f500ae3f0894d000a2fb4557802b036618d415783fb02a201f440c815f1f9e430a011cbed000a0ed47698a6f14f220b46339043242a022200ec019003a496c00c801d234e4cd4003800506e62c440168633004500b60a7863b0379007600c8007000200e400e809f14fe25cc50d8aa5156a2b9c34486330bae2d8c2bf8f7b129a3e146ff886113be21944368b371d562d643ae884f0206223200ec0070072001439980190002007454f894f141229b454a8b7b009a00b421a8a99004318d400fc15107b20f5c0af900e803b00640038039003e1ccc00087e124860084319894d007602a400e403b800228540168aae8043000492187e1000e480c21f802b01521ec45d3803b009a2aa480a8043004228aa021c25102ee15742f0403b8002282c6338a0e8057000450a804d1591007e5378a791da6437c4158633139d0066015801900022fb42f1801f000e00ec50d8ae1156a384453f894d16ba0164077893d0085016680b82d7146e0f840f34043800a000450d800703860414093811b08d232248408d37019a0f8433384e3152606340aa8113159e1c8c2e382fb0f66132c00d403b97da00141da80430076013e656894d0d662d94831843f01dd00ee4a6800117da001c35e8a13155a1f8460585cf242a338c036886d07f6439447088190eae061c51780590076048c08f85eb210213c4261404394ee29bc605812e805700ac00381df0e6600645f685e3003e1f5c0028a7f129a010c344803d009e012639190db1c8d010e0008a1b000e1af456791b7039e205c2ad90e5038100ae00c8bed00562534021881b102e25649be8e4705821f84436855b10c1010e0038781000a402404e402b80322fb400f87d7000e010c015819100f5006600f8007000200140308019154a253c5368a95160647c454e80cb0fc231744268c0b021634f45888b590e4606b411f84e30b8e21640298a250a4223e44cc84cb187a02cc143819a8047381c011806e80330014003806900c2007c3eb8001003201c4011868912ee02ac0399243129a1f84494806500e9008e0008e071bba018c698896880330014003806900c2007c3eb800112e6286c51b8ae1156a29fc5ae8019159e25dc54984ed182a019a00ccb5d202e073c00c90e50046012427682f3182a3a7a011c0770cce008a03bcd4118e501c6002800700d2018400f87d7000201c43448977015601cc00283b50fc224a403a8c6d0d6631744268b650f76418c120843f03fe205c06d88ad11821da42788291187901d65458aad009213b44a0808480e7284c50591dd140d01c6703806f80de00049218005076a1f840268aa9158e25a469e8c0b0d6631745ac8817011621643b488b311f23a3a037c0011426282c63a8a0e80d3030439281871e1e2f7c07b816e80cb1f841f14063942631bc5074061803e001c030878103be00145528a9500ca00f412f8a991a1e01ba030c0070f02077c00f87d70002001467092430086016c4a680610d12013c4ac937d0fc2219c43f806300ca289c541804900ce038c034882d08be206a034c6eb1082119440d40659622175c337827680c7000450590e7140d01863c08ce104be01fc3d38ddd0ca1016e0a2803d0c76097c03f906108ae1f32021c00703be00040028a7f144228145378a6b01fa13b401e89cf182d007e00f85e3005f001408080010e8e06ba015c001248600141da85d1103610ac40b8e471fe6156c0b3401f800a001c22d813700b6007c064802b0002490c0a3813d005e364402180490002490c06782f300ee2b8202dc0070073001409b8031800a00c40808001034204642258bcd128a00441c1402b800200141da8a1b08da284a012c5d11fe5001e0038213004a094c015822f000208f401c8275195a05ac626827d06b20a746368b6503fe016c7108edd17e22f6c7f9405b800e00ac012825300720bdc109906304ea32b46368b65034a022c454835903fe230462e829d062605c41814039800e000411e816b005608bc0128253072e00e410c8253042609f41c582c50d5633f46a49063065a01840bd81c901b204942fe81d88073001c015822f004a094c0b58039000a00f4431821326fa1ccc35590a320c6216447c927703b100f64298109011900e63eb8007042600ac117802504a608540b590a30089009622d80070072009413a800702d61aac1098005076a084201cc00702d61aac1098005076a0e2c162832d0dda06942c190a317b100960158039107a0092019c83d006204040288032804b001408080250896) (ReplayFast.packedGroup 5 0x2bac00a8add0292472c00b8a330dfe2ac42e780c6802f000456a8ab119ce2a3c09d8119032a214a00ac119107a07b2007c633001100364d580048013000400380051596116c57591b503a5001e000896a800b095c000c009000e001400087010e121c1c10c8157035a0802000c009000e000402b80c1001a06dc968881b102e0f843ab811318a20fe2000c017001a002435e80070fae0064213808f121600042e8800f002a17a440d802707fa007200ac377000d003e00386f7000a067c3c082f9038a402436e833302a201f407581b902b6005422b83d88003005c0038019001a109c004801b000a001c04784270012206c40b83e10eae071400780070dee000400280cd01f617bc17d8ef88037001400386f7033e1e040a28055007a0be40e2900904be418403e83330326026c6db837c8033002400386f70179005e006802e801f0554089801b01f21fca006c009000e003c00692d108f6015a006c00d001e002400386f700020014034815d084e242c4bb804b2486004401f8d7119220242008c0f70271003e00480070dee02f402b8ee1084d00360048007000a04dc02b842712ee04f2004c001002e003c0089243000e0024006892d1356206c40b873305820ce490a8c8320861b140e0401788b6001c0088009001a00141da83391906206c40b855b034d004600386fb02d5002600489aa801f001c00081648013001c577912d256a005c00281850dee010405290ef04be323c0b9810d01ee024c690807d064a170c40585f304e613f2003c011000208f400c822f0426001c35e8005076a00bc12987e100120864162838b065a10d40108275060a0c0435993430b0607fc45688c11f723a9c3a4800f0932009461e4021842600140ec82b121be0082004c0110426001c00c802f04a608bc000823d0fc200141da802304ea0a743598c5d109a2d94831843f0116216443888a911de00ac2e88b111a4a07ec0a183130012034405f8cc509e900ae0088213000e00640178253045e000411e802304ea2d9421f87e10d66418c04588a918da21340ff88c109c6317414e827d0606076418b84290842094476e87230b8e054c3d980d118ed008e3eb8213005e094c3f0800503be0764011803d1622125c3d387230b8e0172011c22f0426011410a4019802200dc00c80110426001c0118275005625dc24b402b8022084c6378214804700640088005000e01a40ab8213000208f413e933119c207641ad866f182d0066002800700320044109805b085225dc2104019800e00441098023058a001400c812b029e19140de40238032004400380050426112c0a7814717be04ac3d381eb0539)) (q (ReplayFast.packedGroup 4 0x1e043a685410232028c061816c800f0324001c009000600045588aeb1622000456a8aeb14f600143e287c7102e206c1fe8001000a001c55880131a7a278a004c0010006002c53d8009001a005e000803d06f5002e004800b008e0014000800f8292205a005c009008205d420a400980020c6c001c009001620f40018017001e040408c844b03a21b545e68485090e3ddc07d81dc802f0004080883d15d600cc0ed91cb086a3442001c001001600245758a65001e2a8400b8a33156219bc64a8a8f0036000c0008aeb156219bc56a86ff1542174450b89f5003217fc279902d0ffe3b7402f401980022ac4575866f15aa27d42e886ab0f8a1f1c409834100be1ffa001c11902423fec0018018803700040038ad5154217443558aeb15ba05248e58cb48033046400c87cd0f961fb40888453015e0e0c2b180ad0ea5006608c883d00323484167806b01e2095408785930ea9006608c82e301a9005e0008007000a00240078aa10ba22994005883d15aa1aac575805106622ac43378c95151e021c06b8ccd0f4e1f3465a8adc801f0004005800915d62ac42eb866f001e00040e58053156204640698988801f02d4005c00908b60004002800715d6033c56540098012003c00b810102322f340c1800a802f001c0008a65001e2a840048ad50d56) (q (ReplayFast.packedGroup 3 0x2c55890df003d003600380010019003e003800115d600245f28a7a801b00a4575400b8006000414d40098002001c6a7800300020a6c09480070002029c5754007800600045714003800a00040078003000e002c0008aeb001200040248aa080170014000800f0002000c3c08ce1000e2bac004c0011649001e00080070012002c53d80170785002e00083c3006a001a004c001000e2ac40018069146600240058add0d661e643918011007d002e00180070192016a004c001000603240048aea800f00140008a65000e48c2004c7a7239618cc12f807e800f00041e18001000e1e9c575801500020562003c0070006) (ReplayFast.packedGroup 1 0x60004002800b001a18040038a331ade079a003c00500060004003800d0c022bac3d88009243a29ea006c001000e0034565800f15d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464015 : (runProg 6 (evenMask 217) (s2464015,get4 s2464015 0) p2464015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h61 h64 h91 h110 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2906,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z814 u145 145),Z4016,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z286 7),Z3420,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4102,Z1001,Z1001⟩,Z1630,Z2410⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,(R u71 Z1155 71),Z1800,(R u51 Z2652 51)⟩,⟨⟨(R u70 Z667 70),Z3944,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1974 7),Z2780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u110 Z3198 110),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z4035,Z870,Z870⟩,Z1522,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨Z1039,(R Z4120 u124 124),Z1039,Z1039⟩,(R u1 Z1659 1),(R u110 Z2474 110)⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,Z1191,Z1848,Z2673⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1403 91),Z2013,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3312 u124 124) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z902 51),(R Z4053 u107 107),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,(R u110 Z2363 110)⟩,⟨⟨(R u1 Z383 1),Z3557,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2548⟩,⟨⟨Z578,Z3908,Z578,Z578⟩,(R u57 Z1234 57),Z1886,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z743,Z3980,Z743,Z743⟩,Z1440,Z2048,Z2820⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z972 u148 148),Z4085,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1593,Z2386⟩,⟨⟨Z443,Z3632,Z443,Z443⟩,⟨(R u7 Z1120 7),(R Z4161 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1745,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3926,Z618,Z618⟩,Z1306,(R u70 Z1938 70),Z2758⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,Z1481,Z2086,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4021,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,Z2260⟩,⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1005,Z4106,Z1005,Z1005⟩,Z1637,Z2435⟩,⟨⟨(R Z495 u27 27),Z3754,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1168,(R (R Z1820 u44 44) u164 164),(R u51 Z2656 51)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3948,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1387,(R u71 Z1988 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4039,Z876,Z876⟩,Z1528,(R u110 Z2304 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4124 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2486⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3895,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1198,Z1852,Z2692⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1409 91),Z2022,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z161,Z3318,Z161,Z161⟩,⟨Z925,Z4058,Z925,Z925⟩,(R Z1560 u27 27),(R u110 Z2368 110)⟩,⟨⟨(R u65 Z405 65),Z3582,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4143,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2560⟩,⟨⟨Z590,Z3914,Z590,Z590⟩,Z1271,Z1895,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z751,Z3984,Z751,Z751⟩,(R (R Z1452 u61 61) u157 157),Z2059,Z2830⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),(R Z4089 u127 127),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2390⟩,⟨⟨Z451,Z3642,Z451,Z451⟩,⟨(R u7 Z1127 7),(R Z4165 u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,(R u51 Z2610 51)⟩,⟨⟨(R Z627 u69 69),Z3932,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u110 (R u70 Z1946 70) 110),Z2762⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1485,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z4025,Z850,Z850⟩,Z1512,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 Z303 71),Z3446,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4111,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u91 Z506 91),Z3810,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1176,Z1827,Z2660⟩,⟨⟨Z686,Z3954,Z686,Z686⟩,Z1391,(R u71 Z1997 71),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4044,Z884,Z884⟩,Z1532,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),(R (R Z4129 u107 107) u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,(R u57 Z2497 57)⟩,⟨⟨Z558,Z3900,Z558,Z558⟩,Z1207,(R Z1874 u5 5),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,Z2033,(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z187,Z3322,Z187,Z187⟩,⟨Z951,(R Z4062 u127 127),Z951,Z951⟩,(R u91 Z1565 91),(R u110 Z2374 110)⟩,⟨⟨Z425,Z3602,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3918,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,(R u6 Z1909 6),(R Z2750 u125 125)⟩,⟨⟨Z760,Z3990,Z760,Z760⟩,Z1457,(R u57 Z2070 57),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z4093,Z984,Z984⟩,Z1616,Z2395⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,(R u71 Z1139 71),(R u51 Z1760 51),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1321 u122 122),(R u110 (R u70 Z1951 70) 110),Z2767⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u110 Z2154 110),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z4030,Z860,Z860⟩,Z1517,Z2276⟩,⟨⟨(R u71 Z311 71),Z3473,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4115,Z1032,Z1032⟩,(R u1 Z1653 1),(R u110 Z2463 110)⟩,⟨⟨Z528,Z3817,Z528,Z528⟩,Z1186,Z1839,Z2664⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u71 Z2003 71),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4049,Z894,Z894⟩,Z1537,(R u110 Z2359 110)⟩,⟨⟨(R u1 Z376 1),Z3547,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4133,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R u57 Z2505 57)⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,Z1214,Z1879,Z2706⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,Z2039,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,(R Z4080 u107 107),Z957,Z957⟩,(R Z1584 u127 127),Z2382⟩,⟨⟨Z434,Z3609,Z434,Z434⟩,⟨Z1110,(R Z4152 u127 127),Z1110,Z1110⟩,Z1736,Z2583⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1921 6),Z2754⟩,⟨⟨Z768,Z3994,Z768,Z768⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2078 57),Z2862⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4098,Z995,Z995⟩,Z1621,Z2401⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,(R u71 Z1148 71),(R (R Z1796 u107 107) u115 115),(R u51 Z2648 51)⟩,⟨⟨(R u6 Z650 6),Z3940,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u123 (R u91 Z1358 91) 123),(R u7 Z1967 7),Z2776⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2181,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2907,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,(R Z4103 u107 107),Z1002,Z1002⟩,Z1634,Z2412⟩,⟨⟨Z478,Z3703,Z478,Z478⟩,(R u71 Z1156 71),Z1803,(R u51 Z2653 51)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3945,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1976 7),Z2781⟩⟩,⟨⟨⟨Z35,(R u110 Z3200 110),Z35,Z35⟩,⟨Z872,Z4036,Z872,Z872⟩,Z1523,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,(R Z1661 u161 161),(R u110 Z2475 110)⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,Z1193,Z1849,Z2685⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1404 91),Z2016,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3313 u124 124) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z905 51),Z4054,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1550,(R u110 Z2365 110)⟩,⟨⟨(R u1 Z385 1),Z3559,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),(R Z4139 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2551⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,(R u57 Z1235 57),Z1889,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z745,Z3981,Z745,Z745⟩,Z1442,Z2049,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3373,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z4086,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1595,Z2387⟩,⟨⟨Z446,Z3633,Z446,Z446⟩,⟨(R u7 Z1122 7),(R Z4162 u124 124),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3929,Z619,Z619⟩,Z1309,(R u110 (R u70 Z1940 70) 110),Z2759⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,Z1482,Z2117,(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,(R Z4022 u107 107),Z845,Z845⟩,Z1509,Z2262⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1638,Z2444⟩,⟨⟨(R Z500 u27 27),Z3756,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1170,(R (R Z1823 u44 44) u164 164),(R u51 Z2657 51)⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1388,(R u71 Z1991 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4040,Z878,Z878⟩,Z1529,(R u110 Z2306 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4125 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3896,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1200,Z1860,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u71 Z717 71),Z3969,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,Z2023,Z2808⟩⟩,⟨⟨⟨Z162,Z3319,Z162,Z162⟩,⟨(R u91 Z926 91),Z4059,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1561 91),(R u110 Z2369 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3585,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),(R Z4144 u124 124),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z593,Z3915,Z593,Z593⟩,Z1272,(R Z1900 u69 69),Z2742⟩,⟨⟨Z752,Z3987,Z752,Z752⟩,(R (R Z1453 u61 61) u157 157),Z2061,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4090,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),Z2392⟩,⟨⟨Z453,Z3644,Z453,Z453⟩,⟨(R u7 Z1129 7),(R (R Z4166 u124 124) u127 127),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u51 Z1752 51),(R u51 Z2613 51)⟩,⟨⟨(R Z628 u69 69),(R Z3933 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1947 70),Z2764⟩,⟨⟨Z787,Z4005,Z787,Z787⟩,Z1486,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4027,Z854,Z854⟩,Z1513,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u71 Z308 71),Z3469,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),(R Z4112 u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u91 Z512 91),Z3811,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1178,Z1828,Z2661⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,(R u71 Z1999 71),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,(R Z4045 u124 124),Z886,Z886⟩,Z1533,(R u110 Z2356 110)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u6 Z1063 6),(R Z4130 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z560,Z3901,Z560,Z560⟩,Z1210,(R Z1875 u5 5),Z2700⟩,⟨⟨(R u71 Z726 71),(R Z3973 u124 124),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u124 124),Z2034,(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z188,Z3323,Z188,Z188⟩,⟨Z952,Z4077,Z952,Z952⟩,(R u91 Z1566 91),(R u110 Z2377 110)⟩,⟨⟨Z428,Z3603,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4149,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),(R Z3919 u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,(R u6 Z1912 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z761,Z3991,Z761,Z761⟩,Z1462,(R u57 Z2072 57),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z989,Z4094,Z989,Z989⟩,Z1617,Z2396⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,(R u71 Z1142 71),(R u51 Z1763 51),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),(R Z3937 u127 127),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1354 91),Z1958,Z2768⟩,⟨⟨(R u1 Z798 1),(R Z4009 u124 124),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u110 Z2156 110),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,(R Z4031 u127 127),Z863,Z863⟩,Z1518,Z2287⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,(R u1 Z1655 1),(R u110 Z2464 110)⟩,⟨⟨Z529,Z3818,Z529,Z529⟩,Z1187,Z1841,Z2665⟩,⟨⟨(R u7 Z697 7),(R Z3959 u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1396 u27 27),(R u71 Z2004 71),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z4050,Z895,Z895⟩,Z1538,(R u110 Z2360 110)⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R u57 Z2506 57)⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,(R u57 Z1223 57),Z1881,Z2707⟩,⟨⟨(R u71 Z732 71),(R Z3977 u127 127),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,Z2042,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3351,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z4081,Z959,Z959⟩,Z1587,Z2383⟩,⟨⟨Z437,Z3610,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z612,Z3923,Z612,Z612⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1924 6),Z2755⟩,⟨⟨Z771,(R Z3995 u107 107),Z771,Z771⟩,(R Z1478 u125 125),(R u57 Z2080 57),Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,(R Z4099 u124 124),Z998,Z998⟩,Z1622,Z2404⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,(R u71 Z1150 71),(R (R Z1797 u107 107) u115 115),(R u51 Z2649 51)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3941,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R u91 Z1365 91),(R u7 Z1968 7),Z2777⟩,⟨⟨(R u1 Z806 1),(R Z4013 u127 127),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2183,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z293 7),Z3424,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z4104,Z1003,Z1003⟩,Z1635,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,Z1158,Z1806,(R u51 Z2654 51)⟩,⟨⟨(R u70 Z670 70),Z3946,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u7 Z1977 7),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u110 Z3204 110),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z4037,Z873,Z873⟩,Z1525,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,(R Z4122 u127 127),Z1045,Z1045⟩,(R u65 Z1670 65),(R u110 Z2476 110)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3866,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1194,Z1850,Z2686⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1406 91),Z2017,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3315 u124 124) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z911 51),Z4055,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1555 u27 27),(R u110 Z2366 110)⟩,⟨⟨(R u65 Z396 65),Z3560,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4140,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2553⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,(R Z1237 u27 27),Z1890,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z746,Z3982,Z746,Z746⟩,(R (R Z1450 u61 61) u157 157),Z2051,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3375,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),(R Z4087 u124 124),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1601,Z2388⟩,⟨⟨Z448,Z3635,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,(R u51 Z2600 51)⟩,⟨⟨Z622,Z3930,Z622,Z622⟩,Z1312,(R u70 Z1941 70),Z2760⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,Z1483,Z2126,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z4023,Z847,Z847⟩,Z1510,Z2264⟩,⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4109,Z1019,Z1019⟩,Z1639,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,Z1172,(R (R Z1824 u44 44) u164 164),Z2658⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3952,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1389,(R u71 Z1993 71),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4041,Z880,Z880⟩,Z1530,(R u110 Z2311 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4127 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨Z554,Z3897,Z554,Z554⟩,Z1202,Z1866,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,Z2025,Z2809⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨(R u91 Z929 91),(R Z4060 u124 124),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1562,(R u110 Z2371 110)⟩,⟨⟨Z421,Z3586,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z596,Z3916,Z596,Z596⟩,Z1274,(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z755,Z3988,Z755,Z755⟩,(R (R Z1454 u61 61) u157 157),Z2063,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z4091,Z980,Z980⟩,(R (R Z1613 u64 64) u160 160),Z2393⟩,⟨⟨Z454,Z3645,Z454,Z454⟩,⟨(R u7 Z1130 7),(R Z4167 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u51 Z1754 51),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z633,(R Z3934 u124 124),Z633,Z633⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1949 70) 110),Z2765⟩,⟨⟨Z789,Z4006,Z789,Z789⟩,Z1487,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4028,Z856,Z856⟩,Z1514,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),(R Z4113 u107 107),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R Z522 u107 107),Z3813,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1181,Z1833,Z2662⟩,⟨⟨(R u7 Z691 7),Z3956,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1393,(R u71 Z2000 71),Z2791⟩⟩,⟨⟨⟨Z88,(R (R (R Z3237 u59 59) u61 61) u191 191),Z88,Z88⟩,⟨Z889,Z4046,Z889,Z889⟩,Z1534,(R u110 Z2357 110)⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R (R Z4131 u107 107) u127 127),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z566,Z3902,Z566,Z566⟩,Z1212,(R Z1876 u5 5),Z2703⟩,⟨⟨(R u71 Z727 71),(R Z3974 u124 124),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2035,(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z189,Z3325,Z189,Z189⟩,⟨Z953,Z4078,Z953,Z953⟩,(R u91 Z1571 91),(R u110 Z2380 110)⟩,⟨⟨Z431,Z3606,Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z4150 u124 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2579⟩,⟨⟨(R Z605 u5 5),(R Z3920 u107 107),(R Z605 u5 5),(R Z605 u5 5)⟩,Z1281,(R u6 Z1915 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z763,Z3992,Z763,Z763⟩,Z1468,(R u57 Z2074 57),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z4095,Z990,Z990⟩,Z1618,Z2398⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,(R u71 Z1144 71),Z1768,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),(R Z3938 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 (R u91 Z1355 91) 123),(R u7 Z1962 7),Z2770⟩,⟨⟨(R u1 Z800 1),(R Z4010 u124 124),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u110 Z2161 110),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4032,Z866,Z866⟩,Z1519,Z2289⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4118,Z1035,Z1035⟩,(R u1 Z1656 1),(R u110 Z2465 110)⟩,⟨⟨Z530,Z3823,Z530,Z530⟩,Z1189,Z1846,Z2666⟩,⟨⟨(R u7 Z700 7),(R Z3960 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1400 u27 27),Z2005,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4051,Z896,Z896⟩,Z1543,(R u110 Z2361 110)⟩,⟨⟨(R u1 Z379 1),Z3553,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2541⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,(R u57 Z1225 57),Z1883,Z2710⟩,⟨⟨Z735,(R Z3978 u127 127),Z735,Z735⟩,Z1434,Z2043,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3352,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4082,Z963,Z963⟩,Z1589,Z2384⟩,⟨⟨Z440,Z3611,Z440,Z440⟩,⟨(R u7 Z1116 7),(R Z4159 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z613,Z3924,Z613,Z613⟩,(R (R Z1293 u58 58) u154 154),(R (R Z1926 u46 46) u166 166),Z2756⟩,⟨⟨Z772,(R Z3996 u107 107),Z772,Z772⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2081 57),Z2869⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4100,Z999,Z999⟩,Z1627,Z2406⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,(R u71 Z1152 71),(R (R Z1798 u107 107) u115 115),(R u51 Z2650 51)⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u123 (R u91 Z1366 91) 123),(R u7 Z1971 7),Z2778⟩,⟨⟨(R u1 Z808 1),(R Z4014 u127 127),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2188,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4020,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4105,Z1004,Z1004⟩,Z1636,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z487,Z3752,Z487,Z487⟩,Z1163,Z1812,(R u51 Z2655 51)⟩,⟨⟨(R u70 Z673 70),Z3947,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R u7 Z1978 7),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,(R Z4038 u107 107),Z875,Z875⟩,Z1526,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4123 u107 107),Z1048,Z1048⟩,(R u65 Z1673 65),(R u110 Z2477 110)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3868,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1196,Z1851,Z2689⟩,⟨⟨(R Z709 u143 143),Z3965,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u91 Z1407 91),Z2019,Z2806⟩⟩,⟨⟨⟨Z141,Z3317,Z141,Z141⟩,⟨(R Z919 u27 27),Z4056,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1557 u27 27),(R u110 Z2367 110)⟩,⟨⟨(R u65 Z399 65),Z3581,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2554⟩,⟨⟨Z583,Z3913,Z583,Z583⟩,Z1269,Z1892,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z749,Z3983,Z749,Z749⟩,(R (R Z1451 u61 61) u157 157),Z2054,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3376,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z4088,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2389⟩,⟨⟨Z450,Z3641,Z450,Z450⟩,⟨(R u7 Z1126 7),(R Z4164 u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u51 Z1749 51),(R u51 Z2606 51)⟩,⟨⟨Z625,Z3931,Z625,Z625⟩,(R Z1316 u89 89),(R u70 Z1944 70),Z2761⟩,⟨⟨Z784,Z4001,Z784,Z784⟩,Z1484,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z4024,Z849,Z849⟩,Z1511,Z2267⟩,⟨⟨(R u71 Z302 71),Z3445,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,(R Z4110 u124 124),Z1022,Z1022⟩,Z1640,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u91 Z503 91),Z3797,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1174,(R (R Z1825 u44 44) u164 164),Z2659⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3953,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1390,(R u71 Z1994 71),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z4043,Z882,Z882⟩,Z1531,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,(R Z4128 u107 107),Z1057,Z1057⟩,Z1695,(R u57 Z2496 57)⟩,⟨⟨Z557,Z3899,Z557,Z557⟩,Z1204,Z1869,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,Z2028,Z2810⟩⟩,⟨⟨⟨Z164,Z3321,Z164,Z164⟩,⟨(R Z947 u115 115),Z4061,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1563,(R u110 Z2372 110)⟩,⟨⟨Z424,Z3598,Z424,Z424⟩,⟨(R u70 Z1099 70),(R Z4146 u127 127),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z599,Z3917,Z599,Z599⟩,Z1275,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z758,Z3989,Z758,Z758⟩,Z1456,(R u57 Z2067 57),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,(R Z4092 u107 107),Z981,Z981⟩,Z1614,Z2394⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,(R Z1132 u151 151),Z1757,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1950 70),Z2766⟩,⟨⟨Z792,Z4007,Z792,Z792⟩,Z1488,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,(R Z4029 u124 124),Z858,Z858⟩,Z1516,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1029 u5 5),Z4114,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u1 Z1650 1),(R u110 Z2462 110)⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,Z1184,Z1837,Z2663⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u71 Z2002 71),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,(R Z4047 u127 127),Z892,Z892⟩,Z1536,(R u110 Z2358 110)⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4132,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z569,Z3903,Z569,Z569⟩,Z1213,(R Z1878 u5 5),Z2704⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1429,Z2038,Z2814⟩⟩,⟨⟨⟨Z190,Z3327,Z190,Z190⟩,⟨Z954,Z4079,Z954,Z954⟩,(R u91 Z1572 91),(R u110 Z2381 110)⟩,⟨⟨Z433,Z3608,Z433,Z433⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,Z1733,Z2580⟩,⟨⟨Z607,Z3921,Z607,Z607⟩,Z1286,(R u6 Z1918 6),Z2753⟩,⟨⟨Z766,Z3993,Z766,Z766⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2076 57),Z2859⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4097,Z992,Z992⟩,Z1620,Z2399⟩,⟨⟨Z466,Z3668,Z466,Z466⟩,(R u71 Z1146 71),Z1773,Z2647⟩,⟨⟨(R u6 Z647 6),Z3939,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u123 (R u91 Z1357 91) 123),(R u7 Z1965 7),Z2771⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R (R Z2167 u105 105) u122 122),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4034,Z868,Z868⟩,Z1520,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4119,Z1037,Z1037⟩,(R u1 Z1658 1),(R u110 Z2473 110)⟩,⟨⟨Z532,Z3824,Z532,Z532⟩,Z1190,Z1847,Z2667⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1402 91),Z2011,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3311 u124 124) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4052,Z898,Z898⟩,Z1544,(R u110 Z2362 110)⟩,⟨⟨(R u1 Z382 1),Z3555,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),(R Z4137 u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2547⟩,⟨⟨Z577,Z3907,Z577,Z577⟩,(R u57 Z1226 57),Z1884,Z2712⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,Z1439,Z2045,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3353,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z964,Z4083,Z964,Z964⟩,Z1590,Z2385⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3925,Z616,Z616⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),Z2757⟩,⟨⟨Z775,Z3997,Z775,Z775⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2083 57),Z2871⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,(R Z4101 u127 127),Z1000,Z1000⟩,Z1629,Z2408⟩,⟨⟨Z473,Z3691,Z473,Z473⟩,(R u71 Z1153 71),Z1799,(R u51 Z2651 51)⟩,⟨⟨(R u70 Z664 70),Z3943,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 (R u91 Z1367 91) 123),(R u7 Z1973 7),Z2779⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464015 ok2464015)
