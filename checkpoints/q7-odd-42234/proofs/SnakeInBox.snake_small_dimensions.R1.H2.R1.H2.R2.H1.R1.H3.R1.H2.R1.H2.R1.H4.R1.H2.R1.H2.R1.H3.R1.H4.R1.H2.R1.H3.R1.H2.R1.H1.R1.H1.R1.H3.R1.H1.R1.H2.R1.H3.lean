import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2477710 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 8855234388183685070992) (lf 15906480331) (lf 140203907735759)) (node (node (lf 1220629) (lf 12886089792) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 990910679573217476) (lf 16846119099)) (node (node (lf 87421711769747) (lf 126456051843126) (lf 87421711769747) (lf 87421711769747)) (lf 7084401006900703232156) (lf 6241820701) (lf 3514795)) (node (lf 87045020344130017658339344) (lf 13624713411) (lf 127008761233574) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103916265447603) (lf 14027448523) (lf 132507192107185)) (node (node (lf 117110136316053) (lf 16912621692) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 1777753) (lf 141304224522429)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 106115691372719) (lf 1135028616763637916) (lf 3178773)) (node (lf 100617059377319) (lf 125907840311491) (lf 8121000009) (lf 3375445))) (node (node (node (lf 918828892453732484) (lf 16107217008) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396180759832100919) (lf 7583965257) (lf 2056371)) (node (node (lf 12282175639) (lf 139648178307096) (lf 12282175639) (lf 12282175639)) (lf 138001528627387) (lf 1794139) (lf 141304358985951)) (node (node (lf 14832607389) (lf 119860995244116) (lf 14832607389) (lf 14832607389)) (lf 9371810785588483047582) (lf 17114587343) (lf 3178785)) (node (lf 6789194545579406164104) (lf 5436416071) (lf 8389501005) (lf 3440993))) (node (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 855784546461073558) (lf 14698569923) (lf 17181909176)) (node (node (lf 119307280507017) (lf 105565196386356) (lf 119307280507017) (lf 119307280507017)) (lf 106115557187765) (lf 9224371956933029675162) (lf 141304358969537)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 106115691389105) (lf 130307497681061) (lf 3424567)) (node (lf 12819226791) (lf 119860459299010) (lf 1135037413527748780) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 14832738501) (lf 1144046262788341966)) (node (node (lf 46732801187861) (lf 14228267092) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023577) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 68725718556701) (lf 3178765)) (node (lf 725166411895472272) (lf 15235342531) (lf 8121016421) (lf 3342663))) (node (node (node (lf 630801) (lf 1187973) (lf 630801) (lf 630801)) (lf 99517816152213) (lf 13893198023) (lf 1153054011731837136)) (node (node (lf 7822230218758660702340) (lf 98966247473176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280873) (lf 66526426865737) (lf 1153060609606779068)) (node (node (lf 6241361941) (lf 131954281152576) (lf 6241361941) (lf 6241361941)) (lf 140200686117023) (lf 8523604059) (lf 3227927)) (node (lf 819750800968704134) (lf 1026932878448541828) (lf 8121098281) (lf 3539285))) (node (node (node (lf 148439304486928) (lf 1105937) (lf 148439304486928) (lf 148439304486928)) (lf 1396180759832092694) (lf 131955422773392) (lf 137454121795762)) (node (node (lf 12282224791) (lf 105564391079976) (lf 12282224791) (lf 12282224791)) (lf 1126004373065261234) (lf 52232909905995) (lf 140204578824415)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 35738356260897) (lf 1585318752055656528) (lf 3506473)) (node (lf 828759099802173576) (lf 5973352521) (lf 13429788193594314358860) (lf 3424613))) (node (node (node (lf 1187977) (lf 17046757502) (lf 1187977) (lf 1187977)) (lf 31339772813337) (lf 51132995624981) (lf 2056315)) (node (node (lf 119307280490633) (lf 125356405981236) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665325) (lf 1810525) (lf 141304224686273)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 141300197744801) (lf 129757741858980) (lf 3162431)) (node (lf 1450033) (lf 6241755211) (lf 8523751535) (lf 3482023)))) (node (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (lf 837769598330101906) (lf 1695823) (lf 1144045712428351662)) (node (node (lf 86321931657363) (lf 15302008932) (lf 86321931657363) (lf 86321931657363)) (lf 101717107974297) (lf 14967054487) (lf 1711436585126035516)) (node (node (lf 120409073868947) (lf 14631256154) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 121510733455517) (lf 3293453)) (node (lf 99517413531813) (lf 1613893) (lf 7584145481) (lf 3440973))) (node (node (node (lf 1417361) (lf 12214902838) (lf 1417361) (lf 1417361)) (lf 103915996881045) (lf 16040714439) (lf 1153054011731607728)) (node (node (lf 30238650343447) (lf 10201137176) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 5973286937) (lf 69826438225983)) (node (node (lf 10537361557) (lf 14227767368) (lf 10537361557) (lf 10537361557)) (lf 140200551866543) (lf 69825364451407) (lf 3424537)) (node (lf 1384489) (lf 179225630408775) (lf 7449976907) (lf 3490139))) (node (node (node (lf 1302663) (lf 12080701492) (lf 1302663) (lf 1302663)) (lf 101717107859607) (lf 185823505580115) (lf 8523800679)) (node (node (lf 48930482233367) (lf 125355600674856) (lf 48930482233367) (lf 48930482233367)) (lf 1126004372998078618) (lf 104576584816600607743361050) (lf 1153061709118554302)) (node (node (lf 6375596059) (lf 126458467762266) (lf 6375596059) (lf 6375596059)) (lf 11806208975238779568160) (lf 1585317652275527712) (lf 3375413)) (node (lf 15906250925) (lf 6107553867) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 10134659219) (lf 11275477032) (lf 10134659219) (lf 10134659219)) (lf 66524816023607) (lf 12544200348022960848916) (lf 1040507)) (node (node (lf 7969714099905612644488) (lf 138550545711156) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 6241869853) (lf 1157564759124345024)) (node (node (lf 1318945) (lf 139654083887216) (lf 1318945) (lf 1318945)) (lf 141300197728417) (lf 1892455) (lf 3375425)) (node (lf 106114751783081) (lf 7315529805) (lf 8523735143) (lf 3506547)))) (node (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 1387141674337476628) (lf 5302214727) (lf 7583965233)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184567) (lf 122060287918230) (lf 139105067180253)) (node (node (lf 981886983952621714) (lf 16644522104) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405495) (lf 139103053717661) (lf 3244303)) (node (lf 810742502202318980) (lf 55531042086981) (lf 6912811049) (lf 3342673))) (node (node (node (lf 1679493) (lf 14228168788) (lf 1679493) (lf 1679493)) (lf 828761849185206420) (lf 5436465225) (lf 1007699)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 9150449853405433594008) (lf 14564368537) (lf 14093884496544365527102)) (node (node (lf 12684894365) (lf 16107044936) (lf 12684894365) (lf 12684894365)) (lf 7084410014100092207262) (lf 17114587355) (lf 3195163)) (node (lf 92919941079177) (lf 15503843527) (lf 8389533805) (lf 3277151))) (node (node (node (lf 1695903) (lf 1105992) (lf 1695903) (lf 1695903)) (lf 855785096552530086) (lf 14295916691) (lf 8120901689)) (node (node (lf 84628054252200188107210760) (lf 138549740404776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311901) (lf 121510733439131) (lf 141304359002361)) (node (node (lf 86441664369572614550798358) (lf 139652607492186) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691421881) (lf 126459139875010) (lf 3506485)) (node (lf 1062952877965025444) (lf 120410282221763) (lf 1135039063399366860) (lf 3391851))) (node (node (node (lf 12013723795) (lf 12215001142) (lf 12013723795) (lf 12013723795)) (lf 35737953542185) (lf 121510599237829) (lf 16980599003)) (node (node (lf 7969822190145161560200) (lf 12214403126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472877) (lf 68725718605901) (lf 3350935)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 127008828350631) (lf 3522881)) (node (lf 132503030833321) (lf 100344827939109294114947140) (lf 13503584177088541540430) (lf 3408249))))) (node (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 8855301943827497320592) (lf 14027432133) (lf 140203907735727)) (node (node (lf 29139004497941) (lf 589841) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 990910679573217428) (lf 1144052860663316666)) (node (node (lf 120407194837147) (lf 131953610063926) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 8389369933) (lf 3547567)) (node (lf 106113677910173) (lf 14161584323) (lf 130857387475110) (lf 3342661))) (node (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (lf 101716973740197) (lf 14027448519) (lf 141303419363505)) (node (node (lf 117110136348821) (lf 17046683665) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703129) (lf 5973385289) (lf 139104127525053)) (node (node (lf 4093911069) (lf 119859653066816) (lf 4093911069) (lf 4093911069)) (lf 106115691372703) (lf 1135028616360984732) (lf 3227925)) (node (lf 127005338443943) (lf 125908377182403) (lf 8120999977) (lf 3391829))) (node (node (node (lf 253969) (lf 16644087928) (lf 253969) (lf 253969)) (lf 11437512784544570728470) (lf 101553901283135817486237712) (lf 1859795)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (lf 103916399648923) (lf 52233044189267) (lf 141304358887647)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9371806279240076607646) (lf 17114587295) (lf 3277089)) (node (lf 828759099802173604) (lf 5973286983) (lf 68727060930661) (lf 3490145))) (node (node (node (lf 270353) (lf 16107233392) (lf 270353) (lf 270353)) (lf 1515577) (lf 14698569875) (lf 140754200232120)) (node (node (lf 119309428007063) (lf 12080185396) (lf 119309428007063) (lf 119309428007063)) (lf 106115557187757) (lf 9224371956933029609626) (lf 141304358904001)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 106115691389089) (lf 125909316706469) (lf 3522871)) (node (lf 16040452263) (lf 119860593516738) (lf 9298240007367613317292) (lf 3375473)))) (node (node (node (node (lf 106662426886276) (lf 3391869) (lf 106662426886276) (lf 106662426886276)) (lf 12550856883) (lf 15906480325) (lf 1144046262788341934)) (node (node (lf 1243022086335823893) (lf 14630469649) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 66524279021593) (lf 14564352199) (lf 1711436586065690684)) (node (node (lf 102815008776339) (lf 12886425664) (lf 102815008776339) (lf 102815008776339)) (lf 35738356211743) (lf 105181121517887267174711324) (lf 3195149)) (node (lf 864779649745649808) (lf 14161633475) (lf 6913040457) (lf 3162443))) (node (node (node (lf 630813) (lf 10201636888) (lf 630813) (lf 630813)) (lf 103916265447589) (lf 14966972619) (lf 1153054011731837104)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 48933972287513) (lf 1139548160517701820)) (node (node (lf 6241624093) (lf 136352327729216) (lf 6241624093) (lf 6241624093)) (lf 105015911309487) (lf 6376087583) (lf 3277079)) (node (lf 1035923583082487942) (lf 1026937276495052932) (lf 7583899689) (lf 3359067))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 105015777091763) (lf 131955422757008) (lf 8523817079)) (node (node (lf 6715326495144419672198) (lf 11274879016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 104576584825608357357961290) (lf 140204578693311)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 35738356228129) (lf 1585318752055656480) (lf 3178801)) (node (lf 828759099802157192) (lf 5436416009) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 66524279136309) (lf 12544200349672429731908) (lf 8523849851)) (node (node (lf 119309428007061) (lf 126455917625396) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665309) (lf 6241869909) (lf 141303956250817)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 106115557171377) (lf 125909249589412) (lf 3277119)) (node (lf 62126769446953) (lf 7315497035) (lf 7584211023) (lf 3359091)))) (node (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (lf 1482805) (lf 5436465227) (lf 1974385)) (node (node (lf 99516071190675) (lf 15435874321) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297269) (lf 14564253847) (lf 141304224768237)) (node (node (lf 837756402579759250) (lf 15302344804) (lf 837756402579759250) (lf 837756402579759250)) (lf 1432179870104207390) (lf 139103053766861) (lf 3326221)) (node (lf 125905692598437) (lf 46734412161093) (lf 7584145449) (lf 3457357))) (node (node (node (lf 1679505) (lf 1523845) (lf 1679505) (lf 1679505)) (lf 6936804533563976614036) (lf 16040845519) (lf 1153054011597390000)) (node (node (lf 152834129723415) (lf 116558433779736) (lf 152834129723415) (lf 152834129723415)) (lf 136901614182553) (lf 8120901657) (lf 14093884496544902529118)) (node (node (lf 12684861595) (lf 14630469704) (lf 12684861595) (lf 12684861595)) (lf 140200551866527) (lf 69825364451359) (lf 3490073)) (node (lf 1333096279248805896) (lf 13893165251) (lf 1630370142700273738) (lf 3539291))) (node (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 105015642841255) (lf 1745107) (lf 8523800631)) (node (node (lf 31338296188949) (lf 126455112319016) (lf 31338296188949) (lf 31338296188949)) (lf 1548349) (lf 104576584825607806998102042) (lf 1153061709118423230)) (node (node (lf 4228112407) (lf 131956025983066) (lf 4228112407) (lf 4228112407)) (lf 11806208975238779502624) (lf 15504023779) (lf 3391797)) (node (lf 12684992677) (lf 1486237360290627659) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 10403094675) (lf 12080021521) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 12544200349672429617172) (lf 8523833435)) (node (node (lf 7969822190145161576596) (lf 139650057355316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557138605) (lf 51133398294605) (lf 1157564758855909568)) (node (node (lf 35736342749209) (lf 138555109113976) (lf 35736342749209) (lf 35736342749209)) (lf 7121298999747529801888) (lf 1612353545167495238) (lf 3408193)) (node (lf 132503030849705) (lf 6241755205) (lf 7449927759) (lf 3539315)))) (node (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 169328549208084) (lf 6375989323) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 101717107875993) (lf 118761350283414) (lf 139105067049149)) (node (node (lf 1286173) (lf 16912957564) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 1135028616763703500) (lf 3260687)) (node (lf 1026915284316102788) (lf 1459212463857270853) (lf 8121098341) (lf 3162451))) (node (node (node (lf 1417373) (lf 14630821978) (lf 1417373) (lf 1417373)) (lf 846776247694688404) (lf 7583965263) (lf 203417839386706)) (node (node (lf 10268893331) (lf 131951596797976) (lf 10268893331) (lf 10268893331)) (lf 9150449853405433495704) (lf 16711884953) (lf 14093884494345342271550)) (node (node (lf 14832378013) (lf 16643981384) (lf 14832378013) (lf 14832378013)) (lf 9371810785588751548590) (lf 14967070879) (lf 3277083)) (node (lf 101716705222823) (lf 1035941177349128326) (lf 7584194637) (lf 3318163))) (node (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 855785096552530070) (lf 1794259) (lf 1693419988264353848)) (node (node (lf 84628054252200188107194376) (lf 139649252048936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570810909) (lf 121510733373595) (lf 141304359002353)) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (lf 106115691421873) (lf 1876069) (lf 3522869)) (node (lf 11879702695) (lf 120410416439491) (lf 1135039063399366828) (lf 3457387))) (node (node (node (lf 12013756563) (lf 1523729) (lf 12013756563) (lf 12013756563)) (lf 35737953542169) (lf 121510599237781) (lf 16980598971)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 139101174472861) (lf 68725718605853) (lf 3416479)) (node (lf 2214830105) (lf 9445602264933327044768) (lf 131407143297191) (lf 3547567)) (node (lf 132504104607917) (lf 14027432139) (lf 140203907735783) (lf 3424633))))) (node (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 12282405043) (lf 14832771277) (lf 140203773452495)) (node (node (lf 46731190542357) (lf 1187912) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 972894631594852500) (lf 2072701)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 8389369885) (lf 3383707)) (node (lf 106113677910169) (lf 15235326147) (lf 1071983720075411622) (lf 3162439))) (node (node (node (lf 756683911430455428) (lf 1106053) (lf 756683911430455428) (lf 756683911430455428)) (lf 101716973740181) (lf 14966989007) (lf 141303419347121)) (node (node (lf 6641530511650192507012) (lf 17046839422) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 8120901717) (lf 1153060609606910172)) (node (node (lf 6241394717) (lf 125357211287616) (lf 6241394717) (lf 6241394717)) (lf 140200686117047) (lf 1826911) (lf 3277077)) (node (lf 127005875314855) (lf 125908377247941) (lf 6778593321) (lf 3424597))) (node (node (node (lf 647185) (lf 16912523388) (lf 647185) (lf 647185)) (lf 1396180759429439510) (lf 132505178595533) (lf 1859763)) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (lf 105015911276699) (lf 52233044189259) (lf 141304358887615)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 1144036915530023070) (lf 3408169)) (node (lf 792726454291169416) (lf 5436416069) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 401425) (lf 16644104312) (lf 401425) (lf 401425)) (lf 35737953558581) (lf 1744981) (lf 16711876792)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (lf 106115557187741) (lf 9224362949183415074970) (lf 141304224751857)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 141300197744825) (lf 130307497435301) (lf 3178813)) (node (lf 16040583343) (lf 1679437) (lf 1957999) (lf 3408241)))) (node (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (lf 12282388627) (lf 15906611405) (lf 1080995317645164718)) (node (node (lf 1243039678521868309) (lf 14630920282) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106115288719541) (lf 14564352151) (lf 1711436586065559612)) (node (node (lf 120407194820755) (lf 1523784) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956087) (lf 121510733455565) (lf 3244301)) (node (lf 864779649745617040) (lf 15235375299) (lf 6913040425) (lf 3195211))) (node (node (node (lf 147339658625040) (lf 11275378728) (lf 147339658625040) (lf 147339658625040)) (lf 103916265447573) (lf 16040714443) (lf 1085498367919390896)) (node (node (lf 7822230220957885309060) (lf 12483493912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288604825) (lf 66526426865689) (lf 1153060608667254972)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911309471) (lf 8523604047) (lf 3375385)) (node (lf 1035927981128999046) (lf 8412670172895966150788) (lf 8120770601) (lf 3391835))) (node (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 105015777091751) (lf 1728595) (lf 8121147495)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 1126004373065261210) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (lf 35738221944865) (lf 1585318752055590944) (lf 3211569)) (node (lf 11879686309) (lf 1663051) (lf 132507057823949) (lf 3506533))) (node (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 35737953558569) (lf 12544200349672429731860) (lf 1024123)) (node (node (lf 119307817394313) (lf 131953475846196) (lf 119307817394313) (lf 119307817394313)) (lf 139100906021045) (lf 6241869901) (lf 1157564759124410608)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 141300197728441) (lf 1062975421309026468) (lf 3309887)) (node (lf 1369129474381381648) (lf 5436448837) (lf 69826572574823) (lf 3391859)))) (node (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 1387141674337476628) (lf 6376005711) (lf 7584210993)) (node (node (lf 117108257235091) (lf 15436226662) (lf 117108257235091) (lf 117108257235091)) (lf 106115288719529) (lf 14966907031) (lf 141304224768221)) (node (node (lf 981871590655615122) (lf 15436562534) (lf 981871590655615122) (lf 981871590655615122)) (lf 1432213955031851038) (lf 139103053766813) (lf 3162383)) (node (lf 125906229469349) (lf 55530505183301) (lf 8121016393) (lf 3178833))) (node (node (node (lf 1286277) (lf 12885991488) (lf 1286277) (lf 1286277)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 1007735)) (node (node (lf 152835740336151) (lf 119856968712216) (lf 152835740336151) (lf 152835740336151)) (lf 7084382990303170461848) (lf 66526426767385) (lf 14093884496544902529086)) (node (node (lf 14832345243) (lf 15301640264) (lf 14832345243) (lf 14832345243)) (lf 140200551833775) (lf 12913288357382577569822) (lf 3522841)) (node (lf 97318121824421) (lf 127007486173379) (lf 1941613) (lf 3178845))) (node (node (node (lf 1695879) (lf 1523847) (lf 1695879) (lf 1695879)) (lf 105015642841239) (lf 14698586323) (lf 7986798647)) (node (node (lf 84628054252200188107210772) (lf 131952670539816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977629) (lf 138003676373211) (lf 1153061708313116862)) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (lf 11806208975238511067168) (lf 15369789635) (lf 3424565)) (node (lf 15906218149) (lf 113813212455107) (lf 139104127590605) (lf 3228009))) (node (node (node (lf 12013707411) (lf 12080783412) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 119311307530437) (lf 1007707)) (node (node (lf 7969822186296669536392) (lf 12483739702) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557138589) (lf 68725718605909) (lf 1157563659344281792)) (node (node (lf 2214846489) (lf 139654620758136) (lf 2214846489) (lf 2214846489)) (lf 9445602264933595545776) (lf 131407143526599) (lf 3440961)) (node (lf 132504104607919) (lf 7315497029) (lf 8523735119) (lf 3252619)))) (node (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 169328817643540) (lf 7449731147) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297257) (lf 122060287819926) (lf 141304224653533)) (node (node (lf 1946378261) (lf 17047175294) (lf 1946378261) (lf 1946378261)) (lf 106115691405471) (lf 995415378645057692) (lf 3293455)) (node (lf 1026919682362613892) (lf 1459221259950293061) (lf 7584129097) (lf 3227987))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 846777897163456660) (lf 5436448841) (lf 2056419)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405299277976) (lf 136903762026649) (lf 115457101795695841518534718)) (node (node (lf 12684861589) (lf 16912449608) (lf 12684861589) (lf 12684861589)) (lf 9371810785588751548574) (lf 140202699612367) (lf 3522845)) (node (lf 101716705222821) (lf 44535120453701) (lf 8389501029) (lf 3375457))) (node (node (node (lf 927837191354318982) (lf 14630838362) (lf 927837191354318982) (lf 927837191354318982)) (lf 828762948696850582) (lf 1728707) (lf 141303956054201)) (node (node (lf 88520954929301) (lf 100067638165556) (lf 88520954929301) (lf 88520954929301)) (lf 1423172670715232284) (lf 9224371956933029675210) (lf 141304359002305)) (node (node (lf 10805829783) (lf 131956697071716) (lf 10805829783) (lf 10805829783)) (lf 106115691421857) (lf 195720318328900) (lf 3359031)) (node (lf 12819243183) (lf 113263389532354) (lf 1080994217999302828) (lf 3342701))) (node (node (node (lf 14161240211) (lf 1523857) (lf 14161240211) (lf 14161240211)) (lf 66524816023605) (lf 119311307415701) (lf 17114816731)) (node (node (lf 50029859676187) (lf 119858981978166) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971885) (lf 6241820749) (lf 3449251)) (node (lf 4362346525) (lf 9445602263833815416992) (lf 130857387704518) (lf 3178821)) (node (lf 132504104607913) (lf 13758980293) (lf 132507192058063) (lf 3449251))))) (node (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 15906513101) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 14227767313) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023593) (lf 990909030104334484) (lf 68726792364093)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808193998979228) (lf 68725718556749) (lf 3227913)) (node (lf 106113677893785) (lf 13624729795) (lf 7584145509) (lf 3227975))) (node (node (node (lf 237585) (lf 1089553) (lf 237585) (lf 237585)) (lf 103915996995749) (lf 16040730831) (lf 132507057660081)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 5973385241) (lf 1153060609606910140)) (node (node (lf 4093878293) (lf 126456722931776) (lf 4093878293) (lf 4093878293)) (lf 140200686117039) (lf 6376087631) (lf 3211543)) (node (lf 127005875364007) (lf 954875284410613892) (lf 8121098313) (lf 3490133))) (node (node (node (lf 647199) (lf 17046741118) (lf 647199) (lf 647199)) (lf 11437512784544570728470) (lf 114912791199888) (lf 1728691)) (node (node (lf 12282159251) (lf 12483625000) (lf 12282159251) (lf 12282159251)) (lf 855787295844221082) (lf 51133398278219) (lf 141304358756543)) (node (node (lf 2214846491) (lf 131955623329876) (lf 2214846491) (lf 2214846491)) (lf 35738356260913) (lf 6376104025) (lf 3424553)) (node (lf 828755251310133384) (lf 5973286981) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 31339772813353) (lf 51132995625029) (lf 140754200232120)) (node (node (lf 119307817394325) (lf 119858847760436) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472891) (lf 9224371956382669815962) (lf 141304224751809)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 141300197744817) (lf 129757741859012) (lf 3277117)) (node (lf 1071961176731410598) (lf 5167996997) (lf 7584211047) (lf 3457393)))) (node (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (lf 12550824083) (lf 8707854109071898132676) (lf 1144046262788145326)) (node (node (lf 1243039680132513813) (lf 15301640209) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 101717107974313) (lf 14967054535) (lf 14020088513050138345532)) (node (node (lf 120409073901723) (lf 14228602964) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956063) (lf 139103053766869) (lf 3260685)) (node (lf 864779649611399312) (lf 8338874188302428700867) (lf 8121098343) (lf 3342667))) (node (node (node (lf 1286289) (lf 12080685108) (lf 1286289) (lf 1286289)) (lf 101716973625493) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 8120901705) (lf 2089087)) (node (node (lf 10805813403) (lf 139650862661696) (lf 10805813403) (lf 10805813403)) (lf 140200551866551) (lf 8523603999) (lf 3408153)) (node (lf 1035927981531652230) (lf 1026937276964839556) (lf 13282196226605524254760) (lf 3440987))) (node (node (node (lf 1695889) (lf 11275395112) (lf 1695889) (lf 1695889)) (lf 105015777091735) (lf 6107603027) (lf 8121147447)) (node (node (lf 18143619768341) (lf 119858042454056) (lf 18143619768341) (lf 18143619768341)) (lf 1126003273486450842) (lf 104576584825608357357895706) (lf 1153061709118554334)) (node (node (lf 4228112411) (lf 125358956118106) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779568176) (lf 1585318751787155488) (lf 3309873)) (node (lf 12685025453) (lf 6107537483) (lf 132507057823917) (lf 3408231))) (node (node (node (lf 1712273) (lf 11274616849) (lf 1712273) (lf 1712273)) (lf 35737953558553) (lf 12544182333624451366932) (lf 8389615707)) (node (node (lf 6789122479188201341064) (lf 136351522422836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021037) (lf 8389369947) (lf 1157564759124410560)) (node (node (lf 8191210140627843104918) (lf 138554572243056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 129757741613220) (lf 3350935)) (node (lf 1369155862660448272) (lf 6241787981) (lf 69826572574799) (lf 3424627)))) (node (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 169328817668149) (lf 7449747535) (lf 62129856716849)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719513) (lf 122060287918278) (lf 141304224768189)) (node (node (lf 981886983952629915) (lf 16107651184) (lf 981886983952629915) (lf 981886983952629915)) (lf 1432213954964668446) (lf 139103053717709) (lf 3211535)) (node (lf 125906229502117) (lf 55531042054213) (lf 8121016361) (lf 3211601))) (node (node (node (lf 1417349) (lf 1089608) (lf 1417349) (lf 1417349)) (lf 846777897163571348) (lf 1712209) (lf 974931)) (node (node (lf 152835740385303) (lf 125354526933016) (lf 152835740385303) (lf 152835740385303)) (lf 9150449853405433594024) (lf 16711885013) (lf 14093884496544902398014)) (node (node (lf 10805813397) (lf 15435874376) (lf 10805813397) (lf 10805813397)) (lf 140200551833759) (lf 14967070927) (lf 3162395)) (node (lf 101716168335525) (lf 15503777987) (lf 7584194661) (lf 3277149))) (node (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 14295916739) (lf 2039929)) (node (node (lf 84628054252196339615170568) (lf 136350717116456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311925) (lf 122610379350171) (lf 1148555359906676926)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 11806208974138999439392) (lf 15504007363) (lf 3473717)) (node (lf 15906349229) (lf 120410416455883) (lf 139104127590573) (lf 3359083))) (node (node (node (lf 10403111059) (lf 12214255633) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 121510330785989) (lf 17114833147)) (node (node (lf 7969822190145161576584) (lf 105565330604086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472885) (lf 51133398294557) (lf 3219847)) (node (node (lf 4362346527) (lf 139654889193596) (lf 4362346527) (lf 4362346527)) (lf 9445602264933595545760) (lf 131407143526567) (lf 3506497)) (node (lf 106114751766697) (lf 7315628109) (lf 69826438291535) (lf 3375481)))) (node (node (node (node (lf 1188989886728896521) (lf 3473791) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1387141674337476628) (lf 7449862223) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 16912449553) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297241) (lf 122059885166742) (lf 141304224653501)) (node (node (lf 4093878299) (lf 12885491776) (lf 4093878299) (lf 4093878299)) (lf 140200686117051) (lf 1135028616763703452) (lf 3326223)) (node (lf 1026919682631049348) (lf 117111747289283) (lf 7584129065) (lf 3277139))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 7583965261) (lf 2056403)) (node (node (lf 10671562903) (lf 138548666662936) (lf 10671562903) (lf 10671562903)) (lf 105016045559987) (lf 136354006204568) (lf 141304358985967)) (node (node (lf 14832345237) (lf 17046683720) (lf 14832345237) (lf 14832345237)) (lf 9371810785588751483038) (lf 140202699612319) (lf 3522847)) (node (lf 97318121808009) (lf 4899528773) (lf 7315693645) (lf 3408225))) (node (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 855785096552431766) (lf 1728659) (lf 17181909208)) (node (node (lf 101715094462613) (lf 12483723316) (lf 101715094462613) (lf 101715094462613)) (lf 1423205656064065564) (lf 8191345281055680184474) (lf 141304358969585)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 141300197744829) (lf 130307497681093) (lf 3408183)) (node (lf 16040468655) (lf 119860593524939) (lf 1135039063399170220) (lf 3285391))) (node (node (node (lf 7748434236364146507923) (lf 12885426193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638497305) (lf 121510330671253) (lf 17114816699)) (node (node (lf 155033153011739) (lf 125356540198966) (lf 155033153011739) (lf 155033153011739)) (lf 139100905971869) (lf 8389369941) (lf 3482023)) (node (lf 4362346521) (lf 13356277955) (lf 130857387704486) (lf 3195205)) (node (lf 7084346957107568115856) (lf 14832738507) (lf 132507192058031) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p2477710 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2a5acc20900152d5e3728660963b01bc03685b50b6e2c725aac20710f92d4e36c86a496a312dc442839711112d3e33d82c882f305e404180d4969b0c241304b4b82fa26d64da8048969301bc0368033006217ec59f8b478bc218b25a2c6710be20c344ef4b4382ee0c2c1aa4b418552072a59fc06f00da1b6c4fb4b3d85ce21f2384c70900592cee043821a965314942948b28967301b4035826304d60dcc18c8878966f16844424b35901e2cce37e875504312cc618f8378965f021c2364b2d85ae0862595c2830cb52ca626e888c964f0c241644b258fee2c8e38287eb0c752c862da8b1f8b722c76319889896370b5c3464b19810e08621d6c38107fa0eb258bc45509c1293e3748b15144217445274b158d521a9c28c8a9c962701e40654b11852a2c3e0d281c894430bec5104b0d880e100c2b34b0b852a0962584c6cf0da60ca44eb4ac387722b0a583c409074d2c1622e83b7160615f424f85ff0bfa032402e4b03876e15f42c085ff03512c065708aff1196167c49a4aff8b5616744684afd8bfe18c257dc5fb11292be600b801b093d2bde49f85a512c52b86570895c95db2ba42ea85d715d92bd60088013106e16642d28af3907e20f4578c5530ad52bbe57485d30ba22bb64dc804115d70bec3544ae98d4a1a9c17c89b895cf09fc572c01d01b52b8e25b894c95c324e42d288d495bf2b7449b85a511a52b762c58adb8b1a232a56cc6770cf225d456bc52912a92b5622d84e709ba127c03b8515022526e628a89b88faf10b4210863089931a3c40487050fae1fac2d984c90c752b4e19386030da92b4619286770da52b3e17b8236959b17ec2be4a3f897228fa4f0c5ff13c12b2e33986b694fb04ec2068a7c959307f41ba4ac78ce62ada562c1f703952b0e2fe857c958316d42b34abf83a60102380c7a70aba1c043e64abd8556198255dca1508e52ae63448757941e202210ac75704292ade329830d0d6d1dae4de86b286270124189871b0fbe1daa55ac1950ad1105e20a841695670a845344a2d854228b2558c20705c208d238fc2a103fa0dca37cc0490df21c7a557c4410a9d2ab63d48a2b04292a2e545847295571e8c40687be95530dfc1dd4aa78ca217dc3594aa585261992551c11105a12a862e6804093330bdc35447478ffa1d1a10fc21f13321a3254fc52d0d752a762e88a7c94670c94519499993321d5254dc9990f49299618c8a64953306942bf4a7184160cbc5384a978a822a5630286ce95271acc548ca0f0f792a3e53f872e944b1b4451286d2951b078402e4a8b8f4a1544544c6fd0f8126f64de8816950f0a4c3314a8594fe1dca541c52d0a9e105e20b86b295030a943314a7f901a1d4a53ec5d300811cce3e2873294f717c42b9475d8eba20643b84a798dfa1fea39bc8050e6d29de327865a94eb1adc20f86b494e7116c29c84e094e319fc1654739900e1ce2537c20b05ce0b2a1eac3d5071d29b632d8a110d6d29ae2f786b294d307f41bd4a6785da0b2a532c20b04b5298e118856c94c30e940204a5f840a0a4c12d4a5d8c76296e3a888190fd529661cf848094af175c0204a55855e1982529c5fb0da129461db849e949f145c3524a4d8ff2292e406880a94931bec405868c948f283c3a84a45896e1992521c4b70cc529061528660947f114c24d4a3d93521d4251dc67f063e269251cc67909c128de29486b6946b149424c4a33840a0a3412d4a318dc60dea517c53b093d28b60fe837c94571c0c3ad4a29855e289e0fe81c8944b150c301805c9447172c3194a2185f2010250fc7f9101a1d4c10d4a1d840a0a3c12e4a1b8e021e9a50cc21b142f1e9c3e28758942b20343d14a13855219923abc6ff0ead28463fb8a0f9032205a506c539093d282e277868c941308340054a078dce281614c866094070a3412e4a018dba1a924ffc2a513fb1bac33047878fea1e1a4fdc28d13e927e6227846e93ef17ec31849c993921d4a4fac2f706f927ce102829304b927c633b86dd05ee1a9a4f7c409008127b6179804093d719d4227863a939f0ffc4e749e988a612dc24c40cf902e207438286fd0ea21dc43b0821906a2033c121478b8f1620143be49e78ad615a420585cf008127962b5856908160e9a4ebc43113ad278e303843100b927862fe805c93bf192c35a49dd8b7a16ca4edc80910321f5a4ecc42d13af079402e49d58dbe1b3a4e9c555001527464dd84dc939f100435249cd86660cc402e49cb8c021b6c36749c9901a1fe23e9c7e90fa5271e19985430dad2716040821a9387050416547cb8222138237fc6ff0f95270623584a1092d26fe29f853d00b926f638287a09377118c230800a9373144c02049b7841e002a4dac717136700b437bc6f70e1526c63fc89af8df61d4c10b49ad848226ae3fb89a990321d724d3c1110015269610382e10595268e32289929343170c4cfc2d70d1526761ed838e93371c5c02449998dfa203a4cbc45d08be002a4cac0c10935264e0d28580932315e4130498f841208a400583a3090926360ca856a9307260c4c0498584fa23da4c1c983130a06544c5c8f713130a1c4624987928a163c4a34985930609d413881951191260e1318235130325fc47b827d11b925fe135827111c125ee4bd895f12fb259c2c3896c92f725ec4ad858f12b925ee2c4859b12c925e608980010081) (ReplayFast.packedGroup 6 0x1345d2860c984f309c43c86a105c2220445082d3113a09c42748bd98cda1a3440586fb0ff22f6453b4c27805e00cc35085230a42115417088a105a619fc38284e90dae1924613889d0dea17ec44a864d0cda1a3440586fb0ff230a413182911802196a614c89500da01a4026884b04b206ac2c481cb032a2242613c04f009a1b7c14982590aee1832612c20b065e308e33f82c89843099460fcbcf17ad2ede0358069055612f45db4c1d889a192260dc6fd0eaa085a60cc6e100da01ac192829906f5305e6098870982b01b403583730d8e0df25cec66f1739304e5888894981f19b458d4bf38ff21bec4058bed8cda1a225ebc66d0d192e8610582d08f471bec3f6863a8e0b2e845f98bd717da228445287a30a4a13a45ea889d0cd601bc0368c0f0e0a205c35985e50c6230465c58898981f19ac037806d10121a242da8633181b2f2c44c4c098096212c06f807101952ff63468bcf902a28ac10b4ba197422f5c5f68bf30a4a13a4027804b0a8a135c26a8bfd179e22723f1c81710321f8a3b0c6fd0ec209025e7c8a118121bac44c88a5114219ac6058689179e2022605c5b91131302643c88a50cd60134025888106822adc40b870510121a3416982d710ea21f4603c20705952ff65eb804f0096151426a84d717da195c3778bfd06ca0db4166887c97fb1e8c5d08879179a2f5c5f688a117e6229429284e917fa30165ec865a97fb19ac036806b0fee1fe438286fb102e202c35b868d06120b4c1b94bcd80d601a4131826b04ee21d443684b9176f028407c4ba197ae22945f688a10cd62fcc3d1852509d201b40358bfd113a2f341318bdd110230145db8ba1047e2284335805f1012202c38286fb102e1efc35b85490a96105c0a48312980b19ac036806b06f60df418482d30d6e2fee3ab868c979b2fec5e6889917ae2fb44508bfd113a22943358bf30a4a13a4037806d0cb62edc31986310b6a17943448c038eae1aca5dbc4a117fa22745eb8bed0dde2edc600c4b310d92fee5eb8bed114222943358bf30a4a13a4027804b0fee1fe438286fb102e202c35b868d06120b4c5fd4bff8b721a225e6cbcd17fb1e8c25b8bfd0cc92e8634682d317420dca5fecbd7114a2fb4450866b17e61494274804f009600c4017829905262204183887505ae1a344048705102e1adc1848bfb90fa082c2a284d709aa0b2a5f9cbd717da22943d1852509d218d43258653113a21e425b888517e221b445084b117e6197c33286eb0526220443a817f17f30b5c5fbc54b0d1a2fd652587be97e7197c33282990de12fc6035806901822fbe14f80f697db1e8c027804b0a1e15125f2c3b700152f5e5eb8899005e00cc29c85210f462f945e64beb861209025f4c441095e15225f3c20b05912f9636c8bd497c71d1c3e04be1813608ea5efc20705912f76035806904c609c4144887910da030425c80f697af00bc01985390a4201bc03686db17ae18ca5edc0c1147d2f662578884951312cc5444bd7805e00cc29c85210b9622445eb889d167e162444a4bd7805e00cc29c85210db61e8c5eac4b70cbd2d761c483ba8f4700cc01787a30a7214723d1cbb311121494019802f0a3a13543d18b5d11312f4e0ca81ca96bb22945e9845b16b92f4e037806d0c96194c328889d10f222543728633171a22142e588710b4a22425aec8a50ce2288c35985e5167b01bc03686310d3a18b258ec06f00da1b943184a2380de01b440b87050f8e1fdc59e889d0dca2c745118890963b2c7432f8b510ab92cf6252865b167a2cdc4484b3d80de01b4027804d0b9618cc31686e90c2222042a9827d04e219245ae88748f4700cc017851d09aa116c4528bb3111214942748b3d10f21e8c4424bd18fee2f3e3828817171719c45c547a389462f1c3de87bf0e0a1bec40b87a30b4e227433885e90d6618dc328846b112a0e441cb88910aa619245c68af1040a2ec259ec8a5111214943388b3d179b22745e5c5a711092cf6329806d00d622145e387bd0e0a205c55b86b711020c243738b3c9793129c5cc4bc7894611042a44bc5861a2adc5e1c241178320745dfc7fd0ec11f463fe87d0977b208450d846a9777021c2368bb996461e825cbcb9708d92ede035806901820a5c07b49fb80da01ac026804b13f60d0c1bc47eb8fee1c143f589ea976b12b4144865a93f701b403589fa976700cc0178522976300c44148198975f21e45d6c20b10f92eae07580e300fd2ea60048558974f1e8c37d87bf0a952e9642588290aae002a5d1c6310c6617ec2e588950b1222425d0c31910f92e7e351837895130a240bf865b0a962a243fd4b9d85a61a325cdc30d048d2e660bf854a96c32d8407c4b978f461bec3fc865a972b0204043823710e92e4e1cb846a972317943164b8f85a6085a5c6c06d00d20a745874b8b8bd21aca5c4c62d0c621b942f04b878a1e13725c2c2c302252e0e14e825c963b16f458e86e511412e0616986aa96ff0aa43304b7d896e22225bdc5a511092de61ee84e696ef19ec43e4b758cee1b6c3534b738cee1b6c3524b71966e2272347c66d0d1d2dbe037806d0b6a16f42db88a111322db6372863296d715643244b6990461de61a887038e061de25b3c67f0da12d96149820504692d8e0368069053a072a5b0c2630cb52cf659e837896bf0a341be4b5d840a21e25adc66d0b7a)) (q (ReplayFast.packedGroup 6 0x12c425804f006631cc0654c7f931e2ecc4fa889d0e0a116c24c8b610096212c5db80cb08b6013c0198c7398e621f263ec3510eba090a639c6811819317637d881a967b2c6c1328b3c97cb0b5c043827b166a2c6a5b0c9f5113a263c22d8705005e00cc29184b713d2125c0638b6097970e245bc4b61896e2fc422d8be50cca00bc414884b009e0a4c0528aa909092d2625b82990cc927d60368069005e00cc4fa8b491796148c5ee8b61110222545888c4f90e230062d6888497972d2460086fd114a192c5e5865a9803263c22d870518012f2e45084e90dfa229433587f9101a202c34682d317962d2432b898f0dde21f43408c0584160c641644bcb96921bf445288a10cd6192c5e58899131e116c38284e91802196c3fc880d101630143444c01894212640608c00980b01bc03685b50c652d2643c88a1005e00cc5a48c330a461bf4452864b180a263c33584e90ff22034405868910fa1a042da898f08b6313c2de8890989f20a442585530c92159c1d189b698672d8444a4b49805e00cc5e68522967b203c5df824293eb263c2878889094a19e437e88a51796226422d870500da01ac59e88791692125c24f80af18ba30cc131827104d6220443a86e913e930ce3258c3297471dec3b14b498dfa2f2c44c8c4f0aeb263c33c845b0e0a20a4425804f00660edc2ba8c72967b263c33c8bcb1132116c3828b49093e2e8c1db8a090c9215d62ba8b3c97471bf45e58c4f11312d2637e8bcb1132031c5a48c4f131e19e422d8ba5076e28243244b498182263c287865708b61c1425f84968dfb2f2c44c86fd0db62e8a37ecbcb11322d8444a8b490aa6263c33e845b0c921c14026804b0bf61b5c367857f0dc61bf4129833898f717a463cc6710d6931de17382c898bb0c2443c806d00d60c3443e888105ce0dcc0718c5c98eb0c344404bd98e0a2f62639c649136e2de4638c04b005e31be03d811298db20a4425800a941320a44258a0898d7012c017820b041a044a634c55318c9319e00483b70196127a632c2050c912f96414884b17c9318e414884b16b21922630c2ad06e5317e057824498bb012c4258c5b81962c4c62cc0770595315e0658b9f801201dc5bc498f805e00cc28e898f11222e7c5b84c558db617ec5f44c53877600241c48c5184221922624c5f10d652e7e6248b9f0cbd313e026804f0c222cf2626c0af13d13126624898f11222e7c382802f105200cc372889908a627a433284970b0e22541db83a9090a01c406f8c0905260292625c5291715312601780330a41311e2ce8884988b16f4344498f805e00cc4c7852096c31654442498f96c2263c59e8898931f22144c78c438b4e22725f4c6770d9d1f9e3f487e6931f2d845cf8705006200bc414884b0066199432f86950d3a14745f484771886154c2bf85690c9206dc4c781989887212c0278aa9092d2fa6425804f0ace190c2a985550776125a5b0cb9f16c22fa444e804d009e183c620c6d90cbd2fa65b0804d009e2fa43074b6d8b9601bc0368b6c96c3172c2f28b9f111a01bc036806b00d200bc01984e90cea31042a985fb0ace18cc45286e50dd22274440851d0c9614a423f86b3110a207440b84af0ffa20643fd87bd0a9605fc5b0886c9883172c037806d009a013c30886db0c6530fe2298496987b154c4c64c3b955a11b238cc71900911fb640687ed13d5047608e80fe987318c42ca8afa973f223401780330a3a148425c8b9f096e22723e1c7c30f8a20845c54c118b962dd25d1c06f00da2e8a5cfcb9f114a2fa659f8884973f21b425084e90a5219cc3258885173e1ff43fd8b2b10ea2fa43e187c5104230425f4c06b17d2152c44c817f11021ba417b8a2d0b5a21c2608c64b0a5219cc35985e5167a30425cfc64b00de01b403584e90f8220745f4854b0d661adc44c817f0bca0c2444086e9173d30de2d38898973f2e7c3174c359522152a59fc5950b4e225459f889895a31b745684bd997b21b4a619c2431356196a616c2ed059d30a62a88c278f8a1f0a37ec033005e1bf429046fb8df6202c4d34bff985a22524e9c2d3059d269e3368bfe8dfb22845ec832f10f20c7c44083090cfe1c14274884b006600bc414852308aa269c32489b7040e0b1443a84e705ae09941c0866d0d1a202c40786fb0dfa1dcc3fc875506a208640bf808110da121425084bd14ee22724d3cbd9065e21e418f88810d8a19fc38289d313aa22743278271180a2284322867f09d2212c41487f90df6202c33686890d1a16f416988910aaa269c16749d3805e00cc291889908aa1c14027803313a63036004811116f1274e4258829174a22542c389d311212f6633f8705006600bc6138bd90db21b7c37088a111321b5c44085210a4630343228c29059530362dc845509d21924105820710f221d413282d7179e1a425eccc27113a303436d86e31142220433f84e90592082c103887910ea25fc16b8bd8986308dc11d8195057530a626c811118521922606cc0d113930ae1d18566984f19fc382884b006600c401788290d42309c3228647136e081c16183070dc61b8444c889d0a42139c1c085df0b36159c4484c278d4219fc3828033006200bc61383070dc6148c2908455185530be4258829137530b62a98890984f1a8433f8705006600bc291852108aa309c36f8c2b8dae19245518c29809e) (ReplayFast.packedGroup 6 0x694653c945194b16544984aa184c609ac47282e106e5176e2e78aa08bb3176401f85da8e2b012438a874a8f0b20143c24ca3834a0962650c03d0076177264fc4dd03ae04cc4e78040867b05a40b689e886770cf402b833a993b203c3e085050d1a048c2a54c9b82fe03522bac6810ae9326619689d6992f26c432d4c938a32145c0204c8f8c9613ac2948a8898ff0db41af825898a700f401f830095f305b419f4a8d847208d409e80a694b70c8c05e825a944b19f4340891c93cb256433f8910939b2794430c0130ad51276008899685f3101c22342158dbe2a3410a886105f2214442c8b7f14b5085664782150cee1b7c5128c8f0dbe085424e8603192d187e1cb8932893b085464789cd151a1b7c33b805d0a860ca419b816917d2187c57c845d0776127425d8c930dbe0be464c82150cc20ad463f8c5299331984154882f132d324e64782150dbe273417c8c930cc20aa446f4c93951a2b7a629cb750c660bf40ff4af98dbe150c0b48677066e085464789cd151a314c24f83bb0712192457c8b750442198257cc5cb0cc20aa456ecadf12b624d42cc88d085f32a3464786df042a19dc10982f90a72116c3698be915f22734301805d066e05a462942f984262a3436f867715ba324c003882510be172c330865f0d4a2dd425b8141160e0be4177851d0ade10140cc81bd0c65324e64782150cee1b7c5128a8d15ba323c10a89cd05f22dd463fc5cb12252a3664782150cee1b7c2fd8c550cbe1b442a1848f0b0627ae00c8a8c8f4f1e9c4f587c50fe12b7664786df042a19dc63f8add1923180c19886d095bb2b746494c8f8cee15044e54c7f921a162c48a4c45872e243256ec8610b162162556c6df0cbd29ce0078013090926fe2518979889e2e4a17cc2f90c06180410a86770dbe25e44df853908b6144c3698af900ba05940b484e70ec6127a4dfc9790d46050453986df0cee085417c86010c0617ec4df803f006e074c556800710c22b7442f856f0cbe11e45834aad80ba150c369816913d214724dfc979028229cc17c86030c0217ec1098215060226fc2a1805d10c2216452dc599109d26fe36f86770da60d6433049798dbe19dc10a82f90c02180c342865716e6075c2e585d1188a198432f8263094212ec4df897914b62ab442f8c8e92f314e422d86d309c20594099897894e71b7c33b821505f2180410986610cbe098c157829d0566187c64881d70d46172c180813314e6296e32b8685188a12842fd82d3137e3264556895b129e22dc32a808713d6296c10c4aad8bf60b4c1cb8c7f12a222e422784eb010e2ab42354c998cae1a1462285fb11fe31fc4804c918d4a18cc0a08b51839e0c0230fc61f16a10be610a86770dbe1b3c36885410a860be4330865f0976324414e8339192f077431586310ba2111a648c213056a08fc19a8c90992b114c25b848296a3111c20286a485f319dc19382f905f60d6c02e8825153a010435284050c5d085643e86df0cee093c35482d316e616d45b6889105da21d4330865f04c612dc25d8b51111221b42ae80870429324e02e89cd1915324642a88f5191f017419b8c8b8a861b4a63fc6db0cc2098c32f858b137f12845b985d105a6180c3008677106e21644588a9d010e04cc10c89bf0eb624cc3bd844f09d61ea42364c458bf618043018c450cee31fc5b98c5717aa219402e84531916121a646c86500b9322e028854315521b4c644c169093d314e629849e990b00246284c7f90722dcc54e82f1121d26fe4df838b89c2138c1c583dc98eb218441f800a8e2b201438a4c6b87020f7262bc00f027a2a72622c6db0dbe25ca5ecc00f0026121a5e5c6d70d9e0c7c37a4bb388861e545d2c8050e2a01225b0c32f04c12d7636c8be896b320344058a238cda31124fac66b0d11212e414884b16b11e963fe87a49377082c32447c98ffa1f222bac9bb0c91093e425804b0e0a263c5ae867913ea227422d8a230c9215d424f824f09762eb45894a238e0a263c22d8575093e22145ae8679144622545b085550b1622425b0c45b0cf2127c0278033173e31b2511c04f00662e7c5d24575910a2d74425804f14460e241dd85750aa622642ce889094472d744c7867908b61c14414884b0c922ecc43c8b6109ce31c416289b705862f641db8895114a194c4fa889d131e2d7428788890cf2116c442806d00d619c42f88bcb0dca288c1bc8c750d692f2e2c8889896c3013c0198763870e0f72127cb5d13ea227462089f5113a197c38289f5113a263c22d84990ec6031c5ae8679092e2ecc32486a116c2093c33247318ffa1cc25d9cc6b18ae28225b0c04b005e013c019864517960b240894763914a1c144c789f5113a2d7422d849910f22d84440830d17661b943b1866498af0e1c27347639132229443c8653015e098c12187630ef6208c63d4bb393ea197c44e4b618cf2012c425804f00661b9c5d94b5d96c22d725d9c6630562315a5b0c9f5113a00bc01984b70a452d765b088a1176631fc43a8b5d190a21f2643c6e10cc53216274898f10f21c1422d8499015e320c24b806d00d620a442589b7076e0e1c1bf889509ce121432a82c3058a30245ec8373114a22043358c73861a2cf25aec98f16c21c1422d84991906125c425804f18e602ec3248ba516b9320e340887c99031bac32f4bcb97961922639c45b0932))) (q (q (ReplayFast.packedGroup 6 0x25240c1831911f60c7c4a6830913a2166c4a189b71951261e3f186b48ff7060c18c88fb063e25343298309130e098c15782ad129222cc259865b0ff61ff440e8ce118f1261e4c381fd0ea6222441c8ce9129633f633d82e714fa0df2674c98703fa25143a98183063223ec18f894d0ca6216c444831b063a017418488390cd633a44a48ce10d6a20743fe87fb19fa250c4db865b084e12cc2ed88b305ca340e0c3837c99fb16244a44cf1895e24c2674c7530cc1338e21984250c61109e31584270c6533860c18945063e1d324c3cc5b130e252262dc75314a9202e33d8cd08ea71d4c40589428ea7060c62d875310b6222418d831d00ba33162a98ac29017202c4a48cbb8b4224c262dc1831016252418f894d063223ec184894718b626dc2f48ca98ca632961208bc118f1316e4a1880b129227662cd894693a3060c18f8ce290171d4c0c1831911f60c7c4a6865310b6222418d831d00ba0c2437586e7128e252c3358cbb18b6154c65286b51036203440583b910b6222441c857d13b210cc4d384e909de27444a04ca583060c7c6704c5b8dd62a864a38997928616744984753928a1d4c65289488eb7116c24b4753928a1bac2bac9470b2224c224ec5fb16cd060e65488fb10b6222441c8575126233c44a2818303fa07c44a385a70b3a25244a182af0cc219941b786e70dc2252c4a686531976127238bc37f0b0112762a984bb093a1c2e02c860e893b0174219899718ce33a20c1c93119e225142ba8ca911f6216c444870b0e2e252432785a70b42251c4a185fd13c2154c4db849d055a0a8445988e5096a196c3fc880d0ea62e3c444883906f2060c2ed8633161a111a24ec575126233c44a287171292169c4a3888910b62784385883906f605840ae8185004612fc0e5849d09311c5e52a870b926233c44a28575154232a447d885b110e222468889430eb6252432785a7136e251c2fd89e10dd225340a2894b0cd612bc32d87f90ff620343fe880b103a1acc29685290092250438b8681021e201c4d2870b11ca33f46808d028eb724c467889451a22250c2ba8aa1195223ec15786e70dc232d44a5894d11ca19ac62d82d30ca6199442d8889107212ec459802304d2072c0e48cc5093a15ec0578217093e1d6c292877b10461aca62dc6e712961b844a686eb128e24c41578ca911f6194c65d866519e2251442d888910720abc25d802318b534462d0859d12921bac4a34cf18b2216544a3894919d70abc4fe47db8fd21f6a661ccc30cb5339653c865a902f064c0e54575911215d44988817128a29544a485a70b42251c4a181fd1a21205e44488390b2216542c589471292250c0fe862b055e176c17283748aeb2a8465488fb10b6222441c85751292193c49885a70b4216544a38943128a1b8c3748553129a252c33584af136e196c3fd87fd103a1acc292852912822b0c340857f0afa205c0d183b706e20174005810f19e126de131826b19d5205e335885b111220e4359852912822b0c2bf857d03460edc02e89b7021e0b2a3aac7fd0ea91f6640687d88aeb2a8465488fb10b620e437086eb0dce25344a3894b0ca619ac65d89310b2216744a289430aa6344c2be82d30b721a2c4048819102e1acc2948941076e26dc2ba4aa18bca2a8468b81fd19c9345e55085e51a2e0b94444883905c601042038ce599ca251a68bcaa10bca22241ba82af129224c42ca85a70b4225144a389431a23101c3188553088e108c2be4aa1995223ec688894703fa1b8c375894d1292194c68b82d305c20dc44728aa1126212bc64b4d179a22251c371894d0dd2252c33586eb129232a447d8653110e24c42578d1704c60a8432d88e50ff21fec40687fd1016207467d8d158cd634042fa8d149a2f34444a386eb129224c42d08943095e1b8c4a686e9129619ac65488fb0ca607f44438373196a05c4472826b0cb61fe43fd880d0ffa202c3e0881d1a0233ec5418d1580921c5c403870b1a0633f2688cd1119c5330e66187f89a27216c41c857d076e33a2688c6e11292343e2d389309a1b059c1654a7d8d4e29f43544d0b8cf61a9a684c3b90869341e3fc880d0ea62e3a682c0490e2e201c3858d038b8200b2680c50519ff0b6c3464cfd8d161a2416d8503005933ee1888cf98a5e1ada67bc681059133d604182db043133ce0c981d899e303140b74711805a1eec3884cef8b721a2a676c4ef1281101e31584070c6133ae65a88e499d326dc00582cb00fa1922673c4bb0cc532ee34089410a5232e62778c5d98ba2e2a62dc1c919720dcc0d186450c8e26dc62d83b70afa127c0b08cba99cb2d9c671c5e912993386375894d19bf17a44a34cb7996e125a66ec66b0d15336e27789a699b325143a6c5f112991bde01686f70e99335e62f849e8f031fd43c04cd5805a1c2c403874d03d9334e04082188eff1e5c403877e99a30b9c3534ccf80e604c40554ccd85a60b22665c63d0c8a0b22664c66f09de1a22663c75f0489331610b8a3d04891c36386802c99872034405868a9983179436b4cbf8c7e126265ec4010bbd32ee219805c99730b2c6568372996f14943594cb5832a2ac262dc15d06e2316a62cc20f18b132ce1738b4e996314e436b4caf88b61922656c15b025e0622655c68105a132a614a820b04b232a44a481a5128a24c42c889fd128d32a614a820b04b2) (ReplayFast.packedGroup 6 0x196a6e4c45b0976363a6dec52d1b79371e47685ed11d5371633c86a90d4e175c4dc4dc38aa6359c1db89cc946b1d7c40d82430d6e02bc51a4dc1841a1f7a6dfc3b91b55353e1218d4f016536f620b85489b77129432d4ae98cf22ba25f8c87917e221b26dcc5e912b936de2f489289b6b0e5c2394db3916e36c61588ce6950b021c4f08a85043136be04482189b5b05841bc4dab800e001400c4da98aa615a264fc6790d521a9464f84e09b4f10ac62d4da583a606626d1c50109fa26ca6d0ca1708e5367e1cb87a508d528660438a19165d367627e8d889b372f1c45d4d99888212c42a44b2f894e2cba626c5251899365e44989b49b2b16b449a4d93803a05fc06c4d9188a612e46c7c0c10931363625c84809b1713b46c4c43d0a91361e140865a9b0b15ac2b381d50331360e58684469b0319046bfc2971afb030412d4d7b83d621326bccaab08d535de4008c270a9135d62f68a93178d35ce0a0851c9ae313ac2364d6f8e06208a6b6c5f11ad71e8c6b4c81b0d65359e2a9857c9acb115c1d1838e9ac7154c2b34d618846111a6afc64504b5357625e8d5b853e198a6acc4bd1aa5355e391870c9aab019c031854e911b223400380050f3d354e15886629aa30a7c3304d4f8e521c626a6c7a31035352e0c0870f0e850e6627e839908d535266a4828704fa230a6a4c8c9050223826a3cd4704ea0a0446e4d47918609ac4624d458ce624426a1c48506fe126a6a0c4ef12a934fe2a08543000d34f621f843b136934ee05182f5046d34e669c88c5051622aa69cc27704ea229a69bc5bd11fd34d625788ca9a67059c08a4d3189de2562697c04f00961512696c9630b46236a695c161031134a62ed80411a4f0e942b64d25885e10ac1c74d238036005c24d4d21917622e42c888b09a3f16f44b14d1d92162adc47a4d1b8b7216f44ae48618022218267ec011001e08e2633c66b1239303660684af096622c2606c8bd096224ea582c5570af92c0e0cd823c804b01a40124aef95de231413788a695df0a1413688aa94f700041084a6f896622da533c8690a421202434c485027e1202433c20908b21922432c0c704b5218e337891090bf13bc3cf48558412215242ec211002e006412f485b803600642c2485991520a7c46e485791fe0a7c45b48558136214e11c823703a6066a428c3a90901213e13c8216909b05fc14283568ebb1d741a748498dd233f2422c557160920ee2ab8b02904b117463348198d023032406c67915dd201e3288a7a8017210400547f590721fd23f9c8350fe51fc641887f08fdf21143f747e990861fa23efc8470fbd1f5641b87d48f8b20bc3e247bb90561eea3d8c83d0f611eb641687ac8f5720cc3d5479f90761e7a402c67b14cd1ff618c8a6e80bb20a402e476f904e1dba00ac00d002900960068024804300340104023801a008a00fc061003d0176412805c800f001c02e4005800a0172005c86300151fd642d800a8fe7215c00547f190a6002a3f7c86700151fa6432800a8fbf21a400547d590b2002a3e2c85100151eee426800a8f63217c00547ad909e002a3d5c85500151e7e42e800a8edf2124005405380a6002a028c0510015006e00d800a803300640054015802a002a02ac0550015005e00b800a805b1dbc01640498f760122389c7df0e251c3e3ef870e8e3b1fd438e479d8fea1f52394c7f50e511c8e3fa87228e0f1fd4383478d900e1e3239ec8050e791da640287688e7f1ff439f479b901a1eb23bdc8190f5505663bd8158825b1dec09647358ef61cd23c9c7c50f610fe63f483f88c771fcc31d47918fe218ea39fc7ef0c7511463cf84508e7b1e6c228471d8f3a11421fcc79307f11c6e3c883f882b31cfc0ac412d8e7a04b2024c71d00911c4e38d8048805b1c4c016470f8e1e00b268cc6550481132633684c8819f09a40674bc58ca62f1268bc5570acd2c160038b0495ab19e456a4b03800e2c0a541c64b150529f60358a7c973f118c5cf4c67800e319a606c46318192c2600d8b0895df1ba45774cfb8ca633ea4fdc2f713f505e613d81789a2719ec3544c998036326252dc29714b5299e1038a6695a71b8c5694a6f8cf629ba688c27114ed278e00d89e283df01940f7418180c606020f6c06503d9272e33b89ca8887019c2214ce98cd6267a670c66b13bd277633689dc999f1b9c4054cb5854a2ac2656c2a119690be603782f897e312ec5f84aa980362aa2583c013160d2c4e00b8b12889301bc22443bb80360eea1d5c0130755009600a8024938f19fc4e3444b80de112a223c06f088d029600780a48153003c05440a7801e029a055c00f01550806036820083ff01b40ff418d80d60632010c0150041063e035818e80470054011418980d606224ebc01b13ad032e00b80ca835300640d443a780260e9a056c00f0159080e0368202831701ac0c541ad803206b20d7c019035d06ae00c81aa8753004c1d443af80260eba0cfc011033d066e008819a833b00440ce419980220662654c06b195931ae0078cce98b70ff463549e5944a27921d6c01307592f461058ca293c305fc13d8350936f050429187fb807e0c1a3a9cbd10cb5060e0c1885b11120c6c18e805d10721d4c3fd89b703fa27843188423084a15f4321855714aa002c24f8497017612fa4e8c5e913a126de62d89b7128d27461848c78936f)) (q (ReplayFast.packedGroup 6 0x474087e910c2211c3258ebb1d7f3a547464ebb94f620d400180011d021fa443088470c9617943fb8a0f0f56082c418830d18f1218600180010bf631d474087e90c8a21842c4883c9d070ca46454a7b8c8a004c0088ec70006000453d8ec90f5929ee741884704a6190400082a1052a29ec10886d10da632447604e839d2a094c131800300023a043f486470c8a004c008864b1d762f6441c8e830cb61fe453f8ec30ada3b2c75f882c9d9720f400180011d933a042d187e89d87191400980111d863b1e2b5883c9d8700dc01c855b0bc13afe15082ad1d7e1f12741cebb0006000474087e904a6190435286a90b963a0c41e82950b461eb275dc6711d763a5600180011d021fa43238013001e12842428e9510713aee12984e904c6000c0008e810fd2192c74687f914963adc75d883c9d6f19140098003000200442b685b50b961a243f74e8d80060004740865b0fd131f60a489b484a7000c0008e8d0f8a094c3fa8c7d108e3adc75a87f29d6f000c0008e810fd2192c009800f0c8e121c2748a73094209f432d87ab0ff21fdc1058a4b141e20c473f87ef0a1e3adc563879e9cff19ac58d4c7d9d1a19047618c7d1cfe1904762c6010a821b3a761c6410da21b4c3018ec18c02150c02e4a7b863e0c9453d42539d6a094a75fcb3b0f753af612088309d6700340088eb29d6b000c0008e810fd21914006801110c220f42d18eb484a7000c0008e8d0f8a190441a825305a60b5c3f786a70b9620f400180011d021fa475dc5a10fa93ae60b68167059939fe02e8c91066a29ea63ec333066e29ea129c00100063a343e2883518fa211c74087e904fa19043228e7f0f763914327864d0fe220fc2fd86d104a615fa73fc00100063a343e2883518fa211c3208035001e00347518eb901de39f473f818a9d73190424880bf1d221b3a74ac4a90fa931f600180011d021fa413e864b1c8a20ac74a800300023a043f4864b001e00341868c7d0942196c3fb880313521c0c1218351015e05c40774c7d801e003407c80f502e202bc63e4eb78c8e004c00780030002121c28785290f3d3ad64168eb383fa072a748c6030c020172740ce811d213ac62be85810bfe06a2751c035001e00347514eaf806e00340088ea5838e072c0ed82029d03000c0008ea50fde3a043728ead80161914430883d1d5716743ea4e818002000c75287ef1d0220e4320864510c2197c330883d094212ec13188370f760e5c0438af5105a0abc14e8835106205fc2ce8841042a211c1868a8505a61aa4274847315161ea41e5873501b53aa625d86638566198a6e8c00f001a3742752c00300023aa4131866509763a943dd4ea98c8a218441e8e81107220dc1cb8ea90eb2286c7558af5105a3abc33284a11d593abe74088390006000415987bb09563ab627f84729d5720dc3228861107a3a0441c80030002021c41584bb0cca0acc2d287ac9d533a0441c821b010e20ac25d8665056239ac41a4ea798361dd2752c2691d293a8e07c80f502ba062a750c7f1040a20ba74fc2530b093a7621684e69d3701643064e99863e20ca74bc31f0dc21b4a74ace8b0fe11bee37d87be9d2707ac3d64e919d1a20ba747cb2310113a3610388329d17082c4194e8988561392743c82f1d0b081c3d54e8380020bdc17382109d03191c25b8a729cff057c3694e7d82c2062a73dc0a1046d39e601e803b0bc139de17e82ff008127be35386a505fa0bfc4f74abf8d4e1a942b48141157d39d617782f11926010420586a49ce70c241654e71889e39be2758b2e9cdb28542374e6b85ae085a734c135059d399e6fa82d09ccb0f9c1cd4cd18c823342731c5410c0a1b5a730c6e11b61397e0b180ca82af055c4cd4e5d834a0a740e34e5b8dd62812530c483090a050453049ed9a7627b272cc007002d395e2988aa69cab003c00984889ca7126c728c42f1551393e1d285669c9b14c43594e4b96461d4410d4e49889e1332723c0710149391625680871656390e4e48218963309ec58c4e4186fe0ea271fca1708dd295e2ea8a569c7b206c5c54e3b850209e44954e39810e11ba71bc5030b8a1a2271ac7c1193a38ce6c487089c6313a45c04e2f850a05fc1aa4e2d890238ae1c083fd075138a66fa84869c4f2fd42a64e2597ea1542383c7070e19388e227846a9c4305f4094854a9c3f12e42414e1d88aa143c2414e1b94961d7a70cc27f1631385e25086649c1327a464a80711c1138560338d3c9c2704dc0c54e11897619925f7c0c109762fba707c20d0fe538363bd87bc9c1737d464a4e09896e115464a84811bea02941bf84df007a381e21483dc9bf337e426e4e058e460232701c463041a1922700c5530b9615a26ffc42f0a8937f60b3807e9bf737d42724df982ce13923a1c1810e261d0a1f7c54f07de152a6fbc1a70b0937d60988073014937ce47b86e9120537c66d1899a9bdf0fdc4d94ded87f6111a6f5c17f06a137a643a8005000e1f12676c4ff19d9379e22984849bcb007406c4dd9920a376445e4de389662caa6abcd57011937864098c270a9536262818d889bb712e46ed4dd39366374c4cd4ddf8be2259a6eec4390a9d376e060825b147e097c106848106fe00626ecc5251b21375e14c86629bab020464a4dd38a5a36f420b85031a96153a6e8c0c101e9373e1d184809b9b334c2414dcb9392) (ReplayFast.packedGroup 6 0x31dc41a82d70e0220ac4188265001e0034001800101e202bc78187e90c9e26bc1214f0398ee20d416b88311de220e427f8c209e0309945e748618c0a2182611c24b000600041848c230f553bfe3b98a4b16353bf61328ec89df320dc77c8efb8cbe210a77cc4a90cb53bde0f283409deb0b5c1328c1b103926be4d7875e9b5f0b546d74e458cf61aaa5ecc30905921eaa595c6750f211c0600180010e021fa4418864f18ee20d413284b316561fdc4d482410002000c77a87ef0e021fa425988310c9e31dc41a8b2b1002309c0bf8309061a1eac423867b17b22a242a885250da61b6c41b844100152f6600080031dea1fbc4188c77106a1eac33d83090e021fa43278265049613a45ec8839199a39125ecc45317b13bd600180010e021fa425988310c9e31dc41a8b2b0ff229fc779c2651cd52a7e16b808709fe129c10c87590eaa286c407846d0c722c6a380c83118ee20d400080030e021fbc16b82651836203c60789ab800600044d5885e8e0300040018a9f106e3bb47788839094e021c63b883502fe20c41328a8505a61eac33d8ef30d521a9c27485b51dea21042e5883d072e1c046da4ef588823bd42a84ef3906a000c00086e50cba002c75787ad03d62b9c1aa87330eed2a7e418865f0db2211c3298c77106a20c4132800100063bc441c8eed0cbe2a1416a86d9108e1b9400584a7010e05fc77980af01622a7c77a854b0a4a14a424c845b0f3d3bd64188c77106a09943e08d3d8eaa086a54fc827000600042758da30f3e116c24c85251a7a266c2a78a91153d3bb663b88351062092c01a800300020c2418687ab108e19ec36c86d30a723bb2779c00100063bc441c84a7010e31dc41a817f10620994125803500720354397872d14fe26a410c824305a60c2418687ab108e19ec16586d90d521b4c26b851c9de312dc5394eed9a660b426dac4ab1b693b96353867b0f5531de000800318ee1fbc76d88430dce00040018661055e395657a87ac98ef00040018edb10861a1463b87f5096e32d601a8013001e00e42428e5508aa148263bcc770006000425187d498ef000400188331db6210c77688311dca20f4232868518ee211c01a80390a463bc465a87d49de320cc63b8847000600e400085250a521e7c340845b09ba13841ee8e5f0852127a65ac4ff0002000c0088cb50f8a19ac32988271de2283c67d86b30d6e17941848ef30f7e292c68a4ef388ca000c0088bc70a92210421b86eb0c622734330836b19953bc627f8013002220243448eef8b6a15ba776cedb108612ec76d88431dd70ac43324ee993521ef2772c00100063b6c4218ee510560ac441b85a5105a3acc773c59d00153b964188001000600444198edb108632d43e28c77108e16f41348087043619ac3aa880f09fe1a2259acb350d153b8e2fa8ba49dc3168c41e8ebb802600442cb8eba9dbf194c188824302aa1ada76ec653062202c41214edb8006000476cced50fa93b5e2ef856e9dab004c00180010022168441e8af10b2a31d2769c453090d3b462878ecf88aa121a766c5290ce61adc266830901f60b2a765ca7f16751d9e387876695931ba45644a7388a629ca764c7a31d331d7c12049ab8006000427f89ab08aa1fd263bce9918ed0d6611c835904753b0612582c8949b29346dd4c778002000c63b8ecb0fd23b0463b8ec89d971b84764cb6710653b1e31f86ce9d8719fc36b4c8b85c220ca16ec70f0ece0b7263bc003000231dc74a8c8b0fd20ca42a186d31d831b8c579c00b002600442cd858f15e53aee578883e9d5b13fc4d34c8b86521b846454e9b80ae3a6a63bcc770c06181c0ef81e30006000463a800b001a00440e28ea18b261eb263bc037002600e4008805d0c023a8463b863d0cee3ab263bc24b006e00e475b85df10660c7c63b4eb7802600442b74eb5863e1b4a756c5df0ad93a8602e800300021804005883d0c0a161c63a4e958cfe20ca746c2e105913a2e0ef82009d030c2429286d698fb113c2364a9f8bde2a7a53dc1a303e2079a430c60700b9094e0d0832104bd092e00180011d5a2184423824b0002000c53d87ef0dd220d47458831061a31f41298e810fd23a544d6c9ad0cb53a1e3f8820b0f5531f600180011d021fa413e82711d4129ee342886104a6092c74086ef1d2a29ec74682631d6929ee4198861108e094c53d8e9514f21fdc5078801184e19ac3fc8a4b0d123adc41e85c718fa14bc6de80030002209c10387c51a0226d263ec66b1b7a1acc35b866b104e1ac464e8c7d0a95218674387f914962182743c00300023a043f4824b0dc620d4745883104e2094c3238013001e3a346dd84a1090a1fd2430c24b0002000c36d87ef14f619b44304a7b8c8e26ae001800109d213fc5ec87f490c3092c37188350002000c36d87ef16363a1a129c24b0006000474087e90c821914325864f0c9a211c3f8883f0bf6094c36b8e630a86017412ac1a70afd094e00080031d021fa4326883f0c9e1fc432588470c8e1b1c19a833704aa127c1dc805c8497000c0008e810fd2190412988611356192c32788470fe2092c36849ab84a621843208a7b108e1b4412588310612098c12089ab1d7529ee129826314f620d475d87f713523a2c76040d182e202bc007800d09420344078882a9d8320c475fc30d04813aee12982631d7d218612982630006)))) (q (q (q (ReplayFast.packedGroup 6 0x36000800304961f1401a8839106a00340078a9f0f7500d6778803484670c2412d4037861e26d201ac003000220ac3f440118cee1b6c369400f801e0342006c263002620f400180010466210c12587c5001a1eec13f827b105a1fcc4178eb319fa31d2006c0d1191600dc006400f89763742006c0010006098c12587c501a200d4007800d106a09e44168e550021322e1318c8a8023003400881c69d231b843304e5584ae03bc0af818a99fb161c0054cb58dce198241fc6e114a9092e1258cfc905f034400680111cb920ae009883d01a200340088589107e3b8441681a5038d08ce131824b001e004441782331056098c0688037191703441258d7c8467098c125800f000600040088289050608cc3f9482f906a09f411c882e846720bc645823297b305240a586b695e710b41ee49ab84ae127a420c2971067030453248318cda267a01bc3191065004e0098011006e20c442085cb0add20c600180011062210c4d58c75006e184c57986610dce3abc7504af3800600044188843135631d4068829d1d41211e33886510d6901760f081aa807319dc368403780720174423800100061fbc4188843196a1f14068824b006e00d400980111cb615bc41a83070b6a15ac5788ce90c7a31d440486510be2283c5ec8c7880bb03444188843006e004c0088e5510821b7c50286610ad62bc414e863d15e60cd419b81ff00ba3a4467189d49cab184c01c4deb83c606aa65ac0d10496003c0088293047100e601b80130072004476b4c7794961dca418c003000220c475d87ac95e718f4068824b0da21b4c748860302d606ac1304a738dc629ca418c003000220c43f98af301a20a547594a73864a1b42418c001000629cc3e289ab18ea193413e88310006000425787d494e70344125800f00220a3c11c483180060004125800f002220c4169823b0f8a0b5c3f78af30b963ada418c01300223bbc001800110622bca4d5c01300222bc2418c00300023adc2e58e550fdd03464188003000232d43f4864f13561284749865b0fee26a4120824b01a20b4c0008003106231dc41a87ab061a211c33f8b2681a3000c0008cb50fd231dc41a883113561284068882f0f5637ac3f78d1114e61fe272ac66d198532d6001800101a220bc125800f002208e41548e54935720c465a864f0ca6210c42389ab155a21024d5ccb51062193c42180010006194c42380d1105e092c007801104720aa43d682ab0f7608ec169863518ee20d40f5884d0ee6292c75186d90fde26ac3464ea3906232d43278efa9bd7092c00780111bcf0bb411d4cb581a220bc125800f0006000400887ab04760b4c17687ef13562f5c068882f0002000c4188c77106a37ac3d5824b001e004411d82ed196a20e43f789ab05a608e418688470cfe0c244078813102a29e461387031bce210c15482ab0f5a1eec426817f094e07ac2a588410a4a1b7c3694e958cda1e8a6f5cdeb1d270344417824b04c633f26f5c0d1105e31dc41a824b001e000c00080111d7a2efc5d187751006379c421823904760aac1698deb0f75379e125800f00220344417823918ee20d400180011dc220b415387bb176a3a8a699c4f50cde1a3264bc6e50cbd29ce52589ab17ad26b622784f508d9209e19882c88e03043c16840d1906634cc06886690cfe209c42340d19062000c0008701105634cc25d87e90c9e128463b883501a229cc41c82650cb61fe450a8837042600dc01a80130022325c0b28167021e1e7c275844f08d60e5c41e89ad061a211c3698ec1060e1a7c2b749ad80060004380882b1a6612ec3f48c77094220c4327883504ca26b264bcc77106a20c413287011056000c0008d3309761fa432784a10cb61fdc4d48beb192d34ce0688701105602fc006800f01e2057c01a8c771cfa32fc0ad8833192f092c1684c238ce626c62948d4d156d26be25c8de681a31c0441580030002034453987f4904f31dc41a8831061a1c041328826905313fc73f40d19052211c3388c77106a20c44148847061a1c0413288270002000c06887ef18ee20d44188829108e0c34329803503161c044158265001e003407880af04862efc5d1881d10061ad44d78dbb0fd126be63b8835108e20c432982650bd221043728ef8904f194c41588270006000425084bb0fd2196c3fb8a0f1352218667d8a751a9d034663b8835106220a4423830d0ca600d40c582d7135619ac3468b3d102a1c0c06848299d2a000400188290a72150402e80351a66092c3d5833105a120a6380882b135e29cc41889b11d2a00d4414803910c20b4c6118c97108612ec36c8b5d0da61aa44eb875b0a39325e380882b14e6325c41c4a73897229ca64bc83118ee20d413284a51359218641889af13623a5463b80350316000c0008c9706123bb436986d70fd21b6c430800b0b1e31d264bc701105620c463b883504ca003c006800300023a4c12180af01e2128425d8c970fd13a4e41a800300022efc5d1877510060d3c74987e90cb612842528ea394e61fd2749c8350006000425d82151d46002c1598e929363193c32a8843107e21845ae40d198ee20d4418826506a21c04415800f001a000c00080af01a203c425d87e90c9e325a4d7cc77006a062c380882b106220d41328213006e000c00087ef060e0b5c61189af094212ec3f489b11a211c9e4d98726935f) (ReplayFast.packedGroup 6 0x22642ad85e100da01a458e857716f621c44f78b478cba072258ec06f00da00c40198b1d168d17861278643006617844448481070a0ea4321824f0bc2222424083850906013c2a983bb18da01c424d4c7798ee0d4265bc5450931178632f824f196e22447a088990dca1b7c45088a5110a13fc79e84a3072e17827a1cab716df05fc61a45e1914219ac448806f00da00c401985e116de18b44fa85e5101e20243d28a0f08d618dc3594f41996e311c4484f3d8c86013c0198525092e2ca41c483dc9653190c31e8b28996f154c44a85550cbe190c037806d009a013c79e88990dca1b7c45088a50c2218b433686510be216d427f89f5077632dc4044f3f8222139279ec8851e77154c79cc591112932de5078cb69e6f309c5e34f35870a0ea2798ce6b11012cc6036806b16613cbe1c28b5a93df00c45bf819f13dd3056036806b182a21d4152837d05c221f260ac8950d0a01b40358031005e084c4428f311e5e3054799c37b063e0c12797cf2f11093cc631e806d00d600c401786d3063e0c141be8f2f855e16644384f2d80da01a40d2829b03913cae22c8c6c9e5319c43d14f27962e2232792c4430a9d3c8e2418f2188b2115c6364f1f8142120a78ec3191e3604c41634f1b851a08da78cc1fd0c553c5e14e866097bf0bb45ef4f1584ba017412d4f13827e2c1c788c009014d3c2e11c8235027a3c2a787c207046a3c3617482eb00813c2e0eb80409e13083c3f84f0785520aac0104f058212050a385c1e50e160d0a77dc4531df53c0e231853b021a138277dc4b709013be6206814100813bc61038e7a9ddf0bbc3534eed8cf61aa435282f115393b9635486ad0c7e1904243856504753b860d1857e9db736242a4854b0872048c4da4ed986521b4a76bc6dd0cee181c76ac3270da13b0643c8005000e1fc275ec6e91d7707f43194eb794ea3ace5ec899a9d5f026c05181149d1311547448b169d4721b400380050f753a8613282409d2705f4280854a93df01b403481c4800300044f74e75800239d24f6c00113d939de0008e769cb3000472c4a578002295a55fc001157d29860008a60993f000464f4dc5800237126edc0011bb52ba60008ae89b7f00046df4dab800236aa694c0011a51014e000805280a3000402840178002005a42ec00110b9015600080548033000400c4d238002348a00dc0010035216e000885a94fb000453e484980022122649c0011925176e00085da951b00045464b1580022c5254ec0011539293e0008a4e95db00045764a2180022882406c001101926e600089b893cf00044f3404180020102743c08705a60872382c6410c8e139438284e69d0b050409a82cc9073000441c8019003619142c08c750f62162c3ea4b5b88160ea241cc83916b61fa241cc8390b9633926e8c40107b920e641c800b16b6210c3f44b5b8002191c5ad4ce59086002a5bac1cf0405210e00086450032006c2c7884296b712dc69148398002190400b801b18da293c3f98b5b0d4a1aac5b986e505a61f7c3f4864b10722dd451f87bb051205fc1a88ce50ee9322e099811296eb0c347434b5b96b600046368c9305de1eaa5adc0010a1e191c0288017003601545ba8545093d20e60008838969f16a42cd87ad032a1ec2501c3190f55105620a87aa9087160463a44158002280c42186e70fd2105400582f718da081c33d8ab1046e2d3c35582cf0262295c5ad4b4f800219ec1038051027e2d3c08a82ce969f000463689b9032e166c3d84a0390860bdc1b287ab040e2d3a421c001082a0bdc029884314060a8410081d11dc9280e20a800b0cc21f542d387e89087000417b80510032005c0298c8b10861aa43208a031ba1210e0008019002e210c742820504b93a1600082f710860df46368e851916105402880531ba21a9c52b840d0bba075411a823d0c8e06240738d229087000417b8c8b00a2014c152828d0fd237444214e858002322c17b805100a60d8c1be82a5051a1fa46e889991087210c3534dd18cee37421b1c2f706c604ec09b86a91cab190411b4c8b85ee0dd41bc82a3191604bc40287aa991700040288188882b000417b805100a61ba420a8c8b05460a34742803b0ba639540c483789d0b000420a828d0542322c37482f700a2014c6368e850d5a1aa454e85cb0c8219dc33d819b068608ec09b83789d0b000420a828d054a1fa415182a10f5a322c37482f700a2014c67e83791caa172c2d187b09cab2dd43538dd18cf60d0a67ec13b0311322e000841518da2034374805106c21eac33d880513322c0e09a8114882b000463686e905ee014400c801700a610540fe81fb1dca000454e85cb03362c0c11a813f0c821aa220ac0010dd20bdc424837506fa105453e8a9d0c8204dc11b441596ea1a9c320825d0685055e20a815690873a140008c6d1086295c54e8b5b8f622bd62cd800a90871a643518135059e1eaa41ec23704760aa40cd48398942191c6914837851e066a41ac2d70d2120b614a831917a1034614a825e801b032412d4003901e2d6a000caf5105a000c00080d1001a0a7476c87e8905f0324415c53b0931092e1dd849e806b113c3d1401381920982006c8371db6210c00689fd0002000c0098ee71079003641b80030002003476a87e8801f16f4661400d8cc20004001800d0fde1b9400180010016004c41e859d106d)) (q (ReplayFast.packedGroup 6 0x1b841578f32909712ec7b046fd8cda212c44e824f192a212c44e89f718e22d042f0802f014a1bf422c80750c92302633f887c8dfb1bf444a88a50ca227dc425889d10da3024027804d00962d046f482af053a220443c8f9f05ae30ce18680cf156d30264258a4511392d06428889100da01a45a04aa78a5a2a9a5eec0a1163b0a9c11c484b98661bf64fb88511122212c58e80090746115c61e8c09113a00bc37e8fa4979b0b5c5e74b1d909631b479585e1049e2f3458e889c979b3e445ea8c950d8201d43244b1d93ee212c5ee81a510f23cac44284af179a193c53b87f9149630dc35785e10cda2c74344887509de27946314bdd98da22142f0857f0bf622641278c431f221b0c5ea484b9e4221f44288891114a2f74027804d009627dc4258de91f360e8c0048885041621e43298f2705860b147d3880f1f4229e47cf889d095e09ac32d4fa7809e01340258de913ee01b4035802f19d227d444084e906e6121c15680a49e4f214444888a517ba27dc4258f9b07460024320802f1e4e3e844fa84e91f4b12042438fa3897202927d0c6530cd617844048a0f0d6617941db857c9e4f0134025804f0a4a14a41278f269f3721f4697c20f18d9212e428889110960e8c61e4bdd97ba21f25a0c195168130264288891049e302424383a318d930264288891005e302425e847d187a0292604c02f0cca284c15980a497bb229444289f70bc20134025804f049e1924340888d1a5e13bc5ee889d171a30225eec66b095e192c344880f14f2196c7b48bdc9f23325403889e898e312f47cb4c018cfe19224fbc87113ee300444e49f790e222142d5889913ee21e425b8665053e31c24fbc8711f36225411f8f9f0bc201344fb85e51f213e7e12785251813325425b8665181227a24fbc8711f36225444285ab113227dc45286530cda1acc40e8bbf096e21c47cd8895110a16ac44c89f7114a194c026804b009e197c3328c710dd60aac4408de91f3b0c347504f9b8b3222127ccc87d0d022232791c5f5136931c65568c7119022202638c8a50cd6098c438888510da0074127804d0096013c0bf8f2310ea0a4c43c8f990e5a283c5638ab7111a14942298c709f332214258824f1baa036a791c86d02fe098c44284b110e200741278ce9101e1cc406d80811e45354e3758d529f2f0acc3324f95855619927c9c2ed0d551d9e3b382de9f2306a42bf4f8f9f1e21f2506c45b14193cce036806b006200bc799837c9efb0134025804f09fe13bc7be88889f1f0b845984f8d83de0d5a7c5c31f0da12c76661899f10fa0b4c44086e3166121464288b1c96fb19dc36e899890a321444424b7b88be11746364b71840a0a4c429485190a222942d0859d113a22644fbc6df13ed21464288b70966f203c53c8a819ed22212428c88516f622241278b371102156c017803316fa21447c68f8b15013e36244848308ae0ea27c5c6eb0b3a22625becb7b16f92a066ac8a8101492146004845910a13e2600480a496f72dec45085bd09fe27d440787c9110a3e1e1cb855c96f72cdc44086e714aa2dea7c2c27f17e13e0e5fd86b49f0313fc4fa4ddd897a19925c4c3f707e215425b1c52d1bb92cde5c4855b00623e0459b889d1f0622542c68871033e2d8a7c1cb37113a2e345bd4f8180da01a47c0889d0b4616244388895051e2c3a7c0c8850b16169444a8b8d10e12a7e13d8a9e9eff14a43594f7d88aa22327bdc67b13753d36275854a988f116c4dd4b8997122dea617cc2f0c912e262ad806f00da00c40198c4711323d342f28b37171222727bcc4ef158e1d5c4fa4f77833e072a563c529158d3dd61c383ba9ee3117c3244f4d96e221e4329830d18f2311c44c88790ca60c3440e8821184e3dc4329830d009a012c02785250a5222347a68f751bd13dc643c855b110a3dc444484a31eea21d45bf8a130dca12ec450886d09fe2e627bacbbf1d413afe3298ebe9ee721b415984bb14263d827b8c24f00663bec22984b7192a0ea41bf849b181219927b7c12506a13db6037806d1ed716d43164c3980de01b461c4f6980da01a4026804b009e196c2ca85a10b5a098c44a889110e22c440e58879032a09ac6f44f6785b23d96284868c9ec7141c1c9846a9ec301ac034802f01f203dc03880aa9ebf06ac12f4f5d864a1b4a4fbc06f00da27da7adc5b911413d6614a8ca2982f01b4034858f0b52305a7abc46302221a042704f5580be0c3c4cd4f538722159a7a8c81d10361e94525846b15831a241c88ac09e9f2a6c4d64f4d88b6093c638cc830bc21384324820718e13d2e3408648844308ac110856b139a3d261c186489e8f192c5c54b7b96f621c27a2c0c101dd3d0611c807115193cf60ba854a9e770e241dd4bdd97ba22024c7c50f131d379633886b2999b04441674c15977226b25ffc0eb01592ca6322829504b517862f0889d110a16542d08bfe93df191431e8ccc81a7034c2a545e1910a178444c89ef1e7622422f0c9ef1122154c79e85b516da22843368555009e0eec2f084a10c8612dc25d888910da13fc344880f1012204c3988a0f184e2ca445286df182a1984440826302fe2a7c2a588750a4a2dfc24f8871015e3792594c033009e27bc448855507ba154c44a824f0ca217c459486b29e7b01bc036804d009e18b431986df0c2127be4f78b1d912a162c44249ef988e) (ReplayFast.packedGroup 6 0x19246318d2f060108865d7804f18b62144448806b07221784026804b006200bc0198889074e08841c183010c920b0c15f84e50da6223429284eb089e35e45e34b21806622645d7885111220134027860f17aa1bf61d3837f164101ae5d78031006601ac37e83a7181229ac2ef86e717a93026035806f00da30243758632981301ac44c8b5511421b9c52a8c088dfb304c5d7837f0dfa2144448804d009e29ac6058898982701ac60986eb0dce2cfa609cb1f113221444488baf06fe1bf4026804f1817183c590cd671e712c7e037806d0c651bf60358baf0bc201bc03686e1181600241c18b211832093c0188033163e29ac2ef8b7d0dfa084258fc6e1049e01bc03689f711422c7c0344c0b80d61b845d7803317aa0e9a590c6490cee22845908068967f2e5444c4a318dc22902035cb3f114201a40358c0a93f7114c324406b946221d403589fa967f27ec59f889c93f722746098a3110ea310c44c8c1705ee1ba468589fa982f22946218899113a192c2578baf009a012c02788a10cd63da43fb8a0f18b6093c61c86b30a4a14a4446845b182d30e603485e51ed930de29484ef0a9128c644e8a31182630dc450806f00da1ba43194c1394d630da518c89d14622d5444c86e3187128c644e8069095e017c452864b0cd63da43fc87f714f2292c5078d011826226422085c5140228c4617c7090a5e2e92609c89d114a19ac257864b1ed21fe45258d010fee283c6094c1799061372609c66b0c9601a42da806f00da017c31685e50d6614b42978d04975f214444885e10ace29ac44c8c430bc22144448856714d6226479c824f1df6222401880330bc22144448856714d6177c44c856b009a012c0278c131bd2305c5c68baf10f22dec1db8c6d185e2294307857f036e1994329804d0096013c01984bb091e21b4043826904361d445078b8b0a5221f440c888c985f1784018802f0cee1b6441f86490d52083c1804c178bc221446c288909827178442888910ace29ac44c8c3d181316ac4384bf389763e525d7c85111221784026804f0b02359c0db860f0db219825cac8a116ab16e40344b3984160cbc12c4b37840a0304148825c966306642b64a8188a627142434a6b90a222442da85cb14d529de1028f411e2929ae03488a0949b2ddc7ad4a31903a19ac500864b0f82017c64e854f13663aca500c64b0a5a29aa4fbc67714011bf636e82e716611a4627f89f50c962932160c80f134d01ae3718f8e80d30b043488069113a2d04438888513fe16ac44c406985821a445aa86fd111213fc2528b37101e1e9453c89f700d202042368637150101a61318851112201ac0348239032a21c4145827510da3d1443c49f7894a01b40358dbb14ee192c43c88a5051a305c1928a3111310b0634886fd111213fc428889113ee2cdc40787a514f20b0444e84a51b7618dc326846b112a0e4461e8c4e85832cdc407873113ee1a445aa86fd11121a1459c887905262d0443888810bc200c40178b7b17e2192444284a702fe007406d80d9172a02bc18182c114bd2ce65aa8881166e202450785e1009a012c0278b7b0c9230244528ac71f312cde5aa86fd111213fc2f0804d0096013c59b49f793ee1a4259bc689199219a4617888c93ef098c4408851112201b403489f7113a0a1c5e9887093ef2204425cb4110e20a141368bf08d230134025804f1bd227dc348884b1102099413d8bf090971a4413186fd111213fc342884b13ea22943708f3290971a445d78263009e01340258de90dfa222459b887904d2212c4364b3784c6013c026804b1bd208fc59b8f8510e12cde60c88a50cd6396c44c823f1012283c407875500da01ac5c688950bda1ad41848bf11d0e0dca348cbaf009e01340258de90dfa222444e84a504fa220459b827d11021bf444484ff0d2221f41698b38975f013c026804b1bd201b40348baf113a0a04135827d0c9a21c443c8c1311012ebe31b804f009a012c6f486fd111213fc5d7886d165e09ec13487a5110221e44078f26975f098c42549f7975e227443e89f7009e01340258de90dfa222427f8da10942129c4368f6117e60ac44078835110127de027804d009637a437e888909fe1a143d487a51456203c41a89f5110222944fb86e110e22cc479982d3056238644364da1975e2274027804d009637a45aa86fd111213fc34285e11b42203c41a88811e5627d445286e10c923ccc22682b1165e21b2795c6fd111213fc33486889e4f1bf444484ff183227d44524da190fa013c026804b1bd22d5437e888909fe17845f98087165e26b42268f4b11192fce3aa8baf113a013c026804b1bd21bf4795886c975f1bf444484a5009e01340258de909fe214444885e10cda1a2440787a514f229dc32d88790c6e1934597846b112a21b41c88f2d1b092d5637e888909fe0134025804f175e22742528b551bd221f4105887904d62fcc53b4bb1810e09a410c4baf96aa3c9c37e888909fe214444885e1009a012c0278de917623cc443684a7010e15ac1c88da11e6221b437e8889009e01340258baf1bd13cc6027804d009637a437e888909fe3dcc4408835101e1d547984f738562212a798c6fd1e4e013c026804b1bd221c45d6887904ce3cae42582b11e613c9e37e888909fe0134025804f168237a43368689101e1d547b98baf967609a45d749f79682))) (q (q (ReplayFast.packedGroup 6 0x1027d8c4b909093ebe0508139027639ec323848293db02844f64fad8cee19e44ac4fab83a6067a7d4c13302293e9e14d8d7c9f4b00bc73b86a71f43075411d4f9f805e001c3f44c8d805e14f429f8c8c9f3300bc7cc85430a8200127cdc5250da53e660178d3f0fd13e3e3688a0904c13e160178c930bbd3df60178195156a15ac2058f0a9eeb25c418689289e1b00bc78649ed805e39ec11c89ed1ee7074c7b6c14106053da60eb81d504793d8627f8a229eb700bc00387ac94d700bc12e858114d615fa7aac20b12293d2e33f89149e8b169c49b4f39885a3cce22d84e7141a1374798c13517593cbe796849908a6117c0534f2d80e2032a686c16d1a193cae3228581160a3c9e0f181a89e4300fc0cf4ee1861a1aea759ce8712ee19bc4ac4e878cd619cc4ab4e5f92de19ac4b84e57805e001400387aa9c9f04fc11b4e19855e1bac3334ded8c8a190c0b58dfc9bb7031c13047c5841e1f126e9c6070dad2eb60b18bac8ec713841ff87629b5714bc4cd4da189ea27d26cec6710d6d35e608482ce9adb16244754d6584ee23726a1c59511c534be33a87a29a17169c4714d0582220152657c66d0069054626884cb02a203fa64dc6010d9d324617388de990703140284c6d884237b2631c10d00a1300e33589f50ca6300a627c66b13ea1d5c55b4c4383422c2a61cc80f0f92157260cc7a310361af260bc8ed0bd223ca609cb591035302e6a68b8a98133a3c3444bf182d20ce25efc4e709ba04d40894bb78076148a5d7c9170b86244a5d6c07702252e5601786d314d61b3a5c6c58b0b0e24e25c2c02f000a396244ac945112a23aa5bdc59112692dde1ff83dc875b0eb427384dd026a2db6204852296ab129c0bf8ba7165d2d4e0d082589697021c13d8c9a968305ac5044b3f83ca183258fc02f000e00143f74afb9e022c6a535c16913ad29362ce88f89413078c4f5c02f1b55263e01785431a7e00147608019002e0982452cced0d11228607d82d0913b25942ce8936912b22e454f892690cb194444a460b841a2192304c02f0262010228fc60900b6182a28dc51b007a147a44cc66b1ba522563388d6c8e87018c3a1489188ae350a444c64b0d6522162e68e4e9103114c6ed487d89463672423c5f1108d21e62ff8ee082af019c0ab48758ce6395a438c67f192121b633d8bde84a70a5412948518aaa3592425c4291ee9157e2af8f2e8e0b01dc72f46fd865e245234bc02f000a001c63a45e1805e001400387f2857f00bc002800710b5093e46b81a512cd088601789ea80df1cd43d4406d85ce344a035c4ff143101a60d781c880bf0a341928258805f00bc442404f85a6020411b404b8cf232ba019c5290a9500be11088a100d201ac44086fd006620743aa802f0d0e13fc444804b10f201341278874809b099410b404b90a222445d78221114200bc27f88890746012c026804f09de22347be85e11412320c324402f8dfa00cc40d8a4b0d2e22740178a6b163e1b7c452806b11020884450805f1cfe212c43a40338442228434b889d005e29ac58f86df114a19ac036806f0c5a17940358881175e1784026804b009e00cc35986b510fa14a418682bf111a21e434089ba80bf1bf434b889d005e29ac58f86df114a01ac44082211142292c73f8875168221c42cc8895049e2224251805e849f1a5c44e88511122093c5d783a318da026c64a405f84422284034802f0b821a5c44e8a6b163e1b7c452806b1102292c73f88750cd601b4037862d0bca017c34682d305b221f44d98207113221b40bf87050e5a1cc450787c10d6a2d8c7aa48998d2e22740178a6b163e1b7c4528221114201ac4408a4b1cfe21d443e82070cd61a341698a15175e0e445db82ab111208dc3a3c08108e51c1602f8221114201a42e0870f0e4a1a5c44e8875168221c42f08baf009a00cc00e80db010208dc047829308ca06a438b83a68dfb08844508697113a00bc5358b1f0dbe2294036806f0c5a17942f0806b11022ebc026804b009e00cc329865110f22fc444a82bf171a12c40bf8bad10e21924142801d10fa1a04446866b0a5213bc2a587c10f7e1ef43a38a4b141e06cc34683470d711a5e110802f14d601ac037806d0cae1a5c37786328d2f00bc535806f00da165457d862c844300bc5358221114a093c5b942bf8706114c1d3422190a222440178b6d113a192c5bb806b110212bc53585e100de01b4026804b009e16b431688710bca2ad46f4827d0cb61fdc5078c7910fa0c3443c8b7b137500be017889916ee2284526806880631a5c378402f90a222445d786fd0746088403585e1006200bc59f898f0d563c8415f46fd8dfa229444c8441175e2224251870507222e54026804b009e19e45a9888c8e0b2ebc01983a707020e0c004888909461bf44528221113211041c885e1009a012c0278b53111a2d544508b4b0c92012c0178b850e092d4e294844f09d635e42a44b4b849e1aaa37ec89904422d5445086fd18852c860bb8b4a8dfb19dc1278b528443226462180310066177c44c8baf10a22244026804f04421b6430786fd08a600c401985df04421b64452869310a222445d783a30ce201ac44085e1009a012c027864918c628246f488791f3e09945e24221849e00c401985df10a222445d7889900d617840178b210cee197c33086a9094208841d18475057f) (ReplayFast.packedGroup 6 0x4bc325864d12d6195c82f8ff7207a069c0d2904f20b62b0c4f58a5b0192126c24f816720d6361425f83a308fa01fc3ef506b8c9634b2834d04d1299416e325864d12d640f40d285531a5940f682f8ff70c9619344b5903d0c8a160281ecff70c9619344b5906720d2411c19085ff20b640f413050698c9619344b58ff70bfa160a833c0c9064609827fbc64b0c9a25ac1db8dc120aa3d6446d864b1fed41964b890638b4e24fa830d0110b01417e325897120c2417c827c64b209d417e325864d12d6417c80885a911b6069414a8a6b1eb1417e325864d20be25aa830c64b0c9a25ac063820d20bf41642d488daa0bb0edc2c2505b841a069c1908ddaa0b30a547f4505786320b2a82ac32306423a32829c38f1a4a0f7a828c0c72021413e105891ca09b13ac50c504b9fde247281ac3b70fbd40ce0ee862e9bd7042c48e412f8c9a192c6f5896b206a04bc24a901d1ff104be6f5864b0c9a25ac81d90330c9604bc6f590352096095c326896b034a0934824865709362c142be87df0aa6215425f504b8c9637ac81a90490c9a160c4b5504982da10cc0f29047800a001c3ef50358c9637ac326896b206a24fc1db87df018e4074822c5ad11b540d681a864b0c9a37ac4b590430fbe155c22e849f04ae1602821c0c708be127a820c319123940fe1918221040a0a341908b8504b940f68088584a077117c22e87dea07316a44b850378bfa17fc5c250358c9637ac326896b206740947fc502b8c6218a40e881fe9bd708146f583370192096c14782610a86015c81590330dae40bc0d550338cfe245c818c5a9118d40be2a180c900ae15ec7ff849f08be0142815cdeb066e0814064825b051e193481588d30bf6271c463502d8bb618b2815d0291bd60cdc2a182050192096c147826100ae3b0c2fd81aaa05316b448650278bf61b8c36a5025840a0a3c6514e8d876e0ee4002801a9bd737ac197864d1d1a2452811cfff093e117c63a501d840a0a3c7f44e8d9bd60cd4746901d0d8a1b1c7da83b91ffe127c22f8054a03b3a346f58335203a2874812902313ae18142fd8fff000a3d6c2d4800aa04b37ac19a832f0a82395a811c6cf1d8e18f424f83b9057d407611086050a823b1c7d44deb840a3a341308a33025e19346f58525203a22e4493853912a23d2c0bf84b30c9a245481182c8a03b069c807c54113d537ae1028e8d04b60a3c1308a331bd6069c4f586050dae18fc7d4c1a71b7e127a6f5c64d0cae37ac7a586d30dae1bd43008a089bd719dc6f586d69d1b195c80e900f1d1a3ea2811c63505a60bb44b4902189de2fda7d4c67f018e0814810853905a23ea461250218cfe1b4c7618e5910da1bd2746c67f040a3a32807c64d201e245280fc2f5031132c633e8cb0a03b193480786fca03704fc0534e598c06180472c50199d86245280bc1c9038e07341015015840a0a3c5a9500f818e3fd48079013a02216141db8016a023155c00b500f9fea031c0d38dbf201b2c1400b500b951a029c01d819aa013292c66450078e6a2052802cc5b090d400e0e68200825f03040974ffd834e0cd412c4ff58c0a181c5c2412f9ffa04bc7fa8291040a097412d81a7066e006411083b51ffd400637a86ce9ae328546b84fff9a7e117424f4ffd825e2cdc7fe845d00313ff63268ff5052208146be8337066a1a5c2a080c1166e04bc24f83b3003104be7fa8291040a02e40498a3304ba096c19b8ffd1e2a117c03f812f037208e27fecff501720814148825d04b60cd419b8ffd044104be077812f03153ff622f8dbf0a82127a7facff50c9624727fac64d0c963fd44b58b371ff706947fcc8db1fef16b449f4ff5852208141978d7c9d870cbc7614ff3952615327f8c2090fbd1a6634c86e71fe20de41ba82b119520b327f8c40d0d32074474280409fdf0a5c5324fed90e21b443008b849fd70bb47c98237013a2a727f4c1a504b93f9e27a84d09d6f0bd417980409bdf325477d813d08160102092c2d70cd61dd4407881d06a233a458d8eb7024a37ba7f2c4b7187d3f8e14e86649fc3193432789009e170a3c1028f0a9fbf3f7c457827111553f7e144827711ed3f7633a89109fb72c547e68fd69fb30b4c53889149faf1a9c35285171ced3f5633d86489fa70cd40d38dd30c8209627e8cb431c2938be0f58e2e9f9f1aa43528fcd8ba239da7e5c6070da13f26167816502293f1e17282e300813f161788fc385de01027e0c6a90d4a0bc452b4fbf879e26d2693ca571a4d3ef67dc8b151f770bbc6494fb98db63bb27dbc31904b1282e1368ebe90c713044318a0a9df313ac4aa402f805e3be2783c02f1e0d3c2e0178f0a9e1f00bc7874eed805e3bb2000c02f000139d60178e749cef00bc73b4e59805e396252bc02f14ad2afe0178abe94c300bc5304c9f805e327a6e2c02f1b892ba60178ae89b7f00bc6df4d29805e34a2002c02f0009001e01780069a7f00bc69f4849805e2122649c02f1925176e01785da993300bc64c4c57805e315a422c02f10892c560178b14953b00bc54e4a4f805e293a576c02f15d92c260178b08944300bc510480d805e20324dcc02f1371278e01789e293cf00bc4f34021805e0082011c02f0045275e01789d6808300bc0204b03859e0b240b28b0299a319ec36e831f19a20b227dac02f13d60014003801b0b053ece01785110a1a)) (q (ReplayFast.packedGroup 6 0x12944a644e382da059426fc4df0c7e138a865c13102254326216862e9c1338247f250c781ea03dc09b80aaa0030c9480050c594421aaa861ceb721830a3411a50bf89fe250a85ec81d0d6d42ee1518e7aa17317c44ad50b7855208d285ac96112d242ce2c688d8a16307dc0ec50af8d561a9417386f2a15b23bc476859b11d142ae20183a6a15301ac63c4d799e1a35e2853c1e1068142962888c94959b18f456650a3807a00fc18250a18cf6427e10782d09b7701ac6dd47cb88c61f2a84ec195054208f284dc6430aa6126c24c9099885e3cea84bc1f106420dea84ac2fd0ba61a9a6f3c2071bcd3a2622a8e8918b613926e5c06b090e120404084a11b960862802c50f08aa37143528a57026604f4744900509c9424e1038c00a1231924104801a8c9f020407c464b8c8a08e2035c64f00d6192c47c508f88be031424f508d841241b2845c5530c0a15f2844c45309723ec405084830812324c73b9087832208f2325c64f00d6192c2d38902a10b125c24c83b9017e2e123b6c45309723c7a18bc76d062d420e05d849ea103154c2bf4fb188a602847d8507f83c206a283dd06d0af9403e2a1900ea0df155c3f84b938c6e2e4a830c585202228327f0c6770db63f6a325c06b0c9e192c672c8ff1757168447c464b80d63f84325864f121217ec2a98ac311f216b446288791d82271c47a46cb82ce2e82364c6d520d609848178fa88c9b18f42a185410d961b2481a82be80d72eac035864d0c9e339433f9029118d413e746857ca077336c48b4ce5a076150c2a08ce50d8e1b0c81a898f0c8a0afa81ac5430a8241340d390350c8a41b42c25035834e40d2826c20d000a069c6ed4ce5a07615042a18ce5018e083400283351f1d339681d85410a863394368832f066a395a672d03b0a82181c2fd86cd1a7e33944c7503ba09e413481d504fa086413c19a83371d19413e821820d0dae15ec6ed504da09a1b5c6e9906b20da127c7ff864700320982826c335066e1b147468fb500aa155c83c82570b0940ee54b90238da63f6619783351f1b0cdc72b4f4b85ae2c6c4078755109d3b2e16a8e148c9b19340358b2991a616b449b49f78cfe0b4237ec2d7179e2c6a30cc9f70d520bec52b44ad81820a5c12f41198b62132a035cbab0c9a12b403581190a86150434b907718e90466035864d095a2eac08c805900ae03241dd902282331934256806b02320eec8218c74823319342568bab00b601ac48a8ec30862418463a406b8c9a12b45d586fd0c9a12b45d58f4b0c9a12b45d58119124e0a540358d3f03422ce448a406b8c9a2eac256806b128a3b2c0048453093e1b5c0648e59025d046632684ad175601ac4a28b2920760464008812f9e8a259208cc64d00d612b44a2800908a604bc4758bab0a8614e430c8fd91bea046408a8f7b0a320e1424346198c9a22e4141861918361f0230cc64d0a722544292817f096606c41f7854b0a9e13c4141864d11261c443a7904d14fe1dcc1ab86191f1941361418216a0770d14256864d175601ac4a28b2911723b2c0048453025e23ac32b863512d20b5c81d85250a722544259817f204140ee24f86d70da6032472c86f4934305fc16b89a11f1940660d082609d9719342568bab00d625141c484531d963d2c3244f55866a0cdc0034ecb8c9a12b47aa4e0f890a21a40524b298182364414d8b0b9a7e2c260d0825e895b12b45d5485d8cee1922256c1a520de40ea035c12f00d6193482788ea80d72eac097806b04c609f414184ad034a217445780c104ba268c1db8e0e90bb069459c83251616182c4d183b710b912b6035828304fa098c2328bab025e193449388b9064a03047f7860b1f4e097c1298b290c82217483c8fff06fe34fc49b8185161205bc3718c6b12ca1674077895b037215aa035cbab0c9a413c80c80c111723b2c25689690c6e01aa765c6370a7241344a844ad8c9a030445c80af0c9a2eac5688927095a3b2a80cc64d209e2eac83d800920ee406483ed0430a86418280cc3bb0a8210c480c507b8c9a413c2328bab0cae41ec19b854318ea117424c907d1f4e12fa83ec64d1ea941ee827864d08ca2eac32b863718ea117483c83350342094c12f8927053622e425f84990a4a14e45aa84eb12a141e600383b31ffd41de10683350342376a83ac4eb16a941ce05e825ea0e317ec2bf504fa09e41be10689a320db0edc00d506b81923fd2827c1a508ca2eac32b8deb206a0cd47469061209e1602830d0430a820012827c5570c8606948088d2304ba0a6c25f503b9bd640d419a8e8d065e395c30285410b0a410c2ab87aaa06b37ac1308ddb1fea404a6f5c33700252eae325903b0c9619344b58bab1bd603240639035034e36fc4f587df092e10cc58250359bd6192c326896b018e40d4325864d12d637ac06390609fef0b5c1a84deb8c962eac24c864d12d6126c1db8dc11bd609840b683b91fee1f7a7fdc29b004a03c27fbc005065624726f5c64b0c9a3fec4b54bab825e192c7fb864d12d6195c82783b709263704837906d034e36fc3ef906b04b60af46f58baaa0db0edc6e0849320d941be325864d12d6413c1db8dc109260694836c26120d7247482fc3b919320cac1968fb49d972d2c765872ea09f192c49f864b209e416e2d08962a09f192c326896b13263fe281eca090b01264e2a989929fef) (ReplayFast.packedGroup 6 0x24b42f68ee0a5131adc35992030bda4802943c207059d415e1059056a427484c4ba52859f662c5a941d27f12794a061ee8f3ea4ff13fc49850f7a4c243da93ec4d705a1326e29e8c9aa4f7001c93cc2c507b6139a93bc6010da949d617789b8a4e70d94168527186120b42666c20f199949be7c9819713712ae655c86b4a4db3ecc24347cb840e1f2a935d09b2342121292dc64324b549a623084e109ba04241ec8040a4cf0ffc2914895912a25a292ad25503313e7e0028f9e9e13082c78452659096127a125c007170a092a931c197227d45ae286913e8f9704448b587ca9547410c92e4315841e2a8a0a9c31502a60912930c3db00a9497e1ed8006976f00fc5db525da4a6127a92dd2530036127a8b5c4e707fe45aa92ccda50591495e0e98306a4ab074c16652538aaa005a928ca11108d493e2308007021e139a926c6711645492e49582d711dd0ade01282b6a493296c8e55247975a127a922c6810c8e1364168524380d6259c32a8904a4831104498523fa262139a91ec191047148ee2d387d4a4733f1c164523789ce0b44107910ea46b3a142915169a2d224c2919c441127948c67e382cca45f23342cf894295d31b9c5744cf1894a33c2916c9b909ae1354915c2ef0599322e33c86ab09ca37e432482c319153a2e74586d0a44348844b752298a6e14ec00352278866183a912c93d11b216944b0522389fe23ea910c93d243f16744b0521d840e192290dc1fd052a0dca90cc5bd1225485e1bc81f5000d47268e486b29f871aac1cf8fc2a42b1adc5c59202a4272414186892aa423249455b88fe9317262c1388275119148260d49208a41f1094219862ea41b1b7c438520ba2fe1aca904c42f08661612903c59f11894816029805500a20afa901cf7512054806493830d120147fe49b891f168a23e28fed1dd128d33be16b8ceea3f7081c17090baa3f30c348fbc5bd124947d61d2913ea3e7081c78682c8a3e3194c47a51ef922e244c2cf88c6a3db120c8f5c09b1a4547a60e98236a3cf069c12c51e5a3423c528f1d1c10d11478622a91951d12316c8efc0592195477627f896ea3b713fc4b451d9847608d415580a6a3af319c34651618c8e45828eac91d11be39fc48551d391be2c6c485475b8eb632c421883baa3a346c446f51cf817a2e128e6c8c70b2e24528e5c9eb170a097a8e4c5f11229471e21783baa38b0a5430591b6a38716e448d4a2f88b628ba8e0d1af123546ee0b591baa37f0c3448551bd82c6127a8ddc16309bd46e65c58916a36f005c00c80d0a36b23cc13e892ea36708141478234857304cc63741c180460ae40e051b185ae242a15bc2b701dd46be27f890ea35b0dd41bc82ad195107ae0f588d0a3570aec42951a984d60a0c45551a7841a01428d2c077002d468e0c88234a34301c400b519f8b0e24a2856c97f215946762168c5aa337242c18688f4a3330de41ba82a319f9465e24d80711a45465626e918f09c9464e00b825aa32319e47448e1d231f059c865518d895e24328c5ce2b0752102426e51899496461e8c0891aa30b0014089518399520de28c0ca23122545fe2f485f112c945f65e3891ea2f345e43628434a2f7082c1675179866214f4003517791fe09ac4745175927e25c42d38974a2e719241078d22a28b05b48a251718a721d6c4eb86ce8eb714e43ad513f840e44fa8b7c169170945b62dc8902a2d73c341674aed8dce2bb28b4cd991165459e4a688f3125e2d54460516595222f1a8b1c16d0a6e088400381e50b0945861048d22a2b7456c4a6515f934e23b28aec5e50b09456e4238944a2b304fc0a0823aa29701648a55157851e44328aac0c7002d454e75b909ca187081486151518cfa1b74576514f82d20594028820d00fd450620483af1c560ea422a851109ce00248a0514d83223adc11e503383ca40ca8a5c05b0685452620483a8a28f083402a514580b2059462d84e6a28710241d74c519cee314286bc8d321ae256a8a0c165022544fe786823aa207116c881513d91fe09dc45b513b8d021f2c88784dca27300142158f3f8d02118c79f4c478d02311a4c2c6810f96443c4c251379d6e2f861048be0a26b1a3427f8cef128d44ce49f89710b2225aa898c49f092e12ec382512f80d6436c4ba42bf8c1e0afa896c3fd07020e9a895c9150bda245a894c93b12ce449e2c8896ca24b025c03f5123840a3d0412e51218b72245a88fc90d122a44762c88916a23723b447591198b22238a88bc9770ca225a288ac847124d444e02d8338a2231154324510f98b60e0402a510d840a08e2885c5f111d54426484826b11e5441e2578934801f01ac00751058dd6375a881c537000e001469151018be225a287fc2a7046d43f62018446833b06740ec498588b613724bfc97f120a0994495497f92fe261287dc92104e223ea87cc205159d43de29e84dd21eb11842318054a1e7258c49f859d12e143c6338891ca1df01ac4b3865112e9432e03990caa1db19b448d50eb9a361a2a874c90f1216246c873c8df153e22b2872c65111a6256c2d28936a1c7258c49f858b12d5438601e803f0605437e49282d711d1437686789090caa25aa0f5c1eb1249436668d90d912c1436e0358653120943662db896ea1af167c4b250d5928625142c688cca1a319b486850d398ce43463388976a19f19443298900a19b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196e035865aa7070d149c152c18a1e4b02996c67926594aae1f392aa999b1a046664aed8cf22bb24bfc21312fd43e614690f8a00b19e48024f938cf63e4a789c3e707a5221623f8f128587154c44242b985860ae2824c6af21a51b3636690488f8b081c3e2402f83ae00ba9d8c06300ca0d5a9d7c1770a953e3636d89cb17d200443018f8c9b57172c3524da39b4636aa9d6c89d12b54eae00c801704b94ea632184611399393e727911ea74f164448653a5880217729d1c59d123d4e861598e10a73f15545835351a6a2258a9cec917122616744864e4f9c9e1b9422d939b193d3c1e37286791b8a172c78386a50aaa26e40e981cf0ade42ac319539b8cf2144c28a89b9153a1a9c9ccc1cf272718cc21384469e0f19e499685cb157d393e7278f07055e447648a939112193c1e88f9363223a393c1498f07271b4e4c486511d9c9e447448d938d0cba1bc433e9336a71b197c25d90e6a23b393c9c6865d22394e369c6865ea72f05fc974511d8dbe246c22d8499015e44746e490e6a23b319c86e891d11be47044858c7311e932f62b38cbd071d393e48a911d1c9d4e560ca91b306de072a88ec6610dd644729c7d38f0b32164446a538f9272164c4654f6d832a072c0e381f1035d393e9b186650976008c330938f1eda1bc422d8915121a4e4c10290e11c9e18f47be9390a72724549c293918b32231a7b6d38f26c6199425d866108b61b8436f8f6ca71f19849c786eb223d4e3e332938d897643a29c5c4010acd4e260ca91b2a70f10242b35385832a0aa40e581c703e606ba9c1d37504de22a29c0c1cd0c654dfe48588df21da4df67478b1a9c9f393c270537ba2261b5a7b6c67d26f23db48708645041231bc01e803b026a177c9bd84dc9edb13842738bb707fe148c7b685df027e08dc322820926f7443c2b353798cfa016474d86d702ca451427084e7176e0ffc2ef83dd0aaa159a9bbc2930cc14dd61328269115d393e2738bb707fe3db47278522a6e72a7c47450e7921e439c48552fb8cfa1b7c3698c9b13aa180c33e845b25f6092a9b8d2d112854dbe13d808726db2ccc092536b925e4d9c4795363922a4d8c489531d8b16247a870d369046e08e4870931ca6d301cc09880a6a6cf2a7c4605365953e237a9b1c58b12194d861cb9346a6bf4d749af8522a6bb10349ae535f828204ec1be535d880a18ca9adcc5303ae17729acc5b711d14d5e004846315e6139a9aac0c71e294d4e33c8dc5265a39da9a8c93f0b4a236a9a7c9bd1b694d364dc85150a260a745748a2103ee4b8c1be832303114d2e1c3801aa6934d144895347977211aa9a2c8c70b4a243284ac6790dca42544dc8fce9f9b3f34354475d8eba3a829a1c45b09c213744259130a68307840d7533f80a201540298b78a47b4a74104809b247a3eca99ec13518dd447688e890ca6030014980533b896e4cda8c9c205207e464a99bc45b266e126299cc00901954cde24b884b1e614cd688588f2a66717c449f5331a172258a997c1cd03a60de2993c67d0d9e4c9c369532d8baa144c352532b93963e7a994c26711dd4c9e79c8b3e9e63137479884e6a64b0c9c1948f9ea4db26e434e81970ad93b3e49088e1167622ba531cecf24da295c53186aaa2af06548ab53238a1e4c12990cb3f0da54c7e4a3892911da2d2c45d511380b2444a089c05900120f6c08984e6a63b074c98dc13300814c6647d88dd165e22aa98bc19123654c56218842d071e01525cfc077173e139c1ff84e09e7319f42188f38a627269c48b5311a0021b5a987c15f02d203da986c1f706e54c2e2e785db02124a12984c3ff09cd4c1e58b8ecf02ca432a982cb1721963b3a981c3291cad3fb6105832f1fda3e3a980c0070f614bfe511866d124a2c6c47451859d4223c25bcd185000e2de297ec3350da14bee0b4816524ca139a97cca4b12364bde8e09180a5eb0ab41bd526d807649b2979c67d0a721b3a978c33325df001c00287f4a5db02ec00b52eb8a1e115433c86a90d4a0bb473b840b0802465476752e996d2211a973c483258237d474452e591be0a0c45652e393721a740fb8374a5c3060c48752df924e09f447552dd88b608146c78b371afa14dc29d8220a5b709ac12152d98a0627d296bca1111114b566d789b4a5a704dc09c8236a5a3161c4a352cf8dd21ab41be81871539499e273813f24cd4b361cb893e9b5b05b46d652cb8cf2143c58a86a5153a315c0998e891d9d4b267e3831b06f12aee55d87f8a58f2ea41078648989319c462452c580ce018c2a852c38a06171c4fa52c188aa120295fc2e90322081c11a52bd923e12a449052bb80aa0f7295cc4ff0fe94ad608484e69af3081c6bc80408f2f1e5c95a52b7865a0cac7cf52b59336110c0bb854ca567210446f4f5b800a3d6a958ce770d554abe3ca8442a55b19ac296852f133626cc28282d90d193dbe40187030ff2292c16c8f6f0d193d9616d8f64806f3d9c01b52ab88360f4a954c2e70d594a9e16a8350a54b02bc06c52a3a07e096a950c90d0952243a785cf0b21c246ca94fc2870512229a94ec09b1d9d4a6e25c8df4a16328848585299879a16ca94bc7db103d4a5605c8016a527027411e4e29a50a3ecc714529191c609ac47c528f91ca09ac47d526d88aa028c936528d85020a2c454528b918e09d447a4ee1a512397c3358969120e) (ReplayFast.packedGroup 6 0x1a6c32886710a4a14dc29d86b325de20744118bbf0e062a3c64593ea951f1a04088869b0a6e23944598f050cbe23ec547830d1e7e27841ee82d30baa1aaaa1fc18d0aaa1914937845b094212ec6e8940f0a2650f67e28ccca81f044422d8f571e7e14dc24883dd00fe00f405654098a2a26e45838a57272f064c2b74f058222116c14e80c70c1601fc195832d015a145489c4dd180161f7c3f98c7500aa014c02887bb0faa092c0bf84410a4a344e2a78a911891291e0c685550c8a49bc340845b1a46044434d85370a7600145238c8b287a32962aa845b1a4602ec84d4c8b82221a0422d9429018e0cac03f82cb027a02b2523c681031a155422d8d2302221a6c29b85250c8a49bc332865f04c60a741598a8f1e7e37445234a8f8d423332523d0dd02221a0435582d305e202b403f80af148e23cc4978909118201345478b4a948f2e7c523881c97370c349cb4a479736291a5cfd40f189248025cdc755177e2e6c7674a4791ba24044558c49148e2cea34dc45b092e12645cf842909cd0636937845b1ef643740c68945124223944a6874d11f60c341328ca4831b116c7ea820f1ef649bc3408d130d3612ec054943f0a760634a048c8b14ae14547824c8b8a4a437464584e91372135c91583092882503c410938f184e25945e38936a813083ca04543f88b64d0c2898d85221e0e9c273837f22611a6e689845b1ef649bc34d943d856a199234dcd1324de116c7ea820f287a14dc34d845b1faa083c691926f0d02322c52b810909ca316c6c2469b9a26009422d8fd5041e1a049378f7b287a149427485130a2a1a6c26b80ab1cfa0b3433280f10612098c05790dd287e503ca20d38f12d550fe40e8821177e309c1218903178e23e2645c68119161aac1ec8fc4a87b116c6918497286f0dfc6c24d1388b63f541078f7b24de1a04a1b84bb0152344ca1d93430a760634a1e8a571e0b0bc4782543d8ace1aac1d08fc4a87714544dc8a572873064c2b44d138046083c4e687c51e1200643ef87f300a61eec0c9830d202e2a144dc865d05a6344aa1bc45b1faa083c7bd86810cca197c69182b3015250dc29d818d0196126c1bf856714ae1a7c34e8f04a86f116c24b8499070e50d638284e6a867116c24b884b09b950c60ef81c8a85f083c063832b065a27ac12e542d83ae0c1aa15c40b075d372625d8dc91afa0cac88154298416030414f8f14a84f088412e542586f60dd4a11c139031150861be831d19f9507e1d08566a83b2f0c35a46998d3201b2a0dc5e51e3150660848522a16f065485b4779861a19ac67d8ab713364ab44d9881502fa0b643bc53f18d024fc2a0bc6df16fd50562de8c4e96f725745bd895aa82708c4167541192b625742c988d0a81f45fc35d540d8336074c6665371a6e22512a05c5552813002c3d6859318e9501e01e803b0bbd501601d819713cd500e11b9401a6d24a1a9ffc593114d4ff61548f7ca7f7081c7868f0f046e065c04e8040a4df081c340935305da4fec34e851524de33348ec53fb9f2617542eb8d7896c327ac0038b851d823c245b053f985a630929b3d36712ed4fde9cd8eeca7eb082c12c53f3977e3afa9f8c53f27df0ccc36953ed84ca3afa9f5c8cd04f23afc47d4e259c4a20d29f4c6d927cf37149968fc4a7cb05ec2a54b8384162e0a9f1cba91c0549d634086a524ea1a9a9f0c33106661782978c33125e12186335830d04ca21829efc16702da0b429e1c681021e13844db82cea33f467c4924c8d8dc619f49ef8c9b191a4c949e153df8cfa1b8c3698c9b26494f760ca93db8396071c0ed81ae9f9b3f345b953d9866a4f129ebc1951e814f560f186d096130a6c58453d3837a06629e8c92f163223029e7c63105f30be431553cd9bc21a229e5ca9b0d114f265dc8b2ea78f0c9c9e2c6df2787180c36853c188d208629dfc005000e1f529dec27b11554eee3728ea8a773002410853b781121404236536f811211b2628c2d726dd1a6e34d8c50a2f30f6c8bc4a63a4da298a8c8c20f232140d62879034a20714ec8814feb866a3faa667c16d0d951a8e33d86a28d331a6466752698d0249a29dac6810629458e1db9162946f01ac51b5089854e42227f3c44f1fcd3cce33e8f329bdf00bc6f74ddb841a376a78ec2eb1e394ece13d8b3aa72b09a459d4edb9aaa3b6a01bc66b006d268613d89a0946b194c51a4cbd8aaa32f2628cfc518a1392e0358e4aa42b1abc90a5179866645e2542c27b15094d561469394a69b1b9c9a6475d84ca1d7291bc681246d42be33d90ae979719fc5e552e3841a4d528c9c28d232549f601792e294c719e45314fc38cf63f0a8c8c645240933be3368ceea06b46449604feb8c0e40d2351c2071fd51a6635186989f4b00fc7d2498f8a82263a661c06b19852e5e0358b969fdb19fc7f6526da4da4d4a26ac4d524f9493e340924ea3e700fc8f951e188fe47828b1c55722c545c633e9170946f19cc51b4ffb9ff603ca7f3c66f1fcd2d2e2538b4a9e6714e47994cd185ce3342544c06b15114b7614892dca5b701ac96d4c498ca231226bcc6811af1326e33e8c9aa1ef19f487b4aa38c862a8a92ec64324b948ae33d922aa27344e47ab4def83ae37ba84bc295212d3e162068f849e3b081478e436386d20d8a73ac67b1ce9378e0358de29b7f069c6df4d8780d6361a5dac06b1769)) (q (ReplayFast.packedGroup 6 0x24fa44ac18d199643449b383bd112a308486e845b0d02081c324934f24b64f042928c511042309c56d931d124d2b6e7a18adaa783116c3408c21040e19249b98558a74718cc31481df03fd4dce1c6838922712b6e56d8934a4b74d3c2aa8ee10a4a31444108c2716f64dcc7a1cf43128a16644664f43a4ce13fc7a1854b02fe166445c4ee18aaa3b8492d53738faa4dcc2928ee09e8723147a188a6a6e74a0c47c88b124ce3d0a9b3cbf311292b6e56d89369843116c34082070c9250a414992e314ee4eac2aa8b7126d2504a44ac18d19960ef444a8977129a24bc47984ff184250a49b34c2192ee0b5c6108908912b063466583bd112a4d3c9ac83bd16f64dcc54f88b9116216644534895877a2dec44a9359928a23342cc893096f7249c48f8599119122561de818d199650a49a790dd21a213fc44a852518a2206c5258e7f26e522561de818d199650a49a790dd09764344340845b2686125c24c8bb7109602ec273810900821034204935916f622549b9c8eb118616644715359a4a6159a9a7c96911b2166449e4ba98a2a2a725bdcadf11fd21860648b84877b0ef4871818d19960ef4340845b17524374430820705524e8432490d1258e2a340c88d790ab200f41c68389014e08dc1698b7b2272149491f8809141e314291fc68d19ba16f485f513988b648fa5bdc969117e24b4483817f04de2dea880c1f3039121865d483bd031a332c34093a110c12f9618682651737292c51a489585ae0c341328a35149629fc3d193c10d19218644a8861124222cc47d894b11ca510c16b8b9a96f70c349744861a1ba499c868886109d213fc9a185f1125a14945bd86b290c3434486e8be510c2206c5258e1b9ec24fac4924be5917e23c44b0892d120e24f48808087061a4d3c35a4861a63a19ac76788610b162f92430c8a910d622ac73f8e1b10c13b3e9b988b699971b949fb4bb3853a2d4c9d1910297530ef40c68dc919960a745a9820b0c26116c62386651752434425093592746127c064824b0822511c7a081911af2005c01e83e507ae111493480a7086a13a411b85e505a62ecc4a2895b126e25a41cb85bd1872288a5d9cecf0d1a292c40d86510d6614bc76791390d1a203c40987d1184e15cc98e817f0aa2019c1e08bb2a88f06346e48ccb288e22529d1c29d16a64e8aa23c18d077a372466594471286162c4985447a88e4c7698e8924a88f4344767913917ca2a7c2c588e8a7d727d473f92998b7a23a25f2c4ff17ca238a8c2c80f163544e6458858b116d3b3e4b0858b127937263728f1699970a741058dc8877b0634783913927420ef44a6897726d6008c9c24c519892480435b4b7b9042309c40d8a4b103a4fac1868c5116f651242a54c519166252c47282d7019d2dee5df9184877b06349d08f07227243740119385077a224c4a28927240222e44758c5112d10ef60c693a11e0e44e486e8023270a499c8688b7b1996207440d882110461d5452587d9184e1c0c76785250779499e9338931094e22c2933c4a3096222ca1deca4b0fa22efc3d283bc9d9f098c783868108b64d0c2748bc109421974767868124ce5124186855106aa10dc0f486330c6216d42ed85e502124a642734bc188b6125c24c884b28692dee0c68f0722724e84011938519962f040c68f072272199425093a100464e1486e86811996207440d882110461e943e88a4b184e1c0c5bd93430a4a0ef6a2385f10779511ea23892109fe24b2a23d3eb061a511c459894b11ca0b5c4f05447861a461627f918496f7434486e85f109d22dec490891f115e2384043944696f7499c9c18b7a877b152c2a494491242247c45788e1010e11cc1de8572a89305fc4548e7f117d511e23983bf0ae54fae48388fb11562a7c46e4ccb989214940c68f070d02116c9a189b7108e0c249da8ccb27d6127c932801b09ce0dfc084942f8bb6159a933c9071636237289cc68108b6082c14e8c4716a615549d58111018e182c03f832d285e44e429b9266a37f46fc12154459676237a895d12b23361aeaa21c921116609bc47d544185524f720c6c18d223d4e9e9d38914a87f24843a688e4a3b7476c4f9540fa5ba030414f92e3218d476e1108a5ea26b27ac80b418d831a44ce9c7896511a616ac49b4ee18d02116c3e54dd1856a19825bdc30d283906360c69135113a503c86e9133094243443788661055237442928ee11036292c8ed892116f6252a8edd1db2467249c8eec9290b22247a8edd23323b647742c892829ba306343789135113a1984154940f097612843409343176e26dc66686812686116c9f5926509ce0424020840d0812159c2aa8dd0a7d71c149f55233a1ba44cc8688ee1103620845258c2716f61524919896ea81f082c89a84bb09420634378845b188e15546e88111018e01fc78b8f150526503c09f80ac96ef139c5bb84e0a26b06345c6c6f10cbd2dee88d82d7226906360c6889d96f62e3444e53eb819605a416653a38a6e14ec24889eb17054d6679d838900a9112e26e84350a26112a917d22f128d2d4e105832b16a54bbe9d08b00a40f481c481526f8d02135c782c6a1059d329647688e30b3a23a2526c8ff149a240a645c929151f4e8c4924a47a6b223b23a6c26504851a6e2ce893e831b1a0422d926f031a19142aa943f1a4632945238111128a2484472894d0e9a) (ReplayFast.packedGroup 6 0x4440208055246e0e841da838e98b343d434093671faa49e402a42bf8d020afc321923518b2044440cd30910310b16340921d27850afe1d78069058a0c7418d82be858b0b141d7806924564dcc9e093e988c2118c9c653c1821e1a04034921d2786139c1c39190a4574d3411089d70afd0b1603482c50aa63164289881924550b161d782c500d14ef60f2860ea52f19c494b539b8bd219c42db92978b664a5c63c42c5858a4d9e231820f1fa90b16340938d08c23f5416284e7070e4dca1d7c069075e4ed422d924515864d9c37593b500d24e34230934b0c9e001c0fa85ff279d4d9e66593b500d21a049c6846126964d9c1c3924f09ce17fc084857f0a46076c20684050c594e3600c801b0b014d2e34084dd09c2043c9a5934ca6cf332c03486810b0215f400c8a0908c2043c90e89b7059948de91a806921ea48141d6899d876a267291ac0690aa648aa89cc6e714a93166034855326cd136e373806c875f01a422d83af276a491489c8681075a4e34902906d071e0ffc91a444b800e005a1d7c069271a116c89c86810a263f1422583b9093e316492283ae8897144c22d844b10324912225c51308b61a0402588192322112c836923709b54e36340845b1eae138422592458aae005a225c9bb20da44c21d7c06900b601643408513075e4914324820f23224c541da925f08954de602d805908c2497c26e53738b0215f40f1860ea07b068c2c0485ba07a216a9b3c0691eae48aa26dc9b9248a136c1c7535f853a2f42915c55700163aac3d844db89b648aa9a6c581141215f289cc68100d2154c22d8c470c92083c00b906d0b0215f489c8f2b034610b43075343885a10a42be53338afe10c42c0531d89be0e2c1fe938aa5f74e0c9de52f989ce0444162925b0c914b269998936a56b0a745a9527d85d20b3a93dcccd00a549960d58258a4b7155402a5229a80e50b290bc1af202d47e65ba81caa3974da4167519f903a211a8c1d1f91a6d3e0e3358f82a1d307fc0e782c8a1cf07540cf50e386560b4285ac02303953c1e63a85670802010255cc66b15713b8645c88bb0b0e22da75dd19f124d393e8bf86b498eb15ac0ea85669843099410f4bff832e08ea1dec32d174101a603485390cfa393c74b92fb07792d1e9b4823a8a3f3a6c4e343bd913a01a429c8e4f077a147c03485391c9e4fa433e9343176e32f475d940b1dc226dc66647d589320ecc976451f80d214e472783bd08b619f49f493a11782008c9bc851f00b606bc80b865d25e610b421891388a3f19f429c845b04960cc465886d31412077c5a343bd88b619f429c832f13764ed45518555003501a601083bd19d601a488e43bd80d2447a15cc1f5064250920d6d3bf1eb616949804069877a0084034851f0572149489986eb1b62116c3408bff258e437485a81ad0faa48a418d81f503ce0c6c2f28c2105a6460c1664c21a1a2438c61086b297ff008403482b922661bac6d8868108b627fc330865f09221f5c3ea92290aaa0c6c0fa8d8507424b2465492308faf1a04107811100fe0b3c09e8bfe8fab1f543d6859918e91a6644789b485730084783851f0d020ef49a1845b0d324b1c3758db10d02116c00b93730c920ae418e831b24f50ae622d80170dd61a043278cfd0196499424f84e707660ae490b46998dd636c4340934308b6198434c8361063a0c6c9ae824b0a461f5c95a4f078a3e1a041de9343176e01a4010845b113a32f475d8555002e044427383ff1f8e333275dc45b0d02192410381990ad132f620685de802f006c00b849e97671eb43ea8adf8b4a1ec228fc02100d220348994069804201a46568ceb113901a6010851f055e0ef4340845b00d233ac44e866509761244247802327b6064c5d98adf041e0444167807f05ca02b25d9d22906362eca56fcadf18e92ece340845b197a0e847e3804115d304241664adf801616443ea406980420abc28f83bd0d024d0c034889d0dd607f49af40698d020abc9a1851f14aa199425d80230d320c6c1b380688d33116c34093b50c9e032c932849f09ce006c084937306fe148c20685668c9f1a0402c8057021e014492783ff2461147e15786e715d20b9c0368db1137249f40fb9420877b008418c83bd04160a646be93f50c162994340845b1376494c0d581db05a232a41bd86eb113910d63738698877b008414c8a6501920c6430593f5041635f4340845b17662d4c4f591b707b60ecc27384dd02124d342918405081a10d428f86eb1d750846060829f284e35f20c6c33f239500861de8e4f0a4a0634108909515be3c1c3278bf300424e32327c025123a2434327926721cd193e25d82ab209234744108c27103a1e9448d890f09fe128c489854b072e05c43278472a1cf243c8248d1d1042309c485891b09fe2e644564f0795be06341089095077a393c29293a10552008c9ee891d2092347497c881a9c3725a42c5896095bf08441de8e4f0a7614dc14991db09221992108c3bd1c9e14dc292818d15be386c372939b0cf2116c35486a518a62a7409984e507ba00241c682110095386e48d891d18ce237c48588f51dea347256fc3bd1c363c1c1de818d1b922b7c4894f438c8a0982783c3bd031a3c1c70dce1b077a246c01290e70976503a70dd3a121d130863ab923e949313fc70d489585a629221dec3bd112a2b6e4b588db0b32))) (q (q (ReplayFast.packedGroup 6 0x493c1ec925f0a1e516a0e0c67d033a154c29c875b19624bcca2a81c10a1e517437a8329209d0706658867d0aa61154324853909c251840b2807b21ee3ed20cec53908aa06742fd83670a721c040ce85fb196219f45bc91410a1a3ecc27492f30dc64b2c3ad84551e063ed4110844718de0cd40ee8557248a18b45bb944700e607540eb8499135e2f840e084a110a93c0e29c867d00b60ee4a129043257531be65882210a2214e422a867d0b0a0edc5bb8c6f13f52de60ce87010bf632c429c84550cfa137471593068e0306742fd853908aa19f44db8701138e3ed41dc849f092e12e4412870528a64a120cec53908aa19f49a5819d0c0a181c78185110a1a2de48a6816502d24d5ca2b514da6963c0c287875b08aa067430385390cfa1814288850d16f23ecc27486d30dea516424f849720d6128423d946716020a848a6545988aa04361db8b77021a006a781d34b0a72115433e84dd09c238ac9828f0302c6515e8368a2e833b4d2c29c84550cfa32c41b394570772514424b918b09424c1c99184e9033a3ecaa2bc4550a720d9c3ad867d1f6a51742879460a69714e43ad84550cfa26dca2b94550c0a1fec922934b0a1a143ca2c8605133a278c42d54558a7219f44db875b138e2f2c7da850f28a9497e22a867d0a72138426e89b71eae043c92f8016a47b154c9a18c5b0ace501c78351899fbe196a800c5a71269215648c91891a921fe432d436780b250a20cec67d0dae1b3c3ad84550bb2517437a900106520d7c1b28367133a3ed491e805510aa067291ed23d268619148d19466a47b11545ef923d28cf2464a2f9313101e29e432d9465a52216848bb54638aae0142a30c45509ba016c02b8c5b2609517e4b7859b12c151763038dd30d9e0c9c37a52cb8db64b2a4cec557133a001aa2dc67d0eb6001ca2cd3f10666043c91886f4a89f154c1d1944f0c91515e33e89b7231638aca28924ea8ab3d5c87b545380aa044427384210852160c0d481f90c5a075c66654518aae1eea380c67d136e08fc761832f041618143808b60a89f083c9c64c61830a3182a26c93b12da16744af544b92be16f44b954498b42168c465543d834642023adc75b08aa19f429c89e91fca0ee41db943d288f3cc41ee8b77007a2eb2a1ec75b0a723f941db83b9096e11543fd8d22a86305f41a8527d840e49f2a16c17f116d50a633e86d702ca2ddc2739427870e2c12a12c60526f5508636f8660a82b17ec4ea540b866a3f2a99dc1a5202d4aee5ef925f25751d6e29c8fe5096e502c22a867d26760cbc4dd83890eb5504e19a86d6a81f09e44534e299c52064c0e581d10add38a622a8e28a81714e45ea86df096e19f45e08f972265308616b8c20a7ef099416b8bcf19dd04de0c581370276120a9dec005000e002a89ad135141250c27cac4bd1f2914f633e853d15294a061048648a4e727346c28199007e0e9a91ac1a5053a29ac651504d921a245c805c5ab118d3aae9a1838726993a5e8058852999716d42b390d88faf139c26e8135022514fe34080190fae14fc9f88e970db20e2e08783330a7e016434082d1040e0e2c16647d7803201a43eb86df241a326c599c5fb1f691f5e00c853916661f5a5d9d2d303152cce0348681003226dc23181111eae0014273860507ae2d7491a49b78662374a3ebc0190d0201a43eb85570aa6002c02980551d564c023ebd38d0f7648ac6e980068f77181415fc3b50af900663408069057e49e42ab8019021e05b484f401996661f5c72d87d71666332c03492790c8a0afc29b821100320014195904c8033155c80880190fea014c3f987ef0f7627cc54f8de88faf01a459992790c860afc4db86eb19d627fc330865f176612443eb4bb38aa6155c5d949b79666332c03492790aae191432182bf0a4a1a04939811124de016c2ff82cf136e4a042c1822127694a0624a848f00fe08b433249b7875e26dc94052738aa6155c83787df0fea1ec43f987ef09fe5052599cb3300d249e42ab8645057e1a0429b93bd0036123c088865f24e619929fac59d11614fae5df874ca78726e44db526f86820b42599c06924f2154c2ab86450c860afc2928681278610bc00d8111092a123c167807f0cbe19941698081045a04f4378926f04c602b479f821105660f3459990f592e2236c2cf8962966743d43389215103a4fac5998c16a7d719c490a881d10361f642d98b33148d43d687a9350a78701a493c8557057e14dc9ded3c304424ef42c153c3a7d64f0c7da53eba44e4f0e9da8052a13f427c0284bfb8cd62fec35953c187b248c29b3c92d061a241a93cc069057e14ec93c530991e23e744965279a40e48ac91b93b5271948de90380091a09481e21784330af943d6329920711fd36e61db91729a0b41b49a64c5983be076c2bf48198bd224e2162cdb912c50afe3408069057e332c1628643103204447ab87fb09ce0f5c91a48198c8649123fdc681022220647ab438b936e0e2c1d7c03d0ff50b1603482bf0d024fa416285fd268615f427383b51a090b1615f8ccb075e01a4915831d02d2043c34082c509ce083c0288387145d0afe3408069057e3164321855700aa04447ab84e707fe43d491ac5230282333287ac2bf0d02316432180690aae015408884e71eae0ffca1e4c59857e01a49a183af057e43d40348c590d0213742738bb70212) (ReplayFast.packedGroup 6 0x193c30686e30716112a327c5390fd2116c3fd9461196219f4a29945d021e193c27054618666112a979c5390fd232c4008860d28ba043c33e86d308b64bcaa2ecb8513c62832a2dc90304d623b291dc007247551662fd86e30d9d515e00b87e907163e7aa2ace8f1ec1514e36b86d30bf61bd2a23c09322ad3d5619b8f55000a4eaaa1ac1950add4fc6324943509cd4cae9f8932aa86b044492d5433832a0a9c11a4e658c1a39947cf54138212295a981c6d3152a0c7c9815379834a42029adc27111e94d5e32193e8a647169c2d488caa6430014773530b872626d28a1c055002e19f49bc914313394bce27086a1059949a6679914112d933ce8008cf2a2e324ec1cb895e9dcf001c9df8ee726011fa63f48539002e01a433e80570c0e14fc6e989d500b648ac2a9939c8fd314e433e91710fd20c9c6468dd322511fa68b887e90cfa14e49348331123149a636986d70c061bd23f4d1710fd22462679c95f1753167449d47e98a7219f44db917106621b5c0ef896708b6016c3fd8ba912da4c842c988d70fd249a417785d719e545c699185390cfa4d5c979860315a6504c9ad891526164c8c8b880170cfa14e49798ad30c06504c658830926ae243c0ee8801184e1fdc4d487f9149643b4035887b1236470448588f51ece1a2413885b50b8218b438784370e5615440bb817f0166091a9add32325e6180c65881e121024d2e48685a112254bce99191710cfa14e4a2e92f2a2e314e45d49323122e4c8c9a59170a6af005c678534ba64614e433e8dd30c0e0784840933f922e40062cd9000a6470cc4991860319614c8e0ce9322a64f165c46653238cfa0cc429c89b71962180c09753218a7219f44db897aa4d326e4934530b8b2a247c68888f89d8f25947568968993f279c0c98040931309c44c44ba98c061b6c9858ec703ba18ac5d48c9ea617180c36d86d4a60f14fc72b53058aa64d3297fcde9143a3d6a91dc00524754bce8b889169393085c4e4865a860b0dd41bd8fc71d6e075c09c8304a59709f46378b1aa49f24542ca890ca3d3413c49b91bd8b42256a007c9491286252c336800ea353168448651718b1e24528a6c2d30099450649c85a112b9449e9208946a21f1aa49ad86a4a08706740974fa19f8a1aaa789c0d910d51d8e3b184e69ccb19f419986d69cb305fc712484d8b12244a0f5c95d116e23440f5884d124938a64bf898111dd359619a9018993746a46b288a898ff064c0e1476388521d8a59fce9b02ca1b5a4edc66d0b66276c87549ed8aa630023c5ce650f163c4a3add2b11cee3e821f9c3f307da152228fc55700a5092e6c1862c833b163c2ca8938802f06743ad80171276259c1258c8d224d092e3ad801712321d6c00b824b033a259c49d85390cfa147c4f68fb30a1a45342c5895e93db067422a867d09ba13847ab94331096043c25c849f0e0a3964761424b8a72067422a867d0a1e28e426e884b2866127c25c870502c601dc125910f2645092e33e84550a1e137451c8ec3065e21b48ce8df51da1005e29c819d0eb6115433e8c7f1f66143464d8b3f266e11e44f68017049625ea00bc19718ea155489b801693db19f40ce8539167e4cdc63f847b0942326c7d9850f0a1a1d6c714891b249e203c53c865b13da098c10291e9221938a637a9326967f326c63f8fb30cfa2cfc18f91f2967f326c33e820713f631fc2868f0d0a1e3ecc29c819d0eb6147c59f914d1e6a3ec45e0847b227e08dc0c882ba993731fc7d9850f09d214e40ce875b08aa19f47149043266e128425c802312364504125cad30dc61b4c64d832904954506989880f14f2196c899897b04c6205e0fb8816a08738a43ad8c7f1f6614e40ce84550cfa0c7c8de831522e225ea714cc7f0a1e13a429c819d0cfa410c99b90ed094211e425c80231236474c4078a790cb6098c6a492df1c52413a821cc7f0a1e14347d984e90a72067433e851f167e45048a69043209e4aee2578936a29b1154985914d22e3005c2aa83a318e9450663f819d0a1e25a42ca893c967f0cbc8a0451f8eb6115433e86f51796147c369832f167e275c8b8842d093e12e4a1a525f83f206440e549ed8cb6098c8c489ed0c8a501482789271a222402927c50f21da14347d9851109d211548c0868d280a065c2aa82d317c24cfa5c8c437172146f618f867d0dc61b4a8a6c1110ff64d5c27384210c5a073c66651418cfa08fc1058ec305a2180c300810f16c1410e4c0865b0ff2292c97f4c7f8a72067422a867d09ba13844258c7f2085413e2c485951269410e24f807702c643dc5c24f458b1e3d127d1ca5700821aac0e9856898ff067433e84550a72137442584e100b6015c62d8fa3064e50cc24f84b919621b4c3828a09260a082c63f8c249f47067433e84550a72137442584e11f46180ca19849f097232c419a87049f47016c29c819d0eb619f47d186f526421b3a7d1c05b0cfa115429c84dd18b6015c2708ed125824c140988073066221b47d14e75814208f2637c80f16f329e432d4855854e3df2380c6a50d524bac9ad43679cea1aa20e0c66d1985067629c8455033a154c0e085fb19622b0c1b3922a838306742a9853908aa19f40e086050c0e1c0442a8fb30a1e48f463a8f3108f2126242ac55308aa192426e84e1233a01ec982906d23791c0633e855308aa192429c820f002e)) (q (ReplayFast.packedGroup 6 0x283c8dc86b705ce0c2433c8017245a2ba48574a638ea61c04934896f002e25c433889030a4a143c53188ed04d62e7c40e8a791302196a5cfc679002e44bc8dc86b705ce42bc1848ae995d2295a3a9ccbd173e49a43808f030ea53cc62a982f70cf230f4656909d28763df46d3864723293c0e17b85a70b1e19e49918937187a32b40ca909d0aa6369c9d4943b23291d4e00b912f0b4e3c0c2928cf10ea53c0e00b893e973f2e7c65ec5a712792e7e9348701197a2e7a531c50f0cf20bdc53186ab0aaa15845f08414997b32f47a24e9984ee196a65ec525002e44bc2a98a630b4e32f43a9d2910ea532f633c845509424b04a27903494c7143c33c82f714c61aac1d283a30aca44dc20a4b9f802e418a0a4c14904811e2e3c5855c930312bc49c497b96f22072380c97b0e0225cc00b86f327ce2462380c701130228460ce8964930325ec38089810b1e25a24c0c525002e44bc2c7890112d6249c5cf8271103a29e400b86f3200a36ec4a2497b92f61c0629280170e0226044b8896d12de24a44818671197a2adc1388a11128d260600b912f130225cc483892d04e2005c4bb830d0bd24344a0e49818e023a6448c8017197a149489786f326a6260448e91b9103a29e4768ccf10cb53a6638080170de64f9a65ec0170de64012380c525002e1c0465e897112da251c49489030ce23b9c55b4cbd997a1c0474c8ed112253b9e40e827114f236ea768c59b12313a6600b86f30cf2149493a8e990d520bb48978ed112be258c4a19177171628465088dba9da3166c4ba8905125642b43388bc49d3319e400b84d7005e0b3c1669163232139964a692cd12c532c68b889488e0332c465e80170de6143c33c87009b8b0b4c6e54cb1996232f6a2f89729963005c379868108aa143c97583670d524b047688fc5139e4a6c2724c8da6ea09025efc26f11792f2e0cb856897832e144f592fe97533a5474c4ad5915a2ec446f4a0d8326279a4cec5c10e191fee19786d28fd3232414588ae8f97181c367467d8aa6424229cc66d21d50e2e0c292f4821b180c97e40178cfa14e4086801700d250541c5853f0f96154c91e845b0c921374273933d002e0434034838b0f9648f42a985390cfa13742738bb7197a040c9c380408f97005c08680690a721f2c22d87e90bf6193a3f4c059002e50a403447cb802e043429f80690fd21f2c3fd86e10d8a3c0c7da47fb821a005c03487e90a7219f454a8b3326411f2e086801700d21fa429c867d0da61b5c36f860526410e2e00b810d00d214e433e86d90da62a541c581650f96154c6e2932d263a00bc55f47cb8a72043400b806918aa193e29f939c87170e2c00b810d00d214e433e86d9152a31543f480050a7b4c14773438b802e0434034853916ba19f436c86d328ba278a086c10d071624621d6d02f1bd50e2e1c5810d0a7a0eb464687fb0c022f0465843ad8a7a043429c8bcb075a181489443ad8a722f2c3f4864f0c190e2e086895f141a19f429c87e9021a005c29e895f071632343fd805908b60eb44ce87ca941b259c2c5893a8ff70434a2b438b821a0e2a29ec10d0fd214e429e944d0ff63cec89447fb88b614e43f4810d0a7a005c7cf87fb1cca41b49798a0c8a7b1b6c995438b975225b218ac10f16ed04363f485390cfa043429e83151e722b54988838b17be41f47994f058b9e18b25efc5391e7232c4192845b00b21fa400b867d08520ecc2118bdf09ba139c7989147176e2c1c08385db0c5a15bc0ff81bd036a09721c5c3150a72043479c8cb115aa0c947818f05141a03041c54f059e7232c4192845b0cfa3c0c02c84291e093c0e02c845b07723c0c1eb8f32999b4b6c4834ad5862a14e433e810d1e721b3c83086e328cd0c5656a80170a7a043422d85390cfa333418f8cb1062a10b492d84dd09ce042429184092629333629c8ad50a7a043433e8bc119621b4c30086f49783116c29c867d25f20f6c3e54ad59782043456a860112f52b5629c845b15aa04345e0867d258e14f46588bcb0d9e005c33e805521ee0f6c8bc84e7088a506256ac53d021a116c21883b315aa32c25e0c67d002e116c29e8539075a043402c87e91cc6267456ac31f0f9714e400b867d00aa3d5c5db87cb2786333229ec539021a14f45e0908b00b21fa48a88ad520fb41f493051518a72043429e8bc12116454490b867d08b6272c00b842907661374a049132a42f016422d83b91e060f5c56a508b88b619f4761820b085a4fc25e0c53d22a2043429c8bc120c33ce48898cb0978314e422d810d0a7a418424b8a0d0fd23cec8a889cb1782038407192172265418622d867d086210a497c8cb09e770ee48454f05a7c62f7a5e0c0170cfa12fc5e0453d8a7204344e5897b021a1fa433e8e6307721814506853d20fa095c830453d8a7204341dc8a0d0a7a1b7433e80590fd2509479d80cb0e0a2c4c7828f56a28750fc47d4f3b88b60ee450680590176450a1c5c0170cfa12fc99b410d8a721fa422d844b002e514c29c87e908b6112ca2e867d0da632c4086860d071618744268f3b1552159a426c84d1229043622d8539002e1fa422594530a721fa422d844b0cfa0432a33c91728c3169c486514199e64502a2ec45b0cfa05a40b287631419514e51792f3892e02fc25f444b800a112a1c5c45b0fd214e400b867d0ff6518465886d325e6) (ReplayFast.packedGroup 6 0x19ec93c849900fe12848a89197010200cc49f8977125e3c0c4a688db118200740bf8aef135a46c603780da8067194c35a881d10421e94613847312422504459817f0065465e8a888fb121223f44838a3d089e3d4435c4f91818a15ec0d48f91211d45862a985670bfe17f455a837f000e16040d4884501923e460b68a5e88eb11d423e914e9e4310240204dfd903a37ee5df8a0a9a7b45842a98da9158608bc9c68d3d000a17fc6c4cc59049534f622f80c51bfa1262686ce53155201647964b17a3622cd208fc11f05b9268655b830d27d6207238bc681162d032e065852513d202bc4d091d509d232540408716947b14a447e4717a37e28f438b49a1a3e2203a065c66b096e114c6868081090613a43ab40a5896e114c0528483090a10241d4800906fe224406586f782d6125a052c4b708a61bdc2928fe513d201c470780a506fe00f41d446f7896e199415782630d2a34f47908751141e1bdc4bb88bf120e23c4496817f061a3e441a846f79e421d544078759184e1d444d48a0f0d2a12dc3328263055e34f40408dfb0dee228c497893f118223cc48482d7096205fc4f08d890a9e152c18584390a0a26d237bcdf501021a5425b8665055e098c0d891970cd64844975866b156e33a458d88771156171c28286f713414bae33588af11ee247c76f84b125d64bce76d868ca5d7114c27484ef1df6248c715868109c93c8634a84b70cca098c15780811e42086c8cbc8e311e2238445488dd0cd605fc2588ab7103a20843988c2701b60f2c2a74d3d81021dd43b88755141e3c8469e88f111c223743358ab69a7b020469e87749f230b5c48390d1156d3c8649788f3165a25da6fdc91d1a1b412468e881d0eaa246c38bc8df2362086234ac4b708a64bac5ea86d90dce19949d08a1304c60a7497f930d0e2e145c28786a10d2a37ec32285571e6a12148d0919713d20ee429285451a1a247487892f29bf712dc22986491bf6481c2a2816b09360edc1d4848500ea383a6fdc4b708a63f944f483b700f20ea47074717a61a4e845ea86d9096e199414e92ff0046098c50986e725d6114c77d8c951c5637ec38b8f2106fe0ee41d4803d007e02947c880750a4a151402b8203038a15e43248fd50cd22474979d2f3103a2efc47a8ebf121547c65df91bfa3e246fa979d1f124293c86229849b092e05ac9794717836e3c841d48f350e2d4c365ea84b725fe114c9958553074a0e8c9868c95266e064c9968040a66f0e8c2a984530ad2295c996c0991a454c36649869d28714bfe25b8665053a098c9d08bd50dce1b6497592ff2656394c9868c9525f34be4796530d8e0a02bc64986a10d2a1a740c985690c8a0b3c86e90f1261a2472995cbd51df6324c34e9396a5ff4e8425b8a130cca0a7497f530da2fe4c34990d19b0d694c7625b931188a6348a986c81d177e46fe8df88f4a5ff12dc96692ff1ca5468e8d180409bf7387428786791bf5394e25b84531ca627a297fc4b708a64bcc97cc05902d64bd65548fe4a5e73cb406584830012145c1d452eb8dca2f52966c453090a383c0388009258f27a48e3849aa323258c8c89274a5371bac6d85191a53646444b1875505660ac414f88db125e2424026891d05a60b5c4bb867b259a2c5496352cd8eaa258c15988db056224bc14f8909009a0b5c4bb86e5258f167c4b8529b9bba46464b1919124eb16844ba51918f4a25347329191242e2bdc46d922d24c3113c92dcf3b12b148b6237846b010e13fc46093bb12ed485e4b8859d12c54646251894ca2f3065c0204ae795ce020c4d9516389e24f9277ccef912914546676895709d6252a585c6c7161541d6474894f089e41d28a3c2d726d930b633d8c2ca26f0e1c894d34307b943de2a98a9913260c8c4eb50eb8c8a191c1c7441581261052856cde119914246206851ca117150424b40dd855a027406e90699d6e4c340205037834607c40e44ff1836a16027d7ceb7210e01023efc6410c7a328c0d28a6a8913028c01d893f1f5e2304834892f1fe241f4552890904de422c11d90b711b6007424484e9192604d4258817f212221a41d185630aca1f7c32f807f0de202bc06c87310f82152c2a88525086e125c062859912d640dc7468c590c59424622b90908913122424183a3212311643ef508b807a3c3448e507d88ca2b8a834c2a51a763fc63238ff1074612dc4344faf98e2009405182ab097a3ebc07c5063a0c2016c0ef8d830c5141862138d830c6540d62f3896aa027113c4ac50058176404a79ccf391e77006448e4f3985520acc1318f3392b225342278f3191e641a44604f0f840e08dc78780a303aa0102781c95913ca006422a809b243a155c3ef4d05962a187435547579a3a1d5c8ea4cbd85ae0c3460d8124973f0b5c1a2821310c6475400b891095d32efc0924a638d861b140b74a118cf247823a9c5530c911c06836849e83cf49a438089730ea6005c8978949002e25d44b6852517162084613893b0b2216ac5e3896711ae13a42a9867908b614ec29b8d051f3e012c9158c59001201ec0d181e709ca369c783803d15e51d4e4b9875312da24ec2c889670aa6005c29b848f26e51d4e2878679002e4b0470e90351d1242bc0988a568e0349a4380875312de240c5318947094a2ba43fb865b04c609ac13a88ed11aa3cc45084ae9802e25c43388525225e)))) (q (q (q (ReplayFast.packedGroup 6 0xaa414982631b3e063c4ff9187125e258c46d817f13d224fc05784b1003a03645ac872e92f31de46cf818f13fe304c4bc892f12c605fc5f0854b096224fa4bccc131b3e063c4ff801712f234dc511894e9a6f27fc0c78d9f182625e455684a10bf61b7c66485b50c5210dc2a487bf0f3634dc2278bd523a934de337868d05a6133407d9181040e313e33f82ce92f32ab425086df002e203c40987a5184e152c0bf8bd5124a248c48f89791241304e3bc88950556367c0c788c1116e304c00b86df155a203c45a8bd509421e9445889791165304e44a82ab031e4cf445b4be196b21efa3f9c03b0a411de64ff818f1b3e225414982a90d0a1abc8c387790fe60aac1318b5717c222bc45a932d11552f863358be111ee28f447c8d3702fe12c49e64be196ae19ac3428be11266248c4679125096205fc00e8689189e203c2928731254a27a25f0cc13158e247c2d288c896af249445b8935129e23fc0bf84b125d51fce33584550d0248742ab8b570fe6206c525868d05a62f8451187b097c350345f04b5788aa1a0490e85570fe241bc04d940d22d51fce22a8681243a19ac3298b5706120c349da87f296af155c34084550d6e1ad429285e5231647ac04d940d22d64a723bcc89505260aac1318d9f13fe2d5c4048813141e309c456890d10f6242c47a84b102fe15445b1843d0ef12d5e6cf818f23012256a108f87123a2d5c7c3891b1f0e27fc6cf8a45031e243c8c0880f0f922254492891f072e16f42ae4895831e2d5c52289ff1b3e3e1c8c08809141e203c3d290492842199444a8bf30046243c25088ad121a244c0bf8b931b6a020483d93210d6a081499b507b8bca1ac48eb82d3046e1914104907aa3af475c40a870306a60d440f4826f050a23d458788c69f0f22545228b57284219946cf818f0a7e3acc250935326da1a2440787c90f4a3e1c2948ae31cca388a7c3c94112663e1c4a7536d92ee14a44ab53539a3e49862949124912b063c5ab8a450cca12846cf89ff112a24844a58bf3116605fc2a587bf1496475244ac9ff031e367c3329421148a128444a892f17e62304732817f0a961f043d2926108d522564ff818f1b3e19945ab8a4526a6128444a8a150f4a1efc407854913ea0fc48c089ff031e367c3328b57148a4d4c33587a5101e128450a87bf1aaa1e843bd8a0f0a7e449422784cb07a2288c2d88925006e1ae244ac9ff031e367c3328b57148a4d4c33584a117e62254239936d0102206c525868d05a608dc1039180912b4ea4103853f27860e5c49288b7112a253a9e1c91f116224cc44ac17f135a152c04087bf112a08da9d4cc4512254db65f9846b08e618dc22780810d6e0c249b68d1d040a328c3058e96a6db0c24103853f046e08e478182e91946066a9a9c4a1125a2fcc45f902d02fe152c3e087a508d6113c48d853f12ad4cf66cf8a22a66f0c2465191f114bd47aea31851f00aa3ed26cfcd9f154a12dc8f54d319a6225da8f5cd9f05262d5c8f551f190a601c474b4d9f9b3e0aa45098b57096e47ae8f89150a0df115410386810c9241bc94e8e2b1e7d478636f8bd4a37f283c5634d2388aa348a7e6c63d23c13ac62ab8eb09b3f13a46cf8fcd1076325422991ea9f9b12dc6cf47f3840e1a0432485570fe53ac61bf8eb09b3f367c8c39095237e243c27589109b3f13a400b86df22a219dc7e64c97a30e325c250818f237e42545f989ff12164cdc45588c1116622dc45a88b1158e113c6cf533782fe4cac47d894d25d62502995c911089e05fc48e8d450a52152c3e087bd0f4a283c2358ac724220e5c47c518797e6063c4ff918722a23acc97f932b129a23044ac84a7089e4cdc68f8688a66f253440787a51cca11aa995c18f13fe4cac49288f71242248c329844f28a94cae0c78bf3265622ac45b932d11694cae8a8818f02fe4cac47d8a3d094e152c3df8a4b22c21a22995d32b12862504996c5bd1ef14cae0bf84a7185e2b1c986c94f260b233c2d28932985f206c4108a4b184e3d9c344854b0aa24b141f8852d185d4bfe45f892d120e252c4bb895702fe129c975c529186b30d4563518793fe063c29f91f125d6203c8c352eb977e23d448e890b1416231a8f8c53f2381367e6cf881ca3ab288c4a151bf840e1b9433d8eed05da1a9c7348a9c9def0b3c16481651ded466e0d48582a32f466c48e51619a6e241a68fcd1f12ed44964a785bd12ad42964d6846f205b24f41cb89609e0723f41868922831f063c7818f91876e359a781cf03031e18748b04f03831e4ddc5bf883a95fb06a49994aef98b22bf219dc05b03fd091e6b385fd2609063e2a9938d04122b0c22f9281031e0cec9a680052456282462c824b0b6a172c2ed8097279e1b7c123865d092608dc099807e848f025c6df8bf3041227fc332826315de02bc3828d3d0d06429447a8a251216194c18682470ebe292c4878f81123534f617582c695df117c03f8499020e151219dc45f0aa62b0c10493fd280a27fc02b80c503fe3e445778d832059063e2a9938d08be27fc2bf85810bca17ec2ff8e8d018a27cc57785db0ace063c1c8833a95df08240809124831f154c2b38ac317e608249fe940513fe360c9d186e5031e34f4332418f818a082425b865d091e0e9c01e818f02de042c870433b818a154c22f92810cd22fcc10493fd06120cec19e816d02ca) (ReplayFast.packedGroup 6 0x211c3cf86968fe3002c2f08007000a2e144f58309061a1eac3f88f0904c11e7e51487f7141e06347cf806b000e001400d89eb0b06179463c400b800e001400587ab195a1ec40c68e2f1f3d002e0c68f9f000e00146f4800b04d6280c3f8400b9bd22b2400380052476411c005818d1f3e2d3c32d87f7141e1e7c03586710d66149422d844a959348ec8238007000a006c4f585e50be2160c34b4a03800e001450191b68fdf19c467d400b831a3e7c91d9047169e196c3fb89a9141e0d140358007000a19cc2948a370d660c248db8ec11dbe1eac95c8ea3055a4c1c3f782e7159217a400553078a5219cc4008c270fee283c3fc8a4b09de34046de87430a954ae60c68f9f169e196c3fb8a0f135219cc76f852900d61acc2f28801184e001c002876f22c63ed434b93bf10ea362c4da523b831a3e7c91d93bd2572210c34b52ff89d6113c50c52b983fa1b8c2fd93ce82eb05d476d525d8cee293a91dc18d24763e7a71cc5530b0128a60c68f9f169e1eb20c6c18d145114f63e087a51ce106360028007031a006c29e4a29a77e001c002818d0016164434b41ad96c21eaa0c6d3bf000e001498e8007000a1fd451487b1072e06b42f0818d1d822d3c71c86e50dbe2c7c82392b9232649743cf5193889e2ef45634e39800e00143fa8a290f620e5c0c68ec1169e464c983888d089e38e434b865525fe411c10a8b1f0cde13d49a352ffa3264c1c4468673000e001451487b10fea0e5c71c8697031a3b0432a844f169e2b7a71cc44f031a3b045a78b33208e2dfc32986731bd219841598b231d461e8471c525d80321eaa8c9c007000a28a43d885a51eb528a60038005031a006c00a82470d2e28a46f493850b323d6a514c007000a006c1238069111a1fd40d68213145213a427a87ef0dca172c77686ad0d4a314c31e9147874e159a514c007000a1fd400d824700d22234227818d1d821a5c32a81ad0bc22d3c51487ef0dca172c33a863b268e28ac1c885670c7a45343534a29800e00143fa801b048e01a4446844f031a3b0434b86550cde06b49be85e0835b06347608007000a1bac0d680171666223434b865513fe37a45ea82150fea2c7c22784f50cde36c49e48ea2835b27ac0038005002a28a40d689ff1bd12b7e2759346835b4efc0038005035a395c00c8f5b04262b7c00380050036464a0d6c007000a4c720c6cb85000e00140c6829914ca1eaa0c6c007000a4c748a3818d053a06b40348007000a3d6c5c289eb13e6006c9df85a52602464e939854524b906b600380050036091c0d65147800e001436f8fed0f552d3e002800709424c445a7418d800e00149d5820b03192f061868265228d2d3e00380050fea128c9df48438b2a4efa3d6c65b0f5a2f042f047ad84c6001c002801513d6210c34b858f0b2e4ef451387ac9087098c0038005002a2e144f591930f5a289c0e3800b169e210c6f4826b1fd21fc28c9c007000a361c13a8de923261fc25e0c007000a196c688828704fa2f043f8519f8b962dca717c5a1277d37ee15488949b472d8c220854f1b461542112c225186b1c5400c891a8e2b454497f4225920e114c61a934f1bf6199438a8225090537ee46c892d117e25dc186896f1c5e37ec3ba4c359426467c4b486650566197c61a86f0a33f24b44838977061a194c9848bbf233d383e242840919291c5625b866508a630d438a82b5107612140c79148986b22fc4838ceb055224b422984b70e2a2ab42418485123605fc274893d014a12c4a27868112ee255c9b68c348e2b241c11282a919d624b49da88790362098c45f8613113e12dc5618aad163e25dc0bf8145061a246c707868112ae2b1c4108823184e1c0c1aa893d03de12c45b187149c1f12dc229864922e601d470783a301494ed611282a90aa612dc55680a4844b089404d93b4844b4f0c8f08224a787155c3f74225920e25dc46c8263117e02049da89ff044a24b40bf84530c9224f4258801d01b61cb45078ac712361a044ab53b5856a0b363758bd4858f0b3432082c6a75309c46dd5283929a13fc4bb5245840a3df28ebd02d1c46255a841c57d0c86420c9224a9b923e238c23288b1265a005c36c8933127a4a0c738866f15362c6a577c8e3123e197c25d88b1265a005c499844f09d639c433a8b550f521e94381880f163624f410a867723ae24e47cd88cb061238ba17ccaef18b217fc17c5353892a05ac9a6533da40e4d340b5849aa66f12ec32f532d927e238c48f84651162243400c893325d7113c952c4eb0a522d528ebc017126613ac227867727422a5c4588b550a4a3e6c48687cb06664efa8eacca12121462e1698d32992f22546cf8293192d1bde1028b1320da1bda5d9c2ab040a2fbc6be815f1765461e102901d20a248d28c0c5531ace3c9e7938580a2d7264c1db81a50aa6376c9c640d38966113c275865b01a611b2895c2f70b961ba43535095881208ec8ac847f0a39412668e912b1a8a425482445f387a217cc2d9507b88ae0e8c243802f0ad941be445801711453e1e3378909002e23f275ac67f1d6934de2298c95090a0e942904c1389de13ac483869511f52f866b383b70aa6370c0db927292f314fc47a477992f214943bc889505520a4c4ff86df0bf6505436a863d0cfe444c915805716b340ac9e78447007e07fa3bccc1312f214943bc8685112a)) (q (ReplayFast.packedGroup 6 0x3941be40a785ee0a840ea819518fa1774206806c80e30bdc15080d3014e08245678235012e01c40ea8a9d008241642068b7d133201b431e8c7d98fa3be41ba81f1036a3d6e2bf93330c1d3be60af914b245531f61be8377036a1c2c2bf40a781a60bdc15080a7213a39544cc840d1f5e04ec5168ca0814f034c029901b05ee0a844cc863d0c8239547be80a719424b4c5164a038c8e41b424d446188c6118402849d989d623f2069c6e90dba014c50180d30c8a0814104805520da4dcc02c92071049034e17b82a10d261a7437486dd1eae014c56782350c921d4c040936903aa155c94393a52342465482c8fa50a4a3f2440e88210f4a29e461380d3117a3be44aa8949094e31f2069cf5b0b3627644a980d311753d6e5378f5a9f9344bc48991b912e2166c4ba4fa5897e1262501c2a10c86191c22f8f7d14062b3a7cfc59b12a532260b68c889eb744f432d4ac58aa63df202ac64504124812029c0551072102c200840d00a62b140284f578dce29027a4c5e912d93cfe0fe81c280a7026c22c848680a301440294ac58aae115c7a44839854234ec75b91a280ab0a843228209271a015441c83a3081639e47d780a104523cfa41cc0550c8e0a8461e85d903fa20e42068487014208a485a483980aa30f42ec8e7905423ebc02080a10046497a02ac2090c8a4e3432082a1149e015461e8ca1107217747d781d501422b1241cc40110712b1656285dc80ab0a841d1840b194217747d781d501423cfa029c05500a6001241cc2090c8e191441c8f49a0da0e3a79fc40b00822b160118ac49e1f17fc2fe80049e1325cc5fd89749dfb1b845024ec1802e254c748866112521b640bf90d9215a25ba751c0e1004527664ec89429cd70a446be4e578b2e2322717c63f187e37a624c8d57817641b2663d20726a532de2e58ab4985b02bc6634b9d924a2e162d0891e800319dc000855f18c92dc610d8217024e355a5b0c28f257e324c7c94b4f802e248a58fc60912152c0e9bc916b034a264c4eb816904ba0edc8d341ad8a8615040d64a69855a29a257ac409157d2b2688986d108661b4a3adc40b09011826304875a93d7016c1a049c9872e22c23e2c6510d72272435b460985da081c30487c508be3f543d5807700e608dc32e909a8f57081c616475b840e1ec4176867b0f56472c3ad483d955611b23adc805040e0bb433d883d007e00ec28e875a8f571eac304845f100a1f1436c86e7040e0bb433d809b096e1a5419e8b7106820b3c02d8077196d216e1498236900b18243e286d90032210c7ab8f3f1b4e4a723d5c609040e0bb433d880500e647cc41e46098f8a1b943d8820705da216c7c986090f5627ac11b8a039942029a4f5c7c50f56182442d8f930dca081c17682a9111a32848ec49c98ce617b44a9488d83aa066a3d5c7ab05da081c30487b10cf6472a3d5c20710b63e4c33d8de70ac21eac42fc45d0c9118263e2885f10b63e4c176867b0c123c3c2058efa8c13081c167865d08a61204241840b0c11217e42d8f930f8a081c176803f0076175c78786bb0cba11549608f351fa9216e3e286d9040e0bb433d884316051fd67a485668f8b0bb433d86a90fea1f1400b88438a1e00623fac2ed0cf61a9c354840d0d2e081c3fa8041250e01cc7d247f5807604fc41e47c585da19ec354820716051ec610382ed05563bc411b853f013a024c35d47ab80aa014c028818c8d77081c176867b0f551ae635d86350d711eb63b78bc68f573f24436479f89d636643b7caab137d1a5e176867b0d4e1aa452b85e1826a4a1a00dc5c31991002e0bf84b10aa1001e17e86a6800b06347cf800b1eb6168c98081ad0d2e154c00380050036216a283c507089717044fa441b8ff20d1e0358d2e801727ac00380050036002c9808e390d2e06b60c688431f3d002e3cf9047002e22340058b1f031a3e7c5a787ad0ff2292c664800b0b7a2c7a00ac7f914fe09f4735400b800e00140c68f9f15ea001c002800b0fea1e7c82386770ab600544f586db1fb62c547d581ad1926073c0e241ad8f3e411c00380051f721eaa005c79f208e005c44684eb0f3e411c0038005035a001c00287ab000e0d1c00585e1031a3e7c138879f208e005c446844f169e00145cb865b01021fe450a8a4b08d6106c3d88397277d106e00387c51bd21e7c8238017111a06546f3823b173a2c7a1a3c79f208e005c44686750f3e411c00585e1031a3e7c00b888d068e113c0358efc868f1e7c8238017111a002c2f0818d1f3e2d3c00380050ede0c241a38b1f0cde1eb43fc8a1514961e6c22587f5089e13d46998f6725961eac344846b05a637a45b0867f07ea301c384830b01f62e94724841b1fcd112e0c68f9f068e2c7c3cf9047002e002c2f08007000a006c5c28453147e217c2258ea30a4a2a221a3c79f208e002c2f0818d1f3e2d3c003800500362e1472b8b6104e2196c4008c27068e1fd42298a3f08963a8c9df852502fe2a2455784e91f724ef21a3c00b0bc206347cf879f208e395c5b0827106122d3c00b86771406196c40187031002309c3fc8a7f111a36bc27589c906920d1c2a585510a4a3f4400893bc93931e7c8238017001617840c68f9f1cae2d841388309169e19dc4e48a0294532c9432d4a03800e00146f487c505a2045417582c88fe301ac13e81248f3f28a43fb8a0f0fe2) (ReplayFast.packedGroup 6 0x1e94525846d1ec634cc04282dc90fb090c26d82af068a14fc43e8939126624f44718935089e081c170801b0cca08dc40784a101021e94852487da5aa3a1c25190b5023e2f1c43e8d5512de3c8c3d2880f193a0b74699411f889e128c74387c10f7e1e94525879b23ae26fc7b18d33099a223c08f52d58d5e14a411489530b3a24ca6e3c6af0a7e4c046e3852925aa239a980c6af25aa23826e3c6af0a7e371c96ac60925a70aa495fc6f10cc14ad649c89350b0e24da85ac9531b9316744a74dc791ce23b433990750f821ef43d28a0f156e237414e88e30946372435986b71b8e0c249af4dc98ca22e4c4758b0311d1090e29f84e90a3619ec30490b504861b9436c86a11b92239447688e711c223cc22786730a5241d43df87bd0f36283c2668ab701f6237410582cb0612305c35c5075978e238a6e4cdc90a7e146c12186d90dca42d430484e927423cc495a8233089e4b4c4948b55117508ce49188b5257e129c0bf86390c6e152c3e087bd0e62283c5a590750d6e02bc105829d04654b4e29f84e90a36182485a82430dca37249d086d91e624ad4350867b089e19cc9608b2f115e22c45e387bf0f7a1e6c50784cd20ea03ec8bd52c1942a1efc5e38a9aa0eb2adc83a4f31925e2564460844f04f63cc295ac52912a6459c45a5169a32a24ca8b3c5291246222c297852d1266021c13d817f094e11048ca8a8b0f820e4c3aa92d49e4724e44df895c9b934e8429f89410a36090c36c894d0a5219cc3728947216a1a8433d84e91e461ef46e48a0f0c6e337c3594f238a5245a26e4c53f128224843df87bd0f36283c56388fb04160a7495a8ecd0ca2008c99d894496df1e6c5078ecc8a7b0b3c16481650681090e85a853f0a36182427482430a7a1c9e6e48ea9042a197c25087271242250447d88b3129a2dbc56347278cbe128410a8ea91b921c9c470892311ee22bc497844f1ce219cc3298bb88e4f41d499691670ca60c34791881d10422efc6138e9310fa35542a5817f02ee22a43a6872701653c8e5638ab70c724afa29ec243216a14fc28d860909d23c8c29e8ea90cc20a7447b907591fa23744558ba7889e2d523cfc7ad0f3e4cb23d6c8b720ea24923cfc7ad174e23b43cf88e6974f0e5c3d68ba712461e7c49447ad91761eb445a4ba7810e05fc5d384728a7b3aa429e8f23048642d429f851b0c1213a411f92c1223608fc969844f25f724cc4a892f18b22254a969cb2f143648ec967cb2f142a1efc5aa917ca58322ec45a88b1089e2f1c6138b2aa2cb3284353453d8a7e146c33082b31e46090c85a86090cf613a4902823f22ce194c8b28f0324060c3448f88e1115e14f45e35165a2ca4afc33986b7103a20843d28c2724122cbc6cd8aeea57f239c4918b551169459631c844f0d6e24cc8b28952a2cf25642279166a40b2a5c7748fcb86660cc40024ee9952e3ba2791c243216a14fc28d867b09d224844a0894716ae198414e82b311f645a43de8a0f158e253454b92f11dd31b4c7e58ecb8a860012121c53f0a3619ec2928243128214a44a686d325e2085454b8b579262251c2c889448487149485a853f0a36182433d84e91e462fa43fd86d303ca0c24199800513ae18144e5852516ae3aa4765844d0c6e113c24f88e7124624cc47e8953116a02bc97d91951dd2090a765d2050f52285450d87350e061efc904923b02aa2cae45a88ab165622e20aad2b9169605fc0aa89e11d96154295cc927124623dc32a929d8cea4f2291dc95312062594595c6551655482647688a911c246544715205a3b2446a88cd11911d947665978d209e4742d429f851b0c123c8c4ac88f31d5223048e5ce71236f28543df87a9145624fc27488c1234637249ca8908a34724bc4b891958882002a791c53f0a3642d4304867b09d214a40194b578942198c933403391ce3c5c49984a30a5e14b4491888b147a3c0c8ca8953277622d4043817f150a0b4c16a86a70b962d5c3388397151600cc21e8f22a32b3c0c49984a31246222c2208661056622d4043817f150a2a2c16a930aa26b254c889c591126543ae6138d98a16b14fc89c851aa15b14a443250698a52300a824c51100d1411e09a804081330264028501b9f8e0b2a7f3c6811f2a0ba41038705059d3f6e868920a9fa3412448e4da19e9e36820c4d2d30311385e040822d1c2e11b27e4d01700ae44d277cc15d028531f624d9353092d2ac604d805090cf15a42b38197074a010237bc5530ea6219c37b445988b2115c028445f88ba117c0284a03a41200124ccd20726991bde37b8a028d273e7c4a745e38d1225da2eec529127d08a64b18529129d0376893854881a70c7416440a7863a0012038c03d00760bd404e909d0bc50156038805505ee0a840fe86e9153a28b409d92ce80ab0a8417b8053014e1b740698f69213a08dc9d2942b0412015483690ea81a7014c038809d14ae50ac0498051014e1a4c36e82a101a60bdc114906d08ba0e3c200906901ba039c24d4229812601442ee82a104522ac411a870b2296191c42fd06d0b0a322411042298452217a2eec0c12039029e150807101a6014c2ee80a7040a069453590248bbb0bdc00b8b7d081a147420ac13f213a3282069c6450aae105456740a780e2034c0ea81950bba1034053863d1331034e17b82a1047a08d404e86411332103402081f70396))) (q (q (ReplayFast.packedGroup 6 0x19cc1868ec88d7b14a44a0463b92a2113c4a246279266113c49844c3929e113c4a143e1919e113c466436b9166113c45a41bd89460daa019c6e50cbe12dc01940c595ce266a019c6e50cbe12ec37280330cbe1284330867b0cf219dc0de80c505262dfc1528c9721aa244c488891d07c2130c45543e1988a0f82261c8f709d64caa1f0c90b06d713ac8c940c58dca00cc33d86790cee06f4062934886c313ac9b040c58cbe12843348a551e2e24743d688f50ca6031445988b51392113c56f40c591ea0314487844f1221031646f8653018a24844918215977239c2062c65313622442019c6e50066031477681bd269100ce3728f1706d603143548c571f9e3bb42e881bd06c211341f08361089a0dac54e86e5018a1aa417d8eed1e2e08548cb93bb1f9e04cc16985d100423f4431380330986248c47388b5150a2502313c6e5018a3bb47e7836b153a1aa417d8f170cc2098c10a919706c21744099844d00423f4447a863721e209048cb8bbf217901fe03f80508c4337b4a31402180421394270842b07ba155c642436186d62a7437280c50d520bec7768f17042a43c432f84a127763f3c16981bd0c42189c47a865306c1189e479894d1cca4f4450b922c8c430dac37280c50d523bb478b8fcf18ae17440de845907c3121c5ad8f3519090d8631d8a2b11ea2b5448740c5842a0dac35e86270c422a7409d81350ba626e40de85d10dca198432f8727053233ac0fa836115ba0314247919a818b21141f08d09000a05bc24980c520191c9e372865f09762e8c1b585d3192626e42748db3143245ec3934a198dca197c25d8ba30cc2286415a517b89d200ca6d9c1bd11e625344ac88c123964d4235ec36b0ba6324c4dc81bd09d21b9432f84a117461af49dd8ceb042a1c9c01988f3129a3f4473291b7245900ce372852900652fa62279346806700cc4a04aef8da205b45f446bd837a1af456e4a1986d606f45d186e50ba6324c54e8135137200bc5028d510f5a45ec9a249bd96aa22e23d6c2290f5a250a35ec36b005e2a7409a86e50d7a45ec5028ba30ba6324c0de86e5137a244c2d288c6937b2bbc49846bd97461b94330826306d62a7409d85d3192626e40de802f09d24cdc15a83790612085480985e51e1e0c747ee93e326a2513435e8943119a169449846bd8d7a113c98646bd943223a41148db30d7a26f45974a199432230c2d288e2943328649e488a6943328642d288b0a89b194c9a853e391fe4f4e46285a511f1404e9e7805b0772466a5d1c6e50cbe1984131836b0ba6324c4dc81bd13fe0a4c3048b7f157a085425084e9192e2e8c86a844f12464cac45a4fd1a02625325d1d0dd21e2465c31d8ba3123a3f441208a3c9fa34374878873f103a3f429ccc2a9046d0dae37286a50d4e05041b5939900810dae3728661028200fc9ae8517080a0dac9d1824316fe0c020dec6e50b9651349e9863d0cc21a943538141039e0dac0208409080a15bc0de93a295eb2bd435253d3a89a172c2b481cd0dca4f8c9e98660a89b172c37290610b961b9431e86a526ba4e4aa1fc1e303b618aaa15c5ab11c53e2e33f86e11f150ae602b82b8a85303ec163436f8c5a0dbc314542587b20142a0cc5bd11a150264618283114e35246a382632812231ca06c20b1af9502618c88c6939327244594f279e4e15f2949c2a7252538f63cd8e3ca7fb117c7bd50918d524244353516585fe4592752c5530552065455a81cb03a23a923ebc2a51d2200642a98bf30046117c0ca8c3d27fa40dc4e68dc3225a190491387d70c1d4fc68a8936d1ae93a960ca8ea48cfb0edc33e47018c121c045ae4ac9874215b23fac5291ae902e605c92530fea0142380c6d303ca19841498ac917e218342a9845f25021c029f5c03f033535ce3528d730d4d4f9633d88dea7c732dc2e589ff0dca5014831d06120c607fa6fecdfd158d4f360ff862ca787082402853bf813a0a4411b5095a12a1aaa04bc09700a12f2e2eb8bcaa77b4fcc40e53aba32a05fc262854e8fc71f8c5c5512780d225044a293a1224e22cc0bf93aaa76b16444a353ab8a52344a8bcd179046908061bb837d03ba0802107c20f00a149d6217816b0009030e06180509b83258c93a8dc119460a744ba93a58b4224fa651c1a519463fa48288a6aa4eb06942ab857f1e1e258c93a832d123949d649f927526be2472839c29b20e54e36232829d15c619929c2c563090d4df6141826904f625d4484892f0dd63c5a9a9d44f1b094cee22f8752a63b057c0ae826093d701644f553118cba1262985c6cf0da221c40b68004a6130a5453253078c863c34116848308121212980c09f0282120a96ac3b9240e3f9285ac05900b60cfa7b8cf7111e541de27589589ee3182448e4dc793463fa26aac6d90a52253243ec44f12a6080e6e48932809f1f043df87a5149642940278d328037080c042853f11ce23b447488f310fa23c400d8a8d901e1e944df88e290fb19fc36c920511c6162c4754203810a090c101867b0c1223cc36c8fc084074e8410182af05523552174c20f1ee1080e9d080850cc2008c43e86f11aaa081c9fe90b7032a154c1748a8d0396510483b82029aab23c490487bf1496457a43eccad1d2223ca042c2430a7e371c1a282af09b621f465686651c2221cc47388ed11e2238c25088a9089e14a45e387c10f7e) (ReplayFast.packedGroup 6 0x201628788051df50c0609e81d304620c02402c8050a1e284464a48058a1e136c69180331252201433c8695096e3bec64a88c91cde027c6f8859f1249348e4028ebf1a4600cc00b8971100a23b433c850f08aa210c25e84811c3a0254028913b070a0dfc29289bb0936240c05789a09d7f12dc737c50f08aa19e49734d23896e19e428784550066120474481091be2348c34a94110b0e435a732c29f0cc9348e33c850f08aa1204744810f022244ec691855706fe26624d0c65313412a5646d85ab127d210e54a801721e214fc25b8a95002e434487888430cd214fc22a803309023a240848df10d2a19c487a4df1874a295c7d04b998ce223ca54acb99169d1f2e3698a950f9636ce1998004969f19b45a74b998cea00cc5cc8db30036080a178cc451926175c777407784160cbc3fd86d108663a6c7c78c2505a20bc403b81149bdb19c433a89589b6719d46d1c9331aab16ac4674d1384f2194c65e479f89d614a43cf4d0999da32167a78b1a982725344ac92ff118127269338b2f08d6272445b4bc5978a22bca0788a8978b2f1413f827b11912f16470828511852e6633a895296ef22fc597894a969f19d44ab4b2b92de24b445f919512792b8e2c888ba9437443c8ea87268e0f13ac7388f230c774fd445b4627a0ee25320aad32d1261006e34a803300962d5c0198695274244e4025806900361554011801f0392055422792f10c4d05569d08695227200cc025806900361554011801f0392055488c863b116a13ac8ec463b9ce244d20aad3a10d2a44e4019804b00d2006c2aa8023003e072489a8a150f7e286c025801b0aaa4e84011801f0d2a00cc034913909d648240aa88bb11622cac5e38f170a522dda0aad1390066012c00d85552742008c00f8a150f7e13ac90487a90e061cd450d869524ce01a46428f17257248ec8ca92cf265a055433b83091f35072649388b912a225944a2863b126e0ba42758ba2803f510415492448037072400f801b00964d0435791392742012c00f823300361a54034845f035e014402d80570776151489890a10e0d0726025801f0466006c34a80692742072436c8677035e4d049ea41c9a1ba25344ac88c11fa223cc275929c803f1a54019804b00d244e49d08f17053a3f8c36c84a100a2182c184801f0c6e07243288ae312b2230449f84eb23461f043d28e7108da23cc547c08122ad07264938937117225444b2894512d611040bf852909d617a42a88a910d71007e78b86d90d2a00cc025806922724e8400f8927126e22e44a88965128a25ac220817f0a5213ac33a85e91fe5007e78b86d900660724338801e839324fc2c88970803f0a74028860b06123f8c25086950066012c0349139274245fc35a881b10422a3c613801f12a622ec4a3852902fe3d3200fc695009601a48898fe30942012c9d08695006614a4893859109d62e64458401ba272006c9d08033053a008c0e4901703ba376c028401b80361a54019804b00d244e49d08233003e2d3c48188f711fa22ac46e88f9182639c45d1caab23292d3e9d09139009608cc5c1801b003e1a540348b4e97074e0c9ba88e0969f2d3c3ac8a1b17711c1e01980691fba433c8bf9321103a1e945dc4233a742008ca20401f8d2a243a00dc695009601a489c93a10486014462286d9003e006c490944311f625044a686751aaa2f1200fc0c71705006e34a803300d2182436c801b1a122e8c4a9888b116a256400f852f0a5a37c48b3401f92b219c44a8865112a622d404384a7124609ec0bf888b0362482c1198d13103a13f428084410e62036c383801e97471a540198069089e13ac33a8e7105d22e8c45d86510a5235d44584d098db21a5403487a1141e342445a88c1117235ce2948c488037239c275801a9a131ea439a87a1141e1b64304869500d23214491895112b22d2c42380af17063c0a642c033089e13ac5d1852916aa4b044944c458cf63f025d1c69516ef1b6479842e99172254473788ea8097154c02582e900a2012c3a8867b0aa64e84019845d076e2c144dd8581207a1c023a8c67b0db24812380cb1f0c1e0164412404b8aa644e49d0869500661d442c08d67207a264c22f80231d4a1c0458f849f16ee014484780791fea012c5d14b77a772209432480590cee4dca174c67b05d11d4601986952742154c1db89cd032a2ddc1dc857f00463f24131829d121e1d445a7d44511592b7e29384ca8ea31d445078033121e17946228929115e238497f8b4f15bd31169338759184e286c019890f122e21ec48688ad177205fc00b8da312392dde34a8553076e27340ca845f00a20ee49d081a5036e198465a86650db2123c5bb86790cf631125bbc6d90c920ba403d8b77188b242c5d1cba3142a2ee6488890f115a39c446f4ba38ebe23d49c18ebf1e651c062f28033163e125c34a803312522a3c40d870115bd2c7e807922695bf24bc33888f70ca62e2c99085290032248a380c6d90cee1c04493920512151c0625b86770e021b6425d88af124215c400b892311c213ac22792b90ff6242a56ac6511ae91c0601986d90e012a3e50a84bb115e248454789231ce22c7c4704209840a08248368f26951f005c00c890a950b154c5474a1987a23efa50bc4b1115926c639880d88f5b11941cb89c9126639c447140bd800a02f41918f5e8e4f1a9c6298d728dcb)) (q (ReplayFast.packedGroup 6 0x397c481892911aa2f0c47682ab04da00942518655089e305450889650caa037c0348953128e02046578c2d01e92f0e13684f50df92ba6060829f004a4b8c5d990c68f8b25c40188953003214a446a87c504ce2f0a06fcfc1120628444b286551f2a23b4775892901be254c00b920312e2099444b8c5f15d225ba62fcd7101bf3e544768fc112063bac49482651f9228447298e1117aa037c79d8c9512de397c2748c5f23093fd62778b1a98bf259432a8e53177e317a775c4bd1dd53cee4b289030caa1b644b886730a523cea7e4cfc914224e3c4b24fc9897a114c2408485010213a47e4869512dd3f263428fc91cbf25bc3378e5f002e254a7e4cf9511da3f044818c1b184224a27e0c4bd1cc93efe0608e529f4313bc8344f9b8562321a7bac44f1d1e34ca57dc2d715f53d3e13686fc95d32ba47504f4d8cde3d2e2778bfc9e7725c4481920317864a220c5c0c1053e082c012825b01ee03d4987809f0315049613281249d2f19ec48b47b191da1ec448b4e6d8cfe4812508ca110976310425d865f17e623b406b890312de284400b89530cde1b8449482651c7f13bc37e40bb81764042508cbf3142135c601089529423284460dc4bb1dd5284670880d7120623b449482651eea25c4018845f0976225c1598c1b0c7a19142a98a110176126424d8125077225bc01091ef27be151260dc2b301ae117c25d8d70824b049416b8c1a9ae335c44a989171bb749e434092d522e637561db8c7c9ae3240c476892904ca3dd44b88673146a29fc026891705ae25bc33d8fd522e60edc79549f3a77a2b1a4ebcb1b178213a46ea4211876e4602018c06b12da25c4328865312ca240c01880d788be0a7c25d8d8f132a0ee442f816d01ae1914108485f8c1641b206bc4bb132a0ee46c7816d0422275c106885e806325c432989030ca2259401880d708be3d2c2a9846f065a245a237d22b2666481c2374635a0aa0c8c2c0899908dd035e4b88653120619444b2806b12da461c06b848d8aa62c0206bc9710ca6240c01880d7064619444b290550b02266422f846f84ae3ea206bc9710ca22594329890300d625b401880d700b6015c0d381e523b60cfe0638a110afd035e4b8865112ca194c481806b12da461c46a88bb12520a1449c801d040a00c431a8947095618dc0bf80d7067e03244f9845f19120edc2bc914f26ee192404086f101b619e43978d7112a5035e4b88653120601ac4b682930c124afa018c635128e24e445d84ab12e2194c481865112ca01ac4b686371bb638fc06b8293040a461c52f860b1e82479c46a80af091a032450880512006007400281891d2e19246b38197262a4ddc1c883a1008211bc4948031050a05fc11b80d9010239b4397446f85ea0dca06bc97100d625b46ed8635128e24e445d84ab0ca6240c32889650c6e23b422f8f4b010e00642a98d6711aa160400e827f1b0a069c1c8846f0f521cd406b80af244e127a71fcddb12e2194c481865112ca01ac4b68aa508be3d2c24b849b0aa6331a6edc9710ca6240c035896d1bb62a9445d8e3f12e23cec7a5c06b12da25c432989030ca225946f88ae09e77194c481865112ca154c8b58d849bb725c43288965076e18d4329890300d625b42498a5f20da23b46ed80190af249cc5704e3f92e219444b283b70c6a194c481806b12da0e441d5855322d638fc2498a5f24e538fe31a8947127212ac4b88653120601ac4b686370cca2a9413188ed010e38fc59d463592e2114c035896d096e194c481865112ca18d406389e9093610bc79d85791bb605b4002832b122d3cee4b8845300d625b425b8653120618d410686650532197c3788fd5122d1e7e0b6922a8c6b25c4229806b12da12dc328896514224b548368c7c82eb18d47a54019a7423cec4a3897111761e7c65a896f23fa24e40ba89530032245a0bac4a70a5239c450a87a50f7e203c2a581751a651e7e4a388bb094e084c4b88929122e2a7c29f896f12a6006c3cf4f3b92e20acc15788bb12523ccc4a389170a7e4bac4a94f338d2a3b22798c4b727424b34777c4b714253bb6010864f002e3b22039c07300a13b2625b8bd50cca3afe15786f0991b193c25b8c8c9d573c3c2c1419fa1ce067c01f939297072e0c45588dd04f623da737c8e1061a23ca72ec92f11e6347c4cf43158d020c52646c64f0cca0a745098c71002e0292415c45b097602fc415464fa74208263278ceb002e006403482091be2465c010891d12364bdc4078bbf11ea237c3298c8c9be30a740118df09c3b0a746f8ce5d161e07340cf48058afe06ec318420980d237ec32741138c8a0822010cdf10042144c28a89b9006620140348017003219e42a985d70ace4fa43248113240e4dcc1bf8b0682274fa400b8e1d06fe044c9b94e1da7d244a4028807b09cd380e00b8f3a9be3005c019880500324e72691c37d06ea057c67e4b05893239f40784aed853e384251cc65318f5147e46384638b562432010c033100a005c00c80212739055600b8019122e244c2ce815480432bb428f8463100a01a400b80190cf2154c70192810c9201ec2728a390042369c9c54aed900a005c00c8aed0dce29549a4451f900a01a428f8a110cf201449f48df9246e1372508c55700a1147e019880500d2005ca12851f284e47ac894460f876e2c1228fc42d0c1e2bcc02b851f1d55) (ReplayFast.packedGroup 6 0x3f8c5569196975f246c6a2911d1216407c46f8b9f1026309c5dd915d1159118e88e901f2386246c23188df121635145cf891b122644c48938baea3871a54231c8c71226118c40a91c30066167c48b51c3a23a242c80f88df1a8a2e7c48d4463a03e237c5dd88ad223a242c13d8a2b08c6246c8e8821688c700cc2318916a23b3564166904c9ab30abc5224bbb819e035c6388bbb1ab21bac8264bbb98e2231c80f88df11ea099c6a2911d123643b45dd511d8066447280fd01f0552033c28f891700661de448d501fa03e3bbc463501f819e243444a85ab122d3f363248e098aae2ac26cfcdbf04c135166a2890f096e382447a901f122e00cc48d84ef1222005c48e8d45121e11540678d9f11be13a443d865f09061bac0408bc11215382680f89170066246c2778911019e367c6a2890f09d212dc64a8efb01ae382429d91031e1e3f3412a51b78722157280fd1b7203e24728dbcd45121e13a400b891109de246c33b86d90d4a37bc354513ba7e61dd288ecc712099407e6a2890f0c26407c82650e781ae23d280fc6af0c263cca6a2c46509d644ec8e04bbba3a22ff2574ccaf1035033e067911e951f12ec57447f5951e11b2067c0cf00d2244448787f5121a128c5dd93770dbe247429490e697772434067890f094601a44888033123643b43fa8bbb1216237c684808715da22b23facbbb019e243c0348911089e245447a865509d61fd49d3891700664dfc48d47f5a23e1fd448e890d203e24523fac90d019e243c25180691222245429487f521ce245a5ddc915274e245c72d88f50caa033c0348911121e00cc48d84f521da243422784a3183622b44ff8bba8feb13ac3288d450fe93d2e8aa8e52819f44748d88695096e246c0678917155a032c48e40cf948a0aa446f869512360abc8e890ed23620acc4568263122a033c00b8f4b1221033e48588f50caa24748cb85ed019e1ad28d8c4b71fc5466e922915723271554558518197ea46528bdc6df1e2d459e4098c2722bb465448651419ca61212065c4b700664e845098ceb1706032a5ddcbbb11bd44ee0108910a263243446f90ed1236267c893859d122d449e486880f0b4224643d2855b191a24442779127137e285c638890ea24f203c2d089191026309c3d284ef137e243c63888ad02fe152c29491e1123944662a99348957f295c55f50a180d64282878c6af21e1443e01091c2883f107c5d250f5a78608ea873c4eb0066246c3bc8915121a2fcc4ff88ad121605fc2a587bd141e312448e901fa82e4e423bfc39d0efe110a559c1fd0dc60c9451990d71566057480f50d7864a0a541ba50d593ce0bd49494507810201fa01bcf670a0e1c2401b8ee313bd433e292849522ba1aca0c0cbd90301431e2978bd90a953cf62978f3ca17b43dc7ac50a18f463f767ee801721e1427e2ab91a0a11f102c2ef507981860406080807ea0db0a543ef50298906041404a4fe792323f9c4b6893b24d216442d589670ae219fc31e88d7049e45ac1958f5a9fcf246433f8975120a1a044aa867b12da25cc2dc85e91f4137a66f4849680731b6401c4cbda36211b2617c66b185d319e1338cbc8eaf319c3ab4ae981ae2ba27edcfe70a7d01de00b8076975319545d44fd38ce248fa1c1c45907053d563578fda9783194c5e04c51a19e31427a0c653283939ae32b9140967f059c59f4d3f88ba34fa6e7c4af155d34f6085909e992f08149df460b840e34f222bcdfb192d08361028e6a820b115c6e74051820a0142080c10100a1042e0858050812302440284095812a0142049c09300a10446088805080f701ec028407580ea014203ec07d00a101e603c8050815308340284009801202a2055c00901550456004811487c3035c8c38299160637c2063d069040a117c00b80c70a861504807818904423d040ed825b0c1612449298c650cd21b0433f8a8706f60f82063d069040a117c00b80c71e823d5412d860b0192494c0028a0918ca3f4c76186d50cd244cc37186df07c324641f088ac976b23642d6893c87c301ac81488cd07c223245928bb495c72b8c4584f55866e08827a0c205032a06847a08f5504b5031e02d9069040a41b40638f4100a20654a2881aaa0ef13d4487506da0d2008c02d8059040a117c51984991f523c540ca8235097e505c8fc5069840a117c73580c1166e0cdc19a9079201e3ea40d5944700a140f627593aea02f021c6d04d9b9b362302808ca9f116940367a886b29e77037c45d4d9b91623cec6cd500385d225127ebd36712ed3f2673788dc870749cc1c18d849a7f34fc24b41ad835a4fbc0c64dd78dc2375a7b4c09f097a03c279dc52911692f0e1be8bc306ed3afe27f8b2e9ccb199475f865e942f285c4864bff8c160142083c10700a11aee23f8bff1f65026e09f850f01361aea72fc40d06ee0dd409d81d1008135c633b8b7d081a1a9a6adc6451e29317e2a980b91e292f0e0ee9002942319dc0508b7d05463f5c7b48c928f8b154c02a8ab48f63014c55a46e580d62c9206fc4bb01be399448140df9ab62f0c50880df00d2259411f86e50dce480c3e287b08dcb356c4b88c5f01be251c508806912a6113c333826305621b944944d5b98822f0a62fcbc31422259432a803112061b646ad4bc39c224e8414f82b1178530b69b0895c978728444b2893901be251c034895312de)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d468d89a308be357c12b849b093e322474f91f70d0a069c110900f084a18a437780d70cc612dc8059299153e2eca12bd15504ae155c2c24d5f9a36268c82c8e9f08be16d43428f432896183c2be85830152455431e8d5f2232069c24d90e90cba18aa7a1c9a31e8641660d285829e8746f45af4d93815e03046c9900a9d3f268c74f860f22a93a7e4d1845f16be346c2da8685093e3d0c54384251d3e4164a0c85ad28961bac3144e9f8c8a3a7a7a1c9a30d0a2d7c7a1905904b6506414c91678b5a512a7a1c6450af937de0d38f431bed2d3622f849e93471a1468d916728963c3c0648b5f1346470c8fb8b4d253240748de49a381520edc2d685a1134623428e1cb5f0d0a459ca258d1b1e1e032482c91bd8b5a50625a6cb5f0d0a459ca2584af1a3617ec68f8f0f019219b42f292cb04fa13bc32d91250fee28bc50783b70af6277c0548b4ca2cf346c78780c901ae198c22f900b25320314105832d04b6098414c857b23ee126c54f84b71765457678791318442160a893c10b058d004e32080129ed7413c8de4d2f9a3607f47b54ce78a7614dc0024cbd8c56109c3084b338b7a256a42bc6df281617eca0a8a530c520cdc2128b328cc70a4c44a44c3810e32f2114c6570d0a512c066822914fe130c1588857055624947799298898708a4342944b0cc637740349125098634ba331c95b019a1a1432a865110ae339a114c6852896449c40d8685289612ec4ad8d1b1bba01a456e86630dbe347c1148c4899cf339c68f512785662b72673cd1b0dbe339a88ec53f0189443e1949026a1db3c3c00281f50c55439e1db9154a193117c24d40bb88be126c24b80bf01762662861c405088d413622f900b1aae0edc34282631b8e4e84a2591772786024c03f810b122519668058d1b0cb228fe05f8f0f0c1e4bb232cd00b0d0a458468d85b5147e512c1388659124a347c37185fb1e3128fe22f84bb09351966342916104e219648bb89250d5e28fc292822926ae127a51fcd1b03fa194c805866d0b6a28fc35b86b30612179448990830b0618b41708425034631840024a3fa01628fc85f8bb31a361a142da881b104232bc61391250a9228bc21b8f0f0c59371e0608dc71fd240fe1db80a8a03f07f431643598b7a1a62179ca0f146d066e1ac94190336512c2d68b5e80bb083402e8b3683370bcc0cd929b21b12ece2de894296bf16f449a435985e6066c86c88d906b223c4140929b28952a1e1908323000929de10292a286b70c941064359927a43640cd82f312c20d642d0944a86b31bac55e42f383360d6446c892d050e09b413c944b22c20bcc4784359833650642de8925050e09b413c944b22c24a64179c0251765066e0cd941920160a148fb819b2832402c145944b21b2098c4fe419ba03e458413190d90b6a236445f827f050a0a2c478892d2896081444a86eb150e413481f832305e6066c5b28359218629dc1ad844508f611f4864840e85e71bac10282f303f606245af504da03e458446c88bf0516512c13f88f121b20a1449686eb04c6225410282b924c9407e80f88d904e622fa80fd41904e6402e2de88b69c871b8c2fd8629084a108ca2c863d0af9351637185fb063e2d9a614d081287e06a256bc80f101229e4507865b15ae1ada5ddc2e11e3a0a3418c8a65058e058e8d2816302292c862a4854b07e22c820a3c14701fd287e50f865a9773390c32d4baf84d63b7a5cfc30d0fe114ce299830f0d6d28e6035865b0dcb32bc3fc44638dca196a067c0871a11031606780c511ea035c51c846315cf461c6f84a3982ae033c06288f5209a1f0e14e8b028e031f0c5e340c5818a055c9ce40c5947208fc06780c512363d5c89c8211173d031606781571472154c0628463055e3a4448e8baf0afa179438087d7156a24442da8fa08e03033c2a98baf0b0215f42f28a3908c60abc748891d15ce055c01190370d0a43b448b890d088222b411f80c5121e351446f808704d23d0410f830905a62ee438089cc9773129c7f8939506e61d640b88c28975f033c2318ae702ae1a148768553115a245c062890f076e27340ca88df04d24e5497f87551222203c88791e2973f033c2a980c524e528e651c891b15ce22b44858157122e35148b393129473031457388ad1216055c48b8d45121a46543e087a51472005c36c8bb916fe402a51cc90b02ae245c4568d45121a46543de8a0f047e24748cb8a3895cf4e84231d04d02af00cc48d80cf02ae1de446f415788c6055c4568ae7121600cc876891b1a8a2bea573d0e7019d055e23181571215118e64084bb115a24342508462942f2f842bf446382ae242c50b880f018a243c4ff88df010e00cc876891b23c616d457387a9145627fc46f80c508c6243a573c0c5121e351406784731b6a0e446b18912942f031448789ff11be1d54231ce5b272a23d20abc0331236031448780cf0ef24d92062cd4510f6407c46f8bbb115a44744858463118e2ebc019891b23a205fc5cf880f102620543988c270e06278406284a10aa2152c486843d15ce055a062d11d1216118c4638bbb115a407c46f8baf0066246c8e88d45173e205438189e11026309c407873102fe21ec556891d061e243450b800b16c610f40624baf922e147c231c463003644744858bbb115a407c46f8d45123647445cf88150e0627845d78917096e) (ReplayFast.packedGroup 6 0x5fc258801d01b61cc43e0854b018a149434089bb1fca0e24558418b823e3cc425b8359259a062c06249a5896e2692524c4b70cca2696552829f25991d7634280171a3e0d642bc875d134a460c42349a5823e01a4729845b018a1a044dd838522a91d7640e86590e62047c03484b706b247dc3428fe32832066c3ae8fbf1ca6402c2588d928ebb1a141ac811f00d212dc40e86591fc6066ca0c881b14961cc422d884323ee3bec24284e901022c6c94c92dd201605fc2588ae48cb3047c0348017014a15e42cc9418814b3bbc9d080a486b31a143ae944b134a1a143ae944b0cb2347c68d86eb018a19fc1ac46598af21944342875d2896047c03491251766196442185f1089e35aa32cc6850eba512c08f86591a3e2924034926094931a143ae944b134b0b3468d475da09e15e232ccd1b0dc6149475a92188c9b150476544fb89f633fa2bcc11f16650d669e38ec51d06063219bc65514ba2ec208fc6851a36047ca2583590c9a47dc37583372016215c88e43378d0a047ca258d1b0c9a47dc4ff9299066e20743aa8359191a066c3ae8d1b0d0a047c166944a866f0d64342833722c2346c2bc85fb1a3e194c2f2811f2896210c35a80c523060b3429f43598d0a0cdc8b08d1b0af217ec68f86531e1e05142f2811f2896210c2e091250c9a47dc4ff86eb2532196480589a5101e2074359853106b22f547b28bb2934b1a1408f944b1a361bac5ea87550d0a047ca258d1b13fe4a6419b916104d21d7659d8bb28cb31a1408f944b1a36193494d91f68c9b1a1419b91611a3615e42fd8d1f0ca6179408f944b10860c3435a864d1dea4a62326c6851a36047c3bc944a8af31a1408f944b10860cdc8b08d1b0af2347c32686eb23ee196489284ef158e206c5258b1b0eb9196668d8685023e512c32c864d0dd60cdc4d284b70cca32343bc82b4934b1a1408f944b0cb2346c32685791a3e0cdc375918323ee458432988431bba0aac94c8ef5018a2b1c35b91250a4a114c3078fe50d02199e08887628cb31a1408f944b1a36193437591f7066e45842bc8d1f1766115c88e8a49224a46fc404464d8d0a0cdc8b085791a3e194c68d811f289616d4315862903d210dc0628659157a4a644d28667056219324d2c685023e12eca254857897a197a32cc6851a3e346c08f944b0cb21d763bc92988cb3402c342811f28962d7c2588659224a2f5429f46598d0a047ca258c370f821e947388bd5176519368fb918305ae1d722bccd1b0d0a047ca2585b50dbe18a40ab84e38dbe19fc3e584252615104e0f78354823f047c8fb8685066e4584138806b0b82269468887f7141e104c68f866d230633ec2bc4413823e47dc3428017169e0cdc8b089a51a221fe4525912509de1a3416c85c10826149c2958358882748643428017169e047c8fb89a5224a13bc9659299040e0cdc8b08d110ff2292c34682d905a619fc4008c270f3615242a581770b820b3c1ac80fb0826133a1b7c5fb138d047e4d286851a36138c2fd8d1f0cda179408f833722c20dbc3268b5e86df051403585c10d0a1fe43fb836f1496283c89286b319c24864296830910ae0d6468092988c9b1a1408f833722c2168432d819b04ee413432c44e3823e346c2da8685134a138c68f80170dc6443c8928f190c521494277819b086e35dc32d44e3823e1a14326912509c613a427f8bb308aa486402b8681021e339c27044e38d0a1934892866b134a047c271865b0ff2292c346921905a60c74340810f0596268e307820e89c7047c02c8685066e458468d85b5033609dc0fe900b0c5a06146368447080a46ec271853b0c1e318c0b7464d934a047c02c806b0d0a0cdc8b08d1b0b6a0dbc32d819b04ee09ac0fe900b253218b421b8447186e100c3df8fb1195e2eca1b7c52909de19ac03587f7100229e45078c27193a36f4326411f823e001468d8f0f0b6a269434289a31a3e0dbc892833722c20ee42c181a91a5e10dc2128c3721061f048058a791d31047e68d8f0f0b6a269434289a31a3e48641b791250a5213bc1a2833722c207d43168437186e1f0453c865b04ee09ac805929923f62d7c08f8bb2934b12bc5af49a38dc6390c876436fa43216d468d833706de0c6c00286811e1e116c4c78ce70772139c2c18421203e06a21b7c6810b6a346c787845b0c1e263c10782cb1f8e0dbc636840509c9263e787860f0221215e340810f134919362e08cfb06b115e67b78a7506b11256217842909b90cde4d18b5f1a3616d43428d5f076e02a419b84951a3e15e4a25864d0dae18f454c91bc8c9b08fc7f5898e8af3215c36f864d0da912566af83b701520cdc24a80c904c20694a0c857908be096c02b866b0772268c5af8d1b0d0a29b406b86630532402c94c91f716b205fc258865d018a311c24c91250a4a13bc5fc4a6d8d0a459a24ac3371abe0edc0548dbf21ce098219bcd5f20aa1a141dc8495000a0cdc19689a31a3629b40d28b5902ae1bba536cd5f0d0a0ee424a8005066e347c3368165065a05b40648309076e02a44d1825d0afe098c31e86430ec644942948a6c892b357c82a83b70152268c68d85b50d0a069c19a81dd092a15fc873862b0c86097498886ee892b357c34283351a3e19b419581a706120edc0548525092a09741318a6d96be346c3428a6d02ae512a536c06b095e29b26afc9a30b06)) (q (ReplayFast.packedGroup 6 0xb4c00b895309de245c6048453128e129c2a587bf149628d486c868898133cec00c8971002e254c42185e5058a25bc2778903122e081c33f86491812195449c89650962154c7608cdf85522b82604c73f18121ebc08c4a35840e005c4a9881912ca195451a909317d23056657894697d312dc8c984850ac608ea51ac44d17512066103867f267512ae79d801912e21794162896f002e254c2778a31122e081c33f8903125209bc3ba8773177e292c511895d1a324cec4b242c58db219dc6978916803317a4162896f0d5e12ac40c801922c120662f482c512de45fc2f2860f122e19ec107845f0ea62b82255c5e9058a25bc35784ab01be2f545228f330dce449415a44ab8bd245fc2f2891709560cac19680051032199412683b90b0512ae2f482c512de45fc25589170cf61794105860f096e114c8aa8d3d1b3e126a503c8a10999206625b84ab8bd20b144b78a071b6e44943578c170bd20b144b780212376337c22792a51e750b1651a8cdf0bd23cec35782c5182e021c0188843018a14fc8dd844f103212ac60a42c5946a337c2f48f3b22fe210c67a8903058a154c5f48db7018a14fc8dd844f09ea20642558f51158d2fa62f2917f058a154c2bf85e919ea037c1528f9127863df40d4805718b207840c4904d06e50b162f486af058a28d466f80311e76210c40c84ab072e2c0464682a90cca46ec3eb8be899eb45fc3578aa5230e346a51ac6af238636dc2f485f51e76225c4218a45096e114c1318299054a240c60b858d10321d545df84b119ea3b7468a8ba51026292c6138a350d6238ca8e5c4b71719470e25b83450d5e1a145c651bf861e05cc7fb51bd863210d28ddc5e912a53c8e2758f22a223444449c51838db219dc8c0cd2f0189286e36c86770042286a8b7c4bd026e02540785167992600bc0e88d22a2c3305c892c609018943ae27789f50a5243ac40951198bce25444938cc909de4602888c5e7126d43b67c580c4a01725a42f3896e9f2317947c8917e9a37346c160c2c11edf24cc77acd5512a50b063eb84b7097612841608ef5117616ac4534ef5894212dc25d87d70582402c3428eb31dea25c44a385291ede1e944d68c850102216c1698d331026309c84ac3c50a913dbe3e0880f1ede1a3277ac4a1096e12ec3eb82c11dea41ee2d588da9deb110437d8c3685831a1475989390bba24c445882c10f821efc3d28a4b1ce226b434688e301023bd2160c54b02fe247c16087a51ce226b4471808110b6413617080c4a017402c807c9470b562332805c6851d66113c2358a150f4a1efc4078d9b0d1a3dbc46d85ab12e13dbe79e85291db53d0e8d1893e9e6321f423647d7896e4474676420980d237ec5bf86f10fae082277ac2d310b52b9e3e18ae69d9703047f7891697870bdc5e1823489a303ec2684e4d8a662e947718e4c9ca31554321926a94c308e40cb8a61090a08dc1d193c2847308e4728823c9d3f1a04888853e9d3319ac6284e83841e27b242dc20510b53946322907b2785390e7218dfd99260bf46fe4e4388b2390c52b80a305fe121c2b283a321e9390e7c9890a9bfb14646498a57032e37f411d86452786384e1d1856c9bfb324c0cb851914ae11fc6fe4db38cf60bc41038db31926143c34e8197212a08ec6fed1930ad936ce103867b05e211647c985cb14ae175437980a3227e4e1442e4d93918a16ac47c4b31807e17545984d778cfe45ca6b5ccaf11c9357e41d820e9a5f1b3c36883310c99344668888e7056a199468dc4b72239344647082b511ba230c6888dfd11e5344647194210b5623b267fc2b5148933e62b5856f0c7a15542ed82e500a20b3a642c9531e7639c44764c778caa3022626c55522a9311e7969339075212125d9c3b715612dae0988162933f19ac1868b9b133d2d7e18482c6967704541074b3380fa2daa55ec1e522dd29b633f80c494bb22d404389408b1b203c40e8cfb1a2908a647f82290dd629549e945798c020d666d986d28453291447b88ff033622ac07a826304520aa446e88f9191a23f4258817f09de3324712880f10260f2c3988c2701b231342a54229856a23142c687791201066e7e088ff11f2377415985a51189062e1878cf881eb03d45af411f88123cd207ac11f0d0a03d47b5944a81ef0a4473d40f586b247dc68d86851086062c89280f522c203dc805826f03364a6422f82d70452113c5d984b709de197c52e86df1a3d08a6342916125320d648fb85790caa210c39f880f1fe9066e2bc868501ea458432a818b224a210c1ac91f71a36066c25b8bb30452113ca0b87a31a3e206c5634a5d8d0a45841ac918317361a3232ccc770d19055e0ab81ad8dbe483433f8ec5035908a608f8adc81ef15e408f858b045103d608f80f701ea117c32c8d8f1ca2265232cc65920151d762f28bfa8cb303dc0cd92990d0a062c892884306b247dc68d84ef02fe12c458d8813184e152c2948aad1a3d03de342818b224a210c1ac91f71a36128425b84bb1766402c676844f02fe033c94c82050526013c2a585291a3e1b7c9bb40f586b2117c32c93a11b1e0a7c060802501ee03d40b08e128cb3066c94c868503164494421835923ee047c80592cd1766021c27a84ab1909066e08f8a1315b9062e1ac91f7023e1a14034845b096e1d747988efb090a50640cd84e9010219640c592dd2016) (ReplayFast.packedGroup 6 0x12261238e5b02a9091e03c88db02aa00cc4bb894d127e4dac22b86c680f3236c49f88c1003a12c425b845300f2122424d8fe5015e032429286bb125e05fc34d872f0e62292c3e086fb0d8e00cc4bb82470cc6210c72e46fb955e25c235dc4b70d75122646d893f09121b1e2cc896a8d7744140aa469b82fe0a1406c448980f212241bf80a908a612dc46d893f118212c41dc815500663204331892f11e6439c0bf8af7093214944bb85530ea61e7c3348261034e440c6988bf8891312240aa8453096e12140408efb09d201e446d893f118200742588033059a198c4bb90d1125e2f14479817f01b6401c58d4489949201e622984b726a21a6c03c848510d24b348c9942f02a901e634d80790912343464a469ba6a212dc2f581548c2b0a9437845eb8cca063c64082b489134d441d284b7110a0554019865f0cca1bac15a818f0912394c69b80411fb6247203cd35102aa114c25b849b1fca05ac7968485074a325499c80790066197c33286eb056a24742448f0d0d7634da2f3c453096e3f9424d816b188d14d61d18ab089170254241435780660552162c2c9065a0cac0024155927e25c483d9217003625c416288f302aa203c3d2893f0b56236c732848b129a12ec4608e7124b50b161ab82c521e62dfc3788cad018905560aa894d09173ccc1abca9512e105560aa82c592e21a6c51a896282f70844939415592e23ab44bb414b8aa62ad208cc6450aae2ac4429401982aa046400c82af160100660aa811900323a44879411982aa306c0aa81190032052c5ea8a450dc20abc54a414b8bca179c0aa82c50aa615fc08c801924ce0d5c74888a3127e25dc94188c1129a17ac22089a7101e204c3d28c27178e15440a5817b174a1c4c3dc8535089e3d8c3844357854a2f82162c5530afe1b9c65a8f5717aa2f820aac5e7023200642f28155058a286c51a42c58bce179430782c50916055433086f11d0603120aac8430bce0b1452281551c22198433286fb002e1b6486c81190d8e32942509151132e2fd43228a8510fa475c23686890102204c40a823710a6309c38182d3230e1c1c47c88b104de05fc30a83568e0f16748ca88b68d8f43648a88c4082ab0b1433285e70bca12ec162848b148a183c08c88430cc21b1c0aa86fb0db2285c86c91510152083c5fa8b8312361c1c46f4a1798020312383cb1717d21c1c52e46c78bce0b142f2857d0926183c25d84a10916291442193c30c921bec33b8c0121c201fc04086c68df7006487946c7802e19dc600915121b22fd4798890e8917190c2be848b0cc90b1622f86c70bce179437d82c50e4f154c50b42c58df62bfc39380170d8e45441628119108643646528c4197ea2fa4604c87d13912fd650a87a50f7e203c3448b2a97d3499c4a588b31242490472c46fb95fe179c2f286fb0c1e4f0c4f680c48df70aa458046c795fe179c2f2860f17aa1bec31e86450aa62d7403991a113d21b1c16880c496bb114c25b8c95023e121237dc4b715fe114c2f385e50c1e1bea57fc727058a046400c88c112ee1bc45ea9283134e2fd47a147278bce046400c85e50e4e0aa450d893f146a2bfa50dcc410cee1b645ae803915de2a5c24791308e4f179c01085e517d2310433b86d916ba00e43a884b70e4e2a5c3cf8a1b0ac2370a5f4c019023243cc51ac01b15290b1608c8019056612ec1628c4115290b1625d8b8d05660464162891f0b562322162c2b302320b14518c93d0fc316ac46c46fb9aee0312162c0c50232005c15582b30bce0b146d145e78032046481a85e50bce460c80545e78232006481a85e521da179c9d091328bcf04642f388b90b72046400c9035002e446488844ab85a642da162c843095613bc58d880f0f4a0b142f2860f08be1bec6b387e10c9a420c7f2870711651f861078813184e20243bd867f136e0cc429282d101f64694724849b094212dc06e46fb8bca271c22f82c50cfe04641dc8005136e123c37d855325de18ea37dc5e50bf3183c8b944ab858a046445493a12856230a162c4ef0232033416286fb24110b1608c867f09de179c2f289a7101e204c40a87a5184e1c0c73882c5124e248425b84530956366429286d7092e0ee49f042c584f60b12255c8e3148a098c08c867f134e204c40a8c270e06247c162c5e505ae05fc7fb83570612185c36b85250a99046600c85e510863cec4b8801712a60b144b784ef023223b42558efd125205fc58d8813184e031476185250bf112ae421801912e204642f282c512de23b400b895309de3cec481826921da1bf4494411982322a9425082931e7600644b88a31125205fc2f282c512de005c4a984ef148a251c49c844f09564c4c40788130f4a309c23583c50aa112ae761832f0922297a08cc01912e2210c2f282c512de005c4a984ef122e19fc25583090dae14943f087bf14961e6c511895d146a251c344844f023128d6103867f148a12dc22989fb260e2fa23f0cf3b146224a40bf85f98a9612c449c44ab9e7600644b8801712a628c44948903122e081c33f826f02fe12ac1a882d30bf211342278649128e29145f48cde8bf300644b88a3112523cec0bf88430bca0b144b7890304de12ac1a882d9002e254c2778897146a149c2958ba500921c243f085c118ee17e251acf3b120600644b88a31125209bc42185e5058a25bc0bf84ab06a2))) (q (q (ReplayFast.packedGroup 6 0xb8e00b80031dda02b617180ad002e247400b8003271a14fa056c4790852005c4ba82e3015a13a48ba86cd08c2154c2e7c5cf12d51b3600b894d1b761fe448e8a4b002e25dc10586cd0d1a0b4c58b46cd802e19b44bb4479802e3fe44ba44299372145433c8017179611e40e986450aaa10a2171c2e3002e1b34001806902aa3ecc2868c71032607e401181c5035e016c0f184471e091b3600b82e312d625d42e7c595127d10a65fc891c86af165c46d42e3802e02b4274855305c624bc214847912ee0d5c47982d721a22ff223cc9b915ee31d2214c0170006154c2148e0308c33ecc2888a0c8853005c0aa42e38aa6005c171842906ae173c0aa442995ee49b21abc01712ea154c05684e912ee45d4a028fb3129a36ec3fc8a4b06ae159c55a883b160d0d5e00b842885c7005c23085cf12ea23cc40683571182154c05684e905c612cc4a6808708f1173e675800288f325dc4ba8dbb172e1fe431c8a1514962b0423942e388c2154c7d9851113ce064c1714461802e0d5c2308fb322ea000c1578023102d118600b911d22e90d5e00b8357000625d446d903906ae0b8e00b880d12ee000c4ba8553015a13a4260891d13ca0b8c4a68bb71b761fe452581991b5210a62da90d10d110b8e7d98c7505c60e8c088820f059d0d5e00b93a112ea24fc54a80170aa613045618879000a02fc517891d13ca0edc088820f063a0b42056c01706ae23cc2e780ad12124424134897527422302056c357002e23cc2e78263160610a41ab8479027e1184131801717c201a463580ad12ea1b348da8a8717d23a72214c479027e005c1ab88f30b9e098c9bc8be100d202b44ba91b5150e0d5c00b88f30b9e4de45f0806912ea46d41318479027e02b42308be9180210a25f0c01706ae23cc2e78479027e3ecc23f819317c2176c2b740ad815a02ac94a80a904b52fa65f086790c7a11e409f801706ae23cc2ed8e5b17d1300600b835711e6173c23c813f084a2f842ed901e97c32f8400b850d00d245d25f0c479027e005c1ab88f30b9e01040c98bcb0a4645d423d8fe297972bdc52b856e885311e402c83192196005c1ab88f30b9e04fc13184e707fe10a402081f7135631fa23cc01706ae23cc2e7826317c211e44ba81550bb641242a9866119d618744978a9904ca242223ccbe1002e0d5c47991b522120a0c46084790aaa4a548254479802e0d5c47985cf221246d4206802f04c650ec23c8fb3179511e600b835711e6173ca1d847918e92f2e32b91750a4607f45e54be1802e0d5c47985cf17c215a40c989b91f6644745f4c97508f2159a5f0c01706ae23cc2e782630aa62f844ba866500d2055425e937d11812f862aa86450c8618f400b835711e6098c32b91b522120a0c46080b900fe096c12e810717c215bc57b847897c3005c1ab88f30b9e098c0c981b503720104077917506d24d722e7c00311b60a044ba435784c6005c1ab8be9032e06544dc800311b625d413a828b0b9e2f8448488c1005e089c20485670c7a317a5f4c64b047a00bc2b4435784c6005c5f489750006284c23d835700d12fa609f801717d2065c0ca804111b61034204828b11822a142b34be98cae04fc131801717d208d432285690bb645d25f4c017005e15a42aa80930ade230420482891d6e24ba5f0c263002e173c786802f1d6e3dcc32585688b9f098c11b823d040a0654484827511b511e6204865704c6005c1098283050246d488488c111b62f844a68fb3074611fc23c81f7015245d42e79393252a096c1b48ffa97c3195c2328409002e45d429181fd02822f2e09d904106e52aee73b82350476098c0408abb0cb52bde57b850f273d2bde4dc80170a1e2534a1d8bcb0006236c47989750502129432d87f9142a005c48e80170a1e2534274839112ea12942398087118202042308be10c8a155457b4be1802e25d4a1d8ff8930b118434089851b4e139258bc01721a214fc8ba8b1711e625dc4ba894d094a4a0c260906f142a292c344868d0b6a347c2e08be105ba0d1429f80170dde1a045f4855517f304441674be9956a50149d18b0d1af12f8600b894d0d02049c23983910ace15540889286962f005c4bb853f12ea4a0c4a684a5259624bc1098b1704c64424141883311812c5e00b853f12ea25344bb8dbb0fee26a494184a5259624bc00b853f12ea01ac67b8309063209044844aff8876149c2a44af782224bb403f4adb942a292c7b28639276d2abe2b38c750bbd178e4bb866d0bc52a562d38970950b15540494a6188b237f4050848694931ab47728a358146295a50dc52b2079285e7598d310d1a25da4cbd1e7239e096a43ec09509091ee605486488e0f459484846fb9d6614fc86946c78a52254a35dc167058d12267e282c88203320c0804357912a0552123cd3117f901e60508a608007009403c84bb0912253422980031aba035c7df8bef1b1e21a41238e7c8007000c139c35712ed000e03c800304e624ba001c91d15b61a14484802500f212244a68f9511e6114c25d893f0006154c10892d51bb645cc4218c7d1a6238bc6ab8c210a8a02040b080f080070b5c4b191910005122603c88db08ca0d5c4bb9283091224bc5478909018a14fc7598f4f17e623ca244c07904e736c4123c6eb02a901e603c82470912242446088db04e6031429f8c12848f091c47989ff02a9) (ReplayFast.packedGroup 6 0x225a0d7c043008a009c01480631b2e1644441406793621f02031c067035e227c0d9886f00c2226c031887f055e0f845228877110e09cc4dc84bb0f821efc43588830eaa292c7c085b519d6225c2ce888f02964e54439427380c2226c0d9886f00c611e443f406380ce06bc44f866b036621bc030889b00c609cc7f18a1310ee21cc1868265048e0b5c3ba8b0f0cb21d5444584e909fe116c214888684e70d1444f80670d5e018444d81b310de12ec25b886b110e09cc54f8872835f06cc4378061113600cc44b8045008600a4013801b0d3216744414067836621bc030889b114641bc033889f0db23aa45bf866110d621cc1318bd50985019e0d7887f1146018444d906f0cde13bc203942100cd101e030889b036621bc13182a910e63bfc1234067910641bc45184ef0cde225c2038887035e21fc03180670b3a128c44785510aa61efc5258b1b262621cc22f9092880f0184522889a835f228c030889b036620fc43740618052010c022802717c2018450b406592f61aca030c1af10fe101c83788a3144a01841848a0d0cb62de44008525184e004496284ef113d01860308877144a01ac032806306aa1d843ba440780c221dc512913b179506be0d786e30dd2228c44f8667110e220c5128045008600a4031802700ce12bc32d8b79100214942948c2711161544274887b0e2e043c4c78be8835f06cc43781fd144a317c44f81af080e16d42ed866d0cce221c44184af0cb62de466187f90fee0b4c5258a0f19921a24445906f09d21d1429286310bca277c184887b235a1c5a3a2c1b310de07f42238ce310f6042438b4667944a129427f87451b75101e0d9886f03fa4e4c0d7c66700c221dc512806b0b9a101ca1f8883095e196c5bc845f035e1fdc292857b1352335a62fc1b310de172c75e8c5f080a2c3431e86a498bf06cc43781fd27252f2e0308877144a0194031830d06a9224e6fe8487074a0e8c73b90f48ccf220c2578b790a4a2f2c4478c5f0b2a169c44988970aa60edc83888a30a5221ec445868126ae199a62fc8831796223c02280430052009c71c8be8988f464c2434c13a32615aa5f7c0af25b501865068c1310fe2fbc4398a25036621bc032806100c6196c40088030e66309c38192c527620d5412384e905a60c2444f887b041619ec1658fa71bea21ac06d8087110e114c24386ab1883157c3244b79944a018c0338b78982728340d9886f052a289403080630cb621ec4008a6510661ccc0578f12980303d46614bf9885e2a1a5f7c1b310de2f2c447828f008a010c014802711062c0c5f4c5951b2d2f8e0d2901d20e2155c94a4a25944a21fc13e887304e221dc144886b036621bc02280430052009c59b81a51b2e16544414a17942e225a5f0c699179716844414a25944a21cc1358877050621ac131883310f52c3e335806300ce14a42778e270d192b060118b0e944b21ec0d9886f110601140218029004e32b42d08698942f169c441489584163eda3a4c20505ee43023a2c801184e4b1202fc20500bd167e22984bd1b222fbc0b08136898701840318887089e13ac25384c284cf14a4905424785ae4ec20d9c043008a009c01481b31b2e1664441404f889e013a104c309041906ce104826710e6091c43f8745113606cc01987488367225c13381b30c82191c32281b10b3e223c43d89bb02aa083a3a2c74514491d2644f82d71d4e4ec23a2c1b103661914320864710f626ec6af4247848e285c44d424784ce06cc32281b1048e1bac72d88830b4a223c5ea883b24e5099e0d9820710f508260d9826710e6082444d8263112a091e123889684cf06cc104826711350826140827510e6081443b41b38052010c02280270366082434c41b3910606cc2d588968367285c44d87491582063c43985530e8a06ca3a4c18f10e6098c13c86610dd621fa0d9c06500c206ca3a2c8a30066227c3a287491496309c43d89b91d3e3204445887f09de39fa560c033113e0194030806300ce1abca108aad20de098c25084ef158215425bcc54f162f2de43e04af7a65e0662560cbe303652a56057807e84cf099c13f887701ae21aa512c5a9112d285e2d68882941b12bc44149b989421f5c96246278cde41ba123c5ab110508262d2888282ab50dc79540ad840a3c6a001c155015a08240018f390cc902b600193a10c4e08244798247015a115424084831bea289474442478006230401989770412386449782d704f6434412346279dde000a104d07d041109ce22b92d28413000c4dc8208833f0abc37581fd16fe067c0e54209929a1284001827311e6082415487bf14963dc44bb86fb25061a3448e82d3040e14fc85b89591fa2013a139c003141a09ca104c93f041212ec50b88c0841312ec479893f0006230401186271ee20822313c00311e60aa431391a308ae25ac9ee858b12c5285e479894d0006461c102896b00d225647e88627234600cc54a82d3142e203c3d289bf1c2e455c4b14a95800623cc2c590b712c528364a6821327424dac4dccceb02a9205e30e837f1a2d20368aa807e8f3f18f436946cd852e0c945698f5d0daa1904300924889ab481c3cf4479855e1992018c6af0ca200c486e8e5b124d10a6332848304c6334a056c0ad1c050b8e34084d505a21c144f440ad802e02b417180a500050b8e00b8003015a0b8c6e0938d00d1)) (q (ReplayFast.packedGroup 6 0x15e647e857912ae117c3e589510aa63dec06247cb8af2255c49986570b2206ca2bcc8fd1aa24ddc45a88e702f6248c54f8bd5128115062a087cb0d5e03144f2920d0af21b3a3e5cd5f25f615043e580c48a8315042a984d51dd2357e35789e48a831abc4f292fb0c9a150430193c503ba4f3a365c32f16ce10cc3658fec82f7195c0bd4a418b2625420bdca4102f62542520c95514aa28164998599119d05ee4aa8bd514aa2904502855302f525f633b86dd12fa3b5c54b8f99264a1b4a4bec6dd0cee1aa4353897d063e24624bec6dd0cee25f447786d10da63a6c32681df233125f636e8e5f002e255433a84e90cee25b44be895f14ae175c28c813b12920de42278d5f052a3a2a6afc9672486164c6af4b3b8cee005c91882c9167e2cea6afd3c911ae0ab445e48058b961ba41618a21100935766b0902a8efb26d43be4615896e291430a865e9a9f4be47294d4b990627a26a3c459096e26947f18d310aaa0e8c63292cc9a6302a48aa8f148bcf39042f34079897a0aac03c4d2f9d721512691c54525e9269669183a31349348e7a589a49a3f364c4814d1b8152098268bc441275534562298e1e9a27016c30093cc8fe700fc3f940f7840a03da686c2a7210d01e622c807899ef487406246f79f2a114c25b86f699eb1164a274ce797aa1a5452286e705692bf602d8afc99bf12e40214cd599aa232266bca9d0d5a324c0fd8d22970f14942948ad9170e2552428c3b710a108e605082a7032a08e219dd3a327260cec2234249815e092238bc3a50e2d335648f85ab1251334e40c80c4844b2ab411242518152094403f4ccd80763c140e689e6996b154c6c24cab832a284c1548c3d08fa08e2652c7230e1931fe147919a98ef19eca274301860215b262fcac31e1e09540024c0991ce2cf64368910945f00647a44985841631fc00247178b9a15ba224c719048a1ca4059438da36e121a18ac4490bb2103a0f3c681021e079c10382d102da49f494241e7862a043c22a8681071a1a1428780211bf21c5c4c283d9199e079c62f8fc50ba61aaa1c6c10f00ae1a041c6876388aa339c3b18fe4871b31dc6048315021e015c22a868119ce1c5c273876309d20e344dd805719ce005c8688a2f187e02bc05f84a1167a46243fc87f7149626a463388f11fae333259ed12f120a25cc49588ef24262cf263fc32d05a131de18e8315021e11543408c77278237e263bc681063a043c286923098cf03d43444315841e043c02c8455062a05b46554c098d02302469e83a30aaa3024087868105a2081c63a928518bf11543408fb31bf2121c75c83d91f8a04f47e3830698131a04087816d250a1154604868108aa4512604c05918ea155418a43d785a64f9c1768fc505ce1a84477892b07ae4f9c34f86a11f8a159c4c283a102210f5e340801712ea190c32285530aaa259c87781110ce217c427284e107ae1494359881d0eaa013448292b719552fa637183250da90406320863f02012f86320863f20f236fa5e5c5c10e112f0e6a388d7265224125e0c3b715620ee41db863d2456190431f8c8302ca01fa5d2c0ff0e1e1cea5cfc4b104d2207440d8821177e292c6138edd25e52a4e2f68a931b312de616a943096e3145c6498a210bae1a9a013c0271a952c860138b9e9633009c5904b0f804e39322c6c0270b1928660138a18883f009c20f4313804e0c4a092c027024900de013803693af009c4eb4b0b804e2dc23f8c0270fe12c0e0138bc0933b009c4ce4ad3804e33523cbc0270f2d289601392ac942f009c77142dd804e0b723b3c0270ecd28360138e349133009c44c49b9804e353a4cdc02713351c660138718936b009c5d246f9804e1be2389c0270e25012601380488e1f009c3874711804e1c42016c02700591c36013870c9367009c4d94709804e1c224d8c0271a29263e01388e3127a232c48f8d1311f1228e01388e911fe24944688c6712c1227e8d78688913751246ca88d0912f240c0198906911f0bb473490908e0f005c17b86770dba1c1a445c45f1f49221e2ab8c829107061405f80f290d71b8c762886a90ff4bb4079486f85ee2f0c100886f0c82001a43dc0b3048921de3358f8690e7113c27584a5172d21be1be81d1040121ae5698004900b4e4c35681fb19251d8614a8b028d9b0a5c36683250c9a35f4320810c8e8b150493b41c38ad615bc32285550bb6025c11d40e5832a0a840fe81cb03860bd484e91b32682008c072871e85eb0a840ca81fd03960bd44f385550c96024c01146998aaa3192333c42f16160eea313d3a104660aa40ca919b018e448a261c55510f9101e8f88f1487c308140d29025051e4074535909f046d09ce3cd8e48848f015c02c82c50a7906ce4a9803312a906be9e784230c61018e8a88c0880c315ac1bf89cc808b138c40240438c9a4212014c9b5004f018c030889b036621bc013826305520acc439886b0052227c34a80690986222a014c1b310de018444d8027055221cc159886b04c606bc43f82d7048e1dd43b987551496086458c8081110e3254274868d1cfe189a013c061113629140d7887f00c6018444d81b310de221c034888b09d6220c2518027258a223c3e087bf00361e94525889f135a34cc3378b1b010221ec1698873040e4e62013c043008a009c01480630b16365a0d7c1b310de018444d81af19d6) (ReplayFast.packedGroup 6 0x1f0c2a9818f0f72396c6408211096e49ca3dcc23d0f861f8422f85530f72447425b8225105e317a3dcc157047a24b43f088bf0f86063c478801f26da1ee44a59151174d1ee611e87c30fc2117c2a98ac30c4e055c25b822518fa317c1db80c9067a469c3dc8a0504c2176c04c8be08fc308f43e1862702ae25dc25d80d71c2232044838263125a1f844f9801e8fc3035c10884bb1902154c561818f004a116c4158c7d1aae45bc93947c3a69e189e11e893d02ae4e8467588bf125a12c431387c3053a29144a58069003e45449b6844f17922d543e088f10f4a1fd23e1c157044a12dc03487148c4f055c11e8ceb27421f0c11284b7186908f623c911d127a25bc23c87e10c4e4e8445f87c302ae252c00f86d50e2a1f0452a823d0f4a39c447847e182ae1bec4a58977222e25a403493f08dab252c8a8936d178d11e64b7893d096e1b5423c87e08dab12dc0ab8b8c8da7455c78a469b803a1a6a0abc1570dbe1b543008603000a193453686d30666031236aca6d02ae1b7c8c046c38dbe17eca10865f0d821b0c31e89d51d8a150c247915c8d872b0c2bf82f9279e06ec5ac46c18dbe17ec32f8a530daa123c566415792de24f40ab921e8c4f236449e85ab12dd055e4b78a31107e055c31388f101d3063c0744627a74222fc41f892d02ae1f0c483826f002e007c36092ff1295055e9d088bf0d82252c00b9151107e007c4b4862711e239c450a87bf02ae2caa360cbd50dbe2914154893d12de16444b4855316ea0e8c1d286c1280e15a425b85530cca197c0db857f1c721b0c6a589e28d8324f44b7859112d2154c36080410b6a50e25bac93d12de16444b48553155e332c01e86c096d70e449a346c192de005c00f88f1108624f42d5859111b225a441f923d0d8245444a5844f27422fd45bb46c1a74211642a9801710a22f5425b8d371c8e01d44f486c10c910ed61da8d6696cb19fc19982d088bb155422e9092870315541c08566968717349c34b2d80823adc09f8e54963b154c9a94a718266058a42dc2d310b603141978a7116d6297a581c2070cfe4a1c11b82c9026201cc199811495db19fc3fd41af83fa06bc2be4a9f86520e2a54ac92904e2240a52ec2a31ce929063dc912e80ab0bdc02a86aa9457146454e44c38c86130a41ac64309051f5e28185051365177e2948525128222d46c888fc8b3f1a9c6509090838f4e5445a41b38bde266a025c653031635bc5a1401f9266012c467801f0b4a253a025c9330096195c00f81b3129d012e0e391510095071e0e38bd4854b3bec6a78c94838f071c77788e6838f012c2748695096e32544ab80811fc6199447e8263055e248c5818b2d00061d5436f880f0b3d012e0e3894117aa0a9447381c71282012c01986eb0dbe255c491800305ae39fc40a8703274222d44f091b11e05012e0e3894100961a544ab404b838e25040258d591245012e0e38941054a239c0258813184e31c445a916912a515e622984b71df621a429042a5838e3bbc4a041c7838e4e8445a41c79266071c473801f129e15e44a98dfb054915e600f8dc8854b162c4a841c7810e007c4a78657126636d40e38957036716740d941c78f521e94515880f009633ac4918e7f05ae000c5d8917b11f9012e00f894f12a6170c4fa8835000620fc491401f838e007c49180c5054a32b447393a114ba22d402586eb12a624cc2208479094206c437391511282255c00c85b90b223ab44a8880f10221f0c3d287550fce23f42398bb10c360e4c16d8ad2854b012c00f89230dd63dba11ec2a50dd61b9c0ca93a100464d540e593dd03ee30f4847814a838f12dc025801f12461bac499895308f2355200fc9330096007c00186df12a60d1436c857911ce3554074c2a9032a284c0e3802301d22c74325823d27862ad42b581d70742177a3e5d15117f9167e67789528af3007c001804b0db2255c2bc88fd05ae1b7c4a98f0119dd15e600f800300961b644ab834502f622d42bc8a9f128115e600f800300961b7c4a984b71fc6368a0bdc4bb1fc600942cf8a8e803f0d140bd8957003e15e44a987cb0fae063c473812501ae23f23e5caed1e05049632981248af30d14025817b0d5e184c378401f803e233c45a828502f6255c3578eb3068a012c378817f0f961f5c2a9818f11ce32d4499857907460074258845901521ee450285b50bb633a4341880f0e6202640288a9501b128162a984590f721a0c0c78da90332074c4eb832d224d275e2a98c5e8faf007c50289508f97007c46788b5068a012c0bd86af0de225044ab8a9f11ce115c4a885991265007e0bd89570d5e0d143e587d711ce0aa40ca93a10046071c22b925f22a225449ed801f0ca2455c10291b30c7a15542f89369012e0b4c18192711f05071e0ca82a9038e072c0ed8ea516ea2d949ed47d7a7421f2c4a0817b2022255a3e5d1b118e2008c0bd89570d5e3acc2bc88e7195651022bcc8b511fa09bc32983451e06117c25b8b9b13ad15060bf8bf682f7195c0d9801b119e031433d8a410aa6006c22f8649018a3dec108820e8097012c4a8817b00361f2a0bdc17b124615040018579266e255c32f84a10096254445a830d17aa1f5c4a0817f185e211a025c6571266357c0d9804b1aa9357e0bd8bd5128224cc3309337116a248c4ab8a9f11ce1de41548ef48f97233c32b85930365)))) (q (q (q (ReplayFast.packedGroup 6 0x2141f38fe3003a0f9c6eb834902ea2a9400e8017003e11940f5836b86c223820f5c01d002e007c22784ff08ca27241b58ae10f52170c38190df03d50f9e1f3801d0dc21b7c250834902ea005c00f866f09fe1a1407a8c6700320dac5fa88131916446c7918c2710b6276c6908d1725690f9e00e8a6d003a0f9c9ec8ec50c9a408a1f3c17501ea0d241b5937722350dae00e8017003e19bc22784ff08ca27243d2880f11490d2600e84bb1f36030414f84651aa22a3c22f89950cce363a0bac01d02ea39840bd4175869205d400e836b107e48ca1b5c17522650d260ba836b069212842538fe31e764ffc45c436b803a119414980c7167203121a4c34502ea007400b801f0cde11940e4911b019e2b8a160c32f041619fc14e845f04b631344dd4175803a0216062804f8dbe19fc3658aec803b13fc00189ff010a0b043288e5b003a013c1a4892711d605d44694349800611941b58acd06910dae4ff80d7003a13fc16086370d0a119437d926718ce203c3d2846d139228c45c988e8869327fc06b8085009e007427f82c11cb618dc34284650df6154c62f9267196a0e4423587a10f4a1dec407868d23a60b4c29f832d003e50a4266404f803a13fc00189ff010a0b0472d804f00cf035c573404f8ca218dc2328069124e254447593a10a5226f200ec4ff000627fc04282c11cb6194434284650df6198c102829300d2249c4a88529003a284c9d084a111722f240bf804f09562fda00ec0030582194423289ff010a198c03489510a5213fc72d892705260814469817b24ce22e449b8f15179205fc142801d015e019a160c08513fe396c4ff868508ca1bec00182c10daa007c1b583490942128c2538fe3151e22c21a4c2130a5213fc57486b70a6600d43df854b1b7a0d2438c8d330e46113c40788130f4a309c2368bc91d26022a1b5c4ff00060b0436a801f0a52113c34284650df60dac2f6855b0ede39fc16b880f10122fec3d28a0f0ef614cc26584cd083a1c6438987810e76047468483e708e11dbe2948ae90bef442c35945ed86d6000c16086d5003e1a1423286fb09fe1ee447488eb151a3d9c96189b300061a1423286fb0bda1dbc2fb818e8f730dac27f800305821b5400f85291cfe0b5c4078bfb0f4a29521b5c4ff05821b5400f844f0d0a119437d836b0f7117b600185290d0a119437d876f0d650dae4ff84ff00061b5400f8529018a082c227823f0d0a119437d8553246a0dac2f286b317f63d4416b84a1094e2164332436b8aa611946b38d8506fe49ca160c46513aa000c294844f13fe08fc34284650df613fc06282c104161e84404868d05a60dac4708293046e020423684a3123d0dae27f800310121a1423286fb0f7a1e84294844f1ce2340448f84a31ec632bc2a5881b17b2009a160ca0f0ef61adc35984cb099a053c20e8312810b27fc001846509fe17b4109836b0582021406242c180d20b04552436b93fe17b4232918706d52b3629489d49463238c04388b08ed728c400145ed8bda27fc232836b8daa0b04342836b171917b64ff80030d0a119437d93a124ce2b9c034801f0a522b3449b893911c622c432885ed0ed639c2566c00308ca01a400f8529089e1a1437d84ff159a259479d8c850f4228543d28a0f0f7e28345538f3d13692b365e387c10f4a2b541744a31803e32146cd85291ce241d24ffc46513fe27523a3c3910e8d27fe4ff881d0f4a2b345958a30959b4374518c9ff103a1a1423286fb033d27fe0018529089e130434284650df62b345188b5f18a227fc4fe82b11892400a5afc00321ba3d52518ca31159a000c227846509fe2cac5af85b51ac60e4423584a324ce306c4174b5f8d0a119437d8b419992067c40743e787ce128c1ce4b2b9462154c0018529089e13fc232865311f2128c23583910ace16d46648813184e2f1c481845726324e8465a4acd800614a4227868508ca1bec27f87a10f4a1dec40784cb099a27d434680fb05a616c435c8b5f0189295696489bf217128c600186d5003e113c34284650df613fc633880f0f4a28c4329873e946323e44df88fe93ab447400f482f91f22b1c48f476f8d0a119437d84ff0edd20ae4328926902f237458d88f68feb283c3bd8ecc8f8703d47bc47b99d1e319a3b7c81b0e2b292c63346d588ca4472327cf8b0dc20a64576889514ca10cc5a04627861a04921b5c2991dfa199488e82c086c323b445488e311ca23a42758ba3137d089693388b1116622dc1b58360833f113c39f418f8a66266a0abc7c3033e246c105818f053a055c3138fe31fd23a8c70e4157831e24f44b081570b1625a20abc1570ede007c0cf893d044a063c4b086630da906f64a59151137d067e0c78961127a067c2d288d8833f24f4112818f12c2055c0de80230c9e007c38a819f0dab1b544b7464f844a063c32741bd8976055c4bb8907031e08944a5902d127a25843dc88d9191a007c2ce896f1c3206f449646d58daa252a3b7c22522391b568a8876f0da9189e0c784799c3624f2112c479059a089425b8fe30c4e25a40c790b312c1189e0c789610fea189c46c47f588f21fd40c78ceb1bf637c41124417882e26d4957422588f21fd425b82248feb4e843e147e1885e09740b682208f8723643dcc18f12c2189e2d2893c847b014403f42118aa648d454c8993102e02a20c7c23d0c4e) (ReplayFast.packedGroup 6 0x1a647c8069118a1ee406580691a3d032e0198907003a23ec1148033120e007447d8069055612dc2f5406980d20aac45580cb1212005c41f88fd11f21b0c47b84b1120605fc22082a5120e00748b684ef11f6389425b8a1311b90a9603480cb121220fc361890311f2006c2ce88fe8197032c152866b112d032e3578069055622ac1528903006637ec675890711ba23dc00e82d702fe23ec25b845301960acc2a988f91bb612c447e8a3d20410a9635786131e6623ec00e8907054a44e447b42a58d5e184c79988fb003a241c15288dd0c1223d2152c2ab115605fc3098f3311f60074483801b11fe129c04388f908820e5c545897913b101a615884e900d20aac15242b180d20aac15889070f0212dc47c87a911ba197c0cf47a99dde01a23c0c2af148a01a232fc8f70562241c43b82ab1156205c4098aad184e465448142b18d2a01a647c88fb00d223f400e89d9056223dc48380331206113c15588ab0cbe465436c87c116fe1e9498c42b191f6007489c890685570ac425e82ab0cc90ac61588e108cbf242447d801d120e00cc481890100d2437447e89d9147a19cc6ba42b191f600743d6890685570ac425e865f0f5a1ea400b86f105560ace3c088fe85570aac22a82b3118a23e40628681163a1ee62cc89008f5b00843d4c7a912060acc6c946fd8ce61bf23d4c033120e007447d84bd11fa21dc6a98ddd11ee098c1558e3f11b91e060198907003a23ec2ad82288efb19ac3e0880f193a1524344868d07e20b723b7c3a514c11cee2298ec5090e3f641d48f35277227ea393c72712311cd690789ca8e4f3eec7dc46fb8e72047236acc550bf6294c82c842f1fb11b2e7e780170d83081c44746678bf630a2312c19514ae39dc94945ed84c63f7c92285d9a53e1fa22e1c20d11c901560ca8ab5248a3df42b5840b0c824f0c8a983a31e22008c4428f6d039601540fe940689e72a1432544ab9c0a1c32246c4b1126d11c604e8a8513cd11861e784f30995112e1568d02883b200461387f7141e431a207c3730c4a0dda1f3cd4d1b390f8e06f8213033e2f1400183ab979a39fa18ace6709060c54242419f800619ac06f82d7003a3f8c0cf90dd0c8618fc32389fb06b1067e001866b0d0a037c16b8213003a19947f1826321ba0d641d58525187e126496682a506fe02bc20484e918e60ea451e819f1d910eae00e80df05ae000c33590dd06b20eac40e881b0eaa292c73f84e91b990eae74c800286b301a445988fb0d7a30ca18ac4090a4204d44e142e98a06112a06fc01d124212dc5bd801d124248cc55680df003e11547f1831505d239442308480862b0074052892085d300744909233033f0e8c9d080230006032c1528e530d02083c2308fb30e0a0b8c2b181f90ec607840e240dfa4662ab47f188f7000619ac9d088af123e13bc2948b9f18a1021618688fa80c7155c0498852803b0ba40428063033e0d6418a82e91272037c45d84a7010a240c03189650caa007400b801f0cde113c27f8c2c862b0ba40cf8063010a0c5449b859d12b60d661199132862b067c03180850b22164c2c389350466232a0cfc01d033e0c540ad88de862b067c04288dd00c623ac32a801d002e007c337844f09fe3a3c8af419f80c600740cf883f22660ba600e815b0189067e18a801d002e007c33784ff05d2056c485819f23090ba61748315003a005c00f866f089e3a3c33784ff163647720cfc01d002e007c337819e85d3018c042801d002e007c33784ff05d10c560318085003a005c00f866f09fe0c54174c90105d22bec49342e980c6007400b801f089e1a1473082e90f4a203c062815b1d8d0c56042801d0caa23e42c880c5035a240a0adc6df01e319fc067c8711d8a19341ac406381e2007400b801f0cde113c34284650a3613fc067815b01ea499c03183b9076e0eac1f1883f0d862fd4207831508da0aa450993c30102117c249939900fe3c348704063803a033c0ad80f501e2005c00f866f089e018c2fd83e7107e103e232926709fe1a145fa8c8b08d61eb476743e7803a018c3038605000a033c22f864d093e221c5bf86bf19ed018e067845f01e2119400e926702b603d40428017003e19bc22786850a3613fc41f860f0afa160c36183ab0c7a19140d180190bb22fd43268c8b18ce11b403186d7093e2044409808106c232241108bf10fb6309c9cc841114363c342d983e5079a103c21b8551069305f4014415b819e007441f855301e2005c00f844f09fe1194342926700461b0c752923d08be0314741860f076e0e3c30383911ffe11ac05787a90f4a1cd44078ead263d033e00e80cf0dc20d22067c01d0d862c040ad801d010a03c4361846524ce005c00f866f125222ec48b80cf103234420adc01d01e21b0c1f38cd502b6334c54d415b89fe11047568813184e16ac00588a681e3107400e80f10d82037a078c01d14da4e84309846501e22fcc7088727160103c600e86050c0e0014078815b083a007425d80430c8e27dc06240f1803a181c3028005004a11c423284bb17e602fc0788c6b14c511c620e8ee9003910769d0801d07ce1b7c362841d091a15fa20ec08520fd0f9e00e83499cda0312042c085003a0d241cecfeb0c990d2600e808506923b0c06243498c0a181c8358005205e117c6f5903f093d07ae7a9846a82eb1df41ce4085803a)) (q (ReplayFast.packedGroup 6 0x2e5a369c8fd02e6255c361801f12aa1fa44a7801511ce01ac31e86450aa6254452c87f90fee292c4d486d322a22f5c48882d314022a149b48beb180d280600f895511ce08ec0ca8597119d1b4e52c87f914961914321801f00da464c36989111306121c2748bd705a630c24c1d1930ac647d2369c239106505ce0b9891089fb190c6fe83a5188d10ee2a98a85252a0a4436941758c8a4f0c1138ac882e7005447387e9129e256400f89550d2e1b6c4a9817313b2163c4a8417392b2005447387e9129e1a5c36d8953003e0bb4103895502e622d4a1985a9119d05ce00f895500da1fa44a7801511ce0bb46d98941124623f4103898312b21a5c36d89531f5a1a140b9806d124605fc066801f12aa250447e93a910061c0c103898306a235ec18488cf180e06545a3417389fa4ea40bf8801184e1ccc3fc8a15094a15448ca843b087e1d9c093847302e605d230fc2ed12210d260bb83488a031b6c365891089fb13f428087668117329404545c7819a007c4aa8941094a01b449186c319da36ec16c87f9142a292c34485c70e1a1c8c30f808b08e5221605090fe8cbf0bb4612401592b2007c4aa891113ca00544ab865f019e3e7a42dcdc50d55197e32f8951129e256400a89571222298424ec55318aa135424e48558aa630aa32fc01512ae279432f89588d271554709465f803e25544888817019f1b6c06743978db63ef200ac01f12aa0e5c0368923003e00544aa406d803e255456689510cbe01b44ac89e528b22162036c01f00da255c4aa86c3159a2544253865b0ff2292c54688e70cda340417486af0d26254c4d989110fee283c03587b9028a33ec47e882d119e168c4eb894e8f731eb4296899a8d2701b47598957003e255436184a70cb61fe45258e370d262564297806d12ae2a34473801f12aa1b0c253865b0ff2292c75987f7141e280468080288d2701b400f89550d86129c32d8eb312b2200461387f7141e01ac3498bd91b9e24ca349c01f00da255c4aa8eb30d86129c32d8a8d11ce1fe45258d011002309c3498e151366140c2a4469380da007c4aa86c3094e196c3fb8a0f12b23acc500899a8cbf1a4c32f89588d2701b47438693028a149400f8957151a239c4aa806b14b21eb63fc87f71496283c4d886b28d27007c4aa86930f72253a349c65f0a8a2b3442a89508cbf2b344a8801f12aa19343038693287a197c4674693959a254400f895512223514349406d80da1eb442d89110cf60b9c75c485b959a254403681c70a8a21561dc84331acd1eb6566895100da071c00f8955129e216c4a986e90f5a151442a81fd19c51eb6374806d260a07f44428dac838f3b5c326406d959a25445738959094e071c00f895500d61eb432d87f7141e244433d8b8b1b3a254c1848a4f00d921ee18c820b1965071e29281c70f5b2b344a88a8d11ce007c4aa826b05020a0c47e88cf116a069406084ad08be415424f41c79222071c499801f12aa19ec52787ac838f2b344a8852515ce25643f4894f038e23f4488867b04164cea0e3c01f12aa129c32d87f713521fe4296852f0e321ca453f852f003e255403581c7019a21ea0e3c941151a071c4734ae78cee1b7476b9302959b007c4aa8a8d11ce24445738941094a2b34184831f0632256447e826b24a2196a566c01f12aa205c566895715ce2444036c6e905ce19ec8488e8500d92b9e5668957122219ec527913495cb19ec52782e70dba0c7c03685170a322cea56ac6770dba2dc430cc6770dba1862566c911159a256456a852f14b21fdc50786851d662a9c54688e70ff2292c680899b05d226ca571c7430aa12b565668a590fee283c6248958959b444c4a98a9b8cfe21ae371886b0c9a180c76a486b8dc63b644354a8d94c22a3400f89551266008c2d685a1119e253c15081fd17a52a3600f8955126616b42d088cf129e0bd484e819508e10e5e1cb8a6c85730ae43264a8b87723aaa538c3b904ad29b600f89550d86196a531ca170d65298600f895510b321644a94a598d86007c4aa8a55872e196a51ec16716c927661ce89d893b716a44a9449d8db612724ecc91104163b0c33f89b70c0a27561d6800482e705cc05880d493970bb47ee49c99e1a0e942b682311da5270e2a989bd88b226ea25ac4b515c9265e04a8ab1057925e69b48de6858b082c16288d394e20b42453c7f7141e19c455b48a5852e082c4cb489788b200f41d284871f1237d403a82ca911f07940b68433000922161738910814f0c6c05345c58b8a00a243bc1fd05420dd2438c051058d216e00f895510b3169c49942ab88b2296415548558b46233a361c6c31067233c00f865f12a91b0e00f86c304c625543f4894f032a20cc47e827104ee248c45a893309e6065400f89550b4e43544a948338d861fa44a78195003e255413182051066248c14488b5107f13cc42a4833832a46cc102801f12aa42f417a881992a2205e2c789528fd3007c4aa87b98b4224ca3d6c5a712a51ea62d0894e8f0332a490d46c391ce007c4aa8283116a09ac47e827d1246098c41989108cbf16b449944a7803e25541cbc4af12650c5e2ca8932856700740ab42b1a6860f7a02ac2a100a90aae22c91ec854b2004613841d1b7a0c4a117c5530f6208e47ef422983fa0dd45168f1902be3c3a024c049062d032e5228453096e4b34242822f1825) (ReplayFast.packedGroup 6 0x22c2033c04f237a2a3c30480330a7e0054421806700ee000c87285292416207441087a5184e0374275922e81bb000c00a852924ce1dac06e40678066013c29f875100060d84917404f8a7e013c0338077062d013e14e820b1946055c00e818307ae14fc8a882111286248400a866f053a013c4a280030ca21af433284a10756107c961868d05b226cc24e8821184e152c0bf93a1116512763288875031d107e4048813141e309c35b854b061205fc2e188b28757194433782d716362fdc4048a0f07560d2c35b43d782ae00744a38183053a4afc0ab801d0422250c197935f07ad0b063268ec28423195c10882c1019d08460ab801d03063c5c29f86af0de208444a286bd0ca21abc78b820b02ae00740c18921083e14fc8a886f117f6084466c441f803a0b4c16b90b711c90c5e00d8033062e4dc21ebc58712890c5e00180150a5200cc00c91bd0c1219cc18b84eb0ca21acc40e88210f4a309c6428bc70b0e24d21b0c465003a055c1c18033237a182400a8c8b00ce035c1b08ae10c7614a400e8157006600542278ae109d64b3a1c1c20b0cf618242a98649246a0e0a18bc44f124e23ac29484eb16aa05ec45c42df82ee0c3c1a840778cf600cc36c80768407198414e8b0083b331140ec80cf0a520054010867b0a4a0f5c22d86ab282613820ecc6190db224aa095c0c5123104a68c98208819f000c4ba4015802a007c6f640b783f2076200fc911003e254c00a8669016e033c4ab401f803e080a036c3ef0a961c2409482d50431007e18b8951016e255c09588e705be1fe453f806d1246007c4aa827d102e2e3c6084317803e255448880b712ae127442c412b803e255409588cf13b6129c18b80b712ae005433486db1f9e1b047ee412b883e02dc4ab812b040a0a3c30f8236825704ac05b85df12ad04ae05b8957002a272c47e8911003e255418b894100da248c9d488030e061fe450a8271083e129405b89570426005431c82071bce43fc0ca88b5129e05fc1cc83510ece049c0958b96883f00546f68081003e255405b8957002a19a428084e9083e253c4e586a90db63e7a20fc41f0cd2295c17f8131250e3f72280c01f12aa0c5c4a084a5016e255c00a86690c7201b44918b9704e223f44ec85011031129e6f68014883f3e4c7ee431794c202dc4ab80151fc237b2104c48711260e942b292b0816f19b400ac20911ce02dc4ab806d1246007c4aa8015094e05e613e806b2596196c28285030fee283c4d9818b0f7102de00f8955016e0c5c4a840b780da005420f8f031222082c184867b003e255405b88b51f4e233c22f87530b8d02de00a806d1246107c18684a7003e2554035820911ce0b7c3fb8a0f03162004613873302fe2a0c38c872902f202dc5a5417980da248c10488e7003e255416f88010e6601ac00a87f7141e062c253841f061a309c0bf8a830e321ca40bc89b50f6a3c0c18489110cf61a144a084590c2e149454483ef0a1505e605b81788c2f082c4dd85571a7a45547d48260883f007c4aa806b002a082447382df0fee283c4008733122219ec35b8525083e23f43b288b50f52116430b905113751ea60368923003e1b4c4a0476588be03ae060820b1b1e127c1db905f1afa09840758251021636fa369c0cd169602bc44546178cf6007c4aa8459093e24cc1db820f0ea61ea220fc015003e2554035806d1246082447382df0fee26a47ce42df803e2554036892304fa2952104c01f12aa01b44918209116a12cc14482df0fee196a16fc06d1246082445a817f003e255414484b3002a01ac507818b05be255c32d87f9100229e45258c27150626d420f8c9d07de1c2216fca0f05be177e1848b3c85bf007c4aa806d124601ac00a818b041222d435b89df14ea177c16f89568bbf01b4491817f003e255414484b3002a01ac32d8ad71002309c20fca2517124b6216fc06d124605fc00f8955051212cc10986850cb620044018733184e1c0c1aa8351083e1d2c3b2879505be00ac093812b0aa2185c22184b503dd0826488820704260054357801f12aa01b4066820911fa3c0c2ef867b05da1b4c22c8885119e302477b824713d6429c697859712a212e480284988da7007c4aa806d124609c400a806b12824ea43fb8a0f1352062c53a89b88d8701ac4dc45df803e25540368923041223f413880151e0601ac4ab85df1282454425293a915ae10743fb8a0f14ea00da2efc911040e1db47d884091e1a22144194209841220ca2e3c5a3129d082611f80cd0426005400f895500d6129c3f48195129e1b4c361865b0ff21fdc5258a0f0b8e11942ef82090d6d171e2e389568da71fa40ca894f12220bb400f86d312a91fa625382910fd2203c53c8a6c8fd324441038bdd0fd208d22e3d1510b8e1a323f4c91105a60bb44ab91510d191b4e2c483e112a105ce14882051cee325c8bc408b90a6117c5288092802b05cc4ab8959011629643fc8a4b122200548a893f90d190056488808b12b20cbc4f2801511ce1fa44a7817312ae29643fc8a4b08b231944c19193090e13a44f7868c811700544738911040e022c36989e513f5022e369817312ae1b0c00f8955002a239c3f4894f00da248c4a09151094a36ec3fc8a1514963d9c34686891222279416982071402020411b823b032a0aec0668c1d08d60fd40454a01803e255436184a5183a))) (q (q (ReplayFast.packedGroup 6 0x11406b80f502ae19ec0c685b50d56145c0278013004212dc229848516ba0ea41bf8f26804319ec0228453096e063406b85b50d56145c01080a5002611fc0e4887d19cd07262298557076e414c61f418d81ae063407a81570cf616d40228fc50a2e1a9400980690db2000c3298843006600640108015014a14a4359881d0eaa291c1698453096e10a20c6c0d70b6a029402785531b4a15a206bc843002601a40c680dd002a035c00c81c90cf619fc0ab80030ca603a20e4c18d008a0294027845916390376052804f008a1a0422a8b1c81af0374019804f008a06340128553014a004c0e48cb50746083c22984b70ea64b542f58c7d1aae38bc26a854502c2059c7b480d713cd07261668044831b01141018015148a004c02781c91076004c027818d014a0ad402281fb0cba079c06e8455049a0014019820f24f621f474f83af1e690936340805b15fa19142ab811124dd07ee42b8dd0831b01140f38f0f009e004c3759013008a079c22a8681009e004c0fa81fb035206347d984951d5503766a280dc8407072402282cd00260294101804f19fe0112101c843014a0724019815704061a244048a0f009e01140098069097a3bac55680030ca6228c56388c90b4a263a101c1c9006613bc0ab41c9809e2c02074c529201235a2052c0450c1202940ab87790c29029633f8013008a081c7ca86f713f638240dd404f808a3bbc0228d5901d2013c0228bd5096e114c00986f1014a154c1618ac31bb621e4533818d0746513c64f817b81320402027c04517aa114c074815718e2004c4218069002e007c06e804f01ea33244098c2702f606ec04084ef1842322a0ddc4b708a600c42f3848482f713bc904404f8aa603a40228c710de219fc741944f0f76358c557804f081a48a444b40e98d2a0116022801d02ae1d44022801d02ae19ec019853f002605ec07484350dce0b9c053859f0aa62bf2074c01300d2000c3298045003a055c019853f002a210c074892902c614a490a8821184e45f2074c045002601a400186530a7e03a20cdc20f0ea505ee0018045003a055c00d8045003a055c89c80331916011429f801300d2194c074c015089e308a022c53f002a004c034817b124201140ab860911ca099407489f3000503a6022875102ad037633f85fb282a1b7c906930b09c640aca108631085e06ec2c1404582f6248429f8015002601a402285bd01ba3de400140dd82b6066a022c19b01d2239406e88cd0d0a05ec490853f002a210c00980690cae250c2a99151163620245078ac7019e17eca1086df0089066e009806901d223940bd892127ee251a074c0dd119a1a140bd8dfb01d22a8206ec19b11ca1de406e419b82f6248416b801300d209b4342853f10861f2a0bdc01303062334498819b02f6115c41d85a51286154c939417b82f624c20cdc67f063e1b84774417b8306403a0b1c4eb1241032e206875a809f0ccc198818c806312dc70740138026082c340804f08aa19240658031053e0a4c0b18e6716b9058e01882930026032c14f820b0d02013c22a864906561d8c6fa8b5c819700c4009820b0d02013c22a86490aa6269203bc163007304cc612401380260cbc33f804f0416032c0bd803900ee324c2198a3d05de209c0c6417b8196004c197864f04161fcc612814102f6297c0b189f682f7050418340cb802619fc027820b13f6032c8aa83851df5032e009867f009e082c1978a5f04b60a7c7338c948027004c0ab867b009e082c4fd80cb0aae116425b915513d2126c6678dfe8197013c25b801302ae032c0278fc10cf6013c10589fb0c1215641c292cc8197004c0ab820b009e19ec4fd8553237a05ec6a340138392004a018ca45009d004e018800300260054027823f033614a400182030ca2032c4ad4203802a000c33980f52012206c3599331019700542778003144620244098a0f184e312449388b902fe12342a540318d0a004c01886f11e2e44ca018c04f2362000c00a852909de013c7e08613002619cc25b80cb154a394c057824d0406194401888b9126e23ac16b84b10a81093640e881b0e62292c1268b1b01bd093647088c31152238c108c4b10d35080e5528003002a14a4277804f1f82004c33983e30bed004e342804f00260724101820b009e154c16182b1246a093462f8851140a37bc89342038d0a472a0e4cb49009d004e009882d053227f4580401383921a14101804f1f82082c22984b7049a0c54108863d1e1e17f4009857b18f909360278a45065a0cac1268a8b03190846307804f1f8212dc229820b062a18f462f810b053a08441d4429d809e15e4108c3af058d080e34286f104050726342804f0526198c5dd86f11485035e92b82c680cf4554130404f80ce055c06b801d009e23340ad80dd928e16ac49840d7809e019c29f80dd0006055c00e801522a21af414e8651128a035c45989310422072214ec003003a31744a38211803a0d143378a8f24ce22cc0bf8bf70a960b5c3de88e5141e1de46b9894481bb019c0ab8003003a14fc00a892110820074459893101ba07264a385b921d5037600e8e5b124101de36c8aec80cf210c033875100ed019e8de806702f61824019804f0a7e000c1c1845f03923dec2aa91551a62426c32e8c4509d215d400a844f01ba24a479d88ed0d8e2d5206ec44f0ca214a46ba88e3259e) (ReplayFast.packedGroup 6 0x18440f28260892b127c21183ba891b09bc242c1dd08ff164411540678c8a069c2ab806688f309bc0ee84578b260a7a21ac0c1161107d6316862903ea09320d5c0a30355039e97680e68007000c36944298006377a20fc003132d1036001872687c7000c71443d780062f0a1d7c00314810eb60018b868757000c4be4385800646aa1c1c0031f490db60018db286d7000c7f3436180063c221acc00324d10d060018cb0867b000c8b84337800633ca007c003001d0cce001944a8663000c95b431780064c9218ac00324850ade00182b6860f000c90942ef8006492a171c00321b50b36001912e858b000c4bf42c1800643ba15ec003215d093e001824e8577000c71d42b580063762159c00318190ac60018ad8855f000c15d42a980060af214fc00311ad0a76001892a8533000c379429380062412137c00312d9099600186ec849b000c3774243800625ca119c0030de908ae001893a844b000c25f4203800625220fdc00311dd079e00188bc83bb000c4b341db8006257a0e2c1c5055a008a0e4c4ef11e1007e7fa88dc802f292c00b801f23a2218a0e3c64d08be26ac36b41bb8972027c44841ad851212cc32d41ab96b6121a048c0030132024425f419f95860012052c0a50ed906360018fdf120a2f7c49540df85ae01f632c8e8117ed01de00180391231012607a8cc8807301dc197820b0cfe005c01c8057009209840d382c905a22ccc09981148093063401cc20b002e0cbc01c867f033d00e603b832f041619fc00b826100fa06941688049167e2ccc01c811480931934001930904160cbc12d829b051e09840d2826300ee08fc00b801f1d861804002814508f203d4664880f14f2037c925804881bf196c5378589257501260018017003e1abc0ab89732896259c4958d41117a1a2c0bf88110cb21f6c2f9804880fb082c19782610cfe117c32481ab0aee0b0203bcc25035a082c197867f05a204cc03b8261002e06ec6b281a526122cfc06f8115000a10cc218807d093d06ee0d6807704160cbc33f82d104c2071c0dd805b1cc606aa0e3c20b0cfe2cfc1d689c68377000c105832f04b619fc7c7836d0de906b6105832f0cfe0b4403b8261035a06ec33f8077035a04cc2ed820b065e096c130805b03c6076c0e3862d21fa15ba0e3c22b24b106ee33f81ab0bf6359c761842f199e3ed20d6c1330bb6082c197825b04c235940d281b70ade193422f8ec3093e1804554419f91a60b2203bc32f041619fc03b418d865e19fc00b805b0589056e043887280ef0b4400b807682af2d3c00b90d081cf024403f40df80061bd45b340dd8512230206bc67309a503163018004814b3ec4204888517ba42247868f7280f3258c9d280ce80e7000c33d8a4f0972114c68a89af0a2e14641d1820f25da426c03f810b026e327c15b4069800645d2031c2f7008b37f45244033838e2b9a018c6511525000e00180c480431b3c97e864c803b005c00f401ba85a249200cc64500c5004e07381888007000c00d802115b9000e00d801d096e1a540198eed002a004c1578c870005004e9d0801d0d2a055c019801b1dda005401880f50042332400988e911d6161c4764013902a1c0c00d801d0d2a00840198eed002a000c33f801300d2081c64581bb1a4209bc0bf801905a60d4418489f7167e3aba00cc2a91605000e00c815701ea008442180130006437407440338062008400d801d0d2a055c07a84b708a6004c0348ceb2742284c0ad8b83266a000c86e8e6f008a2ae494b801509d20f343408e0b09c900c600e869502ae12dc010803119d64e840ad819e8063007434a8157003603d425b801300d20064776801500620abc6438fa1000500c600d801d0d2a055c0098069004203d442180df04ca0b5c59a8081274206ea00ec01d0306248400d89430042251429f801525a2006c00980690066056c0ab87c30005007600e81570066006c01093ad003a055c12184db0cf61824019853f002a006c421801300d200c436c8ea90d520b4c1b58655002a113c19b8224806314fc00a844f215a000a00dc03100e601e40c1801b056501ce03980798062008400980790066056c0ab89ff26b101e6010913280e701cc01880211086004c0348657003608cc0ab801d128a239449889210caa0b5c1ac80cf035a4ed2039c07309763e5c0108033226501ce0ab84bb1f2e007401888cd1262008400e85991289013e976909a806300c42aa83a3009e01e46388d84809f12dc018845307461214434855500263e2490e845d0d02013c7978d250a89013e01883a30aaa114c25b8869090a3e2490e86810c12041419e807313d2059c0274073a43a1a044348609090a004c382804f8a42032c2b68231058d0116010801321ba000c25b8453108601a4022899f01bd011699a80e88063011410784b708a60084009804f2342320c2428483006214440a08c4f1a46016c163834117aa0d94522403188a6013c8d080310082498c229804f234200c4020807325da004c25b8ce71a6d01ce02792ed08a6468401184b709061214022820f0042004c340866505c61d8c4fd927d17aa4d041b281dd0ac6071415a404f896e114c01092c6808b12dc229802100e646948a04021831a035c2da80210aa601146b183a3014a0b1c10784531faa0374028804e814b4b5419e922a809f12dc0398d368043)) (q (ReplayFast.packedGroup 6 0x309c58c854d094203f437c87990792110a07ec0cf0a52051407e8159099a02bc22684990c76126a06bc5b501aa14a414e89b313360c3c0bb86b91042309c58c87970792153206ac67b0a520a7427484f10d563e4c4d982d31336051418781771e1e1ae410c8b68816b156c1998203025619ec2c280cf0a520a7433885bf0b6a17942fa84290b62035410880b501ae133c31b84e909e21adc3558f931366208c169821913361c0c16f40b58cf614a414e85b50f661e6c38187bf10362b1c14984531376155c11583550e1e26cc395899b02ee056405a84b1163213a43558f9305a608641a84355a2aa114c08d84f116321284159829b012a009458242118b62033c2fa8529053a19c4184830f060e285c105870909e2133c3cd87bf16321284159814d88a626540608991137503562d88585019e10a42fa85e50ab60ccc095867b0ce216fc2db80fb01aa0c245d0830681ab03ec33d80cf0a52080c2da80d50d6e207441088230e621d546138703029a3e4c93e8c92829b14a414e81fb04322de45858711136605fc4f0874f13360d54169814d03de1aac10884e90f2d08660fd8263058a0aec24e829e81ab03ec33d80cf0a520a7431b82cd08a6082c4dd855722aa01fc0408e09012a07ec0f382b304f6035453f879b043238c426540d582fe09ec397877301aa2de40a680288c770ee428e45858ab60ccc37884b58db603c4095434785da04aa19ac44f068d0ae63088be9051a1b8c15c400780920814003863d0c7e19dc0ff90250c761afc19a80f50cb10cd60ff9025073a16d419a85bd038e409c0d394051b064f3219ac1ff204a0cd42538658838f18140e38d6684af4c8c12b43358cb216e412bc8d50b5a24e20e3c42f0846409c2c240078b6a012437586e1064a3f6419a832f000e071c48b41ff9fb218141ce83b904ae2d320e3c0490dc23f6430281c714e240720e3c5b700921bac37081ff038e16a446841c78dc23f6430281c683ff16d41928fd9066a001c379826e800f12d436d8663000e07fa379cfd90c0a16dc0ed81c78aa6071a378c26f0b6e076a377c6db14a51bb65558bc88dd7012410286eb0db22a5c7ec46eb8dc21b1437581c68b0b052ca028d12838f0cd47ec83b9038e1612375c55301ea1b9e01c891a8033155c1028291252a3fa400c46e18092081436cc39d1cc61b5c6e989d48cdb1fe452590772625129e2dc826e80930124471419f889e106a024c0490b6a00740fd84af0d9a12ec36c865b0ff228545258cc911e219dc2d388ed0b961b6c2e888e914a6170c4728b151456315c3364049803a07ec25786cd09761b6425388ed0bf61b842928c5511e2196c3fc8a4b002e01244e385870aa6067a370c1fb095e1b3425d8b17094e23b437086d90bf600740fd84af0d9a12ec0358549086e1b9c478865b0ff2292c65780170092239433f8553134627ea373c6d9094e23b433b8c550db6294c819864c8dc300742748b730391129e2d381fa821b1b6c33b84a7021a193205bc193016d1b7e36d80f08db323ac6a181fa8d9b07ec36686d59a1623b2366c6e30d991b4e33b886a8d9b03c446f46c9842615e2136c989052609b414f46c78c8218fc06089950fc2363a00cc55300311b06024801c8d07069454541e1966e078410645f7889e4292104c459041112d636d84b488c319d423043b58c0a0ed2123c557048d10ee2aa843a8a431b742fb42f18cf60bc2260c4c10a41151626086828a3b13042a2451b8982147208ac4c102291396260851a87bf13041ef41178982045a00ac4e50029137626e801489c3138400a46bd98c60052088c1110029041e083801487b70f6c00a450d8a1a0052288c5110029145628a80148207040c00a44d789ae0052084c1090029043e087801489b3136400a450f8a1e00521ecc3d90029144e28980148a7714ec00a45378a6e005222dc45b0029115622a80148cf319e400a46818d02005234dc68502ae340234ac557076e3c9a336c0f10e7505e63368178831f19cc0c74229854208a20aac64502a919be3388b0e8b1b19ac2c642f980b60be2332cfdd239103a633780e88cc71b6c39a422f98fe08ba0dec4c10379198634e91668cbb09ec8df4659976a090a05ec2970179195e25c8e2e8cab0b8c9904653a3fe08aa327c2e3237118ee1ce86c881cf117c07342099bfa08221f6c3ed0efd12d633b86d488c3113c230428b851612d231cc03f2161091e321887c81a7034c12345338ce614ca1b6c2ed06d90c861908c4288774f0c21d4629950e229230fc5530f6118562ab905c8c231b8c3664609851a29da08cc553023117de17b8d708be700bc72f41e383c62c7a2f5c6dd1421179e14792448bbf19dc57745c785423eba2e1c4eb137d0d9e33d836685370a6c6e343978cfe0e5a2dec5fb2101167e54a826e8b0f19fc4db4579a5ca04aa2bad2910455158e8bb81da8ab34a3c1014541a51604aa29fd2a10255146688480ce8a03463409544e79a6a0a7a271c9cb02ad137e1bf90aa89b7502414f44bd9e1e127225dc4bb04fa247c25d827d050612f445744d38b2a247a25fc4df002912ee4718d4907c6098c4708289097622a225ecd4907c6098c25dc0c108be12ec2ca92de897706947f4825f0c8a02a41db905d111e127a25bc4e70029129e36d86770ff63e3224eca990c8a328a218c4311412) (ReplayFast.packedGroup 6 0x76c35785b50aa604ac178867b05320b0c7e285671c8a11dca274083811a090c02381db010607340fd408387ee0a740bf80cd011a090c357804703b616d41098687025619ec38683eb13c20c2418380d70416208c1f885c90106228409643f18cf60f9424443eb811a090c095867b008e076c1fb8687053a05fc33885b50ee21dfc1f883eb1926143c22686370a523fcc2148553289e31d2386c04703b602341218687053a05fc06687750eee1d54613870d0ee20acc5c440d78d5e0c24183875b03ba35cc28780d70ec91c3613d82168d0f1abc309829905e204aa1fbc08d04861abc2da84e907ee12ae15e812a87ef0a74023808d095607ec1fb824303b616d430987710b920a740fd827b09d205fc066811b09e2115433c86ab02563f141d282c3090e07746fa8f8900ea49c497444ab8486076c0e6c36d0255023614e804703b61abc2da8685094e170412684ab09d21a1c282870d0e121c8c046817f039a07ec3a8879903ba4ba41838c7f0f530a7c32ec5990455073606682b3053a09ec115821702fe1d6453f8c270ee62d8c32e89b4811b0a7423281db03ce1ec40fd81cd03ba0ad440e8755011a08720e6c1e70d5e1a1412682c31b524e4c0e68041013e3452255c5c1094e0a7402381db08ca16d43d481e70f6207ec1778c0f101e20243aa8a0f0f660a7c15a81dd0aa60b0c64f811b0956087215ac84718920c3415a47b38ce20aec5fe47b184561abc342824d04721d4414f859903b91ea63578685049a1704253804703b619c42da87850f2e1d440ee812b045616643b7829e8f33033414e818d050a31fc14f475182961d423cbc29d02fe07ec177827b17ee087c297852d010600a23c2c0cd05651d466d482c30ea11dfe16982d71c8a090a3bcc45513751dc616a85c887d716d41f283f107ee0fac2e082430cf63f14355850f0a52153470684ca8ddb1bb423542b185624cea3b7c195156a260c2b745858a2a16123b5c11100fd1d9e1b682ed28051d967e28e448ec71dbc0b9475b8aa619ec4de4751832e0cea3a7c67f014227ec4c189ae8e77116c3a945c9805a1f742e444438886152239ac69315611c9633d84e50d011a6663486991a611c4622a8df5090e0e8c08846f18632143491c45bf8c7a1d240cb828d270e2cb226cc11109b2155432445858a260102199c4a11b1d011e02382a983ba07be2c5822a809714a42278864808f156c19980470b0a012c39384eb089e033c294812b0ce207bc3d08a150ef62c8c3df84cb1c920b341e880fb0ffa2c6414e41ef8b8608aa025c55b066604ac2c286f10b6a01bc025830908b619ec0bb83070dd21afa037c45b0cf63e4c10386490a2a144c2ab8041022249f2025c55b0de2011c22d8333025619ec2c280cf0b7e16d40fd804b0eea1f0440e81ef053a086403784e90b6e079c5c089e084b3082c43c832b034e0aa412c45b7859a116c07586f3065605da037c6370b4a079c5e48525165e01bc37b4219853a07ec33886b514ea0b142f283490e12086495345a58cc60b32162c6710316285c35a41ef84561ca4234404b8e4e16fc2db85b50eaa012c0f3808727660a7439282c480971c9c06786710456012c27482c503de0a6c234c5a5053d0b1637492a883df1d5416682c50e7e11a410d404b8ab611941a0822b019a2efc3d28671172611cc04485a50e1e1c4414f872b0e9e0a6c14981ef0e520a74162874d009602ca394c6e905ce133c75e86ad0bfa430a393c4a304551c9627487a50ab60cf423946f788ca079c37ac383015e2d2a379c53b0a6e0012375c44f09d620f45e4408b840a0a4410681e101822be404542298dd20bdc3a490f90d7e08a4356813f27d6146a370c26304fe35f40f346bf8cf21a9c35285131441198e14d863b853e16c62d2822a899f1ba478c449d84fe079a21cc6490aae00648aa8382808f156c37883330406011c1e4ca4f01ab19ec09540478ab60ccc10185850de216d402380d502550d5625c849f176637d21a9c4dd231e005216fcda718b6477c27040d58cf2143c35582d31f263f1406a82df03cd0c3e2ab809485bf143c22a84b91a2a12040bec39f0129035614e80d5061205f418340d78a1e115433c817703ba035c624421182220b420bec4550cf208ac0bb858b03b905de4dd861700ce155c29b8111130903560fd827b02fe033428784550cf2033c33889e125d21dd43b881dd0eaa283c06a86b701af14941d684e107fa37d476940d5859a056442780590d060a7a05ac1fb07c62c2a023c0b50ab60ccc101812b0cf616140678529053a19c42df85b501aa10440ac86b3103a1d5402384e909e21aac7c9870f05a607ec3928217043a09ec04640478ce214a4359881b0f360f4402384cf01ae05f45d2415985820b3422989bb0662155c03380fd9a7a001206bc5290ce23fcc21c822a81ab02d4101812b0b0a033c294829d0ab60ccc2df85b70b6a03540ee82c11892208c38180d7069214a4624881d0fa219c47f9858b08861e543c283b1100d035e33d829d09d213c43558f930e2226cc16981fb0e9e266c187817705be0d4c15d81ee81ab156c199812b0cf616140678529053a19c437885bf0b6e16d406a80d701fa0c24183820b02b22c643df87bd0f36283c3598637140d056625082b3029b082c0a640fd853a05f406785290d72206c41088230f36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39242a58737028d053e33d82ed1f264a1c5a181350a3502ae055804b00621abc02381db0b6a04ac0db84a704de28bc12182bd029e19ec2a9845b1ef61d4c34a820e829f13a41018671089e14a411584a3178e1f043df87bd0f4a1e6c50793b71c92132c35c814f143106de02381db0d5e04ac10980ab053e012c2a98031040619c456181b9059a082c19886e108be3dec32482430d0206dc27f824b85de2ff20dcc04b008e076c2a98031015604ac10181b9089a113c340834f0495084605382108a7b12dc27083ff22510846107868104210fee292853b0de61524787843703e90d3e34a88450a76317a0dcc1db0aa606e42928529108a1a0422d824b841e19220dcc6711a9a49343de87a103b6154c10186710d661794307822b0372128c9db824b212a4d1a125c61309fe17220dcc1db0b6a0f948a341b78c7e190431a8d7f0dc24bfc0f340ab808e076c02585530d5e16d405584a70486159c0db829901aa2bd20dbc04b0d5e011c0ed81b70ec20b320dbc04703b6012c2a985b50156129c2b38391011a090c357826f0062080c0778c7b103a1e94095867b057a13a4204845f0ea601041078e850a2a0dfc26a844f138104960d28f5a81df076c04685530ace1abc184812b0cf60af47428f208157011c0ed86af0096049406885b50062092c18481fd077e154c1018ac3000a04ac1a78569036e212412184ff08be0efc2a98ac3000a1abc06881fd029606dc0dc83fb076e31f41128c61030a02fc17280ab01dd0fee69e810b0d020b1c6c1852905a61d74316434f8d5e03442a986710afe16042f2822b0e520edc251824309fe34f4340844f0a5240320e2c1fd038a3cfa068c553059a43dc0d280d118bd092e2da81db077e154c101834f1586092c002829321ee0694068c0c901a1092e27f81fd03b616d40a581fb0aa62b0c00283fb0bca092a1fdcc791f062074169875502560c74630939503cd0d3e0fe81db0aa6090c3749060824b012c02381db0b6a052c0fd855300620a741fd812515320a4c2bf81b50c4e3804121412583d20a740ed814b03f61abc2f285fd0c4614f41668293060e0f8c63c88230e0604941a7824305a61a9c3568725025514f6095833122d50fee2da804703b600c4025855307f6179478785670a7a06944c9837f0152030c1308c99025514f60ed85b5029619c43578293060e0f8c7a043fb8aa618b42b384df1acd0efe2a985ff034607cc2c1862d09be159a025c03104061abc02381db0b6a0b042148083009604ac1df829d016e090c12684a70b8213fc29e81f30c6618ac1fd843703ca0b4c5fd8f8317ae14b41838813069210d461392670aa114f610186af058210a40ed804b016e090c27f86810ce214f41698f8306120c1c1058fa705a2079c933936922ae1e5a29ec6af0a7a3e0c1848be7060d14f60ed82ef040e06548d9853c87f71a043198cbd0c56079416382c9021219145868c9e816f116c35782450532108437981f309620fec28a85130d4202dc02043fb8d02391400a8fc507020fec107862d03ca0b42258c4d7022239142aa941f1f89108634083dd021204442aa83810ace327c20484dc87bb138425b85150a260e041ee8af3008210840fc8f04877f16d402381db0062020c025812b077e0b9c72285150a260104239c1930c710efe02381db0062020c025820303ba116c0958cad03f60d1434081b104860efc149820b06320a5412d8b53189a03248aa86f305a200141ed8109076613745b6838e877f19c41df881b154e33ec4da8bcb1eca0b6c044821d901e1d5410e43bf89fe17042dc8671142a292c7b2899d13661e741df8aa719f6266a1dfc81d10421f4461388070b5e0f0c1e083bf08e615242a880870a5e009a025c1dd0096080a244c6810416136416742458d02311435385131f89048e12293950165020e14f865d03b900c609580310486129c041804703b61abc2da81230aa60b0c7e383eb1586029c6c182b508ef11dc8938c5e88ef3c9c89383f79e1e07d474642b58aa621c464f41238062090c2538083008e076c214812303ba090c3d481dd0d5e0b0423286710b6a03940fd83eb041e04441fb881d10360ad439f43f78d02115433886b3108e149418484e1059614347e342b58b82292c34d812d8e1e1142091c1dd0d5e0b041218d7310363a5422687a909de07746b9881b14962f5c16981db0ce216d407281fb02460fac10783f704560ad409681e70ace12e404a83a50906411c03f43f789de14a48aa92ed0526079c5cf822a87d7155461542b59042309c277852909622e7c2a5829302e20c6490d412381ca07ec2778529007e00ec0c98c9f04561a4c096915525da048a096c22b09de14a484d93090972048e1498b9f03cd00c60418345008e076c33886af0b6a04ac17382f11c8a1ba42748dfd1926143c1378a2f0a5211642dd812303ba0b049058821184e11e40c9822b0d2611040188ff30a92079c0b884a1012a0ab443f41238a5207ec33d86af0aa602344dd822b059a0a4c1eb84410d663fcc40e88210eaa2efc61381491b32009c091821681af0b3414b8bdb20aa217a046c5532871020e023808d0486020c06b81dd01aa0a7415a881d177e079c0ed812d07d604aa1f8c4531b190fae22c84b91376030484d412d82561abc18382930486076c1b683e31a31035e0468243008e) (ReplayFast.packedGroup 6 0x77423f862b000a3184851867f1a7911fe303943c80b716d406283e30eca11fc024826b0ee20314024826b048609a40f3826f07c60074208805b068a08ac32687850406114c25c87d521151e1622084ef1992204c613880f0f4a128c2278bc7276e154429587428ee3295c17d83aa88ff1e1411587650f0a09bc22080c503f609a416685190b6a0f5c0d883e3068a098c517837d048609942c881dd0ee23174282847e8ee3154c2da80c50a323e843c281fb04d2079c16683e304c614943b8845b268612e42ac84ff15721b6618485f30db204aa23fcb8b18ba207c28187e715a6186a1bec67104de11040f382cd00b601642da81b114ae175417d818703b21ad440e881f0fce186c1b581e906fa0dcc34e847f068509261dc920708be092424f447f823619c41a28793079a1cfc2268ad3079e1d6a0ecca5705f617542da8345061211fc1bb812b03d21a7430d81d90fc51e4e33892970b6611fc3ec81e90fca186a3c2c7650eff1e44a2d4771877202ea225c2fb08951d962da80c507ae0f8c0fe85cb0bb617343b282cd0a320f5c1f181fd018a1dc41358cc50eeb15d42ca88ea8ee3098c0fd824304d2079c0c3877108fe14dc662842915724a5c27483cd097e0424095447f861211fc1b947719f423314214476584c60124371826b060a0c7c09540c587c60f5c131829319361dd43c2890303fa1d9448486e3153e03142e585cd0efe0c12062c6e303fa3c6421380c48ecb0f5c3ba878512060f8c0fe87650ee2179431687971202154c3c98d828f2f17c43b847938eea1e1466289028ee31d942ba82930f260f5c3ba878512060f8c64d82630ee21e5c2ca88f51202331405347998aa62b0c0fa47718526326c1f181850eca15d43c986af0f0a240c3ba83d70f321dc40fac0051e1e0efc0fa82c3088d1e663ba878512061e6466289008f3315d42ca82928f2f0a4c48381fd06e61e643cb8cc50ee11e66169829300d62fec911859511ea24041618fc68f2f0a4c2928529074e1dc62ca8900874f116c2a98879000a02fc0b78499093e043c08184b9076e428c02083a7272d1d963c289030eea0a4c2ba83e319361654480855307ae2b0c2ed818703fa098c3b2877106e51d961f1878512061d943ba479387ae1dd43c2890307c607f42ba829319360d146f985cb0eba109c1498d830b2a154c48047918b4e15d23c2c5750b4e0a4a3bfc31f11e91dd63ba85628eef149432747758aea16841494771814e23d23b2c5db05ca23d23aec6e903fa3af42e88a9d1442112a3adc10900290a06109828109b51d6622d86488ea319e426e47379f2604aa392cf7b02551c8e8f3886104b51c360ca828f22451b8643281dc8db31a0426e42c98d020b22362c68102221382085c6bd0216151235cc5531532359c87484df0c591a1e1988d3c8cbb0a449fd4639a70236a2315c557076e117c1c74623858e04548d24609814e0dda302c2cb0c8e1382300c26903cd0e1e1c38e068b931b4c16645c18722358a2c1d3ed03f512b6053812a88ff3f1c095441f8152107c8f2445d8b220772061c59104dd00c606181dd006211fc13741e38dba19dc56883250042078c256424b87560b9c095404797920a72018c0470062033c03eca9b0255011e01880cf008e01f40dc40fd899638342a540df9f620e8c9e1845309723ec478f8409098204d4073407d803a076c185824309de19d42c1807d025612e433f80df041e4bb484d89fa81bf11740fd82ef07c62ff203ec01d0616090c27781e7031a1e14095807d08ba092c0fd407d803a0a740f3812b0cfe03c40bf818d09de083c07e80df03f62ac42dd82d300f916ee11b823b032a0aba07ec67f0c06180436280fc8b07076c1858076881b2f6c8e38d908617103460841b98062033c0dc84b5048506e601880cf018606e40fd86850062033c00e80c3008e076c03b820309d6113c14e81dd0cea16d418a87911eea1e4c16982d902562f2c103830b032a50cc2b7926716d50c2e149820309d6113c33a826d17520c2c4da8a1915bd06e6342801d04060a7433a82d71eea01dc18a40c3808e076c2a98031019e16d40dc80c31b5216f42fd8d6704c2108c6c14261999a18b40da8198818706e402381db0062033c2da84a70486160c13080c3041604aa061c5530b6a15b40618677003a16ec59881990076074c28d86aa8b7719dc2a989fa8b7307fc36c4261818619dc2a9801d0ad216e405483a3074209840cc45b98cee154c00e86490332116401f82618076146c7d140c38aa64de40d289930ace18141bf89e31fb202a406182608b0700c406784a7048619dc13781b903f6011c0ed85530b6a160c2b38af50dba0f8c09585530cee159c046801d045616e43558c93160e10241da80411f963a122dcc2d31f8a0e941d08203041e085c27582b11e6e1d622c1c583045516be22c88551d05160e14f85ab04dd06e602381db0062033c2da8213000e071c0dc8207025516061ff83de838f052c2a985bd0bf641fc0d481c71b1106e601880cf008e076c25382430cee4cea0a3c30910da04aa018c031025502ae2a98eb10acd012e793934d01921822018c0470156076c02581fb040e4cec02381db009616d42a985670062080c338867b0d02090c2948146836f1c9c101414789d6113c1c8822b094611ac3d08a150f4a1dec3df8c9d141a)) (q (ReplayFast.packedGroup 6 0x158e29484eb0e01153609081ed01c2016c255448b81c212320f6c12100b60f8c668821c8243038413781210ac606ce2ce822a82430384115826f08ba03840188121003a038412183e309de0f5c23f822b04de07ec0ec80cd068a33240d988130ab206dc61381ec843b038409541ed95fe1e120d9c45919bd0486166851901c203140fd805b03b20f8c09081b30a5e14b44cd80e104861f5c1f1805b01c207ec121851907ae03140ec82cd068a04840d98a2f0a5a14bc137822b088206c401889a710221f9c4da861b0e9607b20e4c10f02dd06ce137822b0882090c0ab821d0916140c4d9826f0486055c0e48cfb03661aca245c21d0a9a3fcc3df87bd0bde292c50789f519f6171210ec69b0a0a389a090c24309160b6c34d81210439122e0668345091614bc29687428917090c0ab826f019a0d1424581c99042309c0e4448b99f61acc2f7874286ef0fac04a887e839309bc115844106d616441ac81dd0aa6072425081b708a60fac135d1730255072661b854908b613a427f820309720fac24540e1818a09ac46f81c900b607641eb83e301c20c7405383b90efe07f4787862d060b109484140e1818a09ac1eb804906ee072407082d300b607641f18263060a0dd463082650f3251922a3c52509b90c162ba83d707c607f4182437787c60f5c062826b04c61e441bb88ec83930314135877481c303842f283d7018a09ac02d83e328ca350c47585530aea169c47681fd0c5a33146c140e181c20f5c062826b00b607642a3815711e216342f98a4b0d1a13a40e4845528ca0fac04a84871a860e94475808d0082041c303c4e11b4e0052300c45507d61b122f9c0c504d60124479806b00b6076440d86b311be14942298529097217cc1f5820f25da044404a807e8be7031413581d90ac616246f488ea8b1b0314135854702ae0124479806b0b1a206c35988df0a521a022c6c0c504d6151c478815714961a340e4868111bd151e0708547018a09ac9f2454787c6293c3bf44ad88a612e40468c9320510386070877e8847144c15e40e18ab20f5c062826b009223cc035805b03b20f8c13181fd01c212941bb815711e213fc34688091026283c61383a70a4a237c211837318c205c42a884370c5a3c3c3ba442387ae0314135804911e60f8c0fe806b00b6076418480a71f0617942ba862d0b2a108c84188ea86ef07f442488de81c3031413583e301c2324447840e18ab2031413584a507ae012447983e303fa01ac02d866b09fe1a344048813141e309c1d3857507ae0314135804911e61a1402d81d907c616842ca856311d6154c070837106be2b0c1bb43a78d662e442a443778a4a14a41d340e183fa038478c830907163c3a070c809141e506c670405b81c2016ca3240e187c60f5c0ec80e10896016c2b185b504860ddc256801d18723322256c3e307ae0764070844b059a14641bb824300b607ec0ab85630b6a033406283450aba1f1c3e686ff0f92283c61388110b1a1acc4fa92c30d36151c35a831111310dde02d83d703b203841f183410722112c2568e79097200742298376895b0f8c1eb81d900b603841a084ad0456158c22582430a3217cc25c84530722162c1e281dd186e091c43c86f31bd117ce02d83d703b203841f182cd0a3203140fd822b0ac60e54225824302ae16d43df87bd14961f64507869b199233ec016878f13621acc95585b2889707f454e86e9089512b61e3822a86ef032c260848084d3025444141d9818a326c30081fa81c30d6402dc26307c60f5c062805b03b2326c135804901c2305c5cc88f30b9623c413485db030e046c2e685f504ee0d141bb8005028a1d0c25685750ab212a41eb83e303fa326c131837305a613fc3b2852517ed12b605388de86ef07641eb80c504d6012407088f322161794a1e42698972176c04f8459030e03cc9808869081e15940b482211e7d03862ba82690ab203140ec826b1936016c1eb83e304c60ddc02488f30b9623c42ed809f03fa16d47d084590a22121c241856518b60e8c0e580e1020e01fc320801484d309a42ba81d9018a09ac13183e319360c2446f83770bb6061c172840e86ef0764182c5a728b509a606281d904d61dfc02488f300d616d42e588f103d313fc55c41d983b207ec02d83e307ae031413485db04c6079c256818703fa0dcc172812a83b3181c1668519018a07ec13481e700b616d41eb83e304c609bc0ec824304ca07a40c2800503e228bc7d083771012283c5c589d10256149418285f30d02116c20084dc86ef090c0ab868b02560b4c053837483d3076430382650486055c02d85b507c6098c0f4881b14961a2c09582d30c1107a60ec860704ca090c13782cd0a3203142da83e304c627441bb8c7b02563f1c2008a2f17163e84292845b0db1076602d81d9095a0f8a0ecc6070a320f8c06281fb04d2079c52b8187145e0bec13782cd04c60dcc0f481d9088208aa0ecc6710b6a186c0ec89868c0f0f8c30385cb0ee1181e1f1805b062e0f5c131860703fa173437183048c0f0f5c13786070f261932303c5b504de0f8c02d83170486007466488110fce181c0f4822b0882186c1b58cc08c0f09bc1f183d700b603140fd826903ce0c5c3038765000a1e4e23f84848ecb061463080bf03ae4c6c0b7460784de0f8c1eb805b018a07ec13481e7062e1004205822b0b22) (ReplayFast.packedGroup 6 0xfe33c845506a60b7c240403d807a37f408c803d1bfa324c094803f01420f0c44d403f807a04a46fe8c93007e4c5c44d403f807a143c09480d3011e00fc17e409b8c560f7c02c842b104900fe6fe8517007e324a047c0d3025200f428782fd013600f201fc207227e06441c2403d807a3f8401f8358803724d44ae801b1b9d00f6094803d039a023c49f834727124112047c03d01ee0acc09480d3011e196a080c5290cc9023e0e68679025201ac01e867b06020d1c72187f7141e14cc2e5863d0cd203dc10984650516020476983a310ce040408d89d7011e1994390853113690d1e44d904f051e0f841fe89368517200439987f7141e01ac29486650d6e0c24486902505150c0618081288517231c456817f05150c061ac8c7f04ad073601e82050d521aac2298c410399082651a8208807b04a43b680d3007a19ec33c82fd8566196c3fb8a0f123a01168cb8a36807b04a43b6803d0566114c03580d30d521aac14c81cd153a174430e8e2b0752183c17e8045232e196c3fb8a0f0cca28dc2a34045808a1d6a17ec9630b1225aa022c5290ce625ec628403d808a0a6401e85cb0c7a19042dd80a310cd073622983d7090d04a609481cd19260bf46fe81db262e18ea155ce7705da11642ea83a509fa0c0424341cd868e073409482ab184a04aa155c29901aa1aa20e6c347039a04a410287370ba62a74051823b106e08da154c525093e0a163828ef9162508c624c8b95092d04a609480cf1fc207341ac4129825209bc149829d061a0b8c63d881d177e034c12041298252143c149829d158e20743e481cd0062076c11891b71f6108c6149829d0252143c5638821184e14a427481ab83ce05fc159854a825306ac14e81cd01a603543b6845305260c3417181291b3a2b1c42383ad09c2077438284991c560d5424341ab81aa0a4c14e830d05c614946ce81cd01a604a6411870303b6114c3b681e702fe0d4416986ab1a0a2a740d5860f055100fe6fe84590cee0824094836d0146295c95886ab074a0c0201ec5cb1bfa1164958820902521aac01e803f046234a2069c2850a2e0dc422c80d30cee081442e81290231096e22c820504b64054064800505562ac423e849307a90ff63ef8f6a81a7100c06983fd0bb20a1428b803d06e219ec1768b61022a1aa2201c0d307fa1006456828912150ff614285170ed90f8e497828711b50a160698371040a098c73b80f7046e08d4051804103221762069c371053a034c3b181e7050a0a7c8ab81952712464c0518d271ced034e06981199fc20d62069c29d06e20814131845301a619e432483e3053e04646ad82850182079a1f1c50f0cf2114c1b8820504c60f8c1768e7707fa121c715839f22aa137412e81a10de50ff61a983d915610f8e1b8820504c608dc35486ab07af028c08aca9d0531034e1b8820507ae028c095867b05da2ac494380d30229093e2c5824e87af114c1028263221a08dc0e982ed1cee0bfc6498483090e0e7c5ff915508ea045c03f43c385fa34321b8c18d04c60dc41e08263031a0dc409543c1a6b6242a1b8c2ed1de10da61388ce486bb2e7414e426d84da262c14e43439ac602341d28c9321890c76295899a86371c643c385730b320ec20fac51715aa175425541659b2222045fc8bda826301ac51b84550cf2143c0fa813114420b9c17d90f10d6e1ad429284dd09c20ff45d68481090e0d548bf413180d6367451b850f0cf21aac22a806b0a4a13742708401070e059452b8109026243c42438e4f233a359a0b2c6790a1e115427084dd03ea01ac6508e2b0902121c25c81651bea21b48788bad06aa393a10ec50b0e1e1eda0fac50f0cf21154357806b05321aa416981d70a4a1adc27190f109760d9c6e58b9883af19e435286a903ae137427089cf26350596287867908aa0c24357806b03b243c435b852509ba13840b290cb090e0ff451086ab1c9e316c2af846f22950766053831b0a1e19e422a86f309ba0f6c36241c98a6a30f20c2c45f0aa61c92090d33d092d03b627a93cb0bed03860c281fd0c664e4c534840502da059425f40c58e5204aa02dc3e30242038403e805a817f0c74630405b859a146409080e100b607641eb83e304c600c4062821d0e52090c07681f50bca3c3c2ff80e9017e0c7437981c883eb098c1f183d703b2016c09080c5043a03b439480e1048600c428c822b03fa18b43078437060a029c22381f506e6101420182d319ba204c6138d3d07e21a042ac84a3186d0c161dc830483eb1ca40fe81f5014e00141b98fab03463cfa076c72903fa06147878f190c5a183c1b88369041e03b4212851d02221a0416540ed9e1e18b422f90831bd20ee46b080ed03ea00fc7bb40c581c2031409541818dd20d748a583430d5a430c81940c581c204841f183d703fa098c06288490485031628c80e1085207741f18031059a08ac0fd805b03b2033406283450b16076c33880e90302207440d873f14961a6c1748f8102590606074867119f62a9c6248525133626d43c68741091627d440887db0b66292c3388aa70f7e1f3c40383c3078215440c0802b07a5122e27484ff0c02080a0f6c111059d04860f680e10242016c255812101c21534101826f0916016c1eb8c93011a0cda2a6c1ed0a320384137848b059a0484115805b07ae158c2a685150a2601042ce808d03b5))) (q (q (ReplayFast.packedGroup 6 0x175417f8c970c4a2312097c917005f0a6433d8e6b188a00bc3538fc50812358a017c2991cd61a5c62284e90cf6004452b802f0a2a0bc467880690ce612ec035865b0fee283c0978db71efd04be22784bb0cb61fe450a846b1002309c3fb8a0f0f3629fc034806b0a66312c227806911da14a476683f3041604ba178cd0f128d0aae33d82ed0d4d091662282450a2a295a148c20d05221b1a145c44f09ee4dba13ec4a911f1098665d8942849335b4474421d84c6016c7be826c83ff19c462841f385da4e220f2c9c50285074e2d3865b04ae09f455a88e2839f154c9bc916b03ca04920cec553049201849b941338cf21cea097c9710ce224a490186b5142e36bc38441298cf6295c34f81090c0904664bc928680e70424943403d88b626ea00dc45b0d890046008812b007a0044115801b061609bc22e801b007a01cc33b8cf51ac501ce00d8073007b00440958011019e006c1788299025210a401881dd0ce208ac2e581191ae6206c3ec85b31042309c29482c1007a07ec14e83eb025e10340f382b302fe152c2638864825f033c6b9881d177e0a741838ea10525046600d801103ba02dc2cc829e807f134c493401182663d1401f81190266006c097891708a619dc36d919f18223b14649851703a6073c22386930c5e0eec301864d000a3224008413388b20464a30801b007e04cc08c86770162245c36d80db0ccd04ce08c9461025f006c2e58917023300fc08c83970266046401f83970b2a04ba099c19d126d046601f801b0b5e00fc00d80738baa116400e8e8307460ed41ef862a807f00fc485803f123e00fc00d82f1053204a42ca8926807f01cc08c803f123a00f425d81330fee01e2099c06b141e040201fc073003600f425d8133007e2472099c4550a1e196c2509029056500fe08c80730cf2143c00d803f0b961aac03587f7141e04cc29286648267115427084dd0266212c92340738232173c01e801b0976046401f80730fee283c0f940738b96196c15983eb081a025403941f383fe35cc0f941ff83e614a4339803d003612ec08c845300d624dc257865b0fee20045078c2703161acc0ff8d8b1ef615542fa840d1172458c6cb41ff92d6480456541f38cf607cc00d803f0b9600f425d850f08aa39147e283a510b507ce01e8119029b350c4754119807a006c01f85cb0586380409481190aa612ec035891d0a0219cc294865b0fee283c35985e50afe15f46b082608253006c2e583eb0cf6083c99d41198b960b0c2a986790a1e1aac08c8fa2807f006c14c82f128cd006e01f801b0255036e33b86db18aa17ec54b864d016b07cc9e7401b807e244c00d85a10b1224da00dc03f267e00fc01e801b0cee114c05884bb00921b6c52985fb162a2a5c2ef833905a6314c11086150752111c6e58a2b206502c62dc839d03fe02a436b83b720d6127a01fc01b072e0d6200dc4590036247400d812b0036242c00d890d007a00fc25d852900d612bc32d87f71002283c613808f9b1619cc359866f0bea1c241a484f10a9501e6280865a807f006c095803d003619e4287812900f200f425d806b0de614942878fdd007e1284248848f0cb61fdc50786650d6e1acc18485e51bed01e600d812b007a006c33c850f025214942878fdd007e347425084b900db207453c9188803701e4047867b007a119400d822b03b600c403680cd097202c44dd8d91132a10bc1c486870a3902c614e8293158e207440f8755016a0e541e7843d09da0fe2036c08f003614a401881db007a07ec115829d0cf60acc0f3827b02fe0d6403680b1103a20843e48731184e152c2a784e90796036c040838c816335cc0ee817d199e1474341846880db0a740bf827b0a5219cc1498ac7134202c440e88210eaa309c5b189b500d9006e047867b007a12ec00d84b9029a207453c865b095e413c49b8de901760edc1dc91730a3a0c3c310414d803612e410e806b011e19cc33d86b706120a2c4dd8d91132a053484c428b811e19cc10e92110b4220ba00dc21d007a12ec035808f0ce619ec159865b0fee20045078c270d6e1acc184828b05562e840b3851d08220c042d0801b26621a0c44d430180d6247c458866f17162a240bf879509da3c92155c67b007a023c10e867309760acc32d87f7141e01ac35986b706120a2c30b92c90b4242e2145c4bb0566196c400806b0ce61fdc50786b30d6e309c41785f51b160a2c45788f722c60c44014428b8ce62adc33788ab22c61c2210ec529011d05f64dd86170aae0cac196915502b33a3424f408f80f200f433d850f02521bcc29b85250d0a023c14e822b03f6076c0ac8031043a207441087c90e62309c14582b302fa079a145c50f236e0fc20bec46504f605fc2a783cb01b638840be421d8ce21acc35b842906120aac183417d8a960fbc10e408f8cf6143c0be84a10566120c047848082fb19ec287817d090e38ac1b386070eb60a6454e828a82fb00f418082fc811f027c0be808e8603020401e84bb143d0bf647482df8b42238a155c067137504a609484e109ba12e46fa8e2b1da50a2e7e18110839b042452b417d82fa3f120c8c4871c560052094c4551c5a137208cc455027a04cc3038486807b00f41768e770252145c155934a822b416c49f403f88aa00fc24140f7803a0f7c215842d26f5034e184886d232d023e35481150d55) (ReplayFast.packedGroup 6 0x8d455d82af07222a142b6404d925e24249d487f914fe00bc02385cb0022154c6b1808b11e60134169891d1c8a14542898c9f0d2a2c1a059c02f008e172c05980d30976196c3fb8a0f016e249c88a80fd232d02de059867101a612ec32d87f7141e011c01785cb028e24042f88655016e05de2cb88c4828f196c3fb89a9141e01ac1868b451d4223aa069c0b301a6249c485802f008e172c07ec0b71cad034e059867100ce03f43fb8a0f01a6314207ed3a91202165447c40d38166019c06993a91202165432940d3816600bc30980fd1202034c42340fd90061c0c3fb89a90a5e14b4035830d04e20b143a589b9141605fc20940b38ce219e401780470b9638042a98d63016612ec32d87f7141e116c0998cc518b603ac292853b0de6135468e8f0f287a12c492a40eb8aa619e42e584dd096e1454289807b193e02aa059c02f0b96022e0a581130265019e0338011008e022c653408f98ca10ec62683828117004433c8553007a243a033c011129a19c4490806b008e23ec18682710cb61fdc507915b156e062c4ef8a750a4a1794389845b0266183c39593c30165011e008808f04061c9c04780110406019c275844f019e14a433881db053a048c0a380eb008e07ec5aa85a503cd011e06785290022081402381e700320a6c9fe808a808f080c275844f053a05fc37580470dda03f404087bf07220f343cd862b1c9203ec22f880c828f113c29486e081d7004410181db024613ac22780cf0a520a7407581fb16aa198c0f340eb8022080c22780cf0a5203aa091c44f019e14a433882cd060e0f9a033c08f00ce01be0ee81ef03b5019e008808f04061c9c33c808f005e00440dc8067089a01bc091812b02fa14dc1988176824707ec1018637019e076c183805b0246367440e87c9067a1572091c293060e080c31b844d03b6033c14e85250a5a14bc09180cd067a15743e389a91371048e10186f707061cb405789a90e99019e33c808f005e004410180cf053a048c171814703f6069c39780670b6e04aa033c1fb08b60a7437b85370de604ac198806704b1069e0ed820314fe198c9d981e6828f116c33c81db050e0c0410286490a6e14ec2ab822122aa287431d4123834e19e404781db0022080c067845b00de051c794881b1b3a048c09540eb8ce2353407541a78cf2023c067852508b608640d382e28433023c22d85250cf2076c008820300de051c0d3c17d0255051e0678671060e1e8c591877310361e841cc821880df023c017806f025503ae0a38d9c811f04541ae808f034e19cc075806b005e184c0088267128613ac2528dbb061f113c0b1830b903a206c41087a50f36309c2358299899615241e883c507d9099e047801101d6069c3398cbb089e01ac2528dbb1a9a058e275844f0ce61acc35b85330bea0d2c0c7854b0e721f043df87a50f3611b408e8e48811f069c33980eb00d600bc30980110ff21fdc4008a150f36283c613808f124224940b18461094a170c2a4841d082d023e0d3867300d603ac3fb8a0f0d661fe43cd8a15002214cc047894309d6129422785f504ce11b2047c1a701d601ac33987f7141e1acc3fc879b005e184c33785f50f2a023c2308801184e1fe450a84eb094a170c221408f8fee283c0358801184e0044678808f1261069e8f4835d0cf203ac13081a70ce20a6418581ad1b7622dc25d8019040a1d62185c0eb04c2069c33882990cf201ac3fb8a0f1b3a244c184845b02ed0a669088ee711fd069e130867901d60a640d381ad0b4236ec25d820508b6192400c88b0834f03ac13082990fee283c22d867901d601ac3388d9d0d660c242f2830b0de6069c0338615219e346a180c45b0cf20814143864900ce1bca14cc2990b424ea447c42998fee283c3388ab717550986008826082470c240bb40eb8a5247a422d852f0a5a19e4292806b002203ac4908925094a0a6425d88e10cb61fe43fb89a9060229fc389872b02450c0618588f6853300bc037890a81d7116c33c852500d6004414c8943060212ec6dd87f7141e03ac63c8913061a05f447f40eb928636ec400873311d214bc29685250d62000c18780eb12250c3e6dd87f7135201ac4dc88fe860300bc03789128533116c33c852505320c04187830b097636ec3fb8a0f00d631e41868baa861f004465d430188b619e4017801100de0a1c7ee8655103a29e465d83691b750a6622d8679005e004414c84bb19761ac4297852d0a4a285c180830b82fa46a2180c74b1b76200c38187f71352184c2d085a3082605fc36188f881671fdc4d49143015e0e0c06680b2853300bc03791a8850f081421c406f8cf201bc1768073153903ae07586f5116d099e72486fb031d06769d48a4c805f00bc1378485005e09bc133819d039e0a1a0cec02f0022080c393819c850f0a7c0ebc5ab045506760178293060e0b34034829904ce154c143881d177e207c3f3836b03ae2084613875500220a745178031040609bc115933b08822f1c30d854f09d206741a686a9044e01340fd41d78a4a14a422d81d70a26145455f428784ce01a40178a2f030a074a133c02f036709bc0d981da83a70b341838c78805f00bc821412f8ce6099a017c02f121639ac2a98011025e0c2c6878dbb2752129425d82870bda0c040e9430b825e39ac0178fdd00d21fdc50785e90caa073c818430194ae)) (q (ReplayFast.packedGroup 6 0x4ee20a3c5530ad22bc42eb85d51f0a0e8c8948c770c9e1494294875082832104489412391660a0c472411d90f60002080c101118504662298fcc821b01ac62541018b2e23aa07ec00105ee19ec1039401159d034e489890f0b862432063c4b3117502de294864e80c7018c000408ba51a136a031c2a310dd011e4a384a9127100a63e280008037000443d89168023018c000c01101160002008c047000302dc00d8001003a00440148c11233e050407e402981a604ac00d80d300520004063832f04160a7402482bb04f6136c7d381e6818f004400d801d00020124069820304de00a433b80c70f7e13ac9fc832f0416113c61d808703ce04040ee85931f4e0a7a080c01b04160074008820309d602dc1588bc70455031e101801d09d6113c50a828b0f360cbc1058675018e14ac50340c7803a19d44fb8a1909a100a6069812b01a6006c0008049003a0044101829d00b613ac1378101062a04343df8a1b15fe00c422784eb018e00a421f83cf04560e4c23587a50e35043605b80d3003600740088203089e19dc50a846b07224cec10783b50c560f7c2ea8d62820319d422784eb018e1cfc3d787c114362bfc4cd873913660f3c0a840d381a602dc00d8c11233e0504000801d002203f628d86df18a503de29581490a95034e00d801d000212ec32d87f9066a034a06dc44f1451034e00882f0816f02dc0d9801b016e12d2058c0b10c8e16e2063c08905aa30ea05bc0470036007433a801b003a0984000844f0976118a045c011036d0006000812b000202dc04581dd0002006c36f826f08ae006c10382ed002202dc33b81952866046205bc00100de00040ed801b016e036c31d40b7800206ca026c527063900060008047802233c2022d3271289000605b800100360114023810d009a02dc1028677003a1fe450a80d3089e13ac236808108be31942aa8c4d00fe2cfc08b82ff026a08ec2b086aa81730a3c0ca80c7166e448a000c047040a006c02286770cb6098c00085d91e2a05cc2ea80b8800308148ab93891efa04f48218643153a1b6c000943481a70044023804d121d02de0238205003619dc2dc408f840a0a3c5624047811e0114023865b2312098c1368195208611c43258cb6808f006c00e819f008d023e02380b7008a023c50a87f9008a196c8c4826d02961754312408f8116006c00e844f0cee11ac1c8933b278618ac07b85d507fe05d43554047808a0044047804716ad02de00d801d09d6011400d84e9233e00445ab808f8022243c045c01b0cee081c99d4045803601140868e6a809b197c00d4045803619dc02286db00ce0134485801b003a113c33a806b11ea2c949d440679f9e0bb415585e1153901360088047921e004400d86db0cee1b2a022c06b003600740088045124a250c3f5819c808b004400d801d0b3601ac494894712061fac9d440358ff22dbc3fb402f805e09c495e402f84fa23ea00dc0350022080c067801b0a52113c37080350022080c00d8047030a048a00dc035025600bc00d8046805f00d409580350526033c022881d177e0a742c18047005e00d40228821184e19e40088203053a172c1038f93011613a40f3876717920abc29280b6808b00d414980cf0ce20a74023802f03a62adc214852500cd00d60088cf1008a24740228fdd006a0134035802f008e172c3098011121e113c29484eb011e196c25d80d3105608141318ac501d7247c2d688c881a701ac2ad84eb0a520c3a047c44f0ff21fdc50a8a0f08d617040804045806a011c022808f0cb612ec0f983e2811f01140268011033e2532022c04d005e011c2ad8613008a023c2758529089e19cc18584eb0a5219cc0358d730d66249c2fa853302c6266c32d88730e721fe408e8272811f00d4105867b2676011a022c011194e01342948673006a082c33d806b005e011c2e580110aa6358c0a784bb0cb61fdc5078a370d660c242f282550d7100d60088cf1009a00bc0238011006a24748cb8fdd0ab6184c4878045103620843cd8c27089e14a42758299089e28dc2758bbc806b011c04787f9009a01ac008867501a600d44a640d3809a19d4023808f0fee283c3fc8a15002202cc069852918a1034e227802f008e172c6b1839109d611aa059c921158e23ea047c02f0b96196c8c48263097609b435193fb081250d2026c01119e20132045c5cb1f2614542898041032e11c46f3406788b6172c6b18133198a316c075404d808e0134033801b1239019e026806b008e00bc033808b0976196c3fb8a0f0036199429291cd08b619e401780470b96023c32280a90ace0e841c08c9f0a2a1372047c45b0cf200bc02385cb07ba019c00d86490aaa31345518495020e1af4218862d03f22d4402085130d55006e33c845b041626ec2aa8111011e006c87186f2811f09143508488811700bc023806708b619e403585cb00220814632843b189a022c04785250de6199440e8a790cb6098c2ec81a104b9023e22d8679011d022e17684891f25019e22d813313ae02a429d80c914a101360338047005e02cc497804d011623cc48e896b12124ea43fc8a7f06ae116c33c85cb084212c48a68e45059e14542898645193d02de2e5845b0841022e023845b011600bc2e5891d0cf2081c1768f9309ae0b3a045c91d005e011c2e5820705da3e4c21084e90a2a144c02081971bce) (ReplayFast.packedGroup 6 0x73c1664015802600040fe85c900ca02dc1604013800200540fe801300c6172c75e80010dd2172c21393931b06101431e8daa8027019400081fd0dd20bdc1508877145a21241b1815f14fa2a743208e550312004c148818080c7018c037d1e900dd0196369800080c7000400a81fd0dd200cc0318a4f0c7a21e456181af000a1794032865702da0e2a032c001149e41b433d86790cd2035448e805b056614a4032406380024b840318001002a07f401986e90186112c3ae8729099e31b42f28f0f01c20e2c18481151fba244c2278c190b421772061c00103fa02dc01980c501860452062c0010dd2031a061c05b018622dc0ad88e881870b7c339805b089e16840614063800200540fd806308960312031c0010066033c00a867104061ba40f38063018f19e435f85d3153a161457540c39462392a05bc29505362b0200ac0010012005403d8cad025501ee00481b2802b0024000824b0012033c1ac801505c6073c1604015806a005203ac841025500d60048090802b0d64004805b006a00540ee822b0012030a00ac5530012080c067826f000208ac2b1845f0cf204cc04d80cd055a02dc1db806100ea01ec97681930a7a161424780150c0e03cc0c38f06816f154c00482930ab6033c3388a2f00024dcc1be80ef1e81026e2a9822502420edc1354035801209bc115845d08a60d6401a84b9095a40a42eb8f84806b0d642a9800908a600040fa80350cf2143c0998fa301364ee403d91290029026e33c800103b204249184035801200d40954091823a04aa031c44f04290026010809b0002002436e8b7d0a420074048851b0276018c09f90f905ee00ec10089f10cee1c1c22f80c70c9202dc9e1837f044a08c424d85431625031e322856122b102de004867700421924111856a8123026c00080090042024457291cc81230004048828d13e22df464981d503a20bdc36e8ed715ce36b450186451c1208ea04dc001001200842908b7d003a0a84048851b000200240108b7d13e20bdc20a4091800227c45be85eb0cc1008605b8091004223542cb89648043000400486770dba012405b82810136186456a80c7064a2b440f180210c9a150c9338cfd03be196c6838378818f000400486dd009202dc1408091013618642748ad5003a0d140228873094a113c04480870cb61fe43fb88011352309c07c8525018e23142cb890081f33ad485040c7894a2bfc035854b01ee1d0a05bc009013602dc0008ad519e102de004808d00b6196c00080090136024456a801d0836113c5ab408d80022b4433b86dd064a1b44219808d1d36183421a81f1212e508c86b409b913a0246004808d8066000203cc2a3030e027407c40098012419201ac453000219ec63b83430ea6175404d820e805714ec4cc40098012095a014c00105464fec2ea842280130024735802920850026735800904ae073c821401b9b7a15242a5841700561d0a004c0791cd6002401a894712061294338805b0cb61fe43fb8a0f19f601ac00d8a7f1002309c4d480cd122e02342748dbd08910236476805b00020b9c15e8a57030e04240f2407984ae016c01a801b0cf239ac678865b0fee283c03c864f0a4a410c04885850bae0232048c55308b6138426e912d1e0e041c9dc933a80f3000400d8e6b048a01e42c2869d08e501e601a805b19e2196c3fb8a0f003639ac03582bd048a2e2c63d85250612043201ac01b1cd600242878455097240a200dce6b00d6000400d807911da251c29484a5089e13ac048886512ca073c46a89171b0e19ec173820b0069024622784a50ce601ac02d8a2880f3024403c811d2061024673580790b4e163c0e7893680f3006c02d86730a5233c42f492d70cb5006e0008009003612e429486731cd601ac49c8ecb095e016c32d87f7122e283c33d86b3025e17942a984590bf1006e12b8e6b00360244a30401b80b6006c05b881d14f201e200dc05b0cf614a47358673001200042f48889103a410c53c84590686196c2eb8f85094240a2004c0c700360022063c0c70012047428f40c79cd600240008023018e410a092ca870e45031e14a8553206e0492048c67b1386410a004ce6b00d6002448188bb018e09dc04889470cb61fdc0a388ed029203f448b414980020bdc50780b7089e13ac33d82070fe9051e13b865b0ff229fc9ca89468123002473580911d2e04c2048c0091cd622ec338806b000223b46f187f7141e245c33d82e7028e115428786ab0122295c2ea85250eb6482c35983870bca359a0a3c67b117623b46f187f7141e19c4035812f0a52114c35987530bca268a07ec67900020bdc34b80fd040e0d94165810923e6295c2c282bc826337f400082f704121aaa004c00904ad04a6159865a801339ac0008009195a5182086c69d0251024600082e70cf213840e68e448013410c02d809124ce196c3fb8a0f021a024402d92670cb61fdc5078e6b000204cc22d8131032616140a388df05ce0af41078f4714ae00241db82a8828f39ac933865b0fee283c099845b0cf21fe453f8553042e086c16980810d56295c2ea82850706149429d89990c9e0e1c3ad413188b619e42a9856915e2175c52b85850c0e1c14084877707050246735805b00d6114c159865b0fee283c0988309028e312c0c98c9308a6000433c81330686295c2b282fb0902121c6fa8091058e)))) (q (q (q (ReplayFast.packedGroup 6 0x40de420180120a920fac00918cd07ce004889e83e30024553418b8012062a0f7c0011fad00de004803683cb00042f141e380020d82038c00100e1077e000928283b3002496541d7800248f20eac001280d07460008f0a839f00045db41cd800248820e2c001238106e600491d28367000485141af80123b7a0d3c00917b1067e0048e48833b000473c4199801229d20c4c0091b790616004873e830300242664175800209920b9c001049905be000890682c70004121415f800224b20adc00111e1055e000823282ab000445f41518002252a0a7c00112dd05260008968828f00044bb4141800224f209fc0010a4504ee0008302826700044b04131801216ca097c00111b10436297899a81f314a407c40e1a3d202d60008009016a0074070896109de319c4078a79220e196a07ec00121b10386055889b06b202d400785fb0d82203c22c8a790cb6128430782b30086025443c8247229220d205ad001022a0004004810d016a258486f80e1126902d605a835881c312bc60040b58002226c08680e105fa02ac12691a9001e115409780fd09420acc05d8de907721bcc2ff80b4825f06940978f0f0d0602d400240298cb629e401440fd8cb629e42d080fc825f082c08780c90a760cb498e816e823b000432c410d8002002417e806b113604744b0895d004223fc49a80f5095e330c32d82db0ff21fdc5258a0f13ea33ec281810c823b226c07082fd01560d640078455023a196c25082b31bd202ec37983b7034621e428081c50c7a19140888fab059d0476004802100d61fe43fb8a4b141e4b0c34d8bab19f604364d987b881c3000400482fd01c22584086892509de441c965410d8002226c070895d12c6258403581fd0a5224d425780f90cb503869d2889b05fa003c05580e10cb6168408684530012128448f82b309de0a6c6078be511f10436070865b1136003c22984a105660ab46f480bb085e0edc134851c81c302ac17e87f901c2292c07a8ce9170903f648f8b2111f1038605582fd01c2226a07cc0091002309c3fb8a0f0ff2292c66484ef0b6a0e9a070c7f914961fdc4d48a0f0b420d6400484fb00d6008407a868909f223e44d98709175e266c2988a6281b701ac33740d780024892063c12b105a0a7a061c6e51b75023600086e6801f000400782030682090c27f80010012076c12180311872319a010c295004101de000807680cb1e0482b400f811a2394487800f00ca12ea007c08d11ca33c4007408d811a12ec02d80c311d20a0c0a088b68187023425d805b05be0a0c2d0890d108222c2010c0210046069425e832320e50236000800919e2030c4b090bf011a196a062c5fb0dc606bc0fe863d279e18c421286ce818733c432d87f914963d84055c0010b4224f2046c7150ff101ee000891b105a241a033c00905b61424044821e80cb060c140403b8ff200d600487a28067000448d400f8002252c4a185a3119a003c16b890f03062482014c7f1121500860fe8b108027082c18c82c88013055c000c00900d6004c14f80ef0012000437485c9006a008417b8749051a00a489585cb0aa6065c3568b43165900a600480010b9200841468205006a04340704021801200d401480010b9201ac01080d7007600cc0ed4035801201941604033800200242e4802100d6198a014c0090002172433b83250ddd0086004806b000200840ed802924ba20141604029801201ac0f380c503f6004c14f827f25fe080a010c00900d6023200ac0ab160e358a008c28111bd002600a80290002008400881310dd219ec004812a8043008400980351601008600a8013001200840614029806604ac019806704060054063811d04de033c3d580fb00f600a407e407b8ce213ac2948e3d1c91019e03d8033006b0054010812a8067002403280150012008400988c700120054010891d006a0054678800900420314019827501b500ce00488f500430004374867b00cd00560108013053e00cc00a80ef83ae09ba019c02101f203bc000861900260a7c032826f0756164c51081dd081200ca08ec00105ce2a6c1d540f9804204ac01080ef023a00d4010820301de033c063826f01f2004c0998155041d047600980c708f103e6338844f0a52302a063c0010dd2172c06340ef8042076c046c0130c7500860098021011a000437485cb018e03bc00080210dd202342e580c70a7e008403280f90042023400086e90b96031c48e40f980020084374808d0b96031c062803500b6036e048890e811b008400080db149e19ec48980010042293c33d80130119036e06d80c50041036e678802100ca004c696803500b6004c04889430b462332048c67301b500d601a8091040a0004146810d05ee1ba407c85cb225616fc356410d80020bdc37490bb1a76335a07cc001006a0244102828d0026038402e840681c300043a48013111a08a2048c001006a1ba404885cb018e04ac01a80010dd202442e580c700260384077c8052399038600086e90b96031c009803b2399035646d859712d500ee2e580010dd2004c4eb8e010aa6358c19180c915ea18fc320819915ee296c01d8d2b0705031e40580008123047404880130187244c046c5a3118d018e25092670666265406082970fc235fa019c553166100561e480008027004c00a80330582023418a4033802a0d6400980010066) (ReplayFast.packedGroup 6 0x4fa04cc65b11be02dc032402983fa090c00985530586327c22c80210052196c3fc87f7149626a401588f3121224747e380d5199216d41f5820f01320ad4028830917de01fa06ac55304d20934132402b8cb6090c161855301f2144406a868102121d6c27083870055035632d88df00cb01b447a402988b212841598121055a061c04f8d5701e5004e01480650026033c1018163053e077401884291f02203c40487d1141e07c4624852f0635004e014801301aa04060a381df11e64334073c1d9125d03560148065002601140bb84a50259004e03280d500ca05dc0148065008a129432d91cd02020d140c287f9149613fc5eb82d3094a0d1411f8193002501960148065019e080c0b181dd025600c42148f8101d2204440486810fb6283c09881f118920f34292852f1336116c25b84dd0f1a04240e7804107ca0f4a032c02901ce25340a381df11e643346dd81d9123a1fe43fb892f14962b6c4d481e517ae0b4c5e587690fda2794032890902a60902073c02901ce33c432d87ff0fee1f4c50781ff025a05240af81f1031607b2096c65b1002309c3fb8a0f0ff2292c27f8209031204b401bc03711c104b63fc8a4b09fe1fdc5078801184e06241048829025a44520ffc8e502a205e449040e78052039c0c184a50cb61ffc3fb87d3141e07fc0a481f1189214bc0f6401b8d02116c984801b00ca47146268fc707b60ecc1d0838e83ff200461387f7141e1ffc3e987f9149612940fe834501f213fc340820917ae06241698065030a23ac0f6c6f9100e1e242ca83b0830b1fe452584ff094a1fdc5078801184e062410481ff108e04b6036831280cb0c64420806481cf00a446f890f038a00cc29f8dbb04121fe410a8a4b0a5a26d407340298052090c0fd8083025a04ac14e81dd019e058c2298031085220c4074881110121a043ed8a0f026231240e983cd0a4a082c25b84d909b904b6067812b03ba058c232824b052600c421480e903da207440d818514961a6c174812c83db03a40f887ef136a1c4c073880f08a20612073c69b05d21c22036c7f90fee292c507869b03d900a601480d50052039c8e6824300da1fdc507823d0292057c5a28d73040205ba11ec7f7141e1fe4525823d0402194c2ca81ff11d508f63fb8a0f0ff2292c29484ef1bca442c4d892c9095e0822100c20b08a61a044dd8555189a107c3b540e78052040401480d50052039c0bbc1490b2e04ba073c06d239a039c3fc87f71496283c0ff8d730fee283c3fc8a4b03fe07c40bb87ef0e32119438e803483ff1a6c48081ed85d2091438440e7868a090c11f88410566196c07381938fee283c2778201146d039e420831904161a04378824680db196c25784e70b2e24da014c14d04b2173c12181ed02e608f4014819308a601b42da85db04d214a4804881b03fd01b61d283a3041e114c9c981f9008209a4028852901ce07fc159806c8327114c12682b323121fdc50781ff0a4a14a434081930bb6042428884e083271a041f5856f041e064c12e4029a32e1404014423d848607b4135865b0ff2292c11e891d125e082c0ec883109d213bc2da860107d61bcc8aa832b203108f612181ed02e609ac32d87f91496114c133826d074a0e8c11e85b50bb63324134423d8416114c9c9915503f2010404c823c84db0934105826b0cb61fdc50787f9149608fc13685b50bb620c40e08cc90212445416986811ce509b632d87f7141e0fac2b3856f0c7a064c12e8a3709de1bf4100426b88a612841598995081a0dfc1264267921614040bc41ed829a07b412cc1490b2a05020f6c243249e09641d283a31f8e099c2e782b30cb60e8c1d281ed249d09a6084826883db083c7e381fd01f21a040f642698d02144430342678972013c13385ce809f013c64f426789720ab404f81871a2a0ddc20784e90a2216d41848bed05e6202212cc2590b9d0996159865b0ff229fc52585670b6a176c664851115010966121824d0566196c92781fd04b218f4322855519f2064c07c825d82220974130c5110a1a010212ec2b31da602044e98bb884b30acc32d87f914fe292c12185670b6a2fb42748a80849b114c25c84c310d250ba125c319052a21045ff83eb0bb60b9490d8ca9058d091e38882d084870d64070810d003a058c27781fb00fa085e1778c1e821b03840868163035f0bbc14e81fb00622f3c418410d86b203840ed863b01c2003c0ed810d03ba033c018812b03f6058c01082cd052608ac12184ef0a523324804880f0ebe1efc40d87c90eaa06bc10b855d078e3b6a121c22b048e203c40487c9177e283c0d7824d0486058c16d8505183d090e12582430e1109361ca855c84971a046ce8de50612179450b860f0e12083c08883e52035091e0b1846525861a6c3848245103a1cf40c242458fde26c46f282438a5a26d2086c0cf03f6058c23285710ca2162c018842901d20434407881110121f243ed8a0f13ba07c43c5410d82c64b0c34d802d13661e24086881d10361f443ec89dd100e10641d8410d83e20434624401b84164c2419088608013002400d40ed80122d02000c001001203b211ac00107ed08ce00483a6821700040854231800211da06fc00101bd08a600083fa8447002427d421f8002151210dc0010981086600084e4803f002400f4039800200e210ac0090f590826004841c837b)) (q (ReplayFast.packedGroup 6 0xc03b8314802f000c00e804901a2005c0b182ef1e99005e1218003003e17ec0688049003a183c01f82b30cb61fe450a801702aa39c40a884531d0600ca00bca4b0486000c2fd860f0aa62b0c6b3801d002e332433f836f041e16d400289fb18b2026201fc01f0006034400e803f028212bc32d87f9011a010c3f68150807f000c024801d007e010c07f8cf109de0762021c243000617ec6b38d570c1e114c25c804300ae11fc09b8095056d00fe01c839d002e36443fc8ed0803f096402780d10006027c024801d0566196c3fc8a4b14fe007c779803e813f00e400b87f90251013e0278177009e03440018049003a004c49b80e7124d007e00f88f6809f000c00e824301e6013c01dc151089e00ec6dd404f88a612e412683a50746013c04f9301006634541078135189d03ce0688003003a03cc07c80ff92424af451c40f98006012400e82d71e9903ce121800301a2012422984b9049a0e941d1804f013e4c0468a84e9026a03cc1078c4e81e7474460f40f185f206a2068c0030dc603c4068812a81ab0be418b864d204d0346001886b0c7a1b8c0688ac305f21934887800481a3000c37180f1249d02de32d90090ff10036196800c813318b426f8d6281130a7417781dd02c600c42148831102220243ed8a0f0262312426284c8810f021c0b187a71359019631388f8806f176c65e402b83464402009c5970b2a232a001c00300d6058c0fd801309de085c001806b019e004c16681fb02c600ac101872702562104018901703cd00ae00182cd0582090c4eb8059150e117c03580d10026154c0fd81631b0a00c41d18cc901520ebc40790670e46042c3aa89c504a1004e00182cd0582090c4eb80c90aa601ac22d853b093e0edc054845b00521922001c0030026080c0158163006203b2009c003019e00ac294816309de07ec12180130aa60b0c032829d05de05cc0f185e50c4e00dc14940658586033c2948163025600c47e380e92012179440d8d9d06120b0c2a98ac30c1e111c6668871008100ae00180cf03f6058c009824300560a743138293013204aa015c0030056090c009855300ca035409540658486154c05b812a8057090c0018013005603e4095402b84860b0c2a98c9f0a22115456188790de6001408184e100531a0409540038052000c01581010a5201940ad815f02a236ec252887309d61fe43fb8801041202243cd8a0f184e067c0c480ff0e72063a032c4ef19e2196c03281d91ad61fe2015c003005200ac0a388f3125e24fc073c4ef095e0762015c24300260b0c001802902e6154c294802b02be0504257865b0fee283c5638de502de179401bd37904aa35746b3402b8486004c1618003005205cc2a98ac305f2111c0158b590bca03a42da8639274500ae27785290aa600ac22c82c30aa6327c561887907be0014428820f02f61d4a015d1d10eae2fec2f28a98800700a40158cf1006e004c0158cf10cb61fdc50780030052090c073803302e6154c561809903de0be463c85e516b1039e009802b19e2196c3fc80030052090c08487f7141e33c40b985531586026417c8b5901ce17947e490a881cf01b40bc88f6813302644eb402b8006090c009813f1ff211541218013000600a4079826711bd000e014802b19e2000c01bc14703be039c4794003802600a4015803702b600cc3408cf10cb61fdc507815f0316054440087331352090c2a9845b10f21bcc0be81ef02de066400189b8806f33c432d87f90486154c08486811002309c3fb8a0f0ff2292c6788ac308b621e4379800502fa051408784e109d206240a9803711c9054e0ec806d11ed042652591af037100ae01482430026154c1618455193e00ac0a388f3125e24fc16b84af038216d46b18269123900ae12180130586154c64f851108aa00a4015815f006605043408109095e270c270865b02de1494453402b8026090c1618553193e144422a8ac310f21bcc002810309c212fc32b8c5b226e0acc57889931fe200aa0a4cbcb0e1213e45f640998d02043c1de40298052051c04c814902a2129404841498052051c04c85290486004c0a084af0cb61fdc5078a371bca17940a485ad025d052618482c300663f1c1618553193e183c43840998052090c00985530132052406a80328293154c01980b790f21bcc05b40998052004c1218099027f03e4019409988aa090c1618553193e144456188790de6001408184e10d0200ca014c345013200a467880658cb61fe40968caf129900a61218013005201942a980d595860d3c1084065813200a41a282430026154c48e88df0a7e243c0e2865b0d22200409685b500ca309c1a7845b0452275c05480c914b60e0a04cc0290486004c2a982c30132196c3fc8a4b01aa3f1c07c8cc90b6a0fac56180a71b0608c2096c4ef14f214a410482150ef903e622a80f38d02154c1a7819a81ab090c00980290132196c1a2891d11be019411f819308b2154c4eb834f019214ec05484991b0a1af423e807e81330b0c2a984a1056614042298ac3049a3f1c09080a7289e355c3408cbf0d761472014c2430026154c0148cf10cb61fe44008a4b184e02644a681df17da24742da83bf147208a405b4099848633c432d8801184e1fdc50781fd0aa603e404c818309fe1a442da83bf0466149405bc6811586116c0538005021e12dc2708e8507fe) (ReplayFast.packedGroup 6 0x18c2da8014804b493c9a582c300ca010403180a9004a026404a865b0ff2292c04f85b51991018e05485530dc616f403180f08097000c054855308be19f40254015800602c42a98567225a116c0548ac300961a5433e80151b0608d4085853b097d02c62a9845b00060a341028ac30c6a1c8a054c0030aa6052c02a819505ea4a4c2ed409f8006025410f809b87d64f0c99d40998006128403c82b2812b000c16180650082028c22c861f0aa61444243848307464f0c083807f1586124c025408d81b60522045ccf1016d022685f85a124fd021e001845905423ec43b684b9014210246f488831e6a481c28e4075825a2532036c003041a2cdc1108093229d019600185532809018e00182050bf629cc1468a3317d218f47fe816b24ea266202fc0030aa63314025405b889e07aa027c1bd028101367be8002809341a4001404780061b8c192805f14660ae406487451411009e00482dc803f219c001401380262ca2008c003122a165c2c788c701ca245a007c00301421db4288850d0b8d002610980038012003c00181fb053a007c02d82bb0021007e0018163001206ba001c04f0006007a00dc55308b61a0432440038092006c00484bb01c2003c00180270b4e24fc498801d09ea01b40ec40038092002425d8003128e018c4b880470039012600484bb01c2006c16b800f08a601340248065004e000c03440659d060ed41d188510b02372a013c0270036018c2d3806480c7009c00d80030c4e240a024c0090976038400780030111009e00484bb01c2003c001802704ae169c9bc899322d632644864027801212ec070800f0006095c9bc899322d6326448b401b8012000c49485a7123d003e00780488013006c031802700b601d400480c680eb009c02d801b00e9019e1928f58804f021c00e8003003609bc0fd8163068a129c664880f10261e94613808b040606dc11584ef089e2cbc0338441178e3d8c2a8852b004d022e00d812b010e000c121806308a63a0c0eb8850810f000c00d80cf03f6058c0868063010e18dc166812b1082079c04582031d7e1e9440784a71f01022e001826f02c6015c11584a721d5021e00d8087053e006c00180ee810f018c086801b02c6021c1018003019e09bc0fd87610526019c045812b011a08ac2b1845b0d02026a046c01b02c6000c06784ff04de0d14066822b0882128c2538f811806204c297852d184e2b8a045c003145d021e00d8003021a018c137822b0882033c0b18087056628bc09580890a5230dc5488de48113116434081d70ea62144107408788b2154c0678163097202ec1db812b22e6129c51780e90d01018e00d804980061232023c0471471010e2a9803c803f000c00f401b8006006c00fc14f0b4e050200dc003003e016c021800f00360acc32d87f9149602d400e806b00c6012460a40638006007466485b509de16bc989401f80360c9402186cd003a000c00780b10c8219fc7ac8281003e04a2021c00f00c6016c05a801b0d9a0d1403680430093016c02440438006007402d80b500da196c3fc8a4b0446200461387f7135203340358903127213bc6648bd701ee010a036c01d094233c422985011d0621441d1810510d20ffc10d4063801e018c00d404980920072031c3251b0202c202bc6810aa61de200dc01b0006095a00dc00f0036016c416829b0af1006e001801b0da9013e00186d48037000c034804f003604a2027c00f016a000c034806b0036196c4c085a7009e177465c401b801e02d43b0806b0036169c03688f8809f116c2a984a10a0202ec3408db88037003c05a8761000601ac00d403d8d0200f2026c00328cd012632d87f91496336a021c4ef1db6149c0268743171226ca00fc7f9149640ea00dc06d1205005e27a8bed10121dec0c0400f8006410a004d28d093a07ea001c0090006016c00784bb053a07ec13c801184f60a7c14d81e6801f003c001800900b6008426d81fb04fe079c09586291fde17f494a8557057d003e001800900b6008414092b301150026001805b001200e400784bb0255003e007800300b6002401c804900220a0409540118006016c13186e3064a00e40fe90d706f606cc09c8c9f0c2234ac3cf400f8006016c004803926c50026160800300b600240fd800f0022079c13f827b053e0a7422f80170036082c125818300c6021a00dc0110085005e001805b03f6079c13f829f04f60a7400d85788023002406781fb02c60b04001805b002201d40444011819e058c16082630022080c27f803108522ae409583092819003e00481fb0006016c131800f03b6005c0f3827f04f60a741158579049e225200bc263018236445ed842f0022147402b816d04be3d7c0d8824f045500466c882630de601d415d829f16a604aa004c14d009e000c25d801700220d141608613050623040aa88b90a5213bc00f9267024632bc2ca87bf103600242a5404f8006016c25d8011002e022c021801b8632006a021c5790005007e001808b0976016c12586c8802f000c02d84bb1082493a004c1a700110046124800f0022000c14188b70b1222e2008c0030976016c13180c11b2221040b28bdb085e2a1c6be80a90376004437980bd000a086c0fe81b318c1004625d805b04a60042001c01f0486005c001806b0aa6058c024801d09de085c01fcac30dc6035200fc01700d6))) (q (q (ReplayFast.packedGroup 6 0x2ee55a8002817332b400140b598d2000a055cc3d0005028e38f800281430a34001409d8146000a04dc0a10005024e1028002811308b400140878476000a042c237000501e6103800280eb0bac001407385c2000a038c1970005019e0ca800280ab0a84001404d854e000a024c021000600cc07a8009007219fc00e8001040e011c0508d15135e047c4fd4047819a022a019c0030012081c008802b006600de09785ad028100ce00180110012081c01580130aa60194000809f0b6a176c2e68033013a4fec89f82630aca0934045403380061a042ed82eb00e500be04289208057000c1538195107d004644d80210002004400c8cf1019a003a011c0230cb5006600180010012081c052401180060a9c004820723d22f440d2801914d50006001801100120b8410380012866095a008c00300020a8c00493fb040e0b8411b8093074250cc2e68d63002500061ac889b0042000c00482e1054600448fd8cf10306081c03580890056113c07a81f5022a000440480811caa1fd2015c00300120b840fe80bf23d23c3c001845b040e183c51f80930ed5008605581328023000c0fe82e114760c7c37191ac801f196c3fc8a4b011207d2004c0030012003c00880210bb206349a5819522ae074405c87350005008600480110056003c0108049131500ae008802b001200bc2cf85a711f209c448f402f8006008411c80b9001d00ae001802104720024131819509e60044007801d009a2ad406a89e7131a16d4949839105a600ac27a868f101e1e940178e228057004487d80088043226c010800900220332010ce6b001e47a45f180028023003c0108009002234e402382568023002401080110a81008e3fc8a4b03e9008601080b5000600ac007802300660024131819509e6000c0ca9043131a15a403089cd00e2102c1da8eb700824d340fb832918c100ce1ac802b8006003c06280e523d1008e01080b500061164050800f0012098c25c876d1f62026c20493c31d6e171c1bf8a5d030e01e469f81bf064e0dca010c003001e002413182051466004401093d700450086001800f0012098c19282051a7620e401191570042464c23d825a8047000c007820500ce0044559889c8023000c1ad800f8056000c011800f001200440c68033011e410a019c0030012008c008818d001e00dc75d82891dc1004601180d105360042011c0230057003c12b40238006003c004826302ea0044011802b0aa608bc0a58c3d032a273402a807108160dfc0208eb71ace07dc38583748057003c1ac402380060044007808f06b10086001915708b2464c065801e8023447c007c00900420f0400480210a82000c0048021001e00cc00880a904c6117c0fe802301ea289c01581cb00ea089405d80c1000a034c864908d010d034e22f8c83110e3752060c06b0772125c07686f2810f0894159845f0706432437983b71d1a00040b3850680eb000c03a8087044e2c4c0b4815d0e3d021e001805308be07f441c804f00b200142bb857b190619241cf821f07b20e3a03ac00308be01d432293c3044e2b0c1db8005093e32240b0871e80eb000c029845f03fa20e402c85770af6192424f821f0de50166001804f08be183c3168ab1080a43f4243404f8bfa1114316403382de09dc0aa400f802202a40078115000628fc05481fd00b2117c03580330c8a4f0c43c83b70c1e0014644849f0bca3184292853b05a6379440e881b0f4a292c7e9804f026500ce0198003015207f407a80590012098c03a8f0f000a183c9e78093046e0d7c53d407588be01ac03a83b70c1e127c2f280e90a7501d6001809300fe1af4664880f0f4a034a02cc00300b217f41dc8ac3060a117c30790830c8a18b4976809300fe14dc0ce8116801f02a4043800e8043000c01082050022002413180750bb235f40f090b515f2117c036c0c114a201b203ac003006f409480e8075216a2af2010c0110012098c01b805913ae008201bc003040a0492010c0110042226a008c011006e034206ac15f04e205ba068c3c1001103361b4835c809b000c102843b0099031e06e892e80bb22e41448926806f004401b8003001201742ec4037800600440b982050012098c06391e9009a4e248ab843b0e1a04f40d0813b03f200da063c011000608140048401014b029400140bb91f609dc45940b5801222b413b88f48137000c25c88391e3e10247d8401180222132004c0090065026600182a11589015602a800280eb000c0d2833f2039005600180650aa60b0c22a809880134d2c9278015003a026c004866d00e9002600491210137493c00a801d2696001c045924f2696005400380098006005400e80b52695001e00480030b6a001c0e34015813602ec00a9120817b000c2a984a108be19f409040158136005405dc1f319e231ba00ac0032696493c03280150aa616d40a5809f82e6418a04dc003013e4d2c04d80b59992203c53c865b01be0aca04dc003249e4d2c04f821f0b6a026a058c1730675027ea33800308aa493c9a5855300ca0b0c04cc0410146144424383a300064f0c083807f2252331c25f40758006154c32d82570942499c05d819500c1005600a9466804b24c42d688cc802b493c9a5802500c60d142a9806b19e2196c3fc8a15002a13bc045807500b716d402d4015804a33c432d87f9149607cc012924f2696) (ReplayFast.packedGroup 6 0x152c1e5852501b2161c0578158803f000403e800c8023000403b800d8002001c00480cf001e00341498011053a00c47bc8002802300040ed863b000e00040078009001a000c067803105263e842f2807901ba07f40298058801b0004003801b03ce0024006829d02fe033c00780310566000c66484ef0a523782006c011001a1a0200dc00100360a7c2d881da8037006c022800880370004068812a803300ac095400f800e0004007801d00620064101801b062a03b200dc00100ee003e0038001019e003c01882c1085203a2007c007000201bc06782c1001e00240188429003200ec101830703d10066000806f0012077401587a8802700040038079040613fc5938ab8801f000403780e501050026000812a800f058c000c0090002004c0078007029e07342d482b30aa604bc05d80b900ce02ac013840b01fe03341c881510196020432d87f9022e28544fc8680800f000400781550026002403c800702be0a2400f801d0072006400d810302a2176c01e8872803f00040078155000e057c1448013028e006415985530036196c3fb8a0f008607bc85485e5009d006e0078009005600da00cc00f0041001e003800f001202e401b40078032003c00480131a8a051c000815500d6035c03d800704ee054493380908033004c00d800f01ae001c019400f8026000400780230566154c01280190bb2196c3fc8a15149600bc27a805b17d90066000800f003e013469c8345004a0acc32d87f9142a292c01784f51a6600644d64025803e003c012402f8046006c009401f8046003c0098001001201e412b82c3003e032c042802f00920aba017c001001201e40098023001e095c16180cb003e021413182b308b227b47fc865b0ff2292c3fb805701420102011c89b001f003c00980010012008c2a9806701c202ac20580cd004e27340ea8f10804f0024033801301c202ac20581090199008e007835880332fb47118127004d003e00780130aa6019c4f3800901c21734066802b00024da403a85b5017203fc05f808b0d01003e01180010032499c5ce802f0512003a011c001002600649338009030620b401984f5004600bc000913d04ee2eaa019c05500121a040048073000201e408b80848033001c00c8b9d03ea203c53c81ad005f000445b85a11161006627780190025001e003801384b2004c821802f003a017c27a844f23d2002405c800100720634015926700f200cc5cb880f0102017202fc00923d200ac653402f805e0962019c0010f4a29e44d6918901020352017d043002601a402f91e90002002403c802f24ce329c22784f5006606348c48b970ff20204525805da316041a019c02f00be329c27a844f23d200049338069001201e403580e701aa18f404093691d2a0b445cb881b0612031c423805c805f47a402f802f0002002407380d50c8615549b48032805f000402f926723d2019c034800900f246243fc87f7142a292c507802f00e22f5c16980870e8e03d2038c06900be000493391890fee283c27f802e80d347a400480b90025017e82191e9001200ac009401f813a03cc2ed801e807b01d401e405188be03c2027c60f139a019c08e4043809a057c000815502a2051c0048c8f008500ce08680750bb600ca020c0650586010408d80090056283c04680ea809b00240398001063202b49b482c680930024023c06505860104062807901324cec02f869501ee014406d401b801201e400d403d8102041a01dc0790d02116c01e8555189a044403f80970bb600cc0858089059d00ce3408113160e181a017c94d005e456a015c067022a1c5c2ed809d0199009e1fa8026801b01e403980c501420c64532800d0c450066004800380f21a0401980030aae04440524007801201cc000807901ba07f4029804f014e001c163401180e63012003cca9014500060048079000e00040a781cd005616a4024812e800300ac02385530022006401d8001000e055c00480791cda01a40268cc9101e202410e8a79141e36ec059404d800e00ac02385b501c2095a023c019002200ec0008071008d0046015800900f21a0439d80108093013407c40198032037c02440198032001c5804071800e03f2024c09b0056002422a80490aa601c424380b7074a159406640718a1a14440668071008102de22a809b00f2120c243810107460304071876a809300ec00c80490055029634080d304c211540c84049813634544d786950a1a0ea2022c079014900ee01d800704ad00ee14d802a806701e434084550c9100ae8218007800e00040048079009200ac019803913160074035810f0075001e0008009006600e403c80490056262c33f801d008a001c05e80b6808b0024024803300f2043c00080390056262c00e806b01860112001c1190005023e0478002822f500400141158ede000a089d4350005043e3a78002821b4e24001410b8d32000a084c1c90005041e2dd8002820b197400140df81be000a081c1c7000504064e4800281ff17b400140f9958a000a07bcbc1000502b6056800281cb039400140f58386000a079d193000503c6849800281df044c0014097812e000a073c5e70005014e029800281c3052c00140dd9072000a06dc60b000503568ab800281a749f400140d1a3f6000a066d13f0005032e7868002818b3c7400140c19cf6000a05fd2870005)) (q (ReplayFast.packedGroup 4 0x14000800d0126003c1b5933a801f0cdc005400d80160004242400b800a000413740058002003c002800d0aa601440954005800e000400a800b0062080c27f8bed1012283c006800f00ca154c0678173198a0be422f8005003217940e9808f016a005c04f86f302da059c2ed80db043d0066007800d002a05cc005855305f233146c190811ace18c45ac81b500c1005e007800d0016005466281730aa60be4002845f019201b41c140158002003c0068553007e000400380cf0016080c27f800f001a02a40778019089e08642948015002236847c080172012020440780fb0f7e1e942a58e2302e20e446b1933b0bb6087c172814280330004007800d015203bc014873a802b000400581b680230004018400d800e00040ed800b040613fc01881f5101e1f241a0855c80170004007800b001a004422980ef13da04aa008c0010032002a006c001000e003414e800b001e01942a980cf002a0a4c0088ac7103640242da80e1013d00560038001019e003414e800b001e019416185530126023c22c8649016216d400884ef0a52087c80481050f7e06aa008c00f002a002a006c00f0016018c04a8cc50096011c10f400b800e0004008801b003e063414e8459001a00c4007801d03ce13bc0bf8cc90256203c4098731184e0dbc11582b30016) (q (ReplayFast.packedGroup 2 0x600380050022000400a82cd019e28bc074800d00121a0400180790e75000e0008005000e00440058015059a033c51781db00060a7418381d315724e6c40e881b07d21f24525853905b200b43c180350aba1674233839a800700140008011025601cc0678015059a1a045178013001a0004001812a802b) (ReplayFast.packedGroup 0 0xd0002003c004855300a1))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477710 : (runProg 6 (evenMask 217) (s2477710,get4 s2477710 0) p2477710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h48 h52 h53 h58 h64 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477710 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,(R u70 Z1941 70),Z2840⟩,⟨⟨Z421,Z3990,Z421,Z421⟩,Z1390,(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z607,Z4071,Z607,Z607⟩,Z1528,(R u48 Z2342 48),Z3337⟩,⟨Z760,(R u65 Z1673 65),(R (R Z2644 u116 116) u123 123),Z3635⟩⟩,⟨⟨⟨Z188,Z3885,Z188,Z188⟩,Z1296,(R u71 Z1988 71),Z2889⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,Z1412,Z2223,Z3200⟩,⟨⟨(R u6 Z644 6),Z4091,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1565,(R Z2379 u112 112),Z3412⟩,⟨Z929,Z1725,(R u52 Z2661 52),Z3707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3932,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1344 u19 19) u25 25),(R u48 Z2028 48),(R u121 Z2941 121)⟩,⟨⟨(R u107 Z510 107),Z4031,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1458,Z2276,Z3240⟩,⟨⟨(R u70 Z679 70),Z4114,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1585,(R u107 Z2425 107),Z3469⟩,⟨Z998,(R u52 Z1805 52),(R u53 Z2761 53),Z3760⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1374 u123 123),(R u121 Z2107 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z562,Z4050,Z562,Z562⟩,Z1508,Z2325,Z3297⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1618,Z2574,Z3575⟩,⟨(R u71 Z1153 71),(R (R Z1903 u69 69) u117 117),(R Z2804 u117 117),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R Z2853 u117 117)⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,Z1394,(R Z2169 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1534,Z2348,Z3372⟩,⟨(R Z787 u112 112),(R u65 Z1682 65),(R u52 Z2649 52),Z3651⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3902,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1303,(R u71 Z1997 71),(R Z2906 u116 116)⟩,⟨⟨Z471,Z4016,Z471,Z471⟩,Z1416,Z2237,(R Z3207 u122 122)⟩,⟨⟨(R u6 Z651 6),Z4098,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1570,(R u48 Z2385 48),Z3425⟩,⟨(R Z945 u81 81),(R Z1742 u100 100),(R u52 Z2665 52),Z3715⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3941,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R (R Z1348 u19 19) u25 25),(R (R Z2062 u100 100) u112 112),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u107 Z519 107),Z4035,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1476 u85 85),Z2287,Z3251⟩,⟨⟨(R u7 Z694 7),Z4120,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1590,(R (R u48 Z2456 48) u64 64),Z3514⟩,⟨(R Z1002 u116 116),(R u52 Z1816 52),(R Z2779 u22 22),Z3778⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3978,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1378,Z2124,Z3105⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,Z1512,Z2329,Z3305⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1623,(R (R Z2589 u116 116) u122 122),Z3606⟩,⟨Z1163,(R u6 Z1914 6),(R u53 Z2808 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3877,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1263 u81 81),Z1958,(R Z2858 u117 117)⟩,⟨⟨Z448,Z4002,Z448,Z448⟩,Z1404,(R u107 Z2203 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z625,(R Z4081 u29 29),Z625,Z625⟩,Z1553,Z2362,Z3378⟩,⟨Z882,Z1693,(R u52 Z2653 52),Z3674⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3910,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1312,(R u71 Z2003 71),(R Z2910 u116 116)⟩,⟨⟨Z480,(R Z4020 u100 100),Z480,Z480⟩,Z1420,(R u48 Z2241 48),Z3231⟩,⟨⟨(R u70 Z664 70),(R Z4102 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1575,Z2396,Z3434⟩,⟨Z951,(R (R (R Z1768 u3 3) u33 33) u43 43),(R u53 Z2703 53),Z3739⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3948,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1356,(R (R (R Z2086 u9 9) u33 33) u43 43),(R u57 Z3010 57)⟩,⟨⟨Z534,Z4041,Z534,Z534⟩,(R Z1480 u85 85),Z2301,(R Z3259 u123 123)⟩,⟨⟨(R u7 Z701 7),Z4134,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1610 u64 64),(R (R u48 Z2461 48) u64 64),Z3563⟩,⟨(R u70 Z1099 70),(R u53 Z1866 53),Z2793,Z3787⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3982,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1382,(R Z2142 u58 58),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z575,Z4061,Z575,Z575⟩,Z1517,(R u48 Z2333 48),(R Z3314 u112 112)⟩,⟨⟨Z739,Z4164,Z739,Z739⟩,Z1629,Z2594,Z3614⟩,⟨Z1194,(R u6 Z1921 6),(R u53 Z2817 53),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1971 7),(R u52 Z2878 52)⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,Z1408,(R (R u107 Z2219 107) u123 123),Z3192⟩,⟨⟨(R Z632 u69 69),(R Z4087 u29 29),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1561,Z2374,Z3385⟩,⟨(R Z892 u81 81),Z1710,(R u52 Z2657 52),Z3696⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3918,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1319 u122 122),(R u48 Z2016 48),(R u57 Z2924 57)⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,Z1424,(R u107 Z2253 107),(R Z3235 u64 64)⟩,⟨⟨(R u70 Z673 70),(R Z4109 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1581,(R u107 Z2420 107),Z3443⟩,⟨Z980,(R u107 Z1789 107),(R u53 Z2755 53),Z3754⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3956 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1370 u123 123),(R u121 Z2100 121),(R u52 Z3072 52)⟩,⟨⟨Z552,Z4046,Z552,Z552⟩,Z1497,Z2309,Z3291⟩,⟨⟨Z709,Z4139,Z709,Z709⟩,Z1614,(R (R Z2537 u81 81) u117 117),Z3569⟩,⟨(R Z1105 u85 85),Z1883,(R Z2800 u117 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3986,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1386,Z2154,(R u121 Z3137 121)⟩,⟨⟨Z579,(R Z4065 u100 100),Z579,Z579⟩,Z1522,Z2337,Z3328⟩,⟨Z751,Z1637,Z2636,Z3619⟩,⟨Z1202,Z1926,(R Z2831 u23 23),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,(R u70 Z1944 70),Z2841⟩,⟨⟨Z433,(R Z3991 u100 100),Z433,Z433⟩,Z1391,(R Z2166 u122 122),(R Z3155 u117 117)⟩,⟨⟨Z610,Z4073,Z610,Z610⟩,Z1531,(R u48 Z2343 48),Z3339⟩,⟨Z768,(R u65 Z1675 65),(R (R Z2645 u116 116) u123 123),Z3641⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3886,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1297,(R u71 Z1991 71),Z2894⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,Z1413,(R u48 Z2234 48),Z3204⟩,⟨⟨(R u6 Z647 6),Z4093,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1566,(R Z2381 u112 112),Z3415⟩,⟨Z931,Z1727,(R u52 Z2662 52),Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3934,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1345 u25 25),Z2034,(R u121 Z2942 121)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,Z1460,Z2277,Z3245⟩,⟨⟨Z682,Z4116,Z682,Z682⟩,Z1586,(R u107 Z2427 107),Z3472⟩,⟨(R Z999 u116 116),(R u52 Z1807 52),Z2764,Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3972,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1375,(R u121 Z2109 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z563,(R Z4051 u100 100),Z563,Z563⟩,Z1509,Z2326,Z3299⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1619,Z2577,Z3579⟩,⟨(R u71 Z1155 71),(R (R Z1904 u69 69) u117 117),Z2805,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3874,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 Z1255 121),(R u70 Z1950 70),(R Z2854 u117 117)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3997,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1395,(R u107 Z2198 107),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z618,(R Z4077 u29 29),Z618,Z618⟩,Z1540,Z2354,Z3373⟩,⟨(R Z789 u112 112),(R u65 Z1684 65),(R u52 Z2650 52),Z3661⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3904,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1306,(R u71 Z1999 71),(R Z2907 u116 116)⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,Z1417,Z2238,(R Z3209 u122 122)⟩,⟨⟨(R u6 Z653 6),Z4099,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1571,(R u48 Z2386 48),Z3427⟩,⟨(R Z947 u81 81),(R Z1743 u100 100),(R u52 Z2666 52),Z3733⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1349,(R (R Z2063 u100 100) u112 112),(R u57 Z3000 57)⟩,⟨⟨Z521,(R Z4036 u100 100),Z521,Z521⟩,Z1477,Z2297,Z3253⟩,⟨⟨(R u7 Z695 7),Z4121,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1593,(R (R u48 Z2458 48) u64 64),Z3545⟩,⟨(R Z1003 u116 116),(R u52 Z1818 52),Z2790,Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1379,(R Z2138 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z569,Z4057,Z569,Z569⟩,Z1513,(R u48 Z2330 48),Z3308⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1624,(R (R Z2591 u116 116) u122 122),Z3610⟩,⟨Z1181,(R u6 Z1915 6),(R u53 Z2809 53),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3878,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1269,(R u7 Z1962 7),Z2859⟩,⟨⟨Z450,Z4003,Z450,Z450⟩,Z1405,(R u107 Z2205 107),Z3186⟩,⟨⟨(R Z627 u69 69),(R Z4083 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1555 u23 23) u29 29),Z2363,Z3380⟩,⟨Z884,Z1704,(R u52 Z2654 52),Z3675⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3912 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1316,(R u71 Z2004 71),(R Z2911 u116 116)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z4021,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1421,(R u48 Z2242 48),(R Z3232 u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4104 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1576,Z2398,Z3437⟩,⟨(R (R Z972 u18 18) u19 19),(R u107 Z1783 107),(R u53 (R Z2721 u49 49) 53),Z3741⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3950,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1359,(R u121 (R u107 Z2093 107) 121),(R u57 Z3012 57)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,Z1481,Z2302,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z703 7),Z4136,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1611 u64 64),(R u121 Z2516 121),Z3564⟩,⟨(R u70 Z1100 70),(R (R Z1874 u5 5) u33 33),Z2794,Z3789⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3983,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1383,(R Z2143 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z576,Z4062,Z576,Z576⟩,Z1518,Z2334,(R Z3315 u112 112)⟩,⟨⟨Z745,Z4165,Z745,Z745⟩,Z1634,(R (R Z2620 u19 19) u49 49),Z3615⟩,⟨Z1196,(R u6 Z1923 6),(R u53 Z2818 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u7 Z1973 7),(R Z2883 u64 64)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,Z1409,(R (R u107 Z2220 107) u123 123),Z3194⟩,⟨⟨Z633,(R Z4088 u29 29),Z633,Z633⟩,Z1562,(R Z2376 u112 112),Z3386⟩,⟨(R Z894 u81 81),(R (R Z1715 u2 2) u33 33),(R u52 Z2658 52),Z3697⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3922,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1320 u122 122),(R u48 Z2019 48),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u107 Z504 107),Z4028,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1426,(R u107 Z2259 107),(R Z3236 u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4110 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1582,(R u107 Z2421 107),Z3446⟩,⟨Z982,(R Z1795 u100 100),(R u53 Z2756 53),Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1371 u123 123),(R u121 (R u107 Z2102 107) 121),(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z553,Z4047,Z553,Z553⟩,Z1500,Z2311,Z3292⟩,⟨⟨(R u71 Z714 71),Z4147,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1615,Z2541,Z3570⟩,⟨(R u71 Z1142 71),Z1889,(R Z2801 u117 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3987 u29 29),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1387,Z2156,(R u121 Z3138 121)⟩,⟨⟨Z580,Z4066,Z580,Z580⟩,Z1523,Z2339,Z3331⟩,⟨(R u48 Z752 48),Z1638,Z2639,Z3620⟩,⟨Z1204,(R u70 Z1935 70),Z2837,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1246 121),(R u70 Z1946 70),Z2849⟩,⟨⟨Z434,(R Z3992 u100 100),Z434,Z434⟩,Z1392,(R Z2167 u122 122),Z3158⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,Z1532,(R u48 Z2345 48),Z3341⟩,⟨Z771,(R u65 Z1676 65),(R Z2646 u123 123),Z3642⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3898,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1298,(R u71 Z1993 71),Z2900⟩,⟨⟨Z468,Z4014,Z468,Z468⟩,Z1414,(R u48 Z2235 48),(R Z3205 u122 122)⟩,⟨⟨(R u6 Z648 6),Z4095,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1567,Z2382,Z3417⟩,⟨Z933,Z1736,(R u52 Z2663 52),Z3710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3936,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1346 u19 19) u25 25),Z2040,(R u121 Z2943 121)⟩,⟨⟨(R u107 Z513 107),Z4033,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1466,Z2278,Z3246⟩,⟨⟨Z686,Z4117,Z686,Z686⟩,Z1587,(R Z2432 u112 112),Z3509⟩,⟨(R Z1000 u116 116),(R u52 Z1811 52),Z2767,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3974,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1376,Z2117,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z564,Z4052,Z564,Z564⟩,Z1510,Z2327,Z3301⟩,⟨⟨(R u71 Z726 71),Z4154,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1620,Z2586,Z3598⟩,⟨(R u71 Z1156 71),Z1905,Z2806,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1258 121),(R u70 Z1951 70),(R Z2855 u117 117)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3998,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1402,(R u107 Z2200 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z619,(R (R Z4078 u29 29) u100 100),Z619,Z619⟩,Z1541,Z2360,Z3375⟩,⟨(R Z790 u112 112),(R u65 Z1685 65),(R u52 Z2651 52),Z3663⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3906,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1307,(R u71 Z2000 71),(R Z2908 u116 116)⟩,⟨⟨Z473,(R Z4018 u29 29),Z473,Z473⟩,Z1418,Z2239,(R Z3210 u122 122)⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,Z1572,(R u48 Z2390 48),Z3432⟩,⟨(R Z948 u81 81),Z1744,(R u52 Z2667 52),Z3735⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3944,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1353,Z2064,(R u57 Z3001 57)⟩,⟨⟨Z527,Z4037,Z527,Z527⟩,(R Z1478 u85 85),Z2299,Z3257⟩,⟨⟨(R u7 Z697 7),Z4122,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1601,(R (R u48 Z2459 48) u64 64),Z3546⟩,⟨(R u70 Z1095 70),Z1852,Z2791,Z3782⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1380,(R Z2140 u58 58),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z571,Z4059,Z571,Z571⟩,Z1514,(R u48 Z2331 48),(R Z3311 u112 112)⟩,⟨⟨(R u71 Z732 71),Z4162,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1626,(R Z2592 u122 122),Z3611⟩,⟨(R (R Z1184 u22 22) u23 23),(R u6 Z1918 6),Z2811,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1290 u18 18) u25 25),(R u7 Z1967 7),(R u52 Z2866 52)⟩,⟨⟨Z451,Z4004,Z451,Z451⟩,Z1406,(R u107 Z2214 107),Z3187⟩,⟨⟨(R Z628 u69 69),(R Z4084 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1558 u23 23) u29 29),Z2365,Z3382⟩,⟨Z886,Z1705,(R u52 Z2655 52),Z3689⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3914,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1317 u122 122),Z2005,(R u57 Z2919 57)⟩,⟨⟨(R (R (R Z498 u3 3) u9 9) u43 43),Z4023,(R (R (R Z498 u3 3) u9 9) u43 43),(R (R (R Z498 u3 3) u9 9) u43 43)⟩,Z1422,Z2243,(R Z3233 u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4106 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1578,(R Z2408 u43 43),Z3439⟩,⟨Z978,Z1784,Z2753,Z3742⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3952 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1360,(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z550,Z4044,Z550,Z550⟩,Z1493,Z2305,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z704 7),Z4137,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1612 u64 64),(R u121 Z2522 121),Z3566⟩,⟨(R u70 Z1102 70),Z1879,Z2796,Z3795⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3984,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1384,Z2145,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z577,(R Z4063 u29 29),Z577,Z577⟩,Z1519,Z2335,(R Z3316 u112 112)⟩,⟨⟨(R u48 Z746 48),Z4166,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1635,Z2632,Z3616⟩,⟨Z1198,(R u6 Z1924 6),(R u53 Z2820 53),Z3854⟩⟩⟩,⟨⟨⟨⟨Z161,Z3883,Z161,Z161⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u7 Z1974 7),Z2887⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,Z1410,(R (R u107 Z2221 107) u123 123),Z3198⟩,⟨⟨(R u6 Z638 6),(R Z4089 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1563,(R Z2377 u112 112),Z3388⟩,⟨(R Z895 u81 81),(R (R Z1716 u2 2) u33 33),(R u52 Z2659 52),Z3701⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1321 u122 122),(R u48 Z2022 48),(R u121 Z2939 121)⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,Z1427,Z2265,Z3237⟩,⟨⟨(R u70 Z676 70),(R Z4111 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1583,Z2422,Z3458⟩,⟨Z988,Z1800,(R u53 Z2758 53),Z3758⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3962,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1372 u123 123),(R u121 (R u107 Z2104 107) 121),Z3097⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,(R (R Z1502 u22 22) u29 29),Z2323,Z3294⟩,⟨⟨(R u71 Z717 71),Z4149,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1616,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3572⟩,⟨(R u71 Z1144 71),(R (R Z1901 u69 69) u117 117),(R Z2802 u117 117),Z3817⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z3988 u29 29),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1388,Z2158,(R u121 Z3143 121)⟩,⟨⟨Z584,Z4068,Z584,Z584⟩,Z1525,(R u48 Z2340 48),Z3333⟩,⟨(R u48 Z755 48),Z1639,(R (R Z2641 u116 116) u123 123),Z3632⟩,⟨Z1207,(R u70 Z1938 70),Z2838,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1249 121),(R u70 Z1947 70),Z2850⟩,⟨⟨Z437,Z3993,Z437,Z437⟩,Z1393,(R Z2168 u122 122),Z3178⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,Z1533,Z2346,Z3353⟩,⟨Z777,(R u65 Z1679 65),(R u52 Z2648 52),Z3645⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3901,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1300,(R u71 Z1994 71),Z2901⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,Z1415,(R u48 Z2236 48),(R Z3206 u122 122)⟩,⟨⟨(R u6 Z650 6),Z4096,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1569,(R u48 Z2384 48),Z3424⟩,⟨Z942,(R Z1741 u100 100),(R u52 Z2664 52),Z3713⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3938,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1347 u19 19),(R (R Z2059 u100 100) u112 112),(R u121 Z2944 121)⟩,⟨⟨(R u107 Z516 107),(R Z4034 u29 29),(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1475 u85 85),Z2281,Z3247⟩,⟨⟨(R u7 Z688 7),Z4119,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1589,(R u48 Z2436 48),Z3510⟩,⟨(R Z1001 u116 116),(R u52 Z1813 52),Z2770,Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1377,Z2122,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z566,Z4054,Z566,Z566⟩,Z1511,Z2328,Z3303⟩,⟨⟨(R u71 Z727 71),Z4155,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1622,(R (R Z2588 u116 116) u122 122),Z3602⟩,⟨(R Z1158 u85 85),(R u6 Z1912 6),(R u53 Z2807 53),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1261 121),Z1952,(R Z2856 u117 117)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z4001,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1403,(R u107 Z2201 107),(R Z3183 u58 58)⟩,⟨⟨Z622,(R Z4079 u29 29),Z622,Z622⟩,Z1544,Z2361,Z3376⟩,⟨(R Z791 u112 112),Z1687,(R u52 Z2652 52),Z3670⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3908,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1309,(R u71 Z2002 71),Z2909⟩,⟨⟨Z474,Z4019,Z474,Z474⟩,Z1419,(R u48 Z2240 48),Z3211⟩,⟨⟨(R u70 Z661 70),Z4101,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1573,(R u48 Z2392 48),Z3433⟩,⟨(R Z950 u81 81),(R Z1745 u100 100),(R u52 Z2673 52),Z3737⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3946,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1354,(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,(R Z1479 u85 85),Z2300,(R Z3258 u123 123)⟩,⟨⟨(R u7 Z700 7),Z4133,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1609 u64 64),(R (R u48 Z2460 48) u64 64),Z3550⟩,⟨(R u70 Z1097 70),(R u53 Z1860 53),Z2792,Z3786⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3981,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1381,(R Z2141 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z574,Z4060,Z574,Z574⟩,Z1516,(R u48 Z2332 48),(R Z3313 u112 112)⟩,⟨⟨Z735,Z4163,Z735,Z735⟩,Z1628,(R (R Z2593 u116 116) u122 122),Z3613⟩,⟨(R (R Z1186 u22 22) u23 23),(R u6 Z1920 6),Z2814,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R u7 Z1968 7),Z2869⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,Z1407,(R (R u107 Z2217 107) u123 123),Z3188⟩,⟨⟨(R Z630 u69 69),(R Z4086 u29 29),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1560 u23 23) u29 29),Z2372,Z3384⟩,⟨Z889,Z1707,(R u52 Z2656 52),Z3690⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3916 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1318 u122 122),Z2011,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z4025,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1423,(R u107 Z2252 107),(R Z3234 u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z4107 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1579,(R u107 Z2419 107),Z3441⟩,⟨Z979,(R u107 Z1786 107),(R u53 Z2754 53),Z3746⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3954,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1365,(R u121 Z2098 121),Z3052⟩,⟨⟨Z551,Z4045,Z551,Z551⟩,Z1494,Z2306,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1613 u64 64),(R u121 Z2528 121),Z3568⟩,⟨(R u70 Z1103 70),Z1880,Z2797,Z3801⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3985,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1385,Z2148,(R u121 Z3132 121)⟩,⟨⟨Z578,Z4064,Z578,Z578⟩,Z1520,Z2336,Z3320⟩,⟨⟨(R u48 Z749 48),Z4167,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1636,Z2633,Z3618⟩,⟨Z1200,(R u6 Z1925 6),Z2823,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3884,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1295 u18 18) u58 58),(R u7 Z1978 7),Z2888⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1411,(R (R u107 Z2222 107) u123 123),Z3199⟩,⟨⟨(R u6 Z641 6),(R Z4090 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1564,(R Z2378 u112 112),Z3390⟩,⟨(R Z896 u81 81),Z1724,(R u52 Z2660 52),Z3703⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,(R u48 Z2025 48),(R u121 Z2940 121)⟩,⟨⟨(R u107 Z507 107),Z4030,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1455,(R (R Z2275 u100 100) u112 112),Z3239⟩,⟨⟨(R u70 Z677 70),(R Z4112 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1584,Z2424,Z3467⟩,⟨Z989,(R u52 Z1802 52),(R u53 Z2759 53),Z3759⟩⟩,⟨⟨⟨Z315,Z3966,Z315,Z315⟩,(R Z1373 u123 123),(R u121 (R u107 Z2106 107) 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z556,(R Z4049 u29 29),Z556,Z556⟩,(R (R Z1506 u22 22) u29 29),Z2324,Z3295⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1617,Z2573,Z3574⟩,⟨(R u71 Z1146 71),(R (R Z1902 u69 69) u117 117),(R Z2803 u117 117),Z3823⟩⟩,⟨⟨⟨Z417,Z3989,Z417,Z417⟩,Z1389,Z2161,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4070,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1526,(R u48 Z2341 48),Z3335⟩,⟨(R u48 Z758 48),(R u65 Z1670 65),(R (R Z2642 u116 116) u123 123),Z3633⟩,⟨Z1210,(R u70 Z1940 70),Z2839,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477710 ok2477710)
