import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2472486 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956185273) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 53332555767885)) (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 436899747296051232)) (node (node (lf 84022336846697872777953286) (lf 139269) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 91882494582086001678942224) (lf 14027448523) (lf 62129454243941)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 423386199232135190) (lf 132507057823917))) (node (node (node (lf 1089541) (lf 8389492828) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 35738222010401) (lf 139103322218709)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 138553498501216) (lf 3288703013) (lf 3288703013)) (lf 1044953874094915720) (lf 6778806339)) (node (node (lf 7896026205551489900678) (lf 14227767301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339638579221) (lf 15101206735) (lf 136905372803301)) (node (node (lf 14832345243) (lf 12482723857) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 53332287332377) (lf 7584210991))) (node (node (node (lf 1368199) (lf 141304224686305) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 1053962173263995074) (lf 59930162274341)) (node (node (lf 88520954929301) (lf 16643981317) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 6107586579) (lf 16040960235)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 16711885013) (lf 1080995317645164718))) (node (node (node (lf 1679493) (lf 3178765) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 16107044928) (lf 31338833174565) (lf 31338833174565)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 14027432133) (lf 57731273482311)) (node (node (lf 50029859676187) (lf 12482723847) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 121510599237781) (lf 68727060930637)) (node (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 414381199000682522) (lf 9445818464107210014928)))) (node (node (node (node (lf 548883) (lf 140754200232120) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 16912449576) (lf 6644097059) (lf 6644097059)) (lf 4362592287) (lf 68725987057693)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (lf 13356277897) (lf 123710025179345)) (node (node (lf 100615582834835) (lf 10200743941) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 13893198023) (lf 62129454243881)) (node (node (lf 1946378261) (lf 16643981319) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 122060287959190) (lf 139104127590573))) (node (node (node (lf 565253) (lf 68726725247036) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 116560447045686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 292768064398032928) (lf 139103053717709)) (node (node (lf 3422724115) (lf 3244331) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (lf 43435877294147) (lf 6913024035)) (node (node (lf 13745439023113) (lf 14630469637) (lf 13745439023113) (lf 13745439023113)) (lf 270246767524986916) (lf 16174948557) (lf 1117024664621465828)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 14564384981) (lf 7449960527))) (node (node (node (lf 9740061023700435124228) (lf 141304157569248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (lf 55531042021443) (lf 6510338079)) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 7315497035) (lf 486444291670442020)) (node (node (lf 119307817394327) (lf 139271) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913945622) (lf 51132995625029) (lf 62129722712165)) (node (node (lf 12819112095) (lf 16643981329) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 15101272217) (lf 62129722499121))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57728185999399) (lf 119860995244116) (lf 57728185999399) (lf 57728185999399)) (lf 56630687883331) (lf 1008928926708908190)) (node (node (lf 7822122132367603810436) (lf 3162467) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 15906480325) (lf 468430992672604198)) (node (node (lf 50029859659795) (lf 14227767303) (lf 50029859659795) (lf 50029859659795)) (lf 66524279136309) (lf 120960776315028) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971885) (lf 14967070875) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597573) (lf 2072795) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 123709890978005)) (node (node (lf 1187857) (lf 3244321) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 131956025983066) (lf 96218878664867) (lf 96218878664867)) (lf 14564335813) (lf 9445746397716005191888)) (node (node (lf 118209782161559) (lf 12080021509) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 16040845519) (lf 66527500738601)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 1777753) (lf 9298226494919463764140))) (node (node (node (lf 1613957) (lf 17249050813) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 125356540198966) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 3422773267) (lf 3211569) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 1876069)) (node (node (lf 48932092846103) (lf 15301640197) (lf 48932092846103) (lf 48932092846103)) (lf 270246767524872212) (lf 5839167571) (lf 59930565173323)) (node (node (lf 1302559) (lf 14630469649) (lf 1302559) (lf 1302559)) (lf 279256166205571098) (lf 136904298930391) (lf 132507192090855))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 138550948364346) (lf 100617059360931) (lf 100617059360931)) (lf 13758931139) (lf 6376087583)) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 6241755205) (lf 128108474179749)) (node (node (lf 101715631349897) (lf 10200743943) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091751) (lf 51133264076821) (lf 68726792478821)) (node (node (lf 14966579355) (lf 10200875032) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 1794139) (lf 508967238280806448))) (node (node (node (lf 253959) (lf 3244303) (lf 253959) (lf 253959)) (node (lf 57728185999397) (lf 128657088397396) (lf 57728185999397) (lf 57728185999397)) (lf 12027736550504384708614) (lf 53332690051161)) (node (node (lf 30238247673875) (lf 3285391) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 5436465227) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 1761367) (lf 139104396091627)) (node (node (lf 123705863954589) (lf 12214255656) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429913244) (lf 53332555817037) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 1794235) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 125356405981236) (lf 29139809902627) (lf 29139809902627)) (lf 105015844192430) (lf 121510733455565)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (lf 15637979273) (lf 9445746397715736690848)) (node (node (lf 118209782210711) (lf 12482723845) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 62128917192781) (lf 15638257893)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 1116994424628740248) (lf 66526963769431) (lf 7584211047))) (node (node (node (lf 319495) (lf 141304224522429) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 136351656640566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 6644359235) (lf 1826911)) (node (node (lf 10403094675) (lf 3162419) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 138554169589866) (lf 15906250925) (lf 15906250925)) (lf 12175328519692063703115) (lf 59930162520101)) (node (node (lf 3246879176145877778452) (lf 15704342533) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103366442524836) (lf 6107619411) (lf 495455339820105802)) (node (node (lf 6375612447) (lf 15301640209) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 136903762043033) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 3260675) (lf 1417361) (lf 1417361)) (node (lf 819750800901554310) (lf 15033172032) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 14027432139) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 12080021511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168982) (lf 396363501956268052) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 10201071640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 50033349713947) (lf 141303419363561))) (node (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 3837138962656239321096) (lf 119861129461846) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 15503843527) (lf 436900847076180048)) (node (node (lf 47832447000599) (lf 57349) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 5302214727) (lf 127558852591782)) (node (node (lf 102814874558611) (lf 15301640199) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 3468384250458863616022) (lf 130307900350669)) (node (node (lf 1008894837821505680) (lf 14362001448) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738356244535) (lf 68725718605909) (lf 8121024568))))) (node (node (node (node (node (lf 155655) (lf 141303956054201) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 15704342568) (lf 6644080675) (lf 6644080675)) (lf 35738356211743) (lf 68725987057749)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 32438747504683) (lf 131955757547606) (lf 32438747504683) (lf 32438747504683)) (lf 14027382981) (lf 123710025212121)) (node (node (lf 84023517438318590189256710) (lf 1187845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849709) (lf 14027448519) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 15704580202) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 122610110881943) (lf 139104396091597))) (node (node (node (lf 73733) (lf 8389492796) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 292768064666533936) (lf 123709890928797)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 1044953874766020744) (lf 6778806307)) (node (node (lf 7896026205551422750854) (lf 14228168788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834789) (lf 16174948559) (lf 16175145189)) (node (node (lf 10805813397) (lf 12483436602) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 66526426865689) (lf 7449960551))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 6510338135)) (node (node (lf 46730922074131) (lf 3309885) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 1679437) (lf 486445941139456068)) (node (node (lf 84122774184073) (lf 16644087928) (lf 84122774184073) (lf 84122774184073)) (lf 1499191) (lf 1744981) (lf 15906726091)) (node (node (lf 3468267126628559306774) (lf 15704662122) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 33539064504365) (lf 14564368537) (lf 1076488969238724782))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 57727112241189) (lf 16643981376) (lf 57727112241189) (lf 57727112241189)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 14832771277) (lf 57731273482279)) (node (node (lf 32437539397651) (lf 12483354682) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558581) (lf 119311307415701) (lf 68727060930605)) (node (node (lf 53330676293663) (lf 125354526933016) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 423388398255423514) (lf 9445818464107210014896)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 100067638165556) (lf 3422904355) (lf 3422904355)) (lf 4228341815) (lf 68725718556749)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 125358956118106) (lf 58827831861283) (lf 58827831861283)) (lf 14564335815) (lf 141302345490641)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 16040714443) (lf 66527500754985)) (node (node (lf 4093878299) (lf 16644104312) (lf 4093878299) (lf 4093878299)) (lf 94300641436780481776779288) (lf 118761685827734) (lf 9298240007368016167116))) (node (node (node (lf 1122437) (lf 68726725247036) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 117659958689846) (lf 99517413499043) (lf 99517413499043)) (lf 292766964886405152) (lf 139103053717661)) (node (node (lf 5570207763) (lf 3260715) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 138553766936676) (lf 7315365933) (lf 7315365933)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 31337759301653) (lf 14630821978) (lf 31337759301653) (lf 31337759301653)) (lf 270246767524986900) (lf 132506252353741) (lf 1925227)) (node (node (lf 14832345237) (lf 14228267092) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 136903762043093) (lf 7449960495))) (node (node (node (lf 684626317392527492) (lf 141303889133792) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 128655343566906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042086981) (lf 6376087639)) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 5436448837) (lf 486445941139210276)) (node (node (lf 88520954912905) (lf 1187847) (lf 88520954912905) (lf 88520954912905)) (lf 252231819058266134) (lf 51132995624981) (lf 68727060930667)) (node (node (lf 14966595743) (lf 16644186232) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 136904298930329) (lf 508967238281003088))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (lf 56630687948871) (lf 1008928926440472734)) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 15906611405) (lf 495453140528185382)) (node (node (lf 50031738740763) (lf 14228185172) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 118761551593620) (lf 110016824868412175078228012)) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971869) (lf 999920078253801626) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204359) (lf 2072763) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 123709890977997)) (node (node (lf 139273) (lf 3277089) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 15638077637) (lf 8302034753247350751392)) (node (node (lf 100615985488019) (lf 12080685108) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 8781650092566125297862) (lf 66528037642281)) (node (node (lf 6241394717) (lf 10201735192) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 53332287348821) (lf 1957999))) (node (node (node (lf 1105927) (lf 16980484317) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (lf 6644342851) (lf 9298167940976811278492)) (node (node (lf 5570256915) (lf 3260721) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 59930430972003)) (node (node (lf 48930482233365) (lf 15301910628) (lf 48930482233365) (lf 48930482233365)) (lf 103916265447589) (lf 6107603027) (lf 59930565173291)) (node (node (lf 2214846491) (lf 14630920282) (lf 2214846491) (lf 2214846491)) (lf 270248416591036442) (lf 123709622509721) (lf 132507192058063))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 14227767360) (lf 127005338427555) (lf 127005338427555)) (lf 14295802051) (lf 6376054863)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 7315497029) (lf 130307497435301)) (node (node (lf 119309428072601) (lf 10201653272) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091735) (lf 48933972254741) (lf 59930565189709)) (node (node (lf 12819095703) (lf 98966247473176) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 52233044189211) (lf 508967238012370992))) (node (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (lf 14430036163) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 5436465223) (lf 130857454854342)) (node (node (lf 87421711769747) (lf 14630838362) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 48934106587207) (lf 132507057873101)) (node (node (lf 123705863954585) (lf 12482723880) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429847708) (lf 68725987057755) (lf 6577340466)))) (node (node (node (node (lf 1597587) (lf 138554170359994) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 126455917625396) (lf 55528088969251) (lf 55528088969251)) (lf 105015844192414) (lf 139103053766869)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 128657893703776) (lf 3288703019) (lf 3288703019)) (lf 1044953874766020804) (lf 9445746396616225063072)) (node (node (lf 6715326495144419672198) (lf 12483338298) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 92484965266054652776169490) (lf 12396644407632502292496) (lf 136905372803303)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 136351858475160) (lf 53332287348761) (lf 62129856897103))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 10403111059) (lf 3277107) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 136355548954736) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 3246879172297385738248) (lf 15704563818) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103366442524820) (lf 5839151171) (lf 495455339820105770)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 15101272277) (lf 1080995317913796814))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 15301640256) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295867589) (lf 123710025195679)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 13758980293) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 12080701492) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352037526) (lf 414377900465750036) (lf 68727060930661)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 423388948615282762) (lf 141303419363537))) (node (node (node (lf 9961593105864873607174) (lf 3293461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174991453258285064) (lf 123159664394326) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 15503909063) (lf 436900847076180000)) (node (node (lf 47830836371475) (lf 1105925) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446957) (lf 6375989323) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 15301927012) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 423386749323591702) (lf 130307900350637)) (node (node (lf 1008894837821472912) (lf 14630469672) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 35738356244527) (lf 51133398294557) (lf 8120893496))))) (node (node (node (node (node (lf 286727) (lf 140754200363224) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 16107044904) (lf 2886000675) (lf 2886000675)) (lf 4362592311) (lf 53332555767837)) (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 58827026571307) (lf 136353804124246) (lf 58827026571307) (lf 58827026571307)) (lf 14564253893) (lf 123710025212113)) (node (node (lf 84023517546408279781031942) (lf 1089553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318457409680) (lf 14966989007) (lf 57731273498665)) (node (node (lf 1286173) (lf 16107044871) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 122609976533143) (lf 139104396091565))) (node (node (node (lf 172037) (lf 8389361724) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (lf 292768064666533920) (lf 139103322218701)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 1044953874766004360) (lf 7181492323)) (node (node (lf 1253401) (lf 14362001413) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 132506252353743) (lf 16712016101)) (node (node (lf 12684894365) (lf 524305) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 66526963769369) (lf 61030076833871))) (node (node (node (lf 1122313) (lf 141304157634800) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 123157785346106) (lf 56628540153895) (lf 56628540153895)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 5436448843) (lf 486445941139456036)) (node (node (lf 101715094462613) (lf 16912449541) (lf 101715094462613) (lf 101715094462613)) (lf 31339772796951) (lf 51133264076883) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 16107044881) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 136903762026649) (lf 1974385))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 16912449600) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 1008928926708973774)) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 15906513101) (lf 495453140528414790)) (node (node (lf 50031738724379) (lf 524295) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 121510330671253) (lf 68726792429645)) (node (node (lf 35736342732825) (lf 126454038577176) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 14967087323) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204357) (lf 1153058409375531192) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 68725718556701)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 126458467762266) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14027382921) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 327685) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 14966972615) (lf 66528037642341)) (node (node (lf 6241361947) (lf 16912449543) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 999917878962077846) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 17249050861) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 119858981978166) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 1812127763) (lf 3309867) (lf 1812127763) (lf 1812127763)) (node (lf 3984766962290204688420) (lf 128658296356966) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 50033081278531) (lf 7181459491)) (node (node (lf 48929945346069) (lf 15033171973) (lf 48929945346069) (lf 48929945346069)) (lf 252230719546621972) (lf 16175079633) (lf 61030211084363)) (node (node (lf 14832607389) (lf 14362001425) (lf 14832607389) (lf 14832607389)) (lf 279256166205636650) (lf 119311441764505) (lf 7449927759))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 131953878499386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11953868503918561476612) (lf 52232909938719)) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 6241787981) (lf 130307766132933)) (node (node (lf 101715094446217) (lf 1105937) (lf 101715094446217) (lf 101715094446217)) (lf 279253966913847318) (lf 46734814781461) (lf 62129722712141)) (node (node (lf 10671579287) (lf 16912449553) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 16711884953) (lf 508967238281003056))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 12027664488512300269574) (lf 1004422578034032798)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 8707854109071898132676) (lf 495452590436827174)) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 120960574849172) (lf 110016824881924623227781164)) (node (node (lf 87045020344130017658339344) (lf 138548666662936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 851282596235411612) (lf 1810525) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1925339) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 119858847760436) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 139103322218715)) (node (node (lf 270353) (lf 3293473) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027366537) (lf 9445746397716005191840)) (node (node (lf 118208171532435) (lf 12214255621) (lf 118208171532435) (lf 118208171532435)) (lf 3691405331) (lf 1712209) (lf 132506789404901)) (node (node (lf 4093878293) (lf 327697) (lf 4093878293) (lf 4093878293)) (lf 101717040857240) (lf 66526426882133) (lf 62129856929895))) (node (node (node (lf 73735) (lf 16980353213) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 128655075131446) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 3025491222364862709779) (lf 3309873) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686309) (lf 131957099724906) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 57731139264581)) (node (node (lf 48929945329673) (lf 15435874309) (lf 48929945329673) (lf 48929945329673)) (lf 101716973625493) (lf 5704933443) (lf 59930564976683)) (node (node (lf 2214846487) (lf 15033171985) (lf 2214846487) (lf 2214846487)) (lf 279255615845777434) (lf 16711885015) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 14362001472) (lf 127005875298467) (lf 127005875298467)) (lf 15369543875) (lf 6376054815)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (lf 4058562945784431853606) (lf 7315628109) (lf 129757943210180)) (node (node (lf 7969714099905612644488) (lf 327687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 414379549934633028) (lf 59930565189677)) (node (node (lf 14966579351) (lf 100065759117336) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 51133398278171) (lf 508966138500743216))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 2066251531580122365960) (lf 136353669906516) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 15503777987) (lf 53332555800657)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446959) (lf 6376005711) (lf 130857454854310)) (node (node (lf 102815008792731) (lf 15033171975) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 48934106488855) (lf 132507057873069)) (node (node (lf 123705863938201) (lf 524328) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022027194524) (lf 53332555816989) (lf 2039929)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 128654940913716) (lf 55528894275619) (lf 55528894275619)) (lf 105015844126878) (lf 121510733455517)) (node (node (lf 1319057) (lf 3326245) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 131956428636256) (lf 3020251173) (lf 3020251173)) (lf 972891882010476680) (lf 6913040483)) (node (node (lf 7895918115861830975622) (lf 524293) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 12396716465226540220432) (lf 16175145191)) (node (node (lf 10537361557) (lf 12214255633) (lf 10537361557) (lf 10537361557)) (lf 136351858458776) (lf 66526426882073) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 12482773050) (lf 30239321546787) (lf 30239321546787)) (lf 3615931174303144902723) (lf 6510338139)) (node (node (lf 84672462880915) (lf 3211577) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 138554572243056) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 59930430971973)) (node (node (lf 3246879176145877778440) (lf 16107044869) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101167217803412) (lf 5839151123) (lf 486447590205374506)) (node (node (lf 4228112411) (lf 15435874321) (lf 4228112411) (lf 4228112411)) (lf 35738222026797) (lf 136904298930389) (lf 1080995317913796782))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 1035927981061849222) (lf 15435874368) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15369609413) (lf 123710025162959)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 12214255623) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 414379549934518292) (lf 62129722662989)) (node (node (lf 35736342749213) (lf 117657945423896) (lf 35736342749213) (lf 35736342749213)) (lf 95509714830349899919622172) (lf 423388948615282714) (lf 141303419347153))) (node (node (node (lf 1302673) (lf 3326229) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325256) (lf 125358687682646) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 127008023044291) (lf 436900847076114464)) (node (node (lf 47832446984211) (lf 1089543) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 6375989319) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 15435874311) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 396364601467912214) (lf 139104396091621)) (node (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 68725718605901) (lf 66527433523256))))) (node (node (node (node (node (lf 286739) (lf 140754200363192) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 16643981352) (lf 3422871587) (lf 3422871587)) (lf 4362592303) (lf 68725987057741)) (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 15637995717) (lf 141302345490653)) (node (node (lf 87421443301523) (lf 1187973) (lf 87421443301523) (lf 87421443301523)) (lf 131953275011216) (lf 16040730831) (lf 66528037642343)) (node (node (lf 2214830107) (lf 16107233392) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 122060287959238) (lf 139104127590605))) (node (node (node (lf 303109) (lf 68726725247036) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 12214337590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 292768064666468384) (lf 139103322218653)) (node (node (lf 1812111379) (lf 3195179) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 1663051) (lf 6913024067)) (node (node (lf 18143619768341) (lf 14362386518) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 15101206733) (lf 16712081641)) (node (node (lf 14832378013) (lf 1187904) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 123709622509781) (lf 61030076833839))) (node (node (node (lf 9739988966106397196292) (lf 141304157634784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 6510338127)) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 5167996997) (lf 468429893160960036)) (node (node (lf 119307280507029) (lf 16912523388) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913945638) (lf 48933972369477) (lf 1941613)) (node (node (lf 10805829783) (lf 16107315312) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 16711950553) (lf 62129722695761))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (lf 56630151012419) (lf 1008928926708973726)) (node (node (lf 6641530511650192507012) (lf 3318163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 14832738501) (lf 495453140528414758)) (node (node (lf 32437673615379) (lf 1105984) (lf 32437673615379) (lf 32437673615379)) (lf 31339772813337) (lf 120960776315076) (lf 68726792429613)) (node (node (lf 53328528777241) (lf 128653061865496) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 14967070923) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 2072811) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 12080119860) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15637995657) (lf 141302345474257)) (node (node (lf 118208171548823) (lf 1089576) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 16040714439) (lf 62129454227497)) (node (node (lf 2214830101) (lf 16912539772) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 122060220711062) (lf 9298240007368015970476))) (node (node (node (lf 1351813) (lf 17249050845) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 123157516910646) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 131956831289446) (lf 11879686315) (lf 11879686315)) (lf 58829174300739) (lf 106993846205060452603936802)) (node (node (lf 48930482233367) (lf 15033475168) (lf 48930482233367) (lf 48930482233367)) (lf 270245118056103956) (lf 8855446076609906966672) (lf 61030211084331)) (node (node (lf 8117414157133615939732) (lf 14362484822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205636634) (lf 15101272279) (lf 7449927727))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 136351925076026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11953940561512599404548) (lf 6376087631)) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 7315529805) (lf 130307766132901)) (node (node (lf 119309428007061) (lf 1187975) (lf 119309428007061) (lf 119309428007061)) (lf 279253416822489110) (lf 51133264076869) (lf 62129722712109)) (node (node (lf 12819095707) (lf 16912621692) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 9150593986187843240088) (lf 4169459615997977296944))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (lf 12027736546106338197510) (lf 1843297)) (node (node (lf 17044108140563) (lf 3342701) (lf 17044108140563) (lf 17044108140563)) (lf 26941189365801) (lf 1695823) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023607) (lf 990910679573102740) (lf 132507057873125)) (node (node (lf 87046200935750735069642768) (lf 12080021544) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135011022429913260) (lf 53332555817045) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 1925307) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 123709890977949)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 125359358771296) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15638143173) (lf 9445746397716005126304)) (node (node (lf 118209782145171) (lf 12214902838) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 62128917192783) (lf 136904835916005)) (node (node (lf 6241361941) (lf 1187880) (lf 6241361941) (lf 6241361941)) (lf 136351858475188) (lf 48934106603545) (lf 7584211051))) (node (node (node (lf 188423) (lf 141304224653533) (lf 188423) (lf 188423)) (node (lf 1026919682161262724) (lf 131953610063926) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5570617411) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3326257) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 136355146301546) (lf 12685025453) (lf 12685025453)) (lf 12175328513094859710530) (lf 59930162520133)) (node (node (lf 48932092846101) (lf 15436128358) (lf 48932092846101) (lf 48932092846101)) (lf 103915996881045) (lf 5704933395) (lf 58830516477995)) (node (node (lf 4228128799) (lf 15033573472) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 14564384921) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 3252619) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 14630469696) (lf 127005875364007) (lf 127005875364007)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 3984911095072614334532) (lf 129757943210148)) (node (node (lf 7969822190145161576596) (lf 1105960) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168998) (lf 414379549934632980) (lf 68726792478797)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 51133398212635) (lf 141303419363565))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 3837174995301750325284) (lf 138552693194836) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 14430101703) (lf 53332555800609)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 7449747535) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 15033491552) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 423386749323591750) (lf 139104127639781)) (node (node (lf 725166411895472272) (lf 14227767336) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 51133398294605) (lf 8121024600)))) (node (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 131953475846196) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260913) (lf 123709890928845)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 136354475212896) (lf 7315234859) (lf 7315234859)) (lf 1044949476048404616) (lf 7181475939)) (node (node (lf 7896026202252887867526) (lf 1089600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339638579237) (lf 123709085573325) (lf 16712016103)) (node (node (lf 12684861595) (lf 12215001142) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 66526963769429) (lf 7584211023))) (node (node (node (lf 1237127) (lf 141304224751841) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 59930430971941)) (node (node (lf 3246879176145877762056) (lf 16107217008) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103366241058964) (lf 6107586627) (lf 495454789460115498)) (node (node (lf 6375596059) (lf 15436226662) (lf 6375596059) (lf 6375596059)) (lf 35738222026781) (lf 123709622493337) (lf 1080995317913600174))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 15704342592) (lf 26940786663461) (lf 26940786663461)) (lf 15369674949) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 15906480331) (lf 1892455)) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 121510599237829) (lf 62129722662957)) (node (node (lf 35736342749209) (lf 119856968712216) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 423388948615217178) (lf 141303419314353))) (node (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750308872) (lf 126458199326806) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 127008023109831) (lf 436900846807679008)) (node (node (lf 47832447049751) (lf 1106053) (lf 47832447049751) (lf 47832447049751)) (lf 91880723694654925561987088) (lf 4058707078566841499718) (lf 1908841)) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 423386749323493398) (lf 132507057823949)) (node (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 68725718605853) (lf 66527433523256))))))
set_option maxRecDepth 524288 in
private def p2472486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235647a88d487e3110426d846287df0fc403183ee97d7083c1aa833c97d31a7434f8ab10f622ada5f3c7b504a61bd25e6c47f17992f960bb85ea97c7007423e86f30df21ed412c4be189ce118a5efc7b50fd12f7636c893297b7204431e8a9297b3172434c4bd788f21bca5eac5ad0b152f4e1bd87fa97a31fac16e87e0979f197423b858c979b1ecc3794bcb8e8e1b525e4c63b0cf52f1e23286fc978b117c2b74bc384760d1a5e0c9390ea224c25d6c1590ad612242c54bab84761bd25cec393100d2e561b088089727180c41047dd92821f741b08883020a24245c8c5cd10152e3e2e68808970f1b5441b85668fbb250408289090b9a1f7448a8b8f101603b45c3835a8fbb1f745e048838dfe1c9438f8882971f041448487dd1222009c012839116b72d6c48a4b858b9a20323eec10512120e4c07685cd101624343ee871f17262e1448a4b8d893215ba5bfc39310112df61c9880a96f716ec2b4441f87021fea082c41f128204141c4890c820b107c082894096f321fc47a888c96e30f041d74b6788f6128a5a5c7070ffd2d16014802516cd041608287fa883f2eb420f48f9878e0eba441c93516a224c220fc10501da107c07c8883175623e448e49019692246247ccb8303d62de44964883922a220c496883f123a25145bf891116560e3c11d8b7c91072e0c0f5891c8fbb1bfc0138023165608ec5bd441f975a24942da8bab123a24942da8925020a03b420f89210fba2e744964857871e202a3eec025004607ac09f441f924a04140768b1d0b1600a40138025004611ec49a813f03d624b441f88430d0e251449e856708be24c434e875b0d9104160978b71020907063bf806882631c2c3fc4105820a250449280ed0b4624840988b2d08f62e3a082c91d026204142c88baa820b1f7448a8925026204bc076800111f22d140e081051106215c43883f716da244448088f9080e0ffc03d891909de2d2c11d890d004e00940118275083e0cc25a2cb91122224345ca8935168a2e325dfc1d705ca10725cacb911222009c0128023177e24b42d08b4712420c2c596847712322d2c19883d1128a20f411d827b0e1224f25c8cb2b071e16444058b878dfe08ec5c847dd924a1f740988b870b222e523eec925026204bc07684050fba2f065ae8910971b24b441f8b7f12891f7648687dd126a2d145df892c8fbb049447d89030042012c4868591048a2e345df892d10921684490872710162e44382893108be15ac25283350fba1b725dfc843127a2ef617e842897771d1c4114bb98efa2ede22f86d4976b1e0c3c281a300d12e663c18b98975b2eb448e4bb38f322ec634e86e4975f1a743744bad870624325bcc5bd16f224825d4c69d0f321c043734b7181f224540768027004a16442ce859b026225044968bab107e2ea448e894507ee2db45b84bab804e008c40286ff0e4e243448e893d05fa09fa5d4c843123a24f421482fd12192e9e23d86f2974b0b940474ba38be619ea5d0c71b10092e7e1c78808973b2cbc4948b9b8cae16225ccc78500d12e5e3938804972b20145c9c6ff1723009c0118b7a971f24d43fc870b12192d162d08b448ddb1e8c3764b8d907e20f4496893d0b422484596846508f624d43cc83470fde1bb25c5c45b0acd2e261888346970f08ec5938b86915f22bc442c8f511092e1e49a824512192e16122893497070094011813e910f23dc4434b81866e1b6a5b8cb7112212dfe013802516e12df6013802316f224842de880b0dfe2dee13d890c96f300a40128b6e96ef20fc1c78b758b8e20225b9c46100d12dc61e8833096df14c42ac4b6d871e0d625b5c3c110492da63c4806896cf180c2ae4b6588fa163a5b1c5ab10152d862d58808965f00a40128b2e96bf16d44024b5d804e00945adc30906592d662d88b2896af16d44054b558d4a2d4e3d186e496a31a7401480270d8d2d3e1ff8422969b01ec1278871114723cc4514b4b86be240c47d8417082a023a5a4c30b168f009c012832c968b24845a1c47b16592d062328b2c967f117c2524b3d8e2e201259dc5c110092ce637c8b3788ca15da59ac47b0df12cce35287f2966311943724b2f8a661562596c5a90b152cae1c7835a9653210c4024b2788f61c7c37c4b25911622ae47888aa96470c2c1e3832896431a743624b1f8a661fca58ec5ab0b112c6e184832b084a049c1a44b19858a0a3258bc6d90dae13a43c080689623143c5884b158d3e1d2439d4b138d3e1d4439c4b1185d2023a587c0ff01fa091c1248aeb95d6002a586c0bf0aad2c2e05f832c961303e41a44b07848a0d1a582c5910b0e2b0257bc00b044a2bda581c5b70b152c06437885380aa214c4314aff8f2a1b9a57ec84f018a2bee426800a95f3002c57bc055109a23d44304af591ea2132579c70d0d892bc63ad8aef87a2208a576c47b0b0d2bae03d885111ee21ba574c86f00f52b9e088858a95cb1c1c3fc4ae38e1a1fe2570cac10ff52b7e071856a95bb0dbc3fd4adb8e0e1fda56cca1b0e0e287a56bc37b144d2b565678a2715a70e144f84ad194de1c1c5394acf86e60dbc4fa4acd88be159a565cac9144e0dec5054ac986d20dbc5074ac7958a2aa4558870115752b165628aa30e0e2a9a562c7030e1a2aba561ca7d0b322a5a560cac11586299c2cc8a6a9587167c2ca8a7a958329d45428593153d) (q (ReplayFast.packedGroup 6 0x169462e4cc1872e038c1cd4cbf888e15aa65ec22316411a0e02d80570d0617943174cbb84461b1a65cc5b916fd32de2cf87f6996b028404f87e9106e1f92659c0a1013e20f438d87e8996320f4657c72716bd32b63a386c2995711ec4df4ca98142026c653c47b0e3e16d42514ca38b3e2b6a64bc5a1190b07ac33d4c7b81960cb2638c2450dcd1a0e63d89ab0bda1a0c3438657136614cc64b89cb1012201464c89bf1946266c3928c71137e26ec34e86ff190a267c652c3090fe532163cc80a101360e444c980cb0ab632143724ca3973e267c4cb8ca30e4a26ea651c2450dfe1a7463887990dcd326638f8804992f32644cd8c97134d32863858996993b168c6014c9798f6195c4d989ab0a661a0c2f6837b192d326663d8657136626ac34185ed0a6632644cf8c9f192f327464b4c9f86de269a64ec0a1013a026c3fc86ff094612942c2844702aa02fc2ad4c99813a026c4d38c991936264c088815a9937168c62e4c9986c20e3464bc7fb0b46264a64ac057120e044408b80e898f7020403e866b0d0631ea649c38f13353246050809b0102253c02d89070902118c24f4c7f813a026c1b0838702b6264a63dc9ab135e31fc4e58c7b0bda32444c989af0b2a317a648c595013a026c0aa80bf18c931fe040807d18fe1a1c3354c7f98fe2022644c3b9104931fe63d89af135618e42f6809d0136015c4838c7f0d0e3224648899302aa03ac00d88050142026c040894f00b6241c39284630e3e120424e4c919912266c647c59718093236111833099171c7c4df4c898a622e7c1c9899f1326320e07c8c82990f0bf413e4c85888e3206232849c98ff020403e866a98f7020403e866b01da26ac4d785310c7231ec63f89ca98f726ac31c868718f603b44d785311902264c641c5970af532064cd809d0136015c4838c8102120e44075815c990303b404e809b00fa253c4cf8123061202dc0ae8361186a269a63dc09d013601f44a78c7b1902272c5cf812107260572640c0ed18f226ba63fc5950af531f604e809b00fa253c08e8123071a057263dc0ed135e01f44a780b702462e7c4e58c798b2a31de298857a98eb03e42bd4c7385fa1f32638c727138d31be298855497fb030c4e1869f18e22ff43938c6e98e31bfc5fec5c7136e17044d585910c8614c4050809b17f9316e34f8c5a98df271c62dc7490d8915862b089930b9a272c2c88c590fed30be24f8827888e15622b0c0c3104e15844e78c5b1396171c4db8c2f104131b6321867898cb14c42ab4c2f8c0630ba630c1e10cfd158605f882718c215844088c65136531ae12a86fc98d3095437c4c659386164406189b718ca26ac34f86c518b2319e2e089ca8ac3158440889b28ac3028404e808100fa174463385610b4e19b434b4c678ba202fc2c880a1013a020403e89ab0a6616bc33686970bda155a630c9c3104e02fc061869f102226cc63089b7107e21044e58af3138d318634f859118c2271c63289ab0b822bcc4e54c658a66318e2f78556904f16444e187510e92273c4e3882718c320f44e58c5f934e31761c387fa904f1d1c4e18749138e028404f808100fe209a62dc9c30d3e1b1462cc711132d315e29886030aad31561848c2a98a70c441a44c4b84be1f32621c38f067130f637f87f698730d843fd48618e221fda2e7c34704be108a061c0c3139616444cb87111896173a427c53b15f5173e2e780c31396265c38882231336085c2c88861109d30ce07c8bfb87f20d22430c0e30679173e06189cb1886265c38882231336086c11089c30b2226ac62085cf136e1724427cc391325209e5fd87e70e3a1f0a2e7c69f135614c42b882170b2219bc2e7884f0aaa155c36080bf067a0cfc61983b9104e273a427c69f0a6216444a589030122180c30289cf00aa2184427884d186630f419c844907ca002c4d18c5186321fca619c14f071a0cfc619899e989f2e4c4db4c4d908220ea621cc43135d312e1b087fc989307ac1ff8424988f09143744c43988616dc4c94c458a6a14dc57c4c43932e030c4e587110b2230e2620c69f0ea6112c3614c3987121ffa061c9970446266c10b80c3187231042da89ae9883164461e8c2e987f1c6c41e8806987b14c42ac8c3b817e0cf261cc38f133e17042da89ab135e14c461c4bfb8142027c3a3874917f530e64e1869f0b22156405f833f077230c44d183e5139e30de3a888228187265c111899b0436088410b89c30d3e16444a589030122015c48385b5135e17042e385cd135626dc4c9844b089214c406185570c0a0154430884f109a002c05180e9067a0e3c4cf83150fe5030e4a589030122030c0648af8986b10141a44c3387ca268c618c3110fe530be2e089aa985b119424f4c2b880a0d1a614c5910ff5309e34f87490e1a1b0a428c8f710a130960f5842a96032c0403d4c2388ca15f2610c7910fc9307e2dd89aa983b0c241a44c1b83c6100c2144c19818e0caa5b7c0cb16dd305e3d189c2982b1e8c3734c1387761092608c23b0dcd303e1bd8c0d8616302e1dd8328981314c43218576980f218402a4c058a62300e0658556980316443fb4bff8712265a5fec5770ab21194223849e95f7213c57d4bfb8fd6271a5fcc3d110492fde3e187e697eb032c1954bf3850e0a2c2ee85db02ca05b425984ab15f12fc60888b0297df1a7c5f6c7510d85) (ReplayFast.packedGroup 6 0x322c02b805b0bda337c4e788051a46210c4db8637134e190c5fc899b19aa264c69cc59b1909348e4e18cb519be273c4e3874b1a1b17b44104cdf991618bc050809b0c2a186c4db89ab0a62164c3218d32992b016c64a4cb580b6343464ac0570b8e170431b4b37966e1bca645c62f1022325464589cb135e015c02d85ab0b6218da64ac5ed0c5e273c64a899b1032337a64ac62f196a18444db8c8b1396325466a8993133e348c2058d379032268a691c9cf133e269c0f5836d1032268c1e08424996b1a0c64589cb139e028404e805700b617b46918636992b26bc64589cb0c5e1a0c2f68cb50c2216c42c48c95134e273c02c805717f2266c1c7833b10320fca65ac9af1916272c02b805b0bda32d431b4ccf8e42202a65ac9cf0b56269c65a8cbb9012202c3938848996b0e3c6674c9f8d3a1c1465d4c8b935e1a0c02b805b1a1a322c69b87f7193e18dc65a89bf19b316a45764c9f8d06028404e8c9f0c5e18444d586830d1a16244d3811119b134de31786830b22162408889930b4a168c695c9b70c2226aa64fc5af0d31322e4cf8c9f1a561a0c64587fa9a57267c64f8ca09a2f1a943d18c70994326fc65087f89a1b20443174cd99936264a661cc9b134d32d638189bb0b523432645c59115d931f64c98111133d319e205834897ef1e544e1462f8d06028404e809b00ae016c6338cb513762fdc4d5862f0c6a1a644208d17138e272c4d3870d19b226bc64d87f913260d841b78c7f02ba32544cf4bf7996a26ec633868318fa18844db8bf71396330c4e3870d1a5626fc34e8799191534d623285869a572bb469589ae9987319c3418cc31a6a2bb44d74d3599861c745fb89cb18fa18844db8599136618ec29c8c670142026c699c577199311942514cc398ce33246618d318142026c4a7808109461294229848099872fdc4e589bf196a26ec3818cc3134d34ae2cc87f699932fdc4e58cc9134d330e66187f899171b943fb84650b32161c4d747718142027c3c987a30fce1dc44e14bf79a5631f431089b7196a26ec63389b30d0617b431e8813101e20cc40289a313861bfc5fb89c719161e5c3a4869f129602444818bb30e7611945f985870a7226ba5fbc0a1013e01fc0408ba117ed34be29c8d2d8d3a1fca695c82f18f934963808bb299e71c7c4054c7d996a26ec63386830142027402b805b0bda273c31986991a4a31f46794d27932633544cd4c7d9086269c4e5837b198631f2692c6830142319c04e805700b618cc34c8cb50bda34944e58d270dfe273c65a89bb0bda2b8c38189c7137e2084694c0a1013e1d1c3a887e50f62270a692c9cf1a4a26ea693c6830142319c04e805700b618cc34c89cf196a26ec2f687f9139634964218cf29a471a6442189a7138e34865b589a319ce205c4e14d1f8e2e1bd265acc67196a016c02b86350d06028404e86330d32344c39287231089346e3928d129a2b1e644e34d0d8dfe344a65acd0d1a2a271c3918cb49a2b34544e58c671a3618844d589a719b226bc6558c469a3b0e143fc4cab8142026c37f87071956128a66cc59519b21fda68dcc6700ae016c3178d130dfe346c38c89be9a371e64050809b08be127423286e50d4a346640789c29a2b1c9468a4d17907e1a6268acc6700ae016c402883f0c5e344e22f80a101361292686cd0d101e01fc04087be9a231c6436a4d0f8e322eda63ecc7d1335343663386830142027402b805b0efa34243178d0b8e462eda684c8410d31341e3be80a1013e20f439087ea99f7111c2aa4c6798ce33ec2e389ca9a0b0eec185832a9a071a7c3624d018fde0d1a67fc349161e0d1a438c87100f533ee2c88cfb0ff533f638a86d499f7319c67ccbff0b92264a67bcbff1325319e4d9805700b618bc633855f0b5226dc31e8591135e14e4050809b0aee119461e849e99eb102c6294ce78e962082672c0bf0655335604e809b0726171466b4cd18a7231d263ec36f070e31fc4cf89930212038c63e4cc98dfe311e3fc8b3f870a265a57ac00b15ea2232341cb3f0d06020403e866b0c2219b259fc68319aa2cfc6738b6113952cfe66a8cd11992273c34185ed06c2311c4e585a919ca271c5718b3f137533966728cef8dfe1fe2672c0a1013e339259fc0a101361fe437f8b3e988f267c2d588050dfe33bc2c58465188e26ec3908717138e26fc4cb8799048a1baa623c6ff10421d6c4e3871b132e26fc34e8c4699df16ac4028361133e03b467789bb0e4e33ce4e38cf18eb62082677c6ff0e421c5c4e389bf132e1e64122834b19db1fbc3734cd5810201f466a4ce799a2267c3418ce70ff61fe42c88ceb932e33a6050809b0dfe1c44252845f1375339e04e809b06c20da41ba899b132616b466bc0e302b933463418cd11396335c670ccc3134d335e66b89c71992273c66889cb0bda028404f87f90dfe3384672c7eb19c71d1c4104ce199a23324343884699af33244e785ed19ad337e4d18cdd878e209266dc7130ff13366389899699af2094410874b1386269c40b83c113453346341808100fa16ac668880919ab1a1c669c5e50cd1334666489cf0bda0e3c4d38ccf97f2266a666c09d01360444665c39102b53326341808100fa186c3108668998f1e5435286e4998b0c241944cbf817e32fa661c09d01360d841b78387133e264c08885ad02b52f560888bd498bb))) (q (ReplayFast.packedGroup 6 0x250c4e580689b8f2a5c2d289e29b832a5c2f98a8a9b7f36fc53d859d13c1255e4ab8dc1104137162b581ab0acd370e08b83589b83208c1e38a170be628526dfc5990b4a27724c3c019130d36f654f8a850b3627aa6ddca17142616645104db98086010437e495f8422257a6afc9d30722282a5d6c2231645263e3808a00931728c41c889e2930f03744c1c33d06760aec11a495792ae20824bfc5c119e525ee185837712ef088c19449738b86202c0888d5f175925be1fc836b084525ae2e089678e4a202a4b1c1eb070610aa4afc2b10465256e18883f906d62c1a4abca450be6290a4a9c2211641007e49f801e929b249c4af492b9246256a48dc91f12ad241e48b895291ff251c4a648fb925e23ea47bc94311ed23d649d88f491e7244c47948f1921623c2475c93711d523a649988e891cf243c47348d79236235a462c92b1189023e483808e917f241445f403d805600f2019c8fd006522ee01088ba809700ac02540478126011a024c0930091011e01a8046809300d4024408f91fe023a00bc017011d005600a808e8027004c047401f930e007a4afc96f003d256e4b5801e92af259c00f495392be007a4a6c98f003d23ee4bb801e91ef262c00f48f59306007a479c95b003d23c64a9801e91d725fc00f48e992f6007a473c957003d235e4b1801e918b25cc00f48bf929a007a042c085003d020e041801e8087010c00f40418082007a01ec03d003d00ce019801e917723ec00f4087810e007a01fc03f003d015646280548017231400548b7918a22da44ec8c5113921f6462887c912b239c44a487b91ce21ea03dc8f100f5216e478885a90b323c442c48b391e222ca42ac8f310a922e647988be913323cc44c487791e621da42fc8f310bd229e47b88d6914b23dc45346af91ea1aba433c8f510cd227e47a88a490ff23d444f487391ea21fa357c8e90d5d21ae47586ae863722ec18d486791720c6a03dc87300f50156435805490cb219402a485b90ce0152005c85b0015216642c800a90ab21540054db78e0e2c6e3858a0486cf0d9c58d4be3802e2f8a587c037161d2b865708a9e909b009c4264d318b8234c2376c6a50dd935960218d649b6b1c6420d4cbd8e0a32f25aec36916b92f4e2cc8bd2820700dc0814301812e0c020f6c09503d907be04a81ee81a3009406842ff812e0bfa113c027044d08a60138228820300dc080424d80720932125c0390495093e01c824e88db00ec2364471807611c2237c03b08dd113e014844e889b00a4226451b8132146a023c023008d147604c851c8093008c02440cf804a033a6d9c72516ad33362dc8ccc97c300c45f0448180861202297c0a10a5d039e01680e681d300b407440eb805a03aa182c09f06090c1e04f830683ef02740fb41fb813a07ea025c03d00952c6614d8b189623010c588411b807e046a08ec03f0239048601f8120823f00fc08f425980820962091c03f024508e6017823883f302740fc425d8082097212dc04104b5118e0188462846b00bc11a4237805e08da119c02f0465350626d8d4087e300c41f84c23869a0d2411d87f118461bea426c69d0d4e1aa40058229109a23d444b4db183d60de42124daf8b321fea5e1cbc30df136b61b38b089b5711ec2d7849a9b5316bc2c34da78476119437c4da58b4a107a6cdc64b14d121be2ce87fa90c7367c3d4807b10de23dc4318d9b0eb21d5c02a4da38b4a1fea6d0c53914cd1dd63b9877500d121b6436807a9b3f18246cec3d91049366e411882107b20f5c30380549b33031c1ec832a9b2f065c195486980aa239c4344d958c96364e29c85769b2317cc5344d8f94d229c42f98ce690a321440054d8d86c21fe2465c8f311950b2616482c7068d362e3f88c749193237c47b88c89b131e643e64d878e9229c26c2c5151991360e2f988209b0317b433d4d7f81f2276a6bec74b104535ee00c80bb076e205c14a4d798772208a6bbc2470d521b9a6bac4550da935ce2328515093935c63ad88228f1b14e4534478188ba1b520e0c78103811e2e3c580670f19233e47a88ce9adf1c3c6394d6d8622102c1d74d6b84aa0d7a20dc4790df1106620d8089083135a63f786e49acf27f454e8a45169f0bf45a74d65882e2c426b1c3b7102e0b8c14a4d618c5618a403446258c4a189c03446418c8219fc27985769abf0e440888d5f02b6123c2c54d5f834607e40e585889abb075c20e4d5b8b2631ba6acc7030ff1355e19e8339035203a26aaca4b0782297a6a9c0310db135461888d4f87f20d1a5d2c0411749353601680310ad5352e39086dc9a930adc1f64d4786160c245124d458b5615a26a1c69d0d3e2ab2436c8f510d9350622084be9a7f17045494cdf805a00c42b64cb586160ca24a7ccb5191618bc4a7861b0c2a26dc2f689ab0a62164c321857719f632025d9c12718c9253e4a785c11766271c6458cdf129e15c4698c7271a6134ee3a88820992b0bf43ea4bb39916337c4df89cf129e32542b88d3b1a3626ec34e875b1766320469ec4470d852ece66f89bf1916253c64a8571176634ee37f8d309903028404d8c809a471c04361494f939e1a0c050809d00ae016c31b894f0b8e1a624a7cc8b19be15c4050809b129e02042f6868d1086271c6918cf11375348e39284a5094611542404d1b8b82346a66fccdf102a18ba66fc71f196a) (q (ReplayFast.packedGroup 6 0x2a1c71b8a088dc31b844f78a211b7637266e48a1f0e261fda6e4cc3d17711b863708a8513f20dfc3fc86ff0e26117c6fa8a828dc3380c72687ed1b9227f450385990aee107c3fb846513a21bfc370880f14021bcc37c82e717721efc283845f0b86126a6e4ce031c9a372454f8e5186fe1fe466d86ff17722a726e4ce371b91385e44f8afb0d560a3a6e4c9cb12861fb471286a50d561ab45588e170b2236f422f87190db21b543c382bd1b923584727c0e10add385e558830b0aee15ec0768e510e32119455886f90476385c6348a3906ca0d1a70bc46515621be437982e7101e26244a08bb90f7e13bc2858e4f11ee028c70b4e5188ca203c4e4898912820fdc207840b081a28e46b587190df21bcc12b8bb90f7e13bc285887110aa028c47b8e4f88b21112726c30b1c9a38ec4fd4e4d86161fcc29c8a89152638de2cc8e0986fe1fea6fac77d0da910ce1cf84331c1227fc54b8a19061637d45548a5b07fe0ddc1dd8db1196a108c4f1825f0b8a0d1c4c588089beb37d44ff4e09873e10cc7048e3714462afc6fa8a089c6f38dc54289f91bea284a71bce3713de28846dd88609c6f38dc71e89fb1bea2a4a721c40f081a2c0271ec30b1c7714e43f94e378d3e38e434f8df51c4b203c55b4df586fe37d2704ce031c1227e47128a129c1338244fd8a1512f6295a704c5391c12164471b8a23061632646968ab29c6f164429c8e37142e166c4e98c9914361a747238c31141538de2c88539061638f4185897b0fe638ce34e8c9914b93886404839113b1382629c8e211c66382471aca231c6a2822704c5391c1227bc48889591332390c3f98577062e0c6471b885511b238ec2ed86790bba13e4262816510ca12dc7098a0e9c7724444ac8e3710aa26642fa85f110ca283c7098e409c6f11a47168a1a9c2708841de82f7050e384a704c53906161fcc71d82230d461a8429c87f5073e25ec71b85f50be215dc2bd8e2b00761f7470484191c972764724c5c51c8f0e444044e338a7238cc4f7891112b226645118e431c8e1fcc2bd831101da282c1ac83611abe283c07b81eb0cfe19042128429077a0bc4436867b099a06646034e4787fe283a722c71b1435390e34f8e41901e287271fc16d15f138ce29c830b1c66282471ec7f31c771a7c71cc80f140538de35186a10d3a14e42bb857b0bba176c3ee816d1c3138ce18585390fe638cc71ac97b14c938261be80f31c1232d2719c69f12f638ba718c85111020402717c80f14bd38b62e08c989c57026404a867e9c432a847108a169c531a7c3f94e278b822022708c5dd1c22176a4d9c9b3002e004c00a88c49c3715dc707ce0f0cf13856227800b1199383e21c84f30aae155406284cb1c1d1ad618587f288671ad47018433148a28fc48c8961148e28345218a410bde14cc2c9855518ca17742ed8449019a0314708c5770af638440dd87f302de0c3442a88889c271d5415644339c0610cc50889ef142e286448889591332285450985ef0a66164c2aa85dd0bb6112c224816502da15dc27c8e110fe60c5c42a8e1911b2219438284b70eaa254a708c69d0d463862219c30b086629b45338a7714d214e43f9869f0d77203c53844338616380c35d893112f22a5c53e8a8b0bde14e42c987f30aaa31942ed8433018a131c2bb84f91c1f113c46388cf15f61aa423746bb861638442998e1513fa2654486895513f217bc2c987f30aaa1a7435d8a011c26383a70ace151c3638964bd8a549c37164c4bd8a589c2b14cc7018e151c36388e5508e2186161fcc34f8e1f901e2a6a709c3611c252de60da816502da07b45bc81009c3b07b442d88929c3717bc299830b0fe62cbc63285db0d3a1a8435180c50aee386601d84f91c2f11bc00588d29c2b088c2998a7b12da26b4492830b0fe6383c34e836114fe384e38f88069c232a244fd8a791c220d841be8b8f13bd384629882230b2626c44b889291c1f0c2c3f9832d196a1a8435180cd018a0f0c57d8c071c1b180422585549c1712dc42a88d88d6b380c35a4e0987862be235acac10d6a29d44a08a9f140e26245548a93149e28842f78533061625ec3f985570d421a8c2ee867b014e06240658afb02d622340f646b58d6a291451f89f31c12291a443c88715d11ad63fd8e0b13fa27fc4fb89ef13f227ec18585390bde1fcc2aa86b50fed382e1bf8a11142e2864704c711196d229e57488a7096d381e3fd8e059c0a0e141bd89ee9c0b27d41bf8a0e92f70eec4bd4e039c022a243258a7a9c0318f43218a7897b72f6c54f4dff953e17cc5494dfd8a0a14342514dfb87f237e61e084229bef27d43878a609beb1fec3fc8ac30e2237ce4fe859913f137c628c8517160130964fe89f5184a27426f7c0f90afd0dd61ba89f1071227521bac37506e627426f6ca350ea228c26f5c2e305ce0852129c2530df937a639186d49bcf1c743794de580c201743198cde9bc7010c01f858a9bc307ac33e4c158d4a30526efca9b0be62a3a6eec3ff0816289a6edca031536279c52f81eb070610922b0c561137537666a18bec9baf1a7c3614dcd9b9a2ad43a88aa69aa700bc6a94dd5811219aa333c02f005a0cf2332c667011619926e9c087010619aa6dfc1d5023936f66df8dbc9ba31c3c3898aa89b9f373c4f8836d13a1373e1c1836b13a937363a5875b1549372e2cd867a9b93) (ReplayFast.packedGroup 6 0x2b2c4e881db0b6e04440ab4b3193f627dc2f78533166227d25a9c5a118052cc631e8955121a0c2c2b883ff07761fcc1d783ad0bb636c40b6816b041a10ec4e888510b722204404810306c20e441a489f0914310cc59888a1154227f454b8a1716a63a2454f4b538b5620247438e1f0dfe0d842d5830b13fa088c34f8e7e91432cc421988a11432288c50a8b531c8130963888d1c96a727bc34f8c2514421c443fc87f715960e242c889d30222162c5a1846516a6286a709ce6d0fe6319e2a08854984b16ac4048e8718ce30945074c679d0e1bfc62d8caf143d309631e8e1307fe1bfc1b08c250622357c0f5842905fa097c50f8c151c89309610d83610d3e26644ac89110fe639b42a08855184a108c212825f03d60d1c6af4c258d3e0efc43287530be212ac39e83a90bbd22865988433114230946338e811d130dfc7424e83865a02fc2b48e7f0bda1fb42ee4c6798ce3a065558e4d901e2a92633cc670dfe1c143878e871d01319e6338e4d157e3a0c5594e4d9c4a3934741c5ab1931319e4bd8a651c4a1a74111830b0b563a0c4044c25914238e45044b61851e22ac43c48a1966210cc5b089ff13f6228437f8e87140e1c0c73c8a0091433a2450385ab1012228464c8a0091430d842d5869f12aa243418587a31666150429f8e7f182a1b9410e846510a2162c45080ed18ce0d844f8824b07220b1c4fa83bb18493a2634f8e8914023a2c3fb85a513a204445a14e8b95961fe2744c7a30fee16442d289d10dca1fe42328ae715952d865988b6108653a0e1b08e7e96c33a0c5b086ff1d0e2aa46e887051d013a1e2d588049d032aec7408ab09c3726f44be8b0096c33a0c70d897b1d0e0d845b08a629d0f088c34f830b1cfe16ac5314e1b955216ac40288090e4e1c7c5538aa31cca262c70d8a5a9d0b1c443fc4e839cd21bfc388870b1cf22a8a740c71d1cf139fe3638cbf065939f636b8bb914b139ee2d68e7782221622736c6ab0a7e1fca728c243047e2baa6edc3bb06552ee610b8c0e9663376c5988aa113fa2a7c7288a169663376c2198b311446282455f837f177204c45594dc98ede342a5dcc7190ff21c4c55e8cd916862f3473b4b31966227bc510880f143a2ee450d870b0f461a943fb85a513a61b943fc846517aa2b2a5dcc719177216442d289d30287117c5a1847b0ad6050c2504bb99b9227ba598ce6d16622ee44e5894308be16a473d4bb9977216446a6845f1a2639ee2b38d610f121b525dcc7f70e161c1c5dc8a04966339b437f8e7b0b222cc44e58a071cca389451c87a30d4a1b9423285870b16075408886690096141422f849c9663164437f87f90b4a1c8c565837f13a2281440781110f32280c2c586a5166139ee37f87f7140e39947128a390f461a94372846508be16a45968dc50ad6045c08880e69cd70eec5588a011cd60dec73acc0f04de108a736ce6d1cea39e42c88d4d06162ac450089bf06fe117c2b3856b1ac202fc3c4832d042e1b7273ace6d1cea39e666c8b43174e144473bc1d50cd139d65588e09140139ce36c86d51ce30af41194e6f85fa108a736c6ff0e3239ae5588a011cd30dfc3fc4e6782220d62729c3c31c63087c1944ddb9bb610ca70dc3bb1c1f0bf44b14ddb8b56396a5bcc2fd0fa51b8646a8c068b9f0ee441d44339c0610cc35886e10b9e29dc54a8aa1144626344a28a870bde0c2c3eec5930a62386c3f945cf8b9e2b043ee8a8513f2382450947dd8b9e2b0470187dd142227bc50b8a21142a14c42f7857b0ff6177433d838906e60e145bc47dd9c06173c5608ddb0fba27f454f837f15c1376e4fd8e0915251f7618586b10a721fcc2bb803b1bb61fec1bf89f7121a1f726edc03b14ea25043eec5ef1c1d173e70185cf14ce27e449289ad12da29e45098a7b0a660c2c2f78725101e2a0440285910fe6155c2aa86ab0d5a2fcc2ed85dd0cf6033406580c5088e216457d84ab0e6205ac36c8893180e085c0f683c305ee0ab22e7c6b11c061c9440785cf143a284450b8a150a62164c2f785570aaa15dc2bd85db0bba19ec052842f09560594093844f019e21f446645cf901e0c2c2e7859119321f74298859315362ccc54c47dd94d229bc53885391665173e185880f1c06173c29c87dd14d625d449689b515362ccc54c880706c21fcc2bb857b0d561ab423286f90476376c4f080cb01e631941958afb0bf617dc1e18c069bb70d841c88d539cc228ba2e7c30b14d227ec298880706c2173c4ef80cb0ab20cb4631c447042e1b622e7c36106160e445168a571bba0eec2e78cb48fbb0c2c40785390fba2ccc4028a5f0b9a0ffc1dd8dda8fbb1ac47018e67193217343588e67100e0d8429c830b0fea15dc2bd803b08ca1f7471b86f905ce1fcc21c8d5304b20d0c63183ff0776109465a832b1b62078c10180a51c61318e4ec8c6314a5354e173803b1aa600740fe820f1ca61b5c42887770efa23443df84ef08dd399e29c89350aee00ec1858a6f0bde399a631c0cb18c5399e70787f28dc310cc59d86e09ccb102c1b28e63848a2e22730cddd17112cee3928b3a9cbf164472d4e5d85fa0ddc2114e5b8e4a201272cc3bb06560ebc6d88425030e029c0d9817101a221dc4444e5793a231d44f84e5590ea0342729c0a301fa03cc020825513a939364078aac9c6f1c5c37946e188661b845508a23157e)))) (q (q (ReplayFast.packedGroup 6 0x2a6454e89e11d9e2f341d58ba7021e042c5f187b5002a00fa77dc5b91ced3bde1858eaf065603140b84ec1855a102c1ff8ef70b9e27f477d837d1d8228ba77ec6530af53b0676089e09df70c2c1e38efb17ea278277dc9fd1da62eb454b4ef98ca615da77bcef70b9e27f277bc40b0a86173c5178a9f06fe1fec3fc8ae10b461c2c4f083ab15313bd614783b28b9f180c66e42ad855a173c779c81114453bc650f879914353bbe50e8797143d3bb607683489dd707ac2124ee98476347a773c71d174d3b963218c768b9f0ab42e7881115413b6654c87a3153522ae54e87971535173e15685cf1db222ac4f68a651dc70ffc76a4ee19d322d4c29a853710a13b7e2988c749dbb084c1494edb90aa06ec444817091572824455837f157e0d845c748ab9412174474a8abf14ca0ffc26b88aa9db320441564ed790be08fc023827a9dab0eec6d84ed38b9a396a768c5b91c8d3b3676682550b1e19847554ecf8b6e11ec2c54ecd84aa11fc75542d38126025c13f42cb85960b4c13b4ecb8a6e03142ab4ec9822216dc2c44ec7933e264c66689ae9d8b164c6324ec38b6a3262760c5cd1c413afe3cc8a5c964b05c4592828e9d7b2a9c3cb8aa49d77164c298857700761f7275cca5f0f2e298275bc69f1501385e300854b180e385c3f94eb58b9a3262759c5b5094922ae757830b168e0ffc1dd897b1b62108c65a832b075e0eb417e82f105ee097c10c80c502e22e24444888b11560a3c459885512ba25444bc898507221c8440348b38a6a1aac3f944d78776078c21244a99d5e0c2c1ff83bb1d52108c1d783ad196a0cac03c80a7040205c4444888b11322154459885b04521124180860109521d7428c84d69d6314c43f94eaf86160f14756c0cd06553aa618583ff07760ebc1d6832b0846029c0b882c5110d173e15685cf10223aa2755c01700260102754ca770287282455f837f028539c636c86d5041e39c2753c76f1d413a963bd86da9d47117c2b64ea18e2a1b5a0a1c7f90ff61bfc388870b0b2216642d28aab15662a1c0a189ec9d3f1d7428c87ca9cb307b433e4e1f844632d2705c2230d95209e19587fb017e16442b445cf855a17444088a771412209c1b283770b9d228655e87991565209e53286bb86160ffc72c45cf86fa28ec4f685c51c4110ce1ff83bb06160cac1d784231b621094053818705e2034443b8870855b10cc45085cf142227bc50b82ad1442167c65b87fb0e162b2c1c48a1b13a60eae23d8bf0855b285c50882ad0b222e541d542ad9422285c50a82ad1d2228621d5c5910b4220144048d5f0e3e0c4450d8a0f074f091461542ad8c7a26644ac89110d760c6418b85ef0a6615542ee85db0cf2112422583ab02ca0e9c2788afb11ba301c28e82210ebe0be415646bb8c7a256448885ef0a661fcc2aa86a10d461a7c2ee85db0cf2112c0b684f11c15173e45084330d762a844138a9f14d627f45448e89152e0dfc29985cf1c3e18e475085570b22168c74f89e09d4318e453589fd1d122a5c1bf80cb13c21fec2c88e9f93fa1fe437f870b0e262a6454e847b174e1df43da86f90b1a1b5c107811104b1387e5358a8913fa3a2454b85cf06fe14cc1858e1f065a085c67786d9088e156a70fca6b13fa3a2454b85cf14d603140668a890a6626d4496897506161fcc2ee85db02d60bbc70f45cf93fa0c2c2f6837f0ff21fec3898551153a0cac3be85ce9c471ec4379482791421aec5358a890a6627f42198e23104d3a6e2dc880510121c5c1c88a991cbf29644ad8a2e9c470d841be88090b722782413caa113fa0c2c7118a971d3627840658e5f104d3a7654c87991539209e1968217104d3a6e2dc880510121c5c1c88a991cca28ba413c80f15362ccc54c8717104e1b62746c5ef166314cc5a946bb914210cc5988e8d0d753a66302860110a5394e1858e529d1b2cc41bf8e951d193a5e1bf8e958b3e1fea2a6c32d0fda15343634e8d96620dfc53b8c038ff21fec37f87110e161c4c2d28a6d14de29cc4ed847b174e1df43da86f90dae083c5f882588d771aec53b8a95157e18f42f78533128a263418587f316a6176c2ee89ed02ca05b40b585b918062aac40288091d1a1c841b083ff0776108c17e8abc988b086410f8c448d770c2c35d8a75128226244e48a930a6617bc31e87f30bba176c0b28e9382da05ac71282ef88762fcc35684ab09621cc44288afb180e2ba41e1821f05de0ab2601c43b12f61a7c35188510016223c46d81ed0cfa131427884b68d771aec31e8c028d771aec601ca6918062a2c748c5b51cb53a3e38b86d89d0314d429b8afa98070c2c601869f1c67203c5474c0384461fcc2da880510121bfc1b086c70a9a0cb235dcc031c663a0435d85330bde2d4c2da8e8d900a38847228e65144d3a0618583ff07760ddc6d883af196a0cac21283ad08462d1c0b2816d0432087c04a82f1051e22b4454887b10d203442f885330bb61fcc21d8855101e2602719ce330b6a0c2c4028a530a662ccc722ca5b0e2e2972719c30b07fe0eec1bb8db1075a108c65a8b47012e09bc17e825f182a0d1c71985b913b6254429985ef17e538ce402880913161c5c3908aae980725ec601830b1c8a16d47194e458fe614cc35d4c0386161a7c3f9853312f6294a598c9f713f614cc2f7863d1662281c2cf85570ff6107c33d80bf06c2) (q (ReplayFast.packedGroup 6 0xffc4ec8a551cf637726cbc30b1b2d3c7638c8ba69dff18f44fd8a691d2e2a4a6cbc3c51b2d30666f8867e914b2ba4452828e96e30c2c1e28c18855b026404a868080070ab40018b71142e28542f98dfe96e3000c1568eff142226644ac8911142e27bc2e88f1d1bfe181c3048f2514160c442058f2710a6301c442889f16e20dc41a48b8901ea03c4725823d04820ebc1da8afb15d2207c14786ab0f5212bc39c4b718622102c79389d30b8a2dc2793c3c910460a7c1d64b718816182430389991222301c442880906220d841a48a0f1c962dc2792ca111c92274c71383611e42283a791c76712a53c861ff8f169e3b000c1568eff1422285c4f78a211bfe17b478e89d30712368a78eca2113de3c7478fcd1d141d3c763888a190b862b3278cc6ff0e222edc50c4f1787823baa784c99b0026005c00a88f29dff285c3018dff96d6283a435ce95142d04ee093867a8007000c156886b02760df41bf836500060ab46ff8a89145e2a7c4f08e491e3137fe09d837d06ca000c1568eff1bfe3bd45168e4913bd37fe09d837f055a000c6ff4d918c0636426ffcdff19b904ee00182ad027621ae4fe8ef513f504ee00182ad1e1221ac09d8f1714d60c2c1e38cb51ca60cac5d68217043202fc54b8957951226d4496897506160f1c1cf895719ba1d1c26a85ed0bfe21946a28a7b0a721fcc1d786d702da1c5c42a86a715313c5e78b8a8882772a2454f813b1e313c6e22f86d89e3329ac78bc5f919b93c2600182ad1dfe3c2477a8f1715263bd40f68efe9e2f1fec3fc85990dfe1c2c53c8e7915193c2677a83ff14ad25264f18a3114fa0eac55148db896e236c02a894900153bfe2e78a691deb17cc66e4e4b837602b40b84d9f8d3a1c143634ce5837a3a6a570c0a701560ecc3f982cf0209000e57085d1055a000c4fe886b1dfe26d44968b8386160f1c66e882309aa394c5aec671031a0eba435c3ff14b119c6307885b11c504ee1e3830b19ba17b4413400395c217441568003027627dc33883611c0a389c5034863802a239a35fc007014e0cbc35f82288ce324344ca830b078e367c65a832b19ba0ebc1d6829d0402029c303886510d2216c44c88ad111608a40b88c3700ea0a3a21bc4870b0d04ee18583c71c9619c41b0836506fe0ddc1be813b075e0eb42e8830b078e33746cf88230c0e0a7c5318965101216442e2886b1c562424432885b10ee222c21b4673802a23da09dc643027621ac404413b947204ec4f546719c9617446cf867103db367c18583c719ba208c2f686071ca607b45a38cb506560ebc1d68219017e15a42c88e2b10a621a474d88df115a01d403b81b3051e1d2c33941ed99ba17b418583c70c862d1c0f689ad19ca35120f6cd9f03d919c633885d106160f1c66e88230bda181c7298f0910c62d1c65a832b075e0eb4429886510d208640538e9b11be21dc456807500ee06ec0d980d1051e0d243a58a390b4a19ca431c1ed12822d7448a46718ba20c2c1e38cdd104617b43038e531e1219c45a38cb506562eb41d783ad10a6301c42d8219017e029c74d88df113e21e403a807703660344147874b0ce6169443146738a3a19fa338ccdd0c72190c338867303da2e0c4928e7b1211392e725837714a510de78080d102e20cbc0dd82190afe15ec21b88549c97174435d8a5283db192418583c719ba181c74d83ae80070ffc4fa8ae1055a000c0f68ef506fa392c6ee4f158e4e28da725c3ff1c953bd61ff8a5283db0ab4570800306fa0dfc77a81ec9e271e8c5584ef58b2229d44e48941081a0c2c1e38cdd1b3e208c2f68607159a2aa41118c370ece216c6038879113e0cbc0688007014e3bd20f6c2ad15c2000c1bf840b14720ffc206840f07ee0c2c1e38cdd1b3e208c2f6860706fa0dfc4f58a750b8607b2788c21f065d07b61bf837d13d627244c4894106c2399c5428f1104461d9c197885310b6223c574887903da034429e86409e230dfc53a8acd155104ee31c86431cf62a12001c13b00053c3e2b48f0d8bda337209dc3ff134a04ea6ccc6431c5504ee1ff85d1027625941e3830b065603046cc80bf1ca632d45a383ff081a103c66e88230c0e3a6c78383b3168e36643038c07113e17b410c81050fe614ec785ca531a8a295209dc5d1027521ae2d585c513b904ee1e38cb504320c2c1958e53168e10342078cdd1b3e208c3038e9b180e216c44f887901a202ac3f983b3020b1ccc1474023804a008c082813a90c7164453a8aa90ceb117c2b5447182220562001c40d081e0c2c1e38cdd1b3e208c2f686071e122d1c65a8e5306562eb410c885310d2216c05f88d110f23c2c2c886710cea218c2d280d1001202ac3f9800308e22ba2431c56914e911c63fc85990e1611c443588630e6213fa785c30b078e0cac05f8bad0ff629d47518aa89e130f1c4e489a91c3e26e43fd859115993c1e65a8e5304322be2780c53d015a15ea760c4590acd3a6e1858e530656216c053888b02e12b861568ec10b9e27f45708f011dfe0c2c1e38f0706562eb466e83af0196152c2a88a97037627842bd8e9b14f53c1e18583c71e0b06fc1d74f0193fa174477f8f009e07205454d4f01936a24b45f14eff86ee29625f1c30b078e3abc7298cdd075e182c77b8885180d2b864fe8a9f06fe2a7c4fe89b7125e150c3fc87fb15c21bfc38587130b46) (ReplayFast.packedGroup 6 0x288470281011442285c5118ea91d2a2842757c6a9047e1b9a720c7971c813aa60808a2113de3aa450c871102023c7c4f74ea982022884702810113de000c5108ea9106e3c643fc4ea99442117c0f68dbb0ff53a6e299855492af117c0f6c5a90acd050e2f187ed0e7d04060018143020224b44da89fd03da2a8452c83ff12ae3a6c535407b80f607ba74dc377078e0c2c7578cdd075e10942fc860b03663a6a4abc54306ee0ffc1e389b5125a0c2c4bd8a9706562c8c7298b83017e085c10c85d112ad396644588ad1c2e085c19780c50a9605c43f98075020b08340824d6799ba174e18585d3075d25261e3830b19c91aee2e68966837721a445683c7061606ea0f6c9fd073e20f452c83bb06ee359a080c10103da25240f6810102863bd47548a0513ea27ec2a183c70d760d841bc89d10b8a202c39089ff186e3962754cef51cfb27ec1e38e7c9d2727ec73ec8230e96396640a8a0283db04040f685cf1dea3cc45294e178e4a1b5a672c37d17e906ee5918ce5037507b6080881d0286000c4248543078e0c2c70b8e591dea3cc44ec8cdd0b8a17b40f6856906c202fc197822310161c8452d4e5987fe37744ec85c5072238e6393880a9c2f0df470b8ef503d9385e1ff837d1c2e2eb4749453b8a7615da70bc3c70616200c19580bf1e1d34be00380a71cfa0a3a440c2f90ec61f3226bc025004e0cba254c6ff101510ee58e8d45016e3962177c0991be106ee1d98219051d04060a1830b00060bbc50489f507fe10ec4fb81010c72190c4fc8ed513a216e477d858913e203b41b18348820327d41dd83ff107a28144aa890d132a0c2c1d6810113f614cc2f78bf31c7104064fa83ff1dc6274418583bb075a0ebc4aa890d132a174408089f909520d8c0dd89f089530c2c1dd83ff075a32d426b829d095106ee2e6839102220eac4b3858b140227fc2328d2482030eec18585930a6215dc7808c770fe610e40dd820d10a22154440888902020d8c77b443b8a860bbc0a18a0913ea2554486830b1dc6274440889fb1a5e10ec4f84d2f86160eec1ff83af02da05941d68363185632d419582cd040a0a74788443b8b8a265c1c88cf312ce25cc50089ff1a5e27e2177c143000610ec177898d139a29dc532884906ee385c31e86490c8e3abc7544e1786ee0ffc76a89ed077625144e6898d061625ec55587211ca63abc65a832b075e0eb42118219014e0bc412f8e1717121f7451d8a8707223cde2dc880a9e6b164c799c5310aed3bfe38f8ba69c5f044c1ac42ef907a204477f8e5d0616294c52b891d134a259431e85330bde1fcc57a85db0bba05b40b582ef1c5d3c961c88cf29dff0c2c5398a91130a24f44e28a610c7a14cc2f783ff07760eb45f98e7f901e2ad2679c5cd19e5332e08885b9199539962da8aec88770c2c2a18eff087626344a28a9514ca0ffc1dd8377196a0cac72983ad075e3b8c211821902ca05b41788f108877150c0a18003107a39fc792843b1cbb0ffc59cc3bb1cb910ee2a1883d1e4a0c2c52b89d91e663774513836506920d1c7328e5301da08ec11e8a5d0c7a25944d2891d0e3e2d0c52a85390fe62bd421d8b389e6717141c8880b134e25fc4b9872514ba29546978a5a9e4b0c2c5488985127a29841ff83bb06ee1094211832b196a0ebc1d68e5303d20bc405382191e23034443a889f15f639b41474e7f8006050c41e81251dc6269c0258f251cfd3a5e1ca897e9cff3b8c1be830b0b823a5c37f871f0e4a39fc52e4e979dc629847888e970e8e3cca73fce7f14b53a5e3e58515094a111c22f8e969e673b8c5db8a5b1e5f088c62d8e2e9e4b20f453087971c5d3c46530870f14b6117c25286d509421394281852e9dff150c2e888111e62299274bce0b14b53a4e4b58a5a9cfb0c2c1e18f109cf717045664e598b5635142b38f2501ce10fc2f58065102a142425f4c038ede1b52219c433000525262e789f68287000c0a18433903a211a0a1c143154227f454f837f0ff21bfc3888713152e2a743be8e7c8287050c2198a0716c2050c2198a75139226244a08abf140e0c2c75789491dfe2a4c29985ef0fe6176c74985dc9293050c219887b90222afa219c43314123a5c53b4433886627dc2cf8e0688670dfc704859f18062b020a1c14310f6281c55f8a9312923964558843316c30ddc5314433939226242a1830b1ca6298c1ff83bb09ae10cc1d783ad084632d4195807902ca05b410c826f04be034460a8b609cf311945ea4e59940e396453183bb06ee25ec65a8aa9042e39d638a877d0dad3966425800295eb17d4797443b8a72102c1a38349048215d407e80ff1be239d42f885db1cb210ec57a4e7590a6301c5748afb0f3e12b427f4e6b956e1a7c55449499dc6298a43dc14310f628241bf8e090ff2166437f870b150e39e4559487b828636942a18003129227ec43d87c5109521ee18589f51c0a0ffc1dd8c0f075e0eb4211832b054205940b682c50602034443d88b4929336941bf8e090ff216442cc86ff0e221c2c73a89491cf628cc2058e6b14b939ee37f8e789293000c1a189489ceb0dfc3328a551cf62e1e1dd8e749293252422f8b86828720440a14f3186ee1aea797c1650bb92f1e11d8bc69cb337c472c4e7f84461a7473f407b80f6224a796c67f099a19ea795c2570df93ca612883569e4b067405c80e69cf7))) (q (ReplayFast.packedGroup 6 0x4a41bb891d134a0f1c6b8812906ee0d944b2837d09fe18e41e3830b0cde337441183c91ace182c306874b10b601544298c07111623842e986550ca614c457487a105e61fcc1d683af043205c400486af0e1212a22e9c9d91e7a295227fc91d134a19bc26bc3c70616337441183c91ace0ebc3b0818d0ce104a626b812919ba2d241e385f906162f8a094cb490252135e79c89a484e31c243cc8f56825319bc09441bb826a06ec1e38cdd104617e43a583ff14be205452b41bb87fe04d403c89a507fe25941ff891d078e19bc66e882307921d843a581bb0bfe295c1ff881514bd06ee338864f1c8504d603c8f67138a24f44c281351e0a0f1c66e88230c161834729886911da06ec5d6876883770c2c459832b018a3c1a09acf050cde271449e8129878e33742e98b8280f3171c1e3830b0cde384c72e812909ae337441183c9075a0ebc3a387610eb61d2c0c689a510b621a44298c070376222c45688df12ca04d42fc807904320a3c74080750fe605c400486af0e12146c625421984320834197854b0fe501e603b80791a5e05c209ace5d12ca06344d28c07061619bc09a86710e121e64757827083770c2c1e38b230432085c0c684d70cde21a442988ad11be0a3c03c87a105e606ec37f84a98a361f4a0ddc6d714b504a6709812906c2103472e83c70616337441183c90ec21d6c3a58965123a26940dd85ff172a21a4603879f115a12a409a8eaf051e0ecc138c16d0baa2bec127c6a70fe506ee72e83c710461d6c4d2891d12ca1d2c3b083c919ba04a4206840f03761834797885b10d2222c456879f06c2397418584a9026a3abc14783b302e20314197826104d61bac27987d2837739744d2891d12ca0d84185866f0ce2065c0c684a9026a1e641978eaf076606ec452413586c204d20ddc26b04c209c41b08e5d0f3e1f4c27986eb026b391440541299cba26941e388230e961d8466e85ed07923974205891d12ca10341858d971c86216c43288690f3e21e445188ad16460cac0dd8219017e2b842fc885501a214fc25687f308721a9c27f824f0f8e1f2413e8135025215f47854e13878e0c2c3378985127a27147b38cdd10463c9c1d683af1c263c161bb8a609c27063426a886911da21941e3830b175a2c8c19587690432029c39988551c2622cc3384d67878e359a5f1cf0517c53da62c88e089ecf0ffc5304f2f8c1a182c7214b958bfa17fc721489582da05940684103800622547978a09061627d41dd81030b9616f44e889f710e70de45fa410393ea0eec1ff830b075e20fc3378b95065610947b380bf0312029c0d989f91e9a27dc06589d103de3b4444689f110e6040c1a44f67940a27d41dd83ff06160ebc1d6883f12aa19bc1958cb5084a108c05f8189014e080414e81b305ea3d344fb853101961fcc4e881ef109a391c44689f110fe09346154f658a6227da7b1c95b146d312e6258ae89ec318442b44f5f8e1e316a7a8c70f18b628d2797c89500063cbc55e8e5d14c93cbe2e38f511cba3d7c52d870f1e5d3d7e41f8e5a9ea320fc1858a6107fe0eec1bb897b154e32d4195842304de097c7af85cb0b7a3d427afc8050e2e2abc60a8e7e98b7088c62d4f5d8a662cca44ac0030cde2e1c5038a0513ea38141ff83bb0616303c1958ae30ff60eb41d7842504020a740c481b3026608a40f7889511353d6e2ca87f69eb3088c13d4f578132025c3e94b698f0e2da27aac1a30d351cde1da87370bc53d3e3bb802f00621b6a341c6831e9d3d4e0168031124618842b74683813a0284341869a9ea327a40658a72970f2d845c38abb1e72298a5c3cb6119b62d8453083ff170e34727a7c09d01421a627a6c6210ad13d2e01d80370af93d2628d8f4780aa23827a2c5e30bb605b40b285f715f12bf657e8c069e87112c3ae8e0a9e831a7c79fc7490d853cf673b8a269e7717dc2aa4f3987fe3cd25b0c37f16c13cd61dd8e6e9e63297466c8a549e3f16bc78cc62115993c464bd8a8a9e1f032c2ac4efb8b7637c63088acc95db16bc5764b8795762e1c530416386fe336a001c1010006058c6f88a169d531c6c4054e4187063c826f8ca0f16d617cc50a8603142217b41e08e7b143230dc628c8151439312e3d082f30fa50f261e48bb38ec6208a219cbb318ed059e5d4875b18962c8209dcc65027631da0b1c4330007040450b89ef0006288c754883d141e287c1ff81630c72190c50982fd0b6a161c232847b14361c243cc8d250dd63bdc50c824513a6357c35d416393de283c50b8e41141e0dac5058361142e0ffc17e8ef713a626644ac89110b9a33cc35d84a9143628643cc8eaf1a4a1a7474f8ba91ade1f4c13082430ebe145c6cf842f02ce28440b181e3084e0efc6038e8118a22bea0b1c517048637c472883bf02c625ce18c83ae82cf283c4cc89591336244450b854312e6113450988c710da2bec0f1816701f6070a720c3ff13de0bf421481e308460ef41df8ef713a626644ac89111c823bec5088f0f0fa614646f8885310ba011c13e82410486357c6798a1a9e1f274c37f8709143633cc6af8311185608ec37c8b2708ca3cd45094efb85fa26644ac89111df61f4c28c8df110a62174023827d0482090c6af897f14353bee17e899912b22444384870f143628644bf8d0f1abe1d1c1888c2b0fa209046f84ef7870607ac2144ea98202) (q (ReplayFast.packedGroup 6 0x34008800f1f4e25347d089230b42032c48f81eb122e0d8c09c4fa79f7a24bc48b8011001e00342cd8fbf12563e9c46285390c7631d27dfc91701f2166c48f81eb06c6032c09c4fbd922e0c2448f83631f7e3e64065832b1f7a247a7dfc5c7123e0034007801111fe3efc7e0c5ed17f13efe48f83d1122e0c241b18031005a15bc5fa89229f7b0044007800d07a20eec47f881311ad3eee1ca88089f73204c47f4f698022003c00687270e3e3da27dbc6431cb13ed62e3880c9f671e5c58a4fb18f5221b27d7c7f91f5b00c401786ff0db13eae053816e97670f5c5d94fa9882603d41a44cdf99be24ba7d3c031005a186c2b648c190b623025eec01f17ba1fe27d2c5950ff53e8e0068011001e24ac2df8f529f4316ac6a64f9f88160c445844f9d8b9a242a7cdc80f11e93e66008800f001a24ac2de8f529f2f182c4104103863a040a25ac43109693e563868cb687b7216c46083da97bb1bfc018802f0e1a2f727c9c37319b53e463338912832310a40c88422899b132c2668c6e9f1f3e3c2128193031e31927c7c199032a3192741c031005e3a0a66fc011001e00342f6860319be24aa097c1db01da00b40158591025e05544854f8b9f1620827c6c7b11dcd3e2e3f986b70aa93e263fd88f69f0f076c2124f8586d639ba7c1c23b164d3e063798f7f8df21ed412c4d71878235c27bec6a10d462bea7bdc24504ed3de6008800f001a210c48f8af1003d3dde17e8d8888e300b401584709ed33da400f4f7584460f441944f7387a20caa7b8c7271edf171c4024f6d85fa25ba7b5c91f06ee243a7b4c16711d53d9e2988c829e7b09145d44f3982ba05640e381f898b70044007800d0dfe1c5c38d8933003e316c4734c058b263012797c5c11a993c3e0b3801e9e1b1d6c00f4f0b8c062daa782c44b08922be2741c7470eb61b6c4994e598b263b7a729c3890ff520ae3b383d3105539362d385688ef71dec3bc80689c3f0e4c709c0e3067538261dc833e9acf1c9c2524d2f88d211ac5754c7987d20fac0344c4b8bde2d4a5f1c5310b2e3c3a5dac52d0945120621f8480859b0b34102828c972b0f441bb8223169113de387875b05fa13dc3ea4b878e1e375a5c1c3d503ca10aa35fc3490d7e100c43644f78eb62dcc27b8d6e96e7208c41083d507a613347a44b498d8a2bfe3f7832895ef072c0fb4ae1871e2cac1ab80b7082e04724a4c38f071a36f2263c4c7089923ee4db8015002623ea4a3c21d15ed22961eb87671045209e351830d0fe51f261c7835682cf1e64380869d0eb62c843618b511752059c41088231eae1f3415381ff09a20b1c0cc885310d222c444d82ff15de089a3e3c3c706551afe1a482d106951abe060830f06551a562b4856b035a2dca2e9c6a515fd135e22d81ec883f005400b803e826b107c1ff813514c60ffc6ee89d906fe1fe43fd870b0b2a29741d58a54826b107c4a48134883f000c26b841e89ff0dfc70f44d78b2216ec7048a7488731ec437a441f826a0f1c1ff8b6114a6387c52d8f0d15990f1601680310add04d60818003026a0e8e2e38843172d04d61d181348787118467e43a387fe3da4531429d8c9629f209ac3ff026a0a7453143a18c72050a14ec37f1c121fe42ca85a30e160ffc6ee8a5513b20eac52e41bb8a66177209ac3ff026a298a09bc0b701cd04d61ff8103000604d4529863906fe04dc70f829d0ff21c2c0dd8ab30c963364543429d908218840a1c52d0d2104de1ff83b90c72299442086211ea63d343418695176a20ea09ac37f02060c2c0018135139a26a44208621102226c409b837f06160ee41d1883b0efa26e411187111d0504d61ff8103000604d4529837f07fe0c2c0018a65026f1884413413586fe0ffc18583b9078a0f0c1d183a1087238243fc86ff0e161c4452983ff12ca04d42e88143053a167409b86210c4618bc4a38ab3155607046874137826e21047a9868310761df45cc856901c2278a0a1c793083e050c26b84ab1c85107e20f8ab30f622ae220fc621083d135e2588142853b0a745598aab1e3a2a1a14ec8410c4220ec3be8aa3174e29f209ac1350376210441d8811053910e61bf8b46883f210441d877d1c990a763be8a8a83772a546f88aaa826f2b3455541358c42184454a41038006040c03c8a05083e04d40dd85c7140d04d609b8135140e24344ca83c70616337441183c9075a0ebc2fc860b0c1a1d1c3ad885b10d239644ff4135826e04d431c890d132a0f1c1858cdd10460f246b3860b0c1a216c434888b11360a74565838113a239dc4fc86550b2a1fdc1d786bf02e10a7619585510ff504d609b890d132a0f1c1858cdd07920eb41d785f90c1618344fd885b10d2222c44d8e4b0ba62b2c1c089d118f204d209bc90d132a19bc27f8a0709ae04da106c201053a0a3a09bc9f712aa24344ca83c70616337441183c9075a0ebc2f6818d0ec21d6c338885b10d221942ea816d10f2226c3f9820d04522154591832f087202fc44a8d45025604dc2bf89f889ff24344ca866f09fd174e571832904020a7411444ff878e0c2c66e882307920eb41d787610eb6063442d88690ce221e444d85d50fe608341148329065e0e0444a441f87fe27d210cc70d13fd080e2d1841e837716443fd83810b92274209ac9f90cae39da094c203045101e60818003170e01e409a81bb0b8e) (ReplayFast.packedGroup 6 0x112c1e24b75879a0894198492781ee249a49dc16b07fa070a493c64d18ed23f60178933044632f46cf8331065a0aac1e788fc9247244c1c78f8891fb00bc49989050042134c1e2c449078a301a479c603191d199e29c8f4e878b23f4010830f061a2bea016c9430022003c006802d1f1101760f58138805b0044007800d005a24bc02e88ff107e2dd202ec02d125e003c00680110cce23cc48f83c51086017400f43c5805a24bc01789330b8e3da4406405d805e2bc4499402d801e0034008866711e6023c1e28923123e00b4403805d11e2249c1ac835b0e3e3eba493c1eb0196250c713405d971e00b633789271216173402e802d00563ce2493cf79124e190c1e289230022003c006893b11fe20f400f866711e6247c4a180cb03d63014302867f02720044006800f0cce23cc047894301da03dc1ac83f703d623f40108db108520f3417a82ee9ef3247c008800d001e11c447881eb078a248c33388f301963de4006800f002224ec47f83c5124617bc40888c49ef3250c33d86390b6a1624713c0ed027124ee007800d0022199c47983c512462f7448f43c59276389c7bc83c5125d3de6007800d0022199c4798543005e24cc7cc8d4b9ef223fa1e2c011001e003448f893b1a9623c47d0892703d6190c33d85ed0b820f127a7c64b0af524ee008800d001e24ec47b4e8f8c7a19ea6a6c5390c7615ea6a5c5c51a9911c604785b908e1250e007800d00220d8433388f311ce0ddc48d493f88ca171c250493b921e00bc430893280c314c42be405f822216cc5cd402f806200bc7c3894300be018449f877d1a950186017803100c21b743a3805f1e9e24ec008800d001e3e1c4a18e8f11d61e54473891f1f771c246394faf85ca096a747c031005e3a3a030cf870e4a250a02fc00f001a00447c3894300c223cc018802f1f5e239c03c88d700be1b6a7d7c00d001e004447f8f87128601844798031005e352c48f8f9d8e8e2bba030c08f005a00bc1c7833c80bf017c030881710261e3a7c3c011001e00344738faf06c20dfc7c84eeb8f321baa66fc8f10b463822168c2d119bd3a0e10381ff0651337e1638422922f0c5429b87f289eb1a0427a851c8287029457c408f8022003c006808f1f0e23da097c23b0699023e48f8917080a0044006800f011e244c016802f067a0e4c478833f077204bc7ce8143129a16c4775892e8287050c09786430b8e24ba0a1c91f122e1014008800d001e023c489802d005e0cf41c988f1067e0ee409785911f3a10940f5892f0b6216f44938edf124504be006800f0022023c4898917025e0c4446b8fbb11fe00b40178143067e337c6444143801a003c008808f1226245c097831111ae3eec47f802d005e0cfc1dc8143003e3a0c4114143811e244c016802f067e0ee448b800d001e0044097831111ae3eec47f8825011e244c016802f067a247c48b8405001a003c008812f0622235c7dd88ff1f3a17b41e289230bf223147c389430726210c5d088e711e223ac12281430cae3eb44934f879f3a3e1a7ddc02d005e0f9419f4fad81f20d32097c91f122e10140978f9d811e244c1b086669f0f1fe448787111f5a24ca704cd4d125537962fc8824926f20f45d0412f922e0d240978346872f14cc2fc8556825f03b448f802d00560044007800d072e076c097815511e207ac4978f89011e244c48f8917005a0044007800d005e0cfc1dc88e70846091417e8937127e304e4218ba0872f023c489891f005a00bc7048424811f247c48b802d00560044007800d06c60c24047890b072e10147c3834901da05540ed8c131bca235a7c3c591123e245c1b18011001e00347c4808f1f393796008800f001a204c40c88ff1bca231462d89229c630f347184eed879a0ca41508422983316b42b54bdd8c062fe25dec89904510e5e48f800d001e00441cb88ff07a2023c4858c19129a16cc48b830906c600b40158405069203b47c38154872f247c48b800d0022003c1b18397107e21045ee88f6872f247c48b840506120d8c776808f12160034008800f183225342d9802d005605540ac81db001a0044007891f122e101460c894d06c60c741cb8011001e00344738caf177a007a60cc011001e00344738917123e306447f8f9b87a21014184836306520d1c12f8fa298b717e45fc4c19923e245c2028011001e0034047890b1832172c473830906c620fc62d8b0711d5316e008800f001a201462d8f9a9f4f100412083469f470f442114f5386120d8c20180ff06913ab61e78eac98330044007800d11ee30644918595122e247c1b187fa98270d8c1fc8c12986b03b461a4c19811e242c008800f001a150c2df8fa311fe0f142f68bf9123d2fd60e38122811f00340078011011e23dc5fa820312452fd648f8917080a150c5fa892f0022003c006808f11ee245c48f836306ce0f443fd88ff0b223d4a5fac011001e00340478da511ed023e48b891f080a023a07ac3d117e9023e48f800d001e004404788ff07a23ef449781eb122e0d8c212408f801a00440078fa7129a16d448f89171f7a24bc0068011001e3e9c4a68fa112463f0c7dd8db1079e0f3441e801f0b4207ac7df80ed01ea023c33d86390b11023e48288fd0022003c010800d0bde23142c585890a1a18e4331808f058630627ddc125063a3eea7e1c91f080a245a7dfcfbd125e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec44df8c1f8d3a1a0e3828c708c5f0244481866f183e273c34189ab195618bc4e588431a36269c4e389bb09ee265a317c09d0c5e028434189ab0b761a4c03e808118fe19b46708683135616ec317809d01421a4c040807d18fe19b456689bb18fa11ec6ac89be98fb1a0c4d585bb0142026c67784a2985f0c24195462f8d0626ac308862e8d07269c61785c90d052ffe1ea8b3f8c1a2092341c68313962ffc4d78c7d167e3282341cc2f0b96307c4e7854319860e4c3418843138e2d9c4df8f7312ce26ea661c07f00fa02047848cc30722267c7cd89969987027404d805702ba056c05b80ea98f30e444054b67872633ca59fcb67135e165459f87fa96cf30bc050809b0b6631f43fc86ff16cd317e1b7834c85eb0bd463c4c2f99d6028404e8c5f19861a5c31c86830a62264c2cb857b0aee11942e385311326165c050809b13961fec3fb812b0dfe30ba661c993129e330a699c5c710153486065833099ef08bc19f4c5f9326317c4e388431987330c4e54c5f99d6264c2cb8c5f0dfe1fdc4e587250e3e26ec7b989be98bf33ac29889930b2e028404d8c5f1396253c2e38fc31a6533ae60f89cf0142027403f807d010226bc6458cf7139616c467586931086195c4d389c7136617e46904bcb979615527f1c75b1f893f862d187fa99ef264c2d18cf70ff53f661e088229e3f0f4c2114c1f995620fc60f89ca99f310145844cab8d0632ac4e58cf91956272c61486829957171c3414c1f9082307a63fc0a1013a3c7c3494c1f98fe26ec4d389c7183e264c59f8caa9e3f195c7ec4cab995626bc2e48bfe995716cc65587f8983f269c60f89af19363c7c4d54c1f934e2ffc64d8c1e98ff271c3868c01134e1c347f04c7d86de31fc1c38c7c9fc31fe45ff836f18fe0e1c63e89ae9fbf0cf405b893283c3078433d4fdd8c8626da7edc2a508453f665ff89ae9faf077c2124d2b8c5e322c2cc85951a553f563fd89ca9fa71d443624fd198b2272a7a3cf470a393f3e46f851c9f931d6c3614fc58bf22082610c0a1013e016402d8cb318413dce41f8167139d33ae2d8868297ff2ffc2ca89ab19d63f226f8c3091ee50c6e42c831a9797111c5e5882097ff2ffc37f8fc897ff37c4050809b00b6128c252843f08c62ffc3fd4fc38142027431c86430d2626da5ffc09d013601fc03e808106c22ffc7e14df19be226fc050809b0e32344c25184a5135611942238531014202742bb86390c8626dc34985ed0aa937c62b880a1013a01f40408fcf0b2a16644d589b71f8a26ec6f8866d0c5e1a4a7e7c5710fee1b7c050809b01021bfc7e34c8180fe01f404089ab0a6215dc64084470aaa3f3630185ef139e20444d94fcb81c615a27e4c09d013601fc03e80810ff21fdc1b085950b3a3f0c4d54fc7894612042524fc58e06027404d807f00fa02043fc87f706c216747e1c99302ba269c071837b1e113efe1e08a249f7b1d2439c4fa186b63ebc1ac4f89867a0ce40d48f889f330ce47c8c3e107c601a2274c33d06721b5c36c81a909d23e2615f80688797208441287610796301a7c3c39300953de6025849e9ed716ac2b34f6989d606b40344c678a7e319a7a7c5eb103207140cd81809e5f1ecc32e85128df71bec16c87e49dc320ec2b686d3067d2bfe57f86c69d9b14b42dd86909d57267c00a8013002e241a728ccd91686075408d4d4f94ca29446a78a3a9c4f00a401386ca9c131bd4379847504aa010a6f1c917062621526e9c05511de1da26dcc5931a9523c64c98015002e004c4784d6186120d8c1a34d578a3218046364d4b83d2181433d4c7985f62c0229dc42f0a7500360068c78883f003420f4b69801a2da23bdc00d0ef51a56006869499bf00347554b99801a3b32042c00d01092c5e0068dd281070034041403f801a00fa043c00d010d0106006804092a700346f14043801a010a4a3c00d1b71250e0068d60838300340e04625801a18923bac00d0ee924ce0068d56925f00345cc4923801a2c5a034c00d00d101264a580911206032c0f5802b16ea04fc770885d0091247e2e181549227136c25e490f85620a4a482c00d1209242e1b78d58920b1e4c3cc8db911d523f611a833e91ef0bf477b4139889611244a3402d8d3a00bc016808f027111c6296871d093d00b6590895300590b2e07b86550af504e67288ae904ee0a94429408f84860b2c373402f844200b610d8af880570874186832c804303e409c40118b8e3262007c11906b100360478011001e003401085910056244c016838f071a337c47b402d9f2200ae7b5802f12660044007800d005623dc74288e6805700b40108471125e00ac4874471811e0044007800d0b42164c485894d072211c2015c0210b2200ac01789330022003c0068809107e352a015c02d0042023c008800f001a0e44478891f0b2e032c4a6802b11fa23aa016c0210b220034008800f1c1100860178933011e0044007800d128600b4010890b07222412010c9430022003c006802d011e00844914b8f8ece0f4c4114021801a00440078021171e24aa6d8c5c1126d2e3e4a18011001e00347978f8880430044007800d0042246a482c8f711ce00c638887fe8043032c017893312862dd44a180cb005e24cc4878223004100ae38f8031005611ec2da84a0878b20fc7b74021805e24cc4828021065a0cc43f883cf0ab2) (q (ReplayFast.packedGroup 6 0x26c1968c7b017e264c2e68c3502a9240e58e8747120626ac31789b70c06020403f807d01423c245fc89a6929f00b462789ba92970f441bc8d20920700b45db89ba8123020403f807d01423c2431789b71296024448185590aba1fc43008605188a0cb2050c0a1129e272c4cb8385134d253e4d389970142253c694836b133d028605089a6938715c4645802d12ae26ea050c94f1faa253c6d6802d1376346c6948c91195226ac4cf89bf014216d42e689af132614c46938c748143253c694899f132e091401689bb1a3626ac050809b094a128c22384650dd21a9460b8cd5138532a664889bf129e34a44cf89971b5a00b44dd87091bde271c2238cb30da932464a78d29005a26ec65489af1a621aec6484def805a26ec68d89ab0c5e26dc3848245138e341c4e786030aaa1fc46154dad805a26ec37f87250ffe272a69bc6031ab534c64d783931923264c01689bb1a3626ac4cf862f1f6e26da4a7c02d137618bc4db894f1396346c4d585930b4226bc4c983931b65253e31789b70b4a253c4c94c178c5e26dc301807f00fa02042aa8b6b0a66305a5fbc74719222fdc3e64d29805a26ec31789b71a360e3c4d58db30d7626bc4c981eb1a5134ae00c822f126534a631789b700fe01f40408d271f9a19ea693c62f1fb934663018d158a622f2a662c363198933a62028ce1848a358266ac80f139d333631e85f30cf1324601689bb0e8e1ddc6484cc382220e341ad40e78032039a659c02d13761d1c3be8c91963a273a640c0ed1a0531f64d58c598c5e3a544db4c5387823db2627c3910d752c7658e89ab0c5e313a610c3c710452c764cb8c21163a272c67485910b86394c4c94c47880a3582610cb1d1396311c4d34c17934620644d94b1d805a346c4dd48c18e2e202a1efc8c107bd253e31789b70b22167c6958fcb13551e46071833e8ee30fe462941ff8032083c499409f8d4607fc362405b919a113202cc3091b59015e2cd8dee805b269c02c809f0f2226bc666894f005a1ac4317805700b635142d58b1d01ce0e3c5cf8771137e3aa44e38c7d10911dc61c787a30ee2270c40b8cc2963b18bc03e8081022e2c746548669137e205460b405b8f2226bc02c802d0d62028404d805b184226fc3cc89c70b6a1c9c6b384a3087e118a610c0590f2226bc0168b378f263bfa3c8c57100b200b43c9809f166e31642e086b10c5e25fc38f8c99071e1e444d18817102630844244b378c5e26dc6408993013e016403f807d010226ac59b838f1e12000c60289a30c062ff640989ce966f26ac6408571013e00b402c8bfd0f261ac459b807d137e1e644e387271922006c00e811d1f412cde298862f136e190c38f8b369903027c02c8c811e4a26fa649c5c51d51320602c8571005a028404d80810dbe1e644e385cd0e4e12066b3848109452ff631789b717fa15c42cd8593132626ac1c8897f18b326fc6988d1497fb164431789b700fe01f404089af195226fc3cc87a30ee2271c4e189cf102e205439389a31366202c77a8c9293370a94155842a91e71354267868080b3272c62c8c46805b00b47e8809f005a01644d786ff00fe01f4040899b132e1c3c4e38c811e1223cc4d585c1126e273c68c8aee91e7027c01686ff00b226bc4cd89970e1e271c040807f00fa320478488f30722264c31789b7180a032c30189cf196624dc3d88bfc91e718bc4db897f1356201c679883d132623cc4e74c818c5e26dc321838f1016201c679897f0b2220f44c98c811355266e4cd802c9903273c0f586030cf5016602c899b937e1c144cb405998b232a44e540498d3a1b9a016c02d07fe33544d1402d80b226fc34e8c471396266c4d786e50dce11942358469047618bc4d789bf0d3a26dc050809b005a26ac69885c1138e127422389970d8e0bf41118ef71a4d00b631789b70c86027c4a5809100fe01f448180810a8614c4681859301da352c6408b2b0b9a3c244c98c0506f20b2c0798601005a01224cdcc47139601644df869d013e0d0c2b88ec70dce08ec4cd8cd5902633844e7499b8c5e26dc03f807d1346107477187c913352b8631e85a10ac317bc33d4059932e027c31789b70d62016461289cb0ac2273c68c882115de35bc41186031336271c1dc83c113560e3c75483390676268c66a85ab046a083c5704d198eb6271c38d8d289a07164c7724ceb8ea21a7c61b86c50772085c19c4ce18c5e26dc03f807d0102205c40c89c3136617cc69d4cc380fe01f402c805707e61074655c33906ae20c610782348ac31ac404f8c25139601fc03e8059101e204c4d1841d0f220e3c1ab8255046a260c19c8561106220223c8c62f0005027e4cf899706d632ac60f89bf013e3a144e540c38ebe301a04fc791133e265c04f862f136e1c3c4e38ca9126e26bc2c885cd0b82190c4c98edf1355027e6558791132e027c4e3880f1ade1d244e1409f8142027c659871b107a24dc3d887eb0186270c3a38d0299571e444cf899706d61e4c74289cb0ee226fc65989c718fb1e5c68c47718f32271c41e87708f23267c4cb862f0142027c4e7879119561d6c3a889c718fa270a655c9cf00fe01f431789b70102360c4d98823078234da63fc7971add31f663e87e50fce1c9c4234791939e1ac402c805b18fe1e42650c2f110d931fe03e807f010218bc4db87471b0620544d94c7d8f26) (ReplayFast.packedGroup 6 0x166c53550518b26165c4f0504f94f6299c2d089dca09b180c2aa504b9442282c50f8a1915922b8a824c6110b7614b47b090479dc61a4a787cf0f11d1048e0e680bb0245411655985f91519410e38180488f4f090c3d386e6a0831384273869aa07f1f9c16b8d26a07b31bc2aa853314f11146228849f09b211125ecc52d17b140ee2dd9030a05b111c8165039822a163a81bc5ad1f9530660718c189a37346c2144e3f82ca38fa81ac2e504b140ce3a58c72a0631c64797502f93fa1c4c54e4e198b523862816c5ed0acd40ae23e8042a0530f44212502785b61f9a812c7b90f6e30a23f4c7b30f6a30a215cc7e90fc20ae4182502391322192810c1a503ed253600b8013002a253280fc74b0f9940763898a00a037012c251501980d211842b34933926603a40318234a02f1bd412b809ca02b16fc7a28568a02708c47c486da9f631eac7d8501181be0cea210c5990c0620947d28643084219ea807c7f913fe0e1452d500d8ff23d6c65b8369070229f454b8a3100be278a43fc5f90bc109361e882d108460ca4776825f049a21fc1144143880a1a9c0a14cff8fe61a9c67f500b8b9a2dfa804c3910095401e2d5858695ef1a6c57b869082870f441b18309068e0d245fc8aef1dda0cac741819709aa050a802c38f12fd2e8e0f58ba2a0071fcc1d2873aa003040c5094fff9b7a1fda7fec4ab1601330619c8cc1067d3fee53e8e8513f13fe638589f89fef27e41c28a549fb70aac7ed4ff586d60c4c11e8c2a9fe70d8419e8aca9fe33fc44ff870b15453fc6381871114013fbe555871114113da654f85ef152500b60168f689f0f00b47c34f89805a3e227ccc02d1f313de60168f7889d300b4274400d805a003220fc02d083d2da60168b688ef700b43bd4695805a1a525ccc02d173100560168014802700b40094017805a005a4a1c02d1285070601681c09acb00b46b24625805a18923bac02d0ee924be016892e924700b44914b11805a2c42034c02d00d13fb615583da9fd71c743d984790ded187634e87030d851866016861d0c3201a27f4c1a51c253f0e1c680e31f853f4e34f8fd29fcf0af419f4673805a005c3394fe5805a250c3c74fdd880a29827eaca2f048a2a627e8c36f0ff13f364218cae9f2300b47c84fc39c260cf47dec2bb035a0fca1a0c2bf057a0d02431c02d002e218a7d5c02d001a1df43c04b87805a0d6c37c8b870de93dce05b811a9e8f0b9c12c4f45805a187c31180689e8700b400a8013002e235a149c2e1052534662c98d189e5f00b422f8acd0daa1b646e284eb057a01a2221c509088612f2791c11706bd3bd600d811c98b3073462c4ee588fe14947974ee3834607da76ec74b14393b1e38a86f49ca71c6437a4e318e06286a70dc2db0fc9386623b8586912f14b4349487f90fe225a708c3d305f6108a6f7c5e10bb606fc7d54de3822a020a6ecc361171136b630186430b2614c46378c650aee20844128c6d0896065423587671e8d1206240804b805a012a6c8c40b06220d3a698c107010534be0018a0c9a53059c50f4d27855e0c12691c0b102dd34860c488da9a37078c1774d138b62161a683c2570de933e63018d3a99bf164c6044cb38aaa32cc2ad4cd58f46307a659c597019d32a65068311141532462c9863b0cf12fee1b18bfa9917291c11189f298fb0d8c1bb89f098f729343ad8a4698b302ec0c04c4586da30d61fc8f16985300b4009841e97fb1a745fe4c178d3a348a5fec6e50e0a1c045024bf79b2229ac2fc8a8880bb032c1bc805c97af00b400a8017002623fa5d2c4a1094613842314b8783a62c4258ec4470941273e1738080939704642c44081805a02024e3c75b197904d618e813493871d245c34101863a04023dec36d19f11eee3958dd88c631eec04687bc8c5b18b40328630937f14e470849bb8a663d124dbc7ef1bc526be2cd8c74805f009c0174139804e04e24d5c03b1a5d10ce2cb8432934f24d470d49a38d3e3ef207ac37901e9249e2cb8926933f0ddc71843c38efe0f0a4cbc70f1e85264e21a8e18929f1c14791491b8b4e3d32263c431098d041614f8104921f0b7c76e49038422243a317c02d002a004c00b88ea814300b400a8013002e246a04ecbd7013700b40098017002a251a048c02d1749020600a8cde80ff167c3ff407d94ee340c543402d805a26ec03e872513961c8c4e38719137e02847028ae480fb269c040807f00fa0284784809b01220dec1bc89cb129e264a048c02d137618bc4e58d1b1356020403f807d01423c2404d894f1326032c048809d066118be4d3808100fe01f40508f090c5e26dc62c89ab13862f4c4d7409d934e020403f807d01423c241dd89a312062ff2048c09b005a26ec10b86d908be26ac2238091013a272a048c08100fe01f40508f090c5e26dc4a78993132e16840658090813b00b44dd82170db2117c63e409b934e020403f807d01423c244cf83630136272c614809b005a26ec68989a7010201fc03e80a11e12267c1b18c7d1395026e4cf8903139e269c01689bb1a0e271c04d82170dae265c17e809d137e1c245fb409d813a264c01689bb0b9a267c04d82170dae240c4e7882d1679027601689bb133e346c4d5862f136e02747db89ae813b049401689bb01420e546d9409b810201fc03e80a11e1200b44dd8d1b13560c244d38363013a))) (q (ReplayFast.packedGroup 6 0x426c5998a48a1cf28345058a1d1422439c50d50df8b2a24aa800c7bf01353f7e56087f7209930060818a208fff2a7454c8a9b145e2b5c4fe40bb9022300422f8c010e4a02ea2f4ca510206288a2b9d00114810d4e3a58a8081771ffc20e82e505d21bfc05d8353090e1bf484690de86a715cc3ff841d0832300424b848708aa440c2c540bb817615cc3ff841d05ca106460086d122020d4c1c6833d01aa43f21a9c7ff083a0b94046866b083217a43688fdf06a6125c249872308aa21140428af7220b036405e51018832330c8808fdf9fbe0d6a880c41906a6125c243858a81771ffc600881108be02ea011c02312111ffe0458d41217902ee20c8c010ae6107404682e905ca35042f59101017605ec1ad9105090e1bf43928361088e1bfc884838d03ee125c249869315821ffc82651098ff2437a883c30b07760eba882c4870b1d440620e90fd88aa021286fca75149e2adc5428ab114420c2c86f4c0190323002862cd410882021a600c811180142ee6458a0c9587350c84590710fee37343618ac2a17344042f54c01a18a42e42b984470dfe107420c82e905ca43f460091050cae121c85d85bd0dfa350c86c856916563f2c06e811ca177121c22386ff20aa1bf46a190bb092e114c2b480dd01094416046866b090e114c5969103822e0212880d0b10ad143fe1b090f098031c9c86290b9083a10641728573088e1bfc38e908b21e20d8487f8c010ad143fe1ad80b708a6021285cc08b217143f6862808d011235042f590b1092e15a287dcab90f462aca87cca47149e2b8c52650f787de0b02862c819218943d658b849712a543ce009801e95af09142e94ac9959228e41b18a6295932b2456b50f18ff22fba877c0031496291c5278c271499431686290ef039e1072877d0c507e235742f550ed8cc2196456087f714ea2aa455b8abf19f22a7a79fcd4320a23d6c5548ab71e7e2aea858c0b92161439e18890df8a622cca826cac114ea2afc54285312099431686f90e70832121c17282e90dfa350c40884470dfe41c485d90e9218a0ee4875c217188543a66e688229b8f02240468dc70b0619aa873c72721bf121c17282e90dfa437c39450e39562059c55d50df890e0b9417486fd21be438a872ca77196e2a82871c6ff088e20448474e359c6a294286fc48705ca0ba437e881105b602241f88573088e438c032806709c2436c3f3884721ca437c2f550e5830202e447e50e3890e1bf440883f1088e118c00d849709261f9c42390df21c33d3c34950df8dfe204484586570ff20d8480790c121ba3d6c53b50dd99d643047ad8a70a1b7019403383f28ae720642b950d9a0e242ee6e686c31046426652d83d1143115ce84c90bb2172005422f8572a19f289c51a90ab13e142e60eb81cf219e17aa2b9c81505c20b9422386ff21b2085410b85730e4e20446a186c71556422455389ff1b9a1f34842c2fd14b5371e1a98849101115ce85d808905ca0b8424b8215003242646a090b9090e436422386ff0ad2204410b8d432116371c3638a4715462a9453e8b55210a16742b989e30fe6038c1858a189b8f204484582171a86195c59686c7210a371c088906ca17342e42f550d985d2121c12950d59b9a435455550bb903242ea86bcd4320da1b0c6e690d595721d2455e50d386ea1fe2868cd430d8e41b283ad075155d43064fc8c2514a942ee84c90c10da242ec867c8151a81433656587fea197000c7458a4e9bf30bf46fc50c99d16431e5038a4f00f22882860d0990926121c00e844708c60fc485e8065217600640c085eb102a4302862cd43218943068608014a17f350c85f50c185d2094c16d8d431022085c37f90c10e4e43163638a47154a2aac52d8aa721871d2c7ec50c19a861bfc39487e7108e195c85fc6c714da29f48428595211542ee85d90bd83ae073c2f550bb802a02441708214a17342c42b450b7a15e42d600190b3948e29240b38a4ca16306740c050af8006294221dc43b200d23e618588f8a15b0ce419f838d1dc542a685490ad0fee16544fc8a8714fe2a048558a54a15b2ac45038a63156e2afc855c2fd0f2a407a854cabb140a29845418595070a1fea075c15902b6068c07550a78d4a1b9a852ca730a622a0a851ca710d4a29ba850cabf157a28247c98a3a9fab3f544fe509f94e23054537509d811a1072834d0690006426e5208531147d10de24b8436a133206484bc08d212b022c20e5059a0b229b2849c6c70f7628741118a02a1231fdc5f7cab715522fbc55f508fa116423670287f8a1172adc55487bb157d42166a190849e273c4c55b5089954a1e8c551508784761fdc55b8c1515614216363905ea107327c5115081950e190c550505ba0b629f283fca990c8629fa83eca830c862a7283dca0111ee279283ccaaf182a2ad283bcaa5182a2a8a83ac9c31559350e6a18aa50d4a2a8a839cabd15562acc5048f3d147541c655e8ab91e7e2aaa837c6c320db2a9455189ff1a2e28c2835cab9182a2aca834cac120d21fdc55f506995821fdc826ca75209a2a7a833caab14463a245045065950a190c54f5063940a2a9c55d8e89143d41865618aa8a0bf1fdc554505d82ce2a6282dc643152d41663018a96a0af36b454e5055957a2afc55c8c271555414e5368a7114e6309c53a5051950a29f45418c271501413e827905113b6) (q (ReplayFast.packedGroup 6 0x1bf441883f117c2124c24b84470dfe060482f8253003203547e1905317de445c3fb4253928e094c870865b0cb2005282fd0db067d060624384970e52111c37f818120be00647e18fdea0bf121c231806507e22f8424c8497088e1bfc4a380e904a642c482f81d5039643fc0ad505f888e1bfc21b905ea16342c400a85eb0cc23f7a0c0c729090e118c03283f117c2111c37f904d003206047ef8663086d413622386ff21fe260a0c0c6fd128e06041298015041e17ac330833d158230e48265091947a1014512407f902a01fa847c65b0a25421e0018a4f20e327cc7348a0ca0930f1c1d94fc38b1602dc4a94d47983e3aaa654cd47195132ae1ac8357007e0944614407f902201fa20fc40b145101fe05d84470dfe01fc20f84970e3a32ac8458123a1e241c4091900e9957111c845911d0cb6195c655844721e20d8470289871f9604741ac4cab888e118c03390db21e20d846558e049e532fbc8788f290b7e0dd2794d0f106ea3f2c5654bf18cc2198c2c58dc318523ca44a9441f80fe02ec22386ff0bca125c243871d1a86107c5f8908b21961fe47e583611f86118a091c1230f760dcc5014fc3a1b60ce410b86c7201d2fc6869908a883f179420f8bf1216a3f2c1c68ac1210e0d5a20fc447083e2fd66de9090883f1984331858b022e107c01f90ff1e511f7e54f89eb0b4229d23ecc15d130e2fd40ac4513892e124c3484123946228d46f68dd680ff02ec03f911d088e1bfc0918497090e124c38e86930d221f643ef8fc308c60fc403385eb1e9e144c0e280190026097414b82eaa08717ac34981c52171048e37f8447092e124c38e86932116048c7e1cfc3211d3ffe52383ff14b53f0e2b480dd1f963d3c88d904882471bfc23183f100ca17ac62c8d8d06b101fe22386ff086e3f0c24b84990e3a422c83890b521a601fc2f6911480ff3f2c223846307e201fc86d85eb06c20dd4091833b01aa3d3c0ad4fc3886e1bfc22380bb092e1c7484590b520862f847e18ffea24329441ff8a64a087111c84590431f963ffa821c44708c60fc403285eb18b20d7c1ac823b06c201fc5558ab3157e2ae43d19042a23f088c511511d8c222f82838cabf141228ec1b99070a237022c6a0407f80fe1eec5548a6d1eb629f203fcab714e201fc54d5115a04e209469d8d54a1ef43dc3cc8797155943de55787a3156941a632c8512a0bf2b04829905120be3d6c55b8f4115753f265548ab70d3e3f22771ca810c862a6a75bceb714f902ee40c80ba8ae715cc55f4e1783a630a231bca350e9628da2b9cab7140e2ac455d90ab14c5157e88c90c71eb615ca160c0031e8502ee16085e501750fbe53b8531150d0b8632b81ab0c6d0b062af8455058106ae0d591148583157c22f82c085b7290407c89d68583157c36880bb0dfe125c70b848709261c8c408841909ce41a40d5863700d2211434c81c91dc6107417282e105b60b041f780d5042a0212834c58709ce111c834861721ee01a288cca3f0206284288bc5a30b2a277287bc8450d3207240fb841d22220b8416d90f6a0d318dc8349115835a0cfa889c311166544461c6833c8abf20542af50ed98f6208284ec8e9213a23fa85fc1d3039e02f4041509d99e2007a84ac3c70782283a838cab3157e04c45045027948e371e5b58a5a9587125c2c3455f817642543088ac303ae157c84e866a8abf409c56181d70176425430d855f0c22121c330858b185241c46e38418a0e31c9c813c0bb212a186c2f68447204e43544109054a04f2b0c0eb80bb212a1844249861b083a211c5f4c2e9204d2b0e05d90950c36157c30885ed15861c9c5f4841917db21245cf4be98006292c5238d3b14a12b0e83880bb090e42542af85870c36159430884470dfe114c5f48ac3083a106404581d3039e1efc63580bd128d2fa684a8493093202ec243855f0b0e1bfc223861b0c2241c430c8565083a211c0e981c9123e36f45f487e7056a0adc19f90b497d31fdc5548ab7157e2fa45f650b58006292c5238a5121763f4a838c0bb212a184424984870abe186430d85ed088e1bfc83887270e3e10646a182db05c221245cf83ef216a0b0455582170d8d41c637f82db05ca0ba442387e720e21bf46a14fc995522afc7e48abaa12b204405d8be1092617b422386ff212a075c85f8017222243b285fc5ed0dfe444485f5075940241d455150bf8dfe42fc5558ab920aa1a7c38e8ab31412305487882610d8d42fe16d82e9011a075c2f690bf0cd61a1c3f3910aa17f0b6c17485ed0cae20846e688470fcd425622380bb07e2121c2498be1092e17b437f90bf212a4446393871f221f350c83850958b0e17b437f910d22161bfc38e910f212a1f0a887c01d0a26005c0e9908b083236347d050bf8176121c22385ed0dfe0ba417286fd1a8642fc3939071a21641c285fc497090e161c37f90bf221b29dc5438f5b157d42fe05d85ed217e442e86a8820a17f02ec27382e9090e0b9437e82db05c2125c2c3844709261bfc3f385ed217e211c10b861700d2322416051099f220cfa871ca37140a29847cd8a1e8177205405d4ad79552438c55f40bb903202ea475c90711ea007c4738ad711d53a0e741824ca20735142d580b70b150d4e852853106a5440655c8a3b1566345c50450fd904a180c5388d7d14e5439e87e90e7142543f66a381031496) (ReplayFast.packedGroup 6 0x180c5144e0ba1fe2a6a68ed0d517ea2aac68e8aa697eb2fd46eb8a1c9a3b2a9450c912514b52fd66eb8e0b140506063938123a246111c37f812310222fd4229818097eb006c2208f4f20992fc63a88fd88247204440c91230176111c37f8815024611545f884531a3a414a5f8c455102a110400d84470dfe196432b865b002e114c8298f3f0abe403c89a8bf521e20dcc5f84f3f8dfe111c40a8f3ea01f095c1af90d906ad048e40a88192246111c37f84550246114c38e9087211643c4807836121ca33ac85b4123a246205422a80bb088e1bfc32b84530e3a403c84590f1211a048c1b08357047643748354d1da26a44e42cf89fd1a3a296289cc7f7226944de508822313ed44d655b8aa915761d2455b8dd7155144ce51c840514c544c628285110fcd2c5e4a98b16a01b4034536512f946a101452f512d8f2e1f32895c309146e3d7c4f8512986122cca88fd11f14113f767ee8a36a24f29742028a32a24b0f446be5123903201fa88dca5b0ea2297a88bc3890ff143fe3018a70a01f403c55450fd9a3a296a86cc38d208542de55b8a5f184a280a858ca7f13f22a0466a8a2a9cbf29bc4fb8a7119aa28a203fc81100fd125e5228e5f13f901fe03f871f092d41be00190ad21ea291c4f98f5f1419410e858811c892f01fc39384969bab02346ea45e7810a021c0418986892f179c85590b70bce212403f849721562e7c82185ed20e62054885506982ce291a821c5e700fe125c4248b9f21fa42ac22386ff1f96205488087ff0f7641b22f3c07f0e3e179a7b0c103143132ae12b83568bcf01fc39390ab21b201fc87e85bd1ec2037407290ab223a3f2c24984870176111c37f8af71002205486a86311a86179c83490430cb632ac83750fda1fa01fc855871f0e4e436622386ff102a350c86c50fd80fe42ac38f872701761bfc223846321fa205486b50fd80ce0e3c3e488319062436c19c50ab8e4a01fa823c9f31492293451e90ab1495179e6a085e70116140482350e78206286c4f78a0f12b6282a864caa3140229744bd8a1a9ec728147b18a60a0e327fc52d895b14612fbe0a08a6e8da33f0c543414197de2aca03fc811028217b403f82e1957e293c5b58a6280ff050403f849709ce1b4437f848708be427c17085870cae000c83842e185c210da84fd09f21531fe41c28bf0a13f294c7ad8a54a11f209484a8a0d20ab2fe451e5051a12a41545064ff3821a30a27efc825104235543a58a4d16d629825f8c9f911d73d6c4fb4141902201fc39181408fff292c55c8a9b14be280c72089e6828b0d5c0a2835e8ae716fc7e54141a11e205403f81410dfe4324475884517e21c6422f86d10dfe15cc1b087ff06712fc632b851291d71c6422f845d0926125c36884470dfe21147ef8ff30a261a6c2b990e706c20dd40fa8069067a3fcc2b9837521ce3f7c32c80d520a223ac1488215047642a484f4141902a01fc05d81410dfe125c2438719086e2fc41b085738ff215ca87aca4d0206287a856ca4b0206287276ecedd143d0506847807f0da202ec22386ff092e124c22f88451fbe1a4434d86590abe42b40d28af7222205041c680d506ba01041288080a11f01fc391908ea1df29445228603147d438652483ff14b9423e03f845f211d42c60ea90b0a19728bc3218a2aa16b101451e50b1839a17aa847c845088e1bfc24b8487211e3f7c33185869d7f3afc53050a1a02a0e6a84ec6570b0d42161d681bd02e1417e82f8a8514ea165c4f5505fa22e299c2ce89daa0bb0ecc1d782cf051d41561e88a3ca0a319cc0508fd11d55413624b84930d25400671589b49fe7293c5038ab114c63f264ad8a389f8729ec3018a668fff1bfc1dc90a121fa1ffa03fc81100fd3ca681182269e4742144ff4f0f862228e26c6c0b7007d309e1cd898297eb28c451a8a39184e28da03fc81500fd2fbe3018a9884a729b41298a76930f004c5eb862f002a3c3a394ca8714ee288c5b789ec82ff05fc04146fd8eb63082335ca3102ce28da1f8c16714c1094e539816714dd026e54b905d153901fe03f80bb0136124c24384970e52111c37f8253223a3d841f886fd128e410c32b8f2906be0d5c05b81451b7d0fc639484470dfe3f0c32d86592002095c794425387e2026c22d8493092e1ca4335911d1ec2039406e806904a61bbc4a390430cb21efc1718085045608524a3c50b1a81094e2498487092e094c2f38fc28cd7026c24384970e52111c37f866b0bca15a47e580dd130e251c377851106be0d5c3df803f066a37aa4c3ce5117e919ae04d8487092e1ca422386ff086e2fbc2f685650c323f2433586ef130e36344c1498784560854159833e8cd719ac87f89868cd73f2484e8947045619aa5f7c4470dfe3f2c5fa494798d6251a335cff321e1026e23180670dfe026c33582390abe1ca43778487092e111c37f84370b16198c33090011bd600fc791810b17de0dd4878466b81361e4c5f090d5088e1bfc3358fc30cae4154829905121d214c47ad8a4f15522adc34f90028cd71ca404d86ef090e125c82f85110f7e0224171866b0b1642c400c80b7209942c622390d50dfe43d410a821717de1b2c807505f888e1bfc0c0c4371fbd026e5f084870e52111c37f86fd03020fc47e1865b0cb2026c12b90c7159643c27e1c8450a250fc622390ee8303118c0338729090e)))) (q (q (ReplayFast.packedGroup 6 0x466630885bd0acd465e8c88a3ea1e70054879518f80be1c948c78aab231a2af48cb879900be16d42c3846517f9463e8c69069231e463440a90d52331467e6c68982a31f463440a86ff231e46760b38ab5140a345c51b518fa31a20548c7805ea3370ad415b833ea32f465c555918d157a282440a90d5157231fc5325197a31a205486a9069232e46667ec8a5aa32f463483488151a86465402f918d231f1bfc8c7519582ce45c28c9c0ed04762cac51d51678026459a8c8c9f71452256c5294c3b842e30ea82bc81520ad41a68348a4ca0af415c82c518f871e463a82ccaa7154a4164673518f82ce33ac55a5057a28a451c0b3893d138a415a8c6c72700bd1f6607183930b8a1f628c5c5cb1c8d462610780409ecb3d944fc4bf194ee294c51f8a7117e229b28c3c7a314e140ce18b9032a30b03f41a44eb19d622a128c1ca4d13e631cc51e51818a1612fa8bfcf63155d45f65568a5f146a256c501517b953607ac4f3517994be0dbc51a479594fe1e5454151778576067c0344b258846109416281b3164945d653083bb143d45ce0e481d302b531ee8138821104a31ec3ad83c114c13c3600980151e1a23a28b8d0a5186228da8b7ca77150e323c5114fc99f922ac28b6ca3f20d62e24514516b86fe2eb28b4ca770b2a2a1a8b3c015002e23a28b2c46910a9382e7058ab8a2bf29945508a3b150e457c4f65161a2c22a028b1d11521de416470587511fb2294c67c8a58a2c3297c54d89e7146a457e0f58020a2bb425441148af82e222bc180509f80c6427a8adc67b0bc9456654386d122af29545b58a408217042c01f42c78f3a012416387cca2ab06d40f741398d3a2c8409c86c2a2a72a148a8c5310d69453e2d285a314d5453650b85a513a512d630d84b50acd400e73b8cc31cce1984331809099e329845398c9b13d10d061a08618886f450c0719003086e18620a0caaf15462acc537814119e1452e0d181a5067545264eb89d916d627b28a3ca7302ce29da8a2ca8302ce2a1a8a1c5c31f9510de1a08436a28314c451448fb802e23ea2a6c54d0fe544fe1dd837b084544f6520830b142544ee522830b142d0c9e1938558a2732294603509394922dac52e405f9022017a0e2c383189102ee46f909280bf071402f8aa90dfe174455f881501750a9e2f68d3a81772ac455b87a31392250415380ba98c3015442988e118c144de3d6846b0dc93186574851d18c1445e234843ca1fb105c20a8672a1272ba428e81e30cf9071640a81c4a09b011c13f5033863226aa7e9c095012e10a278fc003148d218e00988628a5313cc37244ed8a5213b2656c6470c922ba4429860916a30f544124b3f84861ebc02446e9807600e437442f785ee3c7a3ddc3d9167d071602f81c5216e2a9225ac6ff088e32b421b43a588961d9436141c5874a017c37f81c514022a8c25a86e190222aca25ac7bb1a76111c3fb87f90a9e0e24537900313c9071637f85d10f4607145a8890d132a2d54153881114110a9e69d8fd30f7630dc58984d1054e066427c86e1096940364fc864313f92d463fc8811070a30541308fd314c9071602f89ff0dfe43f20cdc1c5033607da2a4c52d0b5e1a421d2c8110dfe413402f86ff074a40342a485431a8617443d1903321263f4c5a88d3b186e2c4c26882a70332131c46388cd11aa015403784b4a06727fc7348a18874b0e945528a1d1d12280a806ca031cd228721d2c3a50a93280450d8e8915450e966a187a3103240343a890931fa634ec61b873b226e42ec1d28549166540368068a18a027088c7e9455f93fe31c4518405f9022205437f805f15622afc55b87a30e462aec503903314c51516033901280bf157c39186cd0dfe206440888150a8a017c80190a9a15227d488b89d8a1531fe4845c385070e274202fc05f13ea294c3fc8cb71eb60e2452c908b14a9017e3fc90a9070a0e1c4fb89d1196e017c4fe513594921e8c525455f9032157a891c0dd0ad944363218a54a20318343058c06a007170c56f4f93821200fa3bcca831eb629ca367c6cf0ef23e22745c6a70dc9151687b91011d161fdc3fc859106ea2b7c7c988231042443451a8a3314521a942a29002a21b0c441b98a01140627dc2a28b329f2718dc1b98a050e96280a745ca4d13e63e4c512455f8e461bfc87a8e8b2246040c0018a1b13de3bec2af805f221a2b92891d0f5149227cc506837f15c9427e072909ea21f0f1c18583aca21b0dfc1c489d283cb079458050ff8c2215ca366c6cd086d43c617e912ca1cb2b543fc50dd8476305286cc2450699435e20b84150029427e30c856ca117017c4ec50879572331c55e504d941239a45114673802619ca561cab314122afc53283f5870a04c20c0c2bb07e902ee5588b55156d01fe21b871f102210dc0c080bb0bda205440c807f087e1c6456184530dfe1c7486a8821221910de40880bb210e10dc39384470dfe20542f6910e886f1bfc2239087209a060421b8815213e422a855ca6307a22882843c81908aa42aa83ac9f914fe2a045158245214d41ae4fb82451451414e50e8bf914bd41362299122a01f1d4452d4d1d940a2abc51b824520f1304655085e5948a2dac52c41818bca02ee40880ba824735bc50440bb8302448c40a81230176111c22a871f1a861bfc86b907521ee347460887c89e9f14443df4f3f945e) (q (ReplayFast.packedGroup 6 0x288c18583bb236a0bcc63c887313d90bce5328a5114460eec1858a770a622acc4c68a3b07f20d8c8c280790fe632d4776884c849302b425d824905e634061c78d3285e702b476d82f3149215d651e8a4d144a1e6420289f309531c24122836b06a7340463842f3897603a40568edb0cde0d4c52e8a6114a624744d2896514aa289c75f853106221fcc35386a913ea1c241228d910dd603fc07e857508d626ac4288bcb05e6237c30584a886a702b476d881523820d4c8a3d1c31fb218dc1889146849302b407484bb049231e48c9919913ae28fc51e8a0d06f20f44631c0cb0b2e2dbc6318330a33346d48cc91c58206283a8ccd1b5102a466263cc5cb18f1466608190c286a70d4c7ec4249a36a32a41248919134229244b0909b147a28348e28a248493174484a919914ba2984529891d134a29545138a0f0a623774412860d0c162ecc6108c07110a227c1245199a332040c505895b13dd47160a187f2a187287c8618a1ca3872ab48618aaea38329cc8618a70a36b02b476dc4bb1db5464e5338a4114aa284c07a89dca0af2ccc4f34edb90863dba695c2b50fd502b682b8a51156629948dc9057154201f407680ad01d20e3c6278b6d165634ac7d740ada0ae29dc543853115662994550898d128a294407486b10ba2288c185908122421f743f9860500fa1a9c3549107015a3b6a82bd05717dd45b63019192a28f1fcc352917ca0af03a425d911d228e415c52290ef22cb29042c9909b1795415e25d911d22da415a68ac5931a29415e25d80e9223a451c8279057071e34ac40a91b515363e844968975136a29ec52c86a501da14c47ec8b6b0fe61d643ab860d062e0c6443291650af946d6301904f23272dac68ac6031a2a295282bc4bb223a451c82b919314f629646198a2ea32720543019159104a2dac2988d552226289a8a3d14722db17345be514794d646d451f511d800643bc84750b3a276425452c8873142d415e4f08f0b13b1392e1c986ba97f730cc4f04bd9883e28a452989db06da05465358a531e2e276a074c0e917b2054468984650b622aac55984bb165212066928abc82a32f6453b8a870a622acc555869d14a203a425d81510d6a171c51191471015054642185c7101a05442404bd997b242cc5fd8a5b1adb3f6440a8dcc97f72f648c98d6d01d216c42c480ed17b212ec8b6816714c228dc72589e917f62df450f4bfb86222fea725c36d19e935b60749057223a29f42e385311546291c52d83c117b22a9c4dc8931097617447ff8fd916d61d843b1860d10b621a444588ad049245b45184249862235b43f983ad1c9604141248d90a23b2f6488e90b2a32b0e3c403511d97b244748c9caaf1ae22972619c31106da30ca88ec0e90b8e2f6425d911d22db202c1c79122a23b1a745ec9194a0af2f641294fb588ca145424d4bd981d2210c25d8bd90b6220125ecc0e91f6a12ec82b916d02a3210c2968bd90d2205446b384a3087e44728b6c4bb0903210c29686990d22069c0fb808b0901415e2e380e89f6b03a442184bb1f692d767938b5c828329245378a5d143603d44f240e981d205045f790572246451e1c79072a0af026c834912310b30d841c7916f22d905060a080e9224603a442c809b81362a820a0c0e90281216642c905714a229dc5558a87157a1a7429887f300fa2ea41889192a0af03a482b4bf1a28e29b2074c0e917de2fc4522800314b20e3c8deca2f12b627f25f8c0e917e229948578a51071e46e651d913592b628225f8c0e9226a2fc48bbc603211d44d61b0838f050645bc5238a2513e6307c40a9134a2df180c5b58ddd144e398c4fa4283a2da28fa074c0e9154220548b140e990b22fbc14180e914a229dc5558a8722de288a6e3cdc7147d0a0e1418bef95662fbc849428389762d5c14150db81720cec19e90db22ed216625d8b56850717440748a51128a26344e68a7715562a1c8408a6522421a742c985310fe6383403e857706220c5c18c8d4b01da11a42358a3b16da2cac42c885505ca222c432841d1c960ef40d883b1050621c2074c0e90c062fc640a8bf09b8f17348da40e98f8a46f46e38919134246e452040b98172067407451bf99ea27c2586c7f1161a0cea07ac30b01e937fe6ff8a22a37b46f451f516d883e45b28dbcedf13d9371e6e38b6b236e29528deca7723772dac52951b99b5a291a8dbc91d134a36b28daca7713ee276c7208a5299ab2a5c4fe8a9b19aa28ba8bfd17f149946ce52389f3141a3d7c52551b194321d2450e51af943227bc6b78a0ea35b045c7d044bb902212ea8d5c3bb06cd46a678f800313e628948d48f3d21e946a60018a489c8f173472351a78e9235ba63bc0ed18ed469652389f3149628f417e8749225931fe3a48c7ea347291c4f98f3d1449467654b89fd1e7a28ba25dc4bb0e4a017a8ccc103143512ee25d8ab315464634557875b0dfe280440a90f718e629728c7cc29002603aa25dc05f0e4a12ea8b7c69d22a112ee8c684bb224743d42f4906902ce3d82821c79915793b563cc8aa68f17294455089ed14ca288c366d1211da918668b789ec8977017c392918d09761bfc2a2c81520da467483944bba31e017c1c7878b0d9a427c2a2861900d23dac89185670b8a0fcc19c822f1f4200fc25d90428f17017c8c7918d102a1e2c03f91990b822fb28d0c25b0f91) (ReplayFast.packedGroup 6 0x51c52e86e115463f643a888151559051e3688811028e29545438a7d1fb21d4476d4147828e2494298866f10f61fcc18c8317126a25144c68a6515562af482184810e0211ac23488511412237c17e8d6f0fa61d7428d49359ada0fc61f88a5a90f7249405686590cb6210c43d8727232921ee2988c31144e3aac43d8a3a924b2044056865b0cb2472c5298a7717e221ee7ec874717a11b4650d86d10d4a3142368c0ad0cb6196478482c31426286c31c86d1142214c44cc89111862282c62789d30b2e21ea368c0ad0cb619647848a1b14321b44779487b8fe615dc16590328da3283c7ec81670e8e2f4450f454582ce36b203ec07d149e298c53a8a9f1e1621ea0a3c8151a8501f60a3807d0fda1a742a28a41147e291452385930e4a204452890ef1795151603e89250a8a000c40880ad0d3a18e442489350da22d745c289bd14b229943928d18970b1c948ca49bd8d3a2d7442486a51e0637743f787ed0b263c2c4a289cd131a28ec77c8f670e4a33fc4f683611709151634e80ad1baa35742a28811126a2d7439086d1137a2faa368c6d1150d2fae34e8b5d0e422fac52c8d1514c92fae34e8b5d0fde1fb48de8ddd0e42164c8b68945139a263451d8a091df20dac67f4b5d9556296c7858a968a8b28444088c6280fb02b4492807d153229bc53f8a49143614c46ea8d5d1a0603b45b68c311465051e4088bee80fb02b4492807d1482283451f8a45028e37546ae9152828f290451f8a450b26268448c909b015a18e45128147149a1e64681857708d611a458789f30e121b9a0a3ca41147e29144d089190f8a204452890ef1b5a291c390916480fb24945ae8545015a37546ae807d00061f245b6825b00322fac6df8147173e46464088848a2a732045b6515194aa28ac4ad89f88a8b24945ae88110a893cfe4fa8d7f144d151603e80ad0c7221246318f3f0726173440686ff0e4a151282ac9e318ea28c26ffc7f319122c3203ec0ad102237546ae863918c637fc5b680ed20aa01f4550505596da0e3c368853101da1c9c40585910af537fe6ff8f43a372299279fd04f1bfe2a1c8db8a3a9bff1b442988c31144e371e79f8b6a98c7285c51186031bfd2d764928a11102224d24dec38f0f923afc12d498ba0d62ea249ac93510922fc43929195232124d653b8a6b1b8e216471c49258d4e2ac449286a5102a2ada492d1530d4f1a9c82a8925126a29243528815149524d640887ef0cb2196c33785d116ba262c49a89bd0c5e297455982c321c22dac7ec860b0c1a3c9c8878869115a04124c5c5d10cde2d7432c865b0206171c352831d10861c9c406898b18c61d1c3b78ab91fb2297a631c8430e4e14b45e887eb0dae005415a823293170d8434e87ef1556296c4dc893101ea262c0a1c143185524968e686a720aa196432d89251482426c7a18a3f102228f452883d1063a171c8a890690e4a1fcc6548c7912ce275c1b08c62a2a328f45288f9d17a124964089055061619bc2e88b5d22a226b4492896d14aa2a1c5b583ff0776182c30687f30a6e14d42a58f27075a0cbc432820110a92f4642187270a5a2f425aec30b14a626a44908a7707762dac1ff8fd909aa2d728e6ca7f14de14c435a8a48a397004c00b80151255415682a8101102229428e4c4e50a5d415640e831d20a91b4640e86d116d62952353c811015a2ac48e4869d0d521a9c55f8a4f14c60eec1858a75131227244a091cd16d6182c30691caa39b02b4527830b133e281a8e5cc0710ca2bec44c80c506560cbc1bb8228a39302b48a9ca7522a6293a8e3c0cd0c0a155a74cce0d2382214c74c80cd0aad47063af822516410f2e1e483caa36b0e1466d51ad803246b2824c66f02013eae3918faa90ff14cc43f4c619c5631825b9c09916e5050e01c81429df311ac77c42c78e020b1a4c3c017130d355e2c98d5680f30c7403c4f0d802e3c3259fc705167d1e9e35287a680bb168402e4c918bde32423e3c30b0f8d2e6612b8b98a0070e348014fe586164122564c7030ff913ae2758fe492270c7456442bf8882244a016c2bf0059469604a809708551916322879d83c619ea168c79d05a21b9a8ccc301084d464e053905c815b2044056518587fe441a89ac6b5141d447635286b4a19f30cc53e50a594ce294c4ed8c33145126be54e90a5150627a483e89af146d2d7e5af8a48a187291c5128c1f13e5411e52c8bfb145d2e461c88b909aff1c2468b4b5f948e293438091a481d335fc53340ad897602b40748d130b621194402880b0b12210c1b080ed208e0e3c40a90f716be33d48df8a3b146e28cc38490ce96bf29245af8a4ca08f02b425d80e90b62201442188150bd243d48618a4913e61c2482350c38206430c5074b5f944a27cc12286eb8e121baa074c0e9223a0e3c5af90d994a246145324b5f815a03a45af88030b1203b488e838f06c22fbc1419135147a28944f9840521b144d68c98f0b2269464e67a8a2696bf02b425d8b5ea23b447485750b39a5e04048598a3ea0ab000c877905481d302b46d980e8a30b46e45595135a37a2a62859d177148a42cc4f0507599ce2a0276dc8151501213e29e884e9d7f08bc2744d9189ce1b52426cd1914810bce53f8a8313f21c2483a424989221faa056c4bb015a09245288ab314ca0bcc89a8d0114750bce1248a8714ca29dc52880ad0976))) (q (q (ReplayFast.packedGroup 6 0x411e8238a7aa2031c5437943cba29e276c2cf89e087930f2488083ca8427084c12c4f8f82e20eca4dbcf8f0a623834415844910b6219443c89b706922c2407e80ce9a37064468d42b185620a52917c2fb0e9e1f328fdc10d23f5018601d803700c225b2916c74f05f21f32915cf5b12d9484601089da9ba3086455d9211154d08666e88219140d242e5378a531452242c5365229947e167c5224bb99772286a913ca45145e0fe452c4ad386de2b4a912cfd305ea214c1de8422a4470ef4429504d85fa4132910c7170a11371e6e38a3aa43f45c4526521d947e2f6453b4df79bee296a5e3c347178e3cca90dca450b26290290ccf5f14b5354e6a98a44a42f29ac6328a7aa42b3fc43fc52138382342a908c7111409483e5558d9f14113f9e0168fe695972aac5d88ab29227244c5658a20a19f433c52d520d8e324522905c22f0db500860f5836d0041482626884cb0cf1481e55c869f1555481623a8444a407287c3868a189d4b08c47525201909e1fca8ffc7f1075d47f616b87e4a3f70e341ac51f9845a1b5a1bac3750ff538d688a8e35155547de55b8aa90ea22afa8fac475093547be55e91ef14c13cd65328a0914a23cd451151f38776108a717ce2f010547c61bb89d0868307e40d181a70ad101fe2e28fcb01c60e4c1a085c507262b7c03f880a97f728bc5fd8a44a3df27a451b8a9d188a2932867c9e31462433c52350c9a19229228f6c83f100947ae5438c3313d924ce4998982a3d3290451f909b144a320c4eb51bda37a294a8f3c7470daa43528f2ca4d171228da8a5d14b03f1478e791842297cf2f9c00a51e18e8e3a828efca65080a28ea8eeca2b228215da8edc50d0a221bca84cc821104a1d6c84c51d985ba0b6437a46898d121a2c40251d785be0b8c37a5197a32e2aaa8eac8430e363dba8e9caa10b262a1a588c50901222c4437a51d185d21efa8e7c7971345010602080430df1382e55c8e0b10413a665368e99152d1a9e37c86f305ce1efa285ca730f2e29c2284c6f9139e1bca0a3c50b0a121bca056c07d028e195c40c80ac828f01f43fa88190d4e051a8add15b13d947360b38c1f1409472e352873a9aff2acc55e8a09147635fc55c51c395562af45328a0918fe2ae28deca55144e3d9c4ec518786122c1a807cded225e10148074d1790c6005c3178d171d5545be15b87ea9a2f345c47a44dfa2921b5426f8068a2834504515466b8cd629fa8adc9e513d2059c4f143f187e229728a4c6d9057a1b52859c57514653c0e065832e9c73461c5374cb1927226044e08b0097df24c44bc89b91601125e11c8dea828304441c88f031ccd01f640c80ad0c72050403e8cb1102238e424b4859848a27d224bc727216a16d44058bef06c20a0c8a490b3092e21642d089d6a2932a844f685a121673d0c8598a3d14b2289c4ec89f506e245ba859cf4322b6180c8599148a2b746f452250b383d6456a7a1cf4314a138e60a08cb100fa206405686630cc20e3c8d685831c7132c603e8819028242cc65890af000634bc8d891b993e63e6c51250b3903242cc40a91b922c642ba8dcc141196201f2859c819102242bc62790b2a36f397c53650718c0641c28d4cab3144629945048ce9147546463f587e105ba0c12891c9fd1f36285a861c751143941c68298cf914b620845fc90530ea228620a0c1412322448c40c917f20f61e64861907102ce2044839519180fa16d439291911009138625184a109c214ba83dca9914ba438483d512380fa16e40a08819224646a48c88b7e9317262c5365123a3223b4a85ac3931e6d400e1a48cf52169396e52989db06da28a20a0c81900fa204442485b5173e42bc80181411cb6448a801c5b502220e44801858b091e20328d6d1b71655400e8018111072246b407551b781222db28d8c0031479465e55c8a23157a3d7c504516da1ee2ff452e9165a2a22ab28a9ca5d182a297a8a8caaf234e28028a3caad183e280a8a2c36306d627ba878d1b1143d30761b18c1ca06728c451a8749146d3eb620a841701020d6a781c09106b53bce01f804106b53b6e3f98555089226da67fd0fb19fd3a662c98a3120b63b7c4f14e8b8e0a33aa6d6c31510a935b65298a6d14e629c463f89f69a5331fc4fe4d1595462a9c4ff870920d933fe5598aab1412307c51d410781aa041c05e478f80ca018c3c74c6380c608c44914c518efe1e025f8c74b17d71c248784b9d9f5a27825c2cf911f320cec11880df00d12d763928b9c937b2fe4543496798ea27b249acc4f147511ae6478be301e611aa300c4691d1511ae3008e1482870c241b18143194903ee38085930c8614c42bb846908d647044cb8e99238e340c59f8eaf10ca2ba407d885483cf18140f3867a889b1d7c177408f997a1d7c3ae82fd06ee1c0434e86c7011e349489b842f089a231c466886d00aa10241e78422924b286c50c8d29144501f63fa881900f921ee1c886d18b9a38e2335d14514f915d63358a3a828f051c5248a0d10f61b444b385748da302b432c86d090f702b432c88111492294483486d18e4e21ea0a3c6d1028e204449a8a5d1566249440a91c2926b259c49a89250d4a1fb440a8a5f228e2ae249ac93512cf0e3c3704935924a465c8a888150a6230c45138a3b0c6e3f62492c0ad0cb21c8443dc8430b8e14b44068f871f8d1b862e38966828f) (ReplayFast.packedGroup 6 0x22dc6e3ca7b18ea28ba45bcbc71c06413c5c488b7148231d451248b7a09e453c70188b718ea158451448b794560c446188eb70f6222da2b0c1eb18ea15845164bc79c06413c5c489d513ae276c4f189dd13be0c4471d869f178e1ec44f34c238172475429e8b67243a371c61189d713b23c2c4f64dc7a3aa2d9c6bdd0471489308e8ac921d0c8647a48de8c831b8d14f65c48f650f1a204429e8b2594f614c4535453d87de1e342e8909b22821fc46118a5314ce29b41e0836b0a7a3f645b583ad0ea21d9c3048ff5164a0eba611c53122b130263258f3297cb289c7df8a3a973b28a453380e90cce29a23c6c78d2492299a5c4cddd2121158e5238a51186e292a268cded1475098e5c482db069907165458a950ea22a3a0d5c52b2321041e516840514ad02e638d8107045e3a8413191010fae20142e3826322021c6c0838ebf071e00741178ea10fae32bc40285910efa1dbc3bf84bf12461d1c1c9836103561b642688563038a02fc05c915f173a18e42f58e00973b46f45c98a292422299a0e2c33f22120ee490e8b930389158e2b1833f22120ee45ce426388ca2f94421826297cb1c6c083822f0db212144024263820e08bc750877f0efa1d1c38d8ebf07260e3c1b089230fae3b1c11d8f1d04c6039419f91090772354c5cec8230389098e36c844704c6308c5174263a09e098c40c910924aa380c05f855d23ba46f4908848a84c7413c1318ddd1712289c51d8f2113a9041e38d810700362f947048c09020e1f5c5ce4be5820e1c6c5f2478da4921e32604c1070e3646545f2c47517c9122e4ee8a7b190a295208aca650bf2294a083c71b020e46544028be50b82171c2428df50e360104083919517ca11944038361100a164408a8c6318a201a406c848508f2122c36c833317be004c0b9903901da074c0e38d7b035e17b48828cf504c629125efd1d917bd2f967bf9100897b294c0f589da838b27b45048a65038a2942131ca41181228fa083c843107a045438d804118c612f4044922100ca05cc81c810701da074c0ea811304b21bd437c87b10fae460414a86d5176e42f4242921d1036098c7548be506c217b48828cf51a062902910c71b18c6498a25ec71b0082318c59a9221097a498e0e0878100d1488637a841b0f6a004a59ad1010f66488225ec71b00820364032883d022a1bc459a838f07260964090808d23ae02f40bc817b097a206c3b78744966b1bc406c871b0676067c05e8e4b013a04841728caa822b1c6c0208bcd166a045423d8508a20b289c51d8b6b144942f61f183b6822b022408a8f1c966b1c6c59a503982e644124a3c1eb1d1d045608a86f104b2251c81c4b9d8e3635d24a3c1d716d9134688087b30e361be44e78e2314f6098c2688a2f071e465412a8c3f0fae1b544a38455088e2a841c7859114f63bcc0898b6d173a29ac63785ed217a2fda5cec563217d1346880871b13fa296437c823b0f6a0d0c202836b04b23afc1c98b9c84c720144218857145e202c1c989e114f603e452c840506c21f5c584834d0fe208ec09786d50df211942be845f209d04be4028843126e2a8442b8a2f10160e4c4f08a7b01f2296420289fd136a25d44968361152e04bc3c987b104c62a6c3a8869f10421ce47fa8b09171e30dc0cc84d108620c5457c412f900a210c4058a5910ae0e4c1b0812e9847278453d80f914b210148278c22825f28bc4f08a7b01f2101409786f484c71ec454d87510d3e375c3648263069949867c8845b1831497e517863d145949762f6908ea4b7101460e52598bda3daa6edc3791bb5353607c859b1a99030e3ae80c2a4af16f48f642a1846201a212fc77d1a15027e59087cd013e0a8412f8f289ed33da453a525597ee2a5455085ef14ed3b163f9882706620c3c57d83cf180d39fe7be86ab0ed13926413830d0ed22c7635687f29073119458e416982d219bc41c88491c9120e655e85f3072229cc76280bf06760ee46f2416982d239fa261ce1f01c620e400681e388b615ba0b4ca050b9a0e4440586ff0d3e495436285cd0722202c37f8ceb157a078c34f821704420ce40b484c30019078e29c863b03c54956358872b21aa1d4c3aa85390c761a7c0b481e395ea204c526416994c20e3c49e89c50e56301c4328b670c7624f44c289c521ee41e4557823b047e090c1ab835b226e18041fb80ed10da21540f18169038530ee61d8558a4a729047ec8a54897f051c25f41e58846109417881e4a4a311d422a849ea49f01a45b48780a49729d47b4924a979329dc5438a950bde2f22926c75b1b05174e55d8ab10ba62ada925c557249314cc2988a78a48f2f84349445188ea11421fdc2f107f63bda922c0a9032a2be27f4d1d90fc9057607283930b8a3fa40ae449184921b5416e84910fc1092612486d4a4870f447375241863a423a766c8411d9906de11d86f6836b06dc0da8348a47f0a3439e523385fa06449194bab83221f4c2798baaa47b29542ca8a52913b27dc7d289f8844f0804278851b044e2274470514f944e2764188914ea47708c436b50f3802e43ca0c3c5ed16d501ee0d9818700f548e63ab875910c923d600b8013002a23d291bc9f5071227627cbc7611f2d48d65b98c94a46707bc2145231845e1b5a5d5c2fd048201ec21448b797560d1a17fc2ff116e238236ec4470dfe1b728a7cb0914a9)) (q (ReplayFast.packedGroup 6 0x2e9459283a70c5d34e63938bb499ff005c2c88ccb802600544a943878ce60e1c47387f8870f164400a80170026010c01e8c2906c202841bd83871e1223c42c58159129a038c86f48e78b22005400b8013008600f437f8cff0c5e239c33987030e0e332a473ccff0c5e005400b80131a72007c38488e69a73005400b80131a7233fc31788e90e0a239a69cc591002a005c00980430dfe00f4251852d11f6128467f8c2908be02b449586690b2616344a64cff8026020400a801700861bfc37c4ccba1e6459c25084a308be14b4495859f11f51e2e00b801500261fec050838511cd17962dd8f1884cb332c67c88190f1602b455082650bca34da67ccaa124aa354a665caa104ca33fc69b8ea919f2332c2b44d3790923b0a67fcab31542099467f8d370b5635fc3908f2e99ff2acc67f8d37902e3d0a67ccaa104ca27b42f68a650096336465386390a2a3782669c2651541332e66580dd0729332e8ea8aa11ca209963378a8713da166c1324c838b5e11ec2c64c57835a18d261fc92f01ca246a608cd4f14a20c4451d4bfb8b0a07542844afd86ee0bf41118405061230ac211823d0fe60f341e78997065a1a8457e4bc78192155a5d0c12f071e14f25ccc3931996399c0e4914a970f11ec6538eff0a0e1a9a592ce3711fb3d1c37c487f809612923f4cecf1dce043c3f447a5874e279235fcfc7011637f40d3c6910d32069c0fb46b78a1e128a200cc070d7e10041848313069a0904794466389621e9439c41958a6637944108555055606542698c0710b6015443c88cd11de1adc06783250cc639fc3f946b7801202a47c5844e8cc715542698ecb1c922bea27dc009014e21fc0dd84fb096d18ce0f4818b085504ee40e812f07260e3c01080b90bca04ec3318b250c6629f452d89e300ae28c2331c6df0c7218f43218cd91e6229e45b58819148118ce09d812f071e0e4c0108b250c66289c4ea8d39145518ce097838f164a04ec40e85e507260d8401091d50e36209469d83b90d6e1ec437a823b0c662e2413146338b822e840978f8707260e3c1b091d501721c6c31986628d6f1adc5408dcb13cd18ce00c80dd103215ac2b488fd09ce018c31946638dea377423a9189067e02fc40b8662964b04bc1c7881d0bca3e1c1c991d5194e336423d8b431ca2148c0ea8cd3220504ee01091d50275198e54089e70b364582097c663025d24ce1df9222825f30fc8ea812f004224cc608864323aa30fc09790810042455c499c12f1d52475440c85b51c0522de31e8a948d6f45ec52f412fa3aa0084754812f0b22198c5b3848a8cc716d4754412f96ce30fc754859100424754331812f027729645b58a4523aa02e454b8021116d04be0108ea90b2225fc09789d90276294a097c0b923aa008461f8ea90b2225fc09785710d6e2f1c4ea46b78e3602e48ea8021187e3aa42c8897f0cc619ec0f589db0d6e20c612a87ff970e0d5a35bc983017e315a331c9ed15423214532412f8ae20d0c74c866313da04bc5324663868615c433191bd194220844ed8d370a621adc6ff46638ae227845358b251905099613289ec8b072fec52c426594ca04bc51d402180420e3c4bf8264897f29ec54385f314f109965b391d500420e3c61f925510321c6c42b80b9097e09942c1866317320d6a25fc71b23aa17b4010838f187e495440c90db017217ac40a81470ffe0d6c12a8933003612fc03388308fff0e3c05c871b016e2f9c12a81d30f9102de4c180b7126509961c78dd51aba1f245b68255233e006c6df412fa1023282010c5ed0a7a36c467c8ea906c20e4c097802113da28245328a3b1b1607ac2028a870b3603e4214813d04ca0d32010c5ed0a7a33e40978ea9072647542f98dc70042380c5168a7913be295c02bc59b194100862f6853d19f204bc6e38ea91f0e0e4c5d0871b23aa36c405c8569017e205440c8ddd08ca433c6fa86430ffe00845f2805713b100866fa87ff1bda00841e089d69beb2a043a8925280431ffc0108be49bdb1ffc40f83c124a6166c4eb4ddd8de61f6c2514b17a18a2c5c04188192171371e2f6853d19f23aa41c98d8a825f3aa41c9871b017204bc6c5cd4501ba394267cc5c10a7932866c587bc8fff208c3a887fe93bb10fc7c0453d8a7a17942da89368bcb1c6c29e90b523aa17944ee92551aa602e438d8ca114b6294c23d8e2319f2297a650d1d524aa02e438d90b51942278c4ef8d8316d61d444eb881713cd328638d90b51b9e475492a80b903d63284514925f0b4219ea650c71b0d0229b45348d830ea229c423d8e228d0310140f585a10c8f2d145ff88210cf61a041568429099e266c31e86470c92301c4b88ca113f5354e4f68a6514ee2a54611c1eb0b423a3a4eec71b23aa02e429e90b5103220548b189ed14ca28ec528836d1f0639822f2c71b23aa14f485a85e5103228bc4f08a5906da3e0c6a945e5a3aa2a8405c8a9724aa179445bcd3b102e2a6a29ed1d5116e14f45b389e08a7b22dc29e89b796ce277229ec53d1032204c45b8c23136e2d9c4ea49b7a3aa495405c878d063a10145b3904f12a2264448489db13c627b46e78c6f136e155a611cb6713b122de29e88191026475492a8e03024a22dc8de8bc7824a413c64248b7a3aa0494827853d10321e347018dc68a7b475405c871b0a7a2d9c8278c23102230fc7018361178e) (ReplayFast.packedGroup 6 0x13063ec8a27118a295443184c114ae205440c861c8983218c4628a550fb2289c2608a65101e204c30eca5f147a2e24188861d08f61c745e1461d96662972260c4c114be231452a861d1f1a297230ec7d90c3a356452d461d8982297c3b788e8898323c4395881d0ba2231452a85ed022a17cc52c85a70ace111c566845b08a6296c260875111ea187452e48f59686336438e8ee517f523c669d882114b61d1c474cd0b14a6231452a87d90ff21fec2d189d90fd2235e52e870b13e9218e46287d911ae28f440c8a570a66294c52a886311d229747988b430e3a476c5fd48e98ff21bfc3818f2f14b5235e1cf88c514aa1f643fc87fb0dfe164446b8a531e5e296c3818a5d1e622d0c5e68bfa91af16443f888c514aa1f6451385330b3e295c52c8b9b01da400a462c7d91f4a1fe43fd8a530dfe16447978a5b1d0a27d212cc20f04b10ae65ef82b8917f038c45dc5bf1e99218e29c853314aa16a452947d9959e289a3c5c10f16851aa65138be51712108a339c72512d6117c59d8f87094a1a3c73d462f946e28c43808a328a2716c48f644b594ae3c444fd4387a0aa29f20fdc1fb035d0d065408c7f13f10b061c7833a81d317bc24540a181d2199a02cc9e514fe29bc5198fb71531010e2d5847b0e3e3364020cdfd09c100f685a85b917320444247858c8067361c536401f8e22404a00bc60b0eae208200ac5bb1769004e0098673070e1e2a009c0150026005c160801f0142010447f803311d2218c63f880f11e900ce01e88fb002a005c009804111fe20fc0508c2900663c248d68eab068225341c388111366192c6508b5d11e101060508c2900663c248d68eab080a005400980170582007c021886306d6010402c8b250c5e1e64235c70906a709141a940818fde31c202cc7250083218c05080150026005c160801f11d23c344828d6e806700f447d8033107e2f5c05080150026005c160801f1852020443182fd06ee3e6c483835f07ee3e8a019c0a1002a004c00b82c1185202044318033120e0ddc00f82fd1cba235c1af83f71f463ee2019c0a110c60ddc00a8013002e0b0400f82fd0682253401e88fb070e22fc01984050612241402088f10b96201437f8059136614e43258c2b0cce03fc5d5857680b3004c00a80170582206408188d680830284202834100b2253201ec0150026005c160801f008218bc3cc83410cde004c00a801705820104317894d0c86007c1c38043007a11ac37f870109c2459c2e68513096a23c463a8eaa80831c7c020446b8cde1b7c23584b5868225341608015002e004c021803d0fda14c429c892b118a1704270872511d212d44c3446b8682253430086df0c86005400980170582007c1c388bf117600cc61480811df215ec23586e7161e241c5958f090a2623a474f882723821fcc057835b15f6218c1b08391180e088c0508ec5018e23c2289cc2901022cac784866f0582005400b8013008600f43928c4f09c223c42e0892b015a3a344d9446b8cde0d044a682c1070e005400b8013008600f445d80331852020434e86a922ce1c9427085cd0b8223c44958c7508d6241c5958f08868316d400b8cca8583005c00a80130582254c49b42c1802a005c0098043007a239c47d87270142144c755894d164e170425082c1118a0d043ec8815162d1f6600b8015002600f46148565123e015c47842c1802e00540098b270e4e00f402185c10942117c47388fb094614544a685131d560e1c6a68ccd11e223fc3ec881305812c9e2898eab129a005400b8013008600f447388fb12562c9c2e68fb711e12c9e00a8017002624ac021803d11ce23ec3938387174a128c59a8515015a26cc2f78c6c926f005400b8013008600f44738c2901022c9c2da80ad0cd2163202bc64300ad144e00a80170026010c01e88e70a2623c405088fb03d6004c00a8017185202045958f0906f224dc47f835f102610724a9c5ab12a524de1af83f72051239e2e38d388a270e446a34387802e005400983871aa623c428983911de5144e0098015002e16441c38cff1d56354c478851321e6010c01e80a111ce0e4c78488630e4e1284223845f11d23e6c28990f3070e164400b8015002623fc64f89370c5d239e0508eab1aa623c428990f3070e239c2c88017002a004c7548d4f11fe203c68b4d538a2643cc0098015002e16441c38953129a010c01e859b1a7223ea6a7ccff0b22005c00a8013007a30a40ac80e3017e179c7844d47802e00540098ef28bcf0d8c6f845138f8a33fc1c38591002a005c0098043007a353c2898801094213848f6845f0082261a289c7c5070e33fc2c88017002a004c59d8c990bce164467f8387102232643178863002e00540098b3b11d220146148043165a253433687990a2623ec2cd88f11c8e351a289c6210a26159a6a7c017002a004c6a78ef3120d353e00b801500260e1c67f896b11d225fc3178f3d10c533fe1c38591002a005c0098043007a30a44958cff129a164c2cb88fb11e234e400f8d4f02b6463c0ed91ad01423aac43182fd06d610142144d4f802a004c00b803d008616441c3892b19fe25342c988fb1a72007c2cb88f111ce0d841c8839301423aac784886305fa353c392871f11d218bc1118f7a9a9f0e1c00a8017002624ac67f894d0b2e23c41c88eab07263c24184886301420d8401e80430b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640848fa083f33d3c5418eb503f2164472a8abd107e2a742c98a7312fe26fc1c88a3717862a9c41bcd0f08be20dc7278b689cab26fc18e871f1d6a20744248c7921c507e60fc89be998b0fac19d49bf96ce287a0fcc31d1d6a3d3c53081f9154e1c5c4df8a73198a2a4472a85cb23da316c55e4e5595062a445398aa70e2e2a7442485ef18de111c41686d4937f171438b8f2e83f326fc5e18f25146d05661ac815b02b245cc07081f897873d3c7b28abd14c228141bb8223150604944c2893d06122f0c1e78811152238ec92d86a10d4603f457d8e5506593d965308a0506ee088c75a831d21ea20741e8884921c61ac463c86ff1b872d2440b8dcc937f298418e89bf157a316c6e149bf863a3ad47a78a83107e33cc54e907d072243d40808a3710322a442f789be9b872a44662c81921e916161c885849787088c66245858b9a1c7c406447f8e3e11ec5e14141872216e473b8ae70282370c2c241418b722b9c23f8e7703ae05022c2d02b0b0a35aa588c1d716213d3e38f8e8e9e93150457a4f3981c63ce27a3c5c119753d0e3da86f69e63284c02b8a169d1f3a3c5d34f2b8cae2bb2794c7170f113c7e41f80109e332a044f38fb714693c4623e86f29de31f146158103048a27ca1a9c6df141e27bc778840506a53c3620284229e132fdc5fc4eff87a228421f8c3f114c93bf65078a1f18fe28626c4c7631b113bce77289d923e2274a772cee506fa0de44fa4ee5941e0e0c4f74ed793da2a845a98a769d97294c52c8b5313b13a665218a3f13ae3a34506483d94ca294c8bb8a5886bb12c47fe40598e4e01620a4c14906b90e1e545853314d9016641e88050b8220f44028807101e204c4088e9900b2172c1c985b907223c7c3c68003141a0e1c5124eab8bde3a6a2b0ca150a6628421c3ca4b0d3e329202cc83d100a16444038361101e204c4088e990b6a3dc43c68e031d960e3c5d08387171246dc75580591af615844eb89d50622415a2b0c78d0ac242c2765c83d1ee220142da88131022000c5068a3f1482291452189d70bde3012762c08b01121f0a760ca5707fe290a05ec0bd01053aae8a78a3c836f2a044f38f6714e1044e23281b6807f044c01f4ea994fe192c546429d853a2a2a4bbca0b146225dc4f84e998e4220f440287210efa20f4248c24909221b5a747c5b50e3e11ec732851117ad31463918c5082bf20942ee83b902be0eda73fca030ea227fa72cc00313e5394608189f2989b27ac54f8bdb190923f63108c4c90bb23f4379464587fe3bda023c36b07f20bf464886450a2e1464912885d15d2011c12082749c930dc45834e378e12281a713c7190d4d38262788f489c0316d423d804b008137d63218a12808301042c344e18b6a1c94653847b1e3a141c2704df188ae01a26f6cc8514c112462488deb856a0c126eac0df1ba937764208625232220ec295800c9bab0e3419d40d981b2020a3c4c7892475372e1c985cb1181371e076866685430a8419c4dbfa4a211d429785071c6d36e6392924e9207240c3a24db18a1a07540094d8b8b823cba6c3c01d0032462437786d680572dd4196802b06620c3c1e78f049aa71c144328ed71e092efe1bb82230e0a1a7465e86c716ea0cb426984490fe23b1201ec3911cce330c5df803c961320fc8c5479b8392071c1af46c98b8e2122294c7010f3614a43e5440186da1d6c2cb8b091dfa0b2c5ff8f97171e1fbc189831510a63c1457484010d91353e4f48a371506351e07c85970ccd236650a8fc51421228e17e870f04ed0b4634e8449089600a42998ba90f3234943f986e9040e06ec2ed8f57016213e442a88a911b212dc3a4912d162a2fcc58c424b840e1c0434e85f70bf6027c4328f0511461b1c79483230495027e38091c10ebe027a125c2071e520c2418f82d1049534e664b89d2937f24f4530898515220c2474d8db924b61f7422480fd137d345e52a8a271cb227622aec0cb0ab933fe50a8a8916a6277a5daca6b0c7a29a206dc5bd176a15a476080db01053346888833b130608ac1f94ccd871e3e8404481d32341332e40a84430e89328623a8453093531b64f4859d150530a623e8be58b0e19745ebc58b17f6161a5dacf4520312eae0e386929747046c2c8903088c31b5c36a823108c201a25aec0e50c4615a259acdeb1e9e1efc2878586964f1e5c4f347df8a2a1f4a08dc3cb20be2c9c2c8858b0b0e07545cc865d16ba004c08d8b351e561bfc38e87930f72474465583610ff22aec5548a0714c6469c55b43cb87961f7a5cdc82313d92d7682f8591164e162c2c381d516ba2e6638c8b3496bb417c2c88b270b16045c00c839b016d2cd68ed8508964f11ec82f4b17952e18f45454b0f9c4e24c2567c7b70f72004a4d9ca950c962a1a4c3ca850cce2a4a20dc6f508361efa043ca2d0bde28ba042c7971575020e0418087010a004a4a9c9eb152628e454287738c96334226cc7b100ce1dcc3f284d9102e1d144878438929b29d42fc8a928f6b1ed43d98012926f11e46f3492b8bee301a48fca4914ba28cc61989e4920f209455f490593c61c3c4e848ff952e1c3c4fe48fb95161c3c4fd48f595561c3c50448f195222a0c4f48a9d157a166c31d8ba2870f0e3c1c348e9871a399a462c5670ad2116c431c0e500d11f665718a5a8c3b16ec56644c1898229843ec8cdb13e9) (q (ReplayFast.packedGroup 6 0x28941c8802b14a21b44834402b947a0164584803d005628320b4ca49015a28fc51e8a43148e24644b08a410c9617340b48a250722202c36889f30dfe2934834879905fa29445848a4524362cfc8c187d30f3a352c22641699492291c51f80ad14861734299869d0686329450683931916294402c91a302d1322e5238919134241a42a28727148a210c406454d8b8a202a015ca4d063a29240158a4713e6313c1bb8a2519523bc2015ca3f024a292452687010d3a1ac448c89a112c205f44f98c8b06ee265c3f686c71aa60334015421d843a15344134c9583923422464c595148120ae2da804b1d86329c38f847b00821a2c68944b7a0d229421cbc54300b2294409d80ad148619bc02c8727072e12da27dc44f1192147225bca4714a214cc52285f317950e5e02c8a510a6629142f98555072e24644d08e0d089228f469d8bff1056301c44288d50a6617742ed84fb02de01dc25b4c4d8c7a29147e6864b1481300632f810f1905078632481e0832b06541cb47ed861e0314196454d8fda1fc42a648cb8e1e0bf460d81911a3621b40618c948e87114c2b347378ef61182247c5a91e5d027655d8219013a29d437f848f1576281c3848ab118021d0c40788110f122adc549924f0a6606144658a390622102c3f988b30d5a1cdc6268a8508f6217437c8ebf04763762626c941131227243258a631eda0dac6a883bd04820d744dd48cb8f12493c1f5818510222a4c2998abb140e1ac42478941139237544f58ba314c60ffc17e83830c8a108c21483bd189a2a7c2fb8865119638dc54289870c96049c2ac853b089d31364f58811152614cc6268557024e261c71bc47b0b5e2f923a1c09d091e2afc3a18815129a0e7c1704743957e123c55d8ab70e963f6453147378ca205ac39b409d8dfe440455b809d150a16a47978ac7168633645d381d5204902768808ab7102a1bfc2478abb0ae23d0479785910b86254c04e8e37156102765db87410ef61d0c79785bb08be48147298d070006095404e80e5220b00fc881c1730179440655d872b0dfe3d04797845f176e170c8a486d909d615b4600822f01ca012c0418069219e11445584c019802123a7a0c2191575123e5278817156e2aec8808813157e1d2c24791031e82343456651039576440424786ff1e5e0862247ca4f10322a4c40b8ab710262afc3a585bb091d3d0655f8aa91e8240b469d5101949e206440b8ab710262afc55d894d19cd43ce2d98e76891f360c54f41e5804a123a04fc38303c9014e029809e9bb70c2c6ed4f0d86c63c32294c69d0a5115762d0855ca1c7009492250df8c8615fa86dcac12495433e3838e369d9b0ddc9214e618fea04d24eec3431cc1198e00e89dc83cf1a9433141838b42079a0bec701238103763108ecc81070374041417982f2020a0b9c173010504760be8082822f045c04140d381a6020a06bc0d70105035606a80828147028c041401b8036060a00cc0190239047e00c811ea18b27ec2fc89f69fbf3f7c85c83c1148617e451f50b9822a295a858c4770b6e16325e2c1db0d252c6e5728b1b0ff11e762f7879c8c4703843118bc4a123038431185bf178941f607588f0a0af28540818a42850740ac3bb82830ede415c83dc8170bd1415e40a82830e8e236482b88150e8e2bbc7e28a56a0af0a0c3b788172231415607589e8a08f28b47e28a28a08b27ec5838a8ca0732a8453281eb13d923c64788a60a0571c946c540db8c46036a1b8cdcf13b227d41b88a26a03328bc4f08c7514f5054653b8151147d200e34988030d2d3ff650489f71f8a27ea7dfd04510410a0e40b82830eee1dbc3678fb990922cea7c5d07b155d3e0617e86448d9f16f433942838eee20543b7874705061b3c14188070dc22122141c361071e43644108f7f050617e454889fb0e122a444fd8f7714ad3dfe8228a6e92cf28ec4b38a869a9f29cc6a78a909ef71c244fd4f758e261c1c5004f71800628927b2d0c71d6b212475a4f599f4a2a0a0bdc17b0105395666d8a009c9f036419d4e478e263d6a3dbc45523e9027600987b701392f3e2d78bce9b8718f42ee4cd18cde41f212ec15d00d107e607191108213083c12e40eb940a07e455780eb146e09145308fdd021235847258a1e821303ac50281f9155e28dc0848aa7183e205c87b4bc3a4c2384a21bc36b06123dd2075c109140a03ac6278437143e2a9c1118a6106ee0f440fc8aaf0e0a370a4dfc5f317f1123e2ee85db031210c457c443783f203ac0848391140a2abc6278aa70e0a33ac0acc817156904260fc917f149a040c50f83930b9a07e442b8109152210dc056410981d6207462785cd149a040c50f8857072629845b585ed0bf229cc0718cd10ade12640ae40eb94c207e455e89bf150628140758a1f1972204c41f8a4d007a28dc188836b091d03ae55e8bc3107e26fc5418a0514c20ddc18e85cd03f2391c1848a3702220e44627810902b20d6c0758f37154e08ec02286ff1eb1391e55e8bc3107e07e44df8a83140a29841bb85cd155e123c1c88c4f02b23cdc5538a730dfe1a74111854c891f2abc51b8fdd160d0566088839115ce05642478f36978707e4723917f10262af24dfcabd137e05a62b885cd03f22abc725881317862a9c526883f0d3a2a7426180ad22e205a45484bc383f2204c2e68b9f22fd26fe40990f48213) (ReplayFast.packedGroup 6 0x3a62200ca450ba200ac16d8a251e4a275c38f880b0b6a28f470186cb147e008464b439785b6289462686cb147e00840158c4f13ae144c200883f148a0e5c50687dd1662290a3eec8110a25100616d8a25189e275c015871f1d861004520451394a200ac38f8c4d0d9628fc2898a450fba16d442647dd90923262289ca5105b62894015871f0042171c42b908e88030b6c51286cb147e00840159195002228346028a44872f313c38b8f29071e36e475f804b00ca0fac6df8e4e85b700ac38f87dd05b63134415802a85b71b2c51f87dd13ae29042cb82db0686426c626839714a228f45268021123226844b08b8908022f2c5234397947a1f744eb85131482015c1cb45138fba313401585131c011f7601587dd16ce28323eec7dd147a0d8c184834300562e2423f47dd8fba28f259ec5cb23d91f76365909b14822cf45288309189a293451f8021123226844b085cd23da27cc522864315fa1f72626c05914a20084015813b211d306e2de8c12967b008492046cb967a28f43658a0d0042313259ecb3d147a00ac02c8a4d0e3e17048f68c1a896f012c250c7170b82117c25084a508f212da59ec02b167a2f8e1c8897e967b1b2c5068021147a31340158a3d1c5a27cc02c883f149a291417e8837148e2cf438785170f3e1f4a41bce2d0b8a20da59eca25080a27cc02c8a4d05fa1b2c5068365195224644d08961148e3c341e68c2b0482232a365c02b16ce2f8c01586cb23aa29342de8a3d13e620fc4078b3d149631fc5234be380561b2c8ea85bd14a219cc5f144619e8a15ba06dc6d708c208c411780da97c7008463d44038806077c21446cb97c628f47c386cb144a00ac6898a4d00b204ec5284d1393ae291401587c500ae010c5204be392fe00aa365d005005507861c783571656074c77a418383a60062040d0eb0d9500860108183147e02040f0802b0b7a1c7c42b41e197c600ac0c18a3f004216f46098a4d107e2cf40f04be3830628fc0108a51005616f46098a0d147a29345788a47030628fc303c5ed1cf502060108a250c0e20fc5288a3d17c602045064cbf8b7a304c4154be38056060c51f80210b7a27cc3038a3d107e29446098a4d0cde24644d0867309ee291a303c02b002200860158607149a060c51f85ed0042291402c8a510be6290c40a8e7b14a241442b14607948a32fc5f1860714a217c40b44cbf8c1217d40b48a5097c728f45228183147e2f8c60dca4513ae07ac3e2802b0096010c520859b0c86015c5128c1b1847145433f4c1b805625fc1c785c10e3e201442484a508be203c8374be38056060c51f897f06c22d9c1c889f3141a32a45128b8905fa306c5f185170f3e1f4c3e8870f0e8e343c5234be393e60bf448c89a112c2108c1e688531f4e2ba2119c20f0465060e2a181830cde17bc0b490ee8307150c0158a4503061c7c5b385c723da215c4eb8a51144a0dc45c485f91486308c520909b05b6165c1318da70af9252e2e58b7e830700ac38f8a45147a00ac2e391ed14a217e45218c231482060c63c89d7141a2f8c4a58447042e1b6485d4c2388f642720c1d1b9141902067cd89f2805700ac0c18a3f015a290c39280810bf217bc5288397878a2912040c183015a290c51f808113ae28f41cb8c2314890e5e51e808113ae0e5c01587251492171c3cc8cbf10ae28945c4836d08d627ca65fca3d00561c9404089d7030628fc5068c8f1482144c626cbf914a102060158c4f144a28f41cb89f306d6292412287090f32020461543978056060c0568a43147e293402c8a510bf20e5c725908e872f060c0568a43147e016452885f9189a14cc4eb83a3148a16845a9839714192d7e3928bb6922f1c845944503894a128428184b7a3922eda0c1d02b0055032623286ec805700ac0c18a4713e6292451282450e0a290448c89a1167e28f448b8ff501fe03f44d58bae805700ac2e089f3019200ac5cb884300b212dc5af8a42896f0324524802b00b2294425b918d10ad12de51e8a470e0a283485d905106ee2bfc65f83308307032402c802b0306290c25b8fcd16bf2d7c645c38f1e8d2d7e5288a450be6423a25bca47149227cc38280c91492291c01584b71449245e5248a25048a28f45c4836b069912de12287270b56202c1b08b89175e11942c580ed0699060e0158a47019201645288a490d3a27cc382881514961d441538d3d1ed505a64088a42819329248348a51101e2d7a015ca3f015a290c01589d70306032452285ef0c7a05a2125c63d0bde14cc38082d10aa903260648a25015a29245218a3f0b8e092c02c884314a22e7c226c5f9211d092e526906914a22ddc0f0c80f2365060e0648a250056275c51f8a490b2e16845208a4503062ddc7e684b6830700ac4eb8a3f141a032c5248a47123226844b08a3d177e27ca064c02b13ae02b45248a3f1486291c0c180c90b2e29047e689f31e7a2932064ca49015a290c0158a47147e14cc34e891913422584064805914a228f42fc882117fe2e3c3b28edb10c903264eb8a3f0a66291c34e89191342258452687010f3228f479e87f3122e2ea46bb824b0aae155406480531e09060e5228a490d3a24644b085a10c7a17bc2998edb122e22240dd818303c205ba0b4cc85147900ae0568a3f148614cc5248a470d3a05a40158ca513e6283479e90b50e4e2932015c1691492))) (q (ReplayFast.packedGroup 6 0x161428985a51086213488d81eb0d7e18f40e284d11032311462646bf903a064c8fb85c11b9a1c9c4058361109a446c33d881f0be6071435f900f08491afe2e088571a791ade40c8020836b446c40e819323ee37342c285130b4a210c42681eb0d9606d4611881d032647dc6e685850a261694421884d22361b2c02b84d10e4e170442b840107a204940258e7f002a1d1c2518fc70a1e1f9417689628b4b20740c991f71b9a17045cb4585824a373440e819323ee1c9c00a87470b0a16d42d288430a5a2f443f0804b0d6e1f0a2d2c81d032647dc88d80150a8602b40e285f9128e21322c2d11b103a064c8fb80150a8602b40e285f91b9a1b2c32585851086321442645858d96446c40e819323ee00542a180ad024a37343938585109a3c247db8401232a13422c2c7270a5a171c02586be8af714e432680f70af506562fc81948af311c4035806d00de279a146c28d095e1cfa2b1c65d1c31142632f89ca89ff0e3470941b59b9a210c48c4193802a3fc440e83970ff101ee2ff8d9c80e3376400ad11b103a0054268807108023e6c73f4071903a3734038813b23ed01c688d881d002a13441b7900f00e201ce1ea882503261092038c015201e1424426911b103a13441b78dcd0e8e2b747e885910dfe01c4039886f19361b2c28985630cba3362039c0750a122f0488d881d002a13441b78fd308e23f6c429888f03de10a41788e7e80e3373403981b10f6a01dc038911b002a403c40e84d106de3f4c7e886ff0a1221343a3852d0fca0bb420184291bf6108c0dc807b036a13fc40f87f10bba36c2039cbc122360054807881d09a20dbc7e984711fb6214c458888f180e3f4437f8add0b2214244268dcd0f8a1d1c4f384ef00e6158c36585950b3a194c28982db03de10a421290290602207c2008e851fea43fc552884f038a0d742ed45638a5a30a423d8dab0ac6197c3da86fb0025158e2968ee7190633643da81c7248d142688d881d002a134456e8dcd0b4a16642cf850905b61b2c289878b0f6914266e685991dce1b2a27fca4b0ea2291a238c7650eae2a92157c65d0cbe004a00acdcd002a053e3d98936802b15e464c86cb1b9a1c7400a84750a12053c6d382af109a24640018021082e0d641c882db223641c42cd81eb0a2619fc2e0851519410abe47385850095053e40e8c990d960e5c8fb814f05b636bc426881d1b9a1c7464c86cb072e14b42e48ca11d31053e40e84ff23ed0056157814f00960b6c64c86cb103a373438e8563080226fc5d291f70b3a2f4c2388015088e2dbc2894bd39b4a21325d2cdcd11ce3134824884c937f373464c86cb103a0e5c40c81c510de47dc473884d137e446a2b1c81d1b9a369c8fb814f05b613fe64c8de70d95053e6e6871d18d2053c06a838d1305053e6e68579029e1c746348c990d96207420084ff06b20d7c1c8825723ee004c2b1852d0b9207cc251814d103a38d42f6869303a202f22b1d11b17a6213227fc81d1c364144001856288c71ed404886f6829f053c7d68358829f1c74634846306be095c009811d017a053c0a680d71749118e1a884171e850abe2bc881d072e39fc6e6871d0e8e118c6c9852d0b0a47dc727838d0802386c6b5835f04ae1bc400987e505da0c1415782b709fe04741db44ffa2360f44778875109fe292a778d11b1ffe3e8a70dcdcd0b9214b438e87471c36105c7784e1b8f6a386c0094ef183e6075c92e86929c9f20746e68d930b0a47dc2e4852d0af20e5c73f871d06b20d6c0488b1103e6105c34985ed1d0a409a2c2c8430b09364e64c86cb103a0e5c792884d103a36bc8fb446388ca3264365881d072e0b6c2318ef119321b2c426859b1b9a20746d384012092008448c8d931b6320640e2446380960b6c6e68747103a14b46d88e4f23ee2f442e388431836004c6b381cb2082118a6d8cdcd00960b6c64c86cb103a0e5c6d88ef190de47da727cc990d9620746f3c39710dd36c629685c71086306c778457999321b2c40e83971b9a1c743a38de708ca11e423a8e4f05b6012c43791f71b4e10042bc8bd10b8e14b44218c1b1b623bc66b38be10d2115e607686cb103a21342cd9049004220640e2863b0a7215e2727c10d17ce3e4a6f3cc99103a0e5c6e6871d1bce043402586f906aa207416d80ed0d96373438e8e4f11ce00548fb8e999f4a144a727c81d1b9a21342cd86670ff607148fb8f471a95379e6e687b51bcd38065fc85f3038932666e6871d08f631a470081191931380640e847b072e2d0c2c585130b5e16d44268e9523ed376655187511559369e1c7812e9aa71fd46a9887b1b99354e73f881d23ee2a8c2688d53048a0e4c2008a5b103a13448078d609aa720748fb86d11b99352e0568ba11a7b2064689c003004132663da8f11022d2c761898b1c94871ed43f2484d909a2a5a4f3c9e7154a1d9c65849e78eb21d445f749198ae2190c82d884d8ea22a6a3eecff10fed1b2e540875114f9144e538875114d90e5e1cb836121aa1b2c504851314c91b2e1cb836121aa39fc365851314b51b2e73f839706c243543a88a5f0a270e1436891f6872f0e5c73f82db0706446a200d0c314310e5e50489ed0706299216dc9e70ea2278a0b4c71d0a461f82015c5b315cd00860158a5100420e5c62690ec805700ac78f8169148a1004365802b05b6289479285d1071e) (q (ReplayFast.packedGroup 6 0x142c201905509423bbc75c80f507a2293440c8de5137d1286089840301d643dc3c984a10af6347c11d8eb90d92206478e8d4e8d93415451b836d1fba47922bdc40320aa128451b89cb150603e4089850b0b2e3af42bd88190cce26fa2bdcab50d3e487a250c93710ae16d449b90f70f261bcc2018113150624dc42b850b08ca337c2e38a9c88e3215c364919482273ae440e840301d643dc49b84a1100a21240898cbf1505044e20184711dde24dc25088571fba28dc87b880b06c241543c980f90af626fc29c864b069a044c2c0457b9032207449b84a1100a212420184711dde2ad401083c1186e19cc75e44a188e23bbc40e840320aa24dc2d585bd150622ac4248057232a28da238c81d080603ac23885ab0b7a23c440c884c88e3100c49b90f7103a201442483d1207611c2201c9370af6202c3cb84a11572100c2bd86cf14060e4475c912f1d991b3e49b8b7d1ddd15ee2e684038f2e280c49b87970af62a6c3e38d010f2e3ae451a87a10f3e128455c8b270d9e142c897838305fa100c5c18e111f2e32c23e3c6cf0a161e5c59384a115723bbc06588a70bf22a3c40c80210f8e0df450148a78f2e12848298ab88d9f1e5c2508ab9114e414c3cb88a709422ae488587970af61b3c54d48a7926e1e5c2bd8a9b0b7a202c1b08eb9164e128455c879f0f42229c1c78a35225e280c17e8e1108462e0c2018cb11aaa17f440c8a8e914f3ae4777879709422ae41e890f715de43a43a38d0e8af72c9c75c866f0f2e128487b8937109215ec7779195146a015c7618a808af71e5c250866f10922ae45788bdd1d7a2cec28544a1926e1e5c4088eb9114e43dc92b88ab11962c9c49c8343137e27044c0879f0f421b7c501804b05fa0e0c02185c11502215c2cd8eef09423af438782230a72209c13b857b169924e689788f71405232e87b8937114e495c4558eb90f3e1e843cb87930a9a0d841c88393140628d477788cb06123af47748c2a914f20444df879f0f421e5c87b89370a1624e459e88ab13962a0479285930bde18f429989c1130228d47558667241214ec07f88a70bb5272e59b90f6927320444df850b1d721e5c5938939107e22ac8bd8ae092732c9c40889bf0a161e5c87b8937100e24e44e58f1f1535272e54085ef1e3230141c78eee92733b0c87b48cb86ee0bf44e08939130228d48978f0d079a232a4dfca910f2e2a3a4b1cc3b0d8d24ee07b893a928f295c2f98a6482bb0e4c2e2815d1e7124de38f90f692330e3c74548e7958a1fe2458c7170da9221e1dc82c0909f0d742f085db02de193c4434471954e11c44278abc88e3298440984710041213e55a8c37154d213608180208d2b0cf4118869506751f6e06880072325140e22f87250b82140a3d7cb4308f6128c1aa87db0ded1e5605685c10f2a289c42b87250e4e20441f84795815a29741a1807f06e227d412289dd0d6d1e2e52a864314b234043218a59103228f45138d3306c20e4c315cf9f13b116de8eb8d270fc915f64a183e9128608c419f8943046218ac5b485650db5043e76785b7021e2e642c345618ac228843c589ee8ac30e544e98a0b141e158438f880b0b6a171c7984561872a274c50587af142202b450a85611b66351c509456194360e5450589ef0ac2284c2da87948ac31ebc0568561142a2844505804b13a603e42cb857d08ca0d4c2cb88e7142e18ec76f47af93de282c50d839512d617043caca1910161c9c79e8a1e8f171e2c50d89d3141e326c5088c2514320dd481d914c8f171c2c8694353943627bc50f870906a51bee1e88d7d07a229c46f28a8e8d97207421b8bf9218a1b2c2fc8a9117e22a3a365ca7317e229c235fd0f70952431485c8f7f05fa1afc2fc906b182a29c235fd01f151d12a62548a2713e228cc51a863717d512a62549127080a3cfc89744a9a1ee20843a58a5f155a12a45014353941e286c505914506a5192687380208b4b17fc432458595021e5417945798fe644ac1848a348a270ba470b44d194ae289c52a8a5f0a72444a238c97b140910de5598437155d10ee2fc8b6a886f20745568f7f19cd100640c88d885b743d401085e91ec21d6c8ae4071946228d434f801500e21704361902d1041064e3618821088e4962038ca3100e227c4382897f146501c60388193146106d600a8aee83270e544f88705027628ca038c015024a21ec5188a2700e2064c1c98aef1abd064e6498a330e0a27c2038ca270da204941c989f1172a357a00ac81d1b9a064c8fb807105b6005443d84d0802b20740c991f7002a01c416d8d53223606d420084371cfd06d640e819323ee01c416d85cd1b9a1c9c5be4071836a20740c991f7223601c46e6843b09a2403c1b685850a261694421884d03d6166c3658e7f048a1afc41282ab07aa11c41a686ed01da2d02238cbc108e215e442988df00e200546e687c5154a451c3d787ad19621474324867c8d7f207c2124585903a06d40c991f71b9a16842cb884d1f9a1b2a21dc1b50b22373440e819323ee1c9c00a87470876144c2d0884d108614b45e8880d0fc240243e1850f11cd10ee88d8dcd103a064c8fb8727036a164442b84010b4a210c42680030042206470041b5824a373440e819323ee1c9c88d85850a2617042d28843109a07ac0da86bf0c7218f40e286fb10ae10047e0843a8df720740c991f71b9a) (ReplayFast.packedGroup 6 0x16d4025872501ea06dc056829305e6282455e8a6515660bf43848297210d0bce17986cb14c10bce1798307114e1bec52943078df6295a179c6fb14bd0a4e1e28a2282430bac0208ef30096008c39281210526206418382f3078b284450a8edd1f890c1e54a8a77150e27b42cb86190e52365492a8447127d0bce21b82f314e62a4462d8a6085e71bec85c8a53191e2762149c0210bd20a0e17990f4824320540208023102e00842f491c52232040c21d8a1480830bac02580230e4a11c41b88121008202b440c81b700422e2409681c7050647ac51d4283878235f421182fd1405071e3c591bc825b27a45308a3718662a0a020c1210e4a008c23882eb009601040db81c7025a35fc3678a90838f35fc53989f714de1c2435f412d9afe0dc429985f9095228144f48fdd146e2abc41082451796479c223834d025a156a0dbc725170d0106392802308e20bac0208a95147629dc5438d4713d9010601182eb0e4a11c46a7804b0242010433780f5036e0a4c0e389fb14f224a454786530e96295c17e8b730fa1071e32585f920e906de090802305d61c9423891bd036e071c86285ed009601042e380f506e20bf43a58d7d1f76411c3e883b91fbe3dfc20285150dc210a425181db08f2200c3368b1103a202241db82130835071e54785f914e106de41086371a9e339c0db40418e4a212492a8cf91d221e347018041135e339c54d41218e4a008c23882eb00960a0c09084e1102a071c15fc8170041071e8278cd317b249543c68bca82431c94011847105060bac1b8881702421c9411786d7102a1d1c01087411a3e08ec60889dd208d0486392802308e2205c01082eb0096171c18382830dc23dbc1b88815164a11d423d8479078a071c19f8121046201a40b980130f72475c68f8ccb04761d1c15f8a3b1aa2299215fc8211fb242e20e3c33501b21dec36b412180960c1c1b8833f046201a405e80ed0242071c0d785ed0d1e129422382bf19ea2dac51343c58f1a0ee41998c570db21b5c24187470ef6069440186391046259c5cd8a770b2e2a1a183c52708ba129215fca77150e27b42cb903c8527366c5334283902e0bac1b8802305061c9436b86d5046208bc15f845d015a012c010829321b22e2420c83c50e8a332c2808306878b143c283830796d6128c2e38bf6857f02b415f881700420c1c149874505ce0ba41e24293804202b44878293078b1f241b890d9171210641e2917e883327d45138e6314b90f161e083c5218a2daa1e2c2fd12de1aa2183c7c112050bae72582eb00461004679836101d6205c01085e905e7471484a88d885d7008c2008c4f102e1922011c81300450a5e23287df0945042638487a7245a2c02023cd5b0b26111c33c8fb51e650106827848b0cf619e42bb851508ca127c22385550979008e011802100061c941e2402390221c9440980211c961e246dc83eb0046310c36c86d7088e0cfc05f882d100a16442da878d0ab24292011c7250f1236e4032802308aa1b543a387251026203c07a80211c96012c4168f6f232a20146df85910b6a3e2c1798d4f0f1a380c2688fbb1cad008e40987250f12203c11782971b720fac72580d906760b041838361078a106410b8185004201046a7904f0f1a380c80c8023214a46f403080470bde29e45168c7513bd010602587250b6a01042708477021218c417580131273378c88140479c0638ac33d848b03d6395c4ea804713bd1dde3928fb90eee2eda49bc4e3093924d61828067199524ae071869491e302fc160461f83d60e0c09e452b8a56187a443c8871049224644881ee8c3f187c57b48d987fe040c73789ee9197192c52b4437886e2952455c8130c911f1e04680890cd91b262e38916886f299c62d8a78880310042a184370f8e1b22427cfd900411f1e07584010a8610dc62786cf16ce213c3a587c7103200847ec91c48f8f1d2c52b912511b11b3e05686bf1ef62a32364ca95015a20645b385e88803313c2e686c90d9e100453b8673206246a2200c7c70801213e51a8a5f143a3e6c50147c78b9a1c94797440181d629c4529874b1fb200845778e4b08011b3e7dc8a6a8d9303ac3378fb90d92363c53b44378a6610dc33785ef0d9e3ad44278935157244a4559443781d61f1c4538436909f313c25480ea886f22ac3e385430a6617446278725126a25144c689cd14460c2453291df06c60d1c11d88b30fe62ccc7768ead183a1ab421b847f08362a1c1618f5301fa040c57d892b109d22ae3e380eb189e2d9c6bf88a78bf2339a3e3c0eb189e2a6c55c85f914be20941e88a1d1b9612a2367ce4b14463b746c146c98fea02b440c8b671ec915ee4c985da8a17012c28144a181ee03cc57544038b8240c2089c3910a9903d6201905501ea2af440889bf022628dc25089cb0ee62a0a250c40301ea2af482a80eb21ee24dc2c891ed115616842cd850b1506012c0214113a1ee24dc20180f5157a044c92b88ab20aa03ac02584a10b361b22250c40321ee1284075804b126e03d455e811324ae22ac40889bf0c7a415475c81eb0cfe14542bd86c980862a0a2bdc40301d6012c07a8abd102226fc49b8cc91b2912862e08113926e100c07a8abd102226fc82a850b0226465442b883f0b2222ac2f7863d1bd9044e777840301ea2af440889bf0a1614cc82a90f71e3e312c45540f58226)))) (q (q (ReplayFast.packedGroup 6 0x8a629387c518421d6c5d983c71afa20942068079016606347f282cf04022ef445440b3804e30843ad83c7104a13545d98d7d097a0c2c42d886909b2222c44d88ad0fe608a416780b30402421225ac7bb078e2094610830b0a9603143f98171037a12d2206c3c7104a308426a8bb31afa12f41858cb5065e0e04012819710b621a44458879115a1f6c082c54b018a1fcc25a840d081e04147c744b5a21e23e425a81048a4f0f1c14087c5104a308426a8bb31afa12f418585d11bca17fc4a6892112d2216c434886510f222b403c83af196a0cbc1c087da875f0f1c41285ff1842135425e830b0aee149a167c3c706160ebc7f282cf0419149e26c87f2890330842a18759078e30dc41285ed09aa19bc25e830b168e2c8c1958d970ce202fc91c8e6d0ad222642c885bf0a4e00144a884810451149e26a84bd078e0c2c29385770fe5149e35687590a4d18de53685f91515186634e8a7c8c1f26244a08aea8b9f2ccc55845279cda1ccc29345778baa319c1008fe48a4f38fc1d944d98552408c0944293a3b62c42140c1030526040414084d909a2296a26cc10105260a0442185bd13ea2eb41be83651c42289a268c5bd122d12d603a817085270a4c0568281103a0c741cf883d096a1bf4530871b1086171c4068361175a27d225ac0ad0dbe0f1c52d8e4518421d1c36b8217196a12a61b086e085270a0440e90b919b90a061858bf915de0ffc26886b1002a149c4bd88f9031a135479384bd063a0e7c14085d1121a19c43378e5885032fe4577874707fe443c140829309a21ac400a84d911f21ac4185831d073e12d425490c889b31c6c3d884391c46332c03384d905b20c12293c3c71bca205425a44d185261f145fc83ff11f2063457784d50e8e0c2c79384bd078e20742688b4716460cac434821711da1da439580151d42149c2a1854b015a2ccc7bf452795de0a4c3e2830b07fe3c9c5fc84d5097a23e40c684d1168e21a44768769221e1ccc02a88e509fb2fe41ff88f9031a2bbc26a830b02021fcc33785d50c1d1346149831d06c20ddc26889f71de627fc2e28cce89a3173c1bb831d1de627fc4fe85cb122d0a4e5fc83ff11f2063457784d5221e0c2c79384bd078e0a4c01280a710d22194603889b115a21dc44284d10a4e2bc427e8cb506f2034421d854b02e201d408287f289fb080427e82288a4f29cc439905489fb0ffc18e839f167243d2268caef17f213541ff88f9031a0c2c79384bd078e443c149802510ca21dc434889b180e029c05f85ed0a86351406883791646080403c822902521d6c4c2920115050a4e195832f06ee0de4013820120aa21a45788292897b269404b8095078e0ffc21344a98d3a127e2ea87f282531ae4094448186fa0f1c1858b23042e33943578bad16e23c1c4b489790ffa1bfc78d441999863ebc73343dd8b5230640f6856b1b8a012c041806908e624da1e2c83b1dc203945b4430788be15f42b680e516d22e0441d42f38c7e1e7214bc46d09f213f42ed4293913608a2110c86910ca230c42f904d07b9071e6558ff306b1056615d81a900d1026e02082931092071c92a81590b6a3b0c65c8b9f04ca0fc4129809b2166456c1b8868082b30a4c0e392550082380c18384710dfe1c7c129809b052e0564179872b017e221c1104307838e0a4c92a8041060e1c7c1f8809b0cd6056483990b305e6015c41280bf22b60ee41c9833a860f071c1498e0324aa010418383f104a6026c33590b300ae456c2e68046860f071c149925500822d9c67c8c7b102e435482c8d3b1c15071e1498849008202b440c871f16ce3b0c23881c723dd0a4e183871f16ce11c441582931a9e206414ec12d00410a4e1e280f5102a0f143cf830700822d9c415871f08e219bc24084190526120414e875b1f8a3ff449488fb24691206529848114ed0f16183804116ce20ac38f84710cde0e1c0e38419078a12064d4892113ee13dc536441994aa232c8de43c5853a1d6c6b78ffc853b0a744f18a311ece29f20e3c38706e220640108b89038e35c41e091e2870f29dc53289ed14762a1c07c85970cce2a5461986b6860f19bc02080ad07e2094c1e2815908320c1c4a2898d139a28245558a95156623d456582fd18e62cfc3e9875d0ebe13cc28d88dd11be21b442985fb02c206ea183cbff1f2e0c1c4dc8a8b154627fc4988f23070e17e43848d890fa638242ed441984a622843cc849e82b3094c1f880ad15222af42fc8abd16d600845538d3b02b10f16020825307e202b41e28985127a27145028aa715222af45578705129e1a74328864f0bf20e9459f886d16a2301a1e2c6390082094c05683c50832120424fc307154512060208253015a059c54585f907e22dac0108821102e435220cc5c7008210645594437902e470a20ccaab1a6a12021e2c66b053a3aa4325816715290c1e0b3875b1f7d08864a28a0915562af454a8ab3114214cc34e87f305a2483c5658eaf0ab617742ed8e9f044210d427c80a91a4106de04d8b17036e18f445b816715190bce129866b0136164c92a878d0aae485c53b8a69249a29b214bc0ad21aa094c04d866b24aa164c4108aab157a2a541258ab2852727b454a8a871a8e28ea141ca7319ce29c20dbca910c7a2a72090ca7f16662a02020c02305d60104779812120f6205c14180208243008c090804105d6) (q (ReplayFast.packedGroup 6 0x5c40cb87190df208ec4e48217012e024c1148274832f1c648ea8059080626d44e689a91a323a3c4d64171842e05c44e48403008105c64e287190e26025c04986f9047609e20b1c47b135a058c4e281711352010472389c882e3058c4e28197012e0264687874702e20df44e4417182c62714027806f00a201b4026806b032e32c43898d0f0e8e271404b912c82c711ec4d6871902c627248ea8059136a27342018d191351058e0b1847b135a40c42c885bb1b3226d20b1c47b135a26a41148fa4803f013c037805100da01340358197196205c44cc82cf1392058c4e6801f13720b3c4e4817113320dfc66d89c50e2a1b6422f89a91d2a26d41018fa5132226b40c6cc010f6a3c720b1c17113320b3c4e48163138a0dfc027806f00a201b4026806b1cea0632167c38b059e27321c5c1710703266419789a486fb03d43e8432f87a20ddc8d242cf832e016416789c482e305c44e48197059e271402c813b13990b3e027806f00a201b4026806b19621f1407a809701321f447ab87470e921bfc36b89b882e3013c028806b00da01bc02682cf17de05c443042cf82e230f461c84e8855b1c6436b417184520ab40b889ad134a0cbc07189a90b3e26d4600837d1e3a1ed4167437d809e01bc028806d009a01ac0c6432f8fea01bc036806b00a201340278ba3184a2fba167ccdb13890ab63fa80970ff21bfc3898711138a26e45d184e90dae31441c6877d221226944ce89cd1bf6268211cc591136a400432185b51359065e4d2819713920e1411c89b919b627143b78f8d1a1626b47d289a8853f10144ce4239832e272411bcc251349065e4078237139a025c037806d00d601440268099009e065c09d89c5053e08e45f7875b0fa908e60cb880f139a08dc09d823913690a7e40789cd046e04ec4e289b50e1e26e411ccb671322012c27089ad0b361ddc4d486030559065e4d2819704720d841c1880b0b96264211cc9a5101e27348d283c1102e268211bc237053e266211bc237133201bc036806b00a201340278ea717de065c11c82bd847610e211cc223012e024c13a8377134908de0cb806f00da01ac028804d009e257c1678bef046e08e41078067057a0cbc4e287b119961bda197c80f139a065c04b80990eb61c3c37a87930f9d0b3e4af8999032e0b3c1978c0313890cbe4cc895f059e065c04b809902c627244588e710e8e1bd43c987d0859f1b4c0cb81bd053f205c08189a0837b1ec440a874509b6110c7114197832e06f4114c3851349065e0cb81bd8e3e27220cbc04f00a201ac036806f009a1c640c6ce8517dd05c62ce85951352038c4c84135952a36545434105a1f62b2a059c4f50cf502ae05585ff0bfa21a2055c82510420f543b2886880f301a47a28b8a800b00141408c21078e209426a80ab0552009c03c84bd0616262453183ff221e23e4100818d10d2216c60388ed11c602cc3f98e8109f902ce15486b90e661da2002c3c7063a20940028e051b2d0016080831d0cde02cc702830b097a02ac01383c7104a308426a84d90fe60aa443488ad0cde0cac2a58671020a1754002896909024172059c0ab18420aa41e3882509aa009c03c84bd061645ac730837f11f20cac6cb8dd3026a152c05941058156308415483c7104a135401384bd075e1692068c5c902ad02ce2ea867081570c2c1e3832f004a32d403c84bd1842209426a8197020a1ac405580b310b6374c445887901a20e043f98733075a0ecc0de80a7045205c2068c4bd00f20f1c4128c2109aa0c2c1978025020a1ac40cb80b31ba602ac140829f14721fcc20580d0853f0c2c14080ab097a01e41e38825184213541978025020a1ac40cb80b31ba6173c3a382cf053e27ac0658d0f14e90b3e14083c7196a0ddc503429f824a0d0c1e3882518421354185832f004a065c25e80b310a622f403c81050d62374c0558cb5071604d6610828106161fcc09a80d18e66443a059c30b078e0cbc4128197184232d4140829f1e4e0ecc0de80a7016617e47818171111222e4167840b07fe0342167c3c7196a04a618e8e0481670f1c65a831d1c0a0a040598a7481a304d41c540b3816630843a38d0b020902ae082830b078e0cbc4128197184232d414084bd0a9602ac068829f1e4e0ecc0de85d502e2222443b812881a302ac2a581970bda135405f802510b621e406883811d4629d2082c30b078e0cbc4128197004a32d414081050a9602ac167812982520342167c3c7104a308426a84bd061621d443c888510b60a7c79383b3081e17540b8410586160f1c1978825032e308426a8025196a0a0425e87f3020a0e04060898915523df489c41058616308400a872b078e0cbc65a8281063a04147028aa8845337940684105878e20940cb8c2109aa009425e830b114a209c42d8869111621e445687db20ba17e425a40b380f20e7c18e90f480f30a0425e83c7061630844128d7d176613540598543020a17fc03c8cb5065e009442d886910f222b43ed812987020df45034079820a0f1c3e28d7d1766209461084d5097a17fc0138869115a0b3c2ea889b06161fcc03c8128820b02cc2a183c7104a308426a8bb3097a0c74082840d004e39f41bf80031b2e19bc3384105873e0c7414087c5218d02ce25e8281045225043e28a750792227c44287bb0a4e0f1c4128c21061601e40598105065d) (ReplayFast.packedGroup 6 0xd5e00d886880ab006c02a434f803621921a5c01b10a50cbe00d8c06863700d400d8bf285a728044ff816714090b3e8868a58853f006c01a869d0f321fcc413817d0c020c3c74f8af884fb284c4de8a5484f7286452d8bf9155509e601a831a84eb1d1426e8cca84e3005441042398e3a38da11bc5c91ef1060e1ad818306ad08a62608a6284073d144318b7a833b3d142dd88c4832f3c3c5274171949e04f65208fa5147d043e0e883b681334044034405f8fea1ff410c8a0500622a9a02ec7f50ff63a14830403b93f21c4c5414037806e00e64fc8cdb150500de7d287f913ee1c4c539403592ca00d44c480370452257201bc035131225541c2803712da00ec4ba80390b4e017c02e897c807700d44c48955070a00ec6d18950807700dc4b6805f075625f201bc035131200dc4ba8599007500de01a898912aa0e1404c8037006225e201bc039006e3bec3338970813300d44c48955070a017c4be80390b220176818803513123a144bc403992aa25a401a898900be25f401c87110e2625e44c2805d01323a547d28975031a25b204cc035131225944b48c9b12a1025e3da901680bb00d404c8988807325a401a8989245600d44c4805f12fa00e41b9838912ba0eac4a84039846e00d64b2809712da017c4be8039006e01744ae810f12ea00d44a88b6712b20c241b1834a807700dc01d90de806b00d401b81eb06da166c09e410f80ba257402f897d0e3e00e401a85c723da043c4ac8b6723aa373c4c289550136321c339870f12f1043e01c8c4680bb017c4be871f021e01742e391ed10ae26344ac83a300822bbc4c2875b12f10176087896900be25f404b896d006a00dc4ba859300ba25645b389510c3e255202ec10f12d2017c4be803700ba3c944a8410f80be25f438f809712da00d401b85c10226255442b895112b2043c4ba859b0c3d043e02f897d07463c7c4c2898d15e22fe43038978812f017c7a7897c80bf017c0cb817112f1017e02f896d012e043c374869d1d2225e20cbc097021e017c748896c812f262404b895d032e0dcc4aa415b8cba43ca04bc955012e080c04cc38512c9025e0ce805f12da00e42c88099012e25d42cf896908be30644ac81011e5e258437f8817182a260204bc19d0b22025c0cb4099813225e204bc36100be25b4088810f179e025c0f9865f02b61a64246858c812f017c4b6809711d2381204bc09112ca330c04b419d92a206744aa42038e161ff20cec3890261026601c803b0131043e4b2810f1312080c0ce4229807200dc11442378ff22622114c40518bd080e1c28954833b043c4c4819782622552087c10f12f200e401d8baf02e31c144aa410f821e255402f896d007200ec0b889850e422d6400180210dda205c4c04171807200ec0b8410f92aa00e401d810f12ea210c4c281718f321baa087c05f12da00e401b817112d216ac0878b6310ae0d844ae8965080a0d32087c03900761bfc390810e82e31c944aa805f12da00d401b90b512a2168430f896480bf017c4b88539006e00ec325858080c3006c2f98d83104a176c2ee82ab0992062c6e9405f806e00ec02f898900c225d42cc90de821f3bac4c2406180be26242b8810f12d21654030410f80be262401c803b1df625e404cc703175d025e1bd895880bf017c36f80ad012e16f43088099130a20444c68167159a25e204cc0ad0b7a2ca204bc9750c861b7c056805f006e00ec2c0857f0fe2166c4a8811312ba00e401b8965080a0d3a02fc03b00721bfc0b8805f0e4a262202fc6ff007200ec0b8805f0b3a25442ca89690b22043c4ac872308be025c04c410f80be1bfc01c803b021e05c65d78978821f16544b4859d12a2164422f8ade80bf1b7c3fa805f12e214e47a54099930a1bfc4aa837f08be1ff42c885990b3a25d44a886230db600ec3bd8cc71301025e37f8217012e2b7c4ac409792aa00e401a837f04f5025638c847b174e126c2838bd681270c4c6d6406f94521654515406d99fe29a2035cdf5142d014637f86d5158d013e54880591525006e00d8994809b11ec087401f83e61a6a00dc01b139208a400d89c900d601b4027806f009a014400f8131134d006e00d89cd003e01ac036804f00de013402889a700b209c44e2401b80d601b4027806f009a014400f89a7103a006c4e281711332024c4d680950b8e026c0b38673137102564e2881d00d601b4027806f009a01444d389b5012a26c405681671f7226e204ac095013217cc31d867c8127024c00d89c500d601b4027806f009a014400f89a702ce36cc4dc409382e22664035806d009e01bc0268051003e269c00d89c50e12025c0498361071e09f4122899c82e305c42e3823882e3006c4e2817113721c94035806d009e01bc0268051003e269c3848197042e271404b80990faa1d1c36b4197803627140b889b90e4a01ac036804f00de0134028801f134e1c241698361101505c6035806d009e01bc0268051003e271c4d3401b934a006c1b083830da2264200dc32f1332007c8d28fd307720f041fb89a1053e310c16087c916da083c12d8ccd1b1a0b7c1db8819033a006a0b1c38f09d1007e0b1801f1392013c028806b00da01bc026823717dd007e027805100d601b4037804d02c62fbc00f821702e20b4c38789c500b2273409d838082e30d846798991070626920b1c163003e))) (q (ReplayFast.packedGroup 6 0x3245b58a1500420e3c254812f0b6a2fb2254c38f13f600445458a8d0e0a33ac235c817151d041e0088a8b02820e4479b8a8d02ce1c9c54840fb80da19bc07d8813007a204c01087f5009e295c4ef8f8113f503ee02c881320ad01b653c8011151624a40368a8d01f6120454a40fb951a1fd4027879913f600445458705125203ec50a838f19020be207dc79901f501b633785430f1a004454589fb0fea3c944ef846b06c20e3c52b8a1500da041c111925501da013c25483f70a160d7a254c8f713f511ae79289df0e3e19bc2a187f5100e11ac02788130951142e11d88a28953295c4fd8ec111ed11ae3c6925510922e8403641079a0629e2064c0cb14ae0de41e885570fe20caa008ca570a162a544fd80c9020e2a4400880b9142a3e6c2354011951a00440838a910e4203244fd846d0226191c50a40118022142c54a80c9020e2a44421925517f2392c50a41078a1600443e288490952004428587c5109203243248c4f020d192606489fb0a162a5438b8dcb18f228547cd8a2c819300440648163908640ac0204107951a1e644fd8709145a041c1228ced208903260b1840302c6277c28580c9152a28547ce80110a16342c4244647945a041c67040c9951a004428588490e42191c51681070c9229e42d589fb048a0e0c4ad834d004203b440b858b01922a3a323c7f51a7e215a0b1c0110a16212439089df151207ac4fd8383152a29a492a8bdd0b4228545d08163045e191c1c78b571f4229e47018c768c8f142c54a89fb070616840f5864682c71c842858a9502c6191e08386468a17004428588131d8220fc54487f5009e27ec47b8e4b13bd142e2858a8d002220fc02c80410a0620dc025450b802220fc50a805913f633a45168041189e142a235cc4f1459004676989df0d7200445488e9114f20e8c324401194ae004454686b91da6277c1b684050f3211ac4fd40119da6277c35c8a571d2229e402b801115111ae635f8a9500b21ae235fca2d0d721c848ca8a150d7e0e8c54446bf8e42201452b87f517ba34fc53446b99676010216ac20704160b52073c0e70ad91abe7738cd916861c743d98bfa8d5330fc47e469985120a1c1ae469595662a644f28a011c822972340c9d90f4a275227bc055119913162de8843173d130e0418ccd1de911b62e28393125509761c9854d08b6126412e42fb86ae23b43b542c78e92296a0b0c5c10986402a07bc43509f21e643e682c70f960bec262851b11ba237c4678373069611b40b081df081203dc0e14341810615a2131ca7d06822952120cf9f04c624244ec89d1047609047b682fd0dea0ef43c984f70fa513b6314878308b613b2338c6710e1e263a338ca050e0a2aba2d6cde1098a13c41a580ba84cb201442182648b3b0d5405e452981c60e342d686948a3300b42b6451781c206ba250c5c30add021607a8084878f278c2ce8a7c810b021455b42f986b608ec024429f8eb21d5c197429795262c54554866f0f8a02744a0881317b6293c14b8ab10942145c28c83c70e8e2da439d81850d561ab414f912d05f2281a14fc4bd053d0f1e549866f1a1e344453a8f69088e14cc6ad83c70aa912863378bdb052e2ac45498b1515521f1404e87cb0e8e343c53a8f69192219e41e3ca85009a0f2a14fc32f078e0e0418c83b48537178c2ef840f0bea0d3a14bc7c5153e02746638465182a1b7c3cb8a930d022aa456b8749239e2c5474f8529225a12cc102829b0ce20a7c2b885870b520a5a14fc7c50dbe1a0456b8813149e2a7c04e8c150f2e2aa458a82051526473c25987490a520b1c4a08a85094214e418d8af50bda3da414f914314411a063e2809d198e30543408a07153e1e5c3e2809d150a18043529137152614e475787a7245a128434c8a7515823da486d8d5b1aae06ec78081e48d3325042e18acd0bda17742ed84ab097a293c4098ce7157d1286542894113d636f425089868d0311942b8829708be16a4596858703aa281c33482450a0a28e424e8bd500950a5e549894114ea3da40dd85330bb62ccc25980b1040e0a5c00588d28ce318e454f89411022204c5498665149e15c423688d1075e3d241a5466b94b6015c54b46499512015c52b437d87160df230cc61914fd18fe14080208c773f8c551461f8746026a307c381065d175655380591555173e1b9832e8157076c21440939402059c4ff4035806a024a00dc01b0155169600d860e8aff006c6e9457780363872110c01b0441042601a801b0211065601a801b0329128601a801b09410d7600d803506b9079601a801b03c9014e00d80528a97006c49940c38036030a2a2c03500362efa293c0350036438a283c03500363c1204fc0350036027a27ec01b006a2bf227bc0351a3513d600d923889c300d470a408f803600d404740fb806a006c07d44dd806a3b6a0a1c01b02850bd601a801b05e904e600d803502710f6e00d83da817700d400d80ba89b700d463044d9803600d465644bd806a006c71f44b5806a3df2246c03500363ec2240c01b0a89110e00d8fec87bf006c1ef440f806a319a017c035003600ba206c035003626ea205c01b13550f2600d84f6878f006c01a8e428767006c33842ef806a0bba005c03500150ebe01a8850871700d442a4381806a2bea1bfc03500362ba21bec035003621c21b9c01b006a21b21b1c01b10b5) (q (ReplayFast.packedGroup 6 0x25455587271ace215c223908280b7023c02580951556282402d84370e3617041328e2d13da306c5508a65207225fc1b087af071e288c88f9081018202fc543859b1b0215a2060c7c5150e166c09f82731e5a2a1c2cd8945065a0cc45ba8ef70fe20f3c203864109b5016e21b871b011e012c2358a3b00b616ac74387af16c5016e4a280951556023c4f6843718362a84025846b1476299481c8da714463b9488f9081150e166c2e0854300b619fc796899f06520cb428a83cf0182359c1978447096a1b1a02dc59b0fde1b1c36284d30a76016a235c343086e306c38d808f04ca16ac6694437886e11ac047804b0087010c66c8ca70e3e1a2221bc46b0a16401421b450b812a470c54388171476299404789ed1866008225dc849100911ae04a8aab156622845fe8095011e27b45048a6507062af417e8aab15661c0445089451ade1f4c3af90d50eba13cc40b8021224219140c884618a36015447042bd8bd2210c857408f812a2aac230911f144611ac53282bd0722044c2e28543011e12a673b8ae70222399c249c50d06b6075c048408f95662824543809515562514393808f1579118615e83910b8a025407181f9130608ac7a3825d08c111ae5f182bc886f025416d8817232d0af621b82bd012a1c9c83944378e3e0af651d8a090a9a477c1b0839314460af454391871e9e2aca15ec54d0726171451d8095100a0d8421b8abd1086000c5288a0914ca288c18482bd10322a5215ec3a71c7630ac55982bd240d10de04a91df0f8a10dc79a44418882299205ccb5904ca16ac0568cf8812b1c9405c85b51e5e025402043879e5602b204ac0b90e4a2d5c5ac8aa1070e313c1c789ed144640ac53b8095088e100c92a855c88071c94747807c812b40ac05c85b50e4a2d641c38c4f20722d5c8048aa1012a3acc056851524aa22dc33e438781721c942da8a3b23be09947258a230612282405c8a650e4a2d5c1b083a708fe2aca05cc4a90d920e1c25480b9080611ac3589081154228ec511830914ee2a1c4a2800309263aea254c0410807100c1c3446b870e100c235838f1446313c4f68a8714ee01041d18aa1180a000c249d25510322942235c38714ca313c4f68a870e4a25fc40386e114ee212455080b91446301492a844190321b3401043878e4a0e1c2e3816310090e1e1c38c4f13da2a1c55090390b3611042e080ad179111065508387189e27b4543872510ae288c79780ad14ee11046024387870e392c8d4438794762a1c4f680f914ca334c2e383870ce6496c51144418bda39ec92a421385be084a12dc20f04b50da656a8036859f110436a41c58efe3642066c38303dd01ae0358e02818b0314066860e80d72064010806b21960b3c0e2881d10924034001813b06d101ae03588151dc501ae167881900420f0423580ad000a30dc035905b071e25aa235c8190042071440e88491b4e0404035436992b641fa0e2ce0306d20714235806b100a04ec2e080ac88d711ac86582cf1f364032235c1c5232a34f4701436986d211ac42782ce88d71d1c2358a9d0eb62a5c5af804088d71d1c1678cd10eb6190c53e836900422d7c7e18b6a838b07141b4c8191c05071631c8e030e3e12ea0a5ca6106de28da064c05d017e032401c87f511fa20444078813020e43e445f814b15062ad450f8a91154e1a7c71e414b95c628646828a5a8193017401c80c910821fd40a58aa704321fe20a5c10701c61fd457190628193017401c86210b221fd4408880f0ace03240a584930a42120c3538ac70ff1052e08380390b221a6c34881cb0f8e004c0a58cef1bf9041e1e38ae318d903262968f55125d01762f280398fea00e42cc80c91be640bc02e8e691b75016e3f7830d061e1b1c005805a81931fd456081070b22032422f8dc50381041e3fa8ac11a1603266f987f500ba36ec01c85991d122a5a02ec0390b3227f43fa8ac11b7a03243fa8dbd1582038c2c8856b0fea2b54560845f00b900e63fa8dbd1582164408380391b76038c2b5845f218229f201cca2b06d200e47fd41ad88f2148c25140399e5e1c8c01c41078fea2b046de8591019236ec083804f0e463cba083ca8313f246d452a40c98b223f2c4a4892b01c6384c88889830ad606b4115845b00d1013e53e8e8913f100460278a89020e11ac4ef80c9004227ec0088a8b14ae3b041c18c7f151e203c0e2446b8f8a03244fd80111516295c63f8a8f101e2a540b3905716ce2a320e2cdf91529032640b80c8820f0e8c54840c994ae032450a801115162a3c40981c5152a013c54489fb020e2a348ea8a9101ea35ba064c81300222a3c54a804f151227ec54580c91522404c4fd801115161c148ea8a8c819300445458f5f13f5013e337846b0042000c0648a91009e277c1c986d0809f1fd4064804f152a11ac01089fb1c82295a235c7f50192013c54a80111516295c2358a1507a2205c61b8a8e88d71fd4064804f152a2a4409d8a8d08d6041e4fd801115161e8c48c8c1f145903260368a690cde004454587c501922a540b38a8d01f7212471640c993f6295c0088a8b18fe38ca036c06d101e1fd402789fb00222a2c5478c7f14ad01b654a85430cde49540368a2d00222a2c4fd8a5717f22854064853d151a307c3d18825151e0f0415f40c98a86026a036c66f0a8601b407d8a95020e277c2d0925514ae) (ReplayFast.packedGroup 6 0x5f2023c06101e604ac0a087c50a8602b4008863d008e413c3018543165e46f4035c67b03d60652023c1410e4e150c05680110c7a207430185cd1c96011c13e406181e604ac0a087270f8a150c0568011036e1ac46d9836100d642d431e85330c0620846f285db0bba0aac264818b03f6099452e891d141e44a403042658c7a0f44202891113de286c583806104e60d3a0fdca0b17f2289a035c0f30a8604ac05680110c7a180c0fd881d036e36cc079812b02821f1403583610a8602b4008860304ca00845c4869516d60c444ec8e4913e90996358863d0a66180c1cf88211bca176c2ee8265055613240c5890913a215fc1a7868104e712cc01a42658a6616840608555165e325c2698442836f03cc0958543015a00440db860304e6409a0dbc0f3025606dc2a180ad00222074132869504f50996079812b0a8602b400885330d3a0994618827b804209ce09a8d8284cb03cc09581b70a8602b4008863d0c0607ee4ea8c97144d06de0a087270c0642d4847817d902e09c20a0c543015a004431e881d0c06010404d90b3124a0c240a0812501d6024c1b2863b02ce09141d38821126220941a387630ec20f6420884130aee0bbc33e4141903a14cc3018b5322b504d640b801482571c7c079881d0a86180c0958041174204d468c827c826b1c7c748847b1e3a2c9437c87d71b0d04ae7a7871f01e620742a18603025631ec04d881904f641f49268010825720742a18603174209f4847859310320044604846501ef388c138406b81e6150c301806b080600442998bdd1d9501ae079860300d62fe468b40f38a8603cc02080f6824f150c082c81d013503de07b801101e62a747f18a9681ef03cc40e8543024503ce2a180f301ee3d3c05640f781e61c9c07b8b57071e285c52c8c5b002103de51781050622008407b8a170a862e8454c8127102e3352093ca2f020a0c44010881d0a861c9c07980f7142e2e84056862d17ee318c6288f9100d2338c85a8b570daa1b5c22a822f066a05e449c81fa820b150c39380f301ee285c5d08b571faa2964517840506c20d1a07bc72701e62964517840516ae0d841848d6108fe3f52079c0f30a8602b407b89e1209e150c5fb801114f6296478488250cce285c1dc80f9145e23c490b40f78e4e2e443688a59145e0e4c89140f394b203dc2a18ba101e6285a07bc54310322e840108281142d03ce2a18f08812b12cc25582870c1d016e029883f1e3e016c4a58b0900b222aa02dc05300b2016c5bb80f3012a27ba079c05300b2203c02d8b7701e6204c85640f38b8e2ddc8f6872500b23bf402c80959026213202dcf1f107e171c404836123da1c9437f8811002219bc02c8813101e008407a805b0b0a025431c80b901e62a8c5008aaf18fe2ab2079c0b91ec641b4692917d08ca31fc2c680ed237d02e652f80b914c102568bf917d012a02e679f8a5c812b41b48a8916d239e1d2463f8b0f01ee274202dcd430a72247c8bf917d0abe1d2479f8c73186227c2029c0530172475402d8095017218e4732908080b702e402d8f4f07dd025608289ed0b9a2a84029805b01722e84511872714ee0254543810114a2206492a8046812b04144f6805300b602e45d08a23012a3e340a080f2820b2a84029805b01722e845118a770882004492a8b308173014c1d1805b14ee02e48e98a87015a2a8445b925500a61c9c08240b980b602b453b80110a6602545558ab30d3a1fcc05c805b015a495453b80110a66049a05cc5b500a61c9c5118857216a02e2093c0530e4e016c76b8309172228ea029c05b14ee02545558abd00a6049c69b8ab3015a06dc380801124aa282404d911f05a2367a093c0531e9e016c04d8a23012a2aac88f8abd141229dc0298387002214cc4a28ab3104e483c0be8997089203142a28a6480a7016c0298819013617a2091c81901360b6a082c05b14ee011c33d85cd086627b2047cdc705f1014e02d8a77012a2aac4a28a6500a6023c5598a090136447c5118d9f0aa61512047ca8700b629dc0298597011e27b2079ca3b240e3292047cb6714461c7c532805b07de2af453b809515562514504911f09fa0ddc51d88a3072208ec3ff405394ca2af404a813500a61e7c2798a0911ea2de2029c0951556016c53b8a87002203cc1f789b3018204d42328a65157a2514047834b0ebe014c559871f02461e4c379408f812a2aac02d8a77150e004407983ef1366030409a8abd11a2023c3af805308de112435088f50d85014e55e89452086014c5d440f3889617dc63740c18bf6155c0c485dc811f234454380110cce03b409a8a6500b60fbc55e8a77012a2aac4a2832f018227b40478a3b23be03f407f84b505ea30c43f98ca507be0d1421140c1865e0b2c07982f506fe12d43d084070fe60b5428385590256049c214408f80b62af453b809515560e440478ab308de2d9c22486a1223e23d4363408f957a410c38082f880b7016c21b808f0b821c9c132405b886e016c1d18aa080b710dc02d8ab3011e0254555866f01821644504804b0e4e1c1442b90af223e205c87d920f10722ec2060c0c1150e016c5598095155616ac337843714121c14047804b20721c9c6578857057a09cc40b81051b0a19fa139c5ab086e1c9c42b8caf057a206445b40c18b82023c33790390c8619fc28a808f0096282402d8ab3086e))))) (q (q (q (ReplayFast.packedGroup 6 0x29a4385802d1519047e6319190814f0eec185837b181e0cac3fc83ad220e1094776842304de063c16281b3014e22ba073c0e713f6004454987f9184a336c3858a8b1522063454640e780222a4c1c289fa805b1c6479785c30b8240ec247845f0db22edc01681c101ce07941178211041e047c1cc8feb049620640ea8be70cca05d41db81a503b1092e001824a83cb039c38c8bb7005a070479785c30b821644247845f1ce6427c1ba895281cf1c645db802d0ede07043be845f241a07940738e7301ca427c2b6881b0342098485e8351082e1ed47634261a3ae0a52073c7191e5e170c2e0845f0db208bc1ce402d8e323cbc2e185c108be48345db802d16d2250c2b680e501ce0e740f240e78e323cbc2e08bb7005a2da422f920d128615b407289130b861b6410b8561102632a4585402d8e323cbc2e1804b04fe170422f86d9176e039c11782610e6e1d04072856d005a068419d80bd0dea0d541cd427fa076117c38c8bb724a2481428091c884c31c6422f86d9045e48345db84eb0f1e15b426f92050105039e38c8f2f0b86117c90686d9176e08cc739826109d61e3c07342618e322edc3a086f48497293c50689d71b4a2912114c0390ff507ee01c8e0683ab36d438c8e5305d21be423a847b12d6117c5db874720763cbc3a085c30f7e1df40ea822919a62bbc2b041d59d7e020c0ea41e58e321ffc22f920d0e321b645db825504663cbc2e1804b03aa0394041845100d1075628c833a810f1ec43f2407183aa2eaa022c0451476016451b805b03c901161258087146620742ba83a3049607ec0438a33103a15d403889f1008a27545178a271c820afa125d02b03f5088640e805b00b2140a0fdca29008e28ec02c8041145201144ea804700b628bc2d08a3b00b228dc04380ad145a28cc1258a3083cb28bc4098a2713e201144ea8b8911ed021e04381e500b6011c51485bd0cde289c51b804513e224544bf83950ce60f2451841e583f6021c0f28a3b144e021c4078a3713e228c438780f5206631ca0fdc0870082011425b41e5808e28a440e80fa810f011402c8a3b008e28a409d8e96808b021c5058045144d021e0fd808708da2d9c3938161216501160f281fb1002021c4b581fb1462011451d8af11e2907ee04385c503f6202a022c1e5100227c4518822300b228dc17e8c7d010e17146798a330d3a1e6438786c704fe34943e98447008a35ca0f2c0870b8a2dfc4028a2714161c9c7698a3714622bc451d8813010e17145bf89f1144e20143938a3705fa20241b08334810f08845188a29008e28ec02c8a3700b628bc48a8a2703ca28cc056862f0f321a74516808724be14cc4f882d105fa3abc4e18c170d8e156c5d48d250bba176c74f87d30ebe029c13084f3086a18cc46d41e583ca33ca110c6bb03cb28a415e8a2d008e016c0438a271476016451b89f105fa0e4c5058361024a245492f80231462088c3878335073e07941e683cf065a112c110432d9452011c51d80590726008c518832d0d4628dc4f88a0b04461c3c363432d86c20e4c50589f11452011c51d805900b60af492f80231462088c48a8087145a14cc51b870f144e07941e683cf068a0cb43f68507132e1b1c35080c4868b1fb418683250a0e156a0f2ca0b13e228a40238a3b00b2008c51882230fda28dc4bb8331061a1c3c111853315fe2d244cb875f03c90cd65138a0b144a2e248f942bd9452011c02d834483f70e4c50582bd147607ec14086b683f70af451d85c5144e0e4c50581fb146e2bc45188365066a1004311877a86cb0af40fd85c509750af640882bd0726282c4f880591462203c7a88a36857b17141b2845f05790d960fd8334868b0e4c40c8f70866b2edc02041fb80b228ec0238a290b8a28b42a688050726210c51785f303f50ca63be8e750e2a08c46ee42ef9eba29d2079d08b246d0006004800101e50b6e2d7847b0e3a31a461481170b150b561b7840505971fec33b8424857b2da4070856a84f71c8c22f85bb0a5a21fa13cc4ab0bee176a132c1ab008e294c40e8a59063a000c010881704ca40ac13842659032251a0d5c81d035609941d183f102c7058c59d42658746099408182be84cb06d40d58fc11cf506de0ef8409084906ae0d58047036e0e8c53941b78f8a01020d5c047103a0e8c129419597f2294a0c5ca55145627e41e08f84814b02941a4418980ce06aa023c543008e171c0c489170081062602383a3103a150c04d81890042062c50c8a1f1ae2283a0c5c63f0313206400885f902f905067e6809a825700a4012855a824f150c8278679091614546168f32820b274461a89f481e713dc227406da0aa325c530406b897a09e2023c1050f8a011c40e80f300da049c0088141071e04ac31e8603168a01aa0a0c0f300da049c0088105008e1c9c31e8603104a0f445c88d38824f03cc301881916d60082036c10501e6150c0938d4b00d9049e0798533008e207430188250772049c507838f067602fc2ab812b8b2232ea093c0f30c06150c2998105008e21ec76541238b222f2a082c54301e6180c0828127103a0104091909920f904162a18105008e20740a0812b10923b420a0c81d1a6d04ae079881d0a8602b40088041124a3a348ad4061814e06240b7404781e6180c0958061008e05045b58a5514ba24742408a5a8283008402380f30c06) (q (ReplayFast.packedGroup 6 0x9148a987050ce6296a05cc07f0142283c3ca80b900220164029804700fe294c52c88170e4e17046c18f2f002902e603f80a1102e020405c41358b82010206dc211056101fe03f8817014204d404083511cbd01fe06d805900a6050c40b81350d62005403f8081032a33520a1c3a301b505068e6805a81b7028409a8671102e020468e807f026a204c0b3805280ff04d440b80a1155a01fc5578c7f140101fe1d1881701422ab409a805900a61d4406d8a7f0102011454c8d831046015c00883d113ca01fc50d4135868a04d40a08817205600520a0c817002a011c040804501b6028440c892114e229bc3c681430e962844539881901b602041d18e4b209e2e7209ac081008a011c05080db102e04d40a08193103229a44908a7114de299c8518821104638ec6bb87390bfe0f4c18a83348327205c0408135014241b430388208283011c05088170fea021471c908909a2065476c4135808e020402280a101b6205c410882303320f4c09a88191c7229a44908a7114ce428c39c85fd096638ec01a834e826b208c41083b90bda2bbc0a085c10dfe04d440241418bda39ec50c41359c3e39ec06d80a1102e02040228a7d1a2a278c421866a81b7028440b808101b604d402c8053002a050483686ff10422d6440c8dc08283050440b80db026a016402980150142064c37f8b59070e06566c182128327205c09a80a100b2036c0298141002a350c0c94141902e036c09a805900a6011c05080811a86011471c8a6f13ee1a0c5364135868a205c06d8015026a02846a180811a2a19c40c94135902e03d406d835114e600ce4fb8a6d14a600cc6b740db9b660d8406d902b103200440508817010201141ca88130282014c92a8047124229c453789f714d6294c6c18bb5074e1d6441287f106260c541ea810f866a176a06dd02b01b62064725802300a6495402381951421036e2dc891705d5028640b80a1036a00541a240a1814200b4109825300b2014c410810f04a6016402980db0be604d2129c81310323d3c087805301b6205c040801104e2360c25f8ddf1b82285c29c869f0af1043e050802d0e3e020440b80a1183603d402d85bd01b6202c1ca80eb0506283c4fa921914bd036e05088171026014c12980db021e084e40c801081b71d1c00a871701b5043e40b88130142094c60d80810ba22d9c07a85bd00a60c741cf8673197e1c7c13888230bfa17fc1dc835504e61f1c14991db0836004c109810e86ab27d448e8a611bee22041ed42739026014c05082531836020402288170b7a19cc5b38cbf04e217fc2fe882301ea0f4c1aa8ab5127a2a0c82a8aa7069e1ef41398b1286ab204c02988170142094c60d8081008a2d9c1b885bd0ce6208c1e9840504e217b415e81fd01ea0e7c1aa82fd1e4624345018fb3003622b458c43558fa210a428a81db0721094e4098053014204ec07d41b5805a02861a88345103a294c40b8a711032028492a8ce714e62e841aa40a18102011452988171032004405082531742245c0da8a1084a7294c129881714e203d4539874b18e627da129c9f7079a284409d8a730e1e094a1e6ca5301023e6c022409b9742026a050c05b008e16442d885cb0142299a1e4ca530bde29621ccc213206a0eda1c8c5bd0d25020640c808106890dde55780f5234e2ab21b2c12700a6016407a915320ee41e45d49164824f014c02c86710baa2a8c38489fe81030ddc0408127102e0d921c3cd43002a2a5c54c89fd0e0a064a1b2c015103a0044645836486ef207404081271f72049c3908d8a86cb360c09ac823142e0f4452c4081824e02041b28377200a296c09a8aef14310dde01681268303257c0c083b686cb049c0b18127035602042de8a1914b62a8c26288571daa2a9c37f89ff026a31ca040c3a3024e205c1b285bd0ce202021b2c6b1002a16f460d80f506ca0206358801504e217b42b38823088e0ee40408bf486cb207435886ff1bee11c41418aef143d0a0e57791ae84a701045364127902e204c029804710320a0c09383650b620ddc0208f4f04a50dde023884318262e7c0d58a1086cb014c92a804714e2339c53985b50e4e215c1aaceff1049049e409812700a50a0e40c881306aa014c02382830c3e2842141c8191026014c0238355050629c44fb83a314e63d7c02086368507011c1d1828286ab014c0238a7124aa0a0c0938bf914220e3c09d8d3b104a29b41dc87211d7e0b046668fa11b1a1b4477a4127808e294a074c12701d10d4602383459026014a093c5ef0a86413c6378447024d008e02c8022868300845274335896612ac30742a385460ba2196c35b03fe3e82174c34b1f9d0b2e796832e814b02a405242a1871a00346ea82a083cb09544c18b6501a907561e082cb16d5063623b801281cf0c3c1c5401181ce00440c68a891526079474a81d485a314b42d781a6852b16fc1c6892a84df428419d4175951a2a4400882951525039e52b80111526039c0ba826e857f035c041839c857b1d0c1a042958e0e0792073c0111526295c0f280e713be326c0ea427f8fc61a2c3f2426f951630944fd42619ac20c24741424b8a5a1c8c3f041e5831a00443fc8a9283ab29a44fd801115261c2c3888a8d005a2a2a0e0ccd91686393432f8f72831f00e43fb418d80222a4c4fd838514ad05d60088a9314f227ec1c28fa50ff2) (ReplayFast.packedGroup 6 0x1b41c986bb0172350c0758081008601fc01080ad0022006402385331862011401e836504762cac0768d0304c5006600583930d7602e407a803301d5002e036800b00320e3c4b580ad0046030a00cc00b0032016481580a08033012c00580190442010200cc0431f720102005c0b900da020403f80210016297455189e5003201141b68a0106ee016479080528033002c1c7806d1546010c00c8053008e3d1c537401980da02e45568a5d00b203d48a8400b80da02e46a1808100fe008400c80110016150c02385ef0a66014c02c80f500fa0e3c1968127016e07f40ff87c90306074c5ab841d058618f43f983191ad2220c0dd85db02d610d427c837c80fb02e400c8011001614cc0368d4300fe00846188044803302e4036804300fe008403e881100a63d1c00a8361071e01145c48311068e3f6442c400b8ba2002c08285c110ae1bfc39380b901ea0e3c2e8806d1a86010c03f86e70dca08ec2328b2b0f92425c0e98669200e00640b34105817229c45298a6d13ee030c02c80f5234e29ca005c07f00420114188806d0172350c1b8811313ea24344ff8a0307f2041407a8a050ce21d241a382471a5a14fc2a0800b119a1b0c26389a2822701fc5c4837100fe008473180448143014c05080471cb502e603680b9015a203c061c04300fe00840898052817302e4036902b025a030c082c05900fe2e24021805300420114188837101021a545838104825b010c1c7880f1e8d030e40788150186014a084c0e30b8a0e4c2a6804302ba01fc24c8e13067a3ef42b740b99c96042440a880f008601fc01080530172044e92a8047237504261c981090da2010c424900a821301fc022806d022600840218393010201640b080eb015a00443c68e031862042430c85930bde199c632867b01da02fc0ed85cd02ad044e0218393197205d440788488213262c53740fb81be331204dc29b0be2177a036c06d013601645b3882a81d31cec34c873880db01b404d89f9136e29540408059150601fc7c08020818701fc04080110be631ea050c053008e010c03f8021083e054204dcb6701360424415409b80a6011c036804314ce38b4084884880db026c050805901860044040864301d229cc2f7806c81d302845b3808100fe008407489db14a63e044fb40e996ce012c06180110ae202840218b67209e020438f86430ae2010c07440c39022026e04d80a182120284021881101f50286084802d200a01fc5b3857100422e240968011200a0114040807f004235345b385710e3e0dc448282408103030c040838f008601fc05081251af604bc0218a1713fa29640898a9d00fe3974010412f80fe0084061838f008a0c4402189fd14b202841c1812f1f06010c52c80a113fa0e0c022807f00420c449138346825f3f5461541138186010c52c89fd00fe00840898a9900060e3c4ad8044822701fc010804300b2014c089810980b204ec02940c38086030c0a18a9c8187042402188ff14b227f403f802105fa2a5c0618a7b07fe02841c1812512f6160c2118a1707720b04621821704ee08ec59581e103063632084c043018629ec03f802114b20ffc05089fd070624b4358812f1532058c54e8e9d05fa1c247dd87d3084610a40c88fdb099e0f040ef82fb0d4a44dc084412f808601fc010812f02822a72097c8c10f8a04d2061cdb300fe00840218a5907fe02844fe8383125a2a5c0978a990e0a2cfc0ba8a9d1d3a0bf46928fbb0fa610a40c880c309e6077c1b94175808601642da8cba825f010c03f802114b20ffc05089fd070604bc50b83bb08460bf454e80590e36014c5b1804714d504be0508125025e20aa0b3c98309863e820b1c0430287016402980471e8e29aa0a0c12f0005044e0028a168143010c02d804313c22d9c08980a10046010c0898a6b015a0044299807f0042028402c905513fa2a6438489e10726296417e892d152e1a748ce83ff0f3231fc59f803d14f6380c3f987d31eee349417c86011d5e44dc18c84cf0ebe03b425e840d0816236c0ee81c28227028402189e102c20202050c0a100a502e608985c5008601fc0ae80e303f20b047de8b8c8143010c4f0804714d6171452c807f0042001450b839308da202c54b87271ae24152049c16b07610206021805b80fe344a021c05b008e010c03f802101020a0450840818086016c40e861e80870e8c2de805b103a01fc0b1808100860d844bf83f10142024c1b58383008a456c0fc84ff01c63ef415d825d0add028682a83831409010e02d881d02c6010c4bf83f100fe00840508a05154e2abc4a78b3f0d3a24f482a83c107fe16f440586ff010230dc8748fd918f6109440a817509aa17b40ef801b057a027c45681fd0f5a0a3c37283b108ce12f2050c3c107fe39bc0494043814201fc0108081071e01145c48f870726058c02d9055127a28145538a61078202e40218aaf084a0bdc0a081df1fb231ec3d684d5013d02e603f829c814301fc040838f171201141c9802100b602e4050818a817301fc0108081071e01147c3816300b6207402183f118a6024a050c62b18a63e7c4e8408182c6016c03f802120a243d4040897f06c221344f78b4f141d020602d881d0356249203fc081017201fc050881714be2974132805300b23cfc53040b980fe02e402d804714a616f450780a114ba020440b804513ea))) (q (ReplayFast.packedGroup 6 0x47e436a86d708ba08bc034807f00060614184830f068203ac088835f21ae42c41ce86390bde043a152c0470a8602842c880f50eb202dc15281091fb60d84254836a854b04241ff828a808f049c19280b7008e17bc1cd404780320c9405b8047021201ac07a8747091610cc14c82a505520fdc3a780c30fe21d1c2aa844719fa1fc42aa84470aae1d1c7ed8361064201fc9058b0d07ca0ddc0cb43f78fe20fdc0cc8e67022223a41b0812d06be08ec11985550dba09da245c7f109a61552219c0b70fde10be409843306810c9602381090032049c07a87590eae180c5fc81270c0601ac07a807f009a01b4192812d01d60c4c2174047808e122c03f801901ea02dc40980ad093e02dc3f7806b0682065c15084a70e9e10ca253c06b18a2030a24fc4d509a631ba249c74f0e9a0cba245c30b0682120640980b688ff0154477876c808f09cc0568109024e03d408987590eae011c1b1887917ba180c023812500fe11fc0758315019e319223fc603064b0e343f887ef1bfe155c412832500fd11f62be80b71a16106a238c6030aaa111c6f4442f848a1fc42ab85550dda2094217852688df164456681e888db1fc46e140198d62074c00c828a8093002c036804900da11ae122812c80930124228c7050259110e3f481e883cb0e3447482e5198604446ae81e4886b04244bd812c8447088c09640198d62074c07a869f0eaa00643a9843508832c7c1cd4435886a03d221bc605178d10d634f84338fe2049c0898143073617bc20f43fb861638a200cc6b103a600641cd430180fe03ac1418c2e80331ac40e9808100320a2e4098340812701fc0ae812c803304241ff812701ea1d543a98113003218f43d487ab0e5e1cb418085f506960dfc0b585e30fe20ed200cc0930d62074c417810907fe0e7c093863d01ea1d543a987490d3e044c1fd873f00320a2414585f501360d5c1d488b5086a450c03e8c4903d60e0c8cc43fb82120ffc093863d01ea1d5434f81130e6a10dc57a83fb0bae0ed418c831706690fee093863d02120ffc21b839f0bba10cc3f94093821203d4358841d03a61d543a9869f024e044c3a3881302860e6c1a083ff012620ec2f6830100321cd421b8c310bba2bd4075816b08660d741d683bb00fe13fc09683fb00f910de3f885d90769006639f85db051614fc00c43018f521eac39685df02d605942e740938212204c1a0839b0286049c1dc8835086a00341ff87550ea6044c21b832f06021cbc049848c86031d54089875307fe10dc1ab88b50e921a7c8a184ed00fa129c62481eb0e7e0e0c2138289060110de57a816523fd10d6084834107fe1d543a9869f022601fc1858435093e441a21ac3ff06160eb4883831b051614fc25e443386820c5c019441f883e12cc2ed441f8fe606ec18b84bc858f29841638a5e883b03d4061874900d5106e07a874b0185106666d89ee84f709ec848921288272c745998053862a0cd4029436b95a603ac1b5812c88232ccc036440d82222b9c2498e7688171c743ff44038f9a133c3e942e599860b94474440183ea0f1434940538fe2014a023c609008d0e4e3848f7683bf077c1c943ef8ba219b21efc5d110350f6e2e8866887a7174431a417f8ba21992008c17f002105ee0bd801082ef05dc00843cf8c3600421e6c65b00210f2e32c8010878f195c00843c58c2e00421d8c61500210e9e309801087471844008439d8cc200421cdc8110021007600e847d10b909964088264872b17cc5b540c18a6603021c9c64d12750e46032852a871f242c0404387a0ce02da03cc5bb00f10df626584fa84f314cc13c40c5804a03121bbc38d083108de11b849a805300a4283436d805213821b2d0c1015906b638e81ac82d31ecc0b443558e321eda1a8c71924a10d161e3806a8297052c061433d8c52135a01dc03b015901be03780ea865b480c03f4311a47a042217dd22906810be68b480b685ef45e407a42efa05e049a175cfef016d0b86568808085832b6403f42bf89820422158cf5b14a50a762f580108537042c581400b80163c4a14bc00b057d09be005826e851f002c17742838016244a140c00b1ba109ce005906484cb002c14b42638016309a0cbc00b032d097600585a482e3002c0b8405180160142129c00b1cd50276005809c8483002c867422180160b8210cc00b120d08460058b048237002c08d41ff80162e8a0f4c00b0795078600585d283bb002c10c41d3801647da0e1c00b21f906fe0058fc8836b002c75841ab80162b0a0ccc00b2265064e00590aa8317002c87c41838016417a0bac00b216d059e0058cc082c7002c86341618016412a0aec00b16c105460058dbc8287002c5ed41418016389209dc00b073504d6005839c825f002c422412d8016281a093c00b153d044e00589408213002c53141058016212a07ac00b156d03ae0058a388187002c55d40b98016211a05bc00b157d02b60058a848143002c5604081801629d203fc00b144101f600589ea80db002c558406b80162aa202dc00b158d01660058a9f157e29d4301881705c1014e2ed85e1037e348a023c1e90cf5011629c8f010bb9010e7f8908c808316a42b4403d816212cc255806a8067002c4a08a4f156e05b40b28334804715f41e24021902a004200cc4bd0135002e021805b00160e4c368800b0032058408440198016) (q (ReplayFast.packedGroup 6 0x44c0e5862501e20a64035825303e31d4c0df41cb81ea0204084801d02de02da0e2c5ed076207da033c06700c60f4a08cc1cb0232071407880b7015a02042f68109003a03d40b781f083ef02dc0f8cb6b0363084c1a0416f8a62044c3258b6b0682070c5fc807f104a0ee41ea829f110a057c2ee85db0e621fcc058816f0362249c009807d05be0e340a2833a81e302040568109003203d408983b10c4a189c40982990682192c1ff81f100fe0c2c13c80f083e308c43918922838b072c0408119015a14c42f6801901ea044c0e9806b04a60ec43a987550c9606fe409841f0681046600e80190232074c11e90f310820b4208cc01d00321d1c08c81bf05b621043e1824a837f007400c85af011243cc420852d034d046600e81cb010217b4084801901ea1d1c05b81f70166046400982c30442070c0df82e305ae1c8c0e2868f0fc506fe08981be83b311946d441c58586020408987470e4606fc17191fc837f14cc0af81a18c9e19441b981be823300643a3801d039607dc05980b70bda04240448119038a06841e984e70442070c1af825b0db506862f681a0838b007408c81cb003202dc2f68109038a06860f881a103b2070c5b58340838b1c540fb80b3038a0f4a0fbc5ed00ce018c1e981f6847b16bc28441f7842608820e5c0a5003102ce1d383c500d10296310801904f6074a00ec01d0426007424080b3010203d420d8015003a0e7c084836b014906fe5ff829e814b066408485f90eb214cc07581130e8e06fc412806d07aa33f414f8b1d088e22142ad80a5066a37ba0dfc75901d6044c084882507aa06de14f8885082505ee0cb841081e314cc45987f30d5a1ccc25e83b4803b007403f834101e2001405b40f1873602cc04085330682007403f86b50682042400e807f077603ac1fc819701ea1ccc1d6401d832e02cc040801d03a6094c220401d86821d1c00e80f11d42036606c812c81e3065c0598081003219bc07a80c30e9e1d3445980eb068204241fc8197022604b41b582fd1fea03c200ec0eb068204241fc81970166020400c866f01ea044c096836b003a030c3a7874d05fa0d1c11e88b301e3400c4b781910852152c197888f070203c48aa401d825a0d0400e80d9837e042200ec10906d608bc11880eb0682065c0598081003203d419480b707820074628806901b21dc407680bd104a17e40bd401d816e1d1c67e871502120dac09680eb07f2044c2168457003a01a40568185053e1dc407e8381047a0d1a087c5910b4e16fc056877300f9031e1c8800c816700643a385bb0166074c20e80dd1082188447e88130a5a159c34d856903520d0422d8453039601e40ac81f705660adc08480d7025a08543f587e70dde06fa059c01904f6106c2f280b6808f049c64b810880330064059804700fe1d1c03580c704620ab2063c0f5021e02040638341036e049c146841b0186021405b8143073614cc1cd811306360992146c019021e020405981b70e8e01ac13687150daa111c14d828d0e2a2f3436a80b9232212442418bd6853701ac3a387150daa111c0db8e9b07350a3663780ac836f049c30185ef073602da063c10f0102049c06381b70c0612020dbc01900d602cc3a381b70e2a1b54223810f04da1554040426d83d20134050404782020d0402381b788361202023c0b30032011c087810106820204063812d036e0204093828d09aa1814136428d80d602040938b53009a01f20dbc081024e02b40508531093e471c0db826d8f8a044c301847f133e04220dbc127022602b41398eba816702cc1a080f500da043c04080471666031e2998212816703d4023810f010202cc0368f5d073502ce1cf810f0102049c05b86030441015622c86d4808f006403580f50e8e011c03e812d0536031c0db805508fa11ba02ac109024e07ac089805507fe101c1a08813054a02dc3ac84d90cf50156084812703d6044c136834110260a9405b874b0eb220941ea805511c202ca136c12703d6044c479826c836f011c03e8109025a0064093811309aa06dc1a083ff04db0e0c0f5899b11ee3c5c21283bf08fd06de0938813016e17cc109413f805a01b2063c01900d604b40848127008e01f40f587ef01ea044c03f8003061a0c3c1a082a5055217b4237813f00da031c1e88480827f0064035802d0535031e1c187a3084a06dc203899b085604fc063834f065e0e2c44f828d06e504fe09f826d06610b3e03f82ab97f20422154c003068201fc084881317f202da152c75709010a6e04087ef01ea0a6c20d80c3016e1d3c154429b8f8a011c0f4808100fa04240968383024e07ac3f8801902260a6c21282ab11e610a417882a5086e11fa152c60309b2325a14dc01900d6011c0f480810212049c3f8874707fe0d044098471016d011e0238081021f006403587471a16106c08280b710260c1c0b140478e8e006403580470b22150c050804d001601b43f780f5021e0a94167810b0536119423b86ed064211ac075432199860d7c00181c306810b3e026806d08aa11cc36a8ae7025a1bfc63880ea854b028411d82a50dda119414d8455059e1112152c23b0549043e3a3801900d6011c2a180a1009a01b407a810f0476083c36b82a58dfe3052087c01900d61d1c023854301420a943f780f5021e1c8c20d80c3016e0aa63a6842e821f07f43f881270226) (ReplayFast.packedGroup 6 0x54a0a4c6250c4202041d885ed10821a94296814910260a640898341032e06fc31c864b015a16bc2848e77034d052635283b10c42048e58f8080823f0d0407a80010e760a2439c811301d212c401983bf12e60972078c71908f62172063cb93024d02be2e185668147103c127838a811700141a040678b5207b460c847b19b2012c24e84e30a0a14ba008c3a30c39002609487fa800f05443fd40018032000420e841b016e001c2f28080800f03d4000841b016e001c056800900da204c1cd83410c96030c35285310e9e044c0df809d002100f62348380803b192c0df40098e8e0074000841d083602dc00380090e323444353845d08ca204c1cd8543015a36540c182a102c500260038001083a106c05b801d01ea1d1c277803d1b6a1c64688823b025a11741cd828b015a0e7c061874d0e8e1b5c10b80c30226058c3c482a1249e01f40c28009124e027408482f504ed00f6000841b016e0a2c07a806d0002001c056841b016e1a9429880c30e9e044c1cd864b025a1c240df801196662d542fd8319062e11a41c08492800f006400384770cba36a2004c3830211001e000800908ca03d423d806d16aa001c06140098002107471380010c62000420d80b7102604241a083ff0002021407a80c30e9a1d3c20e801d003219bc0898f1d00da001c0f08b55047604b40b182fd19861f4c03e84f30a360e0c46f81910695001e384812c80030064045827b010203d400e810900ce0044036808b0e8e006406380b700021d6400390f300fa002c00481d90dda06c45aa83c107fe04b41c182670845002600485af0a1206342c34009816e04243ac81130586068405b85f90a6604241a18113166608641e885db037604b401e8eaf03e21bfc0914007818e02dc0368109068603d40898639055e0f1c005827b01020a3c29985f918b608840dd85db082a00f40af820705ae0b8c85386ff04fd000600880f50e8e006400e80670116031c0848343001609ec04080b7025a03c41a080ad0d6201b435281130e8e14b4391800108ca11a411b844708aa06d45ff84f510ee001c1c5830f014648c403f40078a62001c18682130bf232ca000c11300da02dc05685310d4a1bb4121823f036a000420480090812101c29880b70d4a044c057829f10ce0dcc1c083d11df212bc412854f087902be5ff80b6801314c43ab8009015e02a408f8373118e0a7c227860d0ab5047e329858080031d5c3ac8b550dda2ffc1338269047e0a7c7d1842310ce207c05480010ab503c6056806d0d4a044c1e083ff04f602040da8bff06320c5c14f83810c0211a4376826704d2108a06dc52d0e46047a063c0f500da09ec420839b10260d0441d828f06163eac03f408b80ce00643a381d3108220ec063808d0116029628880a48117149404588410d2e1a442e49020818f00443a3801903a62104033883b018e1f0c052c52d0149031e00e801903a61d1c0338089108220ec2968be901b61f9c17380c681b721042968be9011220ec16c80c781e20e6c1f785af06be1a6c08890208057210441d85a71236159c0d4802b00f214b4243916e8057246c0d485a71082162c01580c7026d015662d8080807f379404040118292074c0cf81770e2a0ad43a38019003a072c04480db02aa019c008871519fa14b40ac87e480231d1c00c801d00ce05240e98715033e072c0bb806318c608b408480b702aa022406d808b19fa3504008812d00fe057410b80f502de2c8c1a040118116015401f81cd002202f414e829707be070c1ac4011802204741ef41cd879a0744149818107bd05de00c814903a609ec3a38019003a05240e98715033e072c0458109016e055404480db046633f46a0806701ea0564634816f07be0f3414e81771be200420b7c0810116084c20b85f9076e05bc0e881cd0b1e02b20acc08b1a821bc40e7841702b20eda0e7c3df079a0a740bb8c59039e0d7a119c71503960224182852d0fc9072e3da8d07002614946f587e4833f05248f081d282b307341af41558292074c3a38ea10e8e006400e814903a6019c67e82bb0e2a072c0458d4102aa115c21f80690df2067c1198f9107be0f3414e4155857633f40e587150a5a31440ac8069034a44141178c6910621214244813500e205520e5c715012d05a61f4819c82a7094c3f9414980ce1d1c00c8841107605241f382bb07d20d0473a807f086a01aa0a4c0190a5a1d1c00c88410e3a4642078c6970d2240840a98148814b1f9c15b830480cf00643a380a500ce21040b4801900ce0ec431080810c4a210407a80a50bda007403680f10396192c08c80ac83971a9414c8113051606fe2998279083d03c607a806d0d4a006403383b10c4202043128299014a17b431c865d01e201ac3a98533022606fa033c1d3014a00640e5868d00cd07c61038d350dd9019e0e98019014a14942f6801d0e8e09ec11082130bda0884391808d00ce07c418287e50a1e128c24d804b08ba07de1c68b8483e30b3c05b41cb8a4a17b43a3827b04421c8c1098067232104660458bcf02220b42052c019014a04620e2c7151a563a8208cc01902321a1434386390bda03d40898747010207141e382af0cbe14cc0e5862505320c0c3f387eb0f6a01b4352872303e201aa0e5c74717d202dc110815f05c640fa0e2c0f50032042408c8639038a020405685310bda)))) (q (q (ReplayFast.packedGroup 6 0x27da031c00300af001c53640238006204c02b80670046296c14080630ff1008e140866f0046294c75c8a5f14c20b1c51e8c41016a2b8c8e78b150f961f342788289050e146c13582fe804719bc01180af02ea0c743cb8749188202d461291cf162a1f2c9178226816b1a7c57940af984a281202bc109018601ac02b80f4814b11843e94063870a27fa015c53308963cea011ca6d14a6001e61289f68007008c00380028047001c011802b141e204c0808a3c805700ac12f806281370c34073406380c6001c0118e05101e204c04d810321ea2b94524409b9c0a285c50f82c114360d4c50e8a0d13de0ffc47b8b4b16aa274c73c803880c700b4015403388ce12b421e402b800e00ac001c8130682008c001402b9026001c01191b1000e008c4098033073634bc70285430056240462e805f06160ffc1dd8c0f220e44fc19583ad040205b4162889510ea227c1c08e6d041900ae702913b152e291450b802b07760cac3fd87f915c610943818a9d02662a643f489e080bf291c74289f28083296454b8c2513f900ce011800703f500ae0198a588047008c02f806312361884020802b01c224ba031c05f00c60e6c2df88410c420374296869b03ea07cc49783ef11fa0234052406380be010642086210b76010202fc5e50046017c03181110c42169c2b38ae7087e14240ad80131236035c128835b06c2051420a8007015e058a031c5e500be246c01185a70a12001c3108567017e204c2b184530026026c70280af026e045c03188e708f6125c63540af9686239a04dc10900fe01f46ed834080cf0a04846405f800e204c0b1880f0c4216ec2b384531e9a008c2f280071026111c03380d700be026c02d8d430ff20dec0a9409b84aa051484b91d118d6121c37a4067800e381408387fa80bf286450e90f1065a375a011c621000e008c2df805f1082204c06e852d0d3607d40f9892f11fa02bc1f68d4905660aec22988bb22621f9c06b89cf0429017e02f800700fe042401188bb102602fc1a083bb0601017e2f280070506017614087f8804718842dd8023108201062968af70d36068c2b44023800e1884011810901d6066403e807f008202b400389570506204c8d5818a808301fc18487bd00f9008e3108023123602fc0038957050605844098ca903160cac1dd87d922e9008e2dd800700463cbc37f805d2199008e1ba90d3068a1c34636400780460034314816f000d00ce1ff8a44800f008c006803302b2010419e8006808305a4011c80f0066056402080e309fe170c03387910046085c02f8943045615ac22384530452042c5a18ff121a1017e8a1804180be019c0118041079e250c04d85a90ad6114c19f80b50456045c5968589017a11dc0e883da8083017c020809b80be026c033c62116f5017e064802300be04142b280670066056408f4067804600cc0ac806711cd0416064802301ca017c19e80690b5200cc0ac82bd04560414087811f8d5e4852087cb3511ce11ec635410581ca017c19e80690b520af411581668193039402f833d00d216a431082bd04560324284856300260944148821481931aa401985e50c42070402d90d28047008c12f810480bf017c04dc151006605643fd405f806605642f280c90136017a05ac33f0456098a024cfd1145d00ce4078109000200cc02480c30afa047a024c0330c42049c084804912860fa427f807d03d60f3c2f6863d016a054433d40b582b2012401985ed0c420f3c4a183e90afa01ac12984ff025a049c084807d0f8a0a6440983410d5e0ffc31e81eb01ea0004089806d00162cfc2128739077e16b2019c033021202d4087411f825a0a040428c72821f030c07a85e501df015c03540b5806605a404dc8fd0f0a1e0c1014033809200cc07184ff02be0032019c1270212056403e809b0066030c0008109020a0214011806b1ade04b204dc3b907ca31241a0403384be094c3e28127021201f40f5811302b2204c1a0839b02860ffc01980ad02a214e457a8f2d0c8219fc62482a3085100ce084834107fe03d400081130d5e16a40058569057a23142128739017e07f414c83bf09660cd4019811f0632150407780b48093203c07a813f00d6042402480c300af31fc096404981d6012431088410736043c2b98b5d0a5a2bda024c13f04a6015c1e78049015a38ec4098196809303ac09f806b0d5e012202bc12701d6042404d80ad00ae450c03e409b8136049c07a80eb0212101409f82530002044c0ac903700fa07ac409839b0286065c1a083491f52109407683bd077e16240748591091a0b2a04dc12701ea03ac0848405027e094c000811302b218e4409839b032e0d040bf8c2b206e01f40f58fa9189210a41de83bf05920d7439e82050752026a09fc0eb021205644098197185604b4122813e82b30564079815d0c5205be071815f88b612820aec15902aa003427f80f282b304240aa812d070601f40fc80e309fe170c15d800d1286078a0aac36b15aa04220a9ca5b058e1b0a04ac72b0002044c39c80950e7505260df828723950076395815504a6054c4098341029201b431282990c4202041d885ed05b6044c00e80ac82ab204c1a0814900da189473a8217046204b403f830b021205746054153829201b431287851082054c73a871519fa08b40e2848310b9054e40981970762188404085330e56) (q (ReplayFast.packedGroup 6 0x15540158b0d0376176c33c867b0d7a0f94258851d036628f446e848d01d1001e1cd805f00921f140068003000e2a5c5368aa50bde167c04ec533008315542ed8679086212c41be400782ea000c024805f0736001c64d85330f8a1a7c02085ef0b3e3a541bd80c10fe6155c01585db010b19e405484b10a3a033c43e88e080bf0e6c31e80408093203c0244041801a0102024c049010a027400080c3021231cc0964049801a000c024809500be294c5308ca314b9017e024810f1eea000c0068049012a017c3fb87f9196e07a40508e05023e038204aca5915320fd44fe405f80920034001805b80b61fdc02f808f94a6167c52c405f80b61fe41c289fd196e27da024c00d000601245298a5914c232dc028c71313e90126047800d0006017c02880951936012474a804d01e501264f083ab05de012204aca6b18ba276c1d589f702aa336a028c08f1026003400180390ff601441b4405f801a000c54e8a7300be000c539808f10262a0c7d280510295023e00680031ada025404780c5050232da062ca9b1a522a5a047cd6d011e025652c8a611f2a296a047cd6d003e2a7402fc59f0ff6326c0a58023875627a200fc03905021fda00ec2830ff500364078003003e0204011884101ea0074006859100be01b4005839b10260d041d0806480bf003400f802301ea0074001805f05b6164442081830a5a1c7434d81f303ea1ed449787e0801b007c07a8023003a000c040884110260d04006806d00160e6c03286390c96152405640658a6603d43528001022605243f985fb062e0c6404a400d803e204c1a0802301ea017c1cd800d05b6007c08483bb0616000c040853307fe008c056864b07f601ac3be8cfd088e048c35686ab0ab20eb413c82870189003600f802300fe204c1cd834101ea007442080651076003438e818880cb0ca41298003010203d4420892f030a14cc3f9831706320254296871d0f260ae200fc80f003d018e6ac8a6e80630c3c01483270d8d007e03180230062204c1cd800314a614cc02f801f14ba297c0328a3d223a283a031c023108200c43be839b00be007c4098063011e14cc703859501b6423437f852d04961fac76282dd00260abc08c40dba27a0482047c023006201963be884101b5018e011805f0062007c0018a6f00870fd44fb401f8efa000c73a87150396010c2c88509003d010e1948e068063017c00180311a860e6c409804314a628f429991350006294c03185910622168c03289d880c7297452f8a5b00c6295456485af00ca03ca031c7030f462b241b0808e808700c4021803100be000c02b80631fe21fdc2c890a900cb23a41c6840c80c73fc47ad80fe8063017c01182db0736204c0018031020e0e6c40980631c0a14cc7d28a131d6e1ad452040318046017c1cd800300ca297c1888a5b0046017c4fa87110d3e000c5298533108200c41b080f301f624bc4b184470a5a1c7420587e10de208da032c0030736015c07f85951f4a199c6ca87f706c203cc07684650dfe0d64296814f0b92118c1498c9480bf203c02f80030102008c07a8065102605541cd853302f621043be801d10760ee440983411cea0ca410b8cb500fd019602f82530006020440981970881017e407806502aa017c51987f901471c2c4f8405f80ca0e6c409800300be294c52f8a3d14ba14cc889405f8046017c0aa877d00ca0e6c4098b890cde000c0858ca90ff21bfc0518533068e1fcc37186d717722922051c921147e29bc50883bb230a0d9c1a3842502ca05ac0b6824701462242085c02300be05543be87f90dfe1e246ee405f80ca017c5188a330e06439202fc05f06de0afa02fc0651a86204c001839b071e14cc618805e80cb019411c8022820f294c52f8a5b147a283c29983fa815738c450c4065901e0554083802300ca204c5c4877d1082000c296872304961fac76282ed05ba004c28887fb0b220c440558d08820f008c032800302aa1fec00fc77d108216440c1852d049607143da8625003d019600180650506204c654839b01fe3e9471d8a710d3e29b207fc36514f90196011806501fb3fc4872406582aa053c29688410e3a2f7c00980030ff616440c181f30d36189441a88330fd60ad48cd8339029a12943318be08047008c03281070212030c40780fd01fd041e011806501fa204c08590f51c0a041a085c0650216008c07e8117023e03cc083411f85420ddc3c3845d2415045e530810f940a2abc1c28b1a8217204c032802301fa05548bf81079636395207ec5af0e3211ec5f240dd95ca3952032c02301fa204c06e880f00a3014408480c3000202140b1812d070631cc03e86ff00c901467028103000603cc150878708ba0144082cff705620e1447541038e32381407980658f120a84032924e81ff01b4000810281bb03f4011866f01ba204c40781090186000404280ff020201b207fc10906820ffc0618085000202b4001808102261c640b1839b0f1204b492782fd030a0fac6ea87d10846060c1de8d9509e603fa081c393025904067dd812c81ff133423040fd82aa19bc00180dd0212030c04080ad033203ac4098341032e0504298811311662c743b88c3301fe03f41c0888d246604b2073cfa514fd038651482e11fa10376001803681933d6453940bf878e161a05ac3851409029620180a48047203c01140af870a) (ReplayFast.packedGroup 6 0x2dac21285ed178904be1fa89ee824700140974115805209ec08f40298052049c03f80b7022a048a023cfa5016100a6023811500521fea023c115008e02dc03f81270247020430182aa8087010c5294047808e2a6409889fc808f045474a8046806300c40604115823e048c05b807f0212372408a412f947a29241fa89f2824708a408f8723091d0486524813113e5047e004811880c717cc0314119816e042403f808b102e04560008aee821f065440b80008007000c1ef405980060162085c0030301041e001827c8207000c1cb40ff80063ef207dc00307e103b6001822081d3000c08a40e18006074a06dc00305f1035e00181aa819f000c09740b9800602e205bc003016d032e0018a64818f000c51140c5800627b2060c00314ed02fe0018abc8177000c55940b180062a1a055c00307e502a60018aaa814f000c50440a186ae22b460a82cd0e75022e001807f011602da04ec32f066a227c91f4009a42a00240ee87f881370014526406787461a4c0cd829d0042051c6a085668057000c5328a512242029a004c003001200ac0338aab14b62bbc00180631555019e004806680f71abc114406780560184033806380420052004c00300560024555806315de296a031c003155624c400a872b14b601ec03184d517f101ee52d89ff043e303440b8a4680c701ec2bf40098056002403180678ff21c4457789f480c7000c1c34009805600243a38061002a1fe437f82810e221acc3d88f8d13f214e465289f10dea388c12a84750ff621bc2c8803913a2011406b81bd04ea15ba030c00305d61fe2027c71d0a5a018201ac73b0e720b342598035185500ae0158a18808b14b438e85b680573a144f7401d818e0202004c01d00d60024061808100fe000c05b875b1f8a000c05b86fd036100760048066801b180c1384009800600340848009024e02dc03f8bdd0101003600e800d005500c60028a3e801b00740068009003a04a450b859f01350076004801d14da1fec03180298886028200ec009003a3a5454b401d801221ac3fd859f00890026004801d01250026014801d001200c4035806d0d3a020402785470fe5013e004801d00d601b403f8c9f025900a600e800900da01ac018845100fe013c001806d005202042a780b716420c8c414402980060c3418780810aa602dc3b386c100520f64198404f80fe01b434e82230d8d00c6004801d00da020403f806b00620a0c0278d2d0a6214cc05685af078e39dc03e83790211013e036845100060c7c187830d0d3a020405b86c7009e00a43b38138809f000c3dd80b680630074004806d00d60204228806d00d600c4001807f016e013c00180b70d3a0e9403f87bb022634b429b8535069e08741c5404f8ece0f5c1128b488063000c035806d0d3a02dc03f87f1043a1fcc45287bb006100ae0948a10803b00247f8801d02521fe200ec00901564232004c0030012020405b801d0042064c6f2401d8006002405b80010326208a004c00900562842004c01d013a00243f48595009d0026004809d803a02742ca87e91425027650c809b90c227ba00ec09b003a164438e847b0a5a406a00ec003003a020404d80b70e3a11ec2d7852d017e36ac29985f919f50076054801d005729b474489f6803b026c7c680a9013a026c0158015003a164423d8fc5017d00ae0018a3b240e0c2401587f2815302741418a111fc2274a04ec2db0137000c04d8109016e01ac03f808100fa0f441bc80cb191a04b204dc1831c0d02165368e8513ed019601c87dc80c316ec252404985ca096c66140459d1227f2020ce9514e500ae2998019878e2bb2006c1291431001e2998da08007203c02487c5001a000c00386b10056044c08481270102006407a804104da07a4050806d00161a941cd863d0bde14cc0228149166611b408f80b10bb609e40f3873b00fe12cc105809b06da0ebc444855b017601d40304041805601240068003000e0e6c04081270c7a0104036800b00ca0a2a020c0810a66049c2f7877d19f633f2015c007001a000c015804103d20284026811f1c0a011c2cf8094808f27dc0988a6e808300ac1cd8049000e1f140018047010a1fdc3fd80410206235a020c6b1070a01045014085801a29643fd838513f9011e52980af0ff501062f7863d013900ae003800d000600ac0f480a1009a02a4042402b87360124003800d00061ac43e2802b0ff60bdc29980470c7a17bc02040a98b3e29645178a991fa21c2c4fe408583d202840268a5314de28a47e8870b13ed017e07987fa808f296456e8a2e8057294c56e8a28800f00340018007003203d4129806b073600ac0f480a1008a04b41d5806d0e0a011c65e807e808f437466140458006020429980eb18620a2a015c00d000e049c0018081073603d403582530092006408487c5005617bc299863d01ea044c036800b166611b406080b11c1a15540f391cb05e619e422482e904160a1412e402b80060034093808100d600ac2f785330c7a044c36f804700fe2d4c03e83ab015a3ccc02288270af5011e0068127000602042f785330c7a01ac02487c5063a03043f98e0d0aae176c0238084805717bc299863d0212044c0758c3109ba155c44481bb05e60182003c0490f8a0034001805f0736001c48e8a5314b2297c52d83c90a66167c65b869f0ff60d8470280c10fe6))) (q (q (ReplayFast.packedGroup 6 0xabc2c4406180060184032c0cb070a029a030c00300323fdc023818f00aa0e143858a5c80ab27d44fe842113ed011e00180f300fe019400cc005000603cc17288e91aba3b22009c0c50712029a008c7231ae9000e009805500220184009802d018200647d280b11f1a000a00cc01300c2004401680c100f6006402340618026018202bce85014d00962ff85fd065e009404940298bf200a2028c00511d2330c12a809101aa42fa009c01100ae00b4009803700a2000c00880570026014438c847b0d4e3c74288802d003208443fd40518022015c0168013006e001400880570e3200b423d8f1d0df21ee4567805101e209642748d8702761d1c60087fb011e3f6417d40518022015c0168013075633c466d805080af0174009c0050022019c05d80670022004c3f487470ff60c447ec80da8027001400880670176004403d804500ce034c296871d0fd21724009808700ae01ba043cc63000901be00a87fb1a1a01ba009c00500f6172400887e9008a019c069852d0e3a021c6288ea106aa01a41178013011217b43fd831116d6036a044c00503ea03543498089060a1f943da8d3102e6055c19981ae8113023404483ee802710041e683cb0f6a3fa40094087810e015e02b9114810f02cc3fd806f80220c4403780870d2607cc3da87e505da37ec06dc8c9147d021e1e687b50fca0bb46fd8170808b14b438e87b1010e388c02291d91269035e0028f4502de01a2033c01100f6034c06b800300cd008e296871d01b61f943da80e71a1a0014011822b1af21e42073c00503e616ec7a2816f0d2601a40e88d790a2d036e00280e323364052033c0050a5a1c742dd83a316ba008c2b9856700f208ac09d806708b6059c7c483cd056e290a06bc0050a5a1c7406b8087033a0adc15a816681af00142dd8b5d0ee9034e002807b0022031c06980ba80af03a42fc805681a70014008807b0a5a1c742e4838d012e20c404481f323f604346ae81570d2603542f6847506aa03da063c5bb018e032402581ad0006034a038c5bb0a5a1c74011825517ce1e6c0388693052635aa069c5bb0a5a1c741d1806700460f345f340c9800a14b438e85bb194210e404b82550046020c8828f450eea466c04340c7800a00b438e80c680f708a4002807b00221fa405d40c781c60e3441889828177046c3fd407b80f60042045c7f90ff61bfc247803880ff001407185c30ce901464e889f7193627d2008c011007f032c09e80ba8023004403f8b1b0023004490a803f1492297402883c104f63794537403f802200fc045812107ea10ec4fb409b979e024201fc011242a022c090839507ea09ec4fe4011802200fc03fc0dd155d01ce53785a313c900fe0088ae5022d00ae1fe8fd6802300440398a6f01ce01cc52e8a49078200ac5c4803f078e424c21287fb0bda076c2c88896805700fc008807314ba29bc073802b01a501ce3fc870b00e6004444e4073807e1fe438583c70b5e14b44fa89f3078204ca01fc05100221fe438589f313ee27d478589fc802300fc008921480a3292452e90e103aa2a6201fc229018e4852013c70b1465009618c8380804700142dd82bc800f001402481f8800b008c0028007016e042403f816301b6035c0404023800e0014061810900fe02dc578806a800f381400380050832287a003c007000a02fc84680098e26029a003c03f020e032401180511c0a002435880270dbe2fe45778bb30ec2381c01285f9000d009601283d100de10142f382d500e615441d9403f807e009c01180511c0a002438c847b0df208ec846871318aa27c201fc02300a20f4470280090d62009c36f80051fba098451b4023800a008c0838e05006d008e01181070136009c846871313ee0eac01f89d08047041c04d8027000a29cc01f802281933814064409ba11a026c3898213000a394204dc213000a026a028c00514c2014484641079c0a002406dc02d004d024e2fe85ff065e12f404940d798b6084a013c0270231032600280c881a7326c4f240279c0a009a063ccef091d024e44f905c80ab02fc66d80a680570f1c879402781ba00aa012c025004e2d6a01fc53301a500ae0028aaf143e04a458d4005800a00ac04940319fb20d02015ce05000900a62f98a6a800b045400280310052045401f802b000a04e436f811f0d62001c2fc87fb0b2a041a003c0071422294c5148309188e32942028209049900c605b807f00aa0422014c02b0052047c01880c7026a012c38a88310a5a025c1a884171c5d034e2fc8c9c818f00c4015811f00521c54296814f0b920d5404b810d082e35ac1af81c7023a1674069810b124500c608a803f000a00c422680b701b6381a018c031142100fe08f802b0e2a00a43f4803e801f105c007403f8a5a16bc23d901a80570014014811f005602dc0c9827b007d022e09889f4805700ac0978a1a80871c2c4e8402b8052047c13d80050056035c08f8029000a09ec02187f90e16316c4fa402b817629bc62d8a5c800b084c0458213018e00a408f8005003200b409140058f8a00ac09f80c7023e00b4002413f80520064063412f825e283a09ec3f5014d031e10980c6826f1fe47d28ff8818f022c0638115026e04e602380c0826f0014091ca111f4a284a002c0050279031e3e281230056031a091c0290b5e14b41e390510246283c506813387fe) (ReplayFast.packedGroup 6 0x1ac00a806700de020421d800302120d040768003000a001c03687050d3a0e940568b3f129e18341a580130caa194c1bf4013800e0014001806d0e0a1a741d2894f0c1a0cbc46a80ad0a62002439580130a9e06d46cf9137063200bc25c9116802b000c06c4013800a000c00380ad00da1a747ec8b6b0ece1d9430681b5065e3ccc18c831700790046084834100420022007c003000a04241a08009024e0164096800f1c8201f2007c00500060d045b585ed01310026001800500023f62003c0030225001605b8003801e002400180050026001a007c05700070014001800901e6001e05387fa8007002400280030152017a001c00f0502001402580090dfe000c003813b0d5e00442dd852d009e328422d8087010a01440348083004e01e2003c005000e005400782810096002435780110b7606b468680708023001407982288013004400280f30ff6003c04d80050012168c0214011801e004400b800501e609ec04540179fe2003e00290a8801300140394007902e000a002c017000a02fc004800500ca1fe2002c017000e00a41b4800f0dfe006400280170006008c1408037018a02cc00f84e50da608dc80b80611aca071a01bc00f0dfe005c00182810f02033a014c00f002e01fc140400fa1ca003c0148f5b012100a60038038803300dc014801880733fdc3fc4029806e001401480bd21c900a60078028806f005c00840198032001c01b807b15b6022201bc007002e00da00cc007002e1de2007c005012e000a003c007009a005c0088003000a003c8724007805200140078002800b00ec0038005009a00e2003c019000d00ee03f8039803200a656a801700b90066002801700320eac023802905de1c4c01d8a61084229ca014c0050756063a00fc4170145006603f8003000a005c058803f003e02bc05c808d04aa08d2003c01706d100160028039002e00443fb4005800a001c56a801701ba010404a4005800e00640148023000a3224029400780fe001c00b805a800f001c07e400580920012068d20b0009033e0fb8004819740dc00240c589d20012060c2bd000902f614a800481773a9400240b98a52001205ac3dd000902ce5c28004816313fc002408381060012057c1f9000902ae5ae80048153046c00240a783fe0012051d1fb000902668a18004811b330c00240879f220012042cf99000901a6072800480a70ce400240518676001201fc3e10009009e115800480470e3400240178006008c00b8065013200fc01387e9027100fe00b803e804f0014013871518c6038c1e18f9104dd009e0028715071a07dc274877f00a2072a00bc003004602642e4852d00a6021403f808d002e009a029c005010a1c8c043835518a23e4403480df19ee05e41cc8feb00a6394c28980bc80a700147c88d631ca5009e56a809b1f4a04dc53f4017811a006404c866f0046000c0428ad500fe04941cf87e911ae026c29985f90146009c0958fc517fe3f6c40b80a70e163fd45568017053e0d8c4428893015210a41338053185502a60f781b9036606ea053c003073e28040db8a02804f009c4f840a391ae10140519126813727dc3858a6e8133000c011808515aa08a4046802300fe02644fb870b0fd229ba04cc08d0006008c0428ad51d2a27f438587e915310236011800321ca02160028c5103ed008e01180578152019402b4055800a0e8c2b94023811a006402a802301fa02140478820810b2b542fc80848047015407e800501c6023404c8f451fce011400a8022813315cc0024055811a000c02a8097001e3fc404c87f6801f00141c68cc31cce0444007809a813301ec90a409181221fe204bc00503f213fc15d83e301ad023e3a380450029015602a8004811b00640468ad501fa1fa4114408d811a023a02ac71d00a9023e014817d00050236002838d0006038c0fc8bc3130600e4107840b0fb9015604b8051882e47ea023c05513f100661098002802336dc0288aae8007026400c800315aa03cc046804701220044047806507561c6403d8ff70a621fdc38989f507822f2c2fc8e928133000c51e838513e5006600180470022023c02881050006006456a408d800a000c56a80f3002202340f2800300220a040238104812302bc529408f816a2982046c06501f60e141694047800603cc03f8005000603cc0718361130600140018ad501e613fc0fc82bb0156069407f80e30022033c1b085c319ae15bc24a84990d3620c402340618a3e1c6423c845d046d01466db901c8023004456a800280230044001836101e6014403080050e2a3afc29685c9012e0d540f9810d01aa055a030c003002201440798065000a0d8438e852d0b92053c04b8831038e07cc08681d702ae1a4c06a85ed08ea388c081882080a3004400180b900a200141b0871509d2021c03280f318a2102c0a780970132095c0e3810d03920ee419b830502ae2eec1244051800a014401c800306c200440328ff701e60184071898304aa102a030c055070a218452d4051800a0044001836101e6399c17290971aba04445b280508023000c56a800300c203cc033806f00f601940028003011203cc1b087dd0fee1bfc3858ebf18c631444fa89f300d2037c0fa80d11f2600443a38fd8811328041c28a5c80f73fdc2ca80af062101be00280e309fe07e415d901480cf001417281110b66)) (q (ReplayFast.packedGroup 5 0x340048081001e19bc036879908361d8c0968241102e000c0028007001a042417e834101da0f041ff860d0016223c0528423084e01dc0664009801a000c007806d0f320024084812d1f76000c000800508be16ec20d80bb015601e2007c00f000a000c00c400f801a000c036879900120424096824105fa1f340008003001a001403f807d025a117c09381090e8e106c06880bb016a004c40f8e0e801b000400180c28003001400180170102000400a801d001a003c3b7804480030014001800f003a042410983411fb21d1c0228000803b0014001801700330164000801c801b000c0028017001e003400c8081011e3f1200dcfc501010066002800d001e023c00180050212084c018400d800a000c093800d002f003c0168007000a000c00b807d00d6003c36f81090032007c07583710332008c0fe801b015a192c29c80f90e3a1ef41a68581062a08ec23289930dee1e4c3d88b1301e9008e0018007003e03ac00c8109002e01f400786df003602b4325853901f2199c2c880c10f7a16042f68315062615ea00fc003000a007c00b806b001e16ec064804b035a03d415380708033084c00c401f800a000c00c810f024d0066001801700fa0d04084801901d6006c61980ac80371abc00740198032031c0074019800600141a0801700fa049c0968e410211005e0018005000e0424035812d002e015400c839f012e03ac0aa801f015a3fd45c7801b115a008c07a800104a609c471d85ff0bfa0c541a7832f013a00d403a848c8047205c00c401f8fd2003a00cc003000a001c00b8055021201ac1a083c10032065c00f80ad1c762dac7ec869f0d421a8c3b38092803f00140c380ca803301bc00bc0050006049c00b80190be6208440b80e08033084c00bc003000a0d04093810916d6018c7ec4013800609cc093807d02a23212007c003000a00440078081002600560008fc48027205c00180050022003c04085f901d9003e00280030022002400780011b0609ec093401184260042007cdc90011002e00280070c1618341a54009800a000c035806d025a253c382800f0012000c1cf806d00d61a7440b80f50002002c00982710009004e00280070bfe17f4050400d81020164006400f842600260018005000e0424036806b0d3a0d040968705129e2cfc009807d001202b40088fd916d61d942ff81df069644dc1bf400980060014009806d021204b4007834100120f0400a80811bca00460018010802b000c084807d00d61cac1a085a7004203b400380050706253c1ff83c10d3a17b42ff85fd0ace0d3c2238d9f0056086c04f840f00660092009c003000a04b400783410212) (ReplayFast.packedGroup 2 0x280010006004400d8007005a000c004800d01de0422004c009000603d2000c009000a0004001841a8013205c0018341000600140038009005a008404085f916d60422004c817001a0014001834100d635c4084400780060034084806d0f3204040008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472486 : (runProg 6 (evenMask 217) (s2472486,get4 s2472486 0) p2472486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h84 h96 h100 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2472486 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3096,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),(R Z4042 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1539,Z2340⟩,⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,Z1798,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z495,Z3899,Z495,Z495⟩,Z1186,(R u71 Z1988 71),Z2648⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R Z2196 u59 59) u171 171),Z2792⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z35,Z35⟩,⟨Z858,Z4060,Z858,Z858⟩,Z1599,Z2367⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4145,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1849 100),(R u57 Z2496 57)⟩,⟨⟨Z525,Z3917,Z525,Z525⟩,Z1272,(R u100 Z2042 100),Z2684⟩,⟨⟨(R u70 Z668 70),Z3987,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,Z2236,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3304,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z4080,Z903,Z903⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,Z1105,(R Z1903 u69 69),Z2560⟩,⟨⟨Z554,Z3933,Z554,Z554⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R u125 Z2728 125)⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,(R u100 Z2263 100),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3372,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,(R Z4098 u96 96),Z953,Z953⟩,Z1736,Z2419⟩,⟨⟨Z460,Z3696,Z460,Z460⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2597⟩,⟨⟨Z584,Z3951,Z584,Z584⟩,Z1375,Z2156,Z2767⟩,⟨⟨Z746,Z4024,Z746,Z746⟩,Z1512,(R (R Z2301 u61 61) u173 173),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3101 u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z808 1),(R Z4046 u84 84),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1544 63),Z2345⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4132,Z1019,Z1019⟩,(R u100 Z1829 100),Z2466⟩,⟨⟨Z503,Z3903,Z503,Z503⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z2654⟩,⟨⟨(R u6 Z638 6),Z3973,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R (R Z2219 u105 105) u123 123),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z4066,Z868,Z868⟩,(R (R Z1612 u64 64) u160 160),Z2372⟩,⟨⟨(R u1 Z376 1),Z3521,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4150,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1853,(R u57 Z2503 57)⟩,⟨⟨Z529,Z3921,Z529,Z529⟩,(R (R Z1291 u58 58) u154 154),(R u100 Z2049 100),(R Z2695 u84 84)⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R u100 Z2251 100),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3314 u96 96) u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z916,Z4084,Z916,Z916⟩,Z1701,(R u63 Z2392 63)⟩,⟨⟨Z434,Z3633,Z434,Z434⟩,(R u7 Z1118 7),(R u6 Z1915 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z560,Z3939,Z560,Z560⟩,(R (R Z1345 u59 59) u155 155),Z2122,Z2754⟩,⟨⟨(R u71 Z720 71),Z4009,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R u100 Z2267 100),Z2875⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z960,Z4114,Z960,Z960⟩,Z1760,(R Z2432 u127 127)⟩,⟨⟨Z469,Z3765,Z469,Z469⟩,(R u71 Z1156 71),(R u70 Z1950 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z593,Z3957,Z593,Z593⟩,Z1379,(R (R Z2166 u105 105) u122 122),Z2776⟩,⟨⟨Z755,Z4028,Z755,Z755⟩,Z1525,(R u125 Z2318 125),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z4052,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1552 63),Z2356⟩,⟨⟨Z315,Z3471,Z315,Z315⟩,⟨Z1031,Z4136,Z1031,Z1031⟩,(R u100 Z1836 100),Z2482⟩,⟨⟨Z510,Z3907,Z510,Z510⟩,(R u57 Z1229 57),(R u71 Z2004 71),Z2662⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,Z2223,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3188 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z4070,Z889,Z889⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨(R u1 Z385 1),Z3546,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2541⟩,⟨⟨Z537,Z3925,Z537,Z537⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2067 57),Z2706⟩,⟨⟨Z686,Z3997,Z686,Z686⟩,(R (R Z1452 u61 61) u157 157),Z2255,Z2833⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z4088,Z935,Z935⟩,(R u100 Z1720 100),(R u63 Z2398 63)⟩,⟨⟨Z443,Z3644,Z443,Z443⟩,(R u7 Z1127 7),(R u6 Z1923 6),Z2583⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,Z1353,Z2130,Z2758⟩,⟨⟨(R u71 Z727 71),(R Z4015 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2276,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3385,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z966,Z4118,Z966,Z966⟩,(R Z1770 u36 36),Z2436⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,Z1168,(R u7 Z1962 7),Z2639⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,Z2170,Z2781⟩,⟨⟨Z769,(R Z4033 u84 84),Z769,Z769⟩,(R Z1530 u96 96),Z2331,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z4056,Z847,Z847⟩,(R (R Z1582 u96 96) u127 127),Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4141,Z1057,Z1057⟩,(R u100 Z1841 100),Z2486⟩,⟨⟨Z519,Z3911,Z519,Z519⟩,(R u57 Z1235 57),Z2025,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1425 u84 84),Z2229,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3200,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z897 u84 84),Z4074,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨(R u65 Z399 65),Z3553,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4160,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1876 u5 5),Z2548⟩,⟨⟨(R Z550 u140 140),Z3929,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z695 7),Z4001,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2259,Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3323,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z945 u84 84),(R Z4094 u96 96),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1727,Z2410⟩,⟨⟨Z453,Z3665,Z453,Z453⟩,(R u71 Z1142 71),(R u70 Z1935 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z577,Z3947,Z577,Z577⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2141 u58 58) u170 170),Z2762⟩,⟨⟨Z735,(R Z4019 u96 96),Z735,Z735⟩,Z1500,Z2294,Z2890⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z974 u148 148),Z4123,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u100 Z1778 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z484,Z3895,Z484,Z484⟩,Z1176,(R u7 Z1971 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z612,Z3965,Z612,Z612⟩,Z1387,(R Z2192 u171 171),Z2785⟩,⟨⟨(R Z789 u96 96),(R Z4038 u84 84),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1535,Z2335,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3097,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),(R Z4043 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1540,Z2341⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1006,Z4128,Z1006,Z1006⟩,(R u100 Z1826 100),Z2462⟩,⟨⟨Z496,Z3900,Z496,Z496⟩,Z1193,(R u71 Z1991 71),Z2649⟩,⟨⟨(R Z628 u69 69),Z3970,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,Z2203,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z4061,Z860,Z860⟩,(R (R Z1609 u64 64) u160 160),Z2368⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4147,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1850 100),(R u57 Z2497 57)⟩,⟨⟨Z526,Z3918,Z526,Z526⟩,Z1274,(R u100 Z2043 100),(R u100 Z2685 100)⟩,⟨⟨(R u70 Z670 70),Z3988,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2239,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z4081,Z905,Z905⟩,(R u65 Z1679 65),(R u63 Z2388 63)⟩,⟨⟨Z425,Z3603,Z425,Z425⟩,Z1110,Z1905,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z555,Z3934,Z555,Z555⟩,Z1322,Z2117,(R u125 Z2734 125)⟩,⟨⟨(R Z709 u143 143),Z4006,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1486,(R u100 Z2264 100),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z955,(R Z4099 u96 96),Z955,Z955⟩,Z1744,Z2421⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2598⟩,⟨⟨Z586,Z3952,Z586,Z586⟩,Z1376,Z2158,Z2768⟩,⟨⟨Z749,Z4025,Z749,Z749⟩,Z1513,(R (R Z2302 u61 61) u173 173),Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z4048,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1547 63),Z2346⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4133,Z1022,Z1022⟩,(R u100 Z1830 100),Z2469⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R u57 Z1223 57),(R u71 Z2000 71),Z2656⟩,⟨⟨(R u6 Z641 6),Z3974,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1400,(R (R Z2220 u105 105) u123 123),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z4067,Z876,Z876⟩,(R (R Z1613 u64 64) u160 160),Z2374⟩,⟨⟨(R u1 Z377 1),Z3522,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4151,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨Z530,Z3922,Z530,Z530⟩,(R (R Z1292 u58 58) u154 154),Z2051,Z2700⟩,⟨⟨(R u70 Z677 70),Z3994,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,Z2252,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z3315 u96 96) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z919,Z4085,Z919,Z919⟩,Z1710,(R u63 Z2394 63)⟩,⟨⟨Z437,Z3635,Z437,Z437⟩,(R u7 Z1120 7),(R u6 Z1918 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,(R (R Z1346 u59 59) u155 155),Z2124,Z2755⟩,⟨⟨(R u71 Z721 71),Z4010,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2268,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z4115,Z962,Z962⟩,Z1763,(R Z2433 u127 127)⟩,⟨⟨Z472,Z3773,Z472,Z472⟩,Z1158,(R u70 Z1951 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z596,Z3958,Z596,Z596⟩,Z1380,(R (R Z2167 u105 105) u122 122),Z2778⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,Z1526,(R Z2324 u105 105),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1553 63),Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3472,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1837 100),Z2483⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u57 Z1231 57),Z2005,Z2665⟩,⟨⟨(R u6 Z648 6),Z3980,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,Z2224,Z2806⟩⟩,⟨⟨⟨Z88,(R u125 Z3192 125),Z88,Z88⟩,⟨(R Z892 u84 84),Z4071,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1650 1),Z2379⟩,⟨⟨(R u1 Z386 1),Z3548,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,Z2542⟩,⟨⟨Z540,Z3926,Z540,Z540⟩,Z1306,(R u57 Z2070 57),Z2707⟩,⟨⟨(R u7 Z688 7),Z3998,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1453 u61 61) u157 157),Z2256,Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,(R Z4091 u96 96),Z937,Z937⟩,(R u100 Z1721 100),(R u63 Z2399 63)⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,(R u7 Z1129 7),(R u6 Z1924 6),Z2586⟩,⟨⟨Z572,Z3944,Z572,Z572⟩,Z1354,Z2132,Z2759⟩,⟨⟨(R u71 Z729 71),Z4016,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2280,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z970,Z4119,Z970,Z970⟩,(R u100 Z1774 100),Z2439⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,Z1170,(R u7 Z1965 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z607,Z3962,Z607,Z607⟩,Z1384,Z2172,Z2782⟩,⟨⟨Z772,(R Z4034 u84 84),Z772,Z772⟩,(R Z1531 u96 96),Z2332,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u125 Z3155 125) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z4057,Z849,Z849⟩,(R (R Z1583 u96 96) u127 127),Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4142,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1846 100),Z2487⟩,⟨⟨Z521,Z3912,Z521,Z521⟩,Z1237,(R Z2033 u36 36),Z2678⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u84 84) u96 96),Z2230,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4075,Z898,Z898⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨(R u65 Z405 65),Z3559,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4162,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2551⟩,⟨⟨(R Z551 u140 140),Z3930,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2078 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R u100 Z2260 100),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z947 u84 84),(R Z4095 u96 96),(R Z947 u84 84),(R Z947 u84 84)⟩,(R u100 Z1730 100),Z2412⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z578,Z3948,Z578,Z578⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2142 u58 58) u170 170),Z2764⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,Z1502,(R (R Z2297 u61 61) u173 173),Z2893⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3418,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z975 u148 148),Z4124,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u100 Z1780 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z487,Z3896,Z487,Z487⟩,Z1178,(R u7 Z1973 7),(R Z2645 u123 123)⟩,⟨⟨Z613,Z3966,Z613,Z613⟩,Z1388,(R (R Z2193 u59 59) u171 171),Z2786⟩,⟨⟨(R Z790 u96 96),(R Z4039 u84 84),(R Z790 u96 96),(R Z790 u96 96)⟩,Z1536,Z2336,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3099 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),(R Z4044 u84 84),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1541 63),Z2342⟩,⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1008,Z4129,Z1008,Z1008⟩,(R u100 Z1827 100),Z2463⟩,⟨⟨Z500,Z3901,Z500,Z500⟩,(R (R Z1210 u84 84) u96 96),(R u71 Z1993 71),Z2651⟩,⟨⟨Z633,Z3971,Z633,Z633⟩,Z1393,Z2214,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z4063,Z863,Z863⟩,(R (R Z1610 u64 64) u160 160),Z2369⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1851 100),(R u57 Z2499 57)⟩,⟨⟨Z527,Z3919,Z527,Z527⟩,Z1275,Z2045,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z673 70),(R Z3989 u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2242,Z2818⟩⟩,⟨⟨⟨Z141,(R (R Z3312 u96 96) u127 127),Z141,Z141⟩,⟨Z907,Z4082,Z907,Z907⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,(R u7 Z1113 7),(R u6 Z1909 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z556,Z3935,Z556,Z556⟩,Z1325,Z2118,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z714 71),Z4007,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2265,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,(R Z4100 u96 96),Z957,Z957⟩,Z1746,(R Z2429 u127 127)⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,(R u71 Z1153 71),(R u70 Z1947 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z590,(R Z3953 u96 96),Z590,Z590⟩,Z1377,Z2161,Z2770⟩,⟨⟨Z751,Z4026,Z751,Z751⟩,Z1514,(R u125 Z2305 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3104 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1549 63),Z2348⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4134,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1832 100),Z2473⟩,⟨⟨Z506,(R Z3905 u84 84),Z506,Z506⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z2658⟩,⟨⟨(R u6 Z642 6),Z3975,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R Z2221 u123 123),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3186 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z4068,Z878,Z878⟩,Z1640,Z2376⟩,⟨⟨(R u1 Z379 1),Z3524,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1079 u150 150),Z4153,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1863,(R u57 Z2506 57)⟩,⟨⟨Z531,Z3923,Z531,Z531⟩,(R (R Z1293 u58 58) u154 154),(R u100 Z2054 100),Z2703⟩,⟨⟨(R u70 Z679 70),Z3995,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1450 u61 61) u157 157),Z2253,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z4086,Z921,Z921⟩,(R Z1715 u36 36),Z2395⟩,⟨⟨Z440,Z3641,Z440,Z440⟩,(R u7 Z1122 7),(R u6 Z1920 6),Z2579⟩,⟨⟨Z567,Z3941,Z567,Z567⟩,(R (R Z1347 u59 59) u155 155),Z2126,Z2756⟩,⟨⟨(R u71 Z723 71),Z4011,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R u100 Z2269 100),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z4116,Z963,Z963⟩,(R Z1768 u36 36),(R Z2434 u127 127)⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,Z1163,Z1952,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,Z1381,(R (R Z2168 u105 105) u122 122),Z2779⟩,⟨⟨Z760,Z4030,Z760,Z760⟩,(R Z1528 u96 96),Z2329,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4054,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3473,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1838 100),Z2484⟩,⟨⟨Z513,Z3909,Z513,Z513⟩,(R u57 Z1232 57),Z2011,Z2674⟩,⟨⟨(R u6 Z650 6),(R Z3981 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1422 u84 84) u96 96),Z2226,Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3194 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z894 u84 84),Z4072,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1653 1),Z2380⟩,⟨⟨(R Z391 u137 137),Z3550,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1095 70),Z4158,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),Z2544⟩,⟨⟨Z542,Z3927,Z542,Z542⟩,Z1309,(R u57 Z2072 57),Z2710⟩,⟨⟨(R u7 Z691 7),Z3999,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1454 u61 61) u157 157),(R u100 Z2257 100),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,(R Z4092 u96 96),Z939,Z939⟩,(R u100 Z1722 100),(R u63 Z2401 63)⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,(R Z1132 u151 151),(R u6 Z1925 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z575,(R Z3945 u84 84),Z575,Z575⟩,Z1356,(R (R Z2138 u58 58) u170 170),Z2760⟩,⟨⟨(R u71 Z730 71),Z4017,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2283,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z972 u148 148),Z4120,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u100 Z1775 100),Z2446⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,Z1172,(R u7 Z1967 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z609,Z3963,Z609,Z609⟩,Z1385,Z2179,Z2783⟩,⟨⟨Z778,(R (R Z4035 u84 84) u96 96),Z778,Z778⟩,(R Z1533 u96 96),Z2333,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z4058,Z854,Z854⟩,(R (R Z1584 u96 96) u127 127),Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3496,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4143,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1847 100),(R u57 Z2490 57)⟩,⟨⟨Z522,(R Z3913 u96 96),Z522,Z522⟩,Z1269,(R Z2034 u36 36),(R u100 Z2679 100)⟩,⟨⟨(R u70 Z664 70),Z3985,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1427 u84 84) u96 96),Z2233,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,(R Z4077 u96 96),Z900,Z900⟩,(R Z1661 u161 161),(R u63 Z2385 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3582,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z4163,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2553⟩,⟨⟨(R Z552 u140 140),Z3931,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2080 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4003,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1483,Z2261,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u84 84),(R Z4096 u96 96),(R Z948 u84 84),(R Z948 u84 84)⟩,(R u100 Z1731 100),Z2413⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,(R u71 Z1146 71),(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨Z579,Z3949,Z579,Z579⟩,(R Z1373 u123 123),(R (R Z2143 u58 58) u170 170),Z2765⟩,⟨⟨Z742,Z4022,Z742,Z742⟩,Z1505,(R (R Z2299 u61 61) u173 173),Z2899⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3420,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z976 u148 148),Z4125,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1786,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z490,Z3897,Z490,Z490⟩,Z1181,(R u7 Z1976 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,Z3967,Z618,Z618⟩,Z1389,(R (R Z2194 u59 59) u171 171),Z2790⟩,⟨⟨Z792,(R Z4040 u84 84),Z792,Z792⟩,Z1537,Z2337,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3100 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),(R Z4045 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1543 63),Z2343⟩,⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z4130,Z1013,Z1013⟩,(R u100 Z1828 100),Z2464⟩,⟨⟨Z501,Z3902,Z501,Z501⟩,(R (R Z1215 u84 84) u96 96),(R u71 Z1994 71),Z2652⟩,⟨⟨(R u6 Z635 6),Z3972,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,(R (R Z2217 u105 105) u123 123),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,(R Z4064 u96 96),Z866,Z866⟩,(R (R Z1611 u64 64) u160 160),Z2371⟩,⟨⟨(R u1 Z373 1),Z3519,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨Z528,Z3920,Z528,Z528⟩,Z1277,(R u100 Z2048 100),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z674 70),(R Z3990 u96 96),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,Z2250,Z2819⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3313 u96 96) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z913,Z4083,Z913,Z913⟩,Z1693,(R u63 Z2390 63)⟩,⟨⟨Z433,Z3632,Z433,Z433⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z557,Z3936,Z557,Z557⟩,(R (R Z1344 u59 59) u155 155),Z2119,Z2753⟩,⟨⟨(R u71 Z717 71),Z4008,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R u100 Z2266 100),Z2871⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z4113,Z958,Z958⟩,Z1758,(R Z2431 u127 127)⟩,⟨⟨Z468,Z3756,Z468,Z468⟩,(R u71 Z1155 71),(R u70 Z1949 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z592,(R Z3954 u96 96),Z592,Z592⟩,Z1378,(R (R Z2164 u105 105) u122 122),Z2771⟩,⟨⟨Z752,Z4027,Z752,Z752⟩,Z1516,(R u125 Z2316 125),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),(R Z4050 u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1550 63),Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1835 100),Z2475⟩,⟨⟨Z507,(R Z3906 u84 84),Z507,Z507⟩,(R u57 Z1226 57),(R u71 Z2003 71),Z2660⟩,⟨⟨(R u6 Z644 6),Z3976,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,(R (R Z2222 u105 105) u123 123),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3187 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z4069,Z880,Z880⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4154,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1864,Z2511⟩,⟨⟨Z534,Z3924,Z534,Z534⟩,(R (R Z1294 u58 58) u154 154),Z2061,Z2704⟩,⟨⟨Z682,Z3996,Z682,Z682⟩,(R (R Z1451 u61 61) u157 157),(R u100 Z2254 100),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z4087,Z924,Z924⟩,(R Z1716 u36 36),(R u63 Z2396 63)⟩,⟨⟨Z442,Z3642,Z442,Z442⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2580⟩,⟨⟨Z569,Z3942,Z569,Z569⟩,(R (R Z1348 u59 59) u155 155),Z2128,Z2757⟩,⟨⟨(R u71 Z726 71),Z4012,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2272,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z964,Z4117,Z964,Z964⟩,(R Z1769 u36 36),Z2435⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,Z1164,Z1958,Z2627⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1382,(R Z2169 u122 122),Z2780⟩,⟨⟨Z761,(R Z4032 u84 84),Z761,Z761⟩,(R Z1529 u96 96),Z2330,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z4055,Z845,Z845⟩,Z1572,Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z4140,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1839 100),Z2485⟩,⟨⟨Z516,Z3910,Z516,Z516⟩,(R u57 Z1234 57),Z2019,Z2675⟩,⟨⟨(R u6 Z651 6),(R Z3982 u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1423 u84 84) u96 96),Z2227,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3198,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u84 84),Z4073,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1655 1),Z2381⟩,⟨⟨(R u65 Z396 65),Z3551,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4159,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1875 u5 5),Z2547⟩,⟨⟨Z543,Z3928,Z543,Z543⟩,Z1312,(R u57 Z2074 57),Z2719⟩,⟨⟨(R u7 Z694 7),Z4000,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1475 u89 89),(R u100 Z2258 100),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3322,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,(R Z4093 u96 96),Z942,Z942⟩,Z1725,Z2409⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,(R u71 Z1139 71),(R Z1926 u166 166),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z576,(R Z3946 u84 84),Z576,Z576⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2140 u58 58) u170 170),Z2761⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2285,Z2887⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z973 u148 148),Z4121,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u100 Z1777 100),Z2448⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,Z1174,(R u7 Z1968 7),(R Z2643 u113 113)⟩,⟨⟨Z610,Z3964,Z610,Z610⟩,Z1386,(R (R Z2191 u59 59) u171 171),Z2784⟩,⟨⟨(R Z786 u96 96),(R Z4037 u84 84),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1534,Z2334,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z4059,Z856,Z856⟩,Z1589,Z2366⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4144,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1848 100),(R u57 Z2493 57)⟩,⟨⟨Z524,(R Z3914 u96 96),Z524,Z524⟩,Z1271,Z2039,(R u100 Z2681 100)⟩,⟨⟨(R u70 Z667 70),Z3986,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2235,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3302,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4079,Z902,Z902⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4165,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2554⟩,⟨⟨(R Z553 u140 140),Z3932,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z4004,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1484,Z2262,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,(R Z4097 u96 96),Z952,Z952⟩,(R u100 Z1733 100),Z2415⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2594⟩,⟨⟨Z580,Z3950,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),Z2154,Z2766⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,Z1506,(R (R Z2300 u61 61) u173 173),Z2903⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z977 u148 148),Z4126,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1789,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z493,Z3898,Z493,Z493⟩,Z1184,(R Z1979 u167 167),Z2647⟩,⟨⟨Z619,Z3968,Z619,Z619⟩,Z1390,(R (R Z2195 u59 59) u171 171),Z2791⟩,⟨⟨(R u1 Z795 1),(R Z4041 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1538 63),Z2339,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472486 ok2472486)
