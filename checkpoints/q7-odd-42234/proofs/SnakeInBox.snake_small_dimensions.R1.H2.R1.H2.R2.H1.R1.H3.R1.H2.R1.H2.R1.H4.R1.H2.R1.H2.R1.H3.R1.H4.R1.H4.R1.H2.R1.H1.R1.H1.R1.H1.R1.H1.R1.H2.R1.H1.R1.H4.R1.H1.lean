import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471373 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140203773386943) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 16107044871) (lf 125906229502117) (lf 125906229502117)) (lf 14430101703) (lf 140202833862875)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 17046683688) (lf 4228243499) (lf 4228243499)) (lf 5436465227) (lf 130307766132901)) (node (node (lf 118209782210711) (lf 3359067) (lf 118209782210711) (lf 118209782210711)) (node (lf 450585) (lf 126459138850916) (lf 450585) (lf 450585)) (lf 990910679573217476) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341855) (lf 999920078253801626) (lf 132507057856721))) (node (node (node (lf 873787397950718084) (lf 1157564759124410608) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 12482723857) (lf 127005875298467) (lf 127005875298467)) (lf 14564335813) (lf 9371954918370892693662)) (node (node (lf 3422740499) (lf 3277107) (lf 3422740499) (lf 3422740499)) (node (lf 3288719405) (lf 119858981978166) (lf 3288719405) (lf 3288719405)) (lf 16040714443) (lf 13208364209366475784230)) (node (node (lf 972861642219094152) (lf 3391845) (lf 972861642219094152) (lf 972861642219094152)) (lf 33539064487963) (lf 118211661586583) (lf 16980484269)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 1144019321196232862) (lf 68725987057693) (lf 679987))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 16643981329) (lf 11611234467) (lf 11611234467)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 86321931657363) (lf 3424579) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405331) (lf 138550948364346) (lf 3691405331) (lf 3691405331)) (lf 8855446076609906966672) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 4094124085) (lf 136903762043033) (lf 69826438291503)) (node (node (lf 123705863954585) (lf 16643981317) (lf 123705863954585) (lf 123705863954585)) (lf 13356277955) (lf 123709890928797) (lf 8523833435))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241787981) (lf 1892579)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (lf 14698569923) (lf 16040960227)) (node (node (lf 6241361947) (lf 3539321) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 104575551798932480008470554) (lf 140203773452495)) (node (node (lf 11476983971) (lf 12214255623) (lf 11476983971) (lf 11476983971)) (lf 15369543875) (lf 53332690001999) (lf 140754468831452)))) (node (node (node (node (lf 548883) (lf 1153061708313116862) (lf 548883) (lf 548883)) (node (lf 1026919682631049348) (lf 16912449543) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 127007486173379) (lf 123710025162911)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 117659824472116) (lf 7449600047) (lf 7449600047)) (lf 5302214727) (lf 1062977070778040484)) (node (node (lf 7896026205551489900678) (lf 3277149) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120623129) (lf 139653278580836) (lf 8120623129) (lf 8120623129)) (lf 990909030104334484) (lf 68727060930605)) (node (node (lf 4228128799) (lf 1089543) (lf 4228128799) (lf 4228128799)) (lf 69823216672815) (lf 53332555817045) (lf 141303419314353))) (node (node (node (lf 303109) (lf 1157563659344281824) (lf 303109) (lf 303109)) (node (lf 1035927981061849222) (lf 14362001425) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15637979273) (lf 53332689952801)) (node (node (lf 14161191059) (lf 3522869) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 131953610063926) (lf 7583703085) (lf 7583703085)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 32437673631771) (lf 3359079) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550600218) (lf 972895731106496662) (lf 139104396091597)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 4228358177) (lf 105181121531399715726917660) (lf 2039929))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 12550791339) (lf 17046683665) (lf 12550791339) (lf 12550791339)) (lf 14698520779) (lf 9445746397715736690848)) (node (node (lf 117108525670547) (lf 3195205) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (lf 5704933443) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 16711885013) (lf 16175194319)) (node (node (lf 1008894837821472912) (lf 17046683653) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13624729795) (lf 139103053717661) (lf 2072701))) (node (node (node (lf 647185) (lf 3326229) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 12080021544) (lf 15906218155) (lf 15906218155)) (lf 7315628109) (lf 1859747)) (node (node (lf 47832446984211) (lf 3342673) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 125358956118106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 51132995624981) (lf 15906660523)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 851282596235411612) (lf 122610379350227) (lf 62129856946257)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 15369609413) (lf 69825498701855) (lf 1153060608667254972)))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 14027382981) (lf 140202699612375)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 1892455)) (node (node (lf 1677910037) (lf 3318163) (lf 1677910037) (lf 1677910037)) (node (lf 3557105689) (lf 139653412798566) (lf 3557105689) (lf 3557105689)) (lf 1540282755446358086) (lf 16175177957)) (node (node (lf 6375596059) (lf 10200743941) (lf 6375596059) (lf 6375596059)) (lf 140200551866551) (lf 68725718605909) (lf 9445818464107209818288))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 15033171985) (lf 3288670245) (lf 3288670245)) (lf 1044949476048404616) (lf 12986944728738600452128)) (node (node (lf 945840594210685075) (lf 3391803) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131953275027600) (lf 116560715481146) (lf 131953275027600) (lf 131953275027600)) (lf 12396644407632502292496) (lf 1044962122311188646)) (node (node (lf 32437673615379) (lf 3506535) (lf 32437673615379) (lf 32437673615379)) (lf 103916399583387) (lf 14564384981) (lf 9298240007367613317292)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 1441185969645944864) (lf 123709890977949) (lf 17181909224))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 14698504387) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 136353669906516) (lf 3557072917) (lf 3557072917)) (lf 5839151123) (lf 136905372803303)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107765) (lf 15101272217) (lf 132507192058031)) (node (node (lf 2885984291) (lf 1105937) (lf 2885984291) (lf 2885984291)) (lf 15235375299) (lf 9298167940976811278492) (lf 1711436586065559612))) (node (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 14362001448) (lf 12684992677) (lf 12684992677)) (lf 15906480331) (lf 13134568226422340206628)) (node (node (lf 100615582834835) (lf 3473749) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282282134) (lf 138553095848026) (lf 12282282134) (lf 12282282134)) (lf 1531270608053633044) (lf 16040681643)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 1135011022027194524) (lf 121510733439131) (lf 13577312605488510795824)) (node (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 1630279) (lf 69825364451407) (lf 1720444884832075838)))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 12080021521) (lf 56628540203047) (lf 56628540203047)) (lf 14564335815) (lf 140202699579599)) (node (node (lf 1543675923) (lf 3457327) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 139650057355316) (lf 12819226791) (lf 12819226791)) (lf 14966989007) (lf 13208364209916567371846)) (node (node (lf 88520954912905) (lf 3440993) (lf 88520954912905) (lf 88520954912905)) (node (lf 991273) (lf 138555109113976) (lf 991273) (lf 991273)) (lf 12617996332616565440534) (lf 16980484325)) (node (node (lf 86441664369572614550798358) (lf 12080021509) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551833759) (lf 53332555767885) (lf 1007699))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 1342097980676988962) (lf 15435874321) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1663051) (lf 141302345490653)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (lf 16174948559) (lf 66527500755045)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 136904298930391) (lf 62129856897071)) (node (node (lf 6509830173) (lf 15435874309) (lf 6509830173) (lf 6509830173)) (lf 5033746499) (lf 139103053766861) (lf 140754200363224))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 15504023779)) (node (node (lf 7822230218758660702340) (lf 3195211) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12617949332) (lf 123159664394326) (lf 12617949332) (lf 12617949332)) (lf 14295916691) (lf 16175145189)) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 1794139) (lf 16040911055)) (node (node (lf 6644129827) (lf 327687) (lf 6644129827) (lf 6644129827)) (lf 55531042086981) (lf 53332690034775) (lf 141304224653533))) (node (node (node (lf 1302663) (lf 3490079) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 15435874344) (lf 1433647) (lf 1433647)) (lf 15906480325) (lf 130307766132963)) (node (node (lf 118209782161559) (lf 3424599) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421737) (lf 131956428636256) (lf 3691421737) (lf 3691421737)) (lf 121510330785941) (lf 130857723052202)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 4228341791) (lf 122610245001371) (lf 141303419363565)) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12027736546106338197510) (lf 105784551419033653416149022) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 286727) (lf 140754603065566) (lf 286727) (lf 286727)) (node (lf 810742502000967812) (lf 16107233392) (lf 810742502000967812) (lf 810742502000967812)) (lf 15503843527) (lf 123710025195679)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 5436465223) (lf 128108474179749)) (node (node (lf 6715326495144419672198) (lf 3391835) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 991287) (lf 131956697071716) (lf 991287) (lf 991287)) (lf 8117540287063797563540) (lf 62129722662989)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 69823216705591) (lf 990912328639266970) (lf 141303419347153))) (node (node (node (lf 1089541) (lf 1157564759124410592) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 12483436602) (lf 127005875364007) (lf 127005875364007)) (lf 15638077637) (lf 9371950412022486253726)) (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (node (lf 62125695688745) (lf 123157516910646) (lf 62125695688745) (lf 62125695688745)) (lf 14966972615) (lf 128108608643271)) (node (node (lf 972865490711134344) (lf 3424613) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638576115739) (lf 122609976533143) (lf 139104396091621)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 1144019320927797406) (lf 68725718556749) (lf 1666398938913718322))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 16644186232) (lf 12550774955) (lf 12550774955)) (lf 13893214411) (lf 8302034753247350751392)) (node (node (lf 99516071190675) (lf 3457347) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 1728595) (lf 66528037642341)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 15101272277) (lf 13503521126143398363182)) (node (node (lf 123705863938201) (lf 16644087928) (lf 123705863938201) (lf 123705863938201)) (lf 13624713411) (lf 139103322218701) (lf 8523833403))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 7315529805) (lf 15504007363)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405351) (lf 138552827412566) (lf 3691405351) (lf 3691405351)) (lf 14698569875) (lf 16040960203)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 104576584825608357357961242) (lf 140203773452463)) (node (node (lf 15235080355) (lf 12214919222) (lf 15235080355) (lf 15235080355)) (lf 125907840311491) (lf 69825498701911) (lf 140754468831420)))) (node (node (node (node (lf 548899) (lf 140203706269886) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 127008023044291) (lf 140202833862863)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 91277957943850287122169894) (lf 119858847760436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6375989323) (lf 1044961022799544484)) (node (node (lf 7896026205551422750854) (lf 3342685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 434217) (lf 131956831289446) (lf 434217) (lf 434217)) (lf 990910679573102740) (lf 68726792429645)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 69823216672799) (lf 68725987057755) (lf 9445818464107210014928))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 1035927981531652230) (lf 14362484822) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15638143185) (lf 53332555735073)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 7583703081) (lf 136351656640566) (lf 7583703081) (lf 7583703081)) (lf 1712209) (lf 1071984270166999238)) (node (node (lf 50029859676187) (lf 3408231) (lf 50029859676187) (lf 50029859676187)) (lf 94905178115550791936065562) (lf 999917878962077846) (lf 139104396091565)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 516145) (lf 123709890978005) (lf 25233924200))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 12550758563) (lf 17046839422) (lf 12550758563) (lf 12550758563)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 125358553464916) (lf 3557187621) (lf 3557187621)) (lf 5704933395) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 14564368537) (lf 16175194287)) (node (node (lf 1008894837687255184) (lf 17046741118) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14161600707) (lf 9298167940976811344076) (lf 68727731888189))) (node (node (node (lf 647175) (lf 3211543) (lf 647175) (lf 647175)) (node (lf 11879686309) (lf 12214255656) (lf 11879686309) (lf 11879686309)) (lf 14027432139) (lf 1876069)) (node (node (lf 47832447049751) (lf 3375445) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (lf 46734814781461) (lf 15906463915)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 1135011022429913260) (lf 122610379350219) (lf 62129856913489)) (node (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (lf 15369674949) (lf 52232909938767) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 141304358969585) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 14564253893) (lf 122610245099679)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 57731273482311)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120606761) (lf 136355548954736) (lf 8120606761) (lf 8120606761)) (lf 1540282755446358038) (lf 16980517101)) (node (node (lf 4228112407) (lf 10201636888) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 51133398294557) (lf 9445818464106941382832))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 89464347790445215167578120) (lf 15033573472) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1044953874094915720) (lf 1585320401457250336)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 131953275011216) (lf 117660227125306) (lf 131953275011216) (lf 131953275011216)) (lf 12396716465226540220432) (lf 1071983720075411622)) (node (node (lf 50029859659795) (lf 3309933) (lf 50029859659795) (lf 50029859659795)) (lf 105015911211163) (lf 136903762043093) (lf 1957999)) (node (node (lf 2214846493) (lf 15033475168) (lf 2214846493) (lf 2214846493)) (lf 1597507) (lf 121510733455565) (lf 17181909208))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14430150867) (lf 16175145191)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 136904298930329) (lf 140203907735759)) (node (node (lf 3422855203) (lf 1187975) (lf 3422855203) (lf 3422855203)) (lf 8338874188302428700867) (lf 9298154428528259072156) (lf 14020088513050138345532))) (node (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 14630469672) (lf 15906218149) (lf 15906218149)) (lf 14027432133) (lf 13134550210374361710628)) (node (node (lf 118207768879251) (lf 3490133) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465886920854) (lf 139652607492186) (lf 104465886920854) (lf 104465886920854)) (lf 12544200348022960848916) (lf 15235375275)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 121510733373595) (lf 13577312605488242360368)) (node (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883331) (lf 69825364451359) (lf 1720444884831944766)))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027382921) (lf 140202699579551)) (node (node (lf 1812111379) (lf 3522863) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 102266795671606) (lf 16040452263) (lf 16040452263)) (lf 16040730831) (lf 13208364209916567371814)) (node (node (lf 720660063086346376) (lf 3473761) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 991257) (lf 139654620758136) (lf 991257) (lf 991257)) (lf 119311441748167) (lf 15906676941)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 860289795624386718) (lf 68725987057749) (lf 1007667))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 1486230763086635074) (lf 141302345490649)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 126456320278586) (lf 3557187603) (lf 3557187603)) (lf 15101206733) (lf 57731273498665)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366643761306) (lf 123709622509721) (lf 69826572574799)) (node (node (lf 6509830169) (lf 15436128358) (lf 6509830169) (lf 6509830169)) (lf 6644359235) (lf 139103053766813) (lf 8523849851))) (node (node (node (lf 1679505) (lf 3260687) (lf 1679505) (lf 1679505)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (lf 6241755211) (lf 1876195)) (node (node (lf 7822230220957683957892) (lf 3244363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148048020) (lf 125358687682646) (lf 12148048020) (lf 12148048020)) (lf 14698602707) (lf 16712016101)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 52233044189211) (lf 16040911023)) (node (node (lf 11208532131) (lf 1105960) (lf 11208532131) (lf 11208532131)) (lf 11953868503918561476612) (lf 53332690034767) (lf 141304224653501))) (node (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 16107044904) (lf 3288719399) (lf 3288719399)) (lf 15906611405) (lf 128108474425541)) (node (node (lf 100615985488019) (lf 3473751) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421721) (lf 136354475212896) (lf 3691421721) (lf 3691421721)) (lf 121510599237829) (lf 129757540335786)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 8523341883) (lf 120410684874907) (lf 132507192107217)) (node (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 13893165251) (lf 105785658228184424664121374) (lf 141304358887647))))) (node (node (node (node (node (lf 548871) (lf 140754603065534) (lf 548871) (lf 548871)) (node (lf 1026915284114751620) (lf 16643981319) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15503909063) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 7895918115861830975622) (lf 3440987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691323417) (lf 136354743648356) (lf 3691323417) (lf 3691323417)) (lf 990910679573217428) (lf 62129722662957)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 69823216705583) (lf 999919527894007962) (lf 141303419347121))) (node (node (node (lf 73733) (lf 1157564759124345056) (lf 73733) (lf 73733)) (node (lf 819750800901554310) (lf 14227767313) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027366537) (lf 1843297)) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 125356540198966) (lf 7583703087) (lf 7583703087)) (lf 16040714439) (lf 131407277777063)) (node (node (lf 972865490711117960) (lf 3457381) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178124558541550665770) (lf 999917878962176198) (lf 132507057823949)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 516157) (lf 68725718556701) (lf 1859795))) (node (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649251) (lf 16912449553) (lf 102816082649251) (lf 102816082649251)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 117108257235091) (lf 3490115) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 5839167571) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 136904298930389) (lf 16175194343)) (node (node (lf 725166411895472272) (lf 16912449541) (lf 725166411895472272) (lf 725166411895472272)) (lf 14161584323) (lf 139103322218653) (lf 8255135803))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 15504007331)) (node (node (lf 47832447000599) (lf 3244369) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 139652339056726) (lf 34638307680295) (lf 34638307680295)) (lf 8043744303020015894674) (lf 16040960171)) (node (node (lf 4093911069) (lf 3195259) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 104576584816600607743361050) (lf 9372026984762097385646)) (node (node (lf 15235113123) (lf 12482723847) (lf 15235113123) (lf 15235113123)) (lf 125908377182403) (lf 53332690001951) (lf 140754468700348)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 127008023109831) (lf 140202833862815)) (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 7449731147) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3162463) (lf 1253401) (lf 1253401)) (node (lf 434201) (lf 136354877866086) (lf 434201) (lf 434201)) (lf 1761367) (lf 68726792429613)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 105015911309487) (lf 53332555816989) (lf 9445818464107210014896))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 1044953874766020804) (lf 1585320401457348688)) (node (node (lf 14161207443) (lf 3522871) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192783) (lf 1071984270166999206)) (node (node (lf 32437539397651) (lf 3424615) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 999917328870719638) (lf 139104127590605)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 516129) (lf 123709890977997) (lf 141303956185305))) (node (node (node (lf 368645) (lf 3244301) (lf 368645) (lf 368645)) (node (lf 837765199746654370) (lf 10200875032) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893198019) (lf 1859683)) (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834773) (lf 126458065109076) (lf 33538661834773) (lf 33538661834773)) (lf 6107619411) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 136903762026649) (lf 140203907735783)) (node (node (lf 1335331) (lf 139271) (lf 1335331) (lf 1335331)) (lf 15235342531) (lf 8265136760400524181660) (lf 1711436586065690716))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 12482723880) (lf 12685025453) (lf 12685025453)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 84022336846697872777953286) (lf 3391829) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752183462) (lf 131956025983066) (lf 12752183462) (lf 12752183462)) (lf 1531274456545771588) (lf 16040878283)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 1135011022429913244) (lf 122610379350171) (lf 13577312605488510992464)) (node (node (lf 55528357404707) (lf 14362001415) (lf 55528357404707) (lf 55528357404707)) (lf 125908377247941) (lf 69825364451415) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 327697) (lf 56628003266595) (lf 56628003266595)) (lf 15637995717) (lf 140202699612367)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (lf 14027448523) (lf 61029942616135)) (node (node (lf 84122774184073) (lf 3375457) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606745) (lf 138554572243056) (lf 8120606745) (lf 8120606745)) (lf 1540278906820018198) (lf 16175177933)) (node (node (lf 6375596055) (lf 327685) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 68725718605901) (lf 9445818463007429755056))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 1044953874766020744) (lf 1585320401323032608)) (node (node (lf 46730922074131) (lf 3522875) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (lf 123709085573325) (lf 1908841)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 119311441764505) (lf 69826572574823)) (node (node (lf 2214846489) (lf 15301640197) (lf 2214846489) (lf 2214846489)) (lf 4765294659) (lf 139103053766869) (lf 16712007896))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 1679437) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (lf 14698586323) (lf 16712016103)) (node (node (lf 981886983818403986) (lf 3375481) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107741) (lf 16711884953) (lf 140203907735727)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 9298167940976408625308) (lf 14020088513050138345532))) (node (node (node (lf 1433745) (lf 3244315) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 15033172008) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 13134568224772871192612)) (node (node (lf 100615985504407) (lf 3359063) (lf 100615985504407) (lf 100615985504407)) (node (lf 104465886920854) (lf 125359358771296) (lf 104465886920854) (lf 104465886920854)) (lf 1531274456545656852) (lf 130857723248842)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 4228341815) (lf 122610245066955) (lf 13577312604388730732592)) (node (node (lf 55528894341157) (lf 15033171975) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 69825364418639) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 12214255633) (lf 100617059360931) (lf 100617059360931)) (lf 15638143175) (lf 8265145767599913156766)) (node (node (lf 3422724115) (lf 3162419) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 13893198023) (lf 13208337187768711561254)) (node (node (lf 7969714099905612644488) (lf 3490145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120508441) (lf 139654889193596) (lf 8120508441) (lf 8120508441)) (lf 119311441748119) (lf 15906676909)) (node (node (lf 10805829783) (lf 12214255621) (lf 10805829783) (lf 10805829783)) (lf 1144019321196298414) (lf 53332555767837) (lf 811091))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 16107044881) (lf 11745468587) (lf 11745468587)) (lf 1486237360290627659) (lf 141302345490641)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (lf 16174948557) (lf 66528037642343)) (node (node (lf 87421711769747) (lf 3375473) (lf 87421711769747) (lf 87421711769747)) (lf 104466155389082) (lf 16711885015) (lf 69826572574767)) (node (node (lf 87046200935750735069642768) (lf 16107044869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6644392003) (lf 123709890928845) (lf 8389615707))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 125354526933016) (lf 7315234853) (lf 7315234853)) (lf 7315497035) (lf 15369789635)) (node (node (lf 7822230220957885309060) (lf 3260747) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 14430134467) (lf 16712081641)) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 51133398278171) (lf 17114718415)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 11953940561512599404548) (lf 69825498701915) (lf 141304224522429))) (node (node (node (lf 1695879) (lf 3211553) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 16643981352) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898132676) (lf 128108474425509)) (node (node (lf 118208171532435) (lf 3490135) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120623157) (lf 138553498501216) (lf 8120623157) (lf 8120623157)) (lf 121510599237781) (lf 130857051963562)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 8523341879) (lf 999920078253867210) (lf 141303419363561)) (node (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 14430036163) (lf 123710025195735) (lf 141304358887615))))) (node (node (node (node (node (lf 286739) (lf 140754602934462) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 16644104312) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 118211393151171) (lf 140202833862871)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 7449747535) (lf 1062977070778040516)) (node (node (lf 7896026202252887867526) (lf 3490139) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120623145) (lf 138553766936676) (lf 8120623145) (lf 8120623145)) (lf 972894631594852500) (lf 68727060930637)) (node (node (lf 2214846487) (lf 1105925) (lf 2214846487) (lf 2214846487)) (lf 69823216705567) (lf 1810525) (lf 141303419314385))) (node (node (node (lf 172037) (lf 1157564758855909600) (lf 172037) (lf 172037)) (node (lf 1035923583015338118) (lf 14228267092) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15638143173) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 126456051843126) (lf 62125695672361) (lf 62125695672361)) (lf 16040845519) (lf 128108608413863)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 999917878962176150) (lf 132507057823917)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 4228358193) (lf 105180088500219139439820828) (lf 1851602))) (node (node (node (lf 237585) (lf 3383707) (lf 237585) (lf 237585)) (node (lf 11745452195) (lf 16912621692) (lf 11745452195) (lf 11745452195)) (lf 13758980291) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3178821) (lf 99516339626131) (lf 99516339626131)) (node (lf 92484965266054652776169490) (lf 119860995244116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6107603027) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3506545) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 123709622493337) (lf 17114734831)) (node (node (lf 1008894837821505680) (lf 16912523388) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15235326147) (lf 139103053717709) (lf 13946306041455445753914))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 7315497029) (lf 1859779)) (node (node (lf 47830836371475) (lf 3260753) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 123159932829786) (lf 30239992635415) (lf 30239992635415)) (lf 1744981) (lf 15906660555)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 139100905971869) (lf 104576584825607806998102042) (lf 1974385)) (node (node (lf 1017906985415508131) (lf 12483354682) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14295867589) (lf 69825498701903) (lf 139104060407996)))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3211615) (lf 18143619768341) (lf 18143619768341)) (node (lf 991285) (lf 138553901154406) (lf 991285) (lf 991285)) (lf 52232641470535) (lf 13429734148748914294828)) (node (node (lf 4228112411) (lf 1187973) (lf 4228112411) (lf 4228112411)) (lf 105015911309471) (lf 51133398294605) (lf 8892402629997261095088))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 14630920282) (lf 2751782949) (lf 2751782949)) (lf 972891882010476680) (lf 1585320401457348640)) (node (node (lf 14161240211) (lf 3359035) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 139650191573046) (lf 97318457409680) (lf 97318457409680)) (lf 62128917192781) (lf 8781695141208057757862)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 123709622509781) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 499745) (lf 139103322218715) (lf 140754200363224))) (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 14698537163) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 131955623329876) (lf 29140480991253) (lf 29140480991253)) (lf 5839151171) (lf 15638257893)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 16711950553) (lf 132507192058063)) (node (node (lf 2617548835) (lf 1187847) (lf 2617548835) (lf 2617548835)) (lf 14161633475) (lf 9298167940976811344028) (lf 1711436586065690684))) (node (node (node (lf 647199) (lf 3326231) (lf 647199) (lf 647199)) (node (lf 15906250925) (lf 14227767336) (lf 15906250925) (lf 15906250925)) (lf 14832738507) (lf 13134568226422340206660)) (node (node (lf 87421443301523) (lf 3424597) (lf 87421443301523) (lf 87421443301523)) (node (lf 12752183446) (lf 136354072559706) (lf 12752183446) (lf 12752183446)) (lf 1531274456545771540) (lf 16040878251)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 1135011022429847708) (lf 121510733439179) (lf 13577312605488510992432)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 8412670172895966150788) (lf 52232909938719) (lf 1720444884832075870)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 1187880) (lf 56628540137507) (lf 56628540137507)) (lf 13356277897) (lf 140202699612319)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 14027448519) (lf 61029808365639)) (node (node (lf 119307280507029) (lf 3408225) (lf 119307280507029) (lf 119307280507029)) (node (lf 335897) (lf 139654083887216) (lf 335897) (lf 335897)) (lf 1540282755446259734) (lf 16175177901)) (node (node (lf 6375858207) (lf 1089576) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 68725718605853) (lf 1007715))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 15302008932) (lf 32438747504683) (lf 32438747504683)) (lf 1044953874766004360) (lf 123710025212121)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (lf 15101206735) (lf 62129454243941)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 15101272279) (lf 62129856897103)) (node (node (lf 6509830175) (lf 15301910628) (lf 6509830175) (lf 6509830175)) (lf 5033730115) (lf 121510733455517) (lf 140754200363224))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 5436448843) (lf 6913024035)) (node (node (lf 7822122132367603810436) (lf 3162443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12617949348) (lf 119861129461846) (lf 12617949348) (lf 12617949348)) (lf 14295916739) (lf 136905372803301)) (node (node (lf 981886983952621714) (lf 3408249) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810925) (lf 9150593986187843240088) (lf 17114718439)) (node (node (lf 3422904355) (lf 10201653272) (lf 3422904355) (lf 3422904355)) (lf 55531042021443) (lf 1826911) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3277083) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 15301640232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738501) (lf 13134568226422339960868)) (node (node (lf 118208171548823) (lf 3408215) (lf 118208171548823) (lf 118208171548823)) (node (lf 450613) (lf 126458870415456) (lf 450613) (lf 450613)) (lf 121510330785989) (lf 130857723248810)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 4228341807) (lf 122610245066907) (lf 132507192107241)) (node (node (lf 88253503491431971867082756) (lf 15033491552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12027664488512300269574) (lf 69825364418591) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 12215001142) (lf 127005338427555) (lf 127005338427555)) (lf 15637995657) (lf 9371954918371161129118)) (node (node (lf 1812127763) (lf 3227955) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966972619) (lf 13208364209916567142438)) (node (node (lf 972865490711134356) (lf 3514795) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531963) (lf 122610110881943) (lf 16980484301)) (node (node (lf 12819112095) (lf 12214902838) (lf 12819112095) (lf 12819112095)) (lf 1144019321196298398) (lf 68725987057741) (lf 811059))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 16107315312) (lf 102815948431523) (lf 102815948431523)) (lf 113813212455107) (lf 141302345474265)) (node (node (lf 83418980732527781374738436) (lf 3391811) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (lf 16175079633) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 14564384921) (lf 69826438291535)) (node (node (lf 123705863954589) (lf 16107217008) (lf 123705863954589) (lf 123705863954589)) (lf 97322144410151951708749891) (lf 139103322218709) (lf 8389615675))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 126454038577176) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 15369789603)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (node (lf 103366241058964) (lf 131955757547606) (lf 103366241058964) (lf 103366241058964)) (lf 14430134419) (lf 1117024664621465828)) (node (node (lf 4093878299) (lf 3506553) (lf 4093878299) (lf 4093878299)) (lf 139100906021045) (lf 104576584825608357357961290) (lf 17114718383)) (node (node (lf 15235063971) (lf 12080701492) (lf 15235063971) (lf 15235063971)) (lf 14295802051) (lf 53332690034719) (lf 139104127525053))) (node (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 16912449576) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 130307766132933)) (node (node (lf 118209782145171) (lf 3539287) (lf 118209782145171) (lf 118209782145171)) (node (lf 450601) (lf 139653010145376) (lf 450601) (lf 450601)) (lf 121510330671253) (lf 1941613)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 8523341871) (lf 999920078253867162) (lf 141303419347177)) (node (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (lf 15503777987) (lf 123710025195727) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2471373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f562a487ae97a70fd428884930d312f4647c895b12f92f3e42c88d392a6234a5e6c4cd0bd60fd42884bcb898e13c25e4c4d30a6214a25e3c74d0f252f1640f87ae978725e44944bc188ee018a5dfc64f0ce12ef60bf85d108de11ec37d4bbb902a2ee62a987b2974f11bc5d34bb789a614cc2934bb58d161a2423c872700c52eb62528bac9767092c37e4bb18e8a1bf25d7c1e905b92eb614e80849757204c4014ba988e2160a5d3c4710fc12e9632f87a697471d4c4078802974324844b68956971f03ac074821696e725144974b6b816613ba5b0cb6116e62bfa5b3c3950c36202a5b1c4d90f4d2d865b58afd16c62d84124824b048628cc4fb89b30f822d9c5738451089e11245b28021010a018c0a785bb16e12dce51989f716c209245b1824313662dac57e8b7306c6018c221808506be2a3419686f1171e202a5b9cb6b15fa2d845b186eb0fce2dac57e8b6116c61bc41248a3313ee2e841ca8391010a2a8c24f8b7310052e865b08b63048628cc4d9846f00c605cc19b4b6b96c62d84124824b048628cc4fb89b30f761ef457f8ae708a2113c2248b65004202140318b6b029e0e545cfc17f066d2dc619b81ad0afd2dae5b18b610492092c51989f713661eec3de8aff15ce11445b5802116d3053c2bf4b6396c2092c4fb89b316d22d8c5b28ae70f822bfc5b8833707222e765cd8aa2908321044924b9b85fe29d25ccc5550f652df628984ef16ef2e1c47a4b71936627dc5b0824b16c62d9457387bd15fa1e945be86f514662d445b480af027e2ddc5b84b7d936627dc5b0824b16c62d9457387bd15fa1f0457f8b690dca1f8c4068b71966a2bea5b1cb610492090c51989f713662dc45b18aff0f761f0457e8ae7029a053c0a3808516ba2d4403186f50b72129c2be4b6396e22d841248243146627dc4d98b7d15fa1ef4573814d029e051c5b58b6316ba018c2be8b7f88f61bd25becb6116d22dfc5b08b7116fa2e2637787a696fb2d8451989b302e60ccc5a88b6913ee1bd45ae87e30156203457d830317112dc65cc8b6116d22dc42c28ae70f822bfc3de8afd16fe2df43ec880296fb2e645b48b710b0a2b9c3e08aff0f7a2bf43f1880d10162df457d4b9993ee28cc5b48b710b0a2b9c3e08aff16c60e5419b4b7f8fce1ba43d34b7196d22d84124824b04862dc457387c10f7a2bfc57e8b7f0f4d2e5e55182f715192dfe37487e30ffe0cda5b8ca3313ee26cc2c18b6b15fe1eec57e8b710b76018a5b4cb610492092c51989f713660cc45bf8aff16d22bf43de8ae716ca16145b5c6170c2a02125b4cb7f15fe2d841968a3313660d7c5ba8a8d16d62da440687a70dde20125cac6610f4d2e4e3a38804972320bc0064b6b951a28cc4fb87a50dea2d8c5b58807171f06ac5c54b8d816e13ba5c5c2f717130bbc5514b87908e23aa5c2c8f50a212d6600681f516b12dfe5b083310496090c51989f713661eec3e08afd15ce0d8c0318b718b72160c5b2c4e309c200825b0ca3313662d845b287a506762dc45bf8aff0f761f0457e8ae706c60d842c18b838b72018a5bfcb7116c22d9419d833d0f4a28cc4fb89b3072a0e4c5b180850df22dd457e87bd15ce18542c24b7196c20cec19e8a3313ee26cc5b38aff072a0e4c0428443089e2dc25b2cb61067627dc5198b6515fe2dfc5b186fd0dee2d844d98b7515fa1ef4573844f010a2e061c9833c96ff2d9457f8b61072a0cf25bac36316a12dc657387bd15fa0d8c1b0806296cb2d8451989b30f762bf45b2833b16cf1eec57e836316cd2d9637d8b5106c60cea5b0ca3313ee26cc5b8817116c205340a78b5d16da2d8c57f87bb16ce2bf45a88b6496db1bdc37e827508e2018a5b0cb7102e228cc4d98ae716da1ef45b04b71946626cc5b8814f02862b9c19a87c10f7a2bfc57e839116a22a8c3f18b73901a0c0c57d4b71946627dc4d98b5d16ea05340a3833516e21bdc37e8b51089e2bf404287bb16e52dd65ba8afb15ce1f0457f833516fb0e445bdc30315452de617e8a8c96eb26cc4fb8b5d14660cd40d28b710dee1bf42388b7500422ddc0a3844f00c60214139829903cd2dde57381530f821ef40b98aff15fa20343f24b75946627dc228844d15ce02143e08b7387262bfa5b8c1a5146627dc4d9829d010a1d742508aff16ca1eec3e08afd15ce051c5a84b6d95ce1ef457e8b65146626cc0b8836106be018c546846f16d92dbe406880696db2b9c3de8afd0f822bfc3f08b6b901a2da61878afa96cf28cc4d987bb0f822bf457383610892018a5b2ca3313ee26cc37d86f90cce19a4010814f02922b9c3e08aff16c71d7c3ae808490af215c425c0551062212a5b0cb5115f920ae415800c96bf199c22886fa96bb199c334802096b700345acc0551056258c4244b57801a23844b1882a96ab1b0c3384b5391ae258c4704b518e421c7c0314b4f889e18542be4b4d87061fc25a5c70116930d443e74b47880a14925a2c44b07a5085e10b821916870034038882f12ce215a5a0c85700e12cfe3e68b3d907e25ba59dc3c707861bd259cc12314252cde07c8528966b0c6453a4b3381a2141a598c30315512cbe35e87aa965b034416d4b2b95221af45494b2986062c9e18c8a6a964b284c1808a1e96470b5c590c303061e2a0a58fcb1f160a2c3435b8b12963f2c7c58086bd16052c7e35c86c31615) (q (ReplayFast.packedGroup 6 0x2c451b80b30d6e13bc34c8d67978623aa5e7cbcf165e35a42028a3a979f358c3cc87970a1a273c043895512ae2564423883d107e24a44bb88ed123213b431684ad172a28ec39a86bd0fee1a6c34c828507160ed41fb8bcf00e1358e6b18a3b1ace290c2028d691a9a25526b4c095011e1eac35a8309086a14fc5094d679ac628ec6b2c095011e101436a853d0869358e39a87ef12ee25f4423883f12aa24b45978a431aba358629e87b49abf347c5094d5d8d6a1b6c51b8a170c9e356e109869a9a9718dc31c8d4b1a2522ae4ad88aa9ab325f46abc95b125935564c08bf109d9354e04a80930e261e526a8c7c1120225244bb855f0f461fbc21c864d0e661bd26a7c6610de9352e5be86371a96350a6a6c84712ee32226a5c091011e0c6c5098d4981f2048a6a3c057131e03e407f80d69a8b2df402d80570baa17f42e94d438606287a5becd3f16f9350647b896d129534fe69a8d3d148532b665688ec9a7b155469dca131a730c5c50b4d37812a023c03b89d300b6263c20783ef086134d618c8a169a6719643d34b7d9a66290c5be8b398122023c18d8b389a6701dc039805b00ae1ecc31c8621101a1752479c33f0fa1210e42188f319fd2dde5bb8cfe9a630fc42174d2f81ca06ec28988f5108e24543174d2d817233fc695c8ed107a34a648b8d1f837618ba5beca270bae161c03b807300b6015c68f86210baa2df45218d23901a1eca5beca2b01be2df40598d229a4f0c3c50d4d1f944e161c2eb86391a3d34963ab88049a3f347c6898d238122023c03989d31a4604940844d239a4203c468d4d218122023c03989d3024a041268fc0df145602cc5bec4c516f9347664189549a370c6c5094d1980e6015c68bc0af02a5345607285129a271ecc5214d1191d6039442388f50a25343e04a80930e8e343638987909a170aac3b74d09898a13b2683c7330d31341627181509a070fc42184d018e66200a67fc4c509dd33f6659867099f708843594cf984421ac267ac05b00ae33d267bc5af0fc933d627e85cc99e7203c3f148bb901e1f82422c845117533c62f187ee99df13142cd84ef18c21f52676c31714252cf659e892299d71ae43d54ce98d3628ea673c81d0fc133963688ce390321ec2670c0b305b52e4619f82d6905f259c417483190620f5c5c84cdf8372215e42b807099bb0fc428a4c1f8172307a66dc1e90dfe2efa5e3c0950126203c5e348499092015259fcb3f12b13366262882d817213ba415c82d1055335e4af8bf109dd33561a887d09837136c60d493980e21d0c42e891112711fd61bd87f499a7258c46b436d878611b41f7436b86da01741b54cd183b60b6a667c4d50afd333626d84d30ba5332e3a88cc9843e1ab2663cba708a532962068ca4998b13742058cc50d5614b43a8874f02020212662c01f08161aac35887510449330e29e854f15b1330623b83ee997f1d443c94cbd95b61adc56e4cbb8cb21a2a20cc527083214b25c1c5bb170532e620186aa980b14d46024cb78e8a1aaa65ac6d30d5932ce5d087aa99631f046444caf8f2a0a443c54cad907a245c3174cab92ae1eaa654c97d194f30dc3d54ca58e9e1aaa651c6ff0d0d328611082f0993f17643174c9d8706314a64dcbed12ad32661388062992f19843554c9384160bc2640c7cd17e72fa44b442338a821ed2012c9c119021ad406f8029004a324c4ce82f104161b744de82331329223639a8bf284670aac119888d107a248464ac6b50db61b5463e4c9385fe2652648c7471755323e25f87450f153236423897718a5322e2f18c8986fa1fca643cbd10a2132164ad88f896ef2ddc2884c8392f223d2640cc59132231fe2aa87b498fb26e45ef89b498f71c4c3f04c7989aa1e9a63bc65b0f4d31162428c44921b258c4864c158056009c60a485f922620ee038883b10bd31d61a5832698e713342ec856298e3053c2c24c4389b6310a637c8ed12da245a636c35f0fcd31ae0a7833c98d31c940314c678e7e1fba632c1ad05320e825efc02b00522f7a631c3eb0d0d30fe3948c3e98c32cf44774c5f8e6a3176327869898b7193c34e4c59862e265262bc64f0e6a1adc34d4c5587220cda629c5e30fe5314630c8c4f8ec2200a626c4050d55312e5f4891498930a640424c478a7a1eca5c3cb8712ed311624387ee914b25b44524c438bfa149a620c96d124130fe3958062987b1b743d74c3b880a14aa61cc3e70a0130de41f895890e3258c4384c35835a0e8a619c7f309261fc2618c5870afd21ce4b38872985f1c0435b8bbe985b144424887ee98571cec3f74c2986be0cda613c02b004e307a612c60b18471d744014c2187da018a60fc4c509e130761a387d09837183c60cc44f0b09305e3978062982b166c27a4c138e9a2012608c40b0a59303e3e88c0d92ae302e4b6896a981314cc3d94bcb8056009c5e54c078bae1fca602c4d30a51300e29e87ae980317743f94bff89a614bc303852697fb184c2964bf789aa2fda5fdc74710052fe6228858497ef16ac2bf48a9908a22a25fac3630fcd2fce42389770fe12fc642188f297df206c3d94925924a25144784bed92da23b25f5c95517d325e44bb4be7978625525f2c95912b625025f1c6110a592f862c587d097bf193c339488992a622225eec7450d5922be42388ae97b710145e44bd987d610da5ebc7190fc5) (ReplayFast.packedGroup 6 0x1c6432d86f508a637661e787a689ef2e2403a805700ee016c6ec865b1a6a290c38c8d230eca1b3434387af103613da6f1c7ab193613b227bc5cd09ee1e9a6f0c30f1a42286a6eec8110c91376e26987a69bb31ccc5c48a2f107a0254048805700b61c8c3a3865b1496376c5218ddd146637642e64ddf8db2318a6eec81d0c91376e39180950126206436b87949bb317743e087ef12fa256c4ac87ab0d6a318a6ebc4d30a4937161bd87f097132e246e2854f148537561af8bd69ba7006c00f84e490b321640384dd1967e1eaa6e7c459087537165c48dc386361544509411b81be046a46bc96311ae10ea67ac75710052e265178091011e015c02d8a330b9a33d45c4811b1b8534363998d0c9b87370c2a48a429b87284c27d8a330b0e14c451584cd0bb2370c4ad8dc49b9b203c5fd4dcb92b2256c48c8dc98bb2347a6e3c5871b8b246468f4dc3812a023c47c89590a220fc46d284309afb0ee421d4d5f8c5e0eb46294c4b989618ba5c4c587171214cc6ca4b89945613342ec8a2b01be144c47a8979122a152c6af491d923e247241fc83f0722287c02d8057171235f42e84da389a62d1a5c4c83f0722287c5c48d7d902a35f25c4c05b00ae175426a87a7107e0e4450f87fd107a2e245d58d7d8606290a5c4c05700b6175426a883d13a601644c7882916ba053c2c286f306760dc46dd8301142520fe41f883d10160cd419b8d7d1a322e226bec571029e302660487a6907f1f7402c805706e21f7419f8da30c7e205440b883d00b6015c405883f0ba635f402d80570ba6274c4c78b650ae236f6125833c907f291c521858700b6015c2d58a2f0f7a1f444b7883f124636f46668d209b7b1e9c60480cb0a0e0f543268a3f0eae196c51b8b1f1b6f1c043374da38fba20f402d80570baa174426a880b1afb1e9c604814f0b0a1bc419e4c0993a6263c5ae4b7d8e8e202a423c747105120f62c3807313a6175c5be88471812368c5218da7143e370c6dd8db70c721ffc51982ef1b7a041448b80cb107a0b644b58d7c9b87286c6e0c30b142d36fe19f83369b7702440478dba9b7b0244047862f0376284c6ddc5491b2d36e617b8a1a9b6f368c5218b7d1b6b15243d94db389861e9a6c4c7990a2535f619f8b7d1b1228fc6be8a470b0e1f443eb87bd0e0228bc51b8db18cb631e26bdcd7b0239368e693884716fa0c6c509854b1a430c0c18d8b39143e284c07880d11a4136266048d891026290c6d18d42983b1efc60e4da3981236244098a430c72211c03980770c3a2df426a87ff1b4536b63df8cd49b470c6c6d18a129b571efc5114da393a6263c17787a701e22d726c4cd7d148e30242c380950126016402b8da7143e36ac5218d890d6a1b4436b8a3b146e285c3278dad1b4625bc41f89230e8e20143c883910dfe0dbc5e78671143636be0f482d69b5b2df46be8a47067e0d4450d87b309fa0b626c4c095012636226d5ca470e8e025404987931b4a255c41e896b1b460d1c5118da9872220126d3c2ff142d369635a87aa9b47025404987d71b431bfc3a387909b3f20f44b587cc9b131d1c3c94d7d908e2df403b80730b6a16fc30e4c09908e2df403b80730c4216ac311484796fa211c6be8c09148535fe39a87ee9aef2f0c4b448479b1235dc6bf85d70b0e01dc03986390c3e15b44234d9d92ee366e4bc893c908f211c5234d998eca1bd2423ca1f14961eec03a8073074632244bb884712d21f4419f83471add365e06881249b132df46c48d959ada290a6c9cbf30fa136463e68d8f97e61fba6c6c7350d7a362e65487ee9b132df42998d491a75361e1a88d858c5e360e3e88d819816245a6a4c091011e35226bfcb7d00ee01cc2da85bf0c3d35de02b805b0c0e18442e88b7d1aee290c6becd1b16fa14c404a8091011e048c09285231af713fc2174bb38cd22eca6bbc80d1811341e1f88d069ae3032c16e4d6d8122023c181831b143e284c07c85350245352e4078d0e980b03e46024d45875218ba5e7c1f3177d2df602d805716fa2f3c30386110b992f3e6a28b7d144e175c02d80571496352c51985cd09b615ac2b68bcf147e35c404980950e261e443998d6d0b0e35dc42389770fee0dcc1bd8a231af31e9c377833c9aef1ad448a89550f56290c31781bb142635d62a087b29ae7211c4aa87aa9ae335b435a87130b0e01d44e98059131e1f743be88190df21bd452181e516ba1eac18d824d12aa255c5098337108e20f4079837312ee23b405887f301661e642774d6d8e2602540498d650e661d143ca8a3b0fba20645218d6d12ee211c4aa87ab0d82285a6b6c7ef0fee1f0c1b98d6e9acb025404987930fb21e3a5e7c05b00ae352c2e68b7d09b631dc5be8d4b1466016c02b85cd09b6161c2b68bcf143e35945218a370d861eac4aa8847125225dc6b64d6f866e288a6b6cb95146e292c2eb8095011e016c4c78a3b0e6a193c34d8d690fee1a6410583ef06e60fc4217851f05e9359652585d7012a023c02d898f0a7a359451d873518ee28dc35b864f1ad20fbc21783f10a461a64496883f12fa1fdc6b5c37305dd35a633387a69ac708b43b74d5d8cc228ea5e7ca4b144e175c6b18bcf1486292c3cc8797144e359451d87351ab9359e37f866e9abb359451d853d012a023c6b4842f086a0f546ae8d6709d935a64e9898f07e2148c3d38b5d0cb6))) (q (q (ReplayFast.packedGroup 6 0x34c45c2483f97b228fc47c8a3b181228dc35b864f1a7a2c94191883f0b6a289c26285af146601d44c7807700b6348c52587650bc61cd46ca8d3107de2cec3ec87b2981334f459288f90a1a025404789d300ee3022678c6db0f613276406880297b320fc40c86dd1aa520fe64e8549107d2d7640987ae907f20fc51f8b2511f23274286892d8dba343a491c7bb19e124863dd87cc907f0c8c64e84d5148e2c9447c8a3b0a1a20f403a8073131e274c6ee8dfb12421ccc39a8d47149620fc405839b1ade25bc4ad8923125a2f6451b864f0f4e37e45ae8507014a0bc4698820b0d3936ae15587749adf291c41e88f9147624846a38735149620fc51185871839248659288f91476291c64e8ddd0a1a37ec6dc8a37142e193c3808d6f1a620f54337892112da24fc6854d6f948e1c0447c8a3b0c9e161c5928c9d1bba14346fd86991ade24ac525896d12d6379c3e6883f1b5537ee35a8d0e9a6302540478d309bf30f541f58a370c9e1c046fac6b70cdd379e3d98ddd8a923276523883d012a024402b805b0baa32742a786489087307405c884312e5351e39987351006292a64ecb2511f228ec2868095011e274c03b85870c7e205440f8a4b147e1eec6048a370c9e1c0435b8d6f0f9a0fc44b7842f12b60f54491866e98131b6c21b843507c2103a5b2c56f0f4d23e641e8ddd1a260c8c3308ddd172a263c4e98b650ade15c46f38a23181216d402d84e107de351c5198b25144e131436a8a4b0bc61f0c47c8c9d0fe6287c1b9822105d923e604a808f12fa256c47c8d030a21379e12586fb0fbe0cea6eecd470daa015c02d85d51b9715243da4c098daa351c519866106462c944c789d30b0e372c52385b50e32289c3438689098a0f5427688eb12f223d46ee87571496178c28883f118121ac26eec6610d5a302660487a69b97351c02b805b0f9217546dcc54917b1368e2a787b49a8f1b543d8863f0f69346e63084ec91df256c4774d13901a33d2686c9250cdd30260ed8b64978f256c4914b259456346c521853d1a36290c5928d23064628ac26d883d0a4e263c4e98bc7149620f41918a2b1a36290c59284db0a4a0fc403a8073143e0e8c1be8c09103228fc3da86b50f4e19343518d0d167228ec6a3897e9813346c6894b25964a346c5218a2b00ae016c29985390ba92c966048a1f1b72368c68d8a43181236ec5924dc78de616126d1c83d1456346c521832309b6302450f8a47012a024402b805b0b0e1754324881f102a28fc52587bb06fa368c3f8897b12da25ac3e6870118ee28da6d1ca3f09b62ce43d34c099456346c521832309b620f46d185390a4e03fc6044da39456346c521832309b620f402b898f13a6016c2ea8bb7178f03fc5e34d7b8dae1ed26b7c7bb0e02317c6bb87cc9acb14c46d14d5182ca18ba68dcd1b1a8522b645e88ac9a370c8c51584db107a3544293853f1a35354651580f91a35351e5b986989a4f1d146b24d0d931e274c59c87f10f86288c5ae814f0b0a2e26379833c96731cd46ae45d389b61e9a27bc7330ded0c8e41e80950122023c02b805b0b0e28bc5c483230b9a174c324881d1bba379c3ee87d9147e292c5218d6f14560c6c5098303167204946a38a1e864713dc51b8b89145e0254048808f0b0e35442df8a331bea290c1918a3f0d86343451584cd0bb21eac6e58955142625e447a85110a260fc406f8d7a978f2d743d34323971220f41918bc71b4628aa5e3cdf5148635442df8a33145e2e24048808f099a17645e386b50f5625644aa895b12f2371c47a8a130a26037c08e80d11a4d362e3e08d8a978f35442df8a33145e17642668323171202540478d65178e1ccc52587c10fde25f44ad88f90a220fc421a432397120c8c6868d0e9b2b144434c8d6d96e623ea687c095011e274c03b8435086e0f7c2074d0d9bea3652191cd0d1bea290c6a88a2f0b0e1f743ec880f149635b451583231b4934366fa8a43147613dc51b86b91aa216fc5198a2f1a1a343c5254d0d8f8217746868d8a9beb37d45c487b29a1b02540498d0c9bef1adc62f8d590fe537d66a885bf146628bc4068a4b0bba1f0440c8a3f09ee2e246fa80950122023c21784ff024a34ea6faca3707e237cc51d86b70e6a317c6ac87ee9be71b543da4d519aa2290c50b8317061637c65098dbb143537be38087cd12de256c4ac8dd18d861eaa6a8c4f7146e2e2402b805b0ba220f404a80910c92354451f86c3148e161c51787bd0e0237426f5cca712dd354640f8d51148513e604a80930dfe1d143c744f789ee015c02d85d31bd613e26f6c96d12d633526f5c4d318ed378636686ac92ef1b343da44f9907a02545c4809100ae016c27b85d10c92174c27c8a4b102a378452144f9945e2e2402b805b09ee174c2c3897709f12f6636d8bd892ef0cfc51585ed148e1ef43e8896912f225dc3f78bd90d9e1b6451d8d218e6a28fa27cca2b145e17b45c4805700b613dc2e98a470f7a161c6f5897b12da25ac66a8a1b09f2348452144f98f6a0b6416b84f90cfa1e9a6f5ca2f148e1ef43f9837306f6288c19b8d1918ed35be19187ab0d92285a191c5ed099a255c4ac895512da256c4bc890312fa0c8a6a8cd6d1bc10c8e3e08d510ac61fcc0938373064635ba5ecc095011e2f626f2c3f10a2113de27b8de49bd325144a14de7903619226f2c07700b6) (ReplayFast.packedGroup 6 0x244441b484f926e213a41cc937107120d649b883491bb24dc47348d9926e237242dc95310b520ce4a98832910b254c442486592a621923e3c9670f8d23164b388d89123259c448488392ce220a431c96710c521764b1885c911f258c447489f92b6227a44bc95b112d230e4b6894a913325b444c48c192da240a458c96d116122764bc889c917b25e44804853917a214a45ac8bd116921e648f88788333247c0cc48bf923e241a450c91f11f90efe4a283be851725141454261928a09823e3c9650f8d1e8e4a887a2913f25343d1489d92921e8a44dc94f0f450efe46183be913322fc1df489791820efa43cc8c5077d0b1e45082c690bb2274163485b913e0b1a145c8990515214e44d828a84c3225c130419990f20662038c85d00e1213e42d807080ab214c02a484d909a015241cc84f00a9003641c800c906f20dc0064835906a0032419c8330019331600c8cc4971f00dc5c742178072085a725c65b1c9524b62a4892c8feb1f0c3fa4df9808637e25e7c6bb179d332e3328cca976319845d841bd811206f205fc027017d2d363e18b4c83ef00a40fb41f9805207e2076c03701d9086e01c821a87ef00ec1fb43f980760fe21eec02b07b90f6e01583da8963023425844b3811a12ca05ec027017939a63dd8b489ccf1eec3f84d498db63582660c5411a9100ce0198cc0881f010c20744c1812a130206ac02f01a9036601780d881af00bc06b40db805e036a157c093055d0ac604982b08567024c15941c5812207120e4c0910391011601e8044839702440e54bad80862eb2081c03f0205041601f8104821300fc0844107807e041a115c041045508960208224821700fc08540dd805e0372104c0310411071e04881c68453010411442278082089a1f7c03307dd08160188204840f00c410342038062080a1b6c03306d939963cf82bf03ee19c2731c17f0baa398603083709cbf113c2be4e5d889e1bea72dc40d0d65396622786f49caf113c33087590de9395633086b292b325f44ad895919d5394e22784a89ca3136c2924e4f8dca1a22726c6eb0b05229e4ad88a69c971c6c37a846d0d0d39260d383369c8f13345624e458e2a1c5c0314e4396a21f8a720c2430669215642a80709c7f110c37a4e3d8c0e201a1acc5a106b21f4271dc5e90fe538e6121827690a3015448888509c6f17b471ac4cd0a21329e65389409c67162c56349439286251448d4e31981623da717c7bb0f9d38b63278aca905f20bc0064e2b8b0e15f2465c953119538a612483349c4f238c464c96711911ede2aa87b69c4b078419a4e238e6638861f886aa9c3f1ef42c587cc9c3b2f4468a4e1b84ca0cd270cc757101523d647a87aa9c2f1ccc64b4d8b8bba362a70ac24b0669384e1f086869c2318444054e0f8f761c043e74d9b8e023832494cd9b125136262668ac691eb25544bc88f512b2256c4be8d890fdd38363b787cf181624fa705c3e90d0d382619e833502e22db2703c7190ded31a63938c68919f258c4674e058d8a342a701c2bd07060c9a700c22105e937fe26a85b50fca333c6fec57d04ea05c45d38062873f06a40d68bb6873b0e7c03f839c9aa325bc48c85a11aa21f421c5c38b1bf717dc3f94cf98cca33e268bc7a7066a0cec1c78d169bf30e3c5d64de78b92171c0314ddd8b8617140314db98bc218cc24185109ae7017c03083689adf03e46b78123083e354c3d94d6f82ea071c0cf82ee9aa714ac17782f10ffe31926a5c1ad0741351e16d82d702f6035a4a5c94b0f45350e4098d26989301046244d418eaa0e4c4024d278a7a30f2347c6d70d1d30261cc8806964b0adc15a8a9a939f134c299850493170e6430d880692d7281c04248f9835214b242ac96310a923b63d18d410a21046e01780330a11021e47c8a3b11da292c0438a47107e290c51b883d0b0e046c3df8a230eae202c1c88d42925f20a440148f9946e20fc191c323148523b651d8087148e20fc5218a370b0e1eec08d83238d8e285a08dc7ab12ae25b44b587cd0e0228fc36984f8810f20fc5218a37010e28ec08d86b50d86349c51f411b907e290c19185af164a16d451384c50a1a025404785870f56378c08d895712aa0f54509855712da25e421788ed11ea0fc427781110a29046e51d8b25064616d451384c5107e16bc5198a430b0e1eac4ab895512da25e447688f509de046c2f188f91495046e0598091011e046a47cc323107a19843ab88030fb22d9437a4087964a0c8c2da8a27098a143441f85af1466290c51b883d139e021c4c585870d72193c47c8557021a30246758de312ae25744aa83d712da25144bc88ed125e23d4277869917a61a7428a8511050e2e3c04c85e51a7b01c4076885b126e21b2604c83f148628dc35c8c091a1f35cc47a4c09964a0c8c2da883f0a1a16bc2c3883d148628cc47c8557146e289c2628ceb12ae25b447684ef1812292c6a58587164a20fc19185b5144e131452183f1146e1ae46f1808f012a0f5421886910dbd30260598091011e178c08dc11b0a252f6627689250ce523e651b8a2711f2292c32786b90d22131428689cf012a023c043807300ae274c4c5807719d6378c4ae895507aa0f5c4a289791a6224bc47a842f17a61a7428a840f0416037c5c7801d09c20f2450f858502a22e161c882f491f31ae426285e319d6378c4aa83d512f2)) (q (ReplayFast.packedGroup 6 0x1f3a7ccc09909a2144a7cbc5d70bc63ca45704f9587d614027c9c4d1013e144a7c8c3e50a013e3e05d82d29f1b136c2a08f26971b132c5c64c2d8bea30b27c5c4910a213e262fa8c8718cd3d962f38f649da33b445348e8d152a3b4e18b8ed29f0f0f6442b4f8595261cd45484f838fca1f8c3978b829f031b4c6264f7f8ca619444174f7d8bc63d327b9c65b1ee53dee26484cb105d3de62f18d7e9eef0f543454f7583c209327b9c7190d113d6e2aa8f5a9ee313145724ed19da23bf27b7c0f91ed93da626d8f69044214b43078f469edb14fc20285289ed7113c37e4f69844210347a34f67846a1bda7b2cc450c593b461858ed09ec7287c5098cc114553d867a68a2a9ebf198437b4f5d8a7a3b8a7adc6db0f5d3d6632d868c9eaf1c643f04f558aaa3b8a7a9c6d70f613d461868a4c9e9f19a412086f69e9b13142894f498b3a3d227a5c4c5113d3d260dc862e9da30c347684f47803200540204f1f8d161a1c0ed8f1e9e8319643888f409e8b196c38e868c9e8719647a0c6cb0d113cfe38c8b089e7b1c0c257876c9e7707cc33b4dff962a1cd45874dfd8fca1f846fe857e823716d43f287e104ea135408d8dff1e7605ec0318ba70b06029c5034f3b89aa16d479cc5490a093cde2c484c712fa25ec4c088ef113e230448e84ed0ca2194c2b1855f0c5a0f6409b84811d493cd62c78ea69e672bdc39a8af89e631c643464f2f8b3a16644254f2d8992132c4154f2b947227f442b4f2989a614d4793c0f90a4d3c96108820d16853c8e1ea8f218d161a1c78fc27304053c7607c82ee9db313144be898111de321476c889e9e3724743164f1982fe173278bcbd10fdd3c5605c858909dd3c4e1868a649e230c2c5384f0f906a21b417b80ec9e1b230c4bd87ee9e1734545544f098e321a1a783c6590d9a1aaa782ce8d15293c0e32c86869e0329dc1858a8e9dff0e1c1c288569dfb0c2c7468a7c9df729c41858a889df3043c3174ef78da21ec277ac2bd1d653bce54b830b14fd3bc622b843a9ddf037c1774eed826e2d6a775c54d0f653ba6417886b01d93b9e1ba8aae9dcb1524771c6d50f5d3b8604680890c65236643b88d908753b7e57a8adb0bb22ba276ec30b14e93b6e17f8aa0945f28bc00c8015002e22da76cc91d0a22233c3164ed787ba00344664ed587ba235c46348cf8776120c27784ed016e117c4674ed39732293a768cb9914993b3e53a8ecd86162a32765c2b711853b265378ec786162a1a762ca731d870c2c5454ec186162a0274ace9502713afe41988749d7b236c21d4ebb8c9e194c7584eb98f861f145794eb7861629ba467c3dd118e233c415865707f13ad64ff8eb3918625ea757c6530ca2193c01d8cff016e3aba758c03b09123abe1fc800d11a93ab636a87b09d570c2c5394ea98b323a9e1ec84ec9d4b10ec41988da9d4717645594ea1951617645444e9f9d1a3a7653e8e9b86162a5274ccb1b1d2f2a041898a989d2b21cc5a04e939682218c05e4e91918a10ea747c4cd0a253a3618c8e8b861e29a2744c7c30f822ad2743c7c314053a167428e8715ce17b456c4e878bba178c56b4e8595fe2b942ec8af29d0708f437c4e8195f6162c5774e7f8c32186c00c4e7d8496382273dc4af095a215a73cc421084e1e3a73bce7714d60c745284e7786120c1c5264e75852e0a6c0f34e73843e1aca738c24b1c8a1bda737ce450de939b6041849f0dfa09a41264e6b8da61aaa732c4a3093e0f4a662c043007e14a262fc1ab0211283e251840e9407280c505c37b0fe5281e0d381509407322454d49ff87061fca4fdc4a70eca00c603f8620805f00c401782da93ef19a43d349f380fa01e431049ef8efa1dfc37a49eb8f7e1eec56149e789ae35a24f1c1ab0209277e1ef842e93b7198c35549d78d8a1b2458249d393a229ac1808a4c93a30c5c17f8a5093972bd42c58ae8938f199c33480209387141c0be8500932720f42d98992937f03fc17749bb8f7a1efc55a49b784c61bda4c7c01b131d26ce3df8dad0f9a1c0454749af80be05424d5c04300821aca4d3c6f504d21cc24d1c1e105d925960ee8964933f1bd4134873108f211ec285499b8d6e29e24c9c56b0b6e09a4031498f8196263616d82d9131309c410249878a9237ca20bc54b0f6a134c07c8d6f1792048420b850692f311441e9496d8a92259e36d87b484d31bd413486fc92cb0994101496383e22efa4a1c63112861dd24adc2b51cc9254e3318cc492a31adc62f4021937e00824a7c9ab12b525364d389529297267c4a84949938e253a4a2c9b3129924de4e1894a923f272c4a4491193362512483c993126d240e4dd891e920326dc48848fd932e241a473c9a3120522de4d78900810b263c47e403d931a239a016c02d007900d64c480348047008c45b4045805a011200cc0190109005e00b8084802b00540424021940600824adc9ef0041254e4f5802092a3278c010494f941600824a6c9f70041252e50380209293283c010494593be008249bc9d70041247e4ff8020922327ec010490793b60082481c9e7004124064f9802091fb274c01048e793a2008203dc07b004101e603c80208087010c01040418082008201ec03d004100d601a8020916f261c010407d80fa008201fc03f0041015645b8054801b22dc006486f916e21ba434c8b710d101c64888070906f) (ReplayFast.packedGroup 6 0xadc4be897b114e302c4588dad0f9e39ec19283270e0e1c040b0883910a2169c43388870aba227c0ec81f905a60c547a850398d8629da81bc34b0f860adc60588b11b5a1f3c73d855b064e1c1c81ac1610b4d40ce2fa8ae08ab717cc2f8834b0f860adc6d68e7b0ab616542cb8327109622d45a08983203d24ce4288932a06316942d18efea05f25a445e855ea05b22d44ba4f51826e04bc05f4efd825a3bf41858a7f17de154c7a8502b903616fc285864b08461eba814c4c514dd409e0bb827506d1409620a850690bf13542d585048bf3217c2fc50239082226a810c08d01161dca80fc7c3070a406e39e87f0982f1cb460b483da036024404a883d0c9540762698504a037024404a8648a03300ec01b8514a02f12c4803c05511d13e3e2b3855f026e04bc2c78b5a86930adc1a48f8e9e770f643818f3a9f9719647e54ffb817213c2782c543168f16ac26a8f94846314dc5a3412da00e2a645348a8d025a3c1411885d70bba178c5458a89062e293c7c68fbe84630dec3e18a8d14d208c43f94f258da21ed2118c97b181630742c58a8b0b362a1c26a859f0b0e1f0c1a387cf1da2260c422897d1aae2f1c50c89991fca152454785010e1a0f544258231130e2a4435d864f1f4e08bc34d423186f628644ee898715221cfc3a08fa7168206dc11883b09da316841a787d09cf70d346b1c7090f9d043e64288ef1e9a043c67f493b98ae1c046b18bbe8e8723bc642891d19fe3be47a6441792761d0a096d00715321f0c5468a691da22a5c782881915260dec09685d70bba178c5458a8909b614f429283f1080a2a4439a87f112fa355c4a88317151e0d164cb8a4e825b29a417f8a83151a0dec15587c30fe6260c4228317149e25fc6f4897b116225f46ab8bc7130228644ee89990aaa37cc4cb8ffb15222a3c39a900f1bee193c79e8c571c0a1dcc11782110e0a12b47d383b5082e2a1c09681b707620d144248f2d10560b1444f412d895a084473d8f25068a04b41628326882f28644ee8a1b13322a3418f84e7082e0f6c54488c710aa20ac0db813101ce066280ac4db202714fc79350118e0a1dba807c657041a1a6a782d0071e0940362bf8fcd0a11402e11c8324a0133e846d65007800e3b02802c1b902d218ba7d9c64f16213e7e26a85b50a0921fe43f81bc800f001c76e4f9d90ee225432d900303d20b4c05b84e90276227c0368d5383b208e24cbc55512cd001e3e182b71aa61f241a5830b142a27640038a6f0b3636b44b7896911de22bc5f4837b1f660c9c19287f318a630cc3f881910506175c5388b4110e629cc26d812714de15fc2c2846f0baa05645c6813a800f0c2c6a987c91dfa1f0c768831f06f63ecc0038a7b06d6265c3f9830d149a3e7c787499794e613544cb8a1706961f0c15b897d12f6229c60588b1061a36b43e78327064a29342c386ff024e08d42a685050a021ed405980cf0f120b4c0f4827700c60d662368582800f1f0c7d98a7309aa001c3f88735172a29e2003ca7309aa265450a834b056e25f44bd88a7181622c46d683590f9e0c9c1928fc50b0e167c37f8701024e08d4426883910a229dc4428877112a196c37b8ccf0b0612847ce813b000e026c0fc82d29f3b060c03686210472273c0e88f9ca0071b6c344500189a613547424fff87d6141a7fec4cf0a210a9e15387090edd3fee35a87b49ff3321428c4fbd9b5a36043164f37811a39ea499c9330e1d354e77e8ed1061629fc7fc8a6f1aa6175c2ee85e314e629c41868a4d1f1a3c3e17b8a6a9aa70d041bd881914f627644ca87c3056e1fcc4be897b1162230419282351aa629cc2638589113e157c32684390df61c6479b8a769aa71f0c1bd87f3061a293415b834112f622c4192832712fa27644ca831f1e1e29c417b8a6b0aaa03e47de89671aa629e453b83f11bed3c3e64282b7098a14447c98f4d113e0eec0c681d91e1d3fe677e830b14fe0c7c7fc85d70bba178c5398a7109aa16d42998bb70afe14140d180ab1f9a033c0a84ff986163bf453f837b0f860adc18f87f312f60c345268ff914e60bdc535854d142e37cc4b3841714f229dc538864f099a230a7fcc30d149a153415b87c306820dec4bd88b1064e049c26a85b50b06141428083c3018a27dc47e4ff781be3d327fac3f11fe713142884df38aaa37ca7f8c0f90a82048a7f7c7d90af93fb629e8b469fd722f448a4fe9892e13027f3ca070b053f962a48f949fab3f542be4fe38e221a1a7f0c68d12ca1bea7efc9650d113f7627187a69fb716347ed4f0987d63c227edc12f0ac5116e2b1845b0acd3f6646085669faf069c0584fd5834e160a43fc84f10fd3f4e31984610c5d3f4611186b29f9f08741764c97992e2b727e6c16f014e03527e5c6cf18993f2638c87e69f8f0d041934a0b8f86282a7e2c34d0f9e09541924fc38e1a258a7e0c0c903013efe17f8a829f7b136c7b74fbb9436005400c801712213ee62cd8c1c9f6f255c6058c1c9c67166c7194fb589a6141a7d9c58b0bba36b47d8cbf30fe53ebe5668735159d273621d88df00aa27340064fad88ae18b27d5c18d013e04ea7d4c1970bc22d027d3c64f0d7619ca140c2810471169e2d3883912113e9600b88fc9f47005c49b4f9795563e5c5314fa192e62474317425383a2094c11c4f9f8bae178c7948a709f3b02cc1694f9b967a)))) (q (q (ReplayFast.packedGroup 6 0x5cc0a94fdf890a3f7a898c17d05b1439e33090e6a25f0c5c483512d8606252a895c00f007e0104178894b010a2d441b382d9019a0c0448351298bee0e043fb51278bc618b2892c8110fc124ee1ec83d7127521e65e983f3087a21e2890c515091e144a4b1cbbf12c64482891c1f1224307ac5ad511f801e010401f82b5056e252c5c288e6a23b153c771511b993613c288cc10105dd445e330875b2135445624384b0a227203c4025111834604123bdc77b0c8d443e40d910d8a9e1eba885c4cd0bb21442884c58719a9441e07185ef1e99441622e843ca20718fc2bf51018be61fca87fc10105e943f62d787e0a1f717d463350f985ca008287bcc851ef943d626685ed0a252176274889d013a074c42e50f381be35aa878c8150f6543be1c08856a11b1f042f687f2805f203c4034013899a176428940118b363422007c011001e004c017908d122143b636387aaa1d715f4874c4a70de9062e3ae8615101506260c4818b0fe5439e3ab86b2a1cb0bac29650cb844e0a6c86550e390161df440350e181f214ec62150df8532089a7a9c8131ea5437614d8226a1b70aac1a88e0c9e63196c79850d98582132c46150d78c6a121425950d581ca3d32869c5910f7a1f42868c4c70b2213ba357c6610d5d433e2cd8dac9f6b14d47da50cd891e1a62865c2930ded432614e83a2970309245c050c78f7616442f68fb1212943160ce810aa1870f5c41950c184920cf285fc5d91a2942f638087d69ac73114258435786ae358a68ecd1d0a2942ee2da90b989aa142285bc5dd0f821fcc2b190b586e642ce0938336a163168c3e650af91e60cda856c0eb0a2542ae44e8954a1531f0c1c38e3aa14f204440150a588be118468450a382d6059c67f50a18a7e149a84fc601100d42761a387cea137092437b4dc58f86371284bcc0b212e1f3284cc7451f01425e5f688c30cda13b284ac7bb19a9424e0d681a70671424635887510449423e32886531055423618588fca1170aac844c7bb0e6a3832843c93f181642161a887d6a10706c4840c6470f5a190a83fc6b10eb6089283ec5ed196141ee0928121033a071a83cc81920ef1b743d850758e261bd27f4c4331fd210da839c973123a347a838c3d907ae2d6a837c89d12d141b624f8582a0d71d7c40250698342071a833c5e31d0d419638683530fad4076297901ca0c71c7438d8062a0c3034416c4d6d8a2a35b434e505f8dba10da82ec3cb092e103a82dc3f307ea2d0a82cc36506ce018a5e0c7e30fc20d941b38bc099331f8c3f0868902fe326282bc11b0b6a1f943f0836106c611e40315055898e3c52829c1470b0541461e0840ea09f12fc325504d92561a6a825c33704ce0cf204fc6c50e020aac4bd897f181637a404f8774a0933814823cc41127d027e38087cf06a60d541a387cd208a118403784810906121c24285a7109238142668871128224fc64288c10ace04e404f8518a08b1f3c3e6835506a6118480b502b8fea367470245bf8b7e1f843f282752056018c23a90438c82192c0d081c4a05705dc0bd902aa0830bc417680a5071e041281fc391066940f65b087c5156d408e811866ea06f1efc5b08ab6996f28cc00b801512892d6632982b9113d24ee0f78b589193198465b43a78ca60ae446142e58f761c0432786b70e6a24ec3f882e50d3224ac6ab8c0b12821f3c1d3876e85cb1cd43dd893b0fe240f41b987ef0d6e193c380803b091e40fc4a0893f178e355c6058bbf0cde2f7c62b87cd0f9e0ed4105846502d6096c81b88c911a20fdc28782e49193119410581cf06e6232441783db09960b9644f82e505da287281bc03b206d40fe3dd873512761fbc247803b0fe240f40cb86b70c9e1c04810876d10aa20ec47088d5207e19bc42089710f9a118431384b0a07f123c1da845f07ee178c258493b8e6a1adc32787bb0e0225f44bd897f178e355c6058de9177e19bc5ef8c5712761f343e7902104b6073c232816b10a2221c73481f6a06f212c81b503d8e6a1adc380828504fa315c494876ea077068c0815037891e3f7e0cb8b4098431414283817f18413e7600b8019007d3d462f88c669dfb17b456d4b47898e158a2adc0a501a9094e40e87e480e304b477e830b14f60dec03882530a9e29f2129c3150aa22932038c9d9132a28541a587c3056e156c7468a7d168e1fcc80f87f118661ccc39a8a791ea225bc4b488a7115e0c941938191109e01c45a08877112a094c1698349016e04ec263889f1efe25dc53b4f518cc20d2c3e187cf0dfe1c0453b86f70d9a3f7a5a3c995142a0d2c15b897d12f6229c60588b11b5a1f3c73d8325064e16442d185a50dfe1c0441c88511f3a29da2adc9d9132a28541a587c3056e18945378b4714fa3d4481b897b203e1fc4619873514f2156c4b78969114e22bc19283270322213c0388867112a094c169809b02ba0c3405f455b8cc227644ca8a150ab631e45394f5194de27644ca8a1506961f0c15b87f312fa25ec4538c85181622c46d687cf1cf60c94193858702c21c1c38085a710722144426855d026e219c443889f03b207e441982d3077602cc7a889cf0222145c5384b4794de265450a834b0f860adc312903b0fe6175c5a38969115e0c9c0938b21062a29347948a710bda2fdc5394b4793b2265450a834b0f861f3c2ad870114e62d1c53b503b8696) (q (ReplayFast.packedGroup 6 0x34e45098dc19b7637047dd4f61803605420c9c7f30326144a69dc4c51bc533061aa85a50fa120f68ca883d149634ec27386a3012a0244047807300ee20fc2a9864300ae04940618f6106e60df41bd8a1f1446330417686230f4e15dc270833d03c202127b0c0911a76154c04791ad148e20f4525883f012a190c2eb812301be1eec3f9897d12f632147b088c11816473a02bc091011e015c0928123014a036a8e7c091107e025469d85530c86175c41e8a4b235a291c3dd807500e601dc66085fd074628bc2c890d3183a2d1c19f90b314452f061528bc0a39b1c24154876e907b20f440a9194a397157c3e691c988721bfc37a5097a12e0f728e3c6d1119147161d181e10679470e17883a2a38313843d351bf9076244c2fd51bd87220bba8ddc0e30bee144a7c5c4931f1530b66418be918592da62718b68a37307fc16e51b78e2246228dac97d12f623bc6058ca309d946ce63090d0a3631a8c3d3509d8f7e42728d7c4df01ae0b728d6c83d103646526e1c4510af920f641e91ad1b86290a8d6c54f107946ae1878fbaa3533bbc7a651a785b602946a351a5879a103a8d0c7ab174219ca673c71319cd46760a7833aa3371c0451f46a38d46465669a8a4282c7058c8c9d0070965357647184b29a631c048ca866e967332cc33746a38d46464a370cd570d311a8e35185490cc21b8451f866b0d460254047805b233e14f436e8d308dc31b8435b8d5c8dc346943308a3b0dc2291c38082e5149628ac33586a3012a023c02d8549233e2ce4698cd37079a10c259cc6a30a92289c2a78a330b3615545098a3b107e1e9403a807300ee1eb450b919d1a52175c2ec8803145e1bb42be46e18cc246948d08a1b0d4620fc3d2807500e601dc69887e10fca1b9c370835f0cd2199c8958b3914963274402839b0a9e18742c180ab22f52ce68d08a1b107e34c43f2835f14461f8437f8b391b8a25fc6f48e05142d34c68d28a2b0cc228ec33586a3107e0254047805b0f5a34c44068a331496178c8cd897d1aae25441f88549233e10c28d2c53d0d45468e3f08a46a3431a8c2aa8a130622285a351c7a5107e1a8c5138501078e141403a807300ee19a404280c50196284c8cbc30d1f75461e36e87b48d470254047805b09ce196c8cf86a320be28fa698c81b102a291c1728a4a8d4734c402d84e70cb6467c51b87b3107e02540478059086e10bc35183cd1476461c525880d102a291c519859b0cd2021410291a1108225c43eb9085232d468650b8a37179e286c4c680c319d946763268c41181619c45e787d703d2465a8c3d187233a2dcc4bf919aa33f0f1c1f7519d812a023c21b842f0d460fc44a88a3aa3372ce43f787c32336288a8c3c7a5012a024403a807300ee175c8c38643145628cc29285270bba0f34517857f0cd202ac0424d318cb628dc27387b3107e1e9403a807300ee016c3808a471036203433086690cce28cc5258a3b010a0fbc59c8d3112a22dcc4bf8dc51446466c2eb85dd16d228ba8cdc6690cce02143d2807500e601dc3f787f70f820dcc517814f1712160a8ccc14f0b05465e5c88a1a9b4335643f84093812a024c6d05195908225c43e651938cb628da8c8cc4111ed463e2668eb321190e2605687a685470fc4464420f87121cf4151820f10a50b1e41a82c6a31b0cc43f3518b96820d4c4254e219c4214428c4c3d50d0d042e0928123014a042a651c3d519461f328c3c0950122175c2f186431465461602a884b11d22d040c484b30c65460e0688504a30310d48288436a2ff103c1e683c90de90f8e38d83e30dea12941e9517d86be0cd28bdc2f121be0bba8bcc01d01ad45de12586faa2df0b6c16b817b22dd45d616b917386b60d7403151718cbe0b6c16b86890d1605ec23c916f84ea018a80dc3930ebe202a13ec27d203545b63e687d10e0e0d3c424516b917e26028b2c4d322c945a632f868ca2cf196c3308aa505ca2a9a8b2c5330a01458e27184e11295458623d817f00c5457e46087c10abe2d1c3f9848d031e026c0ae8289109e21645a0887710663dfc09c82c3118545761b087e29d2b159c2af818f02c23a5261fc7e50fc20d8c61f515b96a20d9c3f25159897e150c3205157943e005c00a80191295455601580290ced454e36991518e8a232435683ff0442010a8a7d0d9057e20ca8a6c0cb01a6054a836c4d520da333a8a5c0bb1e9231bc67f51499426005c00c8015120d451e2578599224d451617682f10352041282ec43720ba10ca06cc0a901b13efe7df8a689ffb0b6c0548d4697830aa442b43b5876a3ff2007c00f1781415e0079056a0b3003c82c4f9d801e3e7260bc00f182d418e00790629c87003c7214c99801e3262610c00f184116fe00785be9bfb003c6fe4f83801e3e0a7a3c00f1e8d3da60078f689ce3003c7384e7d801e39f203dc00f00f527ce00789f29cdf003c7374993801e264a03cc00f00f100fe007803e80fb003c03e4041801e0102662c00f1989010e00780429357003c4d54de7801e379a634c00f18d137760078ddc9c13003c7044e45801e39126a3c00f1a8d30fe0078c3e9707003c5c14bb5801e2ed2031c00f00c52db60078b6c96a3003c5a84b75801e2dd28a1c17f02e60ce28a0c7c10bda1fba89fc54b023944f62368452a2770c6c483513982e2054289bcc37165d44d6132824ca267) (ReplayFast.packedGroup 6 0x2a0c8f0c301149d477e02b80151f39473e32791cea3b3193c6fa51d5a0762a428e7c6990d761adc53d4e339c662b242c88ae6a35f125423584c0a35b0db42c2857d02e611dc2ea51a381ee149a656c1bb195a20b28cdc17b06e141ae1cb906aa32b1864611517f80ae005c00c8015129145de0d48baca2a70a6c51f514f8202149a89ac30d14a1448e1868a56947f015c51f51119c661f3282dc30b14f140ee1868a5e9f1f1f147c748cf8f3a233a038c7eb00e1001e164800687c7199c1f14fdf89a646ba2e7c05702de018a2e5c5cb00be173a7c7c4c71f1d3f6e3cf914e9f8b00a4891493b805224ea7e1c03b20b501c61648070887f1efc7e240078fd6001a1f1c43f07c53cae4dc8f2a9d0f0c7c7434ed18f7e3b4279dc6c51e7539ee3df8e7a9d771f147ed4eb187723ac21dec3bd1d7539b62538e6c80e71efc0394f758d763f0a7a8c66122a53d1e0468fde9ce71f047a84e038cca39ca4ffc7c313fd37b63e18e029aa719a48bb425584aa354a6e0c2931ee935360ee91349a7f02ac81d4d39893e1bf2676c057002e005400c8902997332e46244cdf81564442624c057002a006400b89aa949703140584a4780ae312251fc0171e8d28de5698b1d1efa2b8a50bc7970fdd015e8ca8057146e285c4cb8cec9477006c0ff8d46946706dc66f4a2797da3422509c3cf08a520fe1c882ec907b03e4178474380360352351cd47234e006c8bd452192ca1bda04ac96f0e8625ca049c7bb191502464258fde811f374c3d340859bda23da03bc5e718cd01d66a6896880e70d2c3e7405b8a9a1ed202cc3131f75015e03a807300ee34e450991951b82285c8ca8057010a292c41f880d148e20f45198a270b3619ac02c805b10261cc451f80930d4601d40398077011e21046208971127e1f3485e8e050f7a0cfc39987a7145e0b5c37b81dd2359023e8ca8057010a292c41f880d148e204c51f8d3f0f6a1ad441e8a33144e166c049808f127e302c3e690bd0f2e4762047d195010a292c41f8813147e203469f8d3914261ed435a8091011e048c335805900b61cc404986a3012a01dc70287330daa28ec327866f07aa10bc3d3852122fd015e69f8d3900ae284a41fd1951a722e645094093a32a20fc37f919b0126468a8cdd195010a292c40688132336291a8d8c7bf1695417e0ee82049ec7152c2824eef84961bda6f8c7970cdd2f8e26d8be2812702145258701012628fa6ddc01b03b6351a6d3c8c10abd34de40687b0839f194c0e786709a430cfc16c4cb58e9a32d268cc7411cce0a1450d4ce98e16215a521c01d01a9287e6ac87f691eb364c3f843238b362482042ca17143e0b848ca8085062e3d8a042c50d232a021447a8987064523d6513883d146623d450981bb0a1a287c04291950e6619ac521807314761cd451f86dd1a6e007400f810522f5290e262883d1466178c351807500e601dc36a86ab0d5a0fc41108511190a24643178589239d28ae36a86aa91eb465447a8df31475288e2a68f24925b178c262859b0a2238c449048f5a32a14340428095011e01dc3488735147e155436e905f20a210d2191ca3b125a3482042c0850646021435a88f51456290c50b86c5147e20f451985e30f6237cc4c388191426288c5134a43810a28ec35d8a169447291c0dd859b1896248a47ac3230d6a3582043c20505ad021650f808706e6021452187ab12ba2dcc4aa8be911ea46c250dc64f0d3523d641e8a3300ea01cc03b8a1b107a28cc03a807300ee178c47a87ef1b16037c3cb8a2f05ea46b41058e0119d1021641e8a33010e0dec5118a1f06e60b8433586a3010a289c3d38da712fa2604642891d1a323bbc7be4da78d461e9c41e8a3300ea01cc03b8dbb143728ac6d384db143536ee3f5883d14661a8c03a807300b201dc2f189230fde291c3e08a2f235a092c19e917d0af61bec5d987130eca088410481e69a3320f45198a2b1ec606ec8ea4a1b945e17743f74085943e1a8c3d384d509b2135c68c80851347268c19e4087907a28cc0438a3b0c9e286c5218dbb1456178c3fb897d178e32146ab86990d360fc41058a2b1476193c04a808f23be289c2a4842f07aa285c33981f3062e37c28efc83d1466287c8eecf7d01be0bc26ddca1b1486287c170883d146614347b181bb1b76260448e91d52361476e2cd8cd4a3ab20f4519807500e601dc26d84d3145e289c2ee85890c5d369e351807500e601dc6d34dbb8d4601d403980770fe2369e3e085d3145d286e41e8a330d4601d403980771435021e0438a1694371eac4aa8be91b4d13e66548e66810f287c41e8a330cd601648ea897d12f625fc61b8c0b1bd243b45218087148e1eec27c8921169238143e7859b143628fc19f8347144e3c9416b82d9144636ec299820503b6410227cc701147e1b4427c51d98ce20cfc6d751d783b60812043c66b23aa25f461b90ed148625fc6f48691010e1a8c03a807300ee1e9c8eb8a2323b20d7c1858fbaa3b31f943f388190dfe381451f51d7943e01cc03a87eb063e0e8441e8a33098647544be8c8505c20bbc06f83171ec6178c28951d5907a28cc351807500e601dc6d3c7f10fee1f042f18a2f0ba628aa50fcda7143d474e3828848a3a31c4c3f351cf945e1e9c8d6c4e309c20212658c5dd196134d6642897d191520f641e8a2700ea01cc03b8d351486))) (q (q (ReplayFast.packedGroup 6 0x253a97ec6c914f14bee4148806a5f3477c1cb915310154bde3ae880aa5eb018c1f68500a5e71994331803ea5e3351c06b92ef80ba0812976cc0b1c3d4bae356822319714ba62a385bd0a094b9e0ff82daa5cb088c971c39705d94b863b0876323bd4b7e100916f0d1939fe73f84dd0a594b76200852aa5b70e4440541e58df21bd40f2824c9a3b131468e87aa9abf033416c43a58f76166c6af87d10bc60e941d78c4b18a5357e2cd87bb0bc625a44b98be9123a357a96cc3ad0c5d4b5e2c88564a5ab1e243bf8276a5a34b442bf52d389aa333c968c57d028e112403152cf8f4a1bf41348dc0a59b13842718902a59714cc6eb52c986c23902963c6dd16b94b163f187e10b8e4162961c71b0d9a3c1c356924103c21bf2960cadf0e6a2b7295fc46d0df54af63f287e10e531ca482c52bb83fe1a3295cc045085d4ade1238016a56b1e1c32252b3867606940a952b18d9e32e2957c7e7255b0d8c1b080629c0f1e9470352ab86fa2a7a954c4710e614a9e1ea850aa54b092c0f352a386062a7a950c30f15114a7e18c8a70a53b054c03181a506c208fc19a529b96a21f9a94ccbeb1b894a5e199924ca52b1d243a58014a5274a4c333866911f94a4e37a86fb052e1d247d24be18ab226ec5f05291818a3d8a947d28d14ee1b04580528d8d721b1c53c516195f61624577405780ae45828b7c05722dd45d602b9174987f015c61f517180ae45c2007c057001d415e02b9056a0b3015c82c4f9d80ae3e7260bc057182d418e02b90629c87015c7214c9980ae3262610c057184116fe02b85be9bfb015c6fe4f8380ae3e0a08dc05702353da602b8f689ce3015c7384e7d80ae39f2737c0571cdd005e02b8016802b015c00a401980ae006273fc0571cfd35be02b8d6e9bcf015c6f34c6980ae31a26fcc0571bf1377602b8ddc9c13015c7044e4580ae39124a9c05712a52e0e02b8b82976b015c5da404580ae01125d6c0571759018e02b806296db015c5b64b5180ae2d425bac05716e944ce19d8335034a44ca357c057147e005400c801700861aba945c74d196a1aac2018a46a513193c35c866ea50f1c4c37c528580ae16dc2d98062a50705dc830527b81a249ea7d1c05700323e8a4b5c0570c2a185c4b552818f4a11e423d8508a4ff0df458b527d903e349a8b9c05722e549ee83082db24f309c493bc17f06dd49d613a927384e60b7a938c62d200a464a937c0570daa10c42168555008949b602b8b510ded49ae02b836306c20cbc0318b83089216023bdc7790ef53e9602b80191f4949a602b90590e46382a8bbc05705e21ac48bb86aca4cf12845f1c4db0b0a2f8c2be926582e6479a931d2610a4e134c26f80d6a4c302940814e49835a392292fc5430a0916f602b85bd0b82018a92ec7f71ab2286a50fc735143e315a92dc5b30b0549661be87f6a4ab492c27184e112921eec48f524ba4962c743de8af2a4971eec3e08af09a232c543dd8b16916f2c1418d8a5c8fbf015c8ad88b716a205f43ef82d8916f015c45b915b2492161c3cc87e306ca41641af8de708de3a245588ac32496495492b8667100e201447385d7094e1d7c00a8fd70356186c05980c305de2acc2778a531a222a6a92bc6fb0dea0a5c126525580ae492c45b87e306be456c9248e891586416423783651bce19a437d86f5052e1d74922880713ee186c6e9524b80ae22dc3f1835f22b649247448ac306ca379c558905908de05fc0078587145e4944399829d0eba1d5c400924b157649141cc81a9034a2a6c92a801b0cd227dc37d8dd31a9a1a3455c86b724ae1e6467084eea0230aa480852578f2e23ac5f68bc312ae1a6459783f1157e14ac2a08d46a4ab493437d87a50cce239c05880c3249f0c04529524580ae005c00a801911cd28be37a924f0df122de02b915b24923ae43e2924506ca1f7c82c846f116e201c40284a70ebe28bc0d582ef24a522de02b831f116e1bec37a8297249a1d7492a8016916f015c18f86690cce22dc92686f9053a1d7400a92558732494e55082ff14e5494602b87471cde1be4402924f8cd2493614a824ca48b015c922524b957a1f14576524980ae16e42dd90591c85456e02b915b0fc1491e02b835f248b390c89887e4a487015c1f58f950d0e1a2c4e1847b04e6018a7ebc7a503563f5a920c49d0792114a91fc0ff05e948f600e8104a4771d8c40552398a6e19128f3c1a323cd48de19986faa46b0a7414a86f6a4671b2c35652318b222482917c6cf0d5948b60a3833aa4571004292522987320e5c7dd52278ea6200a912cbe71435488e07e8078a44325bc4778d08a43f06a4058521d8b36178c26287bb12fa25ec4c088ef190a302c48e8d0919fe144449087d1224e0f640b383f50e1a464a90dc2c510610ba61c182bd05d1486607780789b231eec6c840758f7601d4490521785ca2a4a90ac263055d484e0518138a423043c317520f82ba2732906cdc524172fcc84e52098a721492903c2230d5948160eb8238a4074274900cbf3141524e65f488bd0fe61fbc2af8289091a24e28ffc6dd0a9e10b28feca85057a2a0a8fdc5d90c5947e6327859b0e0213148fbd06f0f9947d653682f9153547ce55c81f314d947c617b830b14d547be0d4839aa3db16142be817302a147ae02e85d4a3d32af43808ab8a3cf02ac0a851e580ae201c8bb8802a3c7) (ReplayFast.packedGroup 6 0xbdc54753eb95524f6e17b8a92a75b39dc9c6d3ad152944be987939b09aa4efc7f383d51b862da49698ccf00f6240403e8243065e1f9c213917f225e247c9c686f70c9a198467682e500421b749ed8fa2a71b247c03d807d22fe0dcc35a873327d213e47d1512f9fce4efc5b48dc300f601f49cd8043007e109c29592d300ba00b426a857d0722455c63c86ed10060c0c49b881511fa071c085912ea61f4efc7f3837306da4e3c8cc923727a64f9c400930f094e00649f5938d0df60cb43f353eb8bae1ad403e89490f764f349f4c6dd0daa1d929f3c6f50df21e941998582a7a70a7459d807aa46f15f42c087a5246d4efe9df83eb27a54f9600a93cea7a74efc33d92351fce0f5435a93e5035a39b436d93e722fe4f4c3f053e7835a005400c92450bae0dcc3df93cd279300547d18019129a1844300894f279232da9f2d3bf0cf648d47f38dc30db64f8c9f08e5f89c6397c00a53e3834a01e4271857ea7c323f418c8936a7bb370c4a6807d25fe1314341867b07aa1ad42bf81512006109c211816d126e190c9ae8cb6a7a71ffc1d053bfa77e3f9c9e9939b27ba0e829efd3571f454f767f393d327364efc26a8b4f003200544808a470086439c676864f07aa4f5c3ff842727b61ecc49b53db8032005435a91a111fa07cc9eccfbb230644ba9ebc4d50afe4e149eac4270a094efe7f393d32736135414e93d11676112403d84270a0a4e1466793bf09aa14149ea839ca73b2c1458d8b19273a2c329eac0a505320bc29dfc0cb051e0a543ff87e1040e4efa9e9c36d271e4f444d793a70afa39b4253919f00c228ba4d7c36d135e00642c183ef0f4a018492b53d1853a3a0c51753cf923e175c9ab8936a79b24dc9ab891ea797005424f9198a6bf4d7c58e519989c646629e4c4c526b94f1e6eb8b1aa78b2c8474e53c395761cd455e53c186162a5a9dfc0cb01920dac13b8062a77b2acc0388a88a7773c4c54b53b9898613842718949129a25149ae89369f8f0adc7e353b781060e6a8f9d1f31509101e29784069baf2abc17e8a98880f149c6eb91df01fe101c02153b594ee0c5c52e47898f124ece103836b04ed4ec600a8020a75f00fc8bd53ad85ee2aaa9d5c30315394ea630a857d274f1384271807c935f006400a89af07dd4e160539384a74b19bc811884126fe4e8e4b8909ca7431384271807aa73f14a4310539d85ca2c4a9ccc05f00c20dba9adc351151d3f9e9ad8fe727364e6400b539b835a069466753998cd248d29a6c8250f653f9e9ad8fe7269a197c34193912732092c37b86cf0db21d929ccc299272b09140f3539187260e5400b534da69a3f9a9c6c7a50fce0cbc2c15345a1da29c27fdd0ed15013f9e00f801b1ff61e9433d83ef06da017c7f3857c9ff74d6c2118429084e0f5435a93910d061b3c1f486db0db24e3491a8017268a06b491a8017034a15fc7fd87650dee07849ca839ca72f04b45908abea72b06a4178539393d61f0c560534b8fe61fc49b0873526c93fee2619235002e067c0d4938b0456079c12086f100c6200c41487e720b205ec7df811d26962fb47468ad11ff6298a9c8d35b06da4e3c00b829d0de94e369c6938f835a06942c0538d802e291c14a81e6a7170e641cb8016a7134e1c0968ac0a70f04b45618ab915760b9455e538582de0542874c49f21d131d615b8c74a6b7113c9ad511ba2361eaa06dc121024605d406d538395264e061868a60a6f32b3c2628adea6b74d6c040808326f20e829bfcab3098a2ac29bec42726f7105429253798c2a1054211875d09514d3e9a78acaa6ef18542c05375902e19029b9c7f312fa23bc61b87ab15a22bec2cd84eca6e32c6c58e8ad526ba2bfa9b7c7ab16194dae9b58b0ea6db0abc4118790a6d72bdc56683a515b94da653f8aad05f22a5a9b3cb1d15c6178c57e5351a6a22b6a9b2caf70bc62b729b1ca8115320be45575361962e2b7c2f18af8a6bf2b9457f801115a94d762cd8de2a6b7113c6a9535995c2178c57d535799521fca9aac6650f4d4d4e41387e0a6a3178c57a534f8b362bd29a6c36d1aa54d2e4ab87ab26932aac17d8a62a68f0d8c03153458c06067c321534385fa0bc48ab5341a2fe43e687c8900a67f018c2248e6ea67b1bdc38a8e45245b45cc916533b8352068c19e528d961e16445755225841608845888a81251a48948764dc389c2370a986c01726194ce63808cfca66f0d9439587e2a66b1d243a591dea6670a3490a53319a1213b42638ad6a65f0b1444e531b87aa4c6a29ac53523054cb645e8954a397302c46091caa65747242af4fb581a23ed2776c12f1dd94ca61b68430a64f186c30c8a3ea5631964958532587321834405532394ea1b2457c50ff84460bd487f85231c054c8602082f4a05b40b4193531f90e204e2889c755222548ae298922aa63b0e5c1cc801881ab141c4e180d4a637161c28053198c16429a98bc399262703d417952e188a21bd291fc40b008543fe87f82f5247e4b849799313007d43fe1cc90fea61f4c2c9875315a2a61ac2989c40b0d654c26080930893bf3594298849913bd4c4614787908e5310e42af42538fc21ca4129530f835a129c14e930d802a006448f530b894e06b414e8016a6131d6c3ac91de84df1e4c3c5826f055d4c1e442884ca60b0cfc5f0530388a2495a980c2ab1c194bfe00c8015002e)) (q (ReplayFast.packedGroup 6 0x2a6a8fecb2523f9516617782ed007e08748ef545787062a72a2ac1f314d5514e0d39384a8a335643fc544f84460bd2a26c0151f3a28fc17a544b8c1e184c29489bf23be3f3c662544995820e0c55650c5824a263c8628120a88f109c2118640a88b0dec55c544386f62b02a20c5b500654d0630088170c824b2e2d58032a27f006c1024e3996322f2653f8307860e2ab21accbc927b238e41ac8c718cf61a0c801435986b211dc71c86dd1792161c1b9841507de13542d585b709fe16d4942842908461b54121913f286619a4638844f0ad615cc965833b067e45cca20838f071a4c346768015268151069b493630f76364c9a54c718df20a749f484a718e201f289fc393072a50e40e3801523be3e9489f8317229138e65e493d91c7150fe14a828f04ed4f661e383c309c21bec91a8b3b066616140d693d8a87b2a9417e8a8ea877090c37d4db796122c5c6db8b1c9cbb1eec6f74e399c720fac71c8e5d09aa50da72ec3590da6108ca1d8e39250a16d427f85ab09aa2f2441193111cba0e8c0d4814d0f4e500633494009cbb0e3c1218e5d21be0bc48ef9335089e1be2a1dc3591c7216ac5e485b7072a071c94284ff084e1054214842307220e541c98e5d287200548ef811d1cee24daa1cc6150eba394aa1bcb950dbd50d63a386f6a85f18447284e3986b22f24019867b0d9e1b6471c942ea86748d412194318dee1bec2278764a85f00cc63b84e30ade48d46a986f500fa1d92a14c3330b0950760d491dea773209c007530f97060d847c14e3986b200cc36c84290d0619ec2138bc908ee0f5435a93431c7216c403182430df615bc63b4e3987260ac4a128e39261e15bc6a993b89c732e0c9358e38a61f0e541c883930b0e17540a381790b0a042c2279391002a3e8c97f894d098a4c3a9a1c61127bd2f265e4867b0d06400c9a18bc90cf648d4341835908ee0f5435a8427285213542b785690dea1bec20a86cf0db21d949d3824100c616c4a0e542da77a2b92a15c56b0dea129c3b25429a83e2f22a13c923156550762c38e512812503c413941ca6872f2433d868306b250948019342a84b15ac40086f4a6872f2433d835908ee161c1ea86b509f24d0c2d885ab00c61e9c26184e30ade1bec120894d1bc624daa11cabf1b5a2a52607cc0f0f55508660c8014a6874d0c5e484d5283f19ec3d344f989c213e29a1cbc90cf648d4341835908ee109c214941f0f4e138c2b786f50eba50841cc922922a6477c9a18fa2a8430e6c8f7819f0246274aa0fc7a70ade503c37a86fb0baa018c3fe826717ad507692485d489f3007422884f8a83716c4031541995a6131457154178bfa503c2ea541595622b540388a86a82729f45318311152950464b78969186e2fa43d587f11635503e0be817f05b9503614e8802a8133a7409693fb95624dfc6f153f983ce01ea987cde3063629525e4c359179206b42b593d1261e2cec9ecc4a700314c3e1ac8bc90ad64f440d6930f250a39741ea86b527b20e842da81ad0b0e200430a8993002a49148bf864d120200849fac7bf1a614f660d686dd074206b430a93f507354c3e23b8033233e007c736801897930d6420a842708464fec26a85ab09fe16d41ef8bc927b24c3c9a693f9053a0e8272ec241002e19a472e53f99ca6291c72a86dea7b316d42d584d50dba4f64987c9f728152f261ac93fb07be13fc2118429084e2f2420a83d527f24c3aa03c0210f7e37ba987d2850b6a16ac26a930f280e50243fe87b2a8134a142db85ab09aa3d3ca04940b83520694a005409838e0e6c09293d100f604242b980b0a80f16d42d584d51052200c14e839b034a16143768b63280b27dc03c5403a77e2c62a00c0b100f14c3e2c386b507320e5c98786d528061d749c59400a807394c7a79401a2fe00549228ced004224049ffc7bf27fb193c698530f872e0e6449787a70eba1bb498753fb86da00cc00e84e109f14fe61ac84230852109c23b84150e8e2cec1f784ff0b6a4a14729874717564fd49fc839b23de067c08e89d2a7f31d1c14a828f246a1e44334807b131e1e229fbcc1d15714fd61cc839727e700549f8cfa327df0c647d24bc986b211dc20a93df035a15ac30793d10032477c5e483eea7bf136c9be53d98742208c988c29d26214f4e55693cf85fe29fa9dfc31b14c94c3e00a84f989f2161295fc907063624da7f3c7ab15a2342457044f982e606940a84359a77e0d6433d84f91f920d841b1832d257e018a27cc3590cf648d49df8fe706e61ad498784f9035a4f2c36d83e1123e25243dd93ce89f34c3c1ac867b246a1a0c9df8fe706e61ad46e18b6927c601f448f894920061b3c36c8fa319da008439a84f8a61f0d649df930f10024f9c2ba8c76a61f4efc1ca839106b219ec91a86831fce370c5b4807d1296400c8b3c3031f4544be8b982dc86b34efc98784d5225e1f9c1b08363065e0d64031512fa7a64c3c9cd93bf225e459c9e58fe706e61ad41ef890100fa247c4a493d90dba1b5401082e519d94f6648f89490f7601f42eb93dea7a74c3c9cd93bf225e459c9e584d51fce0e44400861522ae2cec21388fd05f24f628b3d12f0bae4c3c26a93bf1fce0dcc14e8393052a0e3491a93d327ce053c224833b084e4a4419f91730a0a03240318361275a1b749b493630f761fcc4bd8c0b0f9e4fac380916727db) (ReplayFast.packedGroup 6 0x4c320cec19d02161a0c16b8e9e833b042c367819ca6bf0c0c557419d833a2084085867b07aa1ad41f594470ba64d7aa23c10b0846109c33d94470c9605dc1b782670df6528e2ba87a6a8ff5284301947f0afd528622785ff0af950462bf80b10bae037c3f7851315c94fe637b915327f21d929afd35f157e2c6457d8b0d16362b4458987bf06f61cd42cd941111e54d7e3d5895717da4d7c3d5895517d24e4c9a5949f86320dec536549d95ba345452f549585ea28fca378040833b042c0ce93418fce0fa482c8e9e8657295418b8a6e84b72b2456c8a8d183e296a0cec10b0d0619ec1ac825b00fe185c9a08e19292a138c403880b00f220a4213842307d2190ca4e819d03ce0bbc115428186560a04193549d8de209042c0814100c5526e55988091b5952665448a8700222a329a0c6172681525ea3c8062a86f0c0c8ab425b84b60fac085425b82161a0c33d835904b61804a4a84e3101650dca4b85810942454c7d2801723be0bd417f9162a92f05440b684270846190aa4ad41f0215096e1ac83d50d6a096c26184e303164d743af922527414d767d18017196e45fc9ae894ca8df087417a54379cea4e8212dc10b0db220a412d53c99dc228c212dcb4f06b20f5435a880504b61d7c00b93c922fd4f7653e900785fe2aaa404cad90b362b1212dcb4f04b60d64404875f002a005c9ee917e84b718449be410b8216096ca20943709aa138c3f083ef08460db402f8427200e2d34413841502160d64a3986dea60f4c1c0fb4169a23605a46f154498ede4dce1558a76a00f50dc26a83ef00c2017c1b684e30f4a096ca2086f50df6524c92b4e03857a2aaa6f8cc491c0626aa6b1c0a5007d096e085835907aa50dc3d284d509c600cc1f7842306da017c0308455084e1bd437d949124ae0784a49825b169b180ca37425b8102096c3b2861725f5189e2cd8af684b71ccc26d84d509861ad43ab82ed26e24e4c12d8abf16324d64555838326e5096e9c987ab12ae25744aa8c41181637a45f487ef169a1fc49b0944920421c046f891550eda19dc3e786271ac605ac12d9006a927054495b84a70b0122ee56588bb15a5524637a82970df52d3655c8b4d1549523ea468735155227fc55e548d957627fc55350f9802a43e26dbcb091f6636da87cd17f19da005c87c930ca91732cca4054898ebe3a0aa43caad290b0bf454b5481802a5202a41d22500f552068bf8ced002e24040108701251151fe03f876528c541a62be844f0a0a4f5c834947d80fe1d92a3dc7d70fa21efc8f44df18e0237c46f754798ebe08f437b5477829601e2a3acabf160a2c6458693ff162551cea398e18a86f042ca1b54738cc2395c69286170ff6439c37b8293189151c65368313150951be2c0864303360542a35c66f273f2cf40395397954a0b9455448bb959e0b9456641e584ce0b72085c10b288207943d284d518f60db44f741e58da6105421383590216510445d8c7b0fce1df440e81e507ce3e7c82c945320d205ec1b4844f1e9e4c84310807f0356089c17a9396940f0df454d41e5a8820fbc1b6805f00c215f42c18fd503ca281c0558083273d042e08587a509aa00cc1f7836d00c21bd437d89ef24ae1d1c3a481dd256e51ac3019446a8d751aca30d39905ad4c8629480a51989489633492b70ded042e085922508ee00cc27f92852596108c990946127e251a403c814b0b0a51b60d580b0a8d319a412086faa8c34c8441194631e9e1e4403c826304d609b437b940105ba03ec9cb532190464c843c8826304d60ab413686f9089e51823c4cfd5089201fca318ccf0356180c058878926d9518e0a0814b0f12018aa2ec1a302960bd40f08078a7c30bfc8ab5225a44a4f847ea93f18dda1e9a9f0d2250846109c08593e107ce51b428253e180fe0fbc1b680610afa180c9b65225a44a4c863a592950e924fc2912c6d3244a10a4213835928ba0f9c2829453089e4f84a3486690de64c8402c822900c60ab414f545d87de0db402f858328a6479c09089d2a44b042c3698415084e0d6435a946307ce1414a29946728ba51b439986f10efa1bb4a37860328d6032c4f980d3244a018aa37c3e70d6a15fca2385cf014e01e4a35922583f6079c1059225157e2c145868b1b143635666ac8dc4a44b082c3d5895d12aa2dcc5f492251572286c55d52259b8a4894584546da0d2180c9f0946b825a3a3455f545d884e1054085946706b2518c2829453089e0f9c21193d70c4251ac9f0946906d619a4379945d040e018c96a864b2086044c177546b8e964a549f854698dee4f8495b9469047a0162a34c063049a032403d53e181a6032c0318f4f27c1519e29494658f4e03fc334803ea8a715f4a298582a8c70fbc1b6805f00c215f42c181a7140e479c94a86f91b820bd2085c10b082a108ca1c874700664a1427f93410c2e15ac37c8e8304ca099ca30c2dd00b14d061ac90e280b300547d280591f4541a62bf93d70b9e029c3c4cf4f00f1042e1ac90e30c2e1e24213842326821054a178429264241a408589d2a8bf4e1416e532180be0fbc28280cf13a526be48888fd062624da3c4c35921c6185c3a38805084e1054a178b4f0f4e19a4a2e89af07ce141403193850b064c843798788a643460c06589e3264126be1b689af0df2160c14991e705e9517602f83ef0a0a0324a2c545b8606))))) (q (q (q (ReplayFast.packedGroup 6 0x408c8cc8c6d10ba1b4c01a82a71aa624dc4a68901004225244a2891f0b363972153c85d041f10541ac9472806b512c42e810b06b2408ca8293410da60fbc22a8415233231b41ea86b51cae51cc3308d53222e4bfc48f86f50df624dc4a688fd006a008c01e8021129213143dd8733046a1eaca2c816912ba25544b0894b1bd22fa4616820f07160a9a42ed44b07de11540858c6d06b2408c8cc83d50d6a21746a98937129a23f4481807b120200d401e894900fa01e44a2864f0f56166c9ae895723421e6426484cb17da302c7e284f502ce1f4243cc93700f601f403c948a90bb512c1f78455021631b421183592046466416483d50d6a4d04a828f9d26ea0c7c2ac8d53252624dc4a68903120200d4011803d1292247c4a7864f0f7634ec3d584c52342169488d895712ba25544af81f1109a015442488c316e6320c46f885d10f23f6a7cec10b06b2408ca25842907de017c6368415084646641ea86b51f3a541e6a9947eaa0b053430185809f3b4664300857d0b02190c3d284c3029a0714a1c94911aa63e747d1894d024202cc88d5395a72a005aa81c31911f94dd63009374aa031d1c99f54ff9aa601f4a7d54fd8bfe53ee37a94910ec9512e0858359169951062c0906986621bea5a6c68307d245cc5a6502388da0db48b98683169b0cd419b912f0486173a085c35902162f64a668b4d28821f843f387ad1032206c8118d73082a0fbc26a8f9f0daa514c0bd9069093e018ca2594dd9f7e04b48fa544ba89627ec3108f4f035645ea811cb4d299a510408587e706ce4164236836517b2408c3d3945329ba0b6a811c7a5204553e67be8adca9eb04b4a6c54a9a95204125a6c10b0dba2d32018c0830061536e26a94530a0951fe03d807d00f243e25a6cbd9169a042c213934ca8d70b9455c4b4d82161b545a6542d84460bb25a6c10b0dba2f64a66810b285a524c5a683e70a8a217c96584d506b251fca5090f929b651ac8f954db9f9e53baa49ca8128c30c2c54c542d82162d342a2885f01961354a6692cb07ce2f64a3f94a113ee01ec87c4b4da99a2f6408586dd0daa51845a69388a0471b5436e94911b321bd492b86fb09c64fa40409492969b518408594cd0daa1b7421383ef00c2017c1b6842300662f641ac83d50d6a536c8fe9023169a50549c993410c9a1e94a16857d098a175c44f897d14052d366cc86f524ae1bec2718b4d2925536e17794a923ce16042c185ff09c65162a30d4cd07de01849cc946105ae077c102546186da51841f7502396122b0c58e8b11162e2abc327870113d60af49a08f71204527464e88a7ea8d701c47df4d99a92243ac6cc53fd9502400e17f8aae97b3042c80186d517b1400e085880d02361f843f18033170609c433d9002a3e747d45424bd9a99a0d645ec94db1de6042c1ac8bd9299a1b74a6d84d507aa51ac2c3928529ea4ff455c91f315762af48f48a85185e2cf484253fda9aa535c35a93fd291251a4a7bc22705d953d62b593f1a7e2202aa35c4270dba536c26a83d50a0a5364a6a94d70d6a53c47df94e30c9e1c04a3554f3967a19baa78c7a70cd253be6b1917aa9db0bfc55654db89aa536c27f94dea9d729e4a74c2ff154d539e53d94e585fe2aa29fec7bf27fa538e53b94e185fe2a92a6fc2db0f4e53760ef898ca9b7108c20a842709aa1414a1c89f70196358c47e807b00f20bbc9f054d994da0c2c54254d794f60c2c54954d594f20c2c54854d3a3e23efaa68ca7127ff0bfc54f4bd986b2042c1ea86b5299a00cc1f7836d082a109c36e942f29a653449ff8ab923e62aec5588ab30c9e2f629ffd4d515962b4c56693ff159d5356a6a8b07161e29fc5718a970c9e07cc5ecc4c517b153563df93df12de23bc6848adb15ba4ff456f54d3833a53447648ecf0b363bcaa68d39928c21e94a2982d8a8c30184a30820503ba1beaa67c2ab1b35533636d810aa997189c56654c990122b8a84fc59b17392d9658a859b15f1189e3138b0e833b205484f410b821606745b28b830d06532c53e94c91d35532e5c18e8d29930d9416b54c794de0bfc54e4b6582161b3c08586d916c948069008c1ca98b27ac3e853fb863229fa5b2cb65033a4fec5868b1b16261cd458c8abf0b0e52faa61cabf297f30745f98dc4a7f706749fd810aa82f1cd46e253fb8b0e1a0c1ea86b507d64feca0b8e8ca93327ac3e8834715864254542541789b611dca0b937ca7f75304910d3fb1f6f3edc3d54b65833a042c5b283eb24414f7e3e8834719aa2a129a1c34706a22a12910c4770b0e1a0c1ea86b50baa4d0c9108b1915a22b8468488ef12de503ca11522182fe05f42c393fb0f5653044ab8bed181636b416f949896cb067408586830cf60f5430093df16ca16ac5688ae116322afc2c3922118392d965b294bea9832b4c69d8ae2a97f0b5c74654bd8f7e516a5b2c4770b62018c1338b650df54d0626d85fd0af906760859341033952ee18c8a6ca9730c3452954b78a8e460aa5ad35f163552ce2719494a9632af40388a92815702ac01f54af8f563a72773cee715852ff626d8bfca95b2b0455b859b15614dc67b89370a9570dec55d54a9835652a29acd359163552a60d185809ee33dc456a54a79636529618c8a80a84f37145609427156d067608586d903390a9e1538856a1d7113c87553f9a56e4fe2a23d2451416) (q (ReplayFast.packedGroup 6 0xf1c1b680db08ee0fbc5ec8b83233e2d7c133927ea27300d41e3836d01b611dc5ec937b17052f6606d8477006a0f1c1f784e100660d645ec941f033a46b25ecc035078e036c23b83ef09c20074213842306da1054019858706b20f5435a91ad0b0a16c4a0f8bd9281205440cd8649102e44e49109474a83f036c23b8035078e0fbc2708033235a16c41b68585003a109c211919f28120544040819b0c9227bca7d540981b611dc01a83c727f30fbc2708033235a16c403193f186da4dee8cf943aa6e30d4454a52cb8bc62b121e3c3c707c25332811c37b1dcd406ea618b1a98e315c48254bd99c7a18fca1743c781b611dc1ac83c700c6051c5cf43c78cf6036c1ac89ae842729bc1098a9c806b00d41e383df17b10f1e01980db08ee105401a8359250a13fc4b0842307be412c2b9814d029e406ca1c9469289a3e947dd82f9129500d601980db006a16dc26a8c71021600741e183c70b0a054404094fa98e3036c638803506b24a14811824316bd00d636e8034a23f1d1c59d4035806a036c0198359223e16ac2da92faa23f0d6401a803321c5408e2da9285135e19a4825814f28fd31c606d928506b219ec1f2810b135f0c4ca1d403581b613ec26a803326f600d22b4c043007e14aa01ac0db0b6a16ac94284ff0b0e1ad401a83c707862cec5af943b0e66099c13282df0ad24d643d5895712aa302c5f49499284e2c7201ac0db06b2042c01a9285048631c4334904b029e26ba638d2850df60c4e2b9904a806700cc06d856b08ee408c18986110c1e4dc436d86d5233e53ea189d11f0c2e185406d856b08ee4b2c638919f06260fba638cc7100654b2e88f80db250a185c30a83590ada15ac8258bd92912006288fd0230066036c23b911f259600c49b8919f0daa50aa9b8c0db250a0f7c9b853b995024dd618b8a66a6e3036c2b6835926e14b2e88f80db0ad64b2c1e394911f39447e811803301b615ac33d86cd223e27ec37a5371a096042a88fc0330d9a19ec81180db0ad653f2811c6dd00653f9e57e9201156d00ce01983c7003e036c2b5847707aa1ad459d8b5f21d252443998f9d2046006430b911f1fce495c02e82670baa49fc2c383d5256b4ee4a04527f93de1f8a7f3c6170bae161c1218b8326e244e43dd87ef12fa23bc61b8fe6a273530458c511f8066036c2b583c7292243a400c86170b6a2d7c942826504ce090c27f8b3b0e66175c2c386b505be15a62b490eb963241a61878a968ad327aca4c896f12d230dc5f487ab0fde2c6a019c0db06b2042c2b68569067a507c12192850065408e307861300313e762ff8603003109f6551859b1539024613e82590121386e89c945e924f4ad432140db81b60f1c1e1838a91530df455547e999122a923c4c499094e1e421c5c4e11faa43ac189d4910031083e4098d4081b70c4c06d810b06b21fa41078b690afa15fc9689023029a0cc413893f10dba113c085838b0cd2386c9fc438b8dba113c03d93e90dee19ec93f420f8fd20c4c06d810b06b2542c107836306c21f84031880d0f5a206c236919910b9083e1ac810b2a161e243f4833f0626036c01a83d50d6a3e740ce820f0c2251cc48180211222252436d911f0716240432787010cde249c45484270a0a23f405981f305a53e761ac810b2a16036c9ba8f9d233241a493fc66128fd3e761ac810b01b62e243d347e981b6042c1ac87e70fd2390496847e986b2042c70a80350fd251cc4888041007e0bd44a582f911f91fa63c483590216385406d87e92a0e46645ca947e8fd31e241ac810b0626036c33d86cd2a0e36623c4c6dd0627036c085803506b2512ca85831324fe41a4236946c86273e749ba831306b2042ca25950b07aa1ad43c48b890fce466443c47899f3a4dd418983590216512ca8580db07aa1ad48758789233253ec37a87fb0fd221e23c4c3590216541ca25431386260d64085944b2a164dd406d803508461e22a85cd530af236f23c4c78924ff2e248cc927e971315e45c44789a0d211b41b692ad2a1641a42bc833d04860924378806302f626bc3c493ca8627042c1ac8e152896036c085803506b20c4aa85d473135d51b683485791b7a0cf4121824900c605ec93f946d279549fe49b927f12215426a8394fa86270c4ca83c579066d0c4e8cc8fd5252624dc1898910a0d341a42c154738c2e053c5c093caa89700d408580db25a2090c2bf814d0afa113c1ac833516d209c44d786691cfa39d400b537581b631da9aec2af0f2149fe01f804105fa0bcc4a5511b829a0cf2811c0db02164b447edc3610fcd3e7633080db0f4d397625184a70d65386e3329395043e005a06dc10b006a0d643d284d509c6036c1b68d5329222444020803f00fa01e447e82f505f2455a06dc6db01b5343617e916296cb49fc55440db884e036a5a6c37d154d0a9e5b28ace81b7135421484e3098600d41ea86b5054e24dc4a68911007e446c05c80db120d0a9e08583591aa615ec6de403582160d6401a82a708ee13fc9428961a2e6386c89742a7884e0a9a42eccc513e50a9e1ac810b006a135428280d307ce45cc7208062806b042c1ac8035169a00ca01ac42702160d64811919918da0f5435a944b082a00d436e86d5054e354ca3f942f071725344818901004225244a2894f0c9e1c046868010854f4664636819d2a0d00d6a25810b06b2) (ReplayFast.packedGroup 6 0x517a039c073261a0c740fe865b0e321a34a0a8a7d0e322ccca088e9aa82b4c3403987190cb61a3418e81fd2829517e1008b831f91505638c8b331d1a504613887190cb607fc82c844924ad50261008b830fcd422e6e28ab09d3337145424b338fce3e0c2d788268a432ccc73b41fd80e61c640fe431d80e64c3439181fd063a196c346820103fe2e0c92b8fc90892416218ec073261a1c8c32d868d0a421f847c18271170501cea2f8073163a422c36c8b1b1d325024399865b15024c3434090310dee08040ff924d282a0c74533540995861efc32d85d3261a1ad43409409206208040ff9257123e11242718063256a031c0a28f7105b21eac0bf895517d2320ca08545f80e652d29dec5a50b462122039d3bd00e61b648458abf00e22a5453e865b261a1a04a049031040207fc92b89370892138c03180c7028a02c40789431862e298a980c34726014ef603993dc9207152c1c24073a77a01cc84586d90d6a240c3d554158cb65024818936b03fe0bcc94cc0f1007d40c634682db0cba197ca774903a72625545f48903161e2c5439a94430fe1240e32d85d312aa2fa44ab8c0b261a4a64a0a8a0b0cb61a3410087330dea112403181ff2812175c3f6934b20621cd45b792cd28be240aa0ac6ff213940c632d94090d1a1bdc37a820103fe35342248b6f00424e8481853bda1162b0403993930db21ad43d58abb157a1cd451089a1261a1ad44ab895d12aa302c6f48be90fde175c32d85d31566248c87d8ab7277a1bfc822876ca77b196ca04868d040207fc92b8b6f11ce11242719031a8be018a340c6810e3645ba599c0cd05bd0e1e32a8698870b13545994073a1161b6435a865b28e204b478285d3282a01c44ee899914323bcca589393295e4ef44ab895500e613146058385070e30b473d8855206245b29b5d0cb26d60874a184dff8a5a1074293407392aa2fa43f88073056e3e1227bc1730b0901ce4aa8be90fe23e146ff8957181630dc1a580730dfe13da95ac4d5256951b68b187a6a56b034c95a545f828a15faa25c4db18ed22ce5af893689ef22cc4be83250fe208d427b536b83c2432a987c34b056e0c92986c67f0069422e35a81fd0dfe19e4340930d0e36418c38e814728be174c987944b067e3a345868b1316362c648458a7ca61f051c2c3817f0b6e2dbc19b8373261e3a349b78b1316362c6453e937121154c3e4ab8c0b261e25545f48957181624849b58b1526ce1cd43fb53cd86761bac9e6545f828e45cca07944b8676507c37585d7279b46642c184e106760cdc125837324aa4f32a0fc5810dd60ceaa0dd3cb1a221eec5878aad0e6a49629e5c7f30fde2d9439a8b4ca61f2c748428a98a61b1c440fe48a991522c6a8b3d285199d426e1ca83910726005484d5109a7962da284dc393072a459c8ab49af8c2a489a0fec03303fa196c3468d0d21361484a0489af17063f241b1806308924664a7f49af8cb609c4a1989af1f91148632d877d0a41426e98787e09eb30e3c1c680169a1b31b41008b8283fb00cc36c865b03fa44246869409123e138c0a7909b21d253ec2248f59246a06b4986540989c24fe2884d10921d253ec224857927ca3d667ac9173066d4f9691a81ad223d07f632d8d5304964fc4224844f0dee07f40318765028e48d46de5109a21213842718936a2134fe484d89369a1b196c36c80330d6a343434681ff18ee138427192cd29fe00843d584490af61cd44aa917317d20cdc1b992550fe1343632d86d90d6a343487494fb08a23d641b99235035a005c8bf87bb27c93d6687494fb08a215d42b5844928da5422686c65b0db200cc35a8da512ba34345b987971a221eec58787350d36082c7ac84e109c64954a7f824b089e15eca0d4f598cb64fe484d94ff12921124227824b2812079a686c65b0db200cc4aa8be91eb234349fc909b22122524a7f8b0f162a092c0fe84490e6a4b4403187f106e6450a686c4e109c653fc227857b1a1a092ca0dcdbd0dee48d43b24d0d89c2138c488803f1206008439a87f106e60bbc686510980661b647ac89571816196c9fc909b29fe4424224844f049650260fe86f725a2018c3b292352285426e0a7919f16d21614a1992350892113c031909b0029442601993f9122201f403d87650dee090c88492d0a7f311441e986f5094a53ea9f8cd530496079c22786f705361d929bdcc810fe14ad69428508a4ff0ff41e952219ac6141a8f5c4e10afe15f40a3844500c5467e0a78b6920960cdc2c2928516de05fc23785d4a2732dbc215c6470856191284dc1a92135447e00a8fa2a13705f40584bfd8e96426a5ecd2351c512dbe2d6941a884f113c3a486f4878f16ac2804359a0964a12189c06123d5036e1388370806700d436a803500660d6470c80da8217138400c814d0b09036e01a80db062616d436985af078e042c1e085bb09c200cc1e1858523ce00740a88bfd0b0e0f5435a92b4878f036c18985b5170611dc1e393f0862700d401980db078e0c4c085801d09c20f0c2c2817302a2066c36983df084646b421388210c910c4e06d835916de4a141898b6f006a036c942866128752dbe1e380db08ee4fe201ac03306b22f6401a8b6f227100d601a83c701b611dc89c86df223e0fba89cc035078e0db406d847707de13840198bd90b0a16ec00e919f2272054404094fb006a))) (q (q (ReplayFast.packedGroup 6 0x4f92129c1630f22339c019952314fa394455f830b14162a544c0825320b243843f1891d15f6161c5c1877d1e9e22cc68f8a6291670b6416b80c304ca22ca728c1630f2200cca918e9d20b243843f18b830efa090c7a78b5f2a51339e2eb8ce726b2136c01990152a4629f499a8abf025a416487087e317061df47a7893705fe2aac72880ff083a14b299ad50b06c2090c8ce89371c2a3d3c99a833b029a4322a14cb3d1cd14b8673e89370cce4b8299ac38f071a447c227874928521be2728cdff02024cd472847918f2250c2a96c4db029e467c60d833d2a57184c12480149cfb19a473e4189968212cc0c48630a863058c74e50ef86fe43ba3c8c163006629f4a188790a96b1cfc1fa8698a8bf27dc2b45431920650c23c8c16300e62c143c88b0ca4ff286c7d1c20b05d9234e3dd864f11a61d046d0951691a72d0442c88d31f4540ce7ba870d24fd3e8e448884b02b23b441a785d512de25a42bf8d57115e049ca5a823906511e465688b190f76193c53e8a41140a270435a855925a640cc3c88abf2406282c900870b12fa25ec2d2859b1aae01544268afb05fe237c555945f15c23e8c21e84890e7e1a62a2fc5fd28bd3e8e32784c511860b14161883307ae0fcc44b479194fa2c6496987bb0c9e1d9c35a8fa315f6166ca90952b17ea018422484bd0f221ccc3a4874b0fde447c4bd814d181642ba3c8c8230f2154ae2cd87bb148228144e083730fe625f44bd89811aae302c48e95171982015442588e927ca11fc17f8aab29870e3c1c6911ea7cb2d0425981b70c613e8e25f94c322e62fd47d186030bfe447c9f282490cd2199ca94d19d126d40ce58c87bb0066175c8198449097a11f4a61858726b2136c80a8585024e549455f837b068e3074a5f89690e6622bc37c8235065154966a9814f126d40ce2eb8b1915a240cc9ac84db05fe0c5c555901314c5548638594af24ff2cf419150338bae4b4c3dd8a41140a270435a8fa3157e0dec1a392370b4a168c42593d512fa25ec6ab82ff2a2e2aac93f945f20654f561bd85d70f7629045028c330fe21d045a085f705fe2b84a2f8aaaa5a73dd459e951aa4ff31044588f7510a2212c44a8b4103220ca49028326a46f2afc1a385d70f76193c5208a0513821ad42ac94c5297e25bc4b484930e822f1ca5782ff1556517c57085f7098a2d0444e88c5058a0b0c21e882f1f860f5c44b4fa3a2e62fd493f8b691b8648dc49b844f0cd2092c5fe833b029a3e8a93fcb6f04862d7c8ce833b126e15cc6a951d1a50a4b4a80ac66708a249fa0b1c163202a1c5c7228e8d22b34a1426a92b501a64f5280ac16300660c6418d8a4d12063a32745c31b14a52fd68b99510924f1c5422484bd07ce16cc23e4197858a3f0a08cc4d50a8616ac5fb9159124e52846e1877f0efa05b40cd8033023207149128503018a010a0b1d50f032e01cc3b386b5202a1c4c019952317ea26d451a8acb19ce2bd43d5895517d23a2c3cb87990f862ae40b192ad23a1058e3d5895f123a25745b9895717da161c6f1862d08be54a40b14e8b8fe60dcc9a3944497eb1c4c01995230ece1ad4673831914de1eac4ab895512be31045f4891d17ea1f0c53695251d15461600a8fa497eb29d450a89d9132a193c3f78c670e8254842c385990b3a43848c2812d049e29b45fa8062aa4b1c4c82c90e10fbe2e0c3be82432a4a4a1aa94c73f2a4f120c34c41638b0e2e0c277862f0c5a093c0b155258ae60ceaa91c713089212f42dc847caa4318bc316818910aa238425983d908c619baa8fc449097a11f29a3d51125924d1a870d0590fcd4056039950d032e1d9c35a8319132a276450a8a6f14fe1eec80a8a750f56255c4ae895512be30dc6a88c0b0fda2dcc5f4891d06463464633870d2309405635a87bb14de28544ec899506060c6c5358a4d21c21eac538895712ba25542628c2d18162dcc5f4951b1a3240543f9551d91c212ca9b6c0a705b91e469b68791051a1be2a88c337066a051ca89501598161fb48774197832e175c673831914ea178c5388303063629ac80a8a4c832f065ca87c31914f1530e38a80332a21065ea8786b5063226544ec8a1514de29fc0cb8a750f56255c4ae895518161fb45b98be9064634643869518832f29bc35a87ab12aa2fa435a895d16e634644ab87ed18162fb431287bb142a27644ca85d70ab20c0ca8d8a6b032e517c61994c314e1546e38683531c5d517e25f85371886040499a8e510e2e1dfca2f49798cce25e2728c4db1ca2149c20083fd01fe48942b455198f76179c2f48b41109616841aa87d0aa2f08443a08a1aaa2b11a433755138486018aa88c715089216b423e47ed98163104385928908ca2482247c03b00721a720cbc64f12ae3104a57895517d225745b98d1917be302c5f687ed032e286c34c8039091e1eeca6185f8aa1f01cca86c31914ed542e5c192d099cf16bc67355098e82541e1bf87f0a9fb112423e43c789aa150c1e34d678d6a0f546b38034a99b099482f50ef998243baa61c5f71682212ca60c5a521461f42a5ac00b041a0fdc34e54af87b21c2c33742538b5e207412954758b564562a2fcb6f0c81046626a8bf7097e150c2d59159124e1dfc0cd816d0066071421781190a05505607f83fd00854b7e03092dea8232c549068abc96670c6418d8a4c863b032c85c41fda822) (ReplayFast.packedGroup 6 0x438a1f7c3ef0f02391438b91589b4b017495a478187de249c3c088b3a2b2018a3c0c0732b160fbc0198da512ae302c49387471e9e1e0489d858720be201440189af284a185c459513b92061354284831d28a6114489d505f8b0e01cc3a38f4f2b16417c0c590e30c2e264c459c56b0cce522400a88b2a0bf161c03987ff09f2263c459d22d12911e064818bf5072239da1f7c6b500e6562cac1874711661dfc9b687ab12ae302c38a87171c8a1e0437f925127ce4c0c00f83ef2b0a38e4a51833f20be01142ab842f141e200a82fc0cd20be0b72ac2c805135e4e2aa51c7d70f9e1efca56505f8cd2417c37e94a31005547e3179588aa074274a565303a6da1eac98180450aae540c1f78fb7085e138c5a7840ea6074c0ca81c66708a21bf49268804a7cf1d1cac3940f20be1bf42b58802a6db18444015303819a255c4aa8c0b1906540c2718145016215fc06f80f301e2175c8968e390a2642749bf52518e2a1c5c0c4905f22dd25e62708978a25b4db457148b380e61d1c92886f7225a22cc02e93030066560c82f93e72a3e006c6a3551f808a01749269584a7cf22cc02e80730e8e494437b905f019a0b6a9b6d4c9183a2aca928d12d11660174981958300e6562c33486b50f56255c6059503018e2632459d12d116600cc039936d00c61124a7e878724a14db635a80732b064f9c3d58957181644b4459951f0e8e3d3cac5936caa3f011403987471e9e1ad4ac595830f56255c89688b300661e943338b4f2b0a547c6059503002a0e5c73b558580e6438c4028e11141e1e1cac2551f8c2e4f8a9f3c0730e8e00cc459951f00c63d3c89695832b161ad43d5895718164f9c9b6c4270dee1bd4a3c826704ca11449b69503929240cc916536d89c64db400a86170afd4f9e35a80732b06562c3338fb7018626327dbc94911ce40cc7db512d916601cc3a3950300be01741ae814717ea06245c08c55072a4f9c125910908a244b2ac6c0d705b1540e45980332a3e018c03987471e9e090c1ad957316be540a459c0731166562e4079248aa030e549c8801926bb00544a6529381e600fa459d583062601cc3a3929311664d740be817f2b0e1bdc82f82dea6bb0c4c03985d52a02112492848b3862601ccaa0935d2a02017c45955018f0e0114189803300e61d1ca8085d50f4a19a433384490df24a5c8718e11141e56162ab842ea527560c03992932b09562660e8ab6ab0b56140be817f05b1561e3348205281d561618993030e8e54042ea836f0cd2112410286f905ba0934061807aa52701ccac183132a824a4c9aed40f06261d1c2ea84bd1a824d72949d583062655040398747281e54042ea87a50cd2112437c8249252e062c8718617002a0c6494952978ffe4a5c2c2558380e63d8e40b87470c02200a067c0cf1ec509ee5b98de90e72286c13d876eab0302dc49d557fa8a642e2abec31514b955de3279576aaf72d442dd957996ea1f92abbcbbf127619baabad1af0982126c37a557384864672ab8c5b9255a1f8aab7c14f00f93b2e3e18ecaaadb3d2449d556b89aa55a62a58500aacf16e43f0556584920cea7b1c4d51ec5558e22492acaac3193c67e555f819e217a726c1471c9a0622aaec36705ad556e3f385af22b641643ed84bb29f955663f382d92aaf03345a85555898210ba924d24922b5554e13491d0a4eb49d494255519a2a2aba01ac4d5265e034448180352509242e1728af88233015448585a880e7046403986deaa9f19a40f3554d861e2a4aa0bcb15282e2b02aa5c17502ee0b62aa4ca53183a2992aa3cacf05ca2b4aaa2cadf05ca2b8a08cc119294d4cbe2a59182806b49d401a4f2d9e5a4cbc41555438e2a487aaa0c20503be0774728553f9c8a4f52a9ec249233934162be8d050b0108ee11d8334aa7716d463d5539898a2a7265bc019196d54de722874b1d0554d61b0953384860ceaa98cab7056e2a32970c08d011218d2829ce7d09aa4b8449b87171c8a11449429052aa5f0c3c547552994162a12a92c30f1521548e4bd8a0aaa43166c90054318b3e1c2c490428594360a143f85429aa4a1612a0fc4d50a010d36386834d1c5d4f969a793f6a7ab19a421393d5002d4c0e00f866726054f563a592249a0f199c22883d31a0e39ba9e6c74b002d4cd6333845104d148de60e8abaa45b3074473521f8892354a89cc44902fa018a819c94d0b36251274dd19f243e0052728c18919cf112437d48d38cce11442138bfd021522ce031917302fa0b7a129c1470b090626916806282c70c3c543411984a61c4c0b18189157e2c6403982530dfe2c1458687171c8a1c549018159157e29f42eb88b322b2046409648b38bae2afc58c864f148228144e086b515a222cc57d93590bc6179c2f495212066136c77f88d291672afc52089c125a6427491b89690b462fa442593d48313058c58c82530efe1bfc53e8073160a2c343b387171c8a1c540c49159152a50a45e7418980e62c345828a7d163222cc0ac87bb0dfe193c5208a0513821ad45688ce715f60c8c2cd9521206625bc4b489731096355c5f4891d11c6545c633818899cf01cc5868b0514fa2c6445981470d6a2dbc74d9173279922ce0a381590dfe193c5208a0513821ad42eb916715a222cc57d85e70bd20c8ca90903312de212c6ab9517168122ce0a38b6f227205dca0f479191c6)) (q (ReplayFast.packedGroup 6 0x1efc4de8a01147a29ec1538af9004245640e6896f12d22f1c4778f75295e004467f83d701663cb416d82d9109207ec9cc815900c5576e27084e30f4a1efc5678a6f129a1c04aecd3010e66202cae083992716113caca805f1a09575e3df8b1715aa3dc457f87010b361f344b78bc711de30bc2778ce183d23382a35d5d3060e27fca2bd46b157927fe3f588252baa27fca2b55d5a4ca2e6427184e10d4645140ed947e93ff1facaa2954705ca26f451e8af926c227fc55455d38dba0c1aae8d3652401573e18b8a56a18b03442a690c4ab9b2a6cae5c2ff14d9572645087a2ab8f1ecc932855309c61384aba86a2ab1f29bc54e82f9150d55d68a2956783b60102a2bd34f26274d4490049ffa43a27fa814d02914e149964fb94df0f4e45ec3338d629f1b3e34351505fa8ae2ac2220c08100be16b42208d049bfb13542da8dfc8e5b1cb4ab3463fa68218fc7dbc57d24ca1612183d58f261a0c1c1f780730cb6417c38c8e590d1a07f453e896505fe2d7c37b86fb15561d7c224944b223e103c1cc88070f4e204426a84e32aea24dc7db81db2625417eac7865b261a0fbc18380730d6a2c64ae384e109c624dc82f87330eba1d7c88f8a7d157e1efc58993dd26020e6437f868d03b60bb2ae3cc772b1d417e183958f0cb60fbc03993dd125e417ca7e55c58586065aa34cb830ade1c84a3454779b8651dc2bf55c389de560605d9580aabb55745a855c18f4a15bc5bf89a6a05b0af43df8347213a0dd481654fd925e4c94a7e880aab7f3d2c57055bd854a1ce46cd55bb957a342c53655b9a9722a12adbcc170fce1a341388368ab6b2ac49bf84eea76f02049db55b3872e202a225c081003a112c0a88584860f0c1c1f786df0e32196c986868d03fa3a32ad8c27102e2018aad7c6e3224956b62248d04ab5737fcad580fd23bd56ae80a803f1bfd56a687084490de954562329514ab4f2a3c3278a90ab4b0e5cad1c399148e56668ef82f0a7df0c3c914430780e656643af83072b1e196c82f930d27de31dc27084e300f24ae434681ff1d194ae683186e30b624ae29f7c01527dd5666039958f261a202c3c086811d19417e3ae844f2b3a2dbc82f54bd8b0a51a4a3b463f8c7e310a72cc75d1cb14ae60a08580a4cf12949334fb78aae4ae2183d5991f6e29fc039875d0ebe45fc1f792fb060d3edead2958f2b3201cc3af875d0cb64c341f786b50f56255c6058fb725f652f4ad1868d1a9a2d7c3d384e300f207fc59052fb87324bea7dbc019002e00547db55a59b62563aad1c6ff20c61b8c3e681410b0e1602395c65b0e5556860ff8078ab3f16dc94290631e8a099437b559d889e09a2acdd0630f014c0e403829d260556661f7892f00e5565e3ae9595889e269aac9c3f3171d56466f5909cab1f0fbc36f5553a89a51ce07a82eea85344842fd53e796da099c1b7530f86062a928cfc19f0352048a8aec701213945663e687d1068e47a289dcb0b16022aeca6587010f7e1f32871d3792b0e2aa25bfc44916fd417e25b808109524ddc682841d02da190a829c05f08f634127b3c39500f23d8e271919e884f196c21343ef8db20fba683c7bf261d200666790b9034a4e123c0c65b246a1cae37b8d4d0d19140e5c1872b22b90fbe28183ef00e620044b587810efe35023c0c2490eaa0e4c5fe87810df1234e4b587550726414c1ac9472900301cc40090e28dc31b844b7480187de01cc2818393072a447c40089ae89ef113c3be84f7169d22ce2279552900301cc1f7850307260e5488f877f084e1e9422788d32851140e1f780730a0620046e6911312d520061f780730a06203c459896b10022df614a92870ad631ea459cdcd00e51df672284268a0701cc7b183ef15f62afc58c83470f7e2c34582864f140a27043b380730d6a140c568859b0fa225bc4b48973178e23bc6428d57123a52bc3be93e715c200442628cff07ae22745e9809d05860af44178aab11c622cc683477d8d6a2c64568864f157e1efc1a38afb0b361f444b78bc7295e25cc48e8d57190a23bc4b48a0513821d9c3be8b7d1c222b8400884c519fe0f5c44e8bd3013a0b0c41788e31a0f12cc87185d70c592df63be877f0ffe29f417f8aab07320e5c88f93d5089e4e9c51783130af922ce1cc8397135e447a281c0730e8e140c5fd88b3100924ae1a387bf181622c484e83250dfe3d9a459c3ef00e625ac1cb93dc8a0701cc1f784d5161a2c1432786b50efe00ccac7892b16fa185c4b593d5124e140c6d288b31a0e522403d856b0639140e3bf861727aa00cc1b5820722b20e2c2814b7d80e62df41f7877f00e600cc3c3874722764a1427c8f4f126e29f482f82ff15560e64a7ec397223d44ee1c594fd2275563e3bf80330f0e2afc58c8c0b183a161c1c594fd2b1e185c9ea893714fa0c2c18e8a94ab1f0e2c0198747227744ec6675587857a230aac1c017003224029f3c61127cd0d662b68358a84b17947a442e78d3a0b9c44e53e789b64db46ff89af21c61d54a0e53d7872e2012981c39922fd4b561c98e7d00f54ad69eb925189aa15fc9c285088a07249c26a807b24a2018c0a280c90a0606042a581c8a4a308f496a51598c2e1854942856b2912016289dd463270a42e282fc4d5006650e4227841d0b0a029c283438b8cce11441c54dc78f4a053c6e3919c87df0fbc74647819712) (ReplayFast.packedGroup 6 0x227c48e87a51d523df428880a11e92560c1f986ff12c53c3e40c933717064af2153c2a729aa3c3c1538a79062e00d452f50f385ee2a9a787c2a729aa0c1c36d8f0ea1070c045534f0f854e2c3cae98b0b16021c04787830715761efc35a8a792106205440187332601420e1538f0f2b56574ca658acd15ba13145878b0b16021c0455d87bf0f9a25bc47784ef016629e4a749265131a0b643d284e309c251ac9cc95969e1f0a9c7878a91054e2c441538abb2ba601c2787c2a729d6574c15395dd21e63c3c1538b0f2ba62c2c18395dd16021c045888abb0d6a29e493294ab068e4834155909d0e6625c44ba95c11bd221146d583b10956420a787cb0f159a2aec3df913b12de25a46428be91e1d43ceae995dd05653c3e57b8b1115ba4d2c8798f7c86230c4453582fb14990c4617c831114a1222e18b8a6488470c348a443fd861629ea153c3070db60a9c211947d07fa534a211c2a71de60a9c2118f008a1f0c2c53b4423854e534c18395d3054e3c3c211938929ae536418382e10e02193c2a484d509ce1ad43df909d1df625bc4b88bc71aae37a413d8c95185e359c337848f0a02141c2c392b5056e2f3c0f7889f14ea133c2688837001a222c466821b07b61a7422f850f1f794ad65348d0b0e66202c1cc95ef2451108e2d583c7084642045fb819b256957ce17b8aacabe30bdc54255efa70a3062981ca9923e70c345334f0f854e574c98193d329c63efc8f994d70e0242744b78bc7179e3c3aaf5c2f715394c0ea3e8307054e574c1fe9425102a200caf5875d260557ae39986b51e023b24a6b94d91df613143df83470e02193c84e8e0d12de2f1c6ab889f185e1a6c15b822d14d1579600a890087fb0c1c26d8dff0a7a03fc080852508020ff48ef85692aab0e5c7e754259de63c0476494d729b21c0432786b5213a1efc4b7897112e62f1c48e8c95185e19bca5783d71df609ec6ab864f091e3214262889f2a620b1415b82c314d228644178bd31f8a50945a0547d854e574caaa8ef3282251f4a495555a9622c5aa3ec2e525bf01c45475165962a1cd458e50c596061cd45844907810251f2395c30d152d19f617b8aa4888b11ec39842a7860e0a9c26a8445261a1cac33e8445261a0a9c942880184023d12395c2a7088a4c346d295d3261a418c395467d8a0220043d68806888b111415383072ba619f4ad584d50d6a27dc8b2803307ce0f7c214873104ea09cc8628d7111fa241c182894aa2cb13544fb85492bda240c2808507008a161c2d980cb206213e44bc880b07e21ccca7389d129c6473c38091651aae1efcaf25165a39e35dc8ac5031808601f4aaa467d854e574c26a867d00660f9c1ef873104ea09cc6b889f728fd19f6ae983070a9257b49a64445854e135418395eb261a369433c92df250a018c8b2831d0a0215341b782d703fe45ec01f8445295119e633e8679206157aeaf582a6abdb13542d585450a0157ae26a9264abd3005c9d855e7a61a196c34087a72062138c27081ff275d57964a095baabc7037c8bd42a7860e1b6c15355e1860a2982aefc73524191cae32d868d040207fc92b844f0e564e843d3472b8eca1caaaeec65b261a1e9c34084e309c21a349b581ff2baf00fc17842a7854e56ae26d83070a7a37fc29283fd0f4e19a49becd63131943c69c282da8567136c183853d0a4a0ff42008dff26fa49944fb87a71f6e56ac1148d630dda1bcc1ce829f056609ac13682dc854f0c1c15390f12bae576e40a921aabaf574c58a8b1d0e6a2c1c53f941727a625fc9328de90f4a381437f9582a437153c3d950f1854e0c1c87895d7033a2054401875f0eba486c5528bbb2bb30c0452e55d7aba62c0c584873515721efc35a8a7726020bfc37f8aa52b0656d63d29264a4370e648a99598a1e30a9c183854f21e2486a494c9291ab5486e15395d30d6a486ca08d4571585486e5ab93fd05ca539a5abc9eb0c9e189493287a50986138c270947f039a560c37f921b05ca2a044e48a0d15aa4c0484e873712de25c45e3889f1bd236dca5782c51b560f5c5ab84b0a43727ac3278adf162e26f45008a3d159e5044901909d0e821cfc2fb896f16822f1c44f921b0cdd560e9b582f105da06a485ed23507410a9e1538b072ba61ad453f90bd29da49943d284e309c22524a3580810eba113c72c90532b2951ae9c582ef05da51640ed80f50d4542f63278afd162a2c749b393930e6a1fbc4be8c851aae28dc62b8d5b01be082c1788aac91cf0054ac142a7a8d6574c1538abd14da2b0c8f494ad11ce3dae17f8a9a91cf2ae453692650f4a138c27088e71ed62f1c4778c2f19c256d27b5c94112de381485e8733067e202c16b938b03ba3daa153d5d328d60a9c5848acb14ee4d3c56d94e124ca1e9427184e127ee24044b788ef19fe02cc16d82d903b607ec9cc82ed0e6239649c542a78f7e574c18386b50c9e0a9ca6394e70e020d1c84e95bd12de25cc4ba8bc7123a211464a94af29a23ea63278bc70cde0f5c6ab848f098a227c15e82c5058628745358aa312c620bc1558f4903723ea41d842a7aba651acaeb86b524ca138427187a50f7e0a9c56f8a71225a253c380896f26022f1c3998c2f101607a49c582d727325652153d5db09c2138c3d287bf054e1c04aee8a752bb22512aeec59b22b225bc5e388ef185e338467f42a78c9e)))) (q (q (q (ReplayFast.packedGroup 6 0x47f445a87bf068e0c9c0938107023606bc0e581790b021b8c34383d51f7e2e74891859b002231849ef560f8f4a1ff437e86f70ade418c0c0819f03910dd61ba8a50916b1efc45a897527be166c13e960d8602296ab05c9972c132a741808a549ab32c7458a91651ab22542afec11b102a4432455c8ab057a37b444f83251f56095410c82e8aa8f154c3da55318aa61ee2167c2cf0a9e57f2a21c701228b29841808aa8a06b0fc4255842c9a8f046c677c81f0f610c1e21f9035064d0b3e167811b0f6a1554532872b28860c048a28aac859f0b3c08d87b5060e15549a793f712de23bc5658a5d06022a94ad88d6115b63f9cb048cfe860f0b3c08d87b5060e33bc55b8af715f21c0484e896f178e30bc0f485552b620b5c16d8d472732031c27185d50afd33be08d87b50aaa0b3c08d83072a62551c55d8b0b14be1efc380834706022a9c6b095b115ba3f9c67796098afe02cc189927705b1551e167811b2a8e294c6b08301153645167f391452b6257d62c2831308de49dc89885d4aa8f046c6b083072a62166c3df915912de23bc5e382cf2a8e1e84a7482bd2b6213bc05982db03d209c4617927715523f9c2bf5547860e54c42cd87bf22b225bc5e3864f059e227c2619379185e07a48a282d7062649daa98c2cf060e2ac45668acf0f7e0d1c38087cf12de2f1c61781e905ae0b6c6a39399018e138c2ea9144859f046c6b082ce9d970c3452d42cf860e0b3c57a8ac915ee40dc57c953115b22a3432784c520de2d2a167c11b059e2a441868c7f14bd0b3e08d82cf0f7e2a141868c7f14a50b3e08d82cf0c9e569c1868c7f14b90b3e183811b2a8e166c9ef8973123a25bc6ab8c8511de2f1c76587a12bea2af455c8a85185e0b3c27755f58f42166c1a382b705860b145498a8f1332277450c8a890f6a1adc2aa80112b7a2f4c52783d7037620bc31785e51681551e5438c7f1e970c3452a4ecb8b364f7c4b7889f098a2a2463f95d0860f324418388252b8133a67a5897c92172bf457a8af712162bfa33ad54715950c1ea21830715ee2bfc57a864f15fa40dc55b8ac9146227d44d88ad9098a19d454695311d96227c4bd896f284e43ec5058b491982546c3a085f719d119d633a8307023631fc52d83012bea2a8ab01d3e702f60b6a183d443060e51f6a65947c860f0c1cb018ac115a62c1c58e8ae326ce2a5c3279607898a58165058ecb12f5580e183876702361ed4b00859b0aaa10ac32795f926262a12183c307161e2c44a6594ab246e27ac4b48be918a6510c56e4307a8860c1aad8c0d705b20b6c9cc95b0a887046c6b043078ab20c1c56089c5141229145698b07163a2b8c9b394430c9e4e4c2628a0b12fa25ec4c088ef190a227c458891d1d5228dc28882bd05860b147a480df07e60fd455682ef05e220d4419829910ee21341d08fab0686060c194823710b10c1e08d83070b361ed4b00c55506550c1e33a876702361ed42aa83072beb3f9c8a2c57f01ae537a7f3c4e309c24514ab38d4681af029c0b780d68ceb0c4c93b85870ab219d4afa8afd13ea28c457a8ac9156e2bfc81b8fe72b12193c1a3837b297e124c4b789690e8223bc457960129d254c2b00c327113e064426285f88ceb046c2c38d6128f913ae15b93df068e47dc4b78bc7114e19d427582d2abeb046c3da853d2be957feaec8aa4a9d31e845b5cb6b05b14c4ea7489a114422acc5618ac126fe2ae42f1921d27264f7c3f78c5312de1d041c088ef190a2d645c692299f861442183d4e9245253a49898306abeb1d9cafa95fd82361ed2afdcd4d0df557d62c394e90aaa57ec4d08a2115662b0c5608ab914a6178c90e8d2d2bea54a2afdc58729d257d4215864f2bf34c0c9c995f7056e5744af755f795120a9c54b55f5862649dc16c82d702fa44fc06b54e9a9d22ac2af7cae326ce34b453255d1a7be25bc44f84c52245570608d87b0ab5729541868a86860f2c745848aaf1ee227ac1835313a6262742ac1c30114c94c4e98995832402178cacbc30114ad560e4ce8a1d153e487483354e995a62b541538ac4a45326845109229156551f655d8b0f2ba22c42914cac315822ae454d8d23a43a024a183cc1d0c9e0af483742a78bc6480208dc307054e0acc26a811b0b6a1eb42828ccf0a0205bc5a8803285670c1c91482b30aaa274a159c307054e348c159522985660a9c1838c9d101a51f45cc9228a9c32a3c7028a68a453201c1cc829d0eba108c914547d85660a9c18393ff901a49227abc81b0b5e3d5a159c3070db60aca9c4c0ff22f5409e7c1872d20b13ede55382f7152110ae54783d1861a2972159c2b3060e0a9ca7a881b0b5e33dc21590270fc10ace1e882b329d50f4618382a707a24ad27c6c81b24910f4618384db0ba63e346ff8fb703be0f449be513b9036486a159c307054e3c3c35a82b32492206c89d92b52b9a2e74a3594e127124ff49ff902b8e6a178c815546b950229dc8148a6b0f861cd46e2864f1de94e26a7093ff0d6a1c1438182ff0c9e2abc54e899d143a27843e1873506f637142f184c524ba36544be8981041a0fcc642889f123a3df40508f4916b54ad69248f0f24ca1e9427184e12b0644ac38f8b510fb645bc16c81db019a451289dcabd162e26f45008a3d159e4de453d8b0326c22be456f87c30c9e282ca73897d130249945e388ef190a) (ReplayFast.packedGroup 6 0x3f9a33dc01b271119e633d8678a1ff0e5c87f52698db249a29b6c66728014b5e26392d698a31d5c9b686611a4a3144401861b29454af640e93371bba4af2acbc757102a200c30086610c1620140d694a3948e1acc62482950dfa48d42389240a2bf009c8af521181124842938cee124e124e63e08938a1df1eec8774963a2aa258a822c08d2089520600c9480a2db1efc8b64e4d9c9a018a74dc14f1d354b0e33292c2919f00ec4674d6f8aaa35ba980c7c9294540c60169030a53b1efc9804155a53a05522dfc5450b7d3e261fa8f8892b745544ad55758d6e56f233cc6590cf109ee35b827aa8bb0694a2e440789a6101a87cc01921f143fe3b190fe9a331ae468c514b8b3a452a10ac65704294ae630192b8aabf196cacf44f78c2a13daa8bc6bb2a2d14862908b2092c301844b053e3835a4f8aa00c7a5280152ce27094b293bf10044ef4c018f82300299cc6c326714b5e3de92d6a3f716248fd4be38c222f8a945c6d325153da61118f68aa8f151caaf40cf8b6e033aa9bc05d2a6d4b563af92d4a02b138480a44f989f2370a63ac7bf18e94a4626c929099f7199467d522b89a648aa917c659245d292e26c8a4aa4b7135492d51ff897e47fa738c6691ce1408e18f9022a14f1804853541f8b6a507a9c9c7eb272544f61e1913c80af09d402b549d909621245a0821510554d9615b859b0f7e41bc6d65303895a18b295ac25b1d3948a61858a7ca42306dc3149228a41b17948f0c1b70c5d085639c82150d35477639b8b40a21f0dfc3a087f6a077193c8558cea884f1c442134ce9a0de4f7a671cafb08570c6c52d42cf861e293a12dc11b04b6443c6b0811b18fe046c12d842b2c364c0c1678ce30f5233a481d91dd15762adc559937f14a62a6c39a85e31c3a49628eec7c3204600949a58acd15ba4d94553897d098a3214a4e503b8236096cb0d82cf256936e682c82d8804b408cb0495970e6a37144c18845130224744be897f2422505464284c52032355c39a87c30bc63df48a3859d1dc2144401283f507e648340dd830123760384552864f0d6e227c1618fc310660a9413d884d04be0ec2674caf9157a26f45008b0b159e4de456f8a6126c22c0c3e1864f0376282c4be898111de321444f891d1d52144416182c50c6636e41f9882f1ab910ae981825b19c6046c2158c7f183f4e0cadc8c1f1f0a1cd481d4c1f8e32196c343868907c20f5460f8fdd2ae9307ead58dc512fa47844778c852c2e307cafe442b823631fc98182cf19c610acaa391d5270610acadc87350c9e56ac6748a8d15123a642f1837b12fa287c642820b23b933a63e182b719d1551e8fe8fa50f86408cad5934b23c225f4262889f0c9e4752981c11b04b64c0cb0d8c7f2a8d586e32d871903fa1a22aa3c2cf14ce096c98192b52a8d4c0e167811b18fe4c0ab0cc0d70afd585e5468a4f150603947be4f0ba6f22b7c53093611e1557d6a4e8aa6ab2f565c54f559394ce551e1808aaea42337144c0891d12fa355c6429211282b58345515211898a178c7be91271dc218bc2888025095a06ec906ca5f14a2297435b9593143547ce29e8527282a1492674cdc519d24782671c25b0236338a347c8191f061c8c3f08b8304e209b434784210f290b3e12d811b1a6d096e12d8d49059d45c6a74833f2989440e0ff9170912f178c908425b8236096c44b91f3241a440c556520d8602551c53251f3912e096c08d8a972a8e3c4a44bc25b0236225c8f991038f62551c7f387b52b62440a8f9c11b04b6551c4e9489784b6046caa388972b71351e1868a84912f57d408d82cf04b6551c8f08d470cb63f748f98a9115262a1c4cc89dd14322a645278735098a371490694bf12fa1bfc38387090b0e169447786870d1221246e183d5122213c40e681dd016a20ac37d83f30caa10e444b51f3aa8e01c48f9561585fe29a2afec2f714a157d6afe825a9a8f351c12d51e1a2462a228cbc2f723c1096e12d82cf2bea465cb09caad0602265c53255f584b62a5c08d87b5061a155453251b78cb653442cd8c1d12de23bc8db8010a0cf2a7c618c2f715110dd6a4895fa84b70b3c08d825b13d60dd46189067156e52b45619611132e57d2b08cab30bc64dfcb088a02a0cf046c63f837520ce57d67f395b12bea15fa833c11b059e096c1ba8c3120ce57e2b08c65b2369419e15390672c1f0c0455150678cb61c44343868907c207fc63b859b13d6130c27191b5123e419c4a74c3198fe2b5456289eb15922ac41bd8c53130224742f1960914aa3f9c0dd95b1186218ba1bac25b059e046cae083752bf320943d855c195622adca568ab315862a142f194b99a5a493e4cb8a5286eb096c167811b18fe56ac153837513d6166cafc865b0e221e7434383d51a350dd61868a8c854f296c52b8a670b360a9a12dc2cf04b60dd44cb82cf232e3e969278a9a86eb096c1678a85132e52e212dc2cf02361efc1ba9197068e3e944cb8c770f4a130c27184e12aea1a2c34483d50dfe346ca51859b12de23bc12d5197932e3f9c63b4fa5859e58044b34375859e0dd44b34d1b9a364f7a45ad3b710150dd6167960b2b8215541ba8c770f4a138c2708a3b00fa01ec03c946d05fe3e921bac8b506ea0c347df48b58f7e0d1c63b80d909c61e9445a91fd06d60c941938235024e583c405818b0ebe58448cb9148ac23)) (q (ReplayFast.packedGroup 6 0x440c11349298062352c5678ad506f6175c50f8fa315aa0dec56785d70427084c50f491395aa244c4128cf10ce9244eb00918691571adc4948e0487770eec5658885a98e31dc1e8c9971fcd0eee12d86170c2a40a433594c7072e3f3c9d0926486af065491441d98eaa203c48941959156175c0ca86030bfe18041e887970f3e076455d92450c9e195432b8ab91eae2b045618ab1144226844f288a3157a1cd43f7897d12f6229c60583511cd2330466a835708d222120ecc601059207642d7881b19ee1f8413a836902ee31ec1dd807116210eee3278f3f1036134403841d98f3e1e5c30085ff0c0618942eb855903b20eec4dc8a3919da2c4458782792956480490187f30b4616944bd8c0b116210fc6838851112a09521ddc64f0c02223403883ba96fb05140c048a38e220c1a1e8c8ab032a18042eb83d1159a2b7455d960716210f4645581950c0217fc30183d11566491413c8ac315620b2445185af10361f843f2827506d205640bb86ff10362b0c51089a113ca153c268864b157a12ac39a871915721adc3b68941127a2f1c6ab8be90cde07d4a5a91291f0d228e560854f111a259ca2b488d8a9e210e40f8c3c87a306541e8881b1772228a268c54f209d0f4645581950c0217fc30185d7056e18942ac81d907a228a457289a913da2b8c3e1920106f60d042d185a5141625f44bd88a7113e302c45884cb099213a421f832505a621340e8883287a3131415b8b7d0f7e2274461896912f64274a2386ff060e581458b870107770c34584899714cd0c1e40f86dd097e32ba0ecc2b7144a269456a8ad306821f0c900837b2406282c234897b181622c418341959156175c2ac84d10f2e1e743cf819513fa2bdc56689b915ba2aec1e8834110862c44a558a0b229625f44bd8c8511623df42888327064a0eec7c98fab03b23afa421c6150c2e4e921e8c19515ba2b342eb8b0f0c4e2bdc55d89b90f3a1e5c66a896f1f7a210c4778c850a22120c7574195832a193c3cf87970bae0b241e8888d13ca2acc4d08ab715862ae47ad8abd0e6a1fbc76c86db132e307ca564f5b8d1e5702789c7191ee6346e6a686f6911b0654164812c87a304b455841958c2e18540ca83d1101a193c32694250bf62034327906b29c50f4640684230c9e19341e885fb8e321d7c91a8804832b3d6ca0086170c2a175c0ca8ab30bf62b020cac2c90ab241dc0ca48438f3a1e5c164859b27be346c7de896f005623bc64288cf0a2106562118f1304f2448c44689f515f226c45188a5b032a1694421488d8cae195432793810b36210c8048fbd13aa26440db81b9111a3cda7adc6170c2a204c327864d1f8e51ec76583971eb6193c33e547b9026509600a8019002e3d6c4804fc788463f1c1e854018c9e2b2c4cb8f4a9f8f3f1c76544d19156134456e8acd098a2aec2eb94012c0a2c42a00cadd0c2e18545668af7157613149b28b0f274b2034676906b21e54e2663087cca6bb55445335029802a00648145313901a41aa83bc555132e50943da4ecb90261d5440244d191560b242688ecb29ea2b0430a8617101a491417b9076a3eb337c1775077a0d62a6a765c2c9025a3b2c451899720ed44864068f5aa0ef0b2483b9113901a2e6283bd42518fd40a600b894c9d9722ac2688ecb20f22b027e3c71124693b2e164890f02592df657196071639244e5be9112921f204c83b48a3861a1dc61858a4c8d1f206436b868f0f5d13ae36e855516b9134626884eb156617ee55887c9295a2adc2eb914b06a252e455e8a2113ca47a455c947b0d6e25bc5e388ef171a55da275c4d10bae3adc3b889970f7e0adc3e482c90bf64de426284cb14525324a4d89ed15b22b6c65e89730e0213ac9d2891d2ad917ee3df82b726ca227457c8af512d22d2a268c7c905921d9c2688ab7295a17ecae093128bf7185430b8813248a1d54402839723e913462eb82b70f7e17ec2688893098a227c9b2897d14162bfa449c7c92992480457244d18f7e0adc2eb855915aa28945628ac9134a4804505920306f6161c23485a112fa25ec44f8c0b1162130c2688c75087e049c424858310e2127c09d81830c4117ee30a8617059217ec449830b2051224e9b28edc8ee31efc15b87c905921dc426294c92ba11dc69b28eca8bf7204c3a388052b1e1d1c8359585263a4d72267c4cf07e623b22cecdc3126e138ca3b4493a9fa1d7c88f41958cae195432787bf098a167438482a91cf625bc4b88969190a37a445788930a2a14441bb95df03290dde24984850ee106560ca85fb121e244c439883b1f560ddc7e348938d261a5c8e6488d9cf625bc4778053098a2e3476b84ec8b3b1efc1a082b71126168c442859d11460dec44648938f7e0d0415b84c519aa25bc4b488ef190a22bc5c6883310ea224c1408fab02760644289459d8f7e0d0415b84c5110a20e442488a3114e21dc447882b115e320c4b782811f563e4c890859c910b2124426882b110a02dc169830b03f14ad625f878a8b3b0d043df87cf183a11a415b859d03220de47e3459d8bf6243c489884b10760ddc21f40bb817616742774f2f9d5207d44258f2f017613ba0fac70503ea2efa455c2c925690e0e1c188aaa2bf131c8af5271804e49c24b1c6bb12c545b673d916ca6971fac9a552f982024be20aac01b02a9463e3e0918e8b7f206c2df4fe789b6) (ReplayFast.packedGroup 6 0x4f740f6c1ed0c4e133c9c2859d0afe1f9caab8fe68c4f49245c187d90fba0b5ca6681fb16be53ba0f6d24905b6263416c94cd0cd241643ed8ce681d700941ab8a9515a22afc08b8b192b162c7c5828b1315f62c345028a4113822b840758aab249207b42fdc7ff12d6124e1778fcf26fa4e846b441ed86ae00945868abf15f62a5456881171632562c58f8ae1138229045028b13160a03ac9248aab15a207b42498587099e16743f382d705b22d443908205019a3f9c4fb459d86ce56b482c44cf8b3a0e644fb82ef01ea3f9a249cabf05860b149248aab140a2704568849329d233fc1b3905906ca1f74059844905b615f468291d7262e3f9a249c4c511d62fb464189171e9a1444906862f07e606ec77441ed898a1e8c47688a1123a0fc47a680df05e20bbc14c83990ffa28fca1c849509564b3c715862c81d7131415e87a31136133c4768bf1114224744208b7307ea3aa47a68f4901d603a45c7949d14361c1439c8bbf03da3f0a08bc357004a2b4455f8ae1098a2bec54a8b0d140a29044e087c90f7e3e8c2cd8c1d0bae17842f2896f056623bcadf801119fe0b1416182bd07aa2aac08b8b05220631dc1e893a725f6124a1e8c65b1fc5045e2cd8c1d12e624744b788ef12d20d1c3df8ea907ae3cb4417886111c22d04aba84b30c6a06ec0dc80bc81332aec5538ef52919009612d85d706ae009457b8acd15ba2aec5488117161602640188b111a96282c4be8c851efa037c17794ea8777194c8478833109221d41a18fab1bd9026654885d70c2a185c676827927fe2bdc51c89fd0c4e2c3c91b896f12e623bc642891d19fe3d347a4920d0c5a18bc04c84ad03763a4a08bc25b1e1e51f430a8617187a53aa012c0250f3a19343cb825b0bae0d5c32785fb15662a145588ab9022e2af41dd8ac30e6a1fbc36d961b158252b48da43bb84b6175c4ff8a9b0776161ca56880d22b5045e08b83d10f4d17ee012864f04b60d5c34785fb025a1edc75980311a96175c5658adb16122bd4505897d190a3df406f82ef29c51ede12d89fb0c9e175c4128913112632bc3db8885abba1ec23dbc64f195e20943cf864d20461edc57f8afd141624ac4bd47b7943e2ab418086db0f6e29922fdc25b0bae185430b85fb27fe096c30b86150c9a175c4428f5329a122163268929110a3cfc7a9c7a71fba1384a2c8a47072e566279fcf3f1546265cb064f3fac26287e32b86550c9e1e743cb83470b361f444b7897311de321448e8011184e33fc80c8f4d0c5a02648528ed69253193c5658b07146a26d457a892904f2239a2fdc64d133228645448a87151a569c7dd827912522a5c40685fa9253195c3ce8797068e166c3e8896f12e623bc642891d19fe3d34288920d01323f0a347c64f04b6175c49480311a961a3c7878913195e1b5c50f8f3e9127224c5714f3f8c9e32bc5ce86d7236e4f4a657cb071612548457a468f950e32bc34795a69253096c30a8617187a3d4c4944ce9a2ae0c048a449298c9e538a012c25b0bae0d5c0128af7159a2b7455d84c5125200c45888d4b0f86282c4be897b190a3df406f82ef2b0e2a9a494cacd15ee2aec12d85d715ba2a447d193ff161d009612d8357004a2acc5428ab1156e57344948abd13fe00c45618d4b0e6a0bb4177820b01be3df447d8c8516e625f462b869b284e2ae435a961a93ff096c30a86171f7a4912494cab315622adc9bf8f0f158252b44948031158627ac6a582ef01be3df447b8bed181645c446149298c2a185c494924487772adc697924e822f2a6c5598ab1156e28844d0937f04b6175c3b38f0f158252b46978a5309d62b0c4f58a03243a2ae436b9610804b0d5c1dd802504b633a40188d4b1e7e27ec09682ed05de089c00d81e303c233444f180cd022e1ecc9368824854f037c87b897c804b53445ce835704b60eec67489ff054e0094759c6db2c3500961ab825b07763cfc67489ff054e27ec01885d729c633c4a3580251f7e1bfc75986690cce263406189f29f7f40ac9fe4eb3a85656a2012c0252b2533c658b87c32796438c4bd49ff898a175c54c91fd0f863acca9442a79e7e33a412d85d7104a32bc153855527fa1ee436d89ff27a533a612d8ce9101a492430a8617101a33c48358fba99e349247df4ce984b6185c30a8f3f0bae33c46748a971f7a45fa674c25b0bae3cfc30a861719e233a454492ff072e3f3c9d08a71062e295c4cb926499d3096c30b86150bae33a47d18cb71f7b0e5c7e793a11f7331dc9324fa991ee23ce5f68c0b118623cca744fa38b3613143df8c1d12de25cc4778c85113e2474613801119fe40641da82c505863d24317882b03763e1e43080bc99d313143df899914322a347dd83470b3609e43e88ce912de25cc16282c3190a2474288920d1f8533c69e9909f29a22e743df94e719e2265ca7186b70e0245641a38d3112de25cc4ba957500560f6448e88451f5133c66788a5120e63072678c4c50f7e0af4678889d14b625a47dc4f3f84b6243c79f8f0f02593cfe0188d4b195e3cfc17782ed0dba1ed42aa91a71eb7076c1134f3f8bae0a9c75fc6dd18fd0a9e4e887bf054e224c2628cf1155e09f49004cf1857a572468a4caf95322a3454b859b2bed30f64948c1fa3be28fc1784929872e3b2a1ddc25b06ae2a1c1dd803112263c3c6a5892915961b6cb058a1f85da))) (q (q (ReplayFast.packedGroup 6 0x92496a866708a21bf243ac6150316113c3ae8bb3274e4ea42c28313088a1fe619986f88f6f0e4ca80468f8c9e131435b8d9507ea24644a0897d228e443c89488552022212233ac90b0d1e1eec45d859b0cea2c049a890c51b1e425233ad05b0cea5512347c90b16222b545068a491ee22c2458b859b06a21c0435b87d712de2f1c4778db72b8630ba168c2d1185d175615a906e8a070c4c22243838f5200941c184239032140c61f43838ece1ea401284230706175450c899915222a245438a8d151e2a5c54c921d0f76314c1b9844f106246640a786279cc60cda2eac38308461754569808301021ea40128875112517563fc84230c4e1eec1c187b7098a175457a9351269e3354696896f14ba23bc64280110a220f5436e84b90aaa0fc421645d58f7611fc04180810ece1ea401285d50d1e21d62c391091063113c3a4859d176601f22eac4c50f76166c66a896f12d223bc5ac8be90ba91ede21186270f760e0c3d480251592113c3a48bb30b3a01f48cc814f0b0e398c66a833712d20dcc646438388461d9c1c18621035606b417787b7150628644cc8a9115122a1c5468a8f152e348c54c47b788460e0c31081ab035a0bbc2eb95f30c4e1eec3db94c919aa25a45f48c8905de2a7a3dbc7bb0ece1edc262883110ea2bd2418c4c50f7620c433a8b8a8f6f0bbcaf5438388461d9c3d48025070628644cc8a9115122a1c5468a8f152e2a6490e87bb18a6248c1b987331ec639f42ce89108707108c3d4802507062b4c17b8aad112616742c38b690f6e2522449cafd1d7e57ba1c1c3830ff30c3475f8a5687070e0c21186270f7613143fc8af526a221d69a78cad19aa29744b7897311de321448e80110a2218b41ea86dd0aaa40d23fcc4c50f761d9c3d480250ff220c657b94cb19aa25bc4b488ef16b22fa461685d5971a314c1bf85d48ff31eec33a82f715461674347858716d240cc3dbc24b1eb20cf473e814d27991e463f987ef06e61c8e3998e7c8d1f33544b788ef19b23afc52d46758bc6166c26287bb19aa25bc4b4897311de32145ac8be9123a30545c6910f0c5a484431743838846189c3dd87a9004a2b145668ac91596193c1c1859d0cea25ec6058b4919aa1bfc2c38b6920664f54125838f223519d63dd8c5312460dcc3998f631cfa25322cec66723810e0e5628ac90bc61eec54e8383056a024c1be858712fa17ec5b48dc3113e1bfc81984c30b3a4f52313c30d1d7e299a211c7a9004a083c40989af1922185c7dd84eb084517ee3dd8fb11691094e22782530ef917562f1859b098a42544b7897311de321448e8ea90022309c80c8ee110621e42011d17f002a33b48148019002e32dc97f91571202008c01e8d228b3b01fc0a6857f0b0a11bc73185d5067605f474d84d188a2092c03c4383958a2b245698a9d15aa024c5f990948687551456d4251a72e2ab211bc67515a9026604c8a8503da096c3008f8d15762b044469410813302640f6c54f12cd02660f6823701323e345874099959a2c0412d860116221f0c56e84c50c0617fc6768a39137227f42eb92012406161c2d185a50dfe1c0438688491616207c9ea838b00f6571c04b908f013108de0f68f8d04b6180411b8ae515b6551440f95c729a108de12d8601060e08dc2eb8559098a0944326879f0c9e2c1c5848a35136a0d1c900920306f6282c2d185a50dfe25f44bd8c0b116210fc1928849046a21c444786fb070615d49328aa4860f1efc3e18b1c84a308dc262825b0c0217fc30185d704a20c1c1a18a0b12fa321487c849305323fdc178434384b6180458e8b09162e1adc5ab430799e20c1c08b8aad05ca2a92183cb1d16122abc1a38701057a41bc3e74251846e096c30085ff0c06175c40f95c727fa131408b9157155a480c37f8306846f3e3412d860115aa19d440f95c7298d07b612d86010bfe180c2eb899914322a445438fbb153209e43e1837b03da1e7c32b95a71eae228c54b8a931f0a0d1c90092030fea1c242d185a512f62124458888f201507b612d86011532180c2ff8fbb04f22a2454885d703da2a1c2628a19133254a44be8997046e293a0f6c25b0c022a641bd87c30c0617fc7dd8a910bae2a3c0f68a970b5e206c3f08cf70dfe35cc13a806302ee09443fc897f1bd21344159d4e11525094654c8c7b1f0908de3e18c85113e14448dd95c483db480c17286ff060e2a4a08bc7c3057a3ad2075c59b17da302c6518010804b009457d8357152a2afc5868ae115a203ac0399359022e193c50f8b052c362c6208bca9515c22c6c0399359161a2b4426287c306f6282c4bd897d190a14449ee8afb1efa037c4c0891d1e92260c42288ef0ab23e8c58c8117204e209c0f6865f22f507b6391868924d2502208bc3f311622b442628a05148227045828ea911860b14161882b1066212443a83431f560ca41288237076206dc7e140eb804a2bec1ab8a95157e2c345708ad101d619343278b05022e2c642cd8a1f1fba1e9c60e85d709c225bc159893711de07fc7bb8010822f1c640fe961b261a1a32075c02506ae2a5408b8b1901d6409c0f6896b0ff6196c38c84cf2b5107b60128357152a045c58c80eb0566586a075c025022e2c640758357152a1f7c2ce85fb004a0d5c0f68a948b3b00949ee44cf8ad62e0c3ec948881d7009408b8b1901d600941ab8a950bae) (ReplayFast.packedGroup 6 0xaee38d921e80471ea401282bb004622144a2894f11264ffc43a88a305a24bfa4a7c20f102626bc5ef92fe928b008c3d48025110a0aec6868ce6910b008c5728add05761ea40128945110a2b6caa2894f29a1328e477889f09da0b0415f90c2929f1ea401284992b6a3b5a442c0230f52009415d8945110a53424a2cf0f1a1a253c76e86671289253e6868f0f0cd23b824a2c94f09c627ea222cb09154a2c1c9a88e9314b90e0e160883280471ea401282bb088a1d9c78784990046224c1c188131922167426289af0bae185c5c2801522fe32dc8198d2f09d6328a24cc6690496366499e8749002e053419d954322e5008e15d84451e1e25143d480251c9a1e9493280231e2200c422287a9004a0aec4a28f0f1c9a1e9493280230ece3acc94a8f11029e0e8c00a910920960cdc24c8057055e1b743c74eb39e22175c0a787a5030603bc72481ad1fae0cfc8b98b89016611548cc85871d653c460a787a51b8e39942c247718fde1eec3b84eb3ac1213147598b7719fe00ec24888eb17da23bc641891712de4d749e495f50e82215447084b3224e2d843e88afc9deb0e3c07d82ee9c9b3f747264b77898a2dda759c4c519fe23ac4778be9190625bc3b8935d0f761f42077c0c301de02c2726c7a9004a0aec2228ed71e1e25140114d998e96092499e47718ee22ab2011c7670b3a20c448f807b00f2008a222c9450f52009415d8445112616749ff887511460b445c280151d65228e44980172722228a222c9450f52009415d84450f4a199c33489fb12162094a3f8237029e57545cc93d31b32166c26287a505b645d4059844919fe161447585d717d2320ca0d935c9b3353341028271233927ee1af89fb2ae64b24020807b00f200fc8e149fb970631b438f8e4c888b25143d48025057636641258ee1104a11140f395d504560a6414d8e08846f08dc56644458f52009415d89451b323b84412890b049607a40fd95d52a82062437f844508e22ecc39989fb0b0205348648e15067e1ec435a93d31dea38bc3eb859b15a93bd64b78969178e2fa44918b11177e2c22770c24b06be45f419d814716a20b5ca1995409b331ea401282bb1dba3b846cc82d69dd32dfc0314d99a2e60d6c2248d9928fe138c0a78ba90b0a43a4a7d4ee18f52009410294cd04e609c4a1983349ccb11248b94ba98e6211145d44d9988a213846cc8731088a11e46e18fd51cca18826ccc4e108a236649fc9491285646b276ec35f05ae0814139943325913b5e7ee859d1d6b0104aeb4db78c2e3d9a392c7251c1525164a287a9004a0aec4498db704563ad475bc65b03fe4a9275acc7709c616748b18eb385fe23f26dbc65b2bce440c6db4e93898a166c6974df580ba08045da4db78f4e3f748bd84e1007d25163d480250576343432d8885128a1b5c2138c3d0e222ff434481ff04020fa45fa917300c64f641d18e4900f2138c0638e9a928b0aec3d480251a1a22146db89449bdb196c38d8449292253ec6cc942b07c616140a794fe929b45cc8ba82d90402033403149458cb631dc2ce84c309c6458c92a894d128a252448f903301261b6c8da4db78cb607fc12593f10e3a365638d8188910b196c7ee859d110a1b5c88193ae910b20944424d0d8cb61c64686868d00661a22673c65b112636541ca92ff0c2a3964227875d10061c746734d959126062c45192fe9b1f265c52b4d2d8ae60ce2691c2b91dad2e1651f91df170a455a682c4e318ed33c63dd85e30b36131484a8d2d12de25a44b988ef190a2fa448e8b8d20323df4644920d1dc234f2673cbb3195f1bf49d392969117222c53f4771963a4d9c92c42bb85761dc4534831706890e1e1f983868ee30aec18689970ee1328e530820f102626bc5ef9148991b051c19e4c3f87aa30f636b83d097e3347c5274bdf8c2e2e3e1ca880692773e0c396c72d2559143e38384af0b3e421c3b64383841e204c4d787b72052185c40342bb87060aec2878a1913ba26645488a89150e2a3454795a715262a6435b84c51f0a178c6ca893b12323d24347493b87e60fd44cc8a19190a355c7be8c5701be082c5c782f11505143e49d850e97171adc2f1864f098a36541f983f5178e23bc6428d5703ea3cec79780bb1efa545c807884d16822d5e073883292773c4449d905a969306dc31949ff8e0a3cda49dcedd12761adc3278eb7098a0aec4768b491d82178c39a914b13fe24649e4868e9693309c4928bde93ff355c62b820b190a3df406f82f706160bc4535493b87060ff2495d049179d0aee15d87a9004a2034494d57b0ce9244e152876e91db00ec01b80391ad919d6ab887e085770e0c3d4802505762a445478a9715260b9454c889310ea22ec7dd42bb87060aec485867515c62c3c56989c5141229148b28b07162a2c749b384c50c9e1adc8a58d950d1e0fd41f98c851aae28dc62b80df171e082c178825085770e0c3d48025057621d4449917f11770e5445142bb87061ea401282bb10ea226e44d88a311ce224e449814f1701228e0a68dbd05a1226e1c99391072a0064af242bb87063adc3d4802520b60ff438082bb12de2d2481b859b21090b4603f861702163d9a15dc701178e193c6fa8c2f11de0b4456c8b6113ea28c4262889f2b020aec49d85a519fd0b463808bc7179e29c42cd88ef178e131416884ee8217114408548938ebe)) (q (ReplayFast.packedGroup 6 0xace4b78b4a81b7008c04c85fd04b6136c904864124fa036c3d383cd18ee1e9c4fb8f1128fd036e01180990bfa096c320944b1f06136c7df82f704a1026601187a901b60262089cfe314c9036e011854f1086036c08982b30046402c15d83fb0ae2417c39845718b5a1124a82919921920e8c5d9829528fe199c37e43fb85760fec334866728fe053c78885ff0c0643e4864829513f6559215dc65b05760fec38e8b6f03120924375950507450fee91a943307f639441d18b6f09c61344a8242b38226036c011857121860cfc1af917306b616b49e982510892466439686ff05662c4458b8b091502193c45587331cfa167448f42b384a21eec1be82b30f9e175c4b491eb17d251fc39187f08e5b11248cc921f071651fa2b8c57101b5191e35f8d0a8ae30aec5fa411381b6008c2a7913b0c8e259c3968f67096e008c2ff92650b3a113c3d284e31fce4e9ca7f824b218a0b5c19d82d903b615c417881130c851cb6011854f0f6a259c89d82ed05de430c8b9835b0b5a12ec8eb91a705b6044c84085ff1c4a43e21fdd23528660e8c5b7860325a10ace1be908681b7008c06d83fb1256402c128936926c60dcc39682b305ee3e12396d3ed0e024f6a1fdc0db00460e3c1c6872d134624ac87c85ff071e0e3487c837307f524ae0f680228e5b008c06d838d071e0dcc4cb8bb9103643e42ff83fb9f7e113c3d293a717663cfc39986ff07f60acc5888b1716122a644958a8085671eec3f8897b12fe302c6f48e2f06a20aca1fdcb0f160e2c5454b892b14fd036e1fd89450e5a008c729936318e2175c06d4c7184a24f4c1be93eb27da1c04172908706a22a4206dc249066a3d8c12480db16de015c6388b5f1919036e7b18dc300f6036c3348e751cf9394e805802287f7251439680232016094411593d326c60df415890e921f217fc7b183fb1c2a092c33480db03cd0fee25b85ff0f7651fc10383fb0cce370c7298fc70b0e2dbc399824304ee1fc437f8c80928b1cb401189451c4b01fc04182490b3a0cf40a79458991b27dc03d49a38a9e206c2d787e506c64ab425d9042928b2514805864721f217fc7b1810505dd25165dc881b05da089c71289a303c6051c770936a8e5b008c36d872d128a01fc6464f21896e190a323c6030c8d25164cb80230e5a196c15d90e9128a1e9c2718fbd2a22268c06d814720c64fc2674c65d0cbe01f24a2d0e9128a33a2646c0830cb6092487b829b191a31ac7904c8d991a3852790cf2107c201ea87bc2490cb63822646c0db27291cb62d7872c928b17fc22789450b6240445b740db92ca323406d50e98c0619d2862d173065e015c2388580a1870cd4a6682d6a13f0cfc843c7bb0fe62fcc717507784923822837ccdf0679417e1399174a09f09b419d48f58f7623d2824c2af04c609b419a50338dae207ca98502b955e2a6417d8a66a04f1c4432d8bfc832b0bfc8c24099832a0262808c65b0486418c37d500b903624a2396c81b0e5a1f92804ccf70d0e11c40314ff7aa722a7a1a1c34315b93f8e52f8a6105ca29724a2cdc316d2196ca7f89450b013f5e5b792d09f8f11446e18b6f00ae50ea7dfc59d13ee51fc0a78f630b0a113c7b34fbd89c24e9c01f949499ef1a2c139868684a32abc1288aa68ceb042c0a68f631b7a01e2085c07f0102042a323c14d071e0bbc19e904b1ec603d45b784d12951190640d85af19ee19d41b192ad08ea2e9c32386412a0a154c0e240238046136c081861104b614f4a178527080247944068fbd1126477a7dec08111753ec604082d09f1b2c5c3808b089f072a4454c8a97242e2a3a7bbc05f00ba1cc2759c29b0df93996021803f0a59366607c8d991e39339e2cd95490376547a081c1030dba358401147958f2a1e2c14882ae93f7399437c45d3a26a2a0a081ceb32772174c6738eb3004627ec12d86130bae136ca6e94e71eee57343e1837b29c637dc1f8853d0a52040c930801b131911ce21a843308e613027bbca79062e297a759c5d327fa008c2a085d313f6096c2eb89970f6a539c76e897d1aae2f1ca7584db13ee3aca109d05f04262b2a759c4db29c625443278eb29e5f05ec7e44edda91e3a1c50387f69d670fc429480f3007e359c4bc467b85e2291c17745d3804619ec75985d29cc729b4662c31714a503760be80dc97530bdcb0a49fb8046136c66289f718ee1e9c2ce89fb28fe54b40a78f111836184c7b38015219209248ce917306b611245d486f8998b339c7318cc5046d398e67380231dba1f24485859b1e5e199c334947f2a5a053c60d8f6726c63ddc6e38e6316d13dde0a78c1b0bae184c79d8015067e54f27b3c38d071e43e27a9c27104113cfe125936b1aa61bdc176844f053a1d9279dc7c90f76364ca0d4f2f8ba6008a770c27506e13b760118ef30ba624a4759814f1c9a306c19d952b1b8d3ace33486671bdb010447e807d007e01ec03c82f127c1331649480231bda136c2e986670cd214f4662814f1c9a46746e383370492184c1d14e4d8fba4ab422491989bdb174c2ce86691d6a26fc0a780ff071e306c6ccca4705e1339ea25802298c30c448f14bdf9a5a50ea5c3c23712162c045858b11161e532c3808cff18c20c8a4d7c7bb0b36178c3f98b8719fd253e22793a70b0522164778cd885770aec4424945828e418a442c65b0e3611246f693a729f5) (ReplayFast.packedGroup 6 0x3322507c3c9141d1196232845f0c59460e8c18b0ea35b1b7c8d3c04508614676331866500f5463645d911ea30b3eec18a9148a3072c2c5488abb23622c02891c8932245244644988a31222112e17e8b8483cb3d3c26a8083089e112c03e86f9019635340f251719b8615f42bf844902823914a31516387322c8268dc7111a361a2267bc65b19ed22ce3ae844f176622ca806c4d5201944d61818aa6a2470c0c5c24fdb8b6a1c847ed511b85ea082c62d510f81e20bba886c6f904c61e3a884c7fb0ffe16d426a87a7268e2e2438f86f9231a160a874cc1700c61f9c1388688974333ac5d09288848b005c1229391066943763ab880301aa16d4414467f8cc6199403c40338cfe00ca6fec8111bf94316407953aa10720a440250518c2a185c62440d5930e0352821d12f06b6099419d48b58ec222d277bc8131ded359e3a68baa97530e5ca27447395222a3c35b904285a3414423940d59b6a203440a8813175225b426a926513ee0b442a487b52106185430b87ff0ff605e4a2690c501aa0f7c019807b1fba193437394db0b0e4e0c77983d50d6a410c01986ff210a25bc5e38d672769035628380d5014a0bba862d0c307be10a403d80c50249430e26a85010a0e16cc4c980c50cce40c266fccdf05e9420e08d92db0f4e20fc0f190dca0872a14ad393f5151d0b461708391112627dc0c582d09f63185430b80189753410c6da880d09aa224c4fb8fb1210622cc5d48b84916713544595083870a274a840cbc7185d22ce30a875d089e22cc2c286672add36de7d8889309aa24447dd86670c2a1d7445941c7802a00640164179838e05d40bc85049833465c5514911912636dc4888fbb029e3062168c2d11709419e3628d30a0bf1adc69850578cb6490a821d0430236372a821d04329a60e162a684d52306034493a854d070a00cc3da50439b6a205440984d5101a175c3fd90430cb6264c7f2504393a213548a290431f4a1524a0a905714a20bfc5265057860206ec5538aa50c9e1adc84e896f12e62f1c48e866f263618ba821d4432bfd402e4bc831d00f53f8e8418a5e9f93415ca0f4bd58db62f5260cc61518313f1e3ac95949f7f4bc44c64fbd89c211448f64f638eb61bf2225c5850afa05cc22548fd81b615dc47e8617072a386247ec0db0daa23f24d1ca3f0086439a47ec57711fa185406d89a31ec6224c00a49a38cca005c9c8876313453d8e2bb88fd0c2a036c44980190cc234b25a2c76300f60ffc4ed48fd8aee036c7b38fbd1ec623f45a24f3faa96071a5a2c0db0d9a198479f8fbd01b615dc7b38b450eae31225a2c57701b61d849d3807d168a32748d64fbd81b615dc7b384e3029e50827b3c39324753d8e7b180171cea036a7b1c57701b619846968f63175a48ec00c4f638ec210243554f3f8aee3996acb80da8aef036c33085769b271eec6c987ee9997533419d48fd9cea005a2bbc19d01b615dc36888fd1cca332c7b380169ccb036c2bb86d11cca1e9a76bc37d155927ce54f8ff70a2123f625184a70d5515de0ce80db1e7e23f49aa85771dad23f647e8fdd033a1e9c27084db201627ca47ecf3f033a036c3d3857711fa3b5e7b18017048a0cf44a4c6d5175923f63d384e309c23cfc06d93a11cca49544d5894900f2008435a86cd0e6623f476b83a29ecf05347b1c1ad1b791ebe14982970d5918de31b86390f5d3cfe0ce80db1cba1e9c0418081274e15dc11091c49cc32c5c5408e051611394e40f86d122192e5e12187170ded067606d86d51b4606724fdca8f154a0bec52e49018822190a47ec4e109c601e447e890127421c0486d82ab1f76366c19f90c2833b036c330819c8847017c730419d9ca627ec21180db033a0dcc24c8745049639c473a86f7028e3d6437f833b0f4e0cfc26d936326d2421c5cb85e320cd3c4617b8a969ca727ec0ce80db0da2394c9d382529ceb113c3ac8bb2893b128424e8cfa847f08fc19d49fb81b61b544fd95f89ca7036c7298bac9ccb13842718d2c9ca7042c712cfdd00f12eb62b88a47175a1ab25efd5651d3527ee06d8661033a036c4fd935524d651a412587e70676051c5a849fb9fba1e9c27093a1007e010403c91c2833b06742118f6301b61b4433089fb0e9e1aac2048bde9a6b4d9c57e8ae3155a34d428849fb81b61b444fd8745134527ee21180db0da227ea696c04100861ac2638c3c9008527ee7b1867513f61d147228c491356051c9d08bf8968b10245a249458032005c732419d81b625140ce86630cca01f40a78f6316d2412c5c144459596111457a419d928a067406d8c711cae24ac2814c71928a036c5b487591b862f7e73e807c928b036c3308945033a036c5ef85030daa27ee7b18675222e006400b804313f52f7e4a28f6301b619d46e186d513f6010c73e875b002d27ee98a8df093471ab410f81e122361aba4a2c0db0cc21cb6396892b8b724ab45c185bb16a2090c5ef472da68e1c7c22494410fcd190639087e68ae31ac48a986aa894b1d6465c419d81b61b340ce95f887f70ffc1f08978879b128424e86aa84b71ab425286b0833b036c36686591a1a24a438c8f73033a1f744b28d2d0df5067638c8fc90d0e0fa495640db81b6008c300825b033a205440187330c82153c3d786db0dba1d7415dc39507264e445c2801911ce0054676917f230a008432787011155)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431426a891111a5091630b861501aa00b412292850ad654dc168424581aa185c30a82d1048a0354ab58309a0d64eb2122c0d50c2e185412282d1a35625aa122c02d218a09141b58617124e0b441848e4500c64f5411e947904ee196c1034315828a3f02184c24509aa1424a2980c908a23232168c4d50f0a0ab49ea838b00c601ec0648508848b185c30a80d5005a448c46941e5aa4a07946758a8e83cb33acabe41518da60fba0a5c223196903f61cb82ee81df0e5ca37402d805a18045fb854301de029c42f40ef805a18045fb8f051bfa13542d58b4f1b8603bc06a80fd07aa052c03c84d513ed052e51f80170086439c18a40fd878e00b2077c07f0ebe3cbc03d8669221100b626a824507d60f9c0168309082a054406585790ada046c36386e103ca02040a5857f01de02c427d80fd008a0b420f2c0151cbe1d740f292848dc309141f3802d02a20c242bc900c8d8f25e43984579803613542da94770d8d0546122802d061215e41ef83e702a221e420a83eb07aa035426a9405163e447c65994808af30f7c1f3815110f20fac26a807f11261d7c03d92250e6209d41398e1b05ba13fc2bf4309805a09141f380d509aa184430a86170612032c00a875f0d8e420c370929118be02c42bc814500c63a0c4bcc27504e635c2370d2850ad636dc74146c7819616d48709059252207245be8b508613185c30a802d048a0f9c1ef83eb07aa03541848b1f02a21b1ca45896a8d8f09141ef83e7005a054430b861507d61d7c03d92250e6209cc8b7415189aa16d487089f7225500b64d58151005a035426a86c712f224ba363c0d5135605447de456d91261b8220ac4d521ba38643308757169e4e6c20a444b8d8e29ea20aca47175a105435941518c2a00b430b801501aa26ac8c2824507aa0fac30a802d0c2e005444989ab01aa15b42258b1f02a2451462e89fb0e024eea2b6c0d5048a0fac4d58615005a185c00a875f11260f9c1ea80cf2522018c2b6856b13265224330805704e6292c0a880f1164526ae06a802d0b6a4a44746941292072c1c7d38a7e90f31354459919c82a32c4c5828b190e02240a016c15101aa09141f5802d13560f7c1ea84d513ee0c5658f887882a309141ef84d5280a135401685b50afe09141f383df01aa0544067831498bb1eac4ab8c4113f64a247db415180c63f6c0a849ab87be135486e8e190cc21d5c5a7939b175a10546f8402d805a035412283df09aa323485c402d848a0f7c18486150c2213542a589ab05a227dc01649ab848a03541f583df06121b7a481cb13152a2afc5828b19161a4e7c8ec431593ee4afa184c6170c2a19843ab8df120a226ac20a8cc8848b035426a830919d24a142d985b521ba0c544818245003a032c283853118ba046c67b8db71e8a1d740f24f458982103c8d64db780ae49ca62ec4d5112622cc74d4245861213541228531202a517a122c31512060c2467490dd0b664a1406a84d5048a046c8ce84c118ba46943d34c5d99ee46b2451cb0718ba2c3a122c5b50b66035444988b3114622ec861824519da0064473911f22fe13f43278021267235de0f4912e936735dc62d4315a3020c2467484d5062a40c44bcc75d002a052c2c286ed1fb91b8645988bb00290c561848ce921ba4a147a28315023633dc67484d506123d1418a919d01aa437481885b50b0e36dc8c087330dc20fc44bc94048dc32c7c4d987ab160a2c6458694230c9e1b824d9c95712ba302c5b991830d32193c5818ab913662c1a8c0c0d519d216d4184892e9b6f447c00b917f248a0064a0388e6862b03541848ce9206216d445988a3117645246db8315223d3d161848ce9206243742da85b3250a035426a854b0a0e430c08d9057233a13048c091a31e894676040844f23d9460658f811b09824604216811507e2103c8d2801f08a213e4113826905e61ccc9c687ab12ae25746058b732306473ca1e50c39166228c45d91c0a06316d4806c0d51f7b1d7c4974f45823613542a58507085a10dc06281151f7a149c2074ce9861213545a78dc30afe33a49978da5063a3cbc7a2940524a13d1606a814d233a447a797c07f11260542674cce90613185430b8309206216cc2b584c11e8a3cbc48190c31f6228fc00b80150086439c80650c3920615ac7a286150c221d7c4c98661234a40327a2d2850b6e196caaf90631e8a1d7cafd4f2fa062430c06a8f2f217246149e250b98c2e185485c50c38b6613542a58507018a46c43af89930cd2430a8c2c82920d5442602f805d134e1cc42289482a17346144b5503189aa31dc308844b0612135485c9453141e46bc280854b201b03548d6489ba6922a52225c4d517290c2679786170c2a18442eb80d511262e14451896b1f6228fc8bf801525fe010c01090e719da2cbc4aa8c830612161c2db92850b6615ac81890110a96226c8a48def0f323452184c89311462e1426a844b1b6e4cbc18491488897224c2254f2f8c22035426a85b5283e42ec2a5900d28a611245ca8f2f1b4a2d448704f2fa212196c79795b6a213283c8d791aca01b44244944ce989aa55a4806424587d64a142d9820106b646dc8e18ce9225e091400c84fd206145a60ff9168a3870e4c11d51c1803240c2674c4d519d21e9a8dbc395029a412a8d8c6170c2a3ec400b9030a33b45241848b84a1070e5c8414cc9a33a) (q (ReplayFast.packedGroup 6 0x200c624844f1cea5674657468b87324c7430ac0151d6918461cc94728bcb33b418d839928e6297a2f0c7a70d1607fc9d345798cca2632267cc0d19d50fd61fa84ce8adb4084613876f0eda42945e04521872a202a27dc39927164c749d844cf8bc23fca249c8c31955112e01d80371a3a27b2210c4211626112c581442193ae40e453e40fd808600b407e80db0daa047207ec043019e03f49ee44158cb248ca07ec04301f90fbe3738fee878f196c8c4431d99d64c3a0a8c5e52159052e3308cb481fb1d7cad98b2881ab46bc99440cf8ebe56ca021c02d0c2a185c0678fb1147e005400b804301aa439c06d40d58c2e18540678cb70c224bfc01690290bae25ac06a8ced01fa45fc1818b85248a287c1878fa281fb033c4b586150c2e03f48ef8a3f061e3eec92487ff05e903f630a8617286d035606786150c2e005c7d880151345033e06780d5005a036c330875f04461b5435640d58c2253440a8802d0bae184430a861704f2224c06780db0cc203f47658d25101a052c06a802d01b62e742cd8c1d12de25cc4778c85123a004431683d5095609167fa926e83b300dc69e40d5956e27945108abd156652b40ec83f11fe623dc6428bed1816246498180d483b31b542b84151819e00b406d80fd1a4a20349e9414b819e00b406d92e5005a531a07ec02d01b6198430b86151291033e0168611029607644498025019e2b74896896f186e1eac3608a70819f00b4308814b03b2175c4498025063a091417082792a1e033c07e87ab0d820c3c53a8a7f143e054207ec02d0bae1844449814b004a0764122831d12aa320c7a680df01f9033e06787ab0d8229b2067cab7295a0c6c51089e512ae25544af80cf17da320c48e83f519fe3d3490683c6863b00b4308889306120092122d3ab2546516c89a8245063a1eac3608693061e054218ec95718160c72122c0cf1fe61eac47b86c10606302c1228a7e863b0c0c556824584fa307206acc27156e2af456094ad1e920044906862d08ca3cdc06a8709260107660ec802d0c22052c122865b07de0e5c4498025063a0c3c2498a88863b00b4308814b063a091432d8b1f112600943d5895519060fbc1cb85d723510fbe016861111262ca4012424582960fbc122802d11261844746802480671c647b980330d190fbe0168611112600943af86170c2a0c0ca3689f7256e15d437e43c79f3234f218ec8930c2200b40a5802527560e5c18e865b0926058a18ec02d2756058c122d06b099e0e5c3af95a905da3f742ce821d2255052e3308245063a052c9ee431d878e0fc40ec86610ebe224c30885d7005a0c7406787ab0d6a0c0c3568223164d0f1e330875f1cd50c760168309863229ba122c661005a184444986170c2a175c12288291a4a0a645d6923521ce1ad437f83f106121eac5708ad1157e2c642628511068e38c4980430992ae033c6058ad305a342745584245848a4b949ee42ad8362047a122c6610ebe09143d586b50d5a0c0c111821f28d909161228955190600b430885d7055a0e5c14c90e707e20c0c4f942ad8c2234941568303285a2a7a156c955190619843af85d71fe60fc48738fd1052649b437b805d0e321f6c8eb8520848b00b4567802d05a21eac15683f104890b463648a6e855b19843af8fd1275509162eb8955190600b43088ac50a2e037c5d4802d2755054653a8a7f1f4629b206ac59b1e9248348c540cf92ae25546058c831fe644b203dcb53096101665648cff15b100b601680590c02205ca3a4059848a4a1401687470b6e39147a79335019e249c26a805900f601e4a3180cb016206a4405407b805a1d1c06a8151048a4a142db8e4505a201ec9f94059848a4a1401687470b6e39147a7933500f6033c06a82ad00b201e418e880b033e0e648f7830928250c768b1880a8613152c062811e80b30354016815100f609143a392850b6e391402c82d18972113c88642ad805a1d1c06a88b32136202a122c4d5019e00b43a3917100f62d3c122932f2292035418d911e848b13545a780d500f6033c016874722e2016203dc0cf01aa00b40a889270e8e431426a807f112656cc12285b7250a39141e393352a6e08f415693d50cb615cc3c7807b05a24ecc06580b124f60422168c5310a4a149c2089220848b033c0168747112601fc49384d51b8615fc9c292510a0a0c240a28c8c823b01fc0418e190cc22eb2067c6170c2a035426a80cf048a25ac8ef8017038e0c6c8a480d10a9605e408e4245805a0b4406780d5005a0544493874709aa09141f780d31b4a14142108793051e2012122c4d5019e4cbc06a8611005a054449387470ffe27dc12283eb07be01ec065850506120514058849318bd0c267228063055a39e2122c4d513ee224c3088509063a402ca298b45141d033e0168245019e0b46942856b2a6d091606a86170c2a0b42067c02d01aa05444938747048a0fbc06780d5048a0c221f7ce4500c60ab43c643c79c8a525a18ac785051a1bda122c0d51d3a185c016824507be10540e490c5078e0dac1f784d509f60c5464644fb805a185c12283df082a43141e3836b07d60f54493874709aa391403193d51cf208f4a3c807b0a0a09dc3268661014a07a407e95ff1fc61ae48d04415a522033ca9f807a87df249c3c282ad27aa018c03d80cf03920c521e3c24507be185c30a80d5005a) (ReplayFast.packedGroup 6 0x4c42f2c0250c02033c26d8879020200f2098c0250c022ca4067881110fe1e4c45a85e50d7a04c43cf8c1f264a0e6439982ed04161a6c5f38b2e82631af445d844b004a180406786250fd6156418d831902624bfc3088a5682631af41a387bf0f56255c4aa8c0b1906330450a8c0b1cf62fb43df84c5184e04c439648bb804a1804067802d20520e6418d947314a917960128601019e1a4c2f248b38cb622ca45ac0250c02204443f80cf0d26046c5878ae322fe2cbc992895d12aa2dcc64188bb004a4c94399802d10222b4c35e8a09148a1a6c45a821114fd22ee326864f160e4ae44599068916b009499287330732060c26286250fd615645e9869b237e082c7a680df05e922ce63b84e109c656843444793819e0b8418d87928d2738641cb869290ff009430088930dc121e601288758a6e310a140c6250fd62f241818a9f15362a9c4f0899d143a2a747fb87bf068e1af4597895712ba25546058b731906427473d872d0ec6330437f870119a62a9432d81310f3e0b141618bd3105610f41f9868707aa2262098c90d111e21c445888c30caa195c41582811f563e4c0989428908f224c45d9436906306140ad887e8ff312ac6d547c78722201a3dbc081004a180432c88b50f4e3f749d381ff093a071a3c9d24514a6184454d477d870e0f723b1c7072161185e8228daa8c2b009430090a7053a201a27cd40d1c7913de3b18802842f0d1c54240fd8c2e3022021c75527ad0096016804301fa009406d8757042e3c1c27c869309ed13e6016840301b513de0128217005a036c36687571e0e198435680fd044a076c65d84130f69085e016802511fa03f402180db042e359c10c80db099f37cc4e942198cc238643498399089e395c8298fc681ab035455c4217805a009406d80431a2503567028a6c804b086401280d5089e085a06ac0d5004a03f488f93dd0732446210cc0d501fa010c10c84cf0efa4632267c21901aa009407e802d231a1d742278c1b031621d45d98147029e0ccc27c89368433035407e80430431035601284db00860354267861524ce384427b892e8e4f1c9c3c74615899e035402186150efb1d74213892e8d8f196436586aa8c2b133c06a8025005a1d742278c1b031621d45d98147029e0ccc03e84f99c8a2d7a267c0d5004a010c22786c7042f10045f140f78c9e4c3a06ac0250086136c07e803d01ee0e6406a40f7804a010c07e84db007a4464021802501fa136c01e80d59cee03dc850403d802a2512012c02d007a035401287570cc2085c227959d0dfa370420186b2842f00f4021802d01aa009407e869327b9035601e80fd0086035410b875d0316200c41484f70f4a133c74644f7889e1d74016919d169e161418981451c8a28ba267c44f0eba020437e84f70efa3534271940f038d085e02180fd099e035401e821709f24e2c1cc86148e5b39ec9de916c899f133c32d803d00861cb408d8b210606440ca36472d807a0354267865b01fa010c3ab880310521b2c68d44cf808603f45948693005a035401e821709f24e2c1cc917f2052005465b8ced11ce166c267922c8a430af481d43ef83c2089206ac03d01aa010c07e8e8d0eba113c40180810a421e941f78b4f0b0a1be43ee93851a9a0b72290c44f0eba0204ace86fd1fba2e0c6a681c79c364dda06ac043007a03f459486930236148406a865b0e321a1c1f48c990ffa1a4c32d811b1ee61c643438fdd07c2559c17640d5807a2ca429080d50ffa49249f740d58086373407e8b290d262c7c3d5895d16e600f4290811b100e1e4c2ce840f01aa071c3db872d08921b8c71289f70ade4384a97472d8e5a16142c084e328d201e20e3c73324fd035607e8043005a477c00a80172966071c06a91ec8f27010c40380fd0d2633b42ce87930f6f1e9433486ed07de51dca5e8b828f271e4c22486e329aa1e9c2b790e08f271cb42c2858128d24b32396c14128ba2d4437d4521808603f4349811b1b9a00b440584f927160e6420780150e5a14840e380d48e5b47b43d286fd04d24932349ce190eae19841cc8c488a43196c789403d81fa010c016803d043246343ae844f17664e9c9d485850626051c0a780630e5a24da10cc6c7223e042c1ca82190a4100f607e8043007a1b84349472d8cce2dfa370c2e10722062c33a8b848d2700f402186930eba113c4978bb3274e16140a788308d271a4c1ca87928d2700f402182179016211c403403d81fa010c10b86c7007a4bfc1ca86928d8f1d7437088028d27062c40592ff021608660a68dbd0e5a01e43778c6a842f0b841c8818b25924d1c5c28b83089205342c0403d80861edc01e893b0cb61ff4396403d8f6e1d7439986c7008637343e480fd0d260c7c3f58559163e1eac225895712ba25545b98c83042e0e5401e8cec842f010c3e480fd0d260c7c3f58559100e21e401e810b029a36f403c84e30ff100f61c38bed184e131465b9157002a006400b88e707ea054401e864f1436086410b8b410f8e436243ccced021605346de92cd00f21fe6a858e4d2ae51ede021852110061e4c370c44f17664e9c370479381fa50da370d3a92a161f6412186f88d8f03f4021802d0d8e1d743db9029021605346de892900f22da47268dc712551b1e02180fd005a148440588032052113c5d993a7275216143ec87f88d2738643ab8661072a))) (q (q (ReplayFast.packedGroup 6 0x147c4c784090cfe31e44f140418d5a1aac11083c90081278e28f8a2319ca394c4f149f384ce0b5a4f1c9b713b6162c44549db94ea275e18b8a5a936f29644d5c31714e5268e56c8ae30b162b5a204c4cf0262147c4c786d10f6a14cc51181050cf60bc43a78221008210244ed451f9be6394c2678ce510fe23f477b86d10f6a04c44d180310a3e184c7b482f09347394c2c384cf19ca21fc47e95b11fce15fa052c98d014a3efa018c0311a960bb4177822126fa00744f1427d84fa2ab24cfcbe91961264e0dd862f122a2fa44c98ae519122a7a4c9c1bb021a18bc48a8be9122e302c48c88ef088a34bc4f0899d143a2a745578aad185a3aa483290ef18a525e60b98cca92d72b642628ac89293178c6298bd11fe525162f68ff292773dc401285e4926f1bfc717492b86760cd40d290c88bcb24ac2f28ac487833b9c8118a0684470df45504131826207fc7a041318cb21b44098801d22a204c41e086d1044524ae2f28d888fa7295c68f8ad887830f0461e41318da204c43d842238cb2424436341318cb21b446fa813118d2382c0314131a38e207c40c86d10cb234b45b187a709c6172c495881324aa02bc05484c307e21f4c49b86a91be607240c0835d10fe3a1432c8cb90446582449d8b1d15fe2abc572813114cd24ee69a91b514051f4e1f8881f10321b4432c8d2d16c61e9c271887f1256204c7429255015a02a4261807f132e24ec11287b505de104c16c837308820cfc37f93b90fe625f44bd8c85181614443e98ae2927719643688bdc926f1ab412d8751002924ae36886591a5a196426f87a69253492c58e91650fdd249e825919b066d244655185dd1541243655e8ab912a22aea473d5650745234e3f187e50e42379a45dc70323a522d640d8bb884af1f943908ddc845b080403141cf977e1dbc0e78257045a4c1a459caf915ee2b9c81e8d7f15fd224e5658ae90b122bd243fce3315e22bf42c48ad290f3181496e48758fc61f841b08ddc8e1f423c387479380ae4b12043c087162a162c3de866b099a176431287930036007c334887520c23bac068854d067e0b6c3e8956712d20bb445e88250abe1ff421c899e90eb19a42868559011d1e4e3358793010e2c542c587bd05c2043426685d9137a28044c680b301a2030c5678eb519fe0ecc47588bd0abe158c67f88f1108223ac6418b771e9a3e4c244818d01da21ac4628f7f295e10ea043c5d90a1a156433585550f66203458b87c1010e25f44778df324ca20dc5678dd30b1233fc423c0b3131920de83080d10fba41643dbc3e70a15021e3f98a0b0fde0dcc55e87331cfa4b241af80868f271ad463f472d99c213c2370cdc11d651a6e0d586148d2720ec46a84c51e9a144469e800907f110c61ff83e108611a2e0318c171c1518fe56891610bca13ba310cad315c62bc42c48c9e8c3b1ae46758be718b5185630e80250c41180623d85cc80e7009403945e18bca178427745e5898e131456b45e19c66162457844fb86862b92220c6590d9e1a1a1abc05f1b710496069854d2506049210cc81b0fc61f840e3c5c320b1065e16c917501a609cc03141318c4a14345798e850b1634ba07eca0317e6526201ec4cd217d00b632d90630d1a08040ff925708de018a012c02d004a39940128601005a00f44e08a0515a203f43ae844f09f6429c4058abf08822c6440183730f7e205c2f08b1315c20d1c39684c512de25a45e388af02622c3408d8357152a071c5829595163e193c3809575185e1e94337889f03a652842c283d7058a2dbc0938837049e0ca444a9204826300f407e84fb004a1d7485386010106200c40580810736205c33082192b3a29f45b7830b0f6e2a5207ec03d01fa00943008803100e1d7c88f839927b903f601e8025102203f455f8b19005a205c5688601026253f434980cf0bca1ccc08d911f06ae060c54a8197257222ca0cbcae1161a0d1c3df8b13148227045828b1f0c9e1c04aba93a30f9e21045b9896f185e1a64adf81d3032d1846b0182d6826300f49ee40fd807a224c8c6403d804a18040988c23026200f430a80250c0241ac07e88030e8e184230ac0250c022fec59842818e2e26dc3c6403d826200f414044f984021a2201ec0250c02136c71e84f9007a06a443a42818c2a18fc012860119ea046c0168559050241ac07e8807002e1a2a31fc615004a180444986e1108d185601286012492185440391ab004a16bc85395af271d04c601288170262062e18c8a7a826304c422784fb03161786012860109b618fa0c5c1310bc21a6c0c58b2f12ae302c396d09d183a1bfc2c38e590f4a2d3a0c5c69b0d7a04c427d80250c02205c40885e10316046c3d58957188251c427d8025010218043ae8441089e204440b81c723d2565455c8bbf0f4a07a487885848d3704c427d80250c02205c40885e10316046c3ae8441089e2aec56e87bf0d360adc54881c72b2a2c043d28e2b1bdd1a6e0168acd098a04c427d8abb0f7e0094300811b0eba110440888172a4a071caca8b1f0f561934855418b810613ec04080250c021d740c5839b256208622f0c02510224fea0e3c4fb004a1d7422780810cb631dc72c959d0bc2138c3428b6f038d13ee227875d004a18045d993a71fae161499a956e8263009440b86011652033c09884fb0c220c6ca398a608c230064af441319652) (ReplayFast.packedGroup 6 0x541128e5c9a3709cc1024c498cc21d5c62490e69993198423892411991344e139873099ef2c2457a85dd15d133b63ac875b002933a62718ce589c237b2670caa10b122a8a665c4050a5923e60d688f898bf133462f4cc98dc61aaa65cc1410b051d463a8874f002932de2018e6a97bb19845ee4cb5804a2b5a657c6611cdd32ae57a86c514e9326657486c514e5323658386c514fd321e5768adf1526298457c8b150bb206ec2c587bd1b0d264e57a8b071dbe264a638cacb0d862b3a637cab3057a2a7a635c5431f2931a68468bd121e9317e2f68c872119317623b817f0ba131266e086fc988722f44b44c3b804a30ec37b86f5249a01849204c3b804a1c6c38e9241249a1bf2612c61b0c320052611d2852afd0a263f782890fe5307e612801497f7196c38c87e10d0e11dc64c4be795522a9435b8aa692ef201458d45c58fca1714721491fa76e2014253880682af055c0e4c1c903011fde04183a28aef1fdc2bb87f2903331bc277419786be065c40c82d9015231da40cc19700f20d7c40c80cb05b115a622986f8832f01e41af81970ad2206616b82d901ae332a00cc735003115de3e0873515d915a62b4871918d9065e2b4819718d915a6923880d00f20d7c2b491330aee090c6f34577a26256322b4c5b50aed01e61af906105ae0b6447e80cd01862f9c132806300f21f8c23d87e480f30d7c16c80c305ae418447e80cd17ce07746f6826500c6206c4068c1f123e01e47428b51088e199c37a87330ad21fbc3fb87c1044515a64be88ef06be0b64066906111fa030c5f382d703ba09944068c1f00fa01fc5a88ded0cce018c63684770102206422386f50eca15a43d686870b0e206c03c85e51d0a247c0598bfa8ad325dca66407d82a655941d1833680f30b64061906111fa1504611807d00f2187c2b44c2389ba35a25f3c35f17cd247e406881b06be0b6406180cd20c223f416b8b5118da44cc2e6847703ba533448f865d0db61a1a60fc35f05b2030c066906111fa0b5c60f89972999307e1af917d06760e3c0a94bfb98121f045fd4c09958e33fc56b4bfb92f623041af82d70ac6049c6654be7a56645f20cbc35f0e3e065a5f1cbe9117a42da5d4c7011c3d24d61198541126a03e420f852a970b17745054b8388ca13b243ac7190cb63f8212bc25710e928fe26685ed1d2a35f4288494b9142257c675425796ea095a0cac2431bb9006687a85ed1e2d005600c8015002e477c51f819505e2252a3dcc81f0a8a1ee25bfc89d12d233525bec05d048649b25afcb990ffe0bba5a7c6dd04652d162838477139d2cc629b8c3a964f2b542cd8b1c8ae3148c0d58570964717746564a4b8f82457c3f74a2789a62e5249acff11e3a067c79f48678cb241fc78344ff88ee0b74a0784ff0b9920e65018edd1d123c3c9c9470f816603442778ad4859b28b40128a488013302c5f687bd098e434c3e684ed04be059c23388491072015443388cd126a002405e82cd0e1e230a004c009013a425a511c7bd0012026c96b8b47091610ea503c5e30bb22abc0128aa093f73c6c4c049e3954e2abc39a85dd0f821fba4d7c54510bd19b602e85d0807b00f452e44098bba4802049c96917d2280a020ce531e4a3bdc04989af0082136c5ca40418da204c472984091e4a3bdc6728987012619b402089e325962b524f1cdf319ca3bdc729809326ce1b4409884091e4a261c336804113f6178c5618c1d12de23bc4f149fb94ae0c5c53849e38da204c472984091e4a3bdc6728987012619b402085d70bc633fc53380b306022abc16d8fe72b620b6413892770afd01062eb8aff15fa562455b896f12d223bc5f489af0a7a01640598dc50e6637cca0a82db2b620b6413892770b0226342bc801b008126be29e8e848cdb024c4c38ef71e4a394c47e89fb1d09111658e85dd15e1024e4c38f25012611144fd8ac4888b024c7298445135e2b62222cf251dee024c222853d15c911163688e531e4a33944c380930cda278c5f688ef122e25bc222912d0466339a222c6d11ca610247928ce5012619b43dd88ef12de1f4419f82d9088a27ee36888c90cc2146c3d3444597da245c22287d293c7394c2048f2519ca261c049866d0f7626bc4f188fd0bc202cc16c8df3067e360c3e949e3a4022aca4d7c53d1e49264e52e907327ed19b629e8ae2812737cc049451f944e23da222c0cd0186198446487451ce231c473740938a1a04c467289870da23bdc2048e530126111428f8aa315fe480455b89890cda263e4b788ef108e0162336cef71ca62bfc368840912421bfc88b86610e8a3d4477a8cb88a3f1b440988e5308123bdc672898701261114286851f1fee2abc52887bb1325147e36881311ca6102477b8ce5130e024c222851f0c5e06ec5338a550cda262633282210cff45dc176466d814a263417780b306e626ba28fc98702623bdc2048919122e23bc6058c1d0a3e2b545618cff016619843a28f51172e44fc16d451f922a2fa448b8c0b0f761f44629833f06e60b5c17682ef03b60292222ca6515fa2ab456981bb0c5e24644778c8519fe3fcc05983f105b60b6467c89888127143417084452b0619fc0498a671d262b52049c2e10f76147c1808075012623bc52a897b0022131433688f28cff143457f8a5b206e25ac70e8c888a3f24644be862f012606ec52844098262)) (q (ReplayFast.packedGroup 6 0x2b7c07c8b5f12692cde55e8071152615546f987b5166e2bb401ac03501b52cde03c87c9132e155455e807115261ed459b8adf0bda48042c38591159e03446d2850b0852049259bc0790fd61f242aa8df3046621aca7380f9107a0bbc43c917b043a352c33d852b083e467a03ccb15166e2b7c53d83fd152635d403c880d103623c4a724b37962a535c28685551be62c2c4cb807917322c0c55e880d1036193c58b8af926c21f0c505897b106e036c871808715d915de1b98be90aed03c600d80f122f526fe4e38ded0f4e092c72d86f70eca3d647e7452391a60d845ba8de70fc103ce36a8f6d0ae203cc979440d81f210346508e56881b15047938b37081a26fc291440d8a822cdc2068f27035a3662291d23f0a4638025d6c1ad17593eae068907a9f37152443545fb86fa17ea626cf9b0ced281e5518a07153d15c62b88c4c9f231b343064c4f82f609c416a836889ef201c62784f7072a00527b8c29904553da63bd8bb69ea338cc8d98cd49e9f310c2b14f45853a3c6210bca93042e29a4a678a8e9e833e0c18681138226299a79fc70906a64222526ca4d1dfb0c3477e4f2f8c32489a78dc9bb27bd3c6672b92b7176d3c5e3ae875f00293c569c5840d19f5386e70d8ad49e27297c5758af71e2a2a42736c6611a4a1d5c67a81ad0c2a247c73684a319f53c3e0968a6c9dfb0c5c5344a4d949a0c2c5274ef5862e2962773caeb098e2b3276ecae9098e2b2a182c30515413b2e1bd8ab4816302c46f64755802a18543aa8baa81f706b4402403f81f600fa75ccadd0bda2baa75acefd15d115c629e86d5080a3fb425385708e4b1b643924eb38bda282a27fc7190cb63cc401984fe9d4b120480b4d2f8e662db2300c7e50c021f8a10cc81b043127ee4fd8a0a8433086469782750b89262e8ca906b13160052750ca891d42178c0128a989d37395c63b4e95a2d6158a6eac7e11e321f8a60bc2af0f1d1cbe397836506ce305c6ea472f90221cba6eacddd224913fe27f87e6805b009440885cc801f375438c915b17ae003c0bf802c8e5f1f8c3f2872f1bb9031e0638dec8c1b1cbc27c460b8c161832260cdd318ed126e2538614845b08b416b443188620ffc260849b1e0d3a4e00f83cf24ad139606d926505b61a8c0548d6f09c93a0e36d868a8c1b183400a4e3d894606ac00a4c65a27a128437b486b8f6a1ecc36e88248e97007c00d95670d4a1a223a4c7490e960052387cac311e22bfc56a80db15e6162426386b505c22a0408689970dba38f45848b1710d61c3c4c68dd329bd23c678e883d18ca24d2435cbed122e23c442088eb117a320c57f8af30b12131c75c8b11149228344e48ae51d0a483488583f523f6227475d83f3095e0b14435870512c539de1ba868c9ceb395c6994e6f90361f82732d02f0f9939863d887b50a9e2092707c6b70e6e549c3b644878cd61d9c7308a81090e1b146d5495994c22aa456f80e518d11fde3f888f512f616446058aed1c1e2ba23bdc0810fed1dde5458a9915062a2454385ed0b2201d20c0c7470e8a1c4c72287110dc61d2c3a4801512b206040d286e506760e720c0c3730e661ddc3bc838f1cca06043bd8e6f161106061c789eb0e661bfc1b98ac303021fc4542897b181639a2737c38f06e61bfc39987770ef239943bd87b1163642744b78c371ff51dee1c789eb0e661bfc1b9920b0fe106061c789eb033e06b40d287330dfe0dcc9bd858703024e3c3bd80d31c65399658e8b0727261ec458e8b190fe225f461b90ed14fd25663bc87770e661bfc1b9833f00ae4e3c92587b11cca1f3c58e8b19160e2c3c4ac87f09ccb25bc4b48c3717d21fc45848b1b19d62c42590cb211631396e3d286f709421bea72cc7591cb501f603e8e590cc21e9c2698e5f9cae134472ec0d705b101f603e82d8976f1e9426e84db10bb1bdc37e847108a501f6ab28249066a0e3469f839300fe029c0b780d700fa134c29989e7176e17f44fb885c9cb30b5c16c94cd066a0cec0d28015014e05bc06b815309a614cc307926524c5395e26f84dd1bd9393640188051a8206b400a4e3d8db61b547d98b089c6311dc2834e2b871a4302018cfe71a66065ca6f80312c31389604080830741387636a8d609c3716245794e118c9e0f5c1ec802b1aae131c3e08c570e6a254444f848f0fde07544bd88c1168e157c05184891d490b2e0ea86b70c9e163c2c981cf20e20b2c33941cf8d6e07d438281ce859707541659306838f456c0e385c49bfb0c3452c4df186760cd40d283a29bdf1cd48a04dcda41a18b409c88d989022362498ca89195a295a435c84b293a21ac49880ed1142004a6e3c395072600526c8c5dd1b2136e62db80da9b6f151469a85051f2203260648dec96d3370c5b48dec8aa7154c06d924b0fe61fbc3c883730e660bb417780f11bda199c70489298526089a42fc929161d154e4f3855324961fcc3c88373221e3ad22a9c9e70aa61354a78885e9b4b0b6c16c898d03f60dba6c4d1031b0645ec3da81050a3a1e9a6c3d1b32461360e8bd807f035253da6bec65919761a2423c916e97f313845fc44d184960cea213c65b084e1c448138b970dea1bdc00a933f09a2138c5b4950b02fa3a6a6b8c58b205e387a6b3d01b163134f6331840b0a4a18142b8c5290ae2149269ac5bd25e9170606985c10a0934be6ee915a9a5b) (ReplayFast.packedGroup 6 0x111442f4901951601c455a48b38fde282c9e1482d8172361a3b6d1b50fdd1dae01a8a608dc302cc86845cf92d225cc5f4891d0c5e22ca2bdced7163913d661284e3971e0052270c091132e2932230cafd037629921c4c389020d112e8358399183d0246048899713a50fee0ff81e687c726ec3e6425b96c6279c6f640918cb602443d3871d0e361a048818d8322f602b46c48ded129a0f3c12d83970dc20bb212dc24d002a1d7437e419d8bda4aaa010c021162d050635f8daa820720945ea40918e321c4436d87b103da2092010c95915d9005e38e8025033a005c01081410122040a0a0c0210d9a009438c8711002e57e2010c0210e36050469984e309c2096c6f64307964e2bfa0a0c0730042440c32d8fdd0b3a37b2010c14109aa34cc010416d9fba27dc6f64141828205b4a0987191de6196c37f8719004a067400b816d00421b340df83e3295a2ac45428a530f9a02e44b788ef105a13d4261830687c7009400b812c860f4d54791416d8282008438c8711002e009474e88251ea905060128017033a0c3c0968a848043009438c8711033a0084aa69525028206fc37f934308c21f3a0a0c6bd0af62c72010c0250e22005c0ce871d0cb60504589810309aa0fec5d28fdd004105060a080db1d39050638e819d250a135401287191fca1bfc1f140179e0a005a048c3fb09aa196c5b18ba51bd9005e0a08711002e062c58940178282009400b8719033a1bfc1f1816d0282009400b87190e2206740df906302b2024455d8acd161e2c4456e830725fa4dba183c9b9147227f44ab895518162fa44df8306812300940df86ff0d7a173c048844b13d1173e0128ac32b222c72048c6bd08c202442bdc7ab12aa2fa4a0b4461a26e25ba048c7350d7a056437f87cf08c226845108ab10f561d8c4ae89551b1a37a45f4876d0ede02443f844618dfe1f3439a86bd1cf615ec230876d226e25022bdc7350d7a056437f85cf0c8a15ec65390208c8b26946138c9b0f5515ee425857b0f55173e39a86bd02b21bfc4d48a2910962cbc2bdc95d12aa37a45f4876d203e1fbc7a387f087c72c6458d8abf2bbe2c32183d01f0ec639ec7958eff1bf505160a28dec843f031c16c41bf860e27ac560416d82821c745b7802520c61c6438884db0bfa15fc0b688212471005e1f18017089e1b8c10f80170dc60f8c38e8b6f20c6196c0df8603245e076c3678cbb0d56104e20884130c85005e1f1871d033a196c2bd80170dfa3704917401787c61d6495c80168af7091c7b1421f843e005a1fdc4d508a20f9461143e39a0a0fec6f641418cb63f7438e8b6f0cb605046f684e11b8611447ce8db701b61b343d78f6282830504322425b83fe45ba0a0c71d033a418c38d865b0b9e05044d780db0d9a1e9c2bd83e30eb24b3c12d46458e3a2dbc831865b174a135406d86cd0c8a160422786e31bc23c1c10f854f03b6005c65d81bf1201191630185ff0aea0f8e00a92b71ec5087e10f922e833b067413ecdb111f906760ce89c720c6051c012827d0c0617fc00a8e2b278e067413e86030bfe418c0a3871d16de00541f18e2b138e1c642eb8b5b16410f8e5dd93a10b0509f6012819d0bae418c38d86ff0c8a36c413e8afb16362b4419187bb12d22fa43b585d7028e1fcc3c8837307c654440bf894e8ed7009458d88a90fe509f66d88645004a1c644e3819d0bae418c37f81630ed609f48438e9684fb00942eb81470dfe0cfc2688b611bae1eec3f9897b181624841918b7904f92d862eb8147004a1bfc1f18e97129e1eec3f9858719011dae831814706e636fc38889c7033a175c38c80250c8a36c40b186ff16c225bc4b48973186e2fa448e830f15262a6454687bb0b361eac3b587ee96c31f3c71787d7164e2d823b5c76b0c592eee6de930b17652d6e37f86eb067a0cec1b9909e8c8b271c38c90ea87c7051c71580151c920e3c0bf833d0dd632e48cc8ce4833b271c8318147004a1c7438c86ff22ce06741f18dbd09a20dcc19f817f0afe160426d844f1eb219145ad8e3896bf0c0c58c4645a0c6051c1f18dbd09a205fc2c0844f1eb2009438c87110e3a459c0ce882102ee19142a889d296b74f1c84393590606281a1f1d063028e2fe438e871916d20f8c6f6805702fa138c5ef49c7a0c6051c38e871b22e62d6c26886eb138e16145fc84e31bd9271e83181470e3645cc26895651c92271c00a4b5b8cb6365472849c7a74e31da1f1cb69274e113c2c28173029e018c1f18dec937f131461644a5894a005243cc53710f124d62b3845b0875045628686250bb204549b047238cc209a4624416b85e2078c8bd416582ca05ac3174553962a1ef46888115804a2bb2078c12500c5023e7fc897c810f162c6c8403594f6539401a94d680f3158c2af815d076e2d6a01ac997160624d403c87c90aaa37cc3da8b3715be00d4576808f010e2be2047cdf300f21f2449a8b3715be15543da803515da133404780f501be29ec585899716061aec0788bbb162e17b42a9897d190a14641f892650e46263401080cd022a0f140a9842f1c5612dc87c472392fa355c58589bf04160bac3918a1a937f007c585897d178e271c12589bf19b6079a047c2f122f6076c0f182db01a2036c0474b378aaa03e478e917b07223d6443c886a926b2cdc58b802515da539c4cb8b0307fa2a4c5dd8af9010e)))) (q (q (ReplayFast.packedGroup 6 0xf7636b8bc484bb25b406ac3dd04ba03544098eeb1cc5035612e85490f662aec53683dd01aa3daa2dfc8d30f26456a1eec25d0a920f7412e87b3103e41e47cd43dd9576504456083dd156a097426a89f70a92507c7cf8a6d07be031466243dd9576504456083dd156e0974225c8b50b7d0f767318ab9157a2aec56185dd0f821cd43f7897d1aae25fc6f48981123a0f742c6890d07e21adc79e8c8504ba268451089e514da5734add82ab2a2e403c60287050ee62acc79b884d00260e1c5ab43dd95762b0c39a86b71e7a268451089e50c5e18b40dc81b7095a2f043b78a6d0e0a545c79b425d9562036c55a84c704ba2b0c744844b14a6184455b85890bba06ec656862f150a24545f483dd116520562ee8589098e1adc6f7897d11de3844276461184ba2aec2a78843282244ec560444bab96112c12e8abb153618445608ebf2821184645a88f129b1112e12e8ac31576036c5588e89156a2ae44d089e5156617b42aa87b51d7e29b435a8abd282222cc39a82ab158225f44bf8981116a355c6f4891d156e545cadd8773164e3d244ff40958bb2164404a8ba884bb036c55a8ab104ba2b042c8803315762ae4aed8ab70896204c55e91e922b21adc4b88de914da56ec3088f6a8b53155429e8a531b922aca225c7b30f62155429e86dd14a62acc8ac81bb0bb23e8212ec80d1732398a0b3c1671581046674485dd1165005e00b8033958206fc01289ba802f005c561881104b9005e2258e890b5e1f9c40a8a85002e2ae432d81fd0065005e74485af089639bc55f85a9103a005c3f38815150a4384224934115662ac459c81191a760f5425d847c902b0b246b988148b53112c87e8e888897112c55f881b116a1f7cadc444b8e3e2d441878a8520b2357c745425d88962a6c3ef95f08233046459c87971966545208ccb390b0e1f244d08a210c4a1e643cb87ab12ae31042d481690ce619bc37f825d02321f048928ac28b532ce43d5895d1bd20f54a3885870f922684510862522b64af44088abd15863a243e085a902b22d44aad45a9823216a438282a912121dd43b788dd22292ce635a86c30d722af455d881d0e26323a40ad3931d1216bc3e18e6f16722afa00bc7c31d124e4c00b8ab7102a16d426a8ce728a6112459cc30f1671339e2da84d524bd2ce68708a84902b2d44aa38e8a802f3a249c987c30fd61ea43128017217620545a8817b104e234a40ac5b526a5005e2da8abd0f2e1ea41ea93530dfe005c55c86c3167103560128ab9157a1adc1558ce706162a1440a8ac123d226ec06a8e0d12820cfc5e38daf185d2056406881499cf2af4308881586322afa308c733004a2ad43488ab9102a203455b8ac1175225bc1858bc7150a30bc93281e90f4a1842466c4e70082036c1ee8ab482cf2684263858909de1ef43e8816709da1f342338a2104be212466988710abe0edc51143dd8c4a131c83c8ac1156e162c3de8767134228840208abb07ba23ac5f688ef117a245c4b78d510abe18b43e887cd08ba120412f919287bb41e456084c7156e162c27686dd0f7a1d9c682807912d225cc45e891d0abe18b423283b709020f7471384b280f32ae456084c7156e162c27683d521a21ef44d08a2113ca1f443e6825f02ce1bfc23380550d0e233432f865d07ba265c04b800b19ce3fac03c4d05a0f22b042638ab70b1613b486884e70f7a1d9c4d08a211d520f5c6828cc120ca21244388cd31446230448b897b19ce49c42758e731585288e26387bd0ac6157c511813900de10ea682cab10b22131c3b3896f12d225cc4778c85117a247486884ed07aa0f645ae85630abe026c0ae8d05156e2c9c3168139090212cc46e88769a0b49f48ff8de515652d7636e8d05156e49f42a78ab316ba17b45614d058bba17645618d431565215e3f68d1910ad33961c08dfa99b71cf4a834caf97522af2004cbed00124342653c1e10ded112e408844b20d6182c4034c9b8bda4802643c03f027a02c2640c53b1e4d123e4068804877700dc1dd41cf891e527203cc02700f1014e02981ce8fef1eec3fb40fd93d603f2624c7eb1e75308e3e495028bc3139c2f047718fd61dc260fc2e524392f7e6138eae9157193c70747238c9e22aa18ac7570e450a46148831483eb1adc0fa4bd59cae4c825ddc745195d2e3e26e8d3c8133009404c44df9cae47ca26cc4d51fcd135e3ab8d4e859f51a4674415389ae054a065c0cb1bd9050e0a18dec827b04f46f64149829237b207fc0ff1bd903060608dec818b03146f640c3818637b20a7c14f1bd902be0578dec815302a46f6415389b237b2053c0a71bd902b60568dec812f025c6f6401d803a054a083c01d020d006e00d8152820b006c0824157880214fc29540d99cae0b3c17881e105de4e2c06c90631cb5036616782ef0732137c012839105e2395c077932727161374ab381e10442134c5dd82d710f21004295853f01b2055c5c785ca97770b3c1788e5705de4e2c1c884df09ba559c0f0822102f60b6c1b58b8f8f922de65b08e5a859f2de472b84d301f228ec07c831b059d2de628e8e5709a603e451d896728252dbe7128f4507412d8e29585290c36186478c4b618e3213845add3fb16312c9e2c491e09643131c2c7845f1bc5271e041807f0c2a033a416ca8915ae2b944168a5692b32bc457e85d915c5253e01a8c8690bf) (q (ReplayFast.packedGroup 6 0x386c43d855511e63a146948a668e1f2a04387855526e91c3e54087b30f6a1c3c41b93748e1f065c08c8a810e1e4dd254cc1190a7a21ac0cb88f124ca134c72b8dbb05e20bb40808b6e93d742044b749af9b760292447c66102511d863b086f690f736444f54841825a00c2243c0d118410de605982d88473151442141eb9a421f420c1c0c50a0904a659c887a823318945408a49139228342a78119162207b4584921b1036207c58e8ec1162e2a6409481832496036c26a89af0b8257b493283e707be018c5fa80cb04863dc433481fb03cd060e90d881f162e07b4584881b163a1c0408c8b1115021aec31289c9030621046208971127e121c30b418382322c440f6921b103e206c7608a99141a27245248a810c4a2c2458e8b1702521c0435d864f185e3dd433781e903062e443e7418395022c5c1558b1d0e022c4435d8a49139228344b889751bd221146c48775090e1ccc39c845f0962238447188551096060c0ac81b306aa0ec418b82ff06e60b6c5338aaf05da39f406880c3044e036c00e8e2a82530aac38086bb0c9e00c40df8347213a4a74aba896f12e225a439b8bc71bd222bc6178f750cde1dd40f5845f09622384471888f10aa212c11c837902520ca26e4c1a50035370e12d824b16da13426dbc6f70df612842294da58f4e279c0a98d530496396c22984231b29368e2c885ed1b2528ce51987729b3b3f2406d4d95866a0e3c1c680149b2323f49254d899a162c5a071c0e301c22d0a6b9c08300fe18547b3451f8a3e3fca5d6cc9d175a123a251c4a31939353e3328663019615e26a3c5911f5243d25e8cce517a246ea69ec3f11c6d1cb66208bed0e5a19ca092c54d024a3eaa69ccb3d124127fe4ff94de971316745c44d37a2ca2c3a603c7af09320dcc6038b68971313543d389f716d2053c715858320da00549f18b889a3303e478e917b02d6092c7ac8157261634e2688c6cd1e0534163a286f696e32dc4ab2857f0b06127c00a4b71829a2dc2673cfcd124d308616d820118420b62662c5eb0bde216263ccc7911f91ebe26a8bf50932112438a85b30b060e2c0a747618f5e48543c746b38d660bd43b095a29967176477c801296ab1c145aa4c8f900620141c98c2489c7182c2714c67825a23f40184bd595da1dac82a8a9294870b9482d474394861d0c5ea4c6389a614e48124c518f4e395c1258f691cf9312e72b8d69018530fe40d8256985705bc2d44beb8e724772391caeb0e462bb25e2d0db14e12d7614e941c96af201440183930c152c8e40193d70c1521ee3d3898d1ffa02a497791789063164460e4217a96200c43f58ef325be1c04096909d0c4a00c4a5892df00e22a2453486c5143227743e1896912ea2fa44578845203e4d0c10b837b0556339439d83b110aa2d0477e883110f622441938329037a013c9024a9b8cc21e9c88b81531aa6092c24e8f59002a4cec7004a859a1628ce6ce914080131644004499f870238ea469c6052455225e304914e850f1a741438698841f204c10784f59e5e13d20b2c5d90b16255c4aa895f1816320c48e87d104be2304266851302ca18bc97088c30ac6061c050884906424c7a423c99f12d1207640b8d410c16200a3c9cbeb22810216266858b010a1442324c6130c1e00520c9c5f7032516a62d481a3003516a605581a300390b3e316862f08c628ca12ecc670e7e433210fc5f307021fca03cc5d70c9100c603c86d516ae097410f8031158200cc8f487cd12e624741678ab50b52234c55b45a9823201e2167c0790daa00946d18ac3103a00c4560825d0066087c5ab91e90f9a25cc48e896f00f237cc5298ab1156e2d7429e8897156500c603c8df3103a2ac43c98ab70b522ad401882cf17291e4e40d911c8b532adc40e8ab1098e156403c8df314a61b543da87b10a7a2034742821f00f2572c54d881d1562097408681bb195a18bc54289191c3a2ce4477884709dd087e5ab881d1562097403c8659132e294c2d48bc5101a206c5618ab7043e2a143c98ab5098e2c8a3c9c7930b512f162d480790daa2fea2d4c079178a2b0cacb80790daa2adc2d487b4817302e47a845a980f21b545e28ac3004a2ad40198ac10cb22074558825d0a7a16a455980eb122d2f160198ac1132e294c03c86590daa2d5c40e8ab104ba1fac0f68ab716ba14f455980eb0bc634a25aec8251dc510c66288e6c843f265c3668f911d06440c022805f06ce10c410f4b5796ae3c9403c4b578aaa294c03c80411a8d05b6330816c969316f42854b39844224324ffd3550f4e198c065490d85da0bc4484c1a9020923764fb80ca84bb0974558881d930e01e212ec58709ce09743128589295a207455a48cd8bd22d2240ec0791be600c601280790cc2207431284e714a63e940188d46903b1b5426d85708f2701e436a961b29b1097603c8ab702331b546d140d58bea30aa03cc0d504ba2ac406d8ab50db601e42c8858915822adc40d8bfa80f31e4c3b380d50db6097406d8ab5156219ac40e8a53119a2adc0dd81191586237448c891711de302c484853d1566176469b80789213259c06a48dd84ba036c55a88cd156e035436d88d38b521ed208cc5dd18960462466c1ed01a920764cb80d48f27035455e899704ba036c55a8ab120f22b042c88b5d098e294c4468ab7195a233454246d7987e3422308c6db18c5) (ReplayFast.packedGroup 6 0x7ce2a7810317de2912081c06500ce0124034804700960a3479587c9132a28f435f81f31432214451481032bb6292401082e512da28d2081ca3d0f920194033804900d2011c0258f2b1462184451682cd004a036c1728103146918460458089011a1ef42c585d9128618c437f8701122e28d432d86db0c2203ac5124851932a28f40328067009201a4023804b051a3cac42895db110921464ca8a3d00ca019c0248069008e012c1468f2b10a2221652482e5110921463f582cd1462265451e8851122e302c5d488859a9228d2428ca310fd60b342c592e083e71f2414681f30a7a15242aa854f10a228a451280db142221fc442891883e7265451e81f312ce28d20f9c06500ce0124034804700960a3479586bf011602340f98701185e411c3ba4995862e3afc50848a5966e076c41e485194621f24044808d10a2152431a802510fd22561ef850090a328c452493c90bc614f451441fd9ee6308468681fc851b214418c8a41062e1ed42aa8a1085031bdc3c68281051a0aba428c6d50ab917161858a188b4f206c2e2455d8632290227cc9f1228227b2248c65b09f10836807820d18b612441fb44e98cc24262234d0d70c5d10fe4ae8cea8697018c2de8c3885a7154408f425581fe02c20fccacf0e022b2a0e8c64f15b502fe50289c1168501b632d9434805302fc0148c0b069601b457990d315a901b605f8c0b0f92576c0364161893e1be205fc029004a0462036c87f1b5900a615b8c0b212a39a437f88b106f6341c11a802903a20c2c63a816108d210fc3f58be505920c7c0368559132a169c3128f0e80db302c84a8e690dfe22c41bd8d07046a00a403680bf18ea1efc15b82c91d561574a6a41d198160d2c27390d31d56036c05fc6611a0901b601482c9061601b45378a4d14ee15346bd406d9816433c18582c9149a29dc8198a748053302c84a88b106f631d40b08e6908d2341c15b843f17ca22943df834b0052009c04d8851109a212444a886510e20c3405f883109d204ec0368255118500a6169830b061a00a40e8876b10a22d2c0fc4be5861628522aec64f0aba230a5c3ce571edd2cde41e90df1e392c9e88b801496370464a534a3994722c5608c8b1a94730094a5244ad895a176c31649c5a52602c2481c7ab17ca1dd2451c5df164d221e32982c3113907e644381f88e0755e43f045cf99d205fc0bd8cb908a202c2217d42d2aa507ae2d5814d0c06333a0cec0c50a0d027600f86691b6d01f6674814f0b06558c5b8402180fa2094623807d033a21fc41281bf1a5204647428e6117321ad436a8113046e242c0108b87037602cc2e781eb0139024e0499158833b067406d407d80fa067636a8e6082571fbc0ce87f080fb18940df8d290232036c11b842f004201f43f7897d12f625fc6ab8c0b118237a448189c51412291453f8b0715e22c3c64688a30556342c3fb87730e061c1424184b111c2238c42a884b0b2604ac5a3490399821d8c6bf8a3515d22c0453b89b526e63b742c886bf1e7e1dcc752855e80fb08dc69b87351dce4a3453c8aeb137228e44fe8b010e02240c6bf4021846e046406d81bf006a2bb458a8591240200c459b8733004201f419f835d18921a8c93294cd0f4a2db2010c23701b62bb42638b0b1606193c58a8035037e046427d802124ca351c6e995e2966f2c5408c920100622c2c53d8b030d7600d43f782ff1b2625f4128833f1aae0b6403e8a1b04164102217c42f10bf29ec18b876a8fef545c3a0837f1b411c3e3858d39295d10be2eb8d29046e046406d8625037e3644217870f251a29e457589b9147227f458086c50be617c43808d7f12de25c44b488ef1bd222f46858dab0e7a21545a088e109620f6422b92d71dce217a387cd29046e046406d873505ca2ba453b85910e1e0bfc128470fa97e00c406d84df166e36ec17683730e1e1fda217c54f1a522c3c9e984df1ab200c459b80450d4636eca6681df05da3d6425b84010f4e01f42178e5b08f245ca6accb07063e35641f885250a5603e40808b6f9b762dbc1764d9189f63ad475c85ed05ca2bc26bfc2e50e024a344904cf79242240e7328969117a158c380892112d22fa44b788ef0fde1fcc144873b031e2d04462885f08b20f5c21d485fa0ce13cc04d8f7e813b271453f8b07162a2bc45878d3710be131c327897d12f625fc5e388ef1aae227c70888c11bd2240c451900f09e6158c2af8f3d03e20ee4244809d241d2fce4858cf717e6177422282e515d52e1e27d8e85170e36446bf49af85da26bc1774d9190fe17944bd8c0b12fa23bc277805915a62b1c5d48aca837f492c47e81be97e72bb42ee8af884471b6c270822296cb2fcc91849658b22326a111c65b12c906760ce822280432d940104d298db6319c730496592ca1a22633c6db1a52319c632c65b1ee61c644b2c9650d0e319437d4d899a120f5431690351fe5348e4c0891d12fa32144778d09184e451c1da8b8d1a463b62601c6db1805319e6948f5718cd34a636d81972c36065c690c6db1843196c7b9871915330dd4343913d07d20f840418d4d1b6d04665408119132e4dd24f5c65b0db63c24081488f93d62ea208cca8128c2046470e81191be62a644c3888e953304646f9959282332a0408c90028e1f0cfc03e411996122c44327811915fe2a643878b1d1f3621ac56a893b01b6))) (q (q (ReplayFast.packedGroup 6 0x402382ce937700040238bea90af011c000885680a7011c02942cb8002011c16548bb808e22ea4d9c001008e292a4d3c047000228fa349c001008e1a4a4cac001008e41c22b6c0010ad9076602381d88777011c1dd41cf808e073a347c001008e1a3a4c2c001008e2e2a4b1c0011945251e00080471781250e0008f2c8bf3011c00085f89273000402390ee9213011c000951891ff00040238eec91f7011c60f48ed8002011c49c48ad8002011c7e248a1808e00044b148858002011c7c74859808e3f0a04fc047013d21560008f7a90a3011c0008efe801b00040064835800220d2417c001105d20ce000883290570004415484f8002011c5a0484d8002011c42c484b808e000442a483b8002011c41d48498002011c4274055808e015240ec0471099206e023884a8f73011c42447af80023b62394ca7914ee0b9453d46a18602044a34ac04700021eec7c485ed0b2245043f98289043e20ec46f869516ee3fcc28f88f707ae292a34ac0470002193c2f685910f761a541f9870f087639942af870d117e25cc877469f894e188a34ecc230f990b1e00082c68c3b2f1c7d346119aa611bc04e45c58aa2469a1ccc2f107320bb22aec7471645145e17882ed177224221ccc399020913e67018abe89c74e2c17641f38dfa127c42e403383e600ca21fc6c116150bee6af806285d3030c16c4167956a2ac40b38ab682bf29c43648ade811f011c0008591098e1eec3808cf68073181430480148007197438d844706e9000601c800113fa37cc0014005900a200c91a8c24800300e40028001188e27b2035c605190100ee5b9843e800b001401cca0506322762002c5c500d600144fc8039007627740478a01103e27d40af8c5b0d7627620afca0d000227b43488b7312fe057c4f28a0b170a175c4f8853d2ba61ed20afd07914121eec00089ed02be395c26d87910bba27c20afd07914121eec00089ed0d2227dc3d3866702be27c42ee8cb10fe627841b9821981fe0bba0afc0db180e053c06585b320864a12047c06b141a00144fc803905ca1cd462b8a0916e6065c4bf8dc513c901ae00289f9007200ec012880d2bb6204c4f88a0913ea280435b89b3175100de5b6824b27cd001636d800113da08cc001c9d5062e2762000c03700760ba44f884cd011e0004506800309c6576c28c89f5190a2464002880d10262824500858b0d6e27e44cb8d1f13a9001600182190f61000e2ae808e8003023c2ae803b05d227c426680370bda146447d8b73190a25f447b88c118161f040358005000600044c282fb13ea184450090791412162c2af856309f2387c3e8870d0e16057c4e644f985d227c42668037007617b428c8c8512fa23ec5b982fb13ea18445009079141223dc4608c0b130a187217dc03b05d227c426680370bda1464642897d0a1a13e410c873519de2802047c2e913e2133410c8691007200dc4c2803b05f628140478a0909c6146447b88fb181623045b98c5b0d3a1a7c4fc864d0e66138428b8a0d0e6a280430e89f5103e4ad230ec0470f7a162c70f87d10abe158c12f845d02be24ca28bc7bd2bb627d437a858b0e51138e2f685d90232576c4fa408f85f62814271907914020ba44f884cd0a1a00dc01d881b101a2834742808f1bdd138e17489f1099a086401c803700762fec4fc864f1ad90bee17489f1099a138a174c0370076009450682e9140a0bec4fa85e30a2e22844af87ab05d215762ae8a0485f70ba4502803700760bec4f48d1d0abb1b044ec42fb85d2281401c803b1e0a18744fc42e9804a283410c869101b6135417485450b560bec50086a114120b942ae46a181b6151440d8d9c8abb3e544fc42fb8f72036a174c69101b60094506821913ea178c2ae88fb11fe32145b988ad123225f43088a0120f2282402d87bb13aa314c1b982e913c2282c0dd80310c5e161c5c442e9804a283401c803705f60ba44ee87af0061184601c803b0e6a285c350455d804a28344fa85e3006e00ec28b42198aba281410c86dd1401086630889f90b8a27742ae8a05103a27d4aed8a0d05ca0864504481d807600e435a861113f2316c5b9897f0c9e23b43cc84cd13e200947bc8a0c8c23157436d8a048b8b0c2c4ec455d8d221ea403989f1099a1ad4271cd0f20310e0e15f838289470edc748448f8da632fc1478c12859b1e9409480a522f50a36562858915b105166748145016107ce4dd87c515e106867508a8c827f092c1218149027e111c031417980fe02046ca8df082072bb483c8aee811b49044d3408b8d56128c5d6408980c23702034c70115e9019e2d18ea680cb205c40e8d410ea6138a025c14300c5011e50a80470ab90126269854d1e523fc40d08178808f040c52285c51492203401282cd03e628c40328067009201a4023804b051a3cac83c8a3d0d7e022c044808d0c221ccc2478c9d0bae2144512858912861bfc3f18dd500c22e9c37c832d145d21460818a450b8a29244068db48c23040c52285c51492203416681f314620194033804900d2011c025828d1e5641e451e86bf2042251c48e86111b6a2892308c089011a162431a45c583e6040c52290790fd6171451a89eb1a5117160328067009201a4023804b051a3cac0818a4520f228f439a86bf204224f45f489411aae193c62b8d5b041628742e2819705da28841b987c30fe1) (ReplayFast.packedGroup 6 0xf6c2e788c6847f16d494d81470a2905562e38de70b6a4ab40aa823e86d71e9428242bb899a40f446141df95c62b6c56f84fb175232d20bec6d30e9a123c137417994e6040c0bc8af1101a05f42df8ec282fb040caed817915e220340ef87e50c0205f475582d91515077e539817915e2077c38f90591d85077e53981032bb605e4578880d156a37545d384d71d562a2c5cc82ff154249944c58dd3059905e65398ef506d622e40bc8a7312022bb455a8ae90e02040caed836b128236ac57382ab0a2e18ac0ef87cb1a161ccc15d87c900660ec417f830b06e6261c5508a8b1cfa125a1b5c2bb03be1e5c4808aed156a2ba4380817914e62f1c1858671151607a459642bb8f92077c019890115da29cc55a8ae90e02040c1b587330ebe1d5c3ae872305760054a398aa086d7040caed87c910fe145c477836a8a2f1f240ef803312022bb455a8ae90e02040c539896f210a1f5c545833f05ae533417f903f15410dae08195db0f9221fc0ef80330f2e24045768ab515d21c040bc8a73178e0c2c3388a8b03d245d416d82d700be02cc1b541df94e60c5c52c81032bb62b9c4808aed156a2ba438081df222225bc5e38a7306162a2c6f98aeb185e07a416b81032bb62b9c4808aed156a2ba438081df222225bc5e38a7306162a2c3e4887f1be62bac61781e902f225c46f48d0b0e6623bc16d80b3019a0dae6048c4b006f19a401b41df94e62ad41858a8b02061f24aed89b7024a03442a6805b0852418416d898d0a1653340ef8bbc82f329cc55a8ae919321aec5768aeb10f62ad464c8aed020613ac6fe410382f22bb4081888d15cd05e64db817902062b9c08c8ab515d2169c57882e51be62baa0bcca731db605e455a853906d6145c4d582ed04e2475a29cc10315ce29cc45a8ef48a2f05e4712810315ce2ad41b59399135653346278271131a475c00f82f108a62d74398881f0f6614e428b4731956a1cc437c49ab94e60b6c18b8a5901a22bca182c1711c5505e67628ab502062b9c57489ed15e226ac08c8a73060a15143d987b5103e1ad4576870105ca0aac575866114622b1c16c833b02f24532563c33f06ba34bc7064305956a040c57389ed15e226ac5398ae9158e0cfc1ae8305131a19a44fb824b1ba62db429c87330f661ed440f86b5299e2bb2182cab5158e27b453982d515e629647fe87a70cc21a8c1824af382062b9c56bcbb9103e0082563c2d905ae533419d817901ae05bc00d801d018527b60818c3f15cd26ae08c924b187e3a22480c9ab15e504a61c782ee820704a456387a91202040c3128f9a920304a4563862502322ad4574876712022bc41728aeb104a3b924c2c73b109d24060948ac714e60c5c1858a59106e2a2a094d253025224045788985136d26b629e934c930b046455a8ae9081a08cc57582e50dba2bb2480c1290c4a24040cb88f1136d24060948a8b1bfa41e408c840d1a32240243dc04115150a9e4778c8513d904a63128e8515ae139c08c8a73156a2ba44d6812915d60a9c578887b05ca23ec576892318a61b7439983731d9639f41858a8b0f6a49942aa82cc854f2bac3d481030e6a41e45398ab515d21aec4d689851516065c74488b3054e0e0a4c2c7352296261434741299be629642738ab5061a19840948a8a96472fa46454af39d7e296255ac997136d292e05682ee942f197c32c8a169493196c2708da4948b06ec6c248898f8e324483588031452201a145cdd313ed075e0ea81d70515086e426888904350b9e3d0879b1786320c1734a41a5f20bb251fca590bb2296a514ca290eba569251ed06f05dd28d607f917a892f054c93240cb8196360c91e443387d610cc21b8497234a41749214a318496096a516c54d090d03c602d83e7085203c2514c907074120de2a48837173128960a9850894431cd45424a1d9a360b7250cc6192455285e32e929902d528560418753182d19b6030866c94230e4466f8c549413032c282448781a228242434a0d81a234cc504d2e702a527fe4ff8b3902a5045608a8ade807b2ba401e8aa4847750fc11d49d18c2a0054a06880693372744362899a93a329ec35d8b0a8f1b15141ee472782a631da135c05d0e4e09ac5da46ed8f4a4aec0a946a18cb639da2e7c84b01ce20aa1acc54b0a1509d60d28171065e3d820f5d1732ac901ce03984d5021611443338fd5250a090ca1d8275212501ce0a68359199e16d40f59167209600942e78823048605e41368057071e06a426a85851b6227dc3d380b10cc21bb406280730f1a1a8412845cf829a0d6466785b522ce0094825824302f20d6c19f81eb071e06a41b9858709aa04641cf89f7016203144e887bb0fa225a45f487f3140e30c417b8c8b15190d6626a81ad03560d642e78fd4940b0ad4a2a45cf829a0cdc82584491b7a173c031438385e20bbc105838292271ce44894a018496553a4fecce9029e160a4fcc1fb253245ea4fac49922e6090c0a7833a93e32bec57093590bb20094577451589aa2dc2173c2e70a2927b648e8d888f5f25f44778bdf0f5d27ae41a887693d338b456641d183a22b721c1c373070527965819079160d278642587b893bb29e41728a768707514450d40bf89f617b46c88aec800300041c14047808e02fa499c047126527660008047198927560008d2280130004023800881c7000402380e2859f)) (q (ReplayFast.packedGroup 6 0x16471987b51986155452d80b9151a4e2466c40b980522be457a870109ce016471987b50a7a330c2aa80b9154640dc59c898f0f9902e652d808d206e43546cf88f680b300a43e480250bc200a43e480250232139c10b40298dba3584014890f15fd00a675f802915ee016456c84e701b638cc0bc896b011a40dc4d88a5b240202e40188a8d2c1e04c434a908d0f222bd41b9865b0e22432c176413192fa25ec64288f30d2e3fca02cc02909ce036c75f8a5b09ce38cc0bc808d15b240dc05c8d9322822a3419f897d11de0de402c402980523bdc57f4029805205e4273896b011a2b643b3903700822a3405c81308053139c046802511fa04640208031151a00a4a91413186a240dc4d884e702f238cc7a890c70012364c05b838106fa0dfc47b8f8b03b243d2088c7c92bf1040e0ba81ca81e744ec003c5710a2e394c2bd8a6501e6001c57e85170222175c222936709b63fb2079c51703da130c0799418800f15ec532855502222c7457e857103da145c0208a970d221b740df8ad302622c1c2f58ae3000e2b0447e810310fe145415391410512064c6448f8b0d2515ee2b8851700821caa28bc571111a07b456985eb15c6036c0888afd088a21fc08184c702622c1c2b886dd037e2c7428a8517146e314c06f8d6b0af517ae29e91870ae117864128f5c8ae307b408880211de5085e47e8021042d145e4c0891d12fa07b456982a70c5e15540878a648a2b23dc6428bed12fa342427783d713650a9e4be82a7130113960a48336892f0f642c78d0888e325ec460897d11de164c277815d0ac5118610f8289109d0fbe5c4807309aa16746dc92850e9227dc7228243029e1be4715844f00290f0e622884b2a3907b60f6888a86ef12c402a88e883db3bcc088854d02620344596898d03f63e6c0788b488263352409840238db6136c01186590ae104c60888377132e299436d87b103da2094098872a86ef07b44cb8ae30db6044457e84610786152406d8ad30c420ddc48c88ef0dae39821e1c11110d50dde4b6887e83433a6c0ff8600822306846b081a11b96576c57e81a118fe2994571802512b211845698621123223bc64285e102223d32130c0250cc21d5c35686ab08060ffc42e829307dd068653f94ed0daa09840d08a7f0db61b74aed89c7278205ee012926506ee0b5c16d827d02f60e4441f82ef044e16a46de4377a4ca1e94a668f5b05da1ff437e86f708e2344a13ec7a5004a0b5c16d817b27324f9c1b7916f0eba099c50986fa84c3068436a86db1de6499472b84dd09a60984134c7fb0ffa1d7452082ee84c31b5436d92650f4a1b74aed81f109ca53340fd86fd25521bda0f8c3911cf906f66b48a3483432e6444540998cba0f0c343408d8f92026428b8e8502f2204c3de827d022a02344a0896f0342268c2c585eb136206f476f8cab0e02185a0dec2610a2e06843e489a31c6609f45168317147d068628b81790f7a3a14046896f04fa33540d081f10fa1047618b81bc8123196c36687571c3204747838de11c96490437a82690dfa4b0c92692db04490236048808d0a2e09f418b8997147d098613e830b0341024628b8e8501221d7c3ae801501321ff413e82ff140e51ccae740918a2e3a1413e87c91346175c405830b0342023432d88ef062e295c17f8a2d140e2b1426092db266230ec1ea8f0701221e02046c5171d0a09f404c8813022a0aac0bc87bd0bae3b7c18587010d8a068439887cd12e225d46f488451c0a36ac399880b06e6023456c8629076207c62e78514811b145c74285d704fa026440981151dbe1c040bc87bd0e621f344b88de91c0a1ccc405837305560ddc4ba884512d222bc2f7808d03e2013c1aa83b105fe056c50392db00620ca41938283240a2244427408d84fa026428b8e851026045476f870102f21ef439887cd12e237a470287330d8a36ac5e387c908aa117c69891d90c9a125c0468a2a83e3145c0bc85ef0bb202647428813022a3b7c380827d0d8a1ef439887cd12e237a46d582ab06ee38145e3915509622384471884b10360a0c1a981f104c11cc613e8517061606843e485871c66268c18b8a3f01a2016c092854d0e4710a42854115822a2be238fc1710b51180632d84e10d1116fe2df82d88b9f0cfc1a382d9006216fe1c88c5518560bba28bc517140e0bfc13e4517804a046428b803101321f2441285bf0082001c0d045bf804a04b42d3c0db09aa3ee228bc02501321f24412851711f914e691e8d628a2f135403985d723a21d244fb80610e2e090c99a86f913ea053c22781a1002a38ac17b8a068a2b0bfc503449795ee046c56e427d94ea046c538409981321ec208dc5e30bb204640128178813309f424b8e8502321b7408a811b0e024d443668db10131046e74285d70236045408c85e31d0a1f2447e851515ba13ec39a85168a2b145477d4517822a04643dd85e30d6a29c45e28ea1062e28b452b449784fa00940bc85d90bae1b5444494d084fb125c36e827c89ef201c40183950ea6274213ec7c909ee145c742827d1215145e2eb880710060e543ae89d089ef175c53a830b151a145427b8e848a2b1b3447e8d4f18f1125e2eb84971d0a046e36a811a892f00c41a38497004a40dc35a85d70da21b3457c8a751dbe0aac6808d9a892f175c4448b9b140d123e675895f123a25745d0827b08ca) (ReplayFast.packedGroup 6 0xc2098c33f004a05e43de8c0b11821f342af85630dfe10e40938c5526861ed416b86830d41048619f808d0002166c1a88d1f1b1e33fc05982d9068902ee4b380ba82233fcc61388cf23f502ee000859b0126023405b8023004a05e48698973123a02ec07ecd1f0ed502ee011802502f2024c046800101761ef4263859b21a625a445e855f12e624744b788ef09da12b423283b700b2235c43040bb804600940bc87bd0126023426380010b3602dc3e490d312d222f42b1855f12e624744b78c8511de0b244a780fd26ca00c41c880ba81fb07447f98c2723f63e4c1de88ce81770bbc06f87bd098e166c8698d8512de25a44b98bc711de32146ab88bd123a30542768b8d0176004c2af8563095a11941db81d115ba2b6c65e818503ea073a05bd2c70045024e011853d258e008c29e80931a921f2452687b324ca05ecaaa8e568127008c6ba82330a8203e468c8d6f0242107c5b187fb0a5500de47784ed09c20f1a011c0370ece1f2427381bf0232000405b817900460b242ee859b01d61fcc3f78289043e1ccc04989170c5e3d941d4884d21a6219402c40938bba131c2cd8c0b118223cc490855f0c9a472202cc4c712de25a44b988ef117a247427785631a3e3d2404d80bc804700042cd8119016e05e42ee9201098e00dc01187c909ce06fc02c8093212a0d444b48d9317d222f4144821f0abe158c246884910ee009c7a840938b36177490080310ece2664049897b1302247405c40938fe61fbc1b987331cfa1c4461e8c771676292a02cc0590002046405b81790bba00dc3e484e7037e166c0498999151e2a440988cc12862546c40d86dd023217743e484e7037e03f4088873f08c104c64b9891d1a3e3afc52740938002166c08c80b702f2177490087c909ce06fc04940598002166c08c80b702f2177490080370f92139c0df86d102221fcc10f83730126016434880230002166c08c80b702f2177426380370ece2a3c0988d1f11da2452098c5dd098e293c78e82ef1512037c28a8f7c822304642ee87c909ce06fc2cd897b1302302c48e8c7f19aa2fc207ec1190bba1f2427381bf0b361fbc6c9898106a2247463f8bf080b300dc36880010b36046405b81790bba131c3e484e7037e196402c87330ed9016632c80370da2008c08c80010d8e10541f882211e3e10441358f81132e080c7a186ff00b102de01b84e701b623f4020884081271774263859b212a0d444b789691b2623bc5f488bd0512087c2af8563091a213c43988c5004e13cc1db8dce806f00043e484e7037e166c01b808d016e036c0bc85e50222024c4bd80fd181623043e88563067e42ca049c001004600dc0468093016e04c427380db0bca04643e481bf0b361fbc7c28cd509ce036c4b788ef17aa1cd44cb8f128263139c06d85e502f2046417087c9037e3e0c27d81310512476c4b7896911de32146168bd520aa064c6f786928263139c06d81190f9206fc2cd897d12f623bc6058bd51afe2752088c119006e02dc27380db0126023400087c9037e166c1b9934b12fa25ec4778c0b17aa35fc0888f8313aa13ea088c4e71a5103f60498840816f1b5408840938f92139c01040378f9226b2013c09b02ba04e2011c0010232166c273802701b605e42ee92010046000401380930ece046427380db02f2177426387c9037e166c018803712de25a44b98be9117a24743f787f305121fa42af8563169a12340c7864f109e227c43980a3027201440ad83c30c6100de01380931d7e139c01380db02f2000408c90d3067e1f240df80b701261d9c2ee803701d6478c3f983731cba0cda011c001004e024c36e87670232139c06d81790bba1f240df89970046478c4b380eb10721fbc3f9873306e630f4270865b0922382473c8249055d03ae2cd897d12f62604477891d179602e631781bb001102de01389d3169e024e08c84e70f9234a401082511f060c4401a82f913b90166496882c804f1b5400081190f92139c0df859b004e34a432c804100b2023477d80fd098a03ac47e91b511ee05e43f78e231289016632c86d5180610147e588670d621de43a540278daa1f24013840511921782013c6d50d22000408c87c909ce06fc2cd808d00b2024c01088fd1df63c044a781790bca2ea4380896f1ae21ddc4968d8716b2009c05b8eb080b30464273859b00823bec78080fd098a23f40bc851505462512011c0010232139c01b802302f20b242cd9095108e174a01bc2c90f92139c0df81190002166c66a830d0ba625a45918a5680530094111400194ea00044cb89d6800300a457c903709ce1f2457a870100b21ad436a8a7501b62bdc4858e330172000455185cf05561f346cd896f0e662f1c9328c2f0f4a07a416b827d06ba2b1c01b8929107d000627380590daa036c0bc84c715ea2bdc71980008173016436a8af501722bda02cc02915ea139c3e4805901b62bdc48581791c66131c0988aa3000300a457c86b70c9e1c0481b89b10f9a34c48fb896f12e20f5c1ec82bf058200045e38d571bd220ac47288ab110212c40a087750552256a098c179098e00a457c86b70c9e139c7198701206e26c405c87b518fe35846618a5b0f9a34c404685cf12de0f5c44f9575178e32146178bcd1e9a074c07140b980522be43809037151a0acc5468bc7179e29d202cc02915f22bd4380903709ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1514083811900e200c408889e713ee1e9c09881190f920d0c0a780bf024104c616487c917ee38ac05f81310a0a03140648927071e00540e28f2082831e9c4fb89e72bb604641a8854505921f242eb81211c5604c428285011712032449383e706e60e3c0319087002a1a7c12186ff02c104c62c385bd0b564254825857712d104863dd8127029e029c0bc836b099a161c7a790948223576c08c80710062151416484d311a627dc8f8889709be279c00a8d9928ce38ac7e6901d18c618da083c0bb0f1a576c08c82c90f9247c403880311b62292205dd5db00021f2405d866b111a08da05dd5db00022b2c2a783dd1a5100f63328663018615e201bc2a91e7d008e2f6808e80432d9484640018002153c4b380012bb604643e484e7111a008401180012bb61f24273888d004237cc5264029845208ac7b8829b1cf9008e7c183fd06162772002d5db24fa0082000c029006e04c4002803d0176000436d81a0800300042cd8023004a05e426387bd020e1f444b788ef000a00a405d803709de02cca71859b0f7a1f444b78bc70e02266c16d81e9177e53aa083c0050002008c0128179098e0cfc0838ba912de23bc2cd8b6a820f00dc4e9899729c503f621c8d5281af38541258dc9067502564198ebc807b0004011802502f2023401e80310b36035c04a87d31b0220c204ac0d70002008c0128179006e02ec014803d026200c404a86db09c2196c54c860081af0004011802502f21ef401b8029011a00f4263859b0aaa265c8ac94d112de25cc4778c85123a035a04ac7bd020e03f452f80951601041e552809514a103f615e91f92bb1035e00984ef0c5e037c05982ac807b0014011808d004a05e426380010b36035c088810716d600a40468037004600940bc80010b3623ac5f688ef1906245c4b7803d175203f206bc4e700460094002828b01ae1f2405d808d0b9605e400089970db6138432d8c771c96041c24886f500c6026450980a9028602040e440d7800a008c05d808d004a05e400084e705161d7c3ae8015072a035c4cb86db09c2196c63b81070d0e0cdc1e2814881af008c3af875d002a0e542738025000a0a2c01b808d02f2000408881071c92035c16c4107863e1ef4263859b067e45cc3e8845512de25a44b988ef190a22f448e84ef09da157c2b187d3200a3e641db8dcc81af040c06b81af020e358a088c4e700460094002828b005200d44c680b301860ecc01487c900460c7c05d808d004a05e43de84c70002166c27788eb17da23bc64188bd122e25bc6a8855f0ac6077c3b18f931b9903ee31687d30956340c7f940298046204c69380fb09ee00a40d68b9281f7008c4098d27006e32443a38813123e03ec3aa40299026350427b86dd0eaa126c25c826e800b00a401b80bb024243cc01b8121000a19f401b8023004a05e426380010b360444098caa9006a578453d41118c9e1ef4380888f140a47da002c02302220484000859b004a05e42638005006e050409841519a8213d20a0c20f16490016409802502f21ef43268c910e8e175c6128c8f000a201414a93430dfe1bf43ea8439205d04c6011802502f21ef426380010b362dfa090c111017600dc011802502f200045418a911332569c54781211a862a4a090c7bd098e166c5d487010d6e223c4b7897123ee34c40e98d571bd209ec16083d707b2003441788ab11be213c2ef843b1ae1044605d8037004600940bc87bd098e00042cd87c9011a00a40908767026204445418a911332569c5478ba90e0247e435b896f12e225a46b88c8512c609ec173848902a22132088c7bd098e166c0a0896f12d225cc4778c85117a247460a84ef00222e34009855f0ac618bc1da8111030e227c9b28027057227aa088cff3171a0ef408841418f7a476a098ca9f1512077c0e885d48243048401a84eb004500a605d8029004500f601e8ada824300dc63040bb80461b5401b8260812711646e64037806e37cc01b8023012602ec087d0ff184902ee0118037012602de3ab8b951c323c5472b4093806e008c01281790f7a00042cd809321a61f3419f86ff016e4b9416b85bf1a9a1d5c7af40b78002166c0118093004a05d40bc40938002166c4b9891d011a1f4c31684ab004625bc01b802502f2131c47784ed07aa3214122403785c2008c01281790f7a131c000859b012602340988141102600dc05b896f12e225a44b988ef190a22f448e84ef0ac618bc3e980fd095a026c0c2810f1e9a076452f8a5d0e0209ea05bc0370282008c4098093026200940bc87bd0002166c8ac90d302ea0cfc2df40378262024c011802502f2139c01b8a3b016e434c19f82d922f6360c29c40b78cd6050401188130126023401281790002166c4b7897311de247407e8121017500de05b81410f5a008c0498131004a05e426380010b3605d401b896e82eb00948698f1b067e0e448fa8c548283008c0a08397012604c427387b10db629343518f5b0732056e1669264828304c427387b10db626bc52641318aaa02da05dc7bd098e166c869896f12d225cc47788bd123a13b42af84ad08ca0edc76a40b78176008c04980b7011a00940bc87bd0002166c3e4833f026205049a1935b18aa049c5a388bd129e25a45d44141804a173a098c33f0046023401281790f7a131c000859b0262245c09088eb117a158c0938c55068e) (q (ReplayFast.packedGroup 6 0x1403880bf0a8a1f2408c8179151e2c0411c87b516061ad453b80dd144213ec269926481bb001437f92650f4a054c51883111cb6035e1178764817f19ac00280dd017e37cc4ff8a4c817f1f243358141017e22347c140bf81ba1f2406b81190cd6001411c8035161602fc4cd866b0232001493287a502a628c44868a3d0416077c0ed837324ba3ddc69782d681af0464172876701ba19ac00286250f9205e43e084e701ae2b744ee81411d7226e47c1926502a6027c3c840d78e0219ac002854502f21f0406b87b513fe1ad48308b2d01a20cfc1ad81e9189a16f495340d78ece1f240028a9b172a3ddc0a98ee101ad0376002854509a6225c4698015071a0bb433d8293027d001600280dd010b001c000832a800b37cc002401987e20212002c18501ba001c47e8005051600045628a6f02f245ec06f80f52532199c3d383cf078a00643a48b97187a1bd41028715061645bc5434019800e000456681190f7a0064567400581ba001c00083ed000a2a1c70e814087db0374003800114de3b1c06e8185135a01041f68541068a14747dc43ed81ba21ac0c2c0dd000e00041c883ed0a1a061419543ed91fa576c1c8828b138e53dc06e83e3800e00046f9832a81bb037463f8197149903ee07d85890fa50ece056917a845f0e34117408b8cc21d5c04542af8f82246448a8c8517d238dc3f7823387e2385a06ec6d501b904a61e586a7015a0bd206ec8fd025217943e480f3032e05e415786690cce037440681191d0a05ac11980df25320dcc6348ad9158a0a3449840dd855e199c33487a50f9203cc0cb88fd17321c0c2c380dd07660f8c06f81290f9203cc47e85e5032e05e41b9839102323a143d98c69198624c456243e38e061f2407988fd055e1e943348667032e2e6406e823307671c0c058817316a2390c2e6832f06622e9c17a86f9045e089a157c8fd02521e9c6e9917b11fa04a46e9823311fa04a46e980ad071e0abc5cc923c846723f411982ed0492089a157c8fd02f2203408c87c102521f240798e851ba602b41d980df20f20abc35a85e5032e0dcc1c7838d269648f400a897d12f625fc4c1803508fe2f1c64288c11bd232541fe87351d920fb41f185630ace116c2c9828d112610ec5428cd311750f8e76483ed0e6a11fc1b987c1024e104411a832d07c6157c2c3828d0fce1bfc54244119cb62dd419d43fd95ee53e456643e39aae3b241f183ed94ee29d440a8a7087c70aac8078d0b08ba10ec46f88c5001a04cc427821110a50abe094819711fa13046328c770cb61c6436690cb05e202b41e783c510e904a60cb88fd02521b6c63241298a7a38743e480f3032e41e447e82af07c61e9c4fb866709be03fca33840102521f2407980152626187a1f1d079057e395c12583111eb2184411783990ec90abe3908b7504120f8c3d28e5709ba092c9528e151eb240fc17584010a560abc0f943e396ea2d441e3c7a713ee0eee33386e902860cea1d4ce7308c103ee2c4914112fa26044778c85123a34241ea80fa87332034381438b80622afa1c2cde703a50de65ec86fb0dee37c42508d94868b0bc46dd917a8687206c6ae43118cd23bba186cd511fa61ee2116d0591abe08b217cc221131a395c60880c282af3c74ad280f90c32055a173c3911abe31542d482ee859b20744ca8865042d0b06396888707ae250a0dfc747101e06fc40242bf9cae092c72d4245a07e4b6c1248c2482ab17240aa417982f2091457742b9869a215a159ce151b7a069c0b8801a855f129c483861e855b0d7c3308b951cae08841258e591b290a9e080852c854745cc1f6868d03fe0b54512429b8a5e34d214bc547090d09ee32883ba83a7054c44a81d282fb12fc40b817c84df054c44a81ce84d720ec20b4261902e157209fcd950e3e0cf2025c249048604fc00a8443089a012a12fc70b10350946327825d10ad091618c8a72847f182c4144233866a0cf41b185a8845f0a5c14d8e2b066a1c7c17a402f805e2e8cad2422996220094575422395d20094584421789e205a405e420f92d22fa43f9902a83db19643d3820f12da1b3c0f693c4841f1b3c32c867f0442054c699420385d645da0f6c3eb02a607fc65d41df8df61bdc48384a122a5074e0a985010a0a0f9c0648062839f054c504407d8a4616d40e7807c8397072c4e941cf8b6a08fc3ed838a8397072c8f88a828397073c0e580d1070a28b45508aa51be62a9c36e883715520b6c556825103d2576c4478aa2839f016c0e5cb99132e2a9454e8001155a41e455480f3154620345578df3154e036c5f3864f1542338448889e312fa29ac5e38d571c2219cc1178c5683931e743268c0b11824cac1f141c58f122e8a0dfc395072600543a987131746127c37c832d0fc506864398026831f29cc0128a80830f1f343e88cc104be119c49941618a6e05820c2cf1d158905d642583530f71058620286d319f22e3c72b80ff0a51050603880f282632b340009113161d048624c8b68820f339c28281070a0d044600a861f0a4e498469f85050a0e3174ab2410788ee17440b98b9e8177092c70a8423013901c608380711602576c08c8a43111a2c2a038c0bb0a8a210c8f895db023201c4018810701760b243e481110f4a13540a98da504963ddc7708d16822302ecaed811900e200c43e4810702220d0c0a095db0176) (ReplayFast.packedGroup 6 0x5c400d8081227a1e9406b807f00e6001428582d50f6a4a94352822a821301f406281531b7a135470a81710036066c06b82b30a8a112c32180bb22e611d42358d52817736f470a81710175031604880730e6601f44fb80c513ce31dc3d38143014e053c0a486610dde3c5c19a81090222112c2de896102a904462c3833f02323a1408885c71b26001a088d2ad0ba104264fb89e7018a029c79c40c580e601f46bc409d85ee072a048c07300fa134c4fb809d0122050c6bc409189a614cc048409d89a627dc039807d013a018c0c18d7913ce029a04ec4d313ee01f412180c5013a273a062c07d209601f42698e4106c20d6c121806113ee01cc4f38c7702122e540a485d11e2e0552048c3df138501ce03e8e7d0122090c039854903a501ce03e80c5066e0cfc73e815313ce024403981790492090c2c3817f1bce16f403180070f7a044400a816d0162060c06f92190d360234405811902821f420b6c09100fa39f41218de7018a054c4f3816c822301f473e80910486379c062833702fe018c0a989e7000a0204088816d91ba249a088c15303c602c2062c09100fa39f40a989e70486050c0538063018a11dc2a48506818b01f473e825b13ce029c06240738492090c03991d1250a005424f859d13f9024603e8e7d012204264f3814f0679024603e8e7d012202764f380a70679024604e809108f611bc37c409180fa02748a18090813b01f473e81531e71024603e8e7d02a61e9c03e806312c2198432d92c9018a1744aed815480fb001403e8333034a279c048814f014e096c0a1816d018a02740838b510b8e1dec2b4409d80fa0ccc04889e7014e096c00281a502da03140a1814f013a1decaed85d108864a0437c40c58a920daa04ec00500fa0ccc4f3809102a6053c0538143034a05b404e800704b6198463b832f0396371c08c80bf0df21bfc940806304e60b740aa8f8317e617ea04ece450df2027405fc453227a11bc284409d8ef6127c5d5409180fa0ccc4fb84d513ce19a46e4805f1b6e0694002816d10ba07cc3bd8c91020e024203ec07d017e03144fb86690496134406b8109013a354c18892351cb611b42359391084641e43b28d1103be1aa49374109818a13445ba86ff067e27dc269824b0cd2007c05f807d06e63b84084811127221d740f98c9101233ddc04884e08223001c04690870231042606284d116ea02fc770807d049619a400f80052bb61dec42e816d0302241c0f68f7681af092c02b8610818b279c0a980bf00fa05e40028c770f4e198406b86f30676042400381110846576c1ca8453093e32440624109800a148c3ee820e81af054c3d3866118ee02fc03e8179000a0824aed8395072600540838007040e204c062c0c50b0e162c06b8c18818b072c08480c5232d04260bc80070f7a576c3268153039602c450c894f021215340ce83d505ee2a4482f8a8e840f08241ca820702a602fc0028c8f041e08bc0588eeb021108be27e87b2841f035c6304209840e054c3d380050ef60444a9a8de7041200540d4936d01922d4494d832d0df1082614a956516ea1be2088c0050ef6054c3d3866118ee02fc03e8373000e0554104820f0a660e7c088420f82f204643e0808d1832083c2c58cd523c508260a98005018a035c058866d03520614473415582aa001a103c1530f4e198405f807d06e6001439986ef02da0cec1ca81a926da241c19f8119018a41e4003823902f230642c588f483c7054c0c181090a9a38c406b41838a662d1205fc07d02f2065c00387bd13ce0dcc00280bf0f4a130c0a984d31462134419f917306ba370c399930b053a05b4040819f072a04643f8897b181623040b986111aa60a8c21c846d08d6060c046855f0b16272c717870115f20104207854927d210b20c1c5450c8505ce49b8006817f279c00289f70f4e237405881a9017e05b40b9832d05b105ce19d86f9250245ca0b6cf17219102fe379833b22e611bc236850880fb00140128073074601f414a833b22e6112492d407d89aa27dc03e8007004a31dc3d38661017e05562a2807110863e0a05fc4d513ee01f40128f9a800b001405f802509aa279c5c4816d13ee31dc2da85ab0b664a141f7814f0486209419d8eeb22e63d02083c80d0a4502fe002815502a6041c05f839102e605fc17682ef0b52060c19e4173872240fc62a81730b520bd40c1c293172a089a0aac107017e0e44aed800502aa060a0c2c17f06e1060e70a866904962ef2083c0bf0722041c0f8824b1e2e4cec17740bb9dc202ea083c005017e279c1cc83912bb6054c06b8b9518ee49942a4810681af054c2a68182817f02fc00380d7030a00140cb90790a92081c1c283610e42090c13b823b05610616002872701af02fc0039079000a06145d281ed04962de406b8e06830b061400280bf000e05540cb81df94023d4c3208208830b02fc003819720f203cc0bc81190f82001411081e303c21e9c2619001030a08bc3c881df12f625fc37f8b75118237a470a84d105d6049c2b384390dfa1ccca6a838328922792117c00720f2266c4f28b010d7e29da0c2c0bf000e088483c800509c2196c12d824b03bd02fe05f87c91f3600120a0c96f12e6321448e90f50fa5037670f87cf06a22a3205fc005130e00143e480bf149200142a283dd0f6a19e400284e11462096c0ef83fa817f))) (q (q (ReplayFast.packedGroup 6 0x924612860b0dea127c30a8395227a05e43de804900960cdc04e8a9706ba402436c8092813b00040bc87bd061e2c62046c0310066492c046805b0722024c0418249027e0bba038c0711559024e0008805047e202a048c0011a4a08fc70c408d8e2a391401881790f7a00cc925805b00e7000458c906922e631540b782d880e3000401881790f7a2d7a02dc001006205e43de8e388093000401881790f7a2c64019924b03e22f22020c667266a3ba201acce9035a06a42c29139016100c601280310f7628e2018c00116b5001e67486491836094c333814e800b255c6058f1b0e565522000c04100e601040388005006204b401a8001014a001a01ac0350082016c0248acd081a2932024c05b130e012402091d480b70234020809d0d2225b40028007268600c43df8093006a14cc0488071270e00940bc858b17c225bc6ab8a192b4a01249da93830c9e134c35b8d3107aa270c28387430ab60fc488d4049806a01c402d8049083e301204ec09d014b02ec01a408d80823b2201ac041011a3b2404680cb014a01040388005006200d4098812c806b00d40208efa806b0004003808d0196036c0bc80910126029401a8005006203143d4811b01ae444c58a40d78b121f14505881513a9032e0658179004a0272065c0c5011a02446f980cb0b123d2a065c08d1be603147a58df3011a032c00380710ab2179400280310f8a1b5406282b7012601040488ead101a04647429383126232b41bd82af13221fcc62f918f095a1eba062c041011a2a1c0008007013a20347698a68811b010406280a500b63bac04e802502f22034a6a800700e202340208093006a3bec048858b000a00c460e8969117a25c46f4896f178e1f1435a84cd1d76158c2af8c95026a04dc06b82b7113e195432b8833105e26ec28791cd1039035e048858b0082001453486db151e11cc4478459076e22b2062cdf3014b0104526409d800a00c402080710259024e038890f0082035a042c02502f1010606289d30082024c06d80c5010a027405280db0516056a052c0051a4102760628093008202140028d49013a0d14932810116de0292065c071000200140188c1d12e624740488a55037602343174093818a01040028549008a03c404980f30f661ed407480cb0dba1e9448681db03c2087416d82d701a62db451482ef020a241c406817a81e703144e940f1818a134c4e980e981e2152436d9056818b03a40798eeb101a0312079c0e9004a05e40208091000a3afc4cb803517322034098800700022b2c44794c703d209f493240e9932e04640208071000a03a407985a71d0a03ec41b808b24ca0a2c5a887a52196360c85e82ec81f701c40028031000e031443f920081e703cc75f8071104a2e62079c0050782072c02080e9006204643e18071012241e441b80352696036c4be898102f2179474288ef123a045c07d81d10b1231a467f862f01be02cc0d88555023d03a6002803102321f0c0388041012235d447880f3104a072c1e08035106e0af406d81790bba280c4bd88b11182022c5a880fb0b12131c2af81170872193407486fa81f7084c56640e9846a53345c88324811703341ab40419c3a01045388df32b9d010608383e3000a04240838df306561b546f98041008a022a020c04102f202442c48df302361ea452e8d1f0f620abc07e408b808205e436a850d020e37cc2f287a901d2022c58a40e98122162436a811b0a1a01c428a82af01f608cc28840419be6041c0128041023201c4048811b0a1a001401881111d0e03a44be8c851e15044626c8b9481d3260448e897b116225f464288ef020e009408c85590122046c0028031039658240008c27098a3d3486a91471e92001c08b80e904f62974084c6cd03f9041e26786611be6143459c825a81fb203458a40f380e241e429e886a81e32e5493240cb931a032c8bd409180e229d418b807114ea024476640d7800a2102048c07114b637cc03880d714b603c4048807101ae2b2406d8179098e001401887c501e241e43b58a7515ee1afc52d82ab13622e6457a880d0c9e04645ce837b0e6a37143fb88f112fa25ec4c08ad91d0a355c44f88c1146628846fb8383070e403ca5a82c508c61c1406f88ff110a21644e681b30331035e078807114b620dc06b40f180e2296c00380011592031406bc0711d9d031602d854d00e2001409280d1165a0b6493c8722817720344c5409d901a311a038c0f3000201c45378ec700e203cc0008a6f0f92576c18b8ad714a901c62a288430a8a03cc3e495db023200144b68071130e217c4ee831702262cb483080d124f209c4078850a80e325b44c380f30f92576c0388f828127152436d843281234484633407d8dfe10e4732401b8cc2092488b8cc91ec5001600d807d000e001400094c680fb065c002807383960274b0a4029876e024a00dc00500fa01cc3998091018a130c26a817902a638546de8171024e042400d810716a204648008d530f8204ac21c8fd912f5006e03e80c502a6135405d81090122001c04680c509aa05e43de807d02a636f470a8127067e0acc26180730e66001400d880702321dc44bd8c0b118205cc07e8566803701f406281531c2a45cc08484d51b7a035c0b887a500e6001400d8e4508f220943ab85490a160b5401492a48037152403e80c502a636f426a8d531c2a) (ReplayFast.packedGroup 6 0x644ed808d000a39140ac87670036162c4b7897312ea23bc61b891d108a02c44e08b05157e298c1a381bb0762376c568862f0c6a131c45180670bb611a41a188e10542212a058c31b14be33ac52e408d8e8e0dcc405861b0c323c6400287a680e733ac52f400580323914062809900760094334866700e6262c05880c90182031c43f808d000a0792058c073131619a433380b12526274a058ce450cce19a43d280b102e201cc4c5800105b24f12039c7471c8a1e94334866701961b9c3c180730c32035a065d223027a01f605880c1018e2932039c0010f0a1ba433386690f4a1c5c72280c500761d1c00a807316322f240008b19072e03fc14f91d700fa41a2039c0150cce19a400c8e45013200ec0398397043101f606382dd02e202c2039c0010dfe199c33487a500e62afc55594d3205a0c040638127138a298a039c02502f21bfc014c01b12de30dc065401ba13a387c55b40198e2a391437f80c5013200ec3a3802502f200640398b6702a200a43bf807d01a6198400d407d80e61d1c7228029003203145e4407380021c5472280730cd2199c37483bb02860cf48b98391278901ce00c80991c8a1c5437f80c5007600940bc807d00e62f24069c0310196255c6208c0b0f9a037470f887f1396034c57b864f0d7235dc33840cb86062a946758aa680e7006404c86ff018a00ec3a3802502f24b6c1c881f11b52271c2eb877f019601cc06d896f190a30dc17780df1d1e03a2039c0c50e2a01cc72240e995b633ac64b40db80621f3412d887e81970e4471e82ee80fb006404c86ff018a1d1c01281791ae601f43558cc907e22ecc0658dc70d5e202c0d585d705de036c0748e35254503a601888f718161f345e440db90fe054c5ca40cb8e8e32da03ec7470efe36a44018e4d100a06b424f8bb31a5900660008e450e2a1bfc062809900761d1c012817915f62c645828e1f12de321403e80190c9a193c58680cb0da600043a3809913e2388457040cb800200ec58287471c8a1c54012807d0032193c586864d16ce05443bf801b8036329400a407d800200940bc84c3099a2b8401483c7000245cc9e240198002031458c802502f21bfc04c8afb1c3e25a445e8e810e2a3914018874723ee00640a8878300522aac15a8a9522e601f44058dc701961bac06bc4010951032e19d81270aca10e45d983bb0df901f661287ff1c5100a696d8245060a309200cc001018a2c6437f80990062009474091f702f22bec70f8973123a25a445e896f190a0c7c72281590e2a1d1c57089f1007e158c09380a300520e446d48c55067a1dfc8b986e900322c34316851108ae0fcc6e6401980022a544f88ae116322bec018802502f2006435540298002031458c803b0dfe026401880251d0247dc0bc8afb1c3e25a445e89f10ac6028c093874700fa00fc4b9891d12de2f1c582831f1c8a056438a8aab056a2a548b9833707760e54014928b161900a60008ae115f627c401486bb14f900a6014866e818b1c4c679880f18f6031438981bf0e8e00940bf836904da099c0e2926d0cce331c94340c58e26203c0df8747266e1f8c8ad9059100a11bc517407d976601f418840bf868618b205dc70b02c902be0188b0f155a148458340a59182158c60581c917c20c84461409d804a198467a81ad0c16291c14a90e71ec60f2442e4099800209849ee826116510236000889a80db562460e8ea280cb00c4012817910fe1eac4ab8bed181623040b3855f098e3074569404994c60c5c53e403b8cb61d1c38886f5009200ea02dc1872661012636c8025009211ac24a809908a50126999878e807f0004012817915c213344f8803116323a042af403b8e2201b2019d0490f1d00c601881790f7a492c01980491e2e1d5c1ca806500762c1c5b0803f00b601c600f90cb107d00fe01881790f7a492c02480331e2e0e5401f82ef00e100fe01880332496012478b8395011a36f40329219244600fc1c4408d806200cc92580491e2e068c0a480010062492c024875d006605e43de87571e2e0e54032803b160e2d846a9913d16321a340ed81ff05ea521a032c7a50cd2199c0a48d788077000401881790f7a492c0248757161e2c643a385530d7a00cc39993cf155a20fc105803b1435012604680490cce376437a40498002019405285d7006205e43de809d160e02340248b190066492c3cc8b81184a2b8c05784d70dea2c3c3d28ceb12aa320c28980bb01be46f455640bb800205e43de8ae316321e642898d1501be299405880c3290902be0008031249600cc052806502f21ef45c08c251632182c24f86150d360e541778bc880cb000405285d7006205e43de809d160e02340248b190066492c3cc812700961e943338661014e2c3c35c80650c32309430382490df210e405f887f0f564cb42b04065800200c40bc87bd163202745838033009202340258661161e199c0528ae300ca175c3cc894b0a25012e37b804b0de9019600080a5034e02740468049006200cc92580af014e02ec30a801500ca2d5c31d8249222e18f431c85050df2283c1b686df085902ee0008049014e00c401980df02f21ef4052808d1632127c37c833306620bbc55682fd05b22a5a052c001006200cc92581790f7a4b6c71c409d800200c40bc87bd163200cc925809d25b62f2204ec031249600cc046865b0dee)) (q (ReplayFast.packedGroup 6 0x34c4e087b906a60eb46c24019800201dc7b28b0d122e198460587cd0fa21bfc00c403380022b442cd897b1302302c48e87d1075e18ba00dc00115f62c64568859b000a2c544e080310ece2b844f884c501a648041c5801b02f200ec1a9803300be115422487b917762c347c4803f12fa25ec47d88ef1816061c008403f933e0a24425403b898a166c3e88d8512de25a40dd81b711de32145f48c2d09de144c7cc8c8905120762019c0010b3627049b8835317ea0dcc3f9894912fa2604477891d0022119431684830685006e262859b000a2c543b380eb133e1fcc00d88ed12d224546a287d0803700042cd8005162a48041c5876701d61fcc1b991410e661e4414484c513823e241d4869519e2218c58280590cb61c443e88019809636fa002c7670e8e00ec04c80c5000a0064019803f0035016e01589b5137226944d486b91a75006e00087eb1276009443f803102f2016c4e08afb16322c145868ae113e2006c5688a7d0196193c06986bb061603043dc881d1f4621c4669886507160c4404b80a511d62fb45e18c83122e2f4c05f40a580022b444f88afb0c7e4cc405e83d71a3e3fac511405b804a05e43f593fb251e1eac4ab8c4118fa257c48e8c0b17da21fc018805b014a2bdc56e8acd0bb202e202dc05b15950296947887f0062303c1a98355067e1eac4ab8c4118fa02ac6058c1d0f9a230449d870b0c9e1ee42498871014a10e437a86f90cd2199ca6682dd0186029a052c55f0aca0644909403f93ce029200dc0010cce1bd42268439003e00c40128b19007e006c74088bf0096371c4b990ae814b029405740ab92ae302c06e87d119aa4d6c5448a8d2b4e02ea052c03b0132031400c8033000a1d1c3b380a4814f00c49df842b014e0c6c52b40a7899a176418d899114ba193c67580cb12ae059497640a5800200940bc80a709ce00c40558afb16322c1457089f114fa3a0400084cd0c9e2704064809701620c4447b80a5157d032626680cb0182034c3dc887101920fcc88588f7190a302c4608919183a158c90681388193207446588ad07b603247d391911799034e1aa81b91b09032e38592ed1ae2245c7d640c9915a20741a188cb0c5a0f6c30e89188183419459e8f7481633a3c26680a11f261e8c45f8562815700940bc80ab27f6162c59a40aba7f64a3c0188025181e0cfc59982d7299a1bdc3d28669040a19b499740a78002543c586406795ee2c3c2c5923680cb33ac89a4033800a031401d8747004a00cc041807f244a01940338249066a1bdc37c866708a62e040308423014e081416d40678002019404c806d1e3a338c00080650e8e031440585d700da02ac78e803116662c6455f806714c502be0008e9e815700940bc8099018a02ac767858b1de502ae04c80c5004a21fc2c38033010600143a3807f244a279c29881ce80db2ca403940658066020c002874700fe489478c80c5004a0e4c91a828f27a2199c229939908d64c443c787ff1bfe4a4c6b182d9149900ce01d8747184a202c0198401002a06a40cf8065083a107c6ff84d3176e5334091806c80e700049ee406d9ffa2932032c747184a202c0198401002a06a4002802500ca4904030846b182d01963a3880b1b8e001437a86f9145e1e9413184190f1d00ce3a38c251016001401980650622371c72b852d00da199c0558073097212a2039c06d000a1d1c24a86f30f1e413c50a406d800a1d1c37a8b9700e501960198747184a202c00280c5007601b41cd91ef276e23e473f8bb70f4a533403286f480db1d1c40595a5015e01b429640af800a1d1c3d28e571cb61bd41208073892a2852036c0f916660122019c747184a202c4018019000a03143c38033003e19a418886f70dea35340f080652b4a48ac17880f90d462932024c00100910196612880b004a0e6c8f793b711f22d8c229853f00be4e647ef8a4c806730944058e571bfe149447c853f002a12a4226802981fe274a00cc0050032445c3a384d70cc2009465b86d31cd6371c920846b0065006600284d708721d1c33086f7018a026401281790296370414981e100c2490446486b5044a006400d87ab12ae302c12d887f00ca01b44ac401b8002009458c8abf1d0200fc6218c1c8033309472b90e51015001604c80250e2e006400284310efe33245ee8dc11761001600c86ff018a026401d802502f2001401489db015e4efc4ed80af0036162c4b78993186e0c6c03940af800200c458c8abf1d02298c4f88067868e2912014c001004a05e401d8099018a1bfc00c800500520b847228031021a019c4e08afb16322c1455f8b0d1d022b844f8801b068e193c26692ed1b0a25bc4b4889f110e23dc0db82c51c6a3a3c046c0ed07e620d4436406780ce006c4b78c37251e1eaa033c15900622b0457e8b0715c625645878ceb1742133435c864f12aa257cab084931906247416283b508ca22b453f402980ce00a45608ae3099a02ba033c00100622c645828b0d1d022b8427c864f099a47da002c0010032391438b87150dfe031404c803b0e8e001403380b127ba000400c87170e2a39143a3808d1d3902c60128179016200a45838b0f155a03045d083d51f6a3c42060cac115a6131c05740b19d1a023607c898b004a3c74066883d0ffe370437e92410a5a334472b406780020314a018001004a05e401d80990dfe) (ReplayFast.packedGroup 6 0x18a09ec015256e04f2180c64f0e6a3c3217ec4c70f56162466b42f9834a1bd2173c14703c90ad60d98197056706940e281f28563066c0f942af905622ea151c14702f10a8635f86bd01ad0a7e0d3818718d50a761f9882a85334ab419b429590662392136c1ad04d90a4e0a781e4851f12fc36c8df50f290a2e304851b0c850a0e00f86630816395c1e941b3835606cc031427d829a0cda13dc1ad18d909e668f80c884ef157c7f5862e84e7440c59b426d832e07ca134c0a50b36042a131cd2b09d900fe5f48c2d007d09863d0879b0bba3a543f74253933e30cc427424786be397461441ef818a213c023881b03de0d220d1c1cb03460052122c4c70b12206468f423f9e3a089441e80f91a960be2119c6d30475077606f80f91efa025a0dbc1b9036e27820dec12f13c105061f983d70a3d04a646088c3168e0b0c47f40f392ae25545f68c8319fe144c05980df05b63d6c178406b80ba1bfc044806a816b02d40a4408980fe020c3af92251e3206f2035c00500ba1bfc119808900d6262c0798f1d01f220f459b816b0ffa329a079d3b50e0202ac18d8a6081131bfc040c98b04d2309440592db2b4a02043d28e5b1cae1bd46a682410886018ca0790e08103202cad289f70f4e199c07f84010a5901ae612800504660224040875d25b603cc094806b0dfe396c72b824103ba370441e8ffc80d7029403593be8253134c04ec9f702810226ad291190029017637f82330cc21d5c37b805d240e0e5c7e8824702522e5202ec6ff0eae1984002809d005a36a41c8804b18520262016c6610eae1bdc26b8005010a10c404c87a7079e00b4ad2820701120bb2016c6610eae1bdc26b849f25ee110c24e924d21c2096c02e802c813b1bfc33087570dee135c002809d264a182c048801525b612749268d4d13e502763ab88112632027469240ed890613341fc88d111aa231443780ed1f263bc42b0423b880a33e45c3421588be06dc3158629109e128c2af404387ee234446a882f042a20ea017c80f005e010c61242398b22131c8e542358f56164459f42339d1a010201ec6590079080e369898905e20bb410186590cc64df2117c7ab12ae2fb424290a5164217e2115c76f08c61dca112c83d05323c7210fc1c30366190a065c1a503e501c62f180ca809f196c038404d809e01320bdc6bb02f5034e2d080d2843b1afc510404b8622012a10cc05d2021084e2ac8622841f15642e8420d8ab2187a00ec559003908262ac8dd2840f156422941798b0605e20f9c57d02f107962bf8178829f053c0bc41e38ad605e20f0c5b302f1077e2db817883b316ec0bc41d38ae605e20a3c14702f105360a6817883a315d40bc41cf8ade05e20e6c5b902f1072e30981788393180c0bc41c58bfe05e20dfc5fd02f106ce2d88178835b16bc0bc41ab8b5a05e20d3c5ab02f1069622781788347183c0bc419d88a205e20cdc44902f1065e67481788313136c0bc418789aa05e20c2c7c900621f420c1c7c1134d060635b8e1081971cd434740538b3e032a026c04d00a505ee005820c82e71f04230416f8b1610220b6c7c10751059e263847082cb0a74514405b80b60312087c5430695009601282e6816f043c05b415f8d7255820adc5c50859038e62c80e282ab1f0410f41518cc212920a5c7a51d2505260158994828b01848214143a68a025a0a0c039080d04fe3a78cb6827b19847b1413b82be025a09cc71d092104c632f83fa82571914062412598e20162091d32301910486595804082371f7c01841198b0205e208bc58502f1044e3e187f2800300042104111800227c2023c001008d042e0008d66821300044bb4107800246b2082c001298503f6000900681f70004adf40f3800224ba078c001115103ae000939c81d3000474e40dd80023e5a06dc0011041035e0008a7c8193000457d40c58002270205fc001104d02ee00085568173000455540ab80022c4a053c001104502960008b1881330004414409780022b8202cc00115a101060008a94806b0004531403380022c32014c0011609006e00086de8033000458f40078002006c57d8b1915a2166c0028b15006200642eb85dd02f2136c00387330e92359c33a814d06e616142bf88f508921bc4189818926e1001e0008031000a2bec58c8ad10036006458a85dd02f2136c2f485e70bae166c4e0800712de25a447788af00662afc6b3837b068e00d40208127183616142bf802908920c4c0e6806302b2016442782790e820a0c00a8b0d064a13e40808ca080b321cc42a813b013613ba020c001157e136c19383290f420b14161828309da31dc02383d7160900a626d858517f215fc224831300c6031c0a29293005100d60008abf000a04b2019c4db008201645b480350066189a02cc669062239c41258b97028e0cec02b92d080672da401a8313030a00ca020c4db0242126418980350b0a11245fa9173006500d60a38041029d00ce60d956517f200d400a400780022bec0028b150bba05e42eb801b16322b442cd89c10062335460e87d1152a0e2c1a981210932109c1898b052862242413c8007002a19d40a6810b006900660008ad10b36001458a9201071600cc64487ef0fe61e44555873306e6395c00c803f00b2115404b833f2a223c7463b8179116e131c06540978002166c6c281bb1e3a298a02cc0010fe6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc39a864f0616010408c80a10f82131c1c58dc512fa25fc5e38d57113e37a462b820b009a20f407082c5098e1cd46e2897d1aae315c4a8897f1bd225ec4608bc7059604ba050c08b0a6e0d7c1c480a1020a37e430288790a4a03e472f41078316014429b83332a1a0c64181806d1d1a0464a528a6f098e022c53c864f000214343128735020e005c5368dc512fa25ec4bf8bc71aae227c4608de918fa04d2083c08b0a6e0e240508df9071a00e429582eb020d04d64a88c57058a0b2c026812f829604bc2f98135168d052e3e085f10912157a097c2c50586086c02182a50772095c0978350823306240df81f30a4e0674a32408b811604643ad80388287101472a411981164c24598408b8cc2022a083c5370712028441e838d003601143b284b7086902861c480a1071a00e2050c389071e0e3400a8879096e100407c84a906da041a045c40519f63f4472b80390461014658d86250666028400b8051018a02ac02c8029012e0e2c262808b1b8a25f44bd897f1aae37a400080e901ae0aac18b8d0b0ee608ac01a86ff023200cc3278387201e52d446184b1058a0a5208cc0d70cc22e5408c8209131a030c0a583cf06ca0dd416b408b80a202ac05083330e661cd40198661061601045ca80d7062e00d40458b5124da1bd408c94cd079e082406182da81c30c5c01a40518142038400b8051288a0aa43f84051866601445598dc512fa30dc0a140518552005c312908b1b8a0c143f787f1157a26842fa837f0d86212c3d588e112ae25745f68de9075e014425883ab0ee50386a8680a101c2006496087ab12aa2fa41998faf0f56255c4aa812b002e0c1445985ed0bea058c39a950e82c7131455e8b0b110e1d04327884f118623141628859105e0f5c44c910517410386050929f055200041828691002e0ccc0b185ed211a282c144836b15621cec19088c501c1058e18783050666062c19088830e7a1cec0d6812b0cc21a44399862503061eac4ab895d12aa31046f48c8306360c0c349816302b2018474641639096238445d839507b208bc0b1867680c32d44149806121c1058e337865303ed02860b180a101d1095e115837681430d8c199816300b2025c26280290156031418f82c904da095c3e085ed12fa25fc6428d571bd20d9c00c803318ae0e1c18081d505c60b1c05090f486d3216442780a3118a24d21b3c0ab0cc204f437f8e0501ad0d8e0b180e902c6025c39980ab0e6a00cc1b1866116fa37741b3897f1bd225ec460897d190a23bc2f6833300b2131401480c5063e18941af929b02b200041b491072ab200d21b4c7c10e7a1cec190884b10e606541ec858f08b6009c2794367866642341b983bb01d1058e0b18e8c86c3066c23e416382c60ccc12b82a992fa09ee61b827580021eaa12bc26d0f821fc41b992c91bba0eea0c1c3330611058e0c1825702c654bc6e8895517d21cd4a6a86c30e7a1cec39a831f06c6055419088c5254203860aa87ab211a17b44ab895506fa2fb44608c8301c1058e199816284af060c39a833304da095c3e0827b15b62c042f68661027a1f6413a800126ad09ee0c1873504da1f04361827b18da04f46ee866125922b741b985ed26ad09ee361833316a232a41af831b05b203341b48373048d09d61b983ba830755340c1826d000209d2136c35f035a09ec136929b0dca051c19d418386664de45818acf0e6609b43e08001030509b61af81ad04f64a6c390814704da559472481c50029060e56f87ab12aa320c7c58be912ae23045f6835f19ca0aa458587410c9e213c46281830dfe0d9a0c1cadf063e31b413d85870bda0d8424b80b103050d9e6d78cfc85531a441b1826b06fe0d820fbc9031b560aa40fb427595be1e4c3d5419591c20e6209ec35f18da06541bc4119835a0be41c990e106ce0d940cd9257027a072417f81190172479c13a8e00855b19841af82ad0f4e314472b824b12550d8e33081ad073e0e6c0e481c516fa0a4c00a8363028e55921e2c7db05b10eee1af9559048d0e6e3ad875907520e6a1dac94711761dba1d7c8bb0ad90ea60e4801481c30e5c34980e11e990dde1bb8772873f06b4330839b16fa09b21cdc75b0eb200540a6811903361b8c95740178f86005a1ccc8bb07290e5e2638f34872b12c44a38774860b17dc6728a0b002d0a4e5a8830484db06b4136819b033a4ab40318293028e1342136cbb304d90e4e0d687e683e706fc0d6818903e50e2678e82468527065c14940ef8cca0214885801307e2037c07782210d65038e48980e2870b18bc31684ad095e06da0dcc1b90b1a327a1c1c12d071508365ed8d65080a3dbc0808cfb041a03fc02289de86e3066c0bc832f865e05343a44333866603a41998e8c86170c2c06b40e181c2060a1b5cb1706f62af21b4ca57211a299a1b0cb17211a2b7a1acc2070df90d5e8a087ef0bba2b621a5c34b0c590d463cd87a10ac90d2e2ec85dd15c90d26600908d15b1022605b8081811202021a2c9e711ba0b7219ec4d30a690cce19e833316650d0e06883e706b10cf606b8317006a0cce59680d120c2152c13890591bce1eda198c19b0df50cbe0a3832b1ce2053a195c19d0cce1bd2194c667029e0cea193d4911aa600540cb81c903e508660d282191aa60ad2190c73d13090be6330875905f10c1618286f486271bd45cb83058336) (ReplayFast.packedGroup 6 0x2d2074c18918ed0196006804d00ca0184a6940b59d1a018636c81fc801b018400680e8811b0624809400d80c20134036810307160b840148b150e261d9c00b833302d200cc32780f7016a017c22a81cd033600340c4814302f2068c8f393d105dd00361bd8113130224744be80330f86016406480c5012e03ec26289491f120b1416183f3001a23a425988cd0c6606ec04640f7822206243d389f70cce28d2046c11312fa321401987c300b20324062809701f613144a48513058a0b0c04640b580c22c54026806d02d2040c1c5801706f6044c4c0891d12fa3214199805901921c4c82c90e10b0e076413c8063006a07740b582d713f206741ba4065809a1c4c08c804d0e260cbc95684d1032e019405a8c3504920ca491a40b5a55a0ce412180b50fcd0196389832f255a54cc07b4061a94a013403280610206527a030ce8d02e60134032831902f629dc3e1813d0d22013438986b919d64d5c4aa85d717d23714399832b00c207640e687dd00c60b5c4fc8b3282f7040c53641739d1a0134a8781698e261d143308b950dea07440e78061a1c2017c0a187a500c1040e389832f020604660e6819b06e2354c0cb41039c564ab426883370676065c1c78243002a018c0d281d9054503de0a181e5016b07640314065a6be3a34026817300ca1f0ca2d4065820601340b99135063a255c4aa8be91406005c199804d020605cca6383c116f644d4a2d80f70e26175c2f1950904a602d42f385e9107623544618303154a2674032885512ba2dcc0bd8a6a816b218c164879f0f420af416282c318de2a944ce882f0312019435c83d70286255c0b490e117da02d408c41738e260cbc1af8c6d067607640e695128207013438980170e8a198417c907506561bdc0cd905921c207640f181d305260c4c1208265047a0e7416e80150186358c08181ae82cb247445141638b322e0a0a4c5890bba1f04600816d02aa21cc05f812f922e4b6205fc4c717da02fa090c4c7180216246aa411b819201642c484c70376091413c826304ee02cc48b83d50872230414186d3080a2d1c67c81271cae095205ac58703b2073427684ef00c6093c05a411997da230c1628216817f23042778027168d01c64c48196809b005c05f804d001e0484074404d8242046c01981190666016405580170192031458d8029003201c409787c10b12131c3f7830112fa25ec4bf826101462f1c4778d57030223046f48c5712a213cc2af8f3d009a07540a5815d07722732097c121002e02fc09e80e880e301c408d8019024200a40198119066601640558017019202fc58d85d70bba179c2f4813d03120104097838b028605240ec82e682934ab400b80bf1c85050e0e682b0825f193c3e1837b1b8a0adc1a0897d12f625fc44f8bc7114e355c4588de90992132c0fa8c57064a3cf413f81ee80e3048408d803300520ccc02c80ab002e032406280bf1636025c0888815027a01048a58071190a355c17b8f7d18ae02e406f8c928237048400b80bf0236003c074411b8242046c0744119802e02fc399812f0231046e3488119024200a419980ab002e032405f8b1b22b6046c09e85870bba050c4c0891d04f200d40a482ad047e01b20a4c059098e03242ee897b1182157c5a3897d11de260448e8c8512fe031404b8167072e228c1a58e370c5e13b42568f93128e0ef410a8eb1113e0dfc0eb4143802e04840648b1b017e04f42ee91410fea025c156838a8233048408c80e8826b101467d8b8682330484055801716361cd401986610e660ccc02c80c9017e456c08d813d0b0e131c2ee811912f62604460891d0abe09e421c80350dea2d4402b8d5e823304f42ee811b01561cd40198733196202e45ca813504121fcc5c2837307164b2408c82052ab904d672b82210285048600b80bf026a0482097c7190fc22f5c0bf865b0dee1bd41338ba700c50486746812f0032005c05f8b1b066604f409081491f5e362a0a4d15b0b0e046c3d5895512be2fa448e8f650291048600b80bf027a046c0978b1b06663ccc090895517d20d5c6e287f1156e0dcc1be8389154504be00b80bf025e04d60078e8c825f0aa458d81631b8a05940978135157104be0b1812f02e6062a0b2c0171636058c097818b017e05cc56d914102c905ce00b80bf16361b0c6c58165827a3a320b1c12f0306062c00b80bf16361cec0008e8d02931eac4ab88c122b6046c09e8587133e2e142ee82fd168e06840b9413da2b607640e690591c8504d61568e8c825f005c59a412195f22cbc57b411986be1f8a00bc01702324af40744119802e4af4746410787ae052441988ff0b2627645a34051829a07240f2401780a201b408c810702422c54055838b0066005c1bd87350fe225fc4c18de9108a03a438c81fd0d6a035c18b82ab006a1dcc11684ab00be170c1f4929b1e6245a423e833f05aa111c1d8929903620b4a090c05100da0464083812f29260c3c7c28120825f041c32d8719166608b402f85c309760fa48b4847d2196111c94c82f302ca566a090c12119523a6208cc0510e32196c09e80ae820f041c32d87190d9e11047b983e907c20dd41e68206820f06b438c80a10726196c36784411ee643a41ba8177172a065c0e8841319f1028625d83e906c10146312833300a2143429b8001020e031458a80ab00b200a403682e10116)) (q (ReplayFast.packedGroup 6 0xb45a3409f805a027a077c02d1f1103b6016889e81c700b444e40db801a3332065c02d18a502fe0168c88817b00b43f740bb801a036a05bc02d0ac502d6016855e814f003405340a5801a029204cc00d013102ce006836e816300b43e640a9805a1f3a04dc00d14fd0256386825e8113078438a83708103069408b406b805a302c1a686b90c9e09743f6885710a24402032c2f9164d018637f86610e8a1b4c140405f8e8a198425f86d30ec101360168250807700340168b1501920294088803b012d012e2d1870e808700b43a082848083164402d802e8063051c722832e805f1eac0048956805b003401840278f820d5a00bc1890346032c0f2814d0029004e2638e46801f11b4103400d815e0034007801300da02dc38c80808027003c00680850666005c02c84c7059200a401380c90b12004c01780b700d60064019898b01021f6c16c802d05ad004e00b8072801f0ccc006808500da009c00980410e32003c63b89c70412089c0214041801a001400680170666016401380850192162400984c70cb2016408880c90d9e1834345805f045a00d405d804504c60f547f44013801a0214199801700b2009c0648589022201b404b84c7018a00a4020838b0f8a012c01981410c9e035c35d80050156004c02688a323f63d2425684af00c21c143b483850252084482640618c9e01845e38c8501622282030c9051282157c702843b118a26ea026c7c50b12131c1648919122e24544778c8511820b0427780b11d763e1a009c64f0b1205043e284c704c6347c1ec8919122e246c48a8c85025237a4443801307ea1c14071404b80da009c026402d816607a42778925177d005e00680850666005c397806d0e32196c0078c77011208244e3802d2196010e02181fd00961a0c1f4905909fd012e63b865b0d4220041e7824d015a1bdc3fe82f480870d7c0128a10805b02243ab802d09ae4b6c1af849f1c92185200bc00d010a0ccc013800500da005c57a8acb098e09d42c4895717da13bc059806106660034002806d004e005c5658275010a2bd42c484c7138e2b6c026809a802f01b40068005010a005c02584c704ea255c5f684ef0166010c030c98b016e0f14040404380c2012c0068085098e005c002806d004e09d44ab895f123a25544ae8b731bd2010417089c7009a006403280a9098e1f1444384ad17da13b41eb84ef17960e5c64188c111460254327894311860b14417884f13760a1c1da81b9008502a62638ab301371764079409595ba1764885801323f632cc0764065822a03cc56f40618096003404284c7002e0014036802704ea255c5f684ef016625745b98de912aa0b2457c86c300c2262c05b806b01022bdc0af87db175d01860068085098e40f40208ab7110e001457c8bed09da0f5c2778bcb072e320c4608ad9009a2bdc3278bd30576250c162883311b610ec2af85650bde05740ca404d8082003403284308097005c0368041004e003400282c9010a1fac1998ac9159e049455887ab12ae25544af88c1123a012c030898a809712b464187c5134a24ec56288870bb2442c639862d0abe04dc25783b90129005e0368027001a0b24042858722b6012c2c48017016e01ac040804d15ed005e013800d000a0214025858915f21b0c199806d04ea010455b84c7207a25544438c8312ba2dcc6f4895717da31044d8858f0b26161c8ad82c9051a019457b864f17a60aec162831b05820b3444088e11176005c5aa4065801a271c020808506661d5c3308b95005a08243ed872116a2093437e83cf018e2872025c58722b601b400682c90fd60ccc02584c3127636cc5ca89f700d602043338acd02be1f6c5a880c7175d012e1998027001a02140368ac90b1a161c8ad82c90096018605b806b01022b34026c15f0fb636ba025c06d00820ccc5588027001a001409287ab12aa02143e28887190625745b98957159e2b244d28ac50bb2442c009804b159a27a45e983f31186123c16282ae8097021488583f1172a03bc0168315079e346c05487db05b90106006833306be0e440128246804f003440881c6802f12c40fb400d8666005c026800d00c2009c06480590b122c543e085dd008200a403287c10bba2e14025838a80cb131c4be897b11de2304276855f07aa10e443a404b8cb61c4c3f787f30e660dcc032804a80832c5402080c9018a0e0c2c487c10bba0c7c05a897b1302059404d40b5863e16243e085dd02aa1fcc097809b97da2e345f684c709da0f5c1d389eb017d012e025829880cb196c392406180ca003c32d800d0666009c02c84c7162a1f0400b80c90b1217740268061071607f45c289ef12f610e46d34065804e00a40068333004e01642638b150f82005c06485890bba0b24030838b170a27ec4be897b1302059c47788c1123a13bc2768ea9168e157c13c83d70136120421d80bd10d2237a030c00d0666009c02c84c7002e03242c48b1506be2f8c4758b6a804f529418c800d009a1d9c00b833314de29d426387c10bba1624013837b170a27ec090897b08be23042af83b7090210ec5a984b2804f16242ee84c70f8201844be897b130223bc460891d02c613bc276855f168e228c31683b711b2009a030c5890bba131c3e0815518020a243f78149075a09ac2468276801b013400b800d00ca040c030812d0716013400680650206) (ReplayFast.packedGroup 6 0xcc2040c0af00060cfc8b984bd000600c438a819b06e21e2c08b85870e66175c6c940678086000c018833706e60e3c0dc80150bae0202021c0af00060cfc8b981670e2a161c1b840039666010c05980670316000c09880c6800702bc08180430166021404d83090b22059c06f833f040207fc00182fa824b04fcad2842e820702bc59480b3141a079206fc0af008602142c881670f560cfc4ab82df17da1b82059c043010a026c03380b306121644094827b12dd02ce057806700022ca404d804301a22cb4830898d03f6475c0b980b325c6138caa580df0a8e182c79040df808602146f581dc8057378c015802e8007000c174408d83ea1eaa033c005008752ec0218b291666037c50b80670612026ca5281f30d9e4a7c262837b011a040c2c88100811b4234080404380ce0c24046818b01365294a8780c70e6a010c94f87ab02aa04ac4ab895d12aa17d46058de917d2050c0d781fc8087026c5948b330072010a06fc0af16525294599808d024208fc04694a502420004033809b16524a7c3d5895712aa302c5f48c83025207045ca84c3032e088417682f11c4a2d7406f8cdd19f5048604d83190e51019e5998057015e2ccc068898d015e2ca45999061165a09c4059817702e6034404d808d0176152c6cb850b084a10a4325898900cd03d635e92fc81b712d4367840307d2056a063c0c725f90336269829a81531eac60680a8811b2ca404680cd166602bc01e86d30aa203d2066c08d019a529406d86cb01362ccc94f815300ed036e05780cd011a026c94f94a5166601dc068898d0442080a066c08d16663c74112883d1c4a352c1108e5701f23044106408d9652023459994a500724a7c03f809b015e543c59980db142e048435a86c1220637d425f85510e4a29b403182fb019a070c0bf82d30c864a642eb81cb0dfe480a090cb3301b604343b3812b063229bc01780a081ef175c10f40dbaa1e4a3c09587ab12ae25545f48c0b17da03dc18c816302d229b45378a77109e42740ca809480ff02bc0689061165a151c14b898d024209c40b981db25d2018c0c381c3097e0bb4321807f1a9500e605788a5044a3c7407c853b05b60b5c01c83a1033e467c293852b019a048420d80db05150236046809b8632026a046d4a500864a7c0338077863201ae53a83a514dd019e59981e5015e2ccc8308b2d02e64a3c0338187265d010e0578b33041e22941128f1d1a9602340e9804304e60b5c35a833f02cd010e947804280cf02bc3d5895712ba25544af8c371882302c5b98be9123a31f403b806b260a4182021c1d30f56255c4ae895512be31046058b7317d2247463e8067042605949f295890e1a1c2c739804303aa04920b2cac302ca307203bc31b02d6299c03b8a5a838b07141d44041837201042f68ac480d7302c57a8ab703b201aa03bd0a918163b4452f899114ba01dc15c41cb8db2384a035caf700d62bfa0c4c4050312072c1534213842e02c20e9c59103a508360578f1d107a088452380c3281504c605780850d9e19643ab81391c9648bc3558dc108060ffc1ac4101815e1b3c32c8b95032e08840ff922f1c9e04c2038c0711a65020e2698bdb01160404676820c80ff020c03f8212842f16441684215815e16f41a180628383164456a8ab11d662b1207ac1d11312070407a811f01860ffc46441f5981a07d20a9c0af03da03444c4898c80af02bc1f580d10a963ffc28581530dda015c8dc4211937a00bc56741dd825207742c58af922ba2bd2034c06915f107960578b2d20c203440ff817322f6054c28483e52531075e43c8a46818f1b0435e8a7a814302bc25f86d90cb61c4405083d102720a3c34483e100c607fc0638197056a321c00a829103ad06ee21f8a7a835f1cd40f241a1815e150c137412583422adc0928909059d06960d284a882d7310463e8c0b15762b0c55b8ab914a6010c3f6951b00ee05ac0dd8909109606ba107c0af114a2cb2105c2c9015d081e04c8430840b065c02840e3a1ee024a067c64f22ba038c4b4409d8c0e2ffc08084d3019e027206ac15f2252035442741fd9272399a0fbc1ab0cb61c6c0cd8219064d02860d5871b014107d670f80b10b222b220f9c6cf047507be2f6815483cb1c243b78259015107260e4895680a30144159801483c716440588969117a02da0eecab9195e2ada0ecc34f0b2e53120ebc7110e921e3a0eacc0b1da242a402641d38b162b220e8c75125d5073e1c79118817b2d9405e403b8076016208dc1df00c500b6016811a820f00b4083403f805a00fa0e6c02d06d100360068268839300b411c41c7805a08d20dfc00d041d06e60169356800f003400340d3805a034a029c02d00a5019e0068066812700340494091801a02420d7c02d061906b601683c281ab00b406a41a3805a221a0d0c02d0d39065601694c0832700b430b4077805a01da0c1c02d0325060601687f682f700b45e84173801a49e20b5c02d133d05a6016950882cf00b46074165801a0c1a0b1c02d19c9057e0168cda82bb00b44df410b801a042a0aac02d1b19052600684fa828700b43b14141801a140a09ec00d046d04de006890a825f00b43c8412d805a55d207dc02d01f504a6016915881d700340754125801a52b2090c00d273104660168cc0822b00b46cd4113805a34c2081c02d236903de01690fa81e7))) (q (q (ReplayFast.packedGroup 6 0x4c07c806c8027000c0238013000e031c0d3814508ee04fc0df8979029d004e00180470026001a023c00301ae011c070407780d653cc84e4047800601ac06b8077071600a458a806d0072025c03f805912ca01ac0388003012e131401986bb0c9e2c540258181071601f40859201183a1cfc2fb896f12e225a441d80fb0346237c1628859008e10f41eb83be80fb000c035807100661aec3278b150096025c0c092d30b4a206c03e85f70bea213a03ec06b000601c404b80330c9e2c545059203240225f4386870b0b4a321407d87b91fe60b14161829c80ef000c00380d701c201ac001838b162a03240b7818700ee0444900858702a901de00180d7041e03f2038c003018901ae00180a480d306a403e405d8eae001487b8090809f021463b820918ee0e4432d90cb05ea013c05640419a66065c1108164806304fc19b8335028e544a00fc4d30a5e05ac066400f8cb603a43d38e57057e007c0e0800f1aa500be83b80908057010402d80312a660102013c6610385000e0018b32804b061c0448031027e0ceca6681b28027134c0448031027e559419d80170486046a001c09b1652009c35a8025002600ac001803d000200bc0cf817f020611d4342815b25d6036c6fc842e805f009c35a80250056000c01e80011c1605fa013c02f00ee009c0e38308804f2ca437f80250056000c02e803d0206009c0348f8c804f000c0128103007a1bfc013806982fe445c6768e3f0029009e0018025020601dc01e806b0e0200bc013802b03f22b6c67687ab0bda0722017c025005600bc35a800100e22ca2017cb29000600940818085032a5294040806b002600bc0348027253d0206009802f061101ae015818a80d304ac3d584c50152255c4aa8bed18162fa4641815d2146050c040402580ee0c24012806900d6071a012c003011a00ac00180af01be2ca400ec39105de51cc78b81f101264a64715802502e2007206fc0af00ee037a057c07700d201ac01380130c4a00ac0428149027a04ac3d5895712ba302c6f48b7301ea02bc1118229026e063a07ac06900d600ac03b813d004e052405487ab12ae2fb4851895519062fa44ae8b73098a04ac58b8b0b160605740c1835310ad037e034806b0056071c09e40af80d21eac4ab8c0b028601ac0548bed214625546418be9098a0574040c18302be05d2034c02b00d101ae594808100d61bfc0138003142e02bc06f883f18ee082486540dfa94a037c013929f03de543a06fc02b021a0842057c00300d602360bf81f700250206035819d002501ae37f800300d62ca441f839105de51cc78b83112196199c94c4077802602cc001406b805604847c6406981ea06ea013c003002603e459440139652037c0158099000602bc0bb8193163601ac00981230d9204ec1d28ace8027004c03b800301be040c015809902ee064c58d87ab12aa2fa41a4802706e61ccca1692b0802702bc06f817700ee004c0e9802b000602640c98b1b00021eac046816712aa01a419f8be280ef037c01e800300ee34cc0cb8051044202040f3832d05d901de00180df020602bc0bb802b0132064c58d80010f56255c6058195124201dc40441958dfe01920bbc83d04422e1a057c0df032a000c0158177027e0cfc00081670b0e02ba0e1c1870f4d037e59481c30056000c04c81931636037c18c806a83270e443e38da928e6126a06fc0df165104de455819281bf000c0b98177067e016c06f805723ae20fc0158019026e162c0b340df81be000a0e1cb291a32000a015c005005502be1a180ae838345a405741b98dda02ba0d9c345015d06be11f80ae834f0cf4057403d807a02ba02ec20b00b9009601280ae833f35f4057419d852e02ba0cdc801015d065650680ae82ff2534057417984160b1a09cc139015d05de83080ae82e72cb405740c3818602ba0b5c5c1015d05a61058fa282cb3adc0574155a65e02ba0a9c681015d053e89780ae828b3ed4057413fa2e602ba094d16f015d0346105885a818f0344057408185ae02ba02dc35b015d01460ff80ae809b02bc388865b17fa04e460b404183660142015c02b00062ca40578a170e4a2532015c02b013500be05781a7030e52da015cb29010200ac3b3810d0006010c94780b301f2031c947810d0252016c01787ab02ce01045658acd12ae25744aa835307020d545b98be9009903e641e8f1d01f2073c0eb41298b220c22059c0af165a4184138835d04290206057802b000600c402881ab036645cca99405180a202ba033c6ff00bd014601880b300a1010e04080ae805752940218b29015e1d9c00180670056020636981288057074c086928f00560c22033c0af000603445969061131a0cfc8b981db0686080c2c3928f02cd010e053806700861b4c0404043a51e000c059804280cf02bc00180670d6a4a3c094c03d03a2040e1c7947280cf000c03380b3032d01ae0358a7081bf02bc06881870a964cbc28381df03c20f7c031912f03f6053c0a240c7939200bc56a402b898e00aa028c19702f201440cd81ea816702bc01880b280871eac4aa8be9000600c40cb80430676559419b8373186a0e8c733811703521ccc0634067800600c47158066810302bc00180310166000c018819701020cecab28337186a0e8c08b81a90de2031e379819d0dd601f418940b38496134433491730e2a) (ReplayFast.packedGroup 6 0x1c035800900060e2c58a802900160dec8ae896917d201b48468083012d002e0138009800601cc0358003000e00140048033001a021400580590b22003c05889711bd200441c5839101ae191c39980e28023000c008800d010a002c0048c7701ae004c104801901c2001c035800300121c6c005800d010a31dc007803300b2164405889711bd2035c0098209054236ac255815322f604a494c86850796056a00cc00700d6000c0078033001a021400580590b2202c44b88de90012196c06b86470e6631dc37a83cf0765004e06c8c7680230014001800d0016016404c898b000601ac0648033012e0444008400f8006002c00680090dfe004c1c5800f009d004e0358007000601c400986250012196c06b82ab00660a840068c770e0e1c2437f808500160164418896f12e225a46ab8de9117a00643b980d9012e0e1c00d900f11fd006e035859125ae03cc245807b08750066003806b00e2164426387330e6e1ce437a843925ae02d40c881bc80270014001806b0dfe002c02c800d001200cc06480991316025c088804f0716004650f8168801b000c0038033162a1cd40088059001a035c1558647127e24f46058be9054201ac0388007000600cc39a81432462002401b908906aa206c06a80e9012d0036001806b00e2001c0088059001a18940198b150e6a002437f870901ae0a841558013012e131400c801b0b2217b48a08da3146625ec4bf8355118237a405a848104ad006e00181f7043204140184019800601ac038800705562c541c5810b068e0dec6e285a5011a25fc4c1887d1bd2211412b83b100de0472009c06b00061bfc074800f0b22042a008c007000600340198b1500120a7c1f580d70022087404b819b003d00461f585430dfe06e40cd816b021d003600380030066002c150800700d6000c0198b150e6a032402c800d00120044043832312d225cc5f4891d01d200fa008c007000601c40358033006e01640648735001219ac37f8707001e025c088892301a625f440e88ef1aae232c3be80108017000c00480570091002600180d701c20014035800700e2000c07580850012025c26680d7006600a43278701003200741c5915d068e01dc067896f12e225a409682c505862f1c6f488bd177e3dd46d581e908be05cc083805880130014001806b000e035c004801b01d6021401980290c9e1c0400c81570a6e011400580590b2202c4089897107aa37a43fc84368017001400180d7001202740754009800a001c038800300d60aac0758085006600a417287010032032404c858b175203044b889751bd2211432389131b561ccc39b84af021236a40db837307160d1c1d84007800a000c0554005800a000c0358071000e02e4015802500b21d9c58a80f10072025c83e8c6912f603940044007800e00ac016806b0006025c00586d3004a01642c880b112de25a44b988ef190a2fa448e8d0907aa004c25f817d02b634f458a4013804a002c009803f007a0492016c00300161b4c015802504660584202803519f200b472b85d71996254c07f4007800600940058067000d00ae00180490086002c033800300d6002c2a884bf010a2c54015805f0716391407b92028087000c0128006807f01ac00180590192166c58a8097022200ec6a280ca807313a40054025807e000c0248005007202cc012403980da009400581af00fd00960358003162a002c06480a7004a162c2ee80390172018403a40398072010c0054025804a00e6036800300d60e2c05380c9162a043400582e101ba0184901400b800a002a009c0030222032468f80348017000c58a800b002600e402380590096014c04b806b00e2196c2f68591098e19ac3b386d9097e1c9409c804d00c61ccc0ac8da3228202f41a9897b1266230422e80b480a700e40058711001d012e0018047000d00e6001806b00262c541c5804700b2164490080070bda035c04b80fd00720382009c0130112002c0c38c76802701ac001801300160e2c1a380470076035c05080fc808f002c01fc65b0e22377a009c0e90017000c0358071162a00cc014864f008e0c7c0098097010213342f6803f00b2164406b86bb25a60604025807d001625f44bd8c8518162304918811901e602d404a8055109e237c0c6843b07e61462005c06b00e2000c2c880970bda133401980bf02c642340b6884d127223144b7896901f622f4079800b016900fe00180130102011c01980710006025c58a85ed099a0c7c014864f0ece035c35d8181007e014c8a082ff12fa25ec4c08d5701da230480783870d3252d40bc81cd016604cc0738381006a06d40cc405380061d9c014803f012e2c542f684cd0166014c2c385bd00b6090c19d8335024e0dcc05b916b211900fe0018029162a035c0c08097019201ac2f680d3007d014e001806b0136546c04b84cd0e7e1d0402980b1030a0d54049405380d601c42cb85951036014a04dc003012e17b44b48be9025e0682029c003006a025c26680528127000c0358071006a025c04a805382f6213a01fc06b099a03bc2c585ed00a600fc976891712f648340d69126807f01ac038870d059e1ee401f89148103011c0408088811b01ac03885a30b4a206a044c0030056001a040c025008d004e00180130091002e05180d1001610ea03ece730e7e25f44bd8d571182052c34c4013808e)) (q (ReplayFast.packedGroup 4 0x2c5400081ed020201642ee8347106200ec4b48fcb17d21ccc3fa400180160014000839100d900160028009001600043ab8661005d0006002806b0006001c1c5800b00521c0400080d7001a45741a3897112ea37a44228dab05fe12ac05c80e1000e000c00280090eae4c9406b82ab0aa24b94048860b002a0dcc20184a9089a0ec48738cfb03620bac061811e801b002c00282070011002e00480030016004c064800d011601b2006c003000e01c4035800d00b2002c58a8029001e035a006c071000e01ac00180090016004c0068b150052035c33084e7144e025c2f6809f0021004e001800700d601c40068b1500521c0406b85dd25da25ec009808f00b1004e0048003162a17743308011825e096a005c00d00160044036800300120e3408281c508061d6425b81a4802300140018009000e01ac06b82ab000200a4008873319da045419f827c8023002401881ab0cc2382473e82490409002e0358003000e035c0058059001a2c54014870101920c8c4b8896912e637a45f4891d1c0a00fc399806d00120014202866103123f440328141002d003e0118096801b00140038009000601ac006838b162a00a4380800101ae02ec1bd915d068e0aac94e897112ea1ccc6f4884500da0c5c6d583b1006a12ac0d881350076480c2a88078801b) (ReplayFast.packedGroup 3 0x36800900060014000839100b9000e036800300d6001c04b800b099a2c542f680050002003402c800f0dfe1c6c01081e3027e42d2007c009001a002c0008d33000e08240048005222e0004367844102a20fa41f0838f027e1392006c00903da0002005c009000a0004020800b0e36418c09f8031028e5594268833b186a065c3758116801700240028065029a000433086cf088204e434483e907c2018c0288031032e01a2003c009000a000473a8165044201b2002c009000204c4036800307160014001806b00122c5400081ed0202022c02c85911936025a002c003071601ac00180090192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471373 : (runProg 6 (evenMask 217) (s2471373,get4 s2471373 0) p2471373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h84 h89 h100 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471373 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3971,Z889,Z889⟩,(R u100 Z1777 100),Z2411⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),(R Z4047 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1962 7),Z2580⟩,⟨⟨Z519,Z3733,Z519,Z519⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4147,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,(R Z2164 u122 122),Z2764⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,(R u32 Z1544 32),(R Z2326 u125 125),Z2897⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3312 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3987,Z939,Z939⟩,(R u100 Z1836 100),Z2433⟩,⟨⟨(R u1 Z382 1),Z3559,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u32 Z1165 32),Z4068,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u71 Z2000 71),(R Z2620 u59 59)⟩,⟨⟨(R Z577 u92 92),Z3776,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1434,Z2211,(R u117 Z2788 117)⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1584 u96 96),Z2345,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1037 117),Z4009,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1880,Z2482⟩,⟨⟨Z448,Z3625,Z448,Z448⟩,⟨(R u57 Z1232 57),Z4088,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2061,Z2656⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,(R u32 Z1482 32),Z2259,Z2824⟩,⟨⟨Z772,Z3933,Z772,Z772⟩,(R u65 Z1670 65),Z2368,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,(R u6 Z1920 6),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨Z1322,Z4129,Z1322,Z1322⟩,(R u121 Z2107 121),(R u117 Z2727 117)⟩,⟨⟨(R u6 Z642 6),Z3864,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,Z2298,Z2849⟩,⟨⟨(R u65 Z830 65),Z3949,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u100 Z1722 100),Z2387,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3262 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z897 u84 84),Z3975,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1784,Z2415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4053,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1971 7),(R Z2589 u122 122)⟩,⟨⟨Z525,Z3746,Z525,Z525⟩,⟨(R u28 Z1385 28),Z4152,(R u28 Z1385 28),(R u28 Z1385 28)⟩,(R Z2168 u122 122),Z2768⟩,⟨⟨(R u7 Z694 7),Z3897,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1552,Z2330,Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3316 u96 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u84 84),Z3995,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u100 Z1841 100),Z2444⟩,⟨⟨(R u65 Z403 65),Z3570,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u32 Z1178 32),Z4073,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2005,Z2639⟩,⟨⟨Z583,Z3784,Z583,Z583⟩,Z1452,(R Z2220 u123 123),Z2793⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1590 32),Z2353,Z3052⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1045 117),Z4013,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u117 Z1886 117),Z2486⟩,⟨⟨Z454,Z3633,Z454,Z454⟩,⟨Z1269,Z4115,Z1269,Z1269⟩,(R u57 Z2072 57),Z2665⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,Z1487,(R u100 Z2263 100),(R u117 Z2835 117)⟩,⟨⟨(R Z790 u96 96),Z3937,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u65 Z1679 65),Z2374,Z3158⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3420,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),(R Z4032 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1925 6),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,⟨(R Z1348 u59 59),Z4133,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2124,(R u117 Z2733 117)⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1528 u96 96),Z2303,Z2862⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,(R u100 Z1731 100),Z2392,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3979,Z905,Z905⟩,(R u100 Z1826 100),Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4057,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1977 7),Z2594⟩,⟨⟨(R u28 Z530 28),Z3756,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u28 Z1389 28),Z4157,(R u28 Z1389 28),(R u28 Z1389 28)⟩,(R (R Z2191 u44 44) u59 59),(R u117 Z2780 117)⟩,⟨⟨(R u7 Z701 7),Z3903,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1573,Z2335,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u28 Z962 28),Z3999,(R u28 Z962 28),(R u28 Z962 28)⟩,(R u100 Z1848 100),(R Z2459 u64 64)⟩,⟨⟨(R Z417 u89 89),Z3591,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R (R Z1214 u84 84) u96 96),Z4079,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R Z2033 u36 36),(R Z2644 u123 123)⟩,⟨⟨Z592,Z3791,Z592,Z592⟩,Z1462,(R u100 Z2251 100),Z2805⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,(R (R u32 Z1611 32) u64 64),Z2359,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u117 Z1895 117),(R u57 Z2496 57)⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,⟨(R u28 Z1283 28),Z4120,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u57 Z2080 57),Z2678⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1494 32),(R u100 Z2267 100),Z2839⟩,⟨⟨(R u1 Z798 1),Z3941,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1685 65),Z2379,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),(R Z4038 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1941 70),(R Z2563 u58 58)⟩,⟨⟨Z503,Z3712,Z503,Z503⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4138,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,(R (R Z2141 u44 44) u58 58),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1533 u96 96),Z2309,(R Z2883 u64 64)⟩,⟨⟨Z858,Z3961,Z858,Z858⟩,Z1746,Z2396,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3983,Z916,Z916⟩,(R u100 Z1830 100),Z2425⟩,⟨⟨(R u1 Z370 1),Z3540,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4062,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1993 71),(R Z2615 u59 59)⟩,⟨⟨Z564,Z3760,Z564,Z564⟩,⟨(R u32 (R u28 Z1393 28) 32),Z4165,(R u32 (R u28 Z1393 28) 32),(R u32 (R u28 Z1393 28) 32)⟩,(R Z2196 u59 59),(R u117 Z2784 117)⟩,⟨⟨Z709,Z3907,Z709,Z709⟩,Z1579,Z2340,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4003,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1852,Z2464⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨(R u57 Z1225 57),Z4083,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z2043 100),Z2649⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),Z2255,Z2813⟩,⟨⟨(R u32 Z755 32),Z3927,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1653 1),Z2363,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),(R u121 Z2516 121)⟩,⟨⟨Z471,Z3663,Z471,Z471⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4124,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R u121 Z2100 121),(R u100 Z2685 100)⟩,⟨⟨Z633,Z3860,Z633,Z633⟩,Z1500,Z2276,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z811 1),(R Z3945 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1710,Z2383,Z3198⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3465,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,(R Z4042 u84 84),Z1110,Z1110⟩,(R u70 Z1950 70),Z2568⟩,⟨⟨Z510,Z3719,Z510,Z510⟩,⟨(R u28 Z1377 28),Z4143,(R u28 Z1377 28),(R u28 Z1377 28)⟩,Z2150,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1537 32),Z2317,Z2887⟩,⟨⟨Z868,Z3965,Z868,Z868⟩,(R Z1769 u36 36),Z2404,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3258 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z892 u84 84),Z3972,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u100 Z1778 100),Z2412⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1965 7),Z2583⟩,⟨⟨Z521,Z3735,Z521,Z521⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4149,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,Z2165,Z2765⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,Z1547,(R Z2327 u125 125),Z2899⟩⟩,⟨⟨⟨Z35,(R Z3313 u96 96),Z35,Z35⟩,⟨Z942,Z3988,Z942,Z942⟩,(R u100 Z1837 100),Z2434⟩,⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1170,Z4069,Z1170,Z1170⟩,(R u71 Z2002 71),Z2623⟩,⟨⟨(R Z578 u92 92),Z3778,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1440,Z2214,Z2790⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1585 u96 96),Z2346,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1039 117),Z4010,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u117 Z1881 117),Z2483⟩,⟨⟨Z450,Z3627,Z450,Z450⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2064,Z2658⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,(R u32 Z1483 32),(R u100 Z2260 100),(R Z2829 u53 53)⟩,⟨⟨Z778,Z3934,Z778,Z778⟩,(R u65 Z1673 65),Z2369,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1921 6),(R u121 Z2528 121)⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R u28 Z1324 28),Z4130,(R u28 Z1324 28),(R u28 Z1324 28)⟩,(R u121 Z2109 121),(R u117 Z2729 117)⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2299,Z2850⟩,⟨⟨(R u65 Z834 65),Z3950,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1725,Z2388,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3263 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3976,Z898,Z898⟩,Z1786,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1132,Z4054,Z1132,Z1132⟩,(R u7 Z1973 7),(R Z2591 u122 122)⟩,⟨⟨Z526,Z3749,Z526,Z526⟩,⟨(R u32 (R u28 Z1386 28) 32),Z4154,(R u32 (R u28 Z1386 28) 32),(R u32 (R u28 Z1386 28) 32)⟩,(R Z2169 u122 122),Z2770⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1553,Z2332,Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u84 84),Z3996,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u100 Z1842 100),Z2450⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1181 32),Z4074,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2011,(R Z2641 u123 123)⟩,⟨⟨Z584,Z3786,Z584,Z584⟩,Z1453,(R Z2221 u123 123),Z2794⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u28 Z1592 28) 32),Z2356,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1048 117),Z4014,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1889,Z2487⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u28 Z1271 28),Z4116,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u57 Z2074 57),Z2674⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,Z1488,(R u100 Z2264 100),(R u117 Z2836 117)⟩,⟨⟨(R Z791 u96 96),Z3938,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u65 Z1681 65),Z2376,Z3168⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3424,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1095 70),(R Z4033 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1935 70),Z2541⟩,⟨⟨Z493,Z3707,Z493,Z493⟩,⟨Z1365,Z4134,Z1365,Z1365⟩,Z2126,(R u117 Z2736 117)⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1529 u96 96),Z2304,Z2865⟩,⟨⟨Z849,Z3958,Z849,Z849⟩,(R u100 Z1733 100),Z2393,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3295,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3980,Z907,Z907⟩,(R u100 Z1827 100),Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4059,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),Z2597⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,⟨(R u28 Z1390 28),Z4162,(R u28 Z1390 28),(R u28 Z1390 28)⟩,(R (R Z2193 u44 44) u59 59),(R u117 Z2781 117)⟩,⟨⟨(R u7 Z703 7),Z3904,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1575,Z2336,Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z4000,Z974,Z974⟩,(R u100 Z1849 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R (R Z1215 u84 84) u96 96),Z4080,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R Z2034 u36 36),(R Z2646 u123 123)⟩,⟨⟨Z593,Z3816,Z593,Z593⟩,Z1468,Z2252,Z2806⟩,⟨⟨(R u32 Z742 32),Z3924,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1640,Z2360,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,⟨(R Z1294 u58 58),Z4121,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u121 Z2093 121),(R u100 Z2679 100)⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1496 32),Z2268,Z2840⟩,⟨⟨(R u1 Z800 1),Z3942,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1687,Z2380,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),(R Z4039 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1944 70),(R Z2565 u58 58)⟩,⟨⟨Z504,Z3713,Z504,Z504⟩,⟨(R (R Z1373 u92 92) u123 123),Z4139,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R Z2142 u58 58),(R u117 Z2745 117)⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2311,(R Z2884 u64 64)⟩,⟨⟨Z860,Z3962,Z860,Z860⟩,Z1760,Z2398,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3984,Z919,Z919⟩,(R u100 Z1832 100),Z2427⟩,⟨⟨(R u1 Z373 1),Z3543,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4063,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1994 71),(R Z2616 u59 59)⟩,⟨⟨(R Z574 u92 92),Z3761,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u32 (R u28 Z1394 28) 32),Z4166,(R u32 (R u28 Z1394 28) 32),(R u32 (R u28 Z1394 28) 32)⟩,Z2198,(R u117 Z2785 117)⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1581 u96 96),Z2341,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,(R (R Z1875 u5 5) u53 53),Z2467⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨(R u57 Z1226 57),Z4084,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z2048 100),Z2651⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2256,Z2814⟩,⟨⟨(R u32 Z758 32),Z3928,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1656 1),Z2365,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3386,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1074 6),Z4024,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1914 6),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z472,Z3665,Z472,Z472⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4125,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u121 Z2102 121),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,Z2280,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z821 65),(R Z3946 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1715 u36 36),Z2384,Z3199⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1116 7),(R Z4044 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1951 70),Z2570⟩,⟨⟨Z512,Z3721,Z512,Z512⟩,⟨(R u28 Z1378 28),Z4144,(R u28 Z1378 28),(R u28 Z1378 28)⟩,Z2154,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1538 32),Z2320,Z2888⟩,⟨⟨Z876,Z3966,Z876,Z876⟩,(R u100 Z1773 100),Z2406,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3259 u123 123) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z894 u84 84),Z3973,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u100 Z1780 100),Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨Z522,Z3737,Z522,Z522⟩,⟨(R u28 Z1383 28),Z4150,(R u28 Z1383 28),(R u28 Z1383 28)⟩,(R Z2166 u122 122),Z2766⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1549,(R Z2328 u125 125),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3314 u96 96),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u84 84),Z3993,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u100 Z1838 100),Z2435⟩,⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 Z1172 32),Z4070,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z2003 71),Z2627⟩,⟨⟨(R Z579 u92 92),Z3780,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1450,(R Z2217 u123 123),Z2791⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u28 Z1588 28) 32),Z2348,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3339,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1041,Z4011,Z1041,Z1041⟩,Z1883,Z2484⟩,⟨⟨Z451,Z3629,Z451,Z451⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2067 57),Z2660⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,(R u32 Z1484 32),Z2261,(R u117 Z2833 117)⟩,⟨⟨(R Z786 u96 96),Z3935,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1675 65),Z2371,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),(R u121 Z2529 121)⟩,⟨⟨Z484,Z3691,Z484,Z484⟩,⟨Z1333,Z4131,Z1333,Z1333⟩,Z2112,(R u117 Z2730 117)⟩,⟨⟨(R u6 Z647 6),Z3867,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1525,Z2301,Z2857⟩,⟨⟨(R u65 Z837 65),Z3951,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1727,Z2389,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3977,Z902,Z902⟩,Z1789,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1974 7),(R Z2592 u122 122)⟩,⟨⟨Z527,Z3750,Z527,Z527⟩,⟨(R u32 (R u28 Z1387 28) 32),Z4155,(R u32 (R u28 Z1387 28) 32),(R u32 (R u28 Z1387 28) 32)⟩,Z2170,Z2771⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1571,Z2333,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z3997,Z952,Z952⟩,(R u100 Z1846 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3579,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1193,Z4075,Z1193,Z1193⟩,Z2019,(R Z2642 u123 123)⟩,⟨⟨Z586,Z3787,Z586,Z586⟩,Z1456,(R Z2222 u123 123),Z2796⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u28 Z1593 28) 32),Z2357,Z3095⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3375,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1051 u69 69),(R Z4015 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u117 Z1890 117),Z2488⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,⟨Z1275,Z4117,Z1275,Z1275⟩,(R u57 Z2076 57),Z2675⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,Z1490,Z2265,Z2837⟩,⟨⟨Z792,Z3939,Z792,Z792⟩,(R u65 Z1682 65),Z2377,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),(R Z4034 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨Z495,Z3708,Z495,Z495⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z4136,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R (R Z2138 u44 44) u58 58),(R u117 Z2738 117)⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1530 u96 96),Z2306,(R Z2880 u64 64)⟩,⟨⟨Z852,Z3959,Z852,Z852⟩,Z1736,Z2394,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R Z3981 u84 84),Z911,Z911⟩,(R u100 Z1828 100),Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4060,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1988 71),Z2600⟩,⟨⟨Z555,Z3758,Z555,Z555⟩,⟨(R u28 Z1391 28),Z4163,(R u28 Z1391 28),(R u28 Z1391 28)⟩,(R (R Z2194 u44 44) u59 59),(R u117 Z2782 117)⟩,⟨⟨(R u7 Z704 7),(R Z3905 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1576,Z2337,Z2911⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,(R u100 Z1850 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z425,Z3596,Z425,Z425⟩,⟨(R u57 Z1220 57),Z4081,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2039,Z2647⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),Z2253,Z2811⟩,⟨⟨(R u32 Z745 32),Z3925,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1644 1),Z2361,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1905,(R u57 Z2502 57)⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,⟨Z1312,Z4122,Z1312,Z1312⟩,(R u121 Z2096 121),(R u100 Z2681 100)⟩,⟨⟨(R Z631 u69 69),Z3858,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1497 32),(R u100 Z2269 100),Z2841⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1693,Z2381,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3445,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),(R Z4040 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),(R Z2566 u58 58)⟩,⟨⟨Z506,Z3716,Z506,Z506⟩,⟨(R (R Z1374 u89 89) u123 123),Z4140,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R (R Z2143 u44 44) u58 58),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1535 32),Z2313,(R Z2885 u64 64)⟩,⟨⟨Z863,Z3963,Z863,Z863⟩,Z1763,Z2399,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z3985,Z935,Z935⟩,(R u100 Z1833 100),Z2430⟩,⟨⟨(R u1 Z376 1),Z3553,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1997 71),(R Z2618 u59 59)⟩,⟨⟨Z575,Z3762,Z575,Z575⟩,⟨(R u28 Z1395 28),Z4167,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2200,(R u117 Z2786 117)⟩,⟨⟨(R u71 Z717 71),Z3909,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1582 u96 96),Z2342,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1034 117),Z4007,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1876 u5 5) u53 53),Z2469⟩,⟨⟨Z442,Z3620,Z442,Z442⟩,⟨(R u57 Z1229 57),Z4086,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z2049 100),Z2652⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,(R (R Z1480 u89 89) u125 125),(R u100 Z2257 100),Z2815⟩,⟨⟨Z761,Z3931,Z761,Z761⟩,(R u1 Z1659 1),Z2366,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4025,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1915 6),(R u121 Z2522 121)⟩,⟨⟨Z473,Z3666,Z473,Z473⟩,⟨(R (R Z1320 u89 89) u122 122),Z4126,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u121 Z2104 121),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z638 6),Z3862,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2283,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1716 u36 36),Z2385,Z3200⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3470,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1118 7),(R Z4045 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1952,Z2571⟩,⟨⟨Z513,Z3722,Z513,Z513⟩,⟨(R u28 Z1379 28),Z4145,(R u28 Z1379 28),(R u28 Z1379 28)⟩,Z2156,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1541 32),(R Z2323 u125 125),Z2890⟩,⟨⟨Z878,Z3967,Z878,Z878⟩,(R u100 Z1774 100),Z2409,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3260 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u84 84),Z3974,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1783,Z2414⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1968 7),(R Z2588 u122 122)⟩,⟨⟨Z524,Z3739,Z524,Z524⟩,⟨(R u28 Z1384 28),Z4151,(R u28 Z1384 28),(R u28 Z1384 28)⟩,(R Z2167 u122 122),Z2767⟩,⟨⟨(R u7 Z691 7),Z3896,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1550,Z2329,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3315 u96 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u84 84),Z3994,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u100 Z1839 100),Z2437⟩,⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1176,Z4071,Z1176,Z1176⟩,(R u71 Z2004 71),Z2630⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,Z1451,(R Z2219 u123 123),Z2792⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1589 32),Z2351,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3341,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1043 117),Z4012,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u117 Z1884 117),Z2485⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,⟨Z1237,Z4114,Z1237,Z1237⟩,(R u57 Z2070 57),Z2662⟩,⟨⟨Z616,Z3831,Z616,Z616⟩,(R u32 Z1485 32),Z2262,(R u117 Z2834 117)⟩,⟨⟨(R Z789 u96 96),Z3936,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u65 Z1676 65),Z2372,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1924 6),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z487,Z3692,Z487,Z487⟩,⟨Z1336,Z4132,Z1336,Z1336⟩,Z2117,(R u117 Z2732 117)⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1526,Z2302,Z2859⟩,⟨⟨(R Z840 u89 89),Z3952,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u100 Z1730 100),Z2390,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3978,Z903,Z903⟩,Z1798,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4056,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3752,Z528,Z528⟩,⟨(R u32 (R u28 Z1388 28) 32),Z4156,(R u32 (R u28 Z1388 28) 32),(R u32 (R u28 Z1388 28) 32)⟩,Z2181,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z700 7),Z3902,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1572,Z2334,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u28 Z953 28),Z3998,(R u28 Z953 28),(R u28 Z953 28)⟩,(R u100 Z1847 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3589,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4076,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z2025,Z2643⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,Z1457,Z2250,Z2797⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R u32 (R u28 Z1599 28) 32),Z2358,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u117 Z1892 117),(R u57 Z2490 57)⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,⟨Z1277,Z4119,Z1277,Z1277⟩,(R u57 Z2078 57),(R u100 Z2676 100)⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,Z1491,(R u100 Z2266 100),Z2838⟩,⟨⟨(R u1 Z795 1),Z3940,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1684 65),Z2378,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3430,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1099 70),(R Z4037 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1940 70),(R Z2562 u58 58)⟩,⟨⟨Z501,Z3710,Z501,Z501⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4137,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R (R Z2140 u44 44) u58 58),(R u117 Z2739 117)⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1531 u96 96),Z2307,(R Z2881 u64 64)⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,Z1744,Z2395,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R Z3982 u84 84),Z913,Z913⟩,(R u100 Z1829 100),Z2424⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1991 71),Z2606⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,⟨(R u32 (R u28 Z1392 28) 32),Z4164,(R u32 (R u28 Z1392 28) 32),(R u32 (R u28 Z1392 28) 32)⟩,(R (R Z2195 u44 44) u59 59),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z706 7),(R Z3906 u84 84),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1578,Z2339,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1006,Z4002,Z1006,Z1006⟩,(R u100 Z1851 100),Z2462⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4082,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z2042 100),Z2648⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),(R u100 Z2254 100),Z2812⟩,⟨⟨(R u32 Z749 32),Z3926,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u1 Z1647 1),Z2362,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨Z469,Z3661,Z469,Z469⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4123,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u121 Z2098 121),Z2684⟩,⟨⟨(R Z632 u69 69),Z3859,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1499,Z2272,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z809 1),Z3944,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1701,Z2382,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3446,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,(R Z4041 u84 84),Z1105,Z1105⟩,(R u70 Z1949 70),(R Z2567 u58 58)⟩,⟨⟨Z507,Z3718,Z507,Z507⟩,⟨(R u32 (R u28 Z1376 28) 32),Z4141,(R u32 (R u28 Z1376 28) 32),(R u32 (R u28 Z1376 28) 32)⟩,Z2148,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1536 32),Z2315,Z2886⟩,⟨⟨Z866,Z3964,Z866,Z866⟩,(R Z1768 u36 36),Z2401,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3986,Z937,Z937⟩,(R u100 Z1835 100),Z2432⟩,⟨⟨(R u1 Z379 1),Z3557,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,(R u71 Z1999 71),(R Z2619 u59 59)⟩,⟨⟨(R Z576 u92 92),Z3763,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1428,Z2203,(R u117 Z2787 117)⟩,⟨⟨(R u71 Z720 71),Z3910,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1583 u96 96),Z2343,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4008,Z1035,Z1035⟩,Z1879,Z2473⟩,⟨⟨Z443,Z3623,Z443,Z443⟩,⟨(R u57 Z1231 57),Z4087,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z2054 100),Z2654⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,Z1481,(R u100 Z2258 100),Z2823⟩,⟨⟨Z769,Z3932,Z769,Z769⟩,Z1661,Z2367,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4026,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),(R u121 Z2523 121)⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,⟨(R (R Z1321 u92 92) u122 122),Z4128,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u121 Z2106 121),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z641 6),Z3863,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1514,Z2297,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z828 65),Z3948,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u100 Z1721 100),Z2386,Z3204⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3472,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),(R Z4046 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1958,Z2579⟩,⟨⟨Z516,Z3724,Z516,Z516⟩,⟨(R u32 (R u28 Z1380 28) 32),Z4146,(R u32 (R u28 Z1380 28) 32),(R u32 (R u28 Z1380 28) 32)⟩,Z2161,Z2753⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1543 32),(R Z2325 u125 125),Z2896⟩,⟨⟨Z880,Z3968,Z880,Z880⟩,(R u100 Z1775 100),Z2410,Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471373 ok2471373)
