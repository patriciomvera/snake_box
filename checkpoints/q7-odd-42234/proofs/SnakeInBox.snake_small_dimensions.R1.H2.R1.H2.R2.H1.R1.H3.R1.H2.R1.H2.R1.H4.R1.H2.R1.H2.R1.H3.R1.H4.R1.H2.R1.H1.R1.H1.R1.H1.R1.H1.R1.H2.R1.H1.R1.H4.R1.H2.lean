import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2476229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523735087) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 16711950553)) (node (node (lf 9961593105864873607174) (lf 17114816699) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3959791659) (lf 139648178307096) (lf 3959791659) (lf 3959791659)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 1252017190694215686) (lf 3187075) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16174686381) (lf 138555109113976) (lf 16174686381) (lf 16174686381)) (lf 5436448837) (lf 843875)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (lf 1515689) (lf 14698586323) (lf 136905372803301))) (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325179) (lf 423388398255423514)) (node (node (lf 1187977) (lf 141304224522429) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 140202833862875)) (node (node (lf 3246879176145877778440) (lf 3326221) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1466515) (lf 8707854109071898132676) (lf 59380406698052)) (node (node (lf 10805829783) (lf 3178845) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 414379549934632980) (lf 60480388087882))) (node (node (node (lf 1368199) (lf 132507057660081) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 12080783412) (lf 11745419427) (lf 11745419427)) (lf 12685090977) (lf 68725987057755)) (node (node (lf 14161191059) (lf 141304358887615) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 15638143175) (lf 53332690051161)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447603) (lf 13893198023) (lf 1062975421309026468)) (node (node (lf 10805829789) (lf 1187845) (lf 10805829789) (lf 10805829789)) (lf 9224227824150620029098) (lf 14564352151) (lf 62129722662989))) (node (node (node (lf 1679505) (lf 1859795) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 16644186232) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 83418980732527781374738436) (lf 17249067257) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 6107553867) (lf 123710025179297)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (lf 12819161239) (lf 15101206735) (lf 131407143297191)) (node (node (lf 3422904355) (lf 15033475168) (lf 3422904355) (lf 3422904355)) (lf 12685107381) (lf 15101272277) (lf 1135039063399170220)))) (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1432179320012783646) (lf 1794139)) (node (node (lf 1302663) (lf 68726792364093) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 14295802051) (lf 1826911)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 3959857203) (lf 7315497029) (lf 811043)) (node (node (lf 8117414157133615939732) (lf 3260743) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 1728707) (lf 136904835899561))) (node (node (node (lf 303109) (lf 508967238280806448) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 16107233392) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 121510733439131)) (node (node (lf 1204243) (lf 1153060609606779068) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 15101321375)) (node (node (lf 119307817394327) (lf 3260687) (lf 119307817394327) (lf 119307817394327)) (lf 31339638579237) (lf 6376005711) (lf 59380406452260)) (node (node (lf 12819095707) (lf 3277151) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 121510330785989) (lf 60479716802602))) (node (node (node (lf 11342651529) (lf 9445818464107210014896) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 14228267092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248493729) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 140203773386943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 15638143173) (lf 53332689952801)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 16040714439) (lf 60480052543526)) (node (node (lf 10805813401) (lf 10201636888) (lf 10805813401) (lf 10805813401)) (lf 9224227823600260169882) (lf 14967005335) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 17046839422) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 141304224751857) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 141302345474209)) (node (node (lf 4093911069) (lf 3277113) (lf 4093911069) (lf 4093911069)) (lf 104465954029718) (lf 16174948557) (lf 1071984270166769830)) (node (node (lf 12013838499) (lf 15436128358) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 1843417) (lf 8523751535)))) (node (node (node (node (lf 1335429) (lf 140203773452495) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 12483354682) (lf 125905692565667) (lf 125905692565667)) (lf 17114325179) (lf 51133398278171)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 102266259734699) (lf 131952670539816) (lf 102266259734699) (lf 102266259734699)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 1237139) (lf 3178761) (lf 1237139) (lf 1237139)) (lf 3959840787) (lf 14832738507) (lf 15504007363)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 16711622837) (lf 1744981) (lf 16175145129))) (node (node (node (lf 1351813) (lf 132507192107217) (lf 1351813) (lf 1351813)) (node (lf 10847144907794660253702) (lf 16912539772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 17248542909) (lf 8191345281055680184474)) (node (node (lf 5570207763) (lf 69826438225983) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 17114587355)) (node (node (lf 7969714099905612644488) (lf 3162391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 7449731147) (lf 130307497681093)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 119311307415701) (lf 7584194637))) (node (node (node (lf 630801) (lf 9445818463007429755056) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 15033573472) (lf 26940786663433) (lf 26940786663433)) (lf 1153025970829394080) (lf 68725987057749)) (node (node (lf 29139004465171) (lf 1153061708313116862) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 972891882010476680) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 53331750412365) (lf 495452590436827174)) (node (node (lf 1335331) (lf 12080685108) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 118761350283414) (lf 132507057823917))) (node (node (node (lf 253969) (lf 140754200232120) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 116558433779736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 17249050865) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 119860593524939) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 3211583) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 1728595) (lf 15638257893)) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 1777817) (lf 62129856897103)))) (node (node (node (node (lf 1597575) (lf 1080995317645164718) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 14630838362) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 423388948615282762)) (node (node (lf 139273) (lf 139105067180253) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 102266661453876) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 12913153249393756454942)) (node (node (lf 18143619751945) (lf 3195149) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 15906513101) (lf 59930162520133)) (node (node (lf 6375596055) (lf 3211601) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 46734814781461) (lf 7449976907))) (node (node (node (lf 319495) (lf 132507192074417) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 10201735192) (lf 127004935774371) (lf 127004935774371)) (lf 12819243169) (lf 9224371956382669815962)) (node (node (lf 3025491222364862709779) (lf 69826371108926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 15637995717) (lf 17114587343)) (node (node (lf 7969822190145161560200) (lf 3162395) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986900) (lf 14027448523) (lf 130307497435301)) (node (node (lf 53328528793625) (lf 1105925) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 972894631594852500) (lf 7315693613))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 252224121671548936) (lf 15436226662) (lf 252224121671548936) (lf 252224121671548936)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 141304359002337) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 1044953874766004360) (lf 123710025212113)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308711) (lf 12396716465226540220432) (lf 128108608413863)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 66526963769429) (lf 139104127590573))) (node (node (node (lf 385031) (lf 17114833147) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 126454038577176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8338874188302428700867) (lf 139103322218701)) (node (node (lf 7822122132367603810436) (lf 17249018081) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 5436448843) (lf 6913040483)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (lf 1515701) (lf 6107586627) (lf 132506789404841)) (node (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 123709622493337) (lf 8523735143))))) (node (node (node (node (node (lf 548869) (lf 69826438291535) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 15101272217)) (node (node (lf 1302673) (lf 16846119099) (lf 1302673) (lf 1302673)) (node (lf 3959808043) (lf 98967321215016) (lf 3959808043) (lf 3959808043)) (lf 11953868503918561476612) (lf 9298167940976811278492)) (node (node (lf 1252017190627065862) (lf 3195139) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16174686377) (lf 139654620758136) (lf 16174686377) (lf 16174686377)) (lf 6241787981) (lf 6913024067)) (node (node (lf 12684861589) (lf 3162439) (lf 12684861589) (lf 12684861589)) (lf 1515673) (lf 14295916739) (lf 16175145189))) (node (node (node (lf 1089541) (lf 62129856716849) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 15435874311) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 1319057) (lf 139104127525053) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 1630403) (lf 123710025195679)) (node (node (lf 3246879176145877762056) (lf 3162383) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12550824099) (lf 1695823) (lf 59380406698020)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 396363501956268052) (lf 60480388087850))) (node (node (node (lf 1630343) (lf 141303419314353) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 12482723857) (lf 127005338427555) (lf 127005338427555)) (lf 17248526521) (lf 53332555816989)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 15637995657) (lf 53332690051153)) (node (node (lf 10404224882845128286226) (lf 3211553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 14966972619) (lf 1062977070777794724)) (node (node (lf 10805829785) (lf 1089553) (lf 10805829785) (lf 10805829785)) (lf 9224227824150620029082) (lf 14967054535) (lf 62129722662957))) (node (node (node (lf 1286277) (lf 1859763) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 86321931657363) (lf 141304358904033) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 6107521091) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3195187) (lf 4093878299) (lf 4093878299)) (lf 104465954128038) (lf 16174948559) (lf 1071984270166999238)) (node (node (lf 3615787041520735256611) (lf 15301640197) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107373) (lf 1777877) (lf 1135037413527748780)))) (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 12080021511) (lf 99517145063587) (lf 99517145063587)) (lf 1564859) (lf 52233044189259)) (node (node (lf 1433735) (lf 8389492828) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 123156577386536) (lf 102815948431523) (lf 102815948431523)) (lf 15369543875) (lf 53332690034767)) (node (node (lf 10671562903) (lf 3260675) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 7315628109) (lf 15504023779)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (lf 16711622809) (lf 1728659) (lf 15638241449))) (node (node (node (lf 565253) (lf 62129789599792) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 16643981319) (lf 56628003282983) (lf 56628003282983)) (lf 12819341497) (lf 121510733373595)) (node (node (lf 1543675923) (lf 1139548160517701820) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 1892551) (lf 140202833862863)) (node (node (lf 101715094462601) (lf 3293455) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579221) (lf 7449747535) (lf 130307766132963)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 121510330785941) (lf 1941613))) (node (node (node (lf 6198790635083801870468) (lf 8892402629997261095088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 855787295642878112) (lf 68725718605901)) (node (node (lf 1220629) (lf 1153061709118554334) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 15638143185) (lf 53332555735073)) (node (node (lf 102814874558611) (lf 3309861) (lf 102814874558611) (lf 102814874558611)) (lf 6936804533563976614036) (lf 16040845519) (lf 495452590436827174)) (node (node (lf 15100813469) (lf 11274616837) (lf 15100813469) (lf 15100813469)) (lf 1548349) (lf 14966907031) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 141303956185273) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 141304224751841) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3178813) (lf 6241394717) (lf 6241394717)) (lf 104465551376534) (lf 132506252353741) (lf 1071983720075411622)) (node (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 16711950553) (lf 7584211023)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (lf 1564847) (lf 52232909905995)) (node (node (lf 1695919) (lf 68726725247036) (lf 1695919) (lf 1695919)) (node (lf 102266125508770) (lf 136350717116456) (lf 102266125508770) (lf 102266125508770)) (lf 14295867589) (lf 69825498701855)) (node (node (lf 1302679) (lf 3211529) (lf 1302679) (lf 1302679)) (lf 11289668610479358230546) (lf 15906480331) (lf 15504007331)) (node (node (lf 4228112411) (lf 3293515) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 48933972369477) (lf 16712016041))) (node (node (node (lf 1613957) (lf 132507192107185) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 17046683655) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819308721) (lf 9224371956933029675162)) (node (node (lf 1812127763) (lf 8523726942) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 14967070879)) (node (node (lf 7969822190145161576596) (lf 3211543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286629) (lf 6375989319) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 121510330671253) (lf 7584194605))) (node (node (node (lf 237573) (lf 811091) (lf 237573) (lf 237573)) (node (lf 2066251531580122365960) (lf 15301640209) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1153025970560958624) (lf 53332555767837)) (node (node (lf 46731190509587) (lf 1148555359906676926) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 1044949476048404616) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 62128917192783) (lf 128108608643271)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 122060287819926) (lf 139104396091597))) (node (node (node (lf 385041) (lf 136904768684216) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235342531) (lf 123709890928845)) (node (node (lf 117110136316053) (lf 17249050849) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215841098488869093392) (lf 131956831289446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119860459299010) (lf 9445746397715736690848)) (node (node (lf 3394471143134332141588) (lf 3244351) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279119897) (lf 6107603027) (lf 128108608659625)) (node (node (lf 15235113123) (lf 16912449541) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 16711884953) (lf 62129856897071)))) (node (node (node (node (lf 1335443) (lf 1144046262788145326) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (lf 17114325151) (lf 423388948615282714)) (node (node (lf 270353) (lf 139105067049149) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 12913288357382577569822)) (node (node (lf 2066179465188917542920) (lf 3244301) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12148170899) (lf 14832738501) (lf 59930162520101)) (node (node (lf 6375858207) (lf 3342673) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 51133264076869) (lf 7449976875))) (node (node (node (lf 581639) (lf 132507191877809) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 11274616849) (lf 11745435815) (lf 11745435815)) (lf 17248542897) (lf 1810525)) (node (node (lf 10134659219) (lf 69826371108926) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (lf 14564335815) (lf 17114587295)) (node (node (lf 1269787) (lf 3195163) (lf 1269787) (lf 1269787)) (lf 252230719546621972) (lf 14027448519) (lf 1062977070778040516)) (node (node (lf 53328528777241) (lf 1089543) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 990909030104334484) (lf 8389501005))) (node (node (node (lf 9887797121271134814212) (lf 2056419) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589128) (lf 16107044881) (lf 252227970163589128) (lf 252227970163589128)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 17249067261) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 141302345490653)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416508055) (lf 14027448525) (lf 131407143526599)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 53332287332377) (lf 1135039063399366860))) (node (node (node (lf 385055) (lf 16980599003) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 131951596797976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 139103322218653)) (node (node (lf 7822230218758660702340) (lf 17248952545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 136355548954736) (lf 16174686383) (lf 16174686383)) (lf 5167996997) (lf 827491)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 6107586579) (lf 16712016103)) (node (node (lf 55528088969251) (lf 139271) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 16711885013) (lf 7449927759))))) (node (node (node (node (node (lf 286727) (lf 69826438291503) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 136904298930329)) (node (node (lf 1433745) (lf 1144052860663316666) (lf 1433745) (lf 1433745)) (node (lf 3959775267) (lf 102265856147496) (lf 3959775267) (lf 3959775267)) (lf 11953940561512599404548) (lf 9298154428528259072156)) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 8855234388183685070992) (lf 139654889193596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 6913024035)) (node (node (lf 14832345237) (lf 3211591) (lf 14832345237) (lf 14832345237)) (lf 2039993) (lf 14295916691) (lf 132506789388457))) (node (node (node (lf 73733) (lf 62129789829200) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 15436144742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 138003676373211)) (node (node (lf 1450129) (lf 1153060609606910172) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 131953475846196) (lf 4094009381) (lf 4094009381)) (lf 15503777987) (lf 15101321423)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 5436465227) (lf 55531914428452)) (node (node (lf 14966595743) (lf 3342685) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 414377900465750036) (lf 60480387891242))) (node (node (node (lf 9739988966106397196292) (lf 132506789224625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 12483436602) (lf 15503515811) (lf 15503515811)) (lf 12685025441) (lf 51133398294605)) (node (node (lf 12013756563) (lf 140204578824415) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 14564335813) (lf 53332690051105)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 16040714443) (lf 1892455)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150619963546) (lf 14967054487) (lf 68727060930637))) (node (node (node (lf 1417349) (lf 1728691) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 16912621692) (lf 128104984289447) (lf 128104984289447)) (lf 6644392003) (lf 139103322218715)) (node (node (lf 99516071190675) (lf 17249067249) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 123709890961569)) (node (node (lf 6241361947) (lf 3277107) (lf 6241361947) (lf 6241361947)) (lf 104465954128022) (lf 132506252353743) (lf 1071984270166999206)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 16711885013) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 12080701492) (lf 125905424130211) (lf 125905424130211)) (lf 12819325103) (lf 52233044189211)) (node (node (lf 1695879) (lf 8389492796) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 1253527) (lf 3326211) (lf 1253527) (lf 1253527)) (lf 3557187603) (lf 14027432139) (lf 15369789635)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 12416622761) (lf 14698569923) (lf 16712081641))) (node (node (node (lf 1122437) (lf 62129655382064) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 16644104312) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 138003676356763)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 140202833862815)) (node (node (lf 101715094446217) (lf 3326223) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834789) (lf 5302214727) (lf 128108474425541)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 121510599237829) (lf 7584194661))) (node (node (node (lf 237585) (lf 9445818464107209818288) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970829459632) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 1153061709118554302) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 15638077577) (lf 436900847076180048)) (node (node (lf 120409073885339) (lf 3162407) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 56631426072614)) (node (node (lf 15100813465) (lf 11275378728) (lf 15100813465) (lf 15100813465)) (lf 33539064504365) (lf 122060287918278) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 140754200363224) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 98966247473176) (lf 128105521225897) (lf 128105521225897)) (lf 14161584323) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 17249050873) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 16175079633) (lf 132506789404901)) (node (node (lf 12013854883) (lf 16107217008) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 15101272217) (lf 7584210991)))) (node (node (node (node (lf 1204359) (lf 1144046262788341966) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 14228185172) (lf 99517413531813) (lf 99517413531813)) (lf 1564831) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 141304224768237) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266259726498) (lf 138549740404776) (lf 102266259726498) (lf 102266259726498)) (lf 15369609413) (lf 69825364451407)) (node (node (lf 1253401) (lf 3227913) (lf 1253401) (lf 1253401)) (lf 1482931) (lf 14027432133) (lf 1035953273856082082)) (node (node (lf 6375596059) (lf 3342667) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 51132995625029) (lf 9150666052579048063144))) (node (node (node (lf 73735) (lf 141303419363561) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 17046757502) (lf 96218610196643) (lf 96218610196643)) (lf 12819308705) (lf 9224371956933029609626)) (node (node (lf 3422773267) (lf 8523726910) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 14027382981) (lf 140202699612367)) (node (node (lf 7969822186296669536392) (lf 3227927) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 7449731143) (lf 130307766132901)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 990910679573217476) (lf 8389501029))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 15302008932) (lf 252227970163589156) (lf 252227970163589156)) (lf 1153024871049330848) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 141304359002361) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 1044953874094915720) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 62128917192781) (lf 128108608643239)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 122059885166742) (lf 139104396091565))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161633475) (lf 139103322218709)) (node (node (lf 117110136348821) (lf 141303956250849) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 136354877866086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119860593516738) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 5704933443) (lf 136905372803303)) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 15101272277) (lf 69826572574799)))) (node (node (node (node (lf 1597587) (lf 1144045712428351662) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325103) (lf 423388948615217178)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 15101321435)) (node (node (lf 3246879176145877778452) (lf 3260685) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1532083) (lf 15906480325) (lf 55531981545509)) (node (node (lf 3468267126628559306774) (lf 3162451) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614182553) (lf 51132995510293) (lf 7315677227))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 11275477032) (lf 127005338443943) (lf 127005338443943)) (lf 17248542881) (lf 53332555817045)) (node (node (lf 10403094675) (lf 69826371108926) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 139650460008506) (lf 15906349229) (lf 15906349229)) (lf 15638077639) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (lf 270245118056103956) (lf 14966989007) (lf 1062977070778040484)) (node (node (lf 10625473221738958618640) (lf 1106053) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 990910679573102740) (lf 8389500973))) (node (node (node (lf 1286289) (lf 2056403) (lf 1286289) (lf 1286289)) (node (lf 252227970163572744) (lf 16107315312) (lf 252227970163572744) (lf 252227970163572744)) (lf 5570601027) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 141304358969585) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 5167996995) (lf 123710025212065)) (node (node (lf 981886983818403986) (lf 3178801) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819259543) (lf 123709085573325) (lf 131407143526567)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 66526426865689) (lf 1135039063399366828))) (node (node (node (lf 647199) (lf 16980598971) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 9482770506747171700960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 138554572243056) (lf 11879686313) (lf 11879686313)) (lf 6241755211) (lf 6778806339)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 12470404363979179180050) (lf 136904835915945)) (node (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 14564368537) (lf 7449927727))))) (node (node (node (node (node (lf 286739) (lf 140203907735783) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 1695889) (lf 2072701) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758931139) (lf 9298167940976408625308)) (node (node (lf 10268893331) (lf 3227907) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 6241755205) (lf 811075)) (node (node (lf 14832607389) (lf 3227975) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 1794259) (lf 16712016101))) (node (node (node (lf 172037) (lf 62129789829168) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 122610379350171)) (node (node (lf 1712273) (lf 1153060609606910140) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 1695943) (lf 17114603743)) (node (node (lf 101715094462613) (lf 3244303) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 5436465223) (lf 486444291670442020)) (node (node (lf 10671579287) (lf 3162463) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 414379549934518292) (lf 59380205174826))) (node (node (node (lf 9740061023700435124228) (lf 9445818464107210014928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15503581351) (lf 14227767313) (lf 15503581351) (lf 15503581351)) (lf 17248526497) (lf 68725718605909)) (node (node (lf 14161240211) (lf 140204578693311) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 15638077637) (lf 53332690018385)) (node (node (lf 87421711769747) (lf 3195173) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 14966972615) (lf 60480052543558)) (node (node (lf 15100813471) (lf 10200743941) (lf 15100813471) (lf 15100813471)) (lf 9224218816401005428890) (lf 14564253847) (lf 68727060930605))) (node (node (node (lf 1679493) (lf 137454121795762) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 3615931174303144902723) (lf 123709890977949)) (node (node (lf 117108257235091) (lf 17249067233) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 123709890896033)) (node (node (lf 2214830101) (lf 3211577) (lf 2214830101) (lf 2214830101)) (lf 101167016493206) (lf 15101206733) (lf 1044962122311188646)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 14564368537) (lf 7584211047)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 12482723847) (lf 99517413499043) (lf 99517413499043)) (lf 12819325087) (lf 51133398278219)) (node (node (lf 1433759) (lf 8389361724) (lf 1433759) (lf 1433759)) (node (lf 95669055742114) (lf 126455112319016) (lf 95669055742114) (lf 95669055742114)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 13758980293) (lf 15369789603)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 12416622745) (lf 14698569875) (lf 136905372803241))) (node (node (node (lf 1220741) (lf 141303419363565) (lf 1220741) (lf 1220741)) (node (lf 10846892702916925472774) (lf 16912449543) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341473) (lf 9224371956933029675210)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 119859250413626) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 14967070927)) (node (node (lf 6789122479188201341064) (lf 3277077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834773) (lf 6375989323) (lf 128108474425509)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 121510599237781) (lf 8389533805))) (node (node (node (lf 368657) (lf 9445818464106941382832) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 15033171985) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970829459616) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 1153061709118423230) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020804) (lf 3579091739248066953248)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 1712209) (lf 60480052314150)) (node (node (lf 8264866511433774596240) (lf 12080021509) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 122060287918230) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 140754200363192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 102264782405656) (lf 128104984289417) (lf 128104984289417)) (lf 15235326147) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (lf 113263389532354) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 8855446076609906966672) (lf 136904835916005)) (node (node (lf 15235080355) (lf 16643981317) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 2040025) (lf 69826572574823)))) (node (node (node (node (lf 1335431) (lf 1144046262788341934) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 14630469639) (lf 125905692598437) (lf 125905692598437)) (lf 2089151) (lf 50033349713947)) (node (node (lf 1187857) (lf 141304224768221) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 15369674949) (lf 69825364451359)) (node (node (lf 48932092846103) (lf 3178765) (lf 48932092846103) (lf 48932092846103)) (lf 12550840499) (lf 14832771277) (lf 1876069)) (node (node (lf 4228112407) (lf 3178833) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 51132995624981) (lf 7449976931))) (node (node (node (lf 188423) (lf 132507192074449) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 10200743953) (lf 11342766243) (lf 11342766243)) (lf 17248542905) (lf 9224362949183415074970)) (node (node (lf 5570256915) (lf 8523595838) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 14564253893) (lf 140202699612319)) (node (node (lf 7969822190145161576584) (lf 3277079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986916) (lf 7449862223) (lf 128108474179749)) (node (node (lf 53328528793629) (lf 57349) (lf 53328528793629) (lf 53328528793629)) (lf 279255615845777434) (lf 990910679573217428) (lf 7315693645))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 216195324652584968) (lf 15435874321) (lf 216195324652584968) (lf 216195324652584968)) (lf 1597507) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 1044953874766020744) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606359) (lf 12396644407632502292496) (lf 131407277777063)) (node (node (lf 3422855203) (lf 14227767301) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 1777753) (lf 139104127590605))) (node (node (node (lf 253959) (lf 1153058409375531192) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 125354526933016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 123709890928797)) (node (node (lf 6641530511650192507012) (lf 17249018097) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 1679437) (lf 1859683)) (node (node (lf 10537361557) (lf 3309887) (lf 10537361557) (lf 10537361557)) (lf 1405189058262794264) (lf 5704933395) (lf 16175145191)) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 136904298930389) (lf 69826572574767)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325087) (lf 414381199000682522)) (node (node (lf 663569) (lf 141304224653501) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 123157382692916) (lf 7315234859) (lf 7315234859)) (lf 1468216364241534982) (lf 123710025195727)) (node (node (lf 3246879172297385738248) (lf 3293453) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1466531) (lf 15906611405) (lf 59930162274341)) (node (node (lf 10805829787) (lf 3277139) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 414379549934633028) (lf 7449894987))) (node (node (node (lf 1237127) (lf 132507057856689) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 12080021521) (lf 15503532199) (lf 15503532199)) (lf 12685090993) (lf 53332555817037)) (node (node (lf 12013707411) (lf 141304358887647) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382921) (lf 1843297)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524872212) (lf 16040730831) (lf 1044961022799544484)) (node (node (lf 10625756950164884652048) (lf 139269) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7010609527555859234970) (lf 14564352199) (lf 68727060930661))) (node (node (node (lf 1417361) (lf 2056371) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 16643981329) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 105181121517887267174711324)) (node (node (lf 83417800140907063963435012) (lf 141304358969569) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 6107537483) (lf 123710025179345)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (lf 12013854871) (lf 132505178595533) (lf 127008828350631)) (node (node (lf 6644097059) (lf 15033171973) (lf 6644097059) (lf 6644097059)) (lf 11658900734476825231388) (lf 66526963769369) (lf 1080994217999302828))) (node (node (node (lf 647215) (lf 17114816731) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 138548666662936) (lf 32438613270563) (lf 32438613270563)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 139654083887216) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 6778806307)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 1745107) (lf 15638257833)) (node (node (lf 29140078370853) (lf 1105937) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 136903762026649) (lf 8523735119))))))
set_option maxRecDepth 524288 in
private def p2476229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ca5e7c8f119622eb43e98bce996322a4453867f185132be1e58454985b15ac6164cad870208fc13c4bad87f62eb2655c5190a2a1cea654c80b04861d92653c38106c532866508ca58cf21f5c4524ca197b23282651c1cb0cf61bba650c8a5114e19ec5d64c658966319264fc51f00de19ec3f14c9d8b1212c43b185d51016202408980949937146c24d4c999016213a5f1c0a3014e2f8c5284c93991e1f5c3ec8c92992f1c2c39f4c95991e1f543e98c93966a01bc648c3fb1151323e45288a707f22cd2646c87910f62c0c3468ad69917161c31c862f0baa030c33881568977173c25d85d4991306840d68450966b19c459a4c87882e21e44674c67872e319a642c6030de5320e1fb834e990312a43b14c7f90c216e263ec5e7178931ee35286ea98f31ddc3b24c058302147c6024c778606113263ac48b0e7d31ce42882dd108d31c611b836698df21941b24c6d862a0d42635c6a518d3129c2e94c67839a04da632c8090ec5318e024813698c312e42dc4c5f892e16f262ec7b513c5316e15c806e98b3105c1b24c578f0e21ca62ac60710e1314e303887297fb279c61a89e292eb02042048929135e25d25dbc2270e9d24b610c87850e7906663d7888c822f100c5bc400181fe2ff44f7800106e600a40138b910676274c1838be508160e041b589cb044e2eda029c4ad091e2fc2000cbfd13de03fc4e78bbd082e27dc18a837906ce100c0008375139608fc5bc89e6800303fc4e78bbd082e27dc201811700a626fc0138025000226dc45b8123033224b408181bf126226cc4a0452b8a5214aa628c38d17d1313e43f88ce989b12ac26b4bb1871a2ec2625c4ab0ba9269e4d989a698930bdc2254bd58056009c5ea4c47862e0f841a6492d8056009c34486c50d1a169c4ed89d70b0e178c2e7490f8102243c4964c4587a20ec2621c7e91165301e2c38c0697fb17bc5fe4c3f90ae168a5fecb8d0bde045c07f802b004e23e447689df13e62ff447b89eb11c227dc5b1857f0ba21a242558c3d13cd2ff65ea89d697171e1c4b9c38510e5065e1bf8872822f045c2eb8b8b13de17742ef89d713be065c5fe49098f9e01ba0cbc9c1137203fc2bf85cf16e6151c35480950582065c2018001136e040c5de8935139e24244b98b9108112ff607f8bfd13ee17744eb85d7187d31061fb88a8987f15fc2e78c038d1222da5c5c5d701fe2e3447c88e111ee300c4ef89f713d6275c5c58b6313ce1a2461ec7ef116530ee40188b298730e2461bc79310e530d60158029173930ce24b873a98631f4c3ea817d00dd30be3e98850985b1f3c4284c2b839630a63e98c04984f105c5de4c258fde308e37c874698431be43a64c1f8df21fbc3a44be588162f9260ec9251002020260dc23f0ec92fe618e842117f1306647c8b8c982f1ae460ac8111195304e3858c1189561d8a607c027004a048a606c2e50129302e34886d50a5714ac4594c09872221c2603c69d0b9d30163ea806e980717742ed89df11f227ba600c78d10d92e2e2ed8b8a8ea31fe43a84bff892616d249cc9b312712ff62ee85df13ae2eec4ef4bfb895617425fcc88107852fde3ff88b4927726d449d4bf5863a0f9c1e14bf38f7e2d9a5f8c4e708f12fbe22183c297db1fe44594beb87ee0de42274be98606114a5f3c3ed07852f9618e836486930d243a04be38c021bca5f0c7010e912f7e24c806e97bb1e1c4364bdb891a16d25ecc7d900dd2f5e1cc886e97ab19442d34bd383ce0a3a5e8c68911652f3e33e88a4979b15042774bcb91f221b25e4c5e510e12dd6015802716e92f1e1c8886e978b15fc2e84bc38f262e9a5e0c87b0c652efe34688b6977b0c541bc8364977715fc2f086a70b9d2ee62f485ce976f00a40128258976b1acc2ea4bb384320d325d8c30308a92ebe2528b1c975b0fe40374bab862a0dec1b34ba991da21c25d3c5ef10e52e963f788b497471efc4f14ba18d6217525cfc641111d2e7637c8724973726e40118b9986420c7c0104951936225425cbc8ed172b0e144374b9391b622925c8c309171f00a4013833a971b0e144384b8b93ae2e262558b72970f1e0c24b84d8970b1dbc4364b838bf621b25c0c39116ff23dc4374b7d89561d9a5bdc9b1130d2de63fc88b496ef0de45b84b758ae6168a5b9c57f0bc617425b8c3f708a92dbe18a837f06cd2db643c88db16d70fdc4534b6986120f4419b4b678df21c8a5b2c3f300dd2d362888b4c96c715fc2f285ce85870b0c1434b618e7e1cf428e87d100dd2d662a48b5896bf204c2a4809496bb1bec3d687a296b71bec3da87a096b30ba404a4b578e2600825aac6fb0f512d4e28982b100dd2d4611381f496971c345a54b4f8fce2b7a5a6c51311492d2e387802096931c3c4334b47901a235c4654b4594ea036c54f4b17962e00325a1c0cb0b412d0619b8b3f83ee1d0259ec4250d76234a59dc1550c652ce62eb85cc966f240c0064b21801a08145904b358cde01ba599c323064a0082598c5f10ba12cbe4928b2d80b62cae482891896531f9c3a44b2792020354592c8ff00192c8e0068b2180b623fc58fc9b3122d2c764318b0e963712ac2e64b19894213b423c4b178102240c4da8924962b24940404b1384721d9a588c10d0ba12c3e11f8766961b03cc2dc4b0b892e16d2584c157001e01ba583c02f017a05dc0ab808300dd) (q (ReplayFast.packedGroup 6 0x29c051805d00c21bcc3408d9d14ba36ec6d94d9d814e02946ce4dbb9b761dc452c4dbb814e028c3798a511b6a29a46dcc7ef1b6f1a344594db590f2232a6d9c497014e028426c4daf810a021c3858818989b368c05380a11b5e29643b88c4c9b631dc439d4daf810e36bc0428745103136be3e680a7014a01740308daf0e161db439d885111de125c3404daf8f9a029c0528085010e207446b8da89b5b15fc2e64da38bd2368a6d5c70b04321dcc39f4ced8f9a229c69f8cec96e30294051839116e136a63c188509a231eb46884da7924e02026d2c76d0e75368e02e80610bc61a026d0c6db190d367e1bc844a9b3b1f344264c8791b6321a5a5cb4b14a9366e18e88669b33129423c4d978f7e1c826cac01d02aa33526c9c28f078136463d7882697bb175c5ee4d8f8c76223a6c6c8e1014a028c20b838508a5362e2fe81389b13332452e4d8787a2223a6c2c4211199360e3c6884e9b03201c6bfc70114b135e63bb878314b21be452a4d638f7e222a6b0c323051d34f61e5844a8db735e452e8d3d1ac6299453486890c76029c05280a3010e020c45988b7111e222c3f2840307961eac42686db0d7a112c313862506f229041e88d609af334f46a94d75881629126b2c819119934f602e80610d4e1ac43418cd91a7a1a9c6b2805d00c21ac43418d750bc621e42bf80a7014235e41c08d7f16e613440888357092e219c5ab87949aff297424e84ab14b235f63f38d7b8e021d1a6bcc6a714a2359452e863b1a7a017403086b10d0635d45308689014e028c05085e309b2135c23d84970b6612742e584ab14aa04c452c86f91472177c3a3872110421b326bbc7e70e8d35d62f288d5171935ce18e83c09ad7032c6b54d7181da0d4a6b7c10d18f935b60f9828e9ad711ec2dc4d699a6a219a6b3c20316cd359603086b100ba1a9c34188d710f23334358805d00c21a9c34188d7014e029405188c908a611441b683cb11460f9c1fb8851148a290418487910f06295451e8203066d34f6030805d1a7a1a9c35886809a7b34f46b1c6891aa6357452e4d61948a357e18e83c29abb29a445987e50ff229643bb8d5b814e0294427889d109535664748d578f1a2e526aac8f110a1354e53486891885351e6a58d469aa31eac3904d4f895629626a6ca591a97029c05084ab0ef617bc26b4d4981b60cea6a3cc3d14b135163bd886c9a87028c0508d41821a0e0c09b4d3f8bba33125bbc0a501462dda69ec06100ba1a1c34e86849a770c541e14d3980be27140f4821c9a6f0c545204cd991b6336269ac01b003a1c525abca01138a1c445ab4d3388f61342698c403116d34be1e5888e9a5b080c5ce4d2b871621c2694c7e51095349e6218a5c9a4b1bec691c7ad0e45348640e884c9a3f0e241b34cbf997e17c451c4d1d83721b5268dc85b1a3309143b54d17848a1d9a68ac5e31491343e43d8665115132fe68887b50f5a299452e88f1197d33562778638997f343c3d587b514ca1eb452e8d15014e02940438085197e33544264d1590f2235c4534d0f9a221ed453283f71a1d344e43c88d71149343e2f78a610796032c0698d0e9a23034c6864d0f94820dcc19f4d0d8df61c8a685c71510cd34263fc87469a0f22044664d058ff21d22681c37908a934063f2874899ff138c3104cf78d1218ba127c24f023d33c63da889099db0fdc5204cd58eee207248bc3cb19d5034e2f885e31492034c53287b50bd2240652888ff8ca2222a069c0d3147a080c10081fb19ee178c5248a391482175c043806100ba271467f80cb068a03e400e80a9018202f42778cf119e627f44e0809719da11fc00688ff1202245c02d8653037616842b98a4d10f6335431c4ced8df61c8467687ab0c7618f4455887b149933fe0698a3d03ee080c52083f7062a0d4a67ec47b0b7533ee3d588aa99ef034c51e8203148207dc67b8a650f6a178c2f88a4919de0f2c44885e90ca2294267cc5750aee2c8a67bc0d3147a080c52081f707ee0c541a64cf586320c6c0104cf38df61edc240872099e317a45284cef80ba27141a68355063603e2676c6fb0e42169c2cf87b70aea339a65fc0a7014a1eac3d68cbe99d71ed44464ce986fe0d42673c9fd1382025c06780d9164533961e5834c99c721f41e04ce18df6334e3d68720966f1eb452e40d381a629640fb80a50142334a481c9b512052416482847f166d2cbe597808099ab1a243684b1f80b62c7c4a640d38df6335452e87ad0fce07dc2eb80a501421c843a48827044e074c150827101a60dec52040d3849627f44e080a50142025c3a48747104a209c11384590a0209c41b68ce1120a240c48c897d001a016c241830d01a615dc19c81710b41338616289fd129e08ba66ac1f70df633544728a690ff202940508749044e1e4413a4cdf8f521e8c27f84e499ab029c0528cd519bb1eac66dc79110a1336605280a31979335e06b833899ab07dc37d872108f6029c05280a10f22213c13a84d30fca1d2e113849d0e95334e3bf823f04e933463448632999f245c02d4ccd882e2332661c6890d1a330a665c40b089533263d7888a998f10442284cc581b61682661c62f14992c964808b2499831ed44454cbf90a2297265ec41708a532ee06d8338997311ec2694cb790ba2cc60868b30931b26cc4c64cb588d6143c24d4cb383ca0d6c1a84cb18b02) (ReplayFast.packedGroup 6 0x35c1ec83389cab05bc19c491f80b626ac48f4e5390a61c82728c1850dd9393e3d587409c9b190455f4e4b834a114a724c1cb08a1240e481800c9c8f19046644e45958a1fe45664b2b85e6016c595895e9c871be43a3885908c6127a720c45d1c7f016c241891b12ff26c44bf4e3d81960ce24bec9b512f938ee1f388a69c73079c1114e378f7e384a71ac2ad051d07b60f681eb0781364e42d88630e1e364a719c641111538c615683c09c5f0b7c1e44e2d98862b1a715c85d0b9938a642e85ce9c4f144c3f04e2589161cea711c6890b99388625185cc9c3f1ac44694e1d8b0e219a70dc19f02ea073a70cc27d16b9385e2a784d09c2b1e244374e1387962232708c79310e9383e1c0831d06c608fc5628a15149208ec5f28113012a1c041138e0f159a1d241c0831d06c608fc3fc8ac49c1f220435c88d30fca2f82706c8fb0ada213a5d9c381063a0f845d94e0b892a1cea704c08112462442484c7ab10591f763e889088fb71f6c03687dc9ad3031c6b449839366260a703c7230e521bf42414e05847e0d8a701c24506d5380603580690fbd37fe2c0866b115232c46fec62f057a05e45a6806e9bf71c2c6fcc4a90ecd37de32b888f02d21b4268bc7131a2d37d620f8b589be70b8c1474df18cfe19f40374def8cf219ec0374ded888610c41b14deb86a20d340c180f89bd3105408483649bcf21fc4418abc9bcb2b6c4408aae9bc700cc39f4de1841a1cf2606c0411819377e2108cb89bb7203c21188cc9ba70be4407884e9b9700bc01985b89b7710a44674d9d8afe17942db4d81945a02526bcc1ad0ba9248e4d989229adb11ac2774d5d8bf62b5a6adc02f006616ea5a5c8071695352e18483369a6f10841b54d218f56222a67ac2270e9932e618e836a991727145008cf48eb717ec6ce435786ae29842f7835714c22e341ab8a6111da1d6a5f1c8e110e11d6e1ab8a610db61d6c35f88f917c51d6e1ab8a61189a161c36d805d00c21a1c2f285cd0bca0e1443888f71b1a29a46a58a5d093a29646128d9d14a90d5e3ad83569667178c6dd435794ca18ec6458a69111e0f2c65c8c4d0b0e01740308d210d0e0d5c52c8b331482361c5228883063a102c1e08867010a017c6b64b33814a028c1bc811708950d5e31d888f0796222c1ab8a5d189a161c36d8b33148a361c520831506f20d3c2d78dba96671eac6268883166534861ab8ced91f6297265ccc8b14ca0d5c52e80a7014a0214043863b11161eac69080a7014a1eac428876d19712cce65c89c514021c2c3b688670e7612445994cb98f6a2952493c0ed069d1d6e626887b06ae29742c386db124e17542e78cb909622e6443387530eb6356a65cc35714ba322c04280870982372a493cc8b06ae2974088810d1472249c24e8cb911e22964626866b149229a443d863b0ff21d1c42986f919da295265ccc4d10f6161c5ab84b11bbd249e0888c4d10f60d5c52e8587124e2d5c3bb8767130f0d7c433492794b232e462686650cd6294452485d906ae297431d8987124d32e664587f914d1261e05380a110a635e465c859e924f31342c38c8b14d219945288a590db617341ab8a5d13fa025c04280870e8e1d246ae881d0d261a446ad88b50f060b4452a808101a6249c39289b108b2261c24f4c8b86ae297462685870db6020c043806110fe34dc46b8dd3119e232c52c87e51b021d1c24e85d508420d74645886708ee13ba69bcd3706ae297436d80a70146238c6eac5e90de534de5328c4d10fe0d5c52e85870db6017404380610c761a1c69b87e5100e360452c8747093a222c6d685d50f561ed42d68a551b46375438688670e821cec6df87851a7137564e28a0100422e645a44d378db631341ab8a5d10fe2d2e47288ca86af34dc2f18c4d1bb621ec69b85870db60d5c5a58dd50946377e5cc88669bab1b6c62685871a6e29246ed835714b22d2c43d881f010a020c04385d5021a28e440c87010fce219c183831d06ba0c545228c8b11a6290426d8a6906e6036c3d48ba507460ce25a5c9c5140237542ea81111a222d2a6eac6f714b212743a387ef1ba92e664e28a0117313776190815686af31346ed887b0b0e1b6c05280a3095617540888b571bba2284433835d06ae112a6eec6db189a161c6ed84ab0baa04445ab887b103e0214043886706be0d743b588cf1035376e69b805d00c217a43434dd98e1636fe18a88669a6f18ec69b8cc914c936864e28a0119ea219a6a7c397089534de62685870db6173c6d08a690c761b6c62685870cca29443358a490bb221ec08681110b9a28e424e8dbf1a9e1fbc3a388530b42219c06d8d369b7f1bdc5ab8dbf14b1375e20188b49b4700740618cd4989b1b6c05380a300ba01846d18c4d0d021a1447986f29bab321c5344c4d9b461b6c6dd8c4c9ba7235c4038db49b9b11ec26c4c4d94b2313433a8a51149a373c6e68a689ba31d1c24e8dac9b9f1a345f64dcd9b4231326e5c81d1ab537263fc8a589b8f1be442c4dc58d1a310a6e1c77b10e537063bf8cac9b7f1fbc3a34c4d989a29545328dbd8c763302626cda3189a0174030868314ca1b6c05380a30de618ec47d8d889b7715fc58d4db38fd222d26cec7871b6531366268d9d14ba1e0c6ad4d9d9b3a23cc6dd8a691b46293402e806114a21a046d987711b7229626ddc8db1b3b31346d18a4d0db6))) (q (q (ReplayFast.packedGroup 6 0x1fe45794f2f8e162b1c3e688490eca1cf4180824504393cb66218ae09e5718f42d04b838f0e2e0a794c78717293c9e3808f258ee22be2791c583092211e2790c70b18653c7e177882a9e3b1c8c58a87b716593c6e45b88b30ffe1edc3dc83cf1e33101c78bc405165d3c5643183649e270384485892e9e2322cc62187f915aa0e14569877510dd3c3e0a08b229e1b310c5484f0b8bfe34aa784c38514613c1e04f809b0da93c161c28bc89e07293400c8015002e264a780c9db142e292c5448ad704060dc47784eff8e022ba277ec485001a260277dc30910b13b9677281429df30c7c1244ef7969a11e428e851b11493bd60de890d12893bce37d88589de30c2442c833b1a961bf437f80dd01aa0f345928ccf1ddf193c776c4810b3d3bae38088589dd3241c4c84ee7928206f20b0c5730c7a1b34368852b123a25140de81610c353b9649d8b149dc7281c4e58a3b116e101c202863d10b2168430d86190dfa1bfc36680ad0a4a2c5a770c63d10b21e7c30c4c0b8da2302c3278b2e991b32345714edf8b7211a42e84edd95c6190456b4edb8d721aec00c4ed98a7a151c26b4ed79d7e11cc2e84ed593de2b8c5158a5f15f629f436886cd037606e4769c5550aa62cba262c4c50992212a768c0f507ea0d3a767cae70c822b6a766c1a5039d3b2e3ee806f1d9312643a04ec785c60b9c0fa4ec584861daa761c7770ec53b062a3854308f13afe021803f0ba113d62a184f49a0b1c046824eb59d6a3af63da8af09d772bfc57c8eb98fce1e8275bc1ab02ad3ad67558af09d6732fc52a4eb18df63abe3da87209d5b26ac755c6fb0e413aa63d787b515d5378e0188de29d4f00c401783509d4b0c644334ea389261342750c48909a13a7e38887629d3b0d3c1aa8319043d3a6e2c085b70b6a03d46b68e9982ae18da74bc9f114c201ba745cadd0c822b42512ca251d16222a74ace910d0616d2749c03309223652748c5b9030a16d2747c31b0b0a219a746c11106c93a2e44683d1153e190454e4e89932619044ff4be780360c6c5f34e1b9b0e222c3df8aa09b2b00fc0208368994301ac0ab4c9d808601043b54c95937207ac1b14a2983ce28a25fac20316d12f9e0768a3586a20d3c15c821e944b28944454a318bf6370a516c5fb18ad28a6156821c944b2ac43208aae944308045b34a1d8e22327250cc8f3194128564418d94942321ec64a402193da0082502c9d9140928064fa8a0093ff27844ff49b993e226e24dac9f9136926ce4e889b2936327244d849af93d226ba4d5c9e51355267e4e6899e933b27544ce499393ba264a506c87d17cd28262058bf4812b271404a498f938a263a4c4c9c3131100f6016803c92f3008c4bc49bd8062386a025c02d0095011604c8044808f02640234045806a0112023c035008d02564de80948033006404a4017802e025200ac015012900865148020940b28540104a01946200824ffca1d004126e65168020936b28d401049b3941a00824d8ca05004126be512802093572884010499f941200824ceca110041264e50c8020931f2804010498993fe0082045c08b0041022604480208087010c01040418082008201ec03d004125e64dc8020811b0234010403f807e008202dc97900b500364bc800c810326ac040496f9356264a48ec9af123924364d7890c921726bc4854965935e2622483c9b1120d25264d88948926b26c449a491593622452490c9b51241258e4da898e92af26d44ab4947936a251a494c9b3125125564d9896e929b26cc4aa493193662532495c9b3126115f64cf857c925326742be431392ca0c4a490c963062502064958080923b24a4040405b9242016a48dc91b00b5243648e805a801b2434006490b92160032483c9070019327600c8c9c9ad321e44334c0581463012062c0c51ad1368e2c78da29b2b163c6ca4c9591e23252659c31f19651d4638087509d0f21f44544df5808637d26fdc7711bf53a163c48bd69c070c7c7014de9870637a25f3c31717cd32a63898ca8994723cc6514bf590fa2fd25afc04316bd0bd604e82f4837b026c0de41bf813606fa070c02701c10bce04e82f2840f00a4103420980520822081c0370205040601b8100845f00e41174231807208c2119c0390465127e01d849e890b00ac24244838056120a2abc09f0aad2d1e43c8b46808b00940224559813e1562023c025008d037e01380de9c731e1c5d34e1b855a38e264dc8ed1ce92dc64768b70967b00cc64d456f91022cf2182c0a70add03de01780f681f700bc07d40f9805e03e207ec02f01f90b0e0528304809700f4025429985320b0a0e7c0a3039d2d660218b58844b00c411242498082092224dc0330935088e0188222843f00c410f42218062088210ec0310439379e0518e1a9adb143c6b64de59bce379265ac03319693a0e1058215051d3a0618e8e049cff1fa46eb4e7d89661daa73dc1cb08a939e62a5853d109d39de424853f10a139d643e8e3a9c1f102c7074e738a92206a738c26109a539be2f485cc9cb7012409c492582ea113a48cce5f0ffe020449289b51232396c3de87bb00b539b624584789cd712543a14e6983560f0a733c0cd023930164538c05115139960b7888e9247248c0404e6385620a3a730c6a7119d397e32b8e5d87b2223a72dc88d11160f641eb865500b5396634988b69caf) (ReplayFast.packedGroup 6 0x3c0456e83710ae6293c4ef8a1b15ce0c247ca8f170d2a1a5c7cd833b03ee3d342d28adf08f63e763b88c969f372b3c5608573149e277c50d830901aa3e6642c8f8b8d2e1a547ac8f478e12240c7c54f1795822b3c5458f0115ba3e541b8857315ce0c2478b833b03ee3bac56f8f47192e11ec2d24f1795822b3c5458f951e92293c4ef8a1b15ce032c06e80db14ea3c5c2eb88b708060e0c086836906ca04d4432831f06423e0c01e4f178ae6167c30d8619116e22cc09f84fb0a623c5a7caca8b1e92293c4ef8a1b15ce19143248b2d1f2a1a5434b8f8b9f162c527caca4f14362b9c45b88b3080e10143ff8b149e0315cc1848ef297bb08c46098ac1159e15cc5458ae71f223c047ca8add1ef629d406d8bdd0ae616841848339079e1a5c34a86450c1a293c4ef8a1b06120cec0ff8f97965a2c542028283076d3e5654582031f220c2419d80db1f273dec53a4f9186da0dbc43885f314e93e3e56f87ef15c13ca623d85a29e030c247758adf172a310c3ba8ae098270c241188c1313ee28cc5338a97159a2b6c2b9863d1e022c0c2ec8859198a16842cf8f4901ba035422f8f290d1e1c244858b25128a3e3c6674f2988be186427d8ccf1e231c245924f01959a18f42b98cc51dc33dec5404c138462304c7888ee10d1a1a4c3488abf13b6285c5258ad91e0217645688f8b162a369c491894112ba3ca47a48f79198a167c2d080dd165a3e3e2808f549ef3194c3278b2c9e930dc479ec3091e793ca648a8abf0bb2292c50b89db06e20c2442985750aee241c0fc833b1a96037406d8597079a06f459686d70a9e13e42aa804515aa0bd43c182531e92076c3f287a89dc3304c79488b31dc23c0456887e518861fe456a8f7915a53c061b885d910d20c241018f011f0b0cec797c8530b321c92770c8b3061215cc7704f2998262b2c4598f2f1e522b0a797c7e51c5a310c3fc8ac50eda3cba794ca13148e275c78d4f119e221a3455f8ad71f0a3ca27c6c45f09093e2e2028f89900222d27c3c1f903fe33e27c2c68d06123e147bd8a729f0b080c1b78d489e233e147888ad69f0b22dc2018ee3159227c47c08a7d021a0e0c1b2836910ca0c7c19080410be23e0e2e885cf096212b435e808f04913e0631e857319893dfe2f788709e533ca45684f7d8aea15dc5924f7b8be634aa771c5ef1719304e1848a87151215cc3468c13152622cc3f28ee3151a3bac6218a8f15223de6385876d18213b8e34685d90ae63b8a7b3c10d0265304e544868d150e15cc6094cc58bb6331267fc0db14d5304e1848eeb151e310c5488775172908c62bf8c1304622a2c56e8a9f04060c247828ae306e21bec7b4423198263d9c1188aa1153a1a3454186fb147e282c4e78591116e22cc20384050ffe369c4bf8cff001607ec39187250f6e120a67fcf7710ae0c441d58cff120d3dde7ac88591eeb15ec4834f7384061be46b38c3b1ee31c9458a8509165924a619d80cb0b6e35ac31d88530c3508c67b38c1312522a341188a889edf3c145494231940e272c51d8dcf1b6e3dbc400895104621bec18488591eb215ec48381fd050a078a7b7c68d1b6e20043ff8da7080e22da494cf67182624a456c8aef0d1a27cc5318a2f1e363c145804f1b84061bec1b887231e36352a7b6cb3315a53dae52b8a23165d24a64948f6b0406349437d830910b21c9422e8f6f067602c47b64f6f86da0dbc5e4857f13e2298457d8a7d179e179c0868f6310be17442a38de90d793db610186fb0e4a00ac39187b90f6e1eac184857f073e35ac6a585e50bce0f2c1e789f114c228ac52f8afb115a246c33f8df1120e0c040e88221057e0a540478413039e11427b5cf0515d924a6184859106e23dac3468ad113b6292c37d820310b21c8c3928337067602c43db87b908ba0f3c4948cce9ed7178c1b883090afe22cc62187f91ed61bec1018d6a9ed715fc2f18dcb14aa2bac5748bcf0eee216c7a24f6798263d9c56d4f698bc635aa7b3caab1ece3c145814d6b8e4a35ac19d4f6786122bc454b820314ce27dc2c88371066e0f3c1e686fb1eb21c8c39287b71c7d3d7e4bf84829827304c3448f5f15ce286c4ef8a4f15162b3c54f86950d2e3d965998f4d15bd3d8e2bf85e71ec304342e74f5f98261a247af868d1666178c56987f91ba31c046e84f5f98261a244fb8a3314ce2a5c56d8aab0d161a3c7aecb331eb73d3457c4f598e0e3d5e2bc88589eab06f436b4f4d86121c0442c857b0af23cd43a487fd1b4e241c14281f903c53cd61158229162d304e5c18c1313f229a45828aab1e9a2c0c54b8371061229a44fc857f092e178c2dc8f35019637c419c833b0fb20f2c0fb88a71ea7216c3a04f518bce16d27a7cbed15bd3d1e3b68f2c9827304c7a38bed15ed3d1e3b88f469e9b15fc24b85e30b6a37c43ec873b0e86216c15c88a698272fb46094f478e1622cc3f28c109e8b2ccc5c48c110a9606bc35e4c139e8e22cc3f28c131e893d2e39f873b057608727a4c7cd108d3d1645987e513d2296479987cd108e21245e7830110b637c46558f449e8f1dc43c18f329e8b2eb44564f359e6a16da7a1cc4315a93d061c18f3f821a0d9279ec3cd03fe0cda79dc25d04b6074c1194f398af615e409f8b169e6f00e41848b8f045209344838d4b079e246a79ac5b501961ccc19c83cb11593cce4598c431e63)) (q (ReplayFast.packedGroup 6 0xb4c2028407160e24f4348892312223f6c1c1840306120f2c67a8859089a077c176804504a53b8679e8b0703f23f8c7ee8407080a22c449e4cf590a63cf4583811513e6298c517830905a6100c2038405074624f43488383021a3f6c1b4822703c50eb63cf83ad0461302e06e80d5199e246c59289150452011412c43ad875a2a5c6058b0319ea0dbc7704cf5952e302c67a8b029e2f080c19d4cf5861229a44fc887b19263dec5788a8104063522605ca6914ce28cc4fb89f910f60dc47ec8f168e4f100c0868bfb0be22be42e8849d09461c9c433836b0dee33d2393c31f064226d21d6cee30e4e302c54983ad1e3622da7d6c10d17f53c6e1b986c99f9229aa1d6c405080e28f44e6887b19262a3450389cb14760c247d68a11191e2a443d586fb10b233843918b5d104a22cc2ca859906663c6c1d686c902e63b4a605c72706da3b8c1b8836f181629f47e488b69fcb161c7a382450baa1abc7d84bfb8be22fea7e4c6891f993f163fc8af49e8f09142598fb09817100c60588b314c227c45088ef18fd22bea74bc9f10bae161c7fa4c0b94c227c434485871bfa3f1464747279dc60c2430487271de23a5c5c78b071e7a352c19d80d501b63fdc7f28fe705a6101c20283a3127a1a4445889231e8e333a49ec5d91f9206f460542d38612176419d80db01aa3cf45838b8f116a22dc349869105a63f6c4918b15122225044ae8ccf12763de40de81450dae0edc2aa81db008a0bd412942d385920b3c1698253076e051449e891500893fde1848b8f1fde3f6401a803904b13fbe04c809d04b93a5e7f78403080e101474b4ff5821a0d942e88ff3863e0c842518d949d2f3bc47f988b30ffe3bc452f8a2b1d2d09fe13f83b49fe7297c51586911d2f248c74b4ff18aee040c08e4e9794be29844f889ef06122c1c79e8d4b0676333c1e580db09ee29f41c1844f089a072474b82b7191d3fbe77888b70d12161c184833b01b63fb67e58a7c9fd70b3c5974ef18c1200a410181f903fe3bc45838fe51fce3fa67ee8fe3080e10143ff8fdb8bb23f6a7f3c87b137627f46498a1e9fc7176445b86910d2622d458381f900520c247f181ff00523de460e4fe590f6270c04b8c9314a53f8e7eb8fe30aea167c22fc45f10b13f8e4858907127e369c0a28fe29de321ec4f88a6119262bb2393c87b061228ec51e89cb139a281c5498c930bb22a347f2833b1de2214c2cc87270f56323a7f2ca3d10f627346498a8d140e272c51d8f1b03fa3eb47ee4fe3859e0eda7f0c5a10b4e3df42408cce9fbf248c58a8ccf1ef212042d34fdd8bb22c1c45988b50d261a442028fdb9246369c58a8ccf1ef211f47eb89069fb3176418482031f0a3bc27ebc57701aa168223ec57508fa167a7eac5d70bb23f4e2c38fd19ec229f27e7c78310913f362c38fcb821a17c42e74fc99282250c4918f791f8f14ac3664c8f90f6323a7e2c8a3166a0adc2264fc393ca1f343f489ec9f831fa45754fbf8b0e37f27decf7b13913eee2f784d89f73209c41282ef1da53ede2a0847109dd3eb64e68a3d14221fa45484f1b939a28f443d820519262a32583c309079e037419c479f84621e7c5838f1b16093dc67b88fac9f6706942284fb1803200540204f1b9e3602a634886930d1202a456584dd8ff23eb2054ca9516022b2c1b88f4913e6298c5178309116a101458a892301023d8c4ae895314fe177c0548337067207e406680d712062cb426e870710b21e84231850b0f6214143a382f50dae08cc08c825a81532b2c7b18a7f14c628bc45a8405162a100c54a8b011e920dc44f98309079e0e941d18b2d01520cec0668f4789fe1c1c7a340a98b020c2419a89f313ea298c51784ff10a61c1c3808f4715ee02a405c80ff0baa380c258804289ff1e8c27f87a89e372a545808f1b15de2a541b888b7080a101c4598f491f622a540fb87e514c628bc62187f90ffe2bf457b89230eda1c2c4ae876505ea089c12a4fb191662b2c7d987e513ea310c3fc8fb115fa2bdc075870b0eda1d9439f8245092201027d9cacb0b023ecc7dac4970b753ece3368fb194ca27d462187f915fa2bdc3ee8faf8e161db439e4f1b960227cc5318a2f1e353eb65998af6960f21ec58389f914d22a5c5668b030cd60dc445483cb1f4a3c5e6498af0960f2c1c78b4fab8f8215544124fa98df61edc3d14f7184061be46b388051ee13c7637d88011e392f761018d0c960f21ec2c0866b1ab62f74583837114c2324c5088aed15f637fe1018d24960f21ec33588a9114a0af42c08d5b073e3e9c3448dff196218bc0308087160e35b42dd4fa797ba21ec33588a9079622942c08d5b1f4a3e9c64987cd1a4d3e9e2c0866b1ab629545088c4315d53e961018d4a9f47310c57d4fa18f5611ec3944f9f84061ca25eec87b0cd622a445285811ab60e7c51e8b4d9bfa0fec5d68b4d0a3a18dc5ee85ba8f3f08c43cf8f0515953e6e02d89a50cbd1e7e3cf8f179e2e2a1a438c36d06de21c42f98a709bfb21ec45488a51bfa18ca7cac7ab1a193c5e4ec8a4910f63c5c6498ac29e2f2764524820314223494563479f90f60c24335879f1151304e2a18d6c97bb02f475b479f879617946ce88710b4b032c1b68338846308c42d28aab15362a7c54e863d0ae61a3430d8619116e22cc1d5879f10b116961188c1317ba2b8c5608a8b159e) (ReplayFast.packedGroup 6 0x2c2a63ec9d118f9412e596904987a61ef4446504587a6223a800ca41002a006400b89b29c3741145538a9f0ca20e1471c8e1b20022a92822ca9f0ca228fc50589cf0bb2223c445847d07a60f5482288b5116e1a4c4008f10a08f1ed45505045947e282c4e784071f271014788cb150f762cb2438c1df10e23e4c7678d8688cb119436881bd1e2225027c9c87103be411481c836f06e2411c7c98ae2a08f21c40ef90311e0a40e41b881df10e2411a7c1c57f021a0da41b2831f06423e0c6ca4e4d8ca23932823cedd1b0d40e643881df2072411654590439f222a2281cc87103be40e481150418762183445b503f8c8e361a81ec497192d408e1e8830906722b3c52789df14360e7c5128d870a1619348118f59200940ee0868c6f1f5940e643881df206e3e44805c9db1496402a773cf0708fa1b4449181671dcd40de7c89006a06b15fc2dc503394ee3eb457450079496285c4ed9006a0633a5c55f8f918c82361a438cf9110e22a5c566903106e20dbc5818f0b150140c67c8887103be2b3454b902f8b02361c31d83d1159a3e9457883091735408e05680b1076a1e7442c48719f2218240ef887115162b045e4837106de2b8c7858a749edf197448689a297930f4452789df0612361c4468e55134b142c32e89a50f7a016a438cf9103be3dbc4388a8720462f2445b502d802e267a5e4c36d20562f24549502b86e640645355023a04622da814c91b129240966758208a0471a443498e5f140e272c51d8feb87a2361c44686550612352c1d788b5054e3faa438c87120460dc41b79025116d360653089f10b023d8c7f986b30d5e104c6c05027802e26e2812cf05203229f2811cc0f10e1403651b80ff0241303e3048d870c76403460788b6a037156436a4c0f9b0e1a2436086c52016303c7b189c690e340544388a13148e275c72f88b71f131a443498d870caa3cf45968f891629405652389d70c122b241b8900b86120f446c38e5f076222dc32a869320153dbe7c881df202a2a1c7b789cd150e100c30480b306da0dcc63e8a6aa01318ec7f9c5e7203902ce50389cb14761014203840307a23fcc2ef8d871cbe223432a80b320113fce4e68a6b070631f60868c7d1fe60d9280acf9103be406c78288712029399e5968e67162940863c08b94a03f0c04428501b83be3e4480a837115920dbc80d501d821a0d9463e8369063e0c842da84690081406e53e901914be28ac4f78405080e402280cc6891ec540563cd90151e0a291a77ac7ff1245399e348847d0a56195477a86d48003009c0128001023d02ce202840706121a44362891d162a303c49f8937165a0a7c1da81450166399a80bc25314e140566c3863b07a20c245c78339200e032c6ce8a12a027125c3a15011892e16e2807c10d02691e6e6c3863b0f36403618483d1148e3e942c08a5317370ce40658fb48f370c245c78b9b1b0e19541e8888d1cbe101c3048309201a00dc01a8a2b0bbe402c09083b50d8a1e6c459500d87a222346c386551cbe10142039009080a101c3488b150f7a2cb2803cd870caa397c20284071e7a2cb458a869120112e6e6c386550c76397c1e88b9b14e2280c4e38fa50b0229dc74985d716153a4e20284071d2540166a58f3d03f22c8a749cf3d165a2c5434890049737361c31d840307a2161c5cd900714263e941c185e7021a287c1b2831f06423a4c2da4b9b93ae3e942f38383021a278c1b28b9b092216d2805c3091e7a0ce448680ad127e0512803c407080a397c6c38655200e402648c88b28afb001c005857ca00b250c8028b14a00f101420386890d223d8c58a8ac91e922cb2802c52b037a1b52801c3af0f3622d27fec0dd06793f4e2eb85d90bb63f4a7c8c1df1ffa3a5c5458f9115163ffc5fa8adca00317bc43ac78d10e93ffe1c28e389ffb3ff474b8a8a9ffb3a5c50d89df149e2b8c7fdc37106120f446c3888d1e92352c58383390a1607e406a8ff98b2e246c7fbc9071f8f1c1c42c4e978ca2361a62ac3831d2d11f63488fc68463248c23e8b1483bf0e7c11881df155627445208aa918aa2a6c5a6c87b0cd62294454858116993fc676986cc98ab2a7c7f88c5515513fd63bb8c1098ab22d440088b70d2631527f8caa9080e101462a4fe98ffe22ca721c5d912462c547bc8e431e361682721c0d9019e11f6667847d1205315652089d110f6324c5508a3f141618246478a110f562a9437d87e919c233cc3d08c4308fe14bc2728963162925ae20284070bb228fc50589cf0d121a444588b15121e262c4b585a1120a1b14188811d1c8603fc6258aa292d7369c49a8b151276214c42b85770e46040c08e81bb1fbe051414f83b4920b0f7c42c8725061e24121efc6ff0dfa240a0b4c5d90d22248c58a80811b4e25ac4a9893518aa0f7c7bc816902da3fc42d04c5585460aa412a872316ce1bfc11941df8462077c5728c5515153f9e38587f915bd3f7628385a298ab21ec52889e119262b741018f95191d1e7e3f48ae0875b089c086836883bf08c43cf83ad152a2c140ef8c5514fd3c6e2ba85771205315662a8ee3160102ce059810298ab036c1b789f314c628bc1848609160e3cf419d81f91fd1077e54a81df06e22c041b68c5499eb1a24129c5870be63d820efc609152a077c7bd8b0083bf04544f98a63145e3b846a589f314c63cf451781151dc2)))) (q (q (ReplayFast.packedGroup 6 0x40470d83cf1a960ce40fc80cb01a216ec481850f1ada1c1c04387a1175a33ea080cf63053d01e60ef807915ca2b8c08082d391e23cb2080ca8b06e22b0418481df0202036c2ee8f931e920ce419d83cb03ee080c56e88f115c20b4c306885b10f6225456787410ae63ca2306c63b149e277c50d88ab0f561fa445a88250a5221c2169c20315ba293c4ef8a1b0b42169c7c385090a0220943f28fe70fde3e6456f41018d122b045458a4f13be286c18481df05a62b3c34a869702023e4c7a489a90c8a18347cb41019e022b742b98a75149e277c50d83090bae216437b8ee1116a1f947cc8adf100a1c143818b151b4e240c49a814101aa040405c4f998ee23042770c4031c5b0e0c637c10d18de3d824d4c573149e277c50d83091fae3e62438ca210d8a140c59642d391e22b846d9860914ea29444f08a4f1436100c458838305a614cc0868bb506d22edc56f42d3880a101c13fc91d13521a6203cc1df04fe01e471688b7080a101c45982d306de21c456589d7148e284c5648abf0bbe23c47a48ac70fea335c5108b2d1da618fc36648719f0221c456b42d385a62b2c4788ac711661fbc5628a71116e0e0c201903a927b22dc202840711661fd448e894506123b5477386c1879e0ce2169c8b705a618f4329864f13b6285c5258ad706e2176474942d39f4617647838fd480f31a34349869113b6285c5258a8915b22afc56b85d900f23d247c982d3080a288448e8f79128a23c40de8ad51da61b5a13fc1df04fe1b0449e8e2d98aa2a5249ec93d1c5a3e8c438c5db116e101420388b31e0e1ffc438493d916e100c459893d159629244ec8a7111e20e0c56387ef176a2b1272ac3cf1ca93b560de8ed30da924f63298fa3116e1014203840311660dc42ec8f4917223c1c49e89bb13fa28bc50188f10706289c5da87ef14451b0631d83090d121a4c34886c1152a28ec4e58a0715262a1c43d85870c6604ec7e48a6b06e6036c19c83cd1ef2288445a83b707620a741678f7916291b0636186911daa0dbc3608acb13ae291c5098ac91e92335c4788ac71b661b164588a21104a142c59646c186de1b0436280db1dc202640914ee186de1a44349860900f22c044f78a2b1fa222d44788afb0fee3b8458a4fd180f228ac4f7836f0d222884770cf3d1ef13b563448ee10d123f4476a8fcd146d3b5634886890c7618241b88f4917223de476a82d31f9a280a76ac403144226ec5178a03070621ec2c3810d0c5e0d942ea831f064211c402140798d221a4c438840500f11b263f48ac685a70dc45c882d284ff0c240ef86c904fe22dc20384051daa2a5451d89cb140e2a4c54383730bb2036c4788a91160e0ce436683cd1da53b5645b8405080e0dbc76a8acb13ae291c5098ac90bbe3d244788ac719ae3fc276ac36f116e10142039051160223c479e85db022a3b52829c1f9067541462ed904b08fa21c213fc30904fe2a5451d89cb140e2a4c54383730bb2036c2d38b0706720f344788a911b663f8e3488693080a22c451089231da62cb44ae850905e620a213fc36f04fe2b2c5648f4911e22b1c66b8db31426291c3488693080a22c44918fe299af0c241e78cd69fc7284c52389d7209e333a13fc6090bb6412c13f88b500f22c044788ef080f3036c1b786910d260c2443880791fc60cea13fc4050d221a4c4388b0111e22bec1b78b070d121a4c348840510e227bc4f88a61145628842c3827f1162414213fc87b06120a5c1e68b35198a18cc78d813b04fd41464f78b2d145627bc827c7b11f7121c606d85db06de0c247a48b91067607e47218037006a047a364c1df10e22a543648c5591e23c32438c1df10e23154716cacb11e238b262ac8b7080631547838fd51f472c044788fa2976b161c086836506d2380c19082471b2a3f942588bb49fab22dc202840706e23d247c98b91127a1b443668a2f037a23c44a18a270aaa2cb2438c68910e23b867e68a7090e31a240ef8fd510e2412c77048718d123f54438904b813e026c36b4fed8b0e3d827e8cfcd14f93b863048fc914fa271c50182d386e23b8416948719fa221c262ac5d918aa29f27e8cf931f9229f27c9c371160d3d5647889ec90e321c42c386891e923fb270dced31ea921c6344858710e2175c2ec8fd090e321c401580270b4d21c620286910d2621c41c18a03053e248c76989411ea921c62c388b108061a24438803b137600e4501810d06ca175418f83211b2a12c43a78a2290e3101434886930d12248c4a081bd0dae3b4c7e6829f94fe23c453d41df83be21c45558e1b15360a7c7828e1b15362a7c54e868d116e100c5538641147e282c4e7888f07aa3e4c2ef83b29f27413c536429f90e2077c5558e1b053e3c1454d4f1f8fee3c7a510c407080a2c5249dc7cb14410a7e4388aa703be2aac70d8a9b147e282c4e78a9f20a2177c14f88b71bee101c20283b30caa24ec7c94f118f061cf249dcfe915550ece45b8405080e223c44586cd08fa0f4c2828b2e853f182451f8a0b139e1a2434986911e22195432b904b116a414c58a893b165a0f4c446829f075e0ecc1888144a09728fc50589cf080a3e4e8258b149e231a443498689147e282c4e7888f11160f4c1ea8f93116a3c44829c80516662a8a7c9c6910d2628fc50589cf1f25414670d8a9b14da406445b8403209f0e0c63e504d8bfa) (q (ReplayFast.packedGroup 6 0x22ca5e4c88d0ca21ebc5634a2580f2094c0ef88f717921a243468bcd15aa3c743468a4b142e276c348836f1cbe28947c44bcd91ee2f3434483851f461a247b185e51b5a28c471c849d14f2309453b4fd185e21f1c4134fa39ec629ea7cbcd8114412f266218bc8944b0e7c6c38e5f144a195432087c713b6292c78c4bc983be01e41298bc911ee3e4456a4bc980f2077c5e48f969f370f440cc4f99813e3b4a7cbc38511ee310c45988b7080629744f68a7b176a3cc26cec3d11b0e397c44686550f96333a5e4c07904a6077c47b88b3116e0dbc72f83850bf628c462b8d9d144e2f226cecbf50fde2ba25e4c9eb14b62bcc5758c3b1ace28843e487cb1659094e03c81df04a623b454a425380f2077c12988ed15962f246ce4cf58736370a5e4cbc91f2e33d453f4f9781b60dbc18483851c723c5c5774dc38c0e370a607c5ef1635094e03c8253181e077c6cecad911ee371457e4d8186de335c79e8b2c98c314ec1824c0f80f223b40ef425380f2094c0ef479b8bf62c2a129cc0f0f361a24476825314fd303e3cd8bcd8d1204542c0838516c717945b18dad10e604445e6866d01ee31825e6c5e50b0236742da892b01ee11a4318806b17992f2647b865e8f3723dc476865f98862bf2059c65f0c5d01e603c80b30f362b2474b8ae28f3702cc03c8ae30f3601e46c380b300f22a4c5e4836f14fa0db431d8d8097932b8c5e48e9715912f265718a93181e1e6e7c88ad6816701e40598a1b13be293c545837120461e6c7fd8ac08f3716441b88609179102ce03c80b306e21e6c7c1ce97150d1e6e059837100f2410c1b8902b06e60db46c388b70806160453589cd201102ce03c879b20863a5c5438a07139628ec30480b3116e2fdc3498e5f1fd51e6e03c8e971f061e6c7c89015157d1e6e8188e970f353e0e03c8f830d1a303c803900a981f16443cd8c0e9f07164445b879b206d3dce2b98eea88cb04fc2324f6d9f0e16542aa86cc9ecb169c2d1864f1f0d3b9e2c7832110cd3a563b6870b0f9a1cf214fc643053d33ee37d8aec98ab03fc5c442d38daa15547cd40a98cd616042f385b701ce03c42da887b1dce3d8a03cc07901522b9454582d30d1231547b18a7498ab1a2462a8acf0d2e1a5452789df14363d9262ac11515c6160443d866b0c6624ac2dd847b09ba125c56e44dd86e23e947cf83cb19f50b4e16981de853f04f430d40d18c3613f431040a983be02a47d180a900f2034426e8a7f070629fc4fa88b708060a7c53f8a6513ea22cc45b8403176a24f226ec0d1015201e462a84dd116531560688a95015201e462a857f06e2335c7a489f314c628bc45b8405080e3db457b8c3b1ee628845778b2d09ee178c24b8e949edb0dc466b8f4913e6298c51788b30fca22dc203860d15de3ce63858f9898ab034454a837119ae3d2405481df11fa22cc45b84070d661abc49e8a6513e627d45318a2f0fca1834577876d0e161d9412282471f6124f63fc8af68c1b1ffc30640d18152077c0688c548cbf06ac31b40d18152310c068429f8bce3e0a068c1df00f202a4068893d116e100c14f865f0afe179c6e583831f053cb60de891d1289197e1cf858110f619ac32f85d70b6a16dc07880e71dcf1abc75b8e939ada18da32fc8b71e5a0dc420284071722197c7838e931fd224744a281bd13431b5428186d0927b0dc445b84050bbe3d245c88cd71e0e310c796893d13423b9c5108b2d0c7e1b3427c86190c3a0e9479c81f91a953b9e2918c3b0d7a06bc5c488f115e524f645b85df1e0e0dc466b8b911e92101c45987ff0cd616042f18b0b127926a6123876a820303fc08f40d1815201e40ef80d11352310c08049a983be310c4d085df1e0e2ccc47889a89dab09041b149a986e22e4445b8407144e2bcc61d8f4c934323c456a40d18b0221ec335862f196203446218f2d116e045449585bb0a1e11ac2ef8f0706e2335c5c88f49080e22cc24b893d0a4613ba49ec8f10c1a2baa495c177017a03da32fc8b7080a101c18483cf1caa3b9c19c40d186e222dc202840711660e7c08087f517223d2479485d70bce3c1c501893d123a39544a28ed4815301e40548b010d121a344d08ad6815301e4068868d15b2164405440d18d1a1a2403c839f01a224ac54440d181a21a34344807903be197c45a89a911e22b543f78f6c9e5b23c4513465f9e920dcc66b8b910d221a4c346859103be22c432f89a9142e28844788b2d209e2b524d4c68913430e7c495c5e31e51197e2ef83730136014404c904b0246048432f80cd134224ac08140d18d1201e406889a90bae1a34344839f1e3a3ca62c0887b0cd616d42db8cb10c5e1b160bb80bd02ae0b3e235850f0d890346344807913520344346868903be3c7431d86891e520b3c7b18a369e531a2443d8cb10b0218bc1cf8a6b0bce16d42db846b0a1e03c407381570d8b024427742cf8d120b3c1b88e5517223d2434486c30d221b1445a87e902011b1634486c5020139561848e5481a31a3434481df01a23c767b18a729c371fa456a40d18d1203444d4cf6314fd03462c0904b0d1219ac43d8cb10c5e04ec34480d11ec629aa068c68901a20b3e7b18a0281a30dc45c88f490d221a4c344830901a222d41d883b7079e0b3c48e89451c360402306c2031e39034634886930d1210144588a21123a251426d8d5b0612) (ReplayFast.packedGroup 6 0xbc43e1882682d31a4451f8a0b144210143468a9d0b0e1a4c4e78e43165a07ec06c816912d5261e621868d153a161c43d86910d261a245418a3f1416273c3f488b5080a261c5518c7f134e390a63fc70504521d224d3c2f10f66209a4c3c4ab0e161dc43b389870ba902a608c81df11e22a9454f8aab073e269c5368c7f0d1a02a454e49a78232077c5538a83134e2a844788aa50b2228fc50589cf153e2aac08a85df1e263c94344868d0afe2a743358f209e4b11f445b88b30d9a1b445108555104206ec605c97d18162cb2789c119153e2aac31d8f130d121a342bf8a9d1e432f042f1892b17993c4e08c81df11e2381e5528c7f98862aaa605c2011c0d2d8e3fc8aa2934f046455581df153e3fac335889d153a1a3447888b3154a1fbc55189418ee23c8208cc1df00f22a5c08c83d112822c0c47b8aff134e2bc43df888c934f2a5c4a08b03134e0dbc540836d16c5269e54b89a717ea2bc24d3ca9712822c0c1e88309134e2b3478e81bd1501269e1e883090672032c5b481f7152e25044d38b028da706d436949a78bf61e1c24b8c7f0e7d25066c38ae706e23a5c566902f1d9d046603c81df160a23b408c44dd922a246a0dec38b1c71046603c8a9714ce28cc4fb8ae716060dc408c8acd037a3f6457843b78d9a064436b41bd80f22c140ef88f100f22c1408c83b715ce2a5c5818acd1f263d2418481df1e2618ec44e85d9152e2bfc1b884dd037a3d9226ec5d906e2299c51989f7067613742d085a70a123e1a34dc5550a1220920dec0db15021a245338a3313ee15c442985730aea3c940de855518163d4a0deca810d121b5c0c881bd1282269c34d85330a6e1d1c7a9caf90be22c6a792c1f91f0e3df42aa89411eb53c4e5828a970bb23e4c7a4837114ce28cc4fb83091eba3d4c06d80d515023c4c7928f6590b2167c37b870108f636c457c4f5386720cec1e581f71eca22ac23d8f529ebb2bfc54b8a67146627dc18487ab09ba036c06a8a811e263c9442c87090e0e240c4838943123615547adc6d7032206f2792c6890ae63f3456d4f138b2e3d6c393c70910b1137638b8a67146627dc19d81f71eca11ec26e85a110a63e1c27d8f9d1d751376327859509b90ede03c81df11e20eda232c5730b3d0ede5738a9716062b3478985d91f263d241b8830915fe119431d83b707960cdc19c81f901aa299c51989f71eb911965408a67146627dc36886cd036a15542f88383021a04cc065833b1f0e16821dbc5d91f2628cc4fb8309076e2b6c31e85730c3618647eb846510b10ede54085d91f263d245348a67146627dc4fc830910f6161c45587d70fb201bc0e48f25019603540c4813b1eba0a1439383b69ebb3d6c3668555199e3df47e38b249eb7193c7fc47278e4e2a02792c5d91f260dc45338a3313ee0c2419d81f71eca11ec7b68f249e271c5c2ec8f931e920dc45338a3313ee0c2406d833b1eca23c457f8f6d1a7e193c26ec91b12fe3e3442c411980f22c140ef88f102310b4e7708338823301e45828a9716060dc418481190d1215fc7f3868900f20b4c7b18a8085a701e457382d30cd62b6c3478fd485a701e45738497022a15fc34485bb12562f0456d868b0d1e3d7208cc07916062a5c1b88aff160a164451989f70612046454082d315e2080c7d2833b079e032c26e8adb0afe3d6c31d85fd1f1235ac0a086fd0dfe3c4a169c07915022a5c1b889f90612077c169889d0bfa125c2bf85b90196039c19d81f70e821c343878ebe85a701e4540857f2099046603c8a9716060dc457f8f49146627dc57383090bbe335c1698af104060cec2bf8f5b0c761b4436681b902323e64177825c9eb70dc418482030676032c2dd889f88f6338226ec58109b90b4e03c8b03152e0dc4582830903be125c16983cb1142227c19b833903ee032c3a088610b750b4e03c8ae7152e2bfc58183710bbe125c53481150096335c7a4830905a63d6c0dc86d11fe318ec7934f5b93ee299c24b8a331fd618ec366854f0aa6178c26884ab1eb53fae24b8f278afe178c2da4f2590b21bdc793873e85a72b9c54b8b030bbe125c08a8b050b220dc453389f715b6160443d866b0b7622ac065892b0f561f5c19d8cb10c6e07dc2a184ef0e1a1cfc79281b905a61b42792ca9714ce28cc4fb8ae71f721f9c7924fd58afe1a2403c8b03152e0dc41848fd51fcf2bc410185e3166635ac67ec6f915f1137643d866b19fa13727eac07915ce04543448fd515b61a2c7aeca9714ce28cc4fb8f5c9fab15fc344887b0cd618cc7d1c92b1f693e5e2f385b69f13080c19d80cb179a2b6c30d857112512f362c0866b0b6d01e60ef807911ee2f32770c0cb20212f361298ae11b66077c03c825311da2b845728a8b070a310c3448bcd14ea17cc7704f838aae20a25e6c36f17ea38e456e4b638c0e315a512c7c51049094e1298a251f0601e451281df11ee2d8c53590191e192d8e512807903be23dc1c281151e1a1a24346857f16c62a22512c25300f2077c5128bcd1d2e3e2445b86891f223f527c4c3d1061222dc78e836f1f2e397c4eb8a131f113c761b78cba979b23dc5e686891e3a3e8c6c34fd5a02e2afa7d1c651202e393278ecf971e3a3a5c5094f97948e19442ed904a9e3b361c34886550ca2275c7cb4bcd87a2361c72f888d0caa19444eb8a4714262b1c3e38f190fea))) (q (q (ReplayFast.packedGroup 6 0xeb43e287bf20062a343268f21151140ce1b990318c0629aa817c1d9041140762bf901ca0572ed47f389a4a047036c08f50039ede1a5478c4ffb889e0b6415a82c2934b3ff45da90231f360f4418486bf15f6289c4f58a5b1e9222348018d8707a2223428583711caa3c6434a8ffb1349408e7fe8c4307a22bec51389eb14b60dc47a48d87111a22dc4598e550a161ffc78c50178c76361a80ac64b0c9a3c627b3c1cd07063d9a169c3090afe0b4a805c5810cc216da804c67b1151401e6828af29ffb02e45da8fe791f23f663008b8c949b0f3419c40b981722a545da88f3139a28f41848f0d0d1217a40a08a891fce2a347ec8a4d150d3f6647986750dde07347ec4fe78bd2328c4e68a3d143221742e6849d09561a645474fdd8d521a947d84fd98bc215fc65188710b9e3f5608880f69f7f00d401c8a1f1f1b080c12c4f8b813e02744154f898146029c1ab86f09edb10147adc7f711692f663eb8bd89ea73fbc1018a529e5329c4593c1cd0706113a0c6c18d037d1b6e36d8f8c913f00bc01989d90cea16f236dc0a3014e1b6c37a48718cea197e2bf85b68c1b07342f68d408173197c1848bb50c1a1a247c480b913e22984580887115da050456b889f159229362b98ef290e317a46518a6113e2286442e85cd093a12ac57a86998e02342205ccbb50d320dc47a48309171e2ed45268b07017221c41018f5b1fde0cec59680db1e5e244c42c80450dfa1bfc12c8039164d21c61b88a4d160e3d241848b8f0d12287c4f28a5514a6050456886950ae621643f48701116a100c4388d3f1ea505063328fbe81732ed452683090d120e7c794857310b21bdc2f48f8d0172378c3b8870113d102e65da868906120dc45c78a4d073e3ca42b985e91946216450c885d1c52173407f84ab01721c0452b8a231f1502e62b9830901aa050405c4f298bd23db47948f8d8146029c3794f6d9946003c4ee86650b0e3db45e081c702ad3ca66518f93143221743f485cd093a12ac6bd8ad2949b0dc46ff8a4c9e4b17d463ec6751e49293663e8309171e1a241cf8ac3143e294c5998a4d15d21a5434b8f4c98fb0c245c78689073e3e3434a86971c5a29244ec85e91946286442e85cd148e12ac5628a131e9929362fa867518fa1bac56889dd149a159c1018bad1e520cea7c6cf8d1492276455f8f9390f6324a7c6c5f50cea31f46518b0b13ba293442e8a189f131a2457d8afd06e227ac51383091e923e245638f8d15d6080c19d80db1e5e0354482891312be011412e8259058a0bd27c6c5e9194627b452e8a1910ba21ec2e68ad5095615cc7758af29f1319d47168f2716662bac23d8d2d15e5183632f8bb5188618327b6c6650d3a1bba7b2c55700b6266a7aec309079e3ff2593c3091e7a2c1c19d8b27199d3d6e24087c11f3d3d4e53b903310ca3d0244fc6751c5a3c9c44f8aec9e53032c792c8a91e2721742db460d95f62bf445b89ed14ba100c3068a7b039a180c1c1844f07f22eb46f785670de91836459837119ae3cf42038a5b13d6289c18487ff14423c643068ac701b6177419d81f91e363f742d0460d94b627ac5138e2d0c1a2baa76ac6450b3d26b64a281be8cbf2ed44d6865e9c5b17a433a857f161531f62fa8f28935b23cc5808afd0d3336cc34484030d3229fc3018e2c8d3322c4202840706e229944f98a63145e0c2435f8115009631f457b8ed5121e26b47a686989dab1a54295853315b220ac612874f0b0e17a4577824d1e260cec06d8aca98fb0dc466b8f4913e6298c517868906123b545108f1918fa2bbc3b885e90956173426a8d170b1611b45004f218cc216045854f138cc22c2a76ac6890d2a2b642c38b1b8bd22c6a32fc8f30cbd31f610187c106761c8c06683de976b077c0b088f702c204645558a9f154a2ed4344868d153a161c63e4e67875a381c6678e438caa1f144454e078cae37461ea888e98fb17bc2e685cf0956129c2518aa30fde22d420183850226044480089b3176f0c7c76a4bb58232381a4b5c97f12350eb61e981698f8e22320b0c0a9110e04645558a9f03be23f40b081690d121a3454e8587116a0eb45b14169916e05865538a9f080e10140b486890d1a1a444588a9d0b0e05844b58a6c930f0f4c446496b950628fc50589cf075a2a8c63f896b153619448228e4292d7178c6e843ad94821ddc2558a1d1a2e175408889b282d32a0c4598405080e100c5538a3f1416273c54f816906da0dd453683ad1bee0ecc31d86550ca219047338a9b153a0f4c2fe8581111a2c2c3e58aa0875b2a9c54f85d918fa2a6a0b4c405080e100c40f8aa7147e282c54f896b14da0e0c0b48803124624444ae8045075a096c12c82a105e90eb61d68a6c82d31014203881f147e282c4e787ff1246369c488895d12a2011479d82f500aa01640b4496b939e28fc50585df1bee0ecc32a87ff02d3412478c40a98232077c55488ed015105862c386891482274420188b1070604345da85d506d22a8c24e8bb6815304645538a9f155202a454d85d915062aac0ef816906da0dd44788a6d154a25ac5368a3f141629044e888b71166100c20384050fde05845518bb5153905a608c8a9f15522aac0ef816914da23c45528c4312d71a243468fcd153905a608c8aa7153e2aa40548a9b1556077c5548a8311e22a94621898715421fa47d588b502d2) (ReplayFast.packedGroup 6 0x352c101904d15dd2e1e101856d171e0cec0658c7d14c622dc45a8bf70d121bac7fe86971ee124a62b688fb0db61e0c5c384d908f600cc24a892916022b2c06d85dd0b4e22dc31d86890dd524a647d87cd175a22b40a0885085a72ed42f482d2874b005c00c803e85a73d347868bb5073e0b4c44383a511f60f442018c3112523ea2618cf4d05a640746184b27839a04e2482c69518750e965da85e9074a0b4c1e884031e1a2ed47a6901d120a3ca4593490591f62412593c8fb164d3d361698bb51e1a23ec36d856d07a2361c446863b0f561bd40e6804b1e9940761e8900386123c721d2cbb50bd20e927d4ca7d14ee3ca61b88fa4874b3c345da88fb05a60f4420183a5186224147d48fa498630b4c1e8836f1e52405c6184f299f4a2b0a618c36f07a20c2419c80cb0cbd0e967868bb511f6100c61883a51e512c9e5938a7c9f530db41b8844f039a29f27d3c02f006616f21d2c7830ada23ec36d8b87005a012c1d281cd10a21bd418086770ce601ba63dc56518f53d3647d86db0ada1e0c26b86f510a2211c7a68549038e0bec1808017043930c65da8f0d11f61b6c08a804b06de0b4c1e88b6903ee30c21d2c8fb0db61f7433b83a4986323ec2b6878309ae30c47a6cfaf10a2211c17d8f218a922072618c7ab11190b4e7868bb505a603425a6c5f7171927d623d85b485a7180447a8c0081a32ed42f480d084671a544594141860237ba068c4031e1a0c245da814101a227c45308b0111de08cc1e58bad0cf215ac37a81cd1e3a29f2119c8ef164e29f406d836f04663c5c576423394c20b4a068c40306120e7c1b880d1079632ec1198a7f11f624a60e6838308a60ad420081870ada1bd2119c30906e20f2c65d8fa5046623bc36d89e514ee0fe449481cd1bde253e2b586f4846723bc36d830906e20f2c65d82330cf224a65d6802d005e27240e68383027108ce184837111de1f34452885b0db60f2c19b81f70e8200cc5d6856b0dd61bd4344844520a103461b88403061203447d28cbb209e23bc1198905964e29da119c40311de1b6c16940d186e210142038403103e0c2435f83cf079a08cc0688a2f14c627d44f98a6515de413c47d85dd01b60cec0fc89290c760e944ee8905116630ec3f2894f15ed277678c8a210a0e3c6c2d1494f8eda15b4423492981b617747eb85a11e3640c2482c68912510e9647d83a50fb9034640f8405079a08cc06843a583963c82119c37106121c5c1018b8f06763efc06a8f2f120a21644a7895f0dfe1be411940d191de1b6c1d283cd079e034434489dd13c6287c4f28a531422328c6148ad1115a15cc34a863b1e32137c30f49dd88060b4e3c188ef0f9a229c42d88ad1bc637bc18084510dce2142068c37111de0e941e683cf08060c245c788b301a218ec33288b115a21f3416948b18ae6186a169c9dd20a9034645488ad10f61f345688a1f14a615cc3ff80d11e3105062018f0d176a05044f88a6116022b244778675179e217442f85b705a62eb41fd856b0dea110444fc1cd1faa0d92169c8ef115a3e9c61441419e1a2ed41b881410d120b4c5658a4913b223bc6518c2911623e945618a19113e226c5d6856b0dd522c656583cb079e0f341d1889f1586276452489d71426291c4588a11157e1a547d48f18913f23bc4ec8a4913ae284c523840708063e4c55f88ad0d2a37bc18084510dce21443b68f4d15890b4e3448371113e3e945a682d315dd2d3647786751251227e344837108060c241e583cf079a400c81b889f04060cec7f780cb18fa413c47d80cd12523ff434a8a211e320f7c39185090e4924a62b686ea913f0f2c344889f14ca2bbc822904e913f23bc33a889f18fa1b6c3778c31115905061b88f0d06122ed41cf81411386025c5318a4711de19d45e78b4d10ba292c826837106120f2c1d288ad0f9a294c101892882830dc42018f0d176a05047d2901d159629244ec8ac311de1f3482a83f907f62eb46f78a190ad6217c37a86eb088211141b18c2d109a1d5c173854b1039415647788ad1bde0c0422886e720a3213481dc7e5116540761b884031e1a0c245da839f207641344fa88fb20a229fc0e6838308a60ad42008677203941461b88fa515de2994822c115208941364778675113e1b6c5e7885d1c7a16da81dc3711f4a100c826904f0cea40ea827ca7f11f62c9a826c11506e23e941848339019631f45328aef208b012c5c35043860221325c3c56d170d31f64778c7c8283100c18483cb200640dc0a0503b91de22a444f86db115a21743e68c290b6e03c453b503786e22e3a801c9bb13fa28bc50988ef0cea22a4456885d185216dc7d3c17d1e43114442086f482830e8c1d283cd079e05047f48f1901a2214c26f87a70a1618720a0c3cb02823c8406590029e4305047fe83cb06e20c2419d82031e4223bc4568fa70f9a2b42790cad91e422bba0a0cacb1492276455f88ef0d3a0502119c23320670bd412a50319266250c08181bf0239400e7fe900b0b6e2b6442e88ef11513ff633a866115b13c365da8ffd20562a446d98fe715263c3480190330bea2a1c1e883090672036c81850038d12100c548900306da0dcc6378a6aa0071afc8018689080e272c51d8d87075a191c32c865b15122cb44a185871fda173c0df8a6b01fe177406d811ca0072a1c50389cb14760f4435f8d87111a)) (q (ReplayFast.packedGroup 6 0x41e41b889cd025242bc04a90b10bfa2812858d0ad0bae2714031806500ce003c0098011063a0db447489b9062a26cc1b989c920f22c2442f88651fae18ec31e899320f618ca857c23b08260da2856c00f002600441b688e913720c54848c9b306e6424283fc0130022003c0ef802110c600cc018907e83bf004c008800f03be42b44788a00a15b077c85688fb13c142b6756888f063a2754843c3d1210d42ae0098011001e23a44dc8865006600bc2eb85d9213f16e45024ead90ca378e0098011001e18ec3288d5b14090d064038ff483bf077c6f189f883bf004c008800f10ca218c01980310682356c4ec81df1402427c3a083071d591c6638c888a9d5b27940098011001e1ed437d888b1d5a42862ca8858a13f004c008800f060e218c4e189bb0066008c018909f13ca1cfc3c2876d133e26bc68287010ff21d1c115822910b222d44598f1b1e49427e03280670e2e1f8a7f0cf9f0406392e2ce833a83bf0d040098011001e077c42f8c41114a26cc3d587cd13ca0e045ee899e86830d040098011001e23a44dc8865006600bc01685d70b7227642ee85d9139227842b684d1039a04c42e586f2868318ec0098011001e42844f283411982280238cc8590e32167a2ccc33b0e3e169a1a0c0130022003c0ef836d1c96276442f83070b32229c1e5834113660e0c84f45998c76004c008800f2142279418387ab0df621642b989930cca27840098011001e11f418390a113ca1bec42c85750aee207c756872319e616647f0838113993f864e189bb00260044011800f214a07ec10089d11fc2240c1c7899913621564854c1bb0dad428643180330026004400780310e821eac3e6888b1401392e4328b478bc6372a0efc0130022003c4328863006600bc0188b47140a16ec31d81df1402222c3d587410f6a27920efc0110026003c18a8b47140a378c4fc8033005e21942dd863b1b96175c84e867513c222dc3688403036a114c227830307ce077c4ea4de3882e217c46688cf101e203435d8094968f217c6f189f9168e105c46688cf101e20344198e4b01292d1e6f189f90b2242a442f806300ce22945a38417190e2334850880f0d021adc04a50a9a152218c01980310e8227946f189f90022003c0098315136623a44dc806500c642ac1b889cd06060c7420b8401089942ae18383370406429a854cde313f200440078013062a26cc42f83cb114e28041e8899d0822376c46688cf089e20340d280949bc7004c008800f11d226e418a89b31bc60dc4853c9cd20731e4484d4de39bc61e44008800f00260c544d9830710c600cc018899f20720f2c19b820313ca1d043d587cd111a280281cc011001e004c18a89b31bc6267c18390391362036c19d82030f06279281cc011001e004c18a89b31bc6267c81c8455115e429a81cc30710c626ec019802300620bb441f874113ca080c19d825d01b60354797885907be244c0224de38022003c009831513660c1c431802f005a378c4f2909b133e080c19b833b0796036c4e49039039a113c1ae812ea073004c008800f115e40e44d950a7839a40e681c9096a13700b4018909aa14b080c3914b4780c6019c5a390a30d6a1a02851c6ab168d428642f88cd119e203c40686ad0129427e65d89b0a13b2194019802f0026004400785bb0cd619d44c9868d13c1426e181827aa0eb23e460448e991d2421a771c6fd0dfe2c92474c5ef001e0044009907514023b8c47588e918c2003c008801320ea280477188d511d60c9c3c980a9212d41d60098011001e41d43c387930ef61e344f2899f135e008484cc20317e542464e4900f805e00b4807508ba122008283ad07506da2e9a83ac8631bc6279483a89d90bde21cc84c80db2115426618380130022003c1c48f17133d425e18e899ca12b1dec4f450938c0a2c9a848d01d135d423e47c908d8f262e52845c38b13914226476886e98c300cc016806709aa318426c5087862a2742842c0911031420e16a8b2e9647120423f8b22a1031bec4f2507f8f561efc83ec74113c941ee2a18636a0f300bc01681c3021204ba83bc02f005a0da409782e70386025283ac8650bca372a839c5e10cbd41c61028d0ca0df03cc1a7506d80d601a43f1506b8f1a1362834c3fd07fe01ba62dc8a7114a1cf40c38c5aa0cf080c54b506587860abc1e450638596076c14350619a760f1c1708e62a0bf086439e505d8dee21844fa87209817155c6058998a0b7215419b50599102415e21083c0a0ab13ec241505190be38ea4ffca51002e00544ff4b2183fa2c82827c3d70f962232826c6ff0616216280ec6f90fde40743a3504586fe0d8a818c03b206140763f788b30a6600ec45a901d03361be43df8f8b121e262c3908533206f116424f5031965a3c9280ec2d1183d3ea61e883389f2b0e3c6234f718d7220444694f4d91ce3982792c5331947066c58a4c7d847e0e2413b4c31819a0c3419c4bdf91ee40825c3c5b70b72061c5ef4b659da22d92494c701165105061b783090ada24a40a080db1e2e23ec36d8aef13ca22dc45a86890fca1bac6518def1852410a0a0c56d11f61b6c5c38acb13b22b0c1018f95116e22d434487e50dd605044264c2b89263c9a5c3c56d11f60dbc1848f3d19ae30c46158203170e0cec51780cb1e4930ae47d86db15de279433a88ad18561bd2618c3090796) (ReplayFast.packedGroup 6 0x2043a085330dee1d1a727c0130022003c860899f006600c416882ef0e92209c37b8e4ea1e702a4017803106f20d42474c0a906da0dc447450f1938626ec45a852b1166066c4ba50c180260044007838121e200843c590c09bc7378c44550f187021e1484d50c18026003c00890c1135e00cc01680310e8609ec3d582ed21df1f9c4134f77938626ec011891b199e25344c690630f521394483830d1eed2c7e58f822ea18300cc01890c0a1db191c44750eb8ae6191c2d050358bce40d2874c5330e8d42e640890b8a1cf21f445550e58dfa241a744c9031e492d1e2bf8b469bc727840098011001e378c74446ef823a06d4377509580c600cc01780670b723e9c2c08682964f18145934c618736004c008800f0c0e2c9c43a802118c2407484a487591ee21d2871c60110ed43863c7909aa1bf1fa45ae4d8f8796363a86ec52b0aad436e22e8482a1b31f247cf90d78a0e222a0a1c0ad028505a61eb8168a1ab00cc016856d0bd21362869c7e10e8543464ec800f002600444c985730c7634fa867c033005e433633590cb8b0216ea864c68d116e186c201813b0785431e06d85dd1386008c69f85a302e2141c862c3dd121a25b2861c8f118ed43063b98c969b9715fc6e54b2787362c9a85ec603164d42de32c888a964f00bc0168b269bc7004c008800f0ca2378c2c08a04a16714c4856c45b09c904be017802d085e10ac09750ab90ba232a84fc6511ac54276486896d07b542163288cc8a0fb011c08f50778d5a233a7f1c0db1f513f0e04790849d5b1e1c4f84d5b88220f9c1e04cd1815200bc01889c587ee0d4a474cea713a1094e3f0874083bf0f841e040b98f161cfa054c0b90c76427c4f090ab0026004400788e913720c544d9831d13aa094c0ef886300ca00cc01880a911b6321c20b8cd10d121b440da89c5133e2c2422883cb11463ca483e4b0985ba0b0a4e2d09f13c242ac05c863b001e004c00882530152321c34486d1036a105c46d8d5b03be0084431803300620e04227845311460bb43a08ead104d02a600780130022094c6ad80b90c76427c4f090ab11d226e418a89b3063a275444381df00420c1c4e189bb004627e405488b51b6e092c45989930d1242744ec89c513620dcc06d8cd71976169c1e68fe2938b0e0418e885f10ca2714032806300ce41e40868b09215e175431c85410129356e3f2909f002600440078315063a2754129888703be00844318cd113f241dc05440b9801e004c00883151366077c01088e91372218c05c8371139a3f0c66889f91ab641de3f789e90efe306a6adc0b91f8633444fc8bd11ab53f0e7e189c901720db40078013002241e418a89b311d226e41b889cd0fca356c2a5810d215e02526adc9c500c60194033800f0026004418e8fc313920db483c8b09213e27841298865190e2f044fc8db7132502e67e189c904a602e44fc810d19a20e0c64384170a9641da668c25310be236c66641298d12321a05ccfc3139221946ad89d9213e27840098011001e23a418a89b3063a2754129888703be217c4e2806500c6019c45780b9070e41e458481291b6e33444594129801e004c008831d13aa427c4f08e5903be00847b688e9062a26cc4578253110e02e443187e50fde1fd44f48129183642dc4f24fc390ca356c4ec909f13c2004c008800f11d226e418a89b3063a2754129885f060e0dcc06d8cd706760ce41e582a5115622a446d89f91f8639662038e589f87003c0098011063a27540ef8021213e27847b687ab062a26cc12989bb00463e6441287f502523f0a84fc0130022003c47489b9062a26cc129885f060e42cc4ec909f217a22a41e590ad136242fe1b98cbaa17b23cc129509fa13e42b44e4509fa16627640098011001e0c544d98253213e036c85dc0130022003c31d8665132615cc2d050b78026004400781df00421dcc3f389aea0ff23646da4129938626ec58a892300260044007812903be008418389c31376008c83f83df0f861f0442c8ccf1e3603740fe833aa12f15cc69f50878fea1a44459507f82520c1c4dd802307be216439181fd1e353ab63d689e4949b236c4534253801e004c0088a0104a6425a0c6c11f031a048a4eec6a1119d094e83f9087111904a60098011001e0c5418e89b313aa42dc4f0812914023ab46c34129825242ec6434129801e004c00890b713c242ac09481df00420c544d9831d13aa001c18389c31376008c4fc8253217a26bc5d287ef11661a4484e89d901aa3f5c5838a4d13b942f61c0802d006208fc3bf8276a177003c0098011216e27840ef8021062a26cc18e89d510c61a2485d89f904a622cc45b83810fca1fbc20189e9047e1dac2e58368a177003c009801110be0c1c46d84170d761ae435888cd012a264c409857b1dd626ba85cc813012942de85989d90026003c00890ad1362427c18a89b3019a04a418e89d510be0c1c7eb83390c760f2c1e88a01216b23cc45450b38026003c008831513660c744ea8865006600bc2dd8675140241fc858c3d11119427e0098011001e23a44dc8865006600bc2eb85dd213d42b6016860c8253003c0098011215a23a44dc831513660dcc4e481290bda2782668ccd1132504a6007801300220db447489b9062a26cc1b989c9005e00b4094810d025d04a6856836d0022004c00788e913720c544d983731392))))) (q (q (q (ReplayFast.packedGroup 6 0x270c011820321b2413c72f8255123e258417a82c9058e22d204ac02d00ce279409780a9005e00c45fa89d10067245c1a5402d825e019c4f2802d002600440078a0119a226cc37789f9012a422459389b1006627541848065133e26945da820301a2050419d85f501b62762032c06713ca00b40098011001e00c413b909b047e089c13280208067004c008800f012a42244dc806713ca1bbc4fc8b27015201942058be5141221f41f383c106c6069c16f82270066379c227844b11e20b0c010823f04cb307c4d74095812a27c44768f7e812b1bbc4fc8011001e004c668812f164e025463082650806102c4ea8bb50f221dfc0108ba5135d099603181cf0dde004c0078011136233444d980a906c609944ea8c7d168f2d1c50242658152019443e83e70782113c22582df11e209941614c7d86122ed465d82651a7931860548415189f044c1b246ef8152105c6438c4f035e0d9204ac8f3025e2c9c03389e50022003c0098cd1136602a40198415038e0d8c227845307960f9c13289d51f4a267a019c5e911e6004c0078011136233444d9812f015200bc019809506ca03fc43889d901b642ec377409591e60044007801319a226cc20980950ac21bac33a866521a100ce3448d31015200cc016836506c6172c35284d1012a1b8c16c8452964f41e462790bd164d313e0548417190e236c43c8363119a0b9c6304b2799a202a45938f3e9087113c225884311f927a62b288468dd321e446b88ce825f004c008800f025e281437489b906da31f44d98373139217f40078013002204bc50286e913720db463e9090939b105c62746e986da004c008800f18fa26cc37489b106de27344f490e1135e008471b8b4d0bf6388a71bc06713ca004c008800f11da2384500901d13f1388e7118b8c8dd300bc0168f0b0bfe04e47d386e91c4723b484a45f38be6403a593c40b13aa004400780131366388c08c412f8022003c009836d025e27c463e89b3164e27e475689b106de38dc4e64ead91c204547de4e4f802242e46bd4e3791c24232630c54b01292c9e6308011001e004c1b6812f13e231f44d9806713ca102c4ea8b271402385e1e88cea964f22bc008800f00260db463e89b311da21bc3c9899f06de2724593811898c30044007801306da04bc4f88c7d1366385c4cf836f1392318450088ed1f7931860338c6113c9385e09789f106da02a403389e5002600440078e050f2626bc70b8021203a42245004e1786da426a6e5c8e110dd31f60548ea693d300b4018877d18f904be4f489e11b962724097836d0022003c0098031015200bc1a589b306e2273470b8e238152004c008800f0806105c4fc88b5021a0d9c11f87f9135d385620b8e04825f372c4e4836d002600440078e1513660dc44e68e17005a00c4216812f06c209c270bc0a91e7d38561e580130022003c66889ed1401372e1b680a9005e004c008800f00620dcc4e88cd106962804674c3cb13db194444749e986da004c008800f13d227b485e89b106ea429a4f4c06713ca0db4054802f002600440078031217a26c41b989d119a20d2c71b8a00831f063c0c888b691d31514277483591a620d446747898706094e0868be4849b04342f68c0680cf09344f8806704a64224126838513e114b6172824884a7093475640678022003c009824d13e233a44d980a900ca00cc03380310a5a27e4474802113d21e243b7899f135e1fbc815899d070a102c1b1822704a61bdc3a448e9849a2f7c4f8452d849a27c429689ed11ba4082296c417002209344f8881f13d21dbc47480a9006600c4296874110b60e144708363119a35ee173824899d302a4017803119d127a6032803300ce00c486948e98712238470a452d80ca019c3f0424d849a27a401880331f3909360098011001e43044cf8033006243cc4d9824d13da23a463f8dcb0dee1d1c3a4852d0f061d0a296c0130022003c3d587cd1402222c44683d10f420f5c1ec852d08c235ea6e5c24d13da00cc01887830e7d35ee27e8f7691d309344f68011001e004c87989b3006600c43f288e90e821cfc3d587cd107a28043fc888d07a227e44ce89bb882e341a474c7e510b61fe44fc88e5199909462eb8dcb13b217744e48383201d09363f38d7b04a2175c0198031093a23a4412824d0f5627e43a088b310c2388a474c49d0bae00cc0168e1684a31f9c72784170026004400790c1133e23a487989b30152270c019802d049a153c4dd8f49061243c437b87470e92216424e822708c60d8c1b5838301fe26c412887af1402321c2e284d084a3209c3d0825109f2047c0588f36a1e326ec727824d0a9e004c008800f21e626cc20b80a9006600c43a087ab2162280443c90f49377393c126854f0026004400790c1133e23a487989b3082e02a44ce888121e2209c17889bb21eb219c38080a9006600b43a38749093a089c26885c106d526ee63f80a91376004c0088023001e1bdc3a38749044e09443d187a106c60dac8318461070603fc4ac89071362033408f50f19102004c008800f0f561ebc50088db1c7509360098011001e43044cf88e921e626cc0198031104a20ac3d587af0e82280437b885b11b61d24453824d07960f9c6a589d49c9f004c008800f2182267c87989b3103e270c4dd8033006227e43f7902b174a22cc0cd8e4f21e2102441289770f56) (q (ReplayFast.packedGroup 6 0x21c35886a71e0629443208d8908f61e6c3968eb114a91e6e05380a5109622fc428478191da22923afc647111509d62f7835710c2029c05280a1010a020c02f80870f0229242db906b14ba1e6c52a886d0e262d5c3bd80ed09ae4004111875f04ea37fc51e486d94b221b484a88e114d142568358a5d0f362954436901d11da29923cdc86106ae1e043cd8a48a0d723dc4364c01903a212a3c0c0a7014201842c88781212230048358a5ca12311bc24d508d814e028426c84d10ea612746128a589b1b218405380a3010e018434486ed14a21734661847309dd330e430885b19851e06385886d014e02940508085010e300452e88dd0f022074425873120d530064368c0111f229426a2c1550c6d3006600908514c93006476886d90da1e1c1ab885b00be01846008d4514ca1f7c4524d459b1a29a46008a5d14aa40746a28a58998f02940518cc6a11717ac36d50898d4e3e226bac3091ae9420620583c0a0a718ec2d0490b8616414a189c90b062541ee3768a50a0f3063c80d506981e616da82dc72510aa0cea81cc08112a608ba5e9c40b06f201a4810817702fa0efc22582d717a60d32810c379069d403e181884897af1e3c5eb4ff387da3f9618b83c09fc31eb43d04fdd86ce14b41b24fbd803a03e27cfc351069a060c7cf4fb1862e0d347d3c3e907d601ba7d2c3190e1e0d441a6873d0e7e060c28e8f9f857a01ba7adc2c71eb53e76445888f0f8a0f546674f938096134a7bbc57f1eed3dfe38787409eef17942da4f758a3e061c03745798af23dd27a3cf4710fa19ec5e78b4d1eab0fbc4534ee58c4218640c981651dc93d1e43e88a9114a0fc45a64f378ada17d43754ed78ef208f43b24ecb87a20f5c75fc40912aa333a756c8db10f23a9e4098e8188322332727c8f106062142720c56d11f61bd271fc02b00521ca271bc9c7146e247a6fec7651bfa1d8a711c4a5008537f62528245008537c638d905a9bdf160483d8cb0936328e400b8019002a26c26f5c35101822d825b2c5bb197e16d2007c00f16c9378e00790689b2b003c7ee43a5801e0e925ecc00f17b1316e0078c5a970f003c5c34d3d801e37f269bc00f1fe5323e0078c8e9a63003c7a34cd1801e3ec2651c00f1fc9327e0078eca8117003c0454089801e022201fc00f007d32760078d94811b003c0464041801e0102649c00f1d7d010e007804298fb003c64e4c61801e3b5a602c00f180930a60078df08fbb003c3ee4bcf801e37ba5d6c00f1f252d860078dea96a7003c64f4b4d801e30a25a3c00f179d2cd60078c929433003c50c4b29801e2eb2508c00f14212c9e0078b349643003c5a949f9801e2d82037c00f00dd27c66888a5c93cb061c0bd83c493c321644458e5f08ba19543288e3e93b3144c27749d58bfa03da4e8c17902ad272647788a4938723242ea45af830a1a042d985af09a126e60078041007e0de418a8366934b0fdc21a818102fa22a44cfc85f069d25ae0be84508ddf06040e745f38a52328a1a5c48108fe2c8217ac38108163a02128c00f008200fc18383091a6e26720a0c1fd06160cea097c41701a30e041b440a98c023512016c60110e9008e3c788768027105c7a6401191f22d32007c0130022003c01689b904a2008a016c02d0046034405489e081a3176c4e4838b0be502a601185d71831019e3538b32805b003c0088013168d008e016802307062722011c02313a20de4016406391ae2332011c0130022003c0688a050046019c4f28205005a04bc0098011001e0e141c089b9133e3d244ce8063209e2802031c40b0152018c00790cf07ce28240ac81a7033e0dac113825505da0bc47aa845081af20c437840658ef2306a011c00f0026004403389e5005a04bc1c283811372267c1018023066e352c42a8857133a1c8c3d58ceb0022004c0078a0107ce0192011c12f00260044007802d00ce27941c0899f040603444e1802302820cec06b82f510a61c8c39285091c810bd642c8067210105061e5812f00260044007802d070a26e403389e50702267c101885510ae0c24391899d0f561ed4032c0110026003c0548a0100ca21f445389931156236c479863b13f243244f040d180ce2794016812f0026004400780db070a0e044dc899f04060cec19f885510ae0c2439185a10552222486340958d2e22da032c0130022003c50090cf13b2036c19d833f10ae0c24863403382260daa017c48301ae25aa016c12f00ce279405480130022003c016802f13f2105c1b283630066267c032809511023a9c4ea8bf51365025646688cf035e393a032c06713ca004c008800f11ca239c01087bf1bc500ce03389e50026003c00880a9005e27e420b8e05135e40e401086f906c6089c594402f80ce279401680130022003c01780650f221dfc8454031a03a0082017c0130022003c4cf806713ca00cc010802d0f7e04bc05489c3005e008c0188d63111a0f2c0b8834b1366413c86c90a51f3e016c42a86fd13023f84241403380260044007899f005a04bc03389e50152207c04a8777135e1be401989b317ea42944ce87ab08160d8c113824901a20b9c16c89e111f615b4426403380ce279401680a9005e00c40194095903e00b409780a9002600440078095133a102c1b18227028226cc06890d513c109960e38452828302a4017803107c20d2a068c06713ca) (ReplayFast.packedGroup 6 0x2dc480088ed014a028c22a83e7148a21bc3c98f0ca11b360c6ac8a649b07360c80e8a5d11ee0e1405280a31bae114a6c1c0a7014a1f943f78a5d11ee360a845c689166542261bf8ba6a1071be43a4507b862a4112835c87d1b353f962c38d9a9f131ed437d8ceb0e460f2c0fb834c9aa719046604ced83ca087a626c7c3199d2d964418fe48fef09ec13c81e504451b6e3fb882a8b87170c67686db149217d462680a3014e1bb45b28d52967f1eac59f4f2b82aa32c277cc64d0c962cb2759c9fd012e25d2626c6db1492198462646db8db602843064e9b8cb6223a732c0a30142017409c8137017603f26c6c6030dd9351e1b28ef906d1349e3b7886e9a2b1c642424d09882e233a673c7c7111a0a8c4134cbb8702381247ac58f02aa220c31946db814e028c1ab86db14c217ac84586ed11be23d43448a691a8e29725b2c8e721112c3e3df875e8db728e42ee83570db629944fe80a70146025c04280831382021c2f486ed0d121a9c34e8a691e06191c2b985a101b2167c876888b1162186445988b709f60aa40c98531210527c607c83528a6f14a429b88248db723cc2e146178ee62c3a2e1c5e90db509d62e1827514b2018430b8b652122029c05084d90ea613422e1c27514b2018430b8b652122295405380a10956134c3bb89f084eb09d430b8a550b8629941ab8cbb14d2339c3d58d1313e1339e30b8a551a1209d265dc61714aa09d469385c314ca0d5c42d8c4314ba23c473242758c2e29540308b652122170c5328d1504ea294436d86a711de29a48468a5c987f0d4405d8b60868b0dcc65d80db187d09d65b286171a2a018484885c314ca0d5c431885b0dee029c05084d1093a172c3a6822704ea2294455844306cd09d637b861716ca018484880a70142134424e874d0e8e34542e5847309b21d140518275147204dc098871516ca170c532861706ae216c02f805d00c2006c07e87df068a20f445442758c2e295413a8a6116ca29243d58b6703a61bdc390847f09021764042808300be021c03087df0ff21e445348a3d0d6208047818ce71aef15cc7954d158c2e01845b2909110c21bdc05380a10b9a173c24e84d90e8e35dc68a87e50c2e216c02f80610fbe1fe441e88cb14d1345642d85c314ca0d5c4558d151149349e5b28a4906ae09d453080a701461a2469385d70bb241ea693c61714aa349c74d80d30fca1a242e18a6506ae36345348db511ae1f9c52e4e9b8d12185c52a88610dee1d1c24e80d30b99349e30b8a5516ca292434488610dee1c94391848108fe349c3a68749093a14cc24f85cd1d362612693c85b0b86299430b83570dee295439187ab1156349c4524e9b90b6170c53283570f5622942f885e91472294474d8eaf91e2297274dcb651492185c52a8097138220843e18f7921522cb2732c8a50f5634226d7c8f1188135de30b8a550e8a216c37b8085044e07bc3a482490fca1e441b08a5d11a6307c5344d0981a62d9a133c36b04ce0d925b2c5e30c2e295405380a116ca135c24e84ab14b2342452e87e7184534262f180a70142135c2558a59093a170c53286f7014e0294684874714d21f9446b884e96cb21841ab85e30b6e2d9423d84b916e6173405d8d770f2228f42f18b6508f6185c52a85c314ca0d5c42d86f70106021c39087250f56080c45288ab1a26290447786bd07da3a6a6bbc61714aa35d66708a5c96cb185c1ab8a5510c22d92661c66b1899185e3858a590e1e021402f828f0b862994431885b0dee020c0438d771cca29746d787e706ae3abc5288cc314d2236c6208d5b1196229445488cd2002291435887ab0796100c6ba8f030f42216430b83b099870184043870d09de330c6214eaf86ae170c5328eaf11b229a462185e91b193abe7c490891aa5399605380a5010a021c3e6884b10a2235c40e4d779aee1e0c52e4d7786ae216c2e18a650e5622ac45286f70e1629643f387491a4f089c68ac8631bd91cc624e8d768b870d5c43087310b8629242da8d1514aa11ec37b8eae9a2b218458545c39a2a1cc42e188611a4e1c34387898f0176173a693c5c30146029c39886ed14a2194484a4d158b861cc443085cd08e6173c7328a390146029c3768a510b6e2924328827514c2176442d80850106021c68a898f018618cc7818d27212939962e180a3014e1cc43768a5110c216dc5248651014204c408285cd08e6263c68ac70f21291cc60418085010e216c43085c300c21cc438684ef0c5e3c0c2eb85f11472349c68a4dc98f1609ea693c5730c8e1c2c52c88630dee029c05285a10196036c520859f21da222c664850907960aa43d58a5d06a61cbc10c884b147a1f9463f874708b2339a436c3d91cca0cfa398ca550dee349a2e1c6f70e62170c4368a551a4f034c600c7b50e452d5e431838106c921b6534868911661c2c6e445c38e6229a43448d270e62029c0528085010e21b452a870b0f06170c600486d90da29443da905d11fe2922436c73114d21a2436d88fb1a4d1e6e30c879911651cc6443805f00c21e6c43687e30b87029c05087830e62134c2e184d890db017c03087e08f3721b45ab8a5d0f3621843c1909b20d63aca84dc86d16ae29743cd8783212b330452a4eb3949216d475985baa0d7021404180870ca2191c52886a11e0536263238cc896af3c9c3538a49210a2942436c0850106))) (q (q (ReplayFast.packedGroup 6 0x35fc3a488b9844e0c541bc87319bae0d8a2dfd09514c9017e0178a5504ea017c2df848b1916219c02f85bf08f6018452487310b8629440428083010e15c42c38f030c7a167a2dfc275014e02842df406186ae00bc7f58a5480bf00bc52a827500be1cf4109873b0916263c82f885f10ba00bc52a837902223a346138fdd080629a42558f390baa1f9434488b880bf017c0308b9316ee1f826d0c7010e9916fe26c84d30b7e128c6d04731805e29542eb873114c20dfc62b47318b8629442ef8731147142e63d590ee9c3b21ec70e50a78036084c5b0509b8646219a84ac7af00b93e862bf88668db73d6c36d4f2b83ca1d9a75fc31d08420d8a757c315021a0df41b34dc9821a0e0c6a34cc7803603da5c9c02f14aa1eac3e68b92983b0c545b08c3f00363f725c9c05d14c9240643c8b928eb7236c1f38cc6817f2cb42f940b99e06220c433405d80ba29242e1890080bb170c52880850106017404380b920021d6c7298e331e06372407b892b017e223485883cb148a220c60e83c30d12100c20888b714d137260418085010e170c5288e331e0616040178a551ca63ed26c5c69118751d6e3ad8387005e2954757875b1b9208344c780e71b1537263ad802f14aa029405083871b91362e05180a11b1502e60178a55092e00bc52a875b043209d405c4eaf805e295424883571e4d394e31d888a9b9b0864656c38d069930764418f2a97332204433475b947a1d6c52c857f04ea2e6443385c314a2025c04280831382021c446888b0caa195c3208f0310fe220c5348a451a0a0f4c38087f904561d1c459903111692e660428083010e0c7418a8a45216240023adc75b005e2954443827500be01842bf8c1d17320c7c18a8491043a3d2c3a0876d0fc130762e18a5104ea27f405280a3012e27044338dcd148a32b443f8a6902c222344458e071cb20f2c1e98655165a0de42258403116a2fdc60e4cad8b8629440428083010e32b26e6c5c314a202140418087110632b2689c7710ec91d6e017875b14a934463b78872986f2384785439d873a30da5d0c1e7043d29061f688aa91af043461347318b8629442eb85d906ae2924079865e8e53161c5d04119846e0d8a069c01b01f900be1ab802f14ca1ed406981190e5100be069873114ba04641ab802f14d2235c43c88a50f561ca652c86f90e4211ec79340d386ae1cc452e802f14d21ca408c8a590df2029c0508d1116ce1c84069847b09b21e4451e8d670eb22902688c02f14d21eac689472994ca29242e18728995b38cc78149f5803637323acc87911b63102398c11914b21be405380a10e621eb4390847b1a211cc608c8a590df21cc208cccad0eee0464656875913e9344668884d09b9b07945b04dc19ca6167a656c02f14d2029c0508cad100e29746888dcd19c134ce00f849a995b09d46084c798dfe074c3914b71882e329a4fac4ab04ea00bc53480c10233297405380a11a2234cc67040c1900e31e2017c087010a020c060900116e2298404b89c113ea28e41b98cad147a080c08c885310ae4294392833706763524154850908ba00ba59bc981090504660438085010603048008cad147a04645328b3710aa36763da90a4966f270404b8b7114c2021c0428083018240042e18a5113ea28e41b9811914ca413c72f8cad147a436448d904d040627f419d8859019a439208cc35716e2298404380850106030480085c3115e32b408c8a45147a080c4fa8a3906e60f9c43e8b37067635240658a4911563e842bf85ba966f021c0428083018240042e188af195a046452283e7147a215459b90a499df0f9c8734cad810e021404180c12002170c528871713fa025c4e08cef073e0c2472c8cad1b821be442c85711d5e29946ce909112453abe1c080a501463afc45b88b308061fbc75784529d7f0d5c2e18a51014a0284042808300be017404386890d1a3c0c5e081570036044411185cf0baa130413d4dc194b2350e05280a11b8132b62e18a51014a02843488c3b116629643fa8cad0ef22972677c087010a020c060900116e229844fa8a390b8629442ef8097138229146778a651cbe413c6a1807d00fe2fdc23e86551d7d367e4bb84089a872dc45308087010a020c06090010b8629444fa8a390bbe33bc532904f1cbe27f404b89c11b3e350c3e4805b165a266c1c0840b063a381452c9091162a06e4349901aa123201445a82d12105367e53287bf1a8722341e58cbe99df0f9c65f4ccb8aa61fd44124cbf814a028c1c08cca93eb17c46a140c1818229943da86fb197e29240418085010e170c5288cef0c823c0c2c0863b0e461c8406989f499df03046608a64997f170c0608a650e53294421bc6511981030605280a307ee367c3948cbf07ee0d5c13a805d062a33bc5bb8c41086e0d3c07c80c110cd33be3948cbf07ee0d5c45688f1086e2974677908d8df61eb46d7c1f70e451ca61fb80a501460e3c22a88f114ba0c541a681f70f5a029c050872916ce11ec52c85f1095613426bac38f062a41ba65fc3f706ae42346d788ab1aea217423d8cbf0b7536be38b835700be01845bb8daf0fbd42361fb835704ea15fc2da847b0912322c6ba886716ef22545bb4d7586ae22b44788d74966f0d5c3d588ad11e22cda6c1c01d01ed355e4768b8c9a9b23dc6ab4b719a9a0e1484688af010e02140418d8314ca) (ReplayFast.packedGroup 6 0x3be620383ad202a248c7ce4bf79eda0eb445b8bf70d2e248c58a8ef91f39444e41c873ca0ef239442e9113101e203400b841b20ed445602584d0a227217485588cd03621aac764c419002d16ae2d583fd07fe3b222d5c86510ba0d4c88985ab17b222aa889c86501ea0d4a888c3e507c601ba887c771010d44361f883ef00dd442e45488a507e22f62764c86100de2f647644f4791de3d1a884c85d10c2204446985470ed5441e2058362a20b056403781a907de3dd614583c0805f00bc7ba4f9f805e3e7a7d8c02f1f613e4e0178f929e8f00bc7a34fa5805e3e926f1c02f1bc536560178d94874b00bc1d24bd9805e2f6262dc02f18b52e1e0178b869a7b00bc69e4c8f805e323a698c02f1a61328e0178ca2993f00bc64f4017805e005a00ac02f0029006601780189db700bc76d4c29805e30a23eec02f0fb937d60178df4979f00bc5e74bad805e2eb250ec02f14392d4e0178b52969b00bc5a64b47805e2d1a59ac02f166928660178a18965300bc5944a11805e2842593c02f164d2d7e0178b5e964300bc59049f9805e27e2025c02f00952d660178b5880df00bc037510385524272880c20516ce0aa419b50ff8eee202487ec4a90ed143ee017805f002a006400b80430ed143e6017866d0cd201ba007c37d001d43de43c887b15b5300637d8c00a1eb0ae411150f3879243c60bc8158a1df0e1c79f50e585760d4a813c02f0032409a870c8cd18c20daa86ac02f18521f8282fc02f0432417c39f851d1f3d3e9e0178fa6801f00bc007906ea1a70af415d8354a1a303bc1c78e9ca19f00bc2c6806f164e13ac31740d7905e035a816c02f003240b265fc02f06ce1d9c65f8764a18f15142c386390e5218bc860c17b1d6539a60d88e68a17b00bc339867700dd42ee0178017002a00644ce50b9805e125c585873b0e7e3a4428f82bb00dd008e1cc88f700452df63bf8b7ca15f04441b55095841a3b1a838c81311a53ace0d38eb2a0b30d843b550558f5e2a92815c76d0ec93fce25385cc9fc701242694fe1893a35f27d4ccc9154906560e686f28287187c30c819502853e1e40688ca9ed70c0422a4f35805e212442383010ad62f3c59488ac821f043c0444f2da03a2a92792c23b194d3c8e55287e915553c3615c83c09dbf091c3b24ed785ca10a402f4ed39566080c5424ecb8c7218bc0bd81569d8b2adc3df8ab29d67030c0ab4e8d805e233c65f88ca9ccb00bc00a83a49c9b1be43904ddb954a1f9c5514d7f9c9a2b043238ace820f041c07e81389acb14442774d5b9aaa18e4317817b0a2e1a1a6aac5390a1a0c126a1ccb50c7218bc0bd8d398a361a1a69bc23b06c533a60d78c6099b30ba440c4cd1805e005c00c80151401330e26a84d70a2a126a65fc1ad16b13206024827a98c30b9c02f4c0d8226173a02fc02f00bd302e01786bb1db6005c00a8041007e0daa5c9ce4d11150b4e19382d294bb092c52e4a55915e295203cc32700f12dde3dc907094d30c847464817805e05dc0374815902a024c40b4a65813e302a530c3d91d950b4e12582d2868b17741a24a5d915e40aa1a5c029069529661848fa894ab0c9c7864a5180523e1a03cc8af00f1292601c8f34948b0c247f14a3d81363cb251cc5831dbd27f64f38f6a93831bec7f0498f8afe34da438c86118c11d6e4058ed68be722046ad45c3813e17ca2dfc03b1e4910ae3898ec486af22046ed427590fa3fca0b0c381215d04c62f088708173116c82a40a5863a4162051c70d1e45028626a853b09b1025e0178017002a00644d740879902021601780150032005c63e4061805e303202fc01719a101761f38e86805f0174530802f14aa1e1c5ef8b9514ba23b42df405d80ba0184524405d80ba28f40178a550f16017c53280a50142350c1c08a5919b209e45348083844e341202fc5c314a2194404380850106017c8008d87148a34bc65f405d812e028c53285c314a201743d58131149219442ec8087010a020c02f900106e2092c0178a5504ea1cf439d81f71a7211ec5b48a450b3e15c42b980b8826300bc52a82751865028e04b8087010a020c02f900106e2092c0178a5504ea263c52e875b148a058446d88790146125c661873f1152029e0fb83cb1a95028e04380850106017c80083710496058443c88db061229241ab88a907960ce478e80cb1472017c05380a3014217c473284d7026210ac2e588ce82c3017c43485c302c1263e05380a5172635523adc75b073e00bc52a8087010a207c4c7881b1e71263e5348a590fde170c5288c43116a3414843869304563aca04bc087010a020c02f900106e2092c434802f14aa170c52889fd012e27043c1877114ba29645bb8a6902c21fbc522909514ca0f9c43e835700c222ac52487ab217217643808c431a0a209466587a105de1a4c4c782f11da5263e04380850106017c80085c314a227f404b89c101ba194c4c78fd708b63cd25bbc02f14aa1e0c52e85bf082e00bc52a87710f06021404388db10f235924c7c087010a020c02f90010b8629444fe80971382168c2d388570c9e194c7c3833a80bf017c4c78b771492170c52880a501460de420b8cd9089633a45324b7780be00bc52a898f0ee21e2c13a8085092e2ddc532805d0f561d04109824919170c541bc841706c52dde6618758931f00bc52a87710f06296452e8a690fde)) (q (ReplayFast.packedGroup 6 0x12b4021521d8122487291ad20f23ed48ce5598ce1156d48c611082bea4570054010462d881618b231ac8b7243d18b62a184130c5a18d2650c315190518d665a86352456328491686af0c5d48ae65a922aa45f1ad4317922d8b1a163c046522b8b0e18da316c4b92456132442e862d0b99328600c80151942126a915c413196a150c31881b110ba1abc00c80150992324a914c8f11099489e4e888aaa44b2bc46708afea41f02f49074cd395de334c57e52239d522232910d01d15f5487e75a8b04a42b083c15f45438a86485490ec1b10352487290ccea924322bba90ecd6d0c61486e14681f4a4331eb457e521794ba2a9a90ac413002d484e47d884c8c6b06c40d486318c62217431a4ec988523b222a1c543099212e43578daca41b48345da8abd15662ad480e8ab6a4230c7c90280f5041e01ba907c17702ad48365da8abaa3ef13242db4c45861231122a1d1f70a82150c26491faa417239c3755209826a04dc0be80fca4031c0456251fb8b0e17328fbd1f7082e47ec3579200a40f21ec59488aaa40b44a4901c379069948063b888150972131c2a651ff8b0e47f626484b90b9947ee3c191f6a3b3476456151f78816024465a801b003e126c035815723ed47e64558431114947de8fb86af0c6947de42e86af0c6147d61c7906ea3e723ec37551f1916a47be3fc8ae8a3db2c1454b8af11d7a429455551eb869a0d4c1be80f8a3d3401c57f51e79a0a2ba277fc6fb1dfd47965828d0515ed3f964418fe4a3c72a445758bdd1549478617e82bea3bf1c4c43351dd87ce22aa8edcd2515dd47663288adca3af0d341a9839301f1475637d8724a3a72bf46708aeea3a337fc54351cf8a063dba8e6c661239723ec79b4031806226aa8e4c1ad034e0f228e3caf70c8e2b4a8e2c06b00da10020cac8fb032940263c18c329677163c59d4a1991e6402450c47fd84561ff43a451c3886e2bc2819c2292065470635486a522ef005c8bb494f91f6253a8dfc7bf0e4546f617b91bb8826114a8dcc44d08a20e0c0e751b787fa1f544534e938b0237bc7494e3d9c7a16ea8dac48709a6143423c513180de44a489851b38a3644a2642c56d190946c62b686f0a35f17d446151ad862221628d5c86306a1463e2bf910f8bce41a282cc0f320693c3e38587730ec93b6e09e8f0e918f1aec4634e2396662e2435d86b91cc9302e3bb8768918f1ae402f48c58e16443a461c70b0ee242e2157c1ab063a0f2473482af051d22fe468918b06d645a4698476190b61aec35c88c7118a232404243a5874a1aec35c8761118622fc4648c0b10c60212464c6bb0d7223241238edb10c60c7c711876a9db7091c1b591830b9610aa464c321002a091c8574761874a1ae435d876102220c8400a842721c11d8666683a50d721aec409880711922d7c6308edb181639f4800902d0042218c3b38dff0ee226aa1d2c761074a34223b0c01b22ea1d84213842922c51d868ba832111a61d8485743a5874a234c838918b1c06388c2ea914110ca2306020836a874b109c21488c11cfa458c1d2808d0e2241648c743a5874a1d4a8d4c31f0111469e08685ed1c52174c73088cb08522d628d0d1a10791469648088a907f62f628d1c10d07060da28d0c2df06d5018e43c880f00c5467e24485b4a33b178c7f9519b84760daa8ccc427085200628cbc5b91d2203da8cac23b06d12ebe3bf8baea0ff1aac83f51938efe09ca8c8c2f704e1463e00c84ad228143f640890fc93871dfc11f84ab16fa345c58e876910c2460c8c589c2a31b04241b4518b822645128c1d18906d642bc8a29153230600fa8c4c4290065461e63087668c2f1c2c30b5185822610541b5516f89661054209916ea30712c43b55181870244ba8bfc40b078545f65c4811122a545ee16d884ca2f305f40e75177802a00644da51758222162c2ea5173882a018418a8379082645c67328366a2df005c8b1516d9012202c732516b9292246a8b4c6bb022610a40478e030ec245042ea858b0111459e40388e511a1459618a837b1c09458e25884b3002a010a73ec2450e26005c4088e7ca2c30c541bd912e8ea743ec042875310c21752698c2471a6217528afc80d18c14576155828e89cf139c2a6851508f1456e1fa81ce9c3f21fc70f51598096135a710ce65084e0444630824111a600fc42e8e20a2af0c541bd8d36a2ab01bc24c85b4a2a71c4c388803ea2a32d8407c8069043d453e3b28247010d453615982c2a297091c213907110b61daa8a4c21306a1451e123842706c5451640888131cc9450e10d8f9f0e81450676d85890ba944fe210888111a544f65568ac505ea2a1a89dc31b063226d289cc2d90585358628f889911da3584228844d03020e6c03782b1078a0f046f3819f064a19940ac4d618a3e226415b806f02f627941e182d71ac13bd64008ef4a26f0e0c5f251358ef2393a899c357119a2034732513181de0d3a897c23f06cd44b630183151d5e043479f8de918d60182895c0490c1944a61fa83f300dd449e1138eaea24b03c403745e58bca36b2891c87911b23982890c7930bf60e24439511f846e010288ec8a7114a19f46f14291855e0a4288dc427048e41c40e2c85f06c506ce0e28429021206ca88cc20d0e7d445e105834ca02b22a445287d31bc53be624c8bf784261d023facf6d17ee3be4119c7f50465) (ReplayFast.packedGroup 6 0x4af490681250992306295ec12524ea1dec3c9849b077201b4822c391062a411467692bc8d8b160495086c51d254b1609284c925870e145f152758f0e04928ffc9dd15892cd657e865115c127768ff8af691bf219431b80b31bb91d5643f88df13b90496092872d0e6e1d5426492750ee21e2c59a8665258a49642c38bb525862ad2962c51b24092cd60928b3524eb04943b881250f0649d2961d2c310ce0c7c1908c92a5871894960c5cd256b127434c5275a4f21d5409284c90e6e12e424b878b24ea47ec344869d256949d62c384c90a3649d48fe52bf87063b346844755824a1e0c3aa52bd862a3cfc60e52bb86c6049c1b552b980be39941b452b78b0e1a748fe47558eaa04942c387370ee21e2c24a91fd0d121a7490292b59e664962959cd0515694abe55b8a5515494ab6061803ea5572ed4558529f95762ac43288aac84db210c1368450a53700fc02080d0995b0c546565299856a100294bc87f0c6618dc35a8d6ca523064c0a25285971e273a492c17912491d562c3875492d7060c4b5475590fe0ee43588754a4ff1cb44334c7da2d6081a215c5a302de167a092c58702490216042842b18f90b3e05d803e824b0494944887b059e0494944887b093632d425c806b09924a5c31b51ff8ca22b7a018c015006133f65788cfd24fd00c66688097002e00c48bb51a9956e361c552511f864246a2669c7bf216104962c381248eab234c68d862e824b47fc1dc847b024a1d5431d877f1dfe334a3aac755223e0b3e26482cea48b08541a6511f8eaa13242db885f2526329c05d911ea3bf42c454f4755893632d4035877f0eaa18bc31b80c51d6d1d56264849b00d612e465a875507024a6a3aac6311d664a4a092d1ff077211ec26484b924f21d5409282cf250a477c5da925115662adc37d8d96a3bf1e541a3889f8ba2044464943478632477a167c2cf1d264a642db41258eaa131c25c84c90f2a216c42f8347024a4a14805889f0ed6346c34e9244913f1e5495784c709924a4437681cb0892227a092c34710be216c3aa84b909921e548fe85d10d661abc3128e650b6e02ec951842b1d8e089403482b901ee049c09288429a3715146b6434790be216c3aa84b909921e548fe86250b6e03b468d87570a960dac1b1881b007e0d1c7634d1b90b6346c63e47558f2a2cf424d8cb500d61d5424d806d10b6217c956929f044a1e543ab84b9099247f42e886b30d5e495476390af007d4a7e3ca92ad0eae126c59e84b909924a7c2a5881b011e1744959801b01764aaa959c85f06f24a7294fc85f00d632d494f8630a55b216c3ca84b90ed6132495692b182221742956c85b25594abe351869f048e4952956c24518f94aae42f92428eab18bc31b80b31d6e030c6ee8754a553071c720521581ea03b4894806f242a0222953cbb51566492c5ce8ab4a54b0f441da52a38ba202ec64952a18c5e4a6431b529f9d660daa94ec36506c600fc1208e64a3ff28448ff52998356483a3aac8670eaa0daa94ac1cd1c8147fe8ff92790eee1a2423d929525314a6e35786b30ba229a47328bb719254a56459929523dd4a6623d921ea52f3acc2e852958ff23ac457b45db95c629f42ed8ac8a387470c573529390be099a948c4c9098e1baa947d21101da00fa922c6310dda067c922528d9d66099a945c20315514a263358b3ca50f0bec4264157802a055a942c66116790b3e31782cf24693cc63f48f30a5070e441a752818e4a2bc293fcaf115fe365c582525f8362497a93ec6b123f5495e18b92568773102c1dc527b835a399293cc6b123fd49c655c8d87154d496e1a68355063603e292ccbb515794906333806e972349c45c8888a877347fc1dc862324b21cb426484b90d62496c0d89241082649de3578016a4eb188c34e868724de49ce18c831b192549c66c38fa8a4df06140c38352a4db0dec636526b897247ea902c315240949a65568acd14aa2a6a59ac87f11b62cd2933c37d069949961be8c6ca4c70c549215261835a06a404483210191496693081b1077249642d6858109721abc2e884131cc945ee174917aa4c30ee425c92590b5a47ea669d21919a5497e04881a91ada18e292ec3012451496e70e835d0ba149661dc8b3d24b206c420986af003149661dc84b9167a13242c685cc99a7222c66952579f4e0d4a91ec587247948d62c092350c65493655e8aab06120ce2910caed16062c049108af4a43b125403743b988160ee28fcc883167648e43174d459106163c6a243b9877221ec8fc4d71863635c25e4cbc9111d150e55e924d16090ee620b921d0772150c92091fea4ab206c042521795722c0c90b8a92a4831a2420984030d3a1abc8bb8019002a42ec668917313660f44920878500f1494e21e86eaa4a32aec5828a9514ba2aa2927c8b5157a493657f8f9b1555490644688b70c692f3600089c697231ebc55b46358f5e2bfa316cb9113a50ee63168581179a220c2a18e9302aa48e431783b91156108423d8689080618d291ccd6d08d602325e6c62d243a48e443d8e93241e13245e652398c5a150c91c921d2481492e7698a98a493178491b524786f22ed491952458b0218c490785b6a4870de451a524188261abc00c8015217633448b990011c2e26aa91fc8f7171948f6357923b803200546495239a43a160420984c9246f173c6d68e650222)))) (q (q (ReplayFast.packedGroup 6 0xde495c52418b0e36fa8fec58101ea47f28d5c3d106120eba8bfc37106ea29b2397c3150b0e36fc386870f0e5e4af48d547338e6602ca7f2d1111d751cae79888b48d6f1adc3958fe4a1030f8c15883c09d770c748bf46b58d6a3e1a69dc80d109926d640688d08d6f1adc3c589b501661d0469d8a29063a477459382b921011ade4da91dd164e0fbc20588630d6e23026a2c153002d34ee520821b164d26d63c18d3b160a3f94386870f136a2be4380863515fe332475d863b09b635128fed0f90b7547ae2c686330c5e0534275806ea08b35f457e502789b618ba69dc7831e62102c7f2886110c623045e88b3b82aa2cec83283c30c7243e469d81870a221a1a460c70f0e1a218c09288c09e1b09f41e04d73881635ca58ccb190119111e37584470dd93ade1c791309abf00548134d3b8cc649024e8cf0d0439210e20692468f0319842da446ba2ea11aa3aad06521f11cb60fc830b03c708a40f146b782aa0f0a235c1250ba909b669d83c705c20a3a092c70d0e1e00fa059c0b30a3609b4235849b0b1a04948fe446b88d6122c93a46239bd24ae225cc8e71a1111ae3968fe487731b9c228426d824a02cc2d6926a82eb010c01f85d2824f44441e24125824a11a40ba83b9024a1d5413680b30c4a146c093868700d206040c392a682eb04940ba846991da323a0bac17504da0494344847b0ef61e02136c78d024b1ac4092928904da11bc234847b09160eec344922511661f944d443bb8d123ccc912426d94220494059863b08f609b424592191116474a136c0b30a36049c34e8687030e060409286270c4a0ee423d86b10d6605d46af884282eb122c09241278912049605983b9024a146c31286230d12049c24d927f0f061dc419283230d6212e2093c6270992189431190f9024e41941928c92824f0c8c14583c88167049c00e858d08d611bc059817523f902ce43d88ab0c6e02cc43383bb13a105d6921812704da163400e83b923d6411443f92970d6e3adc4e8806902ea4a9e3c988e108a24a2e58488cca08b47ac921812704da11a42c6801f003a0ee4244869d091613243c9877b0ba204349068315070a411403480f914694a2635786b300314a1e2a5881aa4f30c5c433527787820b5c226524785f61142921c78d04db049c2c6826d23f9489e181927684db049c235858d003a47ac136887b0c6e02cc913426da3d6049c1dc847b04da217c43f924309161a7435786b3003249e43bf9247259149e642f8f250f29490e13691eb024e1a7423d887f09161ddc3c892a7090e11a400f83b922521acc421885f196e490c0be8ecca4df217c792426d8d62049c235858d0c6e47ac05983b9091649bc00e8eb702ea01a44e8846f08d209b43ca92b711fa114458491390ed509b693c88fd04d949e634f801905ee49de1c0844aa4df0ee409391eb08d6122c2c68637003a3adc0ba80b313a211ec421d26f10861ddc3c88379254d49be47d869f08a20bec00c521b9536080c54351eb824e11bc7f24e3184760baa5f3c203152526be29e854b10991e06799921e897347ac4d74127824e049444191dc824f486c3c892790f02049c09288830b0e12e460980b324362f9c7188323077249bc1e081ed145207cc3578c18a4df220c6098637077a3bfc8f680b306461a2443381ef0d5e005c17d903b05d512e60928e310646161c44183b90972143a90dc1251106161c1dc81270f0238c490d8c1301664774191888308f6474c91183cb07820a3493b521b8646220c3178633196a0534264801b10ce16dc0f792bb01ed485640788e5250d38c65f38587024a47e43448c131a8a26bc7188bed13691e060928587242a0ee43c0450f910618bc319850f029a01ba3c0c8830646125490d8c130f0218da90dc88306461e0431952158f0604942c391f9182635145f389af0d1238c48f5c021187a26d2718c587024a1ac48fc4be78eee1dc40928883077247ac74981551c621c4c19188831d260534249806f05160f0415c824517cd38c623d8e30a3d71dc42c381251106049c23d849b196a01b43bf8d45016618bc1128e310d5e3dd619187131832090e12180169c6326ac670802097cf0a2c0fa4bdda5162a5259acaef152a2f7455449f1966a2b1a3c0c14d00de12e61f18f74824f049444183b9062e049c25c851b0b6643e47d38e3124ad12e626484b88e6f0c5c1f091f48973049c2c085b701da03d4092888314820ee423d849709260c5c7d3806f07820a2c4d58eb11401049e092831711060ee43c0851b09922cf47d38737097234ec1a9834d24de055431380f9024e174a3c0cbe7093601b4035812511060ee43c08d45062e0f841e089f101160a3a4f8c31711060f841e08d4503ce27c260cd21b002d27c618b83e11f2a27c25f3c12507721e046a28737062e220c24a8fa71a7605348f54781862e220c2878cb51f4e1cdc1e08d3b24ae055440b828b24710496092927517ce21ec944878097cf04943bd81250f1a2f9a46fc85f11bd2f9e9639275258a04943c9920d1832124c092879324ea4b141c8912917ce48542d990f906aa083c966c08b011a022401852159832124c8948125072213249638581077216dc83480f50d8a01bc42f834d055a0acc2259215039d4b2e80e8ab2a593091c1b152c7824a004460c52bd859e3f7260cd275258a04943c687930ef6) (q (ReplayFast.packedGroup 6 0x1baa39bcac7203a2b2a1d0ca110f220e8229ac0b101c10e861d08b05239a08c45788af90df21cdc34e928115ce2af456686510a6a223a39bc23107422a5c58291cd15e22be437c8b03252e2b9c97591ed15ce0e7c3448af115f227dc53383270e6e2a042ef893b1d7a37dc446888b0caa4272975c23107422bc421b8acca52f1a748e6ca11074247341188af115f21be4940d2eb17423c9a8e6c3a1239a2af45828231159a4a5c573865125014a5e97589caa503223c3c8853595ce2b345818e0715e22be437c83db13ee299c1e98ccf1306222c2ec8a33152e4a5c940847f235a08a463f8c210a6a127a8d6cf7d235a2c9290fc373150147368e683a104622bc457c86f90f2247b28e6c39f07422c141188af115f21be44fb8a67064e4bb475e91cd15ce223439182a5243e3304283865721394bb6193839f07422c141188af115f21be44fb8a67159a3af41ed8723198233ac152865b21394bae1d08b05046236f457852e988fe165442c8311061e2c927d9c1b11f650b8617083c2a22b0a241e046e18dc2073488a52e78faa0fe445649ff803227fa7c2cf8510b14b9600d80f887431e441d052e38b0216d296cc40325b14b861c092df823229a494d52dd95620c2454f52db921e262c8a152d996520e0486152d78f961c8c152888c82330c7c08c52d58662168a950c98725410bfe17f838d07e623ec22652d38caa1f244454cf98b4e167c06e8cf8a5a30fa410a83170699261e3e58986a59f0e5c0e68454a58f06141aa52c59bc622a259dc3251675347602d8b2d13362c542ac8d1ca3ef43e42c091fd01ea47da95ec78915314ae62ef8a36a05b005481652b78a4e1d1a959c5690a414a9e6f188aaa543381c78c529783f61c7c2d3859f02da33e26c7cd8f0de1491e07f811ca3e70de418a84a7094645cc534929ca1bb142c39050d78f561c8a77ac7c921ae39323a6c03b00721d3274dc3d91d351e062c085f50f012e8623d8d5101652d6e1568ba08a87176447f86511bee0ecc881888e87b712043e487208743150c11883a1151e2ba45ad8ef513ce288c52b832718023ac46608ceb0402141c0b8890d12da22cc45b87ff1e320f6a5adcae90c122d6c77aca1115ed2d6e34489e71446295c6008eb1198233ac152863b0a0e05c402d8ccf132a1cbc5ad8ef50d262b7c4e5c5e90ada47ca397c52f21590e862a182310ff20e8439788b3142228ec4e58a9512ef30047588cc119d61a648488b79054a141c0b890308e5f3bfc5088b790d3230d43fc9083116643740cd8533045600e40408da712ee2dec20491430e5e21628a1c53308c6127a86eca63202f0c541bc8f888e5f0c441d48a4908c22d521d0ca1104622a343fc85431dfe182439783270741401e8938d04990b23ec490c1cd19090e865618aef143e294c4f187f91dfe22cc34c87fd18fe2de429985bf03363c6c6d3885916f6401c49083a113da09fa803c009093d3c361f388ac9b3f23bc4564d9d8ada301e2f486ea8a8728442a14bad8d3214cc6828b7719e62de40cd82d1206202045838d9e8a8708c42a18a2f14c62bdc5778a95127a2aa445990830456301c34c454384622eb42a1497d92fa120a397c8b30e5e1d1a5d6ceff175a164477f86090ff236747588c01186a33046758b5b0a0e0a940b880b912f626044c6805b00ea42b2397c49d0d121cba6cec7f914a6287c5468aa111661a643fe8c0796f214cc0cd82d312e9150e77f8543175b2a3c5518d9d15d1150e5d688830ff23bfc2a187b51d6230046608ceb0f46486c92583a70b2a3baa2a1caa10a862acc47d856d0bd21a7480b86ea975b3bfc3fc8bad176a150c6008ceb0f6a492c1e587a3063a102c78645438ff2278c5468add23b222cc34987fd0a862de25d6c5870bd21a749604a6184063002397c5e323f5150e445888f19821eec5298a61154108c61188bad0f062bfc43d88830a862c1442f885b0e660de43979007159a301c8428ae6a19f17842da4c0786f217a4896869d180e47ec85381110946010a5d6c78b1759401e87c8f26975b08c443d88830f06491c42f8bac9fa709345704bad86f23cc43958f330806066c1b1822725661014803892921ba2bda39ad17306c91cbe03691428d6f1fe455a42318e5e1cd4118872f175a23cc35b878b24b1387607690ca84631cbc1188735862a0de41fb834d0e6a086c59388aa84631e2c3c186b70e5e08c43d58bd90ce22eb44798f330d123cc45da8ab50e024a5a118cbad11e61cac79984030d1208c445583fb07f2110c8678bb514d223044ce831f1c3908c679986890e56066c798863b164e19ac14b92af24d22ed44e98a0f14862ad454c8a8515621c048438fd31fae4acc3a38c7f0ffa2924118857508b210aa94bc587251318bc93fc4db0f411cbe39786b70f062c1455e8aff15f218d42a187e7062a0de40cc8cc9079618ec1a787010f421e8c26d83a7254215c477552758cb61964667524f8bfa2c32397c78b0e5e493a935c105007d43763d783ad1f16223444588250a6e0f5428186c321ba265c4cc8923136e2cb2397c3790e5d2c362c08b0c8983175426085ce967f42c459f8b68a49f1adc3c1878b248f4abc928924714aa2ed455185e90d3a3f848fd5247a55e1ebc79889d314862ad45428a990e022094459924f0336066466487fd0a062982921c0890116) (ReplayFast.packedGroup 6 0x2ca417e87ad15ea1be43918af50fde0afa165c6f916ce0d2c3904057874208c4304897d0f56015c5118af31dfe3cc43908825104e270462188b50a0214ac7ad90ad12c6170a02bc23107421e5405f8cb51f9225f42ac87ab10f6182479889b30a4e13245d68f310df2092c58f805700aa209416586c317d9132679889b310f62d4463c85811d26132449585b68a4f0e8411880bf196a3f243ca897d0ab23cc44d987ab04961afc02b8c34897b1a7425e40578b7e015c5b38827104a309460f81fd058a149c2ab8997126208ba61ac87b16a223cc2fa900b0f02017436249b38df221ec4d94b1f8fde16fc61a8b671c9a3e2c413869b183e07f410282c5163d16fe3f78c3516ce39347c58825184a081428085271ec915663d5824b0c1218ec3358b270cca0a5c77f82cb0ab22a8a165cf310b7e2d441658ac114e2284c52389d71c1e0dcc5568ce119962e94510869b19ae2cb22dfcf31154a28fc54f92391536370467989c1104e30947998b79210e42b47ad89630b7d25f67e48cb5017e21ec11883a10c1202cc77f8f3112fa386451189e715e62a8c3d68ce1104a1c8c4598cf70a0214a40fe857113822164856845b061a3ba270ccf3110f626cc63c8f310f5a270441284db0a9e14849034c799e4e2d425d6c58119ed2d467988bad158d26ce55287ad0e4607dc67b886110ca16342c78b5d183e26cc13e8b5092fb0e8479882311dfe3f2465a80bf0f2a18ec335866f164e19944be90a915e525f6798824b18f249cc70c82cb1582284c5238aad0f5a0c246708eeb174a2094665845d144214044be4e19947e282c612925b183d31e6798910d1c32383c5d682cb986a3e2c3a68c25183e4b6c53a85d90f5a33845ae8bed16f23f5c63c847f05963a225d6ca5b13d6289c53d8373175a22ca96dc37301b634fc0a08f1b188626148a152818bbe17745604e199c322a922acca7906e6279c5118a570c7619ac5938665158a0a5c56f855901b634fc0a085a71e363df42408913199e011c0dd8122a4b7496c459527394b627ac5138aa514f62b845638ab706e6177406d830910b23e1419c85750aee07f410283cf120e0d2c48d864f0b4d496e2998a9f15321a4c7b681dda5b6077291cca9f0bbe29b28d9ca9906e629ba7e4c3a11f923cca8c8cb27113a0bf4226518f88061caa854c58710f642a467bc9c11886136c67b50a98cde2c9c5948e1985fa349415fc1f71c320afa7cac8570b41343e2c08f96996b02fc43d823107421e541fb80c52152237e4558e01071a32d4623834d06aa0c6c46f831901f248e47934cb58f563bfc6d740c587ee343c43d919111563804024838d0b0e17c48c780c51f2a0d3446f92731aaa32d423884d0818b161c10a820b00de146428e851309a218dc25180c5192546463378b272277085490250a9871a0fdc3358b270ce2085492d4d0f91e6343a813d02713813fb610a8cac99fb0c1426845438b0e0c547b08eaf1e7e1abc3598060817f08c41d08795017e299c4fb8af915e22bfc58286f90f7e150c5738fed15561c8c1028cfd13c3223419689e09fdb2b9c57f8af1160a1efc57c86f913ee299c1c6909f237e07dc6238cfd157a381c1d68d63111a19541e5891b069a25fc89d8457090525de31d8d628e63434c87c45438d7e0e8405f8aff04622bc458287bf15f21be44fb8a670c1233f45f98731017e2c141188af115f20e8457f8bf319fa1afc3df86f9146627dc5338609064e223444582a502e2141c2a18f6e8e632aac102888d11160f64196850721423dba2a1c88d11160a9432d909d25d2333a05fc2310a860e845758ae90fde02fc3ca88b3116a1a2420187310bc625da398caef15ba2b0c75488fe8a870e8405f823124421e5439885429a3b2b942ef8a7e8ab32b7c2ef8a788a87150c2ac8c4321521be43f7901d15ca29fc55486910d260dcc2ef9083184a298c517824b116a0b448c88da7122a2dec023849f2286047c22c885906621c92398c23107421e5491080bf0ab217c47e487311fda043435786b302c23342398d01d2501156639885591e651cc62c385f100923fb40868d41034a1abc2e88161002a128c00b80428a87161c1c687310a8634748d99297987a2bda8d9c5e30f7e358c31d85b70b6a223407a849309120f2c0379273248934762a18c3d13b9150e52d89eb144e2bf45798ae10df2150c53d85df1dea37dc96b9091187634725d0c3152365150e57986f9144e27ac52d83271dea2e842a19059158d1cc67e485590e6242a657b8adf0f7e1a443498d630d86195432b882d104a223416482a313f91cc61c687ef183e089c18a87308ab3296c4f58a2715fa2bcc5708a7b0df21a4434985df1dea4b5c8488923132e333c2ac8657215147ee80e8ae0a367416488791b323e902fe1d082310f2a02fc2f4869d15d22bac3f788b5080625de8fd84a3070229a408c92cc817f0e844bb80bf2503310c57950398a9e209205fcaf715e61efc4f38a2314ae222c4468f3102e2209c41288b505463d6c28180be92ef0e844bb9039187a2bf28c8c403044e03fc0684235846a464281cc3a112ee2bf4612849d0d124a020eec8b510b20b440ee9038a50317a48fd497787423ccc1d0901d13d6296c4bb49dd95e62ba457b8ac513ba358a25ec6eb097a47ea8f6ceb3094633528e6c17d02fe0d3a49dc6630ace))) (q (q (ReplayFast.packedGroup 6 0x2c62903c08d24851b162d986c498330c8c60c47fd8e021ff2896c37d22593cd647d8f349947091c651454386fa150a5d0c57f174114963568524a3ef01a48fb472d8e0a1cb2235c86108d547fe3ea925ca37b0c2495241b38d5a06ca68cc7131a3146762bf919c9a271c2c68951a7870246f27b3c5ed1ecd435635391a6a12b147c86a4bd38e1e4252485c3711215269618a8bd2887b10f44d251fd91e24b9a4d9c8e5136508463878210a3f719ac971472f882649ba27dc4fb0e5d32861bc8ca0a3831a9c8e0514986324522520c87d148142b627d90ac805f0af40174c81872e3202116c7f3045a1d228f6c7f11629464628987de96ff2dfc47680bf17292dfe1c28e3916fd389e39d8e2708f1438e10c8cac9f4b084c7d2487791f218141cd887696ff2dfc47c80bf070a438a744ceff10b12dfe7448b7f23b646428eecae515ba2b7c8fd8ae6a3b70e441cc920c8e6f1cdc5615191817e2e9a5bfc385017e2dfa86ec0bd02ee03e25a1c30710ae2d0c1a750c78a3e145c4284fd98f5a2a826eec87b0cde2c9c6f182bb114d13060888fdc88d32c9c338866f071211a459482fd2322115420a81ce817f02fc2608ddc91d723ac7ec44c190f61302860cbb5156913062c384c10bde33dc2e684710a8213bc035866f1d662f026eec0bf0f0e377285dcbb5153137766ee887f1c3202fa6eec0bf0f2602fc7f38ddca1674abc57f50a995fa1fbc5824eb995d61fbc5784ddd9d7237749064ea58e1e3a92853c089011a022c2ac4be387222f8a67ec043011a33f2813c5810cc217dc2da500b802e48aa7e4cb6f1ef3089c4944f658632429a774c2cf14693ae62c380bf0bde1734260811323e537be6f78abc9d1321fc70c46b5802a1ad270cc8e11a1137be9658ab69bbb1e3405f4d2b8c0a34aa6e0c1e50081368e18a9173253934f65b18aaa99ab47bc5784ccb85660ae4228424f8b0219ac69e40bf817e093c57d8cd516021ebc57a805710fe161c2608ccb19ef18bc860863899ab321c02b41dd81ba0772108c7d904221d02658c21b0e81323e10c926c874319ac46f424f8b0e093c02b8c8f11b60e82647c24f00ae323c46d8d3c991f093c02b887f191e22744654c8f849e015c46d8c8e98f3141c86e4b5195421be4551424f80ae093c460c87f09711cce2a4854508f20232292c8e71b75093e63c80bf16a2370466c8cd50fca1494399805710fe161c26080ff1b462304433830719622bdc5728acb152a17645f09241021a2aa48bf8a7f1a92036c1274cb18b0e32c431d89f123fe18bc3d78cca996332c467b888b0f561d04920821c9b47030c6d186390a2218ca63ccb51017e370440c808f0a4a1ccc02b887f18f2237a6e0cb5100ae343e43f8549218d33de44587ab0e82084c5c84cd58f161492665c4db196b1c0475c4cb191161eac3a0821b17210e8643f83a1119d12f646782e90979273620b88d08a4b14944e6805687430ba443f8587074213045ac90c71cc9149602b88e70a4927660898e648a4b276405f87950496182477f921919622bf457b8aef15762b2c3f3852b23a633cc3d087a3104a209c29290ad0502149e29382f2996302fc4ec805710fe2d443f285872432222c31d89f1204e47625a8c05710fe2cea4ecc0bf0b02276402b887f16a22bf457b8aef0fce409c63cc6690cda16042f18c7896a302fc90c8eff0b02015c43f8b510fca4a2490c8e5298f321fc26091ed24f92d4602b887f16a2106c4694b5193b2015c43f8b510b0221fc33686690ab230d620c88d2975b0bf42254b51a46a237a4ecc0bf0f2a015c20b809110fe0e0446981190a8a48b431c922f02f6276259dc41711a52c7e8ed8afc93b3377494649b3901e106446849978b1e2cea4bec5110c7124c680083d12175003e18a800e91bf32c490790ca817f015c47280be904323944e6475586e22fd235ac017003226aa05fc6b1017d189e6608eb119d61ed4600802b0a0e0f2c0b882a50782333c13e898d0f4642cc3d345bf8c4e1d5205fc87f0b0e02fc26086b5106a203c93d455982ae006466a44bd885233421d0c6b1035a1302118c1cb0de103de1cb8452818b01a48fe40bf90fe1ac446540578742015c57f823115e22be405f887b0f2a092c25e8ae70ab22b342c0866b018a16fc700882119c211ec2dd892b01ee37bc31b801d13b120862c085fd1a1e16d428e86c50fbe0c7420590808b7f015c0628aab017e08c41d0879504962be425e8ae70ab22b343358581160621ec05988ab23ba4b8c2dd83cb0bfa032c90f924c818b02fc02b823107421e541258af9097a2b9c2ac8acd0cd62bc443d83f7018a237a2accaff0fce2bc43d68b03146627dc53385d91a4a14ac9128827125211fc15082f303a625744af8b25128e3de47eb82068a571fcc84182c5104d0ede3e08ccf02820cec7be871f0b450afe3f98821076e2c520eec0d50695015e11883a10f2a092c02b8a53143e2bac57487ef057e2b7477f869912522fb45bc90870d260b440ee44c9879a0a846a542bf95d22bac3f78a1f14a6182435f88b30d3224a45bc853303360b4413f4057817e21ec11883a10f2a015c57a8afb057e132457a87ef114622d420183812321149e4b78960897b02fc47986650bd212f215fc3a100ae2bec57a80bf10f608c43ca82bf09932fb43f786890b0e409a15fc66f164e) (ReplayFast.packedGroup 6 0x4b3440c89971f751cc624b887f0ee244122dfc5810c6623d40a689d48a8721fc212815320c904b6993866b0fb643e4358858110fe04b424485ad0166150c18e842110ce233c38a81ef05164c5a2a1c58110fe4ba489f8d1b102218e46a28542825b04b418e84210bc616fa096d3270d6238642c0887f0bfa16e40968731167620642a4853f0f291cc6358887f08462cec18e82e7257504b62fe866921f2160443f913f10220c14398842502a618e46b284711d42049c88881c3025a0aac2254731a5d22d7c00b873109a14c9e2c0887f0d6218cc0a6862f11ea275468d913ea64b1c2c5cc5315a62a2ad2987c771261d4c8e0dc8f98a64348643d0531f9ac62cd298ec5070a021b3298dc6fb15dd1e5626784d100921e5298cc7951f25432e5528199155127562c085b513aa432a948c2df1bd943362c086331256432a733c9231ccd2c8694883b484eb21fc2c0866b0c5e2f040a68b21227e108413a8d1b125643326b8cd71214d34a62a78d2896430ef459088aaa62f0c746f680a4a62b2a8c1e88af6a627113c94c8452a6232bbc55490a515294c3e38592e31ada1cec94e88dca61b1c443898088a6171064838530995fa270457751dfa3be2ac2918c7ad1049452e076905ca20b1604385909b0e761304433909522960c9497a4d4f8386353a4becaed0f6a2c022a1c58112fa4414244803d0086150a882c5810b6a19a467e8305094a133a277ccf709de35940358eb2a0d308f43b4505d862e495c1f482ad078d16fe2c091fb0b6a465c2df9104852b0a549184dbd863e2d22586cdbd20b91cc600a801900790e562ff858120d203cc1ca87310bfe0e5458680b310e5386643f86b11c314c1e971847125dd45468a88a34a5d3108c838412b8e16218425585ef25d21744439812b00954c160478089064a49da981cca9002d228e20588a2a603151c2a58762a4ef49dc1e452ff85ba0b643b252fd85be0b8c3b252fb8ef600c2054c03111f202a27e0cfc115e125f6441815512fa23d250ac28b078d25f64be8a14a5f34bbc0308b590ec94bde174881a972b1dd447b8b94a5eb01040218766a5e7006400b803ea5e31d9c3b182e71035461e8c380848f3f1e7c57352ef8ece31843b152ed811e206a971c5450a821d8a966c545213618e40aa8e990e6500c67f38030a4fb21ac53f51db95e645c638087a29f771c34387808a9d331c34387808c9d1b0aec1114d4395662ad455e8ab7203a2aea5bfc17d08a92376260873b0a2601ba435ca7914f6407453b44c18e7e0aec39d40318b0e00c4358887f16fe17bc93e85cf094e128c74688d511ba356c2608e650846387c8828c61007e0c8c84d8d430bde4b8c61c8ebf009621ac7dd44c38822233a260cfc30add11a602f9170806311a45bf86b30d5e161c2f78d4d1ffe4b2c01887db23b62f0c43980b309861304209804b176e4b3425184d11aaa0c1428b847900d6216c74c52cb8bde355a796caa315562aa47968aa0a4e70bec20992ca9a3f278c50f8a53165d00fe021803f0ba91e3e1cc88f70f1e21ba234c40b08d2228c18e83851e7e49cc1138a6917ca220c2c38d9b024a07bc12482d905be0f041e483cb1bce114c47b91dd17924792451c8ed114511a61c28be50226102c5349273063a3cfc44185871a3e34dc08c805f253613b425686390c5e053423486870a2e147c2a6881511ee0c0c3c78850a5c704341c592e31e7d482617c823b04f1426e387909a85c30b841e351b7911e22343da91d89a3f0e2469b91b7071234dc68f4c538fba1cea2a1c4d709aa145418244c38bde161c086838b18a6150c26185d08a87150c086838b09824822975c5ef1871359631c8d650c65347e35786b30b8a017c68f52e989aa11bc66151b78d5e1acc00b91b69a6f0c7420e8d36a5cf085c39e4c71821a31c2971c06106cd4b6e01f804106cd4b2e229844d257f05fc0e752a5a2861d42741ce8316b522ee20188ba9147228c02e47378e6e2b125e3c8dd178d4a7603580690fc14a36034821b13f14a263e78e0aa4f71d04059873c9bbf017c7328ddea4ef41941475273863a0d8a0ffc911199e01140ff825c9dcf10944674d3583761b4268fc31d1a3d181e69a8ee6873b181c1ce47378e6e2b32937c78d178d497642c8d2f1685496e10c8c3ea49b270467984e4a32b0e1c8ca4e1194aa0e6470852498f3a46aa639c56d18e5490e4768f7aa4830e6c3038874a47b3f5c16552378a320c1291ac87b143148be17e8217190130be2b48c2ea45b037432985a0a45703742d051eb8f8608145b349e18052278248cc80112313e761d68f9c9c43044c71044698cca11a20aec01b02b9130600d84c0a36f1acc91e48c9884e232264dc6bf00f10abe0d882ae9147228c64d50d187ea43428a5c88323d544164418996a15f204c8a55015864242ba4d2c3eb1349329647791b7179e405250cc8f31432329459443b39e0e0eca1dbc7c3076d299671f8a649f733e2c7dc4e278e1a389a234c8ed08d133f601e8cfc82bb44140ae42d3915e0b4a260c32109811b8637186e09b470de46d1440d881a49da136c31704d9112622492bea43f15fc91b51338afe4922018c0190061232640988c89ac3220489947539cca1d4a157c08f055d228e4518d60a1a301a48685061862e418252ec32714b908b6382822c8b7f18942df4b19a45a)) (q (ReplayFast.packedGroup 6 0x1ed456c4c99a5fe32625c0c775170144561f583bea20b1a9c37550fd960a42a445950e584762dc27bbc63b1eed28561918a14a14f49140374c4d8f823132832c21b00dd415e11f8b7c9c171f348044d358c8634d2437cd7f15b22b9431e8aca87df21f445388a507de2f3a393c30b0e4d1df63be886e844709e413b82fd044531a63858c1b0c2e10545ac4c67894a122c269423580de2f6470540e58be204341cb8049026a0fa407281c318ce31a411a85d3094605d2634cc67021a31a2633d057021a01241cb813501e6032c63390651db2151c29e878b0f221dfc3c9805709a211ec35c92210e6e47742ec85a30ae62b6c56c8ad315a2407456a506580920e5c08683e9038608d48729064846b082c11a8016a0cb01241cb810d026a010607280411d5d415e0248397021a04d407280f3214e415c4dc83e90386419425090e582c20062832c049072e043409a80e501e6429c82b89b907ee319c832913b00dd419624384d509a21e442ad8d55246e145c83250b78a3e1a02853c39701de41a60e48e5a80af04b402b50659156216c42e8478a0bb159c2688b3d0dd9415e105831907ee475a815cbad00dd402e254855b09a53eee049808f05ee09e4030844a9f4f12948da40cd86e60c34066833a9f3b30040fe8b770df633046758c79065a0f6442c891b0af23dba6d8c70b1b613dfe29f854b0de53d462b98ada9d9704b45574ea5955e42c454e4e99957229645534e8f91de3cda730c70b10cd2e163008b849c630adc15e84509183006480546a192b60a1a096c12d0d42230270fc7bb0f7a246a70cc7c5216d343e73082e9119530d640988ca9633127473740f7838603da43fc80f1d0104b670c812c8e53089c5f046b1a2d246220d4c7d1109504b609686b10352343c20b8e1e8c4f2b2c5638d63158504b60968b190352161c358887f0c12108489f8f71101a15142a4853f0c5e18e4394814d021a1a1c28d8c350c4d346e5658cc9158d189e89f87e5063a108431393191a36089c5b84e278e161db43b14c358b0e21fc89f831d0a8a30d270ec47b0b4d108e9408a710bb229d20d4c6b10846161c6b8887f0352233c70f8d650d62108c2c38d710352387c43f918b22d2309c09783a49af72adc5598abb253e358a0d4c58710fe06b40d487950e5135c600a92f29acb239440c4d5b828a07541da4d45875a49d47ce4d1b9dfe1d244ea4cf7a432222a66cc4292332005496d4c638e2628d261ac8670c72055474c439384320e4c1a64731847e3c3a277caad0bb22ac2211c6b110fe1cc421144718e1640aa211c6b10126108c43f8b190b0e023c9858c35017e1f9466c8c6105ba468c80a8ecb09b635b427784711dfe4c82277c09310fe13bc120808a88e3161c096887f1ab611c4269804b070218ac713442390fe108c358808f0126387c4678c6105c64c5a605c19915c1275656f89d515e52d7e4fc821700dd189e18e862696331ac464344718b1a11c47654a41889a114c8889129057a05fc20049d5a10a2bda313ca4724022b2c3138ac2932f1dfc83448f595ba2a7c6ff8a8a90431bbc228412d8d62208409648e98ac6212a46fc23f21f91e563ca86388f030a3c0524731901e30d2303c247018115664038c0a8a870b7c1e04241884e090418f836a88ef0e1c024920887430be47184275805e43920abcaef18462bda0a8c78b223104b62c0887f025a198435085f50c5e05446b68561241505463c0812d82a204b4358858110fe09d424b854310fe160459d83151a36219c317866d02ad09d60a8812d0d62160443f80c504ea0e8459d831510ce055c79386071f8619a4765847711d1055e43f8b3b0b024c2c40887110eba3594277836b0352055a1d0c58110fe0e8405f80c50b0221fc752855921f219a410d84c10e861c340178d708ab3160443f86330a1e237a1d0d30f0ee21c2c7528d991d1e4bd213ac151025a1ac42c0887f0cd62f041d0850f10fe16043358e1d07424c3418a8d6882a309d424b812d0d62160443f81510a872cec3038fc31a363b2a0a8c5430cda09d42498489025a1ac42c0887f26162cec40885591aca13bc92f81511c06429a2a1c2750d62160443f862f1a362cea13ac6b110fe150c13a866921f204b42df80bf09821c3c2c0870d10c62cec4748cf7082e0dac5ab8d7a8c57085c13945bf8ee21c2c26045438a8604b4358858110fe16fc05f87311aaa18ac3ca85e3099d1e562a084711ac91cc62df887f0c0e21fc2c0812d0d6216fc7658fc3167516fe358887f0b0216fc31c84db0a8619ac31d8b3b0fca486444593088b7f21fc358930b0b7e054400a8811167516fe2a1862b0d6204b42c0887f1d964c344338d99223d150e358887f04e9143e7e181a911a50fa61cb8c6284eb16047a890cc825b1ac40968275092e03141f4873088e7084c7bf43e98cd62f64520427590fe04b435882750912124c1f490f90b5a16cc82e925702aa083c0ba43e989263e9c18b858110fe47e4239850e84eb04b443f8f2721f219a41f4827502aa452a1f4c31707d211ce145905684eb21fc09683171e4e43e41f485bf0a8618ec70c82750d622ccc927879516320234239913f0a7e3fb498c47958032334435a8d63004116fe211911484eb1ac4096924f04e904b6358887f025a125c2df866b0e631cc424b858110fe2cec18e842110ce) (ReplayFast.packedGroup 6 0x1aa400a808518c20ba41b5449b8bb616242c58089048a176c2e485d70956108c43085890b160224661877722a61dfc02588650ed645dc6d183790ac20d8c268849b167a494c82e518794f61774563517781224bb28a9c4ab0bb621842c4858b0112108c3539275048a462c3b5511f8ee2345a661ccc30ece08e402549a98a321f7a2edc4230956175c2e885cd035e1a94353911f002a454c18a902d13521ddc97b83792591108e21185daa23f175c25592b0a18b1c2c3b8902ca14f0aec10f502da6024bba6f5c8651bd540064458b049af32bc456e868d15a135c671f89e284d709ac22a4cfd80de1a0417e92ce90371d946fc881a8b1f163c2c68088811b06c46bc408b871a023411e851d0a26147c6b8808b07ee33f41a64ea795a239966928ad48117023411e851d0a3e35c46d5838d011608e410587db1bbf1de418182729ae303b42c285ba8117023411e851d0a26022a687d17322c933f6105808b81121c442c18d9881130224045423d871a3b4489490a6811b218c18c831b0efe4bd4244877f06360c6443192f510ca08f4046877f1b561f6c181831b0632218c97a8865071a44a42528d990ec64c1c4178cfc811b1dfc18d831910c64bd442f8865071a2d1c2448dab1a1e1f7c15d808c9a1f2194431823d8a263662046c7df05fa09cc11e84a51b321d8c971881b025a13c2045c08d0116005267ec45503462902207d111081e1142668c1cd19a10ede0b883b699a3180c1f44cb99592191c56b480b9016202400a4c5b91e62ca42274be989523b0a5e2c8b3160524962278453124a4a625acc8e71d4d281635c86bb0956265c00a4a0185560b0a4ffc37d1e7d26e642e85b50b6e124c07a806e936317d458549ab91c61a9c468499d8c06012496848df803a465a214c4270852237c00a49938e622f4c11f861716b206b41b384b1223d0b5645982d5116d26261cb8be892f31e2c61943ef90fa0fbc5ec867b07e222a235ac51b18b51566214801486d30e445d442518a3a16d204bc1e71c69017e3df8e3280871a9c687401987fa229a00bc7ad1585005602f86b5025e025c00c8015002e010c3858771230d017e1289177002e005400c805f004200f48168e651bfe33f202fc25122ee005c00c8015008604bc04b805f0ab109461288cd1115e00f4816836914c21ad409780970e16005c00c80150086461c3b6925492731ef41eb888c926319643a9c7bb11150da61b488b7025e025c45a87e50d121d4a1b4c0152002005c00c836891830cec19b816d05524312128c931007a40b45e280150032005c4dc9001116a22cc1698689133a21f41f388c10d6a28644ff868d04a2264a460c03d205a005400c80171372400437d90a51bfe1eac8da88c09263005400c8017025e025c021805f0fca1fa43b48777118109462c38d70825f006400a8017025e24c44ce412f978a00f481680150032005c4dc9001025e45dc16982509263399402f814286d3100c9034251825e2de48bb41759876200c299874e8287102c65c412f9cca04b47818019002e00540978573140a010c5b9412f8032005c00a812f13561be40a1900104a221620a1c019002e00544dc412f802e006400a8143140204bc5028879025a3c0c7328019002e017c00a89b914320da480089ff07063e044d84143802e006400a812f140a04b478186472382005c00c8015025e28140968f0302ea43b4875816d0c8e222c1548979131215cc2cf8509199e24e448d897f0e2e0e7c0a1845b090904be0978cd11bbe39945dd8930a383006400a8017133a39946c38cfd984e4002498c12d1e0639944ff8b9f184e24c2097c019002e005467e403f8ee648ea01ec03d13fe04bc8bb8019002e005494d8403007d28f623e8a3d0da104be732805f025d21c643c8b46807b005c00c8015008600f4732805f0bd2174c438868923822df404b92d1187a0082968c56d0f22135a91dc70b0ecd357e18187911c192f162f78bc499270e141b4c41706d12f169618019002a005c0218e650ba61a246a68021188645da234c5fb247d05d6234838502e911a600c85d7002a005c649886508d105d62eb8019002e00546af8bc5004248ec0ba857f0d1228142ec89ff1886470295dc5671d4548ee2eb801724752f166af85d7002e006400a92bb178a28142ec89ff02ea1ddc34491c117da025a966c56d09a12f162eb8017003200540218e6517894aee6af85d7002e006400a8043007a135c2b689ff0bb2177c5028d6f136133f67168cfca503217450c4cfd99fa382e705885b168d33f624b8f270bc619f467e403f8032005c00a88b7177e1a244c98587007d49d62f484ab0ba5497e0c38684878b145428d86f0877f0f1442f83bea4af2b343288b04a0bf0c5482f524f8b9606bc977524581b21682905c315072241ec5de8245227547e602584d8a02b215c1b9833897a7185c258823f0ee61c2c6fc8731202a4bd418f8e0317a627628ebc3f70f9a46d647888a6a333152426b5189819603cc2d08acc8ff713843fd87a09f8f160c24885bb005e1d0268ac38d25a1037e525812d14cd00262b990ed1116167c154816d0a12333c486805b125e260400480df065e3f1c8c44009801202bc68a51899fae1c9c59251519102130a8a5cb050d1a2b62767cecf160944ee51a80bb22a11b1642d86c49d7b3af4582511995a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d43ac8aff069a07dc42b88550d1a2efc6db8f33141a18843cc872315d62f644a04a0d880604ec1d58a0d156d377618382ab154a0fdc1a681f710ae215431d8ddd15c24c34614866b23ea0acc10d8ad526822bac46d8aff0e461a343cd4ddd99060fdc1a688f31bba3102986cac7060e0aac5528c830c76032c57d8ae123b7215c593c5d90b410aae1838309156e0f9c2058a0919c604ec9aa88f311b62b8457f91db164e0aac2258f3f1bcd2c9e31d8b2718522b54563868d1161476e1838309156e4d5446d8aff0816338c43e83e711560ac43d5827d060e4c3479891daa6ab102c43e83e700ba4d3c453535387ee1f5c5ec82190396316c9a4845481770c1c1a682bb1c021f7c28c80bb25da03e205dc307003602ec853912f1756020c5794ddd87ee0d3433a8bcf0566085410d820f08aa073437286dd227638a2620c3f71882229c0c28ddd17b20aec28f8b53212a1a02399d35322520fcc1b18c27088a0b6489c918d0d56459408c825f11a20f1442d885d1f86318439980bb06a14d4e1b1844d05b20d3412f914ca6a3214c44585950e414d3e28f844f089a060415b806ea69b21e43ac851f114d4d2e431836703de3f729a4c2db2299447643c80f30eb20e3c88e90d318514d1e0798ca0a4cb03cc932413f827e2cba9a2c77b10ed4be68b784150ece40b41b08d309d2706c497c429f8ef604ae255812b1a2e481c607429992f626044a68923164a016c14c868f0af60a7a40bc58121f216d42db8e930926205a99ecadf0ff22b9a493c863124e4cf29a1c80b0ed1303e6078c10a683115422681a30ddd4cfe11f8768a67b1c443898088a67712c474f4f55884a0052261c3c705c20a3a1f8d10b18521f647aa40c3863a108426188cd0a963f0c40c90e105c602941e483f10186056299cc6a7119543c61e490f1078149f693e8a809f0f1ae47c34ec99d9212cc68c533795ba1eb4570510b90fa442a99ac23916f9231e4639286a6671b947b553318cf22ca2914c2fb24514cbe00a8109082a351a66ccec919b135860d78d60a65b2a242b98a86a65701b4034868123f9428e048808f1039018e851806310fe1562374ca8506122a0a064c0c90111018e031918d0dd14ca637d8aa09b6b23340d88db4a64f106c22841f182f627941e181f1051d431e55e830915553d467a88acc9b0b10fc86346b58d6a2292607c5ef0ef612ac607854b198525be44088e11b09256e297828712b625bc040869709f54c8e2ac88cea643022400a88c509161cca98cc1cd11f61152651c3151d5e04346f48ca2a4e7023c93952898f064a225f5c31506ca2fac98bc1a122a520ee18a841706c64c5c8c688d122ce20346308249038e07942299205183a20ec33986f0a62f1a9c4d952f190fe1aaa64ec2b7179d106617d841908a507160e28a8306e629ac1b68c9d25e22a145da88e5082e3cfc42f887f074a3722978d2f115054c3e2058f3ea5e3102c1b6837325e229aa986d2c906c60914147530b8f6a2a32979c4910e8145de28f802f22ed3276541837314d60db454192f31e7e29a4432831f193a4c262518b30838b2a0c1b98a6b06da071447d88e725e62a5c52a8a8525e30c7479f4105863a112c978806905560efc1e088831bd244dc0828158a5e30c7489c8362838b29ac0e68a8325e24bcc229844f05da4bcc15a82c3161244e49848a97038a2332984d2f315222954542831d07ce4b2454a8a8f0fde3642979c41708162a5c52a8a84a5e329ac0e692951ed604349784f6b9ed62f3a978ca6b039a4a5431d8a83152a4bc4227840b1b0e2a12978ca6b039a46ec97880150aca4a5401792f30806105c2168a9724264bd63f288b4a5e7061c53581cd25e6114a978ca6b252a073420a810925e2113c229818725e70ad489b8400a52b180c94a4f6b87f23daa978c1cd082a316c33c87d3114a217c6f451bb85f646ea355cd090a4a1aaa868c1cd11e20e3c1fb8bb108aa43441808b4d179e4b42976c1cd0c061bd26cfc6751b3d293643c8a4ca5b71b4499186cca5a30fdc967c8f311594ade3b892f0a16f22a485b88a6a36b0ffc8da46ab8d56005274ece1d09a52dfe1fb8b4d0faa20fc5bf8e9ca5631c3c10e4da58e16369218dc3190636022294dc0ef06fa0d3a94cc0e901114636355918ca4ab21e450c5253a0ca0d328c9c44f08aa0b6c161518d8d5a0052192c325011145b61c082f9847e1de4702912f035a32fc8b68713047e1de43b490ff002a0be49049193097e3a344254e73870e46326e0c01f003637043ab873c9bfb128c58847c38036345c7398dfc8e3f481c73043b78bba036c1b987c30e3e168c1a28857076d1c7e06d837302821c7c066833f02e22c8a91dc7f1256e2092903c58b0b1202228e0c38117c92c7658e912ea36b380445351978d7600528bbc3c3210205ec03740eb81d60222671c3e719c5399e3498e66a1fb43f457b4f9f8e16325c39e851d1f3d455689c8452a2a747340e74805900a101445a423191f608c27abc7031ead04be20d8419025d447e2c28583011221840a8c49702a1417624484cea07b1c442588da38b9a1a94661c5d1249e173224dc77109352cf685e9154893702142eb849b1185176e07a86770b6d126e2c285830112084c81e40858956176c2c4858b0112447c2eb84ab0846176c2c5858910ca218424d85d318d6) (q (ReplayFast.packedGroup 6 0x481c046880b0ed201849c185630876212a0d6c7ab1d520e0411f90ff02b21ddc702912f035a005440582db2412265c25f884a8067217c0194d3b91ca34ea9cec315047a1cbc42e885b07022ef408c811302220054256848d17e14e6e35986af00294e664248e77103949be3da8ae884c7105c18a8c2706f24e241b18c3f107615ac12f826310a127a647d880b13d249ba99dc80b26760442937c80b002a0bec4244ddf8416377a920c38724812c4e4308b13240d49060868b1d225e12c407651e58f6a2b728b9c7bd0f6a347a474d21906da49bc8f28315248237a440588e9177a4b241b18015048a49ac3888be891d34864920926f23ca0c546f4880b0f5645cc9c191e5248245cc90c926f062a37a440587ab08761ddc47453979d5e4e560868245240e2fea920d1e5062a49bc1b692190f560c84757852d03ca4904218834ca4833abc190852d03ca4e3c0868315248210b41a65241935e174a8f2d1e524de48649859241208d4e4e3da8ac2a3cb49bc90c8a9523ca2aa4920c371248225f28f2d26f2432479447288fb1d7a2b941908403177e22d456c8ca31279479693791e5271d4e46209841500291cd618a8734a71f45cc19051e5a71e486493787ab27223abc2e982270a964e0c8f25391821a49ba9c7c8d724df49bc9c5930b06ea4e364be8d4d243149be54a8a7f06ea25f41b78aa9243223dc937538b8f6a29da9c4c8fb2252113c22681cb060201ba9c3d18d11a14e163d593838eee158c423538191ca201c4dd4e3587c20c5c4d2837908162f941b1937f077e0b7c0f58e35188d4dfe9bf81a702494dfe95681a701f532f64738cbca6fb12d42da5327838e4c9a874c195187748548c648039876200c874537b997e0d8a9bcc18f037d4dde3b98056a6eb0e0c98c53738d2e2fb29b8c6f910b22fcc196888ca6df073447d89889c971c747254ba997524db62f789738ef625ca5e5c5f717954dae0f2821ca6d312ac2c3869d0b992ea61c28e3917514ac624b9237060a30cc3a1806d25614d9e82f8c8f1f4a4d9638680889e0b17ec9614def91da3c125d4d363156a0e142f78ba910ea37ba9b1c5ef25854d862ff88728d5707f48ba904c8c031804961404390f21aac46c8042a6bf07341c184528d5721e446c86aa80c72364031535d847e05641b54ecb8d221a2c7658abca6b70c6c1a9515ba40e3abc2f6823b1b2937be6f78aba98a30c0c4728417184e4d6462881a122b54d6620b838108994d5e181856d0f22357c42887cd0faa2d345a982310396152c7d9845105d200f29a9cc2d0f9a2ca47d788ad042e2f3a2d5c5ab042603f29a4c6a9021649d2031c87900c54c8632d9244965f3bd48488b2ea61b1a4c5f653058d26063c36852a38ee631a465d4009801243aa94dccc1156548ee1b8890b06760cfc5918855055242928e3c30d01aa0cea8bac85310ae3e1288dc7110e260b3a88ac85d10b643f62f190b8a1e7217442d84ab0bd2368a878c21b092a3ada0a3c10f028e032281eccb50c16222a774c49d0d1236b276bc289077d17b62f68f609d1f235443c88cc818704b40614e218df248ea68dc86905a5336632888928a1f06ac2874c7186363ba23fdc7010ff531ae18f8c70975f053c9824b61a40e4a8a18cc31918d529a618a929a93ff162481e49d58cea3a3a2c2c31722290c8618a89fe82b32ebc07640fd8b060562076c31f01f9022607680888297052c0444147828e02220a7c14f01110446088808881c7038c04440e781ce02220aac1550111031e063808882b3161404440bd817a022207ec3210111007600e80fc81f700740ac401b803603ea092c01b02b103e646b8f65062a162c07c86a70d761ae40308cd906ca29a402585c50b960224092848b09aa134423c87831aa903e65b08ed7062a0d94089858b14d204946df8879002a446c46b8f650112089c09684a31c42122c2f4847910de13c4035928901f20d3c1e58d1b13aa223c4948afc99b30c5410c823b187e33641b24b6191ae3d9418a858b0122024c253846b22ea4c845b08219049132565388a7321da29fa52cca890c8e2a1a2e9c4a70be2174a2c5c86518b2481c2c5886510ba04b40898a5908423afc0f590f303d9296652c92070afe04347b28571192a29bc54c8aad0bba036c2d0857f155a04b4557885d0c8e18f455d8a1915613256089810d0b9215fc432885d0ae2105c46983630fca45141138c9517c22a8a64acc9506123bac56290bf190e4c5264aca6d14f2315e1848eea94b31704903857f021a3d9462b85c9022616242c5886510ba29f45648aa7192a2ae406d8c87082e2c0408c8a5906de2a4a64ac12d08423254878420d841a1e2c1394ddd8ac2129c2674c5f81e219dc62f4d8da29643f2641c1131a8d31ae10981f49783471c5624a0d88aa4d24227458da4ae2b9a192c65119890aae7d29299069d05de191832481d307346c640bb8bd231aa010c30705562a9464183f7069a37743ac8aff004223cc85a92d110ba0aec9a980bb0fbe1474867402185562a946ee875915fe0c1c1fb834d03ee320c0658afb10aa2b845068ac723b618f456a887b11561eac3918aeb04262f640bb80e9004216345e08dd90d123cca506c2ab154a0fdc1838c8301ea37741a681f710aa283456a887b11561eac5ec872315d5283657082ab154a0fdc1838ddd1906) (ReplayFast.packedGroup 6 0x2c1431a933aa4bb03f42f190591e4e16e4748804b011201bc251925ca67740042c68af11fe2400424b858ca64b1c2c82b530b81ea2f621a4c5ab092e08442dd8f7701ea2f641a488aca5f71bfc958c30f10b1490e2a987eb24612d064318307168147b671e857110b13b3e767888f160946d69648622a1132a2454e8a5d155d039e07385b89d3b1eec74e4d798572060c03743919fce3ffc844877b00620e4443791dd2432222c6c648eda3ba35e4958868d22964074569439187220fdc476924323da4bec42f91b5216d4bee1fb8fc7069a454c047914ca4174e4490552b195aa1a34570526f8ace125426c525d8a2e13423c3cd4d0f0d48264fa913aa12703cc5c344cd8f562242207c1c7081d0ad643b839b039a114c22791c5056a01bc0c381830dea13348494def91f22ed25cbc3c109ab107c20e8014837b06f426a4787972e2b340088b97159a1e1c6f784d5945a0e441cc804b09a937be57f8b971bde2c143d78ae7159a2bc402f8cc115b618ec2c085fb0b6a11ec7554787972e2b349048787174d48265cb8acd0bfe2bfc6f78b0515ce2bc43ed805f19822b6c31d85810b6a02cc1cd88729bdf37bc56651ed91da0e445f5c3f7039f113422a81a3087a073a5cbcfe717d62e5c5738aff210a2c125f5c59125f63f9c3c38af115fe1eb4573859117262c143c98af115fe1eb43bd8af923da2aac1bf88ed24862faa8f6ca971ace2bc28f2c42922c92e9e1cd9360969f0e145a78ba68487218490387630eca12cc1214a05940a2cca6e5c3911b9542ae388871301112d3e5a7877b1e6141d6614802f056e4d025a7d0ab169e1f9420b8e8e97d70c545f58fc7082a454a2fbc5f720e946663f38af8a32f220493c4b4f969e1dec798936315fd2d3e3c3877b22b63cc43f38af915d204b43008ad300be2d3a8adcaf70fce2bf2855caff0fce1dec57c50a9a1522bda83fc7e913813a0643285b49613043425f8f6302c21a9400a42c3882e0e0c0e6935f089e0ad489c82c316120d8c42f8e809f8f0fdc506834c898722042614b879f8e086c5c385b9069e124418d4fc786a23f1c1aa453b904a20b415082c91655135624b87870bf6136426a853b256141760bb93249f8f218c7e3831a842330a41fe82109eef1c3c9b242118cfe30a45ec821b04220d4c43192f306350846614821b0cfe2f642d9874104224d922a8c68b0c7e15443664f5591020f225fdcbfb0be2042c86285cc981b4634606414b8e7e1d0c42d870f0e1a1f743e883e50296130a75ecd83198e2d82754d0df15f93976635915a9ba3193448d47f38fe647b228ac06f217a1bac28a85b49b6b03ec0bb4d8f818e342a69dc87920fe36d4740801499b73b7c9c34cbd94e6036c55f4c5d954a31744578f2d147e282c4e78bb526d21fd454e4c5d915e17a45da4c3b8e220442606cf55119d2ce6390888b08f63dda4bdc97b017124868cc881c8013191c00446d389464172298c6a5233912fe3548c0c8977221c754808d1a9a25f209ac0e70269058e1c085f1009231ac23b8d41240e070c7b08ed90029023625d88871d7a058c8f28cbd011a3bfc62e87bb0e9a362c3da8a530f7a2fb46828b790d321a4c16890311c0e25d225dc7ab1d52023447284bb0a62454425f816323ca221c09691190c823bfc6c390470da6203469d919d094e23448559393167210cc2b9925c8da73aa44d988e5197a023477f812f002a234446787e510be1d24113918489773aa429889b311ca32f42b1812f002a233c42e8113097514c60b191e5110e04b488c86411d52239465e86890a62153c29e812f04c60bec44783cb0da61142298cea90f564854131c6b9232d058e75487ab04c615b461d87ab1d52023447d856d110e24ec298804b04c61a244348ebd11661f94909884720860bec02b911902c64e4c85e85f50dea4aa40e5801500de151c7514263910e248409691190a624e2c75488fb0f5615b466d83011c0a4e4c32385731a7e098c8234cdb936623ec4658015038e363c993493b91f60c0c66d49219d5223ec4348cbd011a3bfc3d588871d7a2484985874d100615b449d8301208621443f28057116622d43a4911924de08ac72e804d0c9a37444ba493b9d5224842b6808d110e3bfc75e8cbd10064c2c298938b11f621a43d58e052726177449d8e5d24de22cc0b19208a4df21a43d5819b0d2e22d4904d1190fca015c4234e9d8f7a2fb45bc90310d31397665e87bb0ffa45ca49dcea91c0a4e4c443815f00de036487591190bd224ea702d0bd1e6d336e2b68cda92433aa42b6892099bb193472e4cbd811a49ba490cea9060623ec66e45319d5223ec4908ea90f5614c465e918c8a631eac75488fb039a1a2429893930bf2221c75e88b30fca15b437a9043217914c670286891d521eac443869d223215b430190e91d7a058e2b986470f7622cc45b82d5116218640c9853102c645ca702cc851d5132f62b692149197159469d476b871a0c0c20b92f10e5e0c5465e938706c6071c8af476991c622041ab918d119518763528b3282c7193444781630f32187225fc7b515650d8668c811106c21c443b541ad8ef24cfa046cea90eee12ac68b808d02264cea046c7ab1d5202340d687770956345c9038fad00964e2c5c485d50ba24e4c34485d70bd247943288bbd0d9a411c2a780db1d3902363bb84ab1a2e))) (q (q (ReplayFast.packedGroup 6 0x9341848b8f16d20ce472a8f6f0196387c7ac85b71292175c2fc82b5000a00d4501845f04110ad6285824d07a20c2415a86c510b1106685887ab09760f44447863b073204b4011830919721e3c1b688e3082e4bc442d885f06c61c2436f8af50832178425f915e8f1f0ce406590728e13201c3b68cda856b1c243de82b48efb11348e28a408dbf41dc07e43c591c6203c8c685ad101a005439e83c50e81169651589ef162d1066471877d231a485436c86df0dc616dc2d284188efb238c468812f119615941808439217a1bc22d6c85b119d0f1647181c7078a04b441c8837264e1bc437985ad24bd1dd63c2900e8d973bac57a413f804627bc515824d23563114141813d027d188e3c290128bd70e0c20b89b31a12234442f880d0c450e6670b812d00460f4444383092162223c3d5863b10de3a2c76e85eb0d961ebc56a877516d207dc1cc4775825a0c9c1b88373038a29cc3c28303082e403c73b80f7101e3c0a365c12d00460f444478edd1c2e3a2c443886f0c762e7c365836d06e629d420b898e8d970f445cf89df1436223c32690b10a1609341848b69054e246c36288590dee2cfa15acf590f3a0ad2362c6110af207548de45eb87a217ac5cf88e5181517ae09683d111ca0e6e0cc8ad487333ebc5698eeb0ae22e6a15acedb076900b6153916b0d95008e016812d00461e1a054d3011d2500b61e88023005a02a430088871b0e17ec43740a9910e17ac767402d80464b0c3c34023805a0044011402d805a1e3c03c402d87a2488c0de802387a200b401180a91d2e302c5ef8adc81531c5c01683d1236d008e016802307a22b040548717236d02a61e890b10f5600c4561876f0e161cf40fb8d4b06da349c47b8bc8805b02a4011c6c500460f4447c82b5268a00b41b683990eea2e141cd477587a20c2419c8b69064e2fd467f921a805b008c15a88f907a2349c1cd8cd3005a0f44563864719e10e6e8768ac2856b23e415a839b10ee349c3ba8ad119a62b5215acabf07a20c245398cbd1e3a0ce4544836d0ef9008e1e8830900460ad455f8ad10d8a23e452c8a731e3a3a145444a5991f234aa362c88710de361a15ac02307a20c9c1cf903f15862f7c4578887111e49a4847886e80470f440118ac521da2b4a011c3d10612407437c885900462afc56a82b50f1e4cb215ac2031e5e0cf2011c573158e361c47b857307a2221c1848327073e21bc30885ef0762008c201921b14b20ad46a5836f14e109361268a470d8a297c61b88f717ae2da43c78a3b04062e0c5294c379f36296a5ebc8f7186e299c0088bd700f130de61b878f146e0dbc51d4b878f7e20b2362c6c512f312ec85846c590d2093452383d106120e7c5c38a4b01be1604858888f0f5618ec4bc807926ee3ed4065833d03ee49ec3628742970f0f445cf8a4f12f325e41268a470bc215c41e883091dc217842b88339202a0dc451b8b09147525e6858830910b21bdc1268a470f5625e41268a47167f125c59f497986e225e451d460586e20dcc51d8a370606105c9af424d9b0e16443288647149e292c1268a5f0062181406d871b99ea28da302c591006201d4039807100a2013402783d106120ce419e836d170e28dc3028d111a3e080c38d4b8786de1c6e9758a3a849b0c241e88647217e28dc5258651049a293a365c71b205d133624b85f50b7216f4430863b099a1d0222fc36f07a230c466b824b064e3604802894308be01dc01b836f037e048222fc6bf176a2e7c0968a1688bb117422f468b8c9a223a2d9c2fb11f6073498c8453005e45ea2d7d2071f59154e18a8eaf0a5a3cfa29dc5d91fae167c9168b228a0312246c185b8865f1e1c54b8371160509c62d985ad170d015e3b6805683770cbc8ed41b78ef2015a0c8c5530d161b3202acaff12ee2b9c391872103ee064402a854f0aa606dc99f847b03ee2c0c5738a6713ee28cc10181fd152e09c42c8847f03ba16847eb89031ea2244c02381bb150201249b441bb83764e0a138ca97064e057c23d8ae714ce28cc56685010c1215fc2f18f270b7230a433e80cb05fa09c45408fd5037634d41b98b890d1e048c57c80470a563822138c271009212742d7450195b619ac79341b788f618ec3298f271599015657f872108f61c8c0fb80550c7605ac32186530daa2b6c87b8acd0d1247ec99d85e721990156412882d0592015439181f714ce27dc51986d70d9a06ec0db85371502020458a896105e642940fd8aab07ee0e3c1aa80f323123c6c566419195fe1c8c0fb872115ce299c519853b00b213dc28385011f564c7436b882d0a6e0644164808112c20bcc8529205155514ee5818aff0e4211ec39181f712ee2b9c53389f714664d8410181fd040a2a5c29d8ccf1236153c2a98983122a011c9b28acd08fe07747be85a10d96127c6be8af90efe12ac269804915024e0e1b98122a6d317c426884d90956015a9b2c9f714ce246c4bf847b0b22120c22c936901964d9454082710bfa0bf4614857f0b6909c61cb8049190209c43bf822718422be29b2c37326c94da62bf85e30b714d964fb8a33023e048c07f81b91f3214ac5c48af8a6c31c8c0fb8977267f2aac99dc3f724070c54901497795fe2c1499d87bf12ee16348004977960a2bfc99d87bf15ce38cc56d8581160a1efc2f186fb0e4211ec4bb85b491270f6432b8892a677) (ReplayFast.packedGroup 6 0x26c15a80cb04b6449c51b808518aa046a169d2bb24090ad615a89c514c50ad61a983cb19d622340cc8a530f563ebc52d4265813a027c5c341f98bb2177c5238ba1146d05be04e809f1fde07dc484873c82cb3d6c1794145960a24f40ab413f862a4082070cae70bb22b3205bc38d188d02b617e806e80af01bc85e8bfe80470f4418483270046099405681f7005a2c0c02b8a97065e2ed43aa833915e2032c05b8b07099a2b3205bc023064e09940168b0300ae2ed435f83d106120cbc19c80ad152e07e47a48a3300520934858888f0a1624344d182b50cba035419e405781c202dc1258265005a02b4014824d07a20c245738b9f2162223c153850b121a24fc02b813f000e075459040e184ca3e6c0168aff0606008c58188fb01c20db41b98a8126de4e443c880b081c309947cd802d15fe02b40fb83d106120ce4065830312761e446af87ab19022244540863b01b62b3426685f515e216f4954847b1016393457c40d78bea390205bc2651f3600b457f802316060f44184888f1c0e059472a8ae707620dcc201936f1501015e05691ab03aa04fa016c023000a28ac02b80ad07a242c444780b7005a46ac0ea813f04961e74056802921620f44447850b054e0934667826506120c9c15a8859176a3df4362402d815a00a485883d1111e142c153824d00ae001405b890d12d224bc011811506120b4c0168377067221642cb8534816f008c7cd8afb07a2221c1848327073e057c32b81651caa2b8c1d8836d11f607342019312800b015c05681f700460f441848327111e035c00286570c9a059472a816f07620714201830301c22b3c0db8c80800b42c41e8888f0a1602b41538029049a0c24486891b127e252405b80790496001420c813f000e07541d783b5080e051209fc0ad21620a9c1e8888f0a1609340149028800b001481240b7815a00a485883d1111e142c153824d121a24fc66780d700ae0c2419386bf11f607340b7802d08be21640e28989080646ac62281d5016e18447b7814500ee3df206bc0571f36289c52e841915aa3f4c7cd8a5d144e10644438023073e099419390b321620f4444780ad0d7e27c46758ad50f5607dc57593772025015e05680291f36008c12683d10612015c57d8a2714f62974858888f08320dcc85f8e5718620a9c285890d12360d147b7405787a2035c02b8079049604fc3118b9f14361062311c3d1111e01e412590b10a1602b41538029049a0c245398acf06e6395c618890d12360d1649f894919d60d1209fc0d70046015c03c83d1111e42c43d580ad03ee18240db89790e2e1d0c23d813f0c4601e412590b107a2223c28580ad054e00a41268309158229c472f83731862387c4868949127e0d161048e591ab504fe328834514e9015e011888701ae42c41e8888f015a1eac0fb8edd15c6015c74b8ac9202625f206bc0230d9629f406b802307a202b40fb820315da0c2478e8ac906de0ce406584cc81af008c365813f110e0c9c1cf8a9311f60e0406b46cb827e1afc1e88887073e223c0b786cb1caa117a365c8fb064e0db406b81c488bf0c2412680ad00520f4444790b10a1600b442c8571054e1afc19c85971ede106422f8a1282df02b485882a707a2223c2858029049a0c2468d8371188a0ce472a878f0b2e05ba20cc0ad21620a9c1e8888f0a1600a412684191ba1015e02b81b717ce2bb209fc6cb0d7e1c9c0118a2b0a4602b4014824d07a242c4447850b054e1c2456b864d1e3204fa393c523015a00a401190b10e121c9c2c8874d14060ad4539474d815a42c415383d1111e142c0148023049a0c241b98e571ede410420382d31e321014016874d140e1de44fe4727815a42c415383d1111e142c014824d110e0c2464a8373217e395c5098abf1e324102384c05709751b2e2b288fb015a07dc1e890b1111e1eac31d8e77108e0c042a584bb046248743a1433d804e19647fc41338c0604ca058c1cd01624c620b7c6111edd035e18193910efa24ea058c5651cee213c73c802f01ad02b618483d1067a009c6a5824d2162223c285816f01621c9c486893f125e1b2c1b988590f3a0ebc1da8193015a1c240a246cb8612008c05883d121620cf44bc86cb0f5620dc53e80db12822b2241bc11504ca008c58183d1111e42c42858309067a009c0b7824d0e4e2cb44b380b11a960ddc3c7d0b100460c2442c82d324911c9e3de90b081c323ec9af40b192f20c241e8833d111e42c46a58023049a1ef405885970ae205bc31d850b0196009c486892f01c20dcc7da8ac88e1343b407046c58d7e3dba20cc3d1111e1934858850b049a0c24362802d10b10996011826503660e641e88afb11ce04b435387af112218ec65c85e10afe17349be910483670e64473826507a2221c193839f033210641b6837106e62a4453d8417039a4d7c492844f234e0bf40d98401231a00549c386df830e14fc3784419825a09941e8819915aa289c4f58b69056b09341e890b1111e193415a8e1e84cb0e64096824d07a20c24858888f0f5612ec20c8265171e2da419c8e551c3e1b7c3848727142e43b4509472786120ad455f859701aa3fda384c0050e4e0ad42cb8abe8dbf0e6485887ab0976106413286df08bd0996471832706da0dc40e283030f0a232c424880f002a106c132445fa16216443de83d119d6223c31d850b0d7e)) (q (ReplayFast.packedGroup 6 0x28ec2eb832f146e177c2ee8a4f148e15fc25f8531002a4e448ab403d8236296c04e8a63007a236c07b8a6683f3086499d40b181be28ec2eb85df0bb228dc523857f009235040868f611622070c0b085470029027608d835314b500f608d8a5b06da027401e8a3f07ee13341a6403d813a00f40588a4f01be28ec1b98a3703f23c1c2eb810d21de10e41f4409d90c6219442f809d165203b42518ef6813b217c08d8a5b013a027c48488a6899b037c51d807500e601c4028804d009e07dc10c8d251a3d00f6058836d007a28dc1b98beb147d03de3f48f8a807b037c51d836d18d6481c7e580df147602c42668a6706da03dc79f885f007903de06f8a3b021a05849cd8a4b149e100c5df403d821a05846359207089a03dc79f8b57165200f407685471ded133620b8879190e233407b854b18c2468a0fcc689190e299c3468fcd1495046e08d8a3f06e606de51b816f81be28ec3c880df02c628ea08dc0df14760db4058811b02de298c18a8a4f03f221a403a807300e20144026804f099a19043288a4b148e06dc9b38f891a3d1336058904b149d05be1818ca107ee23c48618455082a45e208dc0df01ca28ea058c36d013a027c0588a3706e628fc08d816f1056296a1d8c7d725a105be08d80df147623ec3b5816f14ce298c1d7c8fb060622d42019389089a0f2c44684bb056b1e14616411b81be28ec3f2811b1abe296a0b7c8fb06064cec1fb82151a062f3c0e58b4d25a1046e06f8a3b062a1f9408d87e914cd046e473841721ca4e1a058c0df147607340588a5b1f161f943f48a6711ce105c8d3938681630db408d8a3f10d2037c51d807500e601c4028804d009e0c0c47d936f26321814201840b27220f2c5338a4301620c243c28779036e347c4fe8a4b0df23bec1d88615116d046e06f8e5d147503be07684891d01037e0b78a5f02360dd451b8371147e037c0388073009e01d4026805101de401c4fe411b81be01c4039804f00ea013402880ef13fa1fe408d4257863a441a08dc0df02de297c45a8403013a026412d822704ae291c8d18a370bba027404c816f14be096c113809b0236048406d80ff147e0c541b54257813a026406f825b11661a2445a8403044e22bc125809b1ec615fc51b8257024203fc1b585cf063a0c542f08bb51485095e0388073009e01d4026805101de27f406f88b30d12175c96040df856a298c12b8a5b14ce21c452380df075e293c31e816f14be176404d809f02521b3a1d7c2b514c6095c52d806314cd0dde1bc883b06a317ac8c681cd23750ad6533816f14be0ad451f835106ea235c51b4351856a28fc533809d0132096c1138c8a856b095c52d8a6702de297c04e809906e2008c12d8a43044e108418e836b11ca35848a8425784ae0d4c531425794ce21e404e809f11b620ac3f28ccc82df05bc5318d59169e05bc5318d591f16296a110c68d1e6505be6a68a5b00e201cc0278075009a014407789fd02de08843008256844305bc6a68a5b00e201cc0278075009a014407789fd0442095e533901d1c72294a110ca4f115e037c320816f1a9a296c0388073009e01d402680511c72358c68f416f82de0dfc51f416f8bde353452d816f1716294a0b7c07100e6013c03a804d00a203bc84c89fc81df0ad451f80ef009e01d40288073009a01c4125837714be05bc52d82571a3e298453183af03d2088212bc16f14b60ad41bb8a5f01de218c125876d04ae07a47a5848b01d9095e15a8a3f01de0d4464b8a63091605dc1268a4282df0ad451f825701de218c7a9877102dd0dde15a8a3f04ae03bc43288631ea61dbc60742b5862a03ba12bc0ef04ae03bc15a837714bd0ad61b88257862a28fa077c04f00ea0144039804d00e203bc0fb82b51a3e1bec12b8d2314b5095e12b8a5f01de07dc2668a3f06e23fba29ac5df0bba293c33a8a46899b133453182b504ae297c07781f71fde0dd451b8ca11422434406580f3065e292c5278d77148d1336027805100e201cc03a804d056a347c07781f71801095e07781f71fde1dec12b445f94961a34533425786da0ad407781f70496027404c8257044e117c3898711044231c45b7445f86da0ad41258df91462370c51b836f241628fa15ac0ef09560ad220ccccb04390ad60fb87710e16027404c8767044e095a077c0ef147e0ad45318a6114a603bc51f82b514c60d4c52d870b0eda27e47d78c970f56125c523824d1486223444583cb0c76191c3288a4b149e220c0a6856d04620f0c34f8e92876b202c79c4353813a027c1a942b581de28fc15a8a5f06e20d443b88f5286a30d4452d83af86e2013c03a805100e601340388e951a3e080c7f7435186e23d4c385816e856b0d445318d59056a296a1a8c351172a027404f8a5b169e20a21bbc36f0e350d4603a807300e2014402687ab22e61c2c3b7873c81df03bc52f82b51702296a15ac81f169e3e2a08dc09901360dd409140ef809e0144038807300ea01340778d1f06a2298c15a811b19d60f2c1a680cb0132026c1b6812306fa28da077c35114c60ad4065811b0132026c38583771f3e0db40b78a5b13f2048c0778a3686ef027404f876d14b60d4e3d7882c86a30d4415a80cb0236026404d8123146e0fdc933435186da0fdc1a643458ee21cf219ec38f06a1046e08d8375146e0cbe0fc912d149d046e434809d0132) (ReplayFast.packedGroup 6 0xdd43118a0b07ee0964365c1f72405188e2f58a2b06ea3efa08fc5eb1456047c50583711f7d047e0168037143619d42fc88f3039a1bd496880f321a20e3c86989a8806f00b42f58a2b006e047c503837506e2280c9a38a0a823f00ec5118623023e4904501411f8bd628ac01d8a2306e6282c1fb83de806f287c01b8a0b007200d43658f8d140d00de2f58a2b006a00dc38d8a030bbe3284065811e8e374d1c01647098afe00b2367c713197d00b60168a070d9700ec511860589561dfc1c09057163a345c61d45198076288c30a8d5f0d52202a266c3030ef24d4a032c70b0ef208fc0328c691ce6202a1d2c301179d0a866e0876684b737a4090c80b229d01de385831525124a3475b402d8bd628ac01d8a23005a0dd41b88a03272e282a016c24b142600e401a825903ee01dc5058fbf0242280c3c48a0f074a28cc01d8a23005a295474a8a2e824317ac5158035006e17748114077800a00d401c825903ee096c1508a130bd600ec5118077006e26dc1bc933b145e133450b8ca3010a280c08f812101b2032c1aa83cb2252223c27b8651121a26b2266c3151426339487643a5807217ac5158605140e00d41d28a0b099a284c01d8a230cba286c2ec825903ee14640968a170ae61684065803b14461b1450f865d14360c540968a171aa6271451746c589561c2c79c877110221d9c8b492ee899b17ac51584170999197635384ab163649d48579207022639f21d2c605142600ec5118327074a217443c8761110228bc5078e971636286a311c03b0efe288a30ac4ab0efe2c4c58d46118efe4902302c03b1386288a28cc12d142e00ec511863b0c7a191c50d8a2f0d4e23648918879114a30d460b92c5002a14640d186f08bd717bc01d8973144516f61c185eb082e098c79f885f10fd165e35c89b4807700e401d8da08a7f0e1c63544cd86ea133229ac38d00e61e1410c91290f9e39aa26ec70d1b7d06de6b781b7094603b2266c321140512de80982171851039e430870f0e1a039a22fc7710e1612ac6088767099e325c0f2853f240e330a1efc315047e45941bd9161197e446c1a7438981222e5a1aec791201d0d4e32c8eec81bf001401284dd008d001606f8a3b000a297c1c480df147600145e18a5e84cb481c127c4ab17f509360e580d6840f178c24b911f1d2105be430920703ca1cf207bc56b226903a62b28e790dd502c6339894e815708442dd84990922378c9ad409fa23e230a04ec7910ada374c8c68d5f12760c0c4068015038e4c9c01786f08137220404cc8e30ed20d5c4068c0c80eb447c58540738f1608641a6886318ea0c6a038c93b26ae1f4c5944051a2ee229a027c78b0e79013625b85d4807b07341c086030f1633440248e5b245e0424937806f030606147dd80150ac23b640744005800a293c05880df14760e0404e8a3f007a026404d804d14c609345218be504a64032026c005149e05bc04f8a5a800b037c51d8381013a28fc0268a63009e014442f831d00260012028c0df14760464903836506c60444089823b1b2a00542568e6e809f027451f840b082e0016521800514cd01360388073009e01d402680510156037c51d8381132627f404e8a3f246a2864525887d14861c0418480f7148e048e2b9885881ef38b4055c0ab10ca217c0768123040e293c00984a314ce03dc1ae93910d4a1752103c0ab01da21942518b31146e048c18e8a4301da027451f803d01be28ec04c809b0046298c090824f01fe299c0b09140824703b4432809d0bae37f42eb8a370bba291c24488de8157013c028807100e601d40268d1f01be28ec1c080ab149e048c10380df147643bc1b28363023228dc089823b1b2a17748998a46840f048c027805100e201cc03a804d1a3e02ac527809d147e100c20584172722290c533820713fa2e9452d85650046298c35288fb0bae06543758535146d081e20b8a670806027406f8a3b22da36cc52d4123809e0144038807300ea013468f820714ce02ac527803d01be28ec04c809b01ee048c52b83532301048e04e8a3f0816290c0118a6311e6100c06f8a3b07022e9452d830302461f4c5a68b291cf5048e06f893b147503de027805100e201cc03a804d1a3e037c51d838101ee298c13283df11f6296a07bc09d147e00f409180f714b5048e06f8a3b0702026404d936f218628dc5948123024215ac3e980db01fe393c5239293168d0f7e027805100e201cc03a804d1a3e037c51d826514b60c0c22683cb09762232103c0ab149e037c51d809d147e239c872918d22a2321c521802314c502ae103803d0132026c055835381fe04840868a36815702ac53180df14760e041278c5914cd093e07b816f14b5081e06f8a3b0bb2291c95c81b7821a43bc5b98f630253151c9c8409f8136027c07b86d50252299a0b7c8f1036e027451f803d0132026c04f85df02461b5406d8689148e321c127845e8157037c51d8381013a28fc01e80990136099452d816f146e177c1268a430242102c07f8364813b037c51d80e5013a037c51d803d0132026c51b80ab14a6323c0658122815728dc04e803d0132026c0918121015601c4039804f00ea013402880df147603fc8b089fd064e27ec4df8103175624cc49b8227128e0f7c4b28c21093e002c22c82070e490cbe2538c3f0b9a082c903411b86f61e2c9b3409d81be)))) (q (q (ReplayFast.packedGroup 6 0x19ac43e910d02ba2852434c49701ce40223c6c3711e2d18067898b46870f03c41c3455b90c216da1c3c39720d10a661c3926b06cd09de254856309ad02e63f38cb522e23eac4138299017104d60248387026a005411d827700de124c26c85170b6909e608483e8826b01241c3855b00de02842448277046e49ac09a427784ee0acc13c455b8926156c26c444990e6180456c88d5089118063c68ad51ffe2b443df88730c022b3c5c98873145e2a745f188691ab928be3c68ad51ffe2b449758dff15111e363c68a9d25d62a247ff8ad11ab2298456c478d8f1a2f1c439440fa42615942b5840f002921ce96583851a9a2b643c38fff15a22b542f7901d10e61dec56949d18e1e1c2c51747df94522742224c417190e2e3474782630b8a0b9c64941df862e077a0c0c8db10f222a4453841711b606045e78e310dba321a0c0c8db269e147c43c844915da2f643ec818108a20e0494544498e2e38043ef84491c61049e43c812d024e0f042878db487ff06141ff834e94a71d844a8822e94a3331c2dd4a4f96524b3a525cb2923c129267fa8b3317121ddc404924e948f0cf43ea8d9e94871e0c88a4a4196f61d824c0c05b130128fe07681111fb928f64c685b2858b0b1448e44b78f1612da51dc78b1fd612de1038bd9096d28de2bf8f96946715fc6df4a2f8e1a49ac9a54a2b841649b2513c0890b6d288e0799093229203f2510c57f21f9287e1fb90b4943719f43e984932565285e5a688ad18520c049a04a1392c61da20d4c06903520acc4fc4a118f0a0dec9b34559a0ca4812213c4270ab1283e01785ba941703d47bb8cb100dd281e4308bf701f9280e33e8c2a9403216c80449fd8f06404a480c901114e19f459449fb8a3a1ce490249e18bc22b92001c0030fde14dc4594003988627845d2819b0e9a26543b487ef196a45c4446888b02e20a7427e860b0bd6000c27249e18fde209c1628d04939b2d3c77849c58e1a1c3c02049c38fca1cc479849bf81260e049c88c489373447c7da49ad863a26b400a49b7841602da4dac1710f9d1e5618b840b07c20de49018b6506c60b7c74145e58b024e6c3ca85e4935b107c93b49a98976222a45dc8bb06c9268e47289cc932f1ef43dd85b293271afc6468879178925ee3b7897a8b4b19f46148b290fb2229a29dc76f0b65001600285a4805b00b4002853a931300148e74009805a00140044979800a3a723f9c02d000a1fca14cc02d000a0a624bac005005a48ea4b9c02d000a25d24b4c005005a2cba4adc02d000a256a1dbc02d000a0eda4b3c0051899259601680052479252601692da928300b40028e66927f00b40028b22926700140168f9c91830014460492f800a31f2492c0051a89248e0028e1e923f00b477e491d800a2caa0ffc00503fd246e01691ac9233001401692a083bb001401681dc857f00b400282be8597001401682ca922f001484e490f800a278213fc005005a09fa486c005005a33e2484c02d000a3b6a483c02d1dc51fd6002802d0fe9240e002910291f300b40028ee48af300b42bc434b805a00141a545c3805a170a47bc0052061237e0168f1a91b300b47be48c3800a360243bc02d1f7121c601680051fb520ee002802d1fbd20e60168005144120de016800514a120a6002802d1e311f3e0028f6e8f3b00b47cc43b3805a0eca006c02d00191e3e01689028efb00b4483476f805a2c923b4c02d000a2c523b0c02d000a369a3aac005005a248a3a6c02d000a243a393c02d000a2472040c02d000a0202384c00512191b3e002891e80b7001402d4623800a246a2f5c005165916ce0028cce8a3300145244455800a00b448c4351951e2a3480e8a90862700b4189433da17a17d44dc42d78f22133a02acaf915e21be402a42d39f7a0b3a01bc1cd0be200dc72042238636088a12cc8e51f0e188a01ccd33043d00661fb8fc7232600e442f8018844701041a7419585ae280207bc02d05aa37dc51e409f8ae618f4593403b91ce0d4201cc455056e464a01bc56d032a16cc01ac6a50d520052016c039006a17ac5158037145e00ec511802d14060dd4503877f264a0f7c48b8a1e805b00e45d0802c807300d41b685eb145600ec5118a0b06e20dcc5038a030efe01240ac9325047e32ec3678222806b00d407b8708806b00b401d8a2316661a2407b84ab006e28bc04f8a1b007200d47198a17025a4e6c519888d11660f2c3f28997140e3efc12c86cb1415027e07b809f140e00b401c80351f7e282c12c81f70e1214641698865140603cc19e4709806e28bc2f5808d1455146604f8a071f7e282c01b8a2f005a0b4c5018e53221d0b4e04f8a07006a00e412c81f7005a3efc50585f50076288c08a804b09560b4a04fc02d0bea00dc517803b14461dfc28c8a27013e287c3df8709005a17d401b8a2f0076288c2558b0d1b45027e016803b013e288a38dcfb30de5188e4d98014855712ec719411f86360aaa01bc03701ef00b42bf803b14461c2c3b890fc806f00b450f8037143623cc33a805d141e188c505830901ee289c3d6871a81ef00b401b8a1b0cea23cc39388ad1652047c503803b01ee288a393c7ab006e286c479802d0cea0174507862314160c2450f871b8df600b442c8eab0ae211ec8674623823e281c0168037143619d401d8a2301164b4208fc5eb145600e401a811f1406) (q (ReplayFast.packedGroup 6 0xf0219ac1d314a5063644391188203008c5578e9b0b220cb419a83590cb20634489810108531e24539410193b6112456b8e9b0c4625fc19a832d0202168c22e84848203008c55788371512011c08091c086b33a6c4ed888b0b42169c2cc85750a121e5a11ac023155e164411a88890f1232f47ca833a84c31c143be42358b22223c19f8d7f01963d9c65e41c195f204b456940eb8956031690385d4807f03140a884970ee21c2c2df8c33038242544dc803f059e03ac9ae417d8f860efa075c57f018a070401f80eb20ba05f497b873082fb03142548616807f1dc424b80c50382325c252853904c200fa075c0c50ee21c2c61984970b7e070484a89b902a215fc1ac80eb0e1605f43b88359015215fc85c85fd092e03146d58c330b7e070484a89b91256237411a8631085222120bec0c502b2161406287710e1630cc24b85bf038242544dc81510afe1d6c075c06b253a03ac43d817d1b311d6e3b8870b0afe42e42fe8497018a36ac61985bf038242544dc8fd526b916163858fa0838307041acc70b018a15fc0ac886683831dc43858c33018a1f742bf815110be1d6c0e08359094a03ac0a34359818a1dc424b8c970e1630cc713803f106239c20e0c80b118905f697184f0818b1dc43858c3302fa1f742bf8497063e03140e088070c0e3d2c7138be9002a03d42528146863f0c5418f8f4a818b1dc43858c3302fa1f743e6857f092e16fc4cf886703823d2c07a80c50b7622140bd87c30b0a0d6420f880b08e11f0e97e828e83831dc43858c3302fa1f742bf8497048a32a423890ff002a4e440e0882f106625ac507845082fb1dc4385857f217217f402584970b7e325c6198539146a1f5c5ec8c290b7603ac6bc817d03d235a46de87c3112a4bfc2098450946b294451a45398afe46bc24b87710e1630cc6338d990a7248da528c771092e325c109857f0b7e1c2c6199095253a16ec46e8d99011128d63b8870b0afe42e42fe84970b7e30cc7a59095253a29424cfc7710e164dec24b85bf0ee2325c3858c33047e09149b580fd1bb242e42fe804b133e03d40448fa700dd267e507899e944f1dc438584ab240e044c088848b260e11e250dc38d20bd0546387815093ab03f42da85b7092603ac037497581fa289a4b0d30508fa25ca07bd30501ed23be7bb874090d30c0c2268bb1201e068c40545e590b20c442f247fb8fba139a3e0c1fd017332d43fd84e301710ece6fb86cd1116223c1d985051205139e2fe886888b712b427343579f0e0d5c00a82631dcd075e7b98ac8831b0634325864713ae17aa0c6c9db157e19642f540df88922b5c55f85dd01b6168c23d83730b42196c32c8325064e276c0b485eb1286075c19f87c1111211fc22d8ad111de037c0c648ef910e092c65a8bc10ee21c2c7a584ab1a2d075e2248ad7157e177406d89db0b46075c22e832d0331075e06d85dd0b42196c32c837302d2188c4bf85b3090a0ce461881d70edd12162ee80db06e6168432c85a3065a216472584848f830dcc06d8d49019a0cfc185876f07ae16ca12ec5e90f810096012802904b9227e0e6837d07c2102c22788fb02091f0625587771a2e27fc903889e8ed73e6c3fa8a9c8aa317f451143778406194c8ea859d12e90bce3b583768593217c99c405980b215447d587c10aaa18fc41686cd05921a3c17986018102258227ac56d0bea23bc33a86f513aa47f430081cb1b0601bc27a8a1a919715b42fa9215231a38143798301038e232c00a49918f06125c2fa856d00ea136410b804a80eb1e0c24b85f50ada42f403a91f893032bdc7198ade92df2f64453885b25ce08d24acc53f240d23ae1bc856b0aca4e449c448e1a3fe2f3a464c1cd0cea17e405891fd224a18023a9c6550ea522ee3be899091231c4c388804118c5007600e926a80633f9c0184797930212123cac8c904c50c4e4848312806300c43288fff13511e4e5a788b287a3036c004437f8f2e22ca039c0731b56125489440319ffe35342c888870f2a1e4c3bd91dd00620dfc18a88e1184e322c7bd9208806316443ca877b00622b746bf8d4d110e0f448ee47959a9a2b742c8888726da00c48ee85911afe372c1e8cd4d15c21efc54f889107a22ea4312c96f11c20e148a8825717ca152c67445e590b21e843d1830f09c6137c140853a8aaf23ac05943918efa256214fc561002902ce6a685ef187202cc14f80b326c60e445548fff15de2a5457b92191acd150e16a876887e73ef468540b38bf648fc059439d920e1c921c5c413250e0d82059cf0900224d8c0598d8d15c9065e2ab805b133502ce2fd8c3926c617ec2c080b324a2220c18e8d9b102e0e1405fc25708160f8c0f78543049102ce1ce8fff15fa2bdc1c587db0bf616041bf81971f9202cc8fb87950b6a02fc75990f90cd2189476683f3240a1794159841308950e767ff90270fb602cc5e5438b873a0e2a2ffcbd11ec10e562a38367036201821c5cba70ef6004457285ff247e3c2c1c58fff26c62c148548789241a0e5418a80f320de452c51a8ded196622ea531cc8f1fb9297e0f28248884b2204047842524ed16263868589232d296e0379129030a267a4abc9570ed129663d7903c94af05e49bf40d581aa037429d44c989920592517ca73155e0dcc66b48d5893238f2439cb3309561acc816400d801a2cda0aec67d1852) (ReplayFast.packedGroup 6 0x36cc4e08b5d059a256a041c08301be2b6447981b302ea2a742248ad706e20dcc5448a73053e4bb2041caaf01be2b6440f8175153a020c5448a5515b6495420d4083870205d454e8aaf0612037c56c881f031a276c05684f70cf2139470d808315a2077491888b3079a0f3c29488291b65020e06f8ad9031a2864398885f194e020c56941dd95a21bec3d68ce106721c8c23d81dd23da2afa272c0df15b206344798adb21ee233221dc90b11b10b6e4ed88b3116a0b6c2f5843b133201fc7ad8f8285b7140c41240df903e05d454e89db0f5e0b6c70d8169033233246d98c4307b210e4166843b0cb22afc31d85f501bd10ee2f585c3104910e63d187a50e0e13f42978a3d09c90b6e3d7818d02ea2b6c4738d071d49037e3d781b3103e05d454e86bf13b6386c0018ad31992310c34486ed036a073406f8591131248c43ad40df94e6003c2248ad7157e32f406f85dd023a15c407f85ce83670b6c0d98adb15b2153c40f8e1b0f5e20920d9c44915ae0b6c56c818d02ea2a7447381b31a0e2aba16dc8f3103e05d454e82db151234ec56d8433a11221f450c841b9bfe2b4216dc18d0702159c056c8f31652316c22681cb01590a7e47986750cf62f3c33c83f919f906360c6843305b5063620b841b15b60a7c56a8ad902ea276c3b5818c853f106c56c829f02ea484c3d587a68837105c56d829f0806106c2198ad5242623845a68c03046110ce20b8e7f15b5106e2b0939085b715b456a429f85b610cc21c841b053d10e656d84330a9e15b41768ad51c3620aa219c42d0876100c0ba843315aa10e456885f915b21efc3d3c40b1d4917e62fc90f711523274453443988662b542018175153a1e9c56c8a1910fa43dc5578ba5087229523d3c43315aa05d454e87a708223e6c55747a78866100c2fc8ada88731cc4569443388660b6c01a4433887210cc21d8175153a1bcc378933315b2008c0c6c40b155d05d60ba8ad511f606341798ada85674a24894418d831a0aca3adc03f15a11616181838d08990ec63e485ea82eb05d471a8aae82eb0acc1d88adb02ea2b4c40f85850bf3386c45a458586f20c544ed8403080e45949648bbd01e62afc1d7852313b105d61d88adb0d7e2e9418a83791c6a05d45574551a1ba3aea292c8e716b214942a893388593239c42f82c916b214942a8c81100290ec615987af103e239c18a8379082e1ccc1cdce13089901ce1c6807285672b6499d8ad905222b4447983f703ee0c6442f839b115a3ff45e782b3042a083c6928ad521a20de4475913b23fe21441b387571fb90e6e14881f715a239941488319113223cc5a681cb06f223ac8dd838b806a08c218cc8f316d6287c15d8b52852323cc1fb933b043608645e7827925a2072c3e68379141909e60378bcf076106360c6827882eb10140ba418da25a17a42099391006a14c4253818d0b9909e6457829115a60de418a83631c6a089c55786bf04f22de45f68751080e0ae6299827e82eb2e943f78403080e22cc1b1827f044e05d2148c379062a44b42f4860504ba12ac079818d1636174401a838b259109e67b6880515aa0974569418da40e0de46f58f6504f103ce1bc831501e60d3463692050796124c44687ab11de0632079c0f3027e0f2c894888f09263fc2079c1f70522084c07942918112122413c821b24b909e60fb80f398022b42058c379062a4e44225915303421cd2007c44915ae0db413c855107362afc0078a8906ea29cc07985f91446499418a813f057233b489490bd1bda159c976400f816209e42a8839b157e0db418a823d0ce60eb44db8a2b041608dc1a6800f1eee083418c82f70521003e13c83150aa20e6c55f823d016219cc1d6823719162b6c0078ad515a2407456985311a1d02c62a8839b0bea2afa007c2790aa20e6c55f836d08922b5c0078a7306ea2a242fa8315047a19cc47588fb129e1bac058842f02320eb607e8bdb12e902c618a823d060611341a69391041626bc07e8250801f07342fc80b1001d0e6e13c836d08922b5c18a83ad15a21d6c1ba8a8904320d3429a83cb07350ebe7b6875512490eb62c28aaf0aa209e42248ad70eb60dd41d68ad511f60bcc56d8a890aa209e41b68d5f0fca0eba1d6c717064e276c40f87bf1ac6196432d83ad26a24bec4978ea68eb7154413c912d14e516162a882790b0a1d6c5d98ad08eb709e42a88585073e0c9c1b689db07c2102c17a8ad30eb62b5447d8c768eb71be41ed87bf1ac62fcc446865b054a245a2c2c44915ae2a241ba889f14e515462a882790b0a112456b8a8906ea1d6c443886f13511d6e53980f324ca498c0f28eae8aa3112456b858515120dd45398acf04f20db43ad83cb13da154455f475b84f2112456b858515120c541ba8a7306da0d3c1a68a69138a084c2ac82238446123c382c553021a4e3c190916f240e3b042ea458584f21c145688585110e21bc10c8d2f19591c165678585086e2afa2c2c2790236161456846179bce489a2c2c279070f0c541b68f8884f3161454e41358bfa0e1c13c857f026909e60e182788b7f0b4452943338e460ccc44645998bf215fc584458588922b5c1b98a7306da094c29cc023155d141e181931881330e7c56d8de5013112a63df8cc918023aac37d87ed0a0e16cc4a6898d215a1e9c0ea828682db05b448b4485904e1a6c48e435994ae))) (q (q (ReplayFast.packedGroup 6 0x6847f545c385a225ca0d0c101157e020c11a8adb0c76170c44783cb0d1208a456a839f08163d8c14f8a89244e47040d086ee8b8708d456d839f01062b3c45b84290b3b0b544b0442981062b3c2248ad70bbe10a211ac2290a4e2b52080c44915ae020c56780f3153a003c32885d91116223c1eb81010469149e4408258846b112456b800f01062b3c2ec80f3046a2a7215fc3d70f8e3362115c7f1057d08a6114824b045513f62aa8a24845703cc54e8083159e276c49487e70ea636440b48e5f058908a60798a9d01060e7c56789db151224a4114822b0fce1d4c3d789a722e2397c36786a089930f2c365425991ca096443f826284b323946dd8258839f18ec2da886e81e7132411380f3093a073c6d08ad2839f0de425984b1048a091c8b1810f0e6903ce2648e35010613f4122823f048e481c079933b07ee073c0fb914d1d4e1c2c12a83998ee24be212ac31506f20c845de9317089503ce2248ad701060e6456c888501e635fc6ec808d811a222a0e7c083099208fc5448245044e23c499d81cf14e64e3c6b788092656389c10f41cfa67607dc1fb83790106112456b811506ea095417681ce89fb2b4c264822712522b541bc808309fa34145f08adb0fca23944d18503a4e6098a27ec10d0642309c2018b7915b513261bc8c8b15b6118c9c88403062a0d9c45a87e516f22b4c259836081a336cc20180d10226118c54e84fd08922b5c5398083159e36cc2018463153a0dcc6218693210e276c125838104ae2abc5178f6d0eaa2574264882710561ecc3ce44fd81062b3c6218693210e36cc5448c9b1bfe25cc56882c10ffa00546fd8ad288c70de418a836281a3100c2248ad706d603445de831d15122a7468d8aae836f29cc0db8a88837301f41cf8083159e112456b830913b6396456d8399082e321c56991a30d1235f438087e714e628bc42c85df0372118c4d0849f130a258c2f5828119bd057633f815c89ef05e409244258356109227acad109763aaa1ccc7950731139682782030b66033448391be8733321c0418ad909ea08fc2728aaf159e0e6454e841701e6459c55f908515a913d62728aaf190e322c56c80231539139689f831d11024ba440884338d6200521ecc9590bd90cb607e919f13a90ad607e919f12e9059618e8b970133295c1e4408382ca2b6c041809902eb1a2481d41658d4e026604c8ad5056a2b4c04187e502ea2a740b28ad10df60b6e8f58dff0f5a33843d088271c4214ac29390ac82cb05d454e816515b6495456c8023155e059456d88e722a10ad60b28adb02ea2a7429290f71bca008c56c416581322b540b28ad90f5e0ad2163c383063a46d20eeca7308922b5c4ed8abf197a17742d085750b4e3a6c3cb416582ca026456a844915ae05d454e88f3058e0734539837305b622b452783cb07ce2abc18490bf157e22940ee885d11a90b6e2248ad702ea2a7416381cd14e60dcc0da88f302ca19d45e786e5157e32f41fc85dd023a03fc71488a6858f026456a8175153a0b1c2198a88858f23cc04187e5058e2f3c1fc82fd1bae1142163c8f302ca293c2b386f082cb1eac15a8ad901322b5404187e502ea2a7416d81cb17b22b446ff8c431b662ddc413853703360b1c300816485b71eac15a8ad911e6026456a80830fca0b6c81c86f085b723cc04c8ad5179e39fc71842b581322b5404187e502ea2a7435f888b02d222341ec82da8133020c0ba8a9d0d7e276c47d80990f5620c420d8ad9056a18ec27286f10462071c3ee880b15a23bfc446872315a63bd45bb8e4d136a0cb485044e581061a242728adb101e4632272d03b0105106e418883311f61f4c5a68b290cf6072c22886f105d206c42a58014856b348404cc0990c760ad456c893b0ada23ec0ba8a9d09ca106c85e8301111621443c184ba89cb15b404187e5190a180c874868911662b6a20dcabf08922b5c54483710ada29cc0258cbd1a7e17742d3885708f635242f484d904061e0c5684099856a2b640ba8a9d00462abc2b688fb01061f942f4809917a21baa15ac175153a24ec544856d11f60ad445692ed07960f9c53984f5155e400c55f42b592762a242b688fb0c7619d45e78abf07f20c04428878315a205d454e820308922b5c1b891751a7e4dd4539418d86060ad2041c08315aa106c47d818d087315b43c18846853f1ff4380880316f22fb40cd8972836722d41668438831b06cc56c818d01062b5447d829f08361f740e5845110820bec3d5888b0c7600d4378441b95a2020c56a81b315b205d454e8d5f067f2984544429f81062b542b683cb053e1eac0d9888d15b10a7e1e5808315aa06cc56c800f11f605d454e86bf13b6211c42683031512223c0118aaf2222223427b878315a2080c8278df1067e21b4392859d0f9d06ce0418ad503662b443e687831e6906ce0c6808315aa0a7c47d841b09ca06cc371884108a1139620d808315aa23ec0c68175153a238445687ab169a072c37d845106064294544441b81062b5447d844915ae05d454e83cb07ce2ca4557856b0fa621341818f2915110a7e47d829f165219e42b587d30de21114426429f91f6037c0d98b4d108239220d9c56b11f63cd452788450771037e47d88e1115a08c45a6408382ea2a7440f80df15b223cc041839f10fa286499c8ad115b61bec3d68e1b0e46338445981fd040a) (ReplayFast.packedGroup 6 0xda411391e888630c548908ba1009617ec604939108624674253853d25062dcc7518ea1251d0da62fd83690166407483d822723cd1396234936d15e617ec0088369016617dc0de8ae90f7e3bfc59c4011a24211a49b685fb09ca3ffc796878709ea00446f78ba889eb00447088ba889cb00445d488872242155c5da44858d222502224c12d001d0a1e431889084d709ac506425192ae0a1a05fc51f04a100461c2848500220c7444184490b02219c2fd8a31017e205a254d27726fe01a40bc8780802318940084429910207ac0f68a571ea900462148449070a28b4224846909520044443878711da1e4c3c344a99e121122008c0110891121689084498c4a228c1c280b3006204ac71c8d4d0e6d10a645180b282571dec975812a87f32ea455c43778f0e2c0a19fc4e309be14ea158cc290659077618a836713ea3f72055c5bb0156126439c92a6801708bc0ed800b19bd06b618e8d9b0e261c445d781111a620daa093c37d062a378c53492528203178c80840f38e1e1c2c4e2926b06fa298a068c8530e3a168a041c4a7002901f623d8db080b71c349794045861a1df2007c083159e03cc54e810115a6034456c81ad0046003c56d8de516962b543d78169172600fc5688ea709ea1bec487400f81a22b640798a9d02022b4c0d68023155e22bc0078ad5008a200445a840305ea2a245308ad10e161db409081131c0603aa022c083159e034456c810115a606b409380f3153a397c4ed87531272016c4cd88af001e17ac022807d0d2641e2022c2db0d221da2007c0d115b2020c5678e4302022b4c041800f159e2b6c34980d115b203cc54e844915ae05a48438e5f00462abc4ed85eb0ed20bd43c48a8914e63c7c27286c315a200fc0ee400f81a22b640798a9d0892020c56b800f02022b4c0d6812702d22b3c72f8adb00462abc4ed88b305aa0ac40c7930513421b5443782f50c46208c544891512a200fc79d8ad109ca0112158c08301a22b640808ad3035a049c56d82d501e62a740b48acf1cbe276c158879d0bd6195436642b181062b3c56d90870a8506b615881ad15b50ac604180d10562062c3448ad901e62a7456789db05b7115445942b185622b440808ad301a22b640798a9d00462abc17a833e8563020c0d686bd0a9604045698093118906b60808ad304c6204c79c80d115b203cc54e802315a2040456982630582020c0688ad901e62a7456789db155e4e0456a87bf112613d45308b77090a1fac25440d182022b4c0d680d1056206c45e981ad01a20ac40d5810115a60a040798083176a282455742b182022b4c0d6828101061af425990c481a3040456981ad050203cc54e808315a2034456a88f10df60ac435e880b05b62a249c290a485b70c0c3bc8e78856323c40d681b1034a0ac4181838108a50ac60808ad3035a0a040798a9d01062a245da90a5155e1eac43e83e720a239a2068c10115a606b41408adb01a2310a140cead04c505660ac8cba835b112456b80f3153a040456981a101062b3c4ed81ad15122ed4557887d08160c743c48ce314520a045a38e95157e32f4568878d061a0ddc8ed428182022b4c0d080d11e862b6a0dcc44f089623c40ca41ad8202181456940d18d1203440808ad301e62a742248ad706da0dc41b98a8914e608fc0868c6b2346481c8b785d481a304045698689166603cc0808ad30d12049c04181a115b606b41408ad117a62ed4557887d0f1206e418e871f15aa386c12280d085032afc0798a9d02022b4c0418acf13b60a043028a8885031bec10191750e4a471c3558b77245a24fa0d6c0f302022b4c56d8083080622d43f28e1b272212cc20581ad176a2aba0d0c87911b63ab460a9322824f020c567844915ae17645998abe82030684205810115b2020c567812703420e7c3a2828115aa1f9c5f082b115b6310c3958d8b0d26170a158c3e710fa236c683915104c60b8c74389e5216d0a060808ad9024e068404181b9a65623c41f3887d216e0174602884303e106de3a4874f0e06127a093c10115b2068443e8b4715aa1d140938adb0fde1e24494822701a1049e43e8b4707ce236c208805d114e30a433e867f0562049a0d0c1b901e62a74557830903422b4437c88590ae2040456c8083159e178c0db8d6b040607f41408ad5168e43dc68288051cb2362c52942818df21f9c16d41b781e62a742248ad706e20dcc0db41b983422b4437c80f3153a2abc184885901062b3c55f81a115a203cc54e8aaf0612040456c89db0aea15dc1fc8adb21ee096456a8ea70fce490c0fe88bb2499068621481a1155e112456b8083159e2afc0808ad90452236c43c80f3153a0c244ed870110b215d412c8ad50fce24a4113828115120dc47a48c7f160e246c0dc85b309f31ec443b42819afa12743f3870102022b640798a9d0612276c125878b0a72229c4b787ab02be32d441287a3104e13e41418281123914e63c580f3153a112456b83cb165242fc24a85171fc629ca214c0f3153a2abc1848083159e2b6c1fcc7f90e0221643a38bed100a39646c58a41228508d643c88db0b4a08a20d0caaf02022b64079808303423faa114c87911b646920d0cc29096e0fe43ec8a4d176904060798a9d0a72020c0798a9d159e276c114823515b6397c6c5810115a24b4c82789690bd61a4c0c789990852406a080c101157e)) (q (ReplayFast.packedGroup 6 0x239c16141638f22058a2fdc2f318a117e64798f6a8bef00ac49f45ef8e16318a2dec02b123d16a62098f2481e70c6c07942c7a7220b1a13bc77704ed16963bf91e484e316a4138458991ca16f22b7c8e501390bce47182f28aaf178c369454386f21cd229dc3f7269914e62fe8c5e89ef17a46ee44f585ce231a038c8f300e113c646d911c89df20245f444e591ca4bc223bc79108ed11c668e81ce820315fc080435791020d5a191c80708e10576191815c89bf1c4c99a44c5a30e0792261c4ef07f112f68d983f8897348e40d341c5838a0902236c80b08d912a6318800e893718e4007446f954a4154001446d8ef208fc7878c1b05f3218c17c446997da0592211c8630e26091c388842288871c343878110886304348ca4429a52e2bf2212c2fb1095108e088836a88430d8c1bc8381176900460088fc483af00440eb4181802206021dec01113250016008800480ab004402a4385802233ea010c01100410da60088bc4810b004404243598022126a1a1c01108450c4e0088e9885bf004491042af802249c2140c011242d099e0088c8c8483004454941ef80222b8a0f3c01113dd07960088afa83a3004447e41cf80222c020dec0111591069e0088aa682f3004453e416580222bd20a7c01115d904b623d8e4c81e305842098bbd1769031e5548641153d02962f380f11471026e0268421063a2204096809b011e02941b5824105be091c1e083c91b1e05e407d40a58136028c049804d08420c74440812d02ca0b7c171828d227e04448c192071b361714353846f1dfe02940e78e35011a013418e88e516e2486498840a58022013404d812d1102024c210816505c644fc353800f160225f47198ae28147023c0498421063a220409689bb21c20b8c0b2409b8136098c8a8409b863a04b4210809b1102028c2148ebf17de0c740968421013622040518429037a07cc433827d03ce069c60c9109014a172489f40a5809a1f9440692191dfe1e8a051d27703a20d6204dd1c1063a10841b588810136219c0f782490eba098c89f409b863a10841b58227009a2204096800f014609240f584310792143c0d5809b227e1f9477f874915ee0aac56f40a38842380c90340998ace134a026c421063a220404c836b009a07b40528bf905be398c04b80a304921c2c5cc874108da031a051c0992381013618e842101320dac440804d03d60b7c1de9276809b0c74210809906ca0dac440804d01460af43f0851d029e380c11f82670502325a0a7c12d11020c74210804d0792143c218817901f6031c4338421009a02645ab81e4814702640a780a304cf0c74210836506d61d5c22189ba81470264026831d0842053c133888107920d941b5812d0a1e10c412480930145053e04c91c1009a0c742108881079202641b2836b055e053c28780a2829f0c74210809906d60abc44083c91c061c2c123873b002a122c0a742af88420c74440812d0122024c218824910221c2c980913e83cb0c74210888107920dac09682af086207940498f7104910abe18e88810a1e1ac42b741e5863a10841b288810147110c870404d863a108444083c902f202641b587dd23820abc051826303ca20d43a1816f00990abe4408099238205e43ee831d08420d941b5824105ce0b6490382810f06212c3a184c5096a1742140c3430fbd028e4408249100e389c3b6913f0a8e0abc87d404d809a173a04cc421063a220409680a301320f02051c0a308420c74440812d03a20b8c16f89bb050237b41e14281825a220418e842101460744171913f01264ab49bf870d00d613c42e485cb1cd9074693b828f00d24dfa051c421063a220409681bd051a028a0ded1c90861028e44080a3231a12e2051c31d025a10842148ebf06da1c3c0e880a31102098c89f9151037a044c0868015101a38d42218bf902764dfc0af8fa10022108c0968d7f001e2f347d4888f07ae222c664892315e615e477583850c3d06f64409145034e2fba051c421063a2204096828106d244fc0518431051a098a051c31d0842028c1b5836506d226ec44081bd05be0c4a0dec36905020c7421080a3118a06f2051c421063a220409684a906d244fc210831d110204b404981650512109426192ad26fe01ac2788011160204b400786a70b12172c0868ae51552028c53f8acb01b6027a212c31d06d226ec09688810842024c948816486d30a04210831d110210941b4846924ee0b8c7aa4469825a4dfc03481791be602921b4c7e508420c741b5822718c220441b444258502108418e8881025a10c40f5842506d510c61e084f70791109614082e3002a152c8a8831d025a1c3c440800f021a29fc4738e3515ca2aa47c08fa115950e16186833e8503108418e8881025a02440478281035e069c89f84bd135a0f0c2148dec8503108418e888106d60a0489f82af035607ac7aa4281863a10841b5822711021f941408baf1c060da65f08af685030c74210836506d6023c0488881003e1c3421284bd05021d5c245873b1cc60c4e22183c085030244440831d003e109425e808f1ac906f61b591c1049106864d58597101e005206cc5dd0b3e168406c893e816b02d427184df062504ae43c890081674d04456403185020682008d3631ffe00442f783851aae04ac43a80b300621cda008c4691e0a1e1c9b680110bee06f4272843120f6) (ReplayFast.packedGroup 6 0x69c1bc83f7115618ec10881bd06862d0a0dcc179060e07bc43e83e70816282445588a7078205ec6f388db11e20ddc4e68db70c6219bc81581b88c6321f41f388ab14120c1c20583c106f20e040d38a290c620a2c0aa870d09161d02314c1550c521c3443346318c76215c6148cc50379048e3d58717271a138409183f910fa23c471d440d88160f0412b840d089a07b48ae44618cde01ba1f9c76912c61bec5aa8cdf08c21a6214ac8f11e19048e38b83f306ee13849c681ef0f56048c346863082471eac38b938d09c20a542c881230da2087c0d347338d661abc00a46d183de1eac318867f828e3e040bc463191e21792303c1131895179637688a7114a19bc59445af90be22920a3c7770339048e38b938d0df61ee41f98377052a1eac3db84e1028e004409186ed02ca16bc0d385e51df517ce1b781788bcb079c37d87b902461edc3d585f311b216cc30385e50481181e1018f5c8be7179463f82408bcb22f447886ed25b219bc45245af91e22daa0a3c6fb03ce215c18481a711e20fdc5b588ad04ce1bb431d814689c7194c92244c78e220444625421f91e20fdc09f933b16d622b434186ed030a18dc0368ced043e3abc97242958e2e13849c684c70529132e5a3885b1491131e0de8b4710b629240de42958e2e4e3427081bd07e61eac271849f168e21f442e88f10e2e22b433f8c29060216bc048808f214632249cc9043098e1e4426585b90c72150c66382948b5f467447888ad18520c0433f8503a72246e2271c717271a13840de8b470dda23c41f987ab09c622b46148301135e3ecc34244e38e2e4e340de849f94062ca20d6cd9b035a1c4c21187110d5e05544d644338af2188a1f9c717271a05ac2704147828e138c30c414790b222c41878908821f0dec18a88ab195a0d3c1ff820b042a481c61483f2818316244d1837911ca0bcc2814087886621e442d80870122024c40888c5093d021e051843310b621e40a39219100e1ddc0608ec30c0e021c12284a5021d051e219885d10b61eac05185af102600543b88db10916125439e8213028d16be051843310b621742d787710ec516be2d780150ee23b7a2d7c7ab0ee236c468984a5092a1cf41228147843601bc94c81468a73109c408879509663b241b080c489c307943d6814e802f005c5634433882e10ca24fc4ef24310a1e3898711062a0df4935912f050d10ce051831505071e547b888d320e210ca087c10f184d07863d781e4833b12ac68b85ae83171dc438584ab1e561c7a05ac49f130a262c3c7822d0e9901d603a85390ff501d64c880750fa227f2051c449016a028c552873311ca105c54f818b1552031c7198b9f13521eac1e582590b12217442f863115461c040d584b90d1206720d5c25910ba105c4d989a3002a1f9408980330e9617520cec25910b6239420b86cd0da2153c0da9215244e114413180150602268c019936b2225062e05a80a3154a05ae43c8258816b239c20b80b50592149442e8630816b1a9c0578c87155241544738ddb154a112444588250c76191c2a791050bc22a6a057c4e510ba02bc3568113177102be47384170341028e40f844901462aa40638fa88147069c224887901461c5c50c8229046a2a7c31d8a9b190e15cc2ec86890b3e4c742d087350c32186c05784e3027616f4504830f1531028e46d8879016a1d0c54c8411119a233c2a58a09014606ac00a40b5990e236c43c8417119a152c3f2868910ae21541838aa1139e11243d687a313821c8c13e81e10536138427180b50be6186c54c83110bca0ea4141877d02d61d840ce818b01fe18923a1c4491542236c43c89cf082e23347ec93290fca3aac7ac88590f4627042b9857b050a25ea39ac449046a2a6c2b98eeb00622a8a399c41711ca165a38ec80d13451c1e13181130222173425680148e0b0c9c1b984bd004629fa1cac85f10ba043458883951ec11c0e42e85d7162217343528342850f1c2c14346e38e2609149bd4505904e1414415432f8bd200d4197801485cb3abc172832088ef11dc1ecc03507b11b5600f86e28d630de436a46838ef21ac22d5c8551c95041620581048b0719d42c140778ee201da0c3c069030d02ae2d580aa80071ebc00145ef90c617ba095c8db025503ce38680f28a77236c29d43f190fa0fc2304c6090d051af630488848d0b182435e46818c121a1231bc6090d010496304812481f7182407d44f38c1213ca0adc60902b5003e31b800e8c5f18bc00746338c66003a0aac155001d13b6276800e8cd319a4007466d8cda003a338c671001d05360a6800e82a7054c00746298c52003a335c66b001d13ae275800e8cdf19bc00746b38d66003a351c6a3001d1a7e34f800e8d3b1a7400746678cce003a332c665001d198e331800e8cc3198400746af8d5e003a274c4e9001d163e2c7800e8b0f161c00745818b02003a376c87b001d1b96441800e83ff282404d4025804a07fa371c37d0e091b5618a87328da720f45bf46cb910e33da358c38d10d10f1692a83c481872204061410587060412350d2d3123119f64398f448b07227483a425b8eee096a280c5830a0118e61c1932e83e317749904187830e07c2318c795117d189621390e080af17d402b46018f0a2d7a055c211015517f60368a4a81ab009c06a429981da0a620a3c0ed028d154e1be85528587))))) (q (q (q (ReplayFast.packedGroup 6 0x13e1f1828f006a07ac378844104ad006e00287ab052a4e3405e840b063a006c75d83c1009e0c0c18082fb1452364c788404f881623ec22881cb038e0494027401b800a1eac14a938d081623ec00d84510396071c0278125077e0a2c1be404f881623ec22881c70396013c7e78093063a3184171836b077e025e07d92ac809f23ec00a87831ced006e42d80050f560a549c680bd06060c0417d837f0036087439e88450715006e1bf81cb05f6216c05e840b072200540a483bf0312025c00d873d0e8216c4027439191f61594118854b08710dfe180837d90b64a2403740bd88160c7447d837907c22694623844f089a0d3c10d8213038e0bec14781df077e1b9407d80bc868b23ec35181c723610c8e2b2869f0de109c637281530d460f0c432863282f715c442985770aea18bc26d87a920c6076c1c841238ada36a2027c8fb0602211485e8c9f03961bd2002c123029e00141bb817b03c2073c11a804e80ef236c43c8c87082e333427a91a2809f00141bb80770892013c0eb417b800a0ddc1388123029e1eac2c4817a85074a24946913082f71e0c0f78449037a18f41a184490ae6096442d817b0e75078e14281e284e300141bb8123029e1eac500825883530df47d2855282f711ec2cf404f8246053c385800506ee1eac027817b0eda3ebc19188070e76389c25a81a91096097c9b5417b8246053c00283770f5607840e78db10ee205ea0f4c539050505ee43c870b11b61ad2027c00506ee0c9c04340058246053c3d580050e16013c0d381e902f6084c1a241e9809e0c540d3417b824600140a781ef02f607844e681cf077a1c7a0bdc123000a013c0d3814f0e161db463284ab01434bbc0898542809f013c00280a10246053c3d5827107f20dfc0f081cf19de05ec385858720d505ee193870b0ee221f439e873b14521ad428d88a10c6e01a40bd821d03d20f1a1bfc0050246053c3b6870b00ee028413883f9037a0dfc2b885730dca048428c417782ee1b9400a930325fa0e4a212c6890d661ccc366880b0a9e1092090ca1d0d6604821bfc14f0eda1c2c0f7837f0d121a3450e86e50b0e14660bb886686ff0dfc42c427180f2013e091804f0009085e2c7862e822f08fc40d404fa64a053a002c7ab0246053c03b80a104e2075c00281650a320f9c87386710cde01bc10b85fd0516045c372804f10c618a41e145198246053c03b80a104e2075c2c380050dca0c74205838106ca34dc08c8443022604443999277002a13b40a684ad0c5e34e423c400587f201dc05081d7002206f40b281ef1dd615dc2ba8bed16f21a443498701080a20e40028963050a337a0ebc1d702c90b862c386e5063a366c84d862905c226b439984a708d5139e372910b114e19bc886427184e209040b28011014201dc091814f1dd62fb41fc81ef0d261a44273897316f1139e0de857703ce07bc34885750d26146427382cd1169139e3a886890ae61b942ba85770ae2079c24e914308d6261493c878f0e5a069a138c077014206f4091814f04e222bc5da837902ca0fc418a81ef1b9e161c5a484dc87e33dcc3764271915e048c0a787ab039e2ed40f0837904e2216c430870f09b909c61bc87830e7612542459129023e1562050c123029e1eac1f881cf03c202841fc9009039e09c429a8023034d12de201844316ad09c64578bb510c6218442d82710e850286091814f007e0fc40e781e10246053c008874f0dca1eac25b84e7092e1e0c80489fd0bc6040402580a110c61c3c7bb875d89aa1f7a25bc1650f561e1425b81770eae0554372858111662de434484030c660f0c3adc66922211d5e3878de084a30b34128474f82ca373c0f744b78e1a124439d43f18246053c0f787ab096e0f9c1f890e711e219ac3a5c68d007e3cca25bc4b702463fac0a744b787f2048c0a78211115e12dc5da46198da218ca230c67108c114b62bf85e3092e3c9c2398e9104224974036860885431c2c3b882651e7212ac150439382aa0f22111c5871cc106e604d83f880ef048c0a787ab037218641fc8309034e03cc11181cf03c224b41c183211d5e1e0c03b8fa50a59088e1fc8309034e03cc1c1830707ee4cec09383930426088a36ac48f0da918663c481b885671a341d941b98246053c3d581b9039e0784159861906f21d2c1388f650e9e14d426e427186f228441388a0708e613723a5c379060e1eac3a588610e9e3b4407e8ef90ab11d3e7b292068e971eac18383790a6a1d0c7b284dd9bb2137451f474386f23b442ac84990e6b16ec7bb90088da316047d1463189b618ba30cc1b9034e0acc0e781e102f2215c091814f03de186419281bc8c33069c18483f908160c1c3d5900913fa1c3c2218b570fbd0ab620586690cda44447f2806f07820ab4145805b02a90ace42d81b9039e0784091814f0c32069c15986308c33073c3de885703de079c184830b061a0fe404d86e506ee190434686d1067e1862368ccdd039d18c6091814f060e0de41a68213027e06e40e781e103ce1b441fc8311061e18c40af9299132e115c3b7463190b618c2368c85b134a18c6944855883730c1c091814f0f5606e41fc8309034e2db41fb83770c62099c05988ad11e2310c0f240b390b64cec10d8219042632841bc83f7112e08441ff8a5b01663ef428d82cf0e7607741b3876d227118c60dc83f90612) (q (ReplayFast.packedGroup 6 0x10fe2c3869d0b99065e2828196886b1da43aa85eb12ce120472643fd8b0e2c6a1d6c6ab04a10a2e8268b7704a109d61f6831710fa2f3c332827505160eb402083fc832f065c415442f8ae6120476a41178e161dcc3988bd305d2045a216c6ed09b6103a213c5730d2a20a4324924484471bb4111440f8d3a19942c3862e84a3310c6d987e90a6e066c12843fda5ca437483041898b1e06220b3c309079e059c19c43e9a0c625342d94045861601121f1c1e90f2a14e407688d30962462c2ea43dd8e16366a1c4c0690561003e00785ba84a309445ae400f801e304c319428b90fa0a2c50a838902490f2642b861e875b007c83080fb011e398c1c4420589da0812055d30b015502f665280bd148e32920adc3ad011216c42e38bf0819315fc0358315145616ec246811125be0324930815a878f01b402b43c58e421d1c57443bd8bc615fc5858a3b025e18ec00d888b039d0eae42b83ab0c350e9694a81cd070617e21c9c40b19c504a67b1898f025235ba1c8c8b70d122ccc395438b8a2213ca1bfc1df07c20efc09286e484e71e44139431b8636445c04441c390ca445c07e410b8386042a1b8c5731b8d041e2f88049020e0dc21bec6530c9e0f74384896c86cf193c34d85a6803b0d9c00e427b916634a4366413980921e443fb82bb04f500762f8804906e2042c09c8015003a060c7dd410b82160dc62f883e886cf01243c585610c06396c76c8e5086b71c2c63242058d3e18ba07bc3e307ca2cf2069c68d0c8203da05ac7ef0e8e216461e85750aee14cc34980b4803b034c00e40b99a4a39340fe82050a5602e2182c0b518490b9e2f18f2720b212ac599804b09a2145c29e830485c7422c62142318cc216044d841c195e61ebc57b41a1864e0dc40e2412f807e04ba0a8c09b157504be51d878b144204040a8870d0bc62d8424e911f059e173c3448f330dee06840e0827108922eec097823115e504be88f85e302a204043c58a210e1a0b3c2e7826316c2129c431812f233509c68cc8afe838328ec3c58a210dee04042f181510e1a2d8424e8863094e447c16785cf0d123ccc0e08af315fe04bc8cd8262838306843a38af903822eec118c7af1301068657b915b0e8d0016002801b09c207840e781a11c5a06f210bc6650dda085a0d0c005003613840f081cf0342129c35285e925021732062ce030189068600d81e1039e00140d0823084934b2412441a1834212ac0b2849d0d320dda118c005003607840e781a109c208c438592b684631eac00d84e103c200142f482312722073c0b2870111e617941f7857307f209c42318efb034d09c62f48a1910ba173401a85d110be23cc1ad82d904e21b842294289844e118a138cbb706c628fc16c848f16521132124c9d906c908c63c58757240e17442218e2502210686213912283131b940aa8632829321744e440bd87fa0cf2049cf4707f1013e958891a806701b40348680803702f4027800511f6024c8d8801b0f56001447d8093115a4e3402781c7029200ca049c01b009e001447d87ab012619945e786790cf60c040c481a1038e0734373817901be202c118844d06da0e041bc8241034e036c3c1814f04060cec183830907f22824671812501f60a2412492ad028508c60e3880b02ca1c040e685910816104c21a83f9035e069c18a8ca1267608542ac92e514be44ec1b341af8ae63bea0d0c00501262f3c18086650ae6006c47d84511a06102c9c881a707f206bc62b8164831323ec4288e770dce0622049c00504ba024a04ec6630cce01ba049d38d009e00143d580338f0623ec2b6885105f624ec642804b087200cc2f489208037013c00288fb0f56006c998938d0ada1e0c2f48851088a1bca00dc00504ba08c4138804f000a23ec3d58033012624ec00d4093882610b49cc401b8462001447d87ab0036211c424856505f610fc641801480371eac0028271009e00cc11888fb214631cc138804f000a1eac00a8dc90036024a019c8fb09ca105c46881a1136602741e28a5f006508c63c1827081270fe40bc8241079623ec049871d0aca08c437886eb085e11042228d4724263acc22185c10a8a12a480181a707ee1af46df4271809e001447d938d165215ac60341af800a159447d87ab10122384423876d271902f60de8005035e19d405e41af837a001402791ca829b071c40540bd800a01d49c6404f800a23ec3d5804f271a02f40a688fb115a2f3c36e86d911c20c042a58189a72211420a6cb290cf2229205ec8fb10be00d420982fb017a293c456856b03d60d8c2f484411c8102f636e889b08a102a650c885b11f615b43c1928910a20e94527404f8f061eac00288fb017a013c0548c73002902f62b2854b108d02a647d86ad214610e2027c8fb0e1627a405481c7035e2ef4701935d08321cf200dc00511f61eac18e840b00361b9402782711d760f040a680bd00de0c04144828b081e00542c7854b0a8a18ba05ec40b063a1b9402783c104e223ec036856b017a0a3c00a81ed0d3e13a41b586eb0b8218ba027c6e508160c7447d91110ad6013c1e481530d3a161c0c4862f03d613a400a418d91f6063200dc7ab000a006c888856b11f606240f58035180d07ae17d82e710990626888856b08160c7447d825706d611044a785c50de105263b689e8809f44442b588fb009e02f617d82e31099) (ReplayFast.packedGroup 6 0x3c9c317919d1ad90cf600b833d07222ed41cad24b1a490e461c4840307210e2e1d18db287130e042f192df02320e24280433d802e102c18e8ce304fa0cf4205831d19c609f42bf838b1e622d721c5ca0910fa366c38987111b8a055219ec79f16b90a2e58385c284a31e7c99b8a9f16ee2d7468681d504a109d62b9863d2191093e8ed8855076e4292123c83912c6154a0d7c7ad16ee0eb20bdcab3156e2a6455a87ef0b8104c653d85df15c100662448d830b75005e00b801915fe04c450c8e2d10ba2b342ee8a81049e2be46be849d196d04c600c8aff002e2bc40988acd0bba2a048968aab0c1a01246ff8a968263006433a80170bae15fc2da847b2449006600b85d711e6006450c83ef10be1bb4716817b035e11140988383072a3d02098d26909c217742b9870114da014677d8a6e803323cc0d78019039a0e0c08680bb27224d7c7fd91a28033005c09881af11e60064998867b04ea091c43e840b063a014213acca106f202147de92e5147d006600b8131035e23cc13a88f319424cec1bc801925a2429c0e592e484eb0174123c4c524d209d42ee8a5514d906be00b85d7015b0a2c0d7838111e6181440a82470dd619e40569391094e15342e6847507150a2e1c088f3006a104c2d4872f02c24b7c056886310ca172c77b4247870215842b383ba835f1bb40d74131802e19d40988383025104c619e86750bae15fc09882470b6a3bfc798847b09260a2c52743c5a2fe07121ddd39101590a2e3d58e011d7a12741e242858c9e2b0a13acab3153248cc5568593051506be4798665081e1a7421f86eb0a1a3eda00bc8f30776005c50c83ef0dda06bc13a8acd157a2be42b9870102f63bec5554275802e06bc40a8a190dda217447983ef07763cc40bd827504fe13843808c3d0e8e1a2458c427f958e2bcc55b8aa50ae6315a13aca190dda217c42e885b070216a413a8c430e561a242018365015a4b7c089845b002909e67988ac524022a6c61e83090d2a1a5c42c861312523db43d4828514a509d61c08ac715e600847b94217956e2a6455a8aad0e0230f42b988590d2a1a5c18589290b7e1caa0bdca1910be05ec1fb8dcc835f111400b417b91e60fdc99d8379043628340e58278802f0eec4798017159a2bfc57886fb02f609c41ec8aab0c3e15cc21689c082f7005c5788aff0f5a1bec1dd8acd11e605ec55586290c3d05ee57888f326760de418c872110ba11ec255860516361b8400c401787761afc00b8ac315d63f040bd8aa1042e3bfc5748747187a14cc4948db305a2066c4b981af04fd085e00b817b15422bac7e083bb158623cc35f8db31886085c201869509ea09d42fc838119764b7c056886310ca217c2588ef684eb310c6d9819b13c60e7c17a8973151a3d6c4d3819682f7005c5758fc107762b0c4f185af04ea32842b98ab3019605ec77f8ae90b4621643a38c3d061e0c4429984590f1e20e46d9417ba6760c6442e866f1885005e1dd86bf02f60f6400b85130ae2180a289c7e91a4a338483f8db318862d7477981d5059a0a6c1d4895a802f1b2400b864f246241fc6d98c43155a14a4309819b080a09fa1ecd08d267505ee1dd88f313d62b1c37d86991e6219c455283d90a26215c2b985750d561bb4332869d19e62ddc46c91e901aa145c360817a87b30dcc0d08a7b039a469c1ec46998df62b1c33886290a2519c62d783790ae6008442c46038ae6180a337c6891635193e54d8e0f23a118a62b885730d3a2c6a13ac8f304ea017230fcaff1df637fc55e8a9707024d52301c6ed0cca186a2d7c6ed0cca287a289cac7154a180c31d8ef300420e0c69f8a7a842f2bac550866511e63f0445a8c4308061a2402e85f9070232ec05681190b5e144c10b461b988641fc344863085171eb41454017802e2a6c37d8efb0515180e47986fb1de600841848381156e2a441f3820321ae22b21f6c6e3214d09d633d88f304ea0fb21ddce2d0cea15fc09885e10b6a11ec123833d01de280c2988a4f272238047a08fd50776173a123c5e10afe12fc09886750c3a4e4400a824708c6468c5018b89149e38047ea45fda236156a2fcca5515663b4c692433d8cea287c968933b05760cf21f1ceeb158907a61f1886503d102e65628ac71586275c00b80b88b8f13d45ba85c284c33d5c130885881a30354068833a89cf1be46c586ab10b2237c3b4441d958239146db42e18dda161c6de831d1b361c34221815505c20624399841d23410b8627388a105c117163998fca8b87145c5bb86fb0d560cc646c8859061a17dc2d1833123a9080637d87b90401108e2c386ed062a131c43384230e65080610087228a2f33cc28b44c7868e0c5426388668b83307c37c80298d261a4445a80b505a20c244b940278056009c014905b139d154e2a98ce08b631dc40ce4553a15a41fa2a7cdc5153d0fb643e83ed114d139e88584e70ce22f622a2c30d0bee4b5439245398f562d34390815f0bed14de10185730df63bcc185830d16ee1c9427a85f688ef11dc53c451989ea10bc28bcb770b6513d62b9864924550d2e3d58b4d0e461c840af834a89e71bec56144e582a61a8c31944e1956a295455144458bd21dc44ff80ed0ee243cc22244b5958a2a8c85f8a78891b2b1c55290bf14f5120618e90ef083a0f62222c7710956345c38f44278bba109a220c19b0b85))) (q (q (ReplayFast.packedGroup 6 0x3ef451f40298042005c014804124b20b840208021002e496418e839314522aac1f3802915ce015456680e10ae618f47c0859f150211ec1c189d1020a1d040e48bd880ab0104010801724b20c741c98a2904fa2bfc504840b07ce21f4014805515f209c48b889290f56089c455805b02ba4ab41b540558e1615fc6cd40418106008400b802900822aac57f8ae7264a2be409780e1159a0b848638abd13ee2a041b980db1a9242fc1388b071dd60d9c15289290b66074c46c40418042005c5738aab005204bc56685730c7a34fc0418a80805300845558aff15e200a46ff8083152d00a60108af11556005c5738aff1502177c3d68dff00aa181454b400d8bbe3d6402c8ef30af60032010c10b0052008407981f919424cec09382130daa0102010c029021600840ed80830415076e010802918861a24055c5871f950086014810b002e02ac0ed8ae1158e15cc31e838300423bac5798117255e21f41f3831d2191076e05580290216005c1088bb503b60e0c4e883e7063a04141c981c914522f646778741092a18da108c0ab0052042c00b89c31b6e0e5c5608573264a2b7c7758307261e4b72055c017005208443cf80aa84231d2c08540aba03222ca014c10b015607e499d8379042602d4014810b015632840658379062a005c570809f158e3b4409dca030ab102ae014810b015604ec105c2e1255d04ee014813b158e02ac00b8ae114f62a941b989eb02160e0401089c3091a352445a88b3054a1a4408b8af305c21c0455b8cd7074613fc414413b815600a4085820b216608444e18bd08157005c0148ae114f62a940858f810e962b1a014c10b005207e499d8379042602ac05ac6ed0b1e1372055c0ab0052328486e8a090216032c0fc80171b8a0d0c4ef8a750f3e2b045458ab10ae616844598645134e109c6d94029802e02ac08580b5176a04ec1708a9915621fa4014870b0ee2088c076848b063d04ee00b80b5176a04ec0edcdc5156104ee055887d07ce0c741c9827d027636dc13a86c88277005c05580b5176a1e7c0ed813b1886182c3d587a4816b005c055810b0496270c10b9325076e09440ec89cf15362a8c54c8701187a02d43498691061e2f847b68a5283b300a41848279049e0dcc85f872b079a0f3c1d18407080a3524316908710e220a40ec84fe849f271c1278a7885130dcc811427986122b1439583e3187a101c20286910e4e2f842be8a528053274c5568ab50e0200a45f0425195be2ac43808c3d174a101c20282b90e8d093e38080b4842f042c4e1824b002e02ac99283b7042e09e42b98db715be4b7477541db94ea2a7c84b8ac08157042c00b81db03f20d2405586ed112a14b2110d3910491076e08581db0cd63faa108c66b0b021bb430c420b8cd61b4450441db82161d2c08580170f3e2a7c2bf812f14aa22cc558868910fa0f748358adf1fc211aa0d6c63b1c3904ee00b834314ea2a7c5608ab101b615cc8298cee815708441fb80ab1155042e09d8251021604ec1058789255d04ee08581ad15d604ec1bc802126763bcc2b881f723aa11ec0ed91e9231e0a220edcca10196005c57082e7158e027c3768423098e104c39941ad82760fdc00b810b15c2092c12781da8277005c085813114f62bac57089eb110e2a941b9820b15224abc5da82031412033449591e316ee47543db847b1182215c18581ad158e15fc2dd813b044219aa0d6c37309c6170a09dca090276102c43e857f0b7606b431d868d1a6a0cfc1e4420b802e042c570824b0c0a076e5758f3115e647a4110872b1e66362c168819b07e6076c529410b8216082c128d33b01ca3abc9ca81ae8417042c1bc933b062a0fdc00b820b1b66100c12a8363048f0b648a6420b82160fdc00b825115ba3f041278ae9062a0fdc7f6933b041616a41478393240e32846db82470dda1ccc0898c41021e483c44e863284a30f64085424f8efe0f7a0d7c2e514be3aba0bdd3912369042e00b817b021606bc7e0878915662ed43088ae90a7e04349038161048f36dc39992b50ba906be085817b002e06bc5da86111e6214fc086920702c236dc2e241af82f606bc3c48394835f05ec1c186111e6222cc45a8689080617c4637410b82f6005c56e879f266e2a7c37d90a5151614fc90385f10bfd020e08681af0216058404141af8a7e17c49038b1080531fbc01488b282f7005c19e834302f6278c56e8a7715422b0c06d81af15663f046218db3210e1a4c4b98f5b076e2a341b3882b134e242c3618fd7198a24342ba85bc835f0dcc06d8a5d1eda396418490870ed21d543b090bf1a92251c4888935079a0824003810320f905ee00b833d04a205ec1e28bb5004e093c205831d050a338c13e81af1e462d720d7c3c5035d05ee00b833d04a20eb411083b7210e1cac0bd8247097905ee00b833d068609441d683b71e661cac8438bfd02f620e4145896307750ede1c083e70816282418e8de719c626fc5d68119051d0eb612583430e8a0bd484383ad1eda39643b4875512c60eec145839106e6271c28c8552851739648438f6d0ed2258c013828b076d0eee2a78552876f1b246db8552875b12f489e81af153109461a189df14ea2a7c560825106e60a2a127c3c5249649a45428a6f1532352406d824e872329c41b98a9a82f705ec556433d802e0cf456e8c430d121a342bf86ed0cd6) (ReplayFast.packedGroup 6 0x4cea010c0430052005c05e802125a2106c1fb805511d6104c01a80de804319ec652885f21a2008402a8ca106f223ac9c892e51f7a31c447088091fb900a60108059005209040d3814f00ba37fc0f2405d808623cc33a805d07f20c240108241040623240bc836f20e6032c19d402980b200a4021867500c62d1c42e867523fa23cc45683fb00ad018e1268b4c80b302b4031838500b206f40d3857300863bec049406380b2008407a8063021605ac54b406381ea010c0318af0821703d4021810b00c62b32085c10f008614dc2ee810b00c62a02087c0a3155503d607a810b874a010a082c383006d03d6021802101ea2a3454386fb0ae621647a386e881eb010c7a380f514e229b453b8f0114dd03d60218f4701ea2a845618ab30ae60c2412e8e8881eb00841e2804b008603d42eb85dd04ba486c56286fb0e4a11ec95a92cc81eb010c37d88f30042080401380f515362a642b98cf31de64bec18383110a72036431d864923fa188c2fb833f044a1df422b8467093a229442d81490ada23cc2f48d9d0ba200d40888ec7245103d610086fb040614dc3928723155a1edc1848cd71eb23d7c31140c39fae17da05ac6911fd102ce91685c280ef1a3416a8bbf0c7a258202ac37926760fdc478802108c611341808cec8087010c02a831506f202d499d83f711e2008403b87cd23ae22b405981af1bd20ed205ac3f711e247d47688a1680ef010c02a88f1062a0de499d8ca107ee008403b81af00960774089913b22a64b941078d0300d60ffc01c88ad0da621048f984d280ef0de499d83150042087c36983ec80ab010c47880550f9a39d4010816b217602d402180551c1601da05cc70118fe0cfc3d0407782d623c43e68e7500b2008403b80b9218e2b347b98af88173326c35b8db6816b010c02a8e0b11e21f3473a92dd00b22b042b980771dd62b7a03bc7cd11e200841da8e950eda1c2c6d2841502261ad4701885d10be087420c8de900d23b346254055808623c4010816b00aa21f41f3840b14120c741c9878900b22d1c6f389bd10861144180828f03e607b48c28c19024a061c14a87ab107e319403b8aab016a2a7a03bc077016a2bc454b8d6715f102d613a841c80ef2b745458d6715bd0156021816b004242ec03b804302d602d401081a101722bc45738a97218e1bec02a8203159a15fc7b440b9816a008403b804302d64aac01081a1110e326c3468ab313a62a1492586fb1166429440087ff0f321edc5df88c112e6215c0c98620816b069c0a7804303de01dc00d8021048202d4265867f037902d66b3816480ef0164021c01703ca07bc03b804306ee371403b80b92676084c1bc8021016901de05c801703de069c0618449046a08a40de863b0ae601dc6628178818702e400b81ef03ca0ddc6e2801700420b8414040b9802e0084120814f0172010c0d38203000a0e1439140b9802e00841bb80ad07ee4cec4e688b5080609541238462815b005c0a78021048207946ff81a680b31bb447880588087005c1fb8180804300840b580b900861f3405680830c0a03d2056c8f10f0a1f343ba84cd015902e647883f7071a16145d8843d034630145a6885f115a0d3410a8bcf01ca454a021c0830042010c478830307121e449c88e792339010e04180430c0a00840b5888706863bfc07a87ab169a057c0618ae706ee27dc5558af1159a2a0457c837301b6259405c8e4d16ee0ce42ca8efb06f9030e010816b0c0a010c07a87d506061e444788c2f1652030c3768461115103d6181879111e230bc594835d273222b485182e91041030e01083030f2223c46178b29008618140b5841d0c0a3bfc02180210ae60e041db90c308062efc96e885881730c341a540ad860623c420d93991c9e0ba42b58b290772293a038c1c7082a114a02cc5e50faa2d342308c90808701c4010403189aa1142010c02107ee438c01083f70062178c5018ca11fda48441584031802e00841fb818106ee00c40f781e501ca18140b284691b721a24133858719423fb408790dd2322126a010c0210063010c2f480ac804300840188017034e01640de8083002e045c0b2881507020ddc4e681ef02f20edc1fc830907e23e043c585871b7a2fb445a868908064b7c38684a30916219c2ea873f08f21304089835f1aaa13b414984d3002a09a41754059825e00c600b81e5029e0ddc0f78059037a069c0f38605010605941db83f90612371c2bb85750061016600b83770c0a020c8c783888063362c72c8304802f005c43c80290062495418c933a8063005c014853b0eb211240188637030a3282018c01700520de45b6875909e2160a014c01710f2236c0518031034200a41149255082e321c03b8ccd04c61ae435d86ef05ba11441e58b29005e146c5a08625088617244334031802e00a492a80208053005c43c8013002e236c01880c30052028c224807701ea09fc0d0834317fa23d405c857309ea170c02c40f590f2236c20b88cd1f86321c2a5881905ba04ac700849f0a05016656e8ac314ee18f469f40318062005a02ac5d90a6d00a600b887900260086643887911b6105c466854b00623f0c40c843105ee469c95f9358802f005c0108ae70052015402c8acd01ea328499d83790196084c04f80b481eb01540fc802880b301540148ca101ea04ea02ac02900422bfc1ec8af08083)) (q (ReplayFast.packedGroup 6 0x524577402f802e037c224857311ce028c010812b005e0db40d083730136105c77f8051039a4d7c8d3844f05fa46349c384010dbe2062017c02101be239c051802f0892191c6b180a30ae634fc86a8a7a805f239c017412b81be028c164812b06da38540d0412b81be1494440844911ce028c010802f0c8e2e4206fc017004204ac06f86bf031e05ac4f18aef15d62bc457480231d3605a470c8eb9174a17ac459819b12e201fe204807f1eb6065a0c7c017004204ac06f818183420dcc041927c82d7005c0ae80d1004617746a1878924f9057600b8bfd21522bf45828af7116a055c45991eb2122066c2998435160e25ca095c0df00420504095801715de01640a4d2190ebd050600b81a105ea415c11f87130e220a64382412b804204ac00b86052432478c755859b263d04ae06f85c700b1049e17a8ab681bf005c0108f2d00422a9455080171552358c323805880bb0ddc1b681a7015209041b7817900f2094c1fc402180ba008406f81bc824b16240bc410b8c2e3aea054c3810151037e00b81cf020a07ba06aca750f122ac202ec01700ba035454d8acb0342383c0118aac81ab017406a8aa103420dcc0b18a7681ab005c010805d06da049c0d083730f220c0c06f80d511ca105c9ac8119079643d46408ceb14fd037e0b1834281ab008402e812703420dcc06a80df02c62a0206fc05d06da008409381a101520dcc0858651024a020c53c89c70df24c1474d80df10b207f4797904f2122362c41d41258ca20cac8ed410b82c629d206ac01702c629fa054c2f920ad0176054805d153502a600b80210152030e57791d9135102a6010812701aa030c00b85d913be2b941a180a902c62a2a061c10b089202f400b857315ca18f48268b7709ea030c2cf410b825603468278125250a0344085412590aa215c092412b802e27cc5828af715ca1be435590910166139c42c91010d26063c98288d91342194c2d940d5802e008409380d5068617643088ae501bb277c0548a8a81a3214c37f80d081ab05043028021250a049c01284bb015204aa068c6fd06a60342012c017250a2b9454a8bdd0d561e3419b8f851a9245d48e380dd0dfa3bbc4838025054603520a0c0210166049a095c8ff151502ce00b885710aa009c09280b315c9049e00b8aa9153e041625d88fe81d3005c8238aa88043049c01081a701d204ac12040e991f6049c1b681050bae1e4449d830302763a3415d811916a603a49c8412b86da0dbc01b8178824f09740108165037a069c0a7812702560dc4224413b8606357c47d838100e209cc11d823718c200d49038ff2824f04ec010825d020a053c0b286f9037a049c2c98858824f0974010814f02ca069c0a08d2d0482049c49d41418276008412e814f02ca06f40d3817901b63c5c12086f91aa224ea09dc02104ba053c0d3813b02ca00145b3847b060e080c12087911abe16a427b881c8277059437c80050e4104ae00b83090371041612e802102ca06f40d3814f020a0db40958dc70ae215cc2f484bf087e024c25184a7022200542098bb68273102c1fc412b82ca005c194830d06161be40de81cf0e4a04ac2fb87cb059504ae00b88570656073c32d85a0824f0c0c1cb8138820b008412e81bd02ca053c0828017034e073c8278017039e069c74d80170df2073c0f38dc70aee15d41ed86230d561df2082c017034e053c0e7904f029e069c00b830d0616215c0e7810502f2036c2d18e9b0bed04963558859209e3a6c2a240218042045e54d8ac3002e2b2c4eb80ad8d7e24ca010c0170042112405680bd15dd043e04d8ab2815b008405684490c8e097477f857311c6028c69f835721aa0142056c0170042112447180a306ae3c0455d402f802e11242e385dd21aa29fa010c021015a00bc2ee810514ed00be00b8aef13c600bc08a8009022d00be00b8aef14ee036c875802f0c7626a2017c69d1395008612e80ad0042043c017812515f21be44fb80230d560f6c8278e9b157a16cc46c8859061a17dc24090670e490496017825d0d562ff48278e9b0152049437c8ef521221b3c2d9895311b208bc42c8c21093a26743c486e8824b045423b8a8e821f005c57b86f9021e21642b981178d3a02aa087c01706121e2455d410b8d56037a017c36d0342141c94a802f12750086056825d004103d637c880312d1008600b80f5160a27dc54083730bba008207ac0f502160f141b9893b08ee1eac37c833282171aac5fe904f1d3602a401085dd14f229ac37c8ef5212238dc4a9822f1a02357a07ac01714fe17741b985e9002e051424e85c7087d00868278e9b0d56037c42988550df20d4c38c802114f1037e8278e9b07b60cc42d940ad84ba02b205ec4bb0ebd02b6555801715422a8c55490911dea2d444e784bb16c626a45b3888d116a22cc3a3865b054a23da054c2030d56413c74d90d9238e16cc2fb839c81271a742c385ce80c74d243bb8fad1016090a02ec017159612ec56184f3214a2a1c8588e0f1559016634e83fc804300842d9403187ca00c2010c0db028223642d185ab0041015647d8303070201c42364043802e2c14578802994c22a5a010c85903e20c2c18685f6802f00840218291008600847168029002e069c00b80430042286437688f307de0fe4184844503ad00a602180210f9a02a2010c02900420e14002814f1b5e) (ReplayFast.packedGroup 6 0x188c022845725c2010a096c6f925ae00345fe8021022e397c98680f4822f1644499409b80522a7c013800d17fa002c04d86571351026e54f8aab0df24b5c07a86931a7a22ca013c00b004e00340148aa315be413c42987b51d62243c6004027801a00a45518adf13ce008c9698e5f209e2ad43118a61151e3a244f3804508ae0e0420592de8017005c014800d160a009c005801701362bda005c0171576005c57b86f921222b9472c824b002e2bdc401876112a21d344ca893d1b9e002c682409b8702095c113893d210500a604d8021001a00a4051812d0d7e164447381450d4e45440118bfd022e2ada0a2c0170052026c010800d014604b435385e11b5a456c24e8c22813700a4010800d014605142b784bb013604b201dc3830075026e00b80231ace026c5424145805215bc0148021001a028c00b8a9511c604b46b387ab119504b600b86bf0b222bdc4f38932822f1be482787bf1ac64dc45f9888d18f207f40b884331369037e06f83d50d15037e4c386f910063bd44b488290129035e7758e57086502b62f0831d0b520532014c0290976003477f86bf00421644056888b17fa2d9c63c888d054a26d40b880d726e603d2056c00d1546279c01080290b2202b206bc933155503462b6893b05ae1eac096405f8cc21a7479b4029801a1afc0108017160a24f40a288b3093a1a244f08dac804f005c0068a951552005c57b86f9160a200c848893d116622d40cd8d1b12e500962fa87770ada009406b90bd057a0adc427880b038e1c6a006c017005211240068aef01be0aac56e400d8052028c22480210b220344013800d00be24ca006c01701a2009c01480a30042164406f8ae50292005c125881f0892486498d91d30e4605440fe8857001a045a0a8c01702a1034601484490302034406f818f05562b820c7c0290042201c50240df8052019c01040d181be060401480a301a2112425d8e332702477a06fc6bf030200a405180210b22037a0c0c0170052008457e8807140a05220a8cefb02a1052600b802901462a540168151079e3ca2016c0170136005c4f9931b26221edc3dc862312fe028c5ee8725089200842c88abb06123d642414029804200b4014814915e2005c582859113ee207c056897682d7005c577881f23a63aa483f8c431b660b3429784fb0336284a0aec7c50c96222a0a6c0351b59052601082e30051049e37284e4805300a401681490152049a0a4c017005202a457e41278046049a014c02100522bac06ed17d149102d600b8aef111a0f5c44586570caa278c05a82db08aa06cc68f4029802e00b40148afd01a32984548402981a200840a48017176a00840148b35002e2aec57287ab0f1211c43bb85e30cfa2ccc5c4911b084a18ec2ad40d1804200a43308025002e008435f802d0b222bf44f58932805300a406880a915d5034606e802d005203440548d5315c1052652485e3171226a488d863b0cbd04ae71986410f5609ea068c023024e008425d888b0c76034206fc0271265037600b8afd015200a2059c63b14922e242f185fc8053008401480b3002e2bac577888b0c7619040128adc8167005c25d8aee805300b4059801700522c12059c02d004202cc06e85911116190471f893281bb005c59a80b3805a008425d8017016603745da8ae515761a345df82d512c21e2423840dd802e2bf43d580d791f61ddc012856d203e42f2059c01717ba2bf4013850b01662ed457288c10d1a36dc5df8857061a0b5434680b50f3223e2068c0d7029a357a018c1cb006100b600b8aab15422aa4010859101a2358c06e812b002e2aa43df888d139e0bd454c8f6d005a121484386a1116d00b600b8aa90f7e273c06f802c8257005c4e78aa90fea0bd454c40dd802e00842c88aa9139e2a8455580d1150603a42c08d630c76037485d86e50c35037600b80210b222aa44e78aa1150603a46b187bf111a1afc06e40e99ac61efc446817104661fd402f864b122e0bc4532882c81bb4ca401640d1954a02a400b8aa1139e2aa454180d1176a2a7c96980e91116223432b8201122d034600b8aa515520084074888b016718ec012402d82e21c8c63c82a50f9d00963bb85f5252a4aa4025880b04ee383417d80148043005c0108025029e00b416f81e5002e073c0de8b0f089100be00b809a805b00940a7802103ca069c00b81cf19a60fe400b81cf05ea29841204025802e00840178025005a2b04565873708921904313402d802e0084012802f005a278c57791d915ba2a845758ae90bb20afc74d8fd7111e38640dd86230186112405940c38ae60982059c01715d62bbc44589e30bd608ac4c28af1260a2e948438d1f00a30b440db402d8042009401780510166030c06884490ae6191c8268bfd209e222c01687bf15c1034600b81808187005c02880dd01a211242ec91dc8167005c010802f00a2009405981a106e6020c53f40b3802e2b94059844902b9009600b802515962a6c0108ac7005e008c1428d7a804b00bc012801701850096010802f00a2050401240dd8c8e358c4f58ae10bb20f4404f4025804a0084017805101a20d0c2ec861101b9009600b8021005e014401281a106e6045e3088a7e81bf1bdc82b40b38bb2171a012c017004200bc0288ae50bb21814059802480a3005c5548a9f213e2a92017c117002e008406f8449005e)))) (q (q (q (ReplayFast.packedGroup 6 0x60400d8e32800f000407381e7000e1db43858029176a04841fc4029837a0bd418181a70302079c3b683f9062600a45b44001800e079c0008ae700ca030c5da8ab101ce2b042b981490c8e1db43af87ab0f361a2418e83b5230a044c0b78c4a8187277c0a48a9f03ce030c560810b01a7191c2b983d10b4101960008149153e079c003876d0e16039c01181211561000600381e7000205140b980d301ce057c2ec809f01b6059c03b806500f1034e00081e7000e1db438580e7264a2ed4090808c818700fc0f34001800e079c07380d3027a000456689f701862aaa09ec34305421eac71940d383ce001c06980e70eda1c2c090cc65024213540bb808f0d6604f2069c0e7030e2ed40f380070eda49642618aad036623fc00087ab0b0e109430383b48003190434680d3260a000416d83b2830f001c99281e6827b1b94632858709aa00540a9849b0c66061c288813c82170d0c26f826481cf079c01f800781ce042c00380e7103e062457c8acd028a2b9c4fb821715562a5c74d888b111e0aa40dd87531dd61ff44cb85eb11b220dc4af90328313001c5da8189000e2ed40df8277029906fe0738007176a066c47f81bf04f62a8c14f8a8284f717645ea8e5f04f62a3c3c4899714f2036c21d832484f719442ec847d04e9087614f8a6a837f2ed4542829f2181066e562829f150d001e0738007021706f40f78181003623fa061cf81001100a60fb80db190205e2003c0e7000e2be4566814515ce27dc10b8aab01c23a5c7eb8abd1d36087444783cb0376248c0618de50101001e00380e71c1e00a499e89df02922a7c7a788b50336042c74d893112721c244a281bf073e1e248e080d5168a491a085ce0f073e177406a402983ce1e14014814d1b9e2de420181038dca161c8e0805f01024b84221911109da12b424784788053176418180290ca21b9444783cb0103102c3c4810a800f001c54f814900462ac2003c0e703ce1c5c00389cf153605cc5518a990ca2176447f83b320921eec3488e07008f20a45bc4007808e008c0a6815f0bb2362c72c880501021c9c3b0894b126e24540034047955a06cc04684c313a62ad4982870105b61a4413d888f16f2260c3aa81bb05a24a9442c40078496011c184824b02c6059c85f82891a920f340818007041109ee72f875304f5081e31d8fea83132b7c14f8a8a81cf081c0f3818901ce49620c4c207176a079c073827c82971a34320859d177d050e3c4840b063a15fc3728d9b1b7a0ab4386844303121b440a18e2f0e65039e2bf84970f06178c88a810101ce2884748909b1d7a218c253875d029509f655a8279853e2a12103c1e7026b15fc3c28497026a178c103810104f23af4253939081cf15fc2f380e71d22314a13dc9390b6509e63c285b91d221f747ea8b570e7509de6c5827596f22fb42208d04815b02b4205805f095a4b82093c31d024e1b9411d8237002a49dc102815483cf002c13a86bf034e053c0c081e7022e008213ac00b03de0604019827385561122019c00b006609cc010419588160c743c48ebb0782379c0ca845084e706e40f282e306ed09a602f92e10ac6155a059c0230301017e18e91c10b522762019c00b029e008402f81650016053c0c080210166330200bc0170065070600b81c084cf005c35e4261802e1822129c0170d01094600b8704849f005c214424d802e350a063c017018d091e00b8470809b005c0264243802e25da11ac0171d5108be00b88e88457005c62e4229802e42a2112c01722b5088e00b858c843f005c93e421d802e400210bc01724ad085600b90448423005c98a420b802e4c6a101c0172195055e00b815683fb005c6bd41f9802e2c7a0f9c0172719076e00b929c83af005c39b41d3802e47720e8c01713b9073e00b89f08393005c49e41b9802e0b7a0dbc01723a506ce00b929e8357005c92841a3802e47120cbc01720d9064e00b89f2831f005c0e84181802e073a0b9c0171551059e00b8a7e82bf005c5654151802e2bf20a6c01715ed052600b8ae4828b005c582413d802e1a1a096c017080104ae00b87e2821f005c57740b5802e1f6a04dc0171529023600b8aba80bf005c2bf837703de069c0e78745000a0044719802307f21b9471986f9198218ec5f6868924fe18ba013c7cb0761002e00b802700162bbc5508023021d009e00b800b15de0034574802715d6000c5784027802e009c0058aa115de149c0118ab280871e4409a4027802e009c0058aef15e2003466a8eff097622cc445860b0f41009e0138021005b23ec02f40278016009c56e40298d1a04aa013c00b15e200345748dcf00160034550801715de2bc466a84bb11661a4c05a400b802e0034014800b0892009c57b8adf0c820232013c0170016028c2248029001a00842c8802d004e2b9400b8afd23d62ff437c921923a614ac3e08722804f00345fe800b014611240108591004d00b600b80210b2200a40058449014600345fe802715ca149c55d802d02be190c1e78cd702ce04f40b98a7f019640d451b851b0c1100b6010859100161124051800d17fa009c37c825910be2394016841721ca165c13181aa804f12ec7198932801700a400680210016009c04d812d15ce4b4c72f8023157a1be496b8bfd00861be442c92d71cbe4b4c311897f0b22436c75a40458f122a02021c40b17fa) (ReplayFast.packedGroup 6 0x1e2c00e8106807704bc2624011807605cc008816706e6002c000814d02a2091c0a48051013601541b9802f011a3cf42248f8102be0dcc0c98cd700f2016c3f384f880b70dcc66b83090326230c31187f318fe15e4775405580a2000401d814d0292090c5da827680a300ec0b9801102ce0dcc0058149000205340a8824700aa11247c0815f0702105c08c80fd04964b7c01784570e1a1244046830919ae016c0288297079a352c71e81f7212a1d0202dc4490aaa18fc36b81b50fce141441282ed0f56112c053805a80a3052412381671f02057c03c8717032617ac367862312963fac31d81910ed208b40284079832601ec347820712910156125803b02e600440b38373001600040a88149048608a46db8043011e0762028c209019a1df201dc03b01460144011802f1561014601d80511c8e1122028c03b089200045708641005e46a201dc001048600ec2378aa2807701540528001048601e402a80a500220f140058bb50002063c121803b09c229e42ef814b0dca06541e5888f111a19443d58143158900ee1e287ef174a22cc3498691007605a472f84fd179a0142052cbb50002090c579805d853e2a4202ac0010486004402a837314f6000c53c40518bd625cc4c2805080ab0004121805500ba01e60018ade80bb01540058011000629e42ef80230296010c55a4055801600440008ae10262008c0a58ab70087102c02f858725c213b438680e680771a4434986c70db625ca008c0830022028c0d0800b082e0e0c2c58f3f261203b200cc023156d00460418bb5022a03543c480010486020c5da92af21821fbc5d288b308063b2c3498dc9058225ca003c001025e002a000c0190022000402a81c5000e00968bf85f3034d001e008801900aa23ec00380250041006601d8181034e07bc00c8449005e038a00cc03b0002004400c81c5034e0dbc0bc836d00861db402e83f9063a0b1c89b86e3101249ac2578e2680bb00ec0088019034e01e41bb40438076000402e80108077004400080190342028c0008011003206841e2836d176a2a6418e8257226e0914935871104b5006699280a88023006400880a3000215bc01d81c5034217ca00cc019000200440518043038a06841b78124808700041b688e5082e00bc181935908a6068c0bf86010b123b342d64019802200bc05184490032060407181ee80330004008802f01460684472830326b2068c224836d082e114c0bf82610042046407e804300324b82008c01101de069c000836d006e05e41b78241014a069c000836d006e05e41b780c7048103be008800106da00dc1e280a500020db401b83c5018f00842f0856d127604cc09d82d70a3a0aec09540a58ada17a449d813302761ce416b40498b320682008c0a506ee07bc02480c701de1a34008836881df00040d3817906de09040f78181020612f41de8e970379031e05280c7034d038e7c883f8818f0ddc3c483f902c601e2024c0a5034e0004010804902f20dbc12080c701c61e4409985e30aae2dcc6d685630211038e97080b30271031e0d3800102f20dbc120808f8266178c6d687330b5203b4077866d0a0101261b6810d1ec6179c6b78547018e1a1404781a5036204dc0248d46818f3d8c399810d0f1203c41fc40a58252038c06380e3000204a4052837302ce271c096834301a60e42071c0a5025200041e281030b0e0db418181350f0a04cc07184430226044424580e709da4e4400a9273047618ac39d8293105e0e8209ac2370419038e2c380e30e661752081c40b020504ce25184a727224b82096c001026a0f12094c7890252058c85d41298002058c0d040c7939e2aac0b98a9f018e12e4159410982261a12052c0a5139e2aac550817316a22a7c55192d71b1609d407ace071cb203d2052c021014a00041e2879104a2102c13440a580020db40868f630f1204a46b7854727223cfc07680a501c61ccc31c801504c20c0c0d18d4e81c7058407881a1153102be3208ac080c71e0c2f18101092e3fac0c284d90ad20982000c0e3000200bc05184490b1202bc031810902be059c7c081488213008c0d98aad212e29ba073c4a31cd9038e00081e714860962031c0630301030e3238d3e80c70fe40d38179148a06f2003c8fb039a0e0c8dd8007012210540848071089e04cc1808183058e04b2003c76d0e16202c00a87651c4e159412284af108e49ac3ee80e3026500060f380070eda000406186a900c6039a09ec41f189d039e2b685e9095618548ac40c3876a079a018d0eb0301001e00081e701ce001c085878311f6030c09e8031009600dc0b78d85222100c606185e900ea1e0c2b688fb09ae49bc2538253002a0bec018416f91f632140e68843006904f606185e900ea23ec0c683031abe094c0e58f7f0061042e0e388fb0ada1aa46ea40e78002079c03a800701ce05145558abd207e2b32073c00103ce001c0738173011a01d40af857306123bac0a640e78002039c31d810b15462a644e7863b0243222c44783d5100a25e2085c0291a4224ea073c00103ce030e2f4856d11f6390437581cb006a1f7417d8122813b23ec3b6870b0ada13bc64c8015038e1a8c3788667013a1f7480f406591161e8431d8630800f000400381e68053008c13e400791f61a746ce80070cce1f72003c8fb0d3a3674091830101390006003800103de)) (q (ReplayFast.packedGroup 6 0xdec18a823d1da204cc005849316e636b479381130d0a14f4766863b05ae1344267818f04de32bc447400b8002178c18a85a902661ccc6d64007864e0006000800b000e010c003800b000200a41b681a70302008430e939104920c740114001800e06040d3800b0052003400088e7082e1124018836d0d4e435400988d102f2009442f80331f8609045b881bd18c24b7c06d84ad0e0643aa006c00700160034012824102ca00040f283770fde002c003837700520db41b488b50d12100c00e8119240d00360148007000200c401e800c806300840058007000206e420b836d00620094120811901fa00a4353801c8063001c0c08029000206e40f281650fce239c20b814f0f7e4d7c17688268053001c01880290016010e99282410b620092018c021005215fc00580070c0a3eb401282408053001c0c081ef00521124320802f055d00a60038165000206e4003800103ca0ddc3f780291b6e07ba014c00703de060401481bd0ca20abc00580070f12009402182408053000400380290061011620b8cba8067217447386a711a200045dd85e10b9a152440c810105ba25ac7ea402380460fe2005c0070016069c059802f07f1002e003804503ce00cc00583770e161dc42f484ab182243cc22f8da30ece1f9424a92072222375c0f6404583ce00cc0008007264a0a02019c001000e07940b2803306ee1fbc0058181008a296445940458002001c0f287ef0302161c34e86e503c21c040324033800e00cc0de80010016069c0c08281225605e406d831280670004003800b037200cc2bf85e101ee011425f840b0afe17840808b0b0a6224ac85e8ed7002901163c48033800e00040dc8031825e0a0200cc1e11c65002e000800700160a040d3801902f200cc0de834301b600c40f781810ca2063c6978194806300c437240338002001c0058281006600a62bf8001000e07bc0c0831d0816078471986e5028636f484090950bc60cb200cc001000e002c006c7890501002e003803303de069c0c0800b037a194404181791b0e0fe47c080428017001c1de8032800f0114003800b02e605040038001001600a40a281ab00320032026c407012901266c48acc80170004003804906da002c0d083c515561e242d8822b1531002e003800b264a08fc010861d272209244318b7c8093001c006800b264a012402689cf15562a0c02c87f502ba273c0008f231f52080c7e8864d122d0136003800d0b6201249928001009a015402d8051159a0064934405b9b1229c202ac007007e0032026c00700b2002a024c007001a4c94000800b154a42cc3c48a7b00b2014401f8ac68033102c79c81750031004671980108017002c022c4170146001c0f4885f19760684362800c8053001c992800c8017002c5da802903424af41e24029800e00340008243003f3ce43f288b51166100c344801989561dc468b8a27018900463af8ac080171814003c011005e001c0a28001045222cc008814d00160062008c007002200040b9808d03560c240224019828a0e7c13a814c802300a4000800700220064114814511661a2400c8145116a100c00f4029800e05cc0468309005201162248001000e053400886a7042a3bac24e85710ae617342f0815e8053001c00080110452051445988b508061a2400fd2e1003e481c00ec5e902661732005c5330429001e003801100162a8c1b98a7922560682003c0070052007201dc5e9026610fa014c00b00220dcc01d80290032011201dc00b0022068489582508017001c005803a8053000c0034019882222047a6400b80320e7c005800700220004026878900522be453c804900a22b140568a8f1e6222cc0e082330d2e209c39582ef12e501462b980c280931e2453c804d15f2279c35f8231158a177406d8e9b00a2250c9bc811d01fe17a4049402980321e24008800b009a0e7c00386bf02d2012402a8cdd02ba00a454b8a8113ee0004138863518fe02e418680d680531fbc5d2890511661a5c4b982d10e9221545c785b312aa00a202ac011000e006402481690f12002c02680010dca161c34e8231000627dc54b8a81159a036c70c8e9b121616cc46c8d3f0c7618bc26d8635196901460b48e191d3617aa024c40b063a3de465340198032001c01dcaa3003b028c0018aaa8033001c0088019004605a43168ab5003a33740ae85b3129a17ac4b886bf00522af447384170d4e23443f287af1252418c8b840298fde2e94459869700fd0076224802300522af200cc0190016001c0088001003a2ad41088309007a04bc25a401d84960574011816919ba18b40018abd11ce105c35388d10fca364416289288033004434e85870bda006455a82110612023c25a40198892001c01180031579001e0008af3154a001c0d08a91001600641cf804d0091001e0008aa50022001c1b98a7b007a000455289eb00221afc010811715d5001e00e800113d62a94008800b00462adc01d8a7b000e383c06d80d30b0e1b941c0840b25be017c38684ed040a12b40d684788077002c01e8010803b00045528af30022175c00e81a115220064005839f007613142bf8b0b202219dc7ea8bbb00930a7c57f403b80020074008803b05862bfa01dc00115e62a9400e8019073e017200ec001154a004400e837314f600f40248020803b0044000800b025e000401d8397039a) (ReplayFast.packedGroup 6 0x156465584ab033a3e4a018c0010146024c0548031010a2f3406380c50ae6191c4d4807d0b3d031656680c51559031e04980a3006201642c38243031e030c385877125f201fa061c9a9244607f48ec81cf0716437a018c0930062099c05cc001062a45f47d04031812602a40518001062a0de4768803122fa2ccc014867d031e3b34894826b240902ae5568ec50ebd02a600080a301260e3c18a82870152030c25d80ab1116191c05c89d7159a03163fa8ac6818700043b88db121e21cf2055c00101260e3c18a817b0d5e02aa054c001007e02a46ba40c180021c2c94640bf8eee202c4f48e0d032e0bec180806f002a147480540a38146097404940b980023e2455940a381260264050c0010eee0c541bc86e3028e12ac30280a10976004489d80eb0d5e150a050c0010e160d6c050409981ba024e04c80930146014204cc0510132029c05c409980a2024c04c80b900af00044738c2700d2156403680568173024c0288099016700044738379082e1ac422680a98796488a02bc6730ace17d402b85c90dd5026604980510132028e000814d1916089c1128be08133026402880a3014f00041bc80a581f2322a051c09900a20004224831506f2046c76880790ab102660288093006700041398adf15c200cc56e409591ae0002049c05100d7000447284171916309c06081130b2e3182028c00100a205340a2800d045205445d284030e52118a02fcdb702910076000818f00d200a42ac400d801a0144046806500020c540a2814d039222d400e8d0480a3014455e809300be2be457f863504e2222c4469171196a1c041d3860f10b1017e000805100be2be40068535152e2af4032806a80bf003402f809380a2024c027824281270004028800d0a6a2a5c55e8af900ba01ec035c001159a0de418a89f701c2088c447888b07960f541e9813f069a2d0c06581f70b4e1684284845d10a616cc0f1891a80cb000447583790a6a1e0c032804b012601ac1fa811f2712122c9c884a109a5024e000853500ca012c3c188eb11f61f742ac84390246125417d8f2109a501ee03d800111f60de403581cb0cce4e24191939080f7000429a806500961e0c47588fb0fba156409184390cc6125417d80990a42150440e406580020de43c1831501e60a0a02ec00106f20c542c08ed10fba156424c86690e690146000800d00a20174032807b06f2023c7b2920704ce1cac02d84b709b9023e896800080f7063c03d840300ff000418a837900d2156403684631e822ef40898c3f22a608648aa407b916a2efc7c7406580ba01440068065000214d418a8379006e3d940ee92070886099c4334065800214d418a8379083a43b41e5813f069a032c0d7834321d501760278051001a01740c7800106f201947b2807b00d300041bc831500d20fd48e690e3232501ee0008379062a161c2ac872b08060d94221811109d6039a032c001231e0c8202ec051001a00041bc85350b0e1e0c0d48fa50096077451f84430916128c07392890e76134c2769129108202c2028c001001a15fc02e80650bc2176c59e806d0002125c7f5805102010136000857f009901960068001062a0de4768855900ca01e60008feb0a3e14b2032c001191e099c7bb8a328043001c010405f800214d42bf831506f23b442ac87dd093211cc13384dc80bb0154006405b9b7e0002026c5e10099015600084971fd604040148051941618ec690404d8bb62cf40368558808f00042fa82b480671efc5f984c91119008e00390ed02da43aa006c033001a057c04680230002043c0a68145008e08a445c9082808f00041bc814d021e1be44018805032600dc0b385dd0bd2042c02791f30ae6013421780d10ed2012c966847b0e4a393421582a70bd500ce011800d00662b0c25d875f009d00ce006802300662ad457c8ac513ce261c0238af30fea013a023c00113ce0de401b8a79009e00ee2ee85730c8e43ac97d80cf01b100ce01186bf001a2ff40198acd157a12ec37c83db1116191c023403397fa008c00680330076037c027c0010b0e17a425f91f3087d00ee0008379049a00dc0ee8c1d0096044c0fb8b9d08f617a48f992cc80672ff4011803301be00ea023c6f925ae222c4468e4d07aa26d423f85b326a2013a019c6f9004b200c13a4023804a003401191c31599009e0138aea804700340198bfd00462ba48ec8120804700340198bfd00462b7c21b8ac48047261c01180f5267900ce0d9929a801b0034019810f0bc2010c0a2814d0452308c77488b2808723ec000857f0bc2176c25f80432722104c3528c7b243e1454339820f2409010e00088eb06f215fc2f085db08c64e2403680bf0a2a07ac01a40338066000480b8af0806700040068031062a00cc1bc827d00863e24574404380022ff43fa857f0bc2176c06f8043080647c2021c00115d60de41e3938880670034019803d80020dec2f0857f097e0c542d4823d006a005433980c91b5a15742568447063500ce00680318afe1784330865f0b6a1a7425f843f241e12a46b684e91f6d00a63348c2a801b0034012c08d028a053408781c90047000418a9083116a0076113840308410036006801c80431904159401d804200045fe831506f212ec77f89a9003a22345748af115ba0f541e988030caa011a010cab504f22af200ecf890001003600080e50bc6))) (q (q (ReplayFast.packedGroup 6 0x2b0c04f8a8680c300340598037009602044d4863b00c20d1405f4061816602840404037801a020404284bb111a26a40b88d71001600cc1cf87790042383c01b80230cb21b9405a82970156054c0aa880b0e223a7c3e18765095e018406840c580161b9405640c382a61ddc87f93431eea12940aa40b381ba020204fc2010169022e0058033001a00ec3bc802101b2031406183030116032404f80e109aa23ec30b817c8103036c0598eff0976002c1cf888d17fa26a4325864d010103a6005839f03362b32059c00b0dca00ac056c0331ae62d6c066402b801600bc01540238c8e008c445402b8976002c0568e0f0ebe002c010803300761b942c3802b08161b2c20680df0c76049c0c7402b80161b940154081816a4b5c14e8ae915e247bc8b8402b804200cc2058d73010234dc08c80b3051d008e2b9864700160e7c447859f055200ac284802281b700bc00540b7807622047d084490042036412c808303fe1c5428780fa815b002c05b840b015a097c06f402d8016030c01d80c501b200cc2bf800d0dca00b433484eb0156379c31792270d5e1352056c033081602b406d4007800e2a1a001cac500062b32003c00701d100060ad800081cf0dfc00040e583860002071c2e700010386341800081bf118c00040db84aa0002058c0b1000103664db800081af42ac00040d5868e0002069c559000103460ef8000819f04fc00040b7816e0002066d2030001032e7bb80008113022400040c9924e0002042c0850001022e0458000818f0d6400040c5847a0002061cd15000102ee8878000816b001c48b40b385fe0002057d1f3000102ae1368000814f458400040a5a252000204dd1f5000102667b28000812b001c4814093934a0002047cfb10001020e768800080fb2ecc00040799bb20002039cc270001015e5de800080a70de40004051862a0002023c34d000101161aa8000807b0d3c000403b862e000201cc3eb000100ce1f080008063086c000402784260002010c37b0001004603989ea801b1e24005c0010016008400682f300ae029a006c00d000200441b6800b014a0082006c001002200341b6802700430004005800d0022008420b809b06da00c447382f30d6208bc1cd40318022003401080390016026c22480930c8201ac6b1807c8043000446b800a801b0004005801106da0c546138083001a496c000800b062a011404185fb1916089c010810f029a089484140218002002c18a90e5184e00441b684170232481c38380830bf6003422485e900621b2a006c001023600040058315008a020c2fd8c8b044e105c8728449007a4e741318eff16761f9401987490299002e028803b088a00440068047007600841b6818f001600043858f6500fe481c1cc400b800200441b6800d0016008401d80471eca063c00080690ab201fc51f920727221c340294047811e01e201dc0010042002c0068011012a02bc04c809b0072011c042803b00b101f653d8375152100ee00680ab00fa261c5ba803b001102be000912d012b003400580210022090c03c80c3013501e6000800d048600441b683151e7e04349c784031806174a010c00100220db418a8ed1004215640468078812315fc2f08b3c811b19cc7f540798022002c010800106da009e18a8ed10ab201e40144021801600440108026808f026c435837506a1009e023809a80432e84000400b801600441b680830042000418a85a9011a024404a402180020044005831506da15fc76883c70479002e3028001062a020c006824300220db4005811b0f16086450d8c3f231e3c52005c001001a090c0e98083043e177c5fe8021049a396418a824b0b520234291800b03ae0744402874d0ed2262c013810f02a208a40ab86f9183e40dc19a8724804f396470388ff075e009a010c68d0042093a04fc8090abe212a01bc0010472377a006c00d00220db404f8001062a00dc02186050146024440484b30d4a0ed468c92072276312a04fc00d002218140a3809f0135028e00083150441027e00680dd0141026e04d837502cd011e000838700732a341ba8a76806b000433085810bea011c2da85b70926484200bc001011e012c02185e9021647cc9668035002e146c894825300724b1a01ac0010bd2042c8f9808f00964b3447d8d9d18f600d49c88bb72712121c51f4099952e0dd45404071811e01c42d4808d012b000419780ba81272a2c1ba8a74811b00044ec8542803f1abc8ce401181260044362801e80230044049801f0002043c2d2809b0892064c3ca81e9012a1974599885b02ce05240af834103f218f404f8573019e08040fd80d8803f024c0468011003e0512046c0a3002202640a2808d015e057c2b9810f02a2082c11a8db307522162057c09300220264054c15105c60512051c011013202760a8816b0289026600880990126023404e8001062a1c2c944920504ce062a04ec09d01450266008809902be05140468093015209742b9810f02921a3431e8bbf0df60eac42c40a980b2028e0008777062a0de4371858f010e1814051911b0bdd028e07887331895021e0008379062a319497c824880fb275c0624073974635c2018c647015d004600880930d8a00c2008c093014600c40038449010e01cc059801080e7000418a8379228e388a018c0310146024c00080b500e61dc438581db13f6) (ReplayFast.packedGroup 5 0x17a001c05d000d0006003802b0006001c0058009001a00540048591000e002c2058000801b001c005836d007600cc01e80cb00210026001836d000e002c01d809300661f7401e80cb2011000e012800d000e000c0638bcd001e009c004804900120574005839f033233243f48171004500260048ac68057002c019800d00a6024c067809905a62f92013c00f0006001c3b680c1001600cc385800d00a6102c067809921ba05f200ac03b254600cc029840b0126033c066801517ca4b24013914d059e0a3c22583bf033e03ea012c003000e0094005803b0dca1c2c03c858f004e09140fa828d0ee2206a012c00700161db4372870b007601e42c78027048a345c4fc80c30eca00e46fa83c28047339c05a400f800600fc0034009801a13140044003800e000c2c8800d001600cc03e80530126033c04c80408007001c007800b073e000c01189f715f218d41218aff04e2222c8b8823112520574673864d07d1008e00780070e56100c000400380062b1a000c00d001600ec019807d00a6024c067805701be011c074801501a602440659139004e02c42bf8001031e4d0200ac06d0062023a008c6e50b0e366a007c007001601f40088591001e177400486e5001600cc0068551019d00260068bcd00160e7c323857321da0024445846503e2142404a4011800e002c03e80e9001a012c026806300aa001a007c00d00160e7c540821d14f1001e005802f000e0514087800b073e003c0a881f9036e08d483f8c431b660b3414d81d512b5003e008825d000e05140068167001e057c2ee800b073e052403b800f0022002c372800b00660bd400a4011800e0534003810f0df20514005839f0049003e005802300560044007805a802300ac0038011015100ae005802b110202b405b800a8057001c0118011028a08a40154023800e0044224809c80230044011808b00b5008e005802f0022001c0a281c90086008a015c007029a002c1cf88b30d2a09d2011c00700bd004600586e5015a002c019803b0042036401e802d0111003e019803b004203940648b98800f036c011800f002200ac4d480450c8e001a022c081001e26a4011800b0dca161c02c863b0486073c30d91d8802b00340058ebb1ae6014c86e8b5b0089001e5668ac3000e2b1a007c015001e016e0058037807600cc0498053019a102c5f2813d16b60efc0738096802b0204011800b0076008405381591a6e04f42018015096618741b092f50485003e0628081001616043728021001e366c3ad80c8801f1604372805b01aa035c3888155001d008e040800d00160e7c0598085097626a44468d7102e200dc03080230c96)) (q (ReplayFast.packedGroup 4 0x19c50280e2801700140048011001a0054005400d8016003c00482f5006d002e000800b00060044133800d01720022008c00f00220024029858701461abc625810d0132289a008c03f0011003e0078001037a00240008003029e016421b81ee801f002402980a30d5e2cca004c00900e6044c057800f0bd21a9c7158012801f0004001800503c200242248e3303dd002600180050002003c00481b903c20134006400f809e0022005c005000600040f04009800a000c00081ef0032001c0028001031e06e40b283770fde01a40698029000a375c03f4007800a00040f240058002000c00581bd000a1d7c000801a800b0014003876d0e16161c04340078012001c0018001001600363af81bc801703740024009800207ca002c06b000600040058009000a38cc03281ee801700040058005001a07bc03d8008801b000400188ff0379002e02e80098016001c0048053002d002e00580090606008447d805100e1002e021800980060004003814f1aa607ba003c04f0002000c0f78007020a06f2003c051000e014c0418029014a01bc180801f0161001e2c0809b017619a4052400383020006005802f000200ac0034001800e00fc0038001028a000c114800b0012017c049808d01a500260018007006a0072001c0030002001c0a280750392) (ReplayFast.packedGroup 1 0xb00121b1400180110002001405e81bc800b002c0048e23102600040038003070a053c002847b1b2d00160058009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476229 : (runProg 6 (evenMask 217) (s2476229,get4 s2476229 0) p2476229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h52 h53 h58 h59 h61 h64 h91 h96 h100 h107 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u53 Z2821 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3942,Z858,Z858⟩,Z1532,(R u100 Z2266 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3144 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u53 Z1013 53),Z4031,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1710,Z2377⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z3318,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,⟨(R u96 Z1204 96),Z4165,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1918 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u121 Z2096 121),Z2684⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3966,Z895,Z895⟩,(R u91 Z1573 91),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3200,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1773 100),Z2411⟩,⟨⟨(R Z552 u140 140),Z3380,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u121 (R u91 Z1258 91) 121),Z1952,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3742,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,(R (R Z2140 u58 58) u170 170),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3984,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1625 96),Z2332⟩,⟨⟨(R u65 Z403 65),Z3246,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,(R u100 Z1833 100),Z2436⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,Z1296,(R u71 Z1997 71),(R Z2592 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3900,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1476,(R u107 Z2200 107),Z2765⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2942 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4010,Z980,Z980⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z443,(R u96 Z3297 96),Z443,Z443⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1866 53),Z2468⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1365 91),(R u100 Z2042 100),Z2639⟩,⟨⟨(R u1 Z809 1),Z3924,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1508 96),(R u107 Z2250 107),(R Z2803 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3946,Z868,Z868⟩,(R (R Z1555 u27 27) u32 32),Z2276⟩,⟨⟨(R u71 Z308 71),Z3178,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,(R u100 Z1721 100),Z2382⟩,⟨⟨(R u91 Z506 91),Z3322,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1223 57),(R u6 Z1924 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z682,Z3647,Z682,Z682⟩,(R u91 Z1410 91),(R u121 (R u107 Z2104 107) 121),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2883 u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3972,Z902,Z902⟩,(R u91 Z1579 91),Z2309⟩,⟨⟨Z368,(R Z3207 u122 122),Z368,Z368⟩,⟨(R u6 Z1077 6),Z4061,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1778 100),(R u107 Z2415 107)⟩,⟨⟨Z560,Z3386,Z560,Z560⟩,Z1271,(R u7 Z1967 7),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),Z3754,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,Z2148,(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2907,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z3994,Z947,Z947⟩,(R u96 Z1632 96),Z2336⟩,⟨⟨Z417,Z3257,Z417,Z417⟩,⟨(R u7 Z1120 7),Z4120,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1839 100),Z2444⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,Z1312,(R u71 Z2003 71),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z777 96),Z3904,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1480,(R u107 Z2209 107),Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4014,Z989,Z989⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z453,Z3301,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4147,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2477⟩,⟨⟨(R u6 Z647 6),Z3585,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1373 91) u123 123),(R u100 Z2049 100),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3928,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u107 (R u100 Z2254 100) 107),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3952,Z878,Z878⟩,(R u96 Z1564 96),Z2283⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4044,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1727,Z2390⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3351,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u57 Z1235 57),(R u70 Z1940 70),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1414 96),Z2117,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2888,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z923 u27 27),Z3976,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u96 Z1617 96),Z2324⟩,⟨⟨(R u1 Z377 1),Z3231,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4082,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1786 107),(R u107 Z2420 107)⟩,⟨⟨Z575,Z3422,Z575,Z575⟩,Z1277,(R u7 Z1974 7),Z2573⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),Z2158,(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2911,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4000,Z957,Z957⟩,(R u96 Z1637 96),Z2341⟩,⟨⟨Z427,(R Z3262 u123 123),Z427,Z427⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1847 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,(R Z1319 u122 122),Z2013,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z792,Z3908,Z792,Z792⟩,Z1488,(R (R u107 Z2220 107) u123 123),Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3101 u122 122) u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4021,Z998,Z998⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨Z460,(R u96 Z3305 96),Z460,Z460⟩,⟨Z1176,Z4152,Z1176,Z1176⟩,(R (R Z1902 u69 69) u117 117),Z2485⟩,⟨⟨(R u6 Z653 6),Z3608,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2064,(R u100 Z2676 100)⟩,⟨⟨(R u65 Z835 65),Z3934,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R u107 (R u100 Z2258 100) 107),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2855 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3962,Z886,Z886⟩,(R u96 Z1569 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3192,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z4049,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R Z2404 u43 43)⟩,⟨⟨Z538,Z3373,Z538,Z538⟩,(R u121 Z1251 121),(R u70 Z1947 70),Z2547⟩,⟨⟨(R u7 Z704 7),Z3690,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),Z2126,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3980,Z928,Z928⟩,(R u96 Z1621 96),Z2328⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1828 100),(R u107 Z2425 107)⟩,⟨⟨Z579,Z3441,Z579,Z579⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),Z2586⟩,⟨⟨Z746,Z3896,Z746,Z746⟩,Z1457,(R Z2167 u122 122),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4004,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z434,Z3293,Z434,Z434⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1851 100),Z2463⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1353 91),(R Z2034 u36 36),Z2630⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2235,Z2797⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u121 Z3132 121),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4026,Z1002,Z1002⟩,Z1687,Z2369⟩,⟨⟨Z469,(R u96 Z3309 96),Z469,Z469⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,(R u6 Z1909 6),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2081 57),Z2680⟩,⟨⟨Z847,Z3938,Z847,Z847⟩,(R u96 Z1522 96),Z2262,(R u53 Z2817 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,Z3943,Z860,Z860⟩,Z1534,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z301 71),(R u121 Z3150 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u53 Z1019 53),Z4032,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R Z1715 u36 36),Z2379⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3319,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u96 Z1207 96),Z4166,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3642,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2098 121),(R u100 Z2685 100)⟩⟩,⟨⟨⟨Z35,Z2869,Z35,Z35⟩,⟨Z896,Z3967,Z896,Z896⟩,Z1575,Z2303⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3204,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 (R u100 Z1774 100) 107),Z2412⟩,⟨⟨(R Z553 u140 140),Z3382,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u121 Z1260 121),Z1958,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R Z2141 u58 58) u170 170),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3987,Z937,Z937⟩,(R u96 Z1626 96),Z2333⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1835 100),Z2437⟩,⟨⟨(R Z601 u5 5),Z3470,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u71 Z1999 71),(R Z2593 u122 122)⟩,⟨⟨(R u96 Z771 96),Z3901,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1477,(R u107 Z2201 107),Z2766⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z2943 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4011,Z981,Z981⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z448,Z3298,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1869 53),Z2470⟩,⟨⟨(R u6 Z641 6),Z3555,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1370 91) u123 123),(R u100 Z2043 100),(R Z2641 u123 123)⟩,⟨⟨(R Z814 u145 145),Z3925,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1509 96),(R u107 (R u100 Z2251 100) 107),(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3947,Z873,Z873⟩,(R u96 (R u91 Z1561 91) 96),Z2278⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4040,Z1035,Z1035⟩,(R u100 Z1722 100),Z2384⟩,⟨⟨(R u107 Z507 107),Z3323,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1225 57),(R u6 Z1925 6),(R u121 Z2516 121)⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,(R u91 Z1411 91),(R u121 (R u107 Z2106 107) 121),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3973,Z905,Z905⟩,(R u96 Z1614 96),Z2311⟩,⟨⟨(R u1 Z370 1),(R Z3209 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 (R u100 Z1780 100) 107),Z2416⟩,⟨⟨Z561,Z3388,Z561,Z561⟩,Z1272,(R u7 Z1968 7),Z2568⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,Z2150,Z2753⟩⟩,⟨⟨⟨Z188,Z2908,Z188,Z188⟩,⟨Z951,Z3997,Z951,Z951⟩,(R u96 Z1634 96),Z2337⟩,⟨⟨Z421,(R Z3258 u123 123),Z421,Z421⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1842 100),Z2450⟩,⟨⟨Z612,Z3495,Z612,Z612⟩,Z1316,(R u71 Z2004 71),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u96 Z781 96),Z3905,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1481,(R u107 Z2214 107),Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3096,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4015,Z990,Z990⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z454,Z3302,Z454,Z454⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,Z1883,Z2482⟩,⟨⟨(R u6 Z648 6),Z3598,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1374 91) u123 123),Z2051,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3931,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R u107 Z2255 107),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3957,Z880,Z880⟩,(R u96 (R u91 Z1565 91) 96),Z2287⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4045,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1730 100),Z2392⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3352,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1237 u27 27),(R u70 Z1941 70),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z700 7),Z3668,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2119,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2889,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z924 u27 27),Z3977,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1618 96),Z2325⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 Z1789 107),(R u107 Z2421 107)⟩,⟨⟨Z576,Z3424,Z576,Z576⟩,Z1280,(R u7 Z1976 7),Z2579⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),Z2161,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2926 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z972 u148 148),Z4001,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1638 96),Z2342⟩,⟨⟨Z428,(R Z3263 u123 123),Z428,Z428⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1848 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,(R Z1320 u122 122),Z2019,Z2623⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R (R u107 Z2221 107) u123 123),Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3102 u122 122) u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4023,Z999,Z999⟩,(R u65 Z1682 65),Z2366⟩,⟨⟨Z463,(R u96 Z3306 96),Z463,Z463⟩,⟨(R Z1184 u32 32),Z4154,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1903 u69 69) u117 117),Z2486⟩,⟨⟨(R Z656 u142 142),Z3609,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1391,(R u57 Z2070 57),Z2677⟩,⟨⟨(R u65 Z837 65),Z3935,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),(R u107 Z2259 107),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2856 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3963,Z889,Z889⟩,(R u96 Z1570 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3194,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R Z2408 u43 43)⟩,⟨⟨(R Z548 u140 140),Z3375,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 Z1252 121),(R u70 Z1949 70),Z2548⟩,⟨⟨(R u7 Z706 7),Z3696,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),Z2128,(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3981,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1622 96),Z2329⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4088,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1830 100),(R u107 Z2427 107)⟩,⟨⟨Z580,Z3443,Z580,Z580⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),(R Z2588 u122 122)⟩,⟨⟨Z752,Z3897,Z752,Z752⟩,Z1460,(R Z2168 u122 122),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2939 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4007,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z437,(R u96 Z3294 96),Z437,Z437⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2464⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1356 91),(R u100 Z2038 100),Z2632⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2236,(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3137 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4028,Z1003,Z1003⟩,Z1693,Z2371⟩,⟨⟨Z471,(R u96 Z3310 96),Z471,Z471⟩,⟨(R u96 Z1198 96),Z4162,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1912 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1403 91),(R u57 Z2083 57),(R u100 Z2681 100)⟩,⟨⟨Z849,Z3939,Z849,Z849⟩,(R u96 Z1523 96),(R u100 Z2263 100),(R u53 Z2818 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1549,Z2268⟩,⟨⟨(R u71 Z302 71),(R Z3155 u117 117),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u53 Z1022 53),Z4034,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R Z1716 u36 36),Z2380⟩,⟨⟨(R u91 Z503 91),Z3320,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1212,Z4167,Z1212,Z1212⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z677 70),Z3644,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2100 121),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3968,Z897,Z897⟩,Z1576,Z2305⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3205 u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4059,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1775 100),(R u107 Z2413 107)⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,(R u121 Z1261 121),(R u7 Z1962 7),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z721 71),Z3749,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R (R Z2142 u58 58) u170 170),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2904,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z939 91),Z3988,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1627 96),Z2334⟩,⟨⟨(R u65 Z411 65),Z3251,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1836 100),Z2439⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,(R u71 Z2000 71),Z2594⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,Z1478,(R u107 Z2203 107),Z2767⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2944 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z4012,Z984,Z984⟩,(R u1 Z1659 1),Z2358⟩,⟨⟨Z450,(R u96 Z3299 96),Z450,Z450⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2474⟩,⟨⟨(R u6 Z642 6),Z3559,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1371 91) u123 123),Z2045,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),(R u107 Z2252 107),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3948,Z875,Z875⟩,(R u96 Z1562 96),Z2280⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1724,Z2385⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3327,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u57 Z1226 57),(R u70 Z1935 70),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1412 96),(R u121 Z2107 121),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3974,Z911,Z911⟩,(R u96 Z1615 96),Z2318⟩,⟨⟨(R u1 Z373 1),(R Z3210 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),Z2418⟩,⟨⟨Z567,Z3390,Z567,Z567⟩,Z1274,(R u7 Z1971 7),Z2570⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,Z2154,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2909,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3998,Z952,Z952⟩,(R u96 Z1635 96),Z2339⟩,⟨⟨Z424,(R Z3259 u123 123),Z424,Z424⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1844 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z616,Z3498,Z616,Z616⟩,(R Z1317 u122 122),Z2005,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z784 96),Z3906,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1486,(R (R u107 Z2217 107) u123 123),Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3099 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4016,Z995,Z995⟩,(R u65 Z1675 65),Z2362⟩,⟨⟨Z457,(R u96 Z3303 96),Z457,Z457⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,Z1889,Z2483⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u100 Z2054 100),Z2674⟩,⟨⟨(R u65 Z832 65),Z3932,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,(R u107 Z2256 107),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2853 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3958,Z882,Z882⟩,(R u96 (R u91 Z1566 91) 96),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3186,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4046,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1731 100),Z2396⟩,⟨⟨Z527,Z3353,Z527,Z527⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1944 70),(R Z2537 u117 117)⟩,⟨⟨(R u7 Z701 7),Z3670,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2122,Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2890,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3978,Z925,Z925⟩,(R u96 Z1619 96),Z2326⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1826 100),Z2422⟩,⟨⟨Z577,Z3425,Z577,Z577⟩,Z1286,(R u7 Z1977 7),Z2580⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),(R Z2164 u122 122),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4002,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1639 96),Z2343⟩,⟨⟨Z431,Z3291,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1849 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,(R Z1321 u122 122),Z2025,Z2624⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R u107 Z2222 107) u123 123),Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3103 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4024,Z1000,Z1000⟩,(R u65 Z1684 65),Z2367⟩,⟨⟨Z466,Z3307,Z466,Z466⟩,⟨(R Z1187 u32 32),Z4155,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R Z1904 u69 69) u117 117),Z2487⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u57 Z2072 57),Z2678⟩,⟨⟨Z840,Z3936,Z840,Z840⟩,(R u96 Z1519 96),(R u100 Z2260 100),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2858 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3964,Z892,Z892⟩,(R u91 Z1571 91),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,(R u107 Z2409 107)⟩,⟨⟨(R Z550 u140 140),Z3376,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1950 70),Z2551⟩,⟨⟨(R Z709 u143 143),Z3697,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1421,Z2135,(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3982,Z931,Z931⟩,(R u96 Z1623 96),Z2330⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4089,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1831 100),Z2432⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),(R Z2589 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3898,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,(R Z2169 u122 122),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2940 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4008,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1649 1),Z2351⟩,⟨⟨Z440,Z3295,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4140,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u53 Z1858 53),Z2465⟩,⟨⟨(R Z631 u69 69),Z3545,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1360 91),Z2039,Z2633⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2239,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3138 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,Z1698,Z2372⟩,⟨⟨Z472,Z3311,Z472,Z472⟩,⟨(R u96 Z1200 96),Z4163,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1914 6),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1404 91),(R Z2086 u43 43),Z2682⟩,⟨⟨Z854,Z3940,Z854,Z854⟩,Z1525,(R u100 Z2264 100),(R u53 Z2819 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3945,Z866,Z866⟩,Z1550,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z303 71),Z3158,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1720 100),Z2381⟩,⟨⟨(R u107 Z504 107),Z3321,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1216,(R u6 Z1923 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z679 70),Z3645,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1409 91),(R u121 (R u107 Z2102 107) 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3971,Z898,Z898⟩,(R u91 Z1578 91),Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3206 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 (R u100 Z1777 100) 107),(R u107 Z2414 107)⟩,⟨⟨Z556,Z3385,Z556,Z556⟩,Z1269,(R u7 Z1965 7),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z723 71),Z3750,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R (R Z2143 u58 58) u170 170),(R (R (R u53 Z2725 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2906,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z942 91),Z3993,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1629 96),Z2335⟩,⟨⟨(R u65 Z412 65),Z3253,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1118 7),Z4119,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1837 100),Z2440⟩,⟨⟨Z607,Z3489,Z607,Z607⟩,Z1309,(R u71 Z2002 71),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z775 96),Z3903,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1479,(R u107 Z2205 107),Z2768⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4013,Z986,Z986⟩,(R Z1661 u161 161),Z2359⟩,⟨⟨Z451,(R u96 Z3300 96),Z451,Z451⟩,⟨(R u71 Z1155 71),Z4146,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,Z2476⟩,⟨⟨(R u6 Z644 6),Z3582,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1372 91) u123 123),(R u100 Z2048 100),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R u107 Z2253 107),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3951,Z876,Z876⟩,(R u96 Z1563 96),Z2281⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4042,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1725,Z2386⟩,⟨⟨(R u107 Z513 107),Z3328,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1413 96),(R u121 Z2109 121),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2887,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z919 u27 27),Z3975,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1616 96),Z2323⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4081,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,(R u107 Z2419 107)⟩,⟨⟨Z574,Z3417,Z574,Z574⟩,Z1275,(R u7 Z1973 7),Z2571⟩,⟨⟨(R u71 Z730 71),Z3823,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),Z2156,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2910,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3999,Z954,Z954⟩,(R u96 Z1636 96),Z2340⟩,⟨⟨Z425,(R Z3260 u123 123),Z425,Z425⟩,⟨(R u7 Z1126 7),Z4132,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1846 100),(R Z2457 u176 176)⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,(R Z1318 u122 122),Z2011,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z787,Z3907,Z787,Z787⟩,Z1487,(R (R u107 Z2219 107) u123 123),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z4018,Z996,Z996⟩,(R u65 Z1676 65),Z2363⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨Z1170,Z4151,Z1170,Z1170⟩,(R (R Z1901 u69 69) u117 117),Z2484⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2061,Z2675⟩,⟨⟨(R u65 Z834 65),Z3933,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,(R u107 (R u100 Z2257 100) 107),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2854 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3961,Z884,Z884⟩,(R u96 (R u91 Z1567 91) 96),Z2294⟩,⟨⟨Z315,Z3187,Z315,Z315⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,(R u100 Z1733 100),Z2398⟩,⟨⟨Z537,Z3372,Z537,Z537⟩,(R u121 Z1249 121),(R u70 Z1946 70),Z2541⟩,⟨⟨(R u7 Z703 7),Z3689,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),Z2124,(R u53 Z2701 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2891,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3979,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1620 96),Z2327⟩,⟨⟨(R u1 Z386 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1827 100),Z2424⟩,⟨⟨Z578,Z3427,Z578,Z578⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1978 7),Z2583⟩,⟨⟨Z743,Z3895,Z743,Z743⟩,(R (R Z1454 u61 61) u157 157),(R Z2166 u122 122),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z974 u52 52) u148 148),Z4003,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1640,Z2345⟩,⟨⟨Z433,Z3292,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1850 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1351 91),(R Z2033 u36 36),Z2627⟩,⟨⟨(R u1 Z800 1),Z3917,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2223,Z2796⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3104 u122 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4025,Z1001,Z1001⟩,(R u65 Z1685 65),Z2368⟩,⟨⟨Z468,(R u96 Z3308 96),Z468,Z468⟩,⟨(R u96 Z1194 96),Z4156,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1905,Z2488⟩,⟨⟨(R u70 Z664 70),Z3611,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2074 57),(R u100 Z2679 100)⟩,⟨⟨Z845,Z3937,Z845,Z845⟩,(R u96 Z1520 96),Z2261,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3965,Z894,Z894⟩,(R u91 Z1572 91),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3199,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z4055,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1768 u36 36) u43 43),Z2410⟩,⟨⟨(R Z551 u140 140),Z3378,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1951 70),Z2560⟩,⟨⟨(R u71 Z714 71),Z3703,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R (R Z2138 u58 58) u170 170),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3983,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1624 96),Z2331⟩,⟨⟨(R u65 Z402 65),Z3245,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z4114,Z1105,Z1105⟩,(R u100 Z1832 100),Z2435⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),(R Z2591 u122 122)⟩,⟨⟨(R Z763 u32 32),Z3899,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1475,(R u107 Z2198 107),Z2764⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2941 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4009,Z978,Z978⟩,(R u1 Z1650 1),Z2354⟩,⟨⟨Z442,Z3296,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4141,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u53 Z1860 53),Z2466⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,(R u91 Z1362 91),Z2040,Z2636⟩,⟨⟨(R u1 Z808 1),Z3923,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1507 u32 32),Z2242,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3143 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z4030,Z1009,Z1009⟩,Z1701,Z2374⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1405 91),(R u121 (R u107 Z2093 107) 121),(R u100 Z2683 100)⟩,⟨⟨Z856,Z3941,Z856,Z856⟩,Z1526,Z2265,(R u53 Z2820 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476229 ok2476229)
