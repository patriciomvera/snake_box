import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980484269) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 3539285) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472861) (lf 123158187999296) (lf 139101174472861) (lf 139101174472861)) (lf 1531274456545656852)) (node (node (lf 647215) (lf 70376865202232) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 3227913) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405331) (lf 14227767303) (lf 3691405331) (lf 3691405331)) (lf 40136939708425) (lf 140202833862871)) (node (node (lf 14832378013) (lf 3309875) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719513) (lf 15302066200) (lf 106115288719513) (lf 106115288719513)) (lf 13758980293) (lf 1071984270166769830))) (node (node (node (lf 73733) (lf 16040911055) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 3318163) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705591) (lf 139651399532616) (lf 69823216705591) (lf 69823216705591)) (lf 1540278906820018198)) (node (node (lf 1712273) (lf 16980484317) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 11275378728) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 68725718605901)) (node (node (lf 10330428900450345582600) (lf 3227925) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685058197) (lf 16912449543) (lf 12685058197) (lf 12685058197)) (lf 114912455614601) (lf 12987084341976450596896)) (node (node (lf 35736342749209) (lf 3277113) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433594024) (lf 126455112319016) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6375989323) (lf 136904835915977))) (node (node (node (lf 40134926082057) (lf 16040927409) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3309929) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866543) (lf 138552827412566) (lf 140200551866543) (lf 140200551866543)) (lf 136904298930391)) (node (node (lf 29138736029715) (lf 17114710206) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 14630821978) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 139103053766869)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168998) (lf 13422362641) (lf 104465954168998) (lf 104465954168998)) (lf 1663051) (lf 1013430876934635680)) (node (node (lf 1008911880453062800) (lf 3547567) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 104466222637210) (lf 136351522422836) (lf 104466222637210) (lf 104466222637210)) (lf 8781650092566125297862) (lf 59930565173323))) (node (node (node (lf 630829) (lf 2040037) (lf 630829) (lf 630829)) (node (lf 58827026554915) (lf 3424627) (lf 58827026554915) (lf 58827026554915)) (node (lf 96718788228421268288241696) (lf 15705342058) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9150593986187843240088)) (node (node (lf 6641530511650192507012) (lf 3162371) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 1187847) (lf 106114751783085) (lf 106114751783085)) (lf 118210990497987) (lf 53332690001951)) (node (node (lf 2214830107) (lf 3227943) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 16643981329) (lf 35737953542185) (lf 35737953542185)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 29139809902627) (lf 3162443) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311901) (lf 105565599039546) (lf 68723839311901) (lf 68723839311901)) (lf 5839167571) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076833871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3473751) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298010295745849426076) (lf 136352327729216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564368533)) (node (node (lf 1433735) (lf 16711884985) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 3506559) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 122060556427466)) (node (node (lf 963853893275631750) (lf 3244301) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 14630469639) (lf 1482805) (lf 1482805)) (lf 44535120437257) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3473717) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297241) (lf 138548666662936) (lf 136901614297241) (lf 136901614297241)) (lf 14832771277) (lf 66527500754985))) (node (node (node (lf 1122437) (lf 140203773485287) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 3440993) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672799) (lf 15302557780) (lf 69823216672799) (lf 69823216672799)) (lf 119311441649815)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 12214902838) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 88520954929289) (lf 3227927) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638441930791) (lf 10200743953) (lf 34638441930791) (lf 34638441930791)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 53328528777241) (lf 3506491) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 139649252048936) (lf 1531963) (lf 1531963)) (lf 7449862223) (lf 15638241481))) (node (node (node (lf 110512261243017) (lf 15638077617) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 3457387) (lf 101716705222823) (lf 101716705222823)) (node (lf 1144019871287656622) (lf 126458467762266) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 140203706269886) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 1867909) (lf 12819243183) (lf 12819243183)) (lf 8412670172896167501956) (lf 123709890928845)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465886920854) (lf 14362001425) (lf 104465886920854) (lf 104465886920854)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 2885984291) (lf 3195205) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (lf 12396576851988690042896) (lf 61030076801067))) (node (node (node (lf 1679505) (lf 2072789) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691421857) (lf 128658296356966) (lf 106115691421857) (lf 106115691421857)) (lf 1794139)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 11274616839) (lf 12953460911) (lf 12953460911)) (lf 127008023060679) (lf 69825364451415)) (node (node (lf 4093911069) (lf 3424553) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 17046683665) (lf 66524279119913) (lf 66524279119913)) (lf 5436448843) (lf 61029808365607)) (node (node (lf 125905424130211) (lf 3293515) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899919622172) (lf 119859250413626) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107619411) (lf 1639378441399271468)))) (node (node (node (node (lf 1204359) (lf 69826438291535) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 3391835) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 35738356244527) (lf 117661166649416) (lf 35738356244527) (lf 35738356244527)) (lf 990910679573102740)) (node (node (lf 1187857) (lf 70926889492541) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 1105925) (lf 7315267629) (lf 7315267629)) (lf 5570617411) (lf 122060489179290)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834773) (lf 1867783) (lf 33538661834773) (lf 33538661834773)) (lf 99135754491495030974873608) (lf 1144037465621479630)) (node (node (lf 6375612447) (lf 3408183) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 102265856147496) (lf 101716973658265) (lf 101716973658265)) (lf 15906611405) (lf 1621353597059530792))) (node (node (node (lf 73735) (lf 140203773485231) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 3408231) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 138552693194836) (lf 106115691405495) (lf 106115691405495)) (lf 118761685827734)) (node (node (lf 5570224147) (lf 69826438225983) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 12885991488) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 88520954912905) (lf 3408153) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835947558) (lf 12080021521) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 87046200935750735069642768) (lf 3162431) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455804051498) (lf 109963242962996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966989007) (lf 16712016041))) (node (node (node (lf 237585) (lf 130857723101360) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 3309933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356260897) (lf 139652607492186) (lf 35738356260897) (lf 35738356260897)) (lf 119311307448473)) (node (node (lf 83418980732527781374738436) (lf 70927023808609) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 15704563818) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 139103322218653)) (node (node (lf 102814874558611) (lf 3506467) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 15033171985) (lf 31339772813337) (lf 31339772813337)) (lf 113813212455107) (lf 15638241445)) (node (node (lf 3422904355) (lf 3211591) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504349) (lf 119858981978166) (lf 33539064504349) (lf 33539064504349)) (lf 123709085573321) (lf 13355929156955920744490))) (node (node (node (lf 1679517) (lf 1745077) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 3375485) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115557171377) (lf 136355146301546) (lf 106115557171377) (lf 106115557171377)) (lf 51133398212635)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460905) (lf 12214255623) (lf 12953460905) (lf 12953460905)) (lf 127008023109831) (lf 69825364418639)) (node (node (lf 6241624093) (lf 3162411) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023577) (lf 100065759117336) (lf 66524816023577) (lf 66524816023577)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 125906229469349) (lf 3178833) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 128655343566906) (lf 139101174472891) (lf 139101174472891)) (lf 6107586579) (lf 15906726061)))) (node (node (node (node (lf 1597587) (lf 17114718443) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 3277149) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956079) (lf 126457259802696) (lf 69823350956079) (lf 69823350956079)) (lf 47834326425623)) (node (node (lf 663569) (lf 1711438235534458940) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 1187973) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 53332555816989)) (node (node (lf 10330320810210796666888) (lf 3293455) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363464596172608782356) (lf 15704342535) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 114912455614661) (lf 12987084341976450695248)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 117659019165736) (lf 136902151184553) (lf 136902151184553)) (lf 5436465223) (lf 128108608659625))) (node (node (node (lf 1122439) (lf 16040960233) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 3539303) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117047) (lf 15302574166) (lf 140200686117047) (lf 140200686117047)) (lf 119311441764553)) (node (node (lf 10403094675) (lf 14093889002892771967038) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 14228168788) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 123709890977997)) (node (node (lf 7969714099905612644488) (lf 3522841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579116744491030) (lf 12482723857) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 123708011454621) (lf 3375425) (lf 123708011454621) (lf 123708011454621)) (node (lf 105016045559963) (lf 123157382692916) (lf 105016045559963) (lf 105016045559963)) (lf 16040714443) (lf 1925227))) (node (node (node (lf 368645) (lf 811059) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738222010401) (lf 136354475212896) (lf 35738222010401) (lf 35738222010401)) (lf 136904298930329)) (node (node (lf 117108525670547) (lf 70926889590849) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 16912523388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 53332690034775)) (node (node (lf 102265051635858) (lf 3260709) (lf 102265051635858) (lf 102265051635858)) (node (lf 66524816023607) (lf 15435874321) (lf 66524816023607) (lf 66524816023607)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 128655075131446) (lf 35738221977645) (lf 35738221977645)) (lf 14027432137) (lf 130857723322538))) (node (node (node (lf 385041) (lf 8590925928) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 3473789) (lf 129204361715875) (lf 129204361715875)) (node (lf 7121298999747529801888) (lf 139654620758136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 12765570287955625001034)) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 12885426183) (lf 3557187619) (lf 3557187619)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 12684861595) (lf 3309867) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 116558433779736) (lf 101717107974313) (lf 101717107974313)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 8412526040113556504708) (lf 3391829) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 109964048269376) (lf 106115557138605) (lf 106115557138605)) (lf 1531274456545771588) (lf 16980484325))))) (node (node (node (node (node (lf 286727) (lf 9298226494919463764140) (lf 286727) (lf 286727)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (node (lf 7084401006900703232156) (lf 15302393920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 121510599237829)) (node (node (lf 9961593105864873607174) (lf 70376865202232) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 3408255) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869298094524989600) (lf 122610379350171)) (node (node (lf 118209782161559) (lf 3326217) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840803) (lf 14228185172) (lf 3959840803) (lf 3959840803)) (lf 57729796874311) (lf 140202833862863)) (node (node (lf 12684861589) (lf 3375413) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184567) (lf 126454038577176) (lf 136902151184567) (lf 136902151184567)) (lf 14832738507) (lf 130857387475110))) (node (node (node (lf 172037) (lf 16040911023) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 3342687) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705583) (lf 117661971955796) (lf 69823216705583) (lf 69823216705583)) (lf 1540282755446259734)) (node (node (lf 1204243) (lf 16980484285) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 12080021509) (lf 12685025453) (lf 12685025453)) (lf 42336097181763) (lf 68725718605853)) (node (node (lf 88520954929301) (lf 3277077) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 16912539772) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906183) (lf 12987084341976316379168)) (node (node (lf 53328528793625) (lf 3359035) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433594008) (lf 128654135607336) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7449731147) (lf 136904835915945))) (node (node (node (lf 79790579942186610048679940) (lf 16040730801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 3359083) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551833775) (lf 139652339056726) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509721)) (node (node (lf 46730922074131) (lf 17114579134) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 15033171973) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 121510733455517)) (node (node (lf 1269787) (lf 3391773) (lf 1269787) (lf 1269787)) (node (lf 104465954168982) (lf 13422960712) (lf 104465954168982) (lf 104465954168982)) (lf 58829174317131) (lf 7181492323)) (node (node (lf 1008911880453030032) (lf 3391811) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 855787295844155546) (lf 138550545711156) (lf 855787295844155546) (lf 855787295844155546)) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 9887797121271134814212) (lf 2040021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (node (lf 96718788228421268288176160) (lf 16644866168) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9150562459341049888920)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 1187975) (lf 11879702701) (lf 11879702701)) (lf 127007083520195) (lf 69825498701903)) (node (node (lf 1946378261) (lf 3309863) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 16644186232) (lf 35737953542169) (lf 35737953542169)) (lf 981897982156300482) (lf 57731273482311)) (node (node (lf 29140078370853) (lf 3195211) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 109963645616186) (lf 68723570810925) (lf 68723570810925)) (lf 6107603027) (lf 68726792478797)))) (node (node (node (node (lf 1204357) (lf 61030076833839) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808193998979228) (lf 138551351017536) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 14832804037)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 3539327) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 999920078253801626)) (node (node (lf 963870386017198214) (lf 3260685) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33538930286643) (lf 14630838362) (lf 33538930286643) (lf 33538930286643)) (lf 57729259970569) (lf 140202699579599)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 139648178307096) (lf 106115288703145) (lf 106115288703145)) (lf 15906513101) (lf 57731273269289))) (node (node (node (lf 1220741) (lf 131407411994831) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 3490145) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96111964126363120197550110) (lf 126458065109076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122609976533143)) (node (node (lf 5570207763) (lf 70927023726687) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 12482723845) (lf 15906349229) (lf 15906349229)) (lf 11953832472922519257092) (lf 68725987057741)) (node (node (lf 101715631349911) (lf 3277079) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930775) (lf 10201735192) (lf 34638441930775) (lf 34638441930775)) (lf 114912455598217) (lf 123710025179297)) (node (node (lf 53330676293661) (lf 3522875) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064487979) (lf 100067638165556) (lf 33539064487979) (lf 33539064487979)) (lf 100949364644900102929465414) (lf 15638241449))) (node (node (node (lf 6198790635083801870468) (lf 130857723298000) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 3178861) (lf 101716705222821) (lf 101716705222821)) (node (lf 1144019321196298414) (lf 128657491050586) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 123709622493385)) (node (node (lf 46732801155093) (lf 70927023841401) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 15435874309) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 139103322218709)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 14362484822) (lf 1515577) (lf 1515577)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 6644080675) (lf 3227973) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026805) (lf 109963377180726) (lf 35738222026805) (lf 35738222026805)) (lf 12396644407632502292496) (lf 58830516477995))) (node (node (node (lf 1417349) (lf 2072757) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 3449251) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (lf 52233044189259)) (node (node (lf 30238247673875) (lf 3260675) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 11275395112) (lf 106114751766697) (lf 106114751766697)) (lf 118211393151171) (lf 52232909938719)) (node (node (lf 6241394717) (lf 3457321) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 17046839422) (lf 66524279119897) (lf 66524279119897)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 123157785346106) (lf 106115557187765) (lf 106115557187765)) (lf 5839151171) (lf 15906726117)))) (node (node (node (node (lf 1335431) (lf 69826438291503) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 3440987) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956091) (lf 119860189937736) (lf 69823350956091) (lf 69823350956091)) (lf 1761367)) (node (node (lf 139273) (lf 70926889361469) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 1106053) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 1810525)) (node (node (lf 31337759301653) (lf 3211535) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538930286629) (lf 1867911) (lf 33538930286629) (lf 33538930286629)) (lf 12101532526851584983048) (lf 1144037465621446862)) (node (node (lf 2080595991) (lf 3424567) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 105564391079976) (lf 136901614280873) (lf 136901614280873)) (lf 8707854109071898132676) (lf 1621361843598065704))) (node (node (node (lf 188423) (lf 140203773452495) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 3424615) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405487) (lf 139652204838996) (lf 106115691405487) (lf 106115691405487)) (lf 999917878962077846)) (node (node (lf 3422773267) (lf 1720445434923434078) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 13422362629) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 101715094446217) (lf 3424537) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579666835947542) (lf 12080783412) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 119311039013001) (lf 123709890896033)) (node (node (lf 87046201075363972919820304) (lf 3277119) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584834534455804051482) (lf 116560312827956) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040730831) (lf 15638012073))) (node (node (node (lf 368657) (lf 130857454665904) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 3342701) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 70922862583869) (lf 15302656096) (lf 70922862583869) (lf 70922862583869)) (lf 136903762026649)) (node (node (lf 86321931657363) (lf 70927023808577) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 16643981317) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 9298154428528259072156)) (node (node (lf 120407060603027) (lf 3522851) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 15033573472) (lf 66524279136309) (lf 66524279136309)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3227975) (lf 6644129827) (lf 6644129827)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (lf 14027448521) (lf 13355938164155175485482))) (node (node (node (lf 1679533) (lf 1135043460841767092) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 3391869) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115557171361) (lf 138554169589866) (lf 106115557171361) (lf 106115557171361)) (lf 52232909905995)) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 12214919222) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7896134315035445444742) (lf 69825364418591)) (node (node (lf 85837127663781805736280084) (lf 3195179) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 102264782405656) (lf 66524279021593) (lf 66524279021593)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 6641602578041397330052) (lf 3211601) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 136351925076026) (lf 103916399665325) (lf 103916399665325)) (lf 1744981) (lf 139104127639781)))) (node (node (node (node (lf 1597603) (lf 16040943823) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 3342685) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956063) (lf 128656283091016) (lf 69823350956063) (lf 69823350956063)) (lf 1540282755446358086)) (node (node (lf 1187977) (lf 1711438235534327868) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 10200743941) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 51133398294605)) (node (node (lf 10330428900450345598996) (lf 3326223) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363446580124630417428) (lf 15704580202) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128106595147973) (lf 12986944728738600452128)) (node (node (lf 6375596055) (lf 3178809) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 119858042454056) (lf 136902151184537) (lf 136902151184537)) (lf 6376005711) (lf 16712016103))) (node (node (node (lf 1237127) (lf 16040960209) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 3178857) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117039) (lf 126458199326806) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043093)) (node (node (lf 10403111059) (lf 1720444884026638398) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 14362001413) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 139103322218715)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 12483436602) (lf 105015777091735) (lf 105015777091735)) (lf 8560262138234951729288) (lf 1013431976714764448)) (node (node (lf 123708011454617) (lf 3408193) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399583387) (lf 15302295604) (lf 103916399583387) (lf 103916399583387)) (lf 14966972615) (lf 61030211084387))) (node (node (node (lf 630789) (lf 679987) (lf 630789) (lf 630789)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 70922862567457) (lf 138553498501216) (lf 70922862567457) (lf 70922862567457)) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 70926889394241) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 17046683653) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 69825498701915)) (node (node (lf 119857237680274) (lf 3309861) (lf 119857237680274) (lf 119857237680274)) (node (lf 31339772715033) (lf 15436226662) (lf 31339772715033) (lf 31339772715033)) (lf 120410416439491) (lf 15369543845)) (node (node (lf 11476983971) (lf 3424585) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977629) (lf 136351656640566) (lf 35738221977629) (lf 35738221977629)) (lf 15101206733) (lf 1071986469458493610))) (node (node (node (lf 647185) (lf 70376865202232) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 3506557) (lf 129205167055019) (lf 129205167055019)) (node (lf 869299194305118384) (lf 139654889193596) (lf 869299194305118384) (lf 869299194305118384)) (lf 12765570287955625000986)) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 12886007872) (lf 3557187603) (lf 3557187603)) (lf 1646665) (lf 123710025195727)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 117657945423896) (lf 101717107974297) (lf 101717107974297)) (lf 7315628109) (lf 130857454854310)) (node (node (lf 8412526040113757855876) (lf 3424597) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138589) (lf 116561118134336) (lf 106115557138589) (lf 106115557138589)) (lf 1531274456545771540) (lf 15906676941))))) (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401697964) (lf 126456722931776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14832836821)) (node (node (lf 1433745) (lf 16712016089) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 3441023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 121510733373595)) (node (node (lf 118209782145171) (lf 3178765) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 14362001415) (lf 3959840787) (lf 3959840787)) (lf 57729259986953) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3391797) (lf 14832345237) (lf 14832345237)) (node (lf 101717107875993) (lf 128653061865496) (lf 101717107875993) (lf 101717107875993)) (lf 15906480331) (lf 1908841))) (node (node (node (lf 303109) (lf 17114718415) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 3375457) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705567) (lf 119860995244116) (lf 69823216705567) (lf 69823216705567)) (lf 12617996332616565440534)) (node (node (lf 1543675923) (lf 139104127525053) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 12080685108) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 53332555767885)) (node (node (lf 84122774184073) (lf 3162391) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 17046683655) (lf 1499191) (lf 1499191)) (lf 128106595147913) (lf 123710025212121)) (node (node (lf 53330676293663) (lf 3391803) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150418326558640242840) (lf 136350717116456) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6375989319) (lf 128108608430249))) (node (node (node (lf 79791760533807327459983364) (lf 15906709713) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 3391851) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 864796144299327662) (lf 123159932829786) (lf 864796144299327662) (lf 864796144299327662)) (lf 136903762043081)) (node (node (lf 46732801122323) (lf 140203706269886) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 15033475168) (lf 11879702699) (lf 11879702699)) (lf 8412670170696942895236) (lf 139103053766861)) (node (node (lf 50031738724379) (lf 3490077) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 14227767313) (lf 101167352037526) (lf 101167352037526)) (lf 58829979623499) (lf 6913024067)) (node (node (lf 1335331) (lf 3457347) (lf 1335331) (lf 1335331)) (node (lf 103366643761306) (lf 139650057355316) (lf 103366643761306) (lf 103366643761306)) (lf 53331750412361) (lf 59930564976683))) (node (node (node (lf 1286289) (lf 2039989) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (node (lf 96718788228420168508112928) (lf 16913301628) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9150593986187843141784)) (node (node (lf 7822230220957683957892) (lf 3195139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 10200743943) (lf 106114751783081) (lf 106114751783081)) (lf 118211393167559) (lf 69825498701855)) (node (node (lf 4093878299) (lf 3375401) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 16912449553) (lf 66524816023605) (lf 66524816023605)) (lf 1053955576194228418) (lf 61029942616135)) (node (node (lf 10773096719422698307588) (lf 3244363) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723570810909) (lf 116560715481146) (lf 68723570810909) (lf 68723570810909)) (lf 5704933443) (lf 68726792478765)))) (node (node (node (node (lf 1335429) (lf 69826438324303) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 3539287) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (lf 121510330671253)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 3277185) (lf 7315234859) (lf 7315234859)) (lf 6644342851) (lf 122060556427418)) (node (node (lf 963870385950048390) (lf 3293453) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638579221) (lf 15033171975) (lf 31339638579221) (lf 31339638579221)) (lf 12101532530700077023300) (lf 1008928926708973774)) (node (node (lf 2214846487) (lf 3522869) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 98967321215016) (lf 106115288703129) (lf 106115288703129)) (lf 14832738501) (lf 66527500509225))) (node (node (node (lf 1351813) (lf 131407411994799) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 3514795) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 96114251527134608856825886) (lf 128657088397396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 122060287959238)) (node (node (lf 1812127763) (lf 70927023726655) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 12483338298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918561476612) (lf 68725987057693)) (node (node (lf 119307817394327) (lf 3293463) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772698647) (lf 11274616849) (lf 31339772698647) (lf 31339772698647)) (lf 128107668906181) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3195197) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576115755) (lf 102266661453876) (lf 34638576115755) (lf 34638576115755)) (lf 14027448523) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 130857723297968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 3195245) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 136354072559706) (lf 1581121) (lf 1581121)) (lf 136904298930389)) (node (node (lf 46732801187861) (lf 70927023841377) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 15436128358) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 123709890928797)) (node (node (lf 10404368998033204142098) (lf 3293473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558581) (lf 14630469649) (lf 35737953558581) (lf 35737953558581)) (lf 12175328513094859710530) (lf 15906709733)) (node (node (lf 2886000675) (lf 3342661) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (lf 114912858317001) (lf 13355938164705535475786))) (node (node (node (lf 1679493) (lf 1876181) (lf 1679493) (lf 1679493)) (node (lf 96218878664867) (lf 3187075) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691389089) (lf 138553901154406) (lf 106115691389089) (lf 106115691389089)) (lf 52233044189211)) (node (node (lf 47830433718291) (lf 3293443) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 12080021511) (lf 11879686313) (lf 11879686313)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 4093878293) (lf 3506473) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 92369177608216) (lf 35737953443865) (lf 35737953443865)) (lf 6241755211) (lf 13208364209916567371814)) (node (node (lf 99517413531813) (lf 3457357) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 15302344762) (lf 106115557187757) (lf 106115557187757)) (lf 5839151123) (lf 16980484331)))) (node (node (node (node (lf 1597575) (lf 13503516619794991923246) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 3490139) (lf 100616656707747) (lf 100616656707747)) (node (lf 35738356211743) (lf 123158724870216) (lf 35738356211743) (lf 35738356211743)) (lf 52232641470535)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 139269) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 53332555817045)) (node (node (lf 31338296188951) (lf 3244303) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538930286613) (lf 15435874311) (lf 33538930286613) (lf 33538930286613)) (lf 12101532530700077023240) (lf 1144036915530088654)) (node (node (lf 4228112411) (lf 3473719) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 109962437656616) (lf 136901614280857) (lf 136901614280857)) (lf 1695823) (lf 15638257893))) (node (node (node (lf 319495) (lf 140203773452463) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 3457383) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117051) (lf 119861129461846) (lf 140200686117051) (lf 140200686117051)) (lf 122060220711062)) (node (node (lf 5570256915) (lf 1720445434923434046) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 13422862408) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 101715631349897) (lf 3473689) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437233557518980268054) (lf 12214255633) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8560262142083443769540) (lf 123709622460577)) (node (node (lf 106113677893785) (lf 3309887) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584825526706189451290) (lf 117659824472116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13893198023) (lf 136904835670185))) (node (node (node (lf 630801) (lf 129757943038128) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 3162479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356228129) (lf 126458870415456) (lf 35738356228129) (lf 35738356228129)) (lf 136904298930377)) (node (node (lf 99516071190675) (lf 70927023611969) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 16644087928) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 9298167940976408625308)) (node (node (lf 120409073885339) (lf 3178789) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 1867793) (lf 35737953558569) (lf 35737953558569)) (lf 129206509478091) (lf 15906676933)) (node (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 15302311990) (lf 68723570860077) (lf 68723570860077)) (lf 15101206735) (lf 131407411765419))) (node (node (node (lf 918828892453732484) (lf 2039929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557105825) (lf 139653681234026) (lf 106115557105825) (lf 106115557105825)) (lf 52232909840411)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 12482723847) (lf 3691421747) (lf 3691421747)) (lf 8486430125394151096454) (lf 105784551419033653416149022)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (node (lf 94300641436780481776779288) (lf 105563317338136) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7315529805) (lf 128108608413863)) (node (node (lf 8412490009117514285188) (lf 3342673) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665309) (lf 138550948364346) (lf 103916399665309) (lf 103916399665309)) (lf 51132995624981) (lf 130307900350669)))) (node (node (node (node (lf 873787397950718084) (lf 16040943791) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 3211615) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148527) (lf 136352864600136) (lf 34638576148527) (lf 34638576148527)) (lf 12617996332616565440534)) (node (node (lf 1319057) (lf 1711436585126035516) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 10201636888) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 68725718605909)) (node (node (lf 10330428896601853558792) (lf 3178773) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464594523139899412) (lf 16643981319) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 110514274869385) (lf 12987084341976450695200)) (node (node (lf 6375858207) (lf 3211577) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 123156577386536) (lf 136901614182553) (lf 136901614182553)) (lf 7449747535) (lf 15638257865))) (node (node (node (lf 1368199) (lf 16040960177) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 3228009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309487) (lf 128657222615126) (lf 105015911309487) (lf 105015911309487)) (lf 119311441764505)) (node (node (lf 84672462880915) (lf 140203773386943) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 14362386518) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 123709890977949)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 12885426193) (lf 101717107859607) (lf 101717107859607)) (lf 8560262142083443769480) (lf 1013431976714698912)) (node (node (lf 864779649611399312) (lf 3440961) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (lf 16040714439) (lf 61030211084363))) (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 3359091) (lf 1400875) (lf 1400875)) (node (lf 96716463925156082222497824) (lf 139653010145376) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9150593986187843240136)) (node (node (lf 117108525703317) (lf 70926620958785) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 17046741118) (lf 35737416622121) (lf 35737416622121)) (lf 98531217785703672605851654) (lf 53332690001999)) (node (node (lf 119859250954395) (lf 3162407) (lf 119859250954395) (lf 119859250954395)) (node (lf 66524279136297) (lf 15704342545) (lf 66524279136297) (lf 66524279136297)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 93469629776035) (lf 3457353) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311925) (lf 138550679928886) (lf 68723839311925) (lf 68723839311925)) (lf 15101206729) (lf 129758144315562))) (node (node (node (lf 253959) (lf 8590925880) (lf 253959) (lf 253959)) (node (lf 129205167022243) (lf 3539325) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 12765561280206010400794)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 13422362631) (lf 3959873587) (lf 3959873587)) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 119856968712216) (lf 136901614297269) (lf 136901614297269)) (lf 100344827939109294114947140) (lf 1071984270166769830)) (node (node (lf 1368103) (lf 3473749) (lf 1368103) (lf 1368103)) (node (lf 139101174472885) (lf 117660629778496) (lf 139101174472885) (lf 139101174472885)) (lf 1531270608053633044) (lf 15906676909))))) (node (node (node (node (node (lf 548883) (lf 69826438324327) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 3424599) (lf 30239724199971) (lf 30239724199971)) (node (lf 9298023808194401697948) (lf 128655746220096) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14564368581)) (node (node (lf 1695889) (lf 16712016057) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 122610245001371)) (node (node (lf 819738705199775878) (lf 3195149) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 92484965266054652776169490) (lf 14362402902) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 57729796874309) (lf 140202699612375)) (node (node (lf 14832607389) (lf 3424565) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 136349643374616) (lf 136901614297257) (lf 136901614297257)) (lf 14027432133) (lf 66527500755017))) (node (node (node (lf 565253) (lf 17114718383) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 3408225) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672815) (lf 123159530176596) (lf 69823216672815) (lf 69823216672815)) (lf 122610110881943)) (node (node (lf 1812111379) (lf 139104060407996) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 12214255621) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 68725987057749)) (node (node (lf 119307280507029) (lf 3211543) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772796951) (lf 17046757502) (lf 31339772796951) (lf 31339772796951)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 35736342732825) (lf 3440955) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150449853405299277976) (lf 138549740404776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7449731143) (lf 16712016101))) (node (node (node (lf 79791760605864921497911300) (lf 15906709681) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 3441003) (lf 97318121824421) (lf 97318121824421)) (node (lf 1144019871287689390) (lf 15302606938) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 119311441666201)) (node (node (lf 29139004497941) (lf 140203706269886) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 1867781) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 139103053766813)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552431766) (lf 14228267092) (lf 855785096552431766) (lf 855785096552431766)) (lf 58829979639883) (lf 6913024035)) (node (node (lf 2617548835) (lf 3178821) (lf 2617548835) (lf 2617548835)) (node (lf 104466155389082) (lf 102266795671606) (lf 104466155389082) (lf 104466155389082)) (lf 53331750395977) (lf 61030076801099))) (node (node (node (lf 1417361) (lf 2072805) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691421873) (lf 17047519358) (lf 106115691421873) (lf 106115691421873)) (lf 9150593986187708924056)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 10201653272) (lf 11879702697) (lf 11879702697)) (lf 127007486189767) (lf 52232909938767)) (node (node (lf 6241361947) (lf 3408169) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 16912621692) (lf 31339638497305) (lf 31339638497305)) (lf 1679437) (lf 57731273252903)) (node (node (lf 99517145063587) (lf 3260747) (lf 99517145063587) (lf 99517145063587)) (node (lf 95507501207548606221221916) (lf 117660227125306) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933395) (lf 1639370194860736556)))) (node (node (node (node (lf 1597573) (lf 69826438324271) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 3359067) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244535) (lf 116561655005256) (lf 35738356244535) (lf 35738356244535)) (lf 14832803989)) (node (node (lf 113261375783046) (lf 70926889492573) (lf 113261375783046) (lf 113261375783046)) (node (lf 3288703013) (lf 57349) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 120960977551514)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 15033491552) (lf 33538661834789) (lf 33538661834789)) (lf 12101424440460528091144) (lf 1144037465621479638)) (node (node (lf 4228128799) (lf 3359031) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 100066832859176) (lf 136902151184565) (lf 136902151184565)) (lf 15906480325) (lf 1621361843598311496))) (node (node (node (lf 1613957) (lf 140203773485263) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 3359079) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96114251527134608588390430) (lf 136353669906516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122060287959190)) (node (node (lf 3422740499) (lf 70927023595583) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 12885426181) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 68725718556749)) (node (node (lf 101715094462601) (lf 3375385) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307680279) (lf 11275477032) (lf 34638307680279) (lf 34638307680279)) (lf 128106595131529) (lf 123709890961617)) (node (node (lf 87045020344130017658339344) (lf 3277117) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638576115739) (lf 105565196386356) (lf 34638576115739) (lf 34638576115739)) (lf 14027448519) (lf 16712016073))) (node (node (node (lf 7379454313395251101828) (lf 1071986469257216176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 3244397) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356260921) (lf 138553095848026) (lf 35738356260921) (lf 35738356260921)) (lf 123709622493337)) (node (node (lf 83417800140907063963435012) (lf 70927023841345) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 15704342533) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 139103322218701)) (node (node (lf 10404369013426501148690) (lf 3359011) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339772813353) (lf 14630920282) (lf 31339772813353) (lf 31339772813353)) (lf 12175328519692063703115) (lf 15638241477)) (node (node (lf 3422871587) (lf 3162439) (lf 3422871587) (lf 3422871587)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (lf 14027448525) (lf 13355938164705535475754))) (node (node (node (lf 1417373) (lf 1876149) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691323553) (lf 139653412798566) (lf 106115691323553) (lf 106115691323553)) (lf 51133398278171)) (node (node (lf 30238650343447) (lf 3326211) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460909) (lf 12080701492) (lf 12953460909) (lf 12953460909)) (lf 127008023044291) (lf 69825364451359)) (node (node (lf 6241361941) (lf 3522857) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 98966247473176) (lf 66524816023593) (lf 66524816023593)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 125905692598437) (lf 3359055) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 126456320278586) (lf 106115557187741) (lf 106115557187741)) (lf 6107586627) (lf 15906726093)))) (node (node (node (node (lf 1335443) (lf 16040943847) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3195229) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956087) (lf 15302459464) (lf 69823350956087) (lf 69823350956087)) (lf 52232641470487)) (node (node (lf 401425) (lf 1711438235534458972) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 1187845) (lf 7315365933) (lf 7315365933)) (lf 97322144410151951708749891) (lf 68725987057755)) (node (node (lf 31338296188949) (lf 3260687) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464596172608782372) (lf 15436144742) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12101532530700077006856) (lf 1843297)) (node (node (lf 6375596059) (lf 3506487) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 116559507521576) (lf 106115288604825) (lf 106115288604825)) (lf 5436465227) (lf 128108608659657))) (node (node (node (lf 581639) (lf 9372022478413690945710) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 3506535) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372719) (lf 123159664394326) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509781)) (node (node (lf 10134659219) (lf 1720445434923302974) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 14227767301) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 6789122479188201341064) (lf 3490073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 12215001142) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7969930299079227113608) (lf 1013431976714764496)) (node (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834533905444192282) (lf 119858847760436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14966972619) (lf 9150634525732254580904))) (node (node (node (lf 237573) (lf 811091) (lf 237573) (lf 237573)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356162593) (lf 128657893703776) (lf 35738356162593) (lf 35738356162593)) (lf 123709622395033)) (node (node (lf 117108257235091) (lf 70926889590881) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 16912449541) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 1826911)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558553) (lf 1867921) (lf 35737953558553) (lf 35737953558553)) (lf 120410282221763) (lf 15906676901)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 126456051843126) (lf 68723570860061) (lf 68723570860061)) (lf 123709085556937) (lf 130857723322570))) (node (node (node (lf 253969) (lf 70926621024313) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115288670369) (lf 138555109113976) (lf 106115288670369) (lf 106115288670369)) (lf 50033349713947)) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 12483354682) (lf 3959857203) (lf 3959857203)) (lf 8486466157489772093574) (lf 105785658228184424664121374)) (node (node (lf 10537361557) (lf 3260715) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 109961363914776) (lf 106115288719541) (lf 106115288719541)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 8412526037914533249156) (lf 3375445) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021037) (lf 139650460008506) (lf 139100906021037) (lf 139100906021037)) (lf 51132995510293) (lf 130307900350637)))) (node (node (node (node (lf 1089541) (lf 17114718439) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 3277151) (lf 100617059360931) (lf 100617059360931)) (node (lf 34638576148511) (lf 138551887888456) (lf 34638576148511) (lf 34638576148511)) (lf 1540282755446358038)) (node (node (lf 1450129) (lf 14020102025498287898684) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 11274616837) (lf 15906218155) (lf 15906218155)) (lf 111063963566275) (lf 51133398294557)) (node (node (lf 10330428900450345598984) (lf 3195157) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608667668) (lf 16644104312) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013063) (lf 106390194929471084095471648)) (node (node (lf 1318945) (lf 3227961) (lf 1318945) (lf 1318945)) (node (lf 7084382990303170461848) (lf 15302197288) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5302214727) (lf 15638257833))) (node (node (node (lf 1630343) (lf 16040927441) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 3260777) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (lf 123709622509769)) (node (node (lf 1220629) (lf 17114710238) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 14630469637) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642742935) (lf 12886089792) (lf 105015642742935) (lf 105015642742935)) (lf 8560262142083443753096) (lf 1013431976446263456)) (node (node (lf 1008894837687255184) (lf 3522881) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 104466222637226) (lf 128654940913716) (lf 104466222637226) (lf 104466222637226)) (lf 16040845519) (lf 61030211084331))) (node (node (node (lf 630813) (lf 2072825) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (node (lf 96718788228421268288241712) (lf 15436906598) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8265118743802991411352)) (node (node (lf 117110136316053) (lf 14167680482238421467200) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 139271) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 113812943986883) (lf 69825498701911)) (node (node (lf 1286173) (lf 3211559) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 15704662122) (lf 66524279136281) (lf 66524279136281)) (lf 129207314800843) (lf 1892455)) (node (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (node (lf 68723839311917) (lf 139650191573046) (lf 68723839311917) (lf 68723839311917)) (lf 8265082710607389065360) (lf 130857655943338))) (node (node (node (lf 385031) (lf 8121024568) (lf 385031) (lf 385031)) (node (lf 837765199746654370) (lf 3359103) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 12765570287405265141786)) (node (node (lf 100615582834835) (lf 3211529) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 13422878792) (lf 3691405347) (lf 3691405347)) (lf 57729259987013) (lf 123710025162959)) (node (node (lf 12684894365) (lf 3277107) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 123155503644696) (lf 106115288719529) (lf 106115288719529)) (lf 14027432139) (lf 127558852591782)) (node (node (lf 56627600613411) (lf 3490133) (lf 56627600613411) (lf 56627600613411)) (node (lf 139101174472877) (lf 119859653066816) (lf 139101174472877) (lf 139101174472877)) (lf 12544200348022960848916) (lf 16980484301))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c6838ad3004a008c010887d11b22b5c4358aa310d22adc6c189f913fe23cc47c89311316048422d831e80b713543b5401f9576341c56980e91a56007c553805b155e239c56d84391a89239e0748d0715a62aec695801f154e016c557836b00ae2a54011802100022a3c47388f31262048443e818d11a237a2473c027004a008c4c289f91a2a0c6c555885b1b7617f41bf8ab7153e344443f405b86d6008c010805b15b6366c365812111ba067c56187011ab6351c56546cb86d621f202dc36b1a39007e6838ad306d60094011802105ea0c6c4c18985131623f447988f9131e24c44ec89ff024221fc6838ad310fa1e1407780e9152e2a446988aaf003e2b6c6a2840d08760cc404781fd1a36341454f8ab31a7e139456588330f01007e557819f00b6015c54a80270046232c4688ad7158606cc4a488e7142e007c56586cb1bb22ada365c027004218dc3658cfd0c621d046ed8ab2803f1e146a98787153e2b1c55982f1003d34c60d688d3158634c46f28ada9bd303f40d98de7924a29b44a34d118f121e346884de59a9e2b2a6adc87f0f0e356c5594de386e234726f0c37110f936862cd8da09bbf0e2c6b64ddd871635426cdc93111e627e443e887f11ba2b0c6cd8d4f0c7e2b2c3c38ab29bb7132c2e1850e9a2334445654d73804e008c6b94d6f871635ba6ecc60119fe1ad26ebc35f10f9246e51188f1810623c448d4d9b9ab2366a6eac3d3076528be5178a8113ad374e4fc8a75144d374617a8aa29b9f0f241e04dcd902222ca6e5c4cb0c6937260ab83c69b8f1fec03a496f91f625ba4b4ca6b12d13716647889a9b871ffc42a4dc18ff62152652c7ff194936fe21c8d5c991f323c4c34dbd991e27ea6ddc431068536e610e877a9b6f1b7c45b4db58e1636ce41988be9b6313a43bc4daf86d634aa6d6c8b31b5734b45124da985a6023a6d3c9ff113623e453d4cbd997a29fa6d2c6ed101a22ea6d1cd9f137536862ce88b29b3f29d44c24d9d8c7e18ba6a1c78710fd341643f8d050f0e2a7c6a18aca9b372adc67f8abf1b331be43174d979a5a22d26cac86915ad24de51689369b27201c3b94d91931e2a044dc493b94da24ea6c7c8b70b5222d26c6c7011185362e041814d122624f6537893c9a8b2a5c54888c111861c2c6a24d8991ae21f26c3c8cb10f9361630d85a71165360e01380231af5360646c887c9aff20942ea88509afb1c0c66d4d7b8bc217f24b5c3cd113523de47b896a9af321744c18a8114b935de382855f0d2135d61f883c09ae71a9c3004d71903e23026b7c2f108f135b617884809ad729d45394d699a5a260a6b3c21d068933fe013802319fd359621a8c9e9ac723cc5184d6191a21b6c45b4d5f8dae18ba6aec3770685356e31f85dd0e7d356631b87010c5d355e6a98a9e9aab234443e4d538f1221fa695cd2b1545354617884829a9f1c046a34d318f0e2acc0d68ac30c7e21f44698d309a9b0e1c1a24d4b8ac21a426a4c6b70d19263647d898c9a8f207c45f4d45904e023a6a1cac70f0a009c012802300421dfc3bd84cb09d2201455982f1103e34bc56d8aa30636260c4c288fd11e629fc4ec8ce70a1e2b5c2e187f910a934fe3c2819f0f0e2b1c5598d3f155e0bc400f8ac310fa235c4338ad69a830ffc03a401f952e2a4400f863f0bba214c39f874110aa1bfc3fd87fd011e01d416b818708fd34fe0cf81ad158618fc2ee873f0e02347456d4d3d86f20d1269dc8f913fd34e618d8d3793fe34d6516898a9a6729d44fc4d318c5e1c0456d4d2f871607c41294d2d950229fa695c86f158d34a617882529a4f1c1c31a4d258d2e226a691c2f104b13486269876a9a3f175439e4d1d91a621f24b0ca6912c1346e0fe8d091a0b1e246828aca9a330ec44d1c8fd1345345e21c83489a2b0bdc689c02500460c6a688cab319fb13a467e4d0f897a14fa4efc8f913bd343626c861b0b521daa685ca0714d62a12684cad31a0f21845634d058f0a1e3455984e90efd274e53489d29a071d0c42e4d018bd21b9c26c861a99ff178c2fe4cfd8c7218c267dc81f10a533e61fe848292ef295c4bb4cf785ee0f4c18b4cf5919621ea679ca81145d044617a8a7f150a23f447a89831372264c18c846102220cca678c4890ad6152c25589e114da271a671c5bd19c533be41a85bd011d33b613e87de99d720840474ce9902e1f7a673c8cb116933965408a4299c70b5c0474ce187ba233c44c4cdf8b721a2266ec26f0785336e41288be99b303dc07a820a99af0cc43b68cd5932a28d652d8a34841708241058c9399260022669c1570d1933460798332999f08141984ccd8c3e17ec665ccbd140533262c887d6998f135460a4cc58fda1f5a661c8f3130a0c62660c819118132fe47989f90bf532f647e89f699771b1403a4cb988820f1a65bc7d90fbe0aac2c28074996b20643ec4cb3922632c603188e7120d23864708008995f15843ee4cad819a32ae004806311c229b44824ca9801227c453688e0994f2a044c74ca5900201d2651c55f19431c243444c9f87d60f0264ec4211169326e1ee8898993313a43164c978ab6127a64ac3bd0d19324e04188e514de244a648c9130105323e47a8a76991b126c3eb4c8b89961dba644c1030c61321e10e877e990b0d945e44c83979232061b78b8e98ff31f45e48365175531f61a98359175d) (q (ReplayFast.packedGroup 6 0x214c42a88bd114a11fa47ec5e10142027404d813f02720e5c1a580bf165e3a4c4fb88fd1406186c43f84cb0f0a1e3474f4eab813a026c46e8de11656390409f4ea98636262c47c89ff1d250fa61f48e929d4f21845ab4ccd81d22d1c5a585e10dae1a4c050809f013a026c7538b33199a2d8c30f8ea3140602fc06588fd165627dc0a085f90696128443f887d0f0a14fc5a1878d0f0e2cbc5ad839710a62cfc40f88d316d533365a386930dae3a9c59980e9169617847548b2b01963332754cb33013a026c0328a991d5203fc1c480e502813aa60748b471696178404e809b15c62cdc08682f5002e02dc05d814106960e741cd8b2f167e3aa44cb88f91416187a754c08500ce0cd41998205081a105c2078b5b16d62cec46083c710520a02753c86f16ad3a961b98dfa9d4717846664ea181e6187a74fc53d16853a764fb80f311fa280c30f4e959d2a0c6274dc0a1013e20643f688509d3320144274e978bc217e274ac0591305285e46a8a169d2717842fd4e45813e026c1a5835f1c893a4611187829d1f088c3bf4e8d8aca1a424dfca8b08c223ee47d89be9d17201c3b54e898dbe22ca743cdbd11393a1626a876e9d07201c3b64e8186ee120a73fc5eb11c139f60798e7b881e0cca73cc5e50bce32aa4c7c98f150224ba73bc2fd10b939d61c58b328a031884280811c91cb29bc4724cb39966020a739c0f30c4139c6149828f08c939be17a83329cdb1f4c3e7856f0a9539ae04f809d06ca0d4c71d8b3e9cd3031c18c4e67819635ea732c3cb08c123ce4798e6390ce2d5a730c36505ee0f2c18b4e5f85ee2cea67dc0a1013e33ea72ec7a50ef1241648280629cb30d2c43f4e558dae1cf2728c73d0dae22ea479c8f311ea2d1a716c09f013a0d2c1a9847908622cda47ac86d16ad23ce7168b5316ce028404f809b010e02145ab886110de2d8c59988d71bd22cfc479887910fa1e141a5835306d22cdc597825b1c4e1d5c41b884e91e72d9c7168b530d4e2d5c7288b4310c22d8c46b886f16663954050809d0136191c5a585e11cba39641e4889b14e629dc47988f513f621e443e85fb0bf21e141a580bf094204dc29c80e9099628143104e5d88722cdc72dc35310f9396604f809d08fd39465a9886116c6235c7284e57886a11fa728c86f166621845b1809f013621e43c2878d0f0e2cbc5ad887d06960d4c722c259043a2cda71fc5e11c73032c2fd4e2f881a0efa716c09f1c5e38b45b14e2f9c5e028404e873d16ce38fc7228e3916961c0431f8b6b1686232c7284e399c7e39144378b3310da2d1c5b385e11c722dac4658e511686195c72ac6cb1655394e25085389ca31e14050809f01361e3459788550eae390412d4e399c7e39144368b470f0a38bc050809d0e7a2d9c04f86fd169e1a7471c8b2b0cae2d0c727c78719f62d6a471c36b10fd238647188e09c7f38fc5b34e4d919621e2725c86f1665392626a861a9c5f2d9c03480650d2618145a386d51c5e2d8c7218b430c7e195c5a58b2b0bc238e471ec09f013a21e443f88d911960d2c1af8e3c9c7738ec59b4e4786960f242418b3e9c732d9c050809f0f0a39144378b331c721f8442a4e458f0a383e04f8e0e9c7338e40658a7b1a7617ea721c0a1013e026c71f87850f1a1e1c5978b5b16ae2154429881f0eae2dac12d88cb1c830d2c43e4e3f96ae21844378b631666027c04e887f10f20d2c1b28353119638f659f8b3716d638ee21c84809c73027c04e8e37167e225c44e88cb07920f4c5b5847f086a2cea71bc3dd11b2226a71ac36910fd38ce06583189c6321fc1a584829c5f027c42f8e2d910a21847074e2b8106205448c8a2114b138a612f82650cf619e40a281490a92151465549e194da2782203c49b0b02131a202c40700de101253fc89b14e223f453f8c9c9b83176c6e04e2786fe389610e82589a8310046a04e2390463886110877a9c3f0dfc1a04d3189e234c270ec59100ea1b444014e1b8b1a130270cc4ef19d61de270bcc530c8230e270ac58d098d384e41188529c2302740508b4b16a6190439f4e0f80ce01a4050880310a938361b380410241382e317851f0c6932ee3638cba948716e42d688528ce7227453888fd148629743e6867310b9382621d88c7904e231a703c8250ba6214a702c4391185380e1cb8e01837604fa6ffc6570e7d2a3e2738778930b2a3c4c24dfd8bba1d026fdc78d10fd37e61b788829bef18f43184df586de21f2675c82319d537ce27486309be31e743bd4d51837635426f7cad710ce2b1a6f6c2f108f537ae1b28dd89bd30d9443e4de58bba14f26edc35310fd376646e887c9b5f2154165884a9b37079c6cac21304ad356e3c688789aaf08541a249dd94b627726a2c78710f134fe37f84e50c6534c641087789a571e7c3bd4d1b89961e0a68ac4211b6d344620b88b49a0f360c55d4d0583fa0d1267ec897156734b45384a91903222fa547ca7512cd285e36f89f9882e22da4d6cdb711cf342c30d445b94d6281a1f4cccb0c3501665408a02803f341c5698daf003d015e041842b122e295c4d9401f803e03cc5538d0715a603c4074845b155e015c56d843911820d0c40f837f1aae2b2a02bc05900ae2a540128023004221f446888cb15ae21ac5518d95156e360c4fc89ff11e623e4498898b02420c7c68a81b307d2252453789ac88b7) (ReplayFast.packedGroup 6 0x3ebe39a88548b1721342c588529f5b35ac5024fab899618b27d4c6f90c59239647280089f0b3e1423f49cb94d2272a7d3c27b077d3e961e483be9f4702fc18c4fa193e6272653789c89f3f1ed47cec65b11153e6e46b88789f3302e40bb80e49f2f07640fc4f95809204da7c9c1db077d3e46024865b027d3e3e34b88969f1b012429f4f8b94ea29cc44c4f8984121d1c3b64f8789761d727c2cf7507813e0e3da864511153e0640388b29eff09f41df4f7d89c218c27bdc1d703f13de638388c89eef17740dc8f629eeb05d40df4f6d9eda1daa7b3c37f1b763d9c6178b4716060d0410a8ab91eea21843d882f1111611ec096886502fe0fb40df81f90caa013412d4f7586fe35b27b9c6cb17653d9e1bf834104322c0c5a38f671866230446185bf011d3dc66a28c0e9ed317a46124f6786fe3da47b34f6f8d962de27b6c8570c413dae2ee88529ed3232c61882f107e211ea7b3c37f068208746158215043236ec5818b47157221e43c287871852303c4378bb30d962de407f8049003a023c26f84b31ecb174c29c4f639b8e21527b0c4df096614ea65bc3c7077e05e465b4dc78ffa371a7afc36506a62fec2188bcc939f29b44e74f5d843a0d027adc2fd08420eca7accc9d116a3d5e2098bc89eab088c1a44f539df639ca78fca7714521ab478f889a9ea310a47a7c6f3116d3d3642c88fd11693d2e27985af1e9316f44274f4785a20a027a2c6cf0da201d27a1c6dd0e42166430d440380e201cc2014f418b16177a79fc8db1e053cf61aa82fd081e0cc279dca5f10b9335e3a18cd69e730814791876a9b5300f46d44f37904e11044604f3585ce3cce41388529e630bdc17a8bc69cef2c7c0474e5f9cee397c750491194da2442797c49b0ac93cb642e8e5f0c3529565368a549e53132c794492b810603e448b8a5712553cae17b83169e5303a43104f25887e0d22791ccd506613c1e1e4889c9d97205c3bc4eb59b7a17e24fdca6b13f5384641488be91f323e45b1885f1c2124ce535893291fb23f45434cfb85ea3c0c1a68cfa9c2323e45b188a51d6a1c5c7084eb591f22d8c032806910c61b524edca6b13b523e65a588a5013e026c032806911f22dac7318b6711963b2c79188790f0a3c9436a8eb51e0e2cfc5ad8e27165e1e345a18f278c723262792c785114a028404f809d01361cfc31f864316862cac3c3878d1bc22d6c5978e27167d3c8e47c8b6b1b0e2d9a765c8f916d62d9c465887d166e2294050809d00ca01a4765835f0daa2cac321873e9e43361c5b54f1f82d21c72721c743100e3ab267dca771d360cca4ccc9c1133123f651a876a91f33c144528cfb0d7623f45a988f9167e237443c48f9918610e459b88f910fd33ee5b38e4316a6235c67d4e43914a028404e873f0c7e390c5a14cfb80ca01a436a8cfb10f13c7600c80bb1d1933ee3c28f0719f62d6a783c78716ae2d0c31c8f069e372cac0818b369e3320143ec4f0994ea3c2278bc8d110f13c5626a8f138c361dac788ca3514113c3e71d88b29e0b3c145ab4f0d912e29dc503ca6b140e186a783c7850f0e3c1a785c80511693c2653988969e0f343c5a14f0580ca01a4433886d0da53c0e1ee889a9a1f028404d8d0e9e0305045954d358f4e21524ffc9ff1a6a0c6277fc41311693bf607983571d42105c77dce9f06653be63d4885499b30ccc66c833091f30d2c73588f91665245648a80829c9f1e147274ef79a8a2d6a77ac4ff10f13bce5018b3e9de3140c38c4eef8bd21b6475048fd8142027c47e4eed8f1a220a775cdab0e3939161b98e45165d3ba63918a2b945a28aa773c01902ae3a32772c5e91d413b6e76d871c9dc70f2444d4ee187a6226a76fc43f11813b761ac8d809db701645124ed98f4e2d5a76bc78510f13b56042806711820f1c40c83491da7076c1404ed19d9a2152767c81f10322d6c3a18b5e9d9b1e1443f4ecb813a026c1a5835306be2ccc595863d01be0502764cab311353b1e44b8ec5956622ca452c8f511493b0e38e889b1d8335ac5134ebf813a026c0818389027d3af63a1876a9d770bd418b4eb9881a230275bc80511813ad604e809b06960d641b88b371656040c31e813e9bef040c6fb445188a21c72452ce6311493ace40288b29d6306b438e4eaf81960c6a756c2050ed9358e102885d0eda358c52f4eab86623a8e5428e9b94d6264a71dca85146729ac5194cf9902e1f5a666c103070204fa47cc09f013a0d2c1ac8cf9167d2296452806900ca1b5437c86d2914b021c4528b6b0e261c5439286bb199a3a9c47c8b6716c62cfc4658e3d10f922960348065114a1b5437e86d2914b38ec4528e9b11e53a7e5058a2d132d397e5028a7514bd38ee3928ccd1d4e23e45b18b3f1c7a21f446c8e3b16cd38f604e809b06960dc409f8b2a9c77028404f887f11fb1e1442a87f916ad23e64528b4716963a9c5b18ccd0dae1a4c04f809d00d2019447e8b2b1c761bf450186d310fe38f459980cb1d463a4c07989ff166e23e421c898b08fe0f241f88e5f063138f63c280a1013e02741fe847f117a214a71dc09f0136021c5b587150d762d9c4658e3d10fa1e141a5836b06e62ccc597825b03e22d5a452cb4716963a9c5b18ccd0dae1a4c043806900ca2d4c38986d51d562cfc47e8b2b114a280e04f809d06960d7c71d48a58142027c04e887f0f0a))) (q (q (ReplayFast.packedGroup 6 0x2bac00e4a1595ee0072508cb0b003926de571801c8113022400e403f807e007201ec03d003900e601c801c8117022c00e403b80760072031c9b700c500264db8008920726dc48140839442020a476ca2111d927a651089e8929b28844a6492d944224b2485ca57121523be52b88ee91d7295c4754a0f94ae28fa4f3ca5713cd256652b895891d329a44744a0b94d228f24cfca69133d255e5348956925329a4494492194d22482480ca69120127be5378a4c93c729bc4f1497394de25ca48fca6f123d26c653689b092e329b44b8495d94da2572492ca6d1249254e535895293db29d479d494594ea25120b9ca7502e5271653a8a10934b29d44d24951950225422d5ca810b55245e540891693832a045074919938224624d5c9c1135524e64e08938921f28b448749c3945a28524c0ca2d141515f652d857c892f296c24b485d94ce21724bfca6510b9254e530885c92a3297442e494f94c621722d5c9ef0b5515f64f6857c892f271424b49459386125a183c97f060d250e4c0830683ab25440ea491992a6075248bc94f03a905ce4a18172921f25140b940839232020a485c9170105018e48780629213242403148ef9216018a004c8ef001123b6476800891d723ac00448e991d20022088c3510221386600a8e18841700d41054f9990fa31627a5c03f1e953b5621f8ed49f2f23746f04d938e86364a7c8c39d1f3d3d061ce8f909cd70d2c7354cef807e33ba07dc03301f50b7e04b82de835f02540d741b3812a06ca0d8c0950361034601180d083cb00940f240fd806603f207cc03301f1083e01a820e841b00d41064211806a084226dc03709b5137601b84dc8957009c2554cf1804e33c2256c0270959011601080448087008402145cb8132172a2e4c0990b91011e0108046819f008c0674ebf85363e5a70dc0a11e8138563248ebe805f00bc70d45df805e385227cc03f09f113ce01f84f289ef00fc27b44f5807e13d2262c02f0989013e01c804e81c302842ef402b80560382071c02b01c5039601580e485e7027c17941bd813a06f20e1c09d0385012e01c804a809b00e402641bf813a06fa671c03f19c5041e01d8106821300ec084410b8076042a116c03d0459089e01e8226821b00ec08644c1805e1302073c02b01cd07ee01681fa838302740e0422b807a08aa117c03d045d08a601e8228898f00bc26344c3805e130a264c02f099107e601681f883eb00b40fa41f7805a07da0f9c02d03e53dd604e8f749ef700ac7cc4f2f8b023cba203c02f080d3d7e320862c9da306b41b184609ca3061c36a8d0380e6102a675c049027d264e2af86888e6b1cd45818b470866023c4c982f119d61e7c7e3885294e71cf439b81bb0cc5264e39a8431179a10d46198b03168e10cc047840d18560bc45398f5f06960e641cb846d071630bc5bc8bb31196234417a8c31184e17546818a6b13260ccc0798c230dfe1cf43688fef10fd340e4658c311ef623446138b4715722a146818ca50da23942681c34b1da1297e53a8a5f1a053dee402880710a21fb46164f5f94e60bc439a843518662c0c5a38433011e2ae47af8c270baa3dec7f68c2f119630c465288550f5630a27afc8d1119a30bc42f8c3094e71cd45818b470866023c55c8a73184e3dec6178f5f10f93fbe5a38ab90f0a3fa46e38c289ebf1cd42188bcd1ebe0d7c5d98b7907d606ec6ee4fed87de06e42414f7b85e20e6443087b111163fa443286590caa013412d825905523dea539ca7306960e644894a7394e63f866188867185129ce39a8431179a29cc7f04fe7836a120a539c735086a30cc1788b03168e10cc047840d10c21ec452188651fce22d45418a7514e63fa43f088970d261a5c61286891fd716fc2d888529fd321342d988549fcf0bc45818b470e6a10cc0478a43185610d4619843115722014403884d185a1fc467681f9045e094a415c55f10561f5a7eac0490a793d8e1a88cd08e6b1cd46148861185e3d8c61988cb10ce30c27b1cb03168e23044138825011d1cd67b18c0f1faa30ac39a8b03168e33aa7f2cdab0e413f567ea87871fa73ec46174a4994b629227c2c4e90c7e14d27bbc04902813d8e7ea8785168e2ae47bb83ef07da01d417885d91ec630a27bbcfd50f0a2d1c55c82f1185211fc7bb8fd29ecf07bc12d47359faa3d9c5e68f85181e3f946158fe10f0a2d1c1cc888b0ef20bc4426885309021cd42d78f409fcb3f543c28b4715721e1c6178c2905e221341cc8dc707de11ea7c2c2f11f0a0fb45a38ab907de01d47ea87850b153e161788fd50f0a3e127f1c9e10a953f867f08c2e930f29ac4c34fe19fc230a2522ca7514893f7e0ba847c9f8f16bc3bc4f8588f60e5c5a38f6b1f09244e43e8c2e920f3f2c4068083122629bc4838fdf1f8d3f864378e5b17653f7e3f287e300c53f76259849e9fb717a46114fd98fde1fc403a49119222020a7ebc5550fad3f567d88c2f1cb23ec46178f67179a0bc423d83eb1bb62eca7e9c47b072e3e127e8c29f05013dce7b98b789f9f1bf44614fcd8dae230a7b6c4d51ed93af626a8ebc9f971ab47e4c3e511353f1e44c889707ca0f8c35580629f8b0b0c16083309f8710a47e0c6e5116d3efe06383e506313ef62138cb29f7705bc18c490d80c628844864fb98dd23ede2f4861a9f6b061439c4fb38d2e30927d8c8611851) (ReplayFast.packedGroup 6 0x29c46968a7708b6261c4fd84130846108421282f707a6344c795908f207a0c640f080c5019643823bad0991c2a436c4308c390eea2f52870d0e321c22cf457c90d2a1c71b7c2f0861f202a00cc86950e1a1ba385486f886121722f5286fcb051692434a86ecb2915ca434a86dc8611116192461c50ad8826108c2108425081a22341d490ad173a2cb45748ba5171e2e4c3538ee114e229ec6968a2b10fa1b2c1a58b6d0b3a1b7c86cd03f173142b685690d79f3e3162856c41308461084212840d111a0ea43538ee114e229ec6968a2b21aa0d2c1b48367163a2d846048bdb170e42b42cec71d11661c640cf859d08fa120448882a3128e10240af81aea15b103485650d58d4e3b8453d8a2b14e234b453b898713f6108c21282f707a63cac847903d1a260c640f080c510fa2c745b090d3a19a4276371909ca19b24448668c90a1a3032409050cf8f3a36c2866c905094e2392865c28d076943261c0834301d2040c5da90c78dbe424a862c80718ad430e3d4884ca18317942f388e4a17f02b407e50bd9222324448a88e9120a41e425350bb83b609fa6afc99115060ccc45b80e91abd42e61cd864911161dd6081862f0c620d0c1a287050eea10dc00982289b470f2c6d150b78bc2310a85acc0d081e2f7a859c9ff1d2542c60818df38c8e37ca857c22309e24232856c6df207e30fa855c3b32153050c34650a790ce2c42852c86716a9428e24689eca143219c63144a78bca129c2fc509f90fa318a801c3331f8a400c07d509d9b421c6284dc8671805385659b8b2b1c2a2d2a84cc39b07062dc284bc6450a7d42562f2874912a5368e0658ed11b460c62849c5e10c3d42462f08952a11f0bdc1e880cd0631423600a80110079422e02085169b170af46c550898b6e3cba843cbc3210b219c5dd508393e2172283fd07f18b542063a28747192541fe4338c52a0fb12842fe507b90ce311a83cc6a90d4a32c283bc369207b0bdc81e507590ce313a839d06920e331dc837c86118c941b608e8939147139e60f081e31cf141ae0818381068534e60658d391c7141a6433885f18c5419e2cb854ca0cb17942f388e0a0c71a948215061974e219c5cf505f820604ea82ec5f111d1416e1b4887aa0b32d6458a8cb2a0af16ec38850558f5e305a829c78d182d414627e87188c7b18f4827c1030c5d41363a4904b8bde27b2824c1af0e45411e10181ff192541161b2887aa087171c38c50418ff2212a81fc103068540f61e7903b83c60c5a4e7c9cf138d40e62f885ef028e324a7facff510ce2f0c5d388611f3e31da808c5e1150a2a244fd845b2022254a81bc9a7142638a41d850359a1622ca819c0cb0d2a17ea818c8fb151540be17e8355066140b62108ccea057108419950298e86201c4f69027950622ca812c5bd09e5408e3ca8778a04316bc070501f884a108c659501d81d20d0a80dc14919554066472892701f1405e52c8814a02b026404a8720a0271e6c3bc4b4f98a630e436c8c4694232d3c00a801100262842808ca2b0c36401438c500f895600244e65005892616642fd85f9018a13f42b89004a01b2664198500785ee27b27fad0071fe9402e4e08ce51c521f3a7fbcff702954026474893ea00f217c63250058956271c4e788e10e8e1372801c929122940064f68a829bcf06340a28149035e379c07c4fff835e23bc4a549e7835e15344f3894a9ffb00dc2cf84dd001227527fdc85f1881279647489e49ff32edc36c8bb49d53032c7544ff59fea318a7fbc93d19213fd643e8b9f06d22eea7f9c5e90c3d3fc643e8fef9fde0dbc1b28b8c9fdf2e4c1b48bae9fdb21f47e3cfc706ba0da45d54fc7971a0d4c5c74f9f86d221f27abcf571f3e31143748c369f3f1b6c36f8c349eaf317462186d918a13cee17e83309d7f09c43ed4e8398b21a5c6264d758e160052593c5b10b7614f2591c40f079a117a58fc27d196d149e293852d109d2c6e5308a691dba299a58bcb17171e0dcc5b84b1786be0d745b64b1398ba1a5c6284b0f85a20b540ee4b0b84421e0a583c27d1fb21f62581cfd90fad2bfe04685b70fbe2a6413f4afb8f3a1de257bc03f007618c2579c5bb09f12bbe3a18e8295cf315c34b8c4a95c72b9c5714aeb882610845e44ae7916e2b647ab4ae397c227e45e34ad9884222da568c09b009d2b366298697188d2a7645286bf15392b060828342957b0a643ec4ab980e2056255ac03f007a1e0a30cc61906692a4e0ec8a92955b2f541c48b80953b1a04361807515331f5c14f87de95270a6c0f94a819b22117a53ac8cd1d11007655e801c94d72ae45354a69956229a2533caa914cd299656c8a6494c72b145314a6195aa298252ecadd14b9296e5688a5a94af2ad452b4a4d954a293251fca9d147d28f65668a3c945b2b245164a219542288250acaad142928465608a1094df10c46ba408f9532023a4dbca99136d00e6014803894db00b475f404f8052013a025c02900950136014804c808b024c02240438126010a023c093008d01160188044808700c402140478062011a047ca93011d005600a808e8027004c04740118022023a00ecb07003929ae581801c94d32bec00e4a6795e60072532cb230039298e587801c94c32c7c00e4a5d964e007252dcb1b0039295e57f801c949b2bbc00e4a3f95ce007251ecb17003928b6589801c9443)) (q (ReplayFast.packedGroup 6 0x23bc4f3c94b031a06ba2b4c86117750af684e891121f2251c2ba904880bb3fd402e82bd175215a488c459790da30ca2b4cb131dc229ec5158a71138229dc4fd8c51164a2b6c62e82f72132178c1a7836906c20d9c4a98bdf18f22e2c7d986790cf605140a48147092a1c7438c81af0b2e251c4f3874b11c10af602e83a91fea223415e8569173a2cb45748b9b0d2e4484770840d084a108c2098a7714e229ec5c989fb1a5a28ac8698b9722262e4c5ce8b9b0db62ba4596834b06d61672869c6db0696178c71c859c8ad30af402e8ff5069e0da41b3856921fe31145e98c5916fe218c7d98c27116e1a7486950ffa2422f446268b7d10c63ecc68c911ea1a72acc7704569857a0da42b490ada1ce31622b4c2bd06ce0d841b4834f069601747fa856910c60af41a58361069e0da41b38ff500ba15a487f8423084a10341d4888d1d062c745b08c091dc229c453d8d2d145616722b4c423084a10341d4888d0ad234647708a7714e229ec4e08d2d145642b436d88b321a62d14580859d17f5434e36d89fb084a0bdc2f189530cf219ec2d187c7092a05144f3c5f90e3a1c642b889e6a15b2c245a68bd117fe2df42ce8fb38dae437c7ab4d198d4e3eca2b4c423084a0bdc6178c4d1d062c745b085e30db63b8453b8a7114f6254c4e08d2d145619e433d88b30b461f1c24a814511e2242c4f5894b0a9a06bc2b4871e857b017417b8ff507a60af45ce8b2d153e2ba45cd86970db644847708425084629dc5388987138234b47958319116621f45d28d1910c62e5a68cc5e3018a254c33c81cb22390af615e90e71f31281e54284d5140d0af602e8ff51a32448443e8c4d10c60af268cc2bd10c6104c2118421084a103417b83d3111a0ea455f86971dc229dc5388a7b130e27046968a2b1a263cac81e831903c221f458e8b611a3242b406086db213a1c646488cb111ca15a42f786789a3330245ed8b61163a1b6c5c383810b392afe43e8c4c857b0bdc1e990d322422afc5848b4d184a1a9c7708a71134634b41d888b5116e363c15e86e51a31448634b86db223f3b8486acab3116d434e86a8fb105ee0f4c3538ee114ee29c453d8987138234b45158d131e56423c81e831903c2031486986db0bc622cc33c89530b461f1c24a911f0a9a27ac0318adf0011447e2b48718a1a703143538ee114f628ac5388d2d14ee27ec211842516122d3486950d5a1aa244a88ec5a3092a324a88dc193015a053288ccc3310da319a88bc6b311de28624c2c1e3207a0a444c28244a22b004c510510f8026298287fc86317b643fc5c350ad9f96323c7df405d80ba42b4887511390c62e92888ca7b14561c72821c6ab2085443e5cb910d90da2e7a885c6230c3602c407c50ad80ba43ec8565109817e0c72883c0a50bda187a87cccb121f23242882c2ef10a944064038c6aa15b017488090aca2071714390510186d23d0a87fc6d70dbe18f461f50ada1f642b287ec863168943ee4318fb0a1f31b8c84e8da10d563ffc39040218f8609a200fc0230042007c08e50f7897a1d7287ac86d16a943c6795903d21db078465550dd8bda02b430f50d7921a29443f350ad90fa3d0e617842f90da318a02ec66905ee3fd41e9805d18ba2b6c5928b6916d62ea43538ee114ee29c453d89fb08b6268c5159099069e0da41b0836717be31e46068b8b2172310c2f08e971d2643ac4a9848d019a10bc1d983b103a623a449f814d0dc2062c38e442f885e06744a6c18f0e3910be74980cd21d6178417b842f05760ed40a6893f127624a44a380f9035e18848028722885f10bc4da894d010606bc7a1509990fa385663c877590c2319a02ecff52132017487387749a330bdc1e9890b1222250470a8ee111321abc3588905207a0a3468c89829c2b0bdc53b8a71130e268c87883b28eeb435c5ce405d85ee0f4c3538ee114e2268c69683b3076222d445b82bd00ba1a9c7708a711a5a22dc37186e5116a0f4c17b89a307620af41d98a7b145629dc4c389fb1ad619a46b990eb0eea2cb4574890b192225040a680cd063a17ec0e490c08eeb27ec87588b70dc61b9436b88b5057a36dc4c3866905ee42b41a7836106ce1dd45948ae521d91dd670a90dd17922f3c3248774a1e7033418e50dda1d619a486e90df169243b64858c91128243b286fc649209d437657c90b9160942b64fd90eb116e1b9436b88b5057a36dc4c3866905ee3cac847903d063243c40f080cb127e250486e90df12ee19241348d5f0c5e42540818af111d1017637186e50d4e3b8453b898713f619a417b83d3215a2cb457489111922255449e90eb029a0174066831d03920792856c669215943c617b908f063243be062814ca15b1a9c7708a77130e27ec17b83d31ae642b41b48b1d16c2324449e90eb21db0534066831d0bf6078486050eb8bce03142fd50ad8d4e3b8453b89fb1ae629ec5158a711a5a261c17b83d310fa3cac847903d06322c745b081e1018a434a84ccff5215a426487350e9946a253a873c86118a536163788d848b4f169c30d48e78de2239c6e65099a13243964308b9ea133104c84c90e390c2300a86dc7af1115426684c836706961a9c7708a7713f635cc86d90e190c22e0286dca7114f628ac53b845b13f6108417b90db0dbe178430f87190c3625440199004a1b71dd444290daa1331a9c7708a7b1456) (ReplayFast.packedGroup 6 0x469e21f83bea3372d4c009801114c543e63468691030e160c03a420b806e32c487c40ef994e254419983310e8a03ac077820aa2eb0f4c34e8d37863234dc2fd50f98b4a067464850cb86660afc19a44cd8bd61334310509f843a0e1c12b484981820bec18c40fd8f5a013e024853a803f43e402e801f009e03f47cf8c6281fb0ea44468405084210347cf8ad516c62f6c07e8b870cae190c32781bb07022b44617848105460ba42048187030604dc07480ff109229c4770869d189a27242ea86fb14e527260098015007521266178c3f0bc2307402c861f0c421b5c26584d514e631ac42488430ef103f65b08ad307a6104c21282f70e2e0d9c4c280cb228a260c4c5898d134634ec49b8a7d1dc2226434e86af0d621f844e48c1d0082383408e81b3128e252449d8cb12236432a027c0fd00ba0ea487c888d003e10144528421081a2f5484f804f1701427e84f80fd80ba0ea487c888d003e10144528421081a03f47cf8bdb009e2e1a489c1bb028103f602e83a921f2223400f8405114a0f4c2098423084a0bdc38b810f0096244c36580cb228a2b5458e8b611306262c4c68059126e29f477080fd0d261a743588c1d189a38340cf81b30e76251c36b86f9122230fc26891389d8b1bb46e6498590da30ba489c86d122503f6762805c803f43e402e8985233603f4365801f18c503f62098421081a45d200fc5f307a6104c2108425081a0bdc38b810f0d96032c8a28c091306262c4c68d3b126e29f477088990d261a7435787e1189a27243318c1d0c261be4706801f01fa067c2fe847f0e7a1284424875c939334b45b08b1d09f6177431f87a9187e212c2f088050bfa2544459848d09561bc44e490c8a337104c210840d00ba469c8cd86cb18c5469e2098421081a01748d391759f3e45d460451a7930a17cc87c83d308261084212840d05ee017438b810f0d96032c8a28ad516c630244c5898d009624dc53e8ee111321a4c3f08ec5183a383400f819f08fe1d0417485d50bb6212400a84c10eb9469640b877a930b104c4c28bfb10da300a4c2c4130842103402e8985213e466a4c2c421081a21b448989849d8b22942ee87a90a7e1d5425d884b10aa2014177807503721d0439f86930dae3b14770509f86ce427a8bacbdb22ea2e1a8bbc78d19e926168bb8bcc803f3e7c5b08367131624dc00f80410af638348d2816b036631ac4a4878b130a32c28d2c041131624dc1b38f9f1c1a04745ed819f01d211fc7aa82ef03e503f602083671c1a04740b581b3016203f44a3491386ce244a87cd0f920df217c83751a38dda22ca8d0c6e91871013e0dd838109020a8c204818703061d040a085dd009d467e2ed8740a33b06ec1c08140a337300c5ea91751701466624c84c0a32f0bbc23f51958bc619ea8c9c2ef10a143be18e90ef076946460e581e49b2f365c538518f82ce445a8c6c0cb0239462e06290f0a30f269c5429186a31324e4506518787621efc45a505f8376417a07cc5e1018a03e28c2ca71138219e28c1c9ab14f9417e1c0905ea30334ec4bf517f83761cea719c3631c6545f62f08b969237246c37a517b8dfe42328bcc0cb1c1923e604e80a111f21cf28bbcb7922eb06ec1c0847ca2e712a428648a5a2e6027405088a50e8133360dd8643199945ce04e80a10e7d45c601b80330c4145be122824105660b7a8b6c06313e945ae33f86790292051434d8caaa1e70bdc1e890f2a2d30da41b08c08a2cf18fc64c51658ed6215c30d4ff586da3fd28b1c6ad07ae226a256c4ad13962422760cec1112d458614a8898a2bf1f9444c515d90da2eca07cc0f90c3d456e1028f3aa2b31d1c0ff876ca2af126c2c084c2a2ab3b0438f51539d821c8a888d1111dc145464338c7aa29f1d24474514d899a45028a5c0a501f5452615a82428043074c0105147930e0c62647cc8f1dc145161b38e32a287323c18c48fd9022134c47e8dcca28317ac30d513f8c7a2d2289ecee11d821c626d1c3631b4544ee09e813f02fa070289cc5e10c35124e24984dca26f191464c513593822892899c413116d44c62da8564a25b033474946998d3244b2897c3cb1da144b60a2867a9a3707f468d512b835e242c4a55129844a1e0a893c0e90239449610f8340a24705dc05c802aa23f26944dd40fd924a03f288ec78910f53eee17b8fbaa2331e5c6d84d8b85ee0c641d983b1018a065c6c54fbb87a23eea889c57b196139a617b83d11cd1368e17b8da2a1ff09743ec50f99f3e428463b50d387aa226414683b0a19310942118c90a0570bf48154ff58826434a15ec4371665017602e8ff5057a2f1206cc0d9031142c645b8423084a226c44b8719213a0f542ba8cb2857b0af4824cbb310da2eea589c78919e90af67d9904906962ee43538b3115462e347f78fc706de0dcc5b782bd21922a145418a8913f6116c6b58a2b10f2226c44b87890f1a0f541eb8bbd176242c45da86df0bc22c4a864cb6f177236dc45b8bb50dae040c31786471ab62ec22cec57f01c10af65b786a716622bb444683a9081a109421182bd14e229ec6968a2b10f216743c4878d0dbe2ef45d890b117690af62118425081a2dbc3538b3115da2a8c44d889707aa0f5c8648a29150a0af2864c45b2191434e1e681ad08c12cce5998011002a004c526504990fa3ece2b48bc096273a5c30f871d0af2)))) (q (q (q (ReplayFast.packedGroup 6 0xd1491f8342a56b09f43ee43f387e60fd403a51d1888220c4464517b99e601648b2861b0c46204442b85eb0bda47428b2ccf300b2459282ec3ef02aa06227c2c591030e01d2793c5ef20b91e062ee879d166e13a431f8f85256a45ec79384c7080e163c3c092a510421bfc2e0478190461e04163884e9e4f3c9c37f92a51046433a95ac79d223234c441192a4a2f7006c3bc862d0efe208c8bd4ff78cfe19e40ca81671fed4ace2ee864b0e6d4ac63cf92af84361dea956c3d307c610ac4d88904a557410c38c871d0b8a05a465952a9906a4a9e21d88c0a54b2cdc0098011002a299a951c2f110a94a8645a8d8f001a0adc648529fa53a302c4698c7aa53b232c46c8c0ca3934724346529b819a45046e98e92a5332cac0098015002228fa94bc2f5069a0cc28a0c1ab0d521c72015c183005543e624391408017002c87c517b801645ea4e4c00b13911fde00587f6a15f002c857508d80164232583c00b160d2c7e0058b1e8113002c0444b0380162c0a54ec00b153900ee005803a8117002c045403d801600f257bc00b15ed00fe005803e956b002c55a4dc78016371a7a2c00b1e8932de0058cb69fb3002c7ec4e1d80163872652c00b194935060058d409977002c65d4075801601d294ac6e911654a4e2c28564a523194409c528f82f20562946c29b04fd4a2e0be847ea51306040df52878bc23bf2942c6df0e314a0e1ee889ea50317743ce8538a4ff18842d2861ea4fb03c430f81910235395630f8e55023549ee1bf84311eb949e6005803d00760bd417b8a671e4a285293bc43924eb0dfc1a352738caa436a938c7b11115323e6478cf6a3cb20b48f2526f90522302936c83b0e7949ae3cf8db8a4d31354933c5e90db2186a932c4f50c69498e0fe80e9069149660209258a4c31bc46e65211a42208a292ec1590d19484616a9210959317a492e400b80162b2292fc807116934160748d04a4bb1ba430f525b8baa212a771cd6b1dc549662678512a4af0a441225255833e3e52929c6a7240a216c71c5251883632ca927c6e9116d49362f486d90c3d492e2f084d5238547863538e96a13f157c40d87d695bb1e8c84f4aa18206190c318406b8bc21882014c689001f16fc3eb400d831e064445b400b801e0034005886114c200a443e800f001a002c4308a6110ce299403588d9119629a456e843923c100a6007800d00162184530886f149a0d941b48a6900522a82924c0cb2445491e1c09245820636ea921c1030c863662920c43f119148fe1698228a47b226491dcd6b137548e61c081bb08f148de1148348a46b0d041a48103074d48ce060811c805301ac1bf87ab005148c621c88c085670afc159522f839e071c18b42b38566117a916c5990b9548ae0528caaa4531294655522781e6424a72ac19f1ca9489634e889aa447178c34e85fa942f34b450b5221950a285a81dc3d92075487e1ec8317051e117a90ec21b0f01486e40f88c8a4330a2c655521791b61a9c77052159212255c0f252138b4a1daa806c2052019484616687d8a41f09ec3ef4cb985ae1122036c27b197101ae036806aa41b0f7420b82f5069a2a145459207930e3a6c47d8317066208cc73250ed919e1a7437490d51e0539961ee88cf08bd105617a834d082a03dc1994ab183c643b2268c6f109a2186a554c34d081e3992035c00f001a002c5308aa900d62ac45648867240d482e45b8d8f1235482646c86caa40f3b74532520587ba032c3538319130e29dc79f520385a20f1a280c0cb0bc246e418c89831316016449b850093ff032c4ff8e3e9d3b178c71f86e91d392b5608e898f066901ae564806b10c22b528fcc39b0cb6436a4d7d143113101ae03589ae8bef208c166877a8a1b17dc28651f5901a24428f9c4290666066c45b4aa5814e052a035caa500d62b7455488cb1cb5475e36d88b70cf61034562c14307812a96007800d001647d2489c6e9132e2604750408f8cb2244a035caa923ae47e48f991e1086a10ec04787030b62003457f806b15aa01b64308ac880d72b14005800d001e2994035806d11ae47fc552886f1006480676b884aa3ff235c72d51fd8912152a8fdc2e908fd3bee0798efb1d4147e68eb88bea3b7476c4cb51f18bc647c2236c46d0e752536370894ca3ef03dc30f49af954a21bc56443e791de26bc1f351f594ca47ce4338ac8a3e3032c8ba51ef87e20efa8f6c3eb077d3f062128fc0a3d715c42b98e96a3d305c40b68e92a3cf086421b8346a3cb09ec3ec51e3882e0cc28eec4391ae100b6410877a805300a401691dca3c323048ebc82723ad477e3bc877f1046089a8eec2f104b546268c4811c9c1b13540208785019617844c489831316277402c8d3b126e145472485fb1c1a170c36b8693033e1cf28edc9811ce53a562f080cb1d2a3a828ecc1ad1c7e374c38e51d7904a023a8eac4d51e71474e21a88c2a3a31dbc0789046a39f254453851cd8bc2472e7508ccb1c7147262db868e8fef1fdc3fa8074a38f08143a2833501ea23a28e2c07100de200a8e1c62123833c443b751bf89aa1e2c020876f145f28bc28a51bd8f5e14fa819c5e3206546ee0aa868ea373178406589ff0bf946de24c84f8a36b27b44c851b3900a21328d8c17b078946be1998cc39986264214ec3c7053a102a8d6c3c1053a0f1a8d5c2b9039a099a8d4c859062d) (ReplayFast.packedGroup 6 0x235c1b5836516562cfc03292fb113e29dc4fd845b165e2d0c3238b4b0bc23a4c74b80bf094204dc7948538913f0d9459f806716a6235c47a8b470d4e3b8444f8b3b079238b297dc06716a62d8c97cc8d71dad4bde4668896a5eb0f4c4d752f381960d4418c52f18dc63732977c3d311314bb620b9296a5d71e543bd46198c323a82974c1d903e94b9e0818dbea5cb09f43ec52cb842a0d02929c01701c948864358e351665440e36b8a909ec71a1c1e04f0d90323c2e21a88c09e13006c2634f0785ea0cd2782c37310fd3bde00d84f29de710e470f4ed98f3e09626f8c81f1be13b561f888a69d9f0bd47b14ea79d9222d273ac6a7112d39ae084923e9caf1b7c2f086a71e19394e37191029c9f2354725c6e51c8f106c45b4e3d93f6488a707c1fb03b9343e1b1925296d72a1422d909296bf096c12c81d703f12d6e24e84f494070d6443e48f988b64882452c5e90dd23922048c01702b1019e0488067168e2294326864b16c62d0c47c8b2f167d23e60338b47114a19345b1864f16563784048c067168e398c5b388a50c9a193c3258b6316562d0c46588d916d62cfc501887f0142027c72740679cc62d9c048806716d623e446588a50cb22d8a47cc8f9167e024445286590cae2d8c5978b42966f22dc0cc861e965f027c04d8085010e21e443e87850f0e1e341a58b5b16ae2cbc713825b166e07c41a98b3295c31f847848a04936f0f844a1c6b1113523e604889b70cae2d0c0338b6b12862d8c7318b67119e23e477b4a978d5e12a42fc49b79cc62d9c0338b6b119e250c5b189b7169638f443e49e9894217fa4a1c9430121019604e809b00ca050409f80b701c9250e32c88a491f3019c5b58e6316ce233c048887d10f23b741b78785166e343c59748f386b20cda193c679112e01a62a087e10fad019e04888a50cb22d8c7318b670142027c0338069064e1e144798b5b103e1e543cf885110062cbc937887911b22cfc43f843906ba2cda479c32711e6027c05088510e9a2d5a479c091114a195c5a188f909aa0c9c3c2865916c61784050809d013620147678f130ed61b5c5188a370e7a34cc4c086930c4221fc2fd80e9069602fc09b432791f20244452865916c6195c5a185e11cc62d9c050809f013a215442987e1100a207c40c8ecf16b62d7c26a87871e261dac36b8a31146e1cf46998d6b148a297c4c086931e0a17e43e787cd0c4221fc2fd889d0cd212a425281d1075616842a580a51cd60c9c4f48942812317cc7318b67013e392c30988f3114a3a9c5b1866311962dac0488b5b0f3a207c7b54091965623cc7318b671d4e2d8c4658b6b11b22cfc5018ecd165623cc7318b671d4e2d8c4658b6b11b22cfc50185f3114a392c309866309f61784050809f013a026c7b58855100a206476787e116be383c048873d0d263c143348e05166e03cc54b8ae113222814310887f09961e243b38539165e0cd43ac82f51cea096a570cd33148a17e43e685a119e12a5e7508e5f140a2cec6b58f071cad02467318b6711e63a9c5b188cb16d6027c2f988a51c96184c33188d9167e3dac40c8b5f014221543f08ecf100a17845958ae1013a02440428a97010e1b5c37e92cb117a284423f83c9113a29dc538845b1382402c750861f232a2cec59b80e902863b52479c8f316d62cac7538b631bc23bcc43e48f38142027c04e8e470e7a1b5c47988b3100a214c76c8f0a91e7392c050809d1c8e1cf436b88a50bc22a144fd845b0c3e186c2658e530caa2d0c7248b5b0f363b2c4794e538bc22cac30985f30142026c5b1866310fa21e408987851ca617f2723ce6316ce2cac04f809d0d263a9c5b192e5150635ac6f0887d1c8e226a972cea71e1717cc4528e4b0c26198c5b18b2b013e02746f0887d10f22cfc1a5878509023dac2068f0aa5c70d5c06583dd05ea330c96a52e191e2288c37b52df81960c7a96ec0f10de6187a95ec37f1eb9169e2d485a69b0b01646968d849c972d2c72592bd16c54b6e06592d99e063c866de92229c972d5c7258e6316ce23e479052d7879a2262725cb2b06d6392a96ac41719a14b4e2b08688990f1e646434f1b928e06c271ec3591c7a0dc478d52d183461c72967c15707894b364f985c8a597021404386a70d3a2d4c37e8a10a593045c38e52c7946a2a1c53a52c58bc23c52961d23b08c14b060ab868e9caf027c04e8e56a57b190445252bb85fa43a247ccb4b0e0223e2780c78911c539167c982269a1f027c04d821d070a0962183c8eb060d26de4db8b43257a2d6c95d8613013e027404d8d0f10f221f43c6834b1c8a2cbc5958259028204fc10e8f00a57f050409f8f01816e0432687c785257d26de95e8b5b0f3a4af46878b5b2576184c050809b00d214f429f8499098e21f404f809d01360214043834b1c8a2cac09f8141016e043406f89b704462ccc12c8369165d343e95e8b5b2576028404e809b0f2e343c29e853f168e132c25085e12582281469985fd10fa02fc1a58e451e014b062f092bd16b64aec04e809b0c4203a443e834b027e391459552bd8c264af495fd2bb10f14af63af80a10136021c3c28787168646de29e91b70a7d4aee46888a516a51fd63fa84b70fae16f424f52b988624ae40bb8c9ea57321bc037843106ee0c8c1a083bf0782076c0ba81f5048e11e295bc2f11099186642d8618a47f)) (q (ReplayFast.packedGroup 6 0x13fc31080a50226033a8b6c4ab0f22001c1b980cea093421c9b38bc5081a4d1440286df11722a245158a831ad62a1422d89fb16622a8c82485e10d4e186c44b85fb0bf21c6444d857909fe16642e4829702da45b29acd353100a15a45e0934526ce2f1443c840d16622a8c3c38bbb10da219c5d98bc30bc2339c5428a831ad629141d586a7269a2ee21d5ca3313f6225c2fd85f9113615e414b816d120a242403189711396294c25587e70e92425424384890fa61dcc1d591aaa69b219c5e1886d17660b5c349869d176e4d349ac8688a6a701942b48bc1268a4d9c5e2887d10f210349c987e126a62ef45dd886d10ce1fac6e38bb317862efc2f0925f100e1d0c5428a8312a635ac522889711321f343e786930d3a15041d58bb723762eb29a9c7850ad22f043bd877926a64e1c7e382f110a616bc5a553878f0a1dec9c38b4aa6a731f49a98fee935b17844d653998fc24d9c5e2840d268a2eec43688670fd62ecc5e18bbf0d4e33f492f53938ad22f049a29367178a21e443e840d2402170c9c98bb90dbe2eec436886717662f0c35387191b5636da9c9c7850bba2ec43c3878d177a2e346dc8bab256e31f2900c56917824d149005367a68a15a45e09393117a4d9c2d8920127322eac21c8baf0ad22f049c993670b6216ec45e934510f221f43c293871fde0dc45dd8bbd16de1d543c38bb1009214e29ccd39326ce15a45e09345064a4e6443c887d0f0a3f1c9cdc2f11fd54e662b48bc1268a4e429b3d393117a2ccc1679367177e1f643f58bbaa6cf421c9cb8bab0ad22f049c48c7d268a21ec9c98b3308822eb49cb8bab05fa0b249c48baf117a4d143c29357109a2eec5de87e110da1d0c96b8bb314ee4d9c4a9495d92ba25529cbc44316654e560dd873ea72722fc16b882516654e4663e887ca70f1e142b48bc10ef236e42738b8d0f1a2ec2552c67d0cf2065c55253458ad22f049c38bc5210a2f0c46c88d7175e2ee49a2843b1afa2cca9c7c7b310a94e3672c8340a7170b8c4285345a70e2f14461934511814e2621d8b32a70f15a45e088cb210d4e161778482a7073f1c43f4e31837238c29c0c6ff16654dfe03288a123263d129bec065109a212c17785db1e8a3504453456990ca15a29bdc9fb1d2d4de6429884d0b861f847608718a6ef0194127804a8b3b16b42ce5375950632729b9c42105fa0ce29b8c8850e6d4dbe14c82f2a6db019439681b91fb221429b5c2191c3d4da6059814aa6cf17842f18bb50e0e2eda9b2c88904b14d8e3cd9356a6c319145ad535f842e095a9aec2250ef54d6e4f68a8311754d662dc8b32a6af1dec3bc93558b762d2a9a9cdb917554d4615383bea69f1bcc45b81990c494d3637d8b32a6974b5c9a4cab322654d1e6b592d69c5734b44e088b7116619e416185a31c554d162df882716654d0e2af93418ac213ca700c39b1c014cfe03287af0bba195486d873707360e6402591bd0a7a12642ef533d8f5e195429a533b975a0bf45d553398b06159299bc6d90e3139ee1a68e7aa66b1784999d1cf112d4cc63488689265f05ec0ac532d80de1b52995c0bb02b14ca603288c319c622fa4e4c06500222722993cc2b177a31546028d0f1705346668c8c270d3a3112992c4070d221a240bd93238b1a1b52990c21906814c7e0e081c302fa012409e4cb780ca09ec65b531d8306102a98dc5e11e5a217426c84d71332336298cc44326254c5e3859315905e22fa989c83111814c46385930f89ca18b24c7c34d05ea03cc06581ad19a2263c08d530d85ea178407980cb06a233444c889971a6624dc4c085fb0d263952661ccc319a14c2e0328013002a004453253098a7614f42c384c6a60b4c146c6530785920962982c0650c821c0445f930399c618b2980c04904b54bfe0248258a5fb0b54050c06501414bee0328d7500260044952803d00760d22802c85720094ab61ee92ac803f0c2400f51758bc645d2890c8cd224148161849204a5ab0d5c96a4e9585ea3a528b5c5e322d54ab61f292ac81f3032c07c401f8462007a8bac2f722e939e60128e78a40b22a402e5047806a411a3fac7871e2915462a887f4a3e30bdc8f84ff591aa3fd274ac3511d2944ae04a912aa0b32b2c82c503b86c648127fec3612075123e2478ffc95ff16fc57f4e8b8e863a2a958c82325614a364678f02a3cf20a43c150bf86fe479a0c9c193217d00861468020a1770b3485d4b5b8b6a2d6a846c1d925193ca605d81069d77128429a4e638a7616bc29f4e2d80ca004c0088015147936a60328013002200545344a8f951e2d8a69ac4e715f52d9e05d810896c70194008801500262ad25abcba5043a31aa5a9c0d701792d2e0328da88143004c846409f92722802033c1df09421d72032c0670142027c0328854968f22dc2068d5c9687108479d406796ae019c3d48b4280cf2d5c033886116c52cfe1ee8b2b869a3aea033c0650142027c033878510a9019e5958b3f00ce2d4c7318b6711b621e2595c06516562d5c050809f1a692cee36d86970e312cae5958e6316cd2cbe6998e969657019c5a98b6311ae2cba47acf2f0d11227e3f287e31965027621f83408137040c1bd834480cb2d5c3f087f900ca2d9a043c01902b10216323853e80cb2d5c0338b5310c221bc5b18d890696021c0428b3311ea2d1c0338b530d4e028404e809b16c6) (ReplayFast.packedGroup 6 0x1fbc7ec83f32699523e1698448a91b02ec086441f80e201cc204441d883a107c648548b86d6350aa44c20310161db2a1bc013286d521e1729485886e120276cc2f11db1520e65d83ff0d8e1aec218847b08fe0e040df4619940a264430c5481a3923cbc347547f903620744e4547d90a2212c16282990f560bca94ed29d1812233c63c547b9d2e17e42f18c348aff15fc24f4dff8bba37faa3cc30512a1512e10b944aa8ef1de43c18799044d51d60f68322a8e71e643bd501b828a406aa06c4e9281951c638580a0a80f08941a494070c562c2aa37cd470e16207c460844316c551b619f8782a8d70f4c9779469a3060ecaa33c1030c8618cc6c6946599c622faa31c10328c30e041a3545f904e2302a2ec639261d516e10c8348a8b3110c00a545784320d1a9dfc2e504a120ce41993be9a57207c69554558ac21f5aa24c4ef007d501e1a49367280e512401d5453894a45aaa28c3dd08c1513e2788ce3087a2d8aa26d2fd0efd512e3cc877ea89313bc3c1544786fe359aa22c4310781510e10e879f2879510649c9127069150fe6a088a6a87b4eac95e543b8f3e1dfaa1cc2c910a150de008801514b950d62df82d7002543460d390d0a8672d2c1bb843713920d12a18c82110462722a17c85310960a94179542d92ae2422a15c561274550a61bc8f5ca84f13bc2788011007d50960bf81bca847005400880130039508646e8da8a83f2ff446e8c36a83b2364636541b844a42bc31a5419904a4bf2916c3fb037d42a64b583b30d2642a228bc513245a145aa0bc379264150566b58f8ea8270dcc44154118ef60894547540f88722312a06c7a50ef9502e2d784f2a8130bcc7a55407906620d44e4540595a2197409e5403a762213a6d6c81d05ce213a38fcdad0e3d50062f08f2ca3eb203c8fa5173a3d645ca9ffc3811b754ff63cf92a2a7f7234490253f9900e1d0c3fa53f79e6e23049fac82513914a8635392a1113621f436f844f08b23bac6db52a18d4e1b7c5388a7b1a5a28ac43e8db708aa1c72915c69d0cf9444e1fd83f900e92576346868902aa156403a423387ba0acc22f8317243e08cc107895d03c91da646784170ed21d14915429187ba233c4de8a77150a39942308ce11e060a44950816b2225336674d89530e8a33629f9ca9921754fc61c4838700954fbe31d862ca7db4fb45ba835916e14fb61b8835f17914fae0de8740a4570f741a682f5116a2a145418a8b130e3a6c6b588fb06620ccc7818c9b243e0c64917816f0af648aa9f4c21d1de53c3e4038f0f15dd40963bd90250efd4f9e025853684f309e400953e588d222f439e53e3906a23029f0c3ef07da01d29efc2f514bd4f763cb8a8ea7b7151465953d988620d029ebcb9906de2ff29eac6e91e294f4e40d881d00214f463eb87dd05a2206c88a53cf973e1e2462f4f8598b21a54626406580ca3e12005c06500151fde03287f6a173019485c50af80ca42ba583c065160d2c7e0328b1e96070194581401380ca004a008c0650021005603280149b8f01946e34f4580ca3d127ecc0651fb138660328e189c3b019470e4ca580ca32926a0c0651a8132ee0328cba99df0194677404b80ca012a026c0650099338e0328ce280eb019403a53cd852e0f9a9e5c86710c231da9e4c569278f2f049e2c86f18c54f0e03283bf078209d40aa8074a7831e7441093bf89ce1df29dec0650142004400a8013007e1df29ddc81f1be21de42738b4aa773019436186bf00e94ede15381f8a76b0e1481f510f80ca00548874e7780ca1c2473b4d7580ca35d438580109aeb019438580131aea29829d9c8c125fa0d221f9c06507e54ec615582a906454ebe91d92d6a75b233473a511580ca005488a53ab80ca1dfc671877aa75305ec99553a7816e041a366c0650d921b3403a53a58d7e1a3a6f1cc631806319c6f18b80a7471f743eb82d104fd285603280130022005450a53a1980e234c638539fa53e31da9cecbe111a62fca9ccc2050f161dba938c39924e13c467888622a72716d424e8562a70f006c2ae8280a7031e8c3bd5367820a0d229acc1e9161d4d4e34e8896a69b05541e253038592213a97fc2ed04b148063d9853ca0931ecc5934755900e2efa1d5c7b325fd0af603282bd05ae20143aa8bb920922ed42b48bc1268a4d9c5e288790f0a21f42068b311546338c59985bf1a62206c2dc86350c5a2ef45df878724be2eec5d88a85150621b443386471ad629145d98bc316de1a9c1b8835f07562ebc5d585e3086204149988bb6857b1d545dc9049176a15a45e0934510f21e1443e9303177a1e1c3c4939917622e3490085d3269a2dbc1b8835f175e0af45d5534d8696191c02492b718fa2eac98fc103263e04fa981d049176a15a45e0934510f21e143bd877905a613c45994755a0922ed42b48bc1268a21e43c293030eaa2ef46988b4b0ef51d562b48bc1268a21e443e9049176a4c0c3c287870f122eec5d88b8d0bba18fc90087550a7e01245b78371175e0bc47b5530380ca15a45e082d727024d345de8787176218fc981534d85ae2084599516d86be2eaa824c56917824d1443c887d26a64d642b48bc126ce2f142068805177a41245dc90851786339c5418d6b150a116c4fd934516622a8c40b8bbf177621b49a68bb3112e3a4c74b889b0bc21f943f1816d121224844e58a0b22da))) (q (q (ReplayFast.packedGroup 6 0x443aab0d1570d1e056403793a2aabf55648e483b92aaa328c5a58011139221c443182bd221e525c766555d9f36466aaadc7af14c14be600a92f923355566a7c83b8aaaf2f541af8b80aaab101caaa955715fe1a22aabc4072a2d555616b87d687731d3c1dc555394c2548c43c55519c76497aa74ccd329d21a22aa7c0110b6e4b02aa6ca5d14d6007452d8a572a8628f2119d22f0465552e63c953b10f555266398bdd18da390c5d34f39869e3ce2a35c2f728d5551e31a862d0c923ca2aa2c8cb18e630c46208c6d183e550e2f093f8aa47536c37d9437002a0044a91930aaa83160424d84c0aa73464c03a553597e62f0417b83b2aa5731e46388c1d187e31ac92f84d51c763a2aa67c2f707960ecaa5bcc2f17e631c461f8c6b17820bdc2f090018e86400492f433b82720cec0a048f5811a11121dcd1c90f0a533c47a948102ae21a4a748689077210cc21a94b68773533c47a91c92902055ca748689077221a40aa83bd0f0a54d4a9584490592022425a8075055a53cc3d89538aa7f201c45d553990e207daa95c441194254aaa9bc871166554d621e843f296f52dc37d952b802a28b2a5bc863296d53a6797849b011523d6a678869299e218c47a47558eaa2ef247ad4e92a6e112c16b88f52a6a0b24a9588510a52161c26180190e5a1e14a9c553d98e62f745e18c4118da2e244038ecf1d4622eaa9dcbdf06a62f12a9cc44b059252040ac817909060d2ca8a8c672a4e21fc63b5537aa6a54ac8e484372a6e1beca905537a99e54d495991570d1154d6a7494cf10c65342a99c705002a004457b553182863752a97c9c9020a54b6275803eaa57533c43194cf29d2111c16b82c911ea0234a9586f905a654b43c2939f18c6545443882bd299a0d943d98bf91a8a3012a96c79d2a521e0aa95d4fd10a123d604688f4aa53126427955279196318aa92cc73100e31b2a74d1c929d21c2445e86fd29fa50e4a90c0152a0f004451654fd8a52161c07054e98d1253a479754cf880e533ca7e9506aa3f201c962551d98de351461054fda9fa229aa83d4cf2a0e547ca8e8407081a1e143d7879b098a005434487050df61b5c6328c6729aa2a14a7688b6aa3f5474a9087852a3e5444a1b801500224c2c88792a5098a232ca8a87b306ba4452a91c8cb14c15486a8e8431273e1e14a8f9511002a00446d4910f098a1ecca8a836f2229547e2038688aa3b101c3c28435194236a400a801126161314a8c87af221d546646c8878990b32145ed834d1811321663e8c84aa2b21ec63154cf880e535ca83951d2a32111ca6795150d1216fc4288467114d547620387852a32533ca8295150d12546e3d79510aa33101c65095178d1e545600a80111572131aa89c4d52801544637d94b6aa1f0174a86c87917e5021e453886b080605e404384c6a9ef02e4a7b550b93562172a83c2c905ae535c4285505898a132400c8ab8a9af14a42c384c8a86b161c42851c9a392004ca6b94350ea65412a1ad43510c6541aa84cc0307ba2eeaa83d4d7286a21a48e48013088210cca79c78529d522061ac8880a9af472400982cf1696535c3a981dca9af53e4a1a82d3059e535c0ee801729020564037887129e5535e00d8017098601c40ac9480a86b4724a6b94350ea6004ca82c2d32a0709dc0ee55018882004aa1ad1c90036131c20385870d12004c1649434a9ff0ee445354fd87721a3aa1ad43510a153ee5cf8c5f18c22f5492f8e3b1c8553ae9cf94b2a9af53ac3d494d6a9f30b5c16787d8a9e71ecc0fd54eb803613040388581002e53660ac868ea97f110c00951c9a97e5364a7594f30a5a146c29484bd011a112c22380170f0a47240ac94f702ea21a44388863057a53ec38286fb29f153ee00b862d0e7253e6a6094b529f208541bf8f7702120d12a7cd20517d953de0bb8158a9e71d3ca7954dba96a31e4a6d8c7aa9eb34b492f54f3a97e006c00b84c300e205648e454f1988631bc7428c20a9df319ca76c8cd18a553ae384868929d316e445f54e790f231da6eac2f71ba9539609e813f02fa0392a71c7430ed953862f08c37187e2f3c8ff8bb4a9bf30b43a18c2aa9bb2f9c2f08be4a9b31d3ca6c54db91ae3172a50d4a118515366a5f94d7802e006c263807102b2533e203868ea97f1d3ca5f8863299d535651994d398c230e462f8c1709aa3a2aa67d4bf299e531c37d886929a31e14a5b54b5a9a252d463b54d19196234462d54cfa97e4724a63815500361e1434485530b7216b426187b300ea21a44389193299a4e7e94e939ea99b531463154cb9f8e21ea880d10118e15326630880718bd531e3848cdaa97f006ca5f87af0f4e1312a5fc74f297d53167f78882a97f006c3c284c7080e131403985870f3a1ecc046868f0d120ef437d87090b7e52fc0ee81fb298721aca5bd4c1296e31dc78b8c5aa983317463c8f9b18f552fe1168431296152f67878c60a97721e463554b990f231e2a5bd4b3119652d64668c58a96721e463154b185e62142a57cc551e2e31aaa56cc7b18821b7c62d54aba94630e2a54cc550dbe30eaa53cc610e86317aa52cc3f0dbe3162a51c6df18a552863538c52a93f326c44b8bfb0d4e3002a4ec86929371d3c26354998b0e1302a4bc34b06a60d14952508182aa060c1e240ef81de25442139080a92b163424f549380ea156458154918fb2) (ReplayFast.packedGroup 6 0x30ca589c81d27a64a940098e2d286e4c2c88a8a6106ba2c4aab5d47d0fb13a267448eff17ea55ac5f540298abe00a2aecc2e1055909e613c81dca4eb00ec01e9274801f157c00755d797d61b7c5f355d5978a0d9460655d39b5228548999436aba30a8c20455cf97f6302c60091e117f9021e3a78086ab9b06540a655cb98763a845c155c98e8a43c2134c3b507660aec13455c797ce56cc77055c58022054cae1c27100e957061ee8be0ab7f20644624fdf82f23f7aadecbcb1c922f5aaddc21f069156e646b930aa517060c94555b780de054c044827eab6b40545a855b3986e1a9c61155b188f611fc1cb8f74ab5756ac5e655af85fa2f6aad6cb6316162ad277ec5e105fa3bf205bc0b7007556ae2078bfaab531a9c62a55a78fae0b443ee55a586a60dac5b855a1988230c45e18e671711566e948813d072e0702138c83104e21f62ab7d56f04320d041a4838516cd563641a821b0f05555646486892a4f16e479754d197c2105c5e353a5a9b6017299dc36919e933e61e983b48a5309e43ec40879e0a021c294957f00e201cc2c0868f02b2005c9d14529810e33e4294933b103a4f4c40d801314594cee3eb87d90abe09e4a8382c510a13a266068bfd1d12300291bd4f70d1d33e68ab8cf90f6d3c1630585de8d833cc499d451b86860d0401d821f1391021e9d281f70f0a3c1436094d12a4e14b429487b310d2131c20380710d1e4cac28d86f90e82229c04381bb10d611cc1a1959f27062fcc5ed84212aa9146e78286c129a2549c2968869098e101c34780710f3a4e94a5387b30a361b5c0fb8785246e567cac6886b27062f045698b1d16c22fcc5d28bdb18d630fc6178f31069e108498d558da65618c291bc6c110d2101c34784c700e2056400b932b0c621c4c0469236aa4f3c1443484c4a9a31a2443484069e0b4e943c294d12b02549c29685290f66318c6338879273e1d040dd88cb174e3c145c45527a74a5634a6886f92b021b5c0fb87850986131403885872b3656843cf94a718ce52cc9cf82f110a22014a938c1f18da3104acb805b1c7622eaad0c6fb0f0a1edcad0939f2b46004ca9155a390465622ad0cc6310f621c47e3559f98f22ea45ef959d86ba21faacdc6fb1e5e1e14acd87b70d1e4cacac390bf29d5566e347932b2b0e08941a454d1a74a5342accc785296531f663e8c851755565e5fa842117b956565ea842117d9564e29685290e6d56465fa8c6d18e62f744038c9cab1b5634ac086892b064acc203558f97da104c601558dab064c943d993a50f0a21c49975583a2ae130c2c68688aafb2fd42098c0aaa2f2fc42098c06a74b07dc9d286c110d2230ca2f84070e12545a360c6c10bbd4e969d2852d0a52560c0fb87852afa230c65a958b904e56261748850996b1c2465a558780220562ac1c6fd0e6e560635b85deaafb1e14a88556f814227241a45511aaf652ca9d2c1f71ae2455c26184c50f6e01c42c3858d274a32840ac8011104e0b9c4284e6b9cd62fb279cc8791e8539ae5ea83b9881e300a0fbc1f70f4e0ee430581f70772163445ec7af099114be17a8f3883ef1d3c45e81f688db2f541a98bba83ef544423683b919760fdc36386bb0b1a13243d9879d0a5e14b4a6b956f0932126c00d8e6b0866464c00a886b0b7e07dc34883bd2b0539aeac091c92afa112400d8019038221ac072833b074e39aaa88c3b90b1a1324236956f09361264a6b95810f6614b43c29511264a53ac218939518c6561658b887eab070ab48e488410b820052a88c46d2ade126c24c94d72b021e14a8891c90029560622080150e1220942e0557f8f561ecc261557d8c5a55c638280132a65519638394652ae155eeabb8c5b18ee2374605557998822f0c5ee8ecf171155be1dc860b2add55deaba8c0911b63162abac8d711b23002ab9c0f319f555c6383862caadf0ee4aacd5590bbd55b61d28482aad729d45f35553aa36554c770556997e63b845e0556786ba4472ab2c6bd00e9558e61885e11881557e6178bf318e230fc6358bc10bc23a5c3a182f7230155765e28e351751556e5388d2d10f222d463c446d8e9e11b2aacc7a9005d55566178c3f17b62f049868b86aaa7460c1d8551b87a60f345d7550f97da25ac601515b9d3621ec5f98ba518d6456c5ed5439a872316c46a8c0aa873233c4668c00a65f536ca8752f9811a112a65ad30b1cee0054aae446d88da22f630583b888db0ee420394d70bbe006499788bd0d2211b465d91c9002a111c2df9192917b0ee42c684c90bbe535c2038785117a32d48e4951b0029472616482d710a132d61dc85df080e00649978690917b0064997869108db22f4384943900290ee63a7955f10d24be4aaf846d196a5564aa783b923921e14aaa84b10f5e554aaaad1572aa94be6aaf846d196a5564aa783b9239222f438486fd191a1f5c8ab88692ab64be49855561a41a27e265ad55f08da0ee48e492d319a61a248ab8869196a2974044808b26161e143d78e4d221d32d61dc846d12ba09d465a555f88da0ee420395558fba0ef4347446d8e9e11b24c9c993002111b61dc91c92aaa21a4aac91c907725554aaf887110c6181c15e846d2ac22bfc008446d8896111c344855f1696285400889c9261650dc887834511960dfc2369204aac355648e483b92aaa557c3c295610962022c431952310f2)) (q (ReplayFast.packedGroup 6 0x579443295ef88160efaaf2c2e910a2201463388b32bb3535454255938f4e218ca6b88850e814f46459880727a1093600e849b049a1a22aa2c87f18c553a6178837f08f14a3e1d38342849b007424d8019049a53a4347928f114d550eaa28c712bde31aaa74d4e9049a007424d801903ee1a3c0ac928f2c5a05d4a6d8753273d548e61785e1187d0ee61dc8bec8ea71bec23f82e9002912d6af288b2849b007424c849b03ee1a3c0aa8029049a1d3c43494d729d2229c1fb83f100ea12bc3a984b50f3e564a25ad3a10f0a529c25a87b6a7433d8c63c8c0911aa31627b1cf6311a623446004f6398ba237460644b58dae1bec37c801505ce214440284b518d6307461792c5187d12d625a93a111a62fe45fd8bfd2a8630123a9c70928be005225acc2118de310c85b87f4849b007424d80290d1e055400d81f729d258b4a6d939f2a460ba412695a30b0e1cb49f0847e849b1d4cb1694db0df2006c36b824d096a12bc633954518c512d6a91939f05d23d8c0fb93e1077d09363a9801b2c5a548c9cf82e903ee12c425a87b700ea4f84aec824d08f51d4eb16801b0ea612dcaec8074ac5b1c2437e80152af653f4ac555d9a73e548c9f095d8ac5703cc7835629858e0ab2aecc26f2bb1589e5ed84171811589660189f917a9588e9138b74ac43086416c561f98be305c61c9543185158763aa880718da0f74602561b8bc23922ac9d4c3104621441638782ab07320cabfc35906ba2e4aa61c01505e650d2a58c2c51ec5527613783bea86b16c42df8850a7a3301c4fc8bd89ec709bc168943500e93ce6a6288b318e230746358c3f11ff2a143a18a3300b500a601484c5ab4e0052261c2e52c35007600e87a70f5e218c262401d8986007404381f711fe3d8c4ae8f3907da56fc9cf4f6383ee021c00e84c311fe1d3c7078581080e21a49f0939f0dfa55ea47fcf7f114e23fc6698a6114ca232cadf8a5c91ff3dfc7b192c114c2299404488d72a461bf453144c3810e00749e884c32afe160470744c3a7a207dc043801d11fe5274a6187850985527695a86872a21130e70785811c1e1a1c1e3827504f601d41f7954f09854f4600e8087298607dc3c28f7f27a255fc2c092c114c229348ab887aa7a3007404394c303ee1e149e8858127854f4696093d114c2416c5264e0f8d1e0eec3ee4a3f82ae01b4aa748ff8d121604abf94c3003a021c4ae82750d12157c0fb8785077e334c1f682a709862c7c587801289875314530401d810e530c3a7801d293a130c45383f707e221a426294d70f6607ecb04808d0b7e52c2261c087293a422434781550dae53a42618a3f003a07143a794c303ee12843c294db273e1bec37c801304ee0ba41df83ed00ea161c428880525fa383c11887b318ce318c4658ad7164231b46208c1f178631cc9fc8ebd09aa17b42f58a3711ca277c47f85132916010aa4ed4e9147e1d3cac186892b261604a4e94daac37084c16c56199742201c5d154e98e9e566265ac5e1205129a679b8012947f00740fb8a3f0e12517c0094a3f83ee555200ec087298607dc3c294e921124b045308a4d0112455c00e8a5d10f6548c46988a707e229a200ec0870e9e07dca7490892582530c526868f02aa022c044803900761b5c3c287070dfa007465a88a710d24ecc1e483f1098a29ac0728a671d2a07042968a3ea98352eca605157807600f41a58353068e299a79cc6890b025272261c7950f3a13144348795010e1e74ac191570f0a530c3cf84c5258207dc6b89619098601cc0fd96150df6536c2f98f38ac332984526808914420da443d88692a45585e2dd85bf0f055856a8182210025584e13981dcac233a54533560f980a105c5eb4a3f827228faaacc27300e9544613e83c6a98721c4a6154fb97aa300c20b94faa9875564a61852d0e9e1312a61c74f098a1ebca6154eb8d4e30b2a61c74f098a1e743a7878529d65444a614df998ee2e9c6fc8c0aac13004ca818b0f058e2142a88c74f03ee021cb04878510d64b04a75960f1942004c13b83bf07d65442b07ca6114ca3e6c53154eb8e9e131c039808710d6535c26281f70f0a1eccb06960f03ea07641df83eb29d5583e3c2808703ee582443592c10e9e131c26294d72c1a583c03896111bfa0fac0dd9593077e038c37d832308ee21441688836ac235834a79560fa56a29845328e4d14b9540ea818012ac1b1bf439b560b9032524ab04c74f080d580e0468712a41b08941a04087810e218cb014d11a41a3442b03d4f7290158161e99144ac07021cb0187af0989580e3d38086ac0356a461555ffab663102ad4d5a918d957f65778c70a6934d244b555fb8c5a132c74555f992d62acc77f55f79136546c5fb8bad251a2f8279ec2051e7957d644d951b17d62eb479f8be0abe7546cae08bacabe31be43445591aa9238ecac855dd81e640aa50fcbf718ea31bc5d48bdf216e0bf410287432bba253a37ac8070e863a2c57788b3006e0afc2d2819d1216287c4d986f50856016c5ca801f176152eea5d887918e257be60e8c2f187e57b640387432589553600980112a99579645b95e52a2d57ae63c8ba918422f14af4c3691bf5579e05089c9068d579640394a4abc70d2c19155e186960d1aaefc0bb007542d685a8bf6abbb28d4a7855db97ea2fac3538be4a94b2fbc2098c04a7a7529463c50b7a16e) (ReplayFast.packedGroup 6 0xe9c53985db0d1a05540438074874f07dc9cf812b0f521eac1d487852be20e9c2a08b5b0c6a03a44379345113e31bc63c8c2129162e2a44fc89f15a62c746358c2f174a307463b8c71170e201c3a183670082032c08e8931126a34cc5228a350f9a1f4c00e8aef22b2223c3f291ab099e43ac4748974913f232c6368c1f29162e2237ac8cb2a9107de09587a90f561e140fb86f514e6176c346815519ba01d237ac1f702561ea43d58785074e21bcaf88b5b0d1a113438b86690c6a03a479486f5118e31e237ac32510f22d846358c2f174a30746388bc1170e0d9c02080cb023a24d44978a351a5a1bd492f43a78c8645fa0fbc7a90f560e9c43787851f4a3c445698b1d16c231ac6178c1d18ee31c46048bc12a5630fc2f0841b083207dc26a8a7711ce26dc44f8c9a9f4b1e14a5c4f118f0a53126fcc7e519650e9e437812b0d1a1ea4af88b5b19a61eac3c286350c5a03a432183a7020e1d446fc81fd06820ef421e81dd1392156c01d4df9a98a31ac6178ba5183a4f2463c8c71170e45a45778041019641b2463cba928262e2a297c2a7081504ae3d487ab0f0a1ae435e807502564e7c463808790de4e7c043840d0862567caa188ab0a5e2f044658bc28a5f14bc4658fc718da31cc5d38c1f17ba31043a182f523a914be6358ba5183a31c461f8bdb0e861354297412b8d721af403a87a90f561e1409588c719bb21bc043840d0862532ca95408785de4f849c59239235a0efc5b382730536021c1a448c790de1ae435e80750f521eac463862d16b614b43a88752918f1ae435e807505de4f84afe87310c8610c4ab643f794ce28f45309567144104ae3d587851bf21e143d587a90d2604ac437932f03ee29dca5c94c529fa4f220fbc3f7298a31ac26a8c1c825721bc3c287ab0f521ae435e80750d2607dc2658b5b07ee29dc542889b2966231c206812b18f22f1471b8c0c918f14b426583f714ee1d3e7d2889a8a5b1a440ab827304de00fc275801487ef28cca62801d18f107de35c86bd00ea1eac00787850c5a18d4397864303ee472422489c9020a0cfc3a89613192e00ea0fbc3a70d2646b40ab86851e520d040fe849f00763c447c9412bac3a22d200ecc6b1d1631c2007c12b001e07dc461949b0e9e101c00e858d098e003c296869100321b1c0ac949b0e9e00742c6852d19760fdc35d84c903ee1e143d9886b077e0a64a7393a1299914b6a4d801d0b1a14b40fb801d0b1a526c3a784c7001e53cc66e88c7002953ce00e858d29361d3c263800f264a1af420386910032056400e858d29361d3c00793250d7a01d40fb878529e64f8417794e7a9ce11eaa79c74f29e558b660483dd1781021e0438228ac532bac85a55fd8d7a1cc48cb8074abc728c46b594c52a962f04a7ed28d181153065cb8205179952ce63a8bbf251a301a9c5c2ef27c211fc23d81bb07494cbe61f8fef10f630fa788c3c9113629dc51994c518d657f463c4cdd904a231245ec03f007618ca3a9c2ef27c20ab2296c7a71179131675e84d51e21003e007812b803a16343d387af10c61322043c2cd2c51003e00e84c50d761b1c65d949b010e12642c681f7265e003caf282e30ea64e84433812b0a5a13223a9d32f03ee007434184c51976021c00795e50ea61aeca4d858d0e9e13243d9886b2a0904ae6a0847f08f606fc09586308ea70fdc66e400fa65e007426286bb1976526c00786830b1a1a4c0fb875327420bbca1a8712a65f007426286bb1976021c38494fd002a209c9c5475389421e143a784c90f3a46b443c886b2abd131600e858d2936131436a8187030a01bc043801b0d0607dc3c287530e0e536c3a784c90f6607d41e0932f2bc654523a9d49b098a003c04386d70f0a1d4cb16874f29651d4e3c294db2966536c3c284b30f2a5302262c6fd003a163435e80750e521c9c04395930d2607dc3c282e310a220143a784c50ea64e7c24094e7869655123a9c6fd0dae539c63388b3150635aca87889b07921d4a262c01d0b1a1af403a868303ee46b2007c087003a1a0400784c4a937182c00e4087803a07dc043858d293657be34191ad2771093613983c6803b0074126849b0d1157963828014ab271bec00a551f859a0d02a75cbd30d4e2f32a6bd4eb18ad52c61df82c508f5093600e849b296209343d787a70032564ca6b550580ba2fb2a6cc05d17e9535e264807129b152c6126885f2961530ea1c8c7b18ba236c60654b1849a1e9c00e951f18ce09343d394b12a0a53b463254b1849a1e9c3d79593099201cc00e849b2a3e1a3c0aa950503ee535ca618705002a2194a5895eea9871ec4389808d2985535ea82824d0f361ebc3d3801d093600a4ac9951f18ce535c34781550dae07dc3c295e50e0a005417494b110a20efc40283c918ca58d64598a831ad658cea50889aabcb319c36b94d5150a5324459559390c60932a8fc7091e6e0052a82c24d10be0074126951f09361ebc3d388632a0a1a3aa8fc01d09361bec00a95a70df207dc1268fcf0f361ebc3d386d70f0a5794ac988632c66319ca53962f18e6307c6188c6d2a3e3102b19c72d0dae0ba44288805294e58cc42d8c1718723c5462f5633a94e58c660b8c291872544c62f562f919e300aaf2c01d0df60054126849b0d1e0554a5881f71f9e569c3cd87a70df21ebc36b87852b261cb443184c900e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d48848136a2e72f045f982f7213e269c1d8825d0fb2459640e91d4a2932f045f982f7183a2e9437c9243238e2e1c4c1898b10da01041b389a3126e30bca9a80cb0286047434880e91ce932be5e08bf318ee0f4c5d287eb213e103445788ad195e30fc8a4834b06ce2e1c0dd848105d247528a4c4d505ee0f4c5b08b1d15a645944fb898313ae0c644368c2f211e0314a0091732b9132be2068bc105ee2e945b08b1d15a61fac84f86f92486471c5c38989131601041b389dd146a24dc8ac8caf0ee207f428a85c306924754a3f958893eb23c44fa8512995f132c26984cf0c6a4324074923311c92c4e5f98bc105ee31dc1e98ba518d6427c5ed820508420d3c79d8991134a0ec412e8caf16261f62887cbc117e60bdc1e98ba518d61ee400f911d130e28cc8a491c7187e1354a30834b296620143ec910f068253e48ea54b397822fcc17b83d316c22b4c45a8771150608d46b589a5063a55a4869889902de15ec86b546189aa276c4c389fb05ee0f4c5b08b1d15a60c644368c2f211e17848b980c52b92254a8e3d243170e456e8a28984a2932e945ed834f22b544764d38a85076222d478cc25d1e3106460cd8190a21f076c908505b87a60bdc1d8500d8e8e471a791c36906e62dba2e5c203229106460c8811e8a27144c28a85710b9532560fe834094ff1bcc45d401d90de007237acb9106ba2f1a00ec785010e1eac3d48a7f29b60074aae8c78803b1bd400e8c77174e38d45e1401d90da007253fd00d1e4629fc43c8c6b18e22e945e08bf3003e4e941e9952b24be1be4541868d134a050ca9a4a7f94fe3254a6d86b72bd6007463b8ba7183e57a45e1401d919631ac6388ba5183a2f045f98c2f100e0f4c17b905b126228c400e8ebd099630fc37c92430c6a2e1c074804101960d9c08e505b9b3e297c8a285e1170e490c61f4c95992a403663c8ba920b62f1264acc951e4731dc5d3905b17853256349887918d631c4ab48ba517822fcc538801f29e929fe3498a7f0dea31e45d48c212a7637ea37ac6c1192a3f1c37a88cb147231b45d38bdd2b2e403264ac6c118d631c45d28bc117b62fcc1a78e43040a10847914a7faa965644a658c6b18e22f045ed8bf3100e0f4c53f4a69a7c25112526c3ed0e9b0a7c1df40878e9a021a463d62718f120fea308c1e8ea31eac0438785107e1d444378a4d088210fc21a822d221e44744638709192a0772526c8c30e1229a452654af82aa102a526c7090dfa3cdcaa780151499526e7d68f3ea8c3303c3538c14949b2934532803b14c2298c044803d292e3622887d54f19a5231e463930b254a443c6d488d91101328641382e905b1231e4638ca0a23b4a94716910f222a4c2c6d4835d223920fe3d5808710da1d44437883f1f4a3cdca6394611ca210d44618683078e004c1405461a98e3e94a30843f086a5404abd8f3705024b3c1e283f70d06336c00a546187821a0c461483f80e60e9c37e88c3117e3cdc21f8435107e2094b048ee72616443c00a8da911b20fdaa09cc1f09aa31029c5c82510a1447646c911c810f219c0435351887a004a997c2051c860bd466a91e2a65b0b64009526599fa22d292cd24316e948e6346868902aa155c03a523582ae334c8d683c10d224ee47d281870b061b528afd1ad22bd47f67d28530a2bf002c1e045318e7a14c439d4087810e427c7889437010e457c84f8f1123ab0044887515f90de41b63d487ab1dae232c9a28ba72bd2307a831cfa512b93ef6a7c8fa69f4b1ae4ab24f398c864e52788d4f9196d07ce9a881f29ceb2d6c31a4cb7903a32da0fbc01513924992043c7a90f561e1404386d703ee31bc63a8c7917521d0c73a94db273e1bec37c943705d23c4443690b69e2331bc6108c4309aa39243fa8a09100a277451a885129e221fc2e182390a2939d60fb8fa49a2310c4a304cdd886647ea0fbc1f7010e1b5c3d4878510da550ca5d48ff87c6457a0fbc7850f561ea404386d70df2536c437886d10f22b4c58e8b6118d630bc5d28c1d18ee31c45e08c590d4e201c78788b303fe2a145418a8913f628cc6b58a2b21d6007473a8fcb20c6133c3f28caa810f21b4043412b91fe29d2043c7a90f0a021c09594db2972536ca57887903ed24be4038f12825721bc04394db0f0a04aca5c491783c20be40ff8916825704ac04394db0f521eac3c28669125e2b4c58e8b6118d630bc5d28c1d18ee31c45e08c590e86201c3538cdd17b610c46888a31146e28d46b58a4513be28ac5438fcb275a226c92f88b3213a1f8c3f2819d255a018c15d89eb20d61f4c8fe8b8724b2152a688cc7118d6007457784cb03fa18b4a31866699bb0d3c17a82051c863c3c5188a390dc61b946b589991f964eb419887e30fca3ef2497c785010e536c43c48c78ab6022a44fc55b00290e9e039932c83ef30bc60e8c71187e4f4caf6412b8f0a1eac3d48087025621bca6d94b929b652bca628c7127a6201c79c412b810e1ea43d5878502561a245ad886f29b618d431686670206552ca628c6b174a31dc6388c0917822f6c4038d108257021c3d5878510de536ca5c869329b604ac0fb840d298a31ac63b8c7118122f0462c88072ab63cfa0fbce5107820efc0bd86d500e61624a3e82d105023e4c91a412b8d26536ca628c6b174a31dc6388bdb2bc6390a043c7a90f561e1409581f7273e) (ReplayFast.packedGroup 6 0x1a32294c5292b8a0222b3ec38b03ce0c8a664c5591991474621d930a95c3164434448399862310471f8bc28ea30074acc87a91dae31ac60e967d10ce31dc41c86d70e0e1bf473b886d187e31640368c2f2c361a9c570875090730074acc967d10ce3b5cb4691d110715a36a63801ca3a347448ea567dab32219cacc87a91dae3074635801d2d1a1c1c61f84d51cee209c15786fd0e121b5c5f987ab174a31dcacf8c710e865a445ed82fd2c9a21b4b3e5691acee2302b46d59910ce3b5c5f995990f5230743d58ba518d6007463b8b13187e1354a63968b2d1a3024b47ce0923a95a365ed82fd18d65934b3c840f0e862644638881927c959e6b3c8c6aad174754b44c4431185593679e8cd5273120e63a88839117d567e40c87eb2b3e59343ec85292ad6464cac5827ead0f120423e82ef0811572661595a92b91598eb438a730d12176c2ea9662ad0f3e9435e86b90ffa0bbc6bf8e8cad0b160c348568397ca530479d8bccad0321bc5e151bb8d0646b2036cf111fb205540364a3f9cee209c22091bb2bde28fab3fc7ed29f159f661785e113da28144a98a29163a31643538f2d1e3e136438e90931d4206348955675887659d2b3dcfd9213d59e679e8bdaacef110cb3ad4c723a94f961e68d6b134a4b5c1d887e121fd211637e88450d76350445f88c30bb64f92b34d669117d59ce20688c4ace3209c9535661887e4fdc9d94b138e0e2c4cb30566bacd6305ab37c0190ac9100e35d84029627592c58994c72cdb209c4e4566b98be30a4b0d8c38acd3209cb33c0132a4159960468825088a2312746d587002a3a32201d4c7117e20e441388a710d6100c3449663913e1592b30c7072c96531c41381f6acb7531cb2d565f904e597622188c0acb722fc413930aacb35284a875657973e300c79e8bd4acab06e439e5653872e1202b27d51b11315936548870901c1567e03880732c1500a62b08028994310ec650483f983e20fcacf564b8e0e22fab22c101007526fe4df925e9207240c4e65643975a0dac5b95611859a076c1175027a00e409ab04c157011557f642d85faaacb30141b28bbcaa9b104c1e582f722394efe2a9855709f1286e10993be8d6b018c50d86b48a630d945b7401d803a14c4633550b81560342a7ac8a7090606d46525479a0ca51e44704531803a14c463153e7884a22ea9c6c7ed103a21a43ec8c2f04ba1784a8583b09c631b5c37c81b9187e11fc2f0840d26b5211635d88a7108a38c4652536da69a05548fec2cf078138c635d95fc9c3f0bdc4a84e0f85d220749b6472b93220cc2298c53110d25912298d56511a200742988c528b271fb484f91fd114e1a3c70795a70802561a298d6450a621b5cb21801d2aca1e1443586f90df659349a294f51c62350445185db001e164c2ab872b0f6e553417891c910a24bf470f938d0376569443f538d85e2467c24083970cc51cae37c85db001e164c2ab8af30df61b5c3c287b30e564e3471a8b96a71b467c32b85db001e164c2ab878527ce2144b25848125fa4e34b0453e787920ba423384710022004c94c94232bce5842395c72b03764f9a718d6432c8a59343c288a7108e38c465256098f66195c1d254f5a9ea1fb4a1f4531803a5594468853118a547f63f68559287d14c6b2296432c9a1a34344964f0a6258245ad88a707e23504200932b0bb618d45394531ac9e1a3443587850f66177429891fd0e6e06ec3ff863f114e2d9c239846906864e0ab28c5e11799593e40083ff114d593600e956511a6300ab04c8452c123292b25c5db001e164c42891c90aa620dab24c01523353afe7ec881d1d7d591e9f0843308fd590e00e956511a2590cb22c01d2aca232c63256438d76314ab20c01701c558fe1c581ed04a158f61bf92cb158249d2b1dcbe705ee2ed2b1cc099012a1c8aa2ac871178146ee58f945514c21fc47ec8561277246eab1bcc171a8a317ab13cbad22662ebab0ec2f10716444c23d54f58bb653d2b09c08b0ac958267d295fd8e7a05d434655f1a13e57b6af68012a857006ca1555ed903a14a2af5c3972bd306ec24155e38ac22a62ae4cbef12d63012acfcbe312d62fe2ac8d09f1e220052ac4c80519cd55b60aa8690aacf07b41565565803a5662a41c1550d1932ee65d82ef2905515658f945514c155760ab8d77078e09ec008525188324942aadc81109b21daaaa7c43d23a9552e9dc895ca7874f849e155438fde15642ec84b90d7e164a88ac011222954ae02e8bea9f4f4f847d354f58fde003ca7a54fd87e64f0a92cd259179147f603a81b923f953d63f785590d72164aa79c037006a1dba4a1c3e512854ba614d92e8a4a326dc928461593c62742248c5a50c2a124426d54f186ee0d02a73c1bb1bfd53361ed8460a97705d40de54b98bba18fc39b54b385ea27b2959c6b72565518621883bea4672e7c7568bd4a38f04148b9c4e1007d4526a198342a21f176c03a510986de0dc45b6506d97de201c5f84f6d94922a1a00ec867003932be07f803a962718d4291862e846b2ec41a98bca810f2ecc1a98bcc803b007443787ab18f21e14aae401d90de021c00e87eb213e1ea43d58ad10f0a41b46358c77174a30745e08bf307a64e9417b910f273e2c4c6579149187e13548b9898708b628cca308367170e06ec11a88ab0c3617844c24235869613547b6877101d2)) (q (ReplayFast.packedGroup 6 0x2e0460b840f06ae178407982fd09aa3d4ab41c34d06a22dd28c7d0d3231e0ecaaedc9831d5d4aee32281f682ef05dc45f882715224976a6383929feb596460188db18a5160e53b89531852178461c439380220054998969500e2160c92e417787264aec0bb96832dae0df41ca96b30d1a1914794862e87274aec0bb96832d960e4c6294efd92a60a421c9cc6529860e4cb6786a72a0a530c1c3839d1df90e4e1a594c306fa0e4c1ca8efd2bb61a9c7fa56cd86c6032c8a3d14705214aee95d8c52ad8b3034b688bc4a5775b14432817729865a0cb6a862f0d1a4aec7bd932b02ea5b32b6ad4c32da95b2eb0096caad8b5b1463256df8bc244cc8038a82ad8b21940bb94c32d065b14b67cc6717ca308c5fd8bb305ee0f342098db7150642ae4d290aaad8b1a9cb67417790ca05dc1cc96c4adb73ca4346417798a65a0cb6d8176adbb201453a56db8806222c322868d0d125acc5ad8635265601c40378fdf086e27242af85b90b5a200c425417788065a0c43288750d1a1a240bb94a120e505de2b4887520e6319c5f688cd0286017417b83d31dc20bc45388a4313460ecc7ad840d2ade2f52071c2cb106d02e605c817701c55b365f6805d1eee368a77ecbed2d9a3bf463356d985ee40eab68d03b17155a0eb4188652da2100c44596d797da530c02e839d1b455b36b668be4ada3530c43296d12dab19246d156d39b7a343ab68c6932d9f2fb463394c329823192b41c86510ea100cb4183992b57314ca8295ab18cd5a0eb6482f12d055b16b628c52ad072fb4629886500ba319c43a95ab919a41ca7facc31186656ac5cb8b7917f65a0c6c88ff49dfb530ca608bdd188252b45c48efd18155b366188c3318462fec36f9348ad97530c5f78c6d18de52a49a48c04ad935b1cb6486d4ad8f1644b6356c9830e060424156c78b122152b62cc6517da5b0e02e96c1919a319a8cdcbef233631b2706cc3117ca383461956bf9ef604dab5ecc172d771e2c5cf56b980325a543484a1f820a48fa201c40310be287a6d1cc0317da2eec6338c2918a62e042098da2ad6f46042fc4a8195024a5ab5ac9c900225392874c74319b343a402d46178c2e3362b59c68d0d122d6caa356b197ea30c463d8c5b1712302c5e1957d1b4520e641c8b88945f28bc3b556af8ab21ae43444a1f943e100c3d38c5eac0b0d9c8dc519b98de3154706c8cd00b9287e20187a7143e2a4463384030f4e319420188631c19462e17b96049c1b100c3d7919b2d3a1e9c3d88ac71622305c5aa8c2917da2e7c61c85e110ca2eec17b83d31c1a2e04a698c032b1e0d8414889fb130e254c54b8319211e1d148c554d3a9a65aaa706ce0d22895aae3d787b115a256561cd81bb0cb24afaa69c3830f5e1ec456881bb0cb204fc0a0873b01fe1af407254c1980652ac9a4517da2fa2e6228dd4330a354aeea60862ea337100c3d38a1f15221ec45f68c53119a01744328402943f100c3d38c6508061e9c50f919b0f62319c5f68c53119a219402e4f4d87a615a250fc40310c6100c3d38c5f08061e9c50f919b0f5e1e14b4e8c65182e30a4a538c671872300cb4494d32b1e178426a88cf14623d344f64ddb8032041a50fd19b08061ec43d387af0f0a5a7495d88631872317c50f8c170706529c26a8ddb00b628dc4c08c290bc240743104ddb89aa529cb2d85e1203a325664a91c2943f376caca8a1ea5771e1420187af0f4e1ec48cd969d10c65aac95d8c38ad3b19046cc94c18c5a2d6c9d452bb881a4aec6ed8c5ea57710dcb334ddb8c26529c50f969d1bb62e5460d8c0f17c62f2c2f092bb1c85376e02d8a31147228d44cc8a87117653042f08ddb13d953065f28bcd29820bf419c8617129d5a76b2d96a120da201c2f084d517465a745ec56ab88061e9cb558c390c82366431685b527515ab6621880718795aae8cd840310c61e9c3d787850c26529c6338c2917da534c2f08a31200e15a2b51c75517895a8660d880718415a26a648c66acb730b44038c32a3a31ae42a98688a337100c45f8827298e1e9cb334ddb97da0bf45ea440388062a4400e47b7918a55ec70491d10026004400a8a6311ae4752201c7b70f52100a589cbeb11ba2f823dbcb131bb6219c3db4ddb8f56100e2018c62908b336c8ea4403803a1d445898403108a5a24b518cdb11862374a2c919a908b00743a88b131bb638244228cdb2549376e589878510d631f443f48458f0a21ac6ed934488072114201559d9882235c61b538397ba235c5e94b13803a1d44589965b2d421e149c196ab11b2235cb568b9d2b3a2f4ab56d6ad1792539cac256adab0a539cabf887ead572f74ace8ba6a70700743a88b132cb65a843db878510de4e0ab31ce092cc5596eb2d88d92d455aa65fa88d717d55a9e62a88d718d95a9646b8c52ad473814b4494c71b515a8600e87ab2cd3531cb34569f8bb61ae45394b1398e210bc589568b869e2f02589d69b174a00745898c3f18d61d0c61785e118c600745898c3f18d62fcc3d48c1d09aa531cb458bdb2d3b0bf48749398ad371eac63153a98d124ea4348569981e60d6c19a42ad83de0ab24f2d0eb13c946be07a80c5235d5a5e21d91d4a66b1a9c99a546985fa0f3496b840f28d142468488c3ead2b16e42b25693979a2eac71c8b70ad1b16f42dc849f011557160db87389e3b02ec78e86910b06) (ReplayFast.packedGroup 6 0x18c4a4895f1282294c0d8911b0fce2aa467c82650419104637b8a1d144632c4478841121a534364f68a0509aa18840cd894f146a343466c876f05824b8263ec5dd0cae58323dbc177185e2fcc6358c3f0806428463e844d18c6219c631874318e25bbc3f58c59163a2d84569866918ee1714a6d88190f6d171635383d30e8e1d1417b85e1113636f453b8a7114f627ec22d89a314564784b8090eb0942238447488e50eba251c4e3893f03be5bc42b890050956188480c85c5223610746ea4c7d82ee31ac850874318e22fcc1848669201241cc454888d18f942860bb8c2f17e6100cacd96fb187e4284b7f4dc38bb2370ab80c0cd0d5217eab7fcc5905ee178463b94db07a61a9c70489512d6e3814538898309422f6c44e87e12dfe33dc0ef875d18c55bfe1a78ba505e23fa48ea56fd819a17eab7dcc59187e1784b799072ab3705dc62c8c3f185e17845f98c092b365b3646d96f2ab3705dcb3b8c76a16323348584e7d804a39f2ab5c3dd2d9949464679250920f203c48354398092566a744d4391d11554e1849552a92f1facab554079392525a661c2f51985287e00b8a1ea7f7110ca0352b98e2e4fea915c5e324550fd61fa92b8a16340548584e7d85fa39f26c5c5a91b154aae80a92aa920f23344835379919a4de2acfd6ef2b3d566e328959a9d1322a47444769806a1da2802c03720092a061a68a80aaa70bdcaa954978142525a842c86b2109395e4668e56803f22a400f48e789b2239a28dc3770a355aaeb5591daa65f0d8499754b1886652c2b7cc6b70d1157e646795f8a693233c9a45407906a501a9a5c8cf26954bee38592faa5371aa494d54838d8e520a3a9c0730ea5581e3069606a543232c95054898e86522259dc8cd16754cde34a9336a7771e749dd52f585ee4bd273dc2f51cf53afe0378ebeac7f0bacb1f49178e8e245aadbc1552b6d5bde400919299f30bdc67c548786fe521a82fc64320bd519e3809466a67b177499e50af844a42bab14c3a92c5151a62269468adeb1bf445f4c85861232129c3c08d270d01961558064ade70bdc35391cf1dc14c061cb9300ade3178471c87190e461b840d74465812a025c23253a18dc2069438e5009a7422b4c58e8c6b185e316461f8bc1181231e49e985e105ee0f2c2099133150a2a0c544845b12a6269451590c70e8a1d1ca9a91412236437480456ed8dbe3e02b75ccdb272e230ab3bc17721413e66b3b88c298fb05dcabd96eb18fa31646008bb906ca3e6263ed6ed1812302c6068d89103231f44648443180636a4b77c7eb213d5bb6b768bc1178a20646ec8bbb18fa1fac84f939711915bb6abd8de92af6100c61f8c7718f2178435388191d6a128463187eb0eba1f6484682cf11915bae6178c2717f637ac5d956e9a39e57d29fac8c90686209c9fa56e7a94e27b29b0c62f26c218d2ae5d5cb17ad5b966118bfb16f20e3c5e651c78c8a18bc8e3862cadc721547f480e082ef217c0bb56e18632387c4c1417790c205dab6ccc27119a30ca751cea320555b5e0d689bea57722fca63882725755b46b688c32adab099473656d1981a2f1463d8bf718ba5b645c556cfa5fa096273fc5ed1cfd3aee2658ebaad3b58045c18dbd9dc236f471f5669ab4215dc35a4cc381960d44661564d8cb254c2855c3cd21554b5e12d825705ce08ba8d9c413119e0f344de8a77150a117c96b88b505b61f848d955a78cb20e5444550ab9dfe57e45418693215556065b88a9b15ca2ca41a682911d36254c3b49296aa630e7444545138826144aa34d68306ae2dba286c98713b6143418e501989aa17844c3845b12a60c74b0d86210e8a1d1c062819b203133eead3908d0fb9185e1a682f711b657d489e8cfb14ee1b7430b4eb59d6a57d20bbc17718c9486632a8f3d9e7a222a8edc6590736222a73ed2d714e2268c1e6840f28d20ec405392188a270f3417b96cc871f0bf41ab8e7c86fb132c2e1853482ef05dc289834b18520df41c1933f071e0e6cb4e86c117da2f5461c8bbb1702305c07983d30a010df6289817708060df4320969d1e7b1774a988f5286fb2fb42898f3d06fa546c1c3832518522b1c5888b5518062ab461c8bbb173e178417b914513062544a538a9118ce563cb664f3d9e7a2fb28bdc82714293cf662f81770a2630a41a58403158e2c445aa8c0317aa30e420782fd0bc2476c8bd8395073a54c45dd8b9f182e3cf426a8e9b2c9a0a44a538a9118cd45ee1a58c390bc2476c5c080f319a2265c4c0862109aa45ec60b51db8caa196460b8b8109aa476c66855318bba37fc39b8135237a14f424c9580a2f717747a9c73f0e6e06040de451397da05dc201888b0cb2195402687171ea659a428988650ad23ebc62f83d305ee2b1c5888b551852385c5c08c1718ce2e7c26a878b06ce45144ff89830d26268c8bd8ca98d1a22bca98451382ee100c4458f532cd2196432a804d0e2e21947d78c5f0ad20f4c17b8ac7162230a470b8b81182e319c5cf85e109aa1e2c02091452c0a0d9c47389891306129428089dd12a203b4289874719513ebe178825904b6075c9db81f909060aa47d756cb90ca1b027a9c1771ea6100c44586592d9615a417b88652a362b1c5888b5521f6300c5c08c6708265b32b65cfcf152222fca63844307253d4e0bb84031116196432a87171852317c6018e1717aa))) (q (q (ReplayFast.packedGroup 6 0x27ec22d91e109fa186a78cc7092ce238b275acc6d18aa2fbc60288db0c2d160e3db85831d6a0c2442f8f191f5a1ebc8fc8e7b1faa01746218c37119a31027d6c85f0dae21846328c672942314cb3583d3119a3eb444d4fd590be21847ea4e7b85e239ea7eacc6518ce52846298b81119a36f278cc85f1fa93ad63db858310be2184a618c6518ce5284a6045838b061c24b388eb28c2f215c18486a72bea3ad489e8a77004e27ec22d90050c35160e2c187090dae217c3db8eb328be110c4308c6518a6185c61c4e7d90a6386e70d884c8c2f1a9c184951b081a1d1c3a2885910ae529c6018b11158e2d545ea94f911b60d3430b87e125363ad44d78c8f0ae239f2759c011002a004c4308a2c8b071c24a6f8c2914c2288ca2f4411815a1b5c2088b1518aa30ac5658c3b17de178417b858318de401c4a9897f144e2a0c53b8d3b2e02217cad490b118d9160e3848e2d2ce230ec5f78c051856178462a96cd20dd104605685830821343621d93128b071edc184885f0dae0bdc6868f19215647e475982f70b06544c60f45838bc20bdc2c18f2d09aa30844668c14a1573c641cd86d70e1259c400889c9002a508c00980390bc25394796865b09aa32a278cc85f18623c64384967114c13436184885f0dae34347ea90ab1d67310c61b8c412bfe2334ae3913d00ba29c42e182f10f6234b47598852a1572184629886118ca178417b86a72de6254446689f7214338fc5c5501997163a845ef4fd598623c66b6c805d05e21ec473dcfeb0e25343636b87092ce2508c94c8a611a1a4a941c184392bcd34362f08e5e94c3004400a8a60998f196c02487b5164e1c4a656c5f5063132a600880150026295a63ec36316e129860098a6a94471faca7c4a1d98163104b6f8c7a882341bc20887b790c22fb22c1c2f70bc25bcc6638f2c8a1b1ec4426441190c21042260c5eb09ae3cb2208c2f70822130428685e112a229c47fa450d986e236c5fe44c197f6236c613441185ee160cb2c40ad880605dc63587b7082202b4631874310ce31dc63887470e8a30fc61785e117e62c745b08ad30fd62a4463c850d0982260c4c58d3b143a539c60e8ca9152e050c63e868c943b268c1e98c3f170e38fc349868d02862d9c6548f5b1baa30745ed840d0bba0d0c39e847710a913066388c630fd62fcc4338c7707a60bdc61f8c2f0bc22c745b08ad3143a539c60e969f14464b4c34684c102861d740ef90f3063a03144748ca913ee2a5c484828900ea054caf88a609953268c02c8dd5115e586a511cc711446318a50ecb870196451418c831d174a0d2c0ef82f10eba096c42a852b00991436631874318e22a4463c87eb17e6219c63b83d305ee30bc58e8b6115a630fc184850d1306261c6968a77223a4984ab48943081a108400f90c90d5e2f6c5d28cb106fe0bc4144847b1b8212040bf80748a1b318c3a18c71152231e43f58bf310ce31dc1e987470e8a0bdc61f8c2f0bc22c745b08ad3061228740338b870376539c60e969f09aa2a5c4738c7d25a61cf434684c10b86050c3ae81df19520c74ab480c511ca43246ea911d134a40642868a830ec23272654c2f714ee29c44d18f5b203131f63498fa50bf643ac1448cac943b27dc4fd89a314ee2872056c17718c6219c0bb80ad18ed2cae17581ef260102b60bb8c2f17e60bdc61f85e113da281442e89ab12a2260c53889f712a60f4c63184110f6e31ac20180ad0fd62a4463c8a1d1446019c5c394e7183a32a4b0d40678196399c033831c94471facb778fa505de45944264a1d950a2fcc1e982f7163a2d8456983090cd22264ab4894324c24474357901f2192109414a828d127a43ba056c7b7082205dc6178bf305ee30fc2f089ed140a254c5428a4710ba26ac4a8898314e227dc6318c6b163a2d845698c71143a31e44038a23165631f45c381bb29ce1cf460e969f0baa1354b0d84d10c4222bc3798dd520b6050c056826504c61a2c48a8565090a23a263ec3d305ee032c71f9145063a223c35786b10f9e0a2c132921496571edc2088177185e30fc20183090d261af47d28e3f1b8e0bbc5c38fe9109a06ec41b955f05ae128423f8aa9854e1d72511c3d31132250c92f92610fca1f8c80f4a1d8f6e10440bb8c2f17e60bdc61f85e112a2260c1e98c631f322f6c9798b8729ce598a4acca49129d1046b3b817718d610443a18c7112b22a449cf495f897601d24acc17718d610443a18c7118c61d1c3a28c7717e630241e582f7185e2c745b08ad30fd62a444ac8c792a9a261c4af86af0d621bda4afc4132bf23c64aa949598fd605dc5f987b7152231e420982f705123e94a1590ab2d5e1a3440280752be256dc3ec49498cae17747ea46f7920a24244708957018a0c6418e836103c910460bb8bf3181230fc2088c2f05ee31dc2f0885d135626644a8898318120f2c6358669273e3e645ed8c852cf2103c5958e7b252e082482d8dd5051607944ac908f1282446a208c17718ee05dc5f983cb185e30fc2f082f712a229c444c87e112a61edc6358309082231e4209911d296d10461e585e105ee2544538889912d615ec34989b7130638cc5c389ed140a253c51a885d135626e438b8b1d16c22b4c33488a918fa307426a961b0c42066c0748d0d0f16104404085a90ee607f437b829521a62cac795840d2bc22f6a37bccb111de) (ReplayFast.packedGroup 6 0x317c806c56918ca1a9c5638b1117aa319c80682f50dbe233417887b120225b749bc500d8d4e17845638b1116aa2eec5ea8c67173e0bd436f88cd069e239c80891cd14ea3d445c08813122a47e4b359631141a266480653139f5e21d4718843107060d0c9e1807100e651fca4952838d4e1b7c45b8cbd1d252dae5b58f809f5f21947d751eb8eca29d28f1c43f2595476613e91d92922206c00943e98bc20fa28ecc81d04f65242664ccc900e9470e3c592c4a02b531c9854f258142272479292a49dfb1b7c35385e1251a476453b8a7114f627ec22d8d2d145643ac8b890c713f24e8480a892a920746b41404047808e240c2554c9585ea0d3464a8efca3670bd44a94faf90c23eba8c7d1532505459635481a90e39427e01b8033006a470a74ac4411d29400e2208da881630bd420b834d1dfa3f0c19988b51b1e02c48015009916e22cc2068805163d3bf617a8417069a3bf27d7c85f0ad23ebc804918f18ce16dc36b94c310ea38c48b2967b213e05543f0868f1ca20f04206907321ab4354a4f50099f5e463c43a8e312336319c8398c5f10be530c8048568a337157cab6967aa31f3ebc389885f1f5e15a443a8e3118ce599c8779165a0e6317ca619009980652aca508c6120123e0288ec2f517a943be78887f11fb22574728936ca18707040bf936ca0132acc9464faf90ea38c479b8fada98e599a74ad5012a41383e7079675118538c605693c88b8b28c49cc454f8e8e1d1442b83cd0d4e226c53b8a7b13f6116c51591e11b063a4cb0d917121261c6405291eb201d0c1646d80f98d4e17844b58a7714f627ec22d89531456360c8f08e9322e243e4182830322821c7447081ad123a033a056c0ad082230bc6358bf30a9e1bec37e91d5003a171407c874318c631c43f9c2e90fd6207442640f98dfa007417b8c3f0bc231ac36b9007212228145238a772c36307407c86fd18f21bec8ea82e90bba3dac42a8805194a228c71840f98dfa31e437d91d50dae31dc1e985e1200e2814b0d8c1d05ee25444c18a8314620abc58e8b6115a60ba42ee8f6b10aa201440e87e1117631c444e87cf0842109435786b104be09944868909203e258c49484d92ab603e43b9831d046e08322e2c411015a153c37e86fb23aa2fcc6178c3f0bc231ac36b85c50e8a1d1c631886718f2302420983cb05ee2c745b08ad318ee4e7c9a59349226615ec3588a851506261c6b589a521a61bda2e2cc791812104c1e582f7200e2a0c89988bb273e201c9c68c708a9f10445f98c6b187e30bc05686690a9e1d0c6318c710fe6113474a8c79003a219c3a18c7118c6316458e8b6115a631dca5a87eb0b893a566318e7710620ba43f590c32b3d1fce2088c6b0a9e1d0c6388c6317e630bc61f80ad0dae0c2433490091cee3a543f994f919813a5662c8bf318ee55ec30b454f88222fcc6178c3f0bc202b42a78e0f18f241a462c8c77296a5bca707c7091cee5a5ca2f4583870a515a2a7c411185e30fc5f980ad18d619a418490091cee302417b8b1d16c22b4c36b88272d222f6c642840f263512d6b3f945e882302b420884b50f6e1bec36b858310be153c63683d31c5a30ec61586d706123ebc1748b831d2a2f5c1c18861086e529c70784808a9f217c42c8fb10a9e0c247d78861009a0c246328c39182e2e041e9961b140a367c8a28fad173d28761cc87b51115160e42f88590dfa1bec38b86d70cd2160c50e8acb16b238b46378c0518da0abca5293492696233c45b86af0d622a0c6b589a521a6416c48689790041287633486d70e2e1bf42c18a1d0eea2184632958f180630e460b88cf116e342cb0d4a1d8cd21b5c38b86fd0b061bec32a87430f5e222c50e8861069621646328c0316aa2c44563851323662ab474d8c958ed2478a50ed43718ce31d43f58dae896b12d44308c5e928b1ec4a9844b5815a104437e86fb0dae28745f394dd142a12d45f28a1529ba2f9c184854f17c61354a0086c1070610dc1a1834101d2086464a878b1721153e1849054896b2fdc5f2866910be2f841578b3915562bd45fa88cf096a2f8c26a961b2802239c502845b05f20bec6998a85152e22dc7c0841b11e232444f588e50a9e12944a244b597c22fd44678daf0fc233845388d2d096a1fac5f64a1d90be2872855c6551bf928760568a1d082141567d787af2155287637d86fd0dae0c2450e8fb105ee3ebc87985e112fe2604b0d90ef0f4e4152877d0ab21dd43ce4308c38a1df17844bf898110c259aa855c6550bba49c47eac04b236d3ebe8ed81bb073619648fc87b115a24afc0a0813f01fe272407282e9086e4a2a7d6c7b11e330e647d79270943b0bdc38b86690b0628745a48c4315762c145fe8c412692104c1e588cf0d5e1ac48998a851506261c4a98d6b134a179c2f285f521a60ec418e8909039223a250ec5e1143a3c646058c7b18ca104c8038a051506586c45d8c1f100a54942ee94969e331dd446790e29d6b21846634a1d8bc20bdc1848a1d12fe25444f6898114e22a0cb0d964f2ba61f8475a8daf8f5e17746d74eb597f244cc6104cc7980638cc5c0450d85ce14322c1c2f717f62d1455b8c3318620f2c467934908264d2c899857b150635ac4d2918e882302b4208885f0b0630ec6158c5517de215c36b83092b5231b475a8f1918de466c466969d227a3b846638a771832)) (q (ReplayFast.packedGroup 6 0x21842e787052626435451692118026471e2198cb6a1ab1c14314d55d086600422e7cb6b2d660e9c31485cf003609f48ec919b03f613d40ee9547045a002c8fe45cf96d6173c2ac87ef2696564401f45cf96d6173cb59476d90ca2dac058839910c21db438290d5073249c417887b10c92013412c825b169602841668213276e0efa3b6cb6b0162217c1cc81110eda2dac058839921ab191486d40e7817a0fbc0734e3b97862f7417a8bc317ba2e24645c3511d5d1db6b5982f10f625b22314d55d02ae10cc6bb81f68b9f1b540aa869126c2158401d4111816210c45b58383068240fc08887051c76579a088c85f10c23194a778111016210c442f886107062dac81f8dbb238e31941a090d5294e457c7ba81fd090211f417483c927c20284b1985530b9e29dc5198c5f191618a42e088052d7a1db2645c88b0c5a1e1464551c78c8a471c9879125002543569e180730ab225742c892b5242138ee16382cd078e3dd4240411196d602c41c1843115820d04a6f93212596028493a855b0d221a240aa885f0daa16242c882f10f622152058c0b102ee1b5c42f81112986218443a8e3b2cb241ca71dd4c314e234b45718c668223217ca6188650ad22dac05881770e0a38eca6c8e0d2da2546c088952a9c1b040c1c48e0c9c77217ca61886110ca15a45b580b102ee1c1436b8387250608641a08e3b068a040cb6896b1264e596271dc40d2506530c71d96d12d624354a7c5283888e579a877c2e72187086412c4e3b82063836941903e9b5b572463641119c1a01747a08b7281632dac088885f0ad2219443094c3218602c436b8c671b5a3194629955121f62acc9974dad8e0a1b5c6d640b1a186217ca61886110ca15a45b58e3b0c8a0444877862d271a319462984cb021e319c87d932f14ee28cc0588c0517922e4c60382051b2502c6a53861301614c9e53b8a7113f634b49938f81185a315c5c28d0f180d4cbe3539552a3fb47f41e253138ac2579440e920e9c7704445b5887510be15a443288612986430c632931318a6319c87d94b70c9238ea989d4c32abe1b5c3828c671b5b31946d6959b2b3d430e430811116d64c4c6338c0310c2217c632856921f6314c353956d1701420621e8cb6a077215442582cb05e538ee08890e32b8e105c81d8bbd171a2ec4b518bbf040a1e2c45a8e3b15dd40ee353956d17062ddc5b68b850f164cba7a0c6a72ad936b66008bd3173a55845dc411196d640ec4328111186631746d6885f2a5a31ec5ef93d12a261c147a04dad822231746198b6b2076219442f952d2ba656dc63d411190c22dac81d886510ea36b442f952d29864f4436b87051e82553408890729e831914432839d00925ad417390c307563d040a082cd0202420407253d18c8a4e34987862d0c5e0e74270810113922bdc173821307550446aad8c2b17f62f349e88417022136b65b587b120761914432886110be15a4a61952d2ba6553487786d70e0a567c6328dad1b5232dc788840d21a943be877930f139218baae9c85f0c8a21941ce80492ba643bc98796b4aba7012438296b5196e0b9c5a583aaaa5b19141c394df2a5a4c8498789c89efb2bdc0838f7c9b5b571c4fc8a83151235ac5158dacab8f1a9c5d5956d16e140ee81d8774ab6f544c5ef503b90ca40eaa90ca711a5a55429a5d5470d2136b635393ad0e321c743f085c3035a36b494c503ba696218442f94c316d621d4adb903b0c9215a461494b7a94e41cc5ea8c03195b0bd41ee8417069a357c6b58d9f13da32b444d40b194e234b453b8e9b158e2c445aa80b117a940eeaa694b7185630145eb8b83177a40ec63654b7aa9a530cae38bfb185a2de45e68c31176654841ee94b6ab8f5534aad8c64aaa7554c60155b790be2dac43a85692abe1b5c38295b72b3f2fec5e68c312b3e2982adbd0732b3630045e996492b3f105c78890d58fc24352acdc6a718064a345388d2d13f222dc952840d196d557e877955eaab7556c601557183f24b5aab6d6d32519556e5ea8b8120762eea9a5c86118522dac42f886526962184aad8c52aa5b537c1c38d4d0c6a4d841a182150d222d2c0ab952ca9bf0e1c99094df2ae1557e8cd81f6a9bf0e1c99094deaab7300c63286a71702554c53b89fb1a1e2eeaaa9d28d17754d2e1c38d572695544ea898bc4aaa34f44b0788b682232de46188bb307ba0442a49c62d0c5e2d6ca49554d984e2b0c5868b511802316c5e98b7f1772105ca99c2f52ad554c616682d3077d40ee17a903aaa432fec5bc83571799546e02e8be0a6731a4499c868caa270bd4b62538d8c5e4c3c78e938c9f070e1c7c154df8e0a189c0508d4ca97b52f462f5321887a4c82a60d5511d150d561a68355171939be1a68e6e9b571c846d58f80a96f105cb6b549f840a3c3aa4bc62d0c5e1274a49cf290d21524615381faa85718b45ad8688a71b041c31753518556102a6abc1031aad4d2e32490df207e10f4a995313a1be040c1c4903f0e0a4d4491f528396960d12879c03b007a0d125b5cb6b21e53aae75588b4a287450c44d500da30238e25b5c86516d53ebe466928296d73ebc4308b6b2ce23eb25b5c86118be3ebc42f886116d630a48068c5296d72184614886118a621d47188faf08620e0c1a180e9262621848378c6118ce1b7c4668b6aa6272184614886118a63ebc430885f2626) (ReplayFast.packedGroup 6 0x319ca64946487b3093c43088651e3202c21cfc0b108620e0c6dd834107b20e7c37d95e687b30b3416383c7090206ec5b3439f870610c40588865297a534c8ed424f90c2219442f80b109ee1bec44383d90caa1ebc2ee888b236e2dac127839f026a42ac8dd8fa4849f1ebc5b5949d049d0f6644380b109ee1b5c430885f07b24a1c9e88c6518ce58bc9b08cb71e2210343f08fd927860f249b643d9910e02c427b86fb0dae2184432885f0e2e1ec4a57804d14ae0b9c1ec852f16d6523c65c85db04aa143415488028a5f0b9c3d8886110ca217c297874d238a14321ecc669196e3c4413d840d0fc23f641ec8ad7269a0f2486a93c3119e2fea443c0b109ee1bec44386550f5e177444593f1236d221e05884f70df61db436b8861250e420443090fb27a2529c61c8c1718be5a24962476da8fe1db227bc86110be02c4a5b912509ee221c531d3d118ca4bcc633488789ee02c44309125296e219443a94af009a41cc531840d15ae353434988869a9b52bc3d8868d29761124a47873b05ce4d92531d4af0f622184432885f22be0554a5d874d14ae1754531873f1f4a2224176825b05523fa23a6c2e70a5e21342c59275100513de0588861224a52dc4328d4d09ee1d34206906f247e1a4c4438c66a47f1754046868926e216e4a175219ad423062443cc032a125a244678ea68e9b218463380b110c2449427b8d4d011a48443a6834310ea52dc9e885d514c61a4c839915f0ad248645fd83dd265d1d3644388890e9948660748b6707120d040fe924b182d44963d7921889ef217c43080b12cce10f491a915f09ee4494a5e94bb16ce222439f873b0692176c342821f0992127c01e51259a9a2184a5b9667087a0e24892923f068203a40fe8861182e43ec925d3d1294e30e49258c5e9a9b02c443087b128fe52bc90c876d0baa53540ab94bb16ce1cf46a686b91f4a085426482ed2d1a214aa6ac68d0d223e941768a42a97b457c5b383428edb27243b654b790c202c48cd90630fe23c44b3354af8f625932a3fc38726414cb6a3f8fd90fb53f5699683bf078e0a8ca574f918caa28748ed8fd4849f1ebc7c8824f14ae214c42a82d1293f47149a883be96d732e45b58448a93b1ebc7c8824f14ae20744294f7d8e861f3a56bcc33188630345ef8bc517160f7466143d998822b5c63d8b6518162f745e18b891efa3b3c1ed83d9132234ccb3488389efb302c20b8f7ca92f2ff4b118bc8a92b298494c9423195238b459992a5222a03cc065835100820bd41028ad4a7a34f4460b5465a94e305c61c85e11872317c5dd8bd505ea336278cc7b11e32593402653d1ad76317a9e1c8b7156622629b0d5d92aa14cbe9899327a9aa29da989d62f11354bce60188cf29f54aee5ea84171805298e53186590e6d4a1e37d9666a4230bcc14c82a3077d1d362ea8fe90e6e3e94032874ca1ab2f547be921121aa300c2f09287170656045b752b5855207e291ccfa5247149d69a8949c8a5f023416892fd078e0efc12a81550a5d0a7e14f93510789484655d8b49160a2ff45da953316f5435617a8bba9efb31046188bc319862e225b5c2c910a52c3e3f58f1095ef0bb47f44a638e7a52ec3464a5b99a609dc13792390111295e6d4930b28462984a1b92a525324b8c5994a3d85c2591a3fbc2750fee1f723b6c3871a9a2d2c1a145cf96ce1a321ded651179d0eee17a92f281cf003423040b196d602c438392bb28ca230a058cb6b10ea02c4073886510c20eec32292712b550eee430886510be2dac07381770e0a02c443a83bb2a0a0ef45fb8c5d2d8631ea1ded4ed20e50eee1cc927105e21ec43248e7d009a5b3a115c0cb0639044616a87de81cf02c45b581110eda08ac32283bb0e0a219443091f90f5e012c0738f7d002609dc21982e9077e4f841f692750b15039e382801902ae004498491fd0c56039a1ddcb6b045619142e78111016247e49c6422b8b9e217c3b6811101622dac56883bd0dae1c14432886118ca314c531822b147a0064af2843305d2295c16c8e7d110a221ca58848127c20fbc1dd81bf0aae039409e868f0c56525252bc80505a20efc1e496c114ad28f627a8a5b1479298e6298c65002610cc1748277077e0fb40fd9503161e07f473e87852d8252f46334a5dacb630aa52dc157002247f421982e907de0f1c1688e7d110a221c3188481020206fa52bd63518cd28f652e8a571442296c5328a3d14ce298c466878b293d0ef642f876d022202c45b596b3074e219443081fb2422005c57b8433045a07741de869126c22d6c08386490c592bde908801b0b9e21843b6811110be31942b48b6b2d66457c0aa95470daa132c27a85bd0b5e159c2c8859510961e146298c67119a317c6338bd515ee43541f283e30852109c9414cb3959e2c645ae8cb2a5072b1c5888b551965484642f8b6b02225acc1d385cf0162484421981f705024a0c314889f09d64d2a941c15700164b3a908c5cf10c21db4088885f18ca02c45b596b3246a457c31481552a8e1b5426584eb002a0ba4b638785110e52c41e48c5f29de2bda86acc672982318257bd4a718ce58cc5ea8a7714661dbc7458205174518a601f803b0c69173e08880b116d6173c32291f90c521c1498990d524222bda314c62f261e525c3148017020d49d60fd8b0e8c5318a445e45cf90be1db408880b116d6)))) (q (q (q (ReplayFast.packedGroup 6 0x94aaa3c5b5093a4ce2675c39719d550aea158beeaa671274579552d8aee15c438c552b8a461dea767c4e3093d0ee65ea83b91d9d546e0258538a08b035c32886108ccb41145488664aa27325caa544c18e8a1302a82c86d2ccd5406ae683b4a9f721bca4f54ef8fb60a6442754bdac9236a46f58b328ccb41143328e09113f474c92e4665a08a199435b889f0d115076a0e8c048ccb4114332917f208a199443488632af63824a5e54edad4a31928bfc86910c6447e8e9957a9a93193c8bf489f9a92176c2ea8565117e209c44f4d499a921adcb06873d0c9e52ea768cbc12a6a447c76846658cca10be431842e9ecf0bac7b354df85da07b412d4e998b863a62a6cc87910fa55943c38bf906ca2ec2967c1570a5e5ae434885ad109e0a6415192cea9ab0c94920882729a7209479254bda08a497692e88bea6cb4d945e146658cca21b4b1b54b790f2527e3c38c169637004c58d5495904e1104464504590d21bf43848863208a527443486fd10c64114a49d6712af54116431842f0cca218c3a886fd0e124114a4a9492a08b21b4332887118be305c6018bbb0f0e4112a4ece77292f56e4b245495904e0ba473e54939c5a3514654548f98fe21f2a3fc2ed04b60aa44275465802609dca8083bea8572ef41e98c6c8b07110c2c146658cca207cb25532f9e5218d28c0d1810ac213cc8f38b4b24dd460686a82cf24dd2c2e9f6887c8ccb207c45f886d103e1bf43848b0b277a19949dc82e31cf944761ae8bd48ccb1c2440f8b0b277a4aa443186fd26da4cbc8c08ad1003244743bc877b246e1a3c24c82250c220564a468871074219940ba8136a7e335aca878c6496171c2458593f124ea541a9f8c8630dfa21a4acc93a9a55255ea9b8c00f290247140ac536d906a4aba9b2cbf5299e302a9b0c70916c54cbe40f932f117d14b62968014a69b1104af7532f8e12207c79b8b62a65b086ca394b1b96364c2a989c4e30a694c1e9d48565267201c499551818e124602979c44327c531f6998889f18fa584a943c443119149d63848014a49723d42228b4b260d36460798d90a47f03cc0d6840f1b230ccc6c89450a4731f848e451bb8e1236ca7b6c79b1ed9466e7d681bd0d2120b641692aea30313cc127515f843a0e1c892d3ab1eb944760de849d049d437ea4b8bfaa1ab20b43ef50a188d605dc3cd8f37298e3db640f93bc9617006c00984f3106a2c2a65bccb717753d7e22093e29e9720d404484e30ef13726112877c88d705dc235879b1f5a221c7af81770f3611ac7d6824f1e961c4c43084ef14c63db46e48a2c9e973eb485080131e95428641182e91c26162c39696469d933b2445944c98b1a13227e7c29905013d7e23581770f363eb4443817708d61e6c7d68fcf102e3d7c76550819816105c5ee5055979e0ef430d4f5f94c63d7c9de4fcf82ee11ac3cd88651f5a217c5318fcf0eda00446e4c5f71b913f3e3cd8fad14c6005441185f70e9a2184a4f884c9f5b16ec2df87789edb1c4ca13824e9207240c1e34f5f905a09ec3ef8dc90ac200fa7a5d59300221db23a6c2cb058e1dea235c46b02ee1d343cd88210baa06f4429884b054a3e943444ecf98722f547678b809e7b310c5e28bdf1d9e2e2a773c4f11ebd388e8ed86550a7a28740254d4d986642846214cb798521044663474d82ee1e6c443846b02ee1e6c65b852f0eda48e43a680150f3609bc53183be9a070bd48c0474d82ee1e6c2358cb70a5e1d343b69239054601944268823002932de40b9063192f09d43f887d895af51247af452f82ae2b5c669446b82ee1e6c2978cb7002e006c7118c97104234c40168a8f0ef2085c11181db28162b44224810d10ca214c237846b08ce222c1e296bf0cbd32e60388d02996f05dc3cd8c97104206f43bc869109da582264bc52f02ee1e6c5314c7d8b7216d47484ad7ad0a3b9a531c24f1696338c3bd4a578f9a3db445a452f82ee1e6c52b8d310a5d295e42f923502ee1e6c297808d104200b40de8a8f0ef213b42d7808b042e076c7c983c702aa295c9f08ae11095295e3cd92111e9621949a848f9a95a316c6208c0b17ba23e430d452f82ee1e6c29788879c46004a297c85f246a05dc3cd876d0e9a14bc24e80150d22208c0aa877b0daa0b1c2c88589109d1db601e803f0efd1d36344824f093a00fa297c1770f36093a296c4ed192d143600a80130c5113de046889f0d11104688e8bba87b35134ad6439f985230e463394ab2271093e3bf92fd0ef106f62dc85b50ef105de05881bd0dfa3f3c0bb844110c23eb20fbd46918f906f605888750ad206f420886f902ed06f643080b1049e1be43208f5f037a4cfc37c942b16b61ae47d293e10a5a0efc2188433292607dc0dd85af0e7d06f6058824f0df2190443081bd0f5e3cf20dec24f01621be47af86410c5e218442f942b16b61af47d2852d037a524ca57932d14c506f6058824f0df23d7c5ad864128563e9429686bd0d26132c317886110be437c0de932d0e7e529c2e185d503ee1db421e93d1077e0f241cf8c6727a24c4c53b8a33294e317cb44876a873f307c6368c7b2a4a2e9c5c48041145d093e43280b1049e0e7c1ec86fb20aa218427b84332ccd13de43088651e32599c65b84f687b3093c0588861267e093c1cf886110ca02c41ec96ab09ee466c83187f11e22525227bcc2927a2) (ReplayFast.packedGroup 6 0x67c43e8bf318ee30249f289bb28a10366015866510c64c6406c84bd1c4109de7ec807504e30b8c42640d98e1200ac40c80d927722a7443686812bc63afca8340d990c61c2406c826da97a39da110cdeb1b510366332802b2a8603640e1cfd92b8503660158221038621a410f84050e0e218c43680d9021209dc360860704d903660a980d884431994328861101ba3f64138960a843f1c24431802b147e01b49c88f2482171c2443488632939041ea4b8e0e805721a4431802b2af6041c08581599c124972085c86910c600acabd87091c1e042c413949682171c2443488632af6383c460843b292d041e015917f10d2218c015957b0e12383c79b9496809f4a2423f402b90e200ac4318665098621a402784bd0972041c085860b0d11042ea938f2f0ba6381c42582ef1005041e027802b0216041ca938827104a1a2434886c32b0d041e0858665009e12f443188690056056434981070c0a2322083c04f02b2180c361810b2c0e199425c84b1097a00ac43184c311920704083844306763a3428e852b009217047678685106631f419f8b52820f23d4983810682b3013c08588690cca12f4431802b0d1a050c0ac83a32aa90566332802b009e1a2479785d3011a16d425e88630986194429e8049151e3b3a085c665009e12c4015886910c6042c41388250a5e535458d410b8cca013c25c886310d200ac261924102161a4c36193b90c1a08840838159043e2322110d24110d21994110844113925174a46810d053e4b3a110d241246a3de4086410b80564904332804f097a218c43484c30d123cbc2da81bd0ba6517408582212aa9042e328853d0092318c63f824c809f00ac027810b24b9181620686050c0f0a145dd460598b22f045f98c7718122e1cab4923b225d14ce10e88328747103415e828518b231dc604962d1da22e1a142c6cb1701042e015886d23a6042a10fc40d043e0af2110c40d057a32145858c5918ee30fc6048b8717b606b417a8d90843f2c2c63b8c3f18122e1cab98bda821700ac43194d5291e318a027c8630056199404688271c12042c361821f250e013c00c8f1d267253dc083886d1c41056633286392719041e0e086510441013e43688630cca130c413810b0056087c99886c302b2551c3bc92870d2638244348ecf009e041c6938fd4809f1944027421f80565252085c02b1c12209c04688630cca130c43486890d1a21b446482c9088611049dd94f70c2219441d18ecf1e96492c0ac853300324a4c427402b90e200ac305810a8177012412a402b8e1200ac0088827254e1c2401580110cca042ca408153043e02ec844923710c612f441381c10c0e0a1413b8e2089871e743a84285897a4a4409d94390a3a0d2c1d0912918c609369e7887a821721b443887090056004441392a70e1200ac008824d27720b8c00c934d0d061a4c4318869104e1c1c36b86650c0a183c05e82850216110c14e875115e614ec29a804b0b860864891834b10fa31645e08bf3227a31da14ec2251be10a16015824d0d06183c05e80e90c0a1c240088019269a21a43498863104e1c1c36b866501fe0a143a88af30a7601249f8955b13222fcc604967917490a1657d92b109964fc450286231fda30fa126c7090056004441392a70e1200ac008821f0cca41144138019002e1c1c431824d088609dc5b380b70d1e18442b2860900e617643a88af3050a14e4aa9804a84ef110c947424d8e1200ac008821f0cca4114383886910c61b04126826d98b22f045f98c77187e30245ed8b87190a48fa126c02b0cca4114585421f803221a43328157258211041e085650bb21614ac58cb8805721c43848665005612f4b338665005612c425e886310d21c1c413808904ee1a4c36193b90d061834171826d043e093414e92a90876130c63193cf29950a760e0829d1fab4fc44c88b0b17e630fc604953317b50936220824c843f110c10f82d884ef209c953802b0cca12c404484bd10c61c1c13b81091c42110cadd4e219616318a13bc02b290219942588089104e12f443188690e0e09dcb03937102b238840ba829d2aba3b3eaad8c62853b1944086813b252201241d042778cca194441387090e0e21a4431844128ca055413b9351081607047ea800f05c6087c109884f074214ac95f402b8e1254144368827254e199401586811d9e218c3a887070d86318c767955b053a5574084916c853b0a74585555d870a0124877429d8ca20704086860f044350e41d0813a8057209c95388630cca0884015965f053a318aa99c38f170d4a3e8b6928e853b218c3a887070cca0a74585512384a629b416c4f4b85ce01bc8e2884f0a6655c41098258853b194430892372a66557a110cdf10f3a08847a5402b90c6318c332802b0c221c1c328810908820a741e382cd06922c2a14ec7070cca00ac3088651021211043848863053a55bc947429d8cca00ac3088651161500ae14e9123005647f214ec44110d20374aae829d23f9557633286871d9e5572aafc53b0092556aaaec86318c61c1c2208709291e55bcaadd3cf29893b3e7678df104420222aa9c2e72c415546b2b8becaa9b01248db4a9d8e12004c4188a9caa5731045c48bc317ba0dacb15545b990a31fc5e0516d8886516a55ad5a522da2dba304c609156a02f40859129044a54aa55ad5ad156a148c710554b83de)) (q (ReplayFast.packedGroup 6 0x30fc2f09701130e58b403683a3144e4e844dd899116c22c74569881f248223245ed8c85081a0bd494b8221243e48bc15986dd21790e8e63b802b185e1a9c6b58f0327910a7e1d18a61131e01b44c9829f0c2214bc2f083f7163701b466d43f7acce21bc1fb4a9da8b2004487943f790fa55941fb86a718020d945dc43f7abea29c41fb8365272e2a721fbcc070e860fda54ec34b27e929863708c5b181637ac51fd68118c9264e3088ed7103e264c343886f1fe1264e40f887d1b72300c1b78b9e853f00ac5fd8de9053e2eca4c7c611064a14bc03694d32481227e4378bbe908b21bc5de483f980620ce76e8bd48dc314bc036889f00da1b847cc852f00da20cc66d8da890671b840368cdb00da14bcb24886b1bd65baa14dc29b05011b86297806d0dc221123a8c3591bb11b8643e886b18fd1b0e6438cef0d0f0874a39406b806e00cc0358b048d0b244447080f524fd1a0e5f8840f17b1197662c865d185d199610b802c8cbb30fc6048bdb1782263c5c346179ad6269430b46118c22183a30bc3cd2151184643e886f18fd183e43e860b97aa18261ac8c028c0f07bc03a46058dc247da2a7c359190114be036810b904e22fa07ccd4700db00ac384806d01f23db40bb40f98e1201b400992750022592438394230056298436b8e77021638b4297930b0c0a4a947928a1501f236a428d84391666455c6c440f98a9e37ac07c46059c5a028476e8da90ea2599c43c887d0f120d4c88a8b3305e234ba297c06d0e1239dcb2489c9014214bc4358b331bd6345c6d44603966634f488a452f8e124a944358e5b1665042e0368709103e2d8a036c10b00da0a74a2f452b806624aa294c7a310590a76015817710621c2438382d3059e298c8f387df0f424d02036c10b1a1a00ac383810b00da1b5c14e8e310a521d44305852b18022ff45f08c0b180a17843048baf0c2e5bca295c02b0e0e0a7429486d7021601b471887510a56110c2978c3b1bd221e45da8789282e2e62297c02b0e0e0a7429486d7021601b471887510c1614ac22183250a5e183c43c887d0f0e1e241b2860329f62ec2301cde10c0618142a786068c1f2fac6f5860d97da21bc5d6452f98aa36b4b008a771f2e37a44fd845b17062ef4749909310fa14bc1bd9417017e03a4a02460b80561b5c383810b00da38c42958443185621e43c38789181e2e5caae94171ee514ae305852b17fa2f3c76e8c408a5714ac6008bc9181630148ff8baf0c1321e443e878929f60d2c304452b8c1a183c295887910fa1e243b1836518fe181ca7d452ba27221e443e8de1140a1e1c3c483591ad620fc29586048c1f2f5c76e8c6c8c1b2fd476e8bc68c172fec6188edd179914aea75896a8a5312d4085451d8696515c7f744c3831a24aa14ec02b0e0e042c03687090dae12d428e8c59187e30246178bf318ee1784353896b14e2130c14e91808a3b042c958883110f221f43c2957f0ef6089464144c380b2329c61f8bdb0c36103c26591e72b1a07f48178ba4821759c408542ab88f612049f09113055605fc204426d88760fc41df82d11181042e0158827021605dc9b1945e82171c1c015810b0ea209b479b8e31098630dc5fe851d18823e5c5bd887d1dba0dbc5e7955d1731130e085870700563cdc718826d0ea21b5c29484c3061214ac43e8879069614bc3c486091bc20d6430386030c0a1d0c2a78bf08c13300c5c982e703e2096c129804904322c2a303c87d1bc20d64301860501f22e445b9955d178d18165d38b892aba2f72301cb9d16fe55745e9452f980a37841ac836f17062f5caae8ba08a572fec618887d1dba0dbc1b88bcd172e55745bc44c38056042c3838f371c62209c261452982161c1c0158f371c621476413886b09875974a4743f797c2387c5d743a397fa37a45da886f187109de62a8787182909b613b886b02161c1c15786d704da0e8c5698b1d18b230fc6048c6b183a31dc353961b140a116c6b58a2911364e841ef92aa874709dc085886f2c6d0ceea4f8c5e84db00ac085826c853f21bc61442778e0e042c0158f3729b238c2136cc2f1ee230aa085c70902161e54531945e821709b42618c63180637d4085426d84da318c0e0cb9f1ab6305a0becad10e0e00ac32e8709257e07040ba817d00e20604a02868f2cde0432136c79f26d9088674d845b0662346c89c421f84364e02085c835255e2e7a06cc7a5243900ae332802b0dfa4aca015c02b1032036410f810b117d087e01580d910d2218c0e1cd0d2af5036601588190cca218c26180d90d864ee47ec826d10e200ac43186650986070c06c881927721b0c7ec821f297a475210fc5d30abe53ba06cc8710056328c43181c301b22064434930b00261a340a1866509864ef44c992d31666087c91888c5081a10d41fb8a15256e1f84a35421f8056328c0e18b332c92218c11091d4838719940159543043e1b0c0e1421f90e2087c06c868d028600ac9698819250e3824036808d0cca550c434886317822fcc63b8c0917b6103ca3587e10a51087e06c802b10324a1c704948e81b3218c015870901b2343410f8e7684db0bbc426421f9a1a2064a9b92311cb64a9206cc8710056087c06c93b90d023afa10fc8630e1209b206cc869043e10143328863098600acaa1881926321b0413b80d901ba230420682cf057a1f7c64286870312) (ReplayFast.packedGroup 6 0x18a43898c83143622f401f84e3002a42fc8db92d703da176403a48bd8c66138445e4c83821a01241cb813d01aa1ecc1cb804905e2174c12c93010a7a075c26f803c8e270124824810d00920e5c09e80d51c061c3450d91730092043470187129437079c50d80128e2718c4386c70d00561c4a5b1c1ed05d61ecc9804629872e036c293c1b51eed04b6b1f8074821b1ecc086401d80560072093c5e30bc230d2086c12d024e0e5c024810d19de149c4e484e509be320c00b80ff045e348a293c12719de04b41cb804905ca4c0412c81e704322d8c08084e10c5618a2086c12d024e0e5c02480df01aa036c0918d1b016e149c29d84df09c2272408682e52185346e00d81e710de36540098c8309ca4c22293c0b7095e444c03a82eb1a3504b6093839700921e946cd89c909ce33bc29e80d50b6636e46d8810c824f01241cb812d0f4a366c09386470ca227242738527222636b46c883229b5b1e946cd89c909ce21bc713810d0032131c7b24527825a1e9402485271ab5366e10d82e504b13646123877e9ab7139c69ec5cd0a71149e096858f05e250c42934d278a72328e2c7884e825b04b41cb804905e21ecc1d5930103ae346c88981e71a4e00ec25780490f66176465185389a4f0e5c02480ff0f66176465181e70a72163c178884f04b20b541174d1b9a2e096423c833f045d345e04682e504b22d2c23c4cef872e01247bb853d0a7606d42c38cb9a22651d403a4ca3872e0124651810109ca138401d8d9b1391328e1cb804905e2096498081d716c603fc10c89c909be320a5b1c22f011a2d8a641c03b021a32060f3821504ad31f62c78854981f0b542c54b6389f200640864b539eba08749d54b1b8b6616fc39f4abd861215a251fc5e318a1263e1ee8417251a0a449038a7c906b0d8c1ee869d13fd1d9e1b1841725aa1cae74d82908dfb2f1c9778baa895b2fcc97a8bc0838710340dd965280db54b4256402b805601b437e8a3f03850d5e1ab8b868e131fc455e884c838701b437e8a9103851c1e2e88f8c8c07272405086028387531c0e1439394be1caa0e1c39303864752340c0f3066a1d9c3104393a98e0e4a25ac8790f0e2fe21c9c4b5038601b437e8393117d19764378bd4896b531c03686fd096a070c8e98da8896b070c25a94c71dba3c922c9c7e30fca2422286cb9306e62dd225ac1c3202a070c03686fd096a35f400a898e896b01b437e88c30d7612d400a9483194a53fc99c44b580da1bf435d8cdf2de90a761e5908f0ded070e03686fd021505f621d847a82b3363416b88be81f312843c2875c80db00ac07c806d02ee49bc41488bf053a4d82036c15901f201b45a98a9080db03e40368a910e122c6c3f6859310321a043eb415980da03e40e184b501f303e438388bf11860b5ca63850c81f300ac07c81772376041e7b693e3106a4d8c45f40f981f201b4abd81592cbe531c083415980da03e40ac802b0cba2d4c5b184031c6205f443794ec82fb5a9c9c196a902fa55ec60788d717860d4c43f87890f0e2e9c60f82f11c0e525a607cc2718b6315c5dc85e10e860f4c1a98e1f10fe260c3c4827719ee0eec5ce81df16fe0bc49804b6396a6447c0364b5380da1c24a4e465d80da03e4a49417dab3a30fa0acc06d2af64ea48dd810681f300ac07c815902ee46ec9798f6c82b303e40ac8e0508721c24b3889c92765056603694c72cbe2c6a07cc85f01f205f40ac817d10ce1c24b38966682fb00ac03680f902fa351c718886704db314c46e8c0282fb01b4435802b01f21b5c3848b1b02fa517c718840d10ce31fca0f86c1294e314c46e8bfb15f22abc59e8c0526362f220bec06d0e122c6c41393e305a64bac601806d0e122c6c41393e305a64bac206802b277634ac1d0817d0cba237462940f990ce03e48e9870904da599a07cc02b214201b45a994c701f2230a5a9c06d005642843848f3716374754a109648957310d46b840f98882400c8ea88dd2c9101b603680f9005628fe6a3817693271274279498f80224ce499880111572159244fc7eb18c521163fe884e8dc335ac4d2965926c91b76412924081f32c6c07c452f98da3b845de40f980da03e4297850d80221432342c14d03920ed2110c1db044d03e60368a9101f2383c11040f9844201b470280f904421b84297806d0d0a100c36e8c3718822f3c8ff8bb510de264c61d46dd81f201b434284030dc2088429786dd131e28fc4228c5717b247fc44f48458bc221f443c88450e861e1c5a98bd3178e21bcb798baa96a721bc1af835306963f1c11a8b6f05e229861d5930103ae08ba422cc5517ae47fc4224a3f98be264e43c93cf05e2527c7039666931f2f7443e8353147d1b760158c2910de00ac043887c8d0b088421a806d118518465e7835317690fde484890511d21a1407a90ca874723844748905127e097c1e7829f829a0ed2110c06d00560a7c1108e3107462f6c920882507ed0e8e0158221053e30bc3708c59181231ac638874318ee1a9c1d193c687ef14bc8ea43a39e060bd48488a768443088414f93c4844301b4370921b081a00ac14f8c3f18b230246178c770d4e14bc1d18a27274231c42f08b61163a2b4c5e08f0314ee29c44fd89a32e0243ac1108bf320b64754131826504be165485e422180560a7c61786e118ee31643538bc118123c0c53b89fb21d6))) (q (q (ReplayFast.packedGroup 6 0x12498f476d8d0e22f43b651818d2e215c6b589c525ee45fe3e08678a2e71c2c28d515f806600d47838af0a28f22cc16188b6a25f1a74206819508fa19ec1e489c314f64892891c3971ad9447e4b988e5029209a288ac5e919b143ce68690c3802242f63819314a16f178c9ea492f8dd224ba85ace7712a2260c6018e2d8796331c6144a2d9d3655421ecc8f502b323042df88c2807f023422440158db644ca009c70102b100460098015002228b428d8e2d00260054008803f0f2a0f62854d52d0bf1299602089f48a373acc8ea851b222a1e240088015002642a49108a64a153299ca1b851b222a3acc8ea87891c9942263f587d8a08b0d741028b429a7310c41a44a678a36445475991d50f1221fc050c51b222a3acc8ea89c9002a004c050801106de299c6d44a6b8f1221e2533c34b06ba3794533460391b237a228dc013002a004428d8a6510ce599a28dc0391b523acc8ea88d90c0500e665496491d66475401c943711a2146c65496491d66475401c8d55286d284684e8259a2561c7201ccca92c923acc8ea8013002a004401c80a100562844822878505e2096412a834b07160e5c0ef8b33253249e469c8a6b10d24c2ca4b86029a731a542f18d38a08b27240509277254a32a475991d510fe21e41a98b3310d6525a72cc5dd240132a675991d5002a004c00880390142411465490891c5a1e1c17890a91cb20962854c015002600443d58a2ca113004c00a8011007e0284a1d504580260054008803f0072028417885dd0f66095429e853910aa192c3ad9044a0930bc43d98f6aa08b163c2635031916a40c4732503595921ba481a502f93f640ca6f2c439068d348e34a86d92399288632a8a2096c7105c1a682f516c528863d78de48c0721f428d86031b51146e43c87850696005400980110072028428d8e2d0f12348c510451b869600540098011007202848178015002600447cf835d1666146c5334603802a004c008887d1dba0dbc1b2860314cd17ae2f5874913d940be76c8a208b0f161c2c6873c9eb330cc3538c7a820339f47ac942e80770404443803a9c3737ac3a688231c354056315824ea007191427487a10c5a3eb41274b23a75e2c8a7f6ca352bf537ce6f99431219d1db664384ef043a1e64016868726ce1db47aa935913913f562f1869510fa4b242fd4f99a36e2c9c7a94f8d8b7a14f27c2c54710121f327bcc655143913de2d884f69ee700ac5e88bff189620649184f71969a00ac5b4416d9ad634cc2f19225112e17e414b816d0af224144778063124627345298f731ef2033c1888f71190627b27bcc00709553dce69985e30bf215e44e284a50fce3dc406780a9014e27b43e0922a9ee334cc2fc857921d631f44704f698dbe1b645ef802b17a13d96963805a9eb3038403982f29e97319c0158c469ddf3bbc5c04f2584c60ec2597cb2f14093b469e089c89d9f12648ef4ebf986e178461349ad8dbe26b2746c6e9227139de85b802b1c05383e20683bf1c6113ce279940b011a383a701ce03024e308a718d0b52c525342713cbe1119e2fd2710d22318c9384e5e8841717fd383e410942e9c07049c7b44df598161a745fd4df19882233c5fe4deb8e9a384a6dfd223013f027c0904dad8e021cda6cdd2f52b8226ba6cad1ad263a0f026c8c1652799356e7ac94d1116934f63cd91da9a4f077c18f4d1b899e134c6494cef9f0a30ba62dcd19189e316c34a8c309947413c1a283430dfe2d2a641c7490fcd31f617c87e7181f1d2c4f64b6387ba451a570c7a322bd044685d8110925723c44ea85e12126186c495800709b92986595895e943736e445ecce3190d1c4e27182e5896614e20aecc2f1f0a049c2fd410d80920e5c6cd80a11db1037e1cb80490e26037c3d28d9b16c601d41788ed9014217646ad88211945037e435803d81be196c32387130ca2195c086839700920b9405f886f19723e540cf803d0f660bc41d58a1b14c2536c05e8c65117a05746dd95310c5122f62ec801902ae38c445e86d7264a14e427c93bf0b7a2b8442748bd90f2314c61c8c5f18ce528438e8a29144a116c69691eb073d00f63d9839705ca02fc02488bd03ce00f4691453b895e303c00a403d872e0b9405f87131972012401e84af0a762d2c607c4df1a7914ee01e80df0cb6195c086839705ca02fc7ca88bd048e2984a6d819f0e2632e443786510c8e357431482d52c0614ec2ec884f093a1f842c886891eae319468c889714f628ac38e8c5294c3037c3238657021a36fc314808d05aa0b4c38688c894370b9405f88bd048e04341cb8f950e2632e42348d5d181e18a245ec10d072e3e5419184752601148e17883aa85cb037c32386510cae043417284cb0a46147c43782f1117a36fc79a8628917b30e46148c530bc20e7c5028d330bf61a9c63242e585ca0354389839700921ecc17882592602075c29d42e58e260b941cb804919721ecc17885cd18fa14e2389c10d072e036c0da8f948c530e5c53042e5872e012431480d5002232e417287b304b24bf42ec8d268c531ecc0248397143614ee1cb804929be01d41cb804905e217641d58539095e00f206fc10d072e012409e862901aa1c4c6418a1b117a33bc29d8cef190604340248397027a037c3d2886f1b360054984453b8f6646dc29d858729be01d2677c7b3021a01241cb813d01aa) (ReplayFast.packedGroup 6 0x4db2014c00f04e62e4c46c802884e7003c139852d9752232c0144273801e09cc5ce887706964dc45c781bb0d7e4c7c36e80110baa209439e852d10a20194241452d88ce14b236ec1bb0d7e4c7c6ff8b9500562e6c23e84812b7e231490d83eb174620144218ba117221d0c9ca82fd222a190c5cc46bf85d210ec240452d837611f427bc43b098735f4008427391ae00a64358ba6801f0d2c5c68fc71fde0dac5b686dd173a003c9b388d102062ea46f28e052ce251c2007c6dd171a0dac5b68fef1f8e0d2c0078b9100ba10e486c861326c9003e0078b9b0dba2e745c6836b16da3fbc7e3834b086240fc5cc86d90bd200a48f78ba70d2e03fc502901d249903fe6b589c5113619ec1e48143078500a67e38fef08620d2c5c6836b16da00a407f920d0682004491f822322ae13b476b877881ff0d2c7e38b8d06d62db47f78431005240fc5cc800f17362e8426180ff04fa076c13940ff9fde3f1c218800f0dba2e341b58b6d069603fc8ab44c3859a09ec139c347013a2e8c0748ba9100e40d207fcba1173640fc5cc8229068e02740748ba90e1e35140088b950ba6137c81a8805100e17042ae8ba2801f1b745c6836b16da3fbc7e3834b005601745c88431001e00a607f8342801f1b740158fc71fde2e3402e8b9108620d2c35f84c3288a0efc0aa8a93149a00a47bf920d19760bbc1398011247e455c296800f09ee213a7bfc87910ea00745d093cf0f0e1d745ca84b306823e4c0444cbba41a0d04111828089871b745ce802b17523f1c7f78b8d00ba2e44218834b06d62db481f835307920fc45d3910d098529366e38b9e89872e6436f8b2d15d22e5c8be86a7113629dc53884c314f51afe36e8b9d00562ea47e38fef171a01745c8843106960dac5b6903f17321b7c1a98b2d15d21a4c65d8ba7149a0f249f0889b0d7e29dc5388a7b172e45f4261c9fb08b634b46c28a2b21d6424c8a384c30e3929367f786dd005601745c88fc70862293465d8ba9173a21d41df8a931efe163435f8f170f0a1d744394f7f9fde3f1c36e802b00ba2e44a2281551976443436a4a4d8b22019452640299efe00a48ab4ef59c0a2a7e98e88c08dbb2e341b583531fde3f1c1a5938516da06ec9c68a9f0dba193c36682ef0906019400885d5286a1cfa36ecb6d03762a7c1ff8ba70d264e345cb80110baa3bd4074810317321b74039806f05de1b4c241848100560f24032840d175248ec8c946dd87fe2e9c7d28b9b274211f41e48187244a102453b845b1592424c5d486d70db94e862068439208a2ea21ffc3ff1e893bd65b681bb271a00442ea8a9f0d262e345d38ef508fa120c206843908620bbc5d48b911f4a3b845cd8a711a5a493c45b8b990dae3ce277acba716da06ec9c680110baa2a7c34983c900ca3bd4206843908ce2ea49cbc851247720147534ef5830e2db40dd848105463bd254fc1bb271a2e3491d8a9f00213bd69ff8408953f2e9c0dd8a9f165a17549b087410e7a2e54321864f0dae1bec3818b9922fa2e5c5cd8ba90d3a3bd45098a77150a19ec33c889b112e493c8a3856f032a4ab277ac9fb08b617e477a8e8ca47706ec9c680110baa1cf42df939724761ffc76b937ca72f4e443fc8b9ea70b2e341b58b6d1fde3f1c1a593711752232c83043ff87fe4e129c8c8a708ce50d29c6c2e929094dc60dd843909020ba49b6d31f1c094d9e5ce88d117524d967029363a462209438653618376195c3a049a9876e26a433e535987fa229a9a6d317263200427fccbb51ff21b7c0158bc4a6830a841795331904a00423f4ca530fd14c9628c9498a63f1c0c008531d8b7e1c326d5c6db1b5526a64e189a8a62b16ec0085125843a1e7c892530b8036409296fc81b103a00428dac2fd236a3cea96ac7d90b721f72969c7d90fbe16142b152cf9e6e0042964c3dd25bd36461bf8dba99ff178c5148a2713f635ac4e28c6519fe2a5c97b92250cf62d546c8444988920efa963cbfd175e2f248e68b74a3972ee461b91cb16fd462622080109d8f233436d8ec6949b0f04526817b00e9322e17a8c8a99a74b4c66980889ef746248494d959ef63652790cf2126a548a62f192230bf22a5c06480c324514b0613e83c4961f5bbc5878010a57f204c21188b4a5671a5c8c28f8ea0971d14825451b8876146a957c46928494aae63b8c79181257e45f952a789de4a9631686ff202b18c480a862ca35b20a48d691e6a533305436d8c20a527319c62986db188d3a1e911869d1d0d4a465c5835f17bd34a6aab887c83cf085c0f3808b8f3e34a2044c08b0112004293cd279102e1e7c42682e710961f5c2d6c5ad00214a3e3668740a50f1fbc2ed884aa4f31fac63352778376195c6755275843a1e7c8d2525d8736192444550578c92040c31890570c5d332e73b8c431a9a332c80c524b98661a746285241985e1a74626523f904620840084a7fa19229fc648523b9a8211f291bc8211c223c342db961727e633a20e9c9a7142629dc1d983b10cf222740e984950ade0a3480d523598ee3b2463c522188fa12047ef95d0a43f0dec81f521d903e433a903c70111893fde17f830111d215247fb52018cae012472c4e9f81e6334474f8ac8a3ef07f497551eb81d235628eac5e3266541169278d0b159133567218cd5208946ee606802b17fd14ce2218533002146b685d87de917b)) (q (ReplayFast.packedGroup 6 0x1034005859511ce2fbc43e834b241a2852005c00b280e113459c8af52836015a005c7b717e61784a0386f310fa4f541a5840d17ea1d6c5e38bad2c860da40dd8b91225e11f42409221290e32a45f482a30df6002aa0dc40d0f6e2fcca03875b228e1b5c3748be9281a0d2c5f6886f2c8606ec23e848124420a8c005540d8f6e21f45f954078f6e2fcc5f093f717ee4e74a02c87d06ca18327a7c41b1e9d4fde3ad8bc72cbe4c7c45f882514294fce1c1936d0872597416a83408eb71d6c9f8c7b717e54f9608286348eb71d6c5f2886d17d94f1e00681aea5a3003438e52bd8dca4b423add3bf111a5aa45e393c70eb64f543658bac8eb718345b985f310ea2234184875b10e53d263cc92bc8eb721f443c83650f0a2f8495e8bef0f0e0bc45f193012aba01243ab875b280e174c7a48538a57b286c95e53db96a62fba9e3cb91278e0da430653d590de2fb29e3d3bf111a5aa443e416d9a6605b491153bf97ea48c64338bec9de748c4a0c8ef2a77b0e149ddc6471179258e3cf8d7107b2298a107c963041d4ee60cb819d2a69460e977918320b53c9617e88e911ca245420e8f24a593190c8274efd89fa17e204fc09f0bf532ae0118caa853b0bdc14e4d8ba11e362a395c34d0e5523e645488f8997f032465f4e2d889a38b246ac8d51df9466e309919a925f1d0c497518f91b6463a8d7c875003d3b3e00d8ece9f0b0bd48d74a9990522a6266ac78919a931fe1b192c88a3b1d0c7c2401591aa00520abc51d18fd054640b8b02811305440444105820a0222069c0d30111035e06b808881ab035404440e582ae0222051c0a30111006600c80e482b700640ad4017802e056a084c01702114e065bc8b7d244a2e229b3cdf517fd18ce27286470c654d2e0f4825104a61eb40264d998716366298cc6eb01ee424a989cbb5186a2dec0658f209c7738ec618417f82fe05d4960530b817e488a489ce03189e2f74abc8b8912263102983c69d1d3942068408c7a8cbf197c5d552e384f60b62956cd0d262e3aca8d6cd0d117e20bc759519bab9656f430f8e4901e62dda861d319218520c646188c110624c7a8c3c6e9179e105c5fe50c59eb2317280ac6a71c713da6acb957895832b04965808882a7054c0444cfd916e1a4c67e4f518bc2361278ec4b326253b1e0dd86570e7134fe31f8d3e9cf7164423e847b03020a9403a4a99953246b20b8d44b28ed05a60b481710e39287e5688a1f10ca5392651c1031945171626a85e90e86297c2e24e278d2e3b1a6f8c39b08720d0446188c10b7e4bf26e2c0ff15051cae39592969b63027421f88c311821c0c97e4cab8cf619e40b184891955368e46686df0d4e47844fb8d3313f634b45138a77116e451c821889b129a4ab212cc6df119a27dc69989fb1a5a36145138f1f1ea2451c12c4d9b9b8a0c5a016ca63005a3eb419f941a9b330fec23c4d978ebe1d9e43181768dc331548628c5c8ccb4d9c5b88bab06c62f2232fcbaf082e2f12296cbd31ed22f3a235c863043d091e2e9853c843f05dc3d1852d043e36e4015846b02ee1e8c0fb824700221994432852d10be00ac69887792336132c0a1865e8ccb1e8cb26465fa98638c43708a05073d14b691f817685071be49538d991dce4c1a123c1f7048e1924938424b8a5a36c2123c1f710be05dc3d191db073a00ac17896c91cf61a24958824a83ef05dc3d1885f005621940fb839905e24ac412382491ef239ecb6486890497290c0084249a4e23c6432f424782ee4ac43d181f99a6200420fbc17703ee1d9c0fc923f281907e60bb886503ee2b843d181f905ce09240fc804d048e092c173802b08d60bb4141876703b907e6026876710ca05dc0fb87a304aa07e4332888695af00ac2358889260e18ba0fcc17703f24ad403996e30c821be46cc8ad71dce3c723b3c17710ca07dc57087a3042e086c124424782ee21940fb8ae10f460b9c1238257042e09260bb802b08d6217c9a58d312892405432094c31b45091e015846b02ee21940fb8ae11c621e8c42f824727022014445864129865b44b588d972cb107de43281770f4600ac235885f049201340fb8387043a2b74712930b054207e20fbcbbb1c62319c3608c651be207dc5fd8ab7168a2c046118b790ece2f320fbc6c1180607dc5c08bd507ba032c71992e31b36261c61e918717cd37c67138df1119e0f4c5fd8b7519862f22124c85f27660924b178c64849321940bb87a3005611ac6d186550bba222c91f877b0492214a9d9c02b0ee94d2e00b8011284e3eb40de934aa75f13bc3bc422d85a608b29d4c701117d4e8617a898f86c2263a96ccd1925b1434671c8b80997f434434f8cbf12614e163858cdaa36b315c8da8c2ca6e3209428d5367a8d25a0c5d751c18db63e028dacb85189640cc5df51a18a8e4f6a8bec4d5238239228abc3430682042400b8228a26f1b3c6a04a9da97e2a7288ac40f236944361c4843f27ee0d0a86ccc470bc630a26becd7d216b597c00840bd817a022280ed31f1185042e008870d02153dfe5dd8bed05ee42d26f2c17b078132ee5fb82f7178928fe51f8c32949b1084a9f4a2da342311a387ca2d18bd1b7616a82c7109914b632287a109d244dc2df9014805300a45b68b1722120d7c5c9852d173a4d9c4688ba91c0a59c421c92fa8a5b003c296802922122e4c58b8273acbe) (ReplayFast.packedGroup 6 0x48fc00882e910990ce66c38c66862713bc278943084c30bfc60741af870a06ba0ead2b1002100ee27784f1007506be0818d668087314c08a86a71852361c021806d86ca21c45dd404398a6232c5428ac7022a1ab4a518a89145656d4630859312021f9422d914d0d4e01b427d888d10f2527c62f8b110f0a2a0c52289db1d361a5c2bd8d87014208c41a587e118060bc40ea810f008606bc91f884f0b861c84287818f031a132c30f877d10b607f410e833917a906be3f288ef1296018c4f58905229a47d40d787211ca6140c77a861b10ae39fc1308e6c83ab01347128d28822b361c46594a318a607545428a831512116c6b58a2b10f2226cada90430e321c742818ac7052e11640b4862311de04544f341d5911a361c05088cb2946314c3f088b7116620140ea87190e3a170c22a88790f0a300c108c2f1109d075662988cb294622cc82b88b7228e22346c380a109f628a45138a2b13f6116c6b588791136527c6308b11158e2d5422787bf0f76300c0ea91631f9647a45f68bbb10e21cd20eac7e3089e0a5c44680a104623bd42c98905203e0f9c2148b3712c239fc189830b0422075282bc80d18c13bd66308abd8fca4a0a050cc65173e2af4631835d17aa48c482b8ef5273a02841a5920d002248fc6ae8341044632bc27687792866477463354338f0a393277ac7e1273a415c0508c65173e2af4631835d17aa48fca198e47182e1e3477a40a1a0ae31945cf8abd18c60d745ea939d24624f3c050921f1deb10e4a0f40a1a4622e7c55e8c6306ba2f549ce834b28ae10e477a938d02b2028277ac43903763bd2a2bcc65157a318ca11d3cf283f393463353f78cae37f259bc6f3166d2af655e9056a7b7380c4bf89812171415e5cf87e117760d3c1b48bd518c6415c3cd923f10964d749eac7790b5e004282bd231273a2e7c5dd836918c60d3c5ea886323f2305c568905727a205dc6238e0318c230e462f84d5125e37c463350b9969e59aa82bcccd217237c482b53ab886e00429cecb9f18060dbc1b093c8a4632e045cf836706e648b62b48c62a427444c23e847b037245ee17780749f3f4c7c4624e5b903e212c2d88d469c8f1e746e6c5d3109532b600b815b2bbd328e9ca958b263d2dce176938e8deb373440892128c1b4eac1a0400ba4621edc5f98bf500165aa446c88cb0dea1832005d3d500162dca5c8c7990039002e3db8bf300162f8c43c8f9f10fa1e143c38b9106964f6a5b9cbad0f6e2fcc72d8bc68deb1edc37a8bf2962720446904aab9032230445f87d70b6e146a50ac817234a1c2485d475b8f3e4ada37ac8d911962f8450a8bf680171bd400587850eb51da63778e468deb1bd44358bad0f6e2fcc00587b317220da476646f580161edc5f98bf52d522364465879d0c1b2f845fb86f517dd002e3db8bf3245a2fbc005860d17ee48c45fa96a911b22f8437ac6f5118222fc381851a8deb20948bd460d80161edca2b8bf28073228c01c400b8c1a4efc5f687690dea2aac446830917ee2f9c3db8bf310da2f945898be116e629c4005887d0dae539cb214b73a45a2fbc37a8aab16262f843db8bf306122fdc43e88792c86195ca0f400b9a5a1edc5f988b71cb6002a589c7b71bd22fca555d45927ed1d6e3db950c8deb1edc5f9875b0dea21f23b4c7690eb61bd45f687b717e62fac4338d8917e91da69168bef162618fc6518b7317da2fdc3db939d17c20c945558b3910da21bc4338be5175a2fd4a11876919592dce65186f5245a2fbc5898bf717da219c5fa87b717e618fc4378bad064a1b044658b731ad633d4a0fc7b717e6232c3c48b910bba0bc442a87e11b8e225c0dc940d8d2637f25b9c6f50c7e2c4c5fb87b717e6357c43d86cb081a1e245b98b91265306ec8914ca38c7e1edc5f98ca30696507c9ea964299472f1c5f6863f245a2fbc5898bf70f6e2fcc4378867175a2fd446587b717e621ec365878916e62e441c28ca29baf0f749124b139bae2c4c3809173a65218b2589cdd726221d6c589940c8deb1edc5f983590dea2f82589c7b717e645cc5894dd78f6e2fcc31f86470eb62dcc6eb8b13270a45ceb38851b22e6230a6ebc7b71bae2fca916c7b717e651a45fb922d28af232c9df522da45a5036a2b940d0deb0c943db8bf306a60d7c37a8bad01be2dcaa34d22d28ca515a50ad2a914295196954881f151d51663db8bf317da21bc72d8baca8af4efc3db8bf31dba2f82916d22d277d501621b920ca45b515c5f08bc70eb648b43db940517e5515e5e3875b245a50f47cf8b90a89717746f5923f151d3e7e3db8bf31f3e1832916c7b717e6232c9168bf6a87b0874a1e544981964b62a1dc383111550e62db870ca86f35c49abd3571a8d50c644381049f5313a47d4542397ee2f1c5558b3915ea2f84718872a9a0b3e04542845b1466188c6828d929db71a5c76d53ef8e024ca49f74edb8db23b6c9344d0189aa17a44ec8a050c42340407889f49c7b032c71e542193ee17eaa0fcbc719461d6a681cd031c7d506e0dd83810901501e3d98f34a45b4bcc50ad31f1b662852910cbe31a862fba2d4cd7d0fda3304a7c8444856f16a415b89109f4312ac7d085c89bbf0bc421c912f245a377a897c43919530dfc23d403985e217743d9904910aa1fb43fc8801194a3874b2a81b90b7e11fc16b803880171edc5f985e1178e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fc16487e1111a18d43bb93ab087216c46339447173e02848bb8c630f36212a3bbd23f2252004431a888d05921c2c633944706862e7c05083830c3b45dc63145df973e02848bb45219042223493580a08593305c164850f904234d2164cc170f3a0b2491f8dc900210f9e6c08c028593305c1f3879d0fc2143c16485dd0a420d243bb884a8a4317743ce87e1247e4c0c00842c987ce223416480a10f3a14841c48a630685143e2658c17111a0b240508b810bbe14842878c3918a621945dd88630c392bee2f486972936186a30ec1f70f6e30a485085e10d4e405462389f713f6016453b8e8d1e7e319c55c8c028bbf1f842ef8c631b5e00422efc5dd0f3a1f84425888d0592028440f833887cf143c44682c901421e743f08afb0996139c27183e7180639040258b671b02318c4328bbb0c3a36bc32a85dd10c64c548de85df0e6d18760748c3918a61c3499c8c470db217a434b949b0c3939064438cae87cf2bec273879d0fc20f9a57dd23f15f5143e3ce84e91d1e143c44682c909d20284318863f0c8a14866298d8918c50b263f080d906fe300c1c38c6311b2390206cc21d27821e747ae8011247e0b2487780d90a42213a72dcbbb06ca300a716c7050021287ea53888d0e2e07dc63194ed0fc21a9c8ff86cb2de63b846f48e8517aa2e042f085e314f6300c61c8c4714560bc4081801d10f242fc3d8884f0b861c6436b8e0b06751ec601588370b7a1c1431a429d909a3fa441b41f7853a1e6c4318c2902ee311c14e879b111a07dc05091f10d0702745c0429d853a300c44681f701420c2438b87b117021a0c0158eb7188d1ec644680a1143e497461c87e10056311c73f84159cb60f9a14ec88d03ee02845cf83d305ee1c5c46d87b1188e1a5c6928d9b14ee29c4012829503c2261c4e08c6116222d543f18e2d10c630a420a829d0a9219e436b8d47252538b617b809d10c638b23d8c1f706121c5c0158a1e8d0707dc1848717143d07de3418c671eda30e40fb8c031d5a11ac62341f78d06319c7b68c39119a1ec43f082f124ba215443185c3185207dc3538c470db644f2341c7b10fc21a0c46d8c031dfb0bc47f4967100211a0e0158c470f621f843418c03256e218c40f8c29294e178cb7946838056311c3d883d305ee0ea4756868318713ab67568efd06c62e02341c02b188e349453889c114ee1a5c3f085e90db2254c33c94a70f82207c695884d24d607f416d8bd50d062a027b6c717119a528c7b686a70ca53db63d883d30fc23b249a48805256e300a77ecead17023ade8f886529d5b19244a24e85911a0284a76824c9cff314c34b8bbb07a60bdc1d485e91cfe3a1460b91f910c62e044ff8c289d0b0bdc2f48c6118be49a452f8a049cff529c6298c0311b65ba2729c79b25e6207c6a3884b0b623db250fd6c318a5105662990d900565b0471243f78fc20fdc3cd89da87ef529c04e8b8110c630a40bb8c4721b221945dd80cb07ee10444a889f724450fde432886307060fdc9398f1927a10fde614888d02ee311c34e90d9013a2e0462f94a70e2e0e0c9398c1727e6319cb4490b71c2e21949388bbb01422e7c06591f1008217ec3db8a011b7624e489343938f0a4a8c9e742598082027a054cbd5013a1e6c0878c610fc61f945aa8ac71622218c4328c291776104405486590c92196c62994a11872305c4f3839304b223346338395903e50da12ccc290bc25284629879b16aa2b1c5888e25188e05b45028a2722721c642658efd0ef2096440f8c66872717841a688db1e7e4a6c53b8e9b08b642544a984150e960fda054c79b1115027643a80a9013a25141c9409d815221d44318c2902ee311c34e809d143e300c1ca8cab87ba4f2250fc09d2d12319c1c4886302ee311c61480a918be529c93891f927a2305c50f90b7187102761c480a9128a02721cacc672d12233c76486d7209e28b21c9cb9f111a02846318c5f294e31845ea8e53040a0e6c1ca8c03177610446558c670056218c6238c2921b225441c98a710d3a103479f88c328be4c7c6294cab98062f545aa8ac716224aec3954a1f90c602a40818945143d194e4318c288153317ca538c610fc61f945aa8b110cb21924329865b18a6528461c8c2902ee305c4f385e109aa311c85c93db07d2281450480a91a66271451a91e10cf232ac3de81cf0ee5027604e87851f3a4f4204ec863185222340bb8c470d3a436462f94a7173e02846308e7f03fa07fc04e86590c92196c5a790b91872305c50292c5138a37c63de8678813b02743db886302ee436462f94a7185231843f187e516aa2b1c5888df110ca222c6018bbb0f5e0d1417b8e1f182e03a40818a5f130630e450284cd053939fe431817721b2317ca538c2918c239fc6f888651116300c5dd87af221a305c3db96cd05ee314c52f930514623a1461c4e7f8cb2192432d8b4f187245f460b4e53911a318c431817721b2317ca538b9f014231845ea82051ca6319c73f86590c92196c5a78c39182e4f448be4e7f90ca222c208878514be0e4c518840d1d6e48ca729cc5f17aa318c431817721b2529c5cf94c91ca647e49e88ead1462219420889ec9ca72e7c5ea8c6310c630a40bb8c470d3a2d545638b1118064e849e44e2580562194850821f181f01743db49e78dbe2d3c0158c6693b748fc92d83e68a1f48fc9d7810487cf) (ReplayFast.packedGroup 6 0x287c63087e516aa00b49e782f10f121e140b48c390726319c27d8d3518a610545638e530fc202342ca85d3109e16fc2dc945d1852528464f81a3035203244f989fb1266488cafe8601188e425402387b101d204624f9c415150229dc542963324be0f242068d6e834734d454094a1185231843f28b5516220e4c63384fb18a610542268ac71ca6164c48289cb13e6045c0d189111b5629dc5428cde9b5727ecafe8601212a12aa4f9c4fb1ca62b1c5408c610fca2d5465889f30b92241469a94a1072600b4b448b1118ce314c20a844d0e3e1c8c3728a27144a24446b58d2d19bf58cc95f93cc993f067c7ba9289037e1a2c0af8c4719624b346d545cf8c8e0124aae904f164e00420b4c41510f234d4446839318ce528c62984fb082a2a040168ac71ca64f3c1788c6116aa1f947c08d8715120d2c515803d0b9e0f2444a8169250a1c74658819f13e611e42e485952755173e446802d082a34d49e78a810726319c6298d87294631847c0803d150635ac17887850c261f8444d86930d2e311c64f884f263a173c66f88368b9f55742e790be993f2a046308d3518a60e4c63394a3082a3e0401693cf1b0e2a24515834b0f0a1f842e18721033e327a01ecd29007a11b264fc2f1256e0a7416b8480872734d46298415150200b43f0802b188e1a5c64f8c390db221e443e93cf07260d2c17885c30ba61c6428d8a271dc611ea64fcc9f270a2a0428d88c2993f34d401687e1193e16c473f8c391c8e0ba4413884d0f663a1273fc6130e19327e20a802d0fc2327a723c70b002133fe1788cfe9a6b1054016888d1a6a3916050824c9af31f947c0925f04163a2a69aca810fc20bc467f949f143d33fe2ee938e993f0e4c43c4b3b8d463f22540c02d18bd287e20a88788c3b1b346a44415911a1054631802d143e4f3c30e4a1f911a105463188cb18ce00ac62394ed005a529c3f082f1143e10ecac58e090bb61b5c380872d2c8e30e4a43912317da17a45ea8e5f1701287e3f0888d082a318ca7688cb18ce0bc46bf80108f070cec43f441590c610522efd3851d651056614802d07ee314c4668c6710ca2eec1d5ca1f0f6e3c2c79b91d3059316fc008428385ea35e41dd402da47e00b2054c86318c5010e3be87b6805b00b45ea82c918ce010c631879b0fc2213442582db0b860a0c3db83ab18a6233420a886517761dec0fe80a911160e6c60192bb07ba2a02054c04318c600b444480a8882b319c0218c6306262e04629804318c61e0c0218c63167628a44fd90330ca50eae0218c6305061edc3cd87e1109a0b6c1648c6710c6219461490a11776311c34e83ab1702032c91189fb14ee4a341fb8c028757010c6318865177600b45ea82c918ce1e6c8ed8c0325761dec46783dd08290a0e0218c630f361f8442682db005a2f541648c6708420eac629886517760f4c1418b8123b6300c3bd88cf082b07f454042838086318c4328bbb07a6218c61483a90f3600b45ea8cc306a230e48f886410506311a1d5c0430756318a189c86517750b260218c630f361f8442582c918a60c4c3bb43ab83ee15a2189cd470b624b3a164c04318c61e6c3f0884d0e9a0452108cf37022b4c7c45f40438086300c016883280870b243f0923f13b6314c0218c470d2e1054633821100220c4c61c8115193d0c4e1088011059234c2108d23f0fc20b244ed8c53111a105463382110086311c36d869729da11340168bd505d2213c2e18b3b10fa0d2c050835f06a6086c5c08bbb075621c460b8cff18510846446802d17aa1f8416489db18a6010c62394ed247e1b6c56c8a89145621f462987e1111a0284178884f0b862cea021c7e10592276c016802b04222fb40218c39062600ac6338c170bbe296e91f877909e20752189c02d0fc20b244ed802b04222fb40218c39247e433a021c88d18ce53b46298bd51a2a296c021887d1776305c050835f01be2e02108c02b0fc20b244ed923f005a2f541088433002216546988c390626327e7238c16842300ac01682111776296e5ea83530671084601587e10592276c91f802d17aa0fac64f83bf02aa34d461c8a5b011a16541898c172782174c1088e448627223463394a329da314c08a80430d5a0c4a52dc0110e1a0ba41378a5b109e162403a4d35a47e4ebc0728d31110d1876050887e8627394c7e18d34859322343cf80a11d9900b644682c9247e0c4c633926b173e028430e802d0706501491f87e10f364f54425402d911a0c4c63382c90a422e7c050802d0c39394e3f18c60805b48fc3cd802d1b934d7400848c98d3a0fa2016c79b247e1de43cd8521005a0b2427d84ed09e51e0e623877d90c64282290d23f24d50c4e3f08d710872110c60180111ca6318c46c852110f900b691f877d005a319c464832527f64bea016c77d005a0b24857834906820c4c1a5879b0f3e318c8bb8b9e8efb00b42788011247e08942218c670ef61e7c6e4879b18c51dde43287b703ee2eea016d23f0eee51b431a888d0efa02845cf82c9005a1e0c894879b28e2318c8bb8c669c831bfc0084777a47e1df45cf82c9111a1ddc629920718ce0284809861c8eef48fc3bb901318c51dde3bb8c0311b6223491f877d01422e7c77682c88efb1e7c10e877c9b930b242efc88d0bbd1dde91f8e91111a1ddc08293af24d61e143cd80a12a8934d68a38ef48eef)) (q (ReplayFast.packedGroup 6 0x2e7c73587b710be3194a848bbb18062f541a68411158e2c445aa802b188e317c3878615294e440c0e942498056311c86c85e927de30e20b6c8650cda09240b68443263e19366d9801082db19b43d882490cb2193432088610ad222145ea816d17020d44360840d115239dc0798cd1132e260475086210dae132c6d9824e8cdb1ec43db86410c9a19640158831186a308c5bd866d179e21945da835123e23fea336c641106219645bd864d184600ac61a865518221ec43db8249081a22a473b843921862ff461e8865160a2aec5a48bb52c76032c1e58e331306262c4d189c11a76533c1d885fb0bfa19b4338825f04ca514a418c2491062279e22184c29063218441849338796330a418c6410f621edc454864d1cee195432c8c1718be2f545c084d505fa39cc5028a0d2dce26641c790f318051ec6124844109851dde0658b82849317b412446eb985647c45c14653a6ba3e7a31dc69d24510926418824910c23182124c1a30f6e05b432a86590c9a1904015863b189215a45c18c2b10be31b418482f723e2194c1b38c0517422184124465398da30ac41a8b828c7705b43a186410c9a196432a863b11521904326865910ca21849f98f7e8c771d0c4548e772d961d7c4bf89811f9a466a30ac205222917b679b901c83474f8c80e416d8e2e218470b40a99a8e3d7c98f409d919a29dc5428fc3120d00f634b85e925661f1c999402d80da318c01681a3170100b60168c2900da02a2016c10f013a305c0368c630f5e00b43f0816d0bda191401e85dd1b5e222c42a884b26ee0c4e7c68836807b01b4631803d180605b463388cf005a17cc0bb8313188d17b601e8c0302da319c467806d18c600b42f98177188e043c04e8c170fc217b4189d449062517b63d785dd0caa17b20b6c10f013a305c0368c630f5e00f4601802d0fc205b446d8c530bba195498285ed90aa222c9bb8f9882db01b4631802d0be605dc623869d007a300c96d922d00db00f4601802d111a23640368e4481e317a437580f10c3d028634e816c80db18ec050803d180601b4633802b188e17b4629869711b237a45dd861517020e4404e8c1700921ecc329955d087e2a74a8785d314ee14f422d84cb09ca1a0e9338c388ca700f441f463b814200f460185ed18a623646f48bbb0c2a2e0404e8c1710660e4402487b32aba320400883430ba632bc26f853c814317b462986151702027460b87b30fc2191c050870d263a3732050c03d180601b463385ed18a623646f48bbb013a305c01694a7072219443238c291872028476e830517aa2fb421f93f48c2b00f47cb8c028bdb01b4633809d182e1ecc2ee8f350fc24cc4425406d807a300c46c806d185237845c0809d182e00b443c887d1dba1e149e7834b06ca2f545dd85df18a64a849dd8c388bbf012464085dd0cae252429f849901aa32bc09e406d807a300c46c806d10f9166e17c81e481cf106c073409d89f600b404e8c63067600f420ad519180506a646c887a813b06a4623809d0346219420a85e30ca510565ea8bbb007a300c1ee8b81005a529c141865287ef4b0c44d41f79e6e177a04ec09d03ed0e4e03885db0b1a4faa04ec1a9188e027461c803d180618ec324864118522e0462988db289215a20fbc09d187207dc8278c890b7638320fbc865177606a4623809d187200f46018b8110c630a4065869d244627ec53b8f3f251a314c9828c66813b027462381a9805a1d9a04ec09d17aa2a0426a802d294e17a40d48b9f273207dc51841a98352314c2f4809d17aa2a0426a802d294e52bc5c08e73140a07de43294b3177506a654084d5007a300c0508afb0625027604e856881431b7c36c8f4a813b2a0426a803d180600b40508387013a2e041b181f718a611ac62390fb01961a748f883e90f6e1ba40d441f795023184050838709aa184c01e8c030e2e236c0fb89e71a0a319a0fbc1f70f6e2a0426a803d180600ac21f8c471f9a2bea0d4cdb118cd028654084fb007a300c01694a7173e4f4405080350406068c5c0804118c22d540d48c530726319c0158c470bd234044f682f70f6e0eae79b931f29a90e4e26a8e8b119e530451b8a350836277c543926114c906a601e8c03150200b4a5388db035a3b6c623802b18ce5a247b241a3805a0272050c02d03461a0c01684fb27a222340508b9f15021354a53876f147225bc5888b55146e277c49b8a311ad600f46018e53008246fc0c882430b36318416e8abd14ca1ab479f41a3805a13ec9e8888d01422e7c54084d5294e1dbc5888b55146e26045188d9f1ad600f460183dd158e394c8be914d10b617a42f683170632311c558816f00564a34633403d807a318c431803d18c62194614803d18c600b40bb8c470bc61a7420a94a71776068c63381a918a60e4c3db8ee105ee473a1c9cf37263e474a0d4c03d18c6068c6338bbb185200b41d541a3977630a401e8c63005a05dc62385e30d3a068c20a8a8118c202747c08cbd21a1068e01e8c63005a068c633839302ee311c36d81a8872700f405441a3807a318c0d181a987ee314a0d1c03d18c61b5c8e98776807b1054540803d296d0466736861509b500f60168a1f279e223469a8c53082a046401e8d8882d3035c09e4119805a287c9e7878502d230e420a837f10fa173c1428bbb02324eac8a49417139104665dd8b811502) (ReplayFast.packedGroup 6 0x4e147764f5da0360ed2785c5e914bd3c1614a942d23213bb677688be9dcb218c56ecadd0eea3b9443089a51ad60f4c446810718b622743f0802d103223042068ef5a1fe416a776c8c1081a416c386825d0b6e1f6a772cadd27653b6e7d68a6295bb218c56e4ea386a23a8c56c4add9ad62b7487d90e71d6b1a9c4668ee095bb43ec75a8edb02ee367c772879b10c20f4c17b91db11162e0432a89f3045645140268bd503be2b745cf4ee587a60bdc1a5839b0632032c8704eb59d6a438a76dcedb1dc721846234edba1f63ad46b583d3244a23341e982f710c2314c6018d9f1a660c2476d8bd5070649cc78c8b9f15a245145c086592616467276dc3bb17020e6c8fc94af15a22e7c047834f1f453ad66b5928d134a104c6ea816719c215ec17b88cf21a625dc6cf8eb51a26243452887e70f7221840164ecf9ad64a344d284131baa059c670857b119e0bdc90289ed0e2e19bc3594eb5a1f611346cf8d6b07a60bdc90b8ecf1d6a52bc8734ecf86c2439275bcb69020e2d424bbc05500a201e403d805300ee25dc9414eb39fca29d24bbc97710da2d1256fc4d5100e28ba54ac8d71a49293e1b4835306d62cb459a8b2905e210e4a0d49779ad60f4c17b8977113a3b843f08b9116c2232c71b88d716d23dc459e8b510bc63acc5aa85e313da2b7c03d807900ee015454a805100a634cc3ca90592096297c3a390eb0fce23a45274eb380f601e403b805500a2014c4ed905915563ab652f8cb292ef25dc750cb61172301ec03c807700aa01440298861250525de34e8f71169a1a9c5a88d9f07a60bdc46586cb165225dc2f085f516920c649218353166925de4bb8b2d05ee0f4c34e8f71119635ac97787e110ea2d346cf8d331d42031418e81df16aa2e4483e875c9d430bdc4f68d6b1ee2232c977807900ee01444d28ea1127e25d40a6802119f13a8617b89ed165a2b7c54a80531b3e0f4c4ab91911e5639841a98b3d166a3ab447487471d413ab63a28ea196aa3d245ac49779ad61a747b888cb25de21d403c807700a226946cf83d305ee0da400f831920b6375406285f5029a27b44a089770041122e24590a28ae715e42bb889c8a2f010484585170aea15cc44e49cf85d206ecaf4848100ca472226ec07300de1b4a246c48d0cf244e42b5859f0956273c26e4e959aa62ea2748c3231d1b21bc0fa4e85a9b621f2729cd43184139160158e451ca6218463c8e8518ba37646064e85805621bc5e28e5310c21aec9cf8c791bd2303273fc04d1ecd394e4308e451b9a394c7d287fd13b5394e43088671ca539ae6fd8c209ca700ac63d8c791b123172722c86710de00ac4308c792baa2f1470d82f1069621b45c88e452d920bc47d2954b256e3fa497e4e45805621bc5e2886118f20dac5c595d51c3654ec5c8886d10ce0d2c3f580650b2231d472287fd1f4939166198c7b10ea3174a6d86d505e2060423c8431143621e45fb8c6f0f0e1d0c61096f30b9e39da70dc77517520da463c4e1397be0d745d44dcd8f2a00726dac79f003936c66b589429b570c0c4a8495b92b607926bcc21d04a5353e4778909128223a42448aa49a6b4834af34d058fc635e2680c65b06f904d65fe813521bd337e4598cdf116928b65168b8117aa489c61c4ab395664d4a66fd1871c253346625869d1859327e2eb84bb0a7d0df674b84a10e320df489c4b6ba396309a510c7b707a6450a1c9c7e1113909e63d0944a826b1ba45ff4133877e10f4008412f8caa14fc29e8499193d04463d785dd022204bc039858f207504be0888863072619543d7888b0bba04bc8558737026a06dc5938a21002212646d78dc7098d04be08888630caa1ebc44583930712177408388611e0a3b3c24c8177144204bc09a86310e7e1c540468b1b285d04461c986550f5e222c2ee933d237a04d439f85bb022237ac00841118f5e177432a888b072646f409a874119a2218499e873f0b7604bc09988630712569c42f810702ee4e4c369806f02f640ec0fd91c50e2a138405e801116d65444088827899a301cc2c8903a872717743d786550096288429f84990726327e4308863098d123e2478678965f14cca14457d965e44e2251c4a30af932064fb805915912a062658fb8943f2ffc34b8c0a93e70f4c1dd4945942a20d640b87d8906320743ec47b187c645848d442dd86c20b7420c880f20611c3e3b4891123ea468a338c6d90dbe46ea32fc4d517f11856aba8878871f191c27491190f2e18b42df944c8203386c0804355971a15a45e0838f177a0d545d54441917e23042208e4686ab1e245d7835510fd0e3e38786710ad22f045b78baf175618545da80f3071e2eb43d88bc50cbe234c82247b18f6202a45dc47b1975e0d546ec46158ad22f0430a881f1b6a35c45a592eb17751c3e338856917822dbc5d78bab0e1e2ed43d888dd1772353c4698bc48f6315a45858bc08e1f265c4c08ee50dae1ba46a38bc48ce315a45e08bb70056185630a8bc48cdb017485087b68c2b2ebc4698b0a8bdb1a8c484410790c2041a124c3c907a60efc3db416d917e597498f410782da041c46181d3ace24c7a0b6c4f7020f041c0b68443263e22fc083816d08864cc20b6c1071186597c98f4107820e17b410888251d29041e42f8c6510ca1044601802b188e2eec0b6930521f609241ec8c390d3a20d45c08945020e))) (q (q (ReplayFast.packedGroup 6 0x1eac63e8d13170a4e045ba87f3adde1fcc0084d138be6103444683a91a262b9c60693672a2e2be492c927521922ff447394a49a271a9c2f9840d111a317462b8b0d24ea4324ad493b511ce56ca63ec30906d2003c1a98d1291d7367c17b83d3063a26946b592ef051a0ed405390d3032a1034010889b02de3cac446830911d60da4730835306d6003c068891d127605343348d2518fa344e5e98bc92652569263ec86d16f22fec62d8ae785e2506a475cee511d630ba490c01f06e923ae4368020815700846cf82f707a60c746b5889b02de4bbc7958ee512ee26942fa80ab15ce0a3486983b5032a19bc0a6893f124223aa573c0ab0bea05bc2bd802311de248c475c0d106d62612010cd9f05ee0f4c18e8d6b113605bc0118f2b1dca00842fa80ab15ce23ac0684ae79ad60f4c44d92ef0af6072c4bb89a505ee2474491893b11de0a348698c67076a1094337814c8043367c1e98f2b1dca0084475c36b18c5008617b89ed1ad64bbc01687b91b3e0f4c18e889b02de15ec0118f2b03963b944bb89a50612318c5888c6721ae0da4236828d21a6003c93a83b518be029c3a3874511d623b44a0892312f20084557d22501a10a7e38b91168043108c2128021053d294e6b583d311361a8c977857b12ee269417b8f5f1e0a27b23d8c82919a119fe9968f9e83a725dc6b583d325de226c3518aaf0b25072e0ac802b12ee367c6b583d305ee074c977889b0fc215ec0e5867f0f721f9401687b115ce344c67b83191f76164c0318a531ab231f47858b09244a2c02785c2f7155e30942fa80c51b5b453c4f64c7d8fca15ec0018c7d155e17d46124d5983a6072c329867e95cf0c241b4800f05e21eac6bf8f6d1099194e6b592ef0f72194a557c57b12ee26941e982f71dea3d7c4f647b19ad6074c97781cb0cfe1ee401683d3113600ac772886d24810f6635f931e839735ac0e992ef07a6226c0158ee5039649041ec865390da00b21ecc1cb155e35ac0e992ef0fc2056440c8ae683972abc1ec8d6b07a6074c44d92ef0af605644bb89a51b3e0bdc1b28e6113da344c18c8fbb0f62072c48490d70f72297c3a487c3005a0ec41da840d081e029c4748b1515e2207c3ca8652955f0f646b583d303a6226c977857b0fc200ac4bb89a505ee2abc57c8bff13da356477a8c070fb209746d69673076136b617b89a502b235ac0e992ef07b235644f6931f1b5a230277ac74b0fca3d726d6c7e1081a416ca7c87c3180d356640c881f180e297c60243d99ad60f4c0e9889b0d26056401589a5111a0bdc1ec936717fe17a43378bfd076618dc6ac840d1b5a481c2ea966c87b335ac1e981d311364bbc2bd81590e2e00ac7728977134a367c17b83d924820d947308d1306323eec14a85f5222e24245808f5e87b3074c0ac85f307b22b3e380863722e50f660ac871700563b947f28d6b07a6226c977857b12ee26946cf82f706ca39846898fbb052a445c48485e9160a3d7a0e9c15900563b946b583d307b21f8444e86931f323e8c0e98ef50bd23f245678f0a9f934ea431b883b1b593bb67768b1c83a705640e98fc89fcb31342f48c3e9f9b11ec20f82aa9f9322fc70493309f473e646b583d307b21f8444e8159005622a4772888d1cee490438088d926ce3824998815911523e649d48e769f3b30a434e8c469f330bdc1ec8f9913da236477281591efe3e746688c050e862b343f58c029f3b0f647cc88d902b23e74381931f1ae2298c21d879518053e767bf88be9f330bdc77281591efe00ac9d48f99113f3bdc44f8c709f3350dc772879518c50f661ec8f7f904a3db641380109e173bd42f48bfc9def3c2c6264c93963a2b4c6494ef5989a23645ff4eed91b22be275cc84b109a1dec3bc85d50bba1d3477b8226959f236461f43d9959e056477282f707524ea40b683d919a3230445f843b263d0f660158cd111b22ffc5fe85e914be30146b883d9180533460158c4d187e17a452f8c6b1ae2318c1ecc3d916964baa567cee507a60bdc33f8acf15992b9e0b68ee5134a2f6c2078ef4959f20644d28ae6959b31c446c8c068cff19fc63090f302b119fe0ac802b1dca25dc6cf8d6b1a660f4c43690f304e633446388c4b159e2f64616889d06a6178c8478cf7052a435c2b985f882b326941e982f702b219fc5668c5710322b9e3ec825d1d720ec2566cd9f07a60bdc772815918b23bb45ce836919ee078481e8acd18a62b0c586802b1eca25dc6b58ae7113a1f8c7ae89ed0bc621b46134ae7911a3db233fc1591dda2e746cf8ee518b20da467b81e1207a314c5618b0d00562b347b2888d12ee27144d28d6b07a60bdc3f087eb1b8e2274573815f0d424134484901b1ebe0ecc67c8a5f13da1034b5387cb24361b5c33f4eed911a3b94566957b02b2314c0158d6b07a63bb43f0889d1edb21b462d4eed85e21eac95b8fe9104e59226fcc7ab256d05666b583d31dca00ac5668f650d2e227446b8ad3163a2234abd8977134a0bdc7768c710fc63db42ca8159081a416c6ea8263028a051c6fc4f0b987e3c2c6354f6dad2e230c6b88c6b1182209c6ba8f0b187d3bb66b583d31dca00ac5668f650d2e22743f088d7111a3bb4abd4f65989a235c6224acd805635ac1e9888d1136316c4368acc9ebb269482687c31eb93d7e3378f27039233e2776c8191182269440c8ee52d2e) (ReplayFast.packedGroup 6 0x59c7dd84bd0766003c20682f118fa506c6228db5260212fc056c27710f1000e6b588cb25de0f4c44d857b00420a540128977134a0bdc47789091282255c05692050462000c15885ab000a07241d883b5084a05322d5c0211ad64bbc14a83d3113615ec4bb80252429000e00181e4815b00840128d6b11964bbc1e9889b0af60a544bb88ef1282241404889a505ee0c2438b81bb097a3c1413489ed001e448c206905b1baa072405a866f222e053403e906481230244772888d296a02b46b583d3113616ac2f6886d1dca2234a5a8f6e8bdb1a9c3658b7e8b573b944468091296a0a14056cd6b1dca223404894b525de0f4c44d857b00421f8401281df039625dc17b8b871d063164334876d1d6a3f2c61780ad174a3c1417889ed0b562f6c1bf825b009a43dc63145ab804200946b592ef07a6226c2bd829512ee23bc4a08ee5134a0c241d48f5b016a053488d93b91d4512fe1bf8d78815b0c2411893a481233b9425f8b87015a024228bc78b0e862b7a056cee507a6318c6cf82f722b5024677284bf170e02b4048888d06120ea45d285ab17b60d4428b45ab86fe23aa28bc3d305ee3b9425f8d9f170e0c640658f42897f02b404887171b3e35ac1e9888d0752232c44d84bd097e14467dd8268897f0c241a595a511d6003a134c2f712ee00840128d6b07a6226c977857b1e0a27b414a890d12f21c5c4d28d9f063217d488b82b10cde000c580865304d112f60108d6b11964bbc14a83d3113615ec0128977134a367c17b91af06d2375418c8fbb21ae267c2fa8920815b1e14056933b11963b9425e8ae516da0ac46da8b7c856300846b592ef052a0f4c44d857b004a25dc52985ec815b3b945c384bf1dca00843b68c4d0f0a25dc6cf8d6b07a60bdc1b38c631f7e21243d48795015a307463585730d42010444e85750ade0ac426986ed102216ac4eb851085633b94010876d1b3e0bdc1e98c631ad631344bb83671f7e212405686a1113a1f8c0f18025163a07843ca8c6b209623a44ba89a504d2051c47089f111ca1ea460e80410ae61e1438b90c9208e324c82d82b1048625b44ef85168edb373463147579dca2c74010802512ee26941e982f70d461a843ab83b319f20a2c80f47578d421a8c772802112ee0bdc0a480ad097f5a6c5d240ad963a00945588c630f2a412c6354091812202b47728b871b3e0f4c17b8c630f56456c5d240ad8042009477289771ad60f4c46592ef113615ec14a80ad097a2b945be81d30d46435a25ec78506d633d2056c7e11b9a0074415802c8123175401081df1dca35ac1e983a9015a232c977889b0fc21a4c7f4884b05de206c2df85b90b7a00b4b2a84bd0eba01d425b84bb14e612fc34580912bbe18d225fcd6b11960f4c44686cb270102b62ea802103be3b946cf8d6b07a6223417b830907522e1c25f8c2f019645144f98319174a2f6c1a582f104b6094c42a804d043a1f847e6889d067e490469f80ac897f3b9401082f70baa077c63184bd0df616fc37f884b1f5a227a25ec5d50eae3fa43ae82ef097e1b34b2a80748043072c7728d9f07a6223417b830907523cac18e834b00424a74a6d876d155e12f45c3835101960d9c5ed8c2f174a0bc43d588eb1fd23fac2ea87578ffa371c3669654897b2abc0e58ee505ee0f4c6cf8f2b063a02fc010876d18f22c7444694db253a008c1a58977138a35ac69981bb0eae2e941a78bdb20be4e3461f80110b2a12f461785e113da0e4c6e68795189a49046358ef70dd219e444e87450e8e15bc4f2854c872730fc61785e113da175458e8d6b1a6626141778d25183a2a5c1c98a730d263e9444e8c4d0fc23bd4425881b18e10e4e2ea86fb0b7e49041c94d258baa539c9b085bf0d260e4e1c9884a897b1754327919d272a2b442dd84bd0f5214d23abc88d03963b9401094db253a06ec55783d31b3e3cac1a582f10f56448c4c2801116960b5c12987571099344e01186af0bea36b44844b57902e4222557c1cb1dca0f4c6cf8f2b00421db4631499d826e04ec32b8ad0930b06ec05595e8924319bc88b48eb85e24eac7e68cff00220134877476d911a536c94e834b06120da41b588cb001e54ec5c582f101b32b9c0dd95e9275602ac3d58c66815717547f488531fd6019493640219b3e0bdc1e9831d00463cac4bb89a51ad64bbc44d857b02de02ac47588ef21ae2504491802106d627b43e183b1076a06540538aaf029900864bb8d6b07a6226c977857b1b3e0bdc18e802302de23ac86b80ab03963b944d28c7900422f6c4f684211241008617b8ee507a6367c18e802101b226745c380cb130903660e58ee518f22c744bb8d6b07a6226c977857b1b3e0bdc18e8023004205bc47590d7120a02ac3f08f2b06962694209836120b637548008ba504ca029c6358b570f56238406c876d090a40924cec10f064a072c7728c791ad60f4c44d92ef0af6367c17b831d004605bc4bb88eb1962267486b80ab1e560dd44cfcd6b25de3b944d282f713da007c490c7c320b523ae6cf82f707a60c746b5889b02de4bbc79581cb1dca269414690d3076a065405388eb0d3a08ac0a6893f133e344c63c842108262482689cd9f05ee0f4c18e8d6b113605bc4d292ef051a0ed405390d3032a23ac34e814d127a08ac35385f3081a1f9405580211e56072c4bb888d06120da47308353001e)) (q (ReplayFast.packedGroup 6 0x2cb417893292bd2293c9d58b690baa232c5b28d410ffe0ffc9c8873c84d3132c72c41fb87fe37f2049cb9116c2024c1b4814d83862cc2049cb9116c201dc03c805300f6014402a80931aa64162049c1c31662024c5b090a516ca2d541b4814d1bf62d020a6c7951b122d4443e85dd11962da440f8deb151d024e049885f16c9024e0e18b3101262d440a6805300f6015403c805100ee32cc0fd8269167a0a5414f409380a601ec02a807900a201dc0a68cb303f60aa4134809316790aa61348b3d052a0d9c594829f1a7a2d4214fd0fd0d4e3b04b1c42958f360a541a5834f06ce222c59a8b290cb247745a888cd16d10a563cd809316a223341ca8b6881271e6c049809523b6218c5948b45019604844988d3312ee488c59c90a1169909a61ee836104d2236c4678eb684d348f423241fb80f601e403b805500a2218455e41d3a47e33420e5c8d910d62d920a6c14d038721bc5aa416f9fbe32b20a6c16f029a01ec03c807700aa01440299283102e1fac3ae886d1d963234992884a82df08c4549816f03f60aa441a416f84622a4c5ab4167902e1fb43ec87d7109a212c16285ac829b1e6c5b0816710d62cc41b48dfb0299059e5b2879b16c21e1443f887906de232c46b8166812f025c04a840f08b9059e59e8b690f622d420a6c79d168103661c695e88123286c57340218c7e3ea2002cd9f039602440028e1b18ce008484785968043367c1e982f7039602440028ee518f22ea4633802103c241dc592802512ee35ac69980d9029a242479389ed02ce227434e859682cf3bd486b414d8cd215cc350886d186628fc2fc40d981b20f4c0e580911dca319c6b58c511b9a05340b3889d0d5e165a0b3c7e30fe631d20a6c1cb0122367c7728c79000a2ea463383d305ee386c18c802120ee2c944bb8d6b029a22742cb8025121a294448281e120ca03144f68c831561053601080251b3e072c772809118f200145d4907712ee24146338c511b9a0364184888d274a1c5c1e982f71c360c640f08b25222e419406289ed1562344c3a28c7518de1fac4ed40d99dca0c2444681cb012231e400293a50e2e367c1e982f71c360c640108ba903c241dc592802512ee35ac94e8c0d25de226c2bd816f11de435c50c81d3053e1acc3a486f6800b072c772809118f20c24118814d000a036494e95d504d100160a6823103963b940488c79004200944bb89a51ad60f4c44682f718ba536c54a92ef11360a542bd88ef12820e4c2d580050392540206cc1cb01220bc47728c790612059c1a5836b2a7603645c54167839602446cf83d305ee0c6463381671716032c2cb41678396024463387ab0042077c17883970bda4ca20a6c1cb01223b944d28d9f07a6223417b814d253a536c1788167063239a40b18b8b03860eca0b3c1cb01223b940a6929d05e22234a6d8c79134a0c241a5836b2a762e2c573840d275637544c281451b6a31420a6c1cb01223b9463c89a51b3e35ac1e982f70612226c8b181671f7631741d9836b2baa54ec2068ae7171502460e58ee51ad6024494e814d0462194c4a182b0829b05346b583d31dca072c048929d1136367c18492b91fde481425e85108ca705346b583d31dca072c048929d113626946cf82f7075208c415881671f760ecc1b28bfb10da563a158cd6b1dca072c048929d25de0f4c44d857b00420a540128977134a0bdc4778941072610942098af9056216ac0028684872700844d2905b039216aa0a6cd6b1dca072c048929d25de0f4c44d857b00420a540128977134a0bdc58e8c090826416c6ea81c902ce2434477890514a228640a689ed20ca16ac1188ece829b0a543e187e6812300840ef81cb1dca22340488003029a536c0dd8393174a0bc41cb91230ca6318a337c64f0c86548a329c7ab0bdb26145a5825287270f4c4bb8ee5004202440018d9f05ee0e4c1a58319134a0e045ed8f5b02c6108482d825d014e17b46388c630fd64b7c3ec45ed83c2078c58e8d6b0bda22746898f428bdb2c743f187c31e8639e44f644cd85d200421c9cee5039600840488003111a0534a6d823118c606ec4bb89a51b3e35ac69983d305ee0e4c5ed8f5b069e0c6405f8163014e2674074902b132e260426685dd0cae1ea46928dfd139e0042266c231133a03a458e8025183a2b440a0864f0c8630bc61f85e1099a2a5c55843939dca072c0108091000622340a694db0462318c0f081e303762c740128977138a26946b583d305ee4e342f68c3f07261db43ca8c4d18d63bdc2f486e90ca6412c88f859521921d5c6ea889d0cf215bc80d439387a635ac0488ee50006053444681cb29b608c40108c6303764e342f6802512ee0bdc32985d5130a0e4c177864f251d194e0dd85f5a71a00422f6cccd15a21ea46928010829b3b940018b1d012200840128977134a35ac1e992ef11360a542bd814d0bda416c0e485ab0462435c3e1829f804200946b592ef07a6226c2bd829512ee24140e58ee5111a0bdc18481d313da4e94832829e8bdb00840128d6b25de0f4c44d857b052a25dc0488003029a23bc4d089231dca043c2268d9f05ee108400f8f0506ea0c644f685f52a15053677289a51b3e0f4c44682f706120ea40af86ad02ce3eec62c83b3069606ec206968680070244226802103be3b944d28d9f1ad60f4c17b83091196226c00186ad0d46) (ReplayFast.packedGroup 6 0x2bf43c381cb0022055c342887a856307c458281cb02061a8469f82b11aa62ba493b8af90022234c329887a8d5b0e146ab46a1839607c45828647191213943508ae9070a4ed49d588bc8d43072c0f88b051aa60d2c1b7903f27562be2342c8d315f24eac174941a8ca71e143c4955d15d10ac60f88b05020634fc0abc1f1160a040c00882b1243e055ca3182c728350ac69d58b4b15f2026c15841cb95ca072c57483731aa5072e57281cb15da1b2c46588d111a62c845868af90072522c57e442b86e60d74215452983962bb2215cae5243e2bc20f8cb1110c210ac58485e922e22c7458881f10fd62c643a1886f0d0a2bb2115c86f15d907c68538b210a522c443c48ae90f0e2bf43298b2508562c2411581f110da2c02342c42b1612429c5908653164a17a401a8037140a28244f68005146a0bd457a877315e2201476f41f18c2601ac34e8a051a6635ac74b84a10eba07c45768e371c7e2be457292b728321172329c42b161217a401980370dd218945028d331ad6199458e8b1110de21b45768b010ca6232c34e887d24460c5444d45298a522c74332c861162116ae00188cd0d2e3e3c44d86790cf60a5c2b7816521ad14a62158b090bd221e484f874316322c4429485ab0ca7219c59045ab90ea232c77690f3164914a6586886711ae2c82215c02b164a365c58e842b161a234443c8d97163a10ac586802b164a234401b80330dbe188c5888035141228d46c98b192dde08ac3c3878915fa2ba44378aed10fa1b2c1a98ae515e2147eaae8010885710ac278d0a7164110ae6cb8b1d00562c943098035006e232c6a28afd097a2c0443c806b10fa1e245048ae9162228d46c98b190fd633fc437842a897b21b4588442b95f20ac61b28aec84572c4411587a7163908ae0e58aed0f0a21fc1b48b110f562ba20e5c86f1621070e3ce8dea82173fe45dc409785ee403204ac7b3256d024e87580f5190101ee03d8a2d0e6901ee3db807b150a2a0c74d8ee51ed10156049805507321e8c40b90db1d960bc428f88528127015443288610f46205c76582f11e32024673e85af10a501ee64e852d116501de77083d314ee261c11540558f463b2c42f805510c62b84432856910c21dd43d184cb00ee199403d91a503fa02443be80932102244a049c093012a2dd45fe8bfb17fe4d9c74e409587ba4bb44c88d9f196d024e5e78b71179a2f4406586e9119102463db8e311e6202446058bdd171230c44998c408123000c77289912dca2d0c8af8bc9154e55ac5b8407b89e214a4008407789962b8402a85290f46205c3bd81fd042e52bca13885f10c621843ba80771806218c2b4807b13222814976852d20a901ee43185691ad63b9494687b70efa346203cccdf2142356a03bd56311f101563d18829286d014e0838051917e209408540039d4201ec03c807700aa014402992830562194c0498b2d0562024417880950f56000c5b4809716b2086c40f857310a5025e0498b2d0562024404a8b690a2212f45a04091967a2364048409596a2219c0e18b6480070ac45aa800308562d42001d0f5168a1a147b885e316d20ac45aa85ab00062cd404a8093165a01ec03c807700aa0144029821116720bf43508b3d039623645988b650796258c04b85a920b23ab44dd46a181262cb417888671a5e2d9459891f1165206ec1cb95eb0d7e02ac008468585622d54329c8cb012117b62ed93fc8b5b17547f587368b571e1404a887e8ae7175400845238d92467a288c7b30bba3cd499890488423084479b9330807300e467f44658ffe350222ec3970a450d8604480748007025443e836100062cf44698d7d16d10d865a8800306c22cf2001c00316a20ac4468809916d110ae46b809190ce2d92001c09510fe01dc03c805300f6014402a8093165a10ac04884651e9241643d6837f08ba2d941788dc119fe000c155446581262cb41bf8b41009a12f45ac821d1db102462158093165a11945a084bd16b21e6404844bd812a350a232c1bb06fe195c3d680491eee2cac64f80750306061468b80110ba22c9c76341c3812a3622001c42b03862cc40498b2d081a10c421c93ab16722da400188cb1506497c3d582f11fd21fac5ae445d8856024c596878716821fe467f442b80a6015403b807900f6014494143938b764eaa1b0c8dd0563025443e42958dfe4c3a0a6c21d1a55025604a8b3d06ca053204cce05087259c44608e472639025604a90a516c902560e18b3106a62cd41b58b29052a2d441a588d705622da404a86df07262d245a292450d4e2ce41e98360812b0a545a881c316620d4c59a88d705622da404a80990e420a545a888d706a62cd41b58b29089a0d2c0498b2d00f601e403b805500a2014c5148a27144a116c0018d2d167222dc459927b248a10ac82c8b49136a24b443c876522150e4e36b86df227d0d8646b80950132454c44d42b181262cb41788095013222a4702912f1ee21b5c1e4869722aa226a14ac34b01262cb414a8b3506a60d7c1ac8b3116522cf40dd82f12652036420683c922260ff41f585db16ca0ac45b488cb069e1cf436b93c32472112a1a7c6930b224e5a158c5db0d7e4c7c008873d0b224e2a14ac29516520dac0a642a98f56370214ac2950696070c5988365167a024c596829f85e24ca49d58ed713090a561a581c316620d9459e81bb0126)))) (q (q (q (ReplayFast.packedGroup 6 0x8b40ee82cf1c8e536ca8a41f5895e15fc29b41eb81b601cc06f8e8d03d607640eb82e1066e21ac0f8815701be07d46508e4685c307ac43581f10c8e055c06f887519320934019d385006507d638896170855036e19781f10c8e18c4195832f03e20cdc06d82e110e2191c06f838d0e222c9c2d885bf024a14d419184bd10de07d225ec38d06460a84a01432b865e0cac0f8432f83e20b84435815701be13a419742e1871a12f4723843b09e206d403a82e108f513c6723843b071a11f20facf0903e912f6323851481b707c432380db097a13c428ac62d09ca00ca278c1b500ea0e3472382e102f912f60ab878510d621d4221d4db10f5048e091832281b707c4323838d08861394292814101b6004403a82e10905110e43581f10c8e0e3443a844329b618b435f8e4688871e140ab887a865f21d4a6d832e885721d4126d4db04990cde43588750056536c19b413b81aa591409d433783e237cc0ab80df065f21bc1264123824618c2195c6470c5907c6435815703e221f2120c02b071a0fac6b284351fbe11ec177815b002e035474841f1848207c2158c2b1174d09061c6886f048253b2158c8d717390a3e42d86df1b6e0cbc30f41f183e2055c43588751d0908ae01891471e3e28420f8c28f03e208ac2eb93610b22195c0dd873f0562212c58d87148563055c766422b8cae444c438828f0376037c1c685dd1bfa08ac369886f01b60ac2147c28f29cd0ac6191813b25d252341e2428f871a1bec0088657037617744e78dfc8487195c0dd940c83e3195c0f8415782ae0d7432e424183760f64a73422b8cae06ec6fe9395139e11f40fd931f25f21c520fdc5dd272a273c72041f183760e340fd41cb95920cac927415781be21bc5cf403583764fda018c4bd006100ce704801080632c440198665163a00c457286cb045500ce3328b1d00662c9446584f0806300d45748033164a199458e8031162a055c46588d111a62c845868af905e257ac6a087ff0bd9055e01a8ae90cca2c7443e8b1100622c543328b1d0a42145203ec4e90c7e14f201ac665163a2c4401a8033164a219c6c38b2080d748fca0840358cca2c741b4822a8067199458e803515d200cc578835d00f900ce0198b0500622c540358033160a00d4574815715da072c3328b1d08560dbc21c8af8839700d457486651bf62c720abc03515d2199458e836900fb00cc5828031162a37ec035d21d15f900d60198b0500622c5440f8b11265a391c45f40339602199458e807d15e214a4309806b141a26640188b15006a00cc19b840d1ae101f603e81571afa2c320abc665163a00c458a8dd923ba2be203ec6131602199458e806b08b628a45028d3300562c240188b1500fa2c3434a8e9726ca2be41b7836511ba2ba45768879266e50a43c285070a662bf203fd31f243501f60188b1500fa1b0c588407d8cca2c74574836f04e62be201bc8c1117e53e472340319622218458e81f1160a00d401b8157164a110c57286b3089a0ac458c87430d421b24578803115d20e5c178807d132a28d43b9876f100a1e143c392b710a6162c57e8b110ff2174c28d82aa80fb2bc40f88b05006a00cc8af833515da0bf40e58af4806301fc01a803100fa00cc3c494f3147225bc4cc824304820a3c16f897b13620cdc19a82fd08591b261c08439207d1a860f88b050d422ba41ae836915e24b9c57646a183e22c14350852915e11a8608186a11c091ace2218ae5163a055c59281f1160a2be4359834b06b20d941b78af115da2ba4081921f22da2a747238cda8d672be458e86b31bb22c32359caf908862b9458e81f1160a055c5928035006600dc380946704222bc457a840f11e61d144ca8b21146a1db2221cb1d02ae2c9435986c915f2376458681f1160a2c740ab8b251b1a2c740ab8b2503e22c1420687b115e2110c408ce470fe7336c00847b1963a1b2457c810f064a1ec458688dd16151ec60198b1d02ae2c943598035066e265451a86c903e22c1401b870104221d14590876d917e16a44028b190e861dca3a2cb1d1dba2be2364c1f1160a055c59286c90e8a1d5eb388e468e8b055c4618b248d9307c45828157164a4e1428d42b190320ac2359c10f06be0dac1b8837315e22bb457c8ae904e6377a350d0bf1c8d0ac698b851b1181072e1f591d32962391a0abc15715e2072c572835f1aaa2c34350835f162200d401980370d661e1c57e86c91632364c51c899905611b2645487eb10ce21bc67f8aed253e1b2a359cb1110ce33d459041cb82ae2bc40e58b0d1aaa14a61a985288d43354c57442b19e0e08aa0e5c15715e200d4019803703960ac43c2878915d22c4428a86a1066e265474d8a35150a364c58c87eb10ce212cac48b208d43103420b932915f11456578835304550ac601a8033056226549b98af50a2a0d2c1a9835906ba2bb457c8ae907d6354228ac033006a33d47838b2110d62bb2158c035006200dc47b8a351b261dc458c8b11100a1fac428884b05b61eac574835d0485072e0ab85c30bb6177457e878703962bc401a8033132a4dcc57a82b111962c84435934506a6457a158c88110f62be41a9835d03764f845768ddd15d1072e3c38031006e277428a415782ae07c458281cb0d0a0ac458646858dfe4b22158c2b115fa194e3c38f1682af0ac457e878702ae3c5c58641578562) (ReplayFast.packedGroup 6 0x286201fc5e30be6250400d900904fa4c2454184f9007e03fa4a0d2d7276e4ad453689408c8b439c2b488610d4e19144da8a831ad63cfc9388c02936b439c2f9897321423b8c4308775119a1b6c32292712c4925ce2b490e70eea23342f987b715ba2a0c4b989b50db63b8c8018176936b19143ba927115c525ce87385690eea3ad453b89fb0be62b745418a27140a0c243da88cd0d4e010c56c83bd2d2634045e7494b86121dd487386a700864b1c79f8f412b8e29c450b8b7a906b17cc96c8ee29063153c4ba47a7950a26d4544477d8ed2451c299421f82ee49d410f4403942a3b2c9a187de8363100c0d8476780aa087a30bcda1154d100e278894a804300840bb4221859a0882058c1d7045101463cd83948087218c021805300a222a43d38f5680a31dd436b80508087218c36b8043235a3d5c02980b121421edc432834d80aa017217ec9730a650ac606280cd1329010e36b877d08062a447ab80430efa100c36b8a911eae1dd41838053111a0ea4209834d0a5a0ac417e88051d12185c541434d8dae2a447ab805310ca017493a876685630c1c36b877d08062a443ba8f57056214b4432810b069a1d9c1d48053234a1c240fe90bb168620d44c887e1268d1fce29289e48efb1df43dc805310c61e9e4308e248efb1b5c0288f568a4f336c85a420f8bda083a201cc57187a1b7c36c877500563b8a158c6d7056201443be8f5685631b5c1588f570f36100a158c02b0f4e2d3a029c88d0dae0ac429380532985149e15885270eea233487345cd91864dc445f45278dae230c36b843b0fe50ac644686d713be55eca6d88d71a8e0ac2048c2f10f3e02443bc42b18dae38149c1802b05620d4c5dc886f169d0ac636b8e0910fe0044b53878504ee1e2470382f1056112e606e83970a4d12c609c8175017908be11796111061091e273824682d301241c284b900ea398c25892ff042a32bc0b444b98972173429f4af9964e1c3257ac3851eed2bc64378c4695db31345ff88d31afa31422efc7b30bbd2ba63ce881f038650ba2b9c57310a105be1c18dbb086205bca2249b593f6116c4da41f3952607ca0f1c1e308552b9e21f88c10b7e5982572d4390fad2b7e046870c957b36ccb474a999c2249bc21a96970b6e16ec54c4ab18a522584106499f89aa24ba489c26304be244a100c201133d2abe03189cc954f14948414a9d988e3bbc5ea4a7fac8a04e2532cd31247e3722529d6271789062606e818894a33fac0084a4fa79e21e250dcc71177e0d4c5ec4a19805a225a2c1c1030b0635d2508d5a510f9283619b88b693eb04a44a849e58fca1f8c21549df98b230fc9e986d9005631324eecfc7174a5a2c5ed49d7ac8a18ba4daca2b06f926c62d98f8c84572334514822a933f153c2944997976a17a45db48eb869a0a4474d88ea932b14dc215498f946228d46b58a87136e1da44bdc525085525de7ce81f492db216442d82f5176a2edc5d88b8d2d461ba43c58f1492833ef42244933a7c211ea001c003192524b600190d69257000c7ff40318062000c6a740a18062000c05049218006341248dc0310006482a387c03100061c3a04ec0310006027248ac03100063c92489c0030062468215bc00300620ada02bc0310006015a395c03100061caa488c03100064e82486c0031b45242e00180311fed2426001803114fd241e00180311561241601880031a3518ee01880030c7523e60188003125523ce018800316c523c6018800314c90e8e0018031074523be018800325c1164e00185928a57000c29546f78062000c37b48ed8062403a475c03100063252289c0310006144a474c03128f11ad600186b491cb000c018891a91c300c400192509193000c01889f4883b000c018841c917b00c4001901a8523000c0188290913f00c400191f481df00c400180ee9103000c018931a90eb000c9e648498062000c71548298062000c80547b18062000c8b5420b8006082a3b7c03121811db601890648e8b000c83c4711800600c487846c9800600c46c546b38062000c86446a18062000c73c4671800600c480f4665806244aa32ec03100064332315c031216117b601888ec801300c400445d7806223922c8c003006240da2bfc031000640e22a7c03111d114de01888e08a6700c40018c908a5300c400189148a4b000c01889108a2b00c400188f089e300c4001890a810700c40018082897b000c47744af80062432031c00300c511a600189088887000c658442b8006241219bc03120210cbe00190468657000c0188906864300c40018e28860f30043388bfc85c352bc8fc8110849b13541f441fb8f16016a0fac00300622eec5ea8411158e300c5cf898f18c907c6018830683d7414c5cf417d8a9e220a0abc6572a3504ee0848344825356bc5f941258f6614d206dc38d03e2036c091c1bb0c8e07ec6fe40db81b6444c0f8886b066e191c0ab80df071a21d443783211be6048c9e78141024a11a4008887b28be536a091c6470bb237cc9e781250022048c17481290c6218bc2928f330e21049643a93110885048e43a80110d7e093206dc33710d607c4323815701be0e3406d84e909ca21bc091862f0e220044174817c824721d431580111c12093206dc38d03d60c8c06d81f110e221ac323815701be21d4091862d0c6204940fa813b10de4c243c2879d08fa)) (q (ReplayFast.packedGroup 6 0x488c77190a123161eda097c861173e15a45c083670196008460b80410be6223401f81070eea1c5c53b8a85128604d4226812f08222f540b78ee321b23e747908e21244a027c74e8a1914421f8469983c9001a30e470b8fbd0366357c4a384270a4a1654008416f90c22e7c2b48b8106ce032c2f9817721421edc3cd92f50fc2251401641358be600fc083856914ee250c4d38861158e1dd46018dd7251a338477186af005a42843dc87b72b1e0bdc869892c825f15a406588610be60e0c0978f9d02ee42843db8add25ea24c43f0802d023a20ac07493ab068504be2b485f31dc2226c3db83c9214205ba088c81708050086430803f0caa041c3ba85f3043e1edc17087af111615a456e83d3140a04bc088838715d600840fb8ee3026a43b41ce8b7a83ef1d9c0bb40218be600fc097802103ee3b8a097c7af0bba0b847bc933f04f2012c37f812f212d0e7617b851306c6009c8dc8aba843f00fc2f9821f0caa0b842ee82791ea6195417087af11160e7485081070e290e762ee8f531fd64ddc59342798f5e177413c933f1c4616ec7c8421f8be64284771803f0caa0b842ee87af052a07dc50e804b237a04be09780110b1e36ba0fbc03f020e07dc2b482e110ca1dd4601869d0be64a341ee8a77130e32da0fbc6550f5e222c7c18383022101561c1843102de0d0c1a083ed07de32b41e382cd1da500fe432803e80a3236c4b5403f90c200fa021c9c1232900fe2b4804300a2087c01f802b1dc6178c87386a7073a07dc02a44419e6e20420fbc1f71e610e760158ee3294e4ab454888190dae391c220803711820b3caf987e10fbe22742a0918480ab00fc0158ee30bc6439c353895314ee07dc3db83d3113a1f840168819006d010e4308c3900860e74430821f00a200fc0158ee30bc6439c2b4805518be49a450284111806056452f87b71e1a318202acc1723f2300a021c861187215a487388db008600fc0158ee30bc61a9c79f83dd106a2bec53b8a7114f63b0c4fd845b138228ac0d291e10cf219ec99b90512a5a167c27c85c92d9a27c449d8054892b2abc255439d8ad200fc0158ee321c2439c81989f700b2087c4308a9d1871087e10f805180a200fa10fc03f073a087c9b290e70d4e125421f87b710ca21842b495f305ee15bc53b854c8adf261c6634495807e0e74273421f892a196c1ce8043007e439c35385f3043e2184b358a051ad6153210fc03f043e3d343db454d913a1f840168a9110322b920f8c8bd03e113e661c91391b06401499b44e7953e230a24ac03f043e1edc430839d064a00ac7718569092a1ebc445834b23e22ab224ac03f0f6e05645028861008617ccb35439d873a218401f802b1dc6178c87386a70ad24d3486894a713ee254417b821f0f6d11aeb2f8e46873b00fc1c486490206413c81f83450e162d2a10fcae729a901ee3538a8515062a244fd8a2b1ae601ea0b2c5e314ee29c453d89fb138228ac2fd867b1d62450405380ce807f00fc8738775119a17cc35388610ad205943db90a11dc61b6c10f8c030db6178c46686a70be64a341ee8a711d9234b44e091470ed219e433d85a30a6624f402a92d8869b1b6c69689c1116e451c978867b032a015a10fc5f30f6e428477185e3064a11340b783c9244a3b245388d2d138222dc8a386790cf606542d1805682cb15a401f90e70eea233435385f315ba3ad45418a7102ca27042b482f710c221943ba805d1f822544570821f294e3b8c3dc86db0cf219ec4249147092a052497887470a522b1c2a7416590c221942f985e300ba087c77140699762032c5bb403f90c200fa02ac0a702c6052a01fc03f069a3b8c02a8bd521ce1dd436d85e3119a1a9c0348a831ad6271497b8a19113619e433d856f0f72059414b839c80d3439c3ba86db0bc6233435388b3100a11ac4fb89fb138229dc33c92f700d22862235d0e70d4e1dd446686db116653243dc8fc3228e178c60b8c5f152e4bc42fc8533094a278c4f7854d0cf24acc4e187e714f60a5c44d4055a1ce1dd41a68ee30db6178c01f88cd0d4e1d7c432846b14ee29c469689c10cf2150402a802d17aa3f0c56c8e27116e451c42485a30f8e14a44a98dd1121501563cd8055102e3b2c8d287d70fde40846f5822719da303a235c79b119a4bdc50c87e100aa205c8d2884b0dba167411381db0fb50d3643290e70eea2334273834d08d5139e2f9866c869b17cc8738775119a42843db834d02ed0e76563892c86b7116c516424b8196028203dc71d035a028201fc86121ce00fc03d85f302ee3b8c2f18775119a1a9c1258bd5173e2e041ad886500ba10445dd87b7019638e48a189f707920a3e69689c123ad092e3ba85f302ee22348fc886512ed01ee3d0824b0086218403d87a1007e439c3ba88cd0be61a9c43291f900ba1edc8508ee31c060e74765802d14324c4c53b8a7113f6116c6969693236a22cc147803c873b132c27384e3073a1f8401691e5234a205c11381db25a50e764668e57262501ee430803f21ce1dd444686a710ca07d201fc7b50ad2191401f807b1296196c02492b1048e004201fc03f00f7191487387750be625cc8508ee30db615a418488610f6a233444686a705e247e49bc880511662a1422d807a807f191487387750be625cc8508ee30db615a418488610f6a2334353894b0cb60e74024803f2a42) (ReplayFast.packedGroup 6 0x11f2170c4e90f3a3a3c95381050c61006600c906e859b0ba441e8f9e84f310ec008846700ca4e2a124ccff2652198a116c2f52195089e0b4851e8443476466941f78a8a1a6c33c41a1872e3f9a093c3770bb617549d5921282232014454885f220204440d08127037607dc0d983ff043e58641a58220824f049c40288a9045a089c95b422d90be44041168867279d08b642f910111523c5c37041a1824e217c880880511520ff46a083f10eaa1624367906d10a21b8417892b8822322a40d0822d1a820444453422d90be440445487ff114e0ff41f8875520da4ae437081bb03ee467a0d0c85f2202201445482f1072e53d46a087ff10a2176c37088d10341089e3d59688844337ec90c421f8bba4dfc6fe41f7900a07dc7a2872f2ded07de42f9101100a087c3ff85db26fa4d6442887850eaa0bc40fb421f8cae217c8808d41287e1fe419d886b0eaa06cc0fbce352c3106ce17895ea83431c5c40288a9114e0ff41f8906d00ba3b5c95b4177942627144fd8a271fa9049e45481118ff25a22083c1ab1d85023e35587e325ed01e68a380568033218c00c40698342106c4df403f87ba233c53b8a85251a226401f86a313c9015620b872a807f1da4762852480333ec401f81070eea01e446788610032300a010c5ff0622227200cc861007e008400c88651e31006601f80190cb2008443288610be6041c3ba811103ee01544428569011e00b461c8127142629dc542889d07920f4c3db90a11dc601a4374919502ee050c0d941f78ad200fc32c808f10c201e401085f3020e1dd438b869d0d621abc4498ee321421edc56e82f71262281410f8c39158e305c6308b9f170258140658041228a4b741b384a5023a260c07689a312a21d2c1d140558ad200fc00c86590222023c430802d0be6015477190a103ed087e2f08e16824f27ec0938c3880ab15a401f80190cb204440478861005a19a402a81f798721edc1e9889d14ee27ec093ce3f170100660478861007e008444685f310ca049c77181f7294e00645dd41f7824e3b8c34e8111007e041c3ba8861011e00b43cd856923b650ec61c86e906b6284c53b8a85232a22740a183c907a605dc3db81b387820f1467182210ef505de01f81070eea1de48ef877f100a076c45d840d0491049e01f81070eea00844308111011e00b42f9817721421e6c3db856928762b74502812702df1de4410824e824f0f4c2658139024e1b5c89c8c38824f1a4434481430d26227453889a31eb62f52088c08f007e17cc320811102ee1be40b7862d0f3613bc56b888a822315a4771803f00422194320808f10c22234093816f03661e6c44591db28760d2c0fb85e3022107de01088610d3a178c42c8c17173e2e0402080cb23e2027c69b87b7033e0f240faccdd002104465c08411022106ce1cc87a31115049e4328f19294e3b8c43285f300330064093841105ee01543db41278bc62e04088c951019627dc7104069824e1ba48cd8a05141234cc51a922300d204d408887771779044626a8110826b2efc0658b8482233a2c52f878b12da2e3a047c86110ca04d401f81070eea01e44678021111a17cc08881b31806006632c817715a20e6c04781bb027e07dc0fa80191c8106ce2b4803f020e1dd40108135111a04442f981771dc6317c38b8c1717022e7c065804106ce38848f889f714021edc02c8939114a047461c8e1701d218c43178b5b0dfe4b7c907801082230444010803f020e1dd42f988170f3646943bc85691116132c38486590c8204e467490bb21423b8c34e8c390dd20fa40658b80827306f44c9411183660e0c09a8021007e17cc40b879b234a4a1c3bc822102224e4c6744111902e1e6c1c191a504421f647ec81b90fe242847d28111111204e20d9c03f020e1dd4b17807882731be439d413590ca00fc083877500f2233c0108f19180504be559924e80f32194010888d0be600fc08388610ad204bc32c813515a204e40fa81b30f36222c1a5838900f23ae43bd8779043e1f840fe82d3059a13cc124849d11321f7c53b91c51d364d441df8e0f0d820cc45ea4079807e041c09c812f0cb206cc3cd888b071217cc0108861026a2b440fa85690eea201440b8079005a2a0c6b58add26a61edc8508ee2843f1dec3bc8227003613ca0d9c5f3007e0084430812f026a2b4409c81f50cb22234083877502ee3b8c34e81b30712087c11692df011a175413c8fd9036e05040c2874084f31f649b78850845b1c5400881f7036e20747ec94f92a3e1f6210fd3d1264e28620fbc1410e761cfc26e8185221d07d60fa839b037617d4aca41f58cb206ec1cd813f011e1754aca93950e8216dc2dd84c9030a127c9298cae827300fc010813515a204bc43085f3020e1dd409c81771dc607d408181b30736023c00c81dd8022175437f8f38803306ec08182e92bd21204a488183045a0b3c0ee80192c8907d62f9813902ee3b8c01f812f004204d4568865910c2041c3ba862f0dfe383470081b38d3a22340fa4139807e04bc010813515a219642b485f3111a1e6c698923f23b6222c9528a6300221dec1a5803b1bd61b74317872d0fc204e405f8d9525ea1eda0b7c6ff1dcd04d601f94af025f15a443080210be600fc09781f71dc6178c34e8b81019617ec4fd8a7711363c64a84412f8ad221842f98b81173e032c09789fb130e))) (q (q (ReplayFast.packedGroup 6 0x3b143be431f8046009418f40d181a20c72324c5490a8a265222bc4432599078e20c8e4b0e3a427422b852503c608fa322c1030c6a513c85783488c6742d4081870b0c65190617d854e8b470bc43cf8fea8b1f4aa432640d9988e036483a456f8cca1c8a1c1c7d70b3a213a019c7570065036677180d9070515a646896ec88cb05e400b4383989a3d942b7419d8332067484940d9870615a406c4383989e0e0c06c442d8bba18fc7a940d9885a2f4406c8ee315da2afa216c42d176e3b8c626858f01b211922c7c0d917fe3b8c62688d90b4510b67718c4d01b22ffc21688d920f6313a216c0d9085a2ffa2aac5dd15d111965018bfe84670f7439582f504650e0e06c8bff1dc631341b28382835f0e0469a40d9835e03641648465189d0b2641d883d0ffe32946a086d1037211fc39e82d7059111960d78ee3189a163c4658f7f18a103660d780d9176e3b8c6268555182633fc5cd836920f6313c23287891892207c6c38c5088cb3b8c62680d9176e15546098cff08c9155662381af1dc631342aa87871892207c4338c51189e232c2b745558aaa41d2154c2f1055118c62ee87a9109518ae1ad87d6835f41ec6278555035e311a2aac5691dc621fc62641af81b22edc83d8c4f0aaa177460981af1dc631343c3878d18922e6c9948b7d0d96232c33f8c508aab41ec6278569035e3b8c626855510fa232c43f8c510f0a0b344294555a0f6313c2b481af1dc6313442588510f0a0ba47cf8cf518a1119671a8b9a86c34dfc453965519490d6e13d8275002215549c38360835f3b8c62680d9176e0d6c0d7835306d20dac6278bd117362df49d582f10baa214423281b286b73b8c6268cd118a20d6c6c38c4e86b73b8c626835b1d9a4df2302c433002103667718c4d0b4618144658c5101b2074c62440d99dc631342d18605119631447bf8ee3189a168c2b480d905e2354c5cd40d981b23b8c62685a30ad221fa302c58f0b451726178838b08f503663c28ee3189a214c2c58f6b2226304c06c878d009a04b45cd45a390d6313a2c7cee3189a15be43e856995e206ba14fcf7529d106be7718c4d176e0d941b4835306d62e6c5be81af053e2f445ff85690973194425c82278ca21ecc113456997a215a42908c488ad33b8c6268c131eca35122a6c2bf156113a62069328835f3b8c626836b16fa0d4c5e8836917360d945ff84e9020642fc0d7851f9c824b220d7cee3189a3d9443c8785035e31243c385cf182513a67718c4d06a62f441b48b9b06ca2ffc61a829f188a3d942748c4924f62fa40028a8310f21e149f48db92dba314214fcee3189a0dac5be835317a20da45cd836517fe0d2c28f8ee3053e313228fc1bb1dc63134465948726da3142274ce03186a30947718c4d06a62f441b48b9b06ca2ffc4468c451eca316c2748c4b0e8613c453b8a8511365bb41e48c5105e244ba274cee31eca31146268c3506ca2ffc28f845b09e221e462387630c3613a45558f568a3f1ee47718c4d06a60d9453b8a8511360c541858e9313ee254443c87611ee629d462844f193f6254c1868e9289d31f843f58c4b0e86225c9998a77061a27ecafe442d9dc637a4626438390d62eda116c86d186610b41c18e7704590e0e7228797223213a43bf82d51c5a5b6c31a422d8cd21dd463c8b8b156a2f145ef8c4310ce31ec286822d07062642116cbdf1716310c079877518f22ad45e28f3d045a13c2286ca05070734cc6cf8e3f07060eea278cbdf17161dd463c80f3203249fc0ce8d8911dd10b6433879710da30cc5e28a3f0eea31e45c58ab5019631442868c7b24964824911917513ee280402c8939085a13a4698824e885b2f146198b8b01961dd463c8ab517be310c79e8ccb01e649f4373822d085a13c44d9450d932234cc911915089f30e5c069813689e71d2c2eb44ef985e37a45fd44dda47e4f72264d23f25d512f621b847e892b07a43cc935e890f205c42744038fc2371c97b8f8f0dfa03740da869320ba2f421fec7871d79024640f809087d319ec33c80a70a921514483439d90de34a2193ca2914ee2a1478f8719112e226c315857510e90a4e6b589c5064d081e6e3919282bb2b4c5e083d3113a29dc5388953134617bc2f883b320b6051c1328914819f0e640678c71153231acb4b882f18c61fac3eb85b70b99033e0158c4d073210d45f9843902525a5c2068ad3270a30fc4ef85e9073a033c4348c771d0605742c883d328a905760158c4d0bd210d421c812912a5033e0158c4d187e17a41cc843913be10d45f9812917b65a5c2ca840d18b22b4c6178cef13da21744bf89531e5a5adc50289c30b22121c30f860503ee1a6419080f5019e247449185250a6e12f410382931231033e1cc843917b630fc0158c4d0bd2277c21a812917e627b4502861f01ea31644bf89c30d3234ec0ae840d15a633bc4a985911cbe22a422683e9019e2a341e988de87d333bc6178c4d187e17a44ef8c5915a627b44bf89531cbe281469d89c30b22187c0ae81f70d3203d425e83cf019d0e76631874318d62af43ca8eda8737254c2c84399aaee41ca1c4cc2f0bc6297a1c3c899113a4a740159240800f44242864001800e000424a4297912e226c4db82970af224b21c1c89310f904b62ea85db2c3a444c6ee81b9169604b21adc7f9188d0b8631f82e0862306ec1bd83eb0862) (ReplayFast.packedGroup 6 0x198600c957a8c9b0064a5a46098032538222bc019273d114600c9168803f006400f43df80322e921e6c01918110f1600c8660874b006463843a180320e82167c01907490a5e00c8bda84d700644394221803230720f8c019187d06a600c866282cb0064333411580322e1a083c01918d501ee12a83970099018685f84371aba0172028d2df003200dca6d844d18b231dc617807b00c2385436d80d90dae1a9c0288a7714e227ec4c389a3020e4aac08a815180324f1208ac01918ee2fcc1e680371c2a104c62c86db01b21b5c2268bc1274a54d468786c902862e1ca2d86911a961ab493a8105277a39d2083c151020e4b94583827d192e05541e2806512b9041e6698115074e19b408341518442476408a86910ab20fcc083411582aa07c407241079aee47f400840518032316401b8e150db6036463b8c2f0d4e01449f88b0f18c5018600c8c2f0d4e00dc70a844d0f724d249f8815113f2392c45988b7228e40245ed8805081a045404181a90a6625e452c8815020e018413581652c5a487c4378de282cb00643538ad311363b0c53b8a7114f606b44fd8a2b170e54b49da921f0bf22e945e089170edd041e00c89f917b622dc20691471c96041c569842b07be226c7618a7714f606b422a896914562e1c38c8103276a487c30b8349174a2f043c581fd03c5045684e8a271ad6225c44d87e10229054600c8c2f0d4e041c56987b915062a246b58a2b112e226c38c83df0aea24b203dc01918b231dc61786a7006e385456994db0f7230fc4ef85e1020e4d249f8807b01b205f41ef816500e2159c2ac842b02a231ac47381a9150a2a0c4fd8d6b052e47820d4ce4b228e14920bec5e10d4e226c7618a7714e206b40d289fb08b634b46c285fb0c3e441c4fc91470a55059600c86a715a61134b1683df29fa103445b89ad150a2a244fd8a2b23c254b438c84fd0b32115a03dc5e10d4e00dc70a87b900f6392c45b8165109229c451284511135059600c86a7006e38549a493f100f622dc2069295100a40248a385e111ce193446a891f18c605943f5889b022b16c46e7403780321ee408a817d006e06a4167860918c600644548e770056316c226957b01b22b1c6328c2918a62d3c6f48f970142289c38e871910fa116444d8a7714e205944fd89c1123a51ec33c89e12a5a1224833467d8cf219f40cb93688c13006408a8c63003221c408a817d006e06a4226957b06b116a65e1869717710d6643e83651775041e1f08106815f3fcc2f480af21ba25fc4e1867a827304e43bc41599ad600ac06c95f3152a2fac0ac8bb8859f006401b81a9022a318c9a6883318c906a600c8115006e06a463140378fda05f440c88bf006e2b920d4c1a902fa0b3c40c81151a1a22fc00894ed10f21e149cd93ce859f00cc0be8d47246e1c320d4c115180505f640c81a902fa23020d4d0f3042216a20bec21102fa43cc861881911ea06a4602801902fa206487990c311ea06a46358bd706b200640be90f318d6507443e41a98056384498f8b4b059e479c86a849d25a505f600c811518c6206408a90c321e642f48c485a90c1217740be87851096214c6328bed17aa300c3f082db11b20d64591417d9032045486190f3217a46242d4860927521d7c0be81a918050d5e3d9954c83530d640d48c6482fb17745ee8bc911b2220c0be83570e571ecc0248657236d182600c872b003218245ee8bdb1792527ca8c46098c121b0a1abc01927da2f6c1ab8c088e571caca4f8c628e570064aa241158e5620646608a2302291cae548872b10321fac5724757803200ac06c8c3f0bd2277c63b8e830cf11cae40c87eb006d196601686588d870064631443f887e3b7a232c86f081510fe21f84650d861cac90189028e5700ac656806f02f23d1c8d346c3887e50641a44465887e00ac36183bf08ca0f1a361c2d1266118ae17d864883e71d7443781f28b6318ac3ec44ef81a602f20f8d5e3199105b600c8c771712302c1b8816d2af621f20b6c01918ee0c945c48c0b06e2053463681f10bba05b4a03882514cd089e02487b30056177432b931f0e7e1cdc29f81810b1a089c369416d82da2f720f8cd43183d02ce05985490a8a07c2183c01915a62fcc6388149028a192209fc0190f0a30243c48b932aba012420686570c8e19446d4813f17c210fc7b18c0d0ba630041838bfd17f61e1427784cb0eca14e445c84a1150a27ec43395ce89df26b4606413f803221bc5d787852aba195c6008c090752111c09f88671b12302a19fc0492aba0cfc2d8821509de44ea2d8c04904ae0d1c0f484ef9b523d84657433faaba01246d4913b0ba6398c19f853d0932095c0f48cae827f00641b28c851fde13bcab28c03005630044338c0b143e04fa277c6c3180504fe00c8c85005603643c2836518023fbc1a5878718062fe49de80492aba2ff4183813f2be610fc8f193f506861c3498a85b105ca32ba09fc0190bd20d943c38bf910ee0d2c44d8ec314ee067c22d9267249a1d8c07484f1027e194427747098872139e27388c30e120d0416a8e468e1700145024709917e597472346e789aa17a479646d180560362367c7cf12261f32351c4cb145d0a6e37188fc813b2a1404e8a7483b3076414d42fd85fa099a34cd415150519b60c3840a8cb724ec21546599f1e22645dc83dd180119567eb80748c9b)) (q (ReplayFast.packedGroup 6 0x1bc3fb46698cd21c52347c6690da5005e334801682b719a40ad45638cd2158a06cc68f01b11a3634680d881cb039406c415382a603622adc55b01b11b1e36380d882ab055406c45578aae0362362c6c501b11be637d80d88d7b1be406c46bb8d7a036235cc6bb01b11ade35c80d88b131adc06c455f8abe03622b0c70501b1154e2a980d88ab3158406c40318ab20362011c02300610fa601183e8869f16241a743a385ee0e8a18fc31f0e2121d620b88ea8a1b0d4428648739d7e2daa432c5e3197d1946b0f86c282d319440b448638bd2267a03bc2f700ed218643f907090bf1e74035483d830e3792419c5e9125d20a6a9590708ae315c47d041f78bc607da158c0230561177e1b28c7c82af055c29a437b86f6177a2e7c7b30b9d05c634381708feb1b6c8c04025804a241a3d2c7ad14c104363d2810c804f009c4764797886e4daa0d7d3ab035d091e3ce82468f031e9459747138f3a5192383c37722911a460328e7a8d171e5c78e46898f5a2caa30ac38b197118463cb87128b6b1eccaae44c780e628f2170c2e10f010a5631f829486b709f41ad44c3903e4baa25ac03724f109de13b90ac893318440f8446da9da1b0a231d41d020d1166ab2810688ab590c9f8444fa7060a5a1acd6a927e10cfeb538106860756740f84235846a0882172c46d0d85021e0438fd284d354ec70a410b89324c92014c02907bd003e00783de81fb12cc07e406d9fde148440c401590323fbc00a836500da1484602406d802a01b40854257a76a2d2c419410b802a0d9408584b482eb1a2406c413f8d160362085cfef0f663fbc40c801506ca0dac5ba810b0432085409f89c9195e137c02485d30a7212cc601413f802a3fbc40c817506ca0dac5ba834b009244ec43c8c03027e0d0a0bac01500db01b4330410b802a0d941b58b75069620647f783452aba012412b89c90ba6300c02481e9195e137c17240159fde20641a58baf06e22dbc08581751762012400a87a51ace43bc768417597722ebc46e8fef103235145de8bbb247e1a1a085cbaf177223747f78819043a559441d8fef103208745d78371002a2dba06bc69101b101b61b2909a80571ecc015833f180500ae3d9955d009217744a480110b7a16ec425904128fe1cdc3f68e1c802b2ebc40c8fef002a01b406b95d511a600aa06bc7b32aba012426193bd15f2149a036cbaf0cae2ee446e802b90ce0d6200acbaf106a007401b95d5002a195c32386511772042c5da401581ae007401b95d5175e20d446c881900da2eb40158a530826036436b924f002a2ed49648bb881af007401b95d5175e20d446c88191fde1eccaae80d717724ef41ac8bb510da042e9508bb280db007401b95d5175e20d446c8fef00921ecc40c806d17724ef45da8af91ff24a8453a8db71766201422784551d8616a4a8980d880db007401b95d5175e20d446c88191fde1eccaae8049069605642ee894900da2ed4599947f09be16ec134840d249e418c06c402b803a00acaea8baf11a620647f787b32aba01240ba8a530dae413c08585dd12922ccc29f84df0b6a4744b7796f9098d05d641a8baf1506035c6b58bb92bea1a9c43040d780da2ebc00e883511b255945428a83151627ec6b588fb1a8a2ec459980370ba22ebc1b88b6f0cae3fbc0248819003a05645da883511b20d2caea87b3164e1c1c29e84a109be16d40ba8ced195e04f405f80d71af62eca134c81906962c7c657813d01ae36520bacbaf175a57ccafb84132c9e1a4c3f08739033e213c16d846280db3fbc5d7837116de20d446c95651a8a2ec402486570f6626c4599401d975e0dc45b78fef103200740368159a592390410c8832803b007406c8baf106a23641b88b6f2aca3fbc40c81591a8a2ec49de81751769056600e80d90b522ee45df8baf106a23641b88b6f2aca3fbc40c81592baa470436d8a891d9228ac22c871c82b303642d48bbf175e236421f8159140a20f45d788d92bea29c44e08bad177203643a18aa3176a265c08592672dd220a433d84d706061f8c3f288bc82eb2ee4b51843f02b2281430a876524cd01b600e9565175e20d446c837116de3fbc40c806d2d46089c41d406d976a2ebc41a88d906e22dbcab28fef103203644cb8175178a10fc5d695f304d228c46b5964f244a4574036426986e22dbc46c8175178a2efc1fe8bb1044f1eccaae822682eb2efc3a192950dd22a143fa845b1762012432b82691f7100765d7883511b20dc45b795651fde20641a5802b2baa217c431883b003a01244a485dd0cae46dc29f86fb0b6a16f4a3f8fa50d161ce40ba807509762eea431cbb511b22ee49508861976621b41ac485fa48620f69de883b9a8a2ec241acbc320e20d9460544f58c6a16bc70584f49067040c1c2834489df2f74a758896870f5914277401980320e1a417c0192201033e00c80ce873300641cc4249803209220aec01902b90e2600c83889057006450d48198032516a408c01913b91ffe00c89de8fe300644fa45838032160a094c0190251000e00c80028cdf006433747db80322b323dbc01927711ed600c92aa8f5f006491a44ad803212b23d1c0192a9d1e8600c96788f370064848401d803200723bfc0192d2d1df600c88c68eef0064b164775803229ca3b3c01919091b2600c94da8cdb0064a9a466780324e92331c0192ad1) (ReplayFast.packedGroup 6 0x2bbc3168a39099625bc43794c11f66197c2e5482384ba0aec8f783bf20e20f243538ea68d43088436b85e30bca179c3a18d090d42364c5188a450fa639b42a089eb01ae00240e2801101ca13947ee46a18bca179c684849113a221bc2eb8fb3122e197c0f095da85bf1d0c814895313da1b5c36d86e50dc6291c5428a3124be015ca4482bb0f161f4c2a08cf102ea1a4cb5b423d83e21ffc65a40fb8f1a4fc41ef83a5020e1d0c417842f1fa601e436190ad052e08143fb840d0852109c11e8d631e1e2bbc2f185e70bca17843718a31147214cc29480031b3e29144cc89e3125239b412e81c923da3ecc4088f07191603ea11ec2970d8601e43fb842708520f7c0838205089a10bc7e983a5215a34243c587e920e64f243538823047a03341f29142847b1f8c3f289e50b2612bc292890112fa1b8c978804505be40a454286a112d208f2411c0cb0e861f8c3539143201a0f942f385e513ca00942928eaf1ad24bc23fbc3df020e0a5c102882f1d561fa643788108f1b1b0c43388a90d8621bc333471595061b1e00293c88d8b0814b4c42fd85760bf21fbc3cd035a34247d9877706c63b0c1fb91430dca1b8c20c80c712f51976470925e86031b1c36240bd81ca02f203cc6c30e2201e4839414f81ca0f1a03cc3011c2a01e41cc83cd10b642b41d28d090fca1f8c353871507524f2417c82fb1e7e29dc5388a7b13f634b451597011c9e053c84e84190cb90c1617a93f1087e0a5a180c3050d8621bc7d982f506020a5a182c30520e51d9e2ba857b0af24a146e98e9687bb018c3f443058ffe07c403c8399079a42b418293f127920bd41ee829702fa10fc70a430590b20bdc182407980f21c569f882f7279101e638a842f1fa601e4087844d215a491c1c084310ffe1d9c3688e1520d241c436486a7068606ac22d8a29150a4b4411547678d86219c856842f1fa61a5403c92470ffe07c4192810f10b621646849071087e385436480a1140a289c54180af2126451c84e8b370a5501e603c8715852e0bd49e4432b8f0a1e543c640798d8621bc83490710d8642b403c81d98d4e1c4203cc1d920d23ecc17b93f1087e1b2470a843120e20c9408a844d10b61b0c85683a500f20cac71c871190da3f4a195c2f727e221648568d0913ee34cc4fd8d2d19ca289c53b92bd11360cac1e488b3077e1b5c15fc25d056b1f4c11fc54102e907668348fb305ee4fc421f86c91c2a10c4838811510b61b0c85683a51a121f84349886d1fa640544fb89fd1a6627ec69688f7144e29dc84e92bd1136250c19583c906160c3c4f288b5288a0efc292817b1eea0abc15f82b50daa53a40ec858d07be1d743c2823e80f3385417d82f905ee41c43f2885b1a121b6c38886490cf227145138a83257a427403c88b68e2341c442d8b3b07ca29c43d783db938237c2021c04313ed05ce21883bf27b252c423d8f931f9d053e18483cd1a12497c45a8e4f1b1e22dc3888767020e203c0d286db085624f43a28715019a0f6c0a7817313751d9e45a880f0ecd1b1636280748f1b390c08347679c9e363c2994739a15a1b6c2f1869526b640a44a9840d0732284c1f88ac523291c561e68fb31a1222d46c78711100a203c0d2842b0a4e5332388ce4f0cff227c45a46458c8a19f4411935c8cfb1584008465f86960d9c81f81148c1b0d9c08a41ab81d2040c86381f0834b06ac0d2897a8a4f3ecc3b3845124d60f7a03fc4ed204500769a2801d00fe3ecc293814d291d149e2358bb9003a4d1403f8fb3171a15545d8878d00fe53147d9446b80fe3ecc38b8015175e37647d9430188d6149a00ec01d17750a4e3a188091a410076433801c84f327141308a5f0602192433e401d806e01fc5d78fb3178600746c040a78d3a178c14940998e961d2469989c51d263a5c0fb9195014e009a03fd3451f6621f403f827901323ecc1a58ab510220bc402487b31c0e4c045af9389054e11ea03fc2790f5202647d9807f10fa2ad4408860d05e2209c314460d8f5202641a5881105e237e4703858b0ff24e24155407f84f21ea403f8fb3103e4874287938910fa18344624279813201fc7d98bb11a8a21f45de80911021026604c807f84e63ecc13c84dd0cbe01fc5c6851117621e1c5dd8bbd103e19fa03fcfb304f2137432f878d0f122ec45de85dd038601fa26ecab52652204213ccfb304f22ad432f878508764c7c9c48fb3006e20942ea8853109611bc17882ef0e7a2e3470e878d0f122ec426e8bbc84f310ec98f93891f6606ec3888bb10baa1cf413c81b310222e343c6865e8e23174432b93948cbf21fc7d9460d9f66005456f936310220bc4528457d904a503a29fc30906d611540028b8889bf178c8e7922489932d2c26442d385ee5b82113c79d0c1905a6111860c81370a54008406d81360b4c90f402b975e005440c8fef06d62dd4015815917f900ae00a88191fde01b46028baf06d62dd432f834b0c261c445fc87b30092480432b85dd0a7e46dc2de84df15e600aca3f84a1044e303439c87150afa05a436695c48afb2fec6fa857c8e2b195c02487150a7d1ce65ba85dd0cae01243d9853f0dd21c5638a80750976300a38ac1b70d761ce2388c015103235f40368c051a8a426c22b465f89962a84900865f17f91c1636c8afa8cfb216c33e46fb9afa258a2d8d2e50b6105c699681708da7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99413181630c2623942d28773040a0f7c67f886f04423ecc24b84a5056217ea24bc5ff092e0ac20b1cfd31a1207c437889090886058c2fd4599a226176c79c450980f210bc7e98e1520d241c410487e10bc207c435e850901ae1a3435b86bb00ea127431a862d0c861cbc6ed9695232514262f081f10d7a0a5c284807103721aec39d81750c8612749974509a7e2108428493c88b070cac1ef457b86a2045224ec49d226114269f881432656375431789a70c86261c4f981148a0f1d2c15843f78bc642544a9874b0f861f0445e89a88767269c54283b28413054440c8fb3052e4fc41e6840f085e3f4c1d290690d8641c400289bb1506130436885e3000a26443f283cb052e103c684929703fa130c08387a10e86082470f82d3130603341fb8b3e898341c41e682971a12385422b829124be261c11943b387660ec40a381450f7e098c21588bb0dda14921fbc1e512ae164a1eec10709aa39cc502886f27be3eca1ccc40d08fe11ec0dd82ce84ab06cc3d582f11bf2013414e82d504a90e563ca89da871f160c31e418fa15a3f4c34a85e3020e34240f887ff0f365adc2608a1312a2063c8ca89f709f617ec2558163155d078634a85e32019063e3ff82210dce07c2045c145028e1fca03cc08b1c2a0e9403c818f03c10b9e33c91350e3907e68568fd30d2a178c08381f10ffe1e6cb5b84c114523cb499b84d509b215c20f1c4a12d6d078608387430da21b0c437886d20e63f4c0f086d10d8621b47e985e3215a41cc34b87e32792041c3a18d090b9a00cc36b81f12d6e3cb4260895109aa27dc25597011396164a0f0c3990eee137a0c7c08b1c2a1b0c07dc7950729022e9e480fb0d861e541d28079085e022c1ef83f727e207e469888a902323f4c856818f0bc638640f081c58c0a053e00888870bee053a0c7c6c30f2a0f7c0fc8d310fc222a408c83091fa642b40c786db1c3241cc0f087e50fc61a9c30281c513f629dc44d83c907820efc0728a932c29071635390150bf217ec08a84a1071e07cc11081c5094a0ac20c7c3df03f21b0c45481191fa642b427c89f7144a25944c1818f150a2a0c84a8953138a1d2c3e081e30af61aa41ee41e38d861e5418483df1fa642b471c8679022a19141c7881104420b9cb8085f921d617ec38c8509004a0ac42839256831f13e44c18965144a27dc361879506120f7c7e98d09116622dc8a388050f761ef440691190ef625fc11082e703fa270cb8083dd2d6e38e438e87190cf204540c785070c8a199440881e283f31b0c45481191fa642b468481f10ffe17843b384f913ee28944c1970107ba3a5c0fc83370e32253445991470c2e13f43dd8f2c87bb34243f086930d4e41c41ee8ed51ffa0f3227ccd2d12a21eec45943f78d8622a408c808b24090b9e3f19072839347c408a41a5836a13e2045c6c31152046436180fb034a21bc7d98799085e3f4c03c90ad074a342404581f10ffe41cca1e82970bc21a9c04e833712a61eec53a408ba562072203dc2f100f6022a0fcd0ad1a1207c43ff8a0c83931e640fc41a581f61b0c4378fb30f3234241e6923f24d60a5c3bd81fd00aa4f2a07dc42f1fa622a403c86c3215a0e9468487e1105e03ec2cc81c9079a0e6443390710fca1f8c35387ab07ee0abc173885503fe170c1e48ec911361b8c53d81a51dd10fde8568fd3115220bc1cc83a5020e08f4361886720e2197c3d586a7053a0bb414085cb07923a9c206877d276a045443783f68cbf1b0c35383cd115221bc9e487771e823a9c08a86ad0ef9172e28a8e2f1d4d145665583cc83ff1eac14e884d05ae0b441df41c98d86219c3f086c300f210bc07d81ff074a3f4c08388a9023208f42cc886f1f661134118882f215a41c40e4829708620dfc1a193212596041433e89030022156c0aa84eb02ea4c8c24f41c98e8634242e58a8324be4bc47e184270a2a149429989eb13ca250c1f280cd14ee29e44c3909512a6292418e876f039239b22e5c6a70fc61f946848d331ad6297c4a189e50b26110c3b68a0b0b96497c9788fc3084e14ca2e5c2091a122a145448a3314563e246c987930a0613fc30087190e46032c372892a8b334fc43f086c300f210bc07d81ff074a041c3a1882f11523f4c856811910ce41c4353886f1f66198cb7983d314f2179c2f28ec91d4e292437286e305bf108c146c515000627acb6a41ff874a041c3a1882f11523f4c85685e30db61a541c4902926b62814364839910de0bc43d587391f660a749f8900d0842045414b81ab217d03ee2178fd3074a01e485683df01f60e640f0c6c310de41cc9e487770fca1f8c353889b08a2366c53b914303c2425415840fb91521b0c07d811990ce1b2207dc44d0f1a4fc41ef83a5020e1d0c417842f1fa601e436190ad01f60c94218823d0c26491c08a82df0bc617942e58f81150a2a0c5448a33148a28ac8b281ff1e1e364c3c5828d0102208c08c41ff9a1207fc3b689e520e50a361d281071f022a245158a83148a2a145198743105e34243f08d93051a166438c86930d4e3b54838428d89b627444ea89e30a2a39b495e828d0e89172e7e985e50bce0c9422693f1215a342437286e3065e172c02b852924be274c5428a3315de364c3c584908b973f4c2f38d09215a1b8c2f286e5065e1b5c11e9247022a10c415788230d4213ec3c5804102ca) (ReplayFast.packedGroup 6 0x3b548388055087e385412a86c300f2054421f81091e921eac1788797053904269f085db1daa21bc7d99071022a0f7c1b3810902b60814720873d0e6e067c31f863704423f4c02080cb1b7d081617482d510a1056e9f085db08624f641a48473233e189c39e4109a7c2176c21f8e15074a07c42f486e902120ba4ad18dc1020e1e143d4811f8e86056a084c86f1f6604541ef836727c2176c21f8e15074a081439e819f08e611d408f81091b7508169f0843103c611c41ca915683c7176c6e08851286a1e5441b4163a7c2176c1f68431038e0a040b181db02120d220e3c2e905a221420b1c3ed050239040ed873d08e64f620a8c07900aa1f84361886f087e38542188115074a51141df815105de0ba41408f9302e60d2423b8b670022390468f41519f6610c423f81b9002e05420adcf1504410546218847b06fe0f7c1a5847f0372067c08f815110a2176c03a826f07860b640ad81fd067a1cb442685c30f2a1ea408382210e8646fc27a81f082a3023497e82d106920f0c0ad95de823f0f7c76a9071086215cc00888210b6616fc7f4810704521cdc3c287a9069208840748863008207c408f863712623f4c699924880ab1b0c437805481d71adc35d917b03c5022e2dc817480ab015403c808b02c61b0c43390710da2385412a8297074a1f847d982f5056203ac35b86bb27c201d417781e30f0a1e543d5810707be08141cc8cd681d70a5c7d982f502c61b4470a805500f2022c361886720e209541d287e5075210bc7e98d090fc203ac0e381150776262451a8a490532276c0838743050617840f886bd0d1a05447948dcb1b250a663d58582838f06ec0cd8011006a08840dd82e92c8e176c8cf8dc12b4619bc3218785020e43a40f8419b8baa1be439e40eb82c61b4470a829701d610a4213840d1f66015403c808b0d86219c83883a51a121f841e483e513ca14942ca819b037607d20cdc0110da20ba423d82cf256207fa075c7e100f2022c02a86c302c6219c83882b1052e3ecc17a86d11c2a09541d287e5085e3f4c684829903360f2444883e5116a3aac4f28a851d3628cc84a83330656045464580eb038e14da195c6d11c2a0a5c1d281b307be1fdc19589da85633ecc14b881106a21eac17881151fd21814994419b85ea219c83887e30fca1b4470a8d090fc20a641dd8319022a03340dd803513ca088449282ff0336178433781f10d7a1cea0cdc2f506320eec4a8885d12a64d6c4fb8999150a0cc419988b5245e066c44782b12296129474b42ff8e92141a14cc6d11c2a0ea46848989130629246968ca711760cc436b815112a20a463a18395020d054642b85e70bca05d42a087d32356073441840558d860a5c0a8881902c61b443be83a51c2a10bc7e993cb1f660bd41e68d090fca1f8c3bb829100aa23cc4c39095245e033437b427985320b8c224416382c641ca104c3f1114e3d1417781e390aa3fa439981f482c710bc7e985e301160ea414b8079074a34243f0802d0fca1a740b18e1503c60f7c10483b313ca24ec1fb82ff0372276c083820504f228c45778d930f16132c11085dd10aa055c177895e85ff0e9414b842f01160ea47e985e3005a1f9434e81631c2a078c1ef83b31a12279449d83f70412095403c87e113b60bfa24bc63b04410bfe1d282970752178c34e8e1507be0fdc684810705fe081413c93e1146233745778d930f1608843f48631106e16fc58d94e70c7e04540f886e90c310fde68487950656041c13c8a3085ff176c1d281070e860f7c70a85e31a12215442582e9002216fc2de858702ae08843c590b71ac6390c0f882ff14623ce4699863b02290f5e2ee8ef884b304547e9825904410ece01681e3085e3f4c34e85e3052e21bc9e4881105ea0f9418ec0cd1a6d095603c802d0fc20e54417420983c60f7c0b18e15085e3f4c34e82971a120f3448893c883c7058c70a802d0f56078c0f8820914b620ba104c1e303e200b43d58a5b005a1eac0b1842f1fa61a742f1808b075201e41d287e1020e08241788cff1b820a749f08cdd04aa06e430342099c2a1f9444682971a120f343be84571d4e22d41f08a8313ca24ec13c41e3805a058c70a842f1fa60e9414b80790dd2078c10481070e864f24374869d0bc6342417a88751d3a4d6c1e684e90229082670a86e91fa61a742f1829710de3ecc17a8e9d022a082433c87c126b61034994877c84133f4c34e87e30fca178c3f08a13138a27ec4c3909512a62a0c3a592950562224418e41e3885e3f4c34e802d0bc60e9414b87bb0f7a21bc33c8fb32366284a0b1c08b042201e2094ce3f1f65022e2178fd3052e01e41d28d090fc24fc4094820920d21b0c83881630da20e5434e85e3020e1d0c1c4895112fe28c44c189c30116078c178886f1afe3ecc3bf89f3265204520f1cfd30da2178c1ef82051ac61dcc3c2878b099608842ee81e302ad022e404880b0f7a022c9154163874a41a483887e30fca04a49f8842f1fa60a5c6848e150842058c34e83f7150a0ecc44883d7193a2b646c789e5101e1bbc29241638d86082403c87e1072a058a18ec7951fa617fc250875d2792077c18e41638a124fc414b8e1508420e9483490710fc61f943618209025210bc7e980790e2e1f84083882f0e86400452f935b12a2253c42e8891111e28c454189f713563d6c1d881970f8a)) (q (ReplayFast.packedGroup 6 0x27c057819f03761ccc08a8361012e11ec1a5837f06ee0f7c7d980cb04b21ea43614097a47e041c3a181bb022a10c49f890850bc6025a057c07900b23d1417786b90bc601543498067074a11fc740848308624eac7d9838127e2095408a810701961d0c70f9420813f21547f48733038d016603c87e10d860e5483886c300ce042403c80550fc2016411080af04e604a404f8855053a1ccc25e409f9c2a0884083869305b60bc417783df15a203c43c58ccd013e0452094ce150d261e143d58ad1199a045409482db05de03c404fd3c90bc60f7c1108041074a041c3a1907101960d9c05893f10862488c04f89f713fa067c4a888f708fa0914187818c82531eac1ef822115a2333408a80410f0a041c1d293c901960d9c05893f1086211fc0cf873102423fb449a40b187be0d9c0658221008241c400283d312620a4a057c3a5020e1d0c34981f1016202bc3c287ab07be0644402884103f628c4699812908621b1c9f84129a83611ec08a837702510646a0791931c2a218c078c6b70d7601d2058c5db0baa1ccc9d594e908fe0f7c17788430f1601d4a0786bb10c63852057c10703e213542f083a50e861a4c42a884b05e20ba440283df0f1607ec5188a371a66260474b8621094203a43ae80b1015e15f470a829110c61aea057d3ab0691016608386c3021201e402a83a50fc217743d4863110aa0ba40ad81f100b209cc41b4059a9ce045440287e119fe17743a190710fc61f943498d090b2a15f42de8e1502ae0a44250815f0d763a5c4f284430dd227dc49d8d2d00b2270445d80f1015e4654359814a830f14f42de91b682b71ea42ee885505d233fca73804b0c6209cc31f831280cf042403c80550fc2019c0ad86c3067a061c2ee87a90c7e215423a873e830f061c1d983df04e638544178107226e41c41e4822115a21e2c666811500820eec1f683f927e23ecc002828306ce24c45418425032222ea1ddc18707662b446668115020e0f7c110878b04e63854417913720e21a4c1e483a500ea1adc0c6886f1f66102406593d9244607f44fb8cf329c506362f180410f1634241a583771f66032c9118d37013e27dc50082fb05f233cc49c94891d1604740c6890487674b241bf87ab19fe0aa40268f6700e90cf6361805506571e54532415b80aa019c1958a650656019c084807900aa1f84139833d02b64b241bf82f1073333fc02690ef05390cf621b84670539056e19580790fc2056c102c84b109a1754266415b8fc201e402a80670d864f2418483df04e63854417810706560f2410282e905aa506c42a8dc102b604542ee943f27e2032c1b3822120e20bdc18c878b000a260c1418a8313461edc9f3420580ce042402a80790fc20044835808b04090cae3618067079201e402a87850f2a1eac3d483df15a208846668115011601049f893c905ee032c1b39145131624dc149d179023a0634141c3df05ee45144c48a49146a0e9408387430442047c2f185e70bca00cc14994891c2a20bc1464205a7e204541d281070e860f7c1e485d52caa1cf4957847308ea0d0c428932b0b7204fc2f193c9023f032c1b382d280cf17cc08480790fc2019c2ea8205023e1b0a102c7e100f20424033820500aa15f470a81f1030e0954083882f05220a0c36142918baa3fa442582f105de16f41ef80750d6e1634374815723860882141c5e10f0a1eac3d483df044207ec85b8a310d6e4f8488993f1200e3eca12ac0790baa1f84410884b0f2a1b0a102c2050749019e03c83a50fc2019c102c2910d85019e0f882050bc2019a102c42f1fa5019e02a807904e6019c9e4411f8e7a1dd423a8ef880cf38540f883c90212015403c83a50fc2019c9f893e107e21b0c83882a904aa0f7c10281150116032c1b386930d6e163471f86e91402047c4c68d270eb908162ed81af037637fc083873d04421e2c85b86b680cf07c41e4805500f21f8417b8e1f13ee260c361806703c704540dd83810be9019e03391450f560f7a084c1090d85071e9d5847e8213219c03c805504e601e483881c70f0a1ea43ca81070f560f7c0f182830d7a015421b82e9283604543f0832b040a049c3938fb306ce0422195c05520e2071c3c287a90f2a041c3d583df03c60a0c03c86bd044210dc174941b022a0104a788fb306ce0424349886d1fa6032c2f185fb28822802084cfb3022a022c08493f08507385412a822100f2015421b82e928360454020808d074a1d0c36b87e103e219a40fd92c50a2e13145188fd30b8603a42c4820501160d1c9f88377000a3eca0f1c3a5044201e498f8e411c2a07c400888630df1071e03c8055074a1f844ed810702a24eac0e38805100e213470a82e91f3d071e02a87e100f205449d583a520e2276c08387430fc61f9436b8d0900220ba4a0d8855109a04542ee81270e4e1cb441382211f66022ca43938d08fe38549f883df06960f24002878b14622a0ca7181fb1d160a4c45d81f1099e109433886bd065e031c2f882d282a317542df884a823f1e143ca87a9023e041a084d1f10e21022e03c80550fc210c4361810902a251141df8155038e01d4177826f0ae600442df808a838f10c40a883bf0bb6071c00886f902c7154c0ba4151887e10c49f085db02c60f1c0a88b670d7a056c0ba82050aa600420a8c5db06860d242388473040a078c39e41098fc2) (ReplayFast.packedGroup 6 0x1f8c3f28d09055e02cc37786ed01f214944fd89e50192488a059d0710d3a115c1e68cab0f5d02be4339071020e0f3419283a51a121b5c3808e410d7a385422b882f1f022a145418a331ad627144368fd30712178c34e8dd70f6a465433c843d016603fc0e782c505a2538c3c2884c813f1b0c38880590d86219c0578e1508ae07c43f0807900b61b0c04f86d7074a041c4548f81150a116cb0d82210bba1ea4318885502a2038a000c0010bfd027e02d83a50fc201e402a8059007e1b0c43390710fc61f9404f93f1034e042470a41a7879a20bc467818d8e2a3bfa04fc09f03e2219c8388107087e385422b882f031a08840d386e9252a2a1422d961b0e21069e1d2886d0d1a05540ba822109aa55040d387850f161d741ef81ef03d201d42ab8190834f1d0c3b594c1106628c42068a45057e0efa0c6ce15105e0f3443685dd0f5218c47e9873d0e6e215432b82cb297600442dc813f10de1ddc033409f83e2219c083809f27e210fc70a8457105e063426a82210bba1cf439b8657284906361e481f120e20f341d2818d0f0a21b47e9806702ea1a340bc81a708ca01cc1518fe90ac9069e2ab849b155201d2033c69d00cd0646072868c831b1d0c684876b146a28cc543926101f21c42084c9e71185027e43383a910de101202dc05b0fc201e402a80590d861e5491f926b26ba00442ea9341109d016e361879500b201543f0875d10da0cac04f807300b5027e3ca923f20464d74547919880b71e5491f926b20464d74547952909da502201fd069015e385403c803f0baa016402a87e10d86115c0178107105e016c39487250df21bfc084809e805f0234410879527ba408c343884f09da0bcc150875d10da00ba02dc079074a015402c803f015e1b0c0838e15105e016a0adc1cf1f56364a08fc6e92c3504261d281070e8602bc70a882f20e21f8c3f2805908ae1b0c03c803f0baa165434983cd00aa1c5c684886d0f523f4c3da80f913f604244378fb30eee1ebc753840d0836365408f841911ca2bd471f8114823f165404683cd1a121f841ef82dd24222394292884f0bc227942de80cd13d214d2084c6931fa616542f1895310de41c470a83cd2bf2115c7d98777251a0bec17c87af1d4e29e4377841914920bf400185490fa5016e3a190710fc61f9422b8e150baa16540468693079a34243f0886d1fa61ed407c845b146604240f8805b04421ea47f4811f0a2a019a08fc69301e22dcc908840d0a2a3a9a02dc1fb00b622941ef878515ee03c2084c6931c2a115c43685950e2e047c11081090d0a0454094c61308ae41c470a83cd10de4f243bb83630f5e3a9c034841911c9047e69f81030859042668483cd0b2a41c43f287e31fa603e43498109150602c405041099a120f3483887e50fc63f4c07c86930ed2497c20684190a4a27944fd8d090162488c08a80cd243e3eca07cca77150a1972058c5e30e8627ec51989530c7617e40e78aef09fe364a04fc22103e217a494a86e9140d00fe2178079007e1c9c36b86931fa6027c35e87011c82178c83487e12392385402c8055074a1b0c83884570656041c4178f810f6a2a0c07f82d128f9027e03c803f0dae1a4c02c83cd00aa02c436886b901e2027c70a40b18cd202be02a8d7d00f100fe02a803f216a3852045cdab11d101be039806f0d1d00fe217803f0d86219c83881f11fa61a4c02c83cd00aa01e41d2808b0d6e03c4057928d279102be02a8059079a0e94838809f0de21bcc45485e114ee29c44fd80af27e21ed43dd8e1f279102be6848011055e09bc292813313ca0fcc8968fb2813f41c446788a926924fc43d1801104de0b8c09983c90f5e2014417822505b1022e46785e11a121ba49a493f10f46022c1e483e113ca027c54189c5158a19ea04fd1470e1d022e37488cf00ce226c1ed8a70807f1b0c4338055085e3f4c3498059079a01e41d287e120e21f943f1808b01e2004419582af216a041c70a84570e8620bc3da87a3013e040c08a80af068200fc16882c501f218b426580b1109903e6397947c807f0d2c3f187e51a1203e408484cb0c5a18fc110803f1f660de41ef878b00824564432863b197a248201fce3d007d0426afc87430bc61f8c3f280f91b2604246e288b282131f9437686ef010614944bc89e523560f844db80c9034e29e453d890f149219d43e940f98bc628c44c786ed01fd02c668487850f521dac110898f0dda23f2057c74304320f7c16382d5022a18c442886dd0442170c397878500821a8c316409f86920b54163862f0e5e2142045c6930e2e01cc037868f2592045436884571c2a01cc83886131fa60f341d28011055e0cac083882f0e861ed43d1826f077e0f2415383f31d923a9c44d8fb3083629dc065836311ca27ec4c38a330632216c2d2876b01f217fa033c6e9119e3b2202cc6c30e22042403c805500ce0164045873d0baa025e9d584cd08fd022e03387e100f2016445386c30be6042402a81bb022a022c9f88395012e10e421b93ab08de0a742ea87850f561ea439b81a901624f2204bd3c9074a041c3a181bb022a06e40cf88a720e217cc00283d31262025c39b809f07be45e4110815b03e2178408f409f8766092204bc1bb022a06e40cf85dd0bb6088403a917905de32a41ef405980ce17cc084807900aa0e943f0869300b21ae47a285e305de))) (q (q (ReplayFast.packedGroup 6 0xf24af440b5807a1f8404f881110320d2c7d982f506a20454094826905e21fe43fe8dc70ff61fac83881b5021a20ac05a864d03660f24032817901a2227409986d70c3a021c34e868c82671fe4838812904d20d2c40c8811007a3ecc04f83511b8e1fec3f582f1022a06d408691230c0a4fc40028a830f5622ec402882f0ef62d2c89140d18ff241c47d9803d1032204404f8351022a371c0da834b05ea04a413487fb0fd60bc4086882b016a448c30293f1000a2a0c32681b300ca0f240af87fd1a1229dc53889fb134619b482d825f04ca098c06888bb101a1f244a9857f0cde21b439d80870d7a17840f840d19f6600145418a051032027c1a88115102206cc03280350442342436b88ab0c3a1cec04386430cde2a5c0f884d10886242205ac15f022a34243f08231026618149f8800507a64bbca35918315064f0c53b819704be099413188b51b1e261c29285330f9224744aa895303ca1dbc05a80d0826706d46b641298ff2206401e877f10220d2c17887fb0555021602487ad0109033e02487ad0ba2195c7bb8b271f6902ce20081a0807b1f8404f881110320d2c17887ab0ff2371c3fd87eb02be20ac059803d019e3ecc8568351130a0452067c81110320bc404f834b156a0d4c4c28bb8807b09a441588110f562064178808d013e1c5c326803d156a0d4c5e181291a6218a40678234825320640da8269011a027c1a58bb502522a0c6b5889711324eb434983c9010e062423c844b282a0552094cdb71a2a10345d693e108f1033e6a28bbc807b1c5c326834b1f6641c417a8351022a06d401e810d019e15846988107105e497c3a192651506295c34980050a8204fc0aa93f0821b1034210847927c24fc2067c7170ffe07c445b93c315060f2418a83d31ad63ebc9f888971fa605543498188807b1b6c713882f007a34c40f840b38b2a1f841a586d1003a20941a982ab1c0e214c6849071081a10d411085c30baa4fc485680cf0d2e3e3c8c1946b14f2099412f8263060e05240a385330006128c221409f90321134408834b052e2eac55a836b05ca0bc43d5809f17be1b4401b882b1dfa1f843fc8dc70ff60aac0af840d086a10ec5e380110b2a209442985c3016626145e940b397ba1c5c22786971f1e29ec8c1946b1456098c0a3856e813f20440a28bd703aa04a440882e50f562064178809f100a05c204fc129013e08d414b80b3021a2f74465881105ca1eac40c82f117560d2c0ad8133081a339c54180051a8a2f1c5eb8605247e05c642785af02e1056e14b819f013e08d40868bdd119620440ad8129052e02cc38b810d17ba232c40882e50f562064178814517ae2084698884f093214b42e18eb2828b027c11a8297021a2f744658d4482671c5c14b8bdd11961eac1788479026614b40c68d31028904ce1e48717052e232c0998ec8831b0a5c5ee88cb02b707540a2cd4517ad04ce43694ea82530a5c0868bdd1196204417287ab013e08d46a28bd70252296c24c412990320a5c55a82e5021a02cc0998a711a5a2f740948a7482671f8438b829717ba232c20184ee82530d2c40c8811052e2ad404f82e50f5622a408680b30e2e371c3fd880505e20aac0d08e7d07de4be2059c297021a2f74465881105ca1eac40c82f117562ad41a58bd30bbe06ecaf482a9081a4f8405986c1178e001454188b719ce1b5c402873b1a9237e432187e10fd60ef437e9183105629dc3e48952821b219c172410981e203fe2af80f98df205d2071c643254d03266a0840107e232942ed92f923920042059c3c9052e1a4c1ff806517ba2134465923a815f1a4c0ba409f852e2ad4408881905e20b940598dc703420a5c55a809f17a602bc13488d110220b94436834b103202cc3fc87e109de29dc22d8dc7036a2f7404381831eee3e5432380e90c121264296861e816737e4058c45d0f660bc416a862910420432057c297156a2044024881906960bc43d9845d1c0e096c97e858b1696075c95b82ab0ff24ad204fc297156a204440c84dd29ce48049aa845c8103055406c4079809212cc0d287a480d30c241b4800e80b735ac29f88971785015630283c080871a7c0a280430bf100fe02a8079074a1f8402c805b0d86219c83887e5013e02bc4368fd30212016c70a882f0fc201e402a8059007e1b0c4338457013e0e9483887e5015e4b2408a87e3020e0f3438b8d09016202044c38a33016601a46c994e3099618b4094863f112a1ac411085930f16255c4378fb318fe166c71940699a1203245248325031a01a2064ca79150e238445a406982ea15043a18d0901921f4c4bc8975057207342578961010608341f0836d00d102ce1d2805500b20f3401f805b020e1b0c3f0807910ce41c404f87e5015e4b2408a8e1508ae20bc05880811466261c3a18d0901662a0c6b58a45136e27944b880e31b26063406440e38996134c316863f044103268d582b4816716541d287430dea1e140ba8f2f0eba077c63f93c881031f8c3f287431a12291c53b8a8501f226dc77f88b51166165404085a113ca4fc410587d312e209748d582670266364c0e883c91462367c71993c88163115c70a92c9022a41c43f187e5079a342405980b1150a3b1407c40b18bc64b2408a87431a1227ec5198953016218b40ad801109ca125a058c69d1a1218fc0588220816741c470a83cd08ae) (ReplayFast.packedGroup 6 0x5ca0e5c1cb177d0c4e62f8b811776522c60b42d985b22efa187c0130fda0bc43cb92df0ae509d619d8274860f00f46aa8c5285e7181423f42eb8f3e27dc5008ca7131a2d0c64581fd03be01ea02fd09d0e321c7430b805f0cc905ae0b5866485cb0dac8c642dd802610c48f742d986d62e1216acb7906d62eca168cf23001d021e1cb8086854f0bdc3748d331b3e26944e290070bd60a9c83b81f70e961ec422188bd0a8e1f2c35983b685971f1c3e487b1079e0ec2149ce1b06d62e2c0dd94870a3d09b65d985e1176909562f18fda830f16042b140a992b21f3a011c5e31a6617ec2fc90eb138a02a425380228153178c69989c521d617ec2a78649127e2a92009c8670d8621ac009801504da21f2009c6c3052635f41498037052602a46c68013088a0a4c22080a98152529c4358293003a08d445488691cee084436089ed04aa21fc3c293cf0676012432b85dd1e6a061c163c4451f3d02a614980a910d6007411a86fb0aaa0b160f5887e857f586c87c8026857b2d5c958908c856b1a9485442b18f122e72157cc0117fa5bb460242ad8ea22f52149d06910ce319c4338292854f178c34f96fc85434f3c43f429390d6300c72d8d1c8523201493542838a423fba13ed26b043a20141a480e92069096635c8ca5114605548fe82590d1909d601e887e84df012453f4159879a0d8c228811502b20f7a134c02b02b23fba133c6ed0b3e19e212cc6f9002109564c883b884a30be432040838106405a124c03102b60362122cbbf17622ed45de85e90dd24fe2015c02b06e214c211ac365005508ae94a88b30db630da112c719041b1b6436d8c4281f3156c07c420b9ac2493c61b41ef981a0dbc5d4413b842a04ea0e7c8cb10fe2f0c1b58b88839b06ec32785228397238c5c2417f9a1214a4001832f13a645643b9878b09b504fe42d83af0cf504ce7e985e30f7200fc684894f12a64d6c5248a13084a1f3c367869f0641046631e903f072637da07ec5d5160e33b413e817f07de16dc8d8873c8037006c04685510501032612882530f66013204fc0310fb9027634e91d4807b204440c803d01fa05240e692df039a04cc04e923f020d02760e586d104d220ac09981cd100a088408c813f01921ffc85681f11f66342404e809e839b04cc1108119027e03243ff90ad03961b4413481f11f66342401e809f102220640e6882b0eb6041c417809d89aa07bc04e81ce83df116c519820d0c4507360648819007a07344084119807a03f440888190292204417281190f5607ba08cc0c903961b4417281190266088442b813f0ffe42b413481f11f66342404f880511662a14541845b1ad6392430f914d020e03d440b882b20e61d2c47f808f1f9626520f7c819007a4adc40840c99032204401e820b10320d2c40880fd1aa206ec0e586d1265203240f793e125f20b5c008420d865a1dca0f7c6b7083e066c30241cb826641cc09f88111032027c099803d01fa043c22681ef04d208349f88225046a42b444686c903e21ba42f48d090456116c0e58a831ad627143fa85aa846b04cc01e881905621b0a112c133041a4fc440c881101fa00f404f8fb305ea04fc0f7826903e217a4178810f089a0d2c4a98225020e1e7c1159329130a1812115ca8503e21ba444690ad0d921a5c7e1822a844b04cc10693f11032204401e809f1f660bd409f81ef0ebe0b94158811903f321b40fc420d826604fc0f88819102200f404f8fb303de09a437480051506108445d8805041737e417241ef9dfa1eac361413f903200cc4088819007a04fc17281e5a5be37e20e6c1cd0f560b920ecc5590fad0736178884f05e21674b71807125be2c0a09fc819102200f40e6879f027d0736134882b0266206402c8613013e3ecc17a80fd020e20bc3a181cd27e2073c44681c7000a0f4c32688cd150606ec3218a4d0dae1cec349889d0ce629e453881d79492268c3e687cf0f6e168413188e483a3032499441cf826641ca0e6c13320e609a4408881905e200f407e888d039a19340dd93290c8618142198b1b0ae507361348133105e041c40c805910560734110803d01fa043c04f844d0d86073c15890ac839f1b0c0e78a831ad6076444b41cf9c4e1d0c7e192f1116a0ca421385330a4a278c4a381d9112e29e452487cd1ad64bc45138a3129c6364c28184cf0e464f1c02f854a839b204440c803d029203f20e3c00526e9069e0f4821704a5038e36b86e903e2190c07189d683430bac1f68275055904262af86d30211065e8f2818d8fae06262af801082f31e7c52d41718dae05d2043c1bb0cae021a0afc7d7192e00c403a415ba5be16c20a3c6b9114d04ce04f835302662ee44088819007a03f40a38235029302c404a41479022027c1a9801d178a234443c8785007a20646a2813f177905164598e990e3104fe91f92b68267027c1a98819057a137201ec03d05c904a634e819a81670bc40598ca481fb027c55a857b1f65034607b80f5000502d64e984930c4900f63f5803c810f01247bb8ceb092a02dc27180fc807b00f400880b51022027c1a9801d010e2f143aa88052659021e068886d010d034604f80b506a6204455a88190696034405a809f06a600745e2834b10322ad42068421175a04366e381b507de11f2068c01d178a1f8417887f91786232c673926515061a9c6b58bb91132)) (q (ReplayFast.packedGroup 6 0x319416e8037005a025ca53815b0da2317c1708c390bd2254c53b82f310fe4f3c288949e85e7004c6328c5308da3e3a170c03305bb004c19c8c6485af1a5c1a642c98dae035a152c67d01ad0a8600982f705ea2fd41d58bdc853f135c128429d90a215cc2ed8fa6840b4b7c1024097802621f4632846d1196236404b8c6684b3004c63242458f3a177412282590d9a0a9413ad23f10a5020609c80808467105c119426b80262f7441484e9066107863f081e1005909663ce82450bba441436642478372005a122c79d0c9600d4025923f048e13347b5417d8026385485690710ffe05f40f8421f853e5112104c6a7061a0c2c6d395fc83c3205c0cb41db83764e3428f41d185ee0bd49f89247052d072e178904906fe032410c92fd1c824c3a0bcc2f7060905ce1f286b1019a450a0b3c3e50d620c72099cbb302660b520adc01d08220bdc21f8bec828f05547ec815a826708d403494e7240211749aa932882531a4c09441118bc2500475d96b6812f074c601407d8d7a18ba01cc01304d5009635e9166802f0fbc179401390ce21ac434801320d201f400b887f20d1005e83480390f0a059c9e740138d86005c01c80970026003c43f4013804a004c7a540978f0a4f3ca2581ea8027005c012807d03c2002c35c801318c204440a38097194a2f540dc8cd50336317c00882e908fe3b345314111802e00e400988a310fe1e149e7923f26f9025e35c8013028e32940dc819b012d01f601c80692109009601c802500fa01a400b801318ce074c150407d803a2f12012c039173e0094192803d002e00e45dd8c61185201f45f6813302220a82099c01700260fc41928bbb007a00e41678b812962032c15080110baa143c4108c1706c2010436b86ff187203cc7bd407d802e00e42108cd518be01f4088c2c50cae044203ec0170072012c5c088e30f0a07ac2ee930d00fa30e2088c013037600d42ee879d043e3d141649104804b00e45cf8017002600940dd803917762f54034838107fe00d46fd8c1680870e04091402580722e7c6308b81002e044401c82d100962b1c5dd8c2917da178c06582f70542238c0f582e118721ba41538a051f723fcc26580ed250212842fe804313ee28044e08e1f131a07dc3a48025063504465c08bd50072004c2188a6f05ba2eec08885dd11c61e149e78deb04120b847e88b671ea9044601c81eb11c5005e4358867002d02ce05983a4802f1b0c4338017007a00e4009813302220a842c7881f0e1a16ec766877882670ca4088cc6718a6005c01e8d54802f21ac43380168167041c41787430265013e0bc8bc4802f004c01c86c302e6044405983f1086229bc16e9247009e3dd453682d119ba11fc17782811f26540c00b883d1daa211c69882a082f32eb4468805c82e7004c08880b307e210c453782dd02e60e045b38f750692337423f81db05de0a02059c6c3002600e40598439003a35c403482a082231b0c0098037016629bc16e835b25be3312059c039001601740888c66812b40bc509404f80260fc42188a6f02e605541c08ca5037e3b5423f82ef060100e6433886b0166004c0278039012a00f463381d30f061b0a059c04f012a35f4633404f809e21ac61c81790026013c01e86c303a202cc3c1858f0b461c32059c1790396074400e88690166314c6148bd51a462e02059c013016605220e8c09518cd072e04a8f4a82f302540278c6726ca004a04ac04f002622a43618095039600e40e8886b02f221a40d4827500260bc43cf92b10412004445085ac83c3004c1f88259028d05e6435804f1872078437485e9039622a404a81d10d8200f45f68bd502f22e020f0c8a9012a072c0e8801300721b0c178804f10d61ae4434803d03521e0c3cf92b10b5a00420e8c1d10025072e361809510d60c1a088c8d118a502563618013009e21a416b8095053a078401c830f039630ec5f786e910d60914088831283971b0c04a829d0026078401c833b06420444403886b03950c860278c3910d21b0c04a829d009e004c0f08039061e30a419d94a705ae1ba485b8be310d6091612a94a7048a0bdc18984e926b50c3e0098039009e1ae43cb80110baa1be43ba41e1853a317c04a829d11525a240f0429da886004a0f0c6c3012a21a414e809505ae1b0c027886b0ebe078214ec75f009e0b5c454886b00160a7461c875f0676529c5dd82f7061e3afc66c8c14861f1d7c36f865118c10a76009879706fe0bc43d98dc3053a35040598ded09064eac7ba8feb1486035a04ad2df061e1fb400982f110a202542ce8cc485af004c1bf83f1086237b20f0cc39294e22a4b4486e90bd22eec5f68c5311a2409a0e8c1d1036505e62108efa809f21ac43388690652319c1908013009e02cc16b86c302f2078216bc5cf0291078619d8f1718a5013e1948c67065205e4190832d065e013c400801305e21ecc6e18d4103c20c0416b86c318a6234469442d786fe1e5c241867d1eea1a32027c01305e21ecc6e18d41012a0a7445382d7009d0786196832f00260bc43d98dc31a821b0c61481790642004c17881e106fe120c6f6819f081a314c46886db0d2a3bac6b041e1a94e2eec6298b8108220782197c0130fda4b7c04a432d82f20c4c83443218642004c0dd80b3072e190c1ff919f287d0ca60198012864305e4009906900720c4a0b9c01307e2) (ReplayFast.packedGroup 6 0x3f841fb93bf05ee08141ca83290e86387c4a789f713062924847887f0f12418467f87e11b8e1f3c3e686bb04be00d41db856d0d6908163d48054838b07140ffc33110f9071604b8003014e06aa0dec1df1d5d029e35e94b9014e1aec6e340ff8d7a03fc0ba8b5b0ab218d4af68104835721f446581958626350c18341018626351418340a78d7a52e41eb82ef01e102563c487871729005e17882a927c207fc6e381b90336005a037c19b2756120202ac7eb0409000e1c9809700aa1e5423390731f66385485680950d2e1b6c2318003079a1ddc781817d07fe29c469888051a5a446414881008007025423384631fa6178c8568e150db641cc34b8fb300aa0e4c04b806f00ba4fc40c383a500b206ac9d68e27282a4acc17c82fb14e220344078a830a92000c4e088b7032a4652037c46708c63f4c04a90ad1c2a3ecc6849073012e01543ca839305e201bc93d829705ea06ac3f580a68357178c36d9073074a0164713809d032f1f1c959406f8bc6385436d90730d2e3ecc3af93f10cc600141e991212de629c44c883ff086e1eec037409588ce42b470a8fb31a1241cc02a875f0726025c2318fd30d4e02541e687771e0629dc53e898711f608cc14b832b02fb3f4c1c9817c812b119c83990ad08c63f4c3538e151f66025c02a87950726113404a805d27e2061c0cb805903e21ffc9d685e11cae29dc5388a7b13f6116c6968a2b23c238fc59b914720a2017a04ad073215a3f4c3538fb31a12025c3ca809500b24eb453b8a7b13f63a6c515806f24f6296c14b81f105ea4cd472b9005250901be1788fb320e6025c3ca93f1095a323c06581df022a4c0425f806e832f34c470c81c4830f1e5440b8b570fd6065c3eb8a93037a1d746468186812b0bc43ca88170fd6121c04a8197057a1d7428c8e5c812b1e5440b845680ab0e4c04b84630356017423390731f66385485681071fa64fc43538055079a1ddc0288f3f074a00fc4178a790e8649947138ec91492103436b8f7d0f9a09742a083bf065a05d202acfd3215a41cc35383df020e113402a83a500b220bc3a193ad24ca29dc53c8a7113f628cc5248d2d21d63df497896ed1f020aec372805702fe0bd484a4055a15a41cc35393f11a1201545428a83151227ec6b58db114564eb444d83c907c611ba02ad3f10fd6113485690730d4e041c97882c9052e0bd47e18173012a01540f882df14e902562f186db1166451c40287d70a820b9c33c80950cc901560a3805507de4f840af8031103a0a9202ac055045d0b26978844d064a0b242f186db069a22dc8a38a2525a2015a02ac05505d219f215fcbc50c0630320d5c4630726119c8398fb31c2a42b47e986a703560f343bb80511e8200fc417811524ca3b24206877d276a1ffa0d5cfd3215a41cc35381071f66025c22681ab07520afc1d28059105e1d0c9d692651c4e29dc53c8a71149234b43e787cd25e23e0415d85410dae1b9402b853301ae05d417a89e302aa0e9c84a80750ace152a15fc2f1215a41cc35381071a121eac3f58253052e0bd405382bf03e21ffc19b88b305bf20140c440a7814e2a1454189fb20660282053c6db0d4e22cc0a28805014e289a15fc7eb045e0f249f08d9b0492077c2c6875c845f051c02a92c10ac219f41178605103a4b8a129c7eb05e242b483986a71a121eac00d81f10ffe17840d08a8515120cdc4fd845b14560be417d91e1056a0afa0d0c325075211340d0814505ae28920d5c2f1215a41cc35381071f66025c3d593f10cc60bdc1e98005191e29dc53c9143132228145138a8303be292406280cb1f824bc408a83972602094c0fe8b43052e06ac1a183a5105e1d0c8e0925f212a0b7a1a1d0ad0fd6051436b87ff0c6a0d0c671838288df1ee449685750af21c642fc86d70bc6015221dcfe1000a2f92164c7eb034109ee699869d1c7e02820d0c431028e06241e388050faa0b2445941898fb21f5c13d818880371fac0d084310876087cb1e92d500364f82236c43b043e58f49f0855b09d612dc24f421f8862491c10f4055828e035c2af805488cf0e4c43e444f9f96023c227446587260c4c1d58f8106510abe1578c0688c721b404b44578fd60e0a227c8ff0855025e04b86c2889329c444e4445992e195221ec08d103615ca037c06f00f50a464fc88b305220a5a21dcd910f2e272221bc9c11092065433d406f852e07f45a14013802601ba02dc01300b510ce00984c0839f004c0e7442d80261a3a20fc0130a7d106e009883480a3004c0284417802616a2208c0130ead05b6009816c8817004ca09440980262182202c0132189100e0098e3a8803004c3da43ff80261eba1fcc0131be90fde009956287e3004c7ac43e1802650aa155c01305550f6e009852e877b004c23643bb802655e21dcc01308c50ede0098838875f004c227435980260d6219fc013067d0c0e0098302874f004c1d343ab802652b21cac0132a490e4e00986c886db004caa443658026199a1b0c0132b2d0d6e00995a886a7004ca9e4351802656821a4c0131d110d060098660867b004cabe43318026115a197c01323890cb60098e508653004c639432180262f7218ec01318150c6e0098b888627004c636430f802631ea183c013183d0c160098c408603004c36a42f380261022170c0130815056e0098802812f004c63283e70026)))) (q (q (q (ReplayFast.packedGroup 6 0x53e3ca923f029e057e6e3884b109a176c8bd414f8d760fbc0cd81f481ff0aa49f081b281db1e546988e1900fb1e54264814e804b07fc07f802518860c3c5e28bf707a632ec04b80170006010463a807d171603b46108ea5175214845ef80f30a02165a076cc43061e0014502893107a62b6c2ee886d186639dc06591b913fe059c18c927d05a615dc34989830e921d2c72a89a301da0e8a03ec0ff012e000c00b804118ea0094621830f178a2fdc002899107a632ec56d87950ebe21b40848c331cee30846fd8ba90a424ca45ef840d1e763e140fe807b03be33dc4c189a31c3e0ec43a4874b04c6083a012c0ff012e005c3ca8003004a34c403e8c2117163a940ea8ba882431abc3f1889c81ff0714001801701fe07fa03ec64300f903fe38b809701fe361c6f78305277e118c7f08121060e057c18d8ea520c21484190836105d6330c1db835107a20f3c25486b482bf361c04b80ff08c63f84090830707ee04dc0aacdfb20c1050e7498e9709520bfa09bc307277e0bdc04b804106520c146f78795046214840d9832106c20f247c2813713222814135902b09a207f407b807b03be3cac4c189a31c3e1d243a58914826f0bdc6cf89a50bd6098479583b10bda0a2c4ad41218f2a512a084c5dd006a1aec078923f040d03fe6c38097004a0c1c3ca8d311bf60754830407da54a00ec03e40418f2a28545ab40178006025c23180ff0752060c8398fb31c2a041c7e9801706620f3402081f1014e0e9401f882f0e86326c53b8a7914e21e6c5248d2d05f23df47a79261116a0bf412e840d05120efc1e3815505c1029e3f581091e220042020c18320e6005c3bb83cd0662041c70a8fb301fe000c38b80970c261af40af83a5007e20bc3a18c9b038e29e44dd8a831492039c45a88b30f9a10640a1401788c6060c7e981071c2a3ecc07f8003012e03ac1d28059105e005c3a183df008207c42f080a704422b4426a81fb0f163c4c5188a3719b21b5c522898105ea3df4310829704ba03a4a30813707da4f840d480f10bb61cda053cfd307be01040f885e101d60e943a1805909f617743d48161022a012c0538991140a28c408e8297037a14e42658120837b12ec25993e114d251840aa955901c90486218862124c61dca08ec2f50d89029e2f087431a66291452f8e671c7e1f3417c82fb0aee1224013404181d601641d28fd30d7a029c0908221022a1e2c0658041037a24c4518811d1c862bbc074829703fa34e20dec0cb0e8634cc6cf8a451efa1f3412e854102ea1a4c35d80f10bf6371c3a9885b0379071e6b58a45112e1f34349823e830703fc0018097030607fc63780eb002e3a520e2cd87210d064e18986031809060e0c181fe83131774395415f8fd6051c35e868d0d764b7c0af41838312361c1894137886206ec1c08d11271a04dc23e82290306494a0c4c0ff012e000c07580171b0e05fe830878908110586a7381bb006a1be407884c7002103ae3f592df0311005e15487ab002e4f8435d8dc701d5048635e81bb1e72190c39d85db0baa03c49f08605232d03fe2318003012e03fc6378e15178a2fdc65d81ff186638541878d4318421ea41e980a7040a39dc63a874310fe254416987891306032c5d48cf717160bc40ef930081ff118c0018717012e07148398d091f66041c7e993f105ee00145028a31150606c4117822101fe07c42f084d509a2059c09083a500b220bc3a18d930152254415c825f13ee242454b844282433f4c0f885e120e63ecc0028a05012e08bc110810709aa1884074961b0de61b5c2688a31132224c41e982f702c222bc455817f022a06a44ff86930e76067c8bc812082ff3f4c110817f052e333c090417f83761354839838102360f7c4ce878b017e1dc485981fd02524eac1a34161812e1fac7d98fd3045e08848398005150627644c882f7020e1c5c0b088b5100a204c6fc87d707be157c3c58ccf11e2078c14b4161803e04861ef811b8f56015207fd0731f664fc40028a83146226441e982f71fa6041c38b80970c2603fc1d28059105e1d0c08d88bb0242045406583191312075c4c141438b422392090c6bd0376190c827873b052e03c46678b4305320bbc1ef81fd072e552a08dc6bd20e60f4c17b8d0908461084212829725920454065831905a626244c189870bca179c52489a314ee0a343e787cd113a150c13286b1074503fe7e981c70d7a184c04b8fb327e208bc1109073000a28c44c8893107a60bdc0838d090f721fac07f817f022a032c18c89831316261c4d18d3b14ee19b482d814304ba1a343ec869301e2201469b8601113a0a2442b85e5095224b43f381611496048408d892511d2142c7c4819282ff025c3f581070c86413c0f2829681ff1fac35e8613044241cc0028a3107a60bdc0838423115a10842128297259203fc08a86930d76032c1d98d3707be215c2f285e70f162c4c0bf41e5999e07941ef41c78d7a184c04b8fb327e208bc83983d305ee1c5c0e382972592045406584ad22861f8402c869301fd071e0028a8313220bdc21081c723e63f1448d41b1a0e6001454189bb07a60bdc6848331079a05cc28984131dfe039c2308d8f102606c2117d07307a60bdc08380a7040a07c41d280590bc21d0c3cd82d314ee032c44e8243022907160d581c508c6000c0ff8717012e361c6f790870626) (ReplayFast.packedGroup 6 0x12a041cfb301064fc2025c0970f2a34c491f80110656093c531888722324ebc958874d0bee2b441d0804b015202ec6e38089078d02ee3ca884f021607ca054c35500162844041404b8f2a4ebc321803b027a034c6e3884c805f025c01280030f2a34c491f80110656093c531888722324ebc3bd8deb05d24ac436e85db15a2371c155928b059e190c01d84b0804b005c0018097004a012c8398fb31c2a00bc19883cd0eee01543f580a903e21ba42f4886d1fa61a740338dd7100a29c43eb89c10a8219e2054c7eb1e22041c68490731c8221b47e985e310ea0a5c0548f1125be004497287d716b615749f240a98fd63c4404d4055820e342483983a5007e20bc3a18c9b14f229c45248d2d1efa14743e687691f02497c15d85490cd614a41288672805f012c0838e151f6641cc01280170006025c01781f10dd217a42318fd30d3a0084110961b049a281406589c5022a19e407f854107be1e2c43183a50fd64b7c3eb40219fa638547d987a9004204540658055019d00867d994e7006a195c3d485dd03e217a470a86e9020e015433483a5007e20bc0a885bb0e86371c032853502f612840108a831176103434883c30702097414b82f5015100868398fd30d3a34cc6b58021071101f655988b2805f000c02581071c2a3ecc8398025002e025c017822108c63f4c05d81150196488c4fb8a01127201f4067d073244627dc67285e3020e34241d2803f105e1d0c74389510f9a0f8c1f282f90c5501f64e085e31a1241cc3f5805500fa4b7c3d58595088a03f42d887d707be0fbca2285410aba45e414b922b0146062c17a80ee8177074406783890175033e518802f0442491c07f829707be1e2c72180bb874a1fac78881dc8167350c5fc40858f52177432b8189240201241c285bd193e51fc03a81b7019d012e0ff8025002e000c04b804b178a02146378e53188617a418787a910da01546198c750d3a1d0c0598b8b1a9a238c4fb878912a22ea417a82a905e22f7c9f08431195102ce07f8e94810b012c63780970006005c012802f1ca50206699824b2445012e02581aa80fb4b7c008860505d2091c6e3829c8097000c0128017012e361c189807d012e00bc18286e9062605fc1548cff01fe0bc49f08dc70372120c23f837f081a0d4a017c7a9005e0204059804b024602149f084712d8d02ce017863f10da1ea42ee853d193e1394216801105d2091a042d4e7037633747204081805e18fc43682a905e2412421681b91636091a03ec7eb19fe05fa012c0030e2e025c0128fb31c2a041c9f8807d03621c4203ec0970006005c7d98081044241cc0028a0513220f4c17b81071c2a118c7e9869d023e07c404180850f5601f2042c3df15a240b4666829681073f4c0e49072810341cc1e982f7020e385438b87a910da3f4c34e81b100fb01541d2803f105e02cc3a18672804b00940ca80251b0e03e2021cbef0f0e2f8a012c0810d26005c00180970bba1ea443680250086421c03e805503fd01f69df82f7061e0c143748fe10626020c19486570e860442021c0431b0e2f12021c0250006025c43687a901021a4c00b8d8718de2fdc65d8c43186621f41e989ff06622e2c43f94e70f1219a49cd8ba8804b000c04b886d01021a4c00b804318de0c3c5e28bf7197630cc1e985e3004a0cc426f8743021231d2012c30f07a621b461987a900aa31d43a182d31c3e032c5388b8b113a539c3f080251c81010e001863f012e21b43d480810d26005c6c3908706264efc7f082f70bc6010c198831d067a0f2c03e846108be1b2c0cf82db063621ec3c490612402012427284e1193e0044216818504de084c0f480ba808721b47f085e305ee0c4c3d485dd00aa0ca43a18a5f1c3e28c44fb80430f125adc2fd90610942032c042831a80870ca418988e31d160c6c265804324020db2084c7eb25be18c2076cd4517c5020604080ed01f3394c63740ed835602060ff80810006025c43687a9002e015401a8083038a2f12041c083061e039e5fb8b8b23e230ca041c25501060bdc6c38def06260c1418d8fe1072a0ca437480cb0e865004169895326b613641e883cf142607dc33840839b0e4efa040c097000600bc0ff407d937a26e44a98d2d10f61d8477f402f8c7e17746fe8737037239046e3802585d20f5a00bc003012e005c017802520e63ecc9f88005150626ec1e982f71c2a342404b80170f2a000c38b807d01021a4c2c486bb1fa6371c4ed8331079a10040b9841301ce3994899851328a20adc78d4081802e48fc01290731f6600144c88e15012e1e540018081052e4d7400880970f2a34c407c4081a3ee2d0a03ed23f20e64fc40028a83137626441e98e150f2a1d7c88c81f128220a5c21095dd20562d0c08a80f702120cc41e68d5b0866363c1598082804b025c00b8003004a053c0ff402f82be1e5491f807d01021aec0788dc7005e09c4008408180fa48fc04080ed0f2a03e637c813880fb48fc0a787950bba01f4078884505c60bb4908850f099101f62ee80f90096184403e40f983aa4f0437c80f9042e06420afc795247e057c017801101021aec0788dc704e1020691f8795002203b404087951b8e1d34426402f829e03b43ca85d50df204e435d80f11b8e211401782a304f104e609c817482bf177432b868b00fb143c03e414f8f2a48fc0a781b902bd)) (q (ReplayFast.packedGroup 6 0x2dc47808b8e80b3354c5cc4053970a3c045d1404b809613dc5d080531bf63062029c1bb0bba195c01a8ca300ca0b3423f404b808a025443f40458376177432b803529ce328c0328703263e146c8fd404188c6000c00b80230002007401b86d10a2208440238041008a1bac910404789ee4ca2022c6c1008a17a4608948b16f5011652f8991140a21fc3c38c1117961a045bb4003802e008c000801d006e1b4404b846304aa000c1828fe106420ca483f82f50d2a1b648e6831b008a03ec1894045860a1b641908def0e86354c796888120c2102c20687ab05e20e5c0a480b10b160aaa001c0170002007436880970006207c55c9023099621f4181805306b200ce3858fb68007005c2318023000621fc0198d890561000e04b80010da200dc0228003008e1cd434e887d11ae0ebc0298872808f21f446b833f06060d641d7805316fe1d0c2f48e5e808b362462b404197e230b409a91748067362462a40038f560bc41cb8efd1b8e06d435f862900050096839889d14e2268c53c8a4927e20a5c68481070e8614743f8815d0be217bc20e85d704ca0ed433b87d080471134000801d006e1b44192843f08c6005c12a802320e607c40bc83a5007e4fc47e9800507a61a745028a2713fe227408a8a7714e2381401289fb12a6270436b90ad1d2e1d0c33d8ff31f6e123427e8de70e35008e00091dd0002005c04b80230626354c7799060804709cc011402f9706354c5b640259c0a0e040dd83d88047000c3d4887d10fe235c19f8789173a0bc4703870d1c09005e0198000801313847ee400390fa21fc46b82768003019c0008003061e38546068edd17bd000e000806708c600bc00b800320e63ecc1e68fd303e21df4876400383fe00060338017005e118c12a8025012e00041878e15178a310c6198bdf0d3a000c1168b8b1a9a3084079850d11c6280431089390a0a0b92001c001178a005c017846304aa019c5ef8c331c2a310c02083a9012e00943ca875f000603fc0c38ba918ea002436b94e71cd500265d4830f05ea38540b3869d15b600245028ff31f6e37ec07a84cb184217740ab84a11d2e5adc4fb874b1382123a004c69d05ea27144f6917f004500060338463005e005c000800920e63ecc08a8fd303e24c1c14b400990fa012c46588af210e0c147f0831b06420bd407980cb1d3a489c7bd869b140a34cc6cf83510806073c245823b0a16011a000c0410752019c00b802f08c60954012875f0006025c07f8187001241cc6848fb31fa607c414b805907be0e9417a869d0dd200040b38093004626445028a83159213448a680f7008a1d2c0688fc5084e22ea022c69d12a65adc5098a77095219ec44e814b07c6196a011c69d1ad6098401183e31139000683982f503e21ba4684810f089a0884a73800112ce26445028a83008a1d243a5806311760ccc6d2880f01a1018e3a5874903e21ba4214842700c61654334406381a202d42944045a0e61a74684895312fe284c53b8d3b03ee19e444e854907ca0f8c257806308d225f452089cd12021e3c25580450bfe0fa48b740018d3a0bd46998d6b138a09844f6889d03ee19e41f283e305fe0004324400984aa025c3ca875f1b0e37bc84383051fc20c848308329001237ec18340098dd20bd427d85dd0cae00d4349811101261d243a58099001228144ea8fb90926132c1338157142612849bd404180ce118c0178017010e01041988e31213221f48398fb3079a3f4c87681f0810f020c06986c110fa232c0444041812e000c012804100ce1b0400b802f08c609543ca808701760c3c70a8bc5188630cc5d48bf718ea0f4c34e80052166059c50280c51bf630842ee94e70dae3edc265815709423a5cb5b89f714021d244e0898d03ee0c7a05dc6c104aa02ec07190731a123ecc11083df27e23f4c0f88297074a0f4c210869d0dd216447c2816713f6261c84a8a97063d038e6c38155060d02ee36082550bba539c32b80350dae1a4c05d90731a123ecc9f88fd3052e01641d283d3000a108444e859115060e6c538909511761d2c4d189c1059502ee36082551b0e37bc84393bf060a3f84830836106420ca41538093022226445028a830e921d2c5a193191b4a0802043c0970006009402080670d82005c017846304aa1e5404381b326520f2420680bb061e2f146218c3317be2fdc63a8c210d3a00144c88f3b03fa01ec0ef83171306262c4d18e1f1a76416c12f81428177025c1788795072e069c994840d03660f24043823100821b0412a875f01de02ec8398d091f6608849f88fd303e20a5c07183a5000a1a747c28991140a2a0c1cd8b43229a22ec3a582c1041d02ee04b8087119602ec7f040efa652103404b804110fa41cc7e981f100b204ba05dc137210d019e231802f004a005c04b80bb066203bc03387951b72321c671827d213103be43e81f080cf019c18782bf1c29019e04b8ff120e63ecc1e687771fa607c46eb806714ee201422d8a812045039e21d8bb28177118c0178097004a000c05480ba81a70c3c0738bc481771e5491f941126ba408c0d4801109da16eca0587370e7e212c0c08dc6815314840dd8381271a1e5491f80110ef6408c2ea822309da212c6578dc701a62672025c04b1196421c17a832081130c3c1b0804b91960c1418d8e9f064100be04b8025002e000c017833110da) (ReplayFast.packedGroup 6 0x361c9963680130e4c0804003800200f400180091f6638540ac8fb3000200f41a581db022a0d9c1ef86c30f56046c154801310da01347e990ef1ece032c720801100ea033c2ea80f12ca900260018001007a0d2c00481db05a200345e29087177a232c5dd801310750036000834b0006002401e81db05a20dac149831b1706232c0068013003735145bb40138bba18fc67f804103961d64092400d8002000c004803d0696076c1b58b80801309a401e4003800200f41c980031f663854029800d022a0d9c1b183df079a0024009886d0e6a006c06580ce8027000c856839300a6003400490730d2e3ecc08a866314ee27ec8198710801300041a5803d1f6604541b383df06c60f34178804b0f5642b4839804508aa21b47e986a700ee077c064825b0432013433e80410c6a0414008855b001100360298003020e38547d990730726000401e800d00260f343bb805510da0142009c10f215a41cc192844d248e4fc49029121000a08c4211842515060dd49788525133500368568e1520e60e4c1a580131fa61a9c00683cd00a200fc4179265081a40fa006ce150726491c00693f1004a4812029c0030d85008e02086390c5a1e5c33e40138c7a37dc2dd867d001a114412b83de801b040c1c9924700c24fc2001c393000200f41928015089a008c0098003001a2a8c5e2908717722ef45b784170db60c9c6a289fb10da0b540bb85e3244619e42fc8117018615ac24480270e3a12ac3a38a25138e022c16b400d8006000400a8013004611341c9836b17162dfc18d8b8315361b6c34b886d05aa02046a28a2715061c748a3800c800700041a5803d0046004c168801505e2012c3d5886d000601340b290ef0cfa18b4a97862e8007000401e801505a201141a582f10096010400181050012156c027c7970021012e10a934a8007000c33e8634808b10c4236404189c213949d5963c8027000400a8393007a491c0098bb9177a013c2e7883a8027000401e8015248e040c0018013021e008c1c9834b00d2173c01280ad00820c3c1898653060d01060008015089a0e4c34b804118de2fbc1f08c2b07b6448436d8ec905ee178c26f8a71086e13e40cb40418d2e0e4c07680051506351461092bf253200be0028a83144e4444006c00d00bd009635682f10f56040c33e8635207e4eac2de84eb0b5e213c6e38153070d008e5dd803900260e4c14240138002005401e834b0231000e00a8393007a42fc030806917590006000801d0da2025c0018013079a009440f87952046132c011804103e241cc38290ac8047025c01287950002207c01b8013007e0e9400e817900061b4490e8d31005e011408a822120e61ddc1e68d09068242b40118c9b135e1a5c0d6874b0e9229f406380c11b36463c29b88fb0b8e39c4215402f812e00943ca8d310002207c017804594c6481a017c10f012e00940008613098607f4009907300061ddc1e68037007e0e9400e81791a121b441a08c9b135e29dc74d946f052e118c94b83351fa60664052914b013a42542798926804b004c83980030eee000401b803f074a00740bc86d1012e041c3a1802503e217a44a88a7110da0062012c001012e1b4400e8003002600dc0bc83a5020e1d0c0128023042201140414023a0e61ddc01140258002004c83980030eee0f3401b803f074a00740bc86d1005e0844a3393f1052e0094002840f0d3a264473791eb1fa500be000803700260e94083874320e6000c3bb801d02f21b4404b80238682137c38840138046004c000881f012e1e540174041903e00be9ab81a28027004c00080230006007401b86d1012e00bc18e830506520a8418985e90e86297c6a1895113220c1c4c185dd10da3f846a9887d20c2501c98f8041063605b471984530775010643687a90bba195c0248dff0e6e327c0db842c805f004c0018001003a00dc368846304aa00bc0c9804b087e21f446c87db07f22fec5fe8bc916ea1d0c681402f8002000c00e804110fa180c01740418002008c10880230cae177402080130002000c02983570e065992020c0130046000c04b8053010a010443e405390fa23641dc8d531725010646c802f81660ee2009c00100461c046a38001003a000c020831d004611049df83cb054200dc19487010da2025c189874300a63f842f18e1f05a6350c4c180cb060e0c5c18d87a9297237fc0ef8013036e00ba029c001159e008a020c00100461104001801d0da20104022804b90fa23645fd8be123e22dd2022cacf0001010600080230e02190c8b940338d2e309a017cdc71f0e01d2011c003002f0d0443e40038002007404b8023002e000c0f88297005e074c36885e9006e0e940bc810714be2644019811507ba0474110851107bd00ce0838037074a1b4402282210b8a011c1ef402f83e241cc36887ff005e207c55c902327e2132c019402f8da241cc856869703e217a401b803f074a05e4083874312a6284c53b8411113a15141f1886d031d000e00b802300020074001802f060a0c8402081d30625010636885e9054200dc1948a5f1322350c1838511008a418408e831a805f000c00081d30006005c0118001003a00dc36884630082012c0178c3b18562f5c5c18ba10d3a0bd406580f311c63aa411b823b15a900be12a80530e86016403182f51aa600bc4bf8b97019634ec34e8e9280c7))) (q (q (ReplayFast.packedGroup 6 0xc2c7c5401f9fa6000401e834b001a06ec9c6800f1f661fac0138a051506047c07593f1003e22d4402818c804f3424839800504f603ac9f8402583764e3432781cd0282004406e85d51636371ca9c40218012006c001801303e2041c7d9907310da00d47e986930bc200849f883d3040a0e9401f87431c3e1122010c009003621b400980030042058200dc6c3002700240018001007a0d2c0098bc5210e2ef45da88cb004a0b4401582f1004e046c15487ab05b25a8c00d802f24be1034240847b055606e41798cff1cfd00be000834b007a00ac16882f10552006c08d82d9210e2a145418a3307fa2ec44368cff02661f846e382ab00b606e409493aa804b004c5e290871196000c5de8009000200f40128fef004e021441d402780262eea012c013178a421c4658bbd001200040068a6b001d004e004800300020dac0348235001a2e0c5c5800106d601a411a800d06362dec178803d0696232c009811b05520b64403801b083e28c454183fd24be2ddc20682ab19fd006e2188932802700041b58069046a2e04006c2f1000200f499481b303764eac05585d50f5600e43278b1b0e82019442840098006000401e8393001241cc7d98e15020e42b40f8800d022a0d9c1b183df079a1b0c4368fd301961a9c7498dbd13ee4fc469682532dda0e92006c003001241cc0068013079a1ddc436817c8027003400180090ffe07c485681071c2a3ecc8398393000200f400982210036003c02e878b004a0e94417812a804b4fc48398001007a21b47e986a72c36342c164401b820e13548569073003600fc72b871080371354226810f215a41cc4368fd30bc21a9c1268253135a239c18a80cd27e2109421186651d85004e006800300121ffc85681071c2a3ecc8398393000200f4009805d27e221b47e986a700360e94417823d06163b2200dc6a701d60b240258a82802713ec226810f0ffe42b470a907307260c94118886d08ba0dd47e981fd13421a9c50787931e1e0e9412993f107a600bc40983fe801b1b0c004c39300122ef441d8001000600245de800d07262f145dd82d10f5621b45da8bb91ff2421c5518015089a09b41e282d50d4e21e419387a708b629d43b2861a801b0e4c41d8393178a2eec5dc8001002a113443684fb176a3fe48438aa300020d2c1368bb311ce1a9c43c83270f1227ec22d8b8d23c23a4c30f861b21f215c405f80e90eca495438f40098006000400a839306d600340048b7b16fe2e2c5c1801b0dbe00041b58a9b0636004c16c8569150a2a0c22d8d6b1f9623fc0478469004a21b42f082d4804b40a414f861a802713ec36f800106d62a6c18d80690f560bc4226803d0fd621b416a85e104121a9c19b9147034200bc22a4009801a00040018015072600f44368025004e5474034836b089a0c9400484310e6a010c00983ab060a0c4c183832907ee4fe2021c3930159004e1c982090d4e004c5658c3b183252a46348f17121a0cdc27f8a751cae1eeca00401380862a0c009887880871a9c6998d6b148a012c0288d071136097418a8e930bf6180461e8c112d5a215c2f284a9089e1f4c3c3829b1fc5009e00687eb004a000400a80690f560bc496f8382804b000401e8003002a00344368393004a009c1878c6f18ba30cc2028e7718ea08243a1895312a229dc4fb889b062a17ea013c001007a000c00a800d004a01a422e81fd09f621b41c9804307560c1483f83131fc211941ca832907ee2a145448743205227ec5198a2b0ee60be418682fb056a135c01385fc80870004034803d0b6a005422e8215001a1a240018025050207f402484fb10da1eac1788393069601142188735021a014c0258a271506010c370822a80a70efc48193e10a760392028cd6b0e9d0116000836b002a11340018393008a2b2c62a8c3b185652a45f7835b04120cdc8a3802e808b00041b58015089a01145188a8300a22b0c61b8beb18ae3afc61388e707a61d0c92f8e1f14e2250c47f81210ce101469788051257e3f0429489d300a61b7c2b494d7005d014e61e8c230e86364c7c084912de501465f3856917e10116073800517d6575c5f894dd041240a2012c06908ba08543d582f126020124344886d07261fac022830f18de31746198405188639dc01280eb009608345028a27212644e411280e90996170c03c8538804b310c187821521762fdc01280052de621e41068a050ec644e2022c7eb00d21eac178930100921174344886d072601146f783ab060a41fc1898fe107ee01441d480eb0d2a0b24542833710b213c2028cfe11bde085417890bb277e009417b86951e2e0cdc94a81450ec2401c51340458fd61ee427d806910da1eac1788369072601145658c55187630aca5482090d4e3c5c19b879114ea05148a38a3b144a29547a88814808b01a42268393064a01141d4873501d61a740258a0515060b24762822b041630dc409819d00ad012e6998d07010101163f5806908ba08543d582f1260201243448393217621e400582f7000a289c54180250456010c10587610eca30dc61388b12801010e10686970289009604f8cfb00ea156465781a480130e4c004887904ee010c0028a05144e2a0c7e0801318763064a548c6914ea451c40685291252442c281928502d61c82009c787182215a460d400d800201a400a8393007a00e400684b90509) (ReplayFast.packedGroup 6 0x1bc35b9112801300040018021069600540048b171c26190c0dd88cb03ba0ba424184810792444c206834f233d013e00f8a4e803b2ea41b98b8a802b00040018021069621bc004801d009e4a44465800d00a258dc34e82f10bba412467f8015100a01f493286d7081a1a44a5c4051979a0d7c5bc404f8002190c0dd93291aa2112c88985db139e467a00ec009000600841a586bd009e0074948800110de0cec726401d80021af4027801d297233fc9d393b101e1013e00085991aa10026000886f0012319a022c02502c6003e000861501721a32004c0030002232c437801b10f1000e0008003072621bc00780408007000c00f800a800700044378c6700020024001804f10de01141c9844d0042314c1068697001a2b1c1938c39170227ec22d8ac90226488c614404580020e4c022404f800221bc005800110de314c000886f18ce000443783932c6e0004001839310de0144010834b001a0f143d9804f18720154018805280ab1b7c1c9805714ee29c453d89fb08b634b45158a7514ba1a9c1be405380e61fbc09d93a2809f00043d9800310de0e4c0288021069600341e282f12226013c02b8a7114f634b45158055093a101c09285c30ba64eac029847880ab0034178839300aa1a4c1d3830102f6056c06b86d70289015ea508a1880ab0e4c00080d902ea2d9c36b8b46809f003402a855f009d0156000813b00aa03640ba8b6715fe1c1a02ac797074e0c040bd827f01ae4c743ef4053833e1c8439186df2b650146000804581be58da011cb9d06ba2f4a001c0030046010600083930739008e000886f00060e4c007c0db2c6d000e000800310de002e1c98a4e800700040058393004221bcb1b80010f2e010443782f107260d2c3d98003001a00cc629800f294e00b450c8a711a5a27046338d611c4e1b6c09f809d14b9003e01187e10d32003a020c00113921c1a011c5d31036213a007c0010fc23f647c783fb14f628ac6338d610db6103438e819f08f9000e00085cf00821ecc27d886f0f2e0e4c1a580230cfa18d400885950ba6003c02888050b72000c53880af1431000e6298d2d294e0e4c0228a7713f6319c001800119ca33cc69686131f82339c20684230d662b04a78852913c612140fe89d309b61dcc6348c2b1cda0eb4132876f12a10146000800f05e2213c2e0832f0b0a156c30a9641016d0116016839322c6286444c83f10d4e535c35583d51f822adc022400f9036003a025c86f04b10086010802a808b10ac338867e804300044378020806b2364601402187ce0ce401a8021058a010e0e9809080671a740194039902e1d6a01ac001004200d42ee80390086207c2aa81c30f020b1a021c03903fd00fe000821d06f2089a01cc0350042074c01c403da47e412201cc01f067100d600b84670e260082017c00104e6036a010c0210057007c12c4021803e0f9c43f93cf00420cec28880279b12314a012c00106ee01c40dc86bb2426066c9d5402185ba007e4378000803b1af46ce401ba79e0cec3cb809a8033000409380158fc200b496f885080270e4c43d400f8abe1702006c871000100261848000800b103493240039ae62ada000c001000600140048001000a00f41418002800b000c000803d0a42003c0028f230c1a3eca002c001007a000c0028521069602a40dd8039271a091432781cd15a2050406e923f002201d42ea82ef23261d0403295e8800b000c0008005002a002691f8526800b000401e800323ba00140008003007a510c0078fb306ce04541a580090f2a00349f881af27fe05a4410807f195d00360028001000600f4a218fb31c2a0e4c90240098d8600160018001007a510c0348bb908d60004001803d288601a4168834b06ca2eb40d793d927fe20841118caf09da408c5dd4003800200f400186d1006e007421f80050012106c11a8459079a1ddc1d2803f27e20d8c3a1811528ce07c42f48e1f14e210bc00c4009800a000c000827300790016000803d000600dc21f801d0da2003400480150836116422883cd0eee0d040bc90ad074a4fc41ef83630e86001408a8a050026088493481f1071e137c7e9401386824ef40fc400d8006007401b86d1000200f401c94a70012005420d8451079a0d0432c817907be0d8c53b8115071e07c42f489528013000401e800306961c22001c001007a0d2c00480131f66000c08a836706c60f7c1e682f10036046c15487ab0732371c15581b9275602ac24140038006004c0f881071c2a3ecc8398009000200f4192834b021e00342288331079a0f7c00d8085044213544368fd30bc2239c00f83a5007e1d0c6708a7714e2116c519879b1a5a4d3c6c982f90a9a497a00fcfd30bc2088447384d5064a1fac00f8a0515064d3c08f8621014e03a49f88eff100a204c1a281d90a560854051401f9a1241cc002827b014e4fc2006c003002607c40838e151f6641cc0048717000200f41a5800d0376003c9c6801b0042088456880251fa6007c0158d6b000a4fc4218810d08fa009c1e48011007e04a444e402b8bc21e2c26a89d9140a28c489c84d10de622ac3b8820304722322013c001069600f40dd938d086211f41f7801125be111200fc003002607c4000834b007a002400d800d00422b440128fd30bc2041c00782210f16135470a8fb320e6007c1d2803f105e1d0c7458cd91462)) (q (ReplayFast.packedGroup 6 0x2463388cb00220014006800918ce232c0058003002a003a008c00710f9002e58b887c800b007c00080090006001455c8211006e0d0421f8b0a800b002c1988c031bc20012005c001000649ec19c80092aad00160048b808003007c12c800100260f9a000c00b06764f3c00180010a220012000c00b279e0bc4001801504b20034614833b0f0a000401680111872007400c8f6b0072201420686050b7e16e463388cb025e02bc932401180164f3c00180150676004400c8039052a181200cc0090081004600593cf00060054004802f0862006c0df802a8003002c9e78009000600441c98019000200760018015001210c4a228b67004d0066004800300164f3c0088393002a087c000401380120092005c01f00160962008d1c7002a0042005d41f0016000c1088ab90045003e0048003288a518401080b925d20062005c0090016000c0078037087e5612007c00b0012003c465801d10fd003e527800b801a507c0078003001600dca0f400f8006002400a800f006610d405c80350062006400980371e8e2302008c02905e200440dc8fd9087900061ce8000807317240004035a3da0002019cd65000100c6b3e8000805f0fd4000402b9ade0002014cddd0001009e6ae800080430ddc00040198646000200ac3eb0001004e0f68000801f0e2c0004009803e00240018211001200dc001843f0031002e21f883e8013007c007800903d6002a004c009001e0cc400a958310f9003e12c80090662003c00488790042183a007c00f00020dec009400f801e00243058026801f00ac00780198012300c1568c52801f0004007800910e213ec198810f064a4ef46148ac710f2028461c8a051506319c12a820b04561ba459b85a70586006447c400f84b20024198800f0012183a007c001001e0024198837b0051003e004800f0662183a007c00f00570024198802990f2008600083910f0a2d4c19d400f801e004e004883e801f000400488710f664ef401f85b5185230e4a508c670662003c50c833114e234b462992a1055d003e0018147001e0f04206801125be174c2af884b01ae03643f086d719f9003e000800307920fcc2ec8003028e1fbc01882491096035c34988050dae3b22005c00f0013000443782590002000c01082410026002c0f5800906223934709400b8002000c010824101b6217c188800a80430964000800307d60e346a88005072621c406f873500125284629833b0042178c0148a1918ce0a3c53840298002178c00183eb096a00e414787e114e24d4a010c00100060fac06f8871071a35440028009067648fc0158c5329421e141c981e1112e29dc53d845b1456319c01094ab182e3bc41cf402180024ebc01d80d50179004e01082c50002000c010824101b6217c18893cf002500860008003071a0fac6a88467000b000417883eb1aca10d4ad84003800221bc010800500060092011c34110f1000e000886f004200140018045004607ac20a4023804200140018045006a008400280032b06005643c878500d64f3a001c021000600143054003802a35f40014015802a00141a08003029a58da00ac25918a6000400186330da221c412a8033000a3fd453b89fb185217e4250845b00921ecc2da80110ba614e42658682800b007c0108015000a007c12c8021002a000c0118273005e07ac43c911d0051008e0008015004200f406d802303d63e6a01ec003087200841a584e6802b00044378021007a0054aab403d8002037c0018043008e21bc19d83bd10f1005677980038002008400a800310de182a001c001000600540108b1701b6384c02588cb10f221bc0f540038002000c010834b0f3e0bc40278051007a0134096827480a30004178879f1aa2444c91f858a809f007c01080152aae000c91f804f00060bc43cf858a809f0004001801f002a013c010834b00a200ac3cf911300a60cbc0ad861503da537c03d81310436112c23e40538002444c178884f01c2023497c82871ade06d4ab3807480a30004178879f00723f640da8d99105a112a027c001003e005406d8021002a555a025d06106ba0c8201dc03b02dd00ae0f38000802b0004437802100560d2c001912506620052015c00110de319c001944310be07ac7268258802b217c0e040038002000c00a886f0c16008200ac0030662013c0008003004200544378024802b000400a800306f6007c19d800e802b000c01080150056011618e836f20c100ae0108003002a07bc198802b27ae003443c804506de1e24602404597262e749508b9680570004010800700da111c90f40158002012c00080030056003400a402b8002000c4378021001e0cec9de802598060dc45c04015802a21bc198965914ee29c422d8d2d18ce0d2400c8c55185630ec9508c0480331d941cf40158006003e198887880130e4c43c40038056000c00f9422800b2e7c1b98b8080070004010886f0006555c000800310de036c0074003800221bc0048003000a319c000886f05e20064465800d1c9a1e1419d8f6b100a30a461c86e900f9003e19d941e800b0004437800318ce0004010834b10de0bc400c88cb001a58dc8248cff100a003c34980050d21003e0009049100a33fc00a800f0b0a00942e493ab0df20112012c3c9113229c469681711165003e00080252c3a003c37c93aa802b000417881bb1aa2) (ReplayFast.packedGroup 0 0x7c361801f04b2007c00280010012000c0058ab90422001c00b400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h79 h120 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2794 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3715,Z903,Z903⟩,⟨Z1523,Z4094,Z1523,Z1523⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3077 u44 44) u59 59) u188 188),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2304⟩,⟨⟨Z504,Z3353,Z504,Z504⟩,⟨(R u57 Z1232 57),Z3957,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1803,Z2414⟩,⟨⟨(R u70 Z674 70),Z3560,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1407,(R Z4025 u50 50),Z1407,Z1407⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2838 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3756,Z937,Z937⟩,⟨Z1547,Z4112,Z1547,Z1547⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z3906,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2337⟩,⟨⟨(R Z553 u44 44),Z3415,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u122 Z1314 122),Z3975,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1832,(R Z2460 u44 44)⟩,⟨⟨Z745,Z3585,Z745,Z745⟩,⟨Z1423,Z4042,Z1423,Z1423⟩,(R u7 Z1973 7),Z2681⟩⟩,⟨⟨⟨Z161,(R u120 Z2892 120),Z161,Z161⟩,⟨Z975,Z3799,Z975,Z975⟩,⟨Z1575,Z4130,Z1575,Z1575⟩,Z2255⟩,⟨⟨Z424,(R (R (R Z3259 u123 123) u125 125) u128 128),Z424,Z424⟩,⟨(R u7 Z1129 7),Z3922,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,Z2361⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R (R Z1370 u89 89) u123 123),Z3991,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1852,(R Z2487 u128 128)⟩,⟨⟨(R Z789 u79 79),Z3620,(R Z789 u79 79),(R Z789 u79 79)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4060,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2005,Z2706⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1017,Z3837,Z1017,Z1017⟩,⟨Z1610,(R Z4148 u50 50),Z1610,Z1610⟩,Z2272⟩,⟨⟨Z468,Z3317,Z468,Z468⟩,⟨Z1191,Z3940,Z1191,Z1191⟩,Z1774,Z2389⟩,⟨⟨(R u6 Z635 6),Z3501,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4009,Z1386,Z1386⟩,Z1895,Z2595⟩,⟨⟨Z847,Z3661,Z847,Z847⟩,⟨Z1497,Z4077,Z1497,Z1497⟩,(R u57 Z2067 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2818,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3721,Z913,Z913⟩,⟨Z1532,Z4099,Z1532,Z1532⟩,(R u122 Z2159 122)⟩,⟨⟨(R u71 Z309 71),(R u122 Z3094 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3885,Z1057,Z1057⟩,(R u1 Z1647 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z522 u79 79),Z3375,(R Z522 u79 79),(R Z522 u79 79)⟩,⟨Z1269,Z3961,Z1269,Z1269⟩,Z1812,Z2422⟩,⟨⟨Z682,Z3568,Z682,Z682⟩,⟨Z1411,Z4030,Z1411,Z1411⟩,(R u70 Z1946 70),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2843,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3760,Z947,Z947⟩,⟨Z1553,(R Z4116 u50 50),Z1553,Z1553⟩,Z2205⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z3910,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2342⟩,⟨⟨Z558,Z3425,Z558,Z558⟩,⟨Z1327,Z3979,Z1327,Z1327⟩,Z1837,Z2465⟩,⟨⟨Z752,Z3595,Z752,Z752⟩,⟨Z1428,Z4047,Z1428,Z1428⟩,(R u7 Z1978 7),(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z187,(R u120 Z2904 120),Z187,Z187⟩,⟨Z982,Z3806,Z982,Z982⟩,⟨(R Z1585 u79 79),Z4134,(R Z1585 u79 79),(R Z1585 u79 79)⟩,Z2259⟩,⟨⟨Z434,(R (R Z3263 u123 123) u125 125),Z434,Z434⟩,⟨(R u71 Z1144 71),(R Z3926 u50 50),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1745,Z2366⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R (R Z1374 u89 89) u123 123),Z3995,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z798 1),Z3633,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4064,Z1481,Z1481⟩,(R Z2034 u56 56),Z2713⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1616,Z4153,Z1616,Z1616⟩,Z2276⟩,⟨⟨Z474,Z3321,Z474,Z474⟩,⟨(R u120 Z1198 120),Z3945,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1780,Z2394⟩,⟨⟨(R u6 Z647 6),Z3510,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4013,Z1390,Z1390⟩,(R u6 Z1909 6),Z2607⟩,⟨⟨Z875,Z3668,Z875,Z875⟩,⟨Z1505,Z4081,Z1505,Z1505⟩,(R u57 Z2076 57),(R (R Z2779 u50 50) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z3735,Z923,Z923⟩,⟨Z1536,Z4103,Z1536,Z1536⟩,(R Z2165 u105 105)⟩,⟨⟨Z315,Z3173,Z315,Z315⟩,⟨(R u6 Z1073 6),Z3896,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1655 1),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,⟨Z1275,(R Z3965 u50 50),Z1275,Z1275⟩,Z1822,(R Z2432 u79 79)⟩,⟨⟨(R u7 Z695 7),Z3574,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4034,Z1415,Z1415⟩,(R u70 Z1951 70),(R (R Z2670 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2847,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3786,Z951,Z951⟩,⟨Z1561,Z4121,Z1561,Z1561⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3231,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z3914,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2348⟩,⟨⟨Z564,Z3433,Z564,Z564⟩,⟨(R Z1344 u59 59),Z3983,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1842,Z2474⟩,⟨⟨Z761,Z3606,Z761,Z761⟩,⟨(R Z1450 u61 61),Z4051,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1993 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R u120 Z2909 120) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3816,Z998,Z998⟩,⟨Z1590,Z4139,Z1590,Z1590⟩,Z2264⟩,⟨⟨Z443,Z3270,Z443,Z443⟩,⟨(R u71 Z1152 71),Z3930,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2371⟩,⟨⟨Z612,Z3485,Z612,Z612⟩,⟨Z1378,Z3999,Z1378,Z1378⟩,Z1879,(R u122 Z2582 122)⟩,⟨⟨(R u1 Z809 1),Z3644,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1487,Z4068,Z1487,Z1487⟩,Z2042,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2982 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3873,Z1034,Z1034⟩,⟨Z1624,Z4159,Z1624,Z1624⟩,Z2285⟩,⟨⟨Z481,Z3328,Z481,Z481⟩,⟨(R u120 Z1207 120),Z3949,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1789,Z2399⟩,⟨⟨(R u6 Z653 6),Z3517,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1394,Z4017,Z1394,Z1394⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z886,Z3689,Z886,Z886⟩,⟨Z1511,Z4085,Z1511,Z1511⟩,(R u57 Z2083 57),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2834 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3746,Z929,Z929⟩,⟨Z1543,Z4107,Z1543,Z1543⟩,Z2185⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3180 u58 58) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z3902,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),Z2333⟩,⟨⟨(R Z549 u44 44),Z3388,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1292 u58 58),Z3969,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1826,(R Z2456 u44 44)⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4038,Z1419,Z1419⟩,(R u7 Z1965 7),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2886 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z959,Z3792,Z959,Z959⟩,⟨Z1567,(R Z4125 u50 50),Z1567,Z1567⟩,Z2251⟩,⟨⟨(R u65 Z399 65),(R Z3236 u59 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z3918,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2357⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨(R Z1348 u59 59),Z3987,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1848,Z2483⟩,⟨⟨Z781,Z3614,Z781,Z781⟩,⟨Z1457,Z4055,Z1457,Z1457⟩,(R u71 Z2000 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2927 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,⟨Z1599,Z4144,Z1599,Z1599⟩,Z2268⟩,⟨⟨Z454,Z3277,Z454,Z454⟩,⟨Z1158,Z3936,Z1158,Z1158⟩,Z1763,Z2383⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3493,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨Z1382,Z4003,Z1382,Z1382⟩,Z1886,Z2586⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1492,Z4072,Z1492,Z1492⟩,(R u120 Z2049 120),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z3877,Z1043,Z1043⟩,⟨Z1634,Z4166,Z1634,Z1634⟩,(R Z2297 u61 61)⟩,⟨⟨Z495,Z3337,Z495,Z495⟩,⟨(R u57 Z1225 57),Z3953,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1798,Z2409⟩,⟨⟨(R u70 Z667 70),Z3524,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,Z4021,Z1403,Z1403⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z896,Z3708,Z896,Z896⟩,⟨Z1518,Z4090,Z1518,Z1518⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2790 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2804,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z3716,Z905,Z905⟩,⟨Z1528,(R Z4095 u50 50),Z1528,Z1528⟩,Z2154⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3078 u44 44) u58 58) u188 188),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3882,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1639 u128 128),Z2306⟩,⟨⟨Z510,Z3359,Z510,Z510⟩,⟨(R u57 Z1234 57),Z3958,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1805,Z2416⟩,⟨⟨(R u70 Z676 70),Z3563,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1408,Z4026,Z1408,Z1408⟩,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2839 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3757,Z939,Z939⟩,⟨Z1549,Z4113,Z1549,Z1549⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z368,(R u122 Z3202 122),Z368,Z368⟩,⟨(R u70 Z1097 70),Z3907,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1694,Z2339⟩,⟨⟨Z554,Z3417,Z554,Z554⟩,⟨(R Z1316 u89 89),Z3976,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1833,(R Z2461 u44 44)⟩,⟨⟨Z746,Z3589,Z746,Z746⟩,⟨Z1424,Z4043,Z1424,Z1424⟩,(R u7 Z1974 7),Z2682⟩⟩,⟨⟨⟨Z162,(R u120 Z2895 120),Z162,Z162⟩,⟨Z976,Z3801,Z976,Z976⟩,⟨Z1578,Z4131,Z1578,Z1578⟩,Z2256⟩,⟨⟨Z425,(R (R (R Z3260 u123 123) u125 125) u128 128),Z425,Z425⟩,⟨(R u7 Z1130 7),Z3923,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2362⟩,⟨⟨Z580,Z3452,Z580,Z580⟩,⟨(R (R Z1371 u89 89) u123 123),Z3992,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1855,(R u57 Z2499 57)⟩,⟨⟨(R Z790 u79 79),Z3623,(R Z790 u79 79),(R Z790 u79 79)⟩,⟨(R Z1478 u125 125),Z4061,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2011,Z2707⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2975 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,⟨Z1611,(R Z4150 u50 50),Z1611,Z1611⟩,Z2273⟩,⟨⟨Z469,Z3318,Z469,Z469⟩,⟨(R u120 Z1193 120),Z3942,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1775,Z2390⟩,⟨⟨(R u6 Z638 6),Z3505,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4010,Z1387,Z1387⟩,(R Z1900 u69 69),Z2597⟩,⟨⟨Z856,Z3663,Z856,Z856⟩,⟨Z1499,Z4078,Z1499,Z1499⟩,(R u57 Z2070 57),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2819,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3722,Z916,Z916⟩,⟨Z1533,Z4100,Z1533,Z1533⟩,(R u122 Z2160 122)⟩,⟨⟨(R u71 Z310 71),(R (R Z3103 u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z3886,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R Z2324 u105 105)⟩,⟨⟨(R Z525 u79 79),Z3376,(R Z525 u79 79),(R Z525 u79 79)⟩,⟨Z1270,Z3962,Z1270,Z1270⟩,Z1815,Z2425⟩,⟨⟨(R u7 Z688 7),Z3569,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,Z4031,Z1412,Z1412⟩,(R u70 Z1947 70),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2844,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3762,Z948,Z948⟩,⟨Z1555,Z4117,Z1555,Z1555⟩,Z2214⟩,⟨⟨(R u1 Z377 1),Z3219,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1103 70),Z3911,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1716 u50 50),Z2343⟩,⟨⟨Z559,Z3427,Z559,Z559⟩,⟨Z1328,Z3980,Z1328,Z1328⟩,Z1838,Z2468⟩,⟨⟨Z755,Z3596,Z755,Z755⟩,⟨Z1433,Z4048,Z1433,Z1433⟩,Z1979,(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z188,(R (R u120 Z2906 120) u128 128),Z188,Z188⟩,⟨Z988,Z3810,Z988,Z988⟩,⟨(R Z1586 u79 79),Z4135,(R Z1586 u79 79),(R Z1586 u79 79)⟩,Z2260⟩,⟨⟨Z437,Z3265,Z437,Z437⟩,⟨(R u71 Z1146 71),Z3927,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2367⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1375,Z3996,Z1375,Z1375⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z802 1),Z3635,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1482,Z4065,Z1482,Z1482⟩,(R Z2035 u56 56),Z2719⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),Z3861,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1618,Z4155,Z1618,Z1618⟩,Z2278⟩,⟨⟨Z477,Z3323,Z477,Z477⟩,⟨Z1200,Z3946,Z1200,Z1200⟩,Z1783,Z2395⟩,⟨⟨(R u6 Z648 6),Z3512,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4014,Z1391,Z1391⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨Z880,Z3670,Z880,Z880⟩,⟨Z1508,Z4082,Z1508,Z1508⟩,(R u57 Z2078 57),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3737,Z925,Z925⟩,⟨Z1538,Z4104,Z1538,Z1538⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3174,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z3898,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),Z2329⟩,⟨⟨Z530,Z3384,Z530,Z530⟩,⟨Z1280,(R Z3966 u50 50),Z1280,Z1280⟩,(R Z1823 u44 44),(R Z2433 u79 79)⟩,⟨⟨(R u7 Z697 7),Z3575,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4035,Z1416,Z1416⟩,Z1952,(R (R Z2673 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2849,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3787,Z952,Z952⟩,⟨Z1562,Z4122,Z1562,Z1562⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z385 1),(R (R Z3232 u59 59) u61 61),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z3915,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2351⟩,⟨⟨Z567,Z3434,Z567,Z567⟩,⟨(R Z1345 u59 59),Z3984,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1843,Z2476⟩,⟨⟨Z763,Z3610,Z763,Z763⟩,⟨(R Z1451 u61 61),Z4052,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1994 71),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u120 Z2910 120) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3817,Z999,Z999⟩,⟨Z1591,(R Z4140 u50 50),Z1591,Z1591⟩,Z2265⟩,⟨⟨Z448,Z3271,Z448,Z448⟩,⟨(R u71 Z1153 71),Z3933,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,Z2380⟩,⟨⟨Z613,Z3486,Z613,Z613⟩,⟨Z1379,Z4000,Z1379,Z1379⟩,Z1880,Z2583⟩,⟨⟨(R u1 Z811 1),Z3645,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1488,Z4069,Z1488,Z1488⟩,(R u120 Z2043 120),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z2998 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3874,Z1035,Z1035⟩,⟨Z1625,Z4160,Z1625,Z1625⟩,Z2287⟩,⟨⟨Z484,Z3331,Z484,Z484⟩,⟨Z1210,Z3950,Z1210,Z1210⟩,Z1794,Z2401⟩,⟨⟨Z656,Z3519,Z656,Z656⟩,⟨Z1395,Z4018,Z1395,Z1395⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨Z892,Z3690,Z892,Z892⟩,⟨Z1512,Z4087,Z1512,Z1512⟩,Z2117,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2835 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3749,Z931,Z931⟩,⟨Z1544,Z4108,Z1544,Z1544⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3181 u58 58) u61 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z3903,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2334⟩,⟨⟨(R Z550 u44 44),Z3390,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1293 u58 58),Z3970,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1828,(R Z2457 u44 44)⟩,⟨⟨(R u7 Z704 7),Z3581,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,Z4039,Z1420,Z1420⟩,(R u7 Z1967 7),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2888 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z967,Z3793,Z967,Z967⟩,⟨Z1569,Z4126,Z1569,Z1569⟩,Z2252⟩,⟨⟨(R u65 Z405 65),(R (R Z3237 u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3919,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,Z2358⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨Z1354,Z3988,Z1354,Z1354⟩,Z1849,(R Z2484 u128 128)⟩,⟨⟨Z784,Z3615,Z784,Z784⟩,⟨Z1462,(R Z4056 u50 50),Z1462,Z1462⟩,(R u71 Z2002 71),Z2701⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2928 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,⟨Z1603,Z4145,Z1603,Z1603⟩,Z2269⟩,⟨⟨Z459,Z3280,Z459,Z459⟩,⟨Z1163,Z3937,Z1163,Z1163⟩,Z1768,Z2385⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3495,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,⟨Z1383,Z4004,Z1383,Z1383⟩,Z1889,(R u122 Z2587 122)⟩,⟨⟨(R u65 Z830 65),Z3654,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1493,Z4074,Z1493,Z1493⟩,(R u120 Z2051 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3074 u58 58) u59 59) u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z3878,Z1045,Z1045⟩,⟨(R Z1635 u128 128),Z4167,(R Z1635 u128 128),(R Z1635 u128 128)⟩,(R Z2299 u61 61)⟩,⟨⟨Z496,Z3339,Z496,Z496⟩,⟨(R u57 Z1226 57),Z3954,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1799,Z2410⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z4022,Z1404,Z1404⟩,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z897,Z3710,Z897,Z897⟩,⟨Z1519,Z4091,Z1519,Z1519⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2791 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3718,Z907,Z907⟩,⟨Z1529,Z4096,Z1529,Z1529⟩,(R u122 Z2155 122)⟩,⟨⟨(R u71 Z302 71),(R u122 Z3092 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z3883,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,Z2311⟩,⟨⟨Z516,Z3372,Z516,Z516⟩,⟨(R u57 Z1235 57),Z3959,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1809,Z2419⟩,⟨⟨(R u70 Z677 70),Z3564,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1409,Z4027,Z1409,Z1409⟩,(R u70 Z1941 70),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2840 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3758,Z942,Z942⟩,⟨Z1550,Z4114,Z1550,Z1550⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3204,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z3908,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2340⟩,⟨⟨Z555,Z3422,Z555,Z555⟩,⟨Z1322,Z3977,Z1322,Z1322⟩,Z1835,Z2462⟩,⟨⟨Z749,Z3591,Z749,Z749⟩,⟨Z1425,Z4045,Z1425,Z1425⟩,(R u7 Z1976 7),Z2683⟩⟩,⟨⟨⟨Z163,(R u120 Z2897 120),Z163,Z163⟩,⟨Z977,Z3803,Z977,Z977⟩,⟨(R Z1581 u79 79),Z4132,(R Z1581 u79 79),(R Z1581 u79 79)⟩,Z2257⟩,⟨⟨Z431,(R (R Z3261 u125 125) u128 128),Z431,Z431⟩,⟨(R u71 Z1139 71),Z3924,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1743,Z2363⟩,⟨⟨Z590,Z3456,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z3993,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1860,(R u57 Z2502 57)⟩,⟨⟨Z792,Z3627,Z792,Z792⟩,⟨(R (R Z1479 u89 89) u125 125),Z4062,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2016,Z2710⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,⟨Z1613,(R Z4151 u50 50),Z1613,Z1613⟩,Z2274⟩,⟨⟨Z472,Z3319,Z472,Z472⟩,⟨Z1194,Z3943,Z1194,Z1194⟩,Z1777,Z2392⟩,⟨⟨(R u6 Z641 6),Z3508,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z4011,Z1388,Z1388⟩,(R Z1901 u69 69),Z2600⟩,⟨⟨(R Z868 u50 50),Z3665,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1500,Z4079,Z1500,Z1500⟩,(R u57 Z2072 57),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3724,Z919,Z919⟩,⟨Z1534,Z4101,Z1534,Z1534⟩,Z2161⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3890,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1650 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z526 u79 79),Z3378,(R Z526 u79 79),(R Z526 u79 79)⟩,⟨Z1272,Z3963,Z1272,Z1272⟩,(R Z1820 u44 44),(R Z2430 u79 79)⟩,⟨⟨(R u7 Z691 7),Z3570,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4032,Z1413,Z1413⟩,(R u70 Z1949 70),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2845,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z3763,Z949,Z949⟩,⟨Z1558,Z4118,Z1558,Z1558⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3220,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z3912,Z1105,Z1105⟩,(R Z1718 u50 50),Z2345⟩,⟨⟨Z560,Z3428,Z560,Z560⟩,⟨Z1330,Z3981,Z1330,Z1330⟩,Z1839,Z2470⟩,⟨⟨Z758,Z3599,Z758,Z758⟩,⟨Z1439,Z4049,Z1439,Z1439⟩,(R u71 Z1988 71),Z2689⟩⟩,⟨⟨⟨Z189,(R (R u120 Z2907 120) u128 128),Z189,Z189⟩,⟨Z992,Z3811,Z992,Z992⟩,⟨Z1587,Z4137,Z1587,Z1587⟩,Z2261⟩,⟨⟨Z440,Z3267,Z440,Z440⟩,⟨(R u71 Z1148 71),Z3928,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,Z2368⟩,⟨⟨(R Z602 u5 5),Z3473,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1376,Z3997,Z1376,Z1376⟩,(R Z1875 u5 5),(R u122 Z2578 122)⟩,⟨⟨(R u1 Z804 1),Z3641,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1485,Z4066,Z1485,Z1485⟩,Z2038,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1031,Z3866,Z1031,Z1031⟩,⟨Z1619,Z4156,Z1619,Z1619⟩,Z2280⟩,⟨⟨Z478,Z3325,Z478,Z478⟩,⟨(R u120 Z1202 120),Z3947,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1784,Z2396⟩,⟨⟨(R u6 Z650 6),Z3514,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,Z4015,Z1392,Z1392⟩,(R u6 Z1914 6),(R Z2616 u59 59)⟩,⟨⟨Z882,Z3675,Z882,Z882⟩,⟨Z1509,(R Z4083 u50 50),Z1509,Z1509⟩,(R u57 Z2080 57),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2829 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3739,Z926,Z926⟩,⟨Z1540,Z4105,Z1540,Z1540⟩,Z2181⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z3899,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),Z2330⟩,⟨⟨Z533,Z3385,Z533,Z533⟩,⟨Z1281,Z3967,Z1281,Z1281⟩,(R Z1824 u44 44),(R Z2434 u79 79)⟩,⟨⟨(R u7 Z700 7),Z3577,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,Z4036,Z1417,Z1417⟩,Z1958,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,Z3789,Z953,Z953⟩,⟨Z1564,Z4123,Z1564,Z1564⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z386 1),(R (R Z3233 u59 59) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z3916,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2353⟩,⟨⟨Z570,Z3436,Z570,Z570⟩,⟨(R Z1346 u59 59),Z3985,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1846,Z2479⟩,⟨⟨Z777,Z3611,Z777,Z777⟩,⟨(R Z1453 u61 61),Z4053,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z1997 71),Z2693⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u120 Z2911 120) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3818,Z1000,Z1000⟩,⟨Z1593,Z4141,Z1593,Z1593⟩,Z2266⟩,⟨⟨Z450,Z3274,Z450,Z450⟩,⟨(R u71 Z1155 71),Z3934,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,Z2381⟩,⟨⟨Z616,Z3488,Z616,Z616⟩,⟨Z1380,(R Z4001 u50 50),Z1380,Z1380⟩,Z1881,(R u122 Z2584 122)⟩,⟨⟨Z814,Z3651,Z814,Z814⟩,⟨Z1490,(R Z4070 u50 50),Z1490,Z1490⟩,(R u120 Z2045 120),Z2742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3052,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,⟨Z1627,Z4161,Z1627,Z1627⟩,Z2291⟩,⟨⟨Z490,Z3333,Z490,Z490⟩,⟨(R u57 Z1220 57),Z3951,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1795,Z2404⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1400,Z4019,Z1400,Z1400⟩,(R u6 Z1921 6),Z2630⟩,⟨⟨Z894,Z3696,Z894,Z894⟩,⟨Z1513,Z4088,Z1513,Z1513⟩,Z2124,Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2836 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3752,Z933,Z933⟩,⟨Z1545,Z4110,Z1545,Z1545⟩,(R Z2192 u44 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z3904,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2335⟩,⟨⟨(R Z551 u44 44),Z3412,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1294 u58 58),Z3973,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1829,(R Z2458 u44 44)⟩,⟨⟨(R u7 Z706 7),Z3582,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4040,Z1421,Z1421⟩,(R u7 Z1968 7),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2889 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3795,Z972,Z972⟩,⟨Z1571,Z4127,Z1571,Z1571⟩,Z2253⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3257,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z3920,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,Z2359⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨Z1356,Z3989,Z1356,Z1356⟩,Z1850,(R Z2485 u128 128)⟩,⟨⟨(R Z786 u79 79),Z3616,(R Z786 u79 79),(R Z786 u79 79)⟩,⟨Z1468,Z4057,Z1468,Z1468⟩,(R u71 Z2003 71),Z2703⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3833,Z1004,Z1004⟩,⟨Z1608,Z4146,Z1608,Z1608⟩,Z2270⟩,⟨⟨Z460,Z3283,Z460,Z460⟩,⟨Z1168,Z3938,Z1168,Z1168⟩,Z1769,Z2387⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z3498,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,⟨Z1384,Z4005,Z1384,Z1384⟩,Z1890,(R Z2590 u113 113)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3656,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1494,Z4075,Z1494,Z1494⟩,(R u120 Z2054 120),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1048,Z3879,Z1048,Z1048⟩,(R Z1636 u128 128),(R Z2301 u61 61)⟩,⟨⟨Z500,Z3341,Z500,Z500⟩,⟨(R u57 Z1229 57),Z3955,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1800,Z2411⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4023,Z1405,Z1405⟩,Z1926,(R Z2643 u113 113)⟩,⟨⟨Z898,Z3712,Z898,Z898⟩,⟨Z1520,Z4092,Z1520,Z1520⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2792 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z3719,Z909,Z909⟩,⟨Z1530,Z4097,Z1530,Z1530⟩,(R u122 Z2157 122)⟩,⟨⟨(R u71 Z303 71),(R u122 Z3093 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),Z2317⟩,⟨⟨(R Z521 u79 79),Z3373,(R Z521 u79 79),(R Z521 u79 79)⟩,⟨Z1237,Z3960,Z1237,Z1237⟩,Z1811,Z2420⟩,⟨⟨(R u70 Z679 70),Z3566,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1410,Z4029,Z1410,Z1410⟩,(R u70 Z1944 70),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2841 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3759,Z945,Z945⟩,⟨Z1552,Z4115,Z1552,Z1552⟩,Z2203⟩,⟨⟨(R u1 Z373 1),(R (R Z3208 u125 125) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z3909,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2341⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,⟨Z1325,Z3978,Z1325,Z1325⟩,Z1836,Z2463⟩,⟨⟨Z751,Z3593,Z751,Z751⟩,⟨Z1427,Z4046,Z1427,Z1427⟩,(R u7 Z1977 7),(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z164,(R u120 Z2898 120),Z164,Z164⟩,⟨Z978,Z3805,Z978,Z978⟩,⟨(R Z1584 u79 79),(R Z4133 u50 50),(R Z1584 u79 79),(R Z1584 u79 79)⟩,Z2258⟩,⟨⟨Z433,(R (R Z3262 u123 123) u128 128),Z433,Z433⟩,⟨(R u71 Z1142 71),(R Z3925 u50 50),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2365⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨(R Z1373 u123 123),Z3994,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1866,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z795 1),Z3632,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4063,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2022,Z2712⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1615,(R Z4152 u50 50),Z1615,Z1615⟩,Z2275⟩,⟨⟨Z473,Z3320,Z473,Z473⟩,⟨(R u120 Z1196 120),Z3944,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1778,Z2393⟩,⟨⟨(R u6 Z642 6),Z3509,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4012,Z1389,Z1389⟩,Z1905,Z2604⟩,⟨⟨Z873,Z3666,Z873,Z873⟩,⟨Z1502,Z4080,Z1502,Z1502⟩,(R u57 Z2074 57),(R (R Z2776 u50 50) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3733,Z921,Z921⟩,⟨Z1535,Z4102,Z1535,Z1535⟩,(R u122 Z2162 122)⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),Z3172,(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,⟨(R u6 Z1069 6),Z3895,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨Z1274,Z3964,Z1274,Z1274⟩,(R Z1821 u44 44),(R Z2431 u79 79)⟩,⟨⟨(R u7 Z694 7),Z3572,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,Z4033,Z1414,Z1414⟩,(R u70 Z1950 70),(R (R Z2668 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2846,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z3784,Z950,Z950⟩,⟨Z1559,Z4120,Z1559,Z1559⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3221,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z3913,Z1110,Z1110⟩,Z1720,Z2346⟩,⟨⟨Z561,Z3432,Z561,Z561⟩,⟨Z1334,Z3982,Z1334,Z1334⟩,Z1841,Z2472⟩,⟨⟨Z760,Z3602,Z760,Z760⟩,⟨Z1440,Z4050,Z1440,Z1440⟩,(R u71 Z1991 71),(R u120 Z2690 120)⟩⟩,⟨⟨⟨Z190,(R u120 Z2908 120),Z190,Z190⟩,⟨Z994,Z3813,Z994,Z994⟩,⟨Z1588,Z4138,Z1588,Z1588⟩,Z2262⟩,⟨⟨Z442,Z3268,Z442,Z442⟩,⟨(R u71 Z1150 71),Z3929,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,Z2369⟩,⟨⟨(R Z606 u5 5),Z3477,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1377,Z3998,Z1377,Z1377⟩,(R Z1876 u5 5),(R u122 Z2581 122)⟩,⟨⟨(R u1 Z806 1),Z3642,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1486,Z4067,Z1486,Z1486⟩,(R u120 Z2040 120),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,⟨Z1621,Z4157,Z1621,Z1621⟩,Z2283⟩,⟨⟨Z480,Z3327,Z480,Z480⟩,⟨(R u120 Z1204 120),Z3948,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1786,Z2398⟩,⟨⟨(R u6 Z651 6),Z3515,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,Z4016,Z1393,Z1393⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨Z884,Z3680,Z884,Z884⟩,⟨Z1510,Z4084,Z1510,Z1510⟩,(R u57 Z2081 57),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2833 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3743,Z928,Z928⟩,⟨Z1541,(R Z4106 u50 50),Z1541,Z1541⟩,Z2183⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3179 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z3900,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1661,Z2332⟩,⟨⟨Z539,Z3386,Z539,Z539⟩,⟨(R Z1291 u58 58),Z3968,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1825 u44 44),Z2435⟩,⟨⟨(R u7 Z701 7),Z3578,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z4037,Z1418,Z1418⟩,(R u7 Z1962 7),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z3791,Z955,Z955⟩,⟨Z1565,Z4124,Z1565,Z1565⟩,Z2250⟩,⟨⟨(R u65 Z396 65),(R (R Z3234 u59 59) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z3917,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2356⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨(R Z1347 u59 59),Z3986,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1847,(R Z2482 u128 128)⟩,⟨⟨Z778,Z3613,Z778,Z778⟩,⟨(R Z1454 u61 61),Z4054,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z1999 71),Z2697⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2926 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,⟨Z1595,Z4142,Z1595,Z1595⟩,Z2267⟩,⟨⟨Z451,Z3276,Z451,Z451⟩,⟨(R u71 Z1156 71),Z3935,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2382⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨Z1381,(R Z4002 u50 50),Z1381,Z1381⟩,Z1883,(R u122 Z2585 122)⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1491,Z4071,Z1491,Z1491⟩,Z2048,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3070,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,⟨Z1630,Z4165,Z1630,Z1630⟩,Z2294⟩,⟨⟨Z493,Z3335,Z493,Z493⟩,⟨(R u57 Z1223 57),Z3952,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1797,Z2406⟩,⟨⟨(R u70 Z664 70),Z3522,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z4020,Z1402,Z1402⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨Z895,Z3707,Z895,Z895⟩,⟨Z1516,Z4089,Z1516,Z1516⟩,Z2135,Z2786⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2837 120),Z35,Z35⟩,⟨Z935,Z3754,Z935,Z935⟩,⟨Z1546,Z4111,Z1546,Z1546⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3184 u58 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z3905,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1687 u105 105) u113 113),Z2336⟩,⟨⟨(R Z552 u44 44),Z3413,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1295 u58 58),Z3974,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1830,Z2459⟩,⟨⟨Z739,Z3583,Z739,Z739⟩,⟨Z1422,(R Z4041 u50 50),Z1422,Z1422⟩,(R u7 Z1971 7),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3797,Z973,Z973⟩,⟨Z1573,Z4129,Z1573,Z1573⟩,Z2254⟩,⟨⟨Z421,(R (R (R Z3258 u123 123) u125 125) u128 128),Z421,Z421⟩,⟨(R u7 Z1127 7),Z3921,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2360⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨Z1365,Z3990,Z1365,Z1365⟩,Z1851,(R Z2486 u128 128)⟩,⟨⟨(R Z787 u79 79),Z3619,(R Z787 u79 79),(R Z787 u79 79)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4058,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u71 Z2004 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z3835,Z1013,Z1013⟩,⟨Z1609,(R Z4147 u50 50),Z1609,Z1609⟩,Z2271⟩,⟨⟨Z463,(R Z3286 u56 56),Z463,Z463⟩,⟨(R Z1187 u56 56),Z3939,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1773,Z2388⟩,⟨⟨Z633,Z3500,Z633,Z633⟩,⟨Z1385,Z4006,Z1385,Z1385⟩,Z1892,Z2594⟩,⟨⟨Z845,Z3658,Z845,Z845⟩,⟨Z1496,Z4076,Z1496,Z1496⟩,Z2059,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1051 u69 69),Z3880,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),(R Z2302 u61 61)⟩,⟨⟨Z503,Z3352,Z503,Z503⟩,⟨(R u57 Z1231 57),Z3956,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1802,Z2413⟩,⟨⟨(R u70 Z673 70),Z3559,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z4024,Z1406,Z1406⟩,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z902,Z3713,Z902,Z902⟩,⟨Z1522,Z4093,Z1522,Z1522⟩,(R Z2142 u58 58),(R u120 Z2793 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
