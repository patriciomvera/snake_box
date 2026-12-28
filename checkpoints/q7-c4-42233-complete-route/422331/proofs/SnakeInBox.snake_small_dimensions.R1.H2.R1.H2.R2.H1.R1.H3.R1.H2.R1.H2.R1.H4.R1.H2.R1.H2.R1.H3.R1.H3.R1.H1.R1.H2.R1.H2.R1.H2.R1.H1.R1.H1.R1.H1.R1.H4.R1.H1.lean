import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 286739) (lf 105015844126878) (lf 7181475939) (lf 3326251)) (node (lf 101715631349909) (lf 12175328513094859710530) (lf 68727060930667) (lf 3424615)) (node (lf 3557072931) (lf 14497120404) (lf 141303419347177) (lf 126455917625396)) (node (lf 7583703085) (lf 68725987057741) (lf 17249067231) (lf 128658162139236))) (node (node (lf 13691617436) (lf 13624729795) (lf 13134604253569890156580) (lf 3440961)) (node (lf 1946378261) (lf 1695823) (lf 132507057873069) (lf 3539313)) (node (lf 1333096279248764936) (lf 1777753) (lf 8389599349) (lf 2064508)) (node (lf 93091568025198314593222676) (lf 53332690034719) (lf 3219847) (lf 139654083887216))) (node (node (lf 10403111059) (lf 56630151028807) (lf 130857454854342) (lf 3293515)) (node (lf 6375612447) (lf 16040714443) (lf 62129856929839) (lf 3416479)) (node (lf 7315267629) (lf 123709622509721) (lf 140754200363224) (lf 125357748158536)) (node (lf 12416614552) (lf 123710025195679) (lf 3326221) (lf 12416614552))) (node (node (lf 47830836371475) (lf 12101460473106039095364) (lf 1080992019110461640) (lf 3318163)) (node (lf 6509830175) (lf 1008921229322191048) (lf 140203907735787) (lf 117657945423896)) (node (lf 4228243495) (lf 51133398278171) (lf 2072701) (lf 123159932829786)) (node (lf 68723570860085) (lf 12986944728738332016672) (lf 3244315) (lf 68723570860085)))) (node (node (node (lf 1597587) (lf 4094042145) (lf 6913024067) (lf 3375413)) (node (lf 7969822190145161560200) (lf 5436448837) (lf 59930565189709) (lf 3457387)) (node (lf 6778363941) (lf 52232641470535) (lf 132506789224625) (lf 138550545711156)) (node (lf 16107577518) (lf 16980353243) (lf 141304358969569) (lf 139653278580836))) (node (node (lf 1433759) (lf 55530505183301) (lf 15839592677) (lf 3547567)) (node (lf 6241394717) (lf 7449747535) (lf 139104396091621) (lf 3252619)) (node (lf 10994520702001000833058) (lf 66526426882121) (lf 8389566517) (lf 119859250413626)) (node (lf 1482900) (lf 69825498701903) (lf 3350935) (lf 1482900))) (node (node (lf 1243008891927830546) (lf 12027664488512367419458) (lf 130857387475110) (lf 3211601)) (node (lf 4228112407) (lf 1712209) (lf 69826572574799) (lf 3539325)) (node (lf 90673421238059478307651620) (lf 15101272265) (lf 1153058409375531192) (lf 136352864600136)) (node (lf 34638710399019) (lf 140202833862863) (lf 3260687) (lf 34638710399019))) (node (node (lf 117658348609682) (lf 128106595147973) (lf 61030211084363) (lf 3440993)) (node (lf 10625756950164884652056) (lf 6107619411) (lf 140203907735759) (lf 126454038577176)) (node (lf 11879702695) (lf 12765570287955625000986) (lf 1711436585662906428) (lf 131956025983066)) (node (lf 8389107765) (lf 123710025179345) (lf 3227941) (lf 8389107765)))) (node (node (node (lf 1245321) (lf 1441184869865881632) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 50031738707987) (lf 100344827939109294114947140) (lf 68727060930661) (lf 3285391)) (node (lf 6912532515) (lf 12617996333166656798742) (lf 9445818464106941382832) (lf 1753174)) (node (lf 3557187603) (lf 15101304989) (lf 141304224686305) (lf 138553901154406))) (node (node (lf 1543675923) (lf 15369543875) (lf 1892455) (lf 3342663)) (node (lf 10537361557) (lf 7449731143) (lf 139104396091565) (lf 3449251)) (node (lf 102816082649251) (lf 53332287234073) (lf 206716307144760) (lf 128655343566906)) (node (lf 8120639541) (lf 52232909938719) (lf 3514795) (lf 8120639541))) (node (node (lf 12147925139) (lf 127008023060679) (lf 136905372803303) (lf 3408215)) (node (lf 12819112095) (lf 62128917192781) (lf 61030076833839) (lf 3441023)) (node (lf 1433647) (lf 14564270233) (lf 2072763) (lf 123159664394326)) (node (lf 11584825526706189451290) (lf 9371954918371161129118) (lf 3227925) (lf 11584825526706189451290))) (node (node (lf 84626873552489231146975240) (lf 8560262138234951729288) (lf 61030076801099) (lf 3309923)) (node (lf 2617548835) (lf 6107586579) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 12819226791) (lf 14967070923) (lf 17249050845) (lf 125359358771296)) (node (lf 68723570810909) (lf 141302345474209) (lf 3408169) (lf 68723570810909)))) (node (node (node (lf 147339658756124) (lf 5570617411) (lf 59930162274341) (lf 3522875)) (node (lf 837756402579759250) (lf 15906513101) (lf 68726792429613) (lf 3441009)) (node (lf 11678310562) (lf 122060287959190) (lf 811091) (lf 1884262)) (node (lf 93089501971846011145191444) (lf 1826911) (lf 1157564759124345056) (lf 138554169589866))) (node (node (lf 5570224147) (lf 1630279) (lf 1612345298024710182) (lf 3457353)) (node (lf 1302559) (lf 14966989007) (lf 9298240007368016167084) (lf 3187075)) (node (lf 3288703019) (lf 14564384969) (lf 141303956185305) (lf 139650460008506)) (node (lf 466969) (lf 69825364418591) (lf 3195149) (lf 466969))) (node (node (lf 810733705035423890) (lf 1035941177416278210) (lf 132506789388489) (lf 3391835)) (node (lf 14966579351) (lf 12396716473473078771788) (lf 69826438291503) (lf 98966247473176)) (node (lf 7449485359) (lf 136903761928345) (lf 1925339) (lf 131955757547606)) (node (lf 4094124077) (lf 53332690051153) (lf 3424537) (lf 4094124077))) (node (node (lf 88520954929301) (lf 58829979623499) (lf 13355938164155175485482) (lf 3457381)) (node (lf 6644129827) (lf 14832672917) (lf 1657386792662171728) (lf 117659824472116)) (node (lf 401455) (lf 68725987057755) (lf 210015244632158) (lf 136354475212896)) (node (lf 8523341871) (lf 9445746397716005126304) (lf 3162411) (lf 8523341871))))) (node (node (node (node (lf 548883) (lf 139650796044462) (lf 6778806339) (lf 3457325)) (node (lf 7969714099905612644488) (lf 1053955576194228418) (lf 62129722712141) (lf 3457383)) (node (lf 6778298403) (lf 14765555860) (lf 141303419347153) (lf 128654940913716)) (node (lf 7583703085) (lf 68725987057693) (lf 1153061708313116862) (lf 131956697071716))) (node (node (lf 385055) (lf 111063963566275) (lf 13134604257418382180388) (lf 3473729)) (node (lf 4093878299) (lf 5436465227) (lf 139104127639781) (lf 3359091)) (node (lf 58827831877675) (lf 53332287348809) (lf 8121131109) (lf 2080894)) (node (lf 1507509) (lf 53332690001999) (lf 3227907) (lf 138555109113976))) (node (node (lf 1220629) (lf 56630687899719) (lf 130857454854310) (lf 3342667)) (node (lf 2080595991) (lf 14966972615) (lf 69826572574823) (lf 3441021)) (node (lf 4094009381) (lf 136903762043081) (lf 140754200363192) (lf 126457259802696)) (node (lf 16644513972) (lf 123710025162959) (lf 3162383) (lf 16644513972))) (node (node (lf 118207768879251) (lf 12101460469257547055112) (lf 1117020816129425608) (lf 3342687)) (node (lf 2214830105) (lf 1080978823360118984) (lf 140203907735783) (lf 119856968712216)) (node (lf 7449468967) (lf 51133398212635) (lf 68727329366077) (lf 125358956118106)) (node (lf 68723570860077) (lf 12986944727638820388896) (lf 3277083) (lf 68723570860077)))) (node (node (node (lf 1597603) (lf 1441185969646010416) (lf 6913024035) (lf 3391797)) (node (lf 1269787) (lf 6241787981) (lf 59930565189677) (lf 3195245)) (node (lf 6778429477) (lf 12617996333166656897094) (lf 9445818464107210014928) (lf 139650057355316)) (node (lf 16107577516) (lf 14832853149) (lf 141304358904033) (lf 128658296356966))) (node (node (lf 1695903) (lf 1459221259950268482) (lf 15571132612) (lf 3178821)) (node (lf 6241361941) (lf 6375989323) (lf 132507057823949) (lf 3375481)) (node (lf 10994736874783114616866) (lf 48934106505241) (lf 7852564533) (lf 123157785346106)) (node (lf 1515577) (lf 69825498701855) (lf 3416479) (lf 1515577))) (node (node (lf 1243022086335799314) (lf 12027736550504854511682) (lf 132506789404901) (lf 3342673)) (node (lf 6375858207) (lf 53331750412361) (lf 69826572574767) (lf 3359103)) (node (lf 15906218155) (lf 16711950553) (lf 2089213) (lf 138551887888456)) (node (lf 11584834534455804051498) (lf 140202833862815) (lf 3293455) (lf 11584834534455804051498))) (node (node (lf 1253401) (lf 119311039013063) (lf 61030211084331) (lf 3473761)) (node (lf 123705863954585) (lf 5839151171) (lf 131407411994799) (lf 128653061865496)) (node (lf 16040468655) (lf 12765561280206010400794) (lf 1711436585126035516) (lf 136354072559706)) (node (lf 8389107757) (lf 141302345490649) (lf 3162407) (lf 8389107757)))) (node (node (node (lf 1638537) (lf 4765294659) (lf 1876069) (lf 3359035)) (node (lf 10404224882845128286226) (lf 13758980293) (lf 68727060930637) (lf 3309935)) (node (lf 6912598055) (lf 12617996332616565440534) (lf 958563) (lf 1785946)) (node (lf 3959840787) (lf 16980353229) (lf 141303956250849) (lf 139653412798566))) (node (node (lf 1812111379) (lf 15369576645) (lf 61029808136231) (lf 3375433)) (node (lf 10805813397) (lf 7449862223) (lf 139104127590605) (lf 3473785)) (node (lf 129204361715875) (lf 66526963769369) (lf 1693419988130136120) (lf 131953878499386)) (node (lf 3825639449) (lf 69825364451407) (lf 3547567) (lf 3825639449))) (node (node (lf 10537345173) (lf 127008023044291) (lf 132506789404873) (lf 3424599)) (node (lf 14966595743) (lf 62128917192777) (lf 69826438324303) (lf 3473791)) (node (lf 3288719403) (lf 16711884953) (lf 2089195) (lf 125358687682646)) (node (lf 11584834533905444192282) (lf 9371954918370892693662) (lf 3277077) (lf 11584834533905444192282))) (node (node (lf 84628054252196339615170568) (lf 8560262142083443769480) (lf 61030076801067) (lf 3375461)) (node (lf 2885984291) (lf 12470404365078690807826) (lf 9372026984762365821102) (lf 1474612)) (node (lf 16040452263) (lf 999920078253801626) (lf 140754468831452) (lf 126458870415456)) (node (lf 4228341807) (lf 9445746397716005191888) (lf 3424553) (lf 4228341807)))) (node (node (node (lf 1417373) (lf 6644359235) (lf 13134604257418382426180) (lf 3350935)) (node (lf 981871590655615122) (lf 14832738501) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 3288653861) (lf 118761685827734) (lf 811059) (lf 1917034)) (node (lf 93091568025198314593337380) (lf 53332690034775) (lf 3162371) (lf 139653681234026))) (node (node (lf 3422773267) (lf 47833655337027) (lf 1612349146650951718) (lf 3490121)) (node (lf 2214846491) (lf 16040730831) (lf 1957999) (lf 3219847)) (node (lf 3020251173) (lf 16711885015) (lf 141303956185273) (lf 117661166649416)) (node (lf 991289) (lf 105784551419033653416149022) (lf 3244301) (lf 991289))) (node (node (lf 1237015) (lf 1646665) (lf 136904835899593) (lf 3195229)) (node (lf 14966841503) (lf 132505178595529) (lf 110620845065368920025317422) (lf 1245208)) (node (lf 3154468903) (lf 9150593986187843141784) (lf 1925307) (lf 136353804124246)) (node (lf 8389107771) (lf 12986944728738600517712) (lf 3490073) (lf 8389107771))) (node (node (lf 101715094462613) (lf 58829979639883) (lf 1071986469458493610) (lf 3539301)) (node (lf 87650737709102135901454371) (lf 14765719748) (lf 1657386792662171696) (lf 119858847760436)) (node (lf 7583703087) (lf 53332555816989) (lf 210015244632126) (lf 138553498501216)) (node (lf 8523341855) (lf 9445746397715736690848) (lf 3195179) (lf 8523341855))))) (node (node (node (node (lf 141841429446674) (lf 139650796044446) (lf 6778806307) (lf 3506479)) (node (lf 7969822186296669536392) (lf 5167996997) (lf 62129722712109) (lf 3506535)) (node (lf 55528894275619) (lf 120960776175764) (lf 141303419314385) (lf 131953475846196)) (node (lf 925745) (lf 12839366271999406604316) (lf 141304359002361) (lf 136354743648356))) (node (node (lf 647199) (lf 1613893) (lf 130307766132933) (lf 3506497)) (node (lf 6241361947) (lf 5436465223) (lf 130307900350669) (lf 3391859)) (node (lf 58827831894059) (lf 66526963769431) (lf 8121131061) (lf 109963645616186)) (node (lf 12349513876) (lf 69825498701911) (lf 3260675) (lf 139654620758136))) (node (node (lf 29138736029715) (lf 56630687883331) (lf 1071984270166769830) (lf 3490125)) (node (lf 4228112411) (lf 16040714439) (lf 62129856897103) (lf 3473789)) (node (lf 7315234853) (lf 119311441666201) (lf 140754200232120) (lf 128656283091016)) (node (lf 16644513944) (lf 140202833862871) (lf 3211535) (lf 16644513944))) (node (node (lf 118208171548823) (lf 12101460473106039095304) (lf 1117024664621449416) (lf 3375457)) (node (lf 6509830173) (lf 1080987069898670284) (lf 132507192058063) (lf 123155503644696)) (node (lf 7449600047) (lf 52232909905947) (lf 1711436585663037532) (lf 126458467762266)) (node (lf 68723570860061) (lf 123710025212121) (lf 3178785) (lf 68723570860061)))) (node (node (node (lf 13020446866) (lf 1441185969646010400) (lf 7181459523) (lf 3424565)) (node (lf 50029725442067) (lf 6241755205) (lf 68726792478797) (lf 3309933)) (node (lf 10773348927599370608674) (lf 12617996333166656897046) (lf 9445818464107210014896) (lf 1523770)) (node (lf 3959857203) (lf 15101305037) (lf 141304224751857) (lf 131956831289446))) (node (node (lf 1695919) (lf 13490495683) (lf 15839568068) (lf 3342661)) (node (lf 6241624093) (lf 7449731147) (lf 132507057823917) (lf 3408249)) (node (lf 102815948431523) (lf 66526426882073) (lf 2039929) (lf 125356808634426)) (node (lf 466997) (lf 52232909938767) (lf 3449251) (lf 466997))) (node (node (lf 10268876947) (lf 118211393167559) (lf 136904835916005) (lf 3162451)) (node (lf 10805829787) (lf 53331750395977) (lf 69826438324327) (lf 3383707)) (node (lf 15906250925) (lf 15101272217) (lf 2072811) (lf 139651399532616)) (node (lf 11584834534455804051482) (lf 122610245099727) (lf 3326223) (lf 11584834534455804051482))) (node (node (lf 18143619751945) (lf 128107132035269) (lf 59930565173291) (lf 3490145)) (node (lf 123705863938201) (lf 5839151123) (lf 140203773452495) (lf 136349643374616)) (node (lf 11745452199) (lf 12765570287405265141786) (lf 14020088509751603462204) (lf 138553095848026)) (node (lf 8389107741) (lf 141302345490641) (lf 3211559) (lf 8389107741)))) (node (node (node (lf 368669) (lf 5033730115) (lf 59930162520101) (lf 3391803)) (node (lf 10404368998033204142098) (lf 14027432133) (lf 68727060930605) (lf 3375473)) (node (lf 1324114368627269666) (lf 122609976533143) (lf 958547) (lf 1835104)) (node (lf 11289668610479358230546) (lf 16980353181) (lf 1157564759124410608) (lf 131957099724906))) (node (node (lf 5570207763) (lf 15369609413) (lf 1612349146651181126) (lf 3408201)) (node (lf 14832378013) (lf 14027448523) (lf 139104127590573) (lf 3506553)) (node (lf 1053944579064422562) (lf 66526426767385) (lf 1693419988130136120) (lf 136351925076026)) (node (lf 8120639541) (lf 69825364451359) (lf 3383707) (lf 8120639541))) (node (node (lf 12147957909) (lf 127008023109831) (lf 136904835915977) (lf 3473751)) (node (lf 10671579287) (lf 12396644407632502292552) (lf 69826438324271) (lf 3506559)) (node (lf 3288719399) (lf 136904298930377) (lf 2089179) (lf 126458199326806)) (node (lf 104466155389082) (lf 1843297) (lf 3375385) (lf 104466155389082))) (node (node (lf 84628054252200188107210760) (lf 8560262142083443753096) (lf 13355938164705535475786) (lf 3391845)) (node (lf 6644080675) (lf 14832836805) (lf 1974385) (lf 102266661453876)) (node (lf 16040583343) (lf 1810525) (lf 2089087) (lf 128657893703776)) (node (lf 4228341791) (lf 8302034753247350751392) (lf 3457321) (lf 4228341791)))) (node (node (node (lf 1679517) (lf 13356277955) (lf 13134604257418382426148) (lf 3375425)) (node (lf 1286173) (lf 15906480325) (lf 132507057873125) (lf 3482023)) (node (lf 3288637449) (lf 999917878962077846) (lf 679987) (lf 1966192)) (node (lf 93091568025198314593337364) (lf 53332690034767) (lf 3187075) (lf 136355548954736))) (node (node (lf 10134659219) (lf 56629748359235) (lf 131407277777063) (lf 3162443)) (node (lf 2214846487) (lf 13893198023) (lf 62129856929895) (lf 3375485)) (node (lf 7315234859) (lf 14564384921) (lf 141303956054201) (lf 119860189937736)) (node (lf 8120639513) (lf 123710025195735) (lf 3260685) (lf 8120639513))) (node (node (lf 47830433718291) (lf 44535120453701) (lf 136905372803273) (lf 3277149)) (node (lf 2214846489) (lf 132506252353741) (lf 110621361578709332567638062) (lf 102264782405656)) (node (lf 4228243499) (lf 1794139) (lf 1794235) (lf 138552827412566)) (node (lf 33539064504365) (lf 12986944728738600517664) (lf 3162395) (lf 33539064504365))) (node (node (lf 101715631349911) (lf 58829979607107) (lf 1941613) (lf 3359079)) (node (lf 11476983971) (lf 120960776175764) (lf 1657386792661942320) (lf 123157382692916)) (node (lf 7583703087) (lf 68725718605901) (lf 210015244501054) (lf 139653010145376)) (node (lf 69823216705583) (lf 9445746396616225063072) (lf 3260715) (lf 69823216705583))))) (node (node (node (node (lf 1335443) (lf 4228358193) (lf 7181492323) (lf 3195187)) (node (lf 7969822190145161576584) (lf 7315497035) (lf 68726792478821) (lf 3391851)) (node (lf 3557138469) (lf 1761367) (lf 141303419314353) (lf 136351522422836)) (node (lf 11879694508) (lf 15101305051) (lf 141304358969585) (lf 138553766936676))) (node (node (lf 148439304618014) (lf 55530236715075) (lf 129757943210180) (lf 3522881)) (node (lf 4093911069) (lf 6376005711) (lf 130307900350637) (lf 3424627)) (node (lf 58827831861283) (lf 53332287348761) (lf 8389566565) (lf 117660227125306)) (node (lf 12349513876) (lf 53332690001951) (lf 3293443) (lf 139654889193596))) (node (node (lf 29139004497941) (lf 56630687948871) (lf 127558852591782) (lf 3178833)) (node (lf 6375596059) (lf 16040845519) (lf 62129856897071) (lf 3506557)) (node (lf 7315365933) (lf 136903762043033) (lf 136904768684216) (lf 131954818023496)) (node (lf 1531963) (lf 123710025162911) (lf 3244303) (lf 1531963))) (node (node (lf 86871620378770) (lf 12101460473106039078920) (lf 1925227) (lf 3408225)) (node (lf 6509830169) (lf 1080987069898653896) (lf 132507192058031) (lf 125354526933016)) (node (lf 91277957943850287122169894) (lf 12765570287955625001034) (lf 1711436585663037500) (lf 128657491050586)) (node (lf 4094074925) (lf 141302345490653) (lf 3457315) (lf 4094074925)))) (node (node (node (lf 4899151881) (lf 1441185969377509408) (lf 7181459491) (lf 3473717)) (node (lf 50031738724379) (lf 7315628109) (lf 68726792478765) (lf 3342701)) (node (lf 1368103) (lf 12617969311018801217558) (lf 9445818464107209818288) (lf 1638472)) (node (lf 3557187619) (lf 16980386013) (lf 141304224751841) (lf 136354877866086))) (node (node (lf 13825851550) (lf 13758931139) (lf 129757943210180) (lf 3227975)) (node (lf 10805813403) (lf 6375989319) (lf 139104396091597) (lf 3424633)) (node (lf 129204227498147) (lf 66526963769417) (lf 206716307144792) (lf 126456320278586)) (node (lf 3825639449) (lf 69825364451415) (lf 3482023) (lf 3825639449))) (node (node (lf 10537312403) (lf 127007486189767) (lf 128108608659657) (lf 3359063)) (node (lf 10805829783) (lf 62127843418185) (lf 61030076833871) (lf 3408255)) (node (lf 129754184655018) (lf 16711885001) (lf 2072795) (lf 119861129461846)) (node (lf 11584834534455803985946) (lf 122610245099679) (lf 3178773) (lf 11584834534455803985946))) (node (node (lf 48930482233365) (lf 128107668906181) (lf 59930564976683) (lf 3514795)) (node (lf 88521290514584) (lf 6107586627) (lf 140203773452463) (lf 138548666662936)) (node (lf 16040452267) (lf 14967087323) (lf 17249050861) (lf 139652607492186)) (node (lf 68723570810925) (lf 141302345474257) (lf 3227943) (lf 68723570810925)))) (node (node (node (lf 630829) (lf 5033746499) (lf 64328745918501) (lf 3440955)) (node (lf 120407194837147) (lf 14832771277) (lf 68726792429645) (lf 3408241)) (node (lf 127005338427555) (lf 122060287959238) (lf 958515) (lf 1867876)) (node (lf 1482805) (lf 9298167940976811278492) (lf 1157564759124410592) (lf 136355146301546))) (node (node (lf 1812127763) (lf 1026932878649893058) (lf 1612349146651181094) (lf 3424585)) (node (lf 14832345237) (lf 14027448519) (lf 9298240007368016167116) (lf 3539321)) (node (lf 1417261) (lf 15101272279) (lf 206716306915384) (lf 138550948364346)) (node (lf 66524279119897) (lf 69825364418639) (lf 3178765) (lf 66524279119897))) (node (node (lf 12147990677) (lf 963883583378350274) (lf 136905372803301) (lf 3359067)) (node (lf 12819095703) (lf 12396716465226540220488) (lf 69826438291535) (lf 3539327)) (node (lf 4228259887) (lf 136904298930329) (lf 2089147) (lf 128657222615126)) (node (lf 4094124085) (lf 53332690051161) (lf 3408153) (lf 4094124085))) (node (node (lf 84628054252200188107194376) (lf 1663051) (lf 13355938164705535475754) (lf 3424613)) (node (lf 2886000675) (lf 14564237461) (lf 62129856946225) (lf 109963242962996)) (node (lf 8781505959783715651750) (lf 53332555817037) (lf 69826438225983) (lf 131956428636256)) (node (lf 8523341883) (lf 9445746397716005191840) (lf 3506473) (lf 8523341883)))) (node (node (node (lf 1679533) (lf 13624713411) (lf 13134568224772871192612) (lf 3408193)) (node (lf 2214830107) (lf 15906611405) (lf 132507057873101) (lf 3506545)) (node (lf 1333096279248781320) (lf 122060220711062) (lf 1666395640378834994) (lf 2031736)) (node (lf 93091568007182266614972436) (lf 69825498701915) (lf 3195139) (lf 138554572243056))) (node (node (lf 10403094675) (lf 47834058006599) (lf 128108608413863) (lf 3195211)) (node (lf 4228128799) (lf 14966972619) (lf 69826572574827) (lf 3391869)) (node (lf 4094042157) (lf 136904298930391) (lf 136904835801273) (lf 123158724870216)) (node (lf 136901614280857) (lf 123710025195727) (lf 3293453) (lf 136901614280857))) (node (node (lf 47830836387863) (lf 48933703852101) (lf 1117024664621465828) (lf 3342685)) (node (lf 53328528793625) (lf 132506252353737) (lf 132507192090855) (lf 109961363914776)) (node (lf 7449468971) (lf 52233044189211) (lf 1144052859522465978) (lf 139652339056726)) (node (lf 33539064504349) (lf 12986944728738600452128) (lf 3195163) (lf 33539064504349))) (node (node (lf 101715094462601) (lf 12175256455500821782594) (lf 62129722712165) (lf 3408231)) (node (lf 11409866915) (lf 14765719700) (lf 1657386792527724592) (lf 125356405981236)) (node (lf 401453) (lf 68725718605853) (lf 17249067247) (lf 126459138850916)) (node (lf 69823216705567) (lf 6913040483) (lf 3309867) (lf 69823216705567))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f442448b78a5222da3f1c5290fc523be14988ee91fb23fc47e41af81ce06bc10649218d9615ea48fc25d09f11a2634e868889431284299491d903614ca48dc10f0472111a35fc19b0c1b1ac430646878d821a1a250c6bf0d59127e24f84a10041170e2e180269233099413382130455245e1c1891583e215a2489c3ab0af92446055819c8b7f006433085be921f0ebc486c2e90615242e240856691630b4c458887c8d371a6c34e866a8b3f167c002490986f2159235fc6c10d7e159a457c4cd0af119f6457867c920f13ec2b38837901a1a5a25cc4ad106d12de25b801f097108161ff84c3086d036e06b80db0fb1080e10280290405029e3618669070615a405383dc920b0ee42be46818d021ac4368857a92071ddc3be872b030a07dc10547cb872a1f2a480c2d3097a120427c48ff8aaa157439c48fd8ede155c39448fb83b61cc247cc29905c11a96352851e91ef063438648f586760bfa478c10b11e2228a479c3ff08021e2a2e1c6b90b8523c6307819a91df087c141484b886a212c20d48918a3e224418548ed831a066a475c5870a8123a6243856491cf061427f48e5886a19f4366869511c7061427e48e188fa10b233bc6b10ced176635885d88d071a0c36948df8382151a31bc6b10c6d237619c87be91b701440d247fb8ff615e246cc8cd0c45225e191889691af061410548d58d821afc46848d3866a14da468c1e90a5215a2467c1850da613f4466c69d0d35232e22c84b0919307dc2bd488388fe220a463c4c30486231642885788b8f171c01348c38896109a357c6d10d621abc29b48c1801e099245fc243117b0c2c32a86838d3a1a0c21a4827904e0f723f2c1b70fc919b6337866c917712042b2482f905e066a45ac8b507b922e623e8428916f07842b448b58c9e1992459c36f07a122c627c86cb8d9622be3668694915b21542b447b98f7214c2455c3dd0ad2203433345ad865e22ac2d6852e91570b4c19783da914b010c45245b18b6219b2454c1c5034d229e0e18055038922961128300914714ac08587de9143042c210489f868e216244ec11b09f5226e1288455068609ca44cc0e707b9225e16983da912b1b44449c6b10d0116c643c85b10d3d224632886c10d4916b62d686ae911f042c0cc488d830a047a445c64f0d5522260c284fa910f12fc2bc485f90be1072442c7d30839220e200841c8c4f07dc40345b38b66189a440c4cd086921fe25f887d874a15e23dbc7b70ced21ee16984f890f30b4c27f4877899a10da43ac22908351f361ba87cc8f8f121c2b346018a46100423f841a8b3f1aec2cf45b98b72009a2f5c0190f8e17aa2d4c60104fe16a43214873808e0672438c1b1031a075c3e245b78b6e00623dcc7b90d5d16ae356859d8b561afc3e0459b8b3a166a437c2430615136e01384db0b961984349486d8c1e1072435c299052a109a434c4e7022e110a42ec25510b9219e00582530882111c273811890cb139c28848638366003c03b48618a96153c3d2839f0ed5211627184408c231844422853090bf1f4c29746398d3a18e242ec4e508810c16119830490b70d4c2a24859837e151242bc1ab0a8921563fc86bc8b6b16d4365882c90a7090c1d2882d10a31fac18546538d62194a327c6cd0c9d213e1a98546909b0614090484b8fc219ca424c407108f090c21a48458b661ada421c6630b9b009c2d485cc908307840e6483f8cfa1b34319483d81ce01da41dc21d04b120e626b8578906f12ac01048358afa20ce36585b50d5614c22f9c6b10be520c63fc8672905f108c2b444b18466109a257c4af0961108e3db860c883f107c2898422905b0e942be482b84a21102414c579104f1fe4332417182e200ba2d6c5ad0cd1209622885409047187c305c6c10c15208631a86758d8219d2258c4b10041207e35a85db8cde176a40ec2330855206e2d686ae8bbb1ae42ee48198d5e1ac431048178afa0acc2bd48158a4214ca2e2c027012a17142efc6bb0bbd0ac618582b10af117d60ed85688b5f16bc2fa48138a3e182436686a2902312d4010480f8ad21ab4406c6c10d7d202e3fc860890130cec2a34807873e15f2402c3c506310c7e1e7831e90070f1419b83189003075c0e547ff8b661842307c6790c1d1ff6119838f05f51fee35587f98d9a1b2a3fbc7e10d5517be1bc856883431aa42f741998332145c0d047f58396184e2da86128fe718ec2fb47f1889a150231dc5b10c751fbe1a785408fdb091c18582b308691fae32986b10da118be354862e875b0ba41d6824706151fa6128833906351f463e8860a8fcf164c2a047e58a4a14d22fec6910bf91f8e0c681e103351f86366867c8fbf0ffc20e47dd80aa06fc0d247db8b120d5c2a247d986760c6231ec63d0d7218aa162c42b08520a74256802082eb0b140ba47d78802121c23a417582ea00ba3e0c5290f811f5625e87728fa719d43e8c6c10d591f3e34e86828f7b1ef400246798b5e19e23e6c22506051f2e1c980208b7317142d0c0190b4216e22cdc59b00091f2600280190b361f1e35c85b68f8b14940cd47c389221f060f485668f7f094418b47bd804e167c35d85c48f77171401347b98aca1ede2d686c28f6b148c29847b380aa0c023d8c7b10ea20cbc39d47b1864a0ca439f47af8e1e0ca438847ad8356068c3d5c1b10de51ea63a983250ee1) (ReplayFast.packedGroup 6 0x1834449881b0b6625340eb81f70a9a06b43cb820b11da046c43b49458f5614c2467c8cf03ee15f436886d7103616cc4a681d711c62396254842887a323743f4882b058e03641e848cf83ee075c2be86d10dae206c2d988cf08962534471c95d0f39233e4a6878e822b048408f80f10229218e1ed83771231054e00281530e4119060c2864082a70cec2a0845b089a115c0a98399062e08e42da877d0f421e4c3a6854d05a61e6c20384bd11c916d6389839f0e29054e19d854108b6113422b81530e161bf438287010dee249426182d3119d054e38a8723031a0cec2a281ab0a82249436886cf0da61b5c30688930bce23342d9854d10c61c6c26685b5080e21dc21a8239062e0c6c06c83d1054207dc0eb819d11da072c0e6820b01e2054c1068035043202ec3de48918222046c2d188ed03be16ea431c44d08ae1e34251878b097e238a251c44d08ae2564169878c88230bec2128572859b089421540478fd615e2002c945000a011c39042918b661b5a023c93708221df43af876f0e16011c19083230bfa1d32023c18d05d22524023879302ce1e6c203889104861fbc3a64167894610a2023c2e9031a25240d681d70a820d4c1a786f10e9a039c007854d0f36256c2ec860d0ca6147c03a886311da0c2c206840f00be01740238107047208fc2cf859b085610a42db80bd088e1eec112847d06ee09e416684bb021e07cc0bc81250522059a4adc0e703ae188433481af0c820f741f081f303ea05fc1bd8377059616e24a4c44d08b61e4c3a682431122101c4a444118de624dc0e3841103ee075c0d6857d0dae16cc48187478952152622b842888231044388832106460c9c2a4873d0bfb116c2a04549831a0ba40fb81d7105a1b4436786d70c1a147c2f385b30396073407c808f0122256c3a385490356082c0ce8153027201242e985fd080e04aa3a3c45708b61d1c4aec185035a082a4adc54112b3113422d8742882324dc388818d082207dc0d681d7105a1b4436786d70c1a179c2d98957833a07340d7820d013e00cc05d8951812a01242e885e08b6b101c26686050b4b1b3c2bc441185d206340fb81ad03ae20b436886cf0dae1834329851f0bce16cc476819d06160c340e681af020200c410d808f0b4902f62268440800b251449b80050ef61c243d1875d0f4e06d419285330d561fe44924005800a1c2c37e87070cde1be43d581f70b6a14ca002c413126e06344a887a50efa1d7c3b781b5064a0ba429986ad0d661aac35a860b0c061814466864f0cda0c2c186821b03ae21c40ce8101006200144ab80bd0f3610442518243085a08cc3a64957885210ac23e84a904661e844aac74d08e3061443c40bd880e1e4c10d82e90896113c3d0874d047e225c169837b06ee0f8405e847109f213f4242817b0b7111c620784710982255a4a8c711126e255449286d11036256c4a889590ed5256e4a6877892b306d4192853292a31b5c2d989510bce182c0c681f7035a075c0d7819d039a072c476820b011e0244079810702f201242e785f90b36103409542238462088a4abc36d0b8e02442d14955831a2544302895385d21c4a4a8c6ad129a1c7a4a2c9450e2d253e0ff81fd0b7125360da85308b6b16d43554945926e25143af880b0df125164a2876f10161bea2d2c0490b4a174a49ec4510a85076608481d902fe048c49e4945928a1bca4a5c0910f9125160c682e9128a17043048656928b2514200880b129315343cd49478ba216ea4a2c80b0f4d250e3058656928311542a0493f88a21dca49cc939012524f6245814892771bec1cd86f8901707dc32b880b0af924e62ef87ba8caf075c32b4937926e24e43b083af0ea124e61cf83a50e9d24de3be875f07361dba430c8610ef124d63bc83790ed524ce15c82c304e524c60de86da925f1c6c2438716925b05bc0b980fe9257045c2244877880e21da494c77506f21d9a493c70d124b07dc2be46e58dca23063cd84870f111f5638e88870e351b963cd86bb0f111b3647986c1890e106a35dc40108351a963528795090e1e0a35cc6f10efa1d3419886b185a62302345c68b0d620cbc19a86e48d631cfc19986de8d171de437683310e9119c634586708d531f543ba46a783721b6a352c48109221e02351c77106f21d8a34ec7170cc21bca345c68b0ea20cb43724691860202dc17d468b864a0ccc37046718ef21d6c19386ec8cdf1bf437c83250e0d198608587e28cb70d3c32cc4550a8d195e0c681ad0216066a326c34f0c8b116c2a3464181ce06e4108463f82121f7a30dc5210a61006630d8018804f198401340058cc20012314c6610c8116f634885bc8b4f1a442d345a58d2216922d1c6a90b4517a635485e88ba31aa42e841958d76065230cc6bb0d15185635d865a8c0f1aec31f45fb8d7617ea179c6b905e517e635c85f88a3f1ac428f46058d821a92301c6c10cb1179e36086148b831b342e045cb8d9a195a2e4c6290c310a46337829082931a740a440fb8d3a03ea28fc6a70a3d1706351851e882319c420842f38c9a0bca148c64505210656303819482cf18140b341498c06052207dc5e701f5009e2e580268b7b172401340198b8200622ddc5bb0031169e2de8018800b169c00245a58b4a00122d1c5a3000923c629588f090970ffc42547c38a4e1f0a48bc529122d1f1e29387c69247)) (q (ReplayFast.packedGroup 6 0x1efe24a85668d070814248889d0fbd19660a285668b9f173c37946458372039c107440b8816044421b4293843e0a4c11b45e188b620722e7c0050e4508ee11d85ce86730ce417d4483867a0bfa002c0050e29108e306819c87430d643224261902e15ec08080c702be1eec25f87f48367108c45b402388460672002c00503c206341d0839f075607dc0d981ad0bc2008c36186bd0c1a184c0ce8261039906ce1cf81b3004606cc36485b30c910e860fb83a1090615f22fcc4d704821a0c41c45cf85d60c2a0d7c44d0a8d054e22a882a813f0d6432c409186861efa002c18d096a00143b6839f03ee075c0d6857d0da21b3c36b860d0bce16cc476819d03ba072c0e681af04160404047809102f2173a002c09f000a16343f281530da21b3c36b860d0b6617e44afc1f712bb075c4ae45f98bce06343b481f703ae06b4106820b033a23b40e681cb03ba03940bc80330202173e02485cf0bf2166c0bd812a82a707dc0a9857c8fcb001404f87e50dae16cc0d747e5836616340fb818d0afa15ec40b839f07561da40eb81af12be132c31085bd0c1a178c3f2819d008a02524b2c0130111258e1a78942813f001404f85610b2d109e24e8426813f027c38f496186f625820d7c1f703ae06ba04fc09f0da2206c4a64483835a120a04fc09f0e292586047836890c3003c131409f924a027c43087a292bf06340eb81af039a256e2f3861e813f0e7c04f495983ae0732488c54f0e25077e0c681de9207113c41541df83be2442439c28f0b411fd62fd812a8fcb06340ef8872827b078c2b3813d03951dbe24c863e8cbb07dc3244005800a1bca0e7c1cb039e064c04a464983b6039c1064005800a1c8a05dc3250ebd001605d800503ee1c5438983a186f20e7c45b88550af902ee05d872285970b2c11f8264817702ec38a42d7831a078445b8567051e1fd406180a5015607340ce860d0c2d030e1c285a70cb902ee00281f7035a0d740c681e10bc20e84011c5e1031a078445b856706ea0e043fa876f0afa1b4436786d50bb218342f3866d11da06740e681cb0202010c01982ff064216842dd85bf120619242e885ff0046009406180bb009204ac24082d68edf25642f0c18d03c21dba1d0c6c30d7a183430987f9033a07342be8033075602542f085d107420122199c3330fc90b5e1f08075001e0b5a3b7c9170d861af430686130edd0e861d483ab031a07844ac86c30d7a183430987f9033a07340e5857b008a0e824acc3a9075606340f088b70ace0e043fa85a10b7e1eec34689590af61b44367860d0bce240c0e64959831a078426a815f0996072c24d86170c1a19823fac18d0fe9255e363866d07b92546266878e92930b2c1f0494384660bea49fc23105f5240e0c681dd033a169c01985e3012923963e885328feb077409e87f50c110ac61db82b090a30edc4288838919f100438148a5880a100c2cf48918eee12fc3ba45fd86b217f2431c81b0c2d20d6112842c8f971e0c25f878083bb077408388ec8f7b075c070820c8edf067405081cc8d7311dc143847884cf003c133409f836a07dc241857b0afa0acc1d585310d5a1adc30585e70b66027a244c401091211da04fc18d03ee075c04f46118216184447645ad8216107a002c005096b153c39044838dae16cc36785e70da218340c681f703ae255a1d0c15f0b89027e0ce81cd041606bc1068033013e05e402485d10b8d0986019895081f7137c22040df85a60cc41ed4005800a037c1d0877b0ee21bf413080fb0ef1098619d8545073a09842a6877484c306ac19d818d02161004130861f0d9e1df40e381f703ae15ec48184cd127d0e861d086f285e30bc42d143d183ee06ec41a43a18e46037c38b815310150e7619d8540854312f444442618cea182c21088a5033d03ee0da853112861ab206fc71501be03ec0a9c39f0e250526225842881f7037c1cc8153000a1e943d3876f0e1615340da839d07421e6c0a488dd0f2614c435680fb0d6505260c681b50e9a0cbc29986ad0d66182c466863901f61e4c0bd81490f42092e22588e482931d341978413060e0b4c0a484c10b8617343158631049609840c2822b090621e20bdc40d05de18120a4c18d036a13f427c818102f6120c2e1862b0b6e24640ef811d0f8903ee3e7818d080e181417882ef023610dc26885c70b46049c08080fa8237044c08887bc81bf054c002811b0f4a1df43d3876f0e1615340da818d0f36037c3c984070a621ab4305860505e20bbc0a482a10e9a08cc19c83010086075c0ce42a18e160a8447287a0854306d429886b30f9e2334356860b080e16b416984bd06ee13f421b8181112105260a48233067210443e584b5085905263d281b50a621ad433686ad0c16206c3a6832f031a06d40eb887112b6067408086f10b360cf42e7841100920dd407283dc81bf15343cd81b50ede1df40a483d10a621ad433686b30c7223343be879b02921d3419788e50f4216b4169837506f60ddc1f086b90472111c2208173097613cc27e82a1058e06040bd83170b6e0cf42e180df0de11ae63be874d05a6098435c82250c5b0cf417d4149836a104c225844f0a621e843a686b30d6a16b4169832f0c7219b41ba837b06ee104419e86f1001e218c316801903ba041c0c08123090a05223fdc7fb0a61046e0a987210de6233c49286d10dae) (ReplayFast.packedGroup 6 0xf622dec5230b7918c60da86308d9b149c36647bf835a23c21d1c323074515b629487be895714a42b641e7835a079a103c52b040d0d96255836485970c8c1654881880e2202474c52711d126fe266857a8caf14ac32b49bd866e25324d6c2bd1359184602086109377001c02c49b98a5207842b349b786261b0a4dac8cd11cd0466361856681fb03f408c41eb83d6159a4d9c4d90af605844d8441980120162090c00f0372039c0c282d307c219a433585f30c6e23340908267083221e20a3c141028e08424d8c3ff086d26be0dd87b4924312fc4908888935b088412c49ab815208324d4c2e9075e21ba186c57d0193032418641838b6608420bec17d0305269e02f83b906190ac632787f90561213600781b910990ace0ed8566854f0a9c15984f8934b12fc46449a38a4614bc3e984209343121c20e499f86ce11a42bc49998922266420d48bf865222fa4cec7cf0da621f24cdc91f0419209e0738826933319e43628564810f015417f40698112021c0268068932f076c386486d821621b432b495b8dae1f862d9820a8bc7256c0e543118fc2193c4b4830b0622135c28c82eb05da178a4b4c7e10c9e25a24cac1bf0021264e293890692730cac45f42f186760bea177c2ef05e102be1b9855d019a02bc04c40c586da0d9c06280a51271264633b860d05aa10824c7c23904861c4419b831690eb149c24b88748edf149c3b7498d91ba1fa406c8066931715ec40b897502b21eea4c4c0190d1e126a20ac41505a9261e3da87d30c010b5628982d4930b12f43814183830616e24c0c3af0af11f7e02b81a88adb07a42b6463f8fbe18fc4c049838212260608187c892ff11741aa8540836706cc3f14887875e221a4bcc00f12f123c60eb818d11e10ede1db883892f70ba44bd497d844e100c210497b875e0c324bcc23d04c525de1d7857c92eb02fc060857c929314a40c281e9120d247e406861e82ab05840aa820a91c70dd41f948258b262092462c18511870b4c27e41e783ce041c0cd48b7867a0c02442c2af0869215e0f4820a903314cc40c820c847f0edc11f830a9087033c034483f8afa205c42143a387462522408c1c10a891fd608c84488fcb134c2e147d1892e16b414685648f7f07bc3df47bd842a09fa0fac1f50f7907761db81dc8d070e6c44b46318a4a042c44285308a730fe429c83f48bc710e402f811a89ff0e9449344a7866e0bfa252c4a7094a0082202c83f04c9056e16f827281ef056c07b81288627149c0f481ad02160f62012c491030a1b3c369880d119a009427f42a9880212fc20d82a591120a8e33a8696806f07b40718210804b1244293856703d607b40ed8565080a0a2c01282a3054a0aa415380c30b6e222417485dd0d321a5c329860306da024c01b8312880b159c2b281ed03d60a2c2f143d98cee183420e82d58a36066a069c0d301dd081e202818f0a3d081629381ef0932159a0abc4910a4e0ffc26186830af6055c21a867f1126203434c8567040e13ea0abc4c30d0615ec0ab857907fe124429382050d321a5c33b880d0fbe106c2b28567051a02b40a18616840b130c3418579055e08142bd815701960ffc248852709f2170c2e686470c621f4420d86790d8a159414583d905a91f461578213051209241d282d48d07130c29386d10da619dc44988cd0d05081626183ff0922149c10285790da21b4c33b88cd123e106a33ec33b062d081610284c307fe124429386990d2e1a5433b880d0ff21f7c20d85650ace15ec0a18229015a055c30bc5a10c11081626183ff0922149c27c84fb059e097420d86730cf21fe4362857b0aca159c0ab8609015a04fc2d04157898612440b08157040a184e33e84fa8c2303540334609855e032c3dd45c9808a06440ce45c1876620e22dec1b50c21137e26f844288e70c6c161883a88d70cd4195875a8823089417d4365846a230a1afc3b30af10b5e01e805884c31f440ce413b81e604ec09541dd899208fc4624095812a173c471871d03ee06b41ea81dd0b7a1b220eec1dd05ad05fe30b86d102fd07761da83b303c2063445b87e506be0df41bf81cd0b4217243dd86d7102105fe0e5846b0af503e635e85cb06cd025604a818d0b9e238c07c879f03ee075c0d6826081f30d2c07c858f10ae05fc305861f03b905fe0c681d7033a010c4a640f9869606b40eb81f7031a153c3b483b3076a1044304860b0c261fe430f81cb039a15ec105836502be05fc2e087bb08e603e43fa44118b1e150432b84110f0525ce1348971843a08da4b7c38705fd210e42183ba91c7238c38e496d87ee0ff415c82e291c706b44714411871e1042441c10b1105235e3008831110d02560d6818d0129098613088d6902307f4265857a896712cc408496b81660ff24a6c38f05fd187620386048bc70b5400c864a889f08cc227842a812b253404a85e303ee18722f1c5310d6e16f62d981dd83ee235a04ac1ad031a1e740fb81d70a621ab4355860b0bce1fe40ee8871033a07340e588170af6040406380330142057c01385bd0f76167c2ff85e3025605ec04a48e383ee235c148857c8c3b238c0eb82618c42187c30e860d0bce1fe40ee88ed039a09840e548d783ae235a4a1c349070e250a4a6c1f70afa1b4436b881b0b662534471c1d711c525a621a85190615259e2288546913b06e432e47e583c6))) (q (q (ReplayFast.packedGroup 6 0x7dc3b98711105a26fc3ba48a78aaa08dc14d88a6950b13fc3ae4a4b91e624bc20d48a79496229c17b81a8914f292c17f88a703452a0e0fb8736938707dc39848a98aaa28941498237003a0a6c1b989c306320bdc19e88a914951ea61ba82f914d629c4361867710362a0c3c287a90a5d2a0e366879713de1ed2540c02b11dd288e51184870cf21acc362853113721cd253fc6b31439218e39687850dfe25644318a1c94e329c42b488e911f529f653e84c3097e1e2a53ec78d099a1e5253dc45708ba08da4ccc7850f2e10044cc4a098eae0e943ba460194121ab41d286750c0129e638d84810e3929de24084bd129129d643e872694e702dc0d44a2d8b9e28b439b4a718bea1cb2537c2f5062d29a652985cf0e621cb439b848714d119be337885f94d6173c398872d0e6e1cd44e284870802217a536c6a50aca1b0c33b841b0e2d29ae50d87850a4e1e8a4ccc7850f4626643ce4a6991e6159436186bd0cee1fe4372841b142e15ea533c4230da1225644a89be8c27061425e84810c25298647a833b007a0c6a51dc7350f2e1e8c3ce8a3b0e0d297e3a2878b0eae2984375417f937e1cbc0c681e102fe26e2420c945146520c651e8a5f128a1ab435585e70ff21c8c2bd89d511ee1c34420883094671cd451987a494cb270c1b940958e6e1e9c04a870894c71c9c4f586f894c3090c4304a5f8f4a1e5c3a4875b0f1e26fc121889511011ac6358874a94bb1e6c24087a092b306344ac4a5b87320894528800d045a1de2285c08705fe2794028850b063529662e78a5393e2294a4e2c9c50de9295e3c487a70a4e1d7c3be874d0de21e8437282d306462086410826691af1cc439687270e6a1cac39983a511ad295652a837293ab2754380484b8f0a1e5c3d187490eb61e3c243884a94ab00fc17f4a538f0e14ac3844a51817615f43688677103628743c287970f46149c3604a4d84d22932527c72d0f121dc43738a3994722492526c21d04ad292e51e8a0d8b9e1cc439687370e6a1bd42438a0c94931e64523c4cd0f2128be398872d0e6a261c3994a1984da0a541704a1583621c7a058ca2f0dca15f4368881b0a62286201fc03f016123fe2a7855511fe1e9c46086e50f6e0aca372c6e50f4d1f4e3e988f30f56285429886ad0d5619d430587f90af6285c51187370cae1c22522c0af07e9290e0f486fe948314ec0d14a3f8e1a1c6c0ed8185097a12044834a3d947a14842948706947b1e8c2928708947712044dc4a3985222272352c6a514721e1a4d0c527134104c609880fe94731e6423f879e946f24c42984a358b9e251439a4a33812a1c1a518c7a70f121e4c39c879b0f42061425e81db13251f4e3e987a4945f19cc33c87f90d6615f429887a48c63001439b872d0c621cc2516c9f10b9e1ce4396872f02ae1cca058c0b101311de63d887490eb60c8c3bc4a2b805a00ac1004a29831a2102513c407086d28961378269062d288e47989f1143d28863c087530efe1d041218880943f1084366810b0e0528762978a1b8a42148c3c34a198f2e1e1436087a28c63121c31848318f3226fc3c847d38f2e1e143c787a3137e20c436640bb8f4a1e9c05d85210a5e1f4c372495192a21e5a50bc781099a1dfa50ac7a70f4a1e2446086310e1527863a589e10f3d284e3ae83a50ef5282e50587528ee71dcc1d287548eef1e843ac83a50eed284614889f893c31e9c3ae87990ef61e444f0892291e723cc3c084070efd283e3ad83a50ef12836200863081771df405d87a4916312fc4584a0b874a1dc2504c7710eea261c3bc46018eb61d4c3ac86010ead281e387871d0e361c644808714827f04fc0614a05870e0d2416f896f140727741fa484588a22112500c9b10fee14c24ffc11309a3134421b49fd878e0f0c01748e5852a0a6c1fe43038a4a0c0c17d8043064223940ce494b867a021a45fc6db10e7015445b408f811e252a40fc48112910a96441847f05491ac6377879f0d621dea02cc3010d2201621f5c3eb07ce0bea285c25300190536288850b029a061a3f0c7e10d911f96010823505f506f600e80b305c60fd2039c1bd001e14dc40f80728a0f0d344f182fe89ab13543f24501899a101c45f41418a0e14040a740a983d2188436186d110ae08343e088d10282262c05488729047082c411819a81a70ff406983f293f70d3c22e88ea93f3061432248138cae14ac1ff8812826704cc01745058a0a0fda4fbc2790b7127d60d188a7035127ce2bd881709b527c629385290dfd27be0d581a70f5527b6174839b10dd268620089a083cf167c2d0818f03cd27ae29488f0852f0fdc1fd829705c527a6290852e93cf0c644f2c03d00cd201619f880493c70e341c8802093c31f3c36984c310f9270e06a89c28a070fdc28183f493bf01e44eec0b301dd276e240870293b3112c22149d783b61bd24eac4cd0e05274e37b83290df1274617183f2939f232442a82b2939b0cfc18b484b8486133442549cb8566272642a8924938f1fe42e5857d0af20d9c0b282ad09b51b0620086c0938b042c39649c3808202624c2c705130a1c024e0c173005d202e295880a855311fc15448f18aea23c2002c19700091b3623386cc910714ac44147d18a521f4204ac5750129264e24889929333149c4cc485f8a46217a250c521094123c60cb8094800b15d400243d98a56) (ReplayFast.packedGroup 6 0x1b3438b426d812a0afc2aa8225070e0d2c1368455052608dc14a88a711f60e641df8a4d078223fe52984510ab21a941b8881f924e20c4368867711521aec47886fe87830d2c4b788a7077e0f040178051140a24b400643718ab21e243d3852711fd09b604a834b12de0e1c1368a7b0b26007414a83fd0a8a0204069426d857e11842aa881f012a0d2c4b782bf070e021c1368555044a263c2ac86a511e629f41b888a7073215e436887210cee1c5c293841a931f156451842bf8a9e02542aa82bf05f206a422b83870de6235c38689eb0e41235e46b87a691f70ef445348d78e72235c38542bf857e025422684570aaa207e2ac87210e46207c477c9eb0de5207e39787390e661bd439884c3103d0dc64778371056b00ac15a8a0291af14a42e742bf812a155415f85591256116c22682ff010e015c46b889d079e0f344f282590635235e22b845b046a25a422688fb11ad25a6171802b0572295247dc2ff00ae021c52080d2857f02542aa8457089a116c4d6855911de00ac15f82b50cfa23ec495c2f70a7e069a47dc2ff010e015c07783f511af27843918a7d0c021b4c4668a06913b299418c4269830a264a04ac0950712155404a82f904d21c7a431c9c90be909a613481a9147909a61c383750352173c13487370d5a20340b743d18e6e1e9c3ae877b074a0f42280c5f510aa2322134c6e50a6105be2b481db11a21bd2066c1db03d21bd2056c5690aca23ec24085f50e6502562a7855502de1564066809508b2112c38f87210a42089413480ad08be1c641128269015a1c8c38d84cd12961a2c29786ab0ff20cf6464870c84d31c8c19e87790e3e140429786ab0ff21c6438d84cd0af209a438a433d8e3e0cf42908720867b1c8c43188410f561c6438d87af0679218e391846b126214bc359863914be1c6419ec52f0d561acc3e78881099a0cf43878399131d217e39887990eea227437545018a2a14843bd87910eba1d2c3cc83a50a011fde26687f7108d11ae42f846b065a1cea420c34d010d19c62be89c3099a19c204ac5590aaa025227cc2c304b102b61de833714aa23bc15e8316812b0d7439189f5147a02541ea845e812b210404a8831027e1ab4359880d119a02b2145c9dd07ed04fe39988f10e0902b6240890b117612fc27d84f9015a0a2c09f48318e6223c4381404180820032337c9db0e0903360b780cd089615542ac802b11de165422c8259063e20c41b983c113ea19ba418c08b13ea20c4421c7230fa707dc386467183ee1cba2cac0d90fa509a61d28710819b05bc2aa8559046600ac477823505c616540668269079e0dcc06a831905ee06a4337ca3d08bd09a63bc82690eee210c338866f0a42284a338c6710a5d210e50787a48ce31ab4355880d0ff219c439c87a714ba0aca134c9f504d11f4e06a83728ce318c425f8600819b0f0406683728cdf1e9429087a68c03232453a872a88bf173c3864269947a09a451940cd819a0fe221ec0530a0d09a63bc86e504d10cf63fd87930ebe1d34121896884d314dc35587f9124e1c8a0c1c18503061ada095c1d1039a057409542618a4a0984298416f8a9e15640b740b181621c7a0abc1570e3905be19e855502de0e1c2328225108619ba0b7c16f08ca09a4137845f044a235c51283cf079a0dbc01782ff134624b4495416f88ca09b4137845f0c020e1c4b780510ce210f43e988a7077e13cc0b780ff00191f4e16088ee8ce309b4134826f140a0dc4337c59510c51806232826f08be0894300836f05fe021c028898d0ce11806232826f044a28943e9837505f2266405d8a6b13de19bc29886010eed1f4e11280870ce319c453587d30e3d235e53580bb0b9e235a502c00d125629141e083bf005d148e3c485230f490cf62ac833c938b07840e849a3863623de01e800c91b700fc0d4482d91ee1bca318c7570eea270c416433d8a9e0cf2058ca6b016214c44e187a90d5a1aac33a87f90d9a291c2bc433d8aaa18c419e8387044a210a42fc6e106521b7a421c3990e461a7638f866f0d3a0d34498469d8cde24c404387aa8cdf29ac058853115061ab433a866e867b15543188a6b044a0dbc19e826f10861a740438a34908729ac38f869d146d1b9650a86f2814f1de4535884b11e6287435686ab103619d43fc857d0af2285c4d1841b028a292436687310eae1e2c3ba83b7014e253a19ec22501120dbc1cc8a6b0dca210c0438321067a294433cca830cde19e4359852f0e3d210e535885f0b9e1cd4392832f0e551b96044868b0e3e29ac50e89310d5a02c433a866f15050226535874d0f4a1b943be8679065e29fa042c08911b6210c04248a18f121e6c3d386e50f6e23a2431c26f04da0fca337c66f0e2d1f4e297869d8d5a19d438b87210cdf1c6c49786ba8c631554318838714d6089447f869d04de09b422983f50e421c7c33787d30f5607dc4e187a914461bd234ec387044a0a4c11b8373052a022c453832105ee0d340e2ca6b038a0694353869d0d5a14bc39a87850f2e1e8c3838401090e21b234eca6b0cea22a40fb869d10c61e643848401114122a63968731138a1004210469d8c161a72453c37307ea033452a47a983ee1cb2337c2ff00a2021c0578a81140918c62aa8a6b044a23fc45488a704de114c479871f0e4218c43378a870f52021a543ca370d561fe43b9c70d124e)) (q (ReplayFast.packedGroup 6 0x2ec3028003002e04a424440bb855e0c2410c82488007181c2fd8002814f00e438b40898b2215ca039c54f00e5000e0ca800304fe11d423c848b01ed01ce1ae803914d6251435587f90d661f3c3568687101a19d404488f30e2e029c0fb871b0e321c8450f89b3134215dc2438877110223a43e38213051a050c07887d708ee0abc2d4812880731c8c38f80bb0072022c2ae854f0ab21c842908072807302ec2a7855d0ab2022c22c8038834b1cbc2668730807300e439040bb8a9e28f42ae8559011202ec5414193881210d2039c7210e1a01cc297853106421ecc498407394fa1ab435986ab101a1a1c46687f9134602c438d871d0e3229e4203890b054e01ca0bfc80d11c226e209fc5cd0c9604fa0a0c1e1031a072a09fc26304ca0a2416c40e381c616e209ac387108101ce0f181e503921ae44a74039807227a430d893110e61eba01cc35d0d5a1acc35587cf0ff21c3438c85210e361334203888110ee26fc38788490af227fc120823d03fe1c442e6811b0cc6064c1dd861d065e00d401c8073117d022e212808a817728f44a286ad0d56206c40687f90e1a1bcc38d81f702fd02c653e857a815f1d2c121875c814f1eac4f0871a813313344e4887c81131eac4a286ab10361fe42bd89d5011226fc0548790811302a43cc400b844a002c14d808901160264226845508a225cc17a8389070e19f42aa855d0ab20dc40538a53027e0714542877a814f166442c87768133155400583890112002c11285590aba09b410e823114de0e1c11681350175025e0f48706812b289c21d82430e89022e2aa808b13b61574136822d08c1022e045800b070e0e2417c808905360dd4112845712e619f42ac855d06e202540d381bf0ee502565298095016215dc534409594a6050446b816f10aa1802045c5550116022400582f50536276c4b983168117002c1c3838906ea08944ed8a6b0ab215744508095045a1de442587f7143a1ab4359880d0f9e15945108497090e2824053408986de002a01fc79f0a4e1e0a005c92b011215642a7808b012e087c2aa800b0aba0024057821d044a08c4116822f0132118401f802b005213cc3fa403f86e600fc52a83530a7e069204cc34b12d20fd204bc45108ae087c2aa855d001202bc10e82250cfa025c1b8877308be0d4c043409786960262045c5550aba022c495855901120efc014802d0732002c1128231045a025c1e9833b005211842858a530d4a207c3914097877e00b4116822f05c608c40148225012e14ec23081a3073223fa04bc34b012e0ff21dfc21d001608c411683cd077d04fe52986a511ae173c5318831027e1c94458872a879b0b1c27941a590420694529872c877f1fd423041c58d4a1b443678677101a0c7c3c381c50f050c7e2d686bb0e0507163c0898f0dfd022e2a7808a8163143c2e786d10cee22a2045c0890ab2022c2ae845108ae089405883530676155447d40b181121564045855d08a2115c1cc82250aaa02c20a0c5cf0e6d02c633888f30e2e249c39086d1077e149c33b8087143d022e2a7855901121574045409785fe1514059808101dd022e1de83990aaa115c112837108a2117422b850f0da2224c510808b0a4e1c82045c45d08a2115c4498a210cee292c39040899256119449580b1011608b410f854f0aaa15642ae8373043a08941188089012e165418f81358ef229ac09a87350f461e5c3c28a0f090e272a09aca6b0a5e0f4435686ab0cea1fe431881c514a21b04505409794d6236c506408b816224ac004821f015e276c1b9800b0ab215740458029012e04d41178141004107163d486c11505026628283f481170dcc045854f0aaa1574112803f0132006c17f850706e20c840e24141829e050428483f88163153c4958465125608b434e892b0aba15542ac82310b2e02c433c821d079a0f3c50c8449005d19e6112808914d6002c00487790cf2296a058c22501120e6438f80b10a1e1b4440d8a1d0f621a2c4a586e48d3b1554495855d0ab208c4112837107321a72338c7390f4e076c4d6450f8ce215e2224c4e70a1e05a422449e18ff6133438c4465846208b423249db846224aa425ca6b1095272636884071126211a4d6c7890f360afc3d349a394fa15e24ccc117005d264e09680fe931f07a4485492b8aba09b23fbc7a30f4e1e443ae87990e9614bc20387f68d9b00bc08b8130857f1b343db87c6826304c4017426f8e860ca43aa426d8a9e0afc2aa809504da09bc495845e8e5b173c418813f0e5a1bd425f82a4925711541498237003a0a6c22882251256021c4cc889d0732263a410c6a50f121e9c3d0877d0e9a1bc43cd852705a60cc441086ba931f15643528371131e293c2938992933315640438a570eef1a943bb898f8f3e2a0c49087988eef1ddc29387710ea60e94527477793261ddc4c7877105521dd24c9c6a50faa293c36886d70cee16cc35d885e931f1ddc1d2875305521d5a137c26d012a0afc2aa826f131e117e529845e931f117453d829b003a0a4c112892b0fba0bfc028898f113a0f3c1e6825900ce0c6a4c7c5590fba23ee3918773877e1dca137c2bf08c2155413682bf04de294c516426f857e089413783750e4215644798a6d0783149c38b426f8aaa09b41378723057e0894043855914fa0efc3008927073228921dfc7210da21b5c33b85b310be) (q (ReplayFast.packedGroup 6 0x842170c7190e46130c1cf857885b70614169800f01ce0f8c334866b0be618dc466888d04ca10cc461417589860c8c0ba83a50a32231a135c9db03fd05d64ce8846823314a41ec811880531a7438a82db07760e64391869d08a2161c47584e30b0621142ab8a2b02ea00a40a6826b079a061e170801f030d0eee16d81a3132a0a4c00d83bb07b611143c4875f01ce0f7c333880d0bea23a439c855b0f350f7e1ee83df06620b2444d874c888b114400d869d0526068c0df83bb088a161c2a98561073a1aec3ab444591d60c842c386c70cda0e7433843db85b6068c0df84510de21b842c3839c87770b6c0d181bf052611441dd86f10aaa161c47584e30dc60c8417486c10d861b1c329866d06160f6c11c82c9088a05340b485108d83068c0df82db0de2006c373829311d2154c37543bb864e0b6c14980e707ba199c40685f50e46155c38642db83460a4c00d83bb0d821ca416d87168e5306fc0d58399073e0e9446e874f0dc208bc2ae872685b71b040d181bf05260b6c36d871101ce0c9c1ee86670cca20343fc88e90dbb249c324c55b0e350b6e0d18575077626540df869d1136237412887e9131a0b6c06c88b314c10eee34e871500360a4c0d186490aba06fc34e855b0db616d4387892f01ce0cc41dd4649834606fc0d5869d0dba1c5439486490e191ca6149801b0ab229c2324c6c90b661b6c2ba88430c911b760d181bf03560a4c34e87150e521b8c36e839f10c51ca639a83310e5a0e7c11787288e6b08bc392472d904e249a35dc75311d21d72224c7510eba0de43a7429386ea1a7435c82930e421c542aa83cf86f21c4a149c3750d721c8436083790e260dd435d86c10526259c0df869d0d72006c2ac855d0e2e210c3918711074a1a2c224429386ea1aec360837912ce06fc228801b10ce23d4178805100ae00344c6829310ba122c389855d079e2272360c69d0e291aee34e83750d721c8438a872306f20cec1a987110db61c4c1d28a39090f157438644498a4e15f422486d7090e16cc42f46b98b1a15cc3ef84ae8d3b11442c9834b0a811a2e4cb87208cf324bc390401b88a2006c1b287df004119c637088990ea1198e0b588648ad7076c2b54661878e0cfc18c44f986360c5c06c84f88cbb18bc4f24631867600f431884728c970dd41784473867611cc3ec4631867613e4317c02b01b220ec33e44f993ca019c17f8009072608da01ec30100b200f400487d909f20c6a307c34b09e11826085849107b1180611c80bc843f07a410f45fb8a4e0aca2f1c8890d9623220dbc2bd0505067e105820d02f2038a022c1b7032201140cf45bd85760b1c1fd45ad8e1a26e4379452f891a123c2dd4257865214ba110c22104ad16ae46287428b53075c0c681f3024a178c4ae450d83621434468459583ae16f2151c2a310f1141e38b85070de515de00882748a8712e4465453f8f061dc432086e6833f14940cf45238e2a20f436d450f894a10a223dc47d08f5143648e86c28a1724c429945098f560982283c6570c1e220a282c5871279101636288cd11ce1e321d3ca53148610120bec2d30cce1a5c1d183e107c621e41d3817c89ff150427dc54306a60702279c45b0fdd008e294802289e3163c2a044e98e961dec09086ee813f06fc04f44b7906e239a245c869005d1226456857887db11f40a442c385860b1c220416b82d605a422143e987d20fb42a043e587ca0f9c2a0447984aa2732223c7cb0f1105d6160817102ea110a0b9c447088205cc279446b91221df2160c4471382110215ec2c1057a1102232c1bf0fb5118e15b83fa88bf101c23b407980f20fd2224c57d10aa159a21dc9750419109e39181570e31101635284050f050b9638c88af0e3509ce1398271052a0b9211ec1bf0479109644a888088471c5c38d847f0e39008e0118568880b1dfc3c38781030a12f4483401b80360b120c9c24503250f4e22b842682fb0e0c1c0817c87a313ec46c8210841f16cc10743cd8a220efe47c850c8777255c2b243a185320b921b8c47f1241048619881208223149c088420189ea08021b7c32310a5091e1238850837b28f42e740b7816e06f21aec3a112c90c26295899085fb14ac43640f18a4e03c217ac40713fd0abe0e384fe80e70d34039420188620802153c18d13890a3619189ec85130e2417d4017850a005a13fc52d08d509b626287ba84930e944574241806604aa11ec3470a8d08be2fa891f0cb908b606780ee843f108c054421992d2229a109c559096d055e38b81570e41080653e84bd0f3507fe1c3834b05f507b62028434810b01540df8353010907ae004806683cb076c44488370ad5078e015802909e106d60da8660838b12bc2b941bb805600b427482010b05000e2aa8002834f018c006407380a625ba01cc8d106ea0bf2001c54f00e61b0c00187a70072148c2ae87390566156446040738072000c3c480730f4906560eb81b10415050e49286f48007000c38f41118ede1edc07840f78b5614c2001c559000503c624c81ea8177044c26c89b0814f1adc2d986ad101a07b44d585688007029c001871a814f00e42a78a1a8007000c38c4073903626ba00bc2ab0f79000e039803908c6029c479825b037613340cb835d0a6228043fd86ad0d661aac3e787f9110226fc06582af0d0e044408984cd0c12171c2fd862f1192) (ReplayFast.packedGroup 6 0x44e2938675101a106c2b282250c95040e0898179023e085c2f8405f801e1c641ea840109ea1c4408187230aaa1c4c10b867f00bd085e293815b8cea203420d84110ac9040e1958243084a07e410b40178d3a1c641a585930802149c1ce88eb0e221c8c2668111139e056c33f87cf0cea1a1c36989a1083611d422f88af137e040c0ae801682b7133444088490472056c38741a38e2e24bc3db81a30de51a1638b892f0fba1edc379443b8e821edc37b443983f6244a0b1c43902c610d21dcc1fb08750c3626c86cc85bb266c2b4429b803a0b7414d80d2852719f410e82928017002c0ff42178486220421286850f9e07ec31d86d3076e085a06ac37f1229018e0e085048083094c12a806280130ee418640078012035400340098082035400447cb866e095418b47c99072135c44247c786fa15921dac3290e4d0e861da81fb0af909d60e081ae84e30e6446e424f889a0d3c119827104ea093c1d0412f83fe278c2af812f01fd1f0e1a582f10f3a034c1abc2950c890b3624088b0831306e400782cd0e9d05a61ab885880bf0bd402f414f825e053c07f816903111ef622b87e6856f09d413882b707430e84258430f86f20c3a208c37508210c3e1cd88b50519017e195824305d218d4328830f075a017c09f42b987321f62145c2e300560ae414547b7936e1f023a3c1fb12091bfe26586cd83f215ea35fc3ab12ea0f7235cc053096610a2322c2e3056e0f0c18b458d8f4a1b32286c77b05a61e7a0cfc1b9033d05f6191817c8a1314a42c6421f8a52087a21bc529105d0f7e0cb8508874f15841d343db8a420f6a1a2c5210a190c7620383de813714a421b40518a52263a006c05100190136026800c8013002404d4007800e026a033c00700cd0b6e0dc82da849b09341a2831c860b014c1c8830487c30e6c169868307c20de432244ab88fa128e390871d0e461bcc38c84c31291101638084a3080a12aa238c4710e1d1a6e41b88788c8b1dec07386ee8a7b0ebc38843f987ea14f41fc46318ca613aa29ac88b0a6918a61bc88d08717014c1c582fe8c130da41b380a1042a1f222dec5850a81024622a80908b1b02a40f486be8a2322bc4408399047219f21ecc71507b21c42048c091105513fe4aa877c89f3094c2204477869e2502151c18508fe0a8c4414433918a1d121fdc45711d50e4e0d687c303d2182436142bb8e061c141b886fe81df03bc2de82bb0865034607780d1052d0b1e30f895e84d31c144eb82690dfd0b060dc81ad0db103be14b80b501dd0a4e12c82b700560fea13dc79f0dde1dec0fe874a825309ec4fb408585261d1c22e801302520e4c04282c108a2154423b854f0e22152c16383af0e250e4e1c981298526114438c81290aa211dc2a7829308ba11443a3854b0a9a23cc421870f0d721b6c391871b0b6a133449c84250e2208e419d83d0825315442a7829308ba11443a384f90c620b04094854b0f2513e627c84770e1a144437944f98e8e1c5a23bc54f08ee0d0c1c9c35305261d1c2c6889f0a8a0b041cc87d9062e01ec17f8301072625ca23bc29308ba11443a385510a9e254c388854d0a96210c19d83d104721c6439184250e350f4618b831b09f203644f283008687254c38842c18e8e1c5c2a5855105821c32163c70b0f121ce4288879285831bcc40587228527153c2a5858d0a820cec1a5893706a60d3c190855105821c4c38887150e460ba442186db0e1e1c3407382af06de1b5438c866d05260f72160c58d09fd0aae46786fe82531d541d7876481230d0c22a825101220b1c1604017855604a42ff8629004e0ed400b40b5852e007405a89d081130e3c04441c9830a039c28984bd05420f4434b86a10d0e16cc23b81c913f116c60fb862705230a4432245498b6207f2242c6830d3623121e4c6f912760e942aa870a8247144c242812308ed012e1e4804a879712742a4404b879600ba018c07500ee00c402544eb86160e6c38943e384aa0b0c33e41fd85a60f8a027c04f001905de26c81fd0af503e61bc80f9121104ce0178117026613ac0bb47b3822e24b422147b184a6075618b83c3058104b609681d485830c6c160831684ff09fc3ad86ed06561d223d7c9e30fc91ea601787a5878e0c6406783f48f3b015c1c882fe8f1b1bc425f86ea89cf12fc3ce44e589ce139401747858d561fe43568603133d1de62c583c50b05016612c883b001201623bbc96b01a510ce21983f28ee714b44fa476f8af205942be46b9871e1ae23a9c72313021c423a7c5af0c72223448d82628dbb0ebc44386dc87df116c326823309e6265413a83ef12c51cd62c485408e5b0cb440a472989ee0842360c33f09e11aee3ef84b284e70cec128845511ba24cc139451b8a4e124448443e381ce0cc41f14437891e07bc2b34217801e04fa08dc51b031e06442d1811b0b8e136421b4105820a0bbc30240c585d20ebc062830b042e0a02338c1b1015114460c68812808f25ec1d78046899f0ba41d788c682b70d5422e815a8107014c0768082879b0d243fe42eb85d6103430243bf8e6e15743b64315869a24fa0c3c3cd030e0532031c06500c6122c006416b8cc605ac27383be85830c5406c82c0888b094444d8153057605ca1fdc3f307f610ce05a80ee87bf09ec267847487b7203c29843d9874a0e6c39183bb8aaa1c4a051c0e50146))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf20b4c16903c610ec1bc876305461bea0b4ca53030a05a40f1c7870e960a8c384416988761a6c45d4031810e11340d184c10e2a1a94018876d0f0e1d2c16988e70d321a7c35087dd0be618dc33685b309d21bbc426827b13f20f5c084837b06ee185c3584031832e05a41bc838307021f7439e87630dc60b4c47381b901ce003c19886990d2e176440680f1128e00c20b4c1850fba05a42a4873d0e82146c0ecc6c5119a11c20b4c6e70dc61b7c070c51b05a612da043c1a314fa05a438e81d903c607ac2aa80210d52021c3c5876509020de40c28549080a1f743744087897a24a40f786eb010e1f743814087830a23440f481ad0d8a1b2446685b304220394070808683df0cc416d41eb84021e4a0f1c1a308c107663a184bd0e89068e38e871b08aa062e25e871882d31e443cf84bd0f31056e2aa872282a30cfc4e6831b078e07aa0a7c63d050104ce0f7865905a904c61d085c309aa0d7a077c33b0ac204c4077893f11ee0bfa098c33b026208cc13a847282630cec18c82fb0d2204c41f28397053e10ba098c33b089a116c01e40ef81de0c04348841911ed03be1ba88df0de61134119856111a21b14466871d01de281a000c04900020902097c23308b60d3c15b412d8aea25dc1d788430ab61f5208fc4c907661fea089c1a9072a12cc17c842c8207231438740db868e1fc42c08318809b0d1c412804c816b0de42a44087830a1d142198879098a131c24984950b71019e033802b04ea20ea00ec055067e001c043801d07ce0e341c887d90cfa0b5c4b88300803b0bc4081821d094e01540038237003a26ec47b80870b1e008405a80e30e1502d63ec83990b1e02d417882250ab6036a05ac0b50e19040e02a84a7067e273418d83c713c9038e3d3878907261e8206dc6a514a61c5c18f86730ff21f52043c33f0a8a001c02a81c0800f015419f8021000e0e743e1838d13c60e3c230808712e6094c21f8301001a264c0974087867e273418d83c713ca07ac11b8300800f0cfc02a8007139a0c6c1e383e713ca129a003c58f0042109c19f80870f62095400382f1094e08dc00682950f661ea2003c33f0f62151c0d5858f0f3a0154010838707ce0e344f187d9046e001c180800d13ce036c096870d1086157c0a7847d0e3a061438b87210d161f842fd4087867e015404383eb06020bec0ff833f0f3a1f6400389e701b611844f1858f0042094c21f800d025a04ba043c58f00aa00844b9821d003e0e3414a829d094e002c006808707860f1c12c843f031604c410181330abd021e19f879d0fb208b429c4055867e01f442c81bf047a021c439805507e20f9c1c6835d12e619f203ec33f00fa163c2a2858f067e26f41c7808107fa0d5c17840b594a6038a03ec04d0e3a1c8438b807587261bca026c33f016a150403a81d50f62095402f804d07ce0c640328103034d013619f85470f62075412a88f500fa01341e381038f6600ba03ec33f063201f41fc40758d82008403a855b0206128a05ac71d016a163c077c021089a1bcc390852901de034438c410394f21c82077c70d0e46038e47886f2816b113419f8545016a0c6418d83c31076038c0778081116d03be226802107fa0e3c255842c80eb01d438640e385c60a6421640b58de61c7419f854500f602d42a8844d0e321c84068ca770c9102d6010870d137a01d639188ef0e4100862c4834b00421ef439a854508b601d4068880500fa02d2068c0210b1201d41a587bd0e3a05a439a845b0fe21c4406887190a961c8453b80710ded03462a9871a816b0f1418b8463052d01d62a9802106961cd422d85890fe21ef403a83c50aae03440f180ee80eb16241a580210fe21c64388802106961cd422d870f0e3600841a587bd02061c74038c6131245012e263826c80430d2c2c480710976038c03a85530aae1a7427784ed0e1a012c2a586a5020602d4010801f02260b8c47140218042278c1f9829505f5044e0f2871c80eb0d2c39a80e300e2118404284e1002e1c82038c0e300e216241a5854503561cd423285570e1a1c5c38786db001e152c39085530e36005c200846101a21c74218804b030a01d40a886c30d8a1b2433b85f303b216cc43a8115006e17aa071c7170b12155c1a5873512fe115407181038a961c82071c5270e321c742a98a3e80eb149c24882b280e301c42ab870d0e2e01d4380854b0f22154c49788f305f901d603a86f281a3160c51580d080eb1c5c03a834b0e6a01c42ab870d08c202142a98721125e1efa03ac54b0aa6294c1a5873508ba16242a281ab00e2155c386871711e61a9403a810b083a19ec3ff87e30e4101d6384898504d101c61a588250aae1c342a9871b0a0e1c7202fc86b05c5016e44486cb1301005e38b871b0802149c34286db125e068c0d581c1002e1c5407380290e32016c38789fb069e1c8c0ad807080b71c54007833100be175c333807500b601c439185550e260de418783dd05721c42038c6cf0cfe1444124871080bf1c5420085270cea2034089841b10ea1594484871107b2089c1c187130c7e15541768723099a24e200bc0110d3a1c641a585930356100436d8561002e1174387800f00be040c08985d70cfe1b3c28887230aaa155c40183c50e261c340dd868b00b619f414985fb04b20afc18086c503d608a4021868903b202e4038831d01c5) (ReplayFast.packedGroup 6 0x63414783d501860d8430280f5011e0784305880d01ae04144dc87e3028a14a42b481df0bce063414785a70ba616fc2ff819d1216000440a86b70b661acc2d785a10bda10240c2895d042207cc036811481af203406b85610176065c0e38553147503be40681e10a5226e42b4837f0a5e0a3c2f381e10a52063407780f30c09035e06b80bb0e3d035e06b880d0a5207842b489b9051e13d42f3860b031a06c44388605033a077c099841501ea16ec4c4840d08da074401985a281df103c24780f881af203429481e10ad20dd401a858b01ae0f1419b880307ee033c4ef84a681af00d41ea85550176035c406852903c215a44dc828f0bce182c0d8887103be051406180f30b75035e3b582e90eb5012606b8802806b03bc2aa80bb0c1620340f08529031a26e42b4847d051e0dd43518935022e1d8448b812b090214bc24787690ba216dc082819d02921d9430e80430ec20c0c01a822504660bfc024873d064201ac199835b0d660c1c31c897905e504ae2aa81170aa61d9a08bc5550176203429481e10ad224d407786a3032e1eac0f08529101a17bc2b4837f13720a3c2f3860b031a1f8c0ce81450b7e16ec2ff85d101e6181407a817f044a08cc39f85310d6618e407c800102560cd40078117011d03e62f3817b08da03e2079c36105de03cc15341178436098a082c1970f5503e604781d081df155405d860b101a07842948569036a24d2071c60b03c214a40c681b110e2105408240bd8aa624ba052c0a50e4502ee052815b0e260294391802111aa0de438a40a5814a182c32b40a5901a1f044f584f50a5206342f381f7027a23441478a29014a16fc346849b028211b400c865f101a23442f381f7145202943e0828f0a520634002860507aa0d841c240ad83b60f6a04fc09f0af1028e05d84d903f21a0204fc53d0e2501ee17888f500f611ca03fc1af00360702033c55b0e1901462c9897e809b1c84026871b0c9a250c1ac83ef0e3a116c01887130de629dc02887190d7a019c3fc875280cf0944222817300fe0b0c126404d8b3213ca01dc0770d3d00c6018802100cd00c6018804d0e2100c6018871d017a062c056809f00761bf41c9844f0ee100ee05680e30aaa00c438e8561017a01340c5865b089e027c0d586a513e21c5c1c986fb07921c0c15582e906f203e413e81850aca1b0c36286bd0d9219dc46685cb0b66239c1b489a105a2147c01d80a3130502b60718555006202f40c5844f0e2a0f3c1e0871d0062155c38680ad03b61b242d987150c821b6a071c0310ac202f40c580dd8b3211da018c031017a1c84033834f0b7902f6018871d009a019c2a58555017a1d5c39d87510eba112424082d301ba1be40f186e103fa26d433540dd8eba14a406e40bd80ce152c39087150e1e12ec38e818b00ce155401880ef017a038c191839b06f21a0c3348653061608e422040bd80ce152c39080670aaa1c3c08b80bd0ec1045e25d871d0316019c2a580ef0aaa1c3c08b871506460de40a9871b117619a432984eb0c020f0208bc5550d8e19b408b871502a70c8c1f04117901a1d843b386e30902039c0be40ef8e3a0134033854b0aaa145406e82e90ec21cf43b680e3017b02f437140e38ece12043b0873d05a61f7437d88e7106e068a06ec7570e761d443ae844905a6120425b88ba817b1c7419882d3031600c425d800f0372019203bc1b9001e039c19882d30bb618ec336807704ce07f4046c0430f99019622084430472043c0324067811a1c8a026c0311012019c0c584bb02a603740108555009a02d638e86db030a1c843898a790e2a02d4387406781ba01340c58031097613e404687a701c60cfc1ce882b003a02f422183e300be045c3ec81a712de019c0d480ee80cf0c040d48066834f2794067816988560be41fc411787ce27f42538117001a0702071c59907390376026871b0356062c38e808d006212ec36081690a961bc423580e301ba111a0b4c6c102d1038e48180bd08861d3411c810f0662003c169806584ca1fcc446404d8e36062c01884bb0e3a02340a981bf068e013436085bd0a8211ac385874d05461e242b78428809b0d1c0df84bb0316054c04680650e16038c02680db8b321fc2032c0210976062c0a981bf0e3600c427c871d03b21dec3a5870905461e1c05e844304aa036c0328999034d076601087150e361c7424081bf0976062c0a9855703b216b20c5c18b0e3a12f438d418b83161e2a0f1c1bf109d062e0c5871c834723440288928830307044044169802209ca084c7470fd6269a043c181092a21e2018c71b010e00c4078c54b0e4503860eb882281bb1d3423f80dd05461c2a06ec33b0e9a0b4c3ee86f107a2003c198823904ca18dc34c84fe806300c40ad808d8e36021e25f871c80631c74043844d006200840d1808d097e1c8a046c021088e1a943ca87990ece1e6c2938393030a13242658703011a1594078837f06fa00742dc875703f61f743a3878d0dae06e406e820e811b1e5429380210f361d1436186c50d7a19dc32988cd0ff2172c47382cf01c2106c20f8109011a0dfc1d085b8811b100c28c83a10b7217343dd8643114a0a04046836a81c300843cd874504be0974487801d0ead00c6043844d0d4a068c01887950f321e043a2876701c21dd2018c087089a1a940d1871d006205a43bd87710726)) (q (ReplayFast.packedGroup 6 0x66c3e483a1023504ae15e822082530f0c23c41278b262042091c0330142024a08ac8d10de5011e39080850b1e0454023838f06960bec17f8777052a0a2a08ac72100420d54278845b0e4602142a8854d02fe1c72089c3a10ede1eea086c27311ba226c22a83e881fb05b407e40f58922023c444402980360f0401440f38aa61c8a06dc1d714cd02d63c4879b130e1e82052c7570eb22694393409f8e220c9438a40398a4a07a40cc82d5008610841128038812b114c27180a50299020611783a907560e041c185b880c30bc40ae88f480af07a407388ab07060e0436186bd0d8e183432987f90cda172411d876f08720e8c0f387ba807b03d408a401f803e049c38f401f807a021438e803d0a961c8c2a8870d03ee007c1a785e1007a15342a8870d0a961c8c042854f00ae1f7401888c9030a1b4c46684fd0592018404083710dce1d8c2d8877081031d9c0be86ea80c3163c1c7879d01a5015e38680850062158407987d311921b5c2d9895f057500f600f85e102a5007e01e87230a96015c2a981c9039a00840a885550296155c386801f00c2050c018818b0eba1c240d685a9118a121434b86a106f61a1c2d981230251018601e87230a96015c52983fb0b0e115c27d4057803e1c4400f803d0e46008402b83530a96155419087210e1e054c2a987130e2a0f6436d837901ce0c3c1ee87190cd6006c466803102f5015e00f87110e1e00f439180210e2a00f4391854b0fba15542ab855302a60fec38e872100621c340308057016a240438d4061864600f4391854b0aaa154c0a983fb0e3a00c428a844d0fe210a42bf847d088221ec11c86310d31015610a8285029e025201ec01f007a0154042854d0a9e00c43ee809f0da6233436785e700aa02142ba80610aa21c342a6803103a21c72038c5710d720bfa02ac0550079018601e804700ab1f740d0404786a602141c7858f129a0bec42d808111ca25b201ec01f0e2200f400f85150a261b6c3878715008e02142a6854f0aa2183c38e80310e261c341d789390e32113421185e2808f0d2c36d832b0e42054c0d0813b0f3a1c743d786a7026e011c38c844d0312143c3698031013e157419e40478a52149c261810d00e2027c01fc5590e3500f62ba803d0db61c3c193803f0e42054c0d080470e3a006c38c80e7038d011e1d282cd0e36156c51c870c807f0e9428a80850a9a153c2a8871d0e3600c4389870d03ba09e413e887f008e1b3c36a85e70c061a1c33689610246018444b403d8e22007e00f81a1003e01540c0803d089a050201ec055003e0cec01e84730346279447a85711021007e02a803f003e044c35d812b11ea10a4226815c816b1a9c34b880d0e361c84240856b06f2060a02bc6e90e8600ec2d5401f80aa007c39180570aa600842aa80b4803f00fc209819700aa015c19d82770db61c84387871d001e036c3ce87af0d4e04dc00f8645026a1c6409e844d07c610a4287842b08fa06a401885e305f200342c6870c826b1c74261810d067a156c38d8a79034e0a82086c1850da21b4c36b85f3112623342d9884d0816222401b810d050e04d206dc71d0db615d419d85130e2a0b4c19880db0e32130c0f6823906360c5c1cc80d901be27941ba88f481b70cec06d4173885606a40aec65d08e500fe02b801d00aa074c2a5803f02ba1d2c3c381730ddd074e02b805503a600fc0ae872083a7015c00e87230a9a00c42a8833d0da623340bd871480ab1f7402b871d00aa06842a685510a9600c438688430e4615ec36786d30bce23340e8c8430a2e1bcc38a871b0e1e21ec237880081df14a43794057810a054c04281a101de015c53988f4839b1d2c29486f683931e642948702838f14541b7830f108606e62ae8712836b1c6c53c8889034f1a6434a88930ff214420d1c62f08e5068637985290e41062e29483790cde07920c1c7650ece0724371417f8e36210c1b8871682fb16c43ba412983ea04a20bdc1030e390486090871482bb149c3a086e7003a05720b9c77b0a1a01dc34f85f711ce105c426415d8ee201dc169869f0c4a239c2b1853e82a70f0439041518ef614a437e414b8eda14a437d41438f3e14a438240f38e0a14ac07941418e2e14ac37941218e2e1c7436d83d902421c3a09ec253044504ee1a587bc816f0c6405b82d6826b17a42dd412b8d7610b2093c773021d0496119833880c30d8c030411782861c2a087c5250de5018628b85b7129e074c09281270b8601842cd40ff8d5e189a04ac2850455000e2aa87231286052c0018231035200342ac80ff003e04d417b8117077a043c1cc8a7d13461b444498711012a1c62001c1ff000610aa08bc387022e0ad41414117870e0862082c03109ce1e5a07cc48f091a16da07ac1a10b8d037e261882901bd03ce3c180850f0d03be22b82c4815b1eb405640d781ae0bea071c9e3094d035e14d8236814b114c331408f8aa600c2037c25302a100d625c84ad0879000600080a48033090c0f640018c1614a4406803501ae04140f0856903be26e414787e3028a006434785bb07aa030c00080ef01c6126a000c529101a07842b4860b01ae04140ef818d13720a3c3f181450b7e17fc2d385d3033a179c485800101e6023c03781830a6103ce0f0818d039a0a9c0ae813a811f20344dc860b006a035c08287e3028a14a40f0856903be) (q (ReplayFast.packedGroup 6 0x1c3c012871d0016008c36d801d0e2a013408d80570e41001e012801b001600340158029006e00c438a83c7000e198402f80cf02d206a2018c00b0676006c38780250e3a008c36d83d500ee046c02680310c4a108c39089f90ab616f442140379012002a014c0230302002a012c00b0046021422887210052060200dc0910017006c34e800a8037008c00d84f5004a0134390858508ee00c4090402f8e46008c01786da804b0094390872300360f6438a80230db61544017c8431422249a012c01b09ea013200dc71507b21c7404287210052068401285cf0e1a1574389834300361c74042872106f200a40128723001a02e4218801708ce271c35e8114804b008c031400d8096008c01d834b004a002c037801d025211340d7802f038206a43d9800c80170094387804700421c8c2b0871d006e113438b8491007a084c005403d80461b6c388832b001e061435384310e260d0c36e805b03ba042436884cb0be600f201bc0230db61c441958021008e1c8c2b081850d4e00fc38986dd075e1b4436786d30dae17cc329880d031216cc426897b04761c5c0a9803700ba260c24887c6807f008c02386db001e158401081850d4e07fc112855d0e9e1a2c421862304150096023834b00421c8c2b083d50e3a008c008825b021a196c38881c107de1c5c0a980250dba1c4c0ff8225055200fa01dc04b0e3a061401180110db61c54026872100761154086834f0b7a1c4439185510e1a210c14882ae8077012c38e803b009a1c8438a80230db61c3c08d80578a9a108a01dc04b00631134026872102ce00c438e80230022093c01186db0e2a00ec387404d8e2a008c353871d0db60134226881d0e1e003c19882d300ca12ec01dc03b020501362b087150e3a1c5c03a80f501b9012e011808508a21394390869d0036005c26f80fb01fa00a40e088090a8e196c1ec871106421c3c095847b0095006e0a4847d004601fc19d87110d3a0f64227870f0642006c025c0850342008c16086f30e421a7438a86db03821f0428280570e45008e3ee86f3009a008c29d835300e2193422b81af0e3a1c6408987150096161439184c302061a543fc82e10e26022c144404b8e3a1c3c38a82d3035a1c842cc81e90aaa1c4c1bc88d10d8a1b2446685b302f6021c47387290096124c07285a080e3065c026871700e21c843db83930cf21c742c3859301c1008e1a980230a8d01c604287170a9a01f2026c35310b2150437980710e1e11742fe871d0e2e0e4c3908551009901f638e871b00620a92026c35300e21c3c2fe871710b21bcc085854108ba1c740c281410a8a06ac2a5804c80e301f438a835310b21bcc2a080710e4202142a7871d0e26023c22687170546153438d408f810a1c7412d854d0062040c34a87f90a960b82038c25b00fa1c541a988590de61504038871901e6115c38e8a770e36023c05d8066811f115c391815b0e260de446886c5119a023c0bd40f38d0a03cc1a988590d0a158403e857501c32964033407186a6216437980710a8101f61a988590de61504023811300e3114438e844d07261c5a026c6f30e1a210c41680e0804706fc37983530a8201c439080230232155439185930e3a02ec243402380e21c841a981bf0de6008c38e83930e2e041439a807d0962013418284a480fb06fc37980710e42008c38e83930e2e0d4c38981050e6a1c8c03e8711025a10a4367847d0b3904160df86f300e21c84011871d07261c5c38981e903421c541bc85690d8a23342f0871d030a1c3c45c887880e301c41a985bd0e4614b40df86f3010a1c5c2a6871d0e360414152407186a601c42a0411986a615042aa838b0a9e166416281190e2d008e042872106a61c4c427854111d606ac0df85930e461bcc0d087150b6a0de408a86c30d7a18343fc85cb024e008c085871680470404042872107961c6c1728149058a11f404e81e9139612242698022824f07a421b81b3033214740c7836906ce122405082ad00450466042872106a6213c0df86f303d215042c9871511d61c8c0d5810b0232126424b81270e2616d41bc8115086e1b0c35e851d031e064430683090b9618240cc4127810a1c842098559002d01d6387849100ea1b6c08dc2d300ee1a7c47340758fba01d207ac717017f155438980210e2a27ec38e851b0d8a233407a404b89ee012c10580bf0421044e028804681a31164119834905be15da049c6b50cda1aac3fc86be80f70ff407681c48047234435e85cb0afa07ec3b781e90226171c2ef82ef06d2048c0118191012501ce1c0848d0ac9014638c80d1028601441a585930a8a04f40108723032e049c03987130296046c1ba807a823707a429488d10e1e1c5c085811a829704f40a181970696049c03987130b2615140d580d100a2008439181e90a521c5c387871106860ffc08887b70146042c1d785f9092e046c468837f0b6e170c09a81fb0da2142433b8207032225f42cd40738696164c2a0800b00e6127a0a1c02101a21584213413d827a008439180d1125e1f0435e87f90d86224c33b81970286014445183a68287228c3c08511144104f6068892f0f821b0c189877e826f07a429486c30da223442b3813506fe03e205dc0bb058d034638c802102761c8c29488f10e1a034438e4135874217042e1411b835a0ffc36186bd0cee183444987f912fa) (ReplayFast.packedGroup 6 0x1fe419482e900de021c4bb4039800a1bcc0a980830f4e1edc00287a70f6a1ab440682050cea1f4406a85bb0c16042c0f4803911a210543e283790842003c3be822706921d32041c6f30106021403e407b874201ea042c00502a603da041c0050de6054c03e8497093214c435686ab10362034305860300021fe406a85a10b6e17740f480a9074207e43dd83b30ff60ab4085888f0f8a048c28e836c80fb0014390407b89aa1b340984079803a24ba037c7f900b613544c0405b8c9e1fe419482e912ee2604004823f02ca136a029c1f107b602ac130404b80ee0c62023c0e9028d0016012854b0aa2012c3918525008e0014386400f831e003a025c04b00a612a400f80470f561c2c37e805b0aa21bd407f891080a701bc00f80470f561c8c2a6855114fa1bcc29288f100a61caa037c04b089e092c00f80470f561c8c2a6855100de07dc03c852511e101e600f80470f561bdc37e832f0d5e020a037c72b0dea1cc43998525097e014e04289108097152c00f85510e1a011c0a085ce808f152c1c7806f069a012c023859105be01ea023c04b071e007c0298125028215342a8804700de0e3c02984830096010c04a4053804a1c8c02583cd0a9a007c02b81410aa22444419808c8097012c037834d071e0bfc0298088809700942a6806f071e022c2418043003e015c2a8882d014201bc1c785511086007c045862d044a120c0218057009608d403c86d11036043c2984079869a249c058839900fa0b8c03c8318809720b402b86f3011e012a045c54d0e46007c02b891101161b4440d85370a6214944e9406f871e01bc1a480910b220b7c06983fd01660bfa048c02500de0e3c04889bd0086153404ac01f024a050419c822500ae02d43798551105a210c02580db0faa09c405840918a9a01bc00f8911079a05040488a3680df01bc2a88097012a009204bc591071e025c2548572812f0cdc1c782fb0b22035c10e83d0812b007c02a810f1086007c02b85330d561fe4391891112ee1c42037c0250a9a0e3c4888095066e0bec00f89bd0086015c2a8882d108601bc3d289dd07ea0e6405186ab0ff2025c04c81168147015c51b85250dee234c36c40a18e1602660478738812f0cdc05887d500fa0e6405b4095803e015c02a853701231aac3fc808b0e45023e0eb82608107020c391406f852a01ba046c0a5075e25dc49289c3110e1cca045c711075e1f52044c4af0111021e06580c8810b0e7c3fd4083900e2442040c40702aa1342032c0d100ca150a02dc6fd00660cbc02d407f8a2604ca03ec3c30f9501de1de871280eb0e1c389402d805a05aa038c5210f7101be32282e680cf03bc0b7406586a20c12031c34d0105018627189d880bf09bc017405d86e61c4a02dc8cb0ded000e001895080af000c3724055800609fa028c003012d013600181bc8097000c5174047800628ca01fc003038500f600185968077000c3d1403780061d22019c0030e0d00c600186ec805f000c3c74023848a008c0c9402b8de618a438a402980061e8c39b85950f0d0096001871e8047058c26e40218a620004356401f800627d200ec5590e25006e1cf85a50033203430183791212145400f8366802f04042cf401183ee262c10485df0b4204e40e7400f8322168a006c2df0b160252005c1d7031a188430f860d0bce06740e5895902be031c01980a10b89001e0d885251065000e003872300421c54005872100061c5c05f80750e3a154c00b400b81e2001e0038721010a1c7402387150aea002c2da8551005d002e25a80078006001c38c856102ae005c2ac800b000e1c64001856102ae164c4bf870f00461b6c006837500c21c44195871701460444389834306fa0dfc12381090b71003600580070e32000c2b081570b2625fc387834b0a8a06ac00b87170a4e15d41ff80230db604442ad870d1086218c280868b0bea0b7426b86c30d92030433b85b310ea067a005c003000e1c642b08157002e1c5c29380230db61c5435381110146019c0408a388007001c38c80230db6003439185e10e1e004438882430656000c38a83d902ea1c74188863310c208941e980990e35000e00186f3000e002c02887208007008c003800d0bc21c3c36d80110e220cac38c8243001e1c8c001871d02761c541ec86a701ce0c4433285d50c660f74291808d10c1000e0118007001a178438786db00221c4419587230e3213d426781750e261c541a5826b0aba1e7421480030f5d0046003800d0e46002c38c80230022115c38e84c30032156c353833d0d16210c0c2895a8033003439180070e32004422b871d0986002c0da87208023008c40481c1000e008c2f08172801b00342f0870e801b002c39080210e2a155438983790826001c38c80230db6003c198800d08ae161c1ce871106860f64121828d0ca21954301863906ce0b2c4308055003e090c198828d0ca2203420388bd08d22422006c0070e321c8401087150aaa1c4c1bc80230db607bc38e400b80460044006854b001500362b08047010a04ba005c0850e3a001c38c872309861584023871500461b6c387800f06620b4c005800d00c2146400c8710801b1584023871500461b6c3878331010a1c7439180070e32002c030871107b2231a005c561008e1c54042871d0e46001c38c80230db60dd41c485b501bd001e003844d0036)))) (q (q (ReplayFast.packedGroup 5 0x1e4022805300170ca429a89a8800f00640328028800700940dc8003003200a400380710e161ce400086ad00621d7c39680150de1001e37980030862006401484f50112004400d80450046022c0eb8007124a23243a3818d102e002c0ca820d02f2262c4f98015010a0cb429986ad0c160bac47685c9002d006e0088019000600a406680150036007602a83ed0941006e2278028802b00d40a440118032004401181d7031a0f7c0218075094d004600c80030052112c00880770112210c01c83210f62012c1b280750c22017400e81b680230d040ea80410095001600a86ac800700640028723037200ec028802900ca00dc017803300ea0f54386818d03ee000410f861f0c6a1b3c02188570772232425382ff02b220fc001834d048600b2002c089000a01c438585310d5a00040dc8738800b06e400c802900ca0f5420984f5011200c429886ad0d561adc40685e70ff216cc00280870dea1be437b80cd00ce159c3a381f70652206414780a70022082a002c6b70b661aac3fc86b30c721ab430580050036119c01e400580f2014c0228023011600140bb8747032a0ca41db8871023a04fa01ec6ad00021cbc00a87268063006403a84a700861bcc03e80cd105a0982016c49d00ca00dc0188055106a218200dc6ad0d6600043e7872f0e4a1c9c0d288490e6100660128715011e01cc014844f003201c4385874d06f20cbc1a2401980fa00a4039844f011e00f4225843109ea006442e802d030e12ec1f6801a80330de41cf8089013e14cc04986ad101a006446880830df1023e04485cf03721c32046c0f90f8e16da039c0250112173c03980710efa1c2c0f483db06f223f2039c7150112173c38685310ab601f435587f905ca1c6c38c80890d5a203403986ab0ff21acc3e78407099a26fc21a86f3144e245c04d81610c2d00a60148024800b0014057408b800a2a0a044c005034100f6002803c8077001401d4087800a1c22042c0050ddd01e6002879080e300143d34053800a1d2a022c0050eb9008e0028736802b203446887c1051e0004301860b0d561adc40d87f90c9e16cc33883b70e8e0c343dd85c30c0e185430c85e5093600540a38145070a03a4022832d0189003e30287ed0046003a014c00500fa00a437981530a621ab440680bd0f810136249837d00e100e6299881b0ce100a638b800500721bcc0a9802900f203da014c005007200a402683be805300143798153005203dc1ea8499092e06e4066882d07b6014c0614029800a1bcc0dc802880b71c3c02d87108013193c3fc82e9075e260415880090ede136a041c6ab05d20ebc3c289c6807300e438b406f8c9e) (ReplayFast.packedGroup 4 0xe0038029000a112c2188003003213d4227803f0012003c04e82c4801f003c3914009889e004c004400f804a0154044850b0d5a1aac40687f90de601f402d809b00f60232004c00f01d60022007c44b069a01a407682c48013113c009834d08960b1400480d900c5002e1da8724800f00a40028019066e001c1e38319019e00262258149002a140a003c44b066e1ec442e848b029212e4256804f01c500160128003003200a40448017000e002400280890e161c0437b800b0df100260088070800b104c27a80050f261d7c3a681e905d2090c194825707b6128435686b30d561adc1be837f101a182c3e7864f0b660eb443783b10012171c3dd80270b86168434980f900fe003a004c1e90102058c03f8988800b13d40f480050eaa1d0c02f8533068a1284355837f001201bc07c400587aa104c27a800500aa01ac00d8530800b07a4299834509421ab435986ab0d6e206c00d837d06fe182c31c87f90b6617041868135026e18ac32385b7000a0b640a281470e760664036891880371ab435586b7101a1fe42d980d511a21f041d0830d026a0df42f280470b6d005e39186f30e32006419b80290006104c27a808900fa186c35686ab1036203430587f901aa07a446887c1061a0dd41be813705fe26240218107033100561c882c48023)) (q (ReplayFast.packedGroup 3 0x14c41ed86ad0d561adc1bf880d0ff216cc2b683b90dfe047c02685b88003015c0128005000e000403e8003005200342ab80cd003a00a401f8008800301f40018557000a00a400380030de6154c1dd8089019a002c03280008017019400540018a66128435686b30d56203400087cf0c9e035439787310e4a1c9c07c8243075a243417a83b10b85002e010800a800f01f400180050052001c271844b00c221743bc804902e1001e00180050b16155c1e280070376000c1e2802900ca0cdc02c8316800f001400183c50b16155c0dd83410052019418b8259062a0dd4056870c800b01f400183bb01122514356880d0055) (q (ReplayFast.packedGroup 1 0x94379807d00061eac00080890a621ab440687c10aa629e2001c723000a06e400080030e3900162ba88430f560224298881b0151000e0f487ab0112) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h20 h27 h32 h52 h59 h61 h64 h82 h84 h89 h91 h94 h96 h106 h122 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1581 u91 91) u96 96),(R u57 Z2493 57),Z3525⟩,⟨Z565,(R Z1875 u5 5),Z2755,Z3787⟩,⟨(R u20 Z847 20),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2896,Z4057⟩,⟨(R u20 Z1176 20),Z2343,(R u125 Z3240 125),Z4148⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u65 Z1679 65),(R Z2565 u52 52),Z3616⟩,⟨(R u6 Z638 6),Z1958,Z2783,Z3832⟩,⟨(R (R u20 Z977 20) u52 52),Z2223,(R u57 Z2947 57),(R (R Z4075 u27 27) u91 91)⟩,⟨Z1295,Z2386,Z3320,Z4164⟩⟩,⟨⟨(R u65 Z405 65),Z1752,(R (R Z2641 u113 113) u123 123),Z3668⟩,⟨(R u7 Z695 7),(R u71 Z2000 71),Z2810,Z3875⟩,⟨(R u6 Z1073 6),Z2256,(R (R Z3099 u122 122) u123 123),Z4106⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2412,Z3380,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩,⟨⟨Z487,(R Z1820 u52 52),(R Z2696 u84 84),Z3756⟩,⟨(R u32 Z749 32),(R Z2059 u72 72),Z2834,Z4022⟩,⟨(R u7 Z1127 7),Z2283,Z3158,Z4132⟩,⟨Z1488,(R Z2460 u64 64),Z3445,Z1488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1601 32),(R u57 Z2502 57),Z3563⟩,⟨Z579,(R u6 Z1918 6),Z2759,Z3806⟩,⟨(R u20 Z858 20),Z2181,Z2904,Z4061⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R u106 Z2361 106),Z3296,Z4152⟩⟩,⟨⟨(R u71 Z311 71),Z1705,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3620⟩,⟨(R u6 Z648 6),(R u7 Z1968 7),Z2790,Z3854⟩,⟨(R Z1025 u5 5),Z2231,(R u57 Z2953 57),Z4081⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2390,Z3328,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R Z1768 u3 3),(R (R Z2646 u113 113) u123 123),Z3690⟩,⟨(R u7 Z703 7),Z2011,Z2814,Z3879⟩,⟨Z1079,(R u106 Z2260 106),(R Z3104 u122 122),Z4110⟩,⟨Z1430,Z2416,Z3386,Z1430⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1828,Z2703,Z3760⟩,⟨(R Z761 u8 8),(R u57 Z2076 57),Z2840,Z4026⟩,⟨(R u71 Z1142 71),(R Z2299 u61 61),(R (R Z3181 u61 61) u64 64),Z4136⟩,⟨(R u32 Z1494 32),Z2466,Z3491,(R u32 Z1494 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R u32 Z1613 32) u64 64),Z2511,Z3570⟩,⟨Z599,Z1926,Z2764,Z3823⟩,⟨(R u20 Z902 20),(R Z2195 u59 59),Z2910,(R (R Z4067 u27 27) u91 91)⟩,⟨(R u57 Z1226 57),(R u106 Z2368 106),Z3304,Z4156⟩⟩,⟨⟨(R u1 Z370 1),(R u106 Z1727 106),Z2594,Z3651⟩,⟨(R u70 Z664 70),(R u7 Z1977 7),Z2794,Z3861⟩,⟨Z1041,Z2241,(R (R (R Z3074 u52 52) u59 59) u64 64),Z4085⟩,⟨(R u32 Z1388 32),Z2395,Z3337,(R u32 Z1388 32)⟩⟩,⟨⟨(R u106 Z457 106),Z1780,Z2678,Z3718⟩,⟨(R u71 Z720 71),Z2025,Z2819,Z3883⟩,⟨Z1110,(R u106 Z2264 106),(R u125 (R u121 Z3138 121) 125),Z4124⟩,⟨(R Z1453 u61 61),Z2432,Z3415,(R Z1453 u61 61)⟩⟩,⟨⟨Z548,Z1849,Z2712,Z3773⟩,⟨(R u1 Z795 1),(R u57 Z2083 57),Z2855,Z4031⟩,⟨(R u71 Z1153 71),(R u125 Z2316 125),(R u125 Z3187 125),Z4140⟩,⟨Z1500,Z2477,Z3509,Z1500⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u1 Z1655 1),Z2560,Z3596⟩,⟨(R Z627 u69 69),(R u70 Z1947 70),Z2771,Z3828⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57),(R (R Z4071 u27 27) u91 91)⟩,⟨Z1290,Z2382,(R Z3314 u96 96),Z4160⟩⟩,⟨⟨(R u1 Z383 1),Z1746,(R (R Z2618 u52 52) u59 59),Z3656⟩,⟨Z686,(R u71 Z1993 71),Z2801,Z3866⟩,⟨(R u6 Z1060 6),(R u106 Z2251 106),Z3095,Z4089⟩,⟨(R u32 (R u20 Z1392 20) 32),Z2401,Z3373,(R u32 (R u20 Z1392 20) 32)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1795 u67 67),Z2685,Z3735⟩,⟨(R u71 Z730 71),(R Z2035 u8 8),Z2824,Z4016⟩,⟨(R u7 Z1120 7),Z2269,(R u125 (R u121 Z3148 121) 125),Z4128⟩,⟨(R u32 Z1483 32),Z2437,Z3434,(R u32 Z1483 32)⟩⟩,⟨⟨Z554,Z1860,(R Z2726 u61 61),Z3780⟩,⟨(R u1 Z811 1),(R u106 Z2161 106),(R (R Z2880 u52 52) u64 64),Z4053⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2332,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4144⟩,⟨(R u32 Z1543 32),Z2485,Z3517,(R u32 Z1543 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1582 u91 91) u96 96),(R u57 Z2496 57),Z3531⟩,⟨Z575,(R Z1901 u69 69),Z2756,Z3789⟩,⟨(R u20 Z849 20),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2899,Z4058⟩,⟨(R u32 Z1178 32),Z2345,(R Z3262 u123 123),Z4149⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1687 u105 105) u113 113),(R Z2567 u52 52),Z3617⟩,⟨(R u6 Z641 6),(R u7 Z1962 7),Z2784,Z3833⟩,⟨Z1013,Z2228,(R u57 Z2948 57),(R (R Z4076 u27 27) u91 91)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2387,Z3321,Z4165⟩⟩,⟨⟨Z421,Z1754,(R (R Z2642 u113 113) u123 123),Z3670⟩,⟨(R u7 Z697 7),(R u71 Z2002 71),Z2811,Z3876⟩,⟨(R u6 Z1074 6),Z2257,(R (R Z3100 u122 122) u123 123),Z4107⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2413,Z3382,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩,⟨⟨Z504,(R Z1823 u52 52),(R Z2697 u84 84),Z3757⟩,⟨(R u32 Z751 32),(R Z2060 u72 72),Z2837,Z4023⟩,⟨(R u7 Z1129 7),Z2285,Z3176,Z4133⟩,⟨Z1490,(R Z2461 u64 64),Z3446,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u32 Z1609 32) u64 64),(R u57 Z2503 57),Z3564⟩,⟨Z580,(R u6 Z1920 6),Z2760,Z3811⟩,⟨(R u20 Z860 20),(R Z2191 u59 59),Z2906,Z4062⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),(R u106 Z2362 106),Z3298,Z4153⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1718 u2 2) u42 42),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3632⟩,⟨(R u6 Z651 6),(R u7 Z1973 7),Z2791,Z3858⟩,⟨(R Z1027 u5 5),Z2232,(R u57 Z2955 57),Z4082⟩,⟨Z1375,Z2392,Z3331,Z1375⟩⟩,⟨⟨(R (R Z446 u2 2) u42 42),(R Z1772 u3 3),Z2674,Z3696⟩,⟨(R u7 Z706 7),Z2016,Z2815,Z3880⟩,⟨(R u70 Z1093 70),(R u106 Z2261 106),(R u125 (R u121 Z3132 121) 125),Z4111⟩,⟨(R Z1450 u61 61),Z2418,Z3388,(R Z1450 u61 61)⟩⟩,⟨⟨Z527,Z1830,Z2704,Z3761⟩,⟨Z772,(R u57 Z2078 57),Z2845,Z4027⟩,⟨(R u71 Z1146 71),(R Z2301 u61 61),(R (R Z3182 u61 61) u64 64),Z4137⟩,⟨(R u32 Z1496 32),Z2467,Z3498,(R u32 Z1496 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u1 Z1644 1),Z2541,Z3589⟩,⟨(R Z601 u5 5),(R u70 Z1938 70),Z2767,Z3824⟩,⟨(R u20 Z905 20),(R Z2196 u59 59),(R u57 Z2916 57),(R (R Z4068 u27 27) u91 91)⟩,⟨(R u57 Z1235 57),(R u106 Z2372 106),Z3307,Z4157⟩⟩,⟨⟨(R u1 Z373 1),(R u106 Z1733 106),Z2613,Z3652⟩,⟨(R u70 Z670 70),(R u7 Z1978 7),Z2796,Z3862⟩,⟨Z1043,Z2242,(R (R Z3075 u59 59) u64 64),Z4086⟩,⟨(R u20 Z1389 20),Z2396,Z3339,(R u20 Z1389 20)⟩⟩,⟨⟨(R u106 Z460 106),Z1786,Z2679,Z3719⟩,⟨(R u71 Z721 71),Z2028,Z2820,Z3884⟩,⟨(R u7 Z1113 7),(R u106 Z2265 106),(R u125 (R u121 Z3142 121) 125),Z4125⟩,⟨(R Z1454 u61 61),Z2433,Z3417,(R Z1454 u61 61)⟩⟩,⟨⟨Z551,Z1850,Z2713,Z3775⟩,⟨(R u1 Z798 1),(R Z2086 u42 42),Z2856,(R (R Z4048 u27 27) u91 91)⟩,⟨(R u71 Z1155 71),(R Z2324 u105 105),(R (R Z3210 u94 94) u122 122),Z4141⟩,⟨(R u32 Z1536 32),Z2482,Z3510,(R u32 Z1536 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u1 Z1656 1),(R Z2562 u52 52),Z3613⟩,⟨(R Z628 u69 69),(R u70 Z1949 70),Z2776,Z3829⟩,⟨(R u20 Z952 20),(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57),(R (R Z4072 u27 27) u91 91)⟩,⟨Z1291,Z2383,Z3317,Z4161⟩⟩,⟨⟨(R u1 Z385 1),Z1748,(R (R Z2619 u52 52) u59 59),Z3658⟩,⟨(R u7 Z688 7),(R u71 Z1994 71),Z2806,Z3868⟩,⟨(R u6 Z1063 6),(R u106 Z2252 106),Z3096,Z4103⟩,⟨(R u32 (R u20 Z1393 20) 32),Z2404,Z3375,(R u32 (R u20 Z1393 20) 32)⟩⟩,⟨⟨Z474,Z1799,Z2687,Z3743⟩,⟨(R u71 Z732 71),Z2043,Z2829,(R (R Z4017 u27 27) u91 91)⟩,⟨(R u7 Z1122 7),Z2274,(R u125 (R u121 Z3149 121) 125),Z4129⟩,⟨(R u32 Z1485 32),(R Z2456 u64 64),Z3437,(R u32 Z1485 32)⟩⟩,⟨⟨Z556,Z1866,(R Z2749 u113 113),Z3783⟩,⟨Z814,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z2881 u52 52) u64 64),Z4054⟩,⟨(R u20 Z1170 20),Z2333,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4145⟩,⟨(R u32 Z1544 32),Z2486,Z3519,(R u32 Z1544 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1583 u91 91) u96 96),(R u57 Z2497 57),Z3542⟩,⟨Z577,(R u6 Z1912 6),Z2757,Z3791⟩,⟨Z854,(R (R u106 Z2169 106) u122 122),Z2902,Z4059⟩,⟨(R u32 (R u20 Z1181 20) 32),(R Z2351 u42 42),Z3291,Z4150⟩⟩,⟨⟨(R u7 Z296 7),Z1693,Z2579,Z3618⟩,⟨(R u6 Z642 6),(R u7 Z1965 7),Z2785,Z3835⟩,⟨Z1019,Z2229,(R u57 Z2950 57),Z4078⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2388,Z3323,Z4166⟩⟩,⟨⟨Z424,Z1760,(R Z2643 u113 113),Z3677⟩,⟨(R u7 Z700 7),(R u71 Z2003 71),Z2812,Z3877⟩,⟨(R u6 Z1076 6),Z2258,(R (R Z3101 u122 122) u123 123),Z4108⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2414,Z3384,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩,⟨⟨Z507,(R Z1824 u52 52),(R Z2699 u84 84),Z3758⟩,⟨(R u32 Z755 32),(R Z2061 u72 72),Z2838,Z4024⟩,⟨(R u7 Z1130 7),Z2289,(R (R Z3179 u61 61) u64 64),Z4134⟩,⟨Z1491,Z2462,Z3469,Z1491⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57),Z3566⟩,⟨Z587,(R u6 Z1923 6),Z2761,Z3816⟩,⟨(R Z870 u2 2),(R Z2193 u59 59),Z2907,(R (R Z4063 u27 27) u91 91)⟩,⟨(R u57 Z1223 57),(R u106 Z2366 106),Z3301,Z4154⟩⟩,⟨⟨(R u71 Z313 71),(R u106 Z1721 106),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3641⟩,⟨(R u6 Z653 6),(R u7 Z1974 7),Z2792,Z3859⟩,⟨Z1035,Z2233,Z3052,Z4083⟩,⟨(R u32 (R u20 Z1386 20) 32),Z2393,Z3333,(R u32 (R u20 Z1386 20) 32)⟩⟩,⟨⟨(R u106 Z451 106),Z1777,Z2675,Z3697⟩,⟨(R u71 Z714 71),Z2022,Z2817,Z3881⟩,⟨(R u70 Z1099 70),(R u106 Z2262 106),(R u125 (R u121 Z3136 121) 125),Z4112⟩,⟨(R Z1451 u61 61),Z2419,Z3390,(R Z1451 u61 61)⟩⟩,⟨⟨Z538,Z1837,Z2707,Z3762⟩,⟨Z778,(R u57 Z2080 57),Z2849,Z4029⟩,⟨(R u71 Z1148 71),(R Z2302 u61 61),(R Z3184 u64 64),Z4138⟩,⟨(R u32 Z1497 32),Z2469,Z3500,(R u32 Z1497 32)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u1 Z1647 1),Z2548,Z3591⟩,⟨(R Z602 u5 5),(R u70 Z1944 70),Z2768,Z3826⟩,⟨(R (R Z924 u3 3) u27 27),Z2214,(R u57 Z2917 57),(R (R Z4069 u27 27) u91 91)⟩,⟨(R Z1237 u27 27),(R u106 Z2374 106),(R Z3312 u96 96),Z4158⟩⟩,⟨⟨(R u1 Z377 1),(R u106 Z1736 106),(R (R Z2615 u52 52) u59 59),Z3653⟩,⟨(R u70 Z674 70),(R u71 Z1988 71),Z2797,Z3863⟩,⟨(R Z1056 u69 69),Z2243,(R (R Z3076 u52 52) u59 59),Z4087⟩,⟨(R u20 Z1390 20),Z2398,Z3341,(R u20 Z1390 20)⟩⟩,⟨⟨(R u106 Z463 106),Z1789,Z2681,Z3721⟩,⟨(R u71 Z723 71),(R Z2033 u8 8),Z2821,Z3885⟩,⟨(R u7 Z1116 7),Z2266,(R u125 (R u121 Z3143 121) 125),Z4126⟩,⟨(R (R Z1475 u89 89) u94 94),Z2435,Z3432,(R (R Z1475 u89 89) u94 94)⟩⟩,⟨⟨Z552,Z1851,(R Z2721 u61 61),Z3776⟩,⟨(R u1 Z802 1),(R u106 Z2154 106),Z2859,Z4049⟩,⟨(R u71 Z1156 71),Z2329,Z3211,Z4142⟩,⟨(R u32 Z1537 32),Z2483,Z3512,(R u32 Z1537 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u65 Z1670 65),(R Z2563 u52 52),Z3614⟩,⟨Z633,(R u70 Z1950 70),Z2780,Z3830⟩,⟨(R u20 Z963 20),(R Z2221 u123 123),(R u57 Z2928 57),(R (R Z4073 u27 27) u91 91)⟩,⟨Z1292,Z2384,Z3318,Z4162⟩⟩,⟨⟨(R u65 Z396 65),Z1749,Z2627,Z3661⟩,⟨(R u7 Z691 7),(R u71 Z1997 71),Z2807,Z3873⟩,⟨(R u6 Z1067 6),(R u106 Z2253 106),Z3097,Z4104⟩,⟨(R u20 Z1395 20),Z2409,Z3376,(R u20 Z1395 20)⟩⟩,⟨⟨Z478,Z1800,Z2690,Z3746⟩,⟨(R u32 Z745 32),Z2051,Z2830,Z4018⟩,⟨(R u7 Z1124 7),Z2276,(R u125 (R u121 Z3150 121) 125),Z4130⟩,⟨Z1486,(R Z2458 u64 64),Z3441,Z1486⟩⟩,⟨⟨Z559,Z1869,Z2753,Z3784⟩,⟨(R u65 Z830 65),(R u106 (R Z2165 u105 105) 106),(R (R Z2884 u52 52) u64 64),Z4055⟩,⟨(R u32 Z1172 32),Z2337,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4146⟩,⟨Z1549,Z2487,Z3522,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1589 32),(R u57 Z2499 57),Z3555⟩,⟨Z578,(R u6 Z1915 6),Z2758,Z3803⟩,⟨(R u20 Z856 20),Z2170,Z2903,Z4060⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R u106 Z2356 106),Z3295,Z4151⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1696,(R (R Z2588 u113 113) u122 122),Z3619⟩,⟨(R u6 Z647 6),(R u7 Z1967 7),Z2786,Z3837⟩,⟨Z1022,Z2230,(R u57 Z2951 57),Z4080⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2389,Z3325,Z4167⟩⟩,⟨⟨Z433,Z1763,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨(R u7 Z701 7),(R u71 Z2004 71),Z2813,Z3878⟩,⟨(R u6 Z1077 6),Z2259,(R (R Z3102 u122 122) u123 123),Z4109⟩,⟨Z1428,Z2415,Z3385,Z1428⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z1825 u52 52),Z2700,Z3759⟩,⟨(R u32 Z758 32),(R Z2063 u72 72),Z2839,Z4025⟩,⟨Z1132,(R Z2297 u61 61),(R (R Z3180 u61 61) u64 64),Z4135⟩,⟨(R u32 Z1492 32),Z2464,Z3483,(R u32 Z1492 32)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R u32 Z1612 32) u64 64),(R u57 Z2506 57),Z3568⟩,⟨Z590,(R u6 Z1925 6),Z2762,Z3817⟩,⟨Z898,(R Z2194 u59 59),Z2909,(R (R Z4065 u27 27) u91 91)⟩,⟨(R u57 Z1225 57),(R u106 Z2367 106),Z3302,Z4155⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u106 Z1724 106),(R (R Z2593 u82 82) u122 122),Z3645⟩,⟨(R u70 Z661 70),(R u7 Z1976 7),Z2793,Z3860⟩,⟨Z1037,Z2240,(R (R (R Z3073 u52 52) u59 59) u64 64),Z4084⟩,⟨(R u32 Z1387 32),Z2394,Z3335,(R u32 Z1387 32)⟩⟩,⟨⟨(R u106 Z454 106),Z1778,Z2676,Z3716⟩,⟨(R u71 Z717 71),Z2023,Z2818,Z3882⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2263 106),(R u125 (R u121 Z3137 121) 125),Z4123⟩,⟨(R Z1452 u61 61),Z2421,Z3412,(R Z1452 u61 61)⟩⟩,⟨⟨Z540,Z1839,Z2710,Z3763⟩,⟨(R (R Z786 u72 72) u96 96),(R u57 Z2081 57),Z2850,Z4030⟩,⟨(R u71 Z1152 71),(R u125 Z2305 125),(R u125 Z3186 125),Z4139⟩,⟨Z1499,Z2475,Z3501,Z1499⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u1 Z1653 1),Z2559,Z3593⟩,⟨Z610,(R u70 Z1946 70),Z2770,Z3827⟩,⟨Z937,(R (R Z2217 u105 105) u123 123),(R u57 Z2918 57),(R (R Z4070 u27 27) u91 91)⟩,⟨Z1269,Z2379,(R Z3313 u96 96),Z4159⟩⟩,⟨⟨(R u1 Z379 1),(R Z1742 u66 66),(R (R Z2616 u52 52) u59 59),Z3654⟩,⟨(R u70 Z677 70),(R u71 Z1991 71),Z2800,Z3864⟩,⟨Z1057,(R u106 Z2250 106),(R (R (R Z3077 u52 52) u59 59) u64 64),Z4088⟩,⟨Z1391,Z2399,Z3372,Z1391⟩⟩,⟨⟨(R u106 Z466 106),(R Z1794 u67 67),Z2684,Z3733⟩,⟨(R u71 Z729 71),(R Z2034 u8 8),Z2823,Z3886⟩,⟨(R u7 Z1118 7),Z2268,(R u125 (R u121 Z3144 121) 125),Z4127⟩,⟨(R u32 Z1482 32),Z2436,Z3433,(R u32 Z1482 32)⟩⟩,⟨⟨Z553,Z1852,(R Z2722 u61 61),Z3778⟩,⟨(R u1 Z804 1),(R u106 Z2158 106),Z2863,Z4051⟩,⟨Z1158,Z2331,Z3231,Z4143⟩,⟨(R u32 Z1538 32),Z2484,Z3514,(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u65 Z1673 65),(R Z2564 u52 52),Z3615⟩,⟨(R u6 Z635 6),(R u70 Z1951 70),Z2782,Z3831⟩,⟨(R (R u20 Z976 20) u52 52),(R (R Z2222 u105 105) u123 123),(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R Z4074 u27 27) u91 91)⟩,⟨Z1293,Z2385,Z3319,Z4163⟩⟩,⟨⟨(R u65 Z399 65),Z1751,Z2630,Z3663⟩,⟨(R u7 Z694 7),(R u71 Z1999 71),Z2808,Z3874⟩,⟨(R u6 Z1071 6),Z2255,Z3098,Z4105⟩,⟨Z1417,Z2410,Z3378,Z1417⟩⟩,⟨⟨Z481,Z1810,(R Z2695 u84 84),Z3749⟩,⟨Z746,Z2054,Z2833,Z4020⟩,⟨(R u7 Z1126 7),Z2280,(R u125 Z3155 125),Z4131⟩,⟨Z1487,(R Z2459 u64 64),Z3443,Z1487⟩⟩,⟨⟨Z561,(R Z1874 u5 5),Z2754,Z3786⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z2885 u52 52) u64 64),Z4056⟩,⟨(R u32 (R u20 Z1174 20) 32),Z2339,(R u125 Z3239 125),Z4147⟩,⟨Z1550,(R u57 Z2490 57),Z3524,Z1550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
