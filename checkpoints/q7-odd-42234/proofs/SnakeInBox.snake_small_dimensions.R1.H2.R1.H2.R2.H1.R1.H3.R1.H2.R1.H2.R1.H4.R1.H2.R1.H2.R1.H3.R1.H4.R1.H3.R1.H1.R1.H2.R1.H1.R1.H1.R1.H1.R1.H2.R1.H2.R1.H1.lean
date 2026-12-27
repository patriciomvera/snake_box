import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1597263 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 105565196386356) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 15906611405) (lf 16175177933)) (node (lf 47832447049751) (lf 105015642841239) (lf 121510330671253) (lf 7986667575)) (node (lf 2080595991) (lf 103916399665309) (lf 53332555767885) (lf 3490073)) (node (lf 3691307043) (lf 5033730115) (lf 8302034753247350751392) (lf 3440993))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 16040845519) (lf 132507192090831)) (node (lf 84628054252196339615170568) (lf 35737953443865) (lf 122609976533143) (lf 115457138711704186634747966)) (node (lf 1318945) (lf 69823350956079) (lf 69825498701915) (lf 3391797)) (node (lf 128105521160357) (lf 14295802051) (lf 15638225093) (lf 3482023))) (node (node (node (lf 14161240211) (lf 128655746220096) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 6107603027) (lf 111225898279994892218925104)) (node (lf 7969822190145161560200) (lf 12953526441) (lf 6510288921) (lf 3195139)) (node (lf 123708011454617) (lf 105015911309471) (lf 123710025162959) (lf 3408193)) (node (lf 837765199746654370) (lf 7047094281) (lf 13208400242012188327974) (lf 3408255))) (node (node (node (lf 99516339658901) (lf 139652339056726) (lf 99516339658901) (lf 99516339658901)) (lf 101716973625493) (lf 8043744303020015894674) (lf 1007699)) (node (lf 6241361947) (lf 102816351084699) (lf 122610379350171) (lf 3244301)) (node (lf 29139809902627) (lf 96718788228421268288241696) (lf 1843297) (lf 3473749)) (node (lf 15906218149) (lf 981897982156300482) (lf 131407546245291) (lf 1245208)))) (node (node (node (node (lf 13020446866) (lf 123157382692916) (lf 13020446866) (lf 13020446866)) (lf 35737416622121) (lf 7449747535) (lf 7584211051)) (node (lf 118208171548823) (lf 855785096552431766) (lf 990909030104334484) (lf 1769656)) (node (lf 6375858207) (lf 864795044787683484) (lf 123709890977997) (lf 3277083)) (node (lf 100617059377319) (lf 13624713411) (lf 1013430876934635680) (lf 3359079))) (node (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (lf 1080969475564880044) (lf 7583965261) (lf 140203773485263)) (node (lf 119307280507029) (lf 12416639157) (lf 999917878962077846) (lf 140203773386943)) (node (lf 53328528777241) (lf 69823216705567) (lf 53332690001951) (lf 3522869)) (node (lf 8560118009301034107016) (lf 5839052867) (lf 15906709669) (lf 3424627))) (node (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 5839151171) (lf 1085498367919587504)) (node (lf 10404224882845128286226) (lf 1531963) (lf 14564384921) (lf 3326211)) (node (lf 1335331) (lf 140200551833775) (lf 140202833862815) (lf 3547567)) (node (lf 3288703013) (lf 12101532535098593280008) (lf 13208400242011785445414) (lf 3539327))) (node (node (node (lf 810733705035423890) (lf 1785946) (lf 810733705035423890) (lf 810733705035423890)) (lf 828761849185206420) (lf 64327135043605) (lf 679987)) (node (lf 10537361557) (lf 846779546229620890) (lf 122610245066955) (lf 3211535)) (node (lf 11342749859) (lf 106115691389105) (lf 106389051217826615441096736) (lf 3408215)) (node (lf 7449468971) (lf 5436448837) (lf 1071986469458690218) (lf 102265856147496)))) (node (node (node (node (lf 1245321) (lf 139650057355316) (lf 1245321) (lf 1245321)) (lf 62125695672361) (lf 14027448519) (lf 7584210991)) (node (lf 819742003801809042) (lf 31339772813353) (lf 103367511432038939215151126) (lf 8523833435)) (node (lf 14966595743) (lf 1564735) (lf 123709890928845) (lf 3375401)) (node (lf 100067236446375) (lf 14161633475) (lf 811043) (lf 3506535))) (node (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 123709085573325) (lf 1080995317913600174)) (node (lf 119307817394325) (lf 12416639145) (lf 5973401685) (lf 140203706269886)) (node (lf 10625756967207516225564) (lf 106115691405471) (lf 69825364451415) (lf 3473719)) (node (lf 129204361732267) (lf 5839052867) (lf 129757943185572) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 14698586323) (lf 974965)) (node (lf 120409073885339) (lf 94905178124557991190806554) (lf 15101272217) (lf 3482023)) (node (lf 15235063971) (lf 9371810785588751548574) (lf 140202699612367) (lf 3457353)) (node (lf 11879686315) (lf 12175328513094859710530) (lf 860201) (lf 102264782405656))) (node (node (node (lf 954862087519273109) (lf 1835104) (lf 954862087519273109) (lf 954862087519273109)) (lf 93696104730989123407855654) (lf 102762974708232082422267924) (lf 1728691)) (node (lf 12684894365) (lf 33539064504365) (lf 999920078253867210) (lf 3227925)) (node (lf 12148088997) (lf 106115288670369) (lf 123710025212121) (lf 3539287)) (node (lf 11879702699) (lf 13758980293) (lf 1941613) (lf 119858042454056)))) (node (node (node (node (lf 1679517) (lf 117659958689846) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 14966972619) (lf 7449960495)) (node (lf 963870386419851410) (lf 31339772715033) (lf 119311441748119) (lf 8255135803)) (node (lf 12819095703) (lf 69823350956091) (lf 1008927826794610844) (lf 3522857)) (node (lf 89464347826477860678582308) (lf 5704818755) (lf 1859747) (lf 3285391))) (node (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 131955422773452) (lf 111225898279995991999184976)) (node (lf 6789122479188201341064) (lf 12953526453) (lf 5973401625) (lf 70927023611969)) (node (lf 123708011454623) (lf 140200686117047) (lf 123710025195735) (lf 3391803)) (node (lf 102816082649251) (lf 14362927298) (lf 7449894983) (lf 3342715))) (node (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 93091568007182266614972436) (lf 14430134467) (lf 958515)) (node (lf 837756402579759250) (lf 103916399583387) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 12013887651) (lf 1581121) (lf 8265145767599913156766) (lf 3342673)) (node (lf 11879686309) (lf 129207314784459) (lf 1908905) (lf 119856968712216))) (node (node (node (lf 30238650343447) (lf 139653681234026) (lf 30238650343447) (lf 30238650343447)) (lf 93696104730988573316399126) (lf 117112149942421) (lf 8523800663)) (node (lf 14832607389) (lf 106115557187765) (lf 999919527894007962) (lf 3375385)) (node (lf 30239321546787) (lf 869299194305052832) (lf 123709890961569) (lf 3342685)) (node (lf 11745452199) (lf 14832771277) (lf 132507057873101) (lf 1376296))))) (node (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 5436465227) (lf 16175177901)) (node (lf 10256632915856673923090) (lf 855785096552530086) (lf 990910679573217476) (lf 15638143161)) (node (lf 4228112411) (lf 106115557138605) (lf 53332555767837) (lf 3522841)) (node (lf 3691372583) (lf 6644342851) (lf 1013431976714764448) (lf 3473761))) (node (node (node (lf 1695903) (lf 1490998) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 8781650092566125297862) (lf 132507192090799)) (node (lf 84628054252200188107210760) (lf 106115288719541) (lf 999917878962176198) (lf 115457138711704186634616894)) (node (lf 53328528793625) (lf 69823350956063) (lf 53332690034719) (lf 3424565)) (node (lf 8560081976655523119240) (lf 14295867589) (lf 15638225061) (lf 3539313))) (node (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 5704933443) (lf 132507192107217)) (node (lf 1269787) (lf 12953526425) (lf 14564384981) (lf 3219847)) (node (lf 864779649745649816) (lf 140200551866551) (lf 140202833862871) (lf 3440961)) (node (lf 1053937981860438178) (lf 12101532535098593296452) (lf 13208364209916231598118) (lf 3441023))) (node (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 1744981) (lf 1007667)) (node (lf 2214830101) (lf 855787295844221098) (lf 121510733439179) (lf 3293453)) (node (lf 29140078370853) (lf 96718788228421268019740704) (lf 53332690051105) (lf 3490133)) (node (lf 15906349229) (lf 1053955576194228418) (lf 130307900137643) (lf 139648178307096)))) (node (node (node (node (lf 1122313) (lf 128654940913716) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 7449862223) (lf 69826572574827)) (node (lf 118209782161559) (lf 855784546461073558) (lf 990910679573102740) (lf 15571026104)) (node (lf 10805829787) (lf 864795044787617948) (lf 123709890977949) (lf 3277089)) (node (lf 100617059360931) (lf 15235326147) (lf 1859683) (lf 3408231))) (node (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880040) (lf 62128917192781) (lf 140203773485231)) (node (lf 101715631349911) (lf 106115288719529) (lf 999917328870719638) (lf 17114710238)) (node (lf 53330676293661) (lf 69823216672799) (lf 69825498701903) (lf 3359031)) (node (lf 1400875) (lf 5839118407) (lf 15637979301) (lf 3473779))) (node (node (node (lf 46732801122323) (lf 119860995244116) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 5839151123) (lf 1085498367919390896)) (node (lf 10404368998033204142098) (lf 34638710399003) (lf 15101272277) (lf 3350935)) (node (lf 3422871587) (lf 140200551833759) (lf 122610245099727) (lf 3375433)) (node (lf 7315267629) (lf 1663051) (lf 1908841) (lf 92369177608216))) (node (node (node (lf 954848893111279762) (lf 139652607492186) (lf 954848893111279762) (lf 954848893111279762)) (lf 846776247694688404) (lf 102762974726248130400632900) (lf 111830139851395718072385586)) (node (lf 12684861595) (lf 855786745484361882) (lf 122610245066907) (lf 3244303)) (node (lf 11611185315) (lf 106115691389089) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 4228243495) (lf 6241787981) (lf 1071986469458493610) (lf 105564391079976)))) (node (node (node (node (lf 1376393) (lf 102266795671606) (lf 1376393) (lf 1376393)) (lf 62126769446957) (lf 14966989007) (lf 69826572574799)) (node (lf 963857191877664914) (lf 31339772813337) (lf 103367511405016791359471638) (lf 8523833403)) (node (lf 10671579287) (lf 35738356244535) (lf 123709890928797) (lf 3424553)) (node (lf 100067236438178) (lf 15235375299) (lf 7181459523) (lf 3539303))) (node (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 132506252353743) (lf 1144046262788145326)) (node (lf 119307280490633) (lf 12416639129) (lf 48934106603545) (lf 140203706269886)) (node (lf 106113677910173) (lf 140200686117051) (lf 52232909938719) (lf 3506487)) (node (lf 102815948431523) (lf 5839118407) (lf 127558517031076) (lf 3449251))) (node (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 64324987297813) (lf 14295916739) (lf 1007733)) (node (lf 120407194820755) (lf 105016045559987) (lf 1008925627905638552) (lf 3514795)) (node (lf 11476983971) (lf 9371810785588751483038) (lf 140202699612319) (lf 3490121)) (node (lf 11611234469) (lf 113813212455107) (lf 7584161833) (lf 105563317338136))) (node (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 93696104730989123407855638) (lf 102762974726248130400518164) (lf 15168323762)) (node (lf 14832378013) (lf 33539064504349) (lf 999920078253867162) (lf 3211543)) (node (lf 12148121765) (lf 7121298999747529801888) (lf 123710025212065) (lf 3359067)) (node (lf 11879702695) (lf 14832738507) (lf 62129722712109) (lf 123156577386536)))) (node (node (node (node (lf 1679533) (lf 119858981978166) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 16040714443) (lf 8523735119)) (node (lf 1253401) (lf 35737953542185) (lf 122610110881991) (lf 13946306040904549089338)) (node (lf 14966579351) (lf 35738356211759) (lf 1826911) (lf 3195179)) (node (lf 89464347826474012186542088) (lf 46734412128323) (lf 15772442819) (lf 3375473))) (node (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 131956429430988) (lf 111225898279995991999184944)) (node (lf 7969714099905612644488) (lf 101716973658265) (lf 6510288981) (lf 70926084087873)) (node (lf 106113677893785) (lf 140200686117039) (lf 123710025195727) (lf 3440955)) (node (lf 129204361715875) (lf 14362984647) (lf 7449894951) (lf 3416479))) (node (node (node (lf 99516339626131) (lf 128657222615126) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025196665124454420) (lf 14430134419) (lf 1007735)) (node (lf 981871590655615122) (lf 105015911276715) (lf 104576584825607806998102042) (lf 3227913)) (node (lf 15235113123) (lf 35738356162593) (lf 9371954918371161129118) (lf 3375445)) (node (lf 12685025453) (lf 120410416439491) (lf 16175145129) (lf 123155503644696))) (node (node (node (lf 47830836387863) (lf 1966192) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091763) (lf 121510599237829) (lf 8523800631)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 1810525) (lf 3408153)) (node (lf 2751782947) (lf 869299194036617376) (lf 123709890896033) (lf 3318163)) (node (lf 12819226795) (lf 15906513101) (lf 132507057873069) (lf 139649252048936))))) (node (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 5436465223) (lf 1080994218401956012)) (node (lf 100615582834835) (lf 855785096552530070) (lf 990910679573217428) (lf 1900760)) (node (lf 6375596059) (lf 106115557138589) (lf 12839366271999406604316) (lf 3195163)) (node (lf 96218610196643) (lf 6644392003) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 864788446912544936) (lf 1712209) (lf 140203907735759)) (node (lf 84628054252200188107194376) (lf 101717107974313) (lf 999917878962176150) (lf 115457138711701987074490430)) (node (lf 53330676293663) (lf 69823216705591) (lf 53332690001999) (lf 3473717)) (node (lf 8560118005452542083208) (lf 116561924366530) (lf 15906660549) (lf 3359091))) (node (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 5704933395) (lf 132507057660081)) (node (lf 50031738724379) (lf 12416524441) (lf 119311441764505) (lf 3227907)) (node (lf 1008894837821505688) (lf 140200551866543) (lf 123710025162911) (lf 3506497)) (node (lf 1053944579064430763) (lf 12101532535097922191368) (lf 13208400238713250562086) (lf 3473791))) (node (node (node (lf 117110136316053) (lf 128657491050586) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571364) (lf 51132995624981) (lf 811091)) (node (lf 6241394717) (lf 855787295844221082) (lf 121510733439131) (lf 3326221)) (node (lf 1315075283132653602) (lf 96718788228420168508112928) (lf 53332689952801) (lf 3539285)) (node (lf 8707709976289488486564) (lf 1053962173398221003) (lf 129207851638955) (lf 98967321215016)))) (node (node (node (node (lf 2751668233) (lf 131953475846196) (lf 2751668233) (lf 2751668233)) (lf 62126769446959) (lf 100949364644900102929465414) (lf 8523751535)) (node (lf 118209782145171) (lf 1515577) (lf 52232641372183) (lf 15571026104)) (node (lf 10805829783) (lf 851282596235411612) (lf 121510733455565) (lf 3178789)) (node (lf 95668787273890) (lf 13624729795) (lf 876643) (lf 3424615))) (node (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 1080969475564863656) (lf 7584096337) (lf 1144046262788374734)) (node (lf 119307817394327) (lf 106115288719513) (lf 1777753) (lf 17114710206)) (node (lf 53330676293657) (lf 106115691405495) (lf 69825498701855) (lf 3408183)) (node (lf 10994736874783114616866) (lf 647239) (lf 15906414757) (lf 3506547))) (node (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 6107586627) (lf 1085498367650955440)) (node (lf 102815008792731) (lf 94905178124558541550665770) (lf 123709622493337) (lf 3416479)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 140202699612375) (lf 3408201)) (node (lf 7315234853) (lf 58829979639883) (lf 925801) (lf 98966247473176))) (node (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 846777897163456660) (lf 102762089264516544363790356) (lf 1859795)) (node (lf 14832345243) (lf 1548349) (lf 122610245001371) (lf 3260687)) (node (lf 12148056227) (lf 106115691323553) (lf 106390194929471083827036192) (lf 3473751)) (node (lf 7449468967) (lf 7315529805) (lf 1062978719843958954) (lf 116559507521576)))) (node (node (node (node (lf 147339658756124) (lf 105565330604086) (lf 147339658756124) (lf 147339658756124)) (lf 62126769446953) (lf 16040730831) (lf 69826572574767)) (node (lf 963870386017198226) (lf 35737953558569) (lf 103367511432038939215052822) (lf 8255266907)) (node (lf 12819095707) (lf 35738356244527) (lf 1008927827197264028) (lf 3457321)) (node (lf 1384489) (lf 8338874188302428700867) (lf 1925347) (lf 3441003))) (node (node (node (lf 12013707411) (lf 1523770) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 132506252353741) (lf 1144045712696787118)) (node (lf 119309428007061) (lf 106115288703145) (lf 6510288983) (lf 70927023743073)) (node (lf 123705863954589) (lf 106115691372719) (lf 69825364418639) (lf 3522871)) (node (lf 129204227498147) (lf 118211393151171) (lf 129757540286628) (lf 3187075))) (node (node (node (lf 10182981046451145187346) (lf 139652204838996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 93091568025198314593337380) (lf 14295916691) (lf 958563)) (node (lf 120409073901723) (lf 105016045559963) (lf 1794139) (lf 3547567)) (node (lf 12013854883) (lf 9371810785588483047582) (lf 140202699579599) (lf 3342667)) (node (lf 12684992683) (lf 120410416455883) (lf 1974505) (lf 116558433779736))) (node (node (node (lf 30238247673875) (lf 131957099724906) (lf 30238247673875) (lf 30238247673875)) (lf 93696104703966975552176150) (lf 119311307530437) (lf 7852433461)) (node (lf 12684861589) (lf 35738221977645) (lf 999920078253801626) (lf 3227927)) (node (lf 810742502202319010) (lf 869299194305118384) (lf 123710025179297) (lf 3391835)) (node (lf 12819243183) (lf 15906480331) (lf 1639370194860736556) (lf 128654135607336)))) (node (node (node (node (lf 13691617436) (lf 123157516910646) (lf 13691617436) (lf 13691617436)) (lf 132504104607919) (lf 14966972615) (lf 8523735087)) (node (lf 18143619768341) (lf 35737953542169) (lf 122610110881943) (lf 2089087)) (node (lf 14966841503) (lf 35738356211743) (lf 53332690034775) (lf 3260715)) (node (lf 89464347826477860678582280) (lf 5704884293) (lf 15772442787) (lf 3441009))) (node (node (node (lf 14161207443) (lf 119859653066816) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 1728595) (lf 111225344864161882050265136)) (node (lf 7969822186296669536392) (lf 12416622761) (lf 53332287332377) (lf 3162371)) (node (lf 123705863938201) (lf 140200686117023) (lf 140202833862875) (lf 3350935)) (node (lf 129205167055019) (lf 5436399685) (lf 7449665575) (lf 3359103))) (node (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 101716973740197) (lf 14698569923) (lf 974947)) (node (lf 981886983818403986) (lf 105015911276699) (lf 122610379350227) (lf 3178765)) (node (lf 8338730055520019054755) (lf 35737953509409) (lf 9371954918370892693662) (lf 3391829)) (node (lf 15906250925) (lf 129207314800843) (lf 109412288176133265261609034) (lf 128653061865496))) (node (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 121510599237781) (lf 974935)) (node (lf 2214846491) (lf 106115557187741) (lf 53332555817045) (lf 3424537)) (node (lf 3154452519) (lf 869298094524989600) (lf 123709622460577) (lf 3375457)) (node (lf 16040452267) (lf 14832738501) (lf 15906726093) (lf 100067638165556))))) (node (node (node (node (node (lf 1597603) (lf 119858847760436) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 6376005711) (lf 1957999)) (node (lf 100615985504407) (lf 828762948696850582) (lf 972894631594852500) (lf 1900728)) (node (lf 6375596055) (lf 864795044787683500) (lf 123709890978005) (lf 3244315)) (node (lf 100616656707747) (lf 13356277955) (lf 1013431976446263456) (lf 3514795))) (node (node (node (lf 13825851550) (lf 105565599039546) (lf 13825851550) (lf 13825851550)) (lf 1080961229026328744) (lf 6510223439) (lf 140203907735727)) (node (lf 101715094462613) (lf 101717107974297) (lf 972895731106496662) (lf 115457101795695841518534718)) (node (lf 35736342732825) (lf 69823216705583) (lf 69825498701911) (lf 3506485)) (node (lf 8560118009301034123400) (lf 1630279) (lf 15906709701) (lf 3391859))) (node (node (node (lf 29138736029715) (lf 139650862661696) (lf 29138736029715) (lf 29138736029715)) (lf 12282388643) (lf 6107619411) (lf 1085498367919587536)) (node (lf 50031738707987) (lf 7084382990303170461848) (lf 15101272279) (lf 3260675)) (node (lf 1008911880453079196) (lf 140200551866527) (lf 140202833862863) (lf 3522881)) (node (lf 1053944579064422562) (lf 12101532535098593296392) (lf 13208400242012188098598) (lf 3506559))) (node (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571348) (lf 51132995510293) (lf 811059)) (node (lf 10805813403) (lf 855787295844155546) (lf 121510733373595) (lf 3162383)) (node (lf 1315079681447600162) (lf 106115691421881) (lf 106390194929471084095537232) (lf 3359063)) (node (lf 1433647) (lf 5436448843) (lf 1071986469458690250) (lf 100066832859176)))) (node (node (node (node (lf 145138219417609) (lf 1474612) (lf 145138219417609) (lf 145138219417609)) (lf 35737416605737) (lf 14027448523) (lf 7584211023)) (node (lf 118209782210711) (lf 35737953558581) (lf 103367511432038939215151174) (lf 8523833451)) (node (lf 12819112095) (lf 864795044384964764) (lf 121510733455517) (lf 3227941)) (node (lf 100066833784994) (lf 15235342531) (lf 811075) (lf 3457383))) (node (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 12396716473473078771788) (lf 1144046262788374702)) (node (lf 119309428007063) (lf 12953526455) (lf 53332287348821) (lf 17114579134)) (node (lf 10625612834976808796184) (lf 106115691405487) (lf 52232909938767) (lf 3424567)) (node (lf 102816082665643) (lf 712775) (lf 129757943185604) (lf 3539315))) (node (node (node (lf 46731190542357) (lf 128657088397396) (lf 46731190542357) (lf 46731190542357)) (lf 6863008549520194945170) (lf 14430150867) (lf 1085497268139327664)) (node (lf 120407194837147) (lf 94905178124558541550665754) (lf 14564368537) (lf 3449251)) (node (lf 11476967587) (lf 9371810785588751548590) (lf 122610245099679) (lf 3424585)) (node (lf 7315365933) (lf 58829979607107) (lf 7584161833) (lf 100065759117336))) (node (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 102762974726248130400632852) (lf 1859763)) (node (lf 10805813397) (lf 35738222026805) (lf 120410684874907) (lf 3326223)) (node (lf 11611218085) (lf 106115557171361) (lf 106390194929469984315408416) (lf 3490135)) (node (lf 7449600047) (lf 6241755205) (lf 1071985919098699946) (lf 117659019165736)))) (node (node (node (node (lf 1417373) (lf 116560447045686) (lf 1417373) (lf 1417373)) (lf 106114751783085) (lf 13893198023) (lf 8523735147)) (node (lf 963870386419859607) (lf 35737953558553) (lf 122610110882003) (lf 8255266875)) (node (lf 14966579355) (lf 35738356244511) (lf 995415378645057692) (lf 3506473)) (node (lf 31339370061833) (lf 1613893) (lf 1859779) (lf 3309933))) (node (node (node (lf 14161191059) (lf 139650460008506) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 123159329751244) (lf 1974385)) (node (lf 119309428072601) (lf 106115288703129) (lf 53332287348761) (lf 70927023743041)) (node (lf 123705863954585) (lf 106115691372703) (lf 69825364418591) (lf 3359035)) (node (lf 129205167038635) (lf 13826056386) (lf 129757942939812) (lf 3219847))) (node (node (node (lf 99516071190675) (lf 119861129461846) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593337364) (lf 14698602707) (lf 958547)) (node (lf 120409073868947) (lf 103916399648923) (lf 104576584825608357357961290) (lf 3383707)) (node (lf 15235080355) (lf 9371806279240076607646) (lf 140202699579551) (lf 3440975)) (node (lf 15906218155) (lf 120410282221763) (lf 16175145129) (lf 117657945423896))) (node (node (node (lf 47830433718291) (lf 1917034) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730989123407757334) (lf 121510330785989) (lf 1040503)) (node (lf 14832345237) (lf 35738221977629) (lf 990912328639266970) (lf 3277079)) (node (lf 1368103) (lf 869299194305118368) (lf 123709890961617) (lf 3440987)) (node (lf 16040468655) (lf 14027432133) (lf 16175177963) (lf 131952670539816)))) (node (node (node (node (lf 148439304618014) (lf 128655075131446) (lf 148439304618014) (lf 148439304618014)) (lf 132503030833321) (lf 16040714439) (lf 140203907735787)) (node (lf 84628054252200188107210772) (lf 31339638497305) (lf 122609976631447) (lf 115457138711704186634747998)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 53332690034767) (lf 3375413)) (node (lf 89464347826477860678565896) (lf 13758931139) (lf 15906709731) (lf 3457393))) (node (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 5839167571) (lf 111225898279995991730552880)) (node (lf 7969822190145161576584) (lf 12416622745) (lf 5973385241) (lf 3187075)) (node (lf 123708011454621) (lf 105015911309487) (lf 123710025195679) (lf 3375425)) (node (lf 129205167022243) (lf 5973352457) (lf 13208400242012188328006) (lf 3383707))) (node (node (node (lf 117110136283283) (lf 1753174) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 14698569875) (lf 1007715)) (node (lf 2214830107) (lf 105015911211163) (lf 122610379350219) (lf 3195149)) (node (lf 1351717) (lf 96718788228421268288241712) (lf 9371950412022486253726) (lf 3424597)) (node (lf 12684992677) (lf 129207314768067) (lf 131407546245323) (lf 131951596797976))) (node (node (node (lf 47832446984211) (lf 2080894) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 119311307415701) (lf 974903)) (node (lf 2214846487) (lf 103916399665325) (lf 51133398294557) (lf 3473689)) (node (lf 3691323431) (lf 4765294659) (lf 1013431976714764496) (lf 3408225)) (node (lf 12819226791) (lf 15906480325) (lf 15906726061) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p1597263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194403e89d50f410d4608c811d11850d3e1a88021069d1e8603e84b909251e3e4ff86a08f1b171c3c6878f0f661e843e18731138e1a82202c5250ada10142474a29823a0d4a513c4af13152896134826501ea01aa1fdc3fb086d288e14a8239062609c2510c5db11e11e9e3d3866a941319fc0bf8a090b7d287e31383450d5928762aa88ac943717542db4a198baa1a1a50bc2330462204a50ac44f09861212509c34b0aae1aba4cac4f309ea0e441f149718d0225c44ca898e8dcf1ed43734a1187120f8a507c66b132a123a37bc01f01061bb43cc86f6941b08cc12a49ef8cfa27ba505c9ed091d28264548270940f08c44504a058be20854320475f8f661d7a501c2450ce528060af85f10b691bf63d986fc93ff27fc3e2474f8f661d3a39ac7490e6927fe0c185be93fb1a3c35045e58bca0baa4fdc03f01b127e611e867293ef181c2f449f580720b924f9c31106c527c624080ba93df123c2df89ed83061db24f5c24f0ce5268e25a89a293d3266c34f49e78c0e179a4f2c63f0f3f1e843cf49e3896a27861d7842d0785277e11f867293bb090c33948e3889e128a3b1c76311c6095a4edc3190d41276630683af12721a7a4ebc07d052e263c18f89d5932e09ca230c003000e11824e9c88d0eb527461198256939f09cc45582708dd71bac00f49cd923615aa3c2c7870f091d1e00280d70e8d272e33883df11220b8427c49c98ece1df24e3c66304e11ef63de89c58f7e1e6a4e1c23f05c9270615980be937f18244dec58d0b7d26ee118825493730c4435649b78622181c35649b58986245a4d9c4c9126d261e3478986936319dc34f49af8c66179a4d6c8c90eb526ae25e812d0ad526a60288258934f05fc2e049a58976268e21685668d9b05fc33585c10d9a1e9a4d0c6b7063e24f44cfc271133b1f0c397c7b30e5d266e3e189998f661e324cbc76f0f0e1cca4cac7690f761e9a44dc89b1305263e340898e932708540ce49918cea25a24c7c07d092126264c48256931b085431d498b887e11aa4c4c7670e3d261e305869e927f1ae449f498585620a1a4c1c43f08dd1d1e1f184f88dab1b543a349818c2e16fa4bfc2a9047a09924bec42d0c7125ee35d842d0c8125e61d785c492ef185c2e0497582fe17124b9c443088a223a395c72b0f7e1be24b8c697047219aa360c7b70d811b7e36f801e92df08c4139496d824a0c741b1404d809a095a485c05112151b7636e801492d7146c2c24969887e224e028846e8d7f1afc4494967875e123a483c05104ad0c2622b8906860f0c2400b830684ff053413f826892cb11442794921886a24824b1c03b012125861fd83f70b5d257e22b844f0a2d25761fe83a492b717442e687f692b30a7c00680a492af106c207864c92ab0ce435749538d2224f24a8c1f70c8d253e0c382868ea31e843a8494d8be216ba4a5c31f0d412526306892e928f0afc343494582ee0a1a4a1c4c90d15250630f86aa927f149c49ec67b063e1a8a49dc527123e24e6468848e8ed71ecc3b5489b9136123a3b3c7bf0ecd24de15f8688926b0afc345493389921a22498c215033d24be1d785be925b165433944098b2a17dc2d84407880e1022377c23f05f20992365c01f0d961bba495c7890f7e1d2a488c45712211b3e367846c8ebb1d743dd877e92530e1c1db49278cee186c34f492585521a2a491c60100391c6636a87188e271ecc38949218c02193a486c32d1219247e29386790d45247634f891b91b61df248cc1ff004d1b3e3af856f0d9e1e0248bc5d50d09245639087408813102434f491385721a22390c7bb0e41244629c84a48e031e1c380490f8c2e1722239c72b0f7e1cfa205c6a308161a82236c46d0cae11ca382c7b70e0924361228284921710fc2384909847a0aa414247158e4a066c368c6d10e29241e2a5890587ba13e2481c5430d5d24062ec868a91ff0b0447ec5d90d0d23ee261868a91f30aa434448b391661ef247bc4c70d1123d6261868491e7223438f48f1857a1a1a445c33311151b36366878a91df146c25248ed8a861292475c2b10d0d1ca636a872891d308f415282868da71b4c3b148e789861a22472c2590ec6238e3c3872691c31eec3ae48df857a1a2a46ec4c70d09236e3df87bc91b3153425548d789961a1239bc2af0d0d1b5e36b873691ab0abc34447538da61d4a469c3b3091e102c2df48d18ed61ecc3e148cf85721a1a297c67d088e14bc466c3b3091d232e11e82a9050d1c763cc871c91931efc3c448c789a21a22462c3030039230e22784c30949027611887bd0f861b5c367871f0e7e1cbc12b8361013a09ca460c5b30b620ffc301801c917f16cc2d883ff074922f620f88b8917706fc2f748b98406009a45bc199116b1e24459c7bf0e2122c633882d709e522be2cc8672915b189435548ab810201fc0c048a98e62060e3d0878e830306040c18885910a0002453c41b0d552296022846e9147035c27948a180fa09ca44fc17f04e1226e44d8766913b1b343ae846e91371b5c3ad48998b6a16bc2ec8174912f172c34246e98bd217bc0f183f500391b7e37486c3802a1b0c36f48958c121702449c6bd000122462cd83df0bd9223e00080150d7a1ed436e488d8f7e1caa445c23f05f20b92444c67b064a1a82443c67d0b7d221600f86c10f6e1ba2441c6e9003d22061c583890bcd) (q (ReplayFast.packedGroup 6 0x31e2c88884818b21c455d80e30dea0b2c435885509fa11043fd8233018e1f8c25e829f00a2239444980c502be1d6c3b087650a361b943cf87510e061ca42c5825705da0bbc4238385001a256405081210aca01cc1f385b3117e11641c384aa87cf172c34185d5078e0df443e85b9040e18fa1c2c7e30ff61a142e585d510fa003453a8a490141031e26486850d12175415982c3152a21f2062c4fd088208cc25e88e5112605840b1875b11c21d24372877f09b2135c2b380c5018e0e141f3888e85972aec07182cb0ff124ce28185010d850b2e37a885310d2148456486a314ee0c641658823108a1f8415789329593148427e84410f861f243af86d511261f8426486850d122b242ea828d06320bbc1af821510f525ce0b0816312e52b3e3a886fe859713f42208233053e0144449875b0eca1d2439484d90596095a566c29f11cb01444728892959713240974ac98d122a8456482c315621f3a564cab110292b1e21684c10acd224e25e8892898b113c2628ac581161292226c44d0ee92b0e0be817b11092b062d985af03c205d24b0c961086d2afe10a835e957b022c1424abb81c61bd426186850d1217544348871101e1fe443f887b0a422ac430688230d3e0abc15987c9108a1f8436a82ef042a1e9255bc17f12ed2a564128a95108d218e216887481c71bd44318ab710a621a4438880f10be21fc27e84af077a1a8c53b8319104621140718736877b12bc21f87c30f8e1d7c3b583bc95731a8c53b831910461cdc422491d8c1a24744d24329896a12c442640e3888e17544b387690ede23843e386a30d3e0c6430680e310a2014427e846e81c71dbc3b387c70efa1a8c34f8329064e18340718850956f218c37a886910e2203c42f887f088e12d455acaaf156a208c53b87c30ed6263c34284cf0fc12ad639b8685108a133c18c82ef0fc2247c5358ab38daa1f22558ca77064a0a440bf8aaa955f17544ec887a955b133c02a4aab933a29e2554c3af13dd1bc62ea85b081bf085414d835e80ab0b0c346402d84ae0b3c535836101be00b407e80cb00aa1bc43834aa7864a09ca552c58d0c2e1dd43e0869e9547114c1d0839495431a2415782b30fa52a7e2678a9d85661a22379c6c10de6020a54dc4cf025d2a661038a9782420dea1dec785091e0ef42b34a9585de2a4e10a8786877b0ef42354a9184661dd2064ca8f019103fe07f802f01be03223bbc2b30d0d1bd6349869910d5101e37a86ea825f0b0c34440e3888213f42b3856b080e007c385812f01be038c26c846f0ebe1dda547c70511052a3634989d490c72a3454788630a622162547c5210a4e215a546c87310c214744354a79847209c24eac9d514f12a2e2aa8557004d1ba60df86e89513019c1828266950f01f424a4a85822e036a541c1fd040205722fcc5f90bcd2a06012841903af17bc0eb81c0812f046c04b49778b1a19dc4bb4a7f86320c9440a49d58d4629dc4ea4a7d94ee20844c3881e8bbb18242ee4a7b822e036253cc827127a204a53bc67b064a1a8a53ac7e310e61fec2608a73885a00341e34a718842156c537c0210c6529b6210863314b300842ae4a3d8b3a28c612086729423114c2cd86728f7f046c04947bb823602623dcc7b70fce0a5c3e547b785420a543e747b58fb201f440d47b3890e03dc24147b18486115433947af811a0a123d6c22703ba07442f44799829e1e623d5c7cd05661ff23d4c59508a20e843d3c3df0729075e2f381d70bdd1e1e33f87868f4b04b415083648f33074c0ba478784720c4c14a817f04e211cc1af473d8cee1ed200ac73d0029000639e8000803f1e6400f46c78f321b1a362c7b10d891c3e3d8870e8deb1ec437a46f18f621bc236dc7b10db51c6e3db871a8ddb1ecc37647758f761e9a3b9c7bb0ee91ce63dd87388dcb1efc37247498f7e1dca381c7490e051dbe3c3876e8d371ee434d466b8f5e19aa3abc7ad0cd51bb63d4866a8dcb1e9433546e18f5619aa206c7570819007e376801e802b1b9400a46c98dc20052000c6c900011b1e36380008d8b1b1400048bb8b3a22ea4e7c67f139d1e3633f878c813b0a4c04e49d78cfa28c24d0c68113ad243e33d89a091a719f4469474788be1d1a3bdc67b0ef522262ca8a588f431a043d0427f848e09fa3dac58d121d1c3634988888ddf0ae437742b5856a28f235ec3f1142105962c785910002059435e87b50e1929ae096829d06c129a607c851914cf006c1874a6587ba13c2531c3dd0bd929861ee85e694bf192420a864e94bb115c25147238f661c8a52dc0e706ed29662fe85e707e216ba2fdc11705c917e62fc85fb00391b9e373801e937b0ebc4de4a5787e216d20f6c1ef03da09c23bdc32b0a5a1a8a371c0150ef61b8a52ac531088e123a529c67105c929462be864e949f08c4340807d052609d44cb8494949b01cc13a4a4b827e0de2360c6c10001292603983a70951291e0de82e2948b19a44c7415582aa054c1714a4385ce092c0e14a418c2e1a7a51fc1bf05c528f60b886ee93eb09344fa4a3b8a9a1aca51cc4570ce5051608580e7028928de09c8a3581aa047a518ca310b7d271631c8789938a1e22519c447109528c63328492945f05dc516c07305111ba617582e301d61ba236cc01f0dce1b62246c48d04e9248e30189229457222435089d5863220524e3c6590cae) (ReplayFast.packedGroup 6 0x1ec5614aed8b1a27ba575c41909ed2ba61d787a095cf04440a34ae58d76268a4b3c67d12cd221e304888695c717fc2fe801c95c301941334adf8cfa124c56ec9ed0b892b6e49583c695b305fc03e867d075e174400687a10eda1dc436887030e6a0674051835b04ed22161d883b311092b3e39a866a8ec710fc25980510ec611c2557c4b70a4a2a1a544c2e503aa0baa4a4c1710b61241e0b888958bfe17f4132826901ea0072385c2a9050511260898090875311241d484928e0b2a2446246e78b1a22520ebc66f03ad1b1e0a080c08853150449443e7894e107449443278996235212cc44109b1083e110864a8263028c082c7030ee1007e00f87f881cb1b4c3ab4077853a241a00fc693046600b403b801f10f6211418c82ef0536041200fc35910f6007c107404d88a2141c242401f8d26158425684d10996131c3f0885310be013402885370a6a1f0c1938883003e1c2c12c87270da61c044b4895901ca04c212cc5d300a20a7c4a48ad9026210a41ce8959159e0b2a107c69311aa208c19282910d8d01de1f3887b0dce2112026c00d087e014414f82330ebe1bf439186ed08e2028412c804d041e0e741c180770e091cfe2c18589082610e2373c29b0e7d19064cc876b097219021f3c02d0d260f9c3e1876b0dce12b426884cb098e1f84429885f087e2abc4c7873710451b9e46a8823064a0a44373868493ff132c3444105820a27fa30ac4250b0d0c9e34983270c2a1a8255fc39d078528be2c687748e7f1a4c18c89ff15661a8a082c7430e821cfc391873911b6083c50682cf020a0b324ffc2ef157d249e25a8641875e16fc332848e8c17091c517421184221902205c2a1025a0d8a0f4c17f14f105ee2c8817b0b8106b656d83c282c322041d2410588161a840b0810503d2220c30581ac8c370a7c48343ad8c360eb44ff892695b71d9c3a54973853a25ca4e0c08b0992270256cc29f009a083c36140df85de037a56bc3190d452b5650a871b12c92b4e1ef800895332a642784ad18bee16ba566c7990bd92b2622f8ac5849219ca55dc31914d70bbc5354ab5848e2aae2ce8672954f00341e24a99822e13da517c18b05051c6e074803300d106b638d81ac809b08cc179804c92e708cc55a4427801e0f1a1d5c42707560f1a49cc239154d04260848525110523be2ea87368e0f109c2b6470582c2223a36bc3a10905110e22b84c915891026222804b08dd0e6e0c186e085a314d449c8926805b00b44074209809e02920f6ca5f086d05e6306880c818b149c524402d90e208cc062802d0ff221fc10487e1053e05e44228319156905e6028829f0d2608cc26a817904ae1c7c39386d711b61b4c0f6816102c60f9c296852b05a2220c19382cd03d21a82168c9331126110c22286c083db0144119829f09aa05e412b87270e021c7c46d86d70e4a1b4425e869303da0b3c16686a30d4204140f4852b11061c144ac81050252158c0658445159907b6188832510460abc14f87370b9600344ac8a99033d05e6028829f097a1a4c17682f302f207b41cd88230dce057c349823305a2102435087c30ebe1bb4238858b08db0e5c2d944098c1a185c43d840910ed0b461198443088a25cc1688501073a1d6c23646e78d26175443d86c78c1a05fc55586a087370abc39b85cb0baa21ec216860d0d421f0c3e286fd0f3e2564383863e83db0c441928823055e1cdc1ba83770b961754103812110f62564216860d13ca1bfa0bcc29f00a208cc12c87270e021b4c38f88db111a1c9436882f105e60bb425e86930d8e1a8c350852d0a5623bc411827304e207b403a81790dce220c37586c50dba24cc1cd48ef853e0abc39b85cb001a25640cf87078242081c1be46c786220c9441182af0e6e0dd41bb85cb040e04840cc8a2f013d0d860a981c082031b140808707019508263fc82090522208c14d8845051a1a4c56586890e6e217c2568527087e2aba104c6930ff21354477884506320bbc363885f123e1f0c3e087c90e721b541b082088d8f1324363868510461754549887a91df1a4c1618acb10be149c257843f155e1a1a3bdc72d0f8209cc351807311dd0b46349888d0dae236c13886a30d421dec0bc852b05a12ae61d285b4956b0bbc54a4ab1887e2182550c84706262092384c76313051b1e2648a9c85a31b1c36287090dd6032c0f482d08737110c1cd846a8e3b1834421420f85e2058c50642098e462524119831905de0d7c5068257059e0b34104820f02c2012c06587070e121c740d686c50b27110c2c986ec952b0144535891504ad29d62ce81b50bd1292621f849086c30bbc0928360929308cc17986f580a6095a016c02d0d2621fa1e4c11106f10e162ca85ff0b690b2e00683c8805b031426a88530ff221fc16583850a36149c42f84c311ea230c3448073005a175443d860d0d421c3418c8823055e2112016c2330f8600b43978845055e2a9c411438590a61fe4165838507cd0b2e148829b05950f9e34f8ab90baa183443d438590a608cc3e187c50e5e26643cf838510be00b442284b5156a19941f3873710460c941398a9b00fa1f821f3c5cb0baa252443d402d8f921b543e087390f861c8c119831905de00b21c2c4c311ea1a242e585d510f610b4558860d104618fc157821510890b2e14f88230fc2133c55040e388321af2062c0c5101d))) (q (ReplayFast.packedGroup 6 0x4640214c27887215fa612c4c70945308e1578282984301f456f4c1f8ffe08e43fe4c1d87e60f8a60dc28f05361f9a60cc1190699305e27c84f101da036260ac0170a31304e01c80d898031abc60086aa87370e6c4df4af3897a04b45798892831306241414b5380a20a745a94c1185620bac0a9818c981f10fc2578a0f0cd60ecc1d88735139d30361a48c0498170cf41a3884505de20d2604c555180f18a43554c058c561ab2601c2030c611cae14784af046201f4028812d15f21cac04f496b846210fc03e805109660a4c57c872d0e662384380876f08de13ec4b548f391e62be2600c11911792ffe1008026976f023c25246cd8b9e1b3200fc195003d2b6625c8ad8973f1a745cf4aa58cee2a921e9c59b07a5228614b88a0931308c44c44a078526281a4c0c67713011ebe12487ae8c5f03a400e462d8c5a00943174afb8cea2bea366c67f0d99007e34e801e924f19f44934ad9852a2b624b4c67512d12e7e128801e91cb19d44724aa58d1e2a9253ec69314f925d63048bb687a70f4c4ba48a18cf22282320c67d0c811d8e33a876293130a4c4c449738cea25ca546c2c9151928ae3498a2a935319d44d44ad78d262b5a582c67b1609281e3408a068a6b19e429a4b3985362ce2557c681155d2aee35c8aba912719d444943ab896a0eaa30dc6750c352a062108a80950f1a0454349818b1a2602443c5cd110d2e6e30b8b9e96a319e45a84b558cf22d52204c675081129de3498a76961316745cd42ab85562c22551c59715450d860fc8360978f105c5e34b69829e2da2224c03908912d7601c8b5c97fb214c43f80c510bd2fee381876497f3197c34f4bf786221a825fac00302da28920cdc6fd0e26028c4a2819a93770a3c4dd4bf3863e05fc5b24bf1849619ca5f7c44f0ce52fb62648934833f0034150819e97d71a144a384d297d30e441f04be7848a0d0c1414be5892a2f8e468891e97c308f404582a7050d1c5633a800d0e2a26a25efc23d144a2ecc0018b4297bb17544674bdb80a20a4c12b42bb857609a25eccb170f252f5e022826c91b3115c46c4bd5830e0a0a5e9c3330d592f461188274979f23545658090979b072c0e783648e0f14ac3834bcb847a1c2a062c4af01892f261228a3892a71ae42908952978f0e341db4bc5888e14c44b349d7875e275a5e1c2b30d152f061068b70977f01cc4844bbd88ba19ca451c45f114524c600682a1126125361cb894c91430c7c4504bbb87be13c25dcc21506c92ede2e6858d17192ed61ae897a976709a40188a2497630e3c1db4baf83960d7a5d6c0d705d102d605a8070975710fc5544ba981ae13da5d3c4510ce52e96330869e9747030405f803101312e86032848492eb17f41cf85e7083e0e52475c5db11d5196e32f865b12e92d0e1438b4305092e7e33b89fc973b03dc4ae800500d52e6e0df85ec972709a413280f517252e6611f8265172f0bfc180801c972b09042cc826904ca16c42d980f507fe2e4e0f1801c9723092c5c7c24d001126462598990971b12e45544b89889e2e225c5c5990b692e262618482970f117c26dc45d0011040e20080f90039038607380da8193136c26b810301c203225c2c55716292e0e2cb859900112e061208b7f84860022575c45115d625923aec4af0cea014c5bd875d13052df601e87be96cb08c41478270885710ac2808b6496f704ac281856a96f319c414182870232024a01bc03700d92dde35787bf05152dd60f48681113d1e1e10a86bb0f0d07a6415867f03d12dce134803714492dc610986de96df03e407682e696db1a44298869e96d70fc41f04b6983a607025b3c0ef06f10c8e29b83230d492d96293856696c7050c2c2496b892225ac04f4b6180fa027a5afc5db0d192d7608980928c87190c2c24b5b888e14742474b598a9e1292599cb3303192d5e0f9837a966708045994b55888e2d524a2c07312892d56298849096a704b404f4b518d2214c43514b4f888e147424840c58cf203125a6c4f1169710842f34b498c522d1e2a886b2855b0ab40494b458cee00b25a1c1ff031911162c585be847708ec22287749683151c355496b824225aa59fc4b3131d2cf610a8b3b885a18fa59cc2f502c609520e4c2f504aa07241af4b3781321eec08c86ae966b06f41754b3383f217a2598c20306a923360de834505d51bd63408231051e0c74040827285ef19d417b86f48a6b14d44664b2f824202ea596c6950b1a1d5a595c6890d0a17641634b2981421cac13a4b2782fe2c961d78a4e964709d4446877c9643119c1e14b1f83f2070a195c67b065601e41394b1d88a2122258dc27311e723cc12b46c789a21b1a58cc26906ce09aa58bc73504e92c5619e86ae962722a453c46cd8c1216343664b1183ee089a587c3110a361aca4d1c1410171262e28e89a287d70fa41f5898a961b14f43574b0b8a3a2b92584c189066a0a22583c1bd0bd12c1618f827093b71a4c4ed4b03898e244a3a2c7530e8908a60d281a903e608a2580c4c915ff0b143444afd820a028257dc3af001a172c02884b3087e1c9438f87270ea21d9c3698701078e259c2378959084a146c27d81210b09221e1d7858d110d262633a843f096601444c4898e95f31a044504af7818202f457ac10d028d272621f8967139226924b4c4af025a25a4579c75d0ad52bc619986ae95df) (q (ReplayFast.packedGroup 6 0x10fc2c6860913dd337e0ff834f0a72338466f88cb1a4534be4b987e09a5b08f45d9828699e3349c68d8353004a1af43dd8cf09a3716843dd8d1b0742114464d8673007e002268dcd270b5616843dd8d1b0a3615442a686bd0baa2e1c33984f7007e32d453d80eb191a093c695c26d057e27b2694c83b110e210a693c0230d7a3322167c23305de0b3a692cce11a47347c41a8853101e348633a802c9a3f19dc43f4d1b8f76346c5c384f309e2045435e8d1d804a0d3268dc5a10f760d2c68c845d08be345c27a80d900320e9268cc67309e613c401f8d178712002268ac23d04d134462288d1109e9344e43b8823101e217c3f08617140e26743534d11996a1212687c53b004d343619a8d0b8a96009a684c4a511c6009c683c08d076a0022682c2b10d11340e35e84f09a0300e40494cff8c2e21da67ec3f7086d33ee25d885899f30b743394cf799e6009a67ac17f0dcd33ce2a88cf1970e13c2677ccef0d261a3c4184cef906e1a5c43c4cb5806632d2676c87b108a1aec4384ceb906a1a5c43b4ce98472339e21f86cc99cb117c0044ce38d120dac2c44ce190fe21ec35a887099bf00840128cd7093a157266ac02d1069331e00c801b06151eee3dd8cc719b2009c66a85990b56334a66ec87f10f61adc4224cdb8cee19fc4124cd58f76331c66c802703f6080c48c84510b3216ac2f4815d19aa1af412384f10a36175426784c313db21dc42f887b0fc227b44114b278fee20843ef8b2710b927b603e89ec99b3047408a896499af09f43444cd588a2000c2428cb51935331e3dd8007198e16642d58cd3004e035408e84f50d7a0f641d24cd3849607fc668c1b902b9331e3dd8cc6999f1a4c41a4ccd840607ec2f44ccb915e21fa663c007074a16642d5801907e2331c664c11d022a13d2663c003004e246406c81fb09ee19c40ae4cc38692009a65ac0e901b11eee3dd8cc3198e32d20e2c0170389331e2288023004a0d5c662c599048e19ca4bcccb112f22182661ccb508a2154445384f0996b001c65a83d50749330605e80bf01de01ba65fc58d0b8132f64198843101a21bc4b987de996b16ac2cc87bb0046001c0018cb51572006406c84f50a9614ec2108cbb8bce32e62ea8caa996f20ac21f8828996b16ac2cc87bb0046001c0018cb301b2006455c4cb38aa213d2658c67d0cee2182457c68f10ed1eee2ea824b0f7611444574cab996221ea653c87f10be149c43847bb9956001c2cc85ab074a329c00c83f10a9614ec5848bf1087a1eea576cab308151eee28d85d90026000c2e58caf0f7612b45768cb190fe217c43b8871174a221a576c85d10fa21d41d7861715d932be43d885f10ee25d43f04cad832205723ddc02500462a741aa87bb0dde0b0c03780bc994f32b46558007074a329c1f88b090c5932b62cc824b147132ae1258025000e0d0c2a885990b561764339819108a205741d282df07e213d23ebc7d719561f5425b884c995712bc25987da8faf216442484bd0fad32a633f867d1031329e00383a507e20fdc1dc84228bf300741ec85f8985f2e5c6174ca58232044c1754ca383fe0d52650c1130072026264fc50f14293276060890100252eee22e8bba976319b425384a5083a2ec230cc17d0c3217021cdc58d0735326e2288aeb0d7a13da0e8c64b0c8e07c40e885d70449257e00e88c518d5037622b845b01da257c06e840107e62c2264ccb810ce5325e3378268992b05a445f494d8f3e1d4431c894d0785324e3f0887b14e621c2648c4fd1125323e31386ac991b0d24645c34b004d01a624387b300d131be01383b518dd322619682e4990f10e42c44c8583ea192a104c421023a22e2093c1270411320e19b8335004d0776326864703ba0892640c3df187131fe078814298fb08f4152818898ef31dc07b8c4100d531de63b806b18f700741d1848298ef00640778c7698f30c2c00c80f101f231de21c858098eb07641134c7382da09a2638c173172616d2637ca8b08b212aa636c3430d65283e21f8679141d2afe0f9822687d70fac55f4c6b80c2099a462c305118931a627984f101a20f6400e4c678e5e1bb448ac58f139d09561af891504a9319626188e293d31a5c34a882c88171aec20549778c2e27a44bb440b842a102a0f4c81903d21fba631c1bb004d318635586ad023a151c6154c5f8ab21aca5d7c67100ce09aa17dc2fd05f600720e7c1cf175d31760d982e298b7143c286801c98b3111c28e896695c3019407880f315c219c42424c5781d6036a62ac6ad17fe0a2a629c171129216cc1ff8b9298a321f418f88428f1f195432886530c1a17343c74c4f8b06161c1fc8438989b150c48186ab068e22f425184a908b60242625c0f9061531260f181e104d9236620d845709f223642788c4781da304a622c031012117ee08e85fa98870c7c19288450dde20d20d6c1ad092523b626388ec98831444289801c987f12d44b34c3d8d6e0c7c35249a1970e30ea330c6630cc2149c4d04c3b90fe1a444344c398bda179c0fe81c0986f187c2fc85eb0d5a167461ac1fb03812e960c187c50f221dbc3068679096a1ad42938ba512cd30ce29389d8986305fc2e885c496bf0b045af49ed875e12e433e8887082f27b424a438d882e0e341f04c138226304a617c0d105d11c3e30b880a82cf1c3c0b34c2d867a30ae19d80269853) (ReplayFast.packedGroup 6 0x346e41a88771046185c3864b25906a0c64422464b843a192a16ac55104f7154c013403b8b960b541fe803b1a3611741c4838b05be29742d583a10baa17645018d211a56005c13d80270a3214ec5924d3f8c1a185c43a427b83ea09ea695ccdb08ba0c4400e8ccb01a2142c27c887f19c2146c6a34d278a76108a690c45d18562c9268dc2d507fa00ec2d085ab15721144688cb910ce5342e6858c6484f709ec3394cf983f607d40f2488189f203b428c42df87160e2422e85ed199a220416f84f9023a3442615c34519bd2c9667c84f894c706dc2f64a5d823a352a2f5c85f101e208c50387e086a3153452e434f847e346a16dcccd036e0b4e2f485ed07ba18ca13dc2db05a6079201dc2d507fa0c442d085ab007633342f5827b08f617542ec8ab900261144283848118b63384531835719b604640878351069e02ec4158d73005920ae41788130fd220dc3ff882b0fa205fc29384b51649298e2288ccd1abe19cc53187ba84f7001c693827a9817137c2f384210c6511ee23d895c914f333c43f45eb8076168466685ab05aa0ff4453827b0baa176455c84510a0e143c3398a65069e302c19e85ea98170d344078c0b0f0d2dfe239840a914f137c35485e68bd727ec482802684f7117413d434f8ce628f45bf427b800a0f7c2f5403b8b56168416a83fd0622229c28d811d00760e8413d8cef0baa17640098c2b196232e429d850b0ae615c4013801d03f607d40f2834f19d20c1c19a83671a7e2e8c689434f91f223141a74c2b89ba14e46154cfd99fa348443786b7107d348635a86b9108533f6439887d0d76211a642c83710aa34844084c2b8bb2175428c80f701f234944fc826d05720d3a140c50b003909ee01d83a1000e0014453811d05aa137428d85ab0b420ff42a6853d0aa219cc646802719fa093c642851901ee03e4695403b914e0b5426e85a11ad6141c23d803b197204742a58673076e0a04253403b85aa35ac23d84810a1e141c453811d09ba16842a685510bb21a240098c2b0ce609ec08e8ae700753536429843f10bd229e16a88a7000a11746a64d7799d234ea6bac82910aa2e7c4014d7390be21ec43f8d55875e1e3a6a8c0f701f209aa453c2d507fa35ac228850708f6229c2ea8d551aa20edc2518cb89aab338422885ab0622355465c84a3074e35cc43d878f10fd35ce2ec8ce119ab347c66a4d558e0a35526a8c0231aa135c61528d14914f0b546b5850f08a216846a5867313f613e445386bc9adf21dc42f888710f535b610186aa9ad7257416a4d6986d6161a6b3c241001135960ae80089ac708e43664d61854e34526afcab51abd298e0da80270b3a298a6afc119022a002412480429abb20d46adc845101e356617787869aaf23141364c85840632126aac8f9069d354e43886b91089354601283569a9f0bb43c3c83510e2208c422887b0f0e1fe201dc6731aa21ec401d8d4e9aa3002404c82411a9f02ec1634d4d871217ae2f584f89a97008c08a86bd09f133663398a65848e1eee124800885030a044b18acb069d17ae076811501b10b563dd82d514ca168466685eb074233646a58ba90011352e228896505ba24b22f5cd4b023a299416a85a1199a34dc2f54d4b94ca0b543dd8d41977634f645180089a372e5c13545eb8bd6344621080268bd7179c2f5866d05be13da532cd1107421eec66c82d50b42333468d8ccd14ca0022688c2d50b4233343dd8d111a4f047468dca81004d344616a85a10f762eec5624a6588be29940134d01822a002422f84f2958b34dc1d2801b18710b563dd8ac505aa0e8464d8cf781ae002216ac7bb0b562b1416a8d270baa34dc58c8cf7001211740138ce30a7633c62a58caa9737266c5cd4ce39146345c27842d5804a07ec0fa8b870d7a2c6427b800905aa03441cf8cf09753009c20c8b1988be2ea2562cac51a4e1eec68d8b19074211441d185d51a020d5c01280090d7a10e41db8d111a7a15742658ce29a7b28542618031094d34466888c651a13132c65c4d0188a20cd41938cb90986342c6844705847a0a8c38282649633346c56285ab0b421eec2e58d010baa176466d8ceb0622350458c8ce91a9214e469e4d4999d234366708cd49633146c6938357004a1af45c38ceb06220ae468688c5073e00241218b1900ae352429c89ec9a93336c670887f1a8f1a8c6a2c7c31332350e43b8823156e1fe26a0cb871a3134f669f8d41106a21dc411885310be1fe469e880e9a8321d4419885d10421fdc40683af0466163430b8291141134fe41b887910aa21f43fd881110c2209469ec23319cd33a64298675101d32de65b8ce9100932de50b8b9f106232dc40987e90d9a20ca674c80d0ffe1ff4405880319d21f92687c4ab094613242244d0d84da32d427b4d01958a0cd468d8d270f7634dc6808d0d1a1e32e2680c5d9031a0abc2d084f51a7a32e446a84d11a020a1c3388d189a7b115c68c4d399a7220d2699cd3310a934ee41a887f1a732e7c4074d3787e20e241d24d07894a341c52e4d1b958a1eec19d85a1170e349c68c8cdf8aa2009a562cd1b0f762e1c1a785a119be0e84562800899e3079400e4cdf99e2349c68d835303fe0d3c2d585d50bb2337c6588d37106a214c422887f10f6203c33a86b7173d34de46582a91a2a34b469ac0a911f134ce25888609a6321e443e8861075e)))) (q (q (ReplayFast.packedGroup 6 0x6b611f839706a219cc21e89fd170e32cc0ae81ad193532ce16c81b91ad632cc13d4c9b8322054c54182eb09d61aca0d6cc43121201cc0d64c438cfa217a0d6c32910f6217c438842d075e06b24fecb191651034e3778b19047e2c346d88b2901a6280c27b82d913f930ce43f8d3f199632c45d3ca590d41034e6d883b9161a18b469386ef163208fc2bf853f1ace034c0bb8b47170d27f606981771ac9034e2e5887f1a7e32c466e80d31046296462189fc81a721043fa885b103e0ebc14a80d2968f33440134b299612002252cc7c3133235ba487c5e71af218ca317c23f07e22e5c2d582e313860d3c06b862f0366345a089c113012520de0128a589057114469084848e1b0b04344447b9a962d0a088ccc704c902c641b887d0ff6211c5498824814f34c442a40358bb217542d585a1168e02c41d1803508f612042838ce10222029c66d887f08ff285c41a887b0ff2203c411832502fe18343868291133d09e66708cdb10fe20d443d885f064a3554016424f9ab220d2088c1110572355a088c50711f22e046a7826a81a70c7c3c6403581620e8c22885d90baa16845a3847f006a034c4878ba10909034e2288cd919b6034c25684cf0986132c4158ce1005a194c32b887f10e221ec619885e81a7114466c8a1719b62d3421c8485008a034c4b2811119c2162429c81410ff2217c4078823049e1f82088c451169a034c4b2851b142e336c1db81111b2e129c6af807314ea181c3fc887f10460c940bf8ccf0d3e267413c4b278fca269c3fe411188a22d3406989650a36004c594855d0222046c59382c3017d2c9e66d882b164e00b4329865710e2217c43f84b513b12ca62288b4d19b610e42c48141106a1fe442f887f101e208c19287e1075e007c14889c6849f05fc006829100fa12e4594403588fe02c41d185d90baa16ac2d08b470b96337401a824f05592e862288d2119361af40118cb4921f130c684424f8b4202c4053c45119b100d62288b4d076e336401a84c3142a365c253867312c6029c344403588a2336401a84cf0996356c415403588a2336450b8b4d060e121406989650a362e9c01a824f02b217a431981f703ca0074031887b0ff221fc422882302fe1edc667890e958b1f944008a230ff911fe05883a30b56361c05884510baa16845a3847f135e11442d58c9b153234846b98d99090a1a0c13649af9af22d344d7447f968e16842d585d5016211445e38ac50d7a008c20c840f1a3231945d0847f0d0609a25d0c4851742019c0a18581195535ce2288ce78b4219ca562c4510f623672058c5d50b5616845a3803b1572257456280b0996f21ec3fc887710be214c6738822995f146c4f649a399c20ab668d887e81630fdc00d80191a6e25742d585a11b6a32dc05886730baa18b42ec8013087a115c22f8cb9077201bc6938d9f01b20ab404c84f50a3632bc16189a2816334dc6da85d90baa16ac2d082b904d2348422f806b126e02c41bd822703e207cc0ae8b8699f713444894cb7803236d42ea8cdd198e33ec3398ce91b6a17543168ceb0bb2172c22b845f19720ee46938cb71b0235cc6be8d669b031a0c6cf8d2a996f32c465b8da69acf34ac6c782b316f933ee6da8db704d6117c6904b4799f6114401d85a10baa19cc6b38a9b0d5e1ab428d85530a9a15446c088d5168e137c6bf89ec9b0311ec3418d811b6a296c27b4b2790de217440684b5164d2d1e22884851a42360c5a34d8792260ae4462847f04d9359e67d84510b4219cc2ec85d500762c346b38835101e29946ac4d818d5e1ab45a385530aa2360a6b3c7b11acd33ee01d85a10b56175455c895d1a6e00646da86730d5e1ab42a985511b0e36043184329865233ec4244db98ec21d444f04d599ab221126dbc26b04ca0afc0354db58ce213dc54c89fa9b670edc2544a3b8c1a276a511c17f14450d461a88a3b083e0eda4f0c85f10f627844384db188ae14e4278471d8d262b5c38e869e9a37350c4cd8d1a9b4f20dc43c87fb104a2ac411c817f0b1a369c3704daf847a36b655e8bde9b4310741db4d198482346253eca7d1b4220c26d5c45f1b1d36a64198b9f10192a8655088369b4f060c4bc41138236044a6d2c7510595044e08984f495632ac442a4d9f8a7e367c27a4da394ee1a7a6d0c987106507460e885e89b3f042c2c24d9d947a00225a6c3dd1699366e10b81e49b27318c6c94b4b87ba2d2a069c0d3196935ee11e82a504c92b1669b83a5158a179c2f68d790032000c6bd80230c65366607589fa9b2f115c01180d30a9e13ca6cac3dd0a7613c26c9c5e917fe3592156c6711a560ab46c74d9197fe0a226c7c0271b1200226b5c6b31ad613d26c6c7df15d220820e5c63f039618e252dc0eb14b5362e1d78c309b1319c40c5828a9b0f19c45418b8696cf03d45b34d858d5a360e31580269b0334dc6bfcd79004d2d1e35e8d6b168d35f629f8d729af70364631842109e935e62f381fd0bd929de306882114ee20ca485c85f10a6203c48587e081a7008431980d29ae713d42c0810b01b135ae20d86bc9027209c18f88129abf129c6a5c031001129d62ce8c630bd106d62ce81b50bd9034e06780d314ea0072690c4f11a4213da53aca750011307e4b3885e942f285c60f4d478ce20a2c14182a716f934ae14180090316009a690c11719690c9641a83251045) (q (ReplayFast.packedGroup 6 0x2c240df815d07ba17a410086329827316c24441d5847e035c0ea88a2960f117427984f101a20f5c00e4185830a009a4dfc877137e21ea550c0d711462a2417284f918b60a0407c895f87e6146215bc2b712bd291e3118b069197333452342818a120a02440cbc7095518861ee86210bcd08ae30b89ee83cb0f6c01341df803630520eac4f907e62e5c0adc9c305d2034e0fd81c281630a44118817f0e2901be0ef830e8077117401380d509f100d60378035071211740ad81d501a60ff401d80b1161a22020e3c023021a313a058c0d307fa07540ad85ab00de00d422e83890baa176400380050b4200ec2e584f901da304c06c801d0a32008c010810b121e06340e380b1189e1a0c1bb81db06f502c666e822b03ca0bb418388cb1a3602c253fca7f154131463f7885b103205fc65f406f83aa00ec357806e971f19c42728a88935b10b4426406f8baa16ac2d0815b03aa034c1fe803b072e176455c8d37000a11741c38a0309f203b406a801d14c606bc037457b95620fda037c0ed003a14646128ca100dd06be5cb823f1b6d01be665862d000e063c002806f19d215ec2118027035e08140ed82e3045e32da2bdc0130aee15ec05d8853135a12c442f4a7b8fda05fc40b42d9875e171a0adc0d318b611440ea803b074200d416c80d702b60022458c34f047e074c45842d989f20b64544824d1a2d07560ea803b01a629ec58683fd171e17542ec8c50882f19f420b4c518a3233b400b80f301f231420eaca7b01a60ff45c785d519c200ec2d085ab0bb22ae400384df0ae2142c29d85730d7a337400e890f0c5a075253dcb8f14f6152c2a685390baa034c26f84dd0a361684673890f198d34a6428880d0cea36a2663c5d90b9634a466389f9134534a6665887f0b96091466d8cbb9a8a32ca656c2fb05cd279642e884910b21fbc41d89a5085a08544f28782882f26f41d7841694f7034c01d8a7b161a2e3c2a985510baa137c1cb85cb0b420ca40138d7914712e3e0698c5b0076138426e8ce7074200d416c8b8e94f7175406984df0b4229ec5368cba94f716842ea80d309be146c2e585070a76243c0538ccb14f5075610b88d506f2063c0ea820485b3092c0d982ea81a7034c22e838905b213c252dc329106a217c438882310a60ebc2938239141d0b662ea80d307120e2c16b803b14b60b62628c37916221ab252dcb0d18a10b6616c85d501a60e241c582d7007632b401280210742296c2ae85cb0b56176466389a3055236ba663c5d91a49296e1d08cad004a0e2422e8005073e10e46638cdd14b613da663c5390a36172c0538ceb14f729646634a5b94f6296c07386830b1132b635e8cb91533152c2a780268d7b14ec29f802685b31754069838908ba13dc54c80d1195a0b6467086bd19d90b6665680d3071217541c582d705b231462a683a1072e172c6284cf19a52210216cccf101a60e2422e85d50a360e2c16b8ccb0716172c2ec8a0310fe336c6a282d899e3034c1c4845d09ee034454c8cf10d7b154435e802699e332b4069838908ba13dc0688a990baa0e2c16b86bd19e2009a656c0d30712117427b80d11532175401d8b0d0a76009c65686bd19b9346611f82f90572326a656c0d308ba0e2454c853b004e0e2c16b803b09ee03442ea86bd0742117458685390a3632b2663ccb1196532b6665838b0b96280c65880a714b20b6264dc2e303e20dd235ec5ab073e0bec35e801c98d321fc46a8d1a94b7296c53d4c5d9aa621fa5a6c2451845261e52c8cb291632e5c17142d98d460b644c3862e8d7b06bc6cd44ed887e259a16cc841127a207a16bc45d15322d346bf415b8496339a053cd33014d034e069803509da056c16b84f109e6338c64d88b10d7a0b640ef80250b42176462e42d7806a056c06984ed01c613dc16b8ce698bb280c656415b89da034c01a803b02b6338c64d824b18b9056e634824b05c6056c3394c6981c63342276c0d3006a13b466388a309e213cc63488b101aa077c1ee80090b3a364a663c03b006a331c0698b8f125913b601a803b147e34f401d8035147e13b46684d098bda0b8433944ed89da2e3c1724cd196320022663cb0909da0d422f2c66f09da179251fc24b147d0d461258350996734fc34f464b8c4e192a64dc4f109e60fc4068801c9843207c18f88408ec706cc0ae40d388a2117c01a8d371652034a1fbc7fb10c220944238ad90fc5034e33684510b562ae41fb801b0032115c1dc8d370bb2175401a80d300760e5c2e58ce519361d8a4d6cce91ade26b44854b4784621b323b1c62d1996115c6588cab08ae1144338843d0cda06b46938027168e331c0dc817702aa0bac176830f09d616142bf8141095a1d8c40588050f9a1ff41d7858d18411d8e659884f10b61fd440f87dd05221d8a659cce9104608c42c687570da6242a64dc4510baa115c1cb85cb161a31461948a3993c227f64958d6e8ec708c43b1462f98a220821a8c1bf05d5034e0698451006a08fc67340d392ba00d411f803b0c5e034c2d08a3916320e9400c85ab19a2134c2ea85d90d0636dc4fe82690ce602a45c3890906a232cc64d815c99a3034c2d58035007618bc58c823f0d0613445124cc7804e062c5a341ad81aa14fc27a40d3806a00ec3178b19047e172c2d085ab0baa176455c801907ee36dc06981ad165219cc1a8c4571955) (ReplayFast.packedGroup 6 0x217443a87f7075e2084421858d186d0cde2ea81971ad61d6438585cb01b2176419b49658b3228c243cc173192e31242da470b9ad62b8c6fe45a392ca1aba23ec689118a11f4136459f8d5e1aac68e8c02866f23644d1430b9a7e182443c40d9832e1144154823d1ad617643ac826918e2316c00e8b891afe120c26780d9061609940b68b4300120f5c08940d988a208f41548c7118b6120c2678d7f17121d6400e833702da16d41fa80d8866f08f41548b43066e024a134c5a30b3e09a219bc23d00420cdc0c6870a91b3114428384cb0905065e2ea85cb1ad61764576883510f6214c3fc8c7711b221dc42f8d6f0b1a182433e843f09620ebc3c8879313321dbc39a879d092601cc08888231b2e08e40bf87a1057236d448987e10d5e1aac2688311185a106c4388271085a2b6c0cb863d0be227ec33685a309f232d464b49fb883616d40b68b8719e613e433980ed13f50446154823d12aa2d0c0b68b8b02222e4a63bc5d90ff235ac2e58df70b2a211410a8dfb104619fc0bf8a23052a1cc43cf86d1033206740af800d0b6a1f842f88ae312f632625fac3af087e05fc13b4aed8bb217542e58dff19f621fc5768d1b19c22c0c66e4aed9bfe21dc2c6887f0baa21ec3068d1f0bb21fe44298cfb1ad6172c154823d0886372c3f08bf50b4605cc00684bf168602340048c7719c221c42168adb074e381c4228b2515da28ea63bc443047a0aa422b8b03098e341c63c8c7704cd381e11e82a908ae0e541ed83d7190600744628daf06ed2b6e56d85be99f737fc2ec85d51962214c42f88771ade32ac21f84b1075e16343c8876f092601cc70388231b2e1e8467d87e09c0f0aa411e8b431be62fd2702cbf5168537fe2ec8d6b0baa172c6fd8cdb182637f443d885310be1fe443f882315c6183421f83af02fe0c942e38277174a1f8464ccdff10e1304e2ca845718263262701c2b91c0309045fa4dff857e1344030813d193937f62ca85b5198e05b44ee492793321dac42688490a4e249a6fdc5951ad60aa411e89f9112a117c22e85b51bdf05b40044dcb855237ba45cc6af11b21aac6e58c09117137e611e82a9191a24243858d2b029a021c5ef4df78d5e1aac3148c2c8e0b130c3824df595f6186a13bc7a100fa0a6413b87709be7134454e40bf8282134405f8ba302320dda6f8c14d001124ee33b83af1275311e11e8c831a551c1622b8c470949036654f87050a1a13d408980d9022a24226f7c44317bd244626384571222311e2518bc7188d1c3e38788109bdb26644974d97906a1fe44228d97104537ae3708183125d236646c86aa9b6b177c6da4c4789e2311c27c48d991b2300c3574de9846619d41cd4b1b80fe012c58d4de788360f8a6f2c8431042288c3fb4de390da04b43ee4d7182e235c26f0c0070b2e27aa68ec0231a39377e1a486b29bbb008c00283db01b213e257cc31315f1376e40e88170ffa224c3e74dd9883e106c1ca80088bbf008c0108630819f2b8c2ef850b019d29863148a60819f033c27a48d9883e23626ebcbbb03be241a448c451120e17fc1c281d383a62242483c3df1776241c64046c182de0e12084c58f0b221b044428109091d17762c685dc9bab1abc1018c8a9ba720d4429885f104610fc11c86e49b83214c42f8991101d365e1d78c37944622a46184a75868e192e004862188be365a107c5950c4107462ca861f0bee30dc6e085e914ea0744107864b03812c764148a7b14f2205a4b2c965163a045465a444b889614a40c04d9f8d2e367a6e8c1df03a92d8642288711046217c5b087e09b9f008c0128625069a1ac26e6c3490d59372e2a68dc98232045444084f896c304b45b04dc7868a37162ce80089b8706dc6de4dc19282154421b4c378032006c61b4dbf89da214a16bc59b07be0b5a6dec5e90cde0baa3acc0170eb136ee2a686aa986f30dc00e4db5867a154c35847a788ba1e9a61bc3d9186d2a466908b1c8e371c6c24247798d262a42282c0630099005600a87790a0936c60df815c85ef0bdc36f4a3b90f6211451d88349b5f03bc07882668ec7092c3b1495f89f203dc4af4da984960ba21e4c11d0791369e0fd82e49b3f08cc37242778e6a09da6cec2fb065e0de2520c68f14812f561238bd49b370bec6c54bd782be2f5a640c0070b363202614c3d916112a861268aa11852009a6ccc59b07be1884523803a985f034427c46e9847e30bc00e44e38cda138c531459d8b3a092c3744d97849a2a826c9c23f172e362e17282e301a2362a04fc073013d1e9e2cd87a69b1706dc00e4d8782163606073814298e3006c6384d7f80be2c7265bc0230a7e2652609c59507be32dc5dd890789f203b4571447b82e2165448385b484d308f42da82690b2e166423d48958b522252599c5a90bfa2b8c462842f80c209b2169c58f0b7d062e599842f03160b4a213c6db084d1d66228875893bb2e1c4ee80088eb3019c60943e98d961d641f44d7d808e2b0a6b9c823064a227a217c15316650fa61e283c707d210ba6b5c5a70069322617d8c88987b21ec41188450c1a30f26b3c6a30d3e18343174c89848a32226b2cc5b12c92ea65d488a29ab708c46c587e49ab315444564d57875e217a6aac7990bd1354e1a08d33867e009a698c17f156e08c44548b04975b09345d64cc788ba32de1ef83950bce328620f890e982b))) (q (q (ReplayFast.packedGroup 6 0x241a065c85310be10fc3f084d315b2237c3fc40838d56189c3128dd5038a009a017c85310be10fc33e884510e220d426a8ce9101e08cc0418c5d10fe329c6678b2515ae1f0c3e083bd0ed61bb439c850317fa163c2c882cf005e0402041c845106a203c177823319d2214c42f843f0cfa21c425780d9197a21ec6768aed041a09bc1d7842d0b9a21e42ca808309f62eec45f815f01961d0c56480091be2091c0b482830ff20c4406f40cb8e461d3c590825a810716542e6842d0cfa33b410984af01b2272429285290196197c04187810f3a15bc0958107072e0e742d785f10c7225ec3088b70820f12bc67940838b9a0ebc21f867d0ebe1dac4cc8409092624bc0418611080d032e25789c90a5214942ca85cd085a19f410982ef0466041c39d87430f021e742b780cb06220d6c35986070c7d032e095842d05de08cc25784d5059e0b340d580cb06ba2ed431f85f113ed032e384835f0096032a083c4af0ebe041c2368a2684270bbc119843f095e04b4028829d12e601dc3848317062a1c7c39387210ece1e143a0840506ca220c1098932841b03646748853101e21c44228cbd19da21ec41a823310be10fc33e8823075e173443c86c30b2a217c33e8853087e33a441a880f04660ebc2e6887909f62eec4118313051e0bbc25785bb0cbe22fc0af89bb04aa1c9438f8213041a060c44687671266234c37a88828d871734189828f19da0bbc11984af0e12272402985250a5225343a1835f0426083444186c3073a33ce6dc8a26929b1d7c3978a270732273a2ddc85f0cfa214c21f8ce9106a203c11983af0b9a21e4216882306260bbc25784d519e613ec5dd88bf02be26ec392871f129a22346e985bb16c933ce189867d04660bbc1478b1b087e12bc38489c900a614942948c670e761d0c167835f0197032c1068a8e997b20d440782ef19d2217c33e89410d5633ac43b86270c4a375435786870b1a009c6e9828d022a1c7c5068c4902be32e6336845d117d32d62ca85f70b5e16c469b817302da30e264cc5950bee16bc2d88d3702de05a461c46f393f2117c22e8def117d041e1d7843f0cfa1c8c3b586ed04b613b4249858f0b22012c08386f299271a143bb84d298f305b445f490782e2314c4a488bf0ce217fc4834c779af22da65b485ec98e30b143434c518b2a27e2236c15f08d9312e27984f903be0fcc28c8c4b0c0a03dc133866f0486345c2d7425d8046177c359811514ba13cc27c81df07e618141f185970b5d071635780d90d0e1aac3128627128228840c8825d0cda19c422f845d001205b446081c502b9097608a8a5d09e613e41f983e30b2e19cc12e85b2989313cc27c83f307c622e46f04c3788e615f2600c0d90d092ee626384a5180230925bcc4d100a92be615486868afb08e414b8af8829b088c0d381a9029a064c10081ff0c9a15f41bd4b13851e0a4c3e94aed90f62114438883519da0bbc57687e1058a0acc3c34aed85de08cc146812d12e60144189825710461c84158874117721fe255dc4571b92009a512c43f15ae1de43e040e9847a117c22e8b791be22892035c03301d201aa452c22f0cd222941334ab3910a123a537c87f108a2c9469749fd880227f2518c0d90d0d27f61fc864e93f7329c60f49a3997a214245cc00508be379c27c489185522f7a3d2c08d16851d16194802d0e8a201433a88488e8b195c34989d9075e149c3c78319107d0e165598aba84f31764154826913f103662ea85cb01b235ac2ec82790f2a1e9446c83850ff2217c4078871075e12d41278a9b1bee27f464943859ad61e9446c84510baa09e43ca85d901b2172c4aa8ced106a21ec3fc885f101e21c4422842d075e12d417782150e8a133c241848718b601641c28d6f10ee2664304879d0c7d0e16448838502d600223d2c5d504f21e542ec80d90b961e9458683110d56181c45c8ca9106a1fe442f880f10460ebc148817f1626171a0f4cca918a222a40f448b999d225546f9883510f6214c3fc885f101e1eec42282330cfa33ac17785cb087e37d41d7839b0fb91e9606c8ce90baa09e43ca85d90b961e9450b8ca910f6214c42f880f087e0ebc1278df710f11e9606c8ce90baa09e43ca85cb106a21ec429885f101e08cc21f83af0cfa1e9443ccceb073621da3d2c7bb04f11d1643d821510e21f8464987450f491eee35586291ba909e613c870504f2176406c85d519d2347c69d891119c109e62ec8d6b01b217543dd845111b232e413c8595112233623ddccb10bb2004c06c85d50b9633a441a887b10a61fe443f885f101e34ec11983af199e10fc6708cdd073621dc0c58823064a21d40bf82770fc1062e40785d90ff235ac6f982af0fc2062c6fa85ff15c60bb43dd487589a205041618c4f00462e8a3ddc13f06ee0df419a8226831716542da8cc703161e642f685e907ba18cc19a860b0f760a0a3cac45711711d6622b84f309e22f1c687470b9a5221f22eec87b0c1a21fa2d1c02314dd11f641a885310fe21c43f08845101e2c944b943379b821f820cbc217040903660cb8d6b066e168c19b8d6b01b2065c2ea8c5b02e60e1423e82b90b3d11f60cb8c5b1ad605cc1c28ceb0a1a1c1422889650eb2176406c85d50b9621e423e805f0012165c6ee85b5077617c455183cb0e1621dc654858d0bba18243ca89991bda3142385cca91066) (ReplayFast.packedGroup 6 0x21ec41184af051e307c2e686c30ed21db4390875104ae119c4f04213926a214c438884510be21ec10987e0803f007c3e14991858a23f249ac835126a317400a88530466146c2a885530cea21c4422885f004e189c35683110692208c147899119d616544dcc5f7199924d6429867504a224d401689bd1371272633a884510be289443f49b994de21c249ac01510a615442a985d50d0e217c49a82c5056625aa49ac23310e221143f0802705de24d431389b8937b176c63849bb804e091c6468d890ce5269e2ed8648934719d45ed49778cea014c281846e877b19f41de41098cca0422109c675042522be4578976927719d449d49358cea24d2488c68112210b4633e82d081d3115c07447a580061e92134c5a104d122a634788a888571ad421547418b9e1d02185c637061526463408c0e8213197408449838d02319a109c6bb042525de6548d128ef719ec3bd49738cfa37aa4b5c67d1b2d074610781d0929b035c550447f8cee11fa49dc68112d524e633c89d8926b0a7454a48a58cb2229213bc68104ed24be33b8a3a924f12d449d49118cce356a485cce912150fae25883ea8e2b0a7c38a490789762722168c3b305a10eb633b83ac8f4b09243d242a38546311a16cc67d05b123ce14d8d3091630cbc64d415b847e056a454c67712ed1d76281875c885712bc215435f8cee0d7a1aec67906b91ffe1978d188f7719f44de47958cfe269a3c3c01b116112062408ba08e8319fc67a473b823a340239cc45d1b5518662c686188e4f19f449747098cfe30c2330c4bd16a5141625b8660864719e419144cd899a1412379c677148113b625884ec8d1b18ac6e3461b8a922c522ddc67f1445127e08e8c2a88e71104648446d896a3162203c2c914fd020e1ac8082880b0904639410b89022e72070c10b01c10fbe24f8b7c87130e245b5410383c6040a1dec1250aca2aca1b2c529024a15aa1afc3210c3a1a921aec5271481083e2fb820e862f0c5c419435b89a61a2a18bc8430632268a18ac315105219d43ff431599b629fc51587c30e5e0c5433a8ac4862b20e44018c1b163907b60f6864e85e7134c34240cf94d611cc5034015802a244406742f190fe347c69c42ad9152171a067ca31019e0abc00a810719b60b0415c828d01b2352412accdb142e0b3c43f88230ff221dc2e88d7311522ada083c1010f29033e5188107057a0aa400a825519da1e54067895b0559033e51882a9002a115c0674255802a03645188107057a0aa465a810118ba0ab40f4c5d10ff1041e5188107039333a44298aed101d041e06c80150d0a13240808c5d08f9040635586af1ab2189c55d40cf9bae1d644ae8c1280ef0fd42d7403982da2e5200fc60d0b9a249a00ac0d9003e233c00f80d90e6e33a400f80d909aa32a450b80770ac22de441a885310be203c41187e1087e12cc149807d007221fc192893902021cb417882f311c2264448583ef002900e601c80cf10f50406028829311e501de50b8ca919d2007c429887110be208c21f84af00ee21ec0678ce110fe329c66789d8819f37dc47f8ceb10ee1b343fc4077803e036401c887f199e0b3c67488770b1a296a01cc6af1ab230b2017c85d0fde173c0f4401f81b200bc41a885310be211433e843f003e095443f80390bba33744ed87c30e5e01dc57c882280ef19f42be8a230fc21fe426888de8073211442f8af904b6004441187e1052e2b643fc401f90be19f44228853106a00bc06c8ce9101e08cc1778039003e08343f080770e4a1c7c0c188db019e21fc66e8a3a819f1eec6b7401f908a20d440782ef046633a4429843f0cfa208c0678313051e2c6c43f8cdd199e28ec00f87c30f921c8c37686d5141a07240b24039908a20d440782ef046633a4429885f087e19f401780d9007223ac10687f90fc2186c095871f19d6040201cc02f101e33a442f885301b200e408382cf993204aa083c87f199e211441a82ef087e19f443b81070b1a1f846cb80cb89a2032a01ccb0d0d5625043428dcf0d0e080c2688038859b20e441d88150fa62fd43f5429782e20af45ca81a9034a086c0c9425b89a224d212ac0d9161a1aac57c8203019e07141a6420d89a22f0a0d5c5851b0213d2067c0d9161a1aac101859f069a165406785af0b6234dc5b4412b8b2a17dc2d785b11a6e2b32083c23300ee1c7c080c6e501bf163443b40cb858a1a32041cb13052e1f3201cc34d058e0454624866d08be117464a8008805f214c438885f095e10fc0178c5d10fe333c592893a805f00bc42f867d01b2020c67680cb0caa037c6cb82a9047a1bcc33685950b2e1664625800900722d0a06fc87b0b9a21c4216885310be12bc06c8171057a037c43b8d6f147218244cc83970f3a16dc2f8863881970364017808310f6211408084fb0196208c15486f30cda16542cb8599189613c40048033007234dc08340cb8b9a217c1d78853087e19f441a8239019621e415f85951776037c45f87f902be0a5410a8a2302fe1cc4088c6d103310406017808310f6217c4388853095e03642e6810105521bcc33685950b2e16646258a39001200cc01c8397020f325c0b88110820300bc041887b01b2217c33e85cd075e214c21f8871095e211441a8823047221e406582bf01be1fe43c38295042a288c0bf82ed0e5a1cc447086d113062f5c0cc40df8b2a)) (q (ReplayFast.packedGroup 6 0x4ac31dc7bb10ed0c6e4cc867d02f61cbc0bf86f50b8e2d9418d8884885710ac2fac85310e212bc3b5843f13f510ae42980ad06420ef6361880c86bf009c191c553068e1aba190c9910dfa1f5c43d87e100a20a744758b60839f08542e7829b0eba12bc21f875f0e461dac4cc848f02f60ec419187c50f8e1f243cf87850daa18fc31d842b06be073c5e68b39064208dc1de435f8dc61b743cb86bf0bea08dc5524323876612bc191835f0d3e2214441866308122ce44994859848a0acc1434105895e19840828a48907f09144c2483784620c7c14789ce900b182421688870b9a27122cdc59b049a035c466474581aa0d4438ec0210aa61a3453a447b868a11ea346c3df0075166e31581bd0d1a166c1ef85ee8dcf09141428c1105151b662cd8bbc8d87287c349cd5904f6287c2e1c6af08f70d1c013440787be06fc00442cf8572235411e8c83050615d45ab802684b720d4407825b0b1a0b3c2ea8cb510ed0f0e69b890e84b7096c167c0150a360f0c29e885310be32c466e840684b7175412d8af900220a5c1674407937a1c721e1c0150a7a21fa168c1710072064e0d481a503e6064a062c59515a102b6056801f101e031400a851b0b1a0b4442f885310e221dc257831919c224d218cc5d519690b462c680150aa2154c361427f92e2009a062c80f106a03145ee8319018a2f74670885f10a621c443f832513b1031600a851b0aa2154c06282b90d0e244c429885f0b9612b421f88fd185a208c3fc8c1f0d5a05fc3b683af0c0e060c2e1418b8f161c22062c3391796062c01340ad906a031400f80ad04fe005428d885305a2217a18ccaf91bf632aa168ccfd10e212bc49a427f815a203c00a85530aa2146c42f858b10a60b4413f884485a30aa411e89f9159211746618d2a84ff21c42c68665095e21ec41188770c161f8415f8c1f07761db43b883af085a17343a88735078616ec1cb87f908f61e9c5c040ad8b16005428d80ad106e28a440788530baa217c13f82a9047a2f2c01c8c53031909fe42286550cba175462e858d0cce19942c5865f1372252413f8873103a1fcc5068ad684ff101c62e84af10fe208c3fc8ad705a20a544c187c2815b163400a851b0aa2154c18c88790b1a162c056827f10b502b62c585d50d0a251c25680ad04fe2102056c6650b16009c056881f0c161f7218cc58b101609fe0568026818b031441a41e7857a23f2062c0150a36007c42989c903ce20dc6588cfd14521b64062880510c220ec42e8bcb15ae18340bb87c3133217342e040c5802a079c41b8a29139233f465880c506321a4c5e58909031a000c13f8d350f7d1a4e3a28810863327240f38015106e28a40628cfd1962146c1588319179624240bb80730d2621cc41f8ad70f861dac48084ad14911a4e039843f19fa32c428d84af09221db43b581830f861c742e68978863310fc408880910021a4c42c40c599fa2034421886f10fa24243498319123e01cc3e1876b01891b6600f885303ce2792305c98f132e15f20f3c0150aa615444e4851b03ce217c438880f004e21ec33e843f095e0aa41a4860b18fa2f2c4848b870ff205dc03985cf09221db40c186e718a221da0f3cced10be21c4422802710f6208c21f84af03ce283c60f876d0ee21dac1d7842d0b9a1d4439a878113de0f1c2b6857d0c1e003c09286d8941f16ec399876f187d272600a89c9106e28a462e880f13ca2424039885f10e221fc5928bfd0d262f8a506c99d0b7527962038c5d10be21c443f89d9887e1a4c49349c9802a154c2a8880f14420b3c43cc0270ef30d2464742cf92d6217a0c5c2010d59007e00a801f0ef220d429e851b059e199c32f8cb104a21634429887f10f2217c43b85dd09da1dac3e186a7064a062c39b42cf8a3614f4658885304a216341678cdd10fe1c743e1876b09da217a4dec8d109d926e62fb88768ef31de441a49a78b9a1c9a3bcc015003e14f428d825119d2214c42f8cb1087e21fc3bc876909d9119e10d89a6803f005400f885f08ce163443c8ce10a360ca449ac6650cbe21fc49c887a90f30944167c5d5059e21da42cc319124d119e2a8855308ce1634361c02706761ab4315887688cf216442985530aa2146c41a885f0cce199432e865504a221140e486c308cd21662a98551004e20a63138c8f07f707d42ea82138c9a0fec32440ad9372323a00fc0150426217c41a801f015a19d428d832910f1007e0568cb110b2146c4148851109a215434986b50c1a007c34f40ad8aa2154c49a8ca9055e0ce446a80270d5a2ffc0fb828305120dec12480ad0f7d24d641a855110a6146c49a885f10e210fc16184af185a1a1c35685cb0c0e2aa24b8c33b180924d62a985510a361f5c42f82330cea10fc0138c2d0fc21ab45ff862b19d621dc3ba89710ed2208c52482af1459216641a825119d2146c42988590652217c43cc23310fe1a4c1d78a0e90b315442a987ef804e119619d8c8e8427310c41a893519da0054429851b1392005449a88530cea08cc28d85510aa6084c43c885d10b220ec01382ef13221fbc4ad842d042a0a6c549881906923034356885b0c0e1a5c4f2863f0f3a1c8c376846504ad21e6422843f0cea08cc23382b30d870eec194887b004e307c1a483af0b9a1db430588790ea216544f08ac9072e1e9c004446785de10fc33a823310e2) (ReplayFast.packedGroup 6 0x2eaa074c00f194e21fc6708cb1015a17640748ae30bfa0bf46c5831102c61a92074c5950b6205a40b789a105e60bec00e8d8b11960344198802707ba2d2c27c400f801e217a059c60910ed025e69f86a4810b10fc44d400f801e02142ea8bea810b0214056800f016603a415d866d0b2e16640ad8b83012e2e0c2cc866d047e325c132805705fe32bc0ea415b82b6214a04bc2bf012e006c0ef8b19114610641f1415b8576166433680e9015a003c04280b3170621c42578173195202b411f80d703aa056c28d8263008601cc52482d98eda060c6b742bb815a003c04280b3047e19cc22f8b8702da0aec6b58b8b0be20b620b0c01902c10b66676887110f6201443b42bb8b6216cc1ff81af02c3005c30240e9815a003c04280b3047e0aa41a18be7121203a42cb85991706352c06b8787163e0baa074c00f015a02141a1890900e60aa45f38177065208fc0f48a0315920b7c21e845d1bf200e42a885cb18da181c33e82d90f221dbc1d78492816708fc2ca859b03d202cc0c880e9024b165411f816d1b6103a611f8160816716541548dfb00720b7a042c0ad001e08fc07481250baa0214059831b057619b42cb85991706035c04b8a890c0605cc0ef82ff0e7633e45d4425f8b2e002204bc23f03aa035c04b815b04be010a15dc23f06c60aec003816d118200646a8830101a21ba44e181b906aa008c1f18cc885770d8c15d835a86c7005c0b988c086b72e5c00e80d102b50c6e05981250baa0d6a17bc23f172e2e64133817300d6056a15dc601063502ce00780e9024a02142ea80ad19960afc0be80390c0202cc426883910aa213c40b893f0f86266417b85b702e229ec1d7873c816721fc09280ad001e05f430085d5057e00e407480851996317411f831b0b161a2c25680b310e2149c1b1852706ca210415d87ea86cb10fc18f892686c7207c3f382bb8c2e17445d540b38baa05c414b80b305750c6e2d782f787e20bda042c5d5015a0aa434584d30baa0aa401c82df0b2e08fc18d8171010a2d0a18dc5d5055200e46b0805700110b7e5018ac909b5049665580e9815a003c11f859501d204942ea820f018a17dc52385b102da05cc18d8d93172e007416f83550bf6002422f805b12990c6e1ec82f7873e0ff46684125801e02b411f812502c105f615f817c85e716542fe83d91af2243c4d78c0b07a613e406b8b2883d3176415e8c5282fb08fc5cb8b9904ce05cc030801c82c7198c3e14161925a1b6467241258b2a08fc0b681bf182a17fc2fe86e881d30aa462880e91bf6251a088c5b5006a16c2007c00f10bd04162e68b3a815f1a3c2c685cd0759003e4388845015a02bc303800f18ba04146764109943e0d1c6ac8026801f02b4057885302c2181c007887b020b287c3558d5904f5003e407869d095e33a4303867d087e0b2426a86090c22183c43b859502fa208c118828f001e1cbc3b586f50d961a6c4c186ed0b72042403f8492801f203c43b859502fa208c147859b0d3a12bc67482c909aa1d0c3c0879d02220d9437586cb0db61a6c00781e90ff20854483851b0d660c441a38363004e15945028a60801f19f4082828f046212bc21f8195024a003c1d785cd085a146c1e386b30e9a1d2c1888775111a2452088c7430cfa203c082828f046233a4280850305e604940f487f9042a05fc4b6888312662ce40b181110e4904963c081950b9a10b409242f38a3614a42b186b3178227ca092c3af095e13b42b6876d024a1d4421386ea820b01f43958b0f020905f6122834315921b646e24161815e181c2ee887f0baa33fc44480c50bee0582057c0af108902de2cd8b490e8a009a057c871015a0bdc05786c319d902be40780ad05ee0bcc0be879d10a60c6c0f4828f04620ebc33e843f0ff22b640bf8b3d0fc2171c43d87910f2617543428a1f0ede1cd46ac868709da09c401380af016e146c1888a3486370c6c2e585d119261f9a18dc7f910462cf418d887a86430b1c343431b8baa324a17bc2f310a605f43e1887f03d20bda179c5d913220bca0e7c42d039d0bde257867d0d72149c5fc8baa85a7091414141cf978218fa0bec8450ed6214c21f831b02fa20244088527187d05f619085cd10a619d418d89990ed61d3c391875f0cfa10fc0e7887305a61fcc14d83af096213b4393853507d6171c29b866702fa2ce417b42d390e62664169876b0e5e19f421f80ad075e12c44eb85350b8e01cc41b8177107e20720e7c99905a6214c1908637063633f43b5867d015a12bc1de842b039e0ebc27689d70b8e1494293807302ee22ac42c882485a719f41d882d288571dac25786fd00a204b427689590a4e1fea0e7c67d0cea1f8c3e58527039d0ef642984af063626643b5867d015a0ebc276872713ae171c29285270b1e01cc0bb88ab107e209218dc31b101d0e0e1d78a72863702b4190863710a6173443884af0e5e19f41c187f905360ef42158823063605fc03f8bd0885726643b5824506860acc142807313ad0ef625786fd0fc201440968958870721c425789990ed61d3c37e867d087e0ef41628c1f13c20ebc4eb85250706171c455817717ce208a1dec8710fc2014414e866116c201cc122834305620a121c1c67d07620e0c2df4085810a2e0a190c5f50856214c05683bd064207a2331c76b13f503162ea80c4885710ac4cc887b0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e604b80150a36056c03c8c5d10fe333c66d89d50f861cbc1c7c835108a1fe42dd882280f3056c03c838f001e176c1e182bd07a70044168415b80f20e3c0078097002a153c2a5815b047a0aa42ea80390d1612745a1415b8bb6237c24e815a8787176c1ad438f801e025c03c8c5d0baa33a466a835b08f90d8e11f8db701a2034a194c59917e1034e6d382e8815f203c42287f917e6208a04bc87f06c6003c04b80af01a6115c11f86730b1631740a8426587260e3c19541cf8b32073c5c14151908a1fe467f8877104617443ca831f1735034e22b823f0ce6099415487a517be054412f40af90fe025c1b180af07860d8c0078bc910a6211462e8097048a332c0078d1f10e2203c3fc8cff0fc20c5414d800d0b2e166406980090df2035c046832911b62fdc37343c3812e0d8c0078265015f21143fc85d1015d0d8e03c830b001d0cae22b8d0f09f10a5e1258aaa84770ac40c48a98812f025c43f40d38fc2203c09680510149025e00780790bb60d6c04b8cdb00220a5c43883150616332c62e80d30f861f043e3878504750c5625d84c10fa908ee397823b10e10bf622b82fc81a701e4007830b01a50bf625184a5178e0bf2185c4570b2a03142fb8d37148e342454c84f8847721dc4228ce91046214c041831f0b1a08ec3f0880f025a08c45b287070b260cac0c041c9825a1f82069cc5d01a6146c66d807918ba003c22b875903be29a40e483110c422e0c224867309562204125800909f20e1c06889230b5d07266658cff0d41034e3798876812f115c12282b1179206242cb85990012035c04687af00860d046a98ba90a96257a03cc87f03920c2c66d8079002a146c67e83d30f861cbc221830b19b601e467e80150a360f4c0e4895b0f8a1e7c04b860d01a61a146b583150be237f468d40d380f2072467e80150a360c2c66d83d30c1a256c00787c50f3e025c2a5845709360c542f88d1b147a16541e180d2862b18e4216887081a716543d389dc812f336c67e870b012e034c4ad860d062a00b41b144439bca20ca1e9ca77151a204c352435b858a250a0e4c079061626440088317039223f218bc5d9057a0b42185c42700f2005428d800f062e132424e835b061608f41548e0486b7003c213807908ae314467e8d22862f109c03c8cfd11f2348a185c95b19fa0c5c42a884710e621f43fd87e310220c2c006812d097a014459e87a30e060a6c052431799fa025c18b80d3909a202433a80d2812f20e44008675012d0c5e67e831707a6213c3ea89ad025a13041ad43d39a7e256c6778cfd0cee32cc3e2879f06c600b433a8b3d0fc90d8e59e87e882b723a448c890881a72d144174097968a209a03cc00f08ae056c04b84c910fe0d8c66d807901a608fc4b286731706073c28d8c3d0f8626644ad8d42839f003c22b8dd10eb1034e16386870b962114057c877101e1fe4479882280f3056c007809706c6132425688fd057a034c28d887110a6211443f8cdb19fa30f441187c70f0a1f143cf87c30e5e34fc2218b7b07a60c7c280887b101e1f841b285cd015e01e40e740d3801e056c04b88fd057a0d8c264875903be29a425780030c42034c5d644af8eb2176422b8449110213e4068801d08020ff42db85af02d2097a224c4491706024433980210232290a221ccdb10fe33f461e87c70f0a159c215c42d10f50d8e122800f012e13240ad84571792165c2cc800901ae0234021842716860aa41b180f700e1109e15888fc87ff13e460e84f2812f0ffc66d815b19fa1a142e585d910fe109c28d8d45012d109e00786851ad6115c25184a505e62f1c0ef84f901a2035c224801d170624dc2008673049622621ffc00f1792165c2cc8bb107e3023400443d390da378c431856c877b0c7c1d643b182be22420c4c245067e06221d6cb9b13010a3e14782950fc90d96147896e86c7035c22b88a31632152c24e83e300860064038435b8ada246c379432981ae115c132808d067e010c17280f500e1025e04b86f318410c6e0bf871485ff176434242fd889213e20adc00f08ae056c11f892c85e7115c2518bc709e10b7e0f1830e8577022c4a74265848a110c1598abd0a96354a0adc853001e16545e48cdb08ae24b4126824b02c633f4422800910e221fc43d83df0bba03a427d851901a213e4184851b02b6243c61e89910be21f144ad87f90f3e26320adc80f108a2cac3f084ad00a204b421686cf072e126c1ca40e98b2a26bc13184f6801f003c42f40e5933e1a82056c0e51125003e00780ad17ba03a2056c00f015a03a40ad84650d25056e00780e902b6214c43888ef19d212bc21f8ccb1952203c43b8823046216343ab876f13f5056e2ea8595041e17dc09585d50446258432740e990a621c4056800f04ca03a419986ad0d5e181c28d84af11fe21ec43b87f90b1a056a132c0e9001e02b4670826511fe2134428884f0fda21542e78527115205dc53d832d169909960748cb110e23384665887f087e34fc293869f0f861dac61f40e9801e02b40748333016d07565a4802681d303a4429416382c60752131c0d115c507565c382f282c717f461440e9887e3384438887f194e21ec257893910e212bc05685dd10f6329c21f8ce10b2a058c3fc80e90ce2092c126800907be075457180d109ee13ec48341d587be272c53685e682c7197c257815b8b9e) (q (ReplayFast.packedGroup 6 0x242cb8673045e08fc43f8ce9199633746588d3f034a18bc61081c38b1a217c429843f0b9a25ca037c15b00de33741888c32821732c40d2887e80df070c22e83b90ce2228c0ad862d0216003c0ef8009029e0344277806f05c606cc0dc801d004e10c4693406f88ba19b40f0830f00de0b7c00d8ab883c319c433681e902a321fc66e88770b1a05420a7c4f515120bac69b81b9029e009c5c583d50c09077e22e83b90ce2228c00781df01a213bc26d81e11a4e10c400e83a5036605ac17181e3171507863388d2b1b1e0acc5ae41df8ce2228c00784f505d62e1c0dc8153004e1b9c169840f012602ac2c241cf8b9a0eb20e1c32909e6034427888a30216003c00483db07ae10e42c2814309a215fa0d6c3af0b9a0ef20d3c32904be280a0adc00f0b2a056c285828115c6138c53182db06520f7c325415b91462eec09b815b01a213bc5718b2882b7003c09b8671087a058c5dd83a5114616540858cb109ea0f7421c814502b60c446518355037a33345c380d302ba2b8c0b480f10b0213440c982cc82b716541a88d9315120bac2f18898828b354c0ad41379776228c1948008823f16cc0f085ae822734fc4a5410b801e021c66e8cb10226042c0a28ccb023e0c4409b857b034b34fc5d3413781aa008c2ec80770a120a040b78cb9026d047e06a8621012a047c2bc81ad09e632dc69b83d70ce20fd400482eb029e2e2a0a2c00f010e044c0b18135074a05140c28311034a002422f824d1259069665882cd052e10f40c9c85f0fc21fe456c8822830b04d406a862102b70d440044145826a16542ec88bf0d8205a41408d3c826b0084011868c8217003c043811319ba32c40858ccb05fe15ec69f813506222e9a09ac08701aa18845c18095023e04d40a2867108ba0bac5448009050200740a781ad07ea295a0a2c673047e2caa09bc4f914ba0f8c2cb85b280ef03540d684f3196e34dc33680768217008c010863301aa058c0858135021e2b8c6e1801c8227003c2688023026e313a085c023004218cc06a859502c610e42c0850b05022b8c0db82db1b79021e06a8021048a0d0437382eb15121884172808705022c1c0898009080e054c65b8bcb02030064187400f801e00ec2a6801515e20404007803b0a9a005422b832902161d640ef814502b6064c0c2871d004d064e007803b0a9a00543ac81df02b609940e182e71706073c5348bac830b115c4968b4905ba0c220adc54d068a166c310826517060b9a0a2c00f0076153400a810b08ae17640a2815b1b76106c20f832a82b7153401383450d5d051619480230e3a0972085c457065215341a18a030c42097a01dc0790216062401d88ef0baa2f74343828d04a9042e01d810b001e00542a7854b0a3601e4670887f028a336c1858a7d058224042ec87c309921c8c008831710a6088c0af81a5030a064a0a2c079001e00ec00a854f0a96115c15788ff0f4a3494151859713f1042e01d80790216062418c85d50255042e00784570b2a19cc0a280790076056c0d382b9147a090c0858d6b1bfa2b8c2d4830504da03dc5698d2083f30d5c221410b801e01e401d8015028a115c2ca867302b6069c0fc8243147a0ae42a5868b093600241ef87a7121e0e7c2d688c504da042c69041f98572250c6b58b331bf9069e6708cdb1aed056e03c8ce1045e00ec00a800f058224042ec84c900220c5c54c8219034e05dc66d887f101e208c3f085dd199e0c9414980e4828b01e4157800f007600542a7854b08ae16543398ac9048e05146b5802700120cd41ef87a70942056a0a2c145001e115c2ca8673048e01e462882af007600543458ac1093a34dc54c833502b70a240fc8157840217ba0a2c00f00f20abc01d8015120212741558a98812f26643ca403b801e01e404b815b02ae00ec28d830b1596153c2a58457065217545ee86870d0a127405a80091532165c197821d15822584326839f03fa36740a28cac816b093406b80270086034c07a80b48617332c66d8ce112b632ec43f403b80f20c2c04b8157001e2b2c3ac84570baa1a1c01d836906620cbc4fe80270a32255c617430b801e025c3ac81df02ae056c03c84570652099417385970012035c31084f9065e0fcc0e182fb17590b9e22b83290ce608fc0ba85b11ad62262132c4010c09055e04b8079001e115c49683290616058c126815704ca0cbc54c4265801e025c22b83290616058c496824d02ae153c03c82e70586258c2ca815b07fa35ac34184a700122f1c54c8cc701d206f413242e7801e025c22b83290616058c496824d02ae153c2a580790476003c04b845706520c2c0b1892d049a055c2a5807905f616540ad8443037a002417383df09c203a2221c6330f5a0dd21fec54b08ae24b411f859506522b0454c8d37037a243c074826596de2b8a0abc00f08ae055c3ac423b865e009a111c80f104608c440788230fc20a4c4d441898582176c343403b801e115c19481df0c4200ec0488881095613e400480d104ca0e1c28c84010b5d00ee011802101aa002401d81c307e632b20adc8ff00f1055e28c80d115a613e204bc079065a025c12282af001e2af416984571406055c0c681f303f20bac0a2837a812f003c03c82af121a023c19687af08ae08ec0c48bd5004e00241ed83b509f213c4068851907f20ff420084230f4e18b411185db0c9d) (ReplayFast.packedGroup 6 0x3c038853d002a2c3406a810901690356038800f0a7a00545868347068a2bc435580d3004e106c20a81ab017e1424285828108be056a069c2bf118d02d600780710a7a0054586834715e21aac05a84d108f618a420d841503560a0405f867108ba2e1c272895d02d606cc5c5803705d102fe27c80d705ba2e0c33940b58a7a2c341a183450d561a142ec8d6b032211ec20a857f050202d43368b8702d61d8a05ac41b065213e406b8b831bb102be2088586814f0bec1bb4071801e007c29c84c700e22b2c46a82fc80e3003c00f8071012b131c48b4071801e007c29c801508ae0ca429c8c25098e0bcc5e3850b050201c427c80d700122e0c1c38bc9023e336c2ec8076810f173c4c640779996337443f887b108a1fe441188770226266c3a0406b99ba21fc43d88451046203c05787f90bba0a3c11887310b9e05fc0c185c10cbe0392021c83b102a1f4c21f8b3e806f058416f401f801e010c01b801f04b62f744074037808601ac5ee806b008600dc198832f001e175401384330a7601dc0438a5f0c06248c140813f0c8501de219853b0c9a08841b682810b0900de021806b006e087400785d51242367409f892314a21a1201bc04300d600dc00788ef0baa2de40088077025618d4219853b010e248452f82fb1496248a043c221050216141b88686806f010c035800f11de17545bc801100ee04ac01b843505f60254324808704421e640ba824b05c5025621a82fb0c06248c3228281027e03445b380fa810f175450d80950b6100de326864704421804491828105f604fc06880fb0b0a16241bb8cb700da311401b853b016901de160814d16bd01be5ae82ea80d7003c02185d500de01dc29d853f010e029c01380e900d62cc40fa81fb1242192430186e880d702fc068806b12461e1c00e843512a2248205fc23f13860bac5cb81f11241029e00780d50085021e00780770a7e14ec03780430baa032c0088317004e086c49080a70a16034404382ed01a60934342806d0aea03ea043c043001e01bc03b853f0a7617540658011062e009c043851b017e21544308825102226243f140bf908a208c18f88ae810f17dc2ca8a4680ef01bc02185d5001e01dc043802508660d54310810101aa02fc284850b0502056c19041018866175406580bf0a160a04491821f14bd02fe2c28d87028613cc0788a52810f003c0218077010e01bc05f80d50202009c08585090a160a043a3815a8217228c085836302da05cc583800882172e5c180843516c5040606a80e98baa0c8206ac5d509a21a1205fc00f010e17540658011004e086c49080a70a1603444ca40a784361754491801d08ce05bc5ff81a2810f03142fb8d371b3225741d284350afe13440d540778baa003c01180210d0a021c03b86350a1615dc4918646810f031409a81851a6e2574664406f808617540078df3084e2be43428687025601bc29d853f0ae2009c19f80a7034e021c4fa80b4814f0fbc39c4087848a280c0d3859701ae040458c406f801e010c2138df30baa021c03780250866077420d81ab0a12142c14089230c9e076450d88c1012b0e2c1d2406f801e021c6f98d330c42069c04987388087003c021801f002a096c29d853f101e0b3c007801f04b6203c15c80150a7e14ec28d80bf0022380418b89ed0b2a01bc0fc809503ea33341be813f15c502562ca837706ea04fc0fb81f115c617a2037c595118a0c0c1ec85fd1871010e007806f0a7614fc02180950ae614241408027042e367204ac00f008601bc29d853f012a029c35e87ff032d02fe5bc82c3028213445d185d90025029e021816305f6029c11f86ef05720ad43ff817318ea099c00e80ef06f9029e007804302c60bec2ca806f0a7614fc04a88ff0026029c05f84e907be344205fc16305f6165429d8b1901d2243c03684eb15c604fc07d40a7858602fa04ac8d5065a0abc2ba837b05a607cc0134043801e0254140806f0a16137c27084dd0ae2010c08580718b2a06dc57185ec8087091454e88f90d122a24038827d0086069a04ac00f00de14fc28d8137012a03544f6409580de0254665851b19ba32c4213895b130e029a080c3e31512040204ac595012904de00781371be6042a09bc00f00de14fc2ca809501ab0354496829701d2093456940d588ba117c27584e9001222ec5988350812b003c037853b048a280c56486d909d60512037c137001e01bc47f8013012a142406a832d10ea065c15c8e0105ed035600780950502142c28481370c422e3c0ad81a7032d0256007806f11fe004c09b809506620cb4197887501aa2e1c701819681ab228c19484f103ca002204ac8a300de23fc09b862d035a0254194825f01a9025600788a3002621d404a8a370ce22e1c0a7806b032e0ae4202419799d2208c40782310385035645183290ce613cc2788ce3031e08fc06a80d105c2077c00e8009032e07920efc01b07ea22620e1cccb10fe21ec43b8cff038506b64518245055e069c0ef82d3121a117400481531949069611889a2826f003c03781a5035a0f740b181370ce2366c198823a835f0ebc0bf8276835b2eec4518b2904c613d20d2c1630b2a142c1408ae3036e0b6c53184e71959056e0b981ae8217337442f887f10f6211443b81ad104501be037831102b6332c66e810a80df003c037828102b618845c78329034e))) (q (q (ReplayFast.packedGroup 6 0x151c603422b8a6208aa170cd1d0d5a108435742df8b5a122a16ec5a9085d0b6e4b88c0905ab2e1401342d39a0a0c5a167c12d098215ba11bc52115ad056e2a1815a846b199c11a82370d8a2b0c375861d0b810b3634a8a2e856b13f422088e485571dbc248409782fe1a8407287c30cce025a151c67d1416171a14dc1210c290a3e22386910a6224e20a0c17f052208c403e8141132e2f4213fc4cb122d09f6031813d017509ee2b989f08477317411d887083e7158442f87e1096e31740f940c78a36150c60f407f80fe22ac2e385c50c22031a13bc23d18a50896109822503b908462f98210816b0afc11e89c1157a043c05a42198afe161c0cbc0f3028505ae22787b112ca19cc4ef8009074205ac0cb41df8986115c5c4848504020864622854f11c504de0ef813684cb08542e6842d001a04b42b787810f061c4c3a7879f13260f1c2de810484c735ac46c425f89960132112c4370036089200bc0170a29097643f852110d1096e33c8be484ab21143dc813083e71f84422882310fe329c2828255127904c63f087f910e22114411886910be04b40f9800d00fa04c212ac7c30e5e1dac52288a0847707543f088451046214c43f8869025a12f429089cd12a50876558802f036f08740db88488447088c353422f8f6a215a111c53110bd088640d831f1079087e47a88be843b06dc519421b97f6029210cc2011252008c6224217987621fc2ee869e83f307e462242018986113c10042038bb223d2100c3e7118507e6011811b125231920fbc44f090e01a401880051186368425341f380fa1a0425b8b4e816f133c22a80b683cb133c06080bd091603cc57a41e3811633020f0c17f17a1077e3a5876708d90756434887109fa214a0e9c315097e1f6a0abc36102ad074608d81c2838b19bc338839483871564017855c836f110421f88568367001404c41ad882a10842c341ab88a6115400441a780ce0afc2678ae10181068e14a817f116e1e520cbc6710dad061633885431771056601785ef02b2075c61a80250042317a0b9c629076d05ae2ca8ae30b6a05cc0b68c3907e600720b1c1d3190100be017800e82c318ac6ef415b9ada240a0a7c76f0925035e06b879480af015c6b8414d86861aba0a3c39d0dbd05161ba837b05f623140f180f1061904d64d6885082570ecc557411f802602e2089c871106a2114535880e821721ec3fc898d10890366422887b10e2208c42f87f9106a1f841898c370815033e14d87ca817f11446b28c5b0e3502de02c8486807f211441a88230626033a017c03f021602dc0178c0d05621a1c16a80d8816f00fc05b8113007d00be0858109017e00bc08f812b026a1abc06c83110d0a132c67680ce826b00fc2a885531b0a042c0848311005e02fc29e8ced0256047c067c835108a21c441187e1101e033c42f412b83ce042e01f810b181a04ac3578b4904f504ae606834b02561aac314802682570d2c66f410b807e042c191859b03aa00fc0858113893e1aac314847a8217042c265853d1801042e017810b017e3572085c11f007e042c089411f8a9a1c12089c6af0d5a2d242a98d82821700bc68e8451007e28f41dd85950f52041e3d88008817f00fc4a085531ab202fc50f8026817f00fc4a0853d0aa6074201fc451007e154435786ab083602fc0834109899e2bfa083c03f0aa200bc6ac84510d56106c278850719da008c01286af117a342c303859f01b21a1c158895b10f621143fc88711ade035e3c48b3c807f00fc06b863104f61aaa06bc0d7099e245a06bc03f01ae322c08440d7807e0d7c01f802f08a2035c0838a2102120d34354811509f20ffc0028007072627aa083c02f007e035c2ea8687058e041c084c27b0d5d041e1a686a90389035e35586ad0aa60d3201fc0d7105200fa06bc4510a0e236429e8d02807f00bc01f86ab0d5a36ec1a2834901ae133c57f89371ab9035e1a48cae807f00bc10186af0a9a035c267803f00b22a7c49b868515fe11445c1867308a20eec6b5848309be2a8c004824b1ab9035e22881070042181c1018bff01ae1abc2a687bf022626ec484828900120ac41d08ac10d0601a2083c0210c0e080c5ff80d70d5e15343378b770215035e357854d0a36035c56489ec81af1abc2a6851b01ae109c4f640d78cde1abc2a6851b12b627b462a8073006200fc2568877082e217a01fc4510d0a35ac243402f82122a6c01f858b01ae154457889550d5e1aac08380d90622181c31488cf0d0e285c14682c1005e1fe441181010fc1035e01f866f0212035c54d8027067625c435786ad0a3615345ff8c2313d900fe06b84510ce600fc001824b023e009c2a886ab0836305a08fc0d7007e04ac2288673048e042454d811e825725c40138551180d00fe228867301ae04ac01f8135028a154457586ab0a1a22e20a2c45101ae04ac339803f026a2b2400281091536042c1ff413592e2009c2a889048257035c228812b0aa200241ed8af1182d04ae06b8a9b026a09fc095414182020ebc33287a0826f12dc2e78382826b035c4aa8339055e153435687bf1b2104ae08480d71536009c08fc33b02271abc085c51b0a9a27b2084c0d71ab21fba080c3af0cfa05fc14c807d17b21c2206bc5531629035645f8ac102ea006c1d24043808620e205acdaf028d01c6422831f1045005600c8a66801f) (ReplayFast.packedGroup 6 0x3e4087c10f189d049e09384ff113a1bea067c1430fa6033c3e6414382860a7c14e87ea8287200415087e481d30294178408f898e1a24158868508b2030c254808f04b203a42ea80f9989e00640a140e9898e02c422780a50ce203e42bf85830866361c63f82e501d1056e05288550cee35d207cc4c70162113c22b867101f2050c2c383f90a2d03e607980ed01f2161c1728433014a03a666e82f081870edc2088023043102c622c80b1018603a4263854302b61aac1908c8d083e0962190c543189a306468e8db284b3335c25440e98656116422780b10186096450e8c8d01d2176c1c942598162113c22b843d04b2203c3af81d50fc221c44498852859f1a5443442b58b960e4c4ad40c381861554357425983aa1e040d0c87b108a1f84167887081871abc06180b1065619c433684970aae009c35686850d122a0c0d082c684270cac63183308187116c22c86af0aae15541f78d8e81630e7c1ec844f08ae0cac338843d0cda21c4109851b092e155c2aa86850d12009c2e5828d058225c419d84650d5a181c0fe8a8302be02c4061884f0fba202c40f8231056902c63ec884b100e206c05887f08187203c34a80c3102e08c41eb40c38d2a029427e80c31bb6163411883da81871d6c3b286d30e921ca419082591352030c1758a1684270f6441183d90d5e0cf419d802718121aac3128af10622181c227839f10e2115c21e8213142e23fc33f80a512b60f5c1ed858d0fea1f74432880b053e11cc4e9889e87b719fc3ba86e50f161d6c3ca8b270f9611cc3f8439f88b6186c48184c70a8631845e7839e87b3235424b895485d30ba442a43d7814a21443f6884f0d9a205a1eac6d30e2d046e25184a7023629c42ad84190bcd0ece0228d70872b17641c9c5991929020e0418b1310010d5e2ec835b00220c5a1a0c3af15ba259a181c31306810bf6181884a85a319a433284470fe21f64080881a84e30d7c35742298d5a0474355421393d220c434c8864823f047c2694019989e00640798c26840f091455f8282829716443ba814b0b8905864fc81610656351a0d4c17f01c905c66048c0d1426009a052cce902e2217c05286590caa2be441189470fc2004408083170ff1067628e890682e30294109863717da00440ce8845040e1fe415e817105a206a411481db1af5081e10985cd001e2fb43f083930e2e23743c2887103aa0b3a0cec8cf014b214c10985cb0bb21fe417e87e1072a0d5c1d982b916061a244388279085a208c0bf80a50e820b6c43b40a58532003425f86590ca21e443c987010ea61c6439a82cb033a09c4234820706222a5c05243b38bb21fe42e5884507261c4446485cb0bb21fe442283930e2222343f082a107660aa411e82691c020cac33943b38ff2084c32c86550ca2208c1c7874102fe1e54138823f10ee181c188892d0b3a0caa1c9c7e10542003410989311326057c0bb817f0766208a1abc7e10ff2003c10986370caa1944329887f0bba0f54581884519ba0d5c2e0879502ee208c5e582a917be0c440af83930d410d5e1098637001e0f545818cdd10fe060c3e28357047e24ba1eac87f042618dc42986510ca621c40ea8ce107a90d5e0c187c50f261c6410986370bba21fc3fc86510ca6211466e89310d42057c1ab439585fa1f842ec87f90cb2195442f810110460aa411e82691c020e5217ec853001e21a42ec87f90b96084c31b86550ca226cc42f84b1075e0bf43b6876b03061e0439385c50e1217740bb882301a62f2c43881d506722c2c42242fd801e21a417e80d310e10f5612e891c85bb0b74571422982e208a21b1c5d306c50f4e003859918f10ef641788270fa21fa43dc82648773148448e4395861a2d0c049803d0ce5070e08e81c2872722cc498421390f633a400785d50cb2195432883931046251c3f08011062e1fe400685d102020a6442f88dd17ba08ec1098731071e227c50f83110729084e0bf86d1030606743ca82070c0e084c2aa86aa86bf151c1af43b3855234b21d6c5d31679048e14f80a30142048c6be43a58842070a1cfc8bd09510e5654586ae872733a42ea8af887170cac4ef4383857e31aa1bac5950bee1bc21b8c5d907a50db6077836986ee0df40fa822686c72cf43de89da86c31ef434f419b82be066a1afc549004d0d5e6748311063e208c1548dac86ab1954328872713362db20a7c14f0ead0a5e51f80eb06a109362ca8297125a2b04126834d8742002217fc7df1042217403e84b305fd0d0611c8acf14f10cfe223844110be23d442943358cda17a420d85ec866319b422c84570bd217bc1fa83e08657116c22c800886530cfc59a42e989fa21aa09ac1351099045617482e3022a0d52191c60d16d90c863ec87cf0fba08c433f8b2c859f1aec21682ce8613132c18484850dae01a602e8008806300c4034431989662bf4524430f855200e40b8830d047a2d0c4928093093227e2186c23d05522d0c0108119031a2f2a054c039047a34545a180a90062352c5d98b83074216ca13cc4c90d06130c700823d17be2d0c2d5849904f10c2e0df8da8821b163c22640fb821a03ea184cc4118f50c163388b72860714844264135826a159a180c53110d10a9e1538abc800b00140344197832e15fa17fcb5111a22d5217ec67d16b50bde62d8a9083df1a7c0f786a285e7186c4b882e7804e)) (q (ReplayFast.packedGroup 6 0x5f415b8d4f070500f62ca80430ce607a42ff85fd055222545c98039061a2d0c01e830f001205f41c8805b0692055c0b0405b8382009c31485ee80872b8c2fe859500da08fc5cb817d00860aa44bf889504ce016c187404383721654036823f03d217f40be8b9700762b8c2fb85f1022a0e2c0f781ff036e01741fb8221008614c440c831f1075010e02e862f0c1a336c66e8c3b1ace1f0c3e2876b0f3e010c04387f880bb336c66e8c3b00ba21fc30686a10f8a1e7c3fc85cf0215017602e887c83ff019c28984cb05be0d3a0f7c1b90bfa01b40be8595172e04541c580fe822b08fc2ca81bf02da28fc669811483731654036823f03d217f45cb8ae30bee0ae43778daf0371077e261844f11ea169c3d940d18972182a036c5f703be08f40f78cdd01a2176403640d183ce034434341f5857a0dc4268890083df0ae434385fd118a0ae42ff8ae30bee17642d4836d04d9077e2fb859503d2034444a868681a30ae415480d083730df40dc837681a33374036c87f071e2674497405d90a20bfc433403b8bfe00bc068806d00ba077c01d41e395f203fa0efc59508a2078c3d881ee817f2b2455a800880bb17dc43d8ae300ba003c22884cf02a9017601785f700da338406888a70bfe2b8c007845118b6078c0fa84ad1056121405f8bc700ba146c0ef800910fe32c46628da30f861cbc19285ea83eb17dc03685ff18b607d40ff8a9915a907fe017887f005e07ce3068ce110e2329c0f941f58bfe03440f18c5b005e17dc0368ce115c600941db81df10fe21c465385dd03e7217c49a8ba5134d077e22884c3193e077c55a8d5e83df259400441e388a20f7c1d082f680db17fc140806d0006117c184800e80db2b8c036800f00ce097a036c06d08a2003a036cae3001e133412f8ae301de17fc1408d950bfa17dc03684cb190d0346068800e83970d4410488ba81a32b8c06885ff08a2316c27b83df038f2e4449641b983ea31d20c5c08b0566004c3d280b5198105e629889bd16a105ce1d784470cfe1634166818a82b7160c2c4854708710556031850f0909054615f81288293022c10041478a2a0fcc20085e71942046a09ccbe706861abc35685490a8e2ffa09ac419117504a6267868880cb019457b41058de6260428d83a718c903fe0f9887081fb020c3e787fd053a2052070c801063e2042044c457099202245ac40dd81ba00bc66540dd859e21da04bc79d0f3e1cbc526809681af1aec06b40c383fe064204bc7610f0611bc2b78045165d02560528561005a3214385815b077220b2024c00115960124438809510f500de000832b0ce20acc01b82bb0025012600080491602004c01b8822809321c431b80010992116457f8689051a01242a186af0d56030c60181ad083e025a061c543181205cc6278097815612a2024c67f065611642278637056a029422b845b087a337461d8097046221fc3068b9f00921fac413817f0d9a0394420831106a228fc07080eb01ba2a142c140978cfe20043f2881102f20c7c04b40498cfe09bc18f806a806f1324227845b0566078a000c03710e2030c058803719c202c4227800110aa10f4195845908ae030c024886b0fc611cc470877f10fa10b417483150ace15bc28f852301fa04a442a84730ec21d443cf887d085a0ad408281cb01fe0e543fd40ff8416051c16540fd8162030c2ee400188ae113c061803700022144306884b0d22214435a82fd062a075409a877d11b626c2000c43d0656116422b844f0162030c0248315006e00043ec81d508ae219c2278459065610f433680fd072a1fc207ec6b5085a224c470877f0ace14ac29687610ea21e7c3ad88c90ba60a7c00683c705960dfc1cb86770c1a08d431c8a0111c9000621e832b08b2115c22780b10186012401b815119c2148427e8691062a02940a480fd0fbe1f2c4d2842d0f021dfc3c1875f0ee61e7c4bb846b0812135c1cc839d00021afc3aa81390db903f629084fd0d220144239875b0eca238446d87490e061dfc26b84d90ace15ac4d2840301fa1fdc14f800d014219dc01681ef151e03fa0a8c44f08b20e541954049862a02940a4880d0f9a201c4018811085a1a4427e85210d6a2b1c3c0877f0f061d7c3b9879f08d611bc26b8399073a013c02480010d7e1d5436e8139072a1f9209cc5d30422072c30983d0818700dc058844f08ae10f4061887110a6203c62e81d5108a1f8412e8af28187203c2ea8687051a1164336821f02be23bc01b8457089e075421e87e110e2214c411823111c900de46e85d5098e00dc07486890582237446a80b1018503a601181390a8a313a061c4570b96113c22d84590ce219b404880c309520edc2088d690b0e15fc1b7813f01c2257428b82e5080205442da40c388ae172c227845b065619c421e866d0a82009c06180e904262a0c0a8c15f142e1f8440788530ff20c6c41140e9942e30ec052887b0ff2208c3668876818706e419782eb18ae0b8a01bc8dd0bb2175406185410a8a02c466e802707de113c22d8459065619c433680e902a200dc1638d531b1d054622b845b0656084c104835118ae28fa01bccdd01d206e40a8815d006e334c0aa41519be20a1c0a840c3898e023c0618320806f005401b8ab88187237404784c708b611642ed80c30952071c0484321858e1a2212cc0f9032f06b420a81968287) (ReplayFast.packedGroup 6 0x35607880e7061502e62fb8ae3005a030c01d80b8816317dc2fe8ae3003200b406180cf012a00f401d85ff055e256c05880d510d21774178835510bd035622784c30f66169c34540b9953e077c05c40cf99c2036466e40c3805a006401e85ff15c617f42fb80c319c2337439b88d51be604fc15784c706d20bb417d80a5101e1fe442987e110be20d4028829f15f62742061c0a5012a00b401d8019187600f42ff8ae30bfa17dc2f8859510f6347c43487f90bba0bc42e78a030162042c3cd88db16da1a8442f8311052e0caa058c2af065a322417d80e7040e0dca04ac01910fd01760db88691046214c2f587e110be1ccc03e84b30a620aaa016c02d0032336c01d8c3b007a17dc4ad805d0ac221fc40788230ff21774118829102fe227c398872f03061f0c2e386a7074e0ebc28d885f0092309202ec02d0032336c01d8c3b007a17dc670887f101e208c3fc85dd016100b602e801919b600ec01e8ae30bfa17dc2ca831101860254070802d05f628fc56080d51a6e0e1c43f80cf087607546708c3b01ce04cc65681bd0bc2009c211851b10f6214c48e887081c30254061831100ba006401e8ae3027e0384067c5ff0bfa17dc2ca82fb147e0de45608227162207c469b85ee812b0254188805d003200ec2ff8ae30bfa17dc2ca85a701c20bec076813f06f2089c0f8836916de1a0c06740ed85f603b41bc80e702660b946568b91037a178c01381c5076a02e2076c227162207c4012802105c617bc2ad867112c6220405c40e1864a21fa016c0a51876338401640958bee004c06180a50622017400c8cdb007a17fc57185fd02760b0c070837701ea1b1c686402d83aa00b404a882e81c30b0c17d8368818717dc2fe8ae300ba036400c803b0be2030a06cc5130996033e09f873e8187256c66d8c3b19c221ec43f88690bba21c4290836112f902c611882910351026666d806b80e201aa02ec01900ba01c6038887e80c303843fe405d8bee00f400c8cdb00d5006604c868501620264061803b0032017401e85ff0bee16542e58d5d12e21a246fb82db044e146c07b836700c21ab2058c099018600ec00c805d007a17dc2f880b101da0b6c06788690882214a067cced0b960754067887b00260294407885310461fe4438884505220362067cced03aa033c081887b0ff221c442282650fc1040e18a81d3109903b602e8019007617fc2fe85f701d903060ea80c081b308c433f817f042a12ec216809712f502c634280998076006402e85f7007a026426482db018617fc1168595016219cc60480d90496063c07983450c5606f410240f39516170a04cc0c300ba006401e803b0bfe2b8c2fe85f70b2a0264076c0ed12e2089c07940999aba134c4b8813b058637dc113836906f603d419e811f004e02640018a8081ef25c41e48027074a2a0420c846102b219ca079caf117a60bec1e483a4818705c4061805d003200ec2ff85fd0bee134c15980ed12e20ce4113814481db217c676887b10e20754429819d10d1030e01d801900ba07542fb88d519da05c4060c87b10a621a4438819d10bd018e43881c910890176571859500ba018c5f7844f0986091c124834d0f65018e03184cf0181018e2fb801900ba00ec03185a70d160acc05c406380ba2354009801915c6030403182b303c903062fb8019007602e642f887b10d21fe443881370fc102de16880878326211202ec01900762b8c2fb81df12b6017435786ad0a360186303886910461fe4438885f075e05fc22384b50545017657181df1952004c01e80c300ba203c41187f910be05043f0405d95c616540318a9b099e1a142d485a70f6602dc245867108a6002408180ed01e6057418580bb0376306200cc03d15c617f42fb82f302ae010c00c89ff0a26132c163813d02b5010e606834b05cd0066077815705e600ec57185fd0bee16541708043027a1344009801902b6150c1af85490d5203dc0fd85ef017606cc1f04043807a055c18882f31656131c030403d8bfe2b8c021803d0ce208f4120805d03ea0bcc0698157030a0c4403080678a260c22030c69d043a021a02ec1e7007a09041218009047a19c401d85ff15c617dc02e80670742121c24484ad099e130c08180f304aa0ae41b4405d807a090c11e804300ba0afc009868701820afc571806105ba03c459b80b881830afc57180610992250c06080f105b9017601e823f047a010c2fb805d05b621ec41188450ff220d443887e1071e0c4c5bf40d99046211442987f910f633b40ea81d3077a16ec39987850341017606c84d31225016e42f88710a3a21a201ec04300ba17f45cb811517a6016c01e85950ce610f40f486ad0622030c092832b010d045631586290bc2009c1a382e281df055c1a3834505cd017602d803d0b2a07a40218ae30bfa17dc08a85a9112a1a0c6a8828d057201740ad80f101de09aa02ec5fd0076165433982e117d204c402e86ad0d5617bc08e8c62822b016c01e85950ce607a401d8ae30bee1a1c14682b9022a01740b683d31a9e2eba02ec05d0ce504c62ca8673007618ac2f0819102c2017602e832b0fae04c20b0c16d02b90456343805b007a165402181e911ba04540abc6af0d5a18ac1af4115857219cc21e8311010f064c036c83b0fa61fac0d7881480bb1ec4508800880b700f42ca81e90bfe2b8c2fe85f701a6)))) (q (q (ReplayFast.packedGroup 6 0x1a142ec87f910be00ac34285d9005e01ec41a806f016d01ee06f887700561a142ec82c9019a043c09c807b11f2021a03dc02b122e2cac3e6897500f6146c06a86ae827321dc06e83af0056245c34285cb0bb2043c44387930e321e4438086090cfa08cc1cd87e1011a25d400684b904a6146c56d829b12b1043e015891710f5008e1af80270046043a06ac02b1806177c68e8df301a9034606887e0819b00bc066885e823b1ac468e8142819b111c434407f8d5a1aac1a2835e80f72d041148dcd004d01be1a18139029a1ab448182b30a920d7c2a381fd00dd01b61af81428057131c42f802b00da0d241a5802706be010c19c80cd098e132c2688427115a20d434e821d12b6214c42287e110ee21ec6b787f90cfa0ebc08e8793042a203c38c83b1033d01b6066802b0622131c26584d100da1cb43b48823031a1a7410e81b3106a08e45ba82990fc101b641180cd106a00ac188869d098e132c10e80a509a201fc11c8ca901ba1dd42c6807b0fba1dc403e873504e601b414c88ff0fe901fe1d780cd106a08e42638ca900560c4434e84cb043a029426884ad005e00f42ca82f3199a0d7c4a0818f029e124c3d085cd045e1f4c34c810d0a5e01fc3c987350b76273c3e581e701f9063e01584c709961a7410e80cd09a20bcc41a83110ee21cd403687d30b761f2c0c6c1e70bd501b62be8a0700da079c40040cd80560d141af86ab068e009c20a834306660c4434e84c70996087426880cd03ce021a0a7cd8d10b900ae26384cb095a055c0c6802b031e1a7410e86af0a360b644b3406f848a01bc62a407b8fba2ba440f402b805618dc41a818d02ae1a7426384cb043a0294256802f0cfa35bc43b88690f161e4416683af0ede08cc11c8493101e2efc411402b90f6055c43b8835031a055c06e869d098e132c10e80a509a212b401785610cfa16340cb826f033a286414682a9055e211440782331b3e0bbc38f825700f61744052802a80f71f64028884a8057163433e86e1030618643ab876f11a61dd41d7896700f6053c299802b0ded067647587f8832f163433e869d043a0294256819703521d5c335819d0ede1cd43418823035e06ce57487ca835f20d40c488f1108a0c4c2f541a9906a285c11c8a210fcd067633e87570ede259c28d86b10c0e1a1c2e58972832f163433e88350d3a08740528197104605fc11c87570dc21dbc0c189670a361ac430386870b9632fa0cbc58d0cfa1a7410e80a5051a065c15c8a170eae1b84335876f03061cd44b3851b0d62181c411867d02fe12342e44197832a021a0c8c17f0605063e50f8270831b131c42f418b898e235203dc00d0f1601ea0c3c545176d03ce50f8a1d01e5061626182b3055207da0bec4c30d16249415981f682e300d446c416188ca287416a415d8cf229520adc35f0d61056620c81c282330464049415588c602942388bfb014101ee30c807a828b13240c54141876611ba05ec46f008a02f2078c4fd033902f615f8c9d15ee02f409080f100e615bc4528b22827f0fc4100413d8cfa1bcc3e1876b133212544a2873c827709dc6b880390013165c004407b89720ebc223867d0e9a1da4249852f00f60fa209ac4cf0d15010e0218c0d04e104ce0d586728263086c2374081885621c203fc08100fd032e66e80ca824f07cc43f404f809e049a092c6b51239047634b8de8815b19d405641158cfa0d02081c52704b503de2c6822a80af1aec02b40e58cf6039207ac02f198d03b633b832280cf06ac0334007800e0e52075c67f113d039e33f814081c31ae411b40db8d760eb206ccb8719c5033e228815480f300bc03c401f805e007a05ac2450651017e22986d68013017c004405980b20022020c041001100ce0198008805300a400440038006036a048c0030121024e0018092811b21ec49887f880af0a841324037806e015c0468b8313f1022e43d87f91262211202bc0571c0208f447e8b4280af08f401b82a701162f841a5834918de25940c68057001100de338844f08b60cac22c80cf050e0a140c38df1067200dc182801311ee02d206ac1970d55033e195844f0116380401b40cb987621fc2ee80710d41030601d85f7007e0254053803d196221a4429885f10fe177429889bd16d900f62fb803b007a006401f8095018217642fe868505e6055c07784d1084e033a053c5f715c600ec01e8019007e025406085d90bfa109c06580a705e6055c07780cf8622347421c80cd901e214c42f882312761f82053cca919ba0b0409f887f00ba0c440538324818302c40604095807e00642ec803d007617dc1ad809501620754407886910a621c43f084730eb6238446d877f01720b6c0d040b99a3e097410b40b191fe33b204ac0190bb2237201fc0190bb223d400c81090032176446b8019084e00ec2fb803f095a0254676887b10e2217c43484470a3a259c3b587810a3a10b4031856c812b23fc00c403f803223fc2fb803d19da025457187b30742071c01f4095803217642ca845508a600240b485b308ea1a12016c87b10fe21a43f0885f09720a3a00cc0b9016217dc2fe8ae3003200b406180cf012a00ec2f8859512b603342ee892f0f7a042a066c4cb0a2609145018a11089e115400480d5019a160421c840f082a22ea066c1bf048a036407580cd05c6157c104813481b30d440e584191aa5) (q (ReplayFast.packedGroup 6 0x26c0d583cb0062132c080859715460e844fc867314060eec5608025083e10742ea81d70d5632aa080c061014a026c5328b4300e606ac66c8031020209a457c4101814a132c25687f910e2039603080230cae195432887e110be355c407800d09262b7c3b687710ea21c0c1e283ab0702048a018c0a503561a2c0028a6519b2339c5a180090062010a002c0a50b2e0e844fc8004813706ac261813f1a0a026c2cb83a113f207da04dca6507e22d0a041c0a50106026c10187f8810701843f0808300460f2c32b865510be355c3d0876d030635bc39385950182279a04fca151712011404f82008107026c04181890ff1020e04d826f00c2008c05286570caa039413f85d50202020c3f0868510be03fc256802f1aae016c4e389b713dd0406052801102861fe2072c9b50149026e030809b014a196432a87e1020226d442f409b813601841e586570ca203943f088450252044442f412984de029422784c305b6041e2ca80c10bce19cc48785a312c6107c25340e58caa008c02087950f261cd40bf809b00c2029432c86510fc2211414c827500e601f442f84c3122608040fb409b8046026c0728359029e0104030826f0f6e196432a817f0f2a1e4c39a8b0510fe000c43d879513321e7410a80810c7d039605285d511ea0184137819506b2195c04340cd8d56089420981dc813706541e5809b0b2a03042ea83750bda041c3cc409b80c209bc3db8023079619542ca80c10bce181c3f0887b02fe1e5400680cc80c302942678023122e054457f812905660b0c0b788710ff21954422882300c221ec02080d680c304a415988230586211403080a5004605442678aff02de21c43fc83cb0caa165406085e70c0e187c06b887a80c3008c05284cf15fe054409482b3058605bc0b688710ff2026c1e5887f18ba05742ea8061108a208c47988770b2a0dd4060824d18ed018643f828d0cb2194c40087ab00c205fc0a480e510d2181c387803b027105be052800304fe05720b6c0a502520acc267802315fe1fe443880a5089e114432b865500b6217c41184b502fe0452094c12901490576328806a82b7168c1a9413f827e0e840c2413f889e0614662813e829305fc0a440178036005a063c03b018d055e32b86551551053e66e800319d9041e05285b10b5e05b41d0810680d3029433685970b321694034414d874206ac688414992a626745824023912e029432884ad0996130c267801110e2217c6ab87e10ba217343fc887b031221140a1880f053a23ac41180ff0046271c01786f906220c744348b6101aa011c356861f10ee0f3c1e6818082870c5c2eb813b854a04ea087c85f1aae043c4958aa6827316542f340b599ee02d2062c0c510ed04462e88110825b1adc306817f052a0ebc3c6412b90be01c4434817910a5047667f80ba8233039c3fc41178ba22e32088c3af02fe01f425c82990f422b7c3b88667162d039e42f87e101ce203a042c3af09620212087c5d10e4d02ee3fc88231aae174405d401f8a0e007a07cc28702320a0a077c1170749036606c883481d70be411f8af111622a2a071c8b50b8d033645a8992806f0d5c15e80cd006d03862ca80c1018a191c21983890bcd036634c886881ab147425b8a4e80df113c267806e81530aa4054892481a721a40ae885e80cf16bc2d883a302d205bc033801c819b176409d4023875e01f4149888d0ece2f443d083a9004604ac22540c78b2a0442034c069091102fe1d0847519b1010e3368042817719fc075817f055902de2ca80be816b2e1c06c80e309ed02ce31185e9036217e2057c00f187502ae3fc887b101e21dc5a388228133003c2288c5080ff04b415080a2802b280c1228a11035606fc03f8335002901fe2f485ed08360f8200ac01500fd023e180885e80ff354c171407b896a27ba037c149098a27043d98ae680db19fc0c84065870a038202cc4cb1225012615f84cf034e0192004c009008716842434041816621ea01ec4cb02e21a2a019c2450db211445018ab51a8233dc05a84f715d6009c39d85e48057130c0fb4023875e12e454340098b320022010c4c7126e131c57f8003159637cc04c40038ac200ac48b86890042034c001804911da02ac0214003804237cc015868905861a142ec885f007a000c2c6896a8007008401586890586211401080d3101e00ac34285d90ff200f42c6802b122e008c03f85df0c0e217c0108df3195221ec34285d900261a2414685cb005e08546b7882310d20ebc3c88793133208c40bf81730346111c504876f0e321cd43ce80a502be0c444c982750d5e01cc1af8547018e09f40fe83bb077e18f42f880030a2215cc13d83e501762e2c55180588007017c5c882eb000600cc0208484807b21dc011c0211be600ac34482c3122e03bc0ab803d0b2a0b8466680228087150c25180af189d0086010804305e600ac34489170d561abc601836b0359010e015802111aa0bcc48b851b0a8627b2010c02b122e00840778157008600f42ca8d1d199a01b2010c02b122e00842a1806f00f604742ef825880f7150c0158689122e0aa40478187184a03e4208821880df00ac0378c4c8043037c01586850bb2172c48b802f00f6210c41e883b19e221043e987eb0c120ebc223867d0f22003425c89ef0ede2b6c28d87a1084a205410c80210bbe0d2c0ad407b8056) (ReplayFast.packedGroup 6 0x177468f802100121b440c185c7137e05fc06188230b6a062c0af801c80270e5c0aa8073094a10a42534009898600240098b0311ae0c9c010802b01d216841008963012204ca009c8f50986004c2cb85991762352c021401380063384004844f098621ec009801b012a008c1d083a3006a01a408d402390f600240018ce10026006c04a84c30e1a113c43f8b890f6616d40b5814702c602dc23f401b89861c343fc85d3000631a2009c44f0ce6130c00489df17220e8409781f68013113c261887b000621fc422814f001221c434285cb0bb2347c2ee87f906c6036c41a879b0036236c43b80b90b2a071c01d803501e9002622784c30006008447a85d91a3e004c011806b00ee144c004816a8027008404d844f198900161cb80c4800700140148003119e004c34387370586002e08c882280071fe4014800310e2004c42f84b5005e21a4223805b0016211460f85d10ed21db43a881830062021c3bc80cd0c0e187c31d40318e422384009885f0cfa1a143fc85d11aae00bc43484470006016c4a3880f0eee133c41180a503aa214c488865b02962ce4086808507d6012a014c5d50015005e006807e8027002c00b86250c4e009c54586af068e175441a800b0026005c30f88770b1a0374422802f10d2000c47a833f0d0a1a1c05281d510a612b426487e100c600fc146800d0262014440782a900da208a00bc00b00061aac50e86ad07f62a2a009c161001700dc01788690016211454d88530882000c43884bb03aa0294161808110f62b2c344805b10be307c33e80f10eda1dac04280b103061e040228d6f0ad237dc0538595024200a421081d1023d002e0208607002e000c438887b005e21a435d800b10a603c442f84c9088212ec0ea80a50b9a0d6404080050062165404a87f90026208c2f485e7042a0a5433f817f1a6e16d40af879903320f5405e4041800621c443d802f10d21aec005885301e2217c26484410976075405283590102001401880470ff2004c411865d0cce036c14a817f012d005e001887110f600bc43486bb0016214c078885f0b9a0d6443b80410b1a005a005c87b0b9a000c438802f10d2002c43b80410b1a012402d885f1aae111c03d4049801621dc2c6804110f6011e2e68359000621c400bc00500621fe406b88228017002c2678359000600bc002803102a2165404a880f17de093c5c8824b0742017c00b88988017133c43d85cd000621c435d8359010200bc434885f1aae12d4236876d0ed61e7c3a8878113c60f1c4c58397001613ec02484830cda001406085b50ff21e644fb80da807f00143fc4037800a1fe400187e1006e211403182a1000621c4260887b0ba60204017886900ae04dc27d81d510be027c5c486ff072e369201bc7e110f600143fc800310e200bc4348037101e233c03082b91226036441a813710be0b6c473827910ee029442988230882358a01bc00310e21f8426080050ff2003443d85d3010200bc4348251026e217c16d8877006e239c01582af072e208c165892b0e8100de06e87f9053e09440018871005e21a405281d510a61104239805101561d940988339055e1c0c09080a106f60ddc03981db157e0a22002c5d9007e0d6c3f0800510a6000c01781d511fe21144388869006e203c239876511c21ca43bf81a111d603cc411883505de069201fc02f10d200144298441000621c425d81d511fe211402d885f183e1da43b588e10f022b9443d8a2113220cda002c02f10d2080c42f84470006016c43885d9009a1f8426088ff00c6211460f87690ee21dac33e8d570ee61c0c39a842703ce03f44118b610bd6203c11880d100fa0354023831103d620d405186ad007e181c06e8877082e0b341e08005081a0322025c04b00a6223a034c38d076e107c2f340618572000c4458af101d603bc5e940239712008c50a404d858a04d201fc5950bb200fc2d885af02d20532018c4c91a0a004c03781448033165400c801480531ab40ac85e6804b0ebc07b402383f2080200ec08b0fc1001604180051045006e3ce879b1332236c082400580c20f2c05280050b323314123844f0036030458481b50bce35e42f68c7702a60dd42da83a308f211dc00e8023004a0abc183802905162d7407d80928053056c3148c8c804b091c07c40238552101200dc0a5000a3314227845100c2008c32b87e110ee217c6ab8869097203dc43f80030062181c02088ef11d61754072400580c2008c1e580a50356026c01282af017e00142cb801b0052000c13f814f005a236402684810a0e02d2014c029005e245c02080318cae19543f0885f00b62e32014c6570caa21fc3f0885f19fe329c5c6401b80c20094002859700520f2c05281ab013602fc15882a90ff2008c32a84ad09961a0c080887f0062006c1cb87e119fe043a018c0a5099632ac2cb8029124601a4287803082031fe4017803081cb1de4066403190d202942658871095a018401187e110ee217c0728031079a0f3c577401b8b6e05d400d81d903da32ac020802f0201001615882a9014a06ac66c83a1000a1a0c56040bf814a16540608cd90bce2a8c20f83ba804b0294030809b004600942ec8d050222165406080bf0b5d04460528d05099604444758caa8223029468284cb095a00bc47580410203217c02d81568063195c32a885f00b60452012c0a500c2))) (q (q (ReplayFast.packedGroup 5 0x2ec08e86070b2a03046aa8374800f00040018007002600244778189119e208c3fc86870586039a003c00111fe1fe40038853064e2a6c02c800a800f000c00b85d50bba23fc3fc85d10002355c0038c3b10fe023c42f867909da1db43b581830f861a9c2e3831102ee05fc41182af1be62f2c14487e1101e0034028829f00e60c6200bc8ff0ff200044678b790e6e002e0738822800f003c0038013155a0004001800911de0624467800a8013217c43884b50011004e000885f10e212d400185d50013049c43d400784c6235a000c0090ff200042ea88dd10e2000c43f85d1000e13245f6894300aa203c14682b3108a208c11888f3029221dc43485950bee083c03c80cf011202cc013400780121fe42e880031a3e00042ea88dd10e21f8400388ef119e208c47a880f02fe214c057800f03aa08c438a88690882057c056837501bd001e3f080010baa2374001884518ba018c003801300f204fc47d40138002175446e8871098200243fc85d10006347c43f88690026130c227817d124a0804407807300ca005c41a86ff0df209340c188db020a21da009c0010baa2374438800304ba21a400487f905420034260885303aa11044d58af30f02203c11e80a90552066a004c0010baa23744388003078606243f0884518ba130400382b111f60294429800f10d2075412e844113562bcc3c0880f0ebe0502003c8dd00061a14261800f0475000643d8009000221c400180af10a621fc68f800f03aa0974092400180421f8400884c7000600240578853014a21fc68f800f10d2110400081951a0a001c38682d3104601c4065832b108a053c07e880f04621dec04e87c30dda1c8417a872f13520d9403a8164800300244298003001e21a4220887b0b9a177468f80210fc212fc26380af014a21fc3fc800d000209444898845029e0a84027801b01961a8400982a906220e9c5ef8bcb02be05dc071808c80371fe443d8845042a17343e187c50e2626643cf801d02f6042c31f81cd07da059c3644013898e244c0a780030bba00240078d1f004202bc43f80cb0d3e0aa428d8e010656128a000c0210fc21fe400680030bba347c0048853097e131c057887f101e000414f8051004601cc05086f911b6223400983a7184a146c34f8cdd11aa078441140138012214c01087e1101e01443fc829f097e0034011807301421bfc0c184c70006003c43484410002004c43d85cd0bba347c222801a8047002442984c700421f8425f8003001e21a422087f9001a0004407829f00a2004c2ee8d1f015e029443f8bb1094a129c28d83a7178e006c3e2869f19ba235408380aa80371fe443d85cd0006) (ReplayFast.packedGroup 4 0x544076801914b10016000885f000600240068869088e21fc0478d57000e034c005876919ba23842138df30baa09fc3fc8af90ba2242c0128004801b003c46c801f08a20e840198cc50169002e12280011aae0024001887f10be19e400587c30de621dc496843d091e1db40c1800d041a172c2ea85dd126a1c9a006c00310fe1bcc43b80090002217c33c800d015e003c34f802d0c0e1754070400d80120004001827f08a200b2005c0090002217c3b5899912ce36fc21e827f125a35ba004c0070002217c001887f10e2329c62e84b500121f8407f800b001a11446ab8013048a24b443b8cff027a0d7415887c30ff2174432040138002355c0058003000e002407f87e110be21c425a8c5d0026329c422887f0cf220d44538b2515ae040c3e480730daa044c09d82a9047a00e45a1400d8006001c00480010026078c001886910fe000442f8679000e211443880090fc2203c0328835088e002c07f84b518ba329c60f876b0f860d7443b859501820052005c003000e000400480ff0fc231740098ca710e2211442f885309a624944078969001e0752004c01300121ddc41140098006001c62e8013000221c4422887f10be0c7c00580090ff201346a680af124d002e00989468013203c1188007108a0a540ca800310fe0c7c13780010012)) (q (ReplayFast.packedGroup 3 0xb5c063803d04c219cc0338b9105e10036004827f10f61734003814f000600140388823108a000442f887f005a04b408487f8800b00046ab8009000e000c43f885f0cf20014592800d002a09fc265887b029e34143c78d3b02a202640164015801a000c43f8007000a2c9445380011aae002442f867910a6003c258886901a605e4009c76b19ba1f0c2ea80e10c0e088a006c00310fe001c0028b250012000442f887719fe163400585d504fe08342138d4d001e1f843fc808f022d002e0008d57000e000c43f887b029e073a002c009000e000442f800310fe00344348005095a12c425c8d05122e214c3f0887b029e) (ReplayFast.packedGroup 2 0x12001c422800310fe000442f8679000a01c400688770016245c13f84d11a9a003c0088193062e0172006c003000e0014038800910fe000442f8679001a214c057800f096221a409580131789003606085950006001c00280710002355c004887f04fe21ec0a7878f001a007c12f845104c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1597263 : (runProg 6 (evenMask 217) (s1597263,get4 s1597263 0) p1597263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h51 h60 h62 h100 h114 h115 h122 h123 h125 h126 h128
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u36 := (R (R (R Z4111 u62 62) u100 100) u126 126)
  have u124 := (R (R (R Z4165 u60 60) u62 62) u126 126)
  have good : Claims4 f s1597263 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4050,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R u70 Z1951 70),(R u114 Z2791 114)⟩,⟨Z493,Z1360,Z2161,(R u57 Z3015 57)⟩,⟨(R u7 Z697 7),Z1513,Z2340,Z3437⟩,⟨(R u51 Z913 51),(R u1 Z1647 1),Z2483,Z3760⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4073,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,(R u71 Z2004 71),Z2835⟩,⟨Z551,Z1392,Z2214,Z3233⟩,⟨Z739,Z1543,Z2385,Z3564⟩,⟨Z992,(R u114 Z1727 114),(R u114 Z2570 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4097,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),(R u57 Z2070 57),Z2885⟩,⟨Z579,(R u124 Z1419 124),(R u36 Z2241 36),Z3319⟩,⟨Z784,Z1572,Z2413,Z3615⟩,⟨(R Z1051 u69 69),(R u36 Z1818 36),(R u51 Z2616 51),Z3882⟩⟩,⟨⟨⟨Z459,Z4131,Z459,Z459⟩,Z1309,Z2112,(R u57 Z2924 57)⟩,⟨(R u6 Z642 6),Z1471,Z2306,Z3375⟩,⟨Z847,Z1610,Z2435,Z3712⟩,⟨(R u70 Z1102 70),(R Z1900 u69 69),Z2730,(R (R Z4030 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4055,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1168,(R u7 Z1968 7),(R u51 Z2807 51)⟩,⟨Z507,(R Z1373 u123 123),(R Z2168 u122 122),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z706 7),(R Z1530 u126 126),Z2357,Z3446⟩,⟨Z929,(R u65 Z1673 65),(R Z2487 u128 128),Z3784⟩⟩,⟨⟨⟨Z368,Z4079,Z368,Z368⟩,(R Z1213 u72 72),(R u36 Z2023 36),Z2846⟩,⟨Z557,(R u124 Z1405 124),(R Z2221 u123 123),Z3257⟩,⟨Z752,Z1550,Z2389,Z3570⟩,⟨Z1003,(R u36 Z1748 36),(R u114 Z2580 114),Z3837⟩⟩,⟨⟨⟨Z425,Z4113,Z425,Z425⟩,(R u121 Z1258 121),(R u57 Z2078 57),(R Z2907 u128 128)⟩,⟨(R Z601 u5 5),Z1428,(R u124 Z2259 124),Z3327⟩,⟨Z792,Z1578,Z2418,Z3620⟩,⟨(R u6 Z1069 6),(R u36 Z1825 36),(R u51 Z2620 51),Z3886⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4138 u62 62) u126 126),(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1319 u122 122),Z2137,(R u57 Z2928 57)⟩,⟨(R u70 Z664 70),(R Z1479 u125 125),Z2313,Z3384⟩,⟨(R u114 Z875 114),Z1618,Z2457,Z3718⟩,⟨(R u7 Z1126 7),(R u6 Z1918 6),(R Z2748 u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4062,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1176,(R u71 Z1991 71),(R u51 Z2813 51)⟩,⟨(R Z521 u67 67),Z1377,Z2193,(R u57 Z3117 57)⟩,⟨(R u71 Z721 71),Z1534,Z2366,Z3508⟩,⟨(R (R Z949 u67 67) u115 115),(R u65 Z1684 65),(R u57 (R u51 Z2503 51) 57),Z3791⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4085,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),Z2039,(R Z2855 u115 115)⟩,⟨Z566,(R u124 Z1410 124),(R u36 Z2225 36),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z763 u8 8),Z1563,Z2394,Z3577⟩,⟨Z1034,(R u51 Z1760 51),(R (R u114 Z2589 114) u122 122),Z3854⟩⟩,⟨⟨⟨Z437,Z4119,Z437,Z437⟩,Z1269,(R u121 Z2096 121),(R u57 Z2914 57)⟩,⟨Z616,Z1454,(R u124 Z2268 124),Z3335⟩,⟨(R u65 Z828 65),Z1583,Z2422,Z3656⟩,⟨(R u70 Z1086 70),(R Z1875 u5 5),(R u51 (R u36 Z2657 36) 51),Z4018⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4145 u62 62) u126 126),(R Z473 u66 66),(R Z473 u66 66)⟩,Z1344,Z2141,(R u121 Z2944 121)⟩,⟨(R u70 Z673 70),Z1486,(R Z2323 u125 125),Z3415⟩,⟨(R u114 Z886 114),Z1630,Z2462,Z3724⟩,⟨(R u71 Z1139 71),(R u70 Z1938 70),Z2753,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4067,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u71 Z1999 71),(R u51 Z2819 51)⟩,⟨(R Z526 u67 67),Z1383,Z2200,(R u57 Z3124 57)⟩,⟨(R u71 Z729 71),Z1538,(R Z2381 u126 126),Z3515⟩,⟨Z973,(R u36 Z1695 36),(R u121 (R u114 Z2523 114) 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4091,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R (R Z2060 u72 72) u100 100),Z2880⟩,⟨Z574,(R u124 Z1414 124),(R u36 Z2232 36),Z3274⟩,⟨Z775,Z1567,Z2409,Z3591⟩,⟨Z1041,(R (R (R Z1796 u67 67) u100 100) u115 115),(R u51 Z2606 51),Z3872⟩⟩,⟨⟨⟨Z451,Z4124,Z451,Z451⟩,Z1293,(R u121 Z2104 121),(R u57 Z2918 57)⟩,⟨(R Z627 u69 69),Z1462,Z2299,Z3351⟩,⟨(R u65 Z835 65),Z1587,Z2430,Z3696⟩,⟨(R u70 Z1095 70),Z1886,(R u124 (R u114 Z2688 114) 124),Z4023⟩⟩,⟨⟨⟨Z480,Z4161,Z480,Z480⟩,Z1348,Z2152,(R u57 Z3011 57)⟩,⟨(R u70 Z679 70),Z1508,(R Z2328 u125 125),Z3432⟩,⟨Z900,(R Z1637 u128 128),Z2474,Z3749⟩,⟨(R u71 Z1148 71),(R u70 Z1946 70),Z2782,(R (R Z4046 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R u114 Z2792 114)⟩,⟨(R Z495 u3 3),(R Z1370 u123 123),(R Z2164 u122 122),(R u124 Z3098 124)⟩,⟨(R u7 Z700 7),Z1518,Z2342,Z3439⟩,⟨(R u51 Z916 51),(R u1 Z1650 1),(R Z2484 u128 128),Z3761⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4075 u62 62) u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,Z2005,Z2836⟩,⟨Z552,Z1402,(R Z2217 u123 123),Z3234⟩,⟨Z746,Z1544,Z2386,Z3566⟩,⟨Z1000,(R u114 Z1736 114),(R u114 Z2571 114),Z3832⟩⟩,⟨⟨⟨Z417,Z4098,Z417,Z417⟩,(R u121 Z1252 121),(R u57 Z2072 57),Z2888⟩,⟨Z580,(R u124 Z1420 124),(R u124 Z2252 124),Z3320⟩,⟨(R Z786 u72 72),Z1573,Z2414,Z3616⟩,⟨(R Z1053 u69 69),(R u36 Z1820 36),(R u51 Z2617 51),Z3883⟩⟩,⟨⟨⟨Z460,Z4132,Z460,Z460⟩,Z1312,Z2117,(R u57 Z2925 57)⟩,⟨(R u6 Z644 6),(R Z1476 u125 125),Z2307,Z3378⟩,⟨Z856,Z1612,Z2439,Z3713⟩,⟨(R u70 Z1103 70),(R Z1901 u69 69),Z2736,Z4031⟩⟩⟩,⟨⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1170,(R u7 Z1978 7),Z2808⟩,⟨Z510,(R Z1374 u123 123),(R Z2169 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u71 Z714 71),(R Z1531 u126 126),Z2359,Z3472⟩,⟨Z935,(R u65 Z1676 65),Z2488,Z3786⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4080,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1214 u72 72),Z2025,Z2847⟩,⟨Z559,Z1406,(R Z2222 u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z755,Z1553,Z2390,Z3572⟩,⟨Z1004,(R u36 Z1751 36),(R u114 Z2583 114),Z3839⟩⟩,⟨⟨⟨Z431,Z4114,Z431,Z431⟩,(R u121 Z1260 121),(R u57 Z2080 57),(R Z2909 u128 128)⟩,⟨(R Z602 u5 5),Z1431,(R u124 Z2261 124),Z3328⟩,⟨(R u1 Z806 1),Z1579,Z2419,Z3652⟩,⟨(R u6 Z1073 6),Z1852,Z2647,Z4015⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4139,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1320 u122 122),Z2138,(R u57 Z2929 57)⟩,⟨(R u70 Z667 70),(R Z1480 u125 125),Z2315,Z3385⟩,⟨(R u114 Z878 114),Z1619,Z2458,Z3719⟩,⟨(R u7 Z1127 7),(R u6 Z1920 6),(R Z2750 u125 125),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4063,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1178,(R u71 Z1993 71),Z2814⟩,⟨(R Z522 u67 67),Z1378,Z2194,(R u57 Z3118 57)⟩,⟨(R u71 Z723 71),Z1535,Z2368,Z3510⟩,⟨(R (R Z950 u67 67) u115 115),(R u65 Z1685 65),(R u57 Z2505 57),Z3792⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4086,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),Z2045,(R Z2857 u115 115)⟩,⟨Z568,(R u124 Z1411 124),Z2227,(R (R Z3263 u123 123) u125 125)⟩,⟨Z768,Z1564,Z2395,Z3578⟩,⟨Z1035,(R u51 Z1763 51),(R (R u114 Z2591 114) u122 122),Z3861⟩⟩,⟨⟨⟨Z440,(R (R Z4121 u62 62) u126 126),Z440,Z440⟩,Z1289,(R u121 Z2098 121),(R u57 Z2915 57)⟩,⟨Z619,Z1455,(R Z2271 u100 100),Z3337⟩,⟨(R u65 Z830 65),Z1584,Z2424,Z3658⟩,⟨(R u70 Z1089 70),Z1879,(R u36 Z2666 36),Z4019⟩⟩,⟨⟨⟨Z474,Z4146,Z474,Z474⟩,Z1345,Z2143,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z674 70),Z1487,(R Z2325 u125 125),Z3424⟩,⟨(R u114 Z889 114),Z1634,Z2465,Z3733⟩,⟨(R u71 Z1142 71),(R u70 Z1940 70),Z2757,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4068,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R u71 Z2000 71),(R u51 Z2823 51)⟩,⟨Z527,Z1386,Z2201,(R Z3129 u62 62)⟩,⟨(R u71 Z730 71),Z1539,Z2382,Z3519⟩,⟨Z975,Z1698,(R u121 Z2531 121),Z3826⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4092,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1232 57),(R (R Z2063 u72 72) u100 100),Z2881⟩,⟨Z575,Z1415,(R u36 Z2234 36),Z3284⟩,⟨Z777,Z1569,Z2410,Z3593⟩,⟨Z1043,(R (R (R Z1797 u67 67) u100 100) u115 115),(R u51 Z2607 51),Z3875⟩⟩,⟨⟨⟨Z453,Z4127,Z453,Z453⟩,Z1294,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨(R Z628 u69 69),Z1465,Z2302,Z3353⟩,⟨(R u65 Z837 65),Z1595,Z2432,Z3707⟩,⟨(R u70 Z1097 70),Z1889,(R u124 Z2691 124),Z4024⟩⟩,⟨⟨⟨Z481,(R (R Z4163 u62 62) u126 126),Z481,Z481⟩,Z1349,Z2154,(R u57 Z3012 57)⟩,⟨Z682,Z1509,Z2329,Z3433⟩,⟨(R u51 Z902 51),(R Z1638 u128 128),Z2476,Z3756⟩,⟨(R u71 Z1150 71),(R u70 Z1947 70),Z2783,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,(R u7 Z1965 7),(R Z2803 u126 126)⟩,⟨Z503,(R Z1371 u123 123),(R Z2166 u122 122),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z701 7),Z1519,(R Z2353 u62 62),Z3443⟩,⟨Z925,(R u1 Z1659 1),(R Z2485 u128 128),Z3762⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4076,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1210 u72 72),Z2011,Z2840⟩,⟨Z553,Z1403,(R Z2219 u123 123),Z3236⟩,⟨Z749,Z1547,Z2387,Z3568⟩,⟨Z1001,(R (R Z1741 u66 66) u100 100),(R u114 Z2573 114),Z3833⟩⟩,⟨⟨⟨Z421,(R (R Z4100 u62 62) u126 126),Z421,Z421⟩,(R u121 Z1255 121),(R u57 Z2074 57),Z2901⟩,⟨Z590,(R u124 Z1421 124),Z2253,Z3321⟩,⟨(R Z787 u72 72),Z1575,Z2415,Z3618⟩,⟨(R Z1054 u69 69),(R u36 Z1823 36),(R u51 Z2618 51),Z3884⟩⟩,⟨⟨⟨Z463,Z4135,Z463,Z463⟩,(R Z1317 u122 122),Z2124,(R u57 Z2926 57)⟩,⟨(R u6 Z648 6),(R Z1477 u125 125),Z2309,Z3380⟩,⟨(R (R Z868 u2 2) u50 50),Z1613,Z2444,Z3715⟩,⟨Z1105,(R Z1902 u69 69),Z2745,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4059,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1172,Z1979,(R u51 Z2811 51)⟩,⟨Z516,Z1375,Z2188,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u71 Z717 71),(R Z1532 u126 126),Z2360,Z3488⟩,⟨(R (R Z947 u67 67) u115 115),(R u65 Z1679 65),(R u57 (R u51 Z2499 51) 57),Z3787⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4081,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1215 u72 72),(R u36 Z2028 36),(R Z2853 u115 115)⟩,⟨Z560,Z1407,Z2223,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z758,Z1561,Z2392,Z3574⟩,⟨(R Z1027 u5 5),(R u51 (R u36 Z1752 36) 51),(R u114 Z2586 114),Z3840⟩⟩,⟨⟨⟨Z433,Z4115,Z433,Z433⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R Z2910 u128 128)⟩,⟨Z609,Z1450,Z2262,Z3331⟩,⟨(R u65 Z821 65),Z1581,Z2420,Z3653⟩,⟨(R u6 Z1076 6),Z1866,(R u51 (R u36 Z2653 36) 51),Z4016⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4142,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1321 u122 122),Z2139,(R u121 Z2942 121)⟩,⟨(R u70 Z668 70),Z1481,Z2317,Z3386⟩,⟨(R u114 Z880 114),Z1621,Z2460,Z3721⟩,⟨(R u7 Z1129 7),(R u6 Z1921 6),(R Z2751 u125 125),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4064,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1181,(R u71 Z1994 71),Z2815⟩,⟨(R Z524 u67 67),Z1380,Z2195,(R u57 Z3122 57)⟩,⟨(R u71 Z726 71),Z1536,(R Z2379 u126 126),Z3512⟩,⟨Z951,Z1687,(R u121 (R u114 Z2519 114) 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4088 u62 62) u126 126),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1225 57),Z2051,(R Z2858 u115 115)⟩,⟨Z569,Z1412,(R u36 Z2228 36),Z3272⟩,⟨Z769,Z1565,Z2399,Z3579⟩,⟨Z1037,Z1783,(R (R u114 Z2592 114) u122 122),Z3866⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4122,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1291,(R u121 Z2100 121),(R u57 Z2916 57)⟩,⟨Z622,Z1457,Z2276,Z3339⟩,⟨(R u65 Z832 65),Z1585,Z2425,Z3670⟩,⟨(R u70 Z1091 70),Z1880,(R u124 (R u114 Z2684 114) 124),Z4021⟩⟩,⟨⟨⟨Z477,Z4158,Z477,Z477⟩,Z1346,Z2145,(R u57 Z2956 57)⟩,⟨(R u70 Z676 70),Z1492,(R Z2326 u125 125),Z3425⟩,⟨(R Z892 u66 66),(R Z1635 u128 128),Z2468,Z3735⟩,⟨(R u71 Z1144 71),(R u70 Z1941 70),(R (R Z2778 u50 50) u62 62),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4069,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1198,(R u71 Z2002 71),(R u51 Z2824 51)⟩,⟨Z528,Z1387,Z2203,Z3211⟩,⟨(R u71 Z732 71),Z1540,Z2383,Z3522⟩,⟨Z976,(R u36 Z1704 36),(R u121 Z2532 121),Z3828⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4093,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1246 121),Z2064,Z2882⟩,⟨Z577,(R u124 Z1416 124),Z2236,Z3317⟩,⟨Z778,Z1570,Z2411,Z3613⟩,⟨Z1045,(R u36 Z1800 36),(R u51 Z2613 51),Z3880⟩⟩,⟨⟨⟨Z454,Z4128,Z454,Z454⟩,Z1297,(R u121 Z2107 121),(R u57 Z2920 57)⟩,⟨(R Z631 u69 69),Z1466,Z2303,Z3372⟩,⟨Z840,Z1604,Z2433,Z3708⟩,⟨(R u70 Z1099 70),Z1892,Z2721,Z4027⟩⟩,⟨⟨⟨Z484,Z4164,Z484,Z484⟩,Z1354,Z2156,(R u57 (R u51 Z3013 51) 57)⟩,⟨(R u7 Z688 7),Z1510,Z2330,Z3434⟩,⟨(R u51 Z905 51),(R Z1639 u128 128),Z2479,Z3758⟩,⟨(R u71 Z1152 71),(R u70 Z1949 70),(R u114 Z2785 114),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,(R u7 Z1967 7),Z2806⟩,⟨Z506,(R Z1372 u123 123),(R Z2167 u122 122),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z704 7),(R Z1529 u126 126),Z2356,Z3445⟩,⟨Z926,(R u65 Z1670 65),(R Z2486 u128 128),Z3763⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4077,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1212 u72 72),(R u36 Z2016 36),Z2841⟩,⟨Z556,Z1404,(R Z2220 u123 123),Z3237⟩,⟨Z751,Z1549,Z2388,Z3569⟩,⟨Z1002,Z1746,(R u114 Z2579 114),Z3835⟩⟩,⟨⟨⟨Z424,Z4101,Z424,Z424⟩,(R u121 Z1257 121),(R u57 Z2076 57),(R Z2906 u128 128)⟩,⟨Z599,Z1422,(R u124 Z2255 124),Z3323⟩,⟨(R Z789 u72 72),Z1576,Z2416,Z3619⟩,⟨(R Z1056 u69 69),(R u36 Z1824 36),(R u51 Z2619 51),Z3885⟩⟩,⟨⟨⟨Z466,Z4136,Z466,Z466⟩,(R Z1318 u122 122),Z2135,(R u57 Z2927 57)⟩,⟨(R u70 Z661 70),(R Z1478 u125 125),Z2311,Z3382⟩,⟨(R (R Z870 u2 2) u50 50),Z1614,Z2456,Z3716⟩,⟨Z1110,(R u6 Z1909 6),(R Z2747 u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4061 u62 62) u126 126),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1174,(R u71 Z1988 71),(R u51 Z2812 51)⟩,⟨Z519,Z1376,Z2191,(R u57 Z3116 57)⟩,⟨(R u71 Z720 71),(R Z1533 u126 126),Z2362,Z3491⟩,⟨(R (R Z948 u67 67) u115 115),(R u65 Z1682 65),(R u57 (R u51 Z2502 51) 57),Z3789⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4082,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1216,(R Z2035 u8 8),(R Z2854 u115 115)⟩,⟨Z563,(R u124 Z1408 124),Z2224,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z760 u8 8),Z1562,Z2393,Z3575⟩,⟨Z1032,(R u51 (R u36 Z1754 36) 51),(R (R u114 Z2588 114) u122 122),Z3841⟩⟩,⟨⟨⟨Z434,Z4118,Z434,Z434⟩,Z1263,(R u121 Z2093 121),(R Z2911 u128 128)⟩,⟨Z610,Z1451,(R u124 Z2265 124),Z3333⟩,⟨(R u65 Z824 65),Z1582,Z2421,Z3654⟩,⟨(R u6 Z1077 6),Z1869,(R u51 Z2654 51),Z4017⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4143,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1322,Z2140,(R u121 Z2943 121)⟩,⟨(R u70 Z670 70),Z1482,Z2320,Z3390⟩,⟨(R u114 Z884 114),Z1625,Z2461,Z3722⟩,⟨(R u7 Z1130 7),(R u6 Z1923 6),(R Z2752 u125 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4066,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1191,(R u71 Z1997 71),(R u51 Z2817 51)⟩,⟨(R Z525 u67 67),Z1381,Z2197,(R u57 Z3123 57)⟩,⟨(R u71 Z727 71),Z1537,(R Z2380 u126 126),Z3514⟩,⟨Z968,Z1693,(R u121 (R u114 Z2522 114) 121),Z3816⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4089,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1226 57),(R (R Z2059 u72 72) u100 100),Z2859⟩,⟨Z572,Z1413,Z2230,Z3273⟩,⟨Z772,Z1566,Z2401,Z3589⟩,⟨Z1039,(R (R (R Z1795 u67 67) u100 100) u115 115),(R (R u114 Z2593 114) u122 122),Z3868⟩⟩,⟨⟨⟨Z450,Z4123,Z450,Z450⟩,Z1292,(R u121 Z2102 121),(R u57 Z2917 57)⟩,⟨Z625,Z1460,Z2297,Z3341⟩,⟨(R u65 Z834 65),Z1586,Z2427,Z3683⟩,⟨(R u70 Z1093 70),Z1883,(R u114 Z2686 114),Z4022⟩⟩,⟨⟨⟨Z478,(R (R Z4160 u62 62) u126 126),Z478,Z478⟩,Z1347,Z2148,(R u57 (R u51 Z3010 51) 57)⟩,⟨(R u70 Z677 70),Z1493,(R Z2327 u125 125),Z3427⟩,⟨Z898,(R Z1636 u128 128),Z2472,Z3737⟩,⟨(R u71 Z1146 71),(R u70 Z1944 70),(R u114 Z2780 114),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4072,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1202,(R u71 Z2003 71),Z2834⟩,⟨Z550,Z1389,Z2209,Z3232⟩,⟨Z735,Z1541,Z2384,Z3563⟩,⟨Z977,(R u114 Z1725 114),(R u114 Z2568 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4094,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),(R u57 Z2067 57),Z2884⟩,⟨Z578,(R u124 Z1417 124),(R u36 Z2238 36),Z3318⟩,⟨Z781,Z1571,Z2412,Z3614⟩,⟨Z1048,(R u36 Z1817 36),(R u51 Z2615 51),Z3881⟩⟩,⟨⟨⟨Z457,(R (R Z4130 u62 62) u126 126),Z457,Z457⟩,Z1307,(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨(R u6 Z635 6),Z1468,Z2304,Z3373⟩,⟨Z845,Z1609,Z2434,Z3710⟩,⟨(R u70 Z1100 70),Z1895,Z2729,Z4028⟩⟩,⟨⟨⟨Z490,(R (R Z4167 u62 62) u126 126),Z490,Z490⟩,Z1356,Z2158,(R u57 (R u51 Z3014 51) 57)⟩,⟨(R u7 Z691 7),Z1512,Z2336,Z3436⟩,⟨(R u51 Z907 51),(R u1 Z1644 1),(R Z2482 u128 128),Z3759⟩,⟨(R u71 Z1153 71),(R u70 Z1950 70),(R u114 Z2786 114),Z4049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1597263 ok1597263)
