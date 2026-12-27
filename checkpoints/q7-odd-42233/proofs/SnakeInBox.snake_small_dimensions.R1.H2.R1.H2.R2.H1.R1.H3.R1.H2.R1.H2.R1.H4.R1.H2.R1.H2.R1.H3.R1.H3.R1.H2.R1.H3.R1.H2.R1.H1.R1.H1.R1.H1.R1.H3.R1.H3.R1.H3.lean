import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2169517 : Store4 := (node (node (node (node (node (lf 286739) (lf 6778806339) (lf 10201235480) (lf 286739)) (node (lf 14832607389) (lf 9445818464107210014896) (lf 15704342618) (lf 14832607389)) (node (lf 62126769446953) (lf 3162383) (lf 62126769446953) (lf 62126769446953)) (node (lf 1441187619047604256) (lf 3383707) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 1630343) (lf 16712081641) (lf 138549740404776) (lf 1630343)) (node (lf 6644080675) (lf 8389615707) (lf 138555109113976) (lf 6644080675)) (node (lf 11437512784544503578646) (lf 3359031) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315628109) (lf 688133) (lf 7315628109) (lf 7315628109))) (node (node (lf 663569) (lf 68727060930667) (lf 12214550582) (lf 663569)) (node (lf 12282290339) (lf 69826438225983) (lf 12282290339) (lf 12282290339)) (node (lf 11585104751533025017882) (lf 3359067) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 7583965257) (lf 11275395112) (lf 7583965257) (lf 7583965257))) (node (node (lf 12282175639) (lf 62129856929871) (lf 688200) (lf 12282175639)) (node (lf 15906218149) (lf 141303956250817) (lf 15906218149) (lf 15906218149)) (node (lf 1564735) (lf 3252619) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 16912539772) (lf 6241869853) (lf 6241869853)))) (node (node (node (lf 10872733828) (lf 1603340847750594628) (lf 136349643374616) (lf 10872733828)) (node (lf 4228112411) (lf 1666398940256026674) (lf 17046683738) (lf 4228112411)) (node (lf 450611) (lf 3293455) (lf 450611) (lf 450611)) (node (lf 55531042054213) (lf 3506559) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1286277) (lf 136905372803241) (lf 12080185396) (lf 1286277)) (node (lf 11476983971) (lf 1040507) (lf 11476983971) (lf 11476983971)) (node (lf 106115288719513) (lf 3391803) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906480331) (lf 15301640197) (lf 15906480331) (lf 15906480331))) (node (node (lf 1812111379) (lf 68726792478797) (lf 136351656640566) (lf 1812111379)) (node (lf 1400875) (lf 141304358887615) (lf 1400875) (lf 1400875)) (node (lf 8389140541) (lf 3514795) (lf 8389140541) (lf 8389140541)) (node (lf 1826967) (lf 688135) (lf 1826967) (lf 1826967))) (node (node (lf 828750302635278472) (lf 69826438324303) (lf 16107044936) (lf 828750302635278472)) (node (lf 7449468967) (lf 3195139) (lf 7449468967) (lf 7449468967)) (node (lf 69823350956087) (lf 3449251) (lf 69823350956087) (lf 69823350956087)) (node (lf 68725718556749) (lf 688145) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 1122437) (lf 129757943210148) (lf 100066832859176) (lf 1122437)) (node (lf 14966595743) (lf 25233924214) (lf 138553766936676) (lf 14966595743)) (node (lf 1387137825643986964) (lf 3277083) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1663051) (lf 10201636888) (lf 1663051) (lf 1663051))) (node (node (lf 1679533) (lf 109412288176133265261609034) (lf 128654940913716) (lf 1679533)) (node (lf 55528357437477) (lf 1711436586065690716) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288703129) (lf 3408193) (lf 106115288703129) (lf 106115288703129)) (node (lf 5436465227) (lf 16107217008) (lf 5436465227) (lf 5436465227))) (node (node (lf 46732801155093) (lf 68727060930605) (lf 12885590080) (lf 46732801155093)) (node (lf 10994736874783114616866) (lf 140203706269886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 35738221977645) (lf 3285391) (lf 35738221977645) (lf 35738221977645)) (node (lf 991305) (lf 15301640199) (lf 991305) (lf 991305))) (node (node (lf 6107127827) (lf 17114718415) (lf 737364) (lf 6107127827)) (node (lf 12819226795) (lf 3416479) (lf 12819226795) (lf 12819226795)) (node (lf 8523341871) (lf 3375485) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 15704342545) (lf 8523604059) (lf 8523604059)))) (node (node (node (lf 188423) (lf 15973810342) (lf 11275026472) (lf 188423)) (node (lf 4362346525) (lf 16712007864) (lf 138554169589866) (lf 4362346525)) (node (lf 101167217803412) (lf 3522861) (lf 101167217803412) (lf 101167217803412)) (node (lf 58829979607107) (lf 12214902838) (lf 58829979607107) (lf 58829979607107))) (node (node (lf 1433735) (lf 129758144315562) (lf 139650057355316) (lf 1433735)) (node (lf 1368103) (lf 140754468831452) (lf 1368103) (lf 1368103)) (node (lf 136902151184537) (lf 3547567) (lf 136902151184537) (lf 136902151184537)) (node (lf 13893198023) (lf 16912523388) (lf 13893198023) (lf 13893198023))) (node (node (lf 98966516703364) (lf 139104396091621) (lf 131954281152576) (lf 98966516703364)) (node (lf 7315234853) (lf 141304358969537) (lf 7315234853) (lf 7315234853)) (node (lf 68723570810909) (lf 3482023) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696389844770185242) (lf 16107233392) (lf 12765696389844770185242) (lf 12765696389844770185242))) (node (node (lf 2214830101) (lf 1657386792662171696) (lf 16643981396) (lf 2214830101)) (node (lf 16040583343) (lf 3178765) (lf 16040583343) (lf 16040583343)) (node (lf 140200551833775) (lf 3473789) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587295) (lf 98966247473176) (lf 17114587295) (lf 17114587295))))) (node (node (node (node (lf 9518817198302440767492) (lf 6778806307) (lf 10201284632) (lf 9518817198302440767492)) (node (lf 2214846491) (lf 1007735) (lf 16107044954) (lf 2214846491)) (node (lf 132504104607917) (lf 3211535) (lf 132504104607917) (lf 132504104607917)) (node (lf 1441187618913386528) (lf 3408255) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 756683911430455428) (lf 16712016041) (lf 139649252048936) (lf 756683911430455428)) (node (lf 6644129827) (lf 1024123) (lf 139654620758136) (lf 6644129827)) (node (lf 104465954168982) (lf 3424567) (lf 104465954168982) (lf 104465954168982)) (node (lf 100344827939109294114947140) (lf 1089620) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 1187977) (lf 68726792478821) (lf 125356540198966) (lf 1187977)) (node (lf 6715398561535624495238) (lf 14093884496544902529118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11585104750432842235930) (lf 3391835) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 114912791199888) (lf 12080701492) (lf 114912791199888) (lf 114912791199888))) (node (node (lf 12282224791) (lf 62129856929839) (lf 737352) (lf 12282224791)) (node (lf 15906349229) (lf 1157564759124345024) (lf 15906349229) (lf 15906349229)) (node (lf 4362592311) (lf 3375481) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 11274616849) (lf 8389369941) (lf 8389369941)))) (node (node (node (lf 172037) (lf 1603340847750594596) (lf 138548666662936) (lf 172037)) (node (lf 6375596059) (lf 8523817079) (lf 128658162139236) (lf 6375596059)) (node (lf 1482805) (lf 3277077) (lf 1482805) (lf 1482805)) (node (lf 55531042086981) (lf 3539327) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1679493) (lf 59930565173323) (lf 12080283700) (lf 1679493)) (node (lf 1351717) (lf 1007723) (lf 1351717) (lf 1351717)) (node (lf 136902151184567) (lf 3522875) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738501) (lf 15704342533) (lf 14832738501) (lf 14832738501))) (node (node (lf 1812127763) (lf 68727060930661) (lf 138550679928886) (lf 1812127763)) (node (lf 7181017131) (lf 140754603065566) (lf 7181017131) (lf 7181017131)) (node (lf 4094074925) (lf 3391845) (lf 4094074925) (lf 4094074925)) (node (lf 696393) (lf 1106004) (lf 696393) (lf 696393))) (node (node (lf 828750302635262088) (lf 16175194347) (lf 16643981384) (lf 828750302635262088)) (node (lf 7449600047) (lf 3219847) (lf 7449600047) (lf 7449600047)) (node (lf 4228309039) (lf 3539321) (lf 4228309039) (lf 4228309039)) (node (lf 68725718556701) (lf 1187924) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 1220741) (lf 127558718357668) (lf 105564391079976) (lf 1220741)) (node (lf 1318945) (lf 17181909224) (lf 139653278580836) (lf 1318945)) (node (lf 11363464594523139899412) (lf 3211553) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 58829040083011) (lf 11274616837) (lf 58829040083011) (lf 58829040083011))) (node (node (lf 918828892453732484) (lf 130857723322570) (lf 131953475846196) (lf 918828892453732484)) (node (lf 55528894308389) (lf 1711436586065690684) (lf 55528894308389) (lf 55528894308389)) (node (lf 136902151184565) (lf 3440961) (lf 136902151184565) (lf 136902151184565)) (node (lf 7449731147) (lf 16643981317) (lf 7449731147) (lf 7449731147))) (node (node (lf 46732801187861) (lf 139104127639781) (lf 12885639232) (lf 46732801187861)) (node (lf 95669055742114) (lf 141304359002361) (lf 95669055742114) (lf 95669055742114)) (node (lf 35738221977629) (lf 3375473) (lf 35738221977629) (lf 35738221977629)) (node (lf 598041) (lf 15704342535) (lf 598041) (lf 598041))) (node (node (lf 10404368998033204142098) (lf 17114718383) (lf 15301640276) (lf 10404368998033204142098)) (node (lf 16040452267) (lf 3449251) (lf 16040452267) (lf 16040452267)) (node (lf 8523341855) (lf 3391869) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 16107044881) (lf 8523604047) (lf 8523604047)))) (node (node (node (lf 1122439) (lf 15973531814) (lf 125355600674856) (lf 1122439)) (node (lf 4362346521) (lf 140754200363192) (lf 139653681234026) (lf 4362346521)) (node (lf 103366241058964) (lf 3375413) (lf 103366241058964) (lf 103366241058964)) (node (lf 12175328513094859710530) (lf 12885991488) (lf 12175328513094859710530) (lf 12175328513094859710530))) (node (node (lf 1695879) (lf 130857655943338) (lf 105565330604086) (lf 1695879)) (node (lf 30239321546787) (lf 140754468831420) (lf 30239321546787) (lf 30239321546787)) (node (lf 136901614182553) (lf 3342667) (lf 136901614182553) (lf 136901614182553)) (node (lf 14966972619) (lf 17046741118) (lf 14966972619) (lf 14966972619))) (node (node (lf 1237015) (lf 8855504637150434525356) (lf 136352327729216) (lf 1237015)) (node (lf 90673421238059478307651620) (lf 141304358904001) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 139101174472861) (lf 3359091) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810525) (lf 16643981319) (lf 1810525) (lf 1810525))) (node (node (lf 4093911069) (lf 1657386792661942320) (lf 16912449620) (lf 4093911069)) (node (lf 26941189365801) (lf 3195149) (lf 26941189365801) (lf 26941189365801)) (node (lf 1581121) (lf 3506557) (lf 1581121) (lf 1581121)) (node (lf 778321) (lf 100065759117336) (lf 778321) (lf 778321))))) (node (node (node (node (lf 1335429) (lf 7181459523) (lf 125354526933016) (lf 1335429)) (node (lf 4228128799) (lf 974947) (lf 16643981402) (lf 4228128799)) (node (lf 3691421747) (lf 3244303) (lf 3691421747) (lf 3691421747)) (node (lf 6644392003) (lf 3441023) (lf 6644392003) (lf 6644392003))) (node (node (lf 368669) (lf 136905372803301) (lf 100067638165556) (lf 368669)) (node (lf 11208532131) (lf 8523833451) (lf 139654889193596) (lf 11208532131)) (node (lf 101167352037526) (lf 3522871) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027432139) (lf 737285) (lf 14027432139) (lf 14027432139))) (node (node (lf 1319057) (lf 59930565189709) (lf 128655075131446) (lf 1319057)) (node (lf 26940786663461) (lf 14093884496544902529086) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548349) (lf 3318163) (lf 1548349) (lf 1548349)) (node (lf 1531274456545656852) (lf 589831) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 720660063086346376) (lf 69826572574799) (lf 15301640264) (lf 720660063086346376)) (node (lf 7449485359) (lf 3162371) (lf 7449485359) (lf 7449485359)) (node (lf 8523358271) (lf 3408249) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 589841) (lf 8389369933) (lf 8389369933)))) (node (node (node (lf 303109) (lf 1603340847750348836) (lf 139648178307096) (lf 303109)) (node (lf 10805829783) (lf 8121147447) (lf 131956697071716) (lf 10805829783)) (node (lf 1387141674136125476) (lf 3211543) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 13691822212) (lf 1106053) (lf 13691822212) (lf 13691822212))) (node (node (lf 1417373) (lf 61030076801067) (lf 12080332852) (lf 1417373)) (node (lf 29139809902627) (lf 1007707) (lf 29139809902627) (lf 29139809902627)) (node (lf 136901614297257) (lf 3350935) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480325) (lf 15704563818) (lf 15906480325) (lf 15906480325))) (node (node (lf 46732801122323) (lf 62129722662989) (lf 139650191573046) (lf 46732801122323)) (node (lf 7181033515) (lf 140754603065534) (lf 7181033515) (lf 7181033515)) (node (lf 4094074909) (lf 3424613) (lf 4094074909) (lf 4094074909)) (node (lf 991317) (lf 737287) (lf 991317) (lf 991317))) (node (node (lf 6107144219) (lf 140203907735787) (lf 16912449608) (lf 6107144219)) (node (lf 11879702695) (lf 3227907) (lf 11879702695) (lf 11879702695)) (node (lf 4228309023) (lf 3187075) (lf 4228309023) (lf 4228309023)) (node (lf 14832730268) (lf 737297) (lf 14832730268) (lf 14832730268)))) (node (node (node (lf 1351813) (lf 129757741613220) (lf 11274879016) (lf 1351813)) (node (lf 4362346527) (lf 140754200363192) (lf 131957099724906) (lf 4362346527)) (node (lf 103366442524836) (lf 3195179) (lf 103366442524836) (lf 103366442524836)) (node (lf 58829979623499) (lf 11275378728) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 9961593105864873607174) (lf 130857723322538) (lf 136351522422836) (lf 9961593105864873607174)) (node (lf 6641602578041397330052) (lf 1711436586065559612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 136901614280857) (lf 3473729) (lf 136901614280857) (lf 136901614280857)) (node (lf 7449862223) (lf 16644087928) (lf 7449862223) (lf 7449862223))) (node (node (lf 83418980732527781374738436) (lf 139104127639757) (lf 125357211287616) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 141304359002305) (lf 7315234859) (lf 7315234859)) (node (lf 68723839311925) (lf 3408241) (lf 68723839311925) (lf 68723839311925)) (node (lf 991257) (lf 15704580202) (lf 991257) (lf 991257))) (node (node (lf 1946378261) (lf 1974385) (lf 15704342612) (lf 1946378261)) (node (lf 12819226791) (lf 3547567) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117039) (lf 3416479) (lf 140200686117039) (lf 140200686117039)) (node (lf 8523603999) (lf 16643981329) (lf 8523603999) (lf 8523603999)))) (node (node (node (lf 1237127) (lf 16175145189) (lf 128654135607336) (lf 1237127)) (node (lf 87045020344130017658339344) (lf 8523849851) (lf 138554572243056) (lf 87045020344130017658339344)) (node (lf 11437260579116744491030) (lf 3391797) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 13826097355) (lf 589829) (lf 13826097355) (lf 13826097355))) (node (node (lf 927837191354318982) (lf 1941613) (lf 12214403126) (lf 927837191354318982)) (node (lf 100616656707747) (lf 140754468700348) (lf 100616656707747) (lf 100616656707747)) (node (lf 4228358171) (lf 3457357) (lf 4228358171) (lf 4228358171)) (node (lf 7583965263) (lf 10201653272) (lf 7583965263) (lf 7583965263))) (node (node (lf 10256524826167014998022) (lf 1957999) (lf 138551351017536) (lf 10256524826167014998022)) (node (lf 11611234469) (lf 141304224751857) (lf 11611234469) (lf 11611234469)) (node (lf 139100905971869) (lf 3391859) (lf 139100905971869) (lf 139100905971869)) (node (lf 6241869909) (lf 16644104312) (lf 6241869909) (lf 6241869909))) (node (node (lf 6241394717) (lf 1657386792527724592) (lf 17046683732) (lf 6241394717)) (node (lf 62126769446959) (lf 3260685) (lf 62126769446959) (lf 62126769446959)) (node (lf 1441187619047702576) (lf 3539325) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585318752055590944) (lf 105563317338136) (lf 1585318752055590944) (lf 1585318752055590944))))) (node (node (node (node (lf 1335431) (lf 7181459491) (lf 128653061865496) (lf 1335431)) (node (lf 6375612447) (lf 811059) (lf 16912449626) (lf 6375612447)) (node (lf 434227) (lf 3260687) (lf 434227) (lf 434227)) (node (lf 42336097181763) (lf 3473791) (lf 42336097181763) (lf 42336097181763))) (node (node (lf 9887797121271134814212) (lf 136904835899561) (lf 105565196386356) (lf 9887797121271134814212)) (node (lf 11476967587) (lf 8523833435) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297269) (lf 3359035) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738507) (lf 1089626) (lf 14832738507) (lf 14832738507))) (node (node (lf 1712273) (lf 59930565189677) (lf 131953610063926) (lf 1712273)) (node (lf 101716168335525) (lf 14093884496544902398014) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362575925) (lf 3490145) (lf 4362575925) (lf 4362575925)) (node (lf 1827015) (lf 1105992) (lf 1827015) (lf 1827015))) (node (node (lf 828746454143238280) (lf 69826572574767) (lf 15704342600) (lf 828746454143238280)) (node (lf 7449468971) (lf 3187075) (lf 7449468971) (lf 7449468971)) (node (lf 35738356211743) (lf 3424633) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369885) (lf 1187912) (lf 8389369885) (lf 8389369885)))) (node (node (node (lf 565253) (lf 129757943210180) (lf 98967321215016) (lf 565253)) (node (lf 12819112095) (lf 8523800631) (lf 136354743648356) (lf 12819112095)) (node (lf 1387141674136125460) (lf 3195163) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1695943) (lf 1187973) (lf 1695943) (lf 1695943))) (node (node (lf 1679517) (lf 61030076604459) (lf 125356405981236) (lf 1679517)) (node (lf 29140078370853) (lf 2072701) (lf 29140078370853) (lf 29140078370853)) (node (lf 136901614297241) (lf 3375425) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906611405) (lf 16107044869) (lf 15906611405) (lf 15906611405))) (node (node (lf 29139004497941) (lf 62129722662957) (lf 12885491776) (lf 29139004497941)) (node (lf 7181000739) (lf 140754602934462) (lf 7181000739) (lf 7181000739)) (node (lf 8389107765) (lf 3457387) (lf 8389107765) (lf 8389107765)) (node (lf 696345) (lf 1106010) (lf 696345) (lf 696345))) (node (node (lf 6107160603) (lf 17114718443) (lf 17046683720) (lf 6107160603)) (node (lf 11745452199) (lf 3326211) (lf 11745452199) (lf 11745452199)) (node (lf 8523341879) (lf 3219847) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 15301640209) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1613957) (lf 15973810374) (lf 11274977320) (lf 1613957)) (node (lf 35736342732825) (lf 17181909176) (lf 136355146301546) (lf 35736342732825)) (node (lf 103366442524820) (lf 3309867) (lf 103366442524820) (lf 103366442524820)) (node (lf 58829979639883) (lf 12080685108) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1302663) (lf 1071986469458493610) (lf 138550545711156) (lf 1302663)) (node (lf 8412490009117514285188) (lf 14020088513050138345532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 136902151184553) (lf 3522881) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027448523) (lf 16912449541) (lf 14027448523) (lf 14027448523))) (node (node (lf 99516339658901) (lf 139104127639725) (lf 128655746220096) (lf 99516339658901)) (node (lf 7315267629) (lf 141304358969585) (lf 7315267629) (lf 7315267629)) (node (lf 68723839311901) (lf 3457393) (lf 68723839311901) (lf 68723839311901)) (node (lf 12765696389844770185290) (lf 16107044871) (lf 12765696389844770185290) (lf 12765696389844770185290))) (node (node (lf 4093878299) (lf 1657386792662171728) (lf 16107044948) (lf 4093878299)) (node (lf 16040452263) (lf 3383707) (lf 16040452263) (lf 16040452263)) (node (lf 140200686117023) (lf 3441021) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 92369177608216) (lf 17114587343) (lf 17114587343)))) (node (node (node (lf 1368199) (lf 16712016101) (lf 136350717116456) (lf 1368199)) (node (lf 864779649745649808) (lf 8389615723) (lf 139654083887216) (lf 864779649745649808)) (node (lf 11437512784544503578662) (lf 3424565) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5436448843) (lf 1089608) (lf 5436448843) (lf 5436448843))) (node (node (lf 270353) (lf 62129722712165) (lf 12214501430) (lf 270353)) (node (lf 11745419427) (lf 2089087) (lf 11745419427) (lf 11745419427)) (node (lf 11585104751533025017898) (lf 3424597) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7583965261) (lf 11274616839) (lf 7583965261) (lf 7583965261))) (node (node (lf 10671562903) (lf 69826572574827) (lf 139650862661696) (lf 10671562903)) (node (lf 12684992683) (lf 141304224751809) (lf 12684992683) (lf 12684992683)) (node (lf 864795044384964764) (lf 3424627) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8389369947) (lf 16912449543) (lf 8389369947) (lf 8389369947))) (node (node (lf 10805813397) (lf 9445818464107210014928) (lf 15301640282) (lf 10805813397)) (node (lf 62126769446957) (lf 3293453) (lf 62126769446957) (lf 62126769446957)) (node (lf 1441187619047702560) (lf 3359103) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181475939) (lf 10201137176) (lf 7181475939) (lf 7181475939))))))
set_option maxRecDepth 524288 in
private def p2169517 : Prog := (q (q (ReplayFast.packedGroup 6 0x20406f80f303da034c0d580a7042902760c2838306320e2c0658207032a065c11582e905ca0be4255814b015e03ec06d4003830a0bdc0ff820305d2000c189833b013a07f40cf81b103350c3618681f108e2129c1c2830106be0d82253c4b908fd0d8622981cf07aa100a186c30d06c1112614984a7052d0d861b08293052e11240e784a7894e04e410f8404894f087c22a4449843e11ca1b0c38b05ea0e141918301020e05940a3833702fa141c062811f05260a5c10f8360861b0bdc05983850602041c0888297061a014421d813903960ffa21dc1cb089d0c3622881390802074c2304019882e00640e6841e8033106420b81dd0032104c14b8139039e0fda00cc1f1077e0e4c0838165028e0b1c1c2838307160c8c144830906320bd40a0813f03ae0cdc038806f014606141fb82e9061a0a5c00c812f0242104221ac1d30815091605981ff05220d941b1834b063a130c10582450a0d09661ea81d30809084e0e88462841f10d40e8842881c3084c10780e1016908460a580af0219040e21f845108ee096414082190422040c06080b487c311d427b8476834f094c11982b90576069c134c08103d9091e080817c848b0b1c1618269048a091c0a683dd82e605c417d429584420a521ecc297025604bc1fe43d582720a5a1e7c2a9055a12220adc2b9057a056c0194329872a0ca41c142f782ca0bdc1afc14706bd00be154802e837f058c0a4817c837b06fc0de82fa877b0ef420643cb888a090c22143c783a210521e1c1df091102fe05f821a878311241ca84a2877b0e541fd43b983be12021d8c16502de10ea017c2c7072a00ba1d3c49b0486124a1c6c38d092a090c2464395851e13721c7c40d0087074c237401b8086006a1c6c2410496122a1c0c1df06550dd615184a90562092c217436f829e0a8c125836909ae0aca010c021003e086a1b4c0b309590d86221812f08090d7e08380b302190d760b1817c86b7026c0c14009876200221acc3a306b10d461dc8350868b0ed41a24343875a0d0a1a0c39f06810cf61cb833c86730e4419c432d872a0cb2195c3a7065500f61c7803c8037004400d403d871a00f2003c007007900261ec800886b30f2c004435187c200221a2c3dd00110d0e1ea800886830f1c004433d8786002219cc3bd00110cb61e0800886570f3c00440398072002201bc037001100860108008803f007c004403b8076002200ec01d0011000e1968002806b0d1401a42ed86a20bb2013c351004d070e1b081c2862b0dbc18a428986d20a22194c37506b90c661ba834286130dd419442ef87020bba183c3810681036e19c80da85fb0ce419541a386b2068a144c35f05110bbe1ad828883470cf40d140db8632036a01ac30900690bb61838034804f0bf4013400385de000a0e1c2ed0005032e15580ca831b092c253405d851e13f200cc01900b9027601f809c80ab002c02a40c3855212c2011c29d095d006e00d8022808f011c0e140598026016204fc01f0185005e00b818c808b011404f40b7802a02da05ac01501690d3e0c7821a863f0d641a7430186d20c7a0acc301006903ae0f38159056903a607580e9023d013e0278159021d0bfe013834505fd145612082b28a27077c23842e985d2000a288c2a103be0ac213cc2790566143e264835484b712c4162802f82ca10ea016c02f005a096a286c02f0062057a285c2d7052506b60d6801704250d761ae82888a130b5c26844d3803e134a1b6c1f9059d0c061b683008a0f041c086450585a60b2a281c29d056109f6080827c867f0da419f44a78562129c105434d86d20d321b9c09b02020602178c2f106e50c9619c8324866b0d5c19a4501843e08621abc35906ad13d60b282c4869308fc27a4305860a00d21a3c349068d132e14f8241056112a615184a886ff0a8c265435386fe0e041a944ff85ba134227bc2a509ed0f9e1f581cb07cd13f60b484df023e0e14191c36906450a2e145829089f7059416344f9820209e227bc25f058513d60ff820a898b05942624337813605fa17ac2f5066d129e253834c89e7049c08a44f1838209da277c10109db070413e44eb818a05f2174c36f05d10bee17d803489d302540b3818089cf051c0bf42f985f2009a254c14f05690b9e0a782b285cb0b9c172432182aa0ad2104c20909520d32065c0cb019e07640eb806d00e206640ca8320824b0a9c26f40bd817a0492272c0c10249138e09a829689c304d414a44b589860dc2136c26d0969137e1478169058d13760b782c689b7049c14c44d9856a135e253831e89ab07dc13882ca89a703d401e42f185e20cc40bf44d184420a4a267c127052d1336198831d86ea0c7217bc2f706350d9e099829686970dd41a542f385e60d9a0dac2c7036a0b12187c36f061d0bde17b837f058d132e0a482b489930dd41b944c7843e0a62262c1f1058d130e1c0837e8983077c15a44bf82560a5225ec13f064f0bdc19344bb82560a5a25cc21f052512de09982e1052912b6083814f0219069e0d384ac835b084c10881ad031912d616b82ca895b06a415c4303895a000a17dc30305d7009c17582fa89670b9c02682e585ca000a190c003004e0b941b682f884af0d8c12ac381064100ce12b8255006512c6147816f058912be0aa82b2895b00d4174836f060512ae181803489530ac4253c2f306ed) (ReplayFast.packedGroup 6 0x47a081c2a909e903ae14e832081cf0a441a240e3839a0d12035c0290026004403540df8402080c17240d1839e0e8a051c13b052d02760fc81f702ea00f2039c013002201ca046c10106b901ae0358067011a011204bc10106590246048804480f30554059807881130d2c1aa408182ae025c0c14079869a0c041058287021901d616c83d4803b001c00e406f84d60862028c2fd06f9013e071815e809702cc1a4404189660be201ac18b049a0202012c04b0002000e23e81cb08dd00060cf807501d6000c00082a9015e053c02081f503e6013c0f184a906e2130c16283cd07da041c1b88327027e039c01a82ed062e0c44012404f8552066a020c2a9058e0e0c01fc4c900aa12a2013c4d7095100060b281b105c200040f8805508e20fb41e684a906ee0c041b8832706f20c7c083814f008207c415484ad021e01bc06980ad009a028a000c16f004e040c028837b068e00fc154837109860b0c083814f06ee0c040208307064e05c40b98369095a043c03780ad00a600040ef8089009d014e1e481cb078900fe1f481e3007d00060a781070602043c00081e700a601e423b8461038207f2000c2a90586041c0a78301008205c40b98001009a072c0688185013a037c17440d184ca11a2000c17102e60aa423b8265000101460a782a909520acc0f184770496013e2638472804f05bc0a78107004e0ddc1808369021e014421f84730256131a013c2a9020e013c0b8814f09520acc0f281e303be0e841f483c908ee090412883dd05fe099418b82c3070a0e0c1808309095a009c068411384420a62020c00b001a044a01fc041007e07f20a1c041037903460a180ad01a101d603a819f882e032e0e5841480eb03ac0018075011711ec0e5846c80eb0aa408382df05ba032c0d88165028e04040be833306620cbc18083090986043c283806f02820b1c16281b500ea02b404581f104ce097c1e683ed013a12aa065c2a9020e11dc24183d7075e0fcc22c819f03e207740b2814707060bdc1848319091a04fc06581d7019212540c88253047106c621d84508357070413d41a7843e06b20d2c1cf08a106860a38246833f0aa424184c508b1066e05784708297052c23c414d83c205320cac147066d064e09082570521053603681d8827b068417540db820e036a075c14d08f201260e884608007000c1518049087210b40ef820f01d604f41c140eb885a07c4075418582e605c4255413d89920a4c268821f06ea10ca075c395032a0b1a06ac1650143052419b40498006012421183c309520ddc179830106d2124c14884b9094501560f185128093000c1518055083202bc0b7816500910226026828903ae0284044405580060a8c083814f00aa02bc1d283cd07da11c40f184a906e20c9c261813f058a0b1c0da80e703ea0352057c1df03e212a425a82c680ab05bc0b28055015e11c421f845103be12a41bb830106d204f423940af820e053c0f184a906ee0c04087836900a205942244055815e11c423c81df00aa12a2057c17102e6041c0a781e3095207341bb8371090a0ecc1ed83f506020c1c26181f10a0e043c16181d7051202b402680898366061418140278112009a02ac37705e60a2a027c0eb09ae013a024c41108260f1c25d841e80030bb4024830b00020152051c17102e6041c0a781f305820c1425581c305d602740c98249040a08c2023c1a5008d01ce030806680930bb4255830b013a01540248289045a050a013c10700de043c0138049062201ca012c10706ee0dc41808289064e050409f80a3045a034401280af00e6013408940d5820e053c17681590622066c25482b303d207ac17c806f01aa12f418d419b820e0ddc1b88301064e050408380d3021e013403941978862097c21940b9817214020cac165084a12ec2134161839e102a06dc14701b5056e22f8163089905360e6814b839611aa09ec21f097d04a6246825f0915048e22b825f08b1040e09c812b07f503ee1ea839081d3072c23240df840a0a2206dc051066e133408740d3820e0534029810e813b0c3c18a80d102860124039408181660832001c003009710ac00cc1cb0851000e001847d00320734251401988fa108c00c84b9092500660e7840d05260a5c0978139089a117c0b1835f028e0c74198817d0202088424f4003879e0064001804b03e2084a037c1070421012e0e6801908e211ec148836506c60c7418c84c3058e0e54161816500de012c239406f84ba069c23a83e109ee0874081404b82ca11441e483e907420e8c1f580b30a0e091409e847502b6076c0ec4003879e012c23d8487094207c400182c7072a059422584bb08b9000e0f881dd076e0f7c083838507060e241c5828906320d1c17a81cf03ae0764036807100de000c2488293089208940b2814702fa040424e404b879e020404e81f108e2121425381f107da0f341d281f303ea041c0e78403052e04bc09c844104b6114c1d8835f028e0c6c12a832705de048407481410402080c255804b05d102761e782c702ca058404e84790782116c0e7840900c204a4091409d879e0b1c0b2809d052e073c1ec83bd027200ba04ec2c702ca0e5422884bb087d02061c4834707060c641c28107061a11e41d983db07ea12140ee81f10512073c0ec81d700da01c403781910006123c04e8497034e094c15d82b90472)) (q (ReplayFast.packedGroup 6 0x49c15782bf01a90336066813e81cb13fc06ac221012605841c78221012612dc06a81a507f903560718221012603541fd8403051e07c407240d581c603520c5c3cb089505561d384a4828f11fc2438243090103ae0a482b680cb0934032405980c20162071c055090e077423d40d3835e07b2062c1550202062c0be401382aa05a4075801306fa0c0419182f5021a031407140d181a21092026c14701a601320cac47b087e11dc20b8149012e004415b419388a210ac0ca8400812b01ec04a40e182c61112044c08909d9013e15e82b9005a013a046c44f087a023420a40b589da10a2018c497091e090c2504017835a038405a8031002d0626287827c81e700f422140ef81de03cc10c410f821e11da0afc46904be119a087c25f08e9042e121843081ff03fc23081cf07fd03fe0e581d3080103e623381d3080d02f603080bc81e30aa40848328814f08a40c44069800e0d02026c2f905ca013408740518546057a015c10b00a10056137802b09aa0b2c0fc80a704360054078823b00d206a407f40a185460282028c10700a1019e03380f882ef0a7c0bb40d586fe004406a418982760a6a0c2c473085611dc1b784168237046c158401f814a007a0afc14909f2143c15b40dd82be0ac415a824b02921162060c2a3018101ce06e8072814305240504049839a01220adc3b102b501e603c837682c3058423d4181888a05a422b417f893a097c252417782aa14520bac4550486115a072c0e506fd03f607e843282e710fc0b1845080a30a8c0b58051095105b623e800108550146028813e82d7053c0a4842682bf0dfc22a415785c6133a0a6c2df07a905060cb843881f3124c23e849b08de129424f81ff0079030608380c080ff0e342488499047e1272033c14100cd01a607c80f10469019e0a684a480b3019c034807f00b1053614e82a50931050614e829f093504f60b5816d0955049613782d0812b02540c0412181ea027a06bc011034103060a780d100a20502050c10104f101f6060800704e20d3a011c14901420cc4264811c800b09c413980048027055414e833306ee0e140bb817f00460c8406b801300fa04f208fc17d099a043208ec2a30981001e1f38006808b07fc022405b8022016a010c3e7004208d208dc50f04ed046608c84a50542122208cc29d054e121a004c13705c2002207fc1b9033903f61208430808f06dc0234095812a050a072c4b501c900161f3800481f708f4119838c81cf0154158400182160002057c2a3015d000615f800081cb0aa427d40e3851e047a06dc2ad0299034615182e6816f0aa41ca401587ce001c00a40a787ce134a04ec2df0525026e16c8366812f05240464093826a0a62048c227011f04ec14c4087851e0092042c13b02e101ce05380b6807b06240f1803c80d70b4c1494065849e0be202fc1f10249007607e801c80b70a8c0a482b2808b090c105403d84960822009c2c5036a004c07284aa8077003c006820c803b03fc17d4005800a007201cc005007100de00280368067001401d401f800a007a010c005006500560028020801308a414d4005800a03ec07180fb0012073c1c8812f0029009e01384ac805709bc166401580e60022009c085010e0b1a008c4c9066100260048397002600541cc8011051a0ed4002803c80230e64084809d07360e640b18009072e02741cd8013000a00540088323064a0ccc1b5829100550046002801106660bcc0738009072e004c0028015007b046409a80d1067100ae1da8119023604d40a28337067100461cc812100b600241cb809d0736004c0088005002a046c0a2817f0126019404d8338805304040d54009813a036c1c8800900be0e6c1cc80130022019404981750012036c1c8805f0022004c032808f00520274048802b07760b3c1d180050656077419884c909520d4416980e28057027406d83910012017c002801100260194195809307320e6c15381f1030a137a004c00506b2001400480e3013a036c1c8806b07760e64147810b02760002004c0db0722027401480450012004c00881c900c9002608e8029005600240a28157076a0b4c0f682bc80130e6408e803d013a00a4022817301b60e441cc8105013a004c00880090242016c032400987360014191833302fa057c1cd80050a1201ac004813b012d00f614683b5007a141208ec09d00520114002835102e6027406d8391073204140098011000a01ac032805b023a0d141468192823b02741cd815501b60e441cc8105000a04ec1d1832d03c604741908283053e04841a1832304da0ccc1238008823b04141bb837d06020c8c17a810d09d604720c5c33109920c820c2c38b05ea05d2062c0c502ef05540be417582c6139a06dc1730746027406d839a82e702741cd8163073104c6059818c813b0274002815e81f700141ac409d800a02740e78358813b001404e835105be03ea04ec09d07760aa41cc816f051e0014098833d015e0caa0b8c223053104c60098005002a05c408c83450262075419c409d82ea0274002817302be0b64166417582e60b2c00282d902bd05ce1cc8005007a05cc1a2828d02ee07e416782d505b60d44004829106ca13241378005075a0e04265417382ee0b641b64171802600540b8403d84e609c401e41718266046203dc18100f605f20afc34502af07441cf411f82d2) (q (ReplayFast.packedGroup 6 0x9fc0768047013e02a411b401d800607c4157811900b2007416381cb02de10f200ec3830992034c0e5801c807700ec02a8003039610f402f844e80ab078c1c184c9055e046415a816b01320372029c0a901a9014612e8216808b0a6402284b8809b013420780a1084d013601f83550097045c27884148083118c0e58470807b03f402040198032019201cc05301bd004e00c8053085211b41ce8415089e004c21e4037801a0ac2015c23b03760352014c43f02c202da011c241009d0076034846480330f940e583e8802f005c0148019003704e414c40198052005c01b829305b20e3a00bc029053203fc0148089027604d400b80190525005e12e813b026a00f4014808902a6006c22e84130482005c02a401b84ba04ec09a803d0052022400e846d086e108400d8491002f005c10c401d807a0224120813502760184130815302d6012c01c839307c60efc20c84150822103c0ef81c102ee00ac060802300b60de41b8822f019e020c038806d003a0c9c05e8187034500e61208101007205f419a80b48097058c20880d1009a10f201ec089006e00a40a9849b08ae03e4030813b026a1074218806b09320ee407080c48023025c0088062806f022415f8029006e00f414c8293008b04e41714037806e00f615f803d018d00de01b82bf005207c4025812304ca099c12f825d02a60a64042812f026a10742228141008a041409480b900b9012e014809c808b02cc08083f107560f4c0bd80f7088a06041c3838b023e0d5c17a815100f500f60e9815e806f120c12f8480805300dc08780370112097c0144037806e09740018505000e071c05f8032805b0b4c0164037806e119c0e58474806f00dc01e846d02fe01d421a403d806e088c01e804b082a01d4022404b806e00f416c821f009607fc12c8464809700dc01e821f00a211a4231846500d20ddc1a6804b013610a2028c037007a087c0a981d30112014403380750809019e0ef818d016601d404d83f880a301d4201403d807a097c044403d843e019a01bc21f00fe088c01b84950932122c233841d0902014422b4037843e01fc1118153011200dc01e805580aa01e403b803103be11fc00d842c80f3114c0ef845c80ab015422a845d084e07fc09840558202015403bc49108da006c21b4055806204b42654037843e088c1318153006e00f62108415083607fc01e8416808b074c1fb403780fe054c04580550362040401b807703a60f14231839d08ca01a41bb837906fa0d341ab82f5008a09f41b9835b010202ac0588145028613cc0b3815c80ef101420183ff00a301a4026c1c1031100de08080e706ee0de41b8837d069a0d5c18382f5006e13b42318465008a02c408084ed078a09f40fd806103b20574274807702850106213840f00a210da01cc0d702ed00c62328415089e01e4214402385e20ad2003c1f7000d003615780410062054c01c818b071a00340aa802305c205d40a381df00be0e0c2648321008603aa011c2af071a01042688030801b0e3415780410062088416b8147001a03ac27080cd071a0abc0208031044200e40c5800d01d612dc011817480730abc01c8031008307440784039871a04f4075800d871a0884006817500820e32006c2af00fa046c0a78107071a054c0a381df023a032c1bb8371001a036405980ad06020c1c24583d107de0924053810b009a06640eb850b0071029e110838c80fb0abc0a380f100fa074c066407d871a0abc03080a703160b5c03e8154827b049c089410b88ea090c23940f188ce090c23240eb821610ba066c4070486101204ac0170a0101e603c84ae80f70404274807b012a0564032827c817b04240e182e9060a04f4066404d820e013205dc28f01e101f614780ba80c70a8c0754005817a018c0e4807d000a0b4203ec03302f201f20aec41109de10f2096c50f09d9045e27884f9089d043608684508047058c011410d88f60a8c0ca40f388f611c4200802308a103a60ae8116819713640864061825e018405ec4e50065022606984768053072c233401f825a05c200dc101047e0224025401981fe053413a801b05a60064001821f035a007c280825d0052072c043843c805311dc228846108e2105c21f802906a6017a00cc003003210fc147816c803310ec00c80028077072c231401981a6006401ac1cb0879006607480cb0032072c1e2839d07ca118c01d82a700690166142828f087a111c079844a803703fc019812f00b202f400d4059825e0162009c105051e004a08fc10502d2047a081c0ab035902ee0b780ae809f0a8405d402d809e00b415d850d020505860f8847082a70aac156848081ef111422b805f090103b607b80ed050102d608080b482371074121841a8223087c0494103857209a415d40e5882e00a41a9810281ab08d411d81a90339034e0e58468800f07e400340c7881a097c203403b83e211ba01cc49303e211fa01bc03b075100ce01b80330072001a052c0a5013d02ee0e081df023501a61258510800f001c1ac81cb00d10106170829280030a3c0004035820202cc147816909be041402e8385023e02ec1a68301051205440a9803502220804020402d805a034a04cc113024e039202dc05b037d01de04c80770305005e10f81a7014a031c00b404381aa0584284804282c3035408981350442142c20640d58226) (ReplayFast.packedGroup 5 0x92052c00280010266044c07f8005029a03fc044808b0016001c239824b000a002403a800300c2039c25a8028801703fc0888001800a00040a680fe80030064000808b01c6001c215800b0036009a000c50909fe022c003800505c210ac0018295000a04ac000400b8116001c0c24001801a04dc0004009855a0102002c011000a0064044800f0082002c10f84c700d60254045826f002e0022007c013001a0014007400b80320104005801505a6022c003801708a1002e0208011000a00b4005401b843e040a00cc08501fd005e009800d02c60ab40088005000e077c23b842b018a105a008c509000a0044012800309fe022c0038005051e00342158451007e05940308331032500460018011051e007c0064011800613fc0458007000a10ac2288165015e0102005c017011601fc003804f08c1001600284ff0016097400b8011044603fc10f813509c60184169800d02b6000c02083cf051e07c4017838306120064010805701d100660068109019201cc09f81450229004612e84ff002e014410c818f00a600ca005c00b043e024c07f400b800a13fc044800501fe138c042806105a60034001828f01860e141c18387067e0c641ab804b008200440ee800a802311440728460801707c415481cb03b202ec00580db08ca01c401c8018800b006c002801102ae006e00d8223043e004404580070082077c04484730496043200dc4db0126006a004c459002e002200dc08b000e05cc07940118086022a007c0870005003601a843e8017003c00581c4800f001c07f4009889e008c22b40078012001c2848088800f09d401880130012010415081e3003a0b64003821f0446006c21d826f024a00dc0f78371060e00d40eb81cb0322105407d8010800f0024018800d04de049400380ef005500360478009003a0b6413a801700820a840f18093007606b4006403b84ea005c15780ab004e00f2018c03b011e00ec004801d05920864004801d05ae004c164803b008a005c04482d900820a8407a80a5034e024c006c00d009e00c2022c21704320484054818f01a900ee004801d05ae022416c80130082087c111843b006e0df417a81490396023201bc2a103c6037200dc223043e005c01b850f043e006a00ec0090a12002403a80a30012022400a84e30972003400b804c803700340254005824e0012004c0090027018407f400980120abc10f8013008a03fa009c0090006078c1578225039603fc048801b0126004a004c003008207c401d82af0232078c00e800906e2130c05b803480130b841108503006e08f4004826b00de))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2169517 : (runProg 5 (evenMask 217) (s2169517,get4 s2169517 0) p2169517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h44 h48 h52 h58 h64 h100 h105 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2169517 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2496 57),(R Z4021 u106 106),(R u1 Z15 1)⟩,⟨(R u70 Z679 70),Z2907,(R Z4135 u109 109),(R u70 Z679 70)⟩,⟨Z1181,Z3382,Z1181,Z1181⟩,⟨(R (R Z1612 u28 28) u64 64),Z3881,(R (R Z1612 u28 28) u64 64),(R (R Z1612 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u115 Z2678 115),Z4046,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z802 1),(R u57 Z3111 57),Z4165,(R u1 Z802 1)⟩,⟨(R Z1345 u28 28),Z3572,(R Z1345 u28 28),(R Z1345 u28 28)⟩,⟨(R u6 Z1925 6),(R Z3917 u106 106),(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2755,(R Z4068 u109 109),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u115 Z939 115),Z3231,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨(R u29 Z1451 29),Z3733,(R u29 Z1451 29),(R u29 Z1451 29)⟩,⟨(R u48 Z2028 48),Z3946,(R u48 Z2028 48),(R u48 Z2028 48)⟩⟩,⟨⟨(R u107 Z510 107),Z2809,(R (R Z4102 u100 100) u106 106),(R u107 Z510 107)⟩,⟨(R u70 Z1102 70),Z3308,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1534,Z3854,Z1534,Z1534⟩,⟨(R u48 Z2333 48),Z3976,(R u48 Z2333 48),(R u48 Z2333 48)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z2562 u52 52) u58 58),Z4029,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R u7 Z700 7),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z4139 u109 109),(R u7 Z700 7)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z3388,(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1707,Z3885,Z1707,Z1707⟩⟩,⟨⟨(R u70 Z274 70),Z2691,(R Z4051 u100 100),(R u70 Z274 70)⟩,⟨(R u65 Z830 65),(R u57 (R u29 Z3118 29) 57),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1407,Z3591,Z1407,Z1407⟩,⟨(R u70 Z1941 70),Z3925,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩,⟨⟨(R u1 Z373 1),Z2761,Z4074,(R u1 Z373 1)⟩,⟨Z1004,Z3246,Z1004,Z1004⟩,⟨(R u29 Z1485 29),Z3763,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u107 (R u105 Z2209 105) 107),(R Z3957 u106 106),(R u107 (R u105 Z2209 105) 107),(R u107 (R u105 Z2209 105) 107)⟩⟩,⟨⟨(R Z578 u108 108),Z2820,(R Z4109 u100 100),(R Z578 u108 108)⟩,⟨(R u7 Z1129 7),Z3319,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1541,Z3861,Z1541,Z1541⟩,⟨Z2346,(R Z3993 u106 106),Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2589 u113 113) u122 122),Z4033,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z721 71),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z4151,(R u71 Z721 71)⟩,⟨(R (R Z1293 u28 28) u58 58),Z3446,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,⟨Z1852,Z3904,Z1852,Z1852⟩⟩,⟨⟨(R u70 Z279 70),Z2721,Z4058,(R u70 Z279 70)⟩,⟨Z858,(R (R Z3179 u58 58) u64 64),Z858,Z858⟩,⟨Z1413,Z3615,Z1413,Z1413⟩,⟨(R u7 Z1962 7),Z3932,(R u7 Z1962 7),(R u7 Z1962 7)⟩⟩,⟨⟨Z437,Z2768,(R Z4091 u106 106),Z437⟩,⟨(R Z1027 u5 5),(R (R Z3263 u123 123) u125 125),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1492,Z3823,Z1492,Z1492⟩,⟨(R u48 (R u44 Z2240 44) 48),Z3965,(R u48 (R u44 Z2240 44) 48),(R u48 (R u44 Z2240 44) 48)⟩⟩,⟨⟨(R u29 Z599 29),(R u115 Z2849 115),(R (R Z4114 u106 106) u109 109),(R u29 Z599 29)⟩,⟨(R u71 Z1150 71),Z3331,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u29 Z1549 29),Z3873,(R u29 Z1549 29),(R u29 Z1549 29)⟩,⟨(R u48 Z2385 48),Z4005,(R u48 Z2385 48),(R u48 Z2385 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R Z4039 u109 109),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u48 Z755 48),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4160,(R u48 Z755 48)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3534,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1869,Z3910,Z1869,Z1869⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z2751 u113 113) u125 125),Z4062,(R u71 Z309 71)⟩,⟨Z898,(R (R Z3205 u122 122) u125 125),Z898,Z898⟩,⟨Z1420,Z3620,Z1420,Z1420⟩,⟨(R u71 Z1997 71),Z3936,(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z2790,Z4098,(R (R Z472 u73 73) u106 106)⟩,⟨(R u6 Z1076 6),Z3297,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1500,Z3830,Z1500,Z1500⟩,⟨(R Z2299 u41 41),Z3972,(R Z2299 u41 41),(R Z2299 u41 41)⟩⟩,⟨⟨(R u6 Z644 6),(R (R Z2881 u52 52) u64 64),(R Z4120 u106 106),(R u6 Z644 6)⟩,⟨(R u71 Z1156 71),Z3372,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1578,Z3877,Z1578,Z1578⟩,⟨(R u107 Z2427 107),Z4016,(R u107 Z2427 107),(R u107 Z2427 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2497 57),(R Z4023 u109 109),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z688 7),(R u57 Z2919 57),(R Z4136 u109 109),(R u7 Z688 7)⟩,⟨Z1204,Z3384,Z1204,Z1204⟩,⟨(R (R Z1613 u28 28) u64 64),Z3882,(R (R Z1613 u28 28) u64 64),(R (R Z1613 u28 28) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),(R u115 Z2682 115),Z4047,(R Z190 u100 100)⟩,⟨(R u1 Z811 1),(R u57 (R u29 Z3112 29) 57),Z4166,(R u1 Z811 1)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3575,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1926,(R Z3918 u106 106),Z1926,Z1926⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2758,Z4070,(R u71 (R u70 Z342 70) 71)⟩,⟨Z945,(R Z3232 u64 64),Z945,Z945⟩,⟨(R u29 Z1453 29),Z3735,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R (R Z2059 u100 100) u112 112),Z3948,(R (R Z2059 u100 100) u112 112),(R (R Z2059 u100 100) u112 112)⟩⟩,⟨⟨(R u107 Z519 107),Z2810,(R (R Z4104 u100 100) u109 109),(R u107 Z519 107)⟩,⟨(R u70 Z1103 70),(R Z3314 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u29 Z1535 29),Z3858,(R u29 Z1535 29),(R u29 Z1535 29)⟩,⟨(R u48 Z2341 48),Z3981,(R u48 Z2341 48),(R u48 Z2341 48)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2563 u52 52) u58 58),Z4030,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z701 7),(R u57 Z3000 57),Z4148,(R u7 Z701 7)⟩,⟨Z1269,Z3417,Z1269,Z1269⟩,⟨Z1710,Z3886,Z1710,Z1710⟩⟩,⟨⟨(R u70 Z276 70),Z2706,(R Z4052 u106 106),(R u70 Z276 70)⟩,⟨Z845,(R u57 (R u29 Z3123 29) 57),Z845,Z845⟩,⟨Z1408,Z3596,Z1408,Z1408⟩,⟨(R u70 Z1949 70),Z3929,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩,⟨⟨(R u1 Z379 1),Z2764,Z4075,(R u1 Z379 1)⟩,⟨(R u29 Z1013 29),(R (R Z3258 u123 123) u125 125),(R u29 Z1013 29),(R u29 Z1013 29)⟩,⟨(R u29 Z1486 29),Z3776,(R u29 Z1486 29),(R u29 Z1486 29)⟩,⟨(R u48 (R u44 Z2234 44) 48),(R Z3958 u106 106),(R u48 (R u44 Z2234 44) 48),(R u48 (R u44 Z2234 44) 48)⟩⟩,⟨⟨(R Z579 u108 108),(R u115 Z2833 115),(R Z4110 u100 100),(R Z579 u108 108)⟩,⟨(R u7 Z1130 7),Z3320,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u29 Z1545 29),Z3864,(R u29 Z1545 29),(R u29 Z1545 29)⟩,⟨Z2348,(R Z3994 u106 106),Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2591 u113 113) u122 122),Z4035,(R u70 (R u65 Z66 65) 70)⟩,⟨Z739,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4152,Z739⟩,⟨(R Z1294 u58 58),Z3470,(R Z1294 u58 58),(R Z1294 u58 58)⟩,⟨Z1858,Z3905,Z1858,Z1858⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2747 u113 113) u125 125),Z4059,(R u70 (R Z280 u69 69) 70)⟩,⟨Z860,(R (R Z3180 u58 58) u64 64),Z860,Z860⟩,⟨Z1414,Z3616,Z1414,Z1414⟩,⟨(R u7 Z1974 7),Z3933,(R u7 Z1974 7),(R u7 Z1974 7)⟩⟩,⟨⟨Z440,Z2784,(R Z4093 u109 109),Z440⟩,⟨(R (R Z1051 u69 69) u93 93),Z3291,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1493,Z3826,Z1493,Z1493⟩,⟨(R u48 (R u44 Z2241 44) 48),Z3969,(R u48 (R u44 Z2241 44) 48),(R u48 (R u44 Z2241 44) 48)⟩⟩,⟨⟨(R Z602 u5 5),(R u115 Z2850 115),(R Z4116 u106 106),(R Z602 u5 5)⟩,⟨(R u71 Z1152 71),Z3333,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u29 Z1550 29),Z3874,(R u29 Z1550 29),(R u29 Z1550 29)⟩,⟨(R u48 Z2390 48),Z4007,(R u48 Z2390 48),(R u48 Z2390 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4041,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u48 Z758 48),(R (R Z3103 u108 108) u123 123),Z4161,(R u48 Z758 48)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3563,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨(R Z1875 u5 5),Z3914,(R Z1875 u5 5),(R Z1875 u5 5)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z2752 u113 113) u125 125),Z4064,(R u71 Z310 71)⟩,⟨Z900,(R (R Z3206 u122 122) u125 125),Z900,Z900⟩,⟨Z1421,Z3670,Z1421,Z1421⟩,⟨(R u71 Z1999 71),Z3938,(R u71 Z1999 71),(R u71 Z1999 71)⟩⟩,⟨⟨Z474,Z2802,Z4099,Z474⟩,⟨Z1079,Z3299,Z1079,Z1079⟩,⟨Z1523,Z3833,Z1523,Z1523⟩,⟨Z2329,Z3973,Z2329,Z2329⟩⟩,⟨⟨(R u6 Z647 6),(R (R Z2884 u52 52) u64 64),(R Z4121 u106 106),(R u6 Z647 6)⟩,⟨Z1164,Z3373,Z1164,Z1164⟩,⟨Z1587,Z3878,Z1587,Z1587⟩,⟨(R u48 (R u44 Z2440 44) 48),Z4017,(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2505 57),Z4025,(R u65 Z22 65)⟩,⟨(R u7 Z694 7),(R u57 Z2920 57),(R Z4137 u109 109),(R u7 Z694 7)⟩,⟨(R u57 Z1220 57),Z3385,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u1 Z1659 1),Z3883,(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨(R u6 Z261 6),Z2684,Z4048,(R u6 Z261 6)⟩,⟨(R u65 Z821 65),(R u57 Z3116 57),Z4167,(R u65 Z821 65)⟩,⟨(R (R Z1372 u89 89) u123 123),Z3579,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u70 Z1935 70),(R Z3921 u109 109),(R u70 Z1935 70),(R u70 Z1935 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2759,Z4072,(R u71 (R u70 Z343 70) 71)⟩,⟨Z952,(R Z3233 u64 64),Z952,Z952⟩,⟨Z1481,Z3756,Z1481,Z1481⟩,⟨(R (R Z2142 u41 41) u58 58),(R Z3955 u100 100),(R (R Z2142 u41 41) u58 58),(R (R Z2142 u41 41) u58 58)⟩⟩,⟨⟨(R Z575 u108 108),Z2814,(R Z4106 u100 100),(R Z575 u108 108)⟩,⟨(R u7 Z1120 7),Z3317,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u29 Z1538 29),Z3859,(R u29 Z1538 29),(R u29 Z1538 29)⟩,⟨(R u48 Z2343 48),(R Z3991 u100 100),(R u48 Z2343 48),(R u48 Z2343 48)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2567 u52 52) u58 58),Z4031,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z717 71),(R u57 Z3003 57),Z4149,(R u71 Z717 71)⟩,⟨(R (R Z1291 u28 28) u58 58),Z3424,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,⟨(R (R (R Z1741 u97 97) u100 100) u106 106),Z3898,(R (R (R Z1741 u97 97) u100 100) u106 106),(R (R (R Z1741 u97 97) u100 100) u106 106)⟩⟩,⟨⟨(R u70 Z277 70),Z2713,(R Z4054 u109 109),(R u70 Z277 70)⟩,⟨Z847,(R u57 (R u29 Z3124 29) 57),Z847,Z847⟩,⟨Z1410,Z3613,Z1410,Z1410⟩,⟨(R u70 Z1950 70),Z3930,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩,⟨⟨Z431,Z2765,Z4076,Z431⟩,⟨(R u29 Z1019 29),(R (R Z3259 u123 123) u125 125),(R u29 Z1019 29),(R u29 Z1019 29)⟩,⟨(R u29 Z1487 29),Z3778,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u48 (R u44 Z2235 44) 48),(R Z3961 u109 109),(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩⟩,⟨⟨(R u29 Z590 29),Z2834,(R Z4111 u100 100),(R u29 Z590 29)⟩,⟨(R u71 Z1142 71),Z3321,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u29 Z1546 29),Z3866,(R u29 Z1546 29),(R u29 Z1546 29)⟩,⟨(R (R (R Z2377 u106 106) u109 109) u112 112),(R Z3997 u109 109),(R (R (R Z2377 u106 106) u109 109) u112 112),(R (R (R Z2377 u106 106) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2592 u113 113) u122 122),(R Z4036 u100 100),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u48 Z749 48),(R (R Z3100 u122 122) u123 123),Z4158,(R u48 Z749 48)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3519,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1860,Z3906,Z1860,Z1860⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2748 u113 113) u125 125),Z4060,(R u7 (R Z298 u5 5) 7)⟩,⟨Z892,(R (R Z3181 u58 58) u64 64),Z892,Z892⟩,⟨Z1417,Z3617,Z1417,Z1417⟩,⟨(R u7 Z1978 7),Z3934,(R u7 Z1978 7),(R u7 Z1978 7)⟩⟩,⟨⟨Z443,Z2787,Z4095,Z443⟩,⟨(R u6 Z1067 6),Z3294,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1494,Z3827,Z1494,Z1494⟩,⟨(R u48 (R u44 Z2242 44) 48),Z3970,(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩⟩,⟨⟨(R u6 Z638 6),Z2859,(R Z4118 u106 106),(R u6 Z638 6)⟩,⟨(R u71 Z1153 71),Z3339,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1569,Z3875,Z1569,Z1569⟩,⟨(R u48 Z2392 48),Z4009,(R u48 Z2392 48),(R u48 Z2392 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u115 Z2674 115),Z4043,(R u71 (R u65 Z125 65) 71)⟩,⟨Z760,(R u57 Z3106 57),Z4163,Z760⟩,⟨(R Z1343 u28 28),Z3564,(R Z1343 u28 28),(R Z1343 u28 28)⟩,⟨(R (R (R Z1900 u69 69) u97 97) u109 109),(R Z3915 u100 100),(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z1900 u69 69) u97 97) u109 109)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2753,(R Z4065 u100 100),(R u71 (R Z314 u69 69) 71)⟩,⟨Z926,(R (R Z3207 u122 122) u125 125),Z926,Z926⟩,⟨(R u29 Z1431 29),Z3675,(R u29 Z1431 29),(R u29 Z1431 29)⟩,⟨(R u48 Z2019 48),Z3944,(R u48 Z2019 48),(R u48 Z2019 48)⟩⟩,⟨⟨(R Z496 u43 43),Z2806,Z4100,(R Z496 u43 43)⟩,⟨(R u70 Z1089 70),Z3301,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1526,Z3835,Z1526,Z1526⟩,⟨(R u48 Z2330 48),Z3974,(R u48 Z2330 48),(R u48 Z2330 48)⟩⟩,⟨⟨(R u6 Z648 6),(R (R Z2885 u52 52) u64 64),(R Z4122 u106 106),(R u6 Z648 6)⟩,⟨Z1172,Z3376,Z1172,Z1172⟩,⟨(R (R Z1609 u28 28) u64 64),Z3879,(R (R Z1609 u28 28) u64 64),(R (R Z1609 u28 28) u64 64)⟩,⟨(R (R u48 Z2459 48) u64 64),Z4019,(R (R u48 Z2459 48) u64 64),(R (R u48 Z2459 48) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2506 57),Z4027,(R u65 Z26 65)⟩,⟨(R u7 Z695 7),(R u57 Z2927 57),(R Z4138 u109 109),(R u7 Z695 7)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z3386,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1694,Z3884,Z1694,Z1694⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2688,Z4050,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u65 Z824 65),(R u57 Z3117 57),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1405,Z3589,Z1405,Z1405⟩,⟨(R u70 Z1940 70),(R Z3922 u109 109),(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2760,Z4073,(R u71 (R u70 Z345 70) 71)⟩,⟨Z979,(R Z3234 u64 64),Z979,Z979⟩,⟨(R u29 Z1482 29),Z3762,(R u29 Z1482 29),(R u29 Z1482 29)⟩,⟨(R u107 (R u105 Z2207 105) 107),(R Z3956 u100 100),(R u107 (R u105 Z2207 105) 107),(R u107 (R u105 Z2207 105) 107)⟩⟩,⟨⟨(R Z577 u108 108),Z2815,(R Z4108 u100 100),(R Z577 u108 108)⟩,⟨(R u7 Z1126 7),Z3318,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1540,Z3860,Z1540,Z1540⟩,⟨(R u48 Z2345 48),(R Z3992 u100 100),(R u48 Z2345 48),(R u48 Z2345 48)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2588 u113 113) u122 122),Z4032,(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z720 71),(R u57 Z3012 57),Z4150,(R u71 Z720 71)⟩,⟨(R (R Z1292 u28 28) u58 58),Z3443,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,⟨(R u115 (R u107 Z1789 107) 115),Z3902,(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩,⟨⟨(R u70 Z278 70),Z2716,Z4056,(R u70 Z278 70)⟩,⟨Z856,Z3158,Z856,Z856⟩,⟨Z1411,Z3614,Z1411,Z1411⟩,⟨(R u70 Z1951 70),Z3931,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩,⟨⟨Z433,Z2766,(R Z4090 u100 100),Z433⟩,⟨(R u29 Z1022 29),(R (R Z3260 u123 123) u125 125),(R u29 Z1022 29),(R u29 Z1022 29)⟩,⟨(R u29 Z1488 29),Z3806,(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u48 (R u44 Z2236 44) 48),(R Z3962 u109 109),(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩⟩,⟨⟨(R u29 Z596 29),(R u115 Z2843 115),(R Z4112 u100 100),(R u29 Z596 29)⟩,⟨(R u71 Z1148 71),Z3327,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u29 Z1547 29),Z3868,(R u29 Z1547 29),(R u29 Z1547 29)⟩,⟨Z2382,Z4001,Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R Z4037 u106 106),(R u70 (R u65 Z68 65) 70)⟩,⟨Z751,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4159,Z751⟩,⟨(R (R Z1318 u89 89) u122 122),Z3524,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1866,Z3908,Z1866,Z1866⟩⟩,⟨⟨(R u71 Z308 71),(R Z2750 u125 125),Z4061,(R u71 Z308 71)⟩,⟨Z894,(R Z3182 u64 64),Z894,Z894⟩,⟨Z1419,Z3619,Z1419,Z1419⟩,⟨(R u71 Z1988 71),Z3935,(R u71 Z1988 71),(R u71 Z1988 71)⟩⟩,⟨⟨Z459,Z2788,Z4097,Z459⟩,⟨(R u6 Z1073 6),Z3295,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1497,Z3829,Z1497,Z1497⟩,⟨(R Z2297 u41 41),Z3971,(R Z2297 u41 41),(R Z2297 u41 41)⟩⟩,⟨⟨(R u6 Z641 6),(R (R Z2880 u52 52) u64 64),(R Z4119 u106 106),(R u6 Z641 6)⟩,⟨(R u71 Z1155 71),Z3341,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1570,Z3876,Z1570,Z1570⟩,⟨(R u107 Z2425 107),Z4015,(R u107 Z2425 107),(R u107 Z2425 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u115 Z2675 115),Z4045,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z789 u112 112),(R u57 Z3110 57),Z4164,(R Z789 u112 112)⟩,⟨(R Z1344 u28 28),Z3566,(R Z1344 u28 28),(R Z1344 u28 28)⟩,⟨(R u6 Z1909 6),(R Z3916 u100 100),(R u6 Z1909 6),(R u6 Z1909 6)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2754,(R Z4066 u106 106),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u115 Z937 115),Z3211,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨(R u29 Z1450 29),Z3710,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u48 Z2025 48),Z3945,(R u48 Z2025 48),(R u48 Z2025 48)⟩⟩,⟨⟨(R u107 Z507 107),Z2808,Z4101,(R u107 Z507 107)⟩,⟨(R u70 Z1091 70),Z3303,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R Z1528 u93 93),Z3837,(R Z1528 u93 93),(R Z1528 u93 93)⟩,⟨(R u48 Z2332 48),Z3975,(R u48 Z2332 48),(R u48 Z2332 48)⟩⟩,⟨⟨(R u70 Z670 70),Z2906,(R Z4133 u109 109),(R u70 Z670 70)⟩,⟨Z1178,Z3378,Z1178,Z1178⟩,⟨(R (R Z1610 u28 28) u64 64),Z3880,(R (R Z1610 u28 28) u64 64),(R (R Z1610 u28 28) u64 64)⟩,⟨(R u57 Z2493 57),(R Z4020 u100 100),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2169517 ok2169517)
