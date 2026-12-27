import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (lf 1387141674337476628) (lf 6241787981) (lf 66527500738633)) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (lf 136902151184567) (lf 51132995510293) (lf 25233924200)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 864796144030826654) (lf 68725718605901) (lf 3178765)) (node (lf 127005875314855) (lf 125907840344261) (lf 123710025212065) (lf 3440961))) (node (node (node (lf 1188989885655154697) (lf 3424633) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 828761849185206420) (lf 1695823) (lf 1639378441399468108)) (node (node (lf 954848892909928580) (lf 12885426193) (lf 954848892909928580) (lf 954848892909928580)) (lf 1126004373065261210) (lf 972894631594852500) (lf 138555311210682)) (node (node (lf 2214846491) (lf 12886425664) (lf 2214846491) (lf 2214846491)) (lf 106115691421873) (lf 121510733455565) (lf 3227927)) (node (lf 92919941079177) (lf 127007486173379) (lf 9445746397716005126304) (lf 3490121))) (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 7010591510958326464662) (lf 16040714443) (lf 17248936173)) (node (node (lf 31337759301653) (lf 16912449553) (lf 31337759301653) (lf 31337759301653)) (lf 103916399665309) (lf 123159866671304) (lf 1153060609606779068)) (node (node (lf 12819095703) (lf 138551351017536) (lf 12819095703) (lf 12819095703)) (lf 141300197695665) (lf 9298154428528259072156) (lf 3277089)) (node (lf 15906349229) (lf 12101532530700077023240) (lf 125909316706469) (lf 3424599))) (node (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 66524279136281) (lf 15101206733) (lf 2056439)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808193998979228) (lf 121510733373595) (lf 17249018081)) (node (node (lf 123708011454623) (lf 126458467762266) (lf 123708011454623) (lf 123708011454623)) (lf 8338874188302428700867) (lf 778271) (lf 3359031)) (node (lf 12953460911) (lf 6107537483) (lf 135805726941383) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 103916265447603) (lf 7315628109) (lf 13282128667113555558440)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280873) (lf 12544200348022960848916) (lf 206716307046456)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (lf 35738356260913) (lf 53332555767837) (lf 3293453)) (node (lf 1035927981128999046) (lf 8412634141899923931268) (lf 141302345490641) (lf 3178821))) (node (node (node (lf 237585) (lf 3539321) (lf 237585) (lf 237585)) (lf 34638441930775) (lf 7449747535) (lf 16980484301)) (node (node (lf 30238650343447) (lf 14227767313) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977629) (lf 5570617367) (lf 208915598770236)) (node (node (lf 2080595991) (lf 15033909344) (lf 2080595991) (lf 2080595991)) (lf 106115691389089) (lf 139103053766813) (lf 3424537)) (node (lf 101716705222793) (lf 1035941177349128326) (lf 15369789635) (lf 3178833))) (node (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (lf 9076653869361651826838) (lf 8781650092566125297862) (lf 17248936113)) (node (node (lf 31338296188949) (lf 12214255640) (lf 31338296188949) (lf 31338296188949)) (lf 106115557138605) (lf 1794139) (lf 25636487262)) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 6510338139) (lf 3457321)) (node (lf 16040468655) (lf 119311039013063) (lf 125909249589412) (lf 3359067))) (node (node (node (lf 663569) (lf 16644087928) (lf 663569) (lf 663569)) (lf 31339638497305) (lf 696403) (lf 2056419)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 9224371956933029675162) (lf 1157563659344150720)) (node (node (lf 1008911880453079184) (lf 126458870415456) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 55531042054213) (lf 123160269373598) (lf 3506487)) (node (lf 12953460905) (lf 120410416455883) (lf 1108016365720846534) (lf 3424613)))) (node (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (lf 99517816152213) (lf 15906480331) (lf 909421)) (node (node (lf 1243022086335823893) (lf 11274616849) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1116998273120780456) (lf 119311307530389) (lf 140754200477912)) (node (node (lf 10805813397) (lf 109963377180726) (lf 10805813397) (lf 10805813397)) (lf 35738222010401) (lf 68725718556701) (lf 3244303)) (node (lf 1333096279248805896) (lf 5302198343) (lf 123709890961569) (lf 3162439))) (node (node (node (lf 1286289) (lf 3391869) (lf 1286289) (lf 1286289)) (lf 1396149973103861782) (lf 7449731143) (lf 1135037413527748780)) (node (node (lf 1252030385236410391) (lf 15033171985) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1423172670715232284) (lf 188022797254678) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 16912957564) (lf 6375858207) (lf 6375858207)) (lf 141300197744801) (lf 139103322218701) (lf 3162395)) (node (lf 828755251310133384) (lf 40136939708425) (lf 59930430971973) (lf 3375445))) (node (node (node (lf 1695889) (lf 1089560) (lf 1695889) (lf 1695889)) (lf 31339772813353) (lf 12396576851988690042896) (lf 15906513073)) (node (node (lf 10330428900450345598984) (lf 14227767320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472861) (lf 12765570287955625001034) (lf 210014103650366)) (node (node (lf 35736342732825) (lf 119860995244116) (lf 35736342732825) (lf 35736342732825)) (lf 13624713411) (lf 6510338127) (lf 3211569)) (node (lf 1071961176731410598) (lf 114912455598217) (lf 61029942616135) (lf 3178845))) (node (node (node (lf 1712273) (lf 1105944) (lf 1712273) (lf 1712273)) (lf 66524816023593) (lf 14295916739) (lf 1859763)) (node (node (lf 981886983818403986) (lf 126455112319016) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 1810525) (lf 3449251)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 1459221260487196741) (lf 1585320401457348688) (lf 3277117)) (node (lf 12148170899) (lf 119860593524939) (lf 1108016365720617126) (lf 3359079)))) (node (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (lf 103915996881045) (lf 14832738501) (lf 8389501029)) (node (node (lf 117108525670547) (lf 12214255633) (lf 117108525670547) (lf 117108525670547)) (lf 103916399648923) (lf 119311307415701) (lf 140754200232120)) (node (node (lf 14832345237) (lf 125356540198966) (lf 14832345237) (lf 14832345237)) (lf 11806208975238779502624) (lf 123709890978005) (lf 3178773)) (node (lf 10920940896786848227336) (lf 1468229558850879559) (lf 141302345441441) (lf 3375433))) (node (node (node (lf 1417349) (lf 3506557) (lf 1417349) (lf 1417349)) (lf 105015777091735) (lf 14966989007) (lf 7449927759)) (node (node (lf 100066162565254) (lf 15435874321) (lf 100066162565254) (lf 100066162565254)) (lf 106115557187757) (lf 136904298930389) (lf 141304224653533)) (node (node (lf 14966595743) (lf 123158187999296) (lf 14966595743) (lf 14966595743)) (lf 106115557105825) (lf 9298167940976811344076) (lf 3326235)) (node (lf 12685025453) (lf 44535120437257) (lf 195720049893444) (lf 3490133))) (node (node (node (lf 1433759) (lf 1523845) (lf 1433759) (lf 1433759)) (lf 35737953558553) (lf 14027448521) (lf 1153052362329948336)) (node (node (lf 87421711769747) (lf 15435874328) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697964) (lf 122610379350219) (lf 141304224751809)) (node (node (lf 87045020344130017658339344) (lf 136353669906516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14161600707) (lf 6376087583) (lf 3424565)) (node (lf 106114751783085) (lf 972888033719779464) (lf 1612349146718330950) (lf 3318163))) (node (node (node (lf 14161191059) (lf 1523847) (lf 14161191059) (lf 14161191059)) (lf 106115288719541) (lf 1744981) (lf 16712130743)) (node (node (lf 4093878299) (lf 12483723316) (lf 4093878299) (lf 4093878299)) (lf 105015911309471) (lf 53332555816989) (lf 3383707)) (node (node (lf 1026919682362613892) (lf 138555109113976) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111747289283) (lf 1585320401323032608) (lf 3309887)) (node (lf 837769598330101906) (lf 5167996997) (lf 57731273498665) (lf 3506535))))) (node (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (lf 169328549208084) (lf 7315529805) (lf 66527500738601)) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (lf 136901614297257) (lf 1531274456545771588) (lf 206716307046456)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 860289795624386718) (lf 68725718605853) (lf 3195149)) (node (lf 127005875364007) (lf 125908377215173) (lf 123710025179345) (lf 3506497))) (node (node (node (lf 1188989886728896521) (lf 3449251) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 846776247694688404) (lf 5436465227) (lf 16980484325)) (node (node (lf 954862087049461892) (lf 12886089792) (lf 954862087049461892) (lf 954862087049461892)) (lf 1126003273486450842) (lf 990909030104334484) (lf 2072701)) (node (node (lf 2214846487) (lf 13423296584) (lf 2214846487) (lf 2214846487)) (lf 106115691421857) (lf 139103053766869) (lf 3277079)) (node (lf 101716705222823) (lf 927851487757353094) (lf 9445746397715736690848) (lf 3539273))) (node (node (node (lf 918828892453732484) (lf 3441023) (lf 918828892453732484) (lf 918828892453732484)) (lf 9076653869361651925158) (lf 14966972615) (lf 16040960209)) (node (node (lf 18143619768329) (lf 16912621692) (lf 18143619768329) (lf 18143619768329)) (lf 139100906021045) (lf 136354476007636) (lf 1139548160517701820)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 7121298999747529801888) (lf 9298167940976408625308) (lf 3375401)) (node (lf 1062952877965025444) (lf 12101532530700077006856) (lf 130307497435301) (lf 3473751))) (node (node (node (lf 139273) (lf 15033475168) (lf 139273) (lf 139273)) (lf 35737953542185) (lf 15101206729) (lf 2023651)) (node (node (lf 120409073885339) (lf 12483625000) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 138003542139035) (lf 17249018049)) (node (node (lf 123708011454621) (lf 136354072559706) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 123710025195727) (lf 3408183)) (node (lf 106114751766697) (lf 6107553867) (lf 135805726941351) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (lf 101716973740197) (lf 14027432139) (lf 13282196222757367775272)) (node (node (lf 46731190542357) (lf 16912539772) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184553) (lf 1531274456545656852) (lf 141303956299993)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 35738356260897) (lf 68725987057741) (lf 3326221)) (node (lf 1035927981531652230) (lf 8412670172895966150788) (lf 123710025113761) (lf 3195205))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (lf 170428463513655) (lf 6375989323) (lf 16980484269)) (node (node (lf 2080579607) (lf 14228267092) (lf 2080579607) (lf 2080579607)) (lf 68723839311925) (lf 6375923735) (lf 208915598639164)) (node (node (lf 4228112411) (lf 15302344804) (lf 4228112411) (lf 4228112411)) (lf 141300197744825) (lf 123709890928845) (lf 3473689)) (node (lf 6789194545579406164104) (lf 1646665) (lf 15504007363) (lf 3211601))) (node (node (node (lf 148439304486928) (lf 1106053) (lf 148439304486928) (lf 148439304486928)) (lf 9076653868811560468630) (lf 1712209) (lf 16040730801)) (node (node (lf 10330320810210796666888) (lf 1523736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 52233044189259) (lf 25636487230)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933327044768) (lf 6510338127) (lf 3506473)) (node (lf 12819226791) (lf 114912455614601) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 1187977) (lf 16912523388) (lf 1187977) (lf 1187977)) (lf 66524279119913) (lf 6107603027) (lf 2056403)) (node (node (lf 120409073868947) (lf 119858042454056) (lf 120409073868947) (lf 120409073868947)) (lf 1432179870104207390) (lf 9224371956933029609626) (lf 3219847)) (node (node (lf 1008911880453062800) (lf 136354475212896) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 55531042086981) (lf 123160269275294) (lf 3522871)) (node (lf 7084346957107568115856) (lf 120410282221763) (lf 1108016365720846502) (lf 3457381)))) (node (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (lf 103916265447589) (lf 14027432133) (lf 893003)) (node (node (lf 1243039678521868309) (lf 11275477032) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1116998273120764072) (lf 121510330785989) (lf 140754200477880)) (node (node (lf 12684894365) (lf 116560447045686) (lf 12684894365) (lf 12684894365)) (lf 35738221944865) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 1333122668064800809) (lf 56630151028807) (lf 141302345474257) (lf 3211591))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (lf 170428463505430) (lf 7449862223) (lf 1957999)) (node (node (lf 100615985488019) (lf 15033573472) (lf 100615985488019) (lf 100615985488019)) (lf 1423205656265465884) (lf 188021991850006) (lf 141304224768237)) (node (node (lf 10805829787) (lf 109964048269376) (lf 10805829787) (lf 10805829787)) (lf 106115557171377) (lf 139103322218653) (lf 3195163)) (node (lf 828759099802173576) (lf 57729796874311) (lf 1603340847951945796) (lf 3391829))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 31339772813337) (lf 12396644407632502292496) (lf 140753462198480)) (node (node (lf 10330428900450345582600) (lf 14630469656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 139100905971885) (lf 12765570287955625000986) (lf 210014103650366)) (node (node (lf 53328528777241) (lf 123159530176596) (lf 53328528777241) (lf 53328528777241)) (lf 14161584323) (lf 6510338079) (lf 3309873)) (node (lf 1450033) (lf 972891882211819716) (lf 1612349146718330950) (lf 3195229))) (node (node (node (lf 10134659219) (lf 11275395112) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 14295916691) (lf 1728691)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 53332555817045) (lf 3482023)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342723) (lf 1585320401457348640) (lf 3309885)) (node (lf 12550856883) (lf 119860593516738) (lf 9076870067985174806694) (lf 3408231)))) (node (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 6936804533563976614036) (lf 15906480325) (lf 7315693645)) (node (node (lf 117110136283283) (lf 12215001142) (lf 117110136283283) (lf 117110136283283)) (lf 855787295844221082) (lf 121510330671253) (lf 16980599003)) (node (node (lf 14832607389) (lf 126456051843126) (lf 14832607389) (lf 14832607389)) (lf 11806208975238511067168) (lf 123709890977997) (lf 3195157)) (node (lf 10920940896786848227336) (lf 113812943986883) (lf 9445746397716005191888) (lf 3408201))) (node (node (node (lf 1679493) (lf 3539325) (lf 1679493) (lf 1679493)) (lf 101717107859607) (lf 16040730831) (lf 16040911055)) (node (node (lf 819742003734659206) (lf 15436226662) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187741) (lf 136903762026697) (lf 139104127525053)) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (lf 141300197728433) (lf 8265136760400524181660) (lf 3522845)) (node (lf 15906250925) (lf 57729259970569) (lf 195720318328900) (lf 3539285))) (node (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 66524816023607) (lf 15101206735) (lf 140753461969072)) (node (node (lf 102815008792731) (lf 16643981336) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697948) (lf 138003676373211) (lf 17249050849)) (node (node (lf 87046201075363972919820304) (lf 138552693194836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 15235342531) (lf 6376087631) (lf 3473717)) (node (lf 11879702701) (lf 972891882211819656) (lf 196819964190790) (lf 3375457))) (node (node (node (lf 10403111059) (lf 12886007872) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 51132995625029) (lf 16577781943)) (node (node (lf 2214830101) (lf 105565196386356) (lf 2214830101) (lf 2214830101)) (lf 864796144299327662) (lf 51133398294605) (lf 3178761)) (node (lf 1026919682631049348) (lf 125907840311491) (lf 123710025212121) (lf 3350935)) (node (lf 1482805) (lf 6241755211) (lf 66527500755017) (lf 3539303))))) (node (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 169328817643540) (lf 6241755205) (lf 57731139051561)) (node (node (lf 7748434236364146507923) (lf 15301927012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288703145) (lf 1531274456545771540) (lf 25233924152)) (node (node (lf 6241624093) (lf 125356405981236) (lf 6241624093) (lf 6241624093)) (lf 1581121) (lf 53332555767885) (lf 3244301)) (node (lf 819750800968704134) (lf 125908377247941) (lf 141302345490649) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (lf 846777897163456660) (lf 5436465223) (lf 15906676941)) (node (node (lf 954862087519248516) (lf 13422362641) (lf 954862087519248516) (lf 954862087519248516)) (lf 1126004372998078618) (lf 990910679573102740) (lf 68726792364093)) (node (node (lf 4228128799) (lf 14228602964) (lf 4228128799) (lf 4228128799)) (lf 141300197744829) (lf 121510733455517) (lf 3375385)) (node (lf 101716168335497) (lf 1035937878814244998) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (lf 9076653869361651925142) (lf 16040714439) (lf 16040960177)) (node (node (lf 31338296188951) (lf 11274616856) (lf 31338296188951) (lf 31338296188951)) (lf 139100906021037) (lf 136354006204616) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 119860189937736) (lf 14966841503) (lf 14966841503)) (lf 9445602264933595545776) (lf 1826911) (lf 3408169)) (node (lf 11879702695) (lf 114912455614661) (lf 129757741859012) (lf 3490135))) (node (node (node (lf 270353) (lf 15301910628) (lf 270353) (lf 270353)) (lf 35737953542169) (lf 8265082710607389065360) (lf 2023635)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 4362592311) (lf 9224371956933029675210) (lf 141303956119745)) (node (node (lf 864779649745649808) (lf 138553095848026) (lf 864779649745649808) (lf 864779649745649808)) (lf 46734412161093) (lf 123710025195679) (lf 3424567)) (node (lf 11879686313) (lf 1486237360290627659) (lf 131407143297191) (lf 3375461)))) (node (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (lf 103915996995749) (lf 13758980293) (lf 13282196222757233557544)) (node (node (lf 46732801155093) (lf 196625) (lf 46732801155093) (lf 46732801155093)) (lf 864792845495992488) (lf 121510599237843) (lf 136905775325369)) (node (node (lf 12684861595) (lf 12483739702) (lf 12684861595) (lf 12684861595)) (lf 35738356228129) (lf 68725987057693) (lf 3162383)) (node (lf 1384489) (lf 8412670172896167501956) (lf 123709890961617) (lf 3227973))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (lf 1396149973103861782) (lf 7449731147) (lf 139104127590605)) (node (node (lf 3691192343) (lf 14630469649) (lf 3691192343) (lf 3691192343)) (lf 68723839311901) (lf 188022797254726) (lf 1711436585126035516)) (node (node (lf 4228112407) (lf 15436562534) (lf 4228112407) (lf 4228112407)) (lf 106115691323553) (lf 139103322218709) (lf 3490073)) (node (lf 828759099802173604) (lf 44535120453701) (lf 126459139875010) (lf 3260753))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 1515577) (lf 53331750412361) (lf 17248919761)) (node (node (lf 10330428900450345598996) (lf 12885426200) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 139101174472885) (lf 51133398278219) (lf 25636356158)) (node (node (lf 53328528793625) (lf 136352864600136) (lf 53328528793625) (lf 53328528793625)) (lf 9445602263833815416992) (lf 794719) (lf 3522857)) (node (lf 16040452263) (lf 119310502125705) (lf 129757741613220) (lf 3440987))) (node (node (node (lf 1319057) (lf 1105937) (lf 1319057) (lf 1319057)) (lf 66524279119897) (lf 745555) (lf 2056371)) (node (node (lf 837756402579759250) (lf 123156577386536) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 9224362949183415074970) (lf 3350935)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (lf 1459212463857270853) (lf 122610177917086) (lf 3211577)) (node (lf 12282405043) (lf 120410416439491) (lf 1071983720075411622) (lf 3506533)))) (node (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (lf 103916265447573) (lf 14832771277) (lf 199018987487306)) (node (node (lf 1243039680132513813) (lf 12080021521) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 105016045559963) (lf 121510599237829) (lf 1153058410315055288)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 11806208975238779568176) (lf 105181121531399715726917660) (lf 3293455)) (node (lf 1333122667527872520) (lf 6912811079) (lf 123709890896033) (lf 3227975))) (node (node (node (lf 1679505) (lf 3441021) (lf 1679505) (lf 1679505)) (lf 101717107957927) (lf 14027448523) (lf 909415)) (node (node (lf 86871553228934) (lf 15301640209) (lf 86871553228934) (lf 86871553228934)) (lf 1423205656064065564) (lf 188022797156374) (lf 139105067180253)) (node (node (lf 10805829783) (lf 116561118134336) (lf 10805829783) (lf 10805829783)) (lf 106115557171361) (lf 139103053717709) (lf 3244315)) (node (lf 828759099802157192) (lf 44535120453641) (lf 195720318353509) (lf 3424597))) (node (node (node (lf 1433735) (lf 12080685108) (lf 1433735) (lf 1433735)) (lf 66524279136309) (lf 114912858317001) (lf 140753462198448)) (node (node (lf 1269787) (lf 15033171992) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 12765570287955624935450) (lf 17249050873)) (node (node (lf 53330676293661) (lf 125358553464916) (lf 53330676293661) (lf 53330676293661)) (lf 15235326147) (lf 6376087631) (lf 3375413)) (node (lf 167129056083984) (lf 7969930299079227113608) (lf 196819964199015) (lf 3277149))) (node (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (lf 66524279021593) (lf 14698569923) (lf 1126035161941164210)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 106115691372703) (lf 53332555817037) (lf 3514795)) (node (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (lf 117111478853827) (lf 12986944728738600452128) (lf 3162431)) (node (lf 12282388627) (lf 1679437) (lf 66527500755045) (lf 3424615)))) (node (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (lf 846777897163571364) (lf 15906611405) (lf 8389501005)) (node (node (lf 117110136348821) (lf 1523729) (lf 117110136348821) (lf 117110136348821)) (lf 1126004373065261234) (lf 990910679573217476) (lf 16980598971)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208974138999439392) (lf 139103322218715) (lf 3227925)) (node (lf 97318121824421) (lf 127007083520195) (lf 8302034753247350751392) (lf 3424585))) (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 105015642841239) (lf 13893198023) (lf 16040911023)) (node (node (lf 18143619768341) (lf 16643981329) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472891) (lf 136904298930377) (lf 1153060609606910172)) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (lf 141300197728417) (lf 9298167940976811344028) (lf 3178785)) (node (lf 12684992677) (lf 12101532530700077023300) (lf 130307497681093) (lf 3359063))) (node (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 31339772715033) (lf 123709085556937) (lf 140753327751344)) (node (node (lf 120407194837147) (lf 16912449560) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 122610379350171) (lf 17249050817)) (node (node (lf 106113677910173) (lf 123159932829786) (lf 106113677910173) (lf 106113677910173)) (lf 14161633475) (lf 6376087583) (lf 3506485)) (node (lf 106114751783081) (lf 972891882211803272) (lf 131407143526599) (lf 3408225))) (node (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (lf 136901614297269) (lf 51132995624981) (lf 136356019617974)) (node (node (lf 4093911069) (lf 109963242962996) (lf 4093911069) (lf 4093911069)) (lf 864796144299327646) (lf 68725718605909) (lf 3211529)) (node (lf 100617059377319) (lf 125908377182403) (lf 123710025212113) (lf 3375425)) (node (lf 1387141674337476628) (lf 7315497035) (lf 66527500754985) (lf 3178857))))) (node (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (lf 1387141674337476628) (lf 7315497029) (lf 66527500509225)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 1531270608053633044) (lf 206716307046456)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356260921) (lf 68725987057749) (lf 3260685)) (node (lf 1035923583082487942) (lf 7822338331541218279556) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (lf 1499191) (lf 6376005711) (lf 15906676909)) (node (node (lf 1237015) (lf 13422960712) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 6376022039) (lf 208915598770268)) (node (node (lf 6375612447) (lf 14631256154) (lf 6375612447) (lf 6375612447)) (lf 106115691389105) (lf 139103053766861) (lf 3408153)) (node (lf 101716705222821) (lf 1035941177416278150) (lf 15504023779) (lf 3195211))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 9076626847213796245654) (lf 16040845519) (lf 17248936145)) (node (node (lf 18143619751945) (lf 12080021528) (lf 18143619751945) (lf 18143619751945)) (lf 139100906021021) (lf 136354476007624) (lf 7449862207)) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9445602264933595545760) (lf 6510338139) (lf 3424553)) (node (lf 12819243183) (lf 119310502125765) (lf 129757741858980) (lf 3539287))) (node (node (node (lf 401425) (lf 15436128358) (lf 401425) (lf 401425)) (lf 66524816023605) (lf 1728595) (lf 2023603)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 4362592287) (lf 8191345281055680184474) (lf 17248821441)) (node (node (lf 1008894837821505680) (lf 125359358771296) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55530505183301) (lf 123160269373646) (lf 3473719)) (node (lf 12953460909) (lf 113813212455107) (lf 135805189808295) (lf 3391845)))) (node (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (lf 103915996995733) (lf 14832738507) (lf 7449976907)) (node (node (lf 46732801187861) (lf 1187864) (lf 46732801187861) (lf 46732801187861)) (lf 1116994424628740264) (lf 119311307530437) (lf 141303956054201)) (node (node (lf 14832345243) (lf 105565330604086) (lf 14832345243) (lf 14832345243)) (lf 35738356162593) (lf 68725718556749) (lf 3211535)) (node (lf 57727649128457) (lf 1630279) (lf 141302345474265) (lf 3342661))) (node (node (node (lf 147339658625040) (lf 3375485) (lf 147339658625040) (lf 147339658625040)) (lf 170428060852246) (lf 6375989319) (lf 139104127590573)) (node (node (lf 3691241495) (lf 14630920282) (lf 3691241495) (lf 3691241495)) (lf 68723570810909) (lf 1540282755110715414) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 16644522104) (lf 6375596055) (lf 6375596055)) (lf 141300197744817) (lf 123709890928797) (lf 3522841)) (node (lf 792726454291169416) (lf 57729259987013) (lf 1876069) (lf 3342673))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 35737953558581) (lf 53331750395977) (lf 17248919729)) (node (node (lf 10330428896601853558792) (lf 13422362648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 139101174472877) (lf 52232909905995) (lf 210014103650366)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 13356277955) (lf 6510338079) (lf 3178801)) (node (lf 16040583343) (lf 119311039013061) (lf 1892455) (lf 3490139))) (node (node (node (lf 1450129) (lf 1187975) (lf 1450129) (lf 1450129)) (lf 35737953443865) (lf 14698586323) (lf 1859795)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405487) (lf 9224371956382669815962) (lf 3416479)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 1459221259950293061) (lf 1843297) (lf 3178813)) (node (lf 12550840499) (lf 113263389532354) (lf 1108012517094375590) (lf 3539301)))) (node (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (lf 101716973625493) (lf 15906513101) (lf 1941613)) (node (node (lf 99516339626131) (lf 12080783412) (lf 99516339626131) (lf 99516339626131)) (lf 138001528627387) (lf 121510599237781) (lf 136905708208312)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 11806208975238779568160) (lf 105181121517887267174711324) (lf 3326223)) (node (lf 1333122668064743432) (lf 6912860231) (lf 123709622460577) (lf 3342663))) (node (node (node (lf 1286277) (lf 3473789) (lf 1286277) (lf 1286277)) (lf 105015777091751) (lf 14027448519) (lf 909391)) (node (node (lf 100065692762246) (lf 15302008932) (lf 100065692762246) (lf 100065692762246)) (lf 106115557187765) (lf 123709622493385) (lf 139105067180221)) (node (node (lf 12819112095) (lf 119859653066816) (lf 12819112095) (lf 12819112095)) (lf 141300197728441) (lf 139103053717661) (lf 3277083)) (node (lf 11879686309) (lf 57729796874309) (lf 1603340847951945796) (lf 3473749))) (node (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 35737953558569) (lf 14027448525) (lf 130857723101360)) (node (node (lf 155033153011739) (lf 15301640216) (lf 155033153011739) (lf 155033153011739)) (lf 7084401006900703232156) (lf 12765570287405265141786) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 13624729795) (lf 778331) (lf 3391797)) (node (lf 167130062790672) (lf 936859236700815496) (lf 196819561537606) (lf 3342685))) (node (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (lf 94300641436780481776779288) (lf 14698569875) (lf 16712130791)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 105015911309487) (lf 68725987057755) (lf 3547567)) (node (node (lf 1026915284316102788) (lf 138553901154406) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125907571876035) (lf 1585320401457250336) (lf 3277119)) (node (lf 12550824083) (lf 5436448843) (lf 57731273498697) (lf 3457383)))) (node (node (node (node (lf 1188972293469110281) (lf 3408249) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 846777897163571348) (lf 8707854109071898132676) (lf 68726792429645)) (node (node (lf 810733704834072708) (lf 1523857) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029082) (lf 990910679573217428) (lf 16846119099)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (lf 106115691421881) (lf 123709890977949) (lf 3277077)) (node (lf 101716168335525) (lf 127007486189767) (lf 9445746397716005191840) (lf 3457353))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 105015642742935) (lf 14966972619) (lf 131407076245678)) (node (node (lf 13745439023113) (lf 16644186232) (lf 13745439023113) (lf 13745439023113)) (lf 103916399665325) (lf 1117015867454554312) (lf 1153060609606910140)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (lf 106115288670369) (lf 9298167940976811278492) (lf 3211553)) (node (lf 15906218149) (lf 12101532526851584983048) (lf 130307497681061) (lf 3408215))) (node (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136297) (lf 14027432137) (lf 3031122)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 9298010295745849426076) (lf 138003542139083) (lf 141304224555201)) (node (node (lf 123705863954589) (lf 125358956118106) (lf 123705863954589) (lf 123705863954589)) (lf 15235375299) (lf 778319) (lf 3522869)) (node (lf 11879702697) (lf 1663051) (lf 131407143526567) (lf 3440993))) (node (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 106115288719529) (lf 46734814781461) (lf 2039929)) (node (node (lf 6241394717) (lf 116560312827956) (lf 6241394717) (lf 6241394717)) (lf 864796144299262110) (lf 51133398294557) (lf 3227913)) (node (lf 127005338443943) (lf 117111747322053) (lf 141302345490653) (lf 3408193)) (node (lf 169328817668149) (lf 5436448837) (lf 57731273269289) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a5cdc1b30302226a5ccc1b5049a1a125cbc88f172b11a45c9c08d09092e4630083690b652e3e1558200971b09b43424b8b8dce228a5c4c2e305392e1e51685b2970b12b42438b83871e2e061b183d696ff20743424b7d8d0e2dee40f8b798dde2dde3f385b496eb0e542564b738c3216d25b8c68116df20745b6c6f9101f203c32f4b6b849a0a9c1a688a296d31a040468b6596ca209a5b3c6170cb92cb60378b2c96cb28bc2424b63906a1bc4410868496c31a9c5afc8310dde2d7640f868096b70aac3554b59933a1a1a5abc08d04012d561eb88a696a70da45a8c5b31456120a5a7c08d04d2080a3d2c82b0f490b6e1a8840d07150b6616d803d05b12d3623784e894ab1b745a58a390c5229525a5c6c10d7e14dc55d4abd88c22af25a4c27f168f06040d94a3985a228e25a2c417082617125a1c27f04852cfe59f8b418a6218b435e4b3f94b61af435f853314712cf620e80430a6618c259dc0dd09cd2ce620c8386966f10641c54b358c7a196a596c033006a01c4318865c859f0b3c316862f16592cce008801310ba17fc302886710ca2cc62d385c8965f0b3c3158629165b26b40218b2b85a21b02167c6bd0d7e0b3c4d64b2984d22c9e00e80d2964b2c944a5860511e12c962fb85f911cd2c8e09a8141069126b629489ac8d5f110421a865a899f1abc41786f91006203c30a84cf0cbd2c86166821e963f0e7c2f44b1d83c20c0a4f2c63d13c9267e08a841d133d2c6e0f4834496330ddc2e44b1784ce1a124e8c9d10d012c560ef865a962707340d94b118cba2c3e0e48652961b078c0da4b0b90862c2653d8680960f20343cf4b058c2e1712581c5470ae52c06512881e95ff1bd44134afd837a010a4d8c6f913612bee3538af9943e20ba57bc6f90fe2175a57ac54d15e70b943664af18a9a2ac4577ca0709592bb641187c093b327640cb4aeb936e12b2574c83f0f792b9e4fb87e48eef012c175871310161dda572c1710b8d2b8e1ca85d295c3026c07580849533109c54c4adf850a28fa56ec1ef056e087256dc28503d20d0a376c04b0dda1c5a56cc7f1107e1e6256bc46d0a8e134a56ac7bb0ebe07f2569c7b310661f72568c6390d912b3e13e8696959b03ac1524acb8c4a010a564c2cd0d812b1e41481970e9b1bdc3a6474790461d1a562ca1f0fc9081e1038ab90d552b0e51689f295830e0c2e24abf8c52197255ec6250cb92aee314899e957326243ac4ab793121ed255ac3950bad29b61768a6c956706042f54ab18a9a1b32557ca8d0e892ab6222865a955715cc554c6c9154f287c3ed4aa595261c9a551c1cb00bd2a8637887de936726cc41e4a9f84fa1a5254eca930efd2a6e2a88577153310a43644a978ede0aca54ac2870d292a4e41987569523287c3654a8f8f362a3641987e68e8726843a14a8b904e2a263f1872c950f27dc3ed4a858c6a176a541c52b15030dfc24e4a7f8ec229f641f877c94f71bc4410473190561cc253cc6cd08661b2a53bc82d0e6529d63428a7394421b32538c4ad08621b22537c2c3053d29b60f9824494d727242eb4a698cd61af2533c38500852996234848694c719e40f6827d048929860cb87498de61d2252fc65f0eaa20fc4074a5d86f2127252dc62f00852966145869294af07a41a44a558a6a1af2529c6ab14a3207c527c8331061293637286909497287c3aa4a49850e1a4a523c9a10ea929162a486cc948707b413c8244943328643a44a4182e2087251fc1e906991d7e37b875e947b0a2c51dc1e9036528e61678042946f28843424a35903e28ce4198757040528c60f6827b048d28be37a87b8945b121c515c7eb101a1eda514c203144f1ee43f1875c944b20cc3d94a2385121a5a510c81d143f20fc41e4a1d93ee207250dc79f143320344124a1783ea002a50ac2810d25284e1c183dc9423209434347a18dea1e82507c4bb0d2128361cb84ad0866174a505c4ad14131b4c503c7c11046210a502c28714071b8c349479590361e52500c27913fd273e4e7875693ff0b341a649fd83da19e413e824693f71b8434849f9859a1afa4fbc83f0fe127d620c804293e70da42dc49f1870a126411182cb0592010a4f7c46b0cbd275e20789d693db20f442186f90de21d543be876504020c5c05e822c93d71e94415878893d317242e3841b0c4e010a4f3c5c90b8e106c1c349db888a276a4f2c63b00bd278e33b867493c3186430a49df8c32264430a882f13bb20fc40149db839e017a4ecc7f1107e1d0a4ebc4110d790a66339829909d127561b1848293a718ac35f49d18fce273e419881e939b23540468902939708ac2ea8767139320343fb49c7810e12124e2c0870405270e07584e893830bc414f49bf904a16cc4dec6f30fd526ee056822c93730da424149b793661ef24dac6ef0f6612124d9c6f90f6126c63de84ac935f11dc23a800a935b149c02149ab83ee002a4d4c70f0dd700bc3758702934f207c377875703fd269611589a3903a268641f8760933f18ac021499d903a1be43f885d493370e3c25649998fe2174a4cbc6ed0f5d26560f782b7053d264e33886671309264615586a8931f1a144b5498d87da0d824c5c70f009526263788834930f203c41f881c930b06042f7498382e217224c0c267121d25fe4be890f04ce23da4bec25504b623ea4bdc00f00ea042c076804d0085) (ReplayFast.packedGroup 6 0xa1c44d888f114631ae05684b118d31f1437a876918cf0b941184c6580a201342b54c63815a055c2588c618f7a317e37c87db0ae531760ab857298b702344474c598dea1f142584c5784ea1a1a62ac07100d60f72629c3dd114d2a7e33c8a9e98a32ba440e46878c0e1a1a5d2cba50f65313e043808d043e225a626c0ad0961312e1ed88a695ff1f1457f868698931ec405686f90f7a12c2623c0ad011a12c43db8200987b30f445984bd0972229c4558469188b203c4f94c4389621b4c05380ad05c6298c44d4c4180e201bc01a80330daa1b243188b9898570a9c0ff4b8588d2120a3f5c06f00d60a0c5a347b795d21d52379cc2b097a22cc2a684bb115611a4038806b18322e143d887b70df21bcc3de87eb095a2e0c2dd4b85897622ac25e88b30a9a2e14038806f182e141c46186d5187f196c61ac6330d9130ce23b80ec970b11a4038806b107a210c37c86f10f621f045c24c2b8856229c61588ab097222cc1dd8467187e17dc30288bb112630642a68c33107a1be43ed87e50b760d8c1db84a309e215c2619cc3505060a2c6194c3f914e30ac45584b9116630f62d7807100de00d4019854d183216d43f286f9107a1b243198c3b8cae196c36a863098732b142da43bb877630645f24c378d1e2fb45f2c5b5101f2db43f243bb985622ac25c88b3111e17dc30288bb1126153460c880f0df21c943f285bb075e0eec25687c10de2210c61a824d05162f940694c358cee01bc03581b30d2606043718c3391362bd44514c318506091a615c46906d2121c3db86f30fd616ec60cc6191832230a215c42b111d306636a8bec97ff1b245ccc6330cad200e15386c28fcf18045de442b810e16bc038806f006a00cc5ff8b99118618c421588bf0fce200c32e4c1185121a4a401cc11116601c403786570dc618cc45181571005305e234848490071534364883d0df21f6c3f285730aee16ec28383b7115612ec45347e7982222cc01a80330b5e18c4038806f0b6a305c3f247a5829a15da215c8c3006a00cc2d78631177a01c403780610c0617d444988bb0cae18cc5cd8685103a207c37c86ef100620f43f3883113c21b242dd8bfd0d4e0fe4265842b020a00bc1f287a50e012e6e037806b049a09845cd4bbd93a216d24c3c65f130e1a0a5cccbff17322ef460c8c3118562f743604b5580e201ac3028b54985700d40188c2a98632e645ff8bbd1832014402680350062213c34d86c1092e0284004807900ea0fbc2b584ee983330644578c2f8d3630b628e86c0983301c40368051009a132460c84970ada168260cc4c9010e304445f85af00e201b40358051009a00d4018884f11560284235800918320e2c453856d0aae168427884850f621be43de8c29895a0e3c1eb4bbd97ba2ffc0438c29115e1b6c4598549177930ae24b853a977b1b5436e88bf114609cc0ab8685103a207c41386f90dde1bd441e87e70e5a1b343648af30b6a033417186351136180c053889f117619ec0f98bbd112530a636d8c290daa22fa614c06f00d630a43f386ef103e301c34288bb04e6098413a88a311362d244494c298cfe2ffc038806b00a2013401a85b50b7617d430083631176229c1eb84c30ad60e7424b849107de13925ffcb990c2e18644618bed0daa1b6c5ee86c3092e130a5f4c3ef09dd2f7634e889e97332ffc30c88c317ce2ffc5f488bf054e021c2d78033109e225c13681fd02f61d5c377881f0d1217d45ee88bb1732228a5ffcbe9117e0a9c0438bff112e09b460dc1fd174a1d5a5ffc2a70432085460d85b50fce1fa437786f1103e20d45ff82cd114609cc3434c1b80de01ac30181b5112530665c8836914592fa6153807100de306460d861717d1309e2d686749837021c60d8c11116530965f38896984721243c2c3170def1bdc3c24c1d93fa226a60dc2a718321b54038806f00a2013c60d883d0df21d5460e86930cee308631f865a983f18d42e94c1d854e021c126821503fa225a60dc07100de304c32d4c19810e16bc038806f006a00cc46186310c3230444598bfd105e305e37c883d182b195c609c6331781304625e84b9114e22ac2348369145a16ea607c157003a09bc0694c0d815a223a4c4c9890fd1302e13e81ed04393026037806b050606d2603c5f50d012e665cc8687049a096c1388c0711352e66037806b0c062e644494c07912601bc0358181035530161718bbb0691300e13c834c980313c4251436786ce16ca5ffc8c317fb18643544bfb97ce088a5fcc9a304592fde0f8800a97eb186c1b585b297e71b543494bf181a22fbe3b0883f0e492fb6038806f16cd2fae038806f17d31b5432e4be78586227a5f2c15711452f8e0f7889e97c31a7414e4bdf8c6617a25eec07100de185c30c865d0dba230a5edc4b30762033a5ecc151011203325ebc155135326a40254bd5815a12ca5e9c6310cad2f46056822e933320fc4cc4bcf8c6a0b943654bcd851206d2532c08d14c92f2e0ab857697931fdc05686f30ece08ba5e3c5f5178b1a1c3f8c81d0df21fc45e1c6350ba92f062a686c8977f18cc2ea4bbd8302092a5ddc2bd113d2ee64d38686976f1c040174bb580e201bc32e4bb38a8a16825d8c9f3114d2ebe4478bad811a080a5d5c6dd06912ea631f8656974f099c5b18b5a974b1bbc5d1c81f0d092e8641a8b9f8de21d641004b9d8aa2)) (q (ReplayFast.packedGroup 6 0xc401a853f0b461b8445f8d4b00e230a445788c319de22dc03584f10c02229c1ed838f0aae11b430c8d3f8d4e34fc41a4d4b89ba01c4614806d006200d429f85a3118633bc45b84f10dc2352c45f4d51906a353e41187e90b69353652886889a971a0c6a4c81f1a8f20cc4188d458c321a9a6a1c01d032d35060cb801d111d34e62fd8d389a4f01ec14d4cef89ba01c4614806d006200d4693853f0b4633bc69ec6e1117d33be6148d27006a00c426e807100da14fc2d186e7114634f44218823104233ba69ec031006a349c6148541115e11b42ab8a13114e1b3436486331a82208c3e088211a79350669388c3115e11b42ab84f10f9a20d4268860f0d4d34fe41187c1095934f634084ad09621a142fd838f045222ec44d8d3b8b4e19ec2f44d399426229a655c2e305ca32aa693cd27195134de0b88896942701c40358a129a6b1a04699cb01090534c667584ac9a5f1b6c2d14beb8c462faa693c6230c6622bc038806f09e2197436e86db114622cc2a486c91a1b20f441f87db1a1a15ca667c01d0335310e2d38982985330a44578031006a13c42368ccf117e12e425e88ab0a82223c4538d27116e0da424187b1107e1ef441e8557194e0eee3198c43112e02341dd4d2d95de1b22693cccf117e00d40188c290972150425e88a7111e22ac457846d0b1e13c42ab8d27112e34944518d29113634ae056825918d23132688cd110f8934a633c827d0d25349e0468c170f6220fc3de883d189a12b444d838f072a19e445d85a7186a17a2692c06f00da0a1c4ff4ccf915e155c66747118e22012a667cc29115e11b42c7806109e2333c342881f104220744198823107e1ecc3e588430f7a134c36486cd095a12c4218812d00961c3c41687331a4a22ac2968ccb1185349660b8d2381ee035a667cc290b1e333c37ac88f04e6098413688a311361bd444b4ccf849a30a42c784f11186333c690cc77114530a64578031006a14ec614853e986f0ecc2b84c29916601c4037888f185222fc25d88a70daa347c32e86b50cee30da68fcca919a7013c028863e986f1b542a3846d00e201bc2788ca70c661a4c32e86230d7622dc61b889b189a1efc3e288330fc61f2c42384d30da603541718cd2986f1fac4498605186d34761ca87f7895a1f0c40687f70ba530a624a84f11166152433f888f098e11b41d58c2910461f7c4218d1c985301c403587c1185134762a4846d00c215cc2b8814d1532012c386882b0f52347440f88330f9613441fb84509a3b15cc0ab88a315620b8c037806d171a225c1668baa9a3718cc32c4d19954e15ca68bcca3045934560ab857315421a22689c2751736224a688c7e30ed208b2687c7e30fc134360ab888e9a171a1445f4d09801203ac5f44d078cce0a72682c21f044605c41484d0386fa1712680c86f109e26ba67fc0ad019933f605384b499f711b462646f18de21d640ff4cf9849a303411646f98df21d841174cf599ea224a67bc0a7096133d65a488ba99e707bc1524cf18bf61a02677cc770d091bbe37788310d4d33b65b186a699d72ba43ed4a878ae62a1c2eb4ce994a61a12673c1f3054933962eb8ce390221fca670c4b119bf1efc408c6ef1022197a26ec4dd00a201342b585190ad9332e038806f1995337664e85d899b70aac6664cd990861d963788765045d335e41d875f03fd33560f7829e99a70a8444f4cd1854e0d0a667c06f00da0d2c1a682e3054e1b34666caf90d55332e32e865b0c2e33263198cc78d4e331657c86c8998701c4035860118a533065318896997f1d340cd4cbd8ae61aac65dca4f0fb92dde377861716ed32e6171822a996f07cc14e4cad810e32b265ac09b044532ce0f7829c996326743404caf861615ca656c363094132ae44f889b03e60a7a654c07100de196c35c8656994f01c403786d50cb532961728af30456328e4218ca190461d9264fc5d5193b210c64dc8230fe932664238a2f090531e65b687b0974b2e942424c4f80de01b4027804d0dea0c0c1a44a0184e61a1237ac06f00da280226ec54509e201440268c790ad615b42bd851d09ba1bd462788c3117e228c63b8685103a207c37c86ef107a20c457986cd16b61aac44d82e3112e0a9c44f81ed053d325e12d8684992b188c2e34c938066213c0ba4c919156223c6488be3112d32462348b970f621be43de8c4d191f226c646c1f3113d322e1178c898f8a1f8c3b44c87801216b2642c7bf10662042641c7b30dde1f742b94c8188d20e541b484ad136e120a63fc07100d601444378035109e0ea41c583d6970712b45c1848298fb21bc42785ab001531ee0f685a70ce931e6028804d09b615b263bc273111d313e62788ab0dea22fc2a284f1111e31dc037806b0d0a09341368275112e224c5cd81b5117605c460388b698ef11a4037806d103a207c37c86ef0f7a1ecc6268c171136023444b827918eb0d2c176889e989f01440268c4e98e709cc0ab86850ae62a8655088208deb014402686f5189f15fc2b546f591561bd4447869508d215142788051009a199c33c889b0ad615b4626851d0f7a230c37c87b1105e305c62782a70d5531b615b83028deb22ac2a284f118ca15fc37a888e95d72bac60b46f598da225c234808d182e1ec43dc86f90dea1ef43ae8c4d11360a0c5a7889298e322dc637c3630b7131b61268469153e) (ReplayFast.packedGroup 6 0xa9c6ffc087040137f63d5882d0f1537ee15e86be8e2f07a438b8de59962244c4688345056e23fc12982a7015a37926fcc38f096937de153829c9beb2f444684df3889637c61c783da9bdf19a46f6c671053937ae66c8bc08e2f07a438b4de989ee1a9a6f3c763045d37960ff8a47045d1c16382802e977313c42b947179962244c38b82a7056e0cf447f86e312b236b45dc4997815a234238bccb112260eac454834302921b8c4ac86811042208c3ef88430dba1b9c4ad89530a9a2a6c6d185770ae6012c2858717132e11426f1c9ab073a17a2693c1f71a4d378641988310d51377e1a18ddd9ba60a826edcdd3053d376634f89511bab15246ab4d5d8a9235726e6c29f1ba60d0a37cc6830df220726dec3770b8936de0b88adc9b670adc1a34be1857a2f826d8c72501a132c6455885f03e609fc65886630cc219ec33c895712b237342fa85fb1b6207a44aa89431b6e36cc47f88d1171a208441187df1b7a37526ebc46302c636ea6eac1491156217c4a985770896374c14f82bb067a36ea6e9c1330212059a6e8c16101d2051a6e7c395143a175a6e6ccb10cf6255c33c89590fe21a0250eca1d0d01372e34f82a4996309fc6588a0312b1372615386a89b8f18d44ab4dc588da2542658c27f03e6090c0c089570c6a32c26e1c6e71b83118c32d4dbf9156217c1a583430dba0a9c15d82b912b61aa4021861708be195a658c27f03e6090c0c08957196217d42fd81e912aa250c6db88ff1b6635845c688d09b6722ac42f854d1b66254c6dec1630dce118c6ddcacb0cb936e642186c89b6f09fc0f982b7148136d606f829e9b6722ac42f85450a9a155c4a989510dce0d1c15d82b90086118428d85a09b63255c455885f0bea17f42fd895511d2250c0f4834305760ae456580431b5f0e042e24dad849a095447f8dab856e0d0a565c62715951e46415879094fb060412147bd88de148c3608b4d05fb13940e0810d13ae010a17dc2fd00b20bea124c25902ae313418b8a7d0f790906124866704812ace33d8ab29b5317ec1ca86811b4f314425a4da5906a1f7c28686ab01fa15ca6d1c2e91b4315843664d9f819e03340ab88ed003a251a6cec3a3086e111432b4d9b85f2276a6ccc9a70d09365e29b85350085365629885330085364e19b83250485364601f804105ad363e0a282fe9b0317d46c086829b1b088410e81170141279e4f38d8b802617226c4c41708c92d462358b5095470eb42b84a8f951e0efa4f7c01915451ee63dc89ef0fc6205a6c3c00f002612824dcc46b13712a9655282009abf00246af435d89d213ac1ae83ee9b0b04342764887910e219c0054d83955e065a665c3950bee2b9a654c35107dd32164b184bb12892b9e2e98ae70b652e6e007811715752e0e32f8c8509591f06007801309451ed645d87931186123445f88b709e21ecc30188930c321a9c41a882310421a145cd888e8f6735243404793891a22fc45b8c2900e201ac278851d0a4622cc455846919961e4c30088a7195218cc2a686c91086208c3da87c117051e4e6148523115611a4246851d116622fc27886811a6a207c410881d06d60da44198823107e1ecc3ef87bd090a153403084ad0ae215cc21280fb07321bac3c94d8194d62092697c04b01621c4c40587229a3f11443d48d0d90561c340254ccb8b9e347a515c483145616e25fbc0bd182d12365fb848d1a3d2fde2788c29091a2fdc28c88b31176230c038806f009e01445d486170c6a324657d8bc098fb085c2e44c4190461fd42eb4bf7891a00c401a85430dc201c4037804f00a23082437c84f10de2fda4d7c4bb14251f8641187b4891b123433b8c29006200d427887e10d221b8437188b30a86228c237854d1a1a1b84459854d0dc6228c33b8af51882226c2d3889f0d3e07cc33a47e18daa1a42246c03500a21374614848d0cde19a463e8d09113d12364d788c30cee30a4018803509e232442c788b30a86123444786e3114615340ab85730fba1f8441987e31062211c5ad8c4115e6225c44d889f0d3e31ea648c9af19211fa641187e8992319dc34988c3185201c403784f117da196c3198c9111661464455888f08d21a9c41a882f104620fc3da883d090a1b2c046889704fa0a1c697889a9923230c278854d199526be33b8c29109e21bc278851d0d36148c459854d192226bc33a4d7f86ae0fba6bec8430e53208c3944d7b85ca35ca6bcc69f113d35de3718d549aeb1b8c54a4d7396b6093c6b44d718bf216e23cec8230f3935be0f982ed053935b61718d6b8c6a1b2a6b4c8351acf32841164d4b8136087a4ffc06f00da093412d82551146225c36e89fe8ed71e1c3b54d2f85ca228a040c08101d933be427886f0015285e427886f142d31de026803103e607d40764c4b83da19d2614c4dd00e201b401880351852312c29d8d2f0a811cce416873301ad312e6a588bf18ee14b445988af0a8e11b467788b7185201c40358ca90c661b2442188230f8220842568681071e18046254d6593921f0a6b1c07100d621bc02883db07ba0dd41d44d6194421b226afc1f90ce9357658586c89ab720844118d599086355e31a86c89a9731dc6a58c291a3e355633b86909aa718d445d4c0580de01b46024d4b8daa31de6148031006a14fc26e807100da168c6a586e70dc2228c63b88be9a9713740388c2900da))) (q (q (ReplayFast.packedGroup 6 0x1e7e00f86e312b2255c2fa8955066e190443f88ab10be37b43cf49ab82de06d23cfc5c50b8e26ac1c0816f00850cde304801f1962244c455885f066e1e7c4a18b9d12ae36fc4ac860112aa07a432a833d15960aec1a481631b6936fe33b8a58973b007c455885f0bf617dc4ac895503d219541458acb05760d123cfc3370c12007c455885f0f3e19a4330869f12a237644ac8b9d05760ae40218dbf0bd20e3c23685571a5936fe0f48dbe973b07a45ce4dd98cc229625ceccb112261e7c34f89510cc219a419b8345049a0a2c142895911a223fc6ec8b9d0bd137664ab8dc312a6373651b8dd88f3f07a43cf82b91156217c15d8043066e38526dac9531b5a2562698c28b1bc91e7e0f48337003e21fc42f8345051625643cf834912ae17d432a8d3112a90cde0f48336935717141bb89ab1b6a002a19bc609003e32c448986e312b20cdc4a1860112aa1b9c4a9833d1b5b1a143c5c82110461c0e4218bc0867b093412a8e12866f32c448986e312b21c0c19b833d1b5a1e2a3acc8230eb11e2e3c589589b7f22ac42f89570bea117c4aa8acb0cad1c0e30487030dce254c6df86690cc21a7c2f48951071e1524364846d15dd36fe42f887f0f3f1e7c14e4c5f8aae2542381ccb112261b8c4ac860911521b74373895b12a6317c126828511fe1a1440f88211066208c41888431c6a1b2471685510e05317e4a98957068605246df869f1bb2254441e854909ee317a6dfc8ab1bbd34c6455885f15960424150480590662012304c1e90c11267e2a68e0e8c13182431988ab10be267c15d82b91c2a010a4cfc6090c66007c455885f068a0d24126828b12b2267c4a185fb0c02255c4aa86851c2a195432d85a70c462b2c40f861712b6058c08a81091066254c2328831086a10dc35385e909ee199433084ed12a1267e3048345050a23fc46886331962244c6e3899f0cd2198434f85e912a22e761c785571c1d267e42f887f0c6618246e3879f1156370c6ed479f8ce2199c6f146099962244c0f486e312b2182415382b7067a23fc6d68d988f172d8c6df46098dba256c37189591962244c37389531152182412682850d0a23fc40f88211066208c418870f908638b4386ce350c6e1c0a304c01f0dc62564304860112aa1b9c4a986dd12b632c448981e911520d0c6db814911fe0954342881f104220cc41188310fbe210c71a8e2d15361c0e025870f105a1c0c3c58e308c1332c448986e712a61b744ad86e312b207a4319801f0e1a19a4330869f12a2152427b86350c6e255c30485e906860e3c0a4857308da34c2386c9430dce254c36e895b0dc625640f48633003e32c4489887f1156217c31a863712ae1824386817f053a19c4333879e8e1b373433886670bd518260c688a9049a0a1447f8685103e208441988231062210c716804b0e1e1c34416882b0e061ff471886190c111e7e2f4839f073a38623b0c3810b991c5e6f0881e8e0304fc14f46fb88c2168237cc6bf133e1b02214cddd0691007e38b89591c4a007a061c44b0aed007e38b89591962244c00f8b1b018623fc12a8683103e20cc3ab8c2a8187007c15b8b1a803f32c4489871712b21be44a181e90dba1b9c4ad89530df6093414288d111fe1c04340881f106620c471a88211046210c716881d107e1d843ef8825101a1e7c454801f0d921544025870f105a1c0c717802f0806101c2bc83c3018608ba00fc6811042208c4218e2d0fbe2094406879f103e20cc3ab8831003e2e742a88429086215c41e086a5018e08025cece351152012c387882d0e061e2e30e802e8e031a044108823108638b440f8833106222a4718870110561c343c58b9d0d911e2e4548681103e20cc4188e310e0220ac38688211046210c716863700951bee65889130e2e256437389530dba256c34088211046210c71687df103e20cc41881e911521bec364855100961c3c41687031c5223fc71a8e311c5e1aac01782a708060d0c0a485788df732c4489871712b21b9c4a986dd12b61be44a18681103e20cc3ab883103d238a447f8255003e05246158342803f1a0440f8833106238d440e883f0ec2095431988211046210c71687df104a20343cf8757031a22a454d804b0e1e1c34416882b0e061e2c37d8e310c2e38dc32b844b0aee15e4363850b0d4a0dc41168201017e007a1b8c371078538de30f802e9c6b1434719c2af0d5538c635486a7055e38be285802e9c5b0ba4715c5530d9938a66db89550c3207bc15b89530d4e13dc4a8869f0539389e04482af040138964688cb112260a1447f8b8d103a20fc3b0824d17a1388e08182009c33017c4d58e189c4313944a84e199c320a7a384c02f0fb21c2270fc5571c3b11b42564e1b8ce60a7a70cc0e500151fd627b89508e2f1be4455885f05161b8c38b895b03d20d141a582a705760ae402181e91c2a18cc145894314b219dc34c895715c61fcc3fa8833104620c442186a91782185c4a98e178b2e197270ac655082e196a709cdb711fd384609c834a9c1f02b4129822f191212d2706ca4f0f7d1c5e34e82bd0d7e1b041a283470376107408a80428df332c44898717049a0a2c4ac86f911a1382e2a6855f00961c4c386880b10561d0437d8023019e0344044815a9c13058c1a446f9815a1be26edcddb0691381e27884e49c0b199c701c66105391e3640d878c9c03) (ReplayFast.packedGroup 6 0x21343bd4015801a0052012c00d0049009e00680268043018c010402380c6008a02fc84b00bd001e003805e800b001402f400b90fe002a416c87b001520ae43b800a9047222c005481b9106002a40cc8890015205e43e800a902b21d4005481390e2002a405c88500152006439800a8fc721e400547d99102002a3bdc86d0015015602a800a80a7014c005401b8036002a00cc0190015005600a800a80af015c0054017802e002a017c77b005d1ce63bd873880971f64025470b90161c2a383c80b0e0d1eb640587ac8fa7206c400472190361c8238ec81b0e391bfe40d86fe8f9720b43e947a7905a1e9a38dc82d0e351dd641587748e2b208c38a47c990661f2a3c3c83f0f91041e3c381068e5f1e1c39747cf8fc61f3a3e2c7e30f89197e40c865e8e77205c32f47159026197a389c8150cbd041e39d810680971c54025470b8e26012a017c70b005d1c1e383802e877711a41dd4bf984c22fe24f8c01313e127b612989ec9bdb16ac6814b538bee2d4a6f2c5ab0b891be603686f89b3b006c6ce4d0988ee3422597c6dd165d313e1668c4e9bc712ec6b14bd984ca2f626cdc01b1b35279633d89e494fb19ec53e4a6f83de29ba63dc67b18f5374e2fc85b483af019c0eb41d580ce07520acc06502b1056e032815a88a701a4229445180d2114214cc66d0531373636c8b089b6f0a1c56e4d89850a36da692c6d91a4935b60388d889673004c59c4b3780262cda1d4c01b07510e8e00d83a2874b006c1d243a780360e9a232c07108c9027e007809e8147003c05140a1801e02820f5c06f03d50596036816482d301b40b44025802a00920b5c06d02d5009e00a802682cf01b40b349db8036276a05ac017016902e600b80b8816f005c05b41858032061205dc01701750e1e0098386814b003c0524189803206220c5c0190315061e00c81868717004c1c5438980260e221c6c013071905ee008817a82ef00440bb4179802205e20bac01102e932a60368dd2985b103465442db80260b6a4f2c1f314f920860ab8265062d1d5e08d8543067b0104170401f8eae198400f82e31156217c616895910420934195831f067a256c3608b2f0d7e254455d853312a620c62a48a74904307a43ab86611156217c19e895b0dba373219ec1e90eae1984332801f10fe22ac17782f100be0b8c19e895713ca208432a865b0d5e36d430b845b1062254a410c01f185a2564176891305c61b9c4a98ab11086208c410868504c2234219ec01f185a2564176891305c60cf46b64bf9815a2fe43424c2d8eae1984332801f10fe22ac17782f100be0bb4171885f051619dc0f486e30d5e34c434c86171b6a37344ad883112a612f4013818b036520c65588841106620c435384f109ee3882403c2bd18591d5e00f887f11560bbc178805f05c6201c3ab81e913ca196c22c845b086e250c4a985e90b4e29644aa89590c021a046f0c8211046377e4218ab09bbb13142cd4757803e0b8c3ab824d0516256434288211046210c6edcdc70d95375e34e8dcd857a1be41a6475792ae007c176891305c637344ac8dc70d960cf6421882310421d5c4aa833d0d09373640386929b6b111c21c865a9a63195421d865c8853353c2144b098d3a37ea403cb09100e2552584c01f0dce254c371895905da244c171833d146e2ac2403c01f0dce254c40388ab10fe0bc44f2832b0dc6256419282ef00be0b8c69885e9073e2ac44a188430c022c22698c87f10be19a433885ab0016007c17182a301d601d44a8821f0a9223fc46886cd14422e32658c22b19461b2a615cb0b0d95201e00f82ed12260b8c4ab86e312b2201c4aa833d12b220f651b8d6a8c1318244104807803e1b8c4ab82e30eaf25646b58843104620846034609904610a642186ca803f07a400f4337869e17ba00fc4291286201c4ab83370c12007c658891310fe22ac3ab86650cc219dc4ac860112aa18ec4f2833d0d0a208441188430d9215142a6855712a625443738abd02c203a468480b7028d1d5e2148943100e255c19b801f1962244c43f88ab107a34c44ac860112aa18ec4f285a7067a36d414288ff0d0a207c4198757185622ac42f834902ba0584565865d168a11926dac3370852250c4038957003e34c44ac8cb1122618044aa833d115621fc4f2883d0c120d2c0b08db49a6320f452c480d954e15da403c01f1156217c2fd85f712b225540f4828b0dc61a4c1a2866305760ae40218acb168a1972214c1e908511cb64068806885320f46988429056e23fc658891312b20954304872c8f3f1c5c3424429885220f46df8cb10c123734126879e9b9b20f458d4dbb83420f5a41ec6e30dce256465889130c1223441308db48f3f0a1447f872d91a2244c4ac83ab060a063445480ad0d0a209c6b087e30ac21cb470544298c12007c455885f12ae1e7c21482a7057a0aec15c895b008620f44ac85f503d2117c6dd8954907b37640f4845f0cba1894208841d12aa2ff441a882f104620fc409883d0cbe119c236895109ca2e762a286c888531e7c658891312ae007c455885f173a25642fa81e912aa0d2419e8dd712a637342144b9d85162c6a3cfccb11226255c00f86e312b217d44aa833d0f3e0a9c15b8d9911fd1e7e4ab801f0dc625642fa8955066e190443f88ab10be1e7c334866d0b8a171c1bb838102de002c02180df0535)) (q (ReplayFast.packedGroup 6 0x35966b285d695b32b641e04fa1815a0e542ff801d17aa1f0c3e387490e5e1dac0cc80d1061e08c27cfc359086e0ea27cec2d305aa010a4fac6bf0d7a0b4c16a89f495fb1afc35e85c702362bf27cdc39519cb17fc6724f998f621eec4d0872f045a0c2c0664f978ed6197a3dec7bd0a461b0435e82c5058e106c0214f9588d63e4e2798b929f230aac0ff4f8f88d2023456a84869f1b118c1ed4f8b869e0ea27c4c4630b493e1e23687149f0b1fcc2ea4f83821e0a8a7c0ced305453dfe3308f7d8cce0a927bdced305493d563378f550b6535a61728d6913213de6156815106393dde09c81649eeb09f433c89fd048601cc7b9c2f901693dc61fc836c9edf203c2d94f6d9166001440d4f6b84fa090a7b4c6eb085e04c44c54f6783020a0c0d84f65855609943784f638dc62852533c49f0942046c5334f618c061a0a7afc007002d3d762ad8ad09eb711b45b64f59801e004c2524f57897239427aac36309393d4e1c285c49ea3156c3644f4f83ae066a7a6c6170b693d2e1b18ef49e932db43aa82029e8f11842d24f458b2a19727a1c1e706913d0623584d29e7f01cc04f4f3d903e1a0a79dc1e70cb13ce63358f378db61b024e7c08d171a273c1004d2d872234b279ac0d11e671cbc3e34f318dca3942797c82f0f0e1342796cc79090d3cae1328b569e5311a44744f2788de146424f4f2586ae10f41d14f238a661b0278fcc9b15c51a5625c869494b718b452d4f1d9e3e3c72790c00f0026217c29684a49e3f01b403884dd0b493c7603680710b453c6e01787ae9e3305841a44f17953210bc1e04f1584d6098c49f4f13811a121a788c4b70a3211bc75a4f0f8cee1a5a786c7df1b4a39c45db4bf795da1f845fb8e929e170d8c5c24f0999761a9a783c49d1e0b0d4420683889e073b4c2514f01872a0ef237fc6ff0e093bfe1ca84b49dfb3bbc1de4efb86c63be623584829def055408185729deb021c2514ef388de148c24f4cfd99fa0912778c46f1c710e4e31c839319ba2b42777cae90f313bb633b867912353bae23688109dd311a42564ee781660912772c67710d93b8e3c387da9dc312ec75a4edf887a0fba3a0c74109c93b760478c169db711dc0fa8674992b169c64a4ed9803a0efa76bc13f01093b4631b8ed08e8304fc276415982b21c2c3a04ed58aee10042b94ecd8c0e007476645f3830617ca769c10b00ea027a768c6031c9d3b3e20486ea889b11341c883c09d9b2a6421883c09d97225c002800710293b263a0812302b11fd628387f49c7f343407d8e3e9d8f2be43664ec5825a04940684ec38a261c1c3ea4e4b9c96024a760c8391d7f343c2b94e718a1639c2058c0b109693af60f3865c9d7718d44ba4eb9889a15da728c2811ca13ade1c185cc9d6b0e0c24e4eb386fa1272758cdff093d3abe092857294e3157c5384ead886212b2755c55f15de2b4274ec5511d393aa61b589a89d4f022c0694ea58d361b0435f862f13593a8e0ab88c69d4315347494e9f80c6019c0cd4e9d953215c274dc3ad0aed3a6614088c89d2f0da42454e958d3614a45954e9388d212c2748c4690e293a3e09c83489d1b001c00280189d1700741e14d858b4e171a17ec69b0d821af417e84e88f7b1a6c29186c10d7a070423787c10f7a36143168043021a045c27684a31bf710fc6164d858d36148c36086bd038211bc3e087bd1b0a045c02189d709da01d46fd4d85838211bc29187c10d36127c25184bb08360e2402183511b093a260de81749d0f142428286ea9d0b11fc2dc4e83944e122a740c08d14522e4a73fc60513e539f64c584070dd539ee45c89a89cf3181c4a44e77951a2a4c2dc8cad040539d66b086829ce713d4738c44f0ae139be13586849cdb17242e281bf02e939ae5a284648f231e443c44e6988d2391a4d8c9b11039399e08d853a9ccb281c3644e6395622084730c6f71091285633c8a148e6b1c7439a4e5f8c6a397640888410d91396e22283a29cb3169c33b85e89caf188c2e24e558b4e1712729c43708c9394633c86949c9f16d44c5861b0dd5393633882449c971c743824e4980d201942bb48af915e001c00287d89c8f20444204e458a0a390e1b584829c83254c2a389509c7f1cf40ac4e3d9c7a09c413388de9c7b239413588fa9c7738ec12f826b11ed38ee46f825511c138e62a6855712b938de21c844307b538c604e82cb043d38be05684b49c5338a44708275119138a6130825f1189389630c8918999f09d46674e219596010c1c285ca9c33110c21f83609c27050c05c4e0b88860ea26fdc13f01d9375e30c85b29b172484579890c9a1316cc4054b3f8022362a2b4c011001e08822b3c56900b6159a597c05700a615aa537c1430169222e2d585e8911305dc1124885910a238412c88c4910b09bc12b88c89107234c05689149103128408c849c90ff07c4239867490fb1f6427b881a90f307c443c487b803600642f944a9895208ba43cc09b10ef088410f8875837a05da439c389093921c613181fe90db12ec34b486b82ae09bc18e48618dba375a427c6df167d212e34f8d08907f1a6c597400b90be002a416c85b105920ae42b882a904721ac411481b90c6206a40cc8691031205e42e8816902b215440a481390a2204a405c8651015200642988008fc721643f147d990c21f62419c69d14dd017e427805e8ef7) (ReplayFast.packedGroup 6 0x12e42508f271026119c3ec90498aae411e66f8c4c97df033c5f7822ea08b1724821c6630d2141062a68fb6a06740cc428503f8dc61a62819c8570002000c0088859206a21a46db8815011a094c10190330ea92e865d086a8a06b216423d800f002240d442a82b70445404631b8d0c8ee7004c00885fd20210ace15987730e12101c2dc503d85d208b409786cca077187c2db9039880a1a9a7adc8630002000c7ad887ca06b40d442b40a985d202a411650378d0a3144259503584aa000c00088130d0a2074819c9a117a140c630f89a89d0b3a14408502f802600442e6502d8026003c291902b88de128a814c5490d9a409e26982e301aa0a7a812c81f20472a4c5d65021975a217a80fc2b30ee31c1c3b8501d8dba2c6a7fdc013001a3fec599501b90221d8c11550198006000425e881310ba0da47c74f218006000400584b91e41291e52382009eb7000c00085071eb611bc005431f84420c7c111501784a6214280acd11189926964d286829f8f3f1c3b44eaf8a9e3aba809c0af09610ac63838771056140465988866a01f0b34111500d8ad22152805c2b705394026272887c939f09b44e7500780060004278851d0fb211ac242500387fe10045c24fd19f660c5c07f80fb182d3ece0828101182d3ec67b484b29f5f05fc0ee81d0967f05f4179824088f711ec0008003167e208c36e885b1f5e215c1728fb31f6220647dfc9a50d092cfe7e8881d134211ec59f88630dce216c7d98fbe9fff20ac0f987e29fa311ec59f88630dce216c8018fb3800600047d8881904ce096c7e84b3f8d4611ec00180011f6220642b786e91f66400c340824d167d3ece42c8fb314f6207450f88271a1e207c52786a7200e219430f8fff0aa63a740018001109a07bc40a8e3513513ffe74e86c90d9a3fd642686c71b4a3fd42b94fb38ce63d6e001800109e2141c3e0800a88f73ecc126847b10b63d6c40e89a11f7f3ebc42b8fa985ca08aa7adcfb3049a400a684c5f516b111ee7d9824d000600047d888190ce619c400980111eb61f0442f8fa910461a1440f8a931f7e172c23d8fff10a511ee432800300023ec440c824d0d0a207c3018865149e2a3400180010c321a9c684847b10213efe338801300223efc01c803b0b5e18c27ffc2851ffe20527d4cf5b000600047d888191f6619b456486bd0d82205430b86231f52219413f88011ff3180c7fc4f5b9f660934801881d1eb6217c1268ff12005401e33880130006000400885cb0c2e188c3538822a007000c0008fb11fd31a1440c4f5b800600047f488230a463d6c3ec4fe989e2000c0008fb110323ecc1268671002600447f44ff5824a26a27f4d0070d093ece00180011f62206433986710026003c0088fb3102a3fd400584a309e2400c4168b3f1fd2208c3409007903e293c35386170b96401630c88649fd3000c0008fb3102a3fd40059003105a2cfc7d888190026003c33984a309e23fa429688630d0220744138a1f1a1e1b342b982e302920d1c15e8858a007000c0008fb11032004c0078673094613c413386850fc6207c40e81f3149e287c42b8b5b10463fa45794ff984d62df27fbc9c917853fd600180011f6220647fa8fb3102a3fdc7fc50019fce214a7ffcbad10253fe600080031f6620547fa8ff9103a26844128749103e2a4c59f8fe7100207fc1538fff03a6064a7ffc00300020d1417187e303e63ff611588569fcf00340088fe4967f000c0008fb1103219c40068011167e21943018fe69ff3000c0008fb110323fe43424ffb88c60f727fcc00300023ec440c8ff7801a00441358fe69feb000c0008fb110323ecc40a885b04ce3fce3428ff1903e3fbe23488109fdb180c5be4feb828a04fc1504fe98ce6004c00780030002128c291852d0fb215244314fe790a63f960f481b49fc71b9454a4fe18cce19c47edc5e91f8317bc31e81849f7735444c84fb18cce000c0008fb11f763f6c42f84691f662054409808d1f8221943708691097a21741b48a29090d3f7e79980ce9fbb1bc43c04fdb8ce63f6625c8d869f8f1f145ea4fbb9f762144000800304a63f1a7ebc369170d311e2348c469fa7155c5794fc3897a1a427d8cfb10002000c7e188230cce2fca7d8c8630002000c7e188230a9a3ec43398fd30a46361c25d87d910ba204c2368cdf000600046268b75095a20ac433838f1f913f560ab8c8317293f4e431885f08d209342a684f1000600044098fd31d0220527e9c1ed050e215c695885a9fa320ac0f688549f9f1dac1174fcd872a383a7e4c6670ce208d42f74fc390c615344318fb109e200dc01d86a30a7e19cc2a18d870976000c000881310ba3f044328fc3110e0e542fb8fc89f9735945ba4fc99f5e215c6b28e2e9f8f3ebc4154fc390ca3f0c3198fc59782351e6a388409f8719b433386730ce200dc00180010bd20e3c1d1805b088610f427780ed03de07cc40a8e0f10ad3f063388b3e9f633ebc7d84fbf8b9221927decb9510a13ec67d88fbb9f6621527dccb6d105d3ec643186730f82217c00080031f62208c2a688570a0e21447dbc4691f6b31344db8b929f6319b47d78fb10db23ea43604fb383de21627d8c8630ce61f0442f8faf10ae11a42a6885b1a5621427d7c1f310b13eb621f84ec9f5707bc3f14fa980020b3415e81f89f4f09d43424fa5807e00f43184fa38966)))) (q (q (q (ReplayFast.packedGroup 6 0x914171882110a142ae153800300023ae440c803710ca422441190a98c321e7a853ca9908a5406601b89f310c93ae63b28003000219e475c88632032208c36b8692a0333ae443186e12112216c65d885f1d72218c000800320fe2054155803710ca406434c4eb98eca19e4349800100063ae436a8822a1472a344f94eb98002000c83f88151976217c42d850716b620d43f08fbc9977216c001800120fe205475c881321461b8443181570a9a1b544118f5b0ae632ec5ad50a5814e0b8c12250a38eca428633c8692a13f1d1c0cb50918c6a1fda75cc0030002206401b886520fe205442d90890d0a207c5278eb92121426e17389a89d73000c000881921121a1440e8ae9143e3ae43b2847b0026003c816852d0fb2128c236866521360914053909d8aae12c284dc001000640b43ec909985c6425e2ab86cc9d73000c0008819102641fc40a885b2112004c006886302ae1a1440e882715d2343c75c8823205a1f64236854718e612b42bb84f1071e112c7ac83d7098d3ae68448685103e293c75c5095a11200dc432876508f61a24603860310ce29f44295093a05a42468408822a11f11b42a384b0a11b2d6c411508b872a3602844c24d0006000483f8815102609a413288531fce20b2843c3951f4542162838b84a1071b6434950818c32264283fc47b0ad141f63b2800d00223d9a83dc6030d01049e09281270d99413e22083eea08b1d943b9c2ed10b100de0098011006e188c2e640398396061a01bc0010006208c3b98869208a20543b2847b007200dc00980111ec6173442d82e10c2e172459889910cd2221c4178635143e413c36550458eca11ec007801104fa0882817c6a9201b293c3bf47738ee6219c00880131661269e0c3824a8ee7000c00089a7100240343b98bc4a01b11ec126826b2019269e0018001134e20b43b2827f1fcd269e0008003205e205413389a6a05f1d9423d800f002209ec11049a78006000423d800f0022269c1538223102a0aac4118623205d269e4d38617205d269e0018001205e188c3cf882290af1094229476590ae000c00089a710324114342881d13421d941154ffd8af2109c2284bb3a0ee21623b2c76510b60b9442b49a7a0f61d9442d885705ca000c00089a710aa11ec00780110442204c14488011ffa1a3c8228013015a153443184b9097a217c42e8b3308d23e844338b311766219283dc76510b6215c17280030002269c42a847b001e00444098223054e3ff48228af31086212457686f7062e055c43184b910be41e60568e9297670da4116801d0ec61d9c3b48a25160e2a243e28b851d16034474984f1089605245d9507788f6003c00890738586088a7fec76510b6215c1728ffd208b269c42a847b049a15a27fec9a710aa1d9442d847b001e000c00080111ffa1d8c3b38ca10ed62a344e4878110521a14434822104460a24153880110260c5c0a5815702a2218c3708ffb1aaa221c822886520ea41cc0055075909a175c2ea843113161bac1b58d70a08b004c0089044a0e7361c3328690a0e313f4355506f8daa3552836c46b09fa1212835c6e11aa941a60ea831ca0cf0a9c14f50659c8e2bca831c50716b5418621785d2a0bf073c18049a7934e214282ec2ab049e416e3788842a0b313f42ab8ec716b5415e1558314a0ab157c1c884aca0a71b6c41150518d3a1b0a7dfc2e51f7d413e171829d0fc52f6e52f81fe934f0004001876510b6215c1278bdb1032269c42f808d146a28024d3c00300022f6c40c88570eca216c127904f0fb240b441182ab134e2e32827c76510b6215c17288570eca216c12790158aae02b42369014a09b151c626504b8556023428382010eb2319e41a8b5a97b7215c3b2885b0002000c633882305562f6c12786f1106a3ae67ad8b5a8a97152c75c50078fbe3e663ac820298cf1d9442d8bdb10c6215c001800118ce002c81687d91f1f11b42a38d2a98cf215c056876510b6055c127884d011a11a406687270e4a28944d08ae9172a08b474984b30a0a14247b44bdb90ae1d9442d824f000600040568c670dae3c840468f8f188e41041008bdb0a8a13c43ae8817151212f406681490b3d3e3e6338f21011a215c056876510b6093c81a8f99200d319e42b80ad0eca216c12780030002208c1558c67097212f442f885d17b702342348f8f04021d543ae8ae915122f6a633c76510b60004001882310ae02b463384f11af541060468ad595aa2e52633c76510b60aac42b80ad049e004c00784a510be023410087551342319a81ac00300020a9c15588230fc61b5c80bc69d0d8121f635f869d0fc51d9642b80030002004442c903510d236dc40a876510460af436c887d202e3c8461787d9102640ce2359027811a3d227fac46b172a155c624487d90b20004001876510460af434e903510d21b6436084f1002236dc40a885710c6204c2a6869d08f6000c0008253015a4104005902d0fb211b425887bf0f8e1dac11687c9204d1d96000800310b240d4434885708f640cc005904b10c6204c056854d0eca1f04233866b08de12c43ec887d0f7e2bb452787c910861aac15390288ecb000400180111b6e2054351904b0076204c12988630a9a12ec42e84f10eca1f7c4218e711d3a2ac47fa8bc08ecb02b43b2403b806e004c007803b09423d64237853ea097004c00780030002) (ReplayFast.packedGroup 6 0x2a342b4885b2112030c2a3854f0fb211bc42f881302ae3ef4255908a81871f04233803710ca000c00088010bf220646038825139220745748a0d0ad212c4061800b08de1f6442880030002206442d884d18e602ac27c84f51351030e0018001006e219440c8c07103a2ba43e0846716ea205c256838f0ade209c687856910b6004c00684791026130c0ab80c307a91f060018001006e219440088691d7220646038825160e204c83f881708f21f042618013001a3ef47ecc38f07b13ae643484690f82218c0018001100215a442d805f21121d9413e8815102602340ab8a330e4e1efc3ee8b291d53205c2a68013001a361e2568577071e3ae2434c7c110c6000c000856910b6004c007800b10d2204c2518d8702ae13c425d885d072a3aa4411902d0fb211b42a38c6109593aa600180010eca017c409827d102a319e7b28c6690d30004001800b0f82218c2b488690fb240b441180030002206442d88131fce153463948698006000440c886310b6004c00785471026300463947c18ad2017c01b8865000600043e087d910d2002c7ec8819180e207c52782930006000423d8013001e004411184a3054e13c429686ab104521a601b88650006000440085f90ad2216c02f90890eca408c75487ed0fde26f4517875f104a1a24434827d102a204c0468b9503fa13c481a5023806e21942fc805f21121d9400180010e8a1d24412868910d209f440a902310253aa60018001006e219440085f913e6205c7548869097a118c81d4ea9806e21940018001100235c41b585f9102611b4844884d180e207c412881d144a27245748a0d20a63aa460b898b09fe1baa829c0ab20a53aa60458197017e3aa4829c5591d251f063e0900590be3c06234803710ca000c00088010bf2017c84487651026401413e8819180e207c412881d151a28943a48b0713922ba450685d50c6641d405585b5032e064c30b80bf03a63aa460b85111e02414c32c5075806e21942b4885b0006000440085f900be1d94802827d1032301c4128813139211a440e8ae9141a209c544881f151a3a4c2b0909502a241d284ac03710ca000c00088010bf24224845c0cd01163aa601b8865109a3aa42dc4cbb8026003465d50058006000440988010ad2017c844803710ca2054149808d14661e6c83f8817097a401283fc5f9072a0da476c5005a112000c0008801102a204c0468a330f3600dc43285f9200940ee009800d07b94016009800d1e020f723e0c5190f813f9e2b78f5a9977118c1ea485988d620423b9c037200915a601b88650006000402f8765050220646038825139200dc4328003000220642fa8bc28763422c42e421b8abe2b4202fc00300021d9402f867b110e00dc43286791032301c412881f149e2a3423d8569102a32ec8448fe71002374c6b88617006e21944e487490bea0c1400180010baa064c1d8863303a6205c6e1865510c61b7481d882280bf32ec7f380030002200410d882510b21dcc02f8cbb0eca000c00082ed14da4254053886920fe204a10dc7490ee6017c65d8305211200dc43287650006000440987e305da29b4053907f1032180c84a881f149e086c40a903b0326218c0e986e7016a05841a5421b88f6003c00882b7043540ee01b88650c061d244de884d207638d40c987090ea6075a83fc003000241fc81f8815097612f442f88630a0e3a844db8b948ee7000c000882319761d943b9885908f62f82822c1c50695400654685b89b0311b484e405f9976017c501886880bf32ec800885d211200dc43286010d1220943a4881f151a32ec85585b5006e219442e86010eca11ec00180010c2e186441186dd1b02219c82282450486060c0c981d31a620d2c09a805e9b0300dc43283b18c0236041d88196a15700dc2dc8864a0ef112c80cc1d30cad3ae622583d6997732ec42c4e07a146207a65dc00100063ae440c803710ca32ec42f90890d0a207c5468e0710ba180480c4e079976217c00180011d7220648448685103a2ba423490771c0e1d9423d90ab071e12cc7de80a710ce09141238183073e0be402f50ab802600341eb83d908c6130a7ded089006e36044324e078002000c008847b001e086c40a8eb9103200dc4328cbb10be42243b28013001a1994330867b0d0a221c40f8825103a11a42fa8a25160e2ba47de88631e0242ac40b83d7071e0ea470584ad087a204c2ab8b951c0e1f62855c03710ca422400180011d7220643b2867b2116221a780c03710ca112c231885d06d23c027deccbb10be422400180011d722064342881d15d2207c5278a250eca11a433d88870cc2004423d800f0436205442d8013001a418c2a68fbd104612b45ba84f1071e205c36086c30c9a0f5a83bc00300021d9483b867b110e18d401b88652112000c0008eb91a12206283bc2a7215600040019077102a42b401b88651976217c8448eb910321a1440f8a8d0eca004c00680112166185c5c88fed102e214c23181b103020f5c443838f1b0142ce000800320ee205485686db1976217c8448eb910321a1441486f7103a2ba434e885b0eca11ec859824505c60be417b831500be074c69850b38db6000c00090b30fb2147435e50b3814e11ac84e50b188b6194a856ccbb10be422400180011d72206434288290dee20745748863215a42be0538ea0a15b218c42d876508f6)) (q (ReplayFast.packedGroup 6 0x1b041ed864d14512ece3118a289667155c3644b2f86c616ca516c001165d28a6000866d00a6015c5148ac70d7a1b0c36a8819145a15ac336867309d20a64580c10d01d928b60008cef0cda29544168b011036006400d80150fb21524366884314f62c5c340881503da28b4106820903623f8440585f5110d2c061728ffe958f2b1c0008cef1b2e0b143f14ac780023eac40a85230fb233bc3368a55105a2d2c36a881904ce29a63428a3588da2dba516c0010ce2188c5168d970a6e05cc4f44a2d800219b433986c31f3a083c1c284a2945319b4506c52d10fb1b6c35e486585da1f8a42ec2cd0652045408886c110ab19b410f483380020b3402980550dba2154419827910ca00f431586c510ba0d247a2816690cb000442a8279050a20cc36e82cd00a6015467788650d8a1b0455d86230cda1a740bb83030446219e088834890cb000442a8279050e20641428801049a33bc41f87d910661b74166805300aa36546cb800b08d6216c1a4885d0c46202c431c603130d217635f869d0605216e08a81669067000442a8cef107e1b7402983270fc61a744198ac9021e03ba42ac00119de1b7416680530032005c02a885503d2079c43e80011576188c0bb8889043a046433686c090ab000436e82cd10c20d141a688550df22aec3368111043d215635f866d0cc2091c1814853843e088c144817690a307bc181484d84f605da3e0c56105ce1b423b9c54d0ae11d960b285a089eb118c1eb442f896610bc258447b84fe0bb44f242b384fe09020c7c4bd1aa9030e1ca85f71f95017e00e8ac680772c04243403788d2004604683b0801f12f481f400d8dca3d5a000c00110a1000e7428a328003003442a8bb3001e003442a80010006017c3b2908904fa206401b886504f63fb4400400f8002000c3b98822801b0004001818f0016030c4339089056600ec411800d0e8e29ec7f480010006002c001800120fa200483784bb10ba2ccc6a1400d8002000c0c7800b056600ec411902d0fb21f7c0088617001a3c8436a886302ae151c2b984f114d2216a006c0030002003c153800d0fc5004e09d80b480231f7c0008003031e002c159803b104640b43ec805f00260a9c3f1869d001a3c84431854702ae15cc2788f590d1e1b02006c0010006063c005803b10461a7441a8781060a07ec02f829309ea218c0ab87650186219c0c0908908f6003400881af03a62e2418d44f589ea3cda009c7df0f020004001818f00160acc01d8823205a1f6401b88650186219c844884d001e41f4790906f1002218c25d81571042151c42e8b331ce615cc00e854b0b6a13e43f68bb715123b14686400f906a1e040008003031e002c01d8823060a07ec3b280c310ce19ec02f908908f6004c007800d00220a4c0c081af03a60c7418a814902ae0b8c431824b09ea1b6c251866f0cd629bc2f586bd0eb7190c2d0403b806e2194155803b106a2ff201dc0c310ce1dcc8448003000229ec7f486a3006e2194001800120fa20046a78b3309763fec01d42b38002000c01b88650eca017c844882d050209fc40c88010c061a2440f8a9303fe4224001800100be1d944168281103200dc432827f1002180c344881f1526080c04482b28ad31c143c68d4306d90ace84480030002017c3b2882d0502206401b886504fe20043018689103e2a344268569056600dc2da88648ad34224001800100be1d941408819006e219413f88010c061a2440f8a8d0ee616d20c7c03710ca017c844876500060004046818f105a0a0413f88191002180c51a8688831f02348448a29011a11a40c7848687630da45168e7e831f4224046803710ca0ec4519877f0e4e0c1402f81fb031a0a4c001800106d2205c101875b137a2e542788569097a1a3c4318f5b02ae13cc41180d30fb21a6c36086bd054e185c18e818f0b6915a601b886521120ec40618867060a017c0fd818d0526000c0008369102e004c00683dd08c6218c825906f10450ec68448853204a000c000876500be0a0c40c90890d09030e02f9089006e21943b280030002030c141827b1032204c40a8c07103e2a4c810803710ca000c000876500be030c1418819180e207457483b110c61f043ec856910ba21a61ca885f88da151c256485b8026003c60045698002000c3e087d900be1d9406188130ad2216c1d8886302ae00dc43282831032301c4138d0f103a2ba4009800d08da151c6c347c1806e219400180010eca017c06182831032301c40f8a4f04f620542b4909310b50ec601b8865000600043b2805f01860a0c40c8c07103e293c13d88150ad2216c84484f51eb212dc1d844f580060004278852d2119030e2b4885b00be1d940018001018609f440a881309ea002c3e0886309723c847ac882309e2319a3e0c00100061f0427a800b08de1f640618467002600342a3885f095a2dd41c7881709760f6242fc00100061f0427a800b08de1f642a3805f0186204c2b4885b02ae19ac400803710ca1efc5768a8d0fbe374c2b9861709e213dc7ac88230d1e1af227ac00300021d9402f80c3102609f440a87c108ce00dc43288010ad2216c844808d14663c043cd87bf0fba218c83f81571d51030e06188630006000440c8fbd071e0e5440b8cbb096e4012061c7c108ce00dc4328003000220042fc8819180e20944e4881d15d228344138a89103e) (ReplayFast.packedGroup 6 0x431c36a86e1118622cc28390bd183133260ab8d189833230c45b807100de00cc01a86311832332432b50cb86aa0e2a5f3cbe70d85432627288aea18f169c45d904300e201bc02780510daa1b84461863f0cae22cc31a86171923141c64850c581d613b285dc18b035d39f61aa83889b2f0d5465d4d63806630440bd8d969a830da427e8a2a99a320443b189ba981b0adc44f4bff88da391c84b407d80fe01f433a4bdf85562e825c8ca13114e358c45d807100de00d46f88685103e20745468a1f17be19bc2d385ab116e1ed41c490bd093a1b24455863321862e425efca13114e358c45d8cd11be21a1440e8a1f15d220943a4881f144a01445ef88b70f6a180485e8bff11561b243198c0d074611c41a7849c97ff11a41b484ad090e0e3c44780ad017e226c33d85ef0302065c4494bdf9426229c6b188bb19a237c4342881d143e2ba440f8a4f00c22f7c4618bff217a1b34364812d0c66350430b879f0d4e041473e88ab08d2143c82a89a89cfb39f4779c4711d6539f602883a3181b17a433d8c0d11353506038806f0cad2ffe5ef88c31ac622ec6f88685103a287c40f8a4f00e201bc27886a70c2e2ffc5ef88c31ac622ec6688df10d0a207440f8a4f09e21a9c30b8c2915d2153425588b30a3222ac85d8c5b86c617125efc6231426358c45d8df10d0a207450f88250e92207c5498a25009e013402885c506c635047658c5b11560df41d189c5009e01340288ef3115e30a42ab849f0d9219945ef4c5b88d2316c2434d419be2229c57288930c0e3502668ccd11156358c45d8e7d08d222ec027804d00a2207c40e8a25149e2ba42588d811d4242f445788b309e21ed428e84830b4e230c582c363160a1a9a668c07100de33442788c290a32148c45988c30a9a431440f8d61149e18cc35390c38c2e195a668ca13114e358c45d90bd19a212c425a8467071e431440e8d61134218cc8638df10952226c33d85e90b4e430a2f8c6630be1431e3008607116e224c2d38ab3113637c411750c59ac639f445d4cd19426229c6b188bb00e201bc03687bf15da1f145278843104e1a043008607116e224c2d386c90d9a18cc17186571566185c311889b1186325c34286a91146093466850c39ac61a043da881f151a31c424e50c184d6080a85fc67b0ce9284e6b18a130f6a42f445b88bb00e201ac1ed83dd071e0d3c1b18df10d0a207c40e8a8d143e2ba425a80a70d9a0b8c4478e2f113619ec50b824b0302224c30185b8a17b01c403685450a9a16744594a139ac622ec038806b14260f6c1ee88ab071e0d8c85d87c5104e39f285dc4691ac622ec038806d095a15142a688b30b3a13c42418a25103e39f63428df19a26223a6b1c07100d642e473e90bb103a2ba485e88a71ac622ac2348df1095942f61ca8af69ac7173c6b150bba1721a0273ece7d2173173c038806b00a217ec7c588a69cfb1534459804d009e01442ab88af00da1514038859d0a3222ac234851d118613c42af856100c21a0469a881f144a293c24286a70d56040473e50b788a215da85ac49f216711cc2388cee9f170f6c7c583dc9b5701bc0368daaa15b0bb4855810b053542ae13c821ea13b07bc0f6890ca12b07a432a50938cf242361418692a1170b0c6594039848e00e4122508982322ce483fc0090141414e110821d022e414a83ec1ef043a41d615f82c10085414e0e08042a07707dc415503585120092816c4c1204700941eb5021850e3a645ca88f6a00b1f3c4234fff883a046c0214d1f8a921a0440f881d104e34d43e48a1f1a1e0dac1b48f410d9a3a742b8812b1a3d3fee7f3869d0a662dec55d8fe9858a1afa7f3c69d0d821af41638aba9fc31b04362866b0cda128c2e182229f7b1fa42dc4fad88c612dc2cd4fab82fe17aa1b3c61f06cd3e7e776869282bb1b8c7cf834702ba010a7cfc6e31f3b079c1a2477585d61dd45db4f5f91360014003882a9eb716a44154f598dba3d5e0f4865c9e8b29e4093898a9e6f118c37385a49e4319ec2f4839d00353c062378fad169929be03f8a6e9d73223c003800510253aa6127822a9d4b055428485729d1b19cc3328243048e050405a4e8587ba3e7c1ec4e7f80f2028a710c22100f22d2a6cbc06f00d606ba6cac04f009a0144233846f095a27d62a388ae800300044fa47bd80021ef26c6c0011f39361e0008f5e94b7000452d4afd80022bf2533c00114cd0bf600082fc9a8700047524c6780023a32600c0011c410156000805480a7000402940178002005a02bc00100ad006600080188037000400d487b800221ea37cc0010df121860008860976700046cb4acb80022b2a5bdc0011b292d2e0008d8c967b00045a54b2f80022cf255dc001157529560008a54859f0004167484f8002213a51cc001147120fe000883e935b00044d649e9800227a2021c00100852b1e08d810f054128a6000866d0cce19cc3388019003600546778a290c2e2b1c5d9880b180217bc4438b7b097620642fa8c07103e2a3459784a307ae2e6c32686c096f72b1c3368c670d822dec36a881896f700045148bb30032006c33386710bde221c40588170bee185c5bd8c0698cf2b1c5148bb319de319a65dc41b0711319e339862917360e242514b778d022ddc40f4c01800228a46778abb000228a43398ac7093a106c5d98389093e19b400d8015022e))) (q (q (ReplayFast.packedGroup 6 0xeec4618cab111e01bc03684f1091a22fc8698843108229ec5278a010d0a2dac35550d3891a11a45b7847919563c7426288bf111e01bc0368a010d0a228c126834b1b86433617190c98c661b2a756c0a714c5381e26e82ab112e227c34f81ef1a02278a655ccab1a7932ce34f8cb29a431d8c1184cc384b202341558a470de932ae4478ff304e62e2a63bc0ab0ac212c263ac27f14f931562198eac94e32ba450f8a70984b11dc075869f09d1303603082e713152ec642188410fc2293c582848296af2adc83643bb8db60eea4ffc89b0deb0b944dd43bb877622fc37a8c0d00e201b44ff85a100a201342b6869b0d8230941dd88bf116e2ec430b8f1d16ae22ac25b88a716fb18045be4b57877622fc342807100da27fc2d08051009a15b434d86c1054e207c5498b57111d30363118bb087773c7425c88ab111e12f44538bb100e201b44ff85a10a8a2fac45b83690c2e01c403785bb0fca196c50f8ae907752ec64ff8bb10d361af25d8c9ff00e201b42d0804d00a215b25aac81d143e1b2c1718cab113e31dc14e49ff8a3a30a24facab311251ece4d089ba89bb13744618e070f661b6c78e47b3981a22ac3d988b71762229c1b489f516aa22fc01a90cb1c0e330c26e88c30f2619a403088b313fe1a2440f881d104e2a3450f8d0f17ea16cc30b86bd0dba228c75286cd0d922edc173901093ff2d5445f8d2116aa22fc26e88c313fe226c126806f00da1b7463a4bb19c0e00d43d98c0d219631524face07006a01445d888bb0b560fbc26e88c30f661e4c337866900e201b4027804d0a8a167427289f51165381e8648bb111761ecc45b8035181a432c4558b55117e1374461807100de01ac70388a707ae177436d865a9c0f180470350c9981a2d542614e079c0e1a02863c22100e62d2a85cc14d0ae52ec63d988b716aa22fc2fa8c0d11561a0440f8a8d176201442e78c530f66303401a90cb00e201ac1eb4c718dba2b22629c35b075130365aa88bf172200d43d98c0d1cfa0d8c5aa88bf116e12dc459888f183217d445d8d130d0a207c40e8a8d143e16ec60ac61700e201bc60a4c1998321a02606c4dd11861ecc3c988b70cde128c215849c9753148c6144b2d80e201ac1c183d68f67169c26e88c300e201bc02780510c462ea226ecb2d0b5233bc3d984dd185200d40288c0c965b1ecc62988bb16aa22fc2788b2d116d314e2e785a70f693036425889e965b352460349d181d60a8a3d9cb2d16aa22fc351866f006a1ecc455849d181a22dc73e89d10bea22ec86390d293a32d5445f89d10cde2cb43d988ab093a31c4606c66f093a2d5445f85a7117634e434088251392435a3d9cc0d010e2cb48668b55117e19bc334804f009a014401a87b30b4e16a445d83ef09ca22bc85c906d144a2d723d9cb55117e43340368071165a16744598507006a11e486588b719861eca606cb55117e19c44478c53049a09b413988971146303410f4c53911e43340368071165a1674459866f093e22ac2838b55117e19a4027804d00a200d42348685103e289424190eb18a643841f790c898a72cb4455836300e201ac45b836918a543ae1b1807100d616a41ad88b707aa0da44534b2d965a223a872cc7920d92cb65968b55117e01bc03590e5049a09b413a889721d3224c873c17103694396026804f00a219a433790cd006a2cb42d483ef09ca22bc2368b55117e438e5b78684a1af2d5445f85a711760e0c45385fb072a174c31990d6a1c311ac27e8b55117e169c45d867100e201bc3428ba5103e2094043808d149e272444b90710d4e0a9c30b822302e2195c44986330bfa175286fc2af1b312cb63518b2d116e2d5445f90d58c322ef2596c8b716aa22fc038806f00d600cc01a86010bea180c45388bb1126431c59686570bbe17740d981af07ae05ec8658285096e1ba2866c6a3009a014486a90cd218e2ed42c2856aa19b2d5445f90cd116e151445d90dd9ab6301a86dca1f1aad4366338866304fe0912866cb55117e1514038806f009e01442d390d9117618fc364884314f61a042fd88a7219a195a86cc5a71aa5435e038806f006a39f42de8656a1ab2d545c888bea1a72d5445f807100de01ac2fa865707b6177445d50d18d4e433e268860f0d914336038806b0b5216f470583d6a18f00cc01a85a70c6135366a686a69e373c6c2284d638dd6108c653c7ab08a1032606485729833400440f4b5596aa22dc2d38c19114e01c403585a900a20ea41eb85bd194d33763648cd39086326c5e14c1996aa22dc2d3807100de013c0288c1911661b846104c1996aa22dc2d38ca70b7e22ec60c807100de01ac1ca8cd30cb61a3c0da88930c6a2f042ff8cdc99a72d5445b85a719a5329e038806f009e01445d44b5596aa30f460c4c7f88d234725aac5af183200d463f84bb114e39f42fb8b55117531fe2d7807100d600d48658b55117617dc63f88a696ab16bc60c866300de01ac5e985df0bba2d544498d630d1e06ca5e9c07100de00cc01a8ca717a531fe63f835b07ad42f625d80a4983319bc2468c1911561274038806f009e014485e88b70b4e16f45d450bd8cc619bc2468c19115612741aa8697049a410c37088b30daa230c371849f0c3233bc46188a30cd2013c02680330062014403a809b111e3b2c170815705562644655900da01a0c5a60cd043091a) (ReplayFast.packedGroup 6 0x144027804d0bc63b2c43988bf04da32e254ac06f00da09fc176834290a30144027804d0bc63b2c43988bf171a223a2f1c873117e178c40f8685180e37c445d45e38852228c2f18793913609e46d5889e8d6721cc45f8429114601bc03586030bea33d22f1c04d009e014435988c3018222cc54a84f7115e293c43988bf0852228c03682270bc61a7c1818b5517fa180c1538adb1125178e3c988ab009a013c02886b3118603044598a9509ee22bc2378a4f10e622fc21488a30b5e1374038806f00da01ac01980350c622ff41538b550c0617d444988bb050a06cc56d86570bc6214433a4b558d66230c30c8873177a22fa54aca4f0d66351446147938d66230c06088b30a0e351c43988bf018222cc35988c30a0e10a4451806f00da227c15b8793068609346a486848f27030445982e315611ace21488a30b5e1e4c54a86b318e12a5621488a3059a16bc3c986dd0d892146027804d03da2142359c69d0d66313a439cb7716aa22ac2468429114616bc0188035175e19dc5e98873187a1b8c54a4c3d894a127c2388388981301bc036804f009a0d2c636834c8e8708bc3a1819697a710a445186e3175e2ddc4538429114636fc449860518792ebe5bb88a7117617dc61e8b77114e16bc21488a316aa22ac5d78395018222cc2a68051009a15ac246804f006200d44398bd3071211c41a8849f152a198427288af180b11b45c14bd3894a12743328a95952a027a439c00908e621ca5ddc009013d2ebe21486e311452dde5aa88ab1bc62d5445584bb085235dc4514b5588520304459806116aa230c30c85070d4e20d441788390fc2287c687854d1562305c2b98e9d1d5e2fdc71f4b558852228c36c8051009e01346928ecb180a01bc0368b55049a0a0444d888f175a1d544d08cf896ab2eec1a649f5999a1b2a215c5070d4d10a621584290c6616bc5e947b58a9a11a42838d3e885710a42158d528de710242018578885722fc5aa84290c6610ac45f807100de2ddc32b442b89ba180c4fa442996aa030445985af09ba10a437988bf0c0617d43008b91112622ec3da88a70cf6060444784c30bde09cc215838f078e1a14251881d15d23652379cb5508520304459854d009e01340288c090fd6224c30288a7175e3b2c37988ab09761b2483788411186323652790808de72d542148c090fd6224c30288a700a2013c0268baf1d96223c06088b30a9a3f54046850711861bcc8374baf8cf20304459854d04fa1a4c43686d5111e2ebc4554c0996aa19e406088b3085215342d78033117617e42fb8893114e30246f188ab02f6304436a888f175f230c0ab850715551e2e3f0906c885303044598429117e1e2c3404429818222cc214889f16aa07cc171804f009a014433c8c8d1156412c421875915da3a840538a63048a3b2c1268baea09703045e088b29ed709948254c8d96aa07cc33c80c1116613742a686c91082293c85986750d3a323264fc46f115d10a606088b3085222ec2a68c9f0da1323687888c2985707b47b5442996aa10a444987eb185622fa214cb550b5e00cc0c686cb1086210453d8a4f191a43bc45f8429118618644c886a9112e0a9c13e8177043943c606088b3009e0134028869f115e13dc6a244298d96210c53d90ef085222fa877c2711ec143ae12b85f90baa3efe3fd876b1f513de636880ad187f210c5768e92885301c403786d50cba185c2144c3b9a0219d25aac5af00e201bc019803516aa18cc61f8c3b117d34f627b8afb185130fe44d825b1f7d30a62a48af296ab226c17286cb11360b944218ca116a92e2e060854d11652d564478259137527fe626888e8f972bb44218af4877715344dd8c891c5d03066148d3d018222ac1dd88a7096e2e421ddc3bb113d144e07f8316877730a469e83bb1716230c61f80c10ade0184027804d00a2223c1398685103e20744138829149e287c4d08a890dee1b2436587c113fe157c2ab82e3181a343445787cb0e9e2d5487586ab0812144c7bc810301fe43b659381d4a1d71a7c6fb4b558d3e0eec461881d143e1b2c172889b111e09cc3cf82a716a930fe5c58c290776230c030804f009a01443198c3f0d3e22bc31b86e1117e43ac2ab888f04e61a143cf881f103a0ab45278a1f0d4e1b3428086eb181943ae038806f218530fe6148d3d17160304455888f04e61a1440e89a109ba18d44ff88bb187e226c33d90b30ce930fe1728c3e9e3b11b42ab8b749b9303ac5a649ff83e627fa5c5cb8b185130fe0568261045930a661480c111560eec461807100de01b478e85a1097212dc2a288bf114e30fc45190d3103e20745278a1f0d921b3431982e30cb20d2430b8dc8987f01c40368c290b4203044558f1d097222fc447854500de09cc342881d143e30fa614c0c11156146461450e18d9a435e09684b09b570bb46d550d380de01ac027804d00a21a0434285fb0c02181c12688bb116e224c5a481b5113605c412a8eca9c0f0ab4655c5110d550d96287836509052fb612d82309703061c1204b79903e2dae30c8b78818332ac038806f00da2dac2d08545187e0144026807100da32ac5b585a10ada15141dd88c31e3a11a4447884310821f845768a7b149e313425884ad11360e3c06084bd114e2dd445d8bed0d52381c7b188a2818311a4447847900e201ac45f84c50d0a03045c0848696d7)) (q (ReplayFast.packedGroup 6 0x22fc3f58ecb0062223c04f800900e631b44ff897b0cc22cb2636c051009e01343f58ecb05160a0c451889b17160aac61bc2e513da2bca596c0c11166013c2ec877100de01ac0d9818b18ca09141718ab11082298652786a7165a227a3f5c06d116e01bc03587ea92f7223c06088b3010e01b445b86b1117e26bc45387711176137401881fb013e3b4c23986750cf2226c129839507762e8444f82e320cd1ac606088b3009e013401880510d623b2c4478b8d186e207c40e8a4f143e37a44578a61013e3b4c03b86a9054e227c34f897b053e30f62a28bd385c61b32530c04d009e014406088b3111e1ac47658b8d103e293c6f488af08de01b445b8c370cfe128c61e849e9307154456846b180da22dc06088b30bb205c44c1886f17a61dc445d8d3914c2223c340881f149e1ac4043882715121aa4153821d049a09ec142889b1146313e0ab8cfe8d63127c11184f1054e1ac25e9c0c100da22dc33f8bd3187b0e0c2634bd380da22dc2ec817109ba17224c1c06d116e0df42ec84dd130601b445b837d08e230f4251800917a530f603688b706fa176426e85c9111e34dc61bcc37106a29ec5c64c3789e21a9a5e9c031013d2f36263849c8ee342cc3b849ff913e07dc67747718ee2227a3f5c17117991dc606087710bb21fac4ff88bf098e2e424ffc06d116e12344ff84a306fa33ba4ffc06d116e00c44ff84991886027a4ffc6770062288c04f47eb8012030445987710bb201b445b804f009a01442b583a30a9a2cb45e988af08da30dc45f87eb1cb2226c31986c910862bb44ff4c37818222cc2a688a70d4e20d441c8aed14f6343c3408c3709592f4e028803510952cb606088b3009e013402884f109ee22bc4bdc69f1b911dc62ec806d116e03044598061009e013402889af07062cb445f8c43071e223c7658d13171a207c40e8a4f21be287c574854d0d4e2ac44c884b51c5e142c09687748bb301b445b80c11166013c0268051006a224c2ec877111762f4c45f8607114e0e0c596838f073a223c1f78fa7103e20745278ae90d4e365427884f7094622bc4bd8c6509c925ee060804d0066014401a869f0ad625ec2734bd3912617643b888bb17a6226c7b188a30f370304459867700da22dc4d7889309ba013c0268051111e09bc0ab854d187a285c1d18cef0bd211cc31986750d92211c687879b0ae530f6449806d116e26bc453888f003a123406088b309ba0134004837d08e202d473684a314c6021c17180d31afa2ac25e9c5d911261dc445d8227171619dc26e804f17a610a6319842897a7224c364884319422bb4447825d175f21cc7174bab85ca3aa23b8c06d116e17f42ff88bf135e229a2ecc5d9117e1dc445d80c111661a045bbc81d16c3287c5aac63517811e6e27b889f0d3e22ba3b8c5d9117e01b445b84dd0ee229843cd8a1703da2a561be8e6c94c30bac5b0479b8cf622fc26e8675113e0304459804f009a014434f88af09ee2d823b8c5d9117e224c44d825f0d06207c52786a7018222cc286850b117e224c44d825f0d06207450f8e2d00c2412c345c6371351176644984dd009e1dc42ec88bb0cee1a2c1c785ef0f360612439c4a918991e6e03688b70cee13742f48633018222cc4d788a7111e00745e088431ec61d1c451826f032d1a2e44987710bb222ec03688b7018222cc4d788a7111e00742a6868b077e0d8c3cd889b04ba38bc53087c28f37137403688b70b8a19dc44780c11166013c02680511ec6228c3cd86330c822f04349884104fa293c4c88eca8f3709bc06088b302ae01b445b89af114e007424680511cb20e8c238819709461d2c0438a8901a51a2e06088b30a9a01843cd8799149e287c5748bc1156238bc25a82e3025a226c053870d1981176603688b7135e229c1ca85cf111e01c4037868b10e6228c3718f630d26196c44d824d0c6602b42ec8fcf0ff521ce03688b7135e229c447848d018222cc1378157072a00742a68af70fb61c943cc857301a60efc1758f4a8d1701c4037804f00a21a2c6104771818222cc03688b7135e229c44787711e1e22ec34c86970dc619e42a683951146226c5798a071c5d1dc6038806f009e01443b888a30dc635546104771818222cc126889300da22dc4d788a7111e00740ab8771112e09f444d87790e4a214650f8af48ef302b40684771911e03044598157049a01b445b89af114e224c00e848d132220d439480d3010e42d2359cca104a208ba2f1c2c30d8515a63b882b4885306142f543b996d63cf2175c0c11166013c02680510a0e13dc64f88aa815317d486a405f80be1a22036c873117e214440e89a100da17d435988bb1136223c6898bd080db21444128749103e2a4c028804f009a178c7658873117e0184447826d00da224c7f68c1904062eb420380890ad101b6028804f009a178c765888f018222cc42888271a1e20745748a1f103e293c2148061113e01b44618e35015201242a88a791d3a1b2428584310e121de471782ea815321cc45f8051009e01342f18ecb018222cc447826d10a2207c527806d118638d44138d0f151220744d08a1f0852228c03080a90c3e00bc37587af131605342a985770d9a114476283b9183102a606088b31c6a09b4030879f0d4e142c15386eb152a226c054898a80db223c21488a300de01b415e8a9511362eac428881d1342) (q (ReplayFast.packedGroup 6 0x27fc03688b70062230c0378beb117d01be43787930062230c03688b709ba12342e283630d0a207c5128a9317ba01bc2788b848f2701b464988b680df0144027804d00d63b2c03688b70b86200a01ac72f0f7500c60188617006a01bc4554703857a405a25fc5071d01030643788a300de31b2038c18b036501be0188617018222cc038806f0cae18cc7348bc0806b00d4453806d116e137456042eb8706128a035c2eb097e22fc03588930e0609c44514703897e22fc175870300d70bac126806d116e01bc03590e68e07224c12f8792897f030445984bf1146349446187030f622ba42a6806d116e00d445389af115611a43f5804f0f363a4c053889e8f3701b445b8035114e26bc45582eb08d21fac44980c11166137433b888f04de3134451889b1a4a230c7498507014e2ec436682e314850bae03688b7006a229c06088b309ba0bac451879b135e349445588c30e0611a43d88a1f15d22e2c25688bb071e19dc60985e8917701b445b8035114e1e6c17588a31a4a230c38187b115d226bc4558b8b1d26029c23487eb009e227e0c3888f189a30723cdc035114e01b445b8b9707061e6a44bc5fd17850bae25f88bf05d6227c46142eb85d6198433384bf117e225c45584690d0a207c5128b9706c62e1424384f1010e2fec03688b70b862f9a175c2eb10df225c45542eb80da22dc26e8b2d018222cc25f88bf0d0a207c51288bb118601b445b8035114e1374027804d00a20d8c1bb8b8510de13cc17548bb897e22fc44fc685103e2894381c0310c2e00d4453806d116e13742e28703070622aa25fc4bf113601b445b8035114e26bc4558469111e227c4618b8b18921c0a44fc06d17d622da25fc4bf112f01b445b8035114e0e0c5cb44bf897e1e6e45f80c1006a229c2618a12897f07b403688b7006a229c06088b3135e19e4455888f02ae12fc3ef87e10e062fac461470380da22dc06088b309ba00c4283861718b62e1225fc0c111661374027804d00a22e2c2b9850709e6230c175c8af0d3630ea01ac0c1116601c40378bb5114612345c888bf0cae18cc01a82eb112e1fac449888f04de007484f870285d72ed445189ff113e2ed445184bf11860aac82d4035972222fc25f88c300622ed445180c11166227c4218759006a1a9428388ab05d6226c50b88970fd61e6c44985ff1175285e12781fe85d701b445b8b97097e230c06088b3006a141c455837d009a013c02884f7115e0bac5c888bf09ba19e450b8d790ce900d644f8841149e2e4445f8bb5114612fc461803516b6298444b489f891a01bc0388c150cad00d65c888bf176a228c25f88c3149e2d6c44b87eb112617fc01a88ba8f372e4445f867700da22dc26e87eb097e230c5da88a3172e0eac027805106fa0e8c3cd8061830a17ba01ac4bf118600c430e848d018222cc5da88a3149e2d6c44b806f00e2195c31980610d560a9c156889f0dd607bc4478157006a1c943948a1f0fbe1b2c2a58c0c866f021c245403580c212fc46180310c3a1c1c38f8b91117e19dc44b87eb112613745cb83ab009e00d400e80d3010e087c04a827d08f2061419b8386972312fc33f80c1176a1234038806f0dd2197225fcbdd00da22dc5f5848d075612fc5f388bf01822ea460444bf809e01340288ecb176a228c03688b717d622fc1338c9f0d02207c5498bdd018212345cb83ab172212fc24a8803900607fa64fc06d116e2fac45f80c111662ed4451848d09ba01c4037804f009a01443038657112618cc5728ecb04ce36b2604c4bf17212f5e0a78bd6976b123460486e31769324e26e848d0b8d323e2a484f70ae130266048c6d891a230c038806f0dba1972632cbb70aa63432604cc09117d30560608c131165302606088b321a6207450f8c1500612f8e00e826f03351ede046825317aa1edc1014b9780da22dc26e8b2d891a17124bdc4b5140e2ac239ac1750b95123603688b70c2e188c24645d983da431c01c448d918600c606088b3006222fc24688ab0a0e01c403586a70f6a2e4441a838f097e1f8478583d6806300c44bd82871ec61b8c604403397622f02018cb2d172e20d453d8d0b172e20e4687882f0f0e287c41a8aed0fc2030445988a312f607ec2ec848d1156141c35184dd009e0134019803100a22f8c632889b04fa11a42428087043e0b7463686751a0222bc2a38ea50ae63d040ab814f01221cd406b4c6d818222cc14b90af14c5319606088b311462e5c428882e97c70304459867915ea226a5cbc0c11166123421588aa965b25ec12688a300da22dc037806b165a22fc13890e8965b228c530c7eb112609bc44749ff84ca223a4bdc97b091a22ac06088b30a0e1f8441a86a692f70144027804d1d96123445580c11166141c5cb47718a0e33b22ecc48d115603044598507009e013402885d9117e2f8c765889f03e6226c12a8cec8d63023412982008bb32f8c35880c111661234455850700da22dc26e804f009a01447658c93111e02342e483631d06223c24688ab00a2013c02685d91d951ac624688ab018222cc283804f009a01443f58ecb0d4e20d43ac888f0bb32eb41298c8e891b0304459806d116e1ac445f89af114e1764447804f091a1dc445d806f00d625ec1ca90b309460df4632854d18da27fc0d98cef031619e459680a7096a29843df497b80a2013c02685d90d62) (ReplayFast.packedGroup 6 0x8828b8c5a70bd145be0b68224a2db169c2f5516b906a406a8b4c1cb0309459e2d5882aa2cb09ac8b1c603077145862d3806ca2bf169c6f8515d827e339a8adc019049521c65ad88350eb221c2090c12122b32edc39880d6a2af0aac66b8b5aa2ab1e1c30784d0a2a71d4c834409f8942220404f514f8b0a453a8a8c39d1325453e2bf849ca29b1804344514b89e6284a8a4c2ab062d451e45b85ee930b169c4c2514584fe445a8a1c2ed053d45060c0827f227f22ec63a513d838e196289dc11102cd3a9e0a88ea6a2730bd402781ed04f20bcc5968246a26f18ec31e8b2ca26b196c32981bb03d544ce3a48b0703320f040e9844b0cb544c63a48198a247181c891512f83da09ec53e512d83da09ec88b4857823202821e1c3bf10ae0f0a895c043070a1272894c5ab002d449e5a580a1007a05da892ca4f1bd12a2e13a801d0d122a2c067512384ea017a890c5eb030601b288fc437074544760f58d9ca23711a45c146b58d6a1b6488d8349022a0a8414e8ca9026607dc28e80eea237107435a81bb158e010a451c6351145445e0c0867b048d0c1e2a68507222e1aac1838685103a209c50f8d0f195f32bc55843078a9a0c1c18891199a322ac288bc5070a9a20d4417883914f6287c687868515620c342b9511585960b240214f4585561e0441a8843062e26445ad8f4501fe3b3a889c2830049444625d910f85061a5a886c27b03da414a885d10b119a096c464510b84e609844874f778b4a3ddc2cd4e8d80323a32883cb3d220e1afc35e85351b19337631a8cdca2131b0435e91078c52363272dc5eb1cb617ba882c2a3027a03ba881c2bb0572010a880c2c721ff0b1402150fd8d821af41638a5aa1f70a4410e4ffb8db63fea68ec5571a3943e612b8fa8a1ef43d447785fd12dd43d62fa860311e105764b9860311e900c6018815c9fff00c47ff5035806240d2829c03120a541f6018907ca05b00c48164ffb80623fea7f3c0311fcd000601880008f7b00c43de4d8d8062363252dc03114b52bf60188afc94cf00c453342fd80620bf26a1c0311a8530060188c00800b00c400240078062001a430c03110c12ece0188bb2959700c45654d9b8062366a5bdc03116f52e6e0188b9a967b00c459e4b2f80622cba55dc031157529560188a54859f00c4167484f8062213a51cc031147120fe018883e935b00c44d649f1806227c24f4c03113d100960188024804f00c401349db8062276a021c031008543ce31d839f0a7943c684b8964a1d300c44598005000e006c29e50e78bea16ca86ac0310a4a148402150d3837a05ea85ac1bf044520660188007103142ce337841b083a128a84fc03102e22b942e4841b20a5422e33186651be1420651b9096a0eb00c483a506782360b7282dc1c1037e0892825c681104e343c40e8a1f103e293c2a684690a0e38d42b98b691d3a049c0ac50238ae23bdc78d501b8a0e351280bc03120451d6e320875aa00700c40038800917700c433d82470bde22ec2f54fab80e602ea380c1450e013e8e17289411b6e24c254bc2510bf216e43f287ef13ee26843a6875f0baa175c115822f032607fc1018431025a0c240808d0d152d3e8633386710bde222c0e681849dfb3bf42594f75893e128c25b83889ea700c4295852f00853d2e29084ec9e1715346954ed78062001400387e29d07046410f4e3f90861f7c2a685071c5a086c2b88da51316400c3754df180620e0c75a85c50b92220420e81bf0085378e2ff85d69b930a2c81f4dab8ce219bc0a18ed69b2f19dc2f5481583ee20526cac3a31b0f002405a4d1f8bea13cc2358d1e967f04ec59f4d7f8b3e19342ce4d7d89d2103c6bf4d7989fa1a9a6b4c60116e5354e2a286cc9a93038c1514d3f8bea241a69cc26111ed34de20381010e0a1e341b74d259c8e35aa68acafb1ad5344e07580569a17185c22586529a03141c2a68c8108d2210c42088470fc22bb45278d0f170a305c25686ab0ee60dac08083971e3533e632d86550896185c784857099eb3e2c677c03103520092667c0e700a533063538af915e5327e0be8b4299270fdc2284c8397ee15ca636c1571d823512633c83518b71fa42dd4c49830617aa623c633183930ee40888410da530766628d44982b20d43f48b729827141c5cb4c0d8c6a43aa604c3631bad2fee0568fa297d700c423184bd207e166c145802507ba0f6c1a78b3697cf0da46654bdd88d22d4a5dac4bd07a52ea623488fe972f3ee43534b91849e098c4704b8b807a150a59fc07b01d92cb601880051b0d1fd63fa895309fa25723cec79d0779298620783ee948f0d8c6b84a1382ae320c5c949ff82fa090a4f7c469203526be52389ba918700c40038005104522fe1ec83db08260e2a45dc14113b522de0e688b38062319a455c0d505491dd615587748deb096437a45f184a626ea2f6c0310216010a29ec5f10bd914e629c803f0a791dd61578774914f095c7d048a38bf6347244fc24f1ad1226e0f98f749127094c623415980ca0562447c2731a2921be3128f529007181c66747eb8c7a3eaa3cdc69d21151e4e13f8b3e89bb16f46cb448d87b210dc1ee40c180620014003888680df00c40028007105901b658f806a802701ec009406b80620014003887a80a323cc0c08974809f00c44f7404d9d42256a018c0c100a2013c026806b1d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4354781531180a620b402a827924dd4bbe237809d25dd114e37687af08a54c3e1358275118d114e1df83c107fe114a986d10322854c2e15c829ca613201430a530783de0a8a8a1c1f322854c1686a8f00a60743545a653019c1a2d6a97fc36100a94bf623488a6a5f70e544a752f9858a26b297bc2e305493efe7df8bc293a307dc4e852f58bc605cc4d652f389e24bc657d86caa5df435425149c383de270a976c47509d2139407183eb00854bae27883df09c920660028818a5d3092c41552e78ce60a9281dc1f32075482e28d920aa57b0bbc95e52e58c6a3c7e78f8bc0a5b714848fb49c381d64b6c4e152e383ee2b32970cd0d0e9e075a96fcb891ad54b761f68006971701045c552db89de103c9074e899d120a7296cc1bd05c14b5e2d48016a5ab28846b552d388ea001c07484eea5a330644b352cf927e0aac4844f438a3e16442c78f4300854b3683a81ef24ed4b2e2ca83488893116c22451afa2060a72580d10305412b4e5698b8481db03b48d78b01007a214a961d2c312154b263709260985719e461552c78ac6159400352c583de19d2961c94f12b623d44b9803711b94b0648b850712254afe0f7900aa57b07841a452bb8cda09ec10f52b983d209fc1a152b7a4f62ff295ac6191255477e04391dea567102435452b18cc219b464f4df59bea244a2f9c67b0be54abe74586c8a1ff1b0c1bc90fea55b2f4446b52ab923a0b9449f52a992762bcc48c52a7a0221b22952d07911994a8e2348b749e3f3c7c42152a183d6196294fc63511e14a762348e5ea537094494cc01d015a1d0a6eec6e71bb94a5e49e82e51235334e48c893b05ca334a94ac2e52527186449d5291870a47da947c1ef250d4a3633284e4a517375c4c48bfca51303a42b284e6a50f41d414e40818cda0202942c18304854a0e93486a6a50311bc918917b185a49fe02d91aea4fb499405a527b931216ca93cc957248b49144bb52778142088a040c67309da1d04040527591f22d6c4905273960e2842938d25111f149be4598b2d04813a2e31a892c9437286c745526d810e088a8f2d1e5108549ae2a28d60a4ab11dc92a5269926249269248928a4cb050c932526785ca2482932c13b09cd49862b2926109cd498e5e08928a4c304cc2d0525f802e0064159525d8a9a24a292dc1ed04f6087292cc96915c6251a92bcc4d11b14956339866522b5494e4a9890314ca2352928c2ab1241493e1ca8de2a49b24445ba891a90cf045c433524b9c9222c2924c5071249273e4e788f8807700ec0818d34a3af475c4865247852221da922c50712d1490e12a826d119149064ad890b14ca237291fc07b002d48f60b6821ca47701cc00b4f6f88d23dba91cc441185948de49082e5121948d60b08f36a46743ac7af523189ca48ac276522f92ee2dd44a7522d802e0912915c13f235d48a60bb85d8a44f18f40f091b2a43b287c61a516ba43a45aa912c4a71021488e5b9892a831306240e851e599364792910cf0507121064272521f800a03b290ec7e91bad486e6a2892aa4330a1c10f44498ac6112290bc1f3242b19e433a521383e60a8a85fc1f3217d47be15c91eea3f705148fd52119216247c2f888dca3ef07bc8fb520fa0ea0a8a906c929121a23e4491892d119615347e642cf8db20b3a905c51f00854826234895aa40f046408d8222a3fb016c8fe520584f64742901c0ad11950cae04084ee86530ca419585a2a35307b48d45201828204f402981f5010947fe88a821ea27b073c89e51fd80ba0c0a8fdc05b027a30b427751c383ce470a8fcc619233547de83a8222a3eb096c34151f39232098446b51f1993a35aa8f7c1e7038547b634f89c323a613928f5c005087e431634f8477218947a6330917a996b07c465a51e7978625da8f2cbc31259478e2068351070d478679d8042a3bf445411151dd812e02128edcd6b072a327460f51d9a34a24844868923125a238c45388caa3af469462688caa3ab35ac49e51d3985a0d4402b51d183da08828e7c635120d328e48f890b12ee237431a85f119461b4a8e6c6e31ca146ee02d91baa347468c42151cb869e0e8a8e4c63512ed260600b803892fb25f448e824f127d25f64be8980a38f07b459051c5872a446a8e1c6dd0cb146be03a91aea383016402e856aa37f00fc02082dca37b24ec1558904958b2b145b951bb828a04f48dccc2d09cd46de0b18042a36b442c3414cd392de334c6b549cf925e24944e788caa3671b9c32c51b1828a04f4273c4e70cd613aa8b2c93111c6459449551af821603b28d6c4410cb146ae66e8976807700ec34051a9a22a469e13c821ca34b11a4492518da31a25528d1c7e91936375c8cf51a18fd2326c2dc919f92de2ad44a4519d943e35ac8ca86cca33718d44b7504b860e412a8ccc28904392a5e4b988c112ee23d448f8a971215465e2a6896ca32b15344b451938a9a25aa8c8cb0b0d99463e2a68966a31b141c4b3518b879e46262098386a30f35ac060440188023b0a8c2d0751a91460e0e58300817704ec03d80baa30325dc27e8960a2ff0e5423483bd0f421cea791c1f70549270e23b89c2909f1b7c791884e9e8f1b9c7a3517d882610642d249d385a6274a839c1ef20e521ce3df876310e545ee2378f0122f330b42764c1b8946021c60d517786e60f5c2058360a2eb12dc8af51738ce2) (ReplayFast.packedGroup 6 0x1452a08d1a511f22434465881104a602b46f349af811a094c4d75409a81224b2740c2531d01502649491a527d3153472f51d98dc629640f4828b1bb2198c33293e909ca13a43578ca9185a0d342e2810d15953a0e4988e83114e5024370928b1a52009c8ec940f82e20a24a06c1b50362077c0c553f3919222349f9540b85ca4fce12793f28213168408484e6a8133a0c370928b2796424c49691a51246238c74594078bfe4f4aa02c6610cca198c27484ef2416478ca01c6270b8950069fb8259118d4f2e490892511f2243466188caa767231c44693f29d0724c44968e83125215349e58a07243d4ec67dc8b5a9d07229c1d59401124a24a493491a5276609f40f693b11d1a3a0c3349402a767153449091a5113a362c42188470fc22bb468793b3170a12b43b983ff072e408a741ce8309d1500e5d893caa80324944949269124223e42a68fd511954a2e37084bd19ea1a62850c36925152fae1c7844b07a5229e9d486e1214224944538beb050e0a2c49591a511f2238c46593ff8022248a9fec90711e2236401b894a914f4ea485089250dc2229c33c827d050624ac8d288f911c6232c0088fc31245229e9d490a1124a24ac8d2890d124224b446588a7124612f467a48a786d20e544538bd511c61efc1448a2514ca23e27e3c4bd1292235c1ca8fc7137533d637084630b46166c08a816500b6016467a8c209a1711a440887630fe626ec6858910a1434ea4496892b234a1b8434c84bd1246232c9fe90a112194ff62fb8bfb872a2fea9fdc1e9036a434c0bd834d037e385a535c1e90366062c0e681cb0cb6165c1a5476794d61d9a9fcc8cf19c711a46718d0aa7ef093c12988cc9d0713bc5c5840f20ce3a0c2a153a992624e4c9d4882ea7eb27844aa53f38e2a3d129f8c265011a2e7e5cf8f44a7634fbc10f8221237e4ec28bfc1bd0085342e2348713137a0da42fb8ae322fe16cc3198d0aa7df01d408580a0938f271c10f53ed926623340468e96a7d73dac47c4c0d92ce23b449c8c0d122d4fa69f393e90a854f9e20e93e6a7d3046c08a834ca7cf105432e52618bfe23ba5eec90711fe24145ee88fc89d70434089835d09d610d42d04e958d36350c9df8d8c930311d44c04c33985e147434d8e951472275c20b926118654f961ab801aa7c731e424153a78d361b5c28e8c2f0d7a3634208841724c24e9a9efd3df04394f8634d86d513a626b488453df80ee0282756c2e31d594f76128826911914f6e0e5818aa74b4e9446e53d988de146425c849ca7af44549bb834695b32b642e953d583da00e29e9cce315c54f4691d8876a79f06dc0dc8222a73300149cc4d1197aa02b412e8d10a53723a448988ff25362342561c369043e021c5614af1872a2bc29e6c54d1c5d48b60f6913924594f2e31a9262a79318641b4927b20354f1e5b98954a78b2b8c4e488450d954f0e4f0892aa78306dc0de8348a77f18b429386bca77b094448453bb815a4ee612e822ea76f05cc2e553b5926a23ec5d688cca40b05c490253b3924a469424253b1837a4ebe0868042a1cf101487353ad82da496a9d5d20b09d14ea68d28b6ca3ff0a148ff53a7807e107461953a592b62e5448553a3840623e29d0c40f09dd4e7e55a8922a73b26b43158fe8982711a4609535791724d5c452539b837e47da9ccc0071015313e49d89671232313c46b5397928225b448f8c4f11b9487e4968923234a2dd25f4d21f000e2fa29cac63313c1488e911881ea72749a490d539182c616829c7c9772546256a977c03d25dd4e36333821ea717001c002800aa71348c481553879086328437a5385984635aa9c1c2a70d894e0647c826d11954dfe00f89248faf24f413389068a2b00bc3eb85149d1b11d423b8e8ca6fb0954116537b8a161a9a9bcc50d05ce39ea9bbc1110226087a9bac51b08ba166a9b9c69f257d4c7e2788d449d1f051474750a3a1464c7a9b3c25126cd4dc65b587f28df70ae4881920b0df530ce2728c3309d54dbe4078dd2a6db1a6c2918b3d0d7a2aec5cd810d22f640aa79ec0031e794dae23489129edb001c7b65369a2060bbc1a45367a63e000e546800283570a140b681aaa6cb321c0fb8674a6c711bc24e5361a18a002a9afc54d128d4d7603480650af14d6e50f92aea6b303fc834535780d2018c1ca83c0a6ab07a414286e7222a0d129a9c50b0c3e1a9a9a8c2bf02da07bc10e534f80ae0fba9a6c6e715bd4d2e373816115bd4d260058507103546160f7918500854cbe3d5932ea68f022c0665345906a4ccc7a247a5805e1bac3d787a4a68718e41cb85d28f4b262c22887a4a6830be417b8818a65f262c228814f0ae9262630f932f131210aa99fc06500ce0c6a801c00520054cf62b98571024e34343d4845106d6100c2d9533b9b1a1b0a99cc7a908a14cde2a8855313161bac99ac50d055a1aaa873c4090b65144e41486f7103e293c15685130d5540e65278a8d0c3e40e48734cab855e32aa999ce0721354cc62888fb30d554cbe1b5861f0b654cb65b5931ea6570af4362532985520c5a993ce010d854c9636d86c4826704cc084c10902c94c8e3c7836ca64314647d6531f8fe62f0a911ca8d24454bae4028a4f1a8a4bac4f0531d814e290a98dd1390489443688691bf24b54c66138827311894c5e04d902aa62b016c2b2835ca6271cb44224f03a606)) (q (ReplayFast.packedGroup 6 0x4b5c98389c320ea382c22f83d69d9f41f43128760930319e413e81ef0d3e3a5490b8edb13013a56144909e9a8707bc34f8e950586350c35c852925ea274493b4d438bc618b431791848f834cf4a2f87c1120e25a449e84691a8625dc93c8b5b105e29c476747c18c6a1f02767c54d0a0e2d6c7ea8835105e20e45768a1f1a1e3a84579918b1c9234ba3e0d46910861f045e089388f8351a4421883528be4cf4a30890311621f0410d898b1a8625b45ad89911c0e3b3aa37c28d0d255186a349460a8db19e40f98242a8d732847d454699d22517aa33c0e919cd3cae1558f2aa8bf4cf4a2f8956a8cb1a7c90b82831d19517e47f893512a6517ca30c84316a9517e31a8c9b12a615346a1895b178221044238a4f1a1e2d6c71a850b28be23a4a2d85ff11a2055c2bb87a5084a176aa2fcd4312b62f044208a4f16b6142c71a85af28b6063464d88a90cfe1bac3ff860d8c1a51761ca8a84a8b7153466e54598a124e760a98572986319e40f98c30a5f31a7c35e92f90d7d4cf633f8d8f0d3e4cf436a939d1fcd4cf6a32933d28b1514672f8976a67b517499e893b12ce463c8c68fd511ad4cf6234867f1b1e4cf44b488b112720aaca05891728c2514430c8bfd106a1fa46e988ed0a8a0a0c34f8e8d28b54cf62348507267a4ec449e533d8a0e517c4508d01267a2f02a32c895120e23fc4818905121634048e78bc0a8c70da42fb85b8a8c32d6c41a87e1172a235299ec54d190211a47558b830e2a2db42e887df0fca4cf2a2fc50708d24ec2a2ec95728be2552a28d451055651746ab545f92a624d431a82ab1782517657c8bfca8a3514449c545b89e2139431a83df13bd51664bb895b28af465c94e54558c32304aa29cd510d5151464509450a78b255c49a8955122618d44a182e50bee4f12a28cd0116a9513e34f80e909d21d5c151544d92a624d44ad891319b62bd29ebc4bd0d31411617e85650ac6411414386e50d32161c2c193d703c20d2c0e7865aa7af18fc18193d6a08b0a1c37286791e6207b489c82430b0e4114937544ba22a0d32741c8f912420bf4a2585630dc2511c6948923004e3a0aa25c2fd124a158c2a293e1125a24ac44e8931288e248c9518c810bee51263df8aed0a1e0e4c527884326661b32a23c6e1097a118c34c90351f15511625e86969b1f363c4974b058a0e28945278b05210951060b8940c9b1f363c17e86e328822854486544397622d52a20d1a50a8a50fe82388caa7af1b8c1438a050ca6199c31293d71595363e17e943f11f251044928929234a47046c78a63014e337c7505441921a24a449091a505fa15149f0926918c6232aa1fd409125d50f61458698a877281c9515439897a1b8434c84630cba171c0db9429834e05d2a04c92d285250242b185650a8a469476b9439124a50d4a1d5439924a07eca1c869b0a3a1b5c35e86c103820b5c089943d1246185c4928d4312563a2c5f3543d8dae3e22a1cd439287747144915439924224c458886171f722642a1bc6910d3219e41464f89897a3e22a1ac4bd08c63724a19c0251f154fee14593fb1b912c463708463162150c60ef86549c231b8c14581e91b6a15ac0a28e109adb196c6b686549d833b043534c7998f22e4aa17c005000e205aa16c2651191410e4888ce31231350e36a8d4320864792a15cd0f177150a617e892ea84f06f42e64abf88be2afaa12c08f0a1212129f8c2ab27e1508e2fd8ae2a2bb05148ae46b58d6a3732a10c5f715c54bb634f92eca83f1a7c971485d858221725a0c6db13a62dec884484f8dbe213c5a08a388f4b39243d2541d84a62eb2811ce492045393e31b8e4ea53717dc94d53fb8dce4fea755c3971d5548b613c922c8df71b9c37d52e180ce4b8287fc69d21fd3efe1318fbea8230bbc14e4f438a363d0a545c60715151aee2348d2a8d6b1aec35a502185024082a00c2ef257d4b4e34f92d2a623015c988528f80824a3a940c49b2501495623a92548f7b1a6c3de41ab83c606aa942c67b2509461634f9184a38718ac8e151eba3d63092856c5f50d053d2e2378f4a976b118c5da485d83da42b2198c33110b94eae1829400a6c7148c9b152b185e64ac24e8c69f13a10b3e34d82ce92fb07ec4be51c784f2471a9d3c4430745261633d8984a22319e488845e38d3a178a1f2c3f907c9422624d908890df169c437481583de20527ffc1c11ffd495e03280670639462e2a79041829e15ca619c6230d79005e00c8017048d229e92b891a89d71a6c28e93a7185e1af40e08c331b2213ac16b42fd914e20fc9f086d50d360bf428e8c2f0d7a36442758aba85fb229c36a93ab0cf21a4417e8d438daa1a6c6a1862323ca1af42d489ad037a06e42e6918b0cb90bf645386d5275619e4349824d27c21a6c17e84f10a522aec35f82a7124a23e482088ca93df0b944f753bf8cba34c423253ab914e20fc9d542fd8daa1a6c35e82fd0d822aec314866508ea043434986910716139c1ae84c10d5e10f421a8cef07ad4eae4948f0ba34a24844658f0b1219479634d93bf0c462bf2741c92d281e243447182e50bfe47946b548a7914e3a0ca08828728121b9452486990cc619943338661097a4eac88a851b09ca478ca0dc4110b894eae10e821f02e64fbc9d554199c8e2f02a0bc17124b5505620c85c4a8233a0c7b19410a8274fa446a4515880a) (ReplayFast.packedGroup 6 0x1d9297ec06f285e4e2c0608f5f1d724bf480152559ff61a7c370828d211a50dc34986630cca199ca0280e3159627a42e292d923c60a74272858d2279476e167869f0dc2009ca07908d03be2af48ad851f01c60d728adc1df1596010ca18816f116e06ba846c06f11864e2c7af8eb919863b2a566c2cf0dc2016c02c80e9280a1a44a0d863f0a3e1634565865294df0b3c3708679211a476c2a285630aca1fdc17b8acd14de4952566c1f30cf21a7c566915a8fef1fdc9c551db859e1b8433c908d25f2476c02e845b226a1104084851b0a3e482c565865d036e17344f4926f86aa0e1a8edc2cf25f21b8433c908d24de0b8c17b80c1285e400c2ff91daa4df19e434f941f22b602d492a47f7a85e030499e9002884f256c4bb88c1129e472447a88dd08d20e542ff801d183e2b643fb87f9084e15843d0845283b307649b44f318dca3cc417682810b0e0d2ca3681c524dd529e0f98679050630c40278244a94b004c27454a3804e06d2a50d4030b8a1044021549f811a02b4a4ec01d17dd4b5e0b992cca2b707cc90b85a925ae456a944c127062d102e074869f08164a22a0dc0e90d3e4a24274931523c619bca0d440b8b3a102c98a52f981d21a7c617c2f919cd105e34f86d70a3a30bc97c8703058e440420b89d70b424a240b2549ba7de088a6b9c93512b635cc47f4c8790ee19d464391269b6f07841798db6a93317e49b340a58d3e07dc07580850546045c05254978fe6307aa4ac8b51351524e485891f283a2372501c28b1405103e34f805b00b203a402992d3081e2c0235ac6d90d69524617f926ea91f077c0be81b2a91b210ca45cc9b1509518e4bb946312e55226338824aa90f07bc34f8d4924ed521610a82a2a8eb141ca3a54838cba194c0e481eaa1d743ac4a4548192d2493c47650eb929618d447390eb122151fe36a92f91fce14a455d4f659eca3d1254bc95b12e6253c1b48a96a8fb1aac3548619231951ee0ef81b2a8eb406ca3a893aa8f305eca0654779ed2307aa3ac6a716b651ce30c8904a8cb1b54849545b9aae4a5c36649ed91a2256c47f82ab13d950069d59400a8ab072c14e5443923e2d6c47b5267a4ce08b2a09c9fd009e298aa00c2e519614fa608c80a494c313bc53084e8a4f30b948f849ff83e60bdc4ff51f1a3e2307a929c93d11f64d9c47251d9849e08b28ccc577154f2a9c6ab4a4b91ee246c4648d5714962eb27d8ccdd12793dce0b785c69d5b07041704db786960d1408981669b1f07bc15b828728d12b0e33286928f834b840c942cf859e1f04143867f1b1e07bc15b821f0d3e20fe9f782a287f317dc56142cf859e1f0441f83f912ae25a44b7945512ed0fe63e0883f059e19fc6c78db707f2007c4a9895511d217e4a2d43f988d23ab448188b112ce25b448b863510221c4c32f8b6d0ec61efc396875f0f62278492988d507f2094c0568c4d1376389c7d84ead88d24fa26dbcf630f811ad635a8702859f1f0433f8d8f0d3e0b3c6db82b702e62814371866328024c1c8c280eb0c4a2d142e2865306f6015c31f49b38a0e153436689b3182d0b3e3e08f63059e3dcc756895712a623fc474891316aa09442a688431cbe328464d84a915093ab67b184691d5a240c4768917102209443b1822f1eb702b446a4ead88d23d8c7568f5b1172241c48d8e691782368c7dc870c9eb73d8c7568f5b2332231c2a680ad187d4666283846916da1ec45ca9412a04313043484f738f820b3c70891d89eb7141c3718f630c6a2f04a2188430cc61f8481086929d5b11a48cb891f0e761f1462688dc987f30fc6ab4c138fc22e524c0c17123311e161728e2d15e6262c99b86eb1076055415687848f831f044c093e11ee6304c4ab895312aa256c47485f9158a2d52609cf7313021f049f08ead1eb6304c49e896f24f2246a609cc1318193d6e8e48f5aa83324ec48c8973231e51cc46b4ead8f824f842348f7313023ab4a0c8c1312da23b4996c5f926593dce4c087c127c23dcc4ab88a912a6255431a895b0a9a2f0430c8c1d10862104285850d0fd2326c402942127ea1c143c694579ee216ea7b9cf7313021f049f09457127a25bc48d897724f349e48ca945f8c323302a2bc7c127c23dcc23489811826517c49c4f7388d21f047b98ead92d220443df88411d423ab45584f738f8226049f08289283219fc6c781ef28ea515c31a8be7128e51946438b4b02da206c8c2837306b6117c1eb81a118563dcc4fe54578f8226049f08c13a8ea304ca2b5475a8321864a2b541988d2259c8cd9418a6c3004c152518b85f202cc5314aeb88d22baa7adc977128225cc47a90eb123d350e0bb81bd13a1270e3128dae930319fc6c787c11a8626049b0918b0cde270c2d48f5b1026208c40d882d0a9a002ca39c4690a0e318a4e1c1ef0d3e270c0758e13260e0854042518ba8e2462c8c25471807a05cc4f453618f82260433f8d8f1a861a7ca38918b0cc619bc2d4869709823b3c1c0845f02e240b470589c30035462e31285c523164d82a38c1ef20ea51a610f9461a7de4c1a8c5c6252315510e234891f1236141ca215361881a0dec20c9360a8bf245c1728d24a67b18d497ac5ff18fd462e23485c5081a0dec20c90c51056208c40d882d26922ec457a49818cfe363c0f7869f04fa19e434b89810cde16a42608ecf02e2170401280390026))) (q (q (ReplayFast.packedGroup 6 0x4261678ffb0d3e224c14c8109031207bc5878427039e072414e82a720ea1184370865d0c2e0fe454b4427859e1b84449829903122c3c0848ffb084e071c4d34a97a39233ca4d3ce150caa41d48c289d1007a2f72213c1ef0d3e0b3c2b7829d054e109c1fcc9a7278a0fe459289f3a4c225ba1fcd0a119a506260848299059e3fec449869f031218cc0e781cd13e62a5c4d393c507f22c94566891887f3334c1fc88430d964a5c2248be68313042414c81891722071c16786e1190e196a685c6cd15f21aa25c8c18905320b3c3708b91190f160ca1b4b91821201741d382cf1ff6224c370869f0cb6194c0ed8fa50c623ab4208841b053a2744338867325fd27ce33c888783e61e769b0824a87f31fa464d89f3233d06260848299059e3fec44986e107f22a5c643844b03120b8c0e386550c2e1e744d3888727891e7648788f717221e72443cacd164a0da48d09253108620d44c891cf0d9506261678c8708c20fe437081890b1a50da0c4c88701c6010c0ed8188990f0164370865b038e076c9058e1a87f301647fd869f0dc219e40f982f7283e02d412581c5053a0a9432a80e31d59042614c8893059e3fec1fc810897bb06fc9664b0f83de1a7c33c827d1d1a321a566c93b116a2414234940a88934a5471243a5874a11224d3d0eb12650fe62a285630aca4b1c00288c3200601bc9cc942f271603042fc877b19025124951410985320b3c37081091a520fe4180805b01d218fc0f7869f226a118490743f9859e1b840848d2903de0a644498ffb0d3e507c5a583f9102e4bf422d8e1b251e482a1fcc1ef1c2a195483a86311f4a06fc93b41098532224c167869f0dc250dc084828d0d2619941fc830100b603a4274858d0c7e44d21fcc6670d3e2d2c1fc8633102e2b3422d8d31161e386a084c2cf1ff6224c14c92c30dc24be44d382e3006e116c89a86330882042427889f5237a186468582ab17b9342e49a893d12662f9c49d4cf392b625dc4b98be7129d00de75c9003273250bc9c580371d95269e97c81f30cf2507c05a89a6969707ac0dc829c961f3ffc14e4acda00601bc9cc92330181205e02d863e87f344d422d8f7f01d2400c037939901823d7c76585f91f7d0a6616786e12126009c14c85450ac615941fc81df102e0a2434c81b30b06073432d4817859e3fec3709093053215142b1856507f2077c01388930d3e205c171905f230650c432d8e15035e06cc30b844b0b0606fc12686910086199c07182a3054e2b3449a891312b623fc4cb889e959b1e744d78acd127a24cc671893a959b11a435d93f3118d205e0ef85650ac63fec37088170d22160c32d865d116e06bc4f6c1bf02f50fe6037942f271603047af82e508d22dd450386cc85330b3c370802721260fe402c81df05320a240d981b5230605b4a0f80550817482c976429987f2077c02c82cf0dc2009c84988931ff60a6482f9183286238540d781bf0c610a661fc81df00b2017416786e1004e424c4498ffb102e1a44349824d0532038c099840b1d5a27b445b875b035e06fc90549ed8d3e196c2c6829d0ce613941ef89ed12ae24d431a8acc93db27b423488110ec629be7d4822f015a2332205c1df059e1b84013869f28621974319840b0b1a19cc27283df14de24d4566c95b12aa277c47f4a6f8dc227b42348b6d0eaa524c9da82e514dd27b6821891a85331a7c14c88871ffe0a82443c69f25ce13a214cc1df0d3e1b84a18865d0816163414c82a0902f077c34f8667081650c47bf80e30ecb3ab414e440b80b2017434f88b7054a0a740d780e325b10fe616786e12126224c20581ef18220a24332869913da0c04a0f8b4b02da482c976880b0016205c443876508d20fe24f6c69f00b603a4274920b0b1a0794610440b859e1b8401390931ff6102c180908d08b6386c90581e51a6206fc85d440b8d3e0b3c370805b01d227b409b863f08162b342d086530cb606ec9054acd88c2163498a440b81d23fec34f86e108161a4428f920b0cce079432a8ead05451e7648f8913121e246c44c8911123223dc7a2839506d217dc3ce4a6f94de22e449e890727e22362537c6e11f8e342c9fc49af92b6242c4d788dc93db03a402d86e121261a7ca0f80b70c7e051c7bf86910b22165c96493150822194a449c2cf0dc229bc56685630aca224c97e89ed161e417c0e38abd0caa189c8c24b0f8d3e33cc0718acb251e010c2308b0f157927b62b286e1051a50dc349858313da417c525c1c70cb527b633386631ff61a7c7bf80e313d24b6414e4893859e2b342b2856314de3fec34f86e1004e503c84681df157a456c28f80e311260a9c151866703ee1a4405185870239224e1678ffb14de2b342b28563004e503c84681df0a8a27b48c18893036527b61678ffb14de2b343708027281e15942b1908d03be2af48ad80e30d3e3df42a286e11ff61a4c449c24d23b6224c49a891305ca27b4579489394964954466889311f5495623482e50d764eca8edc941123e0b946514acd94de0b3c34f86e1159a476c02e845b0602507c92a8e1b0a36147c9058acb25ae34c414681b91a0e1a4a92ac45b0dc2386c28f920b159607946984e1b8d3e1684099816509d2044c70d51db859e2b345378ffb23b6495497e933d0a36147c905884b25ad4cf63708c250eca521c0b992ed00a91d9683a82c108c2) (ReplayFast.packedGroup 6 0x19dc6b980a30d3e15fc2bd8059065a159407481451c22485c6438cb39e46014a643c6e30cee06142f7839d098235522bdc0a30cee0cb42c8857f0dc615ac2c8857b186318f40f08b351c2a162c9b44bdd999a1b221c6c4190719269e1f58b008eaf2504172891e8aff028c34f86771ae62e44a3f832d134e1594074857f19a62f741ab87410eae3faa5eec69f01460cb44d3805901d205148ae947f0cee35cc5c8857f0aca16442a285e90bde2f74319818509da0f7c6fd8e7f0d92210c4208ca1149e201470b8c3127ea51f4a3a91bd1272277c4814c3192162eac4a049a78cee164468389a7283e334a4d3c6770b22001c2b5863d082e1b84207865a8b23110c22385e88aff0514791457b8aca4b1c213c00519a5105e0e481c50bd5103e2c185890d210cd62bd857f0d210cb60518677081e0cd433785ab0b4e1b8434884bd082e280c502832d109601540298036865b1a7c02b863b065a4b8a20bc6e10cee1a4425e8693082e169c2d586710cde1a7c213884b074644a400c8823101620b429e863325d6210436582e305ca4ba2213c6e10d3e016c02e80570c76116c9719135060208dc11c8c30866b103c34f80a30cee0cd4370863b08b627fc32d86530376482c2d084e7084e04ca205c6e5097a0f6ca1e8024866b028c20786e10cee35cc4258cd3190e102c28d83352206079c2c8800705e22c8c6e84335881e028c33b8d731096334c2058c870b224b4c6168357176a0cd22c8c6e10cee076c6598b34866b028c33b8d73081e212c64384f119a6102c20b869f17221b842b784c90bd2292c319863d01d24b4c61694030cea07cc3498691049a164419a80b7028e0b8c4d38cb111ed269e4fa86cb134e0aac8de88430fc24fb2659c58d0d210cd648f894105ca0cd2623c2a71965103e34f80a328fe103c3378c4701d6309442584ef07d2386a425c69f01d6212c6124ac38bca195a19ec03f0679103e051869f0cee35cc207863b13fe17a427783a11a25103ea3f840f014619dc68382f105f203a4171869f1722363c27784e903ee13c402983570bd218cc5618e690d9539fe33b8b310b8a067c32086929c37150c08d89d090974e844254e17921e247c96094429b1f1a7c0518b91289d35ce23a847719a5341e525804f13b617aa587c61526261b2a207d47f283e028c33b8c47081e18ec58785e899e7465c4b68941123e1f2c2564c478b56169c40d800b0032006c411880b0a0e1534623853c881f33cc371941f014619dc6698475190e103c5258007073a078431e8d6c99eb02dc0b5814699e751fca0f80a30d3e19dc6698475190e2f741ab92d309de18f407185eb0a86071420e84150cad334e00c801b0bdd321e34f84e509d203a49f28a4a97bb51fc051869f0cee17bc2f48019116e11d40748b910eae0a824c6c3a113192e460f789e2964b2554a0c8966961f0e8400d4acd80ba016c23a92dd09c92b0ea2688fe90f7451c43d4a97873a3e82535c28313c9292e2f788b70bd127fe220843d0bd126be2f584450bdd1bee2da86fa934f244c4cb8d7291274eaca16476596d61efa17ec1a905f90ca631a894a85fb2cb4a5341a9850627fa051c2cf0cfe028c0d4940905fa23e42b1944683530b3c05184bd035240fc23194350ac60ca43b248078d3e201a40bc6e5097a50f4a194765897a1b9434886670d3e4dd48d741a9859e028c25e86e108c61a6434886790eca06a4a23856319e91d9628a8565026e168a0d4c2cf014612f437086910cce198c34c8ffb08c61a7c40b928b0ac63e2ca1b81a90cba3e943b248178dc21a7ca1c86271596482c0718f8902260a7a28ad05f14960c021fcc2bf05450e961f5841e866b23044a0891f1216237419a85f105521d8c51293a50a2a490219ac94105ca26ba0c4c18704850426952890e81470b3c33f80a328120bf474188f90a8a41144968925124624ac2fb8e8b18fd028e34f81091b1e0424167869f01460bc417682ef031202941fc89f3134d062616786e1004e062419a845b0ac60cb422084271a62189c565920b02c61d6a19ac33527150cb622d85630cb6079c196920b0b410cd675c942f1d963d7c80180ad011a094ca4e40a3859e04240518059066a029444983f9102e18cc1d289f3964a27cc4a448178212028c40b82ce934f29ac1d2c3a5134e428c9fe49a788d2269a535d19b0c6a4ff24d3d3d312dd224e33c828114da507c05a481783c21a7c3708e150cb6440c9b485971a0e1a4219ac1e10d3e0b3c3708abd22064da414e81630cce2b2c70b869081470b3c051810911261b8434f80a50532205c01b844108b6109c6988335053a19cc33384e51e861a4237dc94912de493c47743a5874a23f219ac69f0dc21bec19a8fff251a1a4a449c69f059e1b8431f845b0ac611042138abd1a62440c433ce091595109e37081e724161684272833f1585028e051810887f3255c4a1929b12a90e964a5891112924d9c47340a3859e028c0528ffb0dc2285414c941f016e374401b845b0cb6194c0f3920b0c624bb41f483a48533158c2b28036814b009c9fd40a3859e1b847b180270312028c23082990caa02940f3817485331184881862715961944905816301c6219c08e40a58b9a49bc2e340a38d3e196c32981e70c4a2b2c905910302c6038c08e931501463eac73f80a483131b841458a6b1b91)) (q (ReplayFast.packedGroup 6 0x8c4650884315e63bc471c94fd1b1e206aa7ec69f1251515633885dd0036195c04d93cf125205dc8fb48bf917e0f6c1ec837f0c8e17a429e89290cd219c40c2907528a949462f58657082e06125d0d251174153ee41a87cd11f61b2427b846d09a6134406a94fb054e183c35654fb844e362c0f786cd05c60a6a07cc6a70d560ff407c82b0a9f31a7c5a654f7922e152448a54e98d3a4404a74829ea9eb48dc3655267a4ce2432a79c9031272245c17291d8a9e348f402154ef826a05a2a76c173008553ae3118ac0a9d307dc51454e789420f7433784730c8e3c847424dff870612ec6ff84a4817f1f943f789a10e9a1d7c1178197017e080aa72c6e30d214e7627c939ca9c7198436154e18fea25944b684f312b5537e482895f12ce452e235914aa9bb1a7435f86bd058a2dea5cfc2ab173d536e33b8692a9b311b45cb499f921a24a447c899f1195535e1ab94d593fe0fbaa69c1430ad5276e2d38ab3130a0bd44ed54d1873a0ddc1eb4daf8086296c6d754cf8baa16d431990c2a99b256c4b284f31605532e20e853a835706ac02143d587360f52a64cc511d25531623494c5090907760bf81dd036511561cf845507ad531e4af908f12cd53163fa84f312c945be88a916f0085530e0e68e14a98319ac3349177873a45daa5fc66d0cd229f40c088baa97b38e42b954bb850e38c2845c4bb211552e656084bb070619bc44054b5a96e171402e81c9296a194aa5bc5c51a621974a5ac3cf1cd552ce16686d90d7d2fce33b8bf2a0fb07bc10f907d013a06fc0214b3d967a190436154b19b162be493a54af85560b943788f44a95b099417286f519423d12826c46d209952ae36d8faca953148c29689270a9224a2a53c38f0bb5524e130868493d727ac2dd53b5a76a210a9f6d3ed12b1521e51b8af298370a9c60d547f84b2236aa36c1bb03820d22212cb2d116610925acc5fd16b1513e46586b111f151360b789e8a8931874382544391ca09d44665439879214f267ac0071a250d7602d80b719ea051c01f811506b950d61ab83a2a8671f14259542d81d22982a0dc6270cad506634294098d0217d48f954058c6626729fec2551fe54fee4b48c0712cd4fe60b885cca7eb3f4451284691c8a1c1c38f89bb01214fce0c0916ca7e319bc6b953ed929a0da44b851f592ae24d448989550bea47d29e4c60127914f9661694a0a02727a40b780428a9f153c80953d385323b5a9e2c5a7149510967658a312005048e283881f103a209c53d8a2515d2343c6d28c171dd23a4c2b88573084a048a9daca7b192d4ece1a2834b220644540e0811305bd048e09180bd02b14e964b485fb128d4e86929894b273f18044b7538b92ae250c9bac5fb1b9d42a64ac89552152256a50bc2a7142d4d9e8e58e6ca6c7305c4a9533d83ce195298ac09909454be600492f8a627216c1a452ffa1ee1a0a97ec1b70cad4be68ed8be89afb35f427752e9980e2e3446b52e79c7a1a12971c685125d4b760c181d0a5af3a0c5fe50b59ffe42d2921c8dd1216247c1368bd092ff25f44bf89089a73490c69c88c69ee3169ca014d7d887a35f24f5cf7113d60f92952c40507fe15c2951c39d06c14a6e2d58054a4ab11bc92a5295a842259a4d5c16d035d078e0f189aaa51b07940b681b4a517112c5cc5255a4aa13a293bc68524df20944e4892d124617ec9cf5261a2b6486a92aced32055494e2fa85fb1291493e52d80430d8606f42e35233872a17ec2eb523183ca06d40df8656a41f25cc4858ff911e9476e0738a60a35f442c34251a18b56014a8adc6a517fa24aa7dfcfbf0a7926362d5898d000d451e2d3837d0cea07dc669512792e218644bc50bb8c02180c47350a382fe45b2850c17f0a7942360aa831687f307bc1fc504582ae235a821c35711153f1e1d185e89f7f16ac1d14fab8026092a773cee700a53e8613188c49e0711bc7814f7fa2f64c5a7bec08709e2127a7aaca8d149e4c7c7aa4f43800a001c00a4f31a4062432791c46f2462127a741c835149e2bb44398e2e9cff12ec5114e1b85124d4253fc22d14fe45223dec7bd26c5385e5e488dc9c234bbc0214dd1951a374a5e4c3951bc609745e44d8f83e2278a689c3a3149533364f38e6d02ea01041c3457b83020a0c45d8a7c89d71b5c275451593fe0d5c5254335a24e21da084c10912690a6634f80a3065a15ec2d5829901d2051465942998a2a3d8c14c851528fe028c2bd85ab066a0cb25c5c5ab2252206c00c800b00aa20b4411881313fa3dac76543358d3e15ac8e08a2d088610e422380eb23d614f45c5818103d6484c7ff865685331454051857b0b4e16ac19686770ac61b8479882fd1a520cd414c83a30c7a30c60c1853c8a2b028c19686770a2a30c43718a030d2215ac8e084c1188f06148794c318a2a51fc051857b0ce20cb42a2869f186203ac6664c318b4e16ac8b3881b0016202c41688230a0e517a28ac0a30af6169c19686770dc21a4425e85151406281461882988a2b028c33b832d081e1b8428a941f014619dc196857b081e1b8428a85630b4e51fc2d5854522ce0154405882d10460b948468619188e342a666d1c1190f0c041524335814619dc196857b081e0cd42b185a70b5619c434f84bd0d221a5c36b8c87003603ac86282a31bf60fbc1ee90350679321e1ed83d3002a0b6c862457b8146) (q (ReplayFast.packedGroup 6 0x359e6e28d66a0fb244c4cb89511b0241be50386ca9a4f4fbc09982231a4e3ffc3ad813f0ad9072e29e8185038a072c70a9286a0cf061429e46cf8cee1b846948c111fb619a45a086770dc234a46088fdb0ce21a4425c84bd00c2419c1538223010e24ac491892511c624c48d286190d9d419e03086770dc21a4425c84bd182224ac491892511c624c479086190c0a0da493d4fc1949e3c827adc91312322384488891f1cae18141b492b69e4324ac5fe89309caf389448f4deda40608c26e2c95f0c322592243d06d090e363e4a7836912e5359e67a895f12a223ac36789449a4f088c8fb82bf1a212fbe5f7822305a63634688c46129052fbe10a80a102321b12505c92b1246238c367c3690c0a2e1a2bfc7ed145e2e12196c91505ca24da0b4c8dd123e3e8c9cb87b30e4901e631d913480c3169c33b8061001215fc3708a0b00f22b3c0b48f21098105a62bf86e100c219046f6407980c201e41a78c430cee15fc2d385c50c8245b40c280591596185c59886d5071e282c3708a051a4e3c3c1098217238205a4688832d17de1b3c4984bef8afe018403c86e117de245a367c9250856243436788349a2314e408e80d51a2101e62d3867722e2359c03c4d278afe1b8433b8061166a282c2604cf588d2371259ac377073a310c03c4a0b8afe1b8403085a728e219dc502886f06fa11c402185c51102027497786410d1e128c71c8e591ffe0e3c83e821f03da282c6c5457f80c2169c33b8a051a5230443488079071e0d3c1ce83a10b8a2b2c2bf84b925de39ac24791350c6638e43648a0b90862bb425684b508da220a2bfc5a700c219dc6088d2900f20d64349834f1662082c4f185c51596188c30b8213042e0e841ab839d071e1a4450284c10afe17ac31e864319ea057c693863314162cd2693c51f25912cd6350891512ca24dc06d82e525e60472505c63309921a8406d829b05c6155c2368a0a8aff018433b8c111a5201e41ce86910982169c349834f1662171456586230426085c1c78a05030a123c2c68597023a035459a857f1a23349c48a895111d624dc469846905ca3442693c55708da12b43df8aed0f92210c2698cf315e6244c27e891e99e7250427e8934966b2434367884329ea362c3638aef9196238c8d28d108d9f2bb446591a517a901862d3867719a607c474a80611a521a4403c8aef097612f41e38e570d9d2bbe88f83a3091e21fe0c289ae8d9f19dc2d38cd303e23a540308d2900f20e3c349869128e2281426089c300860f1c1cf83c9166217141098617091e001406c86cf1eb60504693906f12511b3e233866b08ee4c1c71c94e119e5123e20b8b3480f3169c7e0917080c3169c33b8cd303e23a54a3886e120ce21fc03c8acb008617141c08413091e494431d863d07460182247c67709822b3a03cc6e10daa169c33b8cd320ce21fc0f8867508ee538471c807f08ce3a54502807922e217bc24792010c6618f40c2918b14c60b8c36788471a1e15cc4988bb1126a020e0ab88d080f31b8436a85a70cee334c833887f03e219d423b94e10a7238e4041807908ce28141c78aef273617940b4811d0582363c110827d19e5363ea7085391c72169c33b8169023a084c78784c100da060c679c92519e62ec46c54aef871e1b842d3867719a6419c43f81f10cea11dc71c808300fe01e42338e9500b601641d18d8f030a298c1718aef0d9941be49287b51261363e37086770daa538429c8e390b4e17ac3208d850b8a0d8c1e38d8f1e1e084c08e9307029224945698572a0cf1b842d3867719a607c474a866b20ce016c02c906f01b23d6c0538141016606142f585ef0c6619041d185c5297247741e389251b1e498c4218aed1d4141be833805900b619ac36a85a70cee334c0f88e9528e22b2c02185c5070210341d185ef030a462c83786a0a0cf169c33b8cd303e23a54a388a0524024e6c8338acb008617141c091cb1b3a515602e81eaa73717ac4d7863d0009480633b91710c764f12833c5a70cee334c04b866b0daa07c4833827d0172021406f80e10d41419e2f28097007e19ac36a85a703e251c433b8a05043e41d40869067010a480403680b903964a12900c5a707464e9c4ff84e70d414776160829a9eb707c406c91dc806b00d40694ded8b4e171431e8ae50cee0d3c2f781851bda2b3a247c67722e218ec2d385ef116e18cc6c78f5b122e09f46948bf30c82171491c8ded06c625b40f6827d002e02cc8c58a6324c6210c3f0848f12a62e1427891b10fe9123e2478499240137b66f68377098141be0f680b301ce298c04291b1012e10640214f5b8cee45c42d38d670bde18f411381849acf30443208ae497df169c33b8a0512720d3c1ce8c430b8a23b43118acb04ae25b41728bef1eb608c25f7c2e501e6251c4588763194228944218af314f2368c71c898b25de1bac4a9846906c922fe6c786770d221b8456789170d2e23540568287144623b412688bf1116359c1a7839d06b2251c250801d010e2fba6c7c6770d221b8456789170d2e0a1c49c82e5144623b431986cb1086328487c48bf8cee1a44370906f0d2e0a1c49c8a23159e245c81a824d1ace363c337881b0136127c250841907124e6c45f4d6791aa02b449c82e51ace210c5798e39053224a29cdc3c506fe363ca2a801b0c62026c9cd89289b1f245c46a80ad05ca) (ReplayFast.packedGroup 6 0x1a7c4f19167262e3c1486246b78cee28140e5816905122fcc10686b7145a204c570c29929c1204e2788e1b102620b44a084f7126e11bc61283ba902713c446e84f711a64bb461288128f67465c3d94a2d8cee28140e58169041a19dc50288bf9242214e465882da70e2bd235bc677140a072c0b4828917e60834709882d1282141c49a86b7124120b67098677140a072c0b4820d0a8a2bcc0e5828917e64e1c46e850711a2232c35bc56708de07bc34f89e30b562b84516420d9272245c46a820d0d6e15143d9d38715e51ade48b88d5015a36044ae84f1092324a46128e1b25da206a106c0ad04b231a20b4c4f1077e1adc33b8a0502d23c3c1268209041a23744a0891f05ca02b468b8ab0841b13c41df8169041213dc1048677140a072c106846f093e127404d824919a628b48f68669250109262d58d18841b245410789368413018445f41698cee28140e584f1077e1adc25d816904120834124849103de24a2248ccb50976088c043849118d6278c2d5881a849313dc65a8249126e11bc49083bb83de1a7c4f185ab1059092627b8cb5041e24548b3846f121a1a7c5c8420f95ea210c65086f521f22312106c8dd11ea25b44a0891f129e3e8c0ab8259003a02b43d98db084130efc25d8677140a072c27886b700c208242d584711fb605dc1c7834f074201040df84a308ca021c10892510cea18cc635820d11ba250448f825905ca0eea106c4bb18d619fc27b84dd097631ac34f926310862bb4486854d240612d2104c4f1041219a4337817700820e24251809b104628b49a79008841305dc0db81bf1b3a3f6a0b4c06104121a3c0b48219041a21da0b4c3bf00c208243478879054e19dc50281cb09e21adc124808702d2083c2d59167103620b4405861905ca1534685420f8cee28140e584f1077e0824347806110f20924043820f092212ec33a8c6b10a6334a635c939122e235444294fd015a25746c08f331b3d214e33b8fdb074213c41df82090d1e018443c8249041e124433a8a0503961adc0438169054e12ec27b88531c721a7c8df905308ca494431992631f822102429c67f09ba1a7c91b892b0c32342a26ec91511a624dc196825918d505a646e8941123e09640b44249844245cc33984a31fb60d3c6694209854e0efc25d81cb00c219dc5028693042a0824109824910a632ec26e8d19869e3f6a429c85300824f3c9df42498cee1a4c12683bf140a072c27886b700c2128c81584671de2092448b896711aa4b5c4b642498cfe092427b832d18d5092646e8941123e3e8c1244853a906104c9df8e7d082e07aa35bc0610cee28145f986d5221219ac42982d3042a1adc6c694830826128a429c6d5221219b4362862b157602744294c6b990a2454469893711d6220c00e87b302ae36c2632c6191a79318e4208847149e343c70386a70ae615e49ae84030aa231925f7c8dd1282247c4b28a2b82ae152468c8c28877f072c51588d50cee28141df829915de28ac46688c9039653840308cf503f62bd41728843108221243f08ca10dee223446888d7110a4fd42424a2b877e0a640308aef0396538433b8a0519ea38e40fd8a2b164a2504487893702122e1e576884329f52c960ab85730fb6287c3ee8a4f0fbe1f845928c631132244c48f8a711c8a4ccc5584aef83de1b5434e8fe705861afc7c18aba9457072c1df829919ea38e433b8a051272245c4428c6a941724944868921124e13cc63143bf8cee281478581cb1251082e23489528397018433b8a050dc230443488693097a12e40e5800904160efc5a08ffb27c219b467a8bef124a185c31586b710a6021c5054a098aae3ba21dfc6770dc21a4425c8d29077e0a6448686770dc21a4425c8a051a5230440e585ab077e0a6491b8fdb071e2bba243c6170d510efe03086e10cee34a46088691097a12e40e585ab1fb60e3c67a820b00121a4c1268a05090e0efc31985eb030a105c70a86551f4a4b3491b8f971bd9121e489891911c2244472b8f5b0c0a0da45c382a7213a49b21dfccf5077e28ac243893b14120b948374487890e24cc4a282e509fa18649784487890e1efc504cbd51dd2155c469448786d22a345128b8509fa37142dd43bf929e237447a891f12b625cc6c7801d17aa181477783be8417072c33b86e11a5230442d58fdb07420d5c1c786930d2212e425e8061140a084c105821702ee4f3c0df86550cba18cc31e844b081e16343628d2725a633d4243894f11ba23d448f895b12e6363c0568efc890f33d46b38a2b090e24ec46b895f0aae0b945048bd4945724d4172907c890f28ac4a288eb1106121a77ec6051df928ae27e8a2b1266155ca2f4a2b86d22e1451587b10c0a2ba45ea88c49acf244c48c88e1122224546a0c6051a81349e492890d1256248c47191a52406121e30283691df9072e33b80610dc234a46088a050d2212f403c81cb090e18cc34982170416084c25c81771fb601049e781bf0cd219bc827865d1682103c2c684e519ea1b3c693907d1256248c47189310c0a0da451584fd124d349e151829d027a417a367c2e3053a48da243c53d030a05dc0e281bf0ca901e61d1911f00ba01e20e5c6770dc21a4425c84bd182234a40308a051fb619a4337867116821b3c14c8cf5039618cc31d863d1a4e0a9464382e30282014c042808720fa359c2438a910f61))))) (q (q (q (ReplayFast.packedGroup 6 0x3b414483bf00f612ec81a80190cee28141048d44865700f429f4209906a20bc41c8aed143e343c57988cd0ee637cc71740ed809a0a2413e83bf00f612ec104407b809a0a2413e83bf0032072c0308677140a01ec19580ed1272259c48b8d45105e287c71c8af281db19dc50280610032013413e8289077e01ec19581cb03f60eec07688cd11a6319446440ed81da243ca7b8e2502ae3b02076c3bb0d4603b449b8dc51c723302076c6a30a92351c61480ec877724ec46b895f14562462195c46f0d3e2e442d583bb0656210452786ab054e113c6a2880a889f350c65a43bb88de1a7c5c885ab1056204c04d8d4325b50cae237869f17220cac17182e5283e0eea195c5ab0d3e11bc36686cb0a8a18cc91080b50136350c96d931680f7013413e824d0032072c33b8a05125201ec4178839143e343c4658923113a248448681570af2152c227878480f70064030921a809b072c026925d009a01ec0e5820f853238e20d4c54912c901360308bf300f619dc00c81cb140a083c02681a9122e254c0f68491106a1f84576936306563a4a248c1cb00c2259c00c8d44835319dc5028061039600645f9807b041e01340fd81a91142233449d890f126a12442b9945917ee20d435386ab0c3e0ac20d4c677140a01840e5801917e601ec10781a926d62c9446441a98cee281403081cb00322fcc787807b041e013426081ed09be15cc0ab88d11196177c8978181222e06a417c90f31659177e0f6807310ee298c04382e31365137e03d806109231f6c50f81ed15620b8c53e807314c5013646e896d1282247c4ad815703da15cc3ef87e115da305c026832b810e029c8e8821f225a21d2107c22703f6083c195810901da24dc57682991086362a195c82d15ea39a4468420f927223541058d2a80f719dc5f98019039601845028ee5004e01ec946820f065624e448b896712da517c2a28e3921aa1242195c54d041e19dc5f981cb140a0cac1aec35d11b90cae33b8a05039600645f9820f1dca009c03d928d00c207ec195924b0ae615c426f8841149e1aac35380fd08060ac40ab84e19a8a235a26fc1fb1b162ac426f832d08de4354409869f05ca0eec0758f7e89bf03b46148168865700640308677140a1f743ed8a4f143e3514954420f80f63b9401386770d262fcc0e58061140a07b4897857b030252fc88b948f05c619bc2d581b3014e004c0a0864905fe0a8c29e82a7071e4e9c6be8e39145901ee7878ee50cee2fcc00c81cb00c228140fd867f10f201ec71c820f065623b44b3896d128e257430289290eca11b40f688790cee360425680a7071e298c17c801710ee16ac238851509320d82195c67f0cee07ec5028061039600647878bf31dca21e403d820f1c72137c4508941119a24ec4728933126e0074195860508da15cc07c874715da3604062819681f31f3441a84d101f2134a26fc67f0cee07ec5028061039600647878bf31dca21e403d820f1c720cac2b9815711ae237446788d3118a181423684df106a210c355830b0d99137e3f48aed095a2a8c6eb432b83da1f7c3ed872915da287c36682e314c6029c43b8d81010e31a2107ce39041e24e448b896728be25b2107c4dd1c7211b4076832b15da12b41c784df108e343c2b98157041e232226fc6c915ea18cc8b385e886571f7c421857315ea05a60ab88c881db11b44a088cd121e2e1c626407b9e1e19dc5f9801903960184502807b01da18cc31d863d02d216ac003832b03de07b491b86cb1082293c90d88cb06bb25043d9891e865711bc43c8ee510ee278c04384970d3e31ac91b892b0d96210c4208729149e3514607416990f2208c4058fc5103503b643c867701da02d466940ed88de19dc2d5888b0bd60d3c1d092ef02d215ac076866d03de0caa076c46f10f221dc4f184970d3e03b4273416990f201640c281ed18d6125c43b407b80c221e4772867700f6410c05a89ff1f8d02d68d0929b00ae43a203dc0611dca3c1497783df08de21e4787867717e6072c50286330c7618f403d80b505f6345c043902b09c2148426c84df06ba2fa205acee507be21e40f78877092e11bc34f881307762e4417285ab161e208c30c880a80f718cc77283df08de07b443b80871a2e1a7c44d85df172100660e580610cee2814278816904fa07b45f986b71dca01ec43c80b500b64684612846f13c61a7c63583df003218cc68b8c2d1de900662f585e906ae006268bd2631086210439488052786303e46e88f512da2504607894e98d749f48d88a62984b05a413e80610d6e01ec43c80b5234219dc7728bf303da072c5028e39184a22ec17c801908e21a844f14c258cee07b413e8c2b14c600640538877010e30943928a1f15d21b2425a8633071e222a612cc6918d613dc46e88f5184a2502635c93911da309446a4c6991a624dc4758c2584de367a05ac16904fa018435b807b10f219dc0f680b52826091c31d80190742222a03dc16904fa1adc77280270cee2fcc0f684f103960184502912f0af60604a5f9117291e0b8c0a09129014e01ec17f913723d60a8c29e8e39054e0e3c516ca2d0d9a210c4208aed149e2ff4a634a2da1e2281c25a46b782d209f45f981cb041901ce43b807306690836a70829924d105a60b4867705122fcc27881cb00c2281410686b7123e4b0427b8e7f122a2434409c46f03de) (ReplayFast.packedGroup 6 0x18cc364854503d21b9c23184f52642197420d838a902707a4373846318411fde40380171032109440e8a1f103e2a4c0038005003630942ab87d91e22002c0f487f6900f005c40c8007000a006c459942f104622bc3ec8be9103e201c4618bf3130a169c7af853d0bde18cc4098b911d952fce00b8819000e0014405860116d5201e36f88071dad2fa600b8425103122be2ab8017103222bc4218a7b17d21a12457c007000a006c61248a388da155c4514823a85e03041ca8017103217ec0038005002a22cc2128825103a27244d08ae903d206cc142827f1d963d7c75c8e2f0be21b1c57147f7800e001400a88b3036609341428ecb175a3ae201bcd810aae399200bc007000a006c00a87f7285e31947b6803700de005c7af882d1d711f2e05687cb1d411fde75c8007000a006c3fb93992402030400b8f5f115e2f2480147f7802e3d7c75c88af20062f240608677002e3d7c01b8005000e1fdc75c88af20062f2406080ad003622cc2f78669196a208c36a8bf3220e0a3265ac03700de005c7af807b0c32227c76548af8fee00dc03780171ebe001c00280ad196a208c36a936d115e360457687e310863fec6148f6c996b1fdc01b806f002e3d7c00380050ef620b47b686e109721a6414494ad1d9531b60f293be98d3337c5ea47f7800e001400587f710160da401b806f002e3d7c63486d50dc2230c7b69349196a11ac6364c6998d24f4c4578007000a1fdc405800b06d2346467180c09a3311ac33b8c111d962db475c87b11e2531a6003800518d232d63ec82990fc531a600380050fee202c0058369006e01bc00b8f5f08d631a47b684f318db120c3d88a1f185131a6003800518d22fbc4114c69800e0014005846b0fee202c6a090028fef001c00283ab002e3d7c00d8015240203046348ecb281e1fda634c007000a006c90080a3115e002c01b81fb18d213c427e88230daa188c7f386c50d7a364433483870b8931a600380050016006c90080a3115e11ac00b8f5f006e01bc63488230daa31ae311865f27c61d7c1b185c50cd2285c35f4c69800e0014005801b2402028c457846b006e4ec403747f798d2400a01bc0370fee50ba5c5cf1d066b3fdc3e140379166001c0028015147a00dc7658a050cce198c14386e30d3220cc461804d002e3d7c00d8c6509763db475c800b066a028c67a854d189a2c143df47f79166001c0028015147a00dc76582870dc61a6402680c12006005c7af85ff072a2f0c3fc87c51e3a1f6405184b91d724f347b64037800e001400d8ed717160a644578c6b0aae00dc9cc92010fed00de0fd85af006d31ae76b8b8b053222bc00380050016005c7af801b002a31947b68eb909e63fd25c5c0171ebe400c1288007000a006c00a8b8b0cee0304635942f09760f648458eb906c6202c2fc80bf1ae131ae00b8f5f18d32f2475c4b8ba006005c7af86e31d7221eca178b8b1eda12e46aa8bc901812e2e43d942f1d7200140039003002e3d7c00d88b30a9a3f3406092010a7a202c7ed86330c0a19a452a88c314532b145e0487b8976539200bcb2d000e001433c8017050229b43f14017965a22cc4fe8ecb0cf2089c00380050ef601bc75c8265002e3b5c81d8ffb0496230c1718f64802f3ae40378f6d02ae00140038679002e2cb445989fd1d9609945c5854d10f6208c514824b05c60bfc5588fe72856211a43dc22710f52e2e7b6806f1d72055c59688b313fa3b2c1328679044e001c00286d5118621ee3f1903b04960b8c5588e612291005e75c806f165a22cc4fe8ecb000e001400580170daa1b844618f6b1ed9005e00380050016005c1418eb900de2cb445989fd1d9619e400d801518d2480401b887b18ca19c47b68b8b0496153417f8fd509e23f9a634c007000a002c06080a3115e155c6348469011a001c002801b002a2bac1ca942f18ca284c7b64c69814622bc00380050016006c00a84f31eda1fdc632c4bd1f19005e00380050cf2005c0f99490973f0b941278b9e9003422c4364425800e001400a88b30d0a1a041268be900de109413882670182200476585f5036205c49cc4be98d0209340038005002a22cc63280c10bfa2fa2632c24d000e001400a88b317d2001c0028e6f04be3b2c415867b2459109600380050d0a325c1388267105619ec2124c259166355c36480c1181f18cc29e4bf78dca3b4c143869897df3fec3f14b91903a268450f881f04aa08bc40884a70d912e1e2b78005000e1dec7a188b300164d245c38af31c5a01bc5c88685049a097c5f4ca3b10012e4640f882714f6293c6878da508563a748184b879082293c80d4b258512013255bc2991261294e4b694e117dd28b6a64868493c7104c20c85a085430a84336829a936707b484f489b956e2d6a43cc2e31b6521d615390709037013413e83be9027199c3318285213d1ece20c8223240e126c29d47859bda32846ef41659f16016c71b859b0b4604540b247658cee12f423186e1288e4f5c02e8287206a44d435bc44507b5192633c8ace8bbf19e4887453f8dca12f4a1e44df94a61a0a248c47106fa128c7ff85ca889f0a149a843bb89723c9a104c299121903b646488f7122602349e5906d0532245203dc04d04fa018433b8a0501da153403d893b11ae20b448c407b81da013413e80190cee281403d890f18da232203dc04d04fa)) (q (ReplayFast.packedGroup 6 0x55c47b857303e61f743ed87c9143e40a2635c2a3053a04f418046d9940e3c72107c2990a722bbc278820f28ca33d47d186d91eda245a36ccfa3053213c429c8aef0db2083ca328fb51f1a13c414c853915de31ac7da4fc581ae3d02635c2990a722bbc63587cb118d31ae14c853919ea13c47db88d3111a31ac46b873b0f8a153c39d93e3145e1f3c1b5942522b23d027dac8fb121e3edc4664fa3853214e436c820f19ea519449a89131a5623427c6c91511ee23242358a129eff235ca6f893a9edb240c7da88d49ecb240449b895d1426234a51fc1af0c8a17aa36cc2990a720a2c15e8dcd0db2107429d8115147d331e2a48cc69d6712e4778849f1d66026604c80549ebf1464a7c4f5b9fbe3a4a7a1c8e912aa374c4ab4f3396ae35e2797c67903da09f401c80590282061c6154f138b4e2cc42e3841b20a53c469bb81669e1713dc7978de89dfb1b9c9c84ef5873a0dd41e94ef19ea644aa777c09b00a93b5e2e385c502e60e140214ecb813a14bc24f447388e611c402a4ec18b22292a710c6731c412c864b3854912bd2b26178829c90af0bc400240a1850a02840f88b21012e2aea050c6dd059a0a140508855159210748b7811515bd028636e805710ae0b341428ac90cda2154050937715bd3ae623b847500a9392e8f98684961b169c84f405780ae084420d841d1c962c32732c1e90359392e04d847309452c3658680570422106c208828500aa16ac23892a31c9608640138fe499a719ec89c912e961b015c142821f01362c3402ac05300a92c3614280570422106c20e84110b5611c49518361093a009c1d081dd000a0a14026934b098d08461428e31222a53c202bc2850ce2199c0f88cd300ae39941be841b1f4a45bc1088b0c9ccb199c0f8867119a619cc14281e91cca104420e92a309460844a514e6580ae310c0f48fa50cce07c43388cd30ce60a1488a8043251a009c1ce92a30bd214543208e6480af19b452a405580ae01540024e65869a04dc9d94e61903e20745278a1f0d4e43c2586c41b06ea010c0138b0c9c970a1410f91ff1ffe106c2514e37898e1292709d10305e20d22038d093004e01c26f9c63d0c7600126efc5a10b3e118c2624dd78aae25926d9ccf51b6320443df91d69b3f33d471c8e471b1536465ee89789acf12dc75a4d47927a17f44724d27903a287c40f87c9219d31f663e8d27126d31f6236881118fa2e8a6a1c009013d35063118ae49a4f1a7c4904d1d88d62e5a68cd097140e360263ec90f12421a7c49b846d17fe1cec11487c51b01309610181ff0202392a607c27b26a22ecc2f14b918c021a025c3d0d527112cb62358d1c91871a74a6e8a5b0a660b1c36048b39ff62432457c557212120ce14386e50d31082640083832116283c81a83dd0b263b84252866f18f903b6155830503f612e4489820901da24543f0883520e120ae20c8afc90470174180481984fa087a405c8d912ae246c3e589688ef706fc0bb4427893a127c20d85ec884b07bc161869d220a1e6a060c1ef10821f2426980d50545006e087930680170a1c5778920800f396c1ac85ee800b005c40c8425103a287c00288b3000e2cb461280c11056005c40c800b1186109440f8a8d184a03043bd90030036208c40a9399084e19ec4058f5e884f309406085a7000e109a40ac60316e5202e00b8b91103101be287806b8c3a1a9a00dc0171032109440e8a1f115e01bc76b8ecb056e001c40a82e31c06002c46180171032109440e8a1f00d618cc364854505c63b5c31980051d96001c9888c2501821dec00d8fdb002e2064212881f184a030400380050cd219bc2d38b8725d6202a035cecb000e0b8c0378ed7056e205461280c1106601ac334829c9067001c76582e300de3b5c15b88151c051f8e10181ff0202407a005c8230ef6400c00b8819000a001c607806f10663b2c737881d143e1b243f1869d00164e64427854d1ed9002e3bd9003002e2064002800710663b2c737881f04d6180c52a80030015303e00288b3000e2cb461280c1002e20643bd900304e2346440e8a1f1057006c607882a9a33005c342881890571b2c3f182e305ca20ac81d867b0495338e952848295a32b4431c9060996b12dc7c64c25802e20643bd90030bfa1a0441289c90ef6400c00b889710313086020817497e71a045f7c859103d2fa62d385ee970f001c0028ecb102a0a9407782c10539204e1338f448ef72fa440e8a1f115e204c4618be910521bdc40e8a1f103e293c00a806f031a001c002877b165a22cc17182e705ca1f8c415903b0482092c126827b0cf63ae476580c10556264410d861d1a1a2edc3a7815120d1204e4098f6d000e00145f748afa30e2fa440e8a1f000e001400d88b310cb432429e4813802e2064212881d143e0054037854d1dae001c0028b2d11662bcc366882b20760b8c125867b16aa030200ac0151eda1534003800510ca1f8c6c4880b03f6205415b80151eda005c40c88331186109440e8a1f10263d7c14286cd170e0b8c718816715b5219600b8819000e0014765886504aa204c4154865904600547b680171b5a2062411c007000a006c45986330c6a14f40604813800e0014432925e900f3a740ac85728fef3c743e28827180d1f660f48dc2802b201c00b8819000e001400d80151166109440e8a1f0fee204c457853d0fb2) (ReplayFast.packedGroup 6 0x8ac7c489f30df502d600086d500163f9c107910921262bf431586c1173608d433b80a319ea197c3af82a7016908d633b8665093e12ec346802728f1083e36a90930002002c3608b9b22123f9c3148afd041e119c1678a0f04690b3e1e4820f08ce000455d86d500161b041688fe7212644240868629059e367a042c08500a9103e6d591a0859f0b3c27684e9087e0fbc2d58d5e8793083c36a869100163f9c25c8cf509d615940518563081e0e366f98b150009083e36a800b0d823f9c849869122120a9c1c684bb041d0e3636a800b0d823f9c8499109054e083c00086d500161b047f3909322122e6c3148afd08e608d62518cbb1cfa357a107c65f0ebe02d6486944f1249002e11a80010c562ecc4d68afd165e1b54005820f03d2424c6cf400b95fa00043158b2f135a2ecc67a82350ca22aec08c8fff09e2185c05a83c90a62222481a8287071a1a340f5866700ba3e2c005453189e233d440887f30a62241446f89070bf22f0a298c53112aa31e446b45318e2626f47a1873b145e1c4c4de8b95118a374c46c43d18cce0a8a1e4c0b50cf20f4205acafd000218ac59789ad176633d411a86451576046408784f10daa19dca6d881b079207ac0e284170a7a19bc33885ab016a0e3c04280a720050f2671c8cf5064e1ad4a1f828111ee3a6463c8912846b00043158bb3135a2bf459786d5046a1a4c1e4820f0506280c6cf43c980022bf41e48235071a1b543158bb3165e0f448108afd0daa1a4c3158bb3157604544d68b2f1ffe18a467a8e39051a36c41a493691c260b8c00284591016196a1e8c00115fa0e3436a862b176626b45978fff09e2185c50a8e3907a23e3447c43d187a238e467a853126de239446288ed1faa23a2298c95712d224f47ea88d887a32c847bf8954879300043158abb021e08d436a869307a21a4408c8115176626b457e8b2f0c52130467a8e390ace14c45a9839d0792196c6f980b3028d2d4e7e48b530bd214f4445866f016a08ec0424b538c8637cc80b8147219608ec2f7453185c608dc298880b8c6630ea298d4390cb50f4611a838d0daa1a4c3488001157604543158bb3135a2bf45978fff051a0d2426083d10cb60f248b4853c87a333d417186331c7230ea1c6c6d50d2600043158bb3135a2bf45978a0504fa2bbc6cf400b95de087c492892b0016202c5a98922846b00043158bb3135a2bf45978abb021e3ffc67a8e390cf2199c1518db0845738e433b86d30c6a24f47768969185225820fcc289043d000657e86d50d7a1afc08d81f90cee19e411580010832010c51c81bd037219741c684950a5a08d434c93bf07a206bc146438d88320e3405184630a7508ae0fc86d50d7a1afc115804127ce14c42938535082a194c6e6867915de1b5435e85270a6238e4a5992370c661b4c421853519ea1c526e6c6d519ea38e47338dcd066607a434c873b0f8a2494774838f2059399e08d9483041e0b5a115c1f90cf219dc36a86bd0d7e046c1538afd0086363451c9101037248dc32e86550c6608ac296851d08c633d438a88430da62f6c6b988110fe650844914d738aae25825edc55712bd08d68ff818a84571b5432a86330cf248dc9df82350a7638e425d8699049a1b4c4218759194208ac0ff88f6846b19dc36a936d059d07e685e86d50d7a1afc08d86930d222f6c12680431b1a28e488081b90cba1954698858d0c664efc25d83c91cce0b3c31e85ef1db607e46b9867483f308d40fc4edb9db611dc97c92370a8a1b4c42190f1994237b448650bd8daa1af435f811b0cc619bc3488bdb0086363488081b90cba1954698858d277e12ec85e8e67059e37cc31e91a11b564be25edc6d50d26046c02093e70a6214d420a83332906083c60882d695fb1b543118afd17b6198c33486930d7a1afc08d81b90666010c20c84150b9a069ca414bdb8c461b542e28bdb105720ac35e4bdb95fa188c2e381b70daa198487894290d252bf631186d50cba48848f28b4515fa198434e90f10d261a4412694b70972163467a86c5054e2f6c47c52218c461b5432e86630cd21a4435e86bf0b1a4f9c08d93bf00860f3ca1351ff839a071432a5107a96e441c2e34db780b236da8f5ca4f0f921aac26982a723a30354150433b8cae0cec32951b98c3223ba8d8c8df04da23128c5c67b030d46262969324a30f0b348b9c6df0d89459e36094cb0d7d45660f988f8a2570e3c8955005a00a134289bc37b008544ae3198e58a2530e544574c8b815a322c8264e678d7a399c35f5107a96a44160db81eaa1e335043118a050daa1a44a3890e9296e52d40f541f183e20152874c6db16f6520c36284611b191ece3d986c2812f025c02a50cf968a520a848d46b108541f61e29188a0df06144d75069a2ba15aa830c8d120bf1bd44895043888e15aa81dc6630cce3a52818ca0716a9407e3728a4883ef07dc02a4aad8746447c556501ba3721272804c44302860012059c0b300a9400ea19873a9fef060453e9117028244dc29e8ff7223e009c918817b03613fde0c0853d21e600140ef948f035a0f2c4f686569fcb34343a790689fbf451c7364fcd812a034a4d7c9af26ce17ba7e3c0ad1a31208e02d88229f6b220c49b889f12293e8e4178a1f0da514e613f8a6c85ff016c02e82fe841f0a6429c86d5041d3e3667a88ff118e240c48088fb0f96))) (q (q (ReplayFast.packedGroup 6 0x37cc29e41a5889243542378043147e17ac72d85ef0c6637cc1ab86cb0e822cec420869f0a8a293c8ad81a4874b009c0d781e521aa11bc4f68043147e17ac72d85ef1be60d5c3a0869f074928fe5a98e7d262927b601381af03ca43540ef89ed147e104485986691da63d2a4f6c33d06f219a43388c6b074b243490188f9113e24821bcc5eb1cb6192c1bc83a488ef069c0bdc9ed02f601049df430180a6224c0c084b90976000427184770dfe2e6c18088fa9737000425c835d0976138c23b86ff1736228446689390a9a02b4741822f0e1a32844218da2973712e47d487631942293c42182ab0d522bcc4e8c619231d1bfe48f8e571132232448b88f71222243c073815713220aac41c8d0b1a1e0b9c7388573202214345db44e38dfe232447b8265121d136e0d981b103ca05ea23bc001097211dc48f8e5711ee243c0738cc5132111de25c9401119a24e40568dea881f0b9447d4301918e20b448140e78a9a245a029c0e70c66224c33b8f0f05060a2c1268b57000241ac1ae863b1be611bc0298545027e331404f84f1093a45ec34f92371962243204fc6ab183a46f2029c30109e2014c04f869f173649d204fc46f08ee13bc8e9809e80a703a42718052860311bc24f8ed32035074634f942c834b48dc7d1927481cf224c7878283051609345ab867708de0c040e881a5000a103c2f585e903460e7402a80e709b614642b2901a89b7015400084db078a195c7d28ead13a248dc494878512192e6e91b90f11069136e02a80e708de12742508881247601dc0b586750d3e136c17d8146834b0e7c29e81a5109711641ed440f8cd22d5c0028b9b081d07464498f0f05060a2c5ab846f00ba05fc6cb866916a62e6c8e081df10960bec0e84b9b88de0eec9ec85191da645e2180cb9b112619dc7878283051609340008b5708de357c1ae8d430cd219c42d58b53081e0c045d08f05071214848628f22974312840438ed3054a24ac47c86191741103e5a986710cd20004787828b05060d745ab846f01ce11dc2a28145081e0a94940849d09e252c26a1c24d08de17ac2f481a31b66016c1d191cb1a8536ce237800523060e8402a8d9d283e185c65d84a1010e2e8447c4d5f8cee0eec9ec85191da63c148bd84e70cd24b1c2c885651a252e6e02e817f1f7e365a029d3f108ee2d4c6af80529127028c33b8a031736028c14c80011b66009c4498dcd85063d9c5a381b702f5224e47c92371262224c49a88a911a252b448948939242224c6e6808d198638945d04dcd911a233c46b8f450c320da462d4db38002028c14c93a91b6312f48354dab8bd6068c32d447788ee002402d91da9b3f2644155889319ad33ae1418f0e97372c94051485b869a0d1409b885a96af19dc5114b538b56015216bc117037a086416b47138aee33ac626462f8e262ecc3178fe896431b5c4614b1584c652ba4dac7f516ae2d6a168c92505a2232a4d6c8dd12b626b44a744ff9d4e13fc4da872695fb282c4668fa1118d282e505826904ca2392505c8fb04de237a4d6c90b11ea00444b948b3926a2e4c466488981b60a92405d40f051226ca37fd3ab27ee23ea011c6ff00451c4e34e90fc8df723644b089691f26241a37cc72901a11b561ca8fca8d6b155c475468ba3361752298c6f9069914561718c3a89d7257c2358954801711b4005894489bb11b448a43c991ce2dd4478420f9bc6238a005c8eb11a624545e4896080031b5400086610d361a743498691049a002c25c820f1bb2424c91b83c917fe24521e4d2370792233480a893687930f2457a89288793210c650920324cd083e000869b0daa1984348800b09721a4c34e867f041e09f414383c9125224344908f8f11950f2626e895c841f000434e8afd11f224ac00086d50cc21a44005869b09721a4c10782810d3a12ec126866b121a24a449388cb046a0f243df904c87932a3454985b90b6a080c1b18617010e128c5d9853503ce4efa107c6d500021984348800b097212ec349824d15fa1a7434d86610cd238e41e4820f12550f262368926841f248447189291196248c11a8157003a083c95786c90c6613aa107c843108e1fa45768d0f0b723a6c256400b80021a6c36a869d001637648498921041e33d449385571a562432107c69d0d36234c2ab8db28017000434d8cf500162bf410788d111ae231446786051889083e57e800b00021a6c67a820f0d3a0f22275c5e9071e12b489987c2879323e449282d192564ffc471420f8002002c36a86610d221304349869d04fa072c60888b31196238c4918bc91259002e36a80010cc21a4c34e869b1f8638e4005827d050e24a44658cf51415002e00086610daa3f0c349869d0d3638e467a82d1050236c2000c6d500163f9c88486c1054e083c349824d000223e48d289251196023452f81fc85a3248471c88f9124a24a4493914b11950b3e02d80590c7d02d62d5851480031b541078691016a000455d800b0d820b447f380f30c2e2bf49b684bb09720f2471c892b124e248c49082e7113a24a416787df10862ccc739868a879338e41e486cc887f2ac447643c9908624ac167cd4f046b238c302892284572ad4473420f816a000455d86d500161b040898b9b05a244247f3861715fa199433b8679041e127c25d84b92419083e33c8677246e028c67a871510221c4c42187f3137a) (ReplayFast.packedGroup 6 0x1e2c49680f710e21b84494854d000219e449585f9195a249c236874304fa21b436a8922995b24b407b88710dc224a4000893108de1924490892b0bf2227447c92711f76098c30f8c790eb23ef465681fc98f320d44218e35043642f2438c6790d211e2e88788e28e8724c449484f7124223e4938887081f300743a140f7924a028c493846b119603e449484f30a9203dc4908157142615cc47c87df0fc2048207bc0f71ec6243207cc0f7121a028c493892d0f1603e44928c7912551e2e07b890d014624b44938925125631e446584bd00021b844988a9f09fa49d447c8835011a1e2a07cc281001d03de49680a3124e24ac49288cb01f2089c235889d1bfa00046648931124213f407b86a71c0e187c375871510863d746c5855d131537f623588f916da1d54a0e4cc9850e003c63ccdfd124503e6113892909e61524664830508d622740008715126231e407c4cc9925224846648d8a9f1b17dc6224dfd8aae320427e8d63800224c23f3c9291262169c49586191ac61f9c47c8991106a20e453d8d0f162e24bc0d289270a8e13dc2b9815711951f9e49185a7125624c430c8b250fce24ba6b1c5a71256186447182351f7623e403d892f04e2458a6a1ca1f1c592ed60c0867b01be092a219c4331a1926de0f882228f5b11e4000893100f6028c493856f0f5a26dc090c47908d62274000893100f62ed44918365243e13cc23587bf15da1f243ef8da509a604842b94bb5800224c40fd846b09e6120c242856f113a0eac3d687bf15da293c3e487df1b4a1aac2688571254a350c15847ad88d6000449883ab125213dc44e87ad0f6228943f087870fba20d46d284d10ae21a9c1fe8d628f5b0004498846b125213dc24183ab0f5a2ed441788390f0e343c2688571254a108c69bc36f1bfa11425dac93108d624a427b848320da0eac44e86ab1a6e1a9a3d6c001126224a427b847922b624846a280f7924a13f42358835105e20e43f08aed0f0e343c836848306c60da41b589230aae134c26880f7176a24a47c6857101ae108c22887ad0e6d2ed64cd8bb4a2b7249403d80a3124e13f423582870dc6456c41a87e109060da4491800f142a38e48eb515b89fa351200ac1e908c61f6432e86230c562aec5978efd02c6111c7478349039e00528a8cabd0c4628e46c286c502de2dea4dfc601137e2e428a5c51101162e92899c685103e293c2878425080e1a9a87ece0700de2edc99990110d9543c649385452641431681c89a8a17b26a46d0c2e71b4142e62a981270ae542ce2a990b8a04b40945c6504193b631d281ec5ab247540b6335866906ee4a8a811c0b301b20212810c27f297d406e1d68482a02b11cc33a4035806a1212801c54d29f5367e0fd8d9e89ff022c27f4fe988f2531205fc25d017d3f9e351939292f715344bd4b8788de2e1a1dfcb25077d3f2e0f893d09d6711cc7594cb381ca32ca7dfceb923d9263629694aa903707bc8ee4475964a206a0fac4751319037e8a880f080ab037c02a40d981b20152072c0e500a903ae075805480ef01dc02a40f183ea015203fc07f00a9002600480f081df002407740b7801202da7d4c8f52246253a7d1c8eb09fa23a27d0c8dd11ea2a2c4a74f9389fa24927c7ccf3126d3e362799040945713dc5154c59810e41b23b4ccf512ca247c90888dd0ed202b42ab8c588df71bec4ab4f8989fa3fd2207c40f11ed3dfe4b6894102ae237203ec07d016d3d9e453924d09622dd405688ce9d6714bc7594f4b910a2334472825d121d3d0e8c089569e470b8c1a34f0f8a0e2e4a070c0e100a93b6e04b821e936311a44d886849a6711a4538442588d234cc342409b8232148c04d84249d5b00f4020828502da4f7c8b74e9b883a0d1c1a281150376010a050c2cd01421afa74cc4d10e2a1f3273bced5216d399e3318671007103f607e81050ae538962ab943b212d22be23688ae998f13dc6634deb84a217e473b4dd98bf21d143b187f31082064c81e8ad125c136ce12b8d5e9b2f093c6afcf4505561bc26a5d0911851341e0a28d06944f289c5ca4d438846408a5a8c4f306d218145a845ed88de435424e849f22f60dfc2f64cfd8bee4dc45714cc58c6a25a262dc89309721b8434c889309720a245d0c3bb27b214643708ed323d21a4226dc1a5112600048e486351172136c4b484b907761b846e4808721261a6449e891b05122e7c8e744db834a18d431988930ade2cec26d893c96770a2c6e486e303d212ec038805d1ad9136e0d280012392466c31b863511262e841948b3b034a153430c892d0d3e224c23788d9105a055c776891b26ca0a0c0f98c5b09b6241c9a890d5230a01541fa83eb24fa09141718d0b12f60ab40558e7a98b718641d983af0aee316c3ef4ba1a222246c5cdc82d11b12cee0d28635000247248cd863716752d4e0aa85769677153446c8b6b02ae1f7442085731ce24de455844db925a0c1415589911a1620d4171929715da19e414181f319f911de9b89258874b127424f917b06ea01d603a805486f32dac39341a5964a0692180c6711a962d4a0d2c6771406224c02984bb004e12e433b80010602373426d868f08ee009c0d781df03ca43541ae84e308de0e9430b81a5067a0de4334867118d628fc7828f03094615140438d8b2962210c3528759040223e251fc5ab0cd213943a093a713db)) (q (ReplayFast.packedGroup 6 0x281447c8b930f761d7c42944b3812a22fc0e588f90102232c07c8925172a1eec3af8001126212cc7958920896722fc3708095039603e42598924917f232c49187e7124222fc41a80f9124a025433b8a0511f2023400089312506185c4cf87bb0ebe025433b8a0511f203e44298924933f03e44928081012a122c74b83631caa24aa45fc0f9124a025433b8a0511f21d64429cf63283a24323f3c929000224c407c8925012a01ec9f540f98fce20ec00080f91242214c47c808116b624c23f3c85311f2232c07c892104ca1d7c000893124e207fa11ac4b9149903e604a80f90b4e214c3718f631aaa12e43f340f99196025433b892b0dc621ec50186931ec6248c11a88e3049a03e44864853812a072c4cf8287124222fc429890c933f013404a48bf812a226e13e804c841f16ac7774081812a083c49280810f5b12e483540f9a40603e2040c20f124a02544948001003224c427b892701021eb43f3c90d11f2000449880950cee227446594ad1242280c04a8677133e0e3c7ed47ad921a23e404a85a7125606944718c6104a21e144918235240603e44654081841e249404a8f63124224a4000893109ee249c237850b0a1a006447c84f1113a1eb4040866d0af6238c3f3902b093a021c25d88cb1246055c59487250e52287c3ef8da10a9626a23f3c095041e24947b189210f5a13c400c8929000224c427b8927010219b423782d906c61f9c44d837d093222fc070811d29de021245fc37d070a11bc770857b1ec619dc56589e90086441c0db868f1b3a48048dd8ee69137025410789251ec624843d684f11252000449884f7124e11bc7708019010219b42bd892311f2238c1319271093e021c4658157154a2ca23f3c93124e224ac790861918cd1eb64948001126213dc493820f124a11bc04a801911f213c42d3892b0c3226443f3883509761fa424e83630b75020623780010cee19d40788081007a1eb444d83df06a20d5c2e2902b093a264c7e485e9010e12eca6d86330dc6345a040c08106a22eec815489b8cee11bc33a80f10f5a0d441ab8411132639b431847ad88de1d045c384e5069e3b023c2c4bb1aa9083e23c820f0ade00049344257997e1fba107c0951252072c4948257041e248437284b3942a23e4465808d121a02b447c8253124602546df949d11c5083e6b188cb11f2099444e85110a1e083c41a88431e8a36849998bb70abe4a9a12cc6e5031d095e6d88094841f23e43ac8f2a82432164420409584ae028c4938925000224c427e80950aae11ac46581211252083c7b1892114261eb447c420f921a095c49288cb024224a40518927000224c42ab892d113a475c3df8aed144a38fa090c2570146249c4928001126213f404a84bd0dc23f0c34c8679121a3fd447c82890ec9025604a820f1242095c0518927124a000449884fd024224a43708d29119623e444d8b948243095c0518927124a000449884fd041e2484259854902421ec451287e1143e1f7441a86cd04b215ca259c92304ae24940518927000224c427e820f125a49d441a836795da21a212cc30b20e102561078921121a232c12c892304ae2494013892d0146249c235809524060e545e484b311c61efc3e3940f15261cbc3b588f9289e17c4046830b19fd083e4918257124a028c493846b012a24b40008f631262243427e92031196009c1ca84b30f7e1f0c51289c9172a23e4a07820e84af095c7b182570cf20d9c3bec4b913f50d9e12b86790f0a0d9c45f8ace86cf23e43c28923125230244718001126249c4465892102ae24b413185ff113a0e542a68af706ce1f6c3be850d0a16152c84d83168f0b302404a864d897632b41c1802507ba0f6421b864d18a62b0212bcc0911c6243466486e31242095c3708929246e1e12664c095125a3024471890d11962f244918cada116283a604cc09195a0a2447c828b121a232c490889d000252b44984cad9812243465686e30dc22484429c853125132b604a88011246302449686930d3240ec25c8395133d3186486889d00021b8c4988921246e365a604c5df222222fe25c89290a9a24b44918871872a1d9ea468d568e8726cc902840b8b523bba1b3c57326b61f6a07bd203045d032e2a38c6110d1025604a890d000224c407b889d019624a425c86e106ce372434c892111960a24a5688f886cf032c49486e101ee12e404a890d125a24ac471874306ce102c34c9237108609346508dec8e8724b449585f901ee00044988923072a378c3f987f9151a1f1478e892718124f62205c0cb12521b8407b84b9012a24ac4968367246e362c84b90f086cf1b8434c824d08c624342fc840b24060e3c3b3822e8197025407b80cb12460d9c471874301ee0254065892306ce238c25d854d121a24b4495884315ea362c43d903f0cca093414388f91bd637623a1c90d1942232c90193b886cf12ec4868dc9117d032e496892b0bee0e54620892d000224c449585f70a9a0e4c04a890d113a1f7c4218da51ce238b44d4409592560004498892d01ee11e444e86790e860034501887b1252238c4f988cb1246153400e839507262bdc3f2872506ce31044218da51e1a2ac43828d0d024a1c740558ec5019609a404a4743800224c449680f7125622744908743097212ec49489230a9a17dc1ca839318821e2e2a688431e1a368468647438cf2) (q (ReplayFast.packedGroup 6 0x35860538685206e207457484b513a21a8c234846d1dce371425b923b1e4d28fe16d839d073e0e3c05386a314fa00c430b8a3f224e35847a784630dce05840a186530b42197431981e7241600dc6e24d61814e27446d38684947f1b8c0598a3e85b71a8c53e80310cf63ab405980250b56222c2f7863304761a8c0538d6118ca32d427a91271dce0b6c1b18425006e13c49328dc49ac31a8c4e88d61006e1a146e2912710da3f22756ca7d0cf6185c3518df30bd214f444586690ce240f40c1823b047e48fc43b8005004a0a94a39845907ae0f6c32b8ead252607ac02090cb1dca32d424a91271f7a3c045d384f71b893ab67b19165224d2f66197865694fb3ab435186330c2e29f408f83cb04fe4a4c141912704f651cc6fe824d0d0a2e9c40e88270812287c54486cb0d920b8c2af8bb51e42029c5ec4ead8d46185c53e83cb04fe4a4c13d947305560a0c893824d01be060433d8ab30b5602cc342824b103e0be47e04a7d879609fc141818121e600146f981df0cae195423186e88797060487980df14fa445c0a080051be6071ca4790a10796195a746c6a307563a347568685006206043518031049a37f4013827314764a4a756c81d143e1b2c36482e317b6519c4954e8d9d1a207450f86c917b61a7c4954e8d8d461a1412694bf006110ee929939e864b07a486141a184fe3a347de86a30f263ab4319863f0842111c22089d11782211c6878e490342198433c84e5224e13c48ad8bdd0ee603f42018f1a83433ab431986a31f7a09fc3c98bc1108629ec6fe863f087611140f4861721e21b8c893915b171a3b04a3981ed148628c4192821d03420f6c8b48211098545a61ed83d706fe130a756c79303d21a8c30b9139224e43c432b86e71f7a37f413f915b13a23b0422f84591c9a45a45c6947303da44541088adb1d5a4ddc0215169903a209c53d8a1f1a1e18640a6515b9f7a0ecc8fc8bc0a273224c62d8b3aa1e31954698863ea1cb18644b750e18dc6185c7648df3147e194c84dc05d086e419a764c2f100b21a8c72b80ad0cee06147648cb30b563f6c2f5838f0c6638bc5038bc09d9319a434f85eb1b8a18cc01b44eb9ec613aa740c2a5010113ae6fe800d1dce1a8c72b8677140a13ac8c68e8128e513ae7e484ea801b3b243518dfd001a3b9c0518dc509d6426ca3990bd811a439284dc00d014613ac3518dfd12de1b8c143800f1d820e54634906b9a52395a006c6a30972372401291b9001a395c6fe896f0dc6185c5e48ec108c6319440b84450ca53d5e7ab90f6806b007401a503b8dc21a627e4c2990101053630e88b51b4a00bc5db87af029a2a64228414d916a15dc0a6901117813d6e35186171d92449c2318ec108c2112c373861d116a425432a80312372079c30380430d0603cc4129449160e1e347ad83711f3b00746fe4f5b88c63b0435180312372181c7f886829e9f1b9c6f990b1147d3b263738677046a37f4764818f1d813b2677381cb28e6023433b86a30756029401891b9003a020414c8dc517b613f47ad8ff5014e395c738c28114d928fe6f9800503c21952308c41508c90ece7de83110a0e3b9c35184f71b8a11bc2788f4f0062093433f83ab108629ec3408b9124a625bc1d9826704b651cc72b81ed179a19eca5f81810cea3c1451f43b3908629ec5c883ab0d461a04929896f1e9e00c4126893b03d2009c5a38e4a86233d3c4e88fbd0c22210c420884715da29ec5278d0f0d021aac9258e710ae215cc1d9831101fa12d438380c51d9118464e886110d913d3e4e88fbd0d0a20744138a7b143e343c9258da51ce23e7474e8f4e9f7b18644b34f9d93a21a1420488271a1e492c40e8a1f0d92143431b8f4f8d0a207450f86cd104e343c57488250e921a8c79081271b420ba409685771cae12d46d483b50766186449d896f12561bac23d87511e9e46e2790c61929293c362b090e09dcf18644aa4ec18c322522726c2f305ea001271fc1ed2635302e66f8d8086433c7c4b34031864246e46fe826f2526393472b83211bfa46e4134947304ea449c1268617063e302c02082c900623b9a605c321237237f413a912704d2393472b86e3049a536ca3986171c7e0c7e17982f5000a1b8ca6d91cd0cf207b418f43219c9a395c126861711ea2374134826f04ea242c4a0912703da01343718679153e3b0489c82f5063f3b9c0bb8c0b063e46a42ec832108ae125c24c91ad083d3b9e33c86e3009a07b416481e718063c4401c800d00e53b0646e88f504de250413a91270dc609a4485824d1d820b247ce4ec19c9a395c47a88dd04ea449c134890b04de2504371824d009a38fe33c81ed1c7e36dc0c44e4d9c9a23d412e88dc9c9b46e412e8dfc9c7f19e400692289bfb186446b4ded8dce44541a3834502c6358e0f380429a2f19a42f44cc988b2194a65fc835105e29ec50f86850d9a258c2a4896a98c3198c7264c098afa12741e291ca97af15c42b9840317ad2fbe20c8388970f22ec1214b71824e056a552c68114a232aa526c5510c6e39d24cfc2e5102522fe2ae82e70d99214e2fa8b708fcf0aac83844b397de1a1207cc1e728da197204ac08d136902064658081124212cc04a906b0fcd0206259809501f224940408677140a1b8c47c86990502232c4868a27283912ce07c84b3234a020446584bd124a025433b87e71242) (ReplayFast.packedGroup 6 0x144c64b432586224a4c00886a31cae4ed419243b383aa0c6a192c311002211249498a790c3a3684790431186220c947de43118d460ecc18880111cae185c37381610ab62cdc0f4865d08c21a141268255069a4454a394b378d460c441d9855b00621a122adc1610dce18cc08f861d0c2e1a8c40f881d144a293c50f86c9256a151458885a10cba13c40f386ab1ea6482c7738dc520da156c0808f2096230584373864b08c2384a1d9c617064a3ef437386530c323d6a192c6a3064a37142b7831100224ad41788b3718610c9635180111cae2f642a484f7103a209c53d8a1f1a1e369474e8b108623004430b86a31be63d3c7de83b31b8a13dc62c800506223b0422c90f3064a061262ccdf30c2e3d3c7de86a3076637140088e5703c2195c2258c8f0fbe29ec5ecc68504c237f21d9d2b50c2e3d3c6f986a30022395c62c82ef000a10841d98ec108b22f646644c598c2e3d3c0089373186351cc3518e5704aa3ef44e88dad0d0a207c40e8827149e350c6878e490e190ece7de8311076614345884b378d3e03a44ca4b118c3a38b47904a7d88d60da427e8d3480f311b44c340118d4601e4008912680f33d8c03c413981fe2ca2008c61702720eac00880790be646e435180310c0e017c6fe4a4b85c64c746c045f3956607a416885ab1b3901e6351813925260d048dc803100f2449c343881d104a2c1c2f98a1f1b42181c30e8a4b1e420ab426f4a4b8d0e207450f8da1104e2a244128b07081217cc79080ff02062c9c6fe45f3943e181c1c88a991f3a0f0221ec443087a139203cc08100f2004433d8139075617cc2d5888b06b20e3c44d947325261a8c85f869f1b8a155c2578fbd0f5a3b9c6fe808d10cb13f457545f38cf60e8c2f4853d0cd2060c040800509d70be46594079913651cc94986a3002219ec30b80790bd2222c3348671010213ac6e285f31f7a1b8485845f388da13dc9d844eb913651cc14c80eb0f5a3c041528fbd09e20b8c5ad8af9156101e644d947306824a4c3518139075619ec1c783a1088610f403c86e11f7a274425780811b8a4fc434f80eb09dd0d0600881390756185c55982d10ce216ac6ce83a30682226c1418ff685a3060429e409f8cf6060ca4485f280230044168889b0d4637cc3198fbd13a22f04040884103e60be45278f63013e13dc6e280e91b950046168889b28e618cc09c86e10f5a3b9c23484eb25260aac008828329b513ae3d6861909d50b463518df30c6604e489386191d19004677391b907561a8c6fe801105a20a646e28bdb09fa2f721a0d2930d46449c16d863b00ba19ec342881d143e2ba41a08ab30bd20e3c1d08b1101e2292c34f8e1f1b890d0694986a3224e0b6c34288290dee20745748a1f03a6017433486710b560d045258b10868316ac338866f0cd218ec35181810a7a110c1a080a7247e36046be8dc48683060433d912d049651cc171905685b709cc6fe41398cf6185c3518ec114fa00c416d813900b6017431d8cc9163e0e7c22c888b0cae219489383411e9e28dc35186710cd24ad4525c1eb03722d2c15182e301d6425c6e243418d46449c0188fbd0d0a207450f86a315621ba4171834118c1219609c863b1d8211641cf8617199229f444d8b370dc651cc7de92931bfa00947b583db09763b9a09ccec105b629f433d81390b560e744458a4b0c66219444d8b371f7a27445e080811082211c0f982f9149e343c12282811bfa4a4ca3a81571dce15dc25d844b1de92cde0128c6490cb1a8c1ce867b1116449c31e863314fa00c45048685004a371440e8a1f17821b247de854509ea30b49698b1082733b0409c88651be630c4002486594fa00946fe86a310ca51cc59b8081224e2c445c64b3781e20b6c3518a7d006219ec17c8cb3048a19a434f85e91b8a18cc2ab8a09224e31941408fbd252613dc1558bdc94131a145108b3290cb03c416d86a314fa00c444d912714121a1440f881d144a287c4328b1101ca32cc34f8dc50cd602147778c591dcd2c4640f8a4f24c12196171823710c92826351889b224e03c416d8a7d006219ec12282e3028a04f43429081103a371450f8eb90d9629843198d16871737cc027853c829b03941504139871e3b043518a7d006246e46fe81391f7a0e2c8938685103a209c53d8a1f1a1e27444d88da5029a492c30f8603005e4c8c60c438b9f7a19ec351889b28e602041c5887b252627442578dc508de1a7c075906914c112be23684f7260212b21c5c0810d463b9c14c84691e1e37143d88ae9141104e653e802501e2185c3518463095e2cdc8938b11097a1b843d6800507ba04e48be838a966f15141c782db0d4629f4018867b0d0a207450f8ae90d9a12b4171846d049637140c18565000912be2318a7d004a37f41c780f105b61a8c018867b0c2e12bc8938b370ca6195c37381d30d0a4a4c41486f71ac23b9c25b8ead05c60914125829303063bbc9e781ea9d5b420418d8dc5029214642ce4d6188d240dc4d8914b0156157c8998f20966f0b6c3518a7d006219ec31985e504960b8c51fc6090d0912be23184bd0dc21eb459b42db8d4629f4018861705b60e3c1cf839d147e4a4c01280131ac2449c44d9473095e2c4425e84630dc21eb48048b3787ba2cdc2cd44af814e1a8c7de94d30102369c6e2854708da13dc98084ae9b4f0a6434f846f14c1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4423c80a31b8a11ac27e85570f961b847de81570ae620443ee47cb81fa4a4c35180ff224e004423c80a31b8a0c7c760861702ca3ef404a87cb20d651ca0b2c463097a197434c8cef02c915662368559015612c216dcb5f0d5503fe18f8ec117b23ef42318a5f10521bdc40e8a1f104a272407e92931862004430b86a305b600c487b80ff15a23a3417381270d960c6c319901881ff004416d90f70d4600c418f8ec117b23ef42318a5f10521bdc41289c9103e293c07e92931862185c1568e070d563b9c278850301fe12dc6e2846f256a1a7c18e81d30cae18cc73a85d30a8a0e3c272923907a50b6e07e929305b62d9a5eccc3101fa4a4c52f881d143e207c527861d13062e0499a8f2097030b9c7154b679862297c40e8a1f104a272430e8b670bea22d46b58d5717023da45424b81863e3b0407e92930c3a30c45b385f5116a297c40e8a1f103e293c6ab93371f7a118c2a2892b0d460ab470386ab1dce13c428184b70b3a37140998f5e96cf063461880fd2526297c40e8a1f10521bdc41289c90c3a2b445b382e71e4237f401482ad02a23f925b3c0fd2526297c40e8a1f10521bdc30e933f0a261bac7908751024e0eca52fc0fd25260b6c3424793888a18fa21dc2e725110c7e1d580110d460c7c893843b1b9e30c22aad00d0d55112601f846108323dda18fc3ab01fa4a4c61886a3072a0c7c72b85551b8a11243c988431936378c8dc8c5b17b23ef23c9c0fd25260044051846f15ea1b347de8545064a4f6428c84b91e0a139433086908aab11b4351831f1cae30c41ca8c691bf90c7e18f87931f790c7e18f9473075603f494980110c3a1a8c3709093153e37f48dc803113e612e400e8ee7014633d46e284ff14be15542ac8f2094bf1b54618431f863e1e4c7de89d18dc2424a3c9cc310baf0e542a68766864b1b844e8431f80220eac4f986a3006230c41ca85d70fe62a4c07e8f91252503f661880110d4603f489386e3001a0c943c98ec114be12e41ca8081063e395c140909305da36dc5c089f3014e359425a431f98621e4c76083951bfa0c7ca39800d1c1d297e35180fd224e1b8c7288e571b9246e43c98ec118622f246fe4793863e51cc35180fd224e0c940068c31002221ec25d8f631bfa19946e48e57237200c4056822f0ec632846f5884323361b2218fc3250d4603f48938287063e3b042c5c4bb207d0c7e61886a301fa449c1928287001a1b8c30e831f15da210c69486991cae12e46d1821b1f7a3694790431f9bfa30c43518395001a0c7c7178e56863f1a8c07e9127050e00343718c310c2e19e4849831f03da09140538efe864b30c435180fd224e00440518dc51dce003431a846b1cb9003635180fd224e15340068fbc8343376440884671bd503f607e8c3124a61a043f88c3081fb0eac2c58fbd186218744e880fd0d02209440e882714f6272450f8d0f1b4a4d0c7248f21024e3c6c2bb40fd8b1627447de83ab1862004430e90f70bea07a445a919b1aae36b44218847049a29ec6878e4b03420a9c35280fd0ee615cc37581490f560d0c22884211c99068635180110b1643dc61885f51f7a27446ab884314f6392c4208a4f03d2185c355947d09e213dc6e2846f064a195c16790430f2618fc22084e7002606823c9c79325625292192cc310bea162c7de89d11aae004487b884314f6392c4238d0f0896116422f85770292393419292b88b17185c00886e70b16118c7ab86a3177e00c4341881d143e2d9c2a28ec90d91162e7608d4303d22d9c2a28c3124a61a0440e8a1f0d9a0b8c36486330dce185c8d9858b14be0d225dfc6e703d235825b3c6e71862004430b86a316ce00c487b8683104a27246a18ec108c638cc5df8f3a9c672d9c6a18ec108c6004487b86a300621a0c41289c91862207450f8ad11bfa1b9c30b8e331d1a3c9c7648e749e4f185c09886cb1d9318cc3294ead9aae51dc6b54e8d8c3a3c82719ce331dce11a48a54e339ea63eb26a1c01121ee1a8c0188683104a1d248dc8dfd1a86074c4014d438d0620944e48c310dce185c5df865496cf1b9c618861703d22d9c6b092531a853586231865c9a870b8c6188d17a5aa1a025b3c1e91bfa1b9c5b3824d04da0d14a3982b725692d9e618801116ce118c760843b0d1220944e48ab498b3140c7194c31802243925b3c1e90dce2d9a52fc461064b440c95a400d8c320032188ca5f0d6100466fe86a30622449c33b8c3125262814a398d4310861d6468b81a5006231643518311224e1eb47de8011064a37cc04089d11d91350e68b86a3064a18cc18891270d92020414c87ad13a1345e35183250c66371461892931bfa345c4218b329a2f1a8c18891270022395c5768d170f5a41347de4d178eb21a8c18891270cee2814a3980111cae094c62ccbad1dcd30c635180111cae0c9431982e50d9630c482e947298631a8c188807b224d0c963518311224e0c943708fbd0dc64a4c0088e5717b320b46fe4b3781d602122adc0eb1af90c963518311224e185c329844b01020c943518311224e156c03d94728ab737f47de86a30622449c00881fb0ab637140d28b37051a536a59bcfbd0d460c44893801113a243822adc6a30022395c64787df15da4132192c6a30622449c04087ad03963b9c14c94731b8a11ac85e8dfc86230c4494986a30022395c12d8449064a) (ReplayFast.packedGroup 6 0x22828c1c24d04e2087416688a0a303021c031806522fb1a144138a8901a62232807c88d04ea45f4460900f0446228415382d305aa495c3c08a7b1ec21a1c45a88a50b4e36ba8bec88d04ea088c153879f0c2e361418f5179916215349254a1994321a0a524c677149145a61358f60a2cb09a44464a1994323a7a8afc06300d249cc1e0515b8d961b24098855f13162ccc45650ab83da42aa7fecffd0ae52b761428adca29743548064a83896e19945414a8180863d4c5404eb38b8a171c1c2816f1d66010a8a4ccdf209905ee14586e303d230440bd81b4a1cb19dc8a38e550c2e367a6f2c641069e379250dca1b18ad43861b184a49e6f12dc79b4ad98bfe2b62604c45b1a62196c6da8fff0eb5160e2c18c08a19707a413f81b49a0f164468350c383f628a44708253118942f649b8f6312292b661ca863515b142c61ba8bbb09412fc65f8822ea0d713c421241e3804e078a834c6170d4d415e86a85252899410e75c869f1f7e37ec27650378b5203ac15149c18d3e03a44e0501983da469a806c7410ad613927f0c6c51fc23f9604e8a5a8f230e643c8836c9fc71a7c28c80e90aca2d32756c61d1d593f5e0de811700853cee078921482133cec0844fc197b6235c83c89189f7b12f44194af995f235e27cfc45d1f3b0e041ee4f99a2020a725f5cb8506c615c45f58ee89edb3db44a94f919f9238e27c5c099093d2a5e0f68a9703e13d7e53680809eb7021c40c4d7182ae09bc0684a8f8bfe2a3c6b84f5782c2384a7a8c1f309513cee2ab89369e57155c5ee4ab995723caa3dec7bd01453cd614e82f905ee0012380c56d0e0202020c7c4bd031e3e2a793c05d00b215b23b2c6e1097a27ec3b294369e371b9452c4eff89763b9e239915e9d93169c57248778ce216ac77788769d8307dc2544e8d9156134a72ecae91b01395e0438fd69ca336845038c769c970b9c0a591489c6729b400991429c570e3c70f4dfd9e6a36026ecc0a705c634626e8caef0101373e25c8fe29b7f24dc27b89409aa335446a24db781d60a926a1c2b7010133be72692850009299e2fe89868c9322fc68690111ea1176e1518080892308840b98a670942087c1be81f084430884248822489531a7c14c867708de19d20fcc0a3097607e4324890e83f3089ca2d8843014624f46508aed03f24f6449c854d1a8643544668e2f189a12a470d89208953089c7a584a883f32bb43f48227127a028c1b185db09e2126c28c8523127225042a68cef07060dd449d81f128b6210452786ab054e07e46b888e499df33bc49e45db9936328449e80a3119a36dc05685450a9a24e46df8933072a08cc36385da9b7f1b849904db795da11bc4668d65126612ec1ba8d839dde127a6b2c3951c5d350e237849d097633be4668e2f19970e54499481983da2062248c671092207c239acbb305a614dc5d98a5b02e61cd4111867103e21ece1be85ca8e6b2ecc0b9853714b6126c66546b98d3a18bc0f787351766148c35c81730f66088c665c40b0b951cd631185e28c5b01043168734986320745748c1f815a36025ecc5c90b9a19a42d48acb057601541514b679f32210a5afc2e305412c86590808095cf23dc47e88c71792237a52fc161000928a69ee88c704ba23da4efd06f00ba016468993c5069e39b2435c8d3011a25423fecbff12011c3e41a870e8c1713dca6c43db91363732190cf6300a50a364b7919b06422522029c31f1232014c14687ad0972246c6e4802511c217e431a83db1222118c63283dd071e0d8c57343db851a12e46e488e10f5a246c2fc80250f5a246c31a87fd19961fe41b187c527b23c7448a428d8dc623241468dbf29b61e14470824d122200743028d8316e50a36371891b051a17dc2fc891111c212eca1e428d9236245c4ef88e11b922cec25d86331e3e2442029c919063e014c30583db051a2384435807b13bf246c48b8dd10f9521ae01287ad12364dc43fec635183e2b8c1c78c6512210f6e3058053121e246418f828907b51bfe37084b90d31182e18f891900a6243c7dd860b009a23da305c60b123624441ca8b6b292d182e25d8ee50d32246c37086351452245a029c91900a6182c47086050bf22444772891a8c17014c4878919063e182c25d8ee50d2e1a6448d86610dc218d448b80e717823074040884109ee293c48a89910bda386c47b460b80a6246435189110bee3e7c48d86e1009a069448b891501ce13dc37f8c1c80a7243c48c88c9063e21ac02989110bee246c3d681a5122e24540ab84f71bd220e468780e70ae5014e48c886b051223dc487831f097626444178a1f00a63554a2d85450aae039c9908fb480a70c7c14488f7121e264441d86f7105e287c1d582ab11921b8448b882116aa0b9c0c68899123219fc48d860b00a61ff448a90111a1a0f8c4ef486b851a23842fc807b12351f2e4208b54895f18147dd43db9f7623da18fc31f1bf90c9634f917a863f03f494986a301fe449c3e58ee714be1b847de815718620c9418f844b23310c7e35180ff224e0c7c76087cb1dce297c3708fbd01fa4a4c4168e57222212ec324808128e60aac01291b9064a055c008861707b63e2c1c78445095e195c6e281d308de1a7c435843d28561e0a52fc6a301fe449c18f8ec1097603f494980110c2e05943488fbd0cf220b472b47cb81fa4a4c35180ff224e)) (q (ReplayFast.packedGroup 6 0x194014912d1cf642b42fa881f104a209c54689c91512034c04383c1044a4e34518819d08c6533a1e0c487215a20a437b8033112209ec15383c123091d0e13d87428f47223424380331122018c02380450056019401488a50f4644bc8968141014e361c068923b15124814413914d29291e8e4528487006622440318047008a00ac03280291cf617ec9ab87a3160e1cbc41280d3215a021c90288b4890f121c450827311191d2e5b087da890f121c44a826d1119121e019889103d2093444682611132121c45c818119a62d1c8798026890f00cc448824d090e223413088990e9623040f688b1008e011401580291432141c45487430152525250cc48711620934019889126ba1f7c3ee8a7b149e301c35588b5054e29023a5c1e9238e0b3436e901d069a0bd489d4487890e2264130888c890f0934446826d04e6225445083c1878200cc4488047008a00ac01481e90dce1d2c4608487001a1a0440a8e7b0bea22d40b88abd2351205631d8cd2801b1b9c0f4881f103a293c50f86cb0d920b8c6f68345054e1aa455e800c890f1b9c01988910e9623040f483c10fb2229401388150d02207c40e8a4f143e1b2c1718ded068a118415384870cb12056019881511210f0601988910c6607a43ec88a5004e0f0440ac5fb169222e21e0c033112218cc3ec88a500c6011c022802b005201a43408825160e0f041c782d10c6a39ea3a5c6e703d20644166816d18062dec0b18abb230d1d1e06f9040897f0bb444e4379916215348cc419183da0b348d3404d8bfa1a0a019c04d117a01140238029005600cc73d85fd1a91013602691a080cf0aac92b404d809a22840338bf11129019e019804d1142019c44c8191114a01140238029005600cc73d806300d22b620c8c28700ca01a47de903f1162223425d854d014633d43894067809a3d8c450404d809a09bc446404d809a2254019818d00ce495c99f82a705c622740bc82e5113105e60f788191856298c0c38f2f2476017479a82a10d3e042c077406780ce018c3c0874703210136155826324ae1dfc52787810eb21d1c18286a3008a011c014802b006639ec0c6917d1e422d6c02688a50bfe3a7a026c4f10eca37fc05194e0806701343a5889506f2228401988bd000212fa019c74b112a0de4450804d02f200cc8d68d851182185c155902e80671d2c44a83791142013401984bf91820aac7ee925680671d2c0c6803302f219c473685c3009a19b441586db154222c20bcc74b112a011c0158029008a06340bc43798e962254023802b005201140c68379117a12fc0bcd495102a23040bc91ac897f1d2c1bc88bd006619c40c684bf0c0e2294736837716c912fe1bc88bd009a28621bcc88d0e96225402680330cce00043718d551ec612fc460918309822abc1bc4b6583ee2272557c00111821d2c01986670ce206344d7900f1cda06142e191fe897f01343a58895000223048c188b1111a00cc333887b115211a425f474b806607bc44e404d80662abc44a874b117a09340264aaf80661d2c55788bc8e9709ac12f889503da2262019c0330e9622f40158045008e00a4a4a86031a91284634084f308d62d923a5c02b008a011c0148033292a1d2c5088605114a36c400088b111823c84737800111821b8c03d88a122fa2252737c7851e1222a2508ce9f0e8a2a34508474b849a19dc3a5869294232dcc8d0474b849a063402686e315f900ce01988bd0002018446088951cde460c01988bd1cde1d2c5084e6f80c22254557c24d04c6536c37188a09423019c03181908e971d2c6879178806700cc45286071a9100ce0338063142200cc45e8e6f0cf6226412f8aae95430194034854d154215da737ca11006622f47738a11031a00cc2d385ef0bd218cc31e81850c7639bc45e4e93a78205d2737c8a91cde155c4568eb90cea1a7c44e4e6f80ce018c36488430e8e2bb453d81911d2639bc1268271014e225471f88a0806736c40008eff1cb222c446080331151352634088250e923522770c4731dc135260338063032928461ce8a110b4e06346a488bd1b62000403088b111823bfc45480331cda170c83e92fd02e900ce28384690b4e18cc0194f13814e0212773cee7096e22c4446854d1c9209d4550caa10d0935262d38a1113860e7403380631a9222540b98043012e3c4c557caaf0d093c4e1268271043e0b2c4504d4980ce018c1358e6f155f20943a4819094233c4c44a9165117a46e44608815142222d240ac26b0c0620545578e9e9423459445e8f13112a09ac8dc88c10b4e27a46c28b310c2e284430388a5070622a4342881f149e227435486a7054e13f4456869f1a9128468b288bd1e2622541358a1122ca22f4789889504d6019c0319130a3733c4c44a9165117a46b61358047005600a40228c95292a180c50c5165a2ca468600088c0a2cb3c4c8074379805601140238029292a018c032832110f602b445280d10c0a0de2807c895201e45f44508bf1911a459403180651ec622640568bf09e13141c784935ca307018c03287ad111a22a404680d30e4e28948369181913a0a64456517d8556098c817d02f24ad403e0238045005600a430b8d851e413c4e78988bd000201ec4604f138056011402380291e265254301918111822de483d4f13a01e021c03180651e2609348be5181a30646048075185a4ae) (ReplayFast.packedGroup 6 0x19941d241d980e219dc05184bb0cc217b401e80410cce2c4c0f386e31b92009404091031382059c0ec800508b21adc32d4b138cee028c038908b0d1a0c7c25d84dd0cf219945898835105e1fa450f945b0a8a46548c78c8109420d8c2d985f919960b9436584db087d332e2a68938990319842f6803d0cca42c47698b4d09de29846be849b086a0f4a589c6610cce199435386a909e20a9c9388f81093d1a3603880010cee028c25d908b09ba19e43328977232e25cc8e486c910821a344858deb11ea37241ae468d86ba11de143903e884f12741ba8eee80e301c4213862708ed176e779807488ef01c433185c5084e01c433185c7037a198433385db0cee028c038837d01d60202213c0710cee028c86a8661084e45ec1c2837d01c2010a213c071084e19dc05190d50cc2199c81592551da647047808005028a3a02213c67701464354330866508ee109c276917b08223842213c6770146435433086650cc6109c3468b1325de40aca508075201a38642724b138cce0e142e1905288ef19dc05186610cc611dc8bd837d01c23b5a23bc6630b890a3664e942080e3000433b807112da25a44a38967198a17dc23b4071800219dc2a6807112ee25cc4a785f719b901c62a6867709ba19e414689f300e2516c4218aed162530e62fb88d897e324cc41688ce9743326c5768d652842235a589cb13119e23642fb88d6962715344168e2f199624f2038c6e322720a2c0f48071004e2c4a146c677051a020418f854d0cc2199c5d086cd05c6353c41a8df70d512e8618f8c3889bb19e426e85d78002247a26ec67917e2014c33c84dd122e2fc484589110bae3bb226ec67917e23bb425c8c811a92422c4888ba1072a245426e85571705352633c805317e1320633c8bf1097219943318ecb00a630ae5658ed698073bcc7774bf19dda19e433b80a3122a33d47238b46971f1b8c14386670cc6270ca388bb1222a010c366921902223c8a5b2d2190b8a189488a4b478aae355a58cc5ff15c515b6223856c961714640514aeba4921a9a56cd0bb1cf223ba008c01119d92abe5b9897312b6363c2dc4449893a11241c44aa185863e0c8b34a9d925e26c44924a7f88d6218a520d07f247526a634e8928900f369440348b5805222d2460c4470ca522f65748d81124d22d67d982b091634dac40848ad88d613cc5d248a9a1ea03fc5de48a59d1e168a450c1f11db5227604c80d9023922669df86c503ce2eca44ac1e922a122460f38b7a911b2c2c52245c98b92173433885a91596025c111486582e20a140f481b510ca08940134865850a05c40f481b5222a18942e68381004d20361be80f08f7b3adc0b78bb28e27028c25c86d70f790de67b28950849f07b40c0912f04f644b445d903d043d01a62a6890280cf1f247a0406580b2016c79a8c6a80c700044b140478aae2192022c5c9069e279a019c50f1c85008e0148022805726a4014c067117a018c01988ad014600a425c824e8053018c0228047005200ac73d806500d20de2019c88d148223040228047005200ac0318e7b00ce22f4019889100ca01a4264846d101a22c42a6871309ee15d444c87df0fba032c3f08a4f114a444445486ab1f2a3fa41538f5b112920364468a411182011402380290056018c73d8067117a00cc4488557101a12e425e88a9114a009c27e839519022bac45a808d0dc2424ca078894901b2904460880d09fa22a4127c067117a00cc1278890901b019c45e803311222034454824f9b921b8437f88a10d22424c1448665049d203603388bd006622444068899050640ea406c88d00ce22f40568ff51a32225417288331141093e44c8895148223041558065049e0b944068f7d0aa9203652088c10556093c92b8a9d171d1be61728e2480c700cc4488067117a018c592889480c700cc4488067117a018c44c828329b61b8403388bd006622440318899116220341718a6b1139018e03388bd0cee018c0328a7f11422a8411a888d22f202b412986f90fbd2a8603388bd1152460452088c109fa3fd44464a7f9482230403282e514fe02b44464a7f849e29fa406c06500d215344068ab09483019c00088bc8f471b9c1a4865b02c21e8a51dc6330eb61514518ca370d9126de3118a39231122e622d8db50b351e8e22d80048ef314ac7a340078cde001a25fc73509460e141be8d8d136d121e2398eb48783102c2514067890e1a144138a8900ce2232112c171043a19c458c81f0802b2efc00a86291471019e0338899090e018c032877880cf121c1128895078222843d1868510521bdc03388c11ff622721e0c7a30782089444a848700c6019444688b9097e1a0c4138a8901a6021c04688a908e60e0c25b84a0897f01140238029005600cc44883c111721d1c73d827f146207a43738abd177e12fc9d948b98066224413f88a5004e290445c81811475290624385fb072a457a518c3c1006622442fd88a50c462efa1e0c3c1116212fc019889104fe290446086e714612906019889104fe407451c84610c523d62518c487006622440f4834514330a9c07f879e844b08943d1c8b107830f044138d0f0a9a39221e0c4870d09089644680331122121c0318065044a22d490280870782034a112c7a3111a121c0318065044a029c06883c19512209c3424225911a00cc448827b090e018c02380450056))) (q (q (ReplayFast.packedGroup 6 0x1ad400780c311fa042446340c38cf2137403883350d6a003c0c6800b19ea35ea007c6b5031a030c33b8025097a1b94231800f18ca063c40b8443067e168a35dcf971be91ad6061800b0d6a2f4447446b5866a062c0618071001633d426e86b511d6240429f8945072a1edc46946b58316030c005807109ba1ad429f88df11ea3e8c7fa88c48d6b0cd40c586b511fa155c8e246b589ba1ad44a784fd1fea233a35ac557238a0cd60c580710016137433b890712c2255c7a18ff511b1062e0618071001633d433c86770cce3ef435d86b51ece1efc512818b12c225dc836808701020adc90c418b8016030c7de807119ea1ad433b86791ece1f1c3b584dd066a062c2ff93bb119d062e00580c31f7a19dc0c589f30d7601c467a86b50cf23d9c3df8a250cce198c47588f51f4641b4241808706c62d9219ac00b01863ef40388cf50d6a19dc33c83351ecd1ad600580c31f7a062c0388cf509ba19dc6b985570d6a251408488d28317030c7de86790cee009c37281e9147a4f6c0c594c326a91aee00580c31f7a1aec5e8c01f01011aee33b800b12ae01c467a870109b9030e038800b19ea137406186bb126a00044ad8d1f0df223fa35dc0710cfe1aec0318071126e030c0058cf509ba259468f86f912011aee005807109ba1aec17280011f1e2f4447d8ff511992f4637c80c28d77030c35d86f9897a1b843b282890d311aee00086bb0186002c03886790cee1b840b287690c2e13f468a46bb801619dc4ab893d11b201c433b8d730d761372061c0710016137433b80c31ae6255c49e86bb11b1030e038800b19ea137433c867701862f4437c8933128a233c1728557046232247b34bd189ba01c467a870111ca23ac5e888c48df31374005807119ea030c3808109119a1be4469470191d223444a181098bfe2fea061c071001633d426e810901861c044688c5f1a551c0626e82e500e21c0400584dd015a01c467a8bd112be25142fb908697a3155c35d40c399ea24dc499893b0aae030a084c071001633d433c8bd119be04225e8c6630cce3a54005807109ba19e417280010ed21de441988c720b2234a419c2e5015a330c68c89008ef323446fb88fe8e03234c71288ce845b22fc015400b801620cc11686e1097201c433086670cca198ca1b8eb3159614bc24f8117022216946bf845b0e01197e6f588f4801719dc038822d211619e425c8dc90ef2002c32f499f92023c7447e47798ed608b437f824d211613743bc8bd1119d1de625c8dc909ba19e43bc822d211601c433b800b072a33941ca8c6911891de611686ff049a422c03884b909ba19dc330866712c235cc4a5899f1b92236447880ad003a36046fe87c7029202043b5877922062e244dd499f994a24f2419c22d097219943318ecb185508b603884dd0cf219dc4cf896111b202b411692971a3108b611684b91065267e1168e17097220cc4cf4e1785121bfa4cfc07109ba267c47288eb118a2f561728fc6933f137433b87650cf201c45ea8933133e25125eac00b072a378c3fc87c517aa2334469899f85ca2ffa116c07109ba19dc116896111b21ff62369048845b08b47a984b909ba19e433b87fd060a37240f3899f004a11b40c789f31af623f45fd88c69af7430c6bd88cf1f3623126bdc0ad1c85063e370846318ca370c222818e8ffb19e4271822d09e201c426e86610cce1ff44cf88cd0aae11b4668871505c648dc3e68e8c8ffb000417287fd12023f1c46347fd85ca1ff45ff88828ffb0b946bd8e16845b19e426e80710972199424f80870ffa267c2368ed31c3623ec27188cd015a08b270dc6650972127c26e8071010e1ff44cf846d1b92386c46388df015a0974721cfcf0cbd386e236867921863d22116c65f09ba1984333875f0ed6080411682a705c60a7c040499f897201c426e86790cee19944af8961126e24046e490c31106267c47547fd80021ff46eb8557173e240270bc965121611b47cb91d88ffb0b9400086cd1086385c5cf87fc9c2f3e1c4b24deb9c2e253a6f3d1030689267e6f58de6846302b412e8230805300a44cf44018052100270cc0291d592f5e0148bd68c9300a4324470f80521c3a219c02908651e2e014878a8eef00a43bb4e118052431263cc02918f136ce0148db29b2f00a46cb4d5f8052357a6ffc02921f930960148c24902700a44094b9f80522e7a58ac02916291f8e01487e29bef00a4a564d4980525122697c0291a5d347e014940a9a1b00a49a24d0180524cba640c0292665316e014933688a700a42294bf780523d125dbc02920212c4e0148d00856300a41584569805215a257dc0291a3d1dd60148774938300a47b4498b80523a1a389c0291c9d1c460148ec28e1b00a4768470b8052262a384c0290e211c1e0148d0c8ddb00a4376470580521c2a025c02900951bae01487068d6f00a4384402f805200ba346c0290e09176e01486ea88ef00a45db43a580521c320dfc1bf20a501c633b80a30cc201c49ec8b0b22f60d8c25c83bb0e2619e43328bf70bb6316c3b28f0513e613942a2945b234646aa0fccccb03f1076641688c680e319dc05180710976076423b80710cce19dc0ec80a321161a3418f84bb0cc217b426e8679074a13c435b82891c3648f415386ad105e287c26d94f48d6f0c7c57d945b232a332c57a8c0c874b19dc05184bb0cc2) (ReplayFast.packedGroup 6 0x381c33b8cad0abe1c1a656c677176e34b43834a4980161a444758259126e19fc2b78f6b12a2321471c8a491322185c88385a712c229662ff92e494930aac0ab8cbd0a1a142c4178839143e343c5c0854b00550966182800b0cfe018c50290bd120209647e18a4884b3002c4698305217a09644b08a5911d62f244a24c358bb6456a524ccad12a253844698e391f6d09660058a5914922854a6d824d04b2234c48a89011c72220c707822f071e328472c884318690966480891511a623ac0058259046a25144358883293938ee08c82d5043d22662d394eb113118b61c2862c9c4b28e48b948998c461b744378a39136e226270dc2e3021e0a826face53226937ae09a83428f131c1c3c44de38f2a1c2254fc4b90dc22a7a629d36114c5296e7778f2f1b0d0f661c183d907ba10dc6298e851be11ef629b8a5b0f790cae020832a9aff017402c8d129af71edc46b487f80ba21fa6b9cdcd2222009a6a1c90311f607660ec88f69a57235448b80ad29e5347e2d592a29a2b2aec3628bb303ce216a232d483277e51542324233814e08ca35ac3850d691df6005877c945723644b08a2b123533964a385ff12d1338600586910dc20d7211dc0f104760212659c03d283606dc4f44ca581322b2a5abc5a71cd908860b88b570512310c24c8220992719ec2f54c8f871e45c2644d4ed235131967ff84a297f7027420593b700852fae13d877a967711cc2514b018f36249a545c0f30bb526ae075904292ff19ec9f942eb88e60baa3a0c17104f63b3a35ac6250b991a2e4d58ad889b304143884429820a0ac21d3c68b12dd07464a48919015a2a2a038c69f01d201c40f782a5028a0fe4981407183a203a4237869f00e2148c3a094f920860fac40391010c561b0a038c9a70d6a3f8c074805908de1a7c4bf8b010a8a05148ae82a50ce20e9c0388841149e10a4821849c885313c443c835c80e301c4214945a874f1a7c0e880e900b22c040a282a50ce225fc8ae854500e2269c7f186b500b611bc25d835d09b21d04278849510f20d8441783a7143e10a60d284290d9113660e8805b08de136461684a3100e00f45dd4b018d3e03a44bf8071134e3f8c35a81d108de53e42778d7d09e214941af9217016e0d7418f8879105e05ac0a382e325e24674319888a92ff03a434f8c2f1fc61ad44d38b0112fe03a408f8b3b0a8a465ca7c8bd189e22e3e5b1887896772c045b2831f16752d96485875712821b345108b1696772c044bf8a3712fe1b24366840f0d0a1e7c40f82ab149e0e9449c4b01a32625e489392ab259e342a4d3c2f103a203a4237869f1602269c3a04b018d3e0bc4074852116012bc630d87e2947b43dc6a64879863e1a9a0e8c1f701d2016c23781d1028a372a40bc97917fa25c2403c46f0d3e43543a084a31fd60fac880811722060b8235ac0e908de1a7c35a90d526061d040a28325094632cc1f58043022e3faa35ac0e908de1a7c35a837d03ee47ec15246b58d3e03a435a82a50ce2500a35ac46f028a016ca0185a903a119e634f90368cef187423b44e19c7623cc9de891c89bb381c23b418b9a1e2faa005c00b031601c471c84dd0cf219dc27086b511a6233446888d502422bd235ac0ad031e346435a929689c319e4005818b00020d740388e3909ba19dc270818f100e205c4818df71271205e41686b51279138633c800b031600041ae807109ba19dc46988cd11b2235423682e515ea13dc578884117e2293c84584e0900f07ec005818b00e21374056818f0f8e20b48478aed1086400a3e3c0ad12720b9468c4427884e127a3dbc93b105a259a0c7c95d105a24da0c5c001031e062c46e800b000225b4236914909b9162e0d088d4831f063c2c546ed88da338235ac46d1cbd162e005867712d2062c18280711c7213740d0c4f703410cfe3ef8806834311b45ff88110e2a0ba43df87dd10824134403418f80e2002c0c5846d1c72397a0c5c071001638e433b8961031633d472f418b80e219dc4b0800b031638e426e818f128a0e5470788d2831f062c038867712c20c1426e86790976422c4af8dc921860684475418b80e2002c71c84dd0cee199c331818b12020a1c0c794bb1856257c2c5833592c225744a283950bee234c7178f1f0f8618cc4e48b3b1bc623aa0c7c00b00e2062c67a8e3909ba411c469418b83160a1c038800b1c7213740c7903f09760cfc19a86c9006e210442c8996867f002c0388001031e0a1c81f84bb29c211b426e86610cce25b446e904d0f7e2bb449887c910860adc81443359a860cd40c78287207e12ec33b86672432021c07e8f331b8d0cd600580710002063c143903f09765384371846d1c72137433b86670cc6270ca38911500864ddc1a382e31a3247245c78996831f01c40058e3909ba19dc0c78969128e0cd4364884315da359446a4335801619dc662418f8dc60a1c23680710002002c71c8677031e25dc27b88110fba21042b98ab1125a052443c418f88da01c40058e3909ba063c364884315da2dd482688ce831f19dc194846d0cc2199c57882e3201602020c5c46d00e200040058e3909ba19dc4858903120e062c47e8b7515da210c6ea418b89ee11b41d588c7015a41343df8aed1a323aac3e487df05d21bb42688c8f0f5e324a061c219042a06d2007c2a92119002e0008071001633d426e818b066a)) (q (ReplayFast.packedGroup 6 0x1a7c0f986750b4e16a48ca8ce501d60e5497b91f0895f463c18f84ae89b7020471c800b1822332c2a2869f053211bc0388a0f2126039c172853f00ba176426e86cb1ad6136c8ca914722e207d42ad45d988de1a7c31d8441233a139441784f121aa14848348c6c8a7f332c07382e5000a077c6b686330d9613764218ca10a9a34aa245c54d11d90f6e4a3929512d10efe13f80df030244fa1c9c4f106f3021c87043358d6e1d4a190c7210e1106ce1cf884a836306c40db81b2844302943408962831f09f400581cb153e176205fd1b308b611847ab8004814b029419a8900814b08844af8ab912ca018c4ae80bf16e61fbc3af87e513ee02940bccbc312c1029605288eb0f5a25445a788d2817f0294475822112be18142fc89451b622582031c0810cfe018c4b2825912a20294005837910f6234c05f890100f60adc0c7891505da05e205fc25912a2002c46980a511d608844af887b128a181433f806312ca0c8405f8b7286f319fc03189650442257c12c8951014a23ac49b83351202098c15583791b8a2ff47dd8025106a18143f48759128a32142dd81fd286e0d8c04394e686f324dc05288eb122a0cb46d943358cfe018c4b2807b0669096633f80630ade38e423c94e104b224541bc89011f6e234a1bcc56f1c7211e44b28259122a08844af800b077e25845898af3140a24da19ac0a511d608844af932d12c1062e3f08aed03150966110895f04b2258455c896516262d5212cc56f1c7211e467a867f04b20a0413e837900c6538212cc56f08f219fc12c80a700c638e467a94e1066a11d41bc433580163d7a12cc8d30ade38e423c8cf50442257c75087bf15da289452787df1c8a516455c896529c23c3c62e816585621aaa052c67f00c605944b0833504b253844b2895104422c9448088d3072612f401383db014a24546618936872705944b08b25120225946758dc9122a34b449b416580160cd412c94e112ca1b8460889010b9e0e4c4a284bd0a7e059434c861705063ed21c9c33512a211a412c94e112ca08844af88d300161b8460889010a1e0eac1b480a514ca3aac49b87e104ca343219ac8d300161cbc3c58901164a2584245878b12020a2426e8ab912ca0e54110895f0bee15bc37189371c720e4a0c7c56f0442257c71c8335031d1e2e245856f044207ec3c589611ae62454371818e8f1708844af848b0ade00043718965126e38e46fb8915050613742fb839507270e4c620878a89171df44ae4259801609644a8848b11a61cbe50190930d22245425c818e8917122c48080010dc61b844b2893712ba2d6c41c8d0f11a6055ca5e44dd801619fc64286968917122c005825912a239fc4a2822112be385c3718b2512ba24dc71c896111a6055c2fb8395150d122e0058c1084b3234c12c8901091637444b2448b84b22404005848b128a288c25e8e3908f233d44ae88110fba280c62e893689170964480822112be002c5018c11164a24dc370896112ba17dc4c4848b0fbe1f743ed8c9b149e287c56884dd0daf2e04383448b8bee26240ab8369216631742a586d70916022c01546d78fc220d462d46b18016280a12cc00b04b22594358828b21051ac612c896503f611e449b8b950f621eec4d0872f0ebe33d4358891521261b5c71c8f648d6309940468cff0be20c2c3584259972a002c3f0883514062d6c49b422184b2088437189368df30e3c4bd45bda2260f62110c2590dc2088216ed0550e0d088611088eb11a609bc000896512ba055c16e85bd0b4e018477f890116ae2514524837d003a11cc0788f3b029a185c56589910d4220d4394809900aa3c4c068414d8b4e3bfc2398f3b0d4201846c28175037a06dc37c82f902991be66ce92008b7b0b7400088d312ba055c11088eb04de25944b086f912020aac0408a4903e618d49c282e313ca19a42de8e891d6e202a2dec5a90cde19a456585bd013201542518fff053d279600086f912c22594480895d13ca185c590c99116c220ba4f2c96112ba088447586351582202e4a285ff1e3d1be6182895d02ae0884475826f0df2063c48a46f992c223ac005867f04fa2b3c0f68039190a029c00e85ff072a034457b872485bb0004469895d04422594005895129c23dac480808108ea07bc4b082dd04fa00e471c80a7187d0b76000896502ae0c141968c62844300044b2830504b21be411089e512020a240b880270dc211d494694e112c25034405920503da496c33485a90c6a4fbc04b82a705ba4bdc4fa49e584422544000896504b2234c7b586e112b9088637c89450002259446982210506177c3a184b91202257471c82ab1cc60b8c49389e510e22582110c6f9004e00044b28a4912020884a074a4991a637dc48a46f98002259418288d30df224041328a49065a357a524c6f91202002c469800112ca0a0c888944512a23dac4ae46f98016234c0008965051239fca22822512ba538471c82a702ae32f212cc67f00c62c844b088d31492096449b800b12ca1a4c6968901051223ac0c78bc90df22512631cc631ad534b66fb88d29643234c5248259126e3554416895d09722544590896500f620ca590ca4911a6096449b882d1642257255cc67f00c5292633f8a4900c62592524c91504b224dc8498d2911a62404524895d0eca1df44a2895119ea394455c8cf512a2240412c89371322) (ReplayFast.packedGroup 6 0x83646e801912e6002c3d6896d089a23d41068605129e12ec43d8ee519c225047bf824d04fa242c8cb84af010e11cc24f872709e23afc3f64727889a009400c897311ea0834302894f0976002c43d8ce10f0a23743d6896d12823dfc772824d04fa242c8cb84af010e539c1b18089093e13c42dd85730fb6287c6d086c90c36177e5db8476895f181425790071da912be25780cd01562d9c26090070aed12be3928729143e1f7c393444d8032002c5018b251ae612ba106c20d123e1eb44b68f6312823dfc8cb844d0756177c3f287ed143e343c393cb810cbf15dc76a84c08bbf00644b988dd0f5a25b40c68025041a247c7b189411efe226c4858a0b232e113425d85df143e0eac3648b810cbe00b4389465f97021b2426085770fbe1d640ff82a90e25130654c84c08bbf1f6c2bb844b18de0f72260c70726711136106891f1136242c46e87ad12da3d8c4a08f7f232e253c26080ab0bbe00743f68a890f42343c594844d1daa3bdc01545df91ba1eb44b6820d123e3d8c4a08f7f0032226c0c68a0b12e6242c8cb894f098202ac23985b906c6177c59480870112128c38984f11555177e393872b0e4a2a4c3a48a1f03fe2f8c1848ab08983007400c89731ae21c9c3928729151a2ba43ef84b50aee0eb42dc420d844e0834257c7ad06b9083646e825d001621ec94c894e83bb11b4605401980321df432f820d0b4e00640ee81cb095e0b8c498875714d63d440528e6d199a0d8c1a7875f248112be7e48019041a072c370865f0b4e1da48498e6d199a0d8c1a792411cb21ec43198a90841b24c400c84af1bae0832257c0a327b22c2c1be89aa841b25dc6ac80190cbe253c576877d271d006632f9197003225dc97d8766803300640ee835d0b4e3d44040401983ba3dfc32f894f12da465c0528019019615cc25789768033029410681dd1efe0d7446e865f129e250400584f109821d0c13e81ed003223d401c826f003a029c6fe44c1814a08340ee8f7f06ba237432f894f1282242c132893103e613042ef85a708e615ec47a8e6d003a12641be8dfd029a029c56580550109177e052896d08da197c8cb8977206248ba260c0a503ba11b4106835d0cbe253c2ef88f5098225dc2ff912889833bcc2ef8473029a329424f420d83ba0d7446e919712da250432f800b12b61304567820c8ebf39643d886330cff287c59945d98b4e15ec55989851bca03c22adcd7f20dd077632f894f00163d8c48f86b111ea077411a901f12b6242c514949f11b9077635888f51ec6247c0ee80a5001625b45028a290bb112be3ef87db15da287c70f912b1665077655b855b12ee169c005865f004e11bc257828b03ba24c4254869f134e07dc8a381f4895f156c4bb8ab708de19fc25780808cff169c736893106fa3b022adc00b0cbe3d8c501855a8cbf002c25e865f00c2242c3af895b0cfe247c8cb88dd12622b847db475f9dfe197a33fc65f1dfe19fc13e890b05063d8c4a088dd12b61d944b6872fa32e3f5455b94e08cff197c7b1894111ba002c772944512b625b48cb8061041b242c1068fd48cbf19fc7b1800b097a25dc4b68f7f0cbe12ec051874b2999197e8cb896d128219fc46e800b0d2e2b3c889890b07b2028c4ad865f1fa919fe48f800b11ba19fc34c91970e5e12ec051895b0cbe3edc502890a8e5f002ca72469980161b947e1467f80160d7425ec4bd13f5197e2788ee129c1176664588dc8ab7197c48f453f803a35c21a8c5a906a2171226ec6252829136e021911502322152245cf9106be002c502848a895f002c34f81ef056e4b142059218891738e41af86b108de0d7c00585450916020434f84af09b6463c43d935f0c0a2dcc4de883710f213c47df925489b7002c2d38fde895f1514237848b01021a7c8ca8635095e039c26d918f00d2094465882e30016137480a8a9503ed137634f86710a7d136e97585f91f0912be34f835f0a8a0bb40f982a5053a03ac15c90d525d90d7e71c82958102002c2a2869f053201c423784dd03e6485c14a8df306be12bc14182fd048a110417184ef09ca467407584f1105e16a46a2918e895f151466584db05320a5426e835f00e237cc237869f242e122c0128e670d1e09f4034855b095d0d7e14c846f00e21a7c0098d8709de11046d3429589b6332c14c84dd052a122c237869f0a8a00941af868f04fa01a425785ed007a42c42ad81b301d629822add19507b2463c18f85f91f7512be03484af09150d7e005829909ba332c14a846f0d3e485c34b81f308de1a7c2a2855b1afa2d34277930309e2125c1af82a5010a0fe4171823f00d214f45ad919d105d156e0f9801301d616ac01c4295853211bc34f921703e601c400585450506444417e80270ab6004c88b824505c60a54075919d0cf22b34417931f231d156e23784ef260610d491844dd99960a64237869f01ce13748ca807b00d2156c87281a48ab701a46658b150915137666580e705ca002c14c846f00e21a7c2a286351ad62104975918f09ba07bc96280b90b52102c59b44dd81ce332c82e806889b738e426e80e709b6122c665800b05ca156c034869100f646546b588431936028c5e184bb0bfe4d7a2adc4dd09b6002c0fd946e89bb136c2458ccb001634a47c88691097601a471c84afa6be12bc2a684dc8a7f16a46db44dda6be11bc245800b0102)))) (q (q (q (ReplayFast.packedGroup 6 0x355c49e467f81da024449a84ff127a24e4005886d049a243c46680ad19b22d5227fc0ed126624f41ca848b0ecd10b65038e1e81db1df40764325897214649ec83251de603aa076c0910146255c048893501da02444748951126a15bc468876519ea250c7288eab1e3a0e542ff801d06171f0c583845281db07ec048800b0dc227ec849877901d90a1e78e894283970b94489418f80e638fa0bdc9ff286902ee57c9096812305ec23c809100161b840e580a3014a11ac27e818f140a34a405d8bb10aae516a05dc17b01221b840c7800b0d2611e45028c110cd219bc33885a901760204143948501090a1e9f78055159619fca7691f6817719c4334809102f61b8469480bb01720504740418f88f205ec04881cb0146029400586e1182210b40c7830b050e1b5418f84fe8dab002c3708c11039607b436a430b831e002c048817b0dc230440e58479061607b413e86d5830e01cc4fe467f808234420c7c17b0122072c23c80a3014a13f40c7863310f219fc417418f88f205ec04881cb0146029400586e1182210b436a82871aea078437d86590c2e13fc3bd818e8df7165c230944a8dab016402e800b012205ec3708c1108f20c2c0f6827d00e6504a185c09102f6072c21686e1001630444f984790146029418588430daa2f6c95446d588d631145a3894a89ff13f42358d79106a1fa43f08aed09063f041b488e71ba6252a08cc1190b4912f61b486050b6505ee3a580a50f1605ec3a580a509fa21e20bdc17b0e96029427e846b085a12f439b85571ece1efc5768a4f0f92210c86844bd8122002c78d84bc82f7024437d822713a21d2c05284fd08d610b457e817b11fa237c47d88c7003a155c72884ff0e661ec44178b850d4e0d8c30b8e55120e17fc36a47338aae287c3c38a71089a1ccc269417b814a13f4235842d02f623342ab8b950ed21ec20bdc4fd08d61f9c41a882f0fc22bb450f88bf172611ac467905502f51cde2d3800b13bd1bee3728a14897b132425e88fb118e20cc47b44bd897a233446482e520b112f627e84bd0fce304c41a44bd9fea243a216c091001612f21b7c03300550c2e25780a484b3055401541218f7e3ba204ac78906dd024637d8f63012a09643a580a5085a07ec2a4850702421b3445f88590fba15cc74e830b0e1241c438e846b106a20e43f08d0f090a31747528090885b025428382590e9602942a4846b08f21e143dd8b5b055620bc5ee8a1f0f0e22fc26884d3085a1c1439b8d2313691eee2a481210f33473c3644785812a141c3a580a508d6089437d80950a0e1d2c0528549010207cc23585a70af61e143198bb10d911e162d3809508f2002c8b8838f1cda0d3c83e8cb302ea361430b87b484b3025423c8259012a152423586fb044e141c040876903e61ec441786ab054e1e1447d827d138d1e1604a850708f21ec423588b28ed3287c3c386cd0d921344269812b085a1dda37dc479012a1bec12c433786c60cda37dc121012a152423584c908f2002c3c2876928b628146ab86fa8ed302543b4878508d6141c3cc861713aa39523cccde90f1712bc41a47858a9211ac28387b10fc21e1c41a84d109a61a9c35580d5054e183c3688b5f01011da604a874b014a11ac283822484b33f2412c475f922230a4499472f9cbe24f232fca1f0f0e40a2112cfb910f108361128c430702445204ac65f12d218d432f847901461fd4105848b0016235404a86e3140a2854106409588f21fd4052848b127202545ee8b33006e240c1538843015a1f8448b8f5b26c5197e39789390e96029423c820b091611d448180950cbd1cbe23c874b014a082c245800b140a273483687b115d21cba3a5c4791f911cbe46a8c4d1ec6245a393c00b14091ac61728d968cbf0aac23c80a50fea416442c8bdd05ce0b943df8c5502f508367b689168353000400cc019035236c446e865f12da250410681a908ea242c397895a8cbf08340d484751216256c46e808d24121ac447a82691e9106a600c800b097a0834051896d0352256c052846b28a112be23587148317210c0c58846889b22fc3854379970a1ec450f8ae9117e05ee6978d80803308344ad8019089a02944b9894f02f623d4302837912ee4724596437982f608344ad844d014a11ac00c84af135905ee0bd80190cbe0de40138dcc8cbf0064106895b1b1e253c4b984af12ee47242fb90011f0912be44d817b841a482400c8973129e05ec47a8605095d05ee10680190016009c32f872702f6294a393c20d0032224a32fc019041a256c6c7865f1126259232fc8dd123e02b4106800b1b021efc5129241203e1d5c68c44af92e6203c557444d841a3f221bcc20d12b6028c052846b0032253c5b687e528c508361068379001612ec43d8ce0841b253c1bc891f041a25dc46e844d179223d2226c3790016280c67084b906b90de600c8973041a25dc46e800b06f225b43708fc32126253c47a801d25f62a3c1b193d9014a375c6024379841a25dc00c897306f212ec4a785f70a9a46aa1bcc56f003225cc1068977001647344a08f7f221e23d42fc844d0e9623748e689410ade002c88788f504de08344bb801912e617e47bf854d0ae615dc278844b095e253c97d801d15ee1c943cc80d306f23b62257c02511ea08344bb801912e6291c1ee444d8a9a1f943f68a1f15ee343c6d083950cbd) (ReplayFast.packedGroup 6 0xa6c052896303f60c141938683103e209c5278a891036288c46989271452112c2318945004e013c475801d143610a430b80bf257a052444180d088531a0c40f8a4f1a9a1aa4202842894531b9c32d4a23854e445435484610c2e46ca45ec0a51006258a40dc0a512c60a6c1938683103a234c0f488eb13424eea193c2270dce0a6c0528963142a07a447586070bfa180c4a2896112be118c54b85a7004a194c4e18685110653445659115103a22f476d8055064e206a50ac6e7014a258c32d8dc3128a181c013804f11d5283e9f79142841b0a141064a0b92ca28167fd892693ff219447549fd814a258c14d868514f61a8c4ae94e11345017e46980a512c60a6c47589fd128a181c02f49fd814a258c14d8685103e293c4fe90ab054e4454355837f09e22cea4fec27903da38c44fe840b138632224fec0a512c623ac14d916312bd090613c81ed1c9a0d0c788813500b238fc8c5824093f707b4108852b13ef11cc52e85d6801b18cc006429b924e27dc14d89fb049a02944b188d304e6098449b8915056e0bb43738b1a93f702944fd8962853702944b1829b13f723ac13a88d2853727dc052896311a609cc1308937122a07b449382b705da0a6c65492b893ef02944b1890113cb09b446949df814a258c4758fa711a5275605289630d0a2736052896304e6234a4d6c0a50d0a258a4bdc101056122ee7bd84a2900f20944e4889689f717d44af42378d0a207453891330055042e4ad8959174e24d203ec2370706310c2d384731be212ec8ba8ac10756188c565897b135a01f433388bb100e38e4085829f09f5042e087810b05d5201e2d38ac10c4611cc8ba8df1097626b411b8acb0706310c7b883ab20ae49541758545238202640fa880709f522ee2d38ac10c4601f433d8667135a2b2c43782370706310c2398df1097645d4598861705c627341758099073a4a8c45d838b07e2051492a48bb917647f24e6c4f10a4a38e473089891d8e1a9a4e3ca1f0d9901f64d685a7158208dc56584731be212ec1c18c430c4621bc8ba8f710c2e19d43f589c701be26d41cf839d29ae01f404c80d903ee452c17584f1022a2734171892f1cc234e434249cd8ace051a4d6c5a7158208dc565897b08e60e0c311886f0cc21fac4da89ad138e0e7404c82eb0a4a1a824e3c23707062cc42d38ac122e22fa43218dba935b1984336869f135a4a8c04c8055010a050415049b59be645824d6c9ff07e125ee08b8fff05d522ee45d84a31ffe3e0a45dced31fae0a8a378c5451c721a7c7814237846e169c5608acb10de188c2398df10976185c1c18e6d152e027425184f11ffe043c3788661260e24bc4bd88350d4e24c2378c2370b4e11cc6f884bb070639b454b8ac1159602742518fff043e0a4408792ef0c462cd433a80850d4202e4178881a846f169c1c1823703da39b211bc67b0b4e2b04565862308e60e0c37886751cda027497784a30d42043c40d823705f237cc8b644fb925e23e449888cb09f624a2378c5a70cf62e1c1c18f711662169c560818102ea11cc63d80250de20274777917700851bc663288548ce708fc45d45d788e6360a19fc8271a1e1de474e8776851329ec3bc833e80c307a41a28adf212a04dc6f940538bae018402989b480c326d4030891b0512238432689110bfe19cc97289168ce71df44da406180c20164144800b0002247c03d8091122626b42d38eff20dd01860008df3123e024448980530002247c04889130512002c03085a71dfe3964736887f23950a26464800b051219cc48b80e700022c94501891f11ee243c04882ab02ae244c65e84f109ee0294237890d0d3e01c46f981a51dfe39648a390a3087a07d41d14673851206a404887ad12250a264da82890efa245a144c00b140626d400582891cfe12ec47b80010ce6247a144c001004e271c4da891f0a161bc4144944100a51bc648d891f121e23dc27182ab0de231e24e3c00b1406000448f856f09162324487815712362a9c2b949b5922602442eb49ad9232000448f8091122616bc02949a792362194a0c49a38fbe20d46d285710d4e1aac20182b0931325e448f949311b925ee53d8685235e084471448b394ee348a449c1ef1541219e3118c9502e643a2425c24d221626cc419d3192885203e28085da9017143c2ed47f580260a820d5c26d1759013e22d84610dce4d5488a8adf026e058c02781aa8fdf268c5f647c3863e264233cc1e71c250cae33881750cf20caa3ddc54918e51e2e99384a28f130e0c25b84630f0a0f740b780248f0b12dc7a9848689f72e34136881f104e36b452790df1a1e18dc03587a487c30f8427d84d08ef3209c687881d143e42e23b3c27908c2116c7268dec8e97470c5bd464f8686193c1a347339c8e1b32051c6e703d2219c84a40638d9a1b241828e8b28b607cc17181fb01da33148ab84f109ee018c051846f0d3e485c7bd84a306aa26aa37dcd5711e119ce076867f05560244005910f0e6619bc3358673202a1bea399c0ed00161a5c887824d09160244076867f05561beca2d884310821d645278b5b09e23ac237dc0a311a2244c7208c368dab05bc75b406b8a1601aa33fc091126a03b427f800b10da093449e84bb075624e42a6867f221e444c47288cd07b224ec2fc86931086210442387591936293c6878e2726864d4c3d246938a9a)) (q (ReplayFast.packedGroup 6 0x24dc172825b0ade1c8424345b78c4e16dc49346278c4e02944b1800d126e0b9412d856f13aa1c8640f8513149e4acc38845b7814a258c0068937044e02fc4a285b712a1189e0528963001a24dc11380bf128a254449384870b6f0a9c15589010b6e257c30080fe8b6f07bc01e8041159605cc87d91f708162b92243c0a512c6096c67440bf92a212dc05f895f090e3d4c3c483418c4e3ada05fc0bf12a226344b280a512c60d044b085f5014a258c14d83b88683254405f800d126e02944b1807d12be0d044c68965053616dc6e28b6317fa2644153824f120103fe14d80a512c615bc07f86828b6f02fc4a8898d12ca0a6c052807d12be15bc4b188eb064e3d8407fc81f151a293c052896312be03fc43c853397fa136420285b68683003449b8915068220744d086f511a50d06052800d12c6325c49b41ab84b6521a05fc0a512c60a6c342800d126e151405f8a0b06821c844b0886b08c6029479381ab103e20745278a1f15e63684493891503e619ec45e8951096e3bd42998443201200141258245176a04fc4ef84730475277e77782928a6719ec4af80a512c614cc2f480ff1ea922f614d80a512c611a4703823690d70a6c052896313aa01f440e8951143e26c4579838f1a762452390c00d126e15146ad89d4884f11cc2134341853602944b189450d0a20944e4886b001a24dc50580a512c60a6c4a28685103e293c45e89011322151440e8a1f15e6245405f872113be23ac4bf83408e4315140068937014a258c505829b0d0a207450f8af3122a19ec45e8901103e293c4c886c91b422ba405f86370e121c84058838f22e203fa45ec545001a24dc052896305362514342881d143e2bcc48a8825139206ac45e912f11d6234c4efc0a512c6181c2a2800d126e282c14d8685103a287c57989150cf61b246d086cd104a2c1c3a4881f149e02fc2b7801d1d9a114c1c791710336257c1848bfc917b2514052896310d748cc4b045898caa162432b41ab85c615140d54533814a258c30185f511d60b444b041ab801a24dc53989d4817f003449b86330a8a1b244218a7b13a9028e5a086691a81003605180a512c61b9c00686170c86112c4b281ab09e214cc2d08efd017e2b2c5de895e8a671514051800d089625940d584f1053618cc0528963147602fc73a444b8c8619143738629157628e42998163069216840e78145088e00120d5c29b001a185c0528ced12c502fe00680a3014a258c0b18161159637cc225400d801a24040528963117a25145df88eb04d606ac27880bf064e254467a886b174915b675e8f52835702944b1800d120222f44a28bbf11d609ac4ef8683117a251437380a303563cdc7d681610ad906ae46980a512c6254440f8a93001a06ac48049df917a251423186e711a62efc47580a30c66003448080a512c617f44b08df302c216849358b8c917b1b9c05180a512c602fc30385fb11d625840f48df30cba2c4449340bf817e282a441c1e9157902fe37380a30c6602944b1800d12020a6c05f89611e9e058473a86830a8a207c40e8a4f143e249c58885a109e23534355861d055e30d205fc29b014a258c34194050147220c4f280bf014623ac0528963117a277c4b085fd14460882514c4630ca5288e45e89df12c2220c4f280bf014623ac052880712c5277e44189e50dce3d3c329865508c2079c021892701b7036c15048bd9106279405f80a311d628144b2829b014a258c56580f3117a0c9c4a8846913be2856899881d143e2ba469985db1e1a1c2a45ec0a512c628144b288830dce279405f8acb02c60d2432881e10c2e028c14d800d0d06353440f881d124e13c45128a4f143e2ba42d085451aae258450a807d117a234a50ac6271bde285414e86610bd216440ba91cb17b1285633381f320dd02fe502896512be02fc05289630c02180c4a287d911d527964f284612206249a4f2c2a713ca185c50a895f15960aec4934a158dce285447581e90cb528565028965014a258c301945293cb1b9c32949b5853626b2441c0a512c6003448089e5135a02944b182e3001a240440e89a1124e0bb448a888326f9215e1778856916b20744d0891509f7220c11740bf814a258c14d8683103e2a3445a400d8dce282c14d80a512c602fc48a876709f61a0c4da81e9001a196a4daca0b017e245402f88d3014a258c14d84fb0d062074574881f149e289445ec951053602944b18cf518ee4cc411b48b596e6257a27dc76704f21b9c052896309f623ac30385fd0c0625144b0895f0b4e19ec4e1848f136a206e17a8dec89f702944b181e9142a20544b0886509f502fe14d80a512c628dc05f444b92be17d44b04327814a258c30385fd0c0625144b0807d12bd02fe37380a512c602fc31986c90d9615141718927056e150447583270bfa112c4b086451e3237ca193c0a512c60a6c341881f149e0c9a2a0c1e9050a0d12225c2b70dce282c35180a512c623ac30385fd0c0625144b0895f08c637cc2d38ac1004a05844e194d10b421504214c05505410c9e05f80a512c6282c14d8683001a23ac19388d2801b0a140064327814a258c505829b0d0620944e48b070e92207c51280bf0c661b242a28da30dce07ec1828327128a118c21481610b42168c27884b70d56254489988b4885337cc0bc4327803a3c5c18292e1117902fe11386e71416) (ReplayFast.packedGroup 6 0x49696c82a081571df4041c1f30532020c00082630032024405585d911fd02ae14c80830002006467a809118be07cc13185790532003400080190a06020c04888e9044e002c3708fc31286234400e8269015637f401b8d191b0218dc09287bf0eee293c656899081570a6400680190a06140400580a7015608b47388cf2845b32b44c8882f143e29c41164579812223a42bc88d104de17648ab88fe8bb31b8469442638032024462f88e9001653842bc826311fe09f403d8dc717ba0a9c40c8f2f0072361c91d457981223d8c49a426384c6455a216c42d212d020e000828303e615e4041889b1fee16ac2bd40838032024400f89d112a60a64a70857912aa24d4006828303e6002c4ab8e410bb24d4c35582ad0bb61c844238d0f010615ca390cf5d0899176641a882f15da287c36682e3048a029c6c04579803202444e882991c82424c0f980190122007c49a8579053253845ee85d91b8d15e604882a70556260447f44bf812206a218bc14f05ce0c5a238c00b08e240541aa8bbb094510ce2da919e877b020449742b58816029205fc57116a6439c23b40a5894612fc1c285c3267501262ed8ca6801b0ad448080bf12ca012449b80a512c600344ae832d84ce2e9c342850d0a16207450f85db170213ea05fc00d1c7202fc1de8960817f0ad44808433103a287c493869d001a01242bc82e3065a07cc71c86c90c6602fc4af897f1d12325205fc2b5120210cc40f8fef014a258c006895d009224dc15a89010866207450f8e390d92249c2bc832d05c62e044138d0f103e2a4c546869d0d46254423990bf0b5602fc31b87a90fa21c844a2876f07ea00b438694e911d648fc5da476f88a215c45a985168e43099c30082031dee1c4a2bcc00d12ba0ad44808de1086702944b18049162e24da15ac0a512c6012449b88d304e62dfc0248937001a25744698157014a258c1398a1f17020ad44b28685103e209c53d8a4f1a1e2a6c38384331b4a3b5423b42b5943e0ad41718b00856b00344ae8049126e2e0446986cd0d9629e42bc82b512c915e60248937001a25740ab80a512c609cc3428cbf104e343c219cc5b0de64dea15ac049126e00344ae8157014a258c13981fb0d461a1441388291512343c37b831b062e10cc3a7876f0f520ad40168101020a15e487684508df3102c2e0929084b3053c12c44aba54a0db214dcc1b0d850956233881080bf16a43d94049801a2574052825512ca258c14d84ab12c21a1440f8a4f00be240471a806b005e1ebc35b87530bb6249c4138d0f103a2ba450f88250e920c140eb84fb0092154c71681270d9a24542bb812d08f61144475860703360ed425a44fb86e215443854371903e20745278a1f074a1b2212ac72109562584052896300be2404006895d04aa13ec13588eb030221ac4218a7b06e21be44ed8e4d12be43cc5c889448df3060463a82b31326029c37c437190d6210c57684ab12c2060433d82e306e231d40538df9132521ae2558961001a25743648ab10c660b8c63a8671156513ee43584fb12a121ae0528ff312c50956052896300be240448a82550d0a20744d08cb9001a249c34e8a5510d5224e17681f317c11c860068e38895702944b1805f1202249c25582e305da245412a883c895712ac4b28721124e0034435c6dd057a1a748b38ac70e051c86255896509f7249c34e8a54895700344ae83bd0aa626d440e8a1f1306017c480881f149e121e71a870b00d6176a1decd5b1369088615b81ef0446087c142817680bf00342438221077a02944b1800d03f60c144ae896505361a1440e8a1f095638e455889fd05c644bc02f44ab814a258c14d88b50d09088605289630442257c340881f151a12ac5b98964844313ec48a800d03f60c144ae854d044225944fe874300bd0886006895d0a9a13ec48a8221103a287c5748b550d92258431985a7113219ec2f48cf51335189e6f1839889f7088440e829b1342089c27d45b78a1618746a644ab801a121e49386dd0d3a1c0c52a8892877b02944b189610bea17f44ff895e86e30b8c12581f3124d02fe5db86c8801b282c14d800d014a258c05f89370d0a207c40e8a4f143e368445e43278c02306205fc0bf001a273449b41798b4e03fe23990be817f234c006893712a203fc4af8179122a02fc4758743120202944b189271ff62594155856f0d0a2e9c3cf881f08122a4c7138710817f003449b80a512c602fc4a2860711a61a2440f8827149e2a245028965064e0ab4355815102062c9a193c0a512c602fc4a286070d06207450f8825160e207c52780ff0ade0c9c35388d3003a0ef4346802f0f1a1ebc8538370877b181c201840714350c9e0528963017e25143038683103e293c2b783270d52136420084051436234a193c4090e2103fe0528963017e25142d7860101fe282a0bcca0b001a24dc17280a512c6096c05f894512a216dc49389ad103e209440e8a7b0a26293c5838a1f1342204c579890103de121c1de86a70c2e05e430085fb064e257c6c2896082f3003449b80a512c6254412d85b7124e26b4172882514f6204c48081ef090e0a9c4e480ff044e00340528d05013a010c4378178877b003449b82a712a202fc4a2856f014a258c26c840107ea1014021809d04460c9c1de84ab17d90c9e05289630c020c9c4af817111d5121e0528963001a))) (q (q (ReplayFast.packedGroup 6 0x1efc52787c9224a134c30e80f502c9020e0008019012201c449a8939002e24f400584bb10da18d4663903507b20c7a038c0710532003401c814d00a501c603880830072014c05c85f7072a49e205cc0b9000200643be848b00e216bc18f83050072014c00582e501fa342c73f82ab03b2240a05cc00100321df424580710b5e0c7c0418017060a00e402980b9181a43ac6608d3d097613c4006846f093a0dd44d540b981060e5403885f7007249e402940838efa005c01c8053173625a2038c1a90072014c17283050342210c65080b900e23aa401c83050efa350a038c08301720c7c00b800b00e239fc32640718072020c18f8017060a014c05c8027281e07bc005877d036a03f403883050072014c17281a11086326c00b80b90efa52040068a2b1936005c3be8367290103f65f889468173024401c805305ca03f2041c3050072014c1728083034101c634f846f00e219d405c85a9166d068604880170072376ca2d877d0915020e048803900a60b9404180fd85322ffc4a840839082293c35486a7054e13c44c88843193600e4029830501fa07bc04184b90342087c6bd81b5813a102c61541a18072014c126946a8107002c041869081fb13c400b8907120a3b84a2e88fc810707d401c805311ae1b843db407b90ae0a7200bc1a100f6005c30b808301fa002c01c807d1caa0df40d2c5a70ab5020e00b831f0351005e01c81a5034203f40058083001a01c400b822d0ad606d40758da6836b03f401c8083001a01c40d2800b03421a7c00b822d0ad6000400c807b0492495427881b50d4d08b634f805d10fe19c42d580eb190d005e07e80711be6068401c800b10f61b8c00b865b213635b200bc0fd00e211bc34f81a1007207840f38185002e435421e89ec8107000400c94d909920694000801900f613dc481803900a603f46cf89391aee38e404186ec83eb3bcc2eb407b95de01ec00c41c5a09a23320d0cb250016280c0d081a58f5a03f20d0c0fd0016068434f846f00e206948a385a70fd612a40fa81f6836b20d4650803909c629bc02941a1801a00e4029800100320d7c0d087c711a906862718d4b034103f625f803900a603f449a8299029a003207ec299001a00e402980fd1b6239044cb86ec81fb11d44a18039053233d400f88e90e6e25543028be501fa06a20a6c2e5035202444cb8d18815724d42798938810712e4056858a807300e434f81f3036a0a9401c8001003207cc34f8083001611bc33a823b047e0534140827d036a3dec1dd848b063e02ac0718013049603ac2d5835508e227cc0c384a109e2098c0e281cd0d1e33e20dac14d04fa00e40008019047e07cc34f808300e20b8c17b8005036a038c76983bb091608b423880ea836b000400c8f0109e2146424581b4847f00e40f9869f0106002c2378675047e16a40758dca847f00e4000801901060c940f9869f001611bc33a85a70156053413e85a901d601c417182f7047246740028085105e3c0424d809909e22b2c35585cd054e0caa11dc14d04fa020c25d803908de1a7c2f6803d2162444c0f9807101d60a9417b8239002e0214780849b09190536041803903e61a7c005846f0cea1bfc055814d0b4e16a47338697247608ec24a89aa847700e40f9869f0106002c23786750b5203ac05580010946148429290d5261a0fe456585cd25b20caa0a6c0390002006424581f30d3e020c005846f0cea01c40a685ab01d6339c17182f7002e3c04116c4f1036b3b1c43c414d815600e40f9869f0106002c237867500e2399c6c385ac815700e40008019010601c434f81f30016444414182fd01560b8c1768697004e12e414a814d222e4674417822d09e243540f281b51a8a05bc11f8948845b02ac17180832222002c14180390d2e12e40f9869f00e20bf4013814d222e46743ed87e508de19d4176800100320a5421084c908f23c0407585a9063e08b411f85b5047630e211fc87112dd08ee2da85bb0bee0edc4b48bcb127908b6194894913d62c3a0a6c23f002606c498240ab80160a0c01c81f30d3e4d84122406382360b8201cc1a91ec600e4055814d010607cc18f800d0016018c42188411936293c6f48cc507b615e413e886c80c70d7c18f800d0d921b3466282e309ee1a9c0318835014e1da2031c35f063e089c0058a63048a0a0c2bc882f1072287c68786c90bb2331201cc0ab029a003404180630072251c4b4835f0db2355a031c801097616f201cc00d0a9213dc055814d010600e43a1822d09fe2d6c155882f197a287c8ce830d00c500e600685490016020c0a681f3047609f401c80a714b6087c1608c2b0cd215ec36682e318a515ee4218aed211d08ee0a6800d0a9213dc57e822d09fe336c031422d920e1e64503899e829b02ac351800d010607cc005872100fa169c239857b1ec6226c4d78e6d06fa053430b8acb01320154116823b010a13dc053867305420a9c35687b3906a1da65768d80845b240c49c822d0c6639641c78e1f1c1a2642116c93912060aac46a807d128e0d7c2368bdd1ca21404281822c8e433d8c00680ab063e226c2bc88391a1e20bc50f88350eb2020c6b98afd044e0d7c36485d9120624e446a863722ae389c407844c8bb32bf427b85d908da1da22ecc4f70bb2317446345d989ee455a2bccde90d52240c155893884c7240c4b38fbb1271) (ReplayFast.packedGroup 6 0x21043e4846d09a1053e09483bd04fa152413185af06be186c30b831b0342355c42388491a1e1bdc5eb869d04c613c427c86c30bc61adc2ed82a703b21d4c38582e7029e0c5c18c828f03a90c6e2d7835f077a09f42a482630c36185c18d8aa917ad0c6e34e854904c613c427c86c30bc6176c153870b023e0b9c0a78df30da20a5461141298b5e0d7c1de869d04fa1524131861b0c2e18cc31b80010c1e04a418d835b09aa13c427c86cd0d86178c2ed8849054e0a5438586f7062d0d6e3e48841212d0c6e307863704fa152413182e7176e11dc27c84d50f921f745eb4129800218dc31985af06be0ef434e861b01aa04a41718ce7065504a606a869d04fa15240fa86170d9a210c42388490e521d6468786f70252178c1fc8bb28253152413181d9052a003c61286b70bb6055c41087530e160c6c153812903aa1b0c29f84f11a010a560ec824d052a0a3c1ad82808dff0b0c1de46d98db223721a0c78906821e12350c27f03d24ac452f834a87971a140ec42d583f613fa123c1ed0cf6091c12190f3047205042d385ab207a00147e5821f05ee0f2c16a8629237d0b5613d80530796416c021863105aa093a317c69b168108f60418c4e81eb143407a41238a9a048a052c473014908e611c823c8acf1a7431744c989921a8229dc4c90a750026264800881df132407743f189920fc21f9c4c907e513b62648566801b13b400644e589ca0032274c4e900191ba6667800c81d703ac00640e181c200321f6c3ed00191486290800c8a4b149400645298a52003206ec0dd0019038e071800c81d303a400645238a4600321f5c3eb0019149e293800c8acb159400645638ac6003228fc51f0019147628e800c8a37146c00645198a3200321f4c3e900191b9675c800c88df11bc006469b8d36003234fc69f001903b628580ec8dc715ec92c4061850a01822c1c25f16b110e621c85828dc3099472546d99f5208d235dcfa104691ae60788ff68d6747d40fa46ada48608d234cd20f046919ce25b8a80814b1cd405243ff87fe34da1f0c46b07c108f611e86728d2f09d4593469581e2408a348c6071435019656480648d1f0b0c35c46658d0208d2179c2f3193d001e33280068cff07cc79a467d84f238fa326c63b199118e62d388768c3f3ffc74d40158dbe00522f6c67b1891176631d8b1e8b7b09ec4d945ad850a45ba2c5c4f3137115ee9d2827c8ab71f5c0d044ffa7020ef20aec15d046913be1a7907c89cf31f413144e3a3620a02270cdf306b5130e273800c84cf130c133826d1199131e9ba88fc898b13bc00643218bf633c41ca881d15d2266405886390641130e47d8273118d0d6e0c0867b05a245b4559835b0ce23fda25fc15704e615dc83b831c897746bca0c8685134e098446c400180023aea25cc00113bd12c6000898889530004971448b80023412085c001021511d600084e088e300048c9445d8002205a224c0011c6d10f6000924687ef000454e43d98002377a1ddc0011b210da600093ec86cf0004854435f8002449a1aac00126810cae00092aa864b000496742fd80022f3214cc0011bb90a56000897c852700044e74291800243ea028c00100a10a3e0008f1485170004148428380020a4a140c00111e509f6000896a84c7000449f42518002130a124c001051d08fe000891c847700043744235800225e2117c001129908b600084c68413000426241f98002263a0fac00112b107660008908836b000446d41a9800219f20d0c00112e905ee000897082cb11a428386ab197a20d44178157029e2bb450f8a7109622bcc697414d921613dc48141098d0a301c133890481eb0ab40aa8cbc81db187c8928f0b0fba0fdc2b840df88e63bbc2eb8bef0941032e5c88910817305ec2f440918c020da469a40838002442c48e947f127d020622e83d680e325b47bf8e7680a7060433d80df0b4e2e1a01cc2cd00331cd47f0401790b61b12000c0010101002e822893a800303b403880b90002006424580830122032c01c8053002e002c07a88f111d221ec47388c51aca2bb407e40f581da000400c8083002e00e402980f511b202b435980fd90861c3c5e040f5810600e402982510002006404880f5053233d435d40f581da01c4005887b01ea296446740f580e2002c43d803900a6020c12880ed002e02b45e4822f1942210c1948bc081db01c400080190122032c05c803900a6005c005896912a623b443d894717922352038c08300e2005c33f81a8819706a40418071002e002c501867e8173020c00b800b035203b404886e50172007c14586948173002c00b81a9010603b411a81a90122005c04180ed0072014c14c8cf512ae1a6438040838196020c0d4809100e202e449a8e1711f5032e03880b9119a020c0d48091126a12e447d8017127a00e402988e501960034236855702123ec449985f9041224ea065c0830352024403880b9126a12e447d81ef00161a7c237851927b20c9433a83550dc21d9422440b9810606a4048800b017208d447f40b98352024400b803900a6002c6e78299003e33d44ab8fbd0e01020e00080190122005c01c800b0106280c393890711fe21ec5734083800200642458071002e00e4029893d11f6020c0fc89331aae23344218aed1ac9020e038893911f6005c49e80010032122c0068dbf08da020c49988690196)) (q (ReplayFast.packedGroup 6 0x2b4182856f03263d3c08f80dd02b637f2325c6e71a6219742cb834910ae0ef223ac72500ee1bcc30b87650c9608bc0c9838506fa171c337847503ce3d4c7c5804288eb1b9c32a90f1039e0d240e191b6839b1b9c0f49095004e43c40e681ae83270e1437385c1032607a484a901321e2073c70441938b8206841c2837d0dce0a042ff8bc30ff61d340c9865521e2073c1a4834502c63b5c124419383a6079c0c98043049a228423a464b870a0df437385a71e9e0584325852f1ea6404c76b81e704920d32325cf4f02c20164373859f0b4a3a3c32581e9223e419a3b2c725070a1cae88183bc8e4b1c9403b46f380ee1bcc392c35f0e3b3fec1de46f3868201da16bc6c305ae128a370c2bd077918862688ee30ae510a66598657033a05d2094c2e30f360ef203bc3bd0c42076403b81f504fa185c234812909e2141c2f18234825304a40bd84290b4e185c2e2836300ee4f8c0fa463d8d3a0b0c2f1930709ba043c29d4621825201dc0fa827d08e211a43cc8b6d0f621f6ca128621170a18f473485711d5e13041d68b828c43141c310468f8dca139231ec27d1cd22ac22b3c5a70c7a05fc0ef853d0cae13bc2e244d58d3e19748788655039e0a8414e80e30ce22d1480944358d3e10d407180eb0b520d442e290130832139221ac4e9098a14a4293835107de413c021843503ca506a119c233034110de1aa82a48853068403b83c183ea08ce238929c820f08fc140825d036901de1de8107046a01dc094817b04fa185c11983c087fb10a48094233855207dc437910300fa169c1fe823f065e3624239901303b2015404c80fd0542021465082e304650cbe03e886f05520ff4881843705e20bbc6f9818513da447c6ce832f0ca510de15481f70b4e17146c2807d086e472c15481f70b4e3f6c3308e89053e015476b443780ba18ec0c28e030bd50ff688185a705da19ec15080e500aa37cc689804322e210dc65943c1820e08d403b812902f609f430b81a100020f04237847116aa210c65083fd1b121e140da8281277607bc3b2823e87fb2d544208a4f1086326c30e81d91c6a35243e983fd0c1a2f0a1fecb55108e343c4218c9b16322a141cb87a503690f060d0827d1baa3bac42042a98b52340a083c077025205ec1de86dd0acd02262d38f7280ef06d41e08235025205ec03b854b03b101de03b826304fa055c1e08235025205ec1de869d0d1e0aa441082e3065613540f9884907fa188404488ab020d0ff634e83f51f310aa61e08235077a04a4131827d02ae185c154857507fa11b4291468f82520f04131827d02ae1e043c187591a1e1a3c37982a889ab09f4171832b01fe06846ea84d48d1f09940ff407784c604a41e0868f03b2102411a817b0c2e0aa4310826303b20994278827d02ae03cc27c846f0d361b0c1de9101070a21bc25181a11da62eec03b92f727091a3e11a817b0a971a3c1de43c184c604a40bd847904fa185c351861d04761c9427886a509ee14342378477036a055c2a581d90f5a20640d0938506561d0c140871d045e0e0c1e08ac08a97098c13e846f04ca1cac04384a3070608bc0ff81570eba2a4c687877f0a961b84383472b84c6099413e8b9f040208fc3aa8a93143e1dfc41083bd05c61a7c1ad4725836a1a8c11d861d04c604a40bd847904fa185c0ab881703f61eb40d08819101e0a9c15683bd005e1ebc392871d0fd60a02392c22f1ffa2b043ed86690b524c1c50f8dd501d51c7630e868d0e3a00742ff8fcd0e561c944e48a1f1c312066131808304de1d0c14047ad80fa3b243d6480f84c609f435588391a1e203a40bc26302ae07641928265197a081c2a98551011200aa407c1570a9a15ca404c01d1ff91eb66c2886f0f5915d615382ab20a208d2201c46f217d0aa6154862087fb185c1fa840308120ff430e82350d3a440436185230a9215d477184d0900332046b547eb82e22b9437c85cc848714a412147d78d1e0b0ca3440ff8b4e1a7407f47c796aa1ede5038b748f5b05cc2324799880610242038ad30ee51e2650f8a710dad188601788090c41114622885708f0b1484292804302e647ba3bec549134512462398743004a09e42d4840b2156124419d822d07ae11141d4476988be3e723b2c2791c6232241c28737894612742058ac10459186e1ef84e48c2719a40c8817304f2505426d42438a4e010a094c129048609f4279846b0a921c543e6861309a1090e2d7812906be186c13e861708e211a438a87df1086090c1318da11d4a177c36442438dba1c9a0c1c1f30fd60bdc0c1828304850a5613181d90d9629e439b863304b211dc14a93288e6f2e045db86ca8e531b7499547278d361afc35e852714711c8613481b48e1f1b744fc41298b5e0d7c0fa81290e03295434e83bc825316bc1af81f50c2e04a40a783bc8da31394915800c8a7f37ec616927f09d1053e34d85230d860a9c2f19101029e06d2147c0eb00190a360d08001051a2d520a7c263029e0b8c19584d5051e210a26ac46f0d360d6e0f9827d16aa0c6c0d0428f83e6148c237869b19360a3c18dd0bf063316ac18bc0eb05490a3e0d08001284208bc0eac37f1175053e0ec8e6304f904a609485af06be0ef434e827d0a92098c30d8617029e1b24421875903aa13c427c86c30bc61bac15381d90e3e07fc1028265012507561f185490d92) (q (ReplayFast.packedGroup 6 0x197432981e90c66501c1404419834201dc373861708c628a432e81e10c7e06d43198617177e118c11a84f1088a405c20c836301e6147c5c286770aae1ec43988ae90f0e15647e24189977e009ca4790f08237062403b8617019e116c244861700ee033c08d83330342000420cc45b0dce34c432981e903ce111414080430a3610642ab901725ea08ba199c07708b61b9c30b863b0ca5033e19981f5019e0ef223ac1611be5033e03b91030a56033a199c189006a01dc30b833303b20b343b3911506be11d4244c6e70b420ce432e44758dce106472a8abd0ca6078431f4333854e01dc1de9103057a0d7c0c38281036a033c046826909e22b520c4c077006a185c0c4835f0dc21b9c3628b7b0b0215f43a581e7088e0bce72683488393213c33486e708c6270c32e88911c49062601a861700ee1b9c1798189039200140f0865d0afa0c4606783bc85e7116c46041c983421b9c2b282cf212a28a4140822f038717fc5c541898dce169c7a7867b1a0e05840a18a4303123a4c2e3418983020aca0a4c6e708b6110477e91e0819f01dc01a861703e60bb4394835f046a15540a4869f053a1a7c06781d905da07cc88181870502062415280130dce09141998abc831306d413486630cf6270c0d0822f0bfe00744ec8b18830f1b9c44141498c2e1ca401a835f00ee1b9c0a49103030e198c33d89c3034208bc5c585ff08e9061e0f986e7030e41040f482f321e1061e88186e7030e078455e4187a206118437381890b42058419c81868313440c17681f30dce2af41998a6d0312050c7a74149806a0bb40f9829d00ee00d430b866102920bb4373834902c2058c0c3865500ba07cc45b824b054203bc91f41878dce34c400241498cc201dc01a86170e520d7c06782ed03e607a40f381e102ea361415081871f55033e17681f30dce09e415b885d068e087c0b092bf05421a7c0778074806b01dc30b823f019e0ef401a869f0386122442782350aaa0c4415b81490333146c28f855c829306d4373869f0f063d3c0a48463145219740e480050ac6110434741499b120a040d086e7045e17fc2ea87f90ff62a243a6819903a62af40a44199803a09740cc4149845e362414081ef0f0206d40a48163003a097402180d302e6477a2aec04303ce1b9c698865d10ae4b2a188c23f03b2033c0fa855d036a11a418847838dce15940b083d88cf3116c2b185a08abb00d411f855d05d20b8c0ec81c300ee0ef434f8489109e08d40678617054e0abc33b870708421b9c33c80050eca0584395c249068d19e60f083450492159c26a455d80ee0ef40e18489006a1a7c42782350aba08fc2aa8cb08abb0764129823e8913070c01a83bd00ee185c1af851d0e51070e11f81c3077a01dc2448ffb046912260ec840d8d62098a0e1c035077a01dc206851b0a3e41d40e18042881b033c0fa84690aba185c03b83bd006a12241af832b20ea103472a8d2503411036206837b01d61a7c372800c8abb185c03b83bd006a12241af81ef0d3e070c15180e301d6010c1f5846106f6107a16ec0e3226e03aa0e1c61700ee0ef401a848906be07bc34f82dd02e6070a244c51d0bc500d61de8035046a3fec03b42dd83b631aa083d2bd000900d606781f508d6204403b80350912033c0fa872b0cee185c0838f4f023e1efc2ae822f08d60b722aec48900ee033c1de81f5063e1cac30b81070dce118c32e81e71e9e1574178910301b7036c0214107847e11ac0d088110fe62a1408381b50aae21ca01ac4890aaa01dc3958281019e07d427e831f08d60ef411f861701e619e43c18043006a11840d086e7050211ac32e865303c20b3c0028447088a278c80b8785a80e08ba01ac4610dce0a040fa814902c206d4012825d011600d41c08a290cba02040f0844500091e0e37381f508d601040f38781029206d412e808b1ac200d60da81f5006a08ba3c0c6e726d243c233cc0f300ee122437383bd0c2e3d3c0b087810cf2010a3c0c48900ee0c7c30b872b077a15767a782f102c201642d386e71caa270c0c2837b13c607dc09f8e5b0cc20a922aac0770dce185c31980011e9e1954329811f03ce11845db804301e619da244c72b019e07d427e831f08d6185c131832b110a1e04000860f1caa0d8c2ae86771c0e0ab441a85550fc203ec244455d976e19242ae90048f030cac235875c8ecb1b9c0f48161157a384a3aece470d951cae18f80cf03ea11ac1de823f0aae1cac3ae81d91b120cac61d475d89fa3fd40da472b819e07d427e846b0c1e3a62379c0dd0985094e12981b486af0d5c76f40cf8c2e1c94067872b0de621bc15481f11dde122c83a83bc8de71cac30b8725019e1bcc1de81a104c608bc3f58281110a17fc0d0823f065600044e5472b80ee033c38e8235092b098c24a81d88c970d8c72a44958d6208fa0c9cbab03b1033e30b872503263954379822f047e01dc0da864b0e561254067472b83420e5463440cf88ce11b428c84a3010e033c5fd81d8819f02b4373822f04a6080c3aa875d13422a244dd80cf19fe0b8c00e814914ae0a02325c72b092b06d4373886f03422f2423ac8830501064e39286f300ee185c1c289b7046a187423a872b047e06d411781931b0a06845e481cd0501064e0da849509320e1411f864b03d2079c140804304ba00740798163023a176c39f80f3047e) (ReplayFast.packedGroup 6 0x3eac14f45d38b96422411145c786ea347a28bc5170dd61f522cac69b0d7a1b040e084e509d2275c9d7457f806a08bc0bd81f506d215fc25e4581846a28444b641198086087c10481188afb13f468e4555a6ee2b2a181c6dd064647f418186c50c2244f2277c0eb054512e67d7800489131514272443781c200362748dfb00190e5e23782a902750e46364928b0ae10e1e27e867886bf0e4425a425386be34e412981d886bf34e411f43518ac6139219ec2b905763bc2144c81d143e152427b8288862313c4272426b81c60032109c51908de359a0f5c1fb04d6138a078ca4f05aa1a9c48540dd8dca31ea060c5a7130a472c2e240778d3a42fc1a98b39070e178c610405d8bc60ef201ac61700ee00d406e872500ba03040fa81a1068208bc2a28d5710862bb415483bd01e23c742b1869f01d610da060c46901ba01742a2805f9cbe068202ec0dd0c2e01dc01a80cf00ba0304392871d046a18740d082630002084c14083bd03e6017c18881f480bf0ef41a0822f072a17fc02f81ea86672c641174311846a18740d08311072e3a443074311834208d430e8a851392326c422821b0c1d084e11a861704260d040fa83bd0e820c9409e869f09ca0d4409d4213877a08d4109832506220aa41a881f5027a1a7c2724311845e165409d421395ca1d0ca0b85a903ea0a9c09e813a83d747c445782e3038f1a7c14e413d89fa3caa09dc69f01d613a202fc3bd0ba6272464d884504362ccc307869f09ca13a40fa810d01d60fac8bf805e824b2ccc64e8b188183185c03b80cf00ba037409282350cd60004233826308e61b940fa84fd0afa0ef479585571666076415380c0824b19ac43e40e5838e073c2c440dd819e0ccc1af82350b4e0374a38832501ca119c23986e503ea13f42aa40e58c2e01dc01a80cf06660d7c24485a709de084c02d83110c2e01dc01a80cf00ba0ccc1af84890b4e13bc06e803d28e205bc131823500b6395461680e5027a0ef2072c05b0b4e19ec15480f1016619d409280e5010a130c25c84c906aa0912072c6e901ca1322092c565027e341c09284c881bb122430b8077006a033c199835f0b4e13bc109805d01ba21bc021815f03d5037606e81f50c2e01dc01a80cf06660d7c2d3848909de016c19e823481bb185c03b8035019e0ccc1af85a7091213bc02d8263046a084c08d8e55185a017409d898502ea31ec09e84c90aca130c06e91370dd104f60fa805b0d3e13f42c0413b80b630b433d85e5069e03c433a813d05f204ec150413d8992159426180dd167e04f412541eb8552227208dc5a709de016402d8ab303d6195c231811a89df37cc55985ed000a116c882865689130ccc1af86171b0904ee09d824a84270ccc1af86170426361216cc5a70cf62acc8b88b4b09de195a109c33306be00d40678617037a084c20c8e548427185c03b8035019e0ccc1af805d042606f417981f5046a016c16c8c7b067b1b9427e848885b3016c16c82e103e60d5444442139caa06f420c805b185a084c1bd834f00862614086817520ea13242b284c2842706f472a84190cd60bcc2d3821313863f5c34a80428427016c336867b070e02cc8df833d06aa084c12244198b4e19ec6f98ab322e217b403691cb07424472179c5a70cf60d0443782a908e636140de8fd70086396c6bf8695030207ac0028df308b6195a02ec07700ba147429681f509e200d42ab846b0831017603b82f308b6033c01a861706be171c02e863b0b4e25fc32b8cb303d5171e03b81a1000218fc33185c70a31198e06782f3034208d430e842104c607d430784af019e098c1798421046a18740d081f50c1e1f842788001077a0d7c03b851b0ab2198c11a826303b20c944fa82e70e0e3b7433b463f834208d430e80cf06be01dc179842109e2098c1a081f5077a183c3f0863f0a36156433181d9172a06d2331c4f102e60afc2e4833723ed18fe25781f48c1f20d442188008b8f08bc2cac46d1666155c3db448983ea033c13180350b0208d2179c2f309120ccc11a81f509e2033c1318035044e01dc2c0851b0ab216545ad81d9213a0ef40b983550d3e47dc9f782a48b2b00d40678263046a16042ca855f0ac220d43f083bd0d3e1c1c33f867720ea3b740ec4595877a07cc1aa869f054a03a400281db0cfe0a9c1dd863325ba00022c0c4690aae0ef41aa8555055a19dc32491eb108115562ab8f2b0aaa1aaa2bec55705562d6c7958555a2aa20ba244c2f303ea11a4278803500ee0d7c28e855708331c543e684d309a203543078c3b05c60ef40f9869d05490cce38e8076862319fc1de42f389e2033c01a80770c2e14642968f5306be0d04179822f046a098c2ab86c9108621045768a4f1e3a2d6c0d081d902e63612179c6330002046e33d8e55239645c2067c33300ee046c0fa83111ea6079c01a8617019e0bca199c077023607d41888f5303ce1b9c30b8d3082370c4408d80770dce00d4199851d16f611ac0f381b50aba0d141268279204e0762179c6e70cba34c42ca82f2866713c408d80770dce00d430b841906663d3c726816106920d1c0f382790ab206d40ec8557172a1ec41de878723a23d0220cc11b00ee00d430b8419045e06842aa84888abb0bb41de45598a36147c02145558dce118422d85951c9a4ae41a4828103ce17fc0218b8b0a3d12260d084690dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c0b582c522020dfc378400b88e6002a1edc9670c02251a15acea311f501d62b98ed50a2d002e005807500120ef40a7c26714d1002e08680750a4608b4005407580ea14d429b852309e21a74086800907b6098c117817b04fa11c4236828d20ca08fc85f8e7d056a06d40a7815705c644621edc0750a462ecc16284f10d3a0434004843704ce28dc84b82e316661b1c342881d15d2207c3e4822d094211b462a813106c6134c38580d514ee0a7c69181f307b510de03a85230012099c51b909705c614d429b814e864f24e45798916829f3b4c5dd94e880eb0024086832704c608bc0ec817b04fa11c4146814f08da419411f83f30d3a42fc2d581f3013201d40da8abb0aea4bdc731414f864e04340bd869d022e2aec0a74327821a0c9c1f9c22d093d0c9e043810d0012099c342881d143e0c9c84b82e30d3a08b4769849d06c6339c1edc2670d0a209c544881d143e425c59986c71a1e268411e819f1a5619243af8e730c6e26fc23b84f917ad0c9e086869d022e2aec19384a3001a43fc07543278d3a0434004822d1da60bce006849c822f038c00682fc821b3fec0868009022e0c9c3119189141a0bcc34d871d04ce0f1e342881d143e0e262ab92ae822f1b6c29684b7022d0c9e2398ffb077a0e241b18ffb064d0e260048ffb0a5a128c04382670d0a207c54993a2862b169c85f42fb88de3c1c27242d3881e425a08bc4631eee169408881131e72127a086c52d0db63fec1de92370012094c342881d143e1b342a2909708de165204fc46f022e043404dc00d0945017623784e9001a453a004c0090586248404f809b0012363416182a700ba198c342881d104e20a43138d0f0dee232c50f8b330c661b1c4948629097d027e0048d8d013e0dfc29a82c30d3611bc37084a2838b09eca5f409f813600243948d8c8137026c0048d8d05a60b0c02e86630db618bc31484610d0a207450f909715d2287c1718d811c3e155c59980a7071e4abc319912d013e4a820cfc90f12721a1462881c481370024161923700ba198c04d8685103a287c5588928801711bc005849e8137002416192371b1a0a9c02e86630db62d04314846109ce46bc40e8829143e1bdc18a81d32192196200cd04d11950026004852300ba198c53440098012026c00c86ff00ba198c17d83890cd219ac33686610d3a215424f84a304460f1c0cf92bb07b6029451092fe87b717a43198a08833f0a2c342819f103a17bc50f86208713002404d86ff0d862cf41c481ed04462fac10f438988e6127c2518375078e07c4111821f0516067c29e81a9184d0bee004809b0d3611bc0b584a306ea10da052c0a5125105ae55d86c28137002402e8663013605ac2918bb30936125c9d680250d0a20745748fd91c3d05ae04e816b05f6026c004805d0cc62aec36194e30d361a1440e8a1f07120f2692e92ae871319ac33485d9049e00941c485c71ddd0e261f994c107e1026e02e91af103a287c1c48523013648dc84b409b81360e2640e8a1f013a0bec91b8abb0d86425c34d42fb9576178a0b5c009003314b43a6400b8d3611bc368853f0939002600c8bb30e6a148c29684f100ba198c00493ad15b21a244138d0f02d60d8c9688b0325a23064005416b803214b4239816b056b08b4250416b803214b439a8bb300124eb4239852309e2198c02e8ad90d1220745748825139205ac1ed854b0a8e11b443183c882d7021c331805d15b21a244138a891a1e07b433d820f0cea1a740b5854711c615cc2368863001505ae4a382b51271002600c852d0a6e05ac39a85351766148c02e866309da1dec374849b071202dc1a7878105f600240a38df3087a199c445443d887a088a3c0c1ef23ee10f60b6843c8dd3198c02e80190a5a148c11684730942026c374477b8d0a209440e89c915d20f6c2a3846d1ecd0f6e66283da8dd348dc8404627903a287c84b454b929221a44b740a58a924aba00cc0a50d3a017400c866b045a127c17e836318060c9e495832712450ad649488e31196055c34b40a58d8602942a5801980320ad21a8c3ed06a10ad615a869d246e1a6c02e866321010ad65a082b4814b3f9405242b580ba198c15a869d0c4e1a6a15ac2b50d86152e55d809d045a152a313c929246e20c2310d237148a3314a7a42b5856a188c334866d0916027476b405d80ba14b413e82630dd22ecc16981b502ae4eb4140873502f6148c27880350a921dec1d5846d1ca215cc31087df0fb60f8c5768a1f1c3e3754313477b84fa08bc30285731a9e1f7a3a6c4b7084d1d2e4fb804280bb1c7402e401996821b6c0f6918900322aec04e822325761dea37fc623056a19a4560405d8dfe01722a5c449093e0d4c65d405d8a961ba40f6805d0c562aec04e8223109a087a374c71d04c608fc13e882d03690ad6311873508e64cec05282b50d8600fc02082191801198e3a5866310661ba401f80831576303a3a5c6630e63232c13989208e5314d4392c22d13ed1ba6331808303da09346c6821f043a0274021816d1065198e131808303da09340da826f0502198c3748d8d0086027410f46e9807e1bfc0da8abb0106098c13782810cc62ecc82883bc8dc31b44347c3eb1ddd198e16993ac8c7f11c4665825b01cd032e12d80cb12311876131893b172224ca1afc55f06bd18460009421034104c609890d68bcb) (ReplayFast.packedGroup 6 0x207c40e8a1f15e622c203ac3db04e200244aa81ab122601d45c890ef0d0a250c47480b1849a0ad41334075801225540d589130d46207c40e8827151a2a4c50f8ae91a1e1b246d08ab1124a18dc5db870505c61ea43e887230f3602c41338074816307cc33d869b0d461804301876f11d20fd40c091010bc901d647f8bb70c6e18cc48985cf017e01d4058838f05a223a43868c19005a0eb43c8407582ae223c03a848f820a388a1edc0a304e2123c0fcc0a312ce00241058b6f21de07e434088ed049a099c15a83da891f245c193825b108629ec0fc443d979e24621c4c2731a11096602582590ea60eca138c54d04e10ad60c0824684e3028c4b38009041609c4429896884e3028c138892885271a6c88489d3048509c6051800912a6071405180090416259c1618b6f127243bc34288ed049e18fa100cf41116611320dec69d05861afa08dc78908ed028e051871c82134e0c10040a38db6042431182710146046c7fd8389037909c634d851d0d7906f67fd82b4809b09c4026411b8db6188c2d38e5510561a6c0048ffb05263254133892508d60d8c342881f103a289450f848309e21b140de811b022718cc5994109821210f40898009124a0e262358e470711042621e811300121a745a08109127624f413385f5095e24d2084c009022610f434e8b41091e11ac5b78108895f11ac4c34497a3362cca247c95512ae371c2fa82670aae39d2233c95512ae1fdc4a1443d9ff624847fd862f022610f4084c6850212156a21ec6db0a3a207450f92af0a8a1b942ca4437920e473c57188fc8227044c7fd82b5038b099c7f9411381463fec4908ffb1256044c0048ffb16820714492846b11c609c443141139ff6044c15a862f1c7a3fca089c1810a3a1a6c36d86bd0226118c3218651156614f4194c5ab155900de33d8ab3030218cc12580a7006d028e05183bd014608fc00481f504c61a745a0825313dd09563198a290651032e69f89048147032c12a825301463d2a1c6ce8b29e90a4e05188668197032c7fd923717fe147434d86db00121b04153829282271b6c34d851d0d821af455d81130cf216842b2838c853703a42b284e88197032c7fd9237086e18bc004829b0d96210c53d84af0d650a6e7fd862f233624b42fa829a886f020c5a086690cc2118c36d848f086e10f489a4437968219a433084630db619b421b843d8c6628fa21bcdab0bd6194c32d8629033a414a065c0cb04a60956342881d143e3fec6c585450aae147440f86db04aa1652216c9350853243c9fe88fa81972d043178ffb0cd219842739237019624b4929829a819710a431986cb108629ec0658684885317a41c7842c8637225c4714053849a014c419406d8cf617b42f4806d073a13aa16bc2c3282d0436086841e856b0024492429b8aae46420eac46b174905562b28004815f15840578a2c82771a6c3728c4a821b0fac00541018d3a03fe37283148113038c983400f8dca42fa005c6e50275002600783bd001e002c044807d03420e0c086827d00120764131869d0c4653ac33781b504ca055c2388b551086211c3ac8d0f17721e2a044c00f077a003c117810d0016188c04481a100021a7401a827d08e22d543e3884108ce11b440285230c2a0f7c154828e801f003c490810d001e24e400488fb011224f44668b771719003e005810d0c46003c07f838315823adc334866f05ae13c4a54892918e6232a07fc00901fe003c1339276801f040400586230012099c34e8155001e0e0c5608eb70cde19c4342881f103a2a4c50f878b0f7a4264744400f8012099c07f815503aa1a1440e8a1f1baa1a144138d0f103a287c2a3894b17022ccc31b8e73001e39ea0eac0ff00120434133857b0d0620944e48169998a1b8a0aac69d0202002c311800904ce148c237905122020e1414d4101801223e40868009120603fc13381010a92473c5184101821a002c004862301fe241c48182670a4611bc82891cf054e040447e8ac10ce20ad40b482e3270904062fd8689104a2724a1140ff80120434005807d0c4621bc64a80890202169c13389290a921a1440e8a1f0d92362c319867b192617a472984288113002c31182a9192a21bc03e80090d3a03fc88081f70d862ecc04481b71d1201946ce882307150406311886f0b4e1a6c29186c3013e493a007c15509f22c0a005c00f077a00241338685103e3bac00482670d0a209c687881d143e003c00583ab021a11e4351925d0d9224a431b89210dae232c3d487d102ae3b543b7400f88e6040400581d510863e1c42486f7108e343c086847104fa00240ec826308f21a8c0da8265105a055c11f81f302d20b8c007807483ab043423880090d9a1b24171832b0c6600040f9816908da20443df816b8cf6387c6c0814f871e029c1688283048904060808009029d0406086800b0012099c21b8685103a287c18d843d020207cc5e981698a461a74004816903aa44020b4c5230d3a05ac071829e820300241338685104e343c40e8ae9143e207c549800b075611e43648d570c6e05a44878da30e161c2438d87950732080c7178093020207fa0b4c4790d462bcc36b87a90fa21dbc0b48ed48637043421b843d0012125c34e8ab10d920b8c18d91ce892f00242078ab0887b1a7408683270d9a1b241718cc5063707cc18d44378a461a74004854509d2)) (q (ReplayFast.packedGroup 6 0xb0a162c17b03ea0da47b742c3836a07d415ac08d08d23d2214ac0090dba188c69893bf1cd610543348c3284af002436e8623212a225412b42599aba24a20e7c00903d21b7455f8a39212a43c436282cf039e4c4a12bc00903d21b7422590f11eb2073c2308a3925963892121c16105ea0d2a119c65b2142116400242018e4e18ac55d8243165507e642b8348838b05ac1de41bd896e0f720acc4a306fa0382016ce9d0ae215cc260802d02b106ae1ab826a8327234413688fe82d7224c004412983ee4c2a080c46b09e6197a055c91719f62352052c46d114d028e98784e280ef155c6c090a50da500e601c800880eb07bc145946880cf095c2da404d83da09ec586401ba2120b0c0de801b1575003e2a8855304b1002600780a3001207d413e804d0a9211ac02f800f014609f400481f5009a13cc235854904c601d4311812900ce076450982271caa0d8c24187b10f0e13441f1837880cf07d4235827d0a92017c31185a70c7a0ef2026c00f009a0ef2029c50519c50136026800f014600240fa8075020208ca026c00f077a003c11f804d10863284131819300ea003c02688471a1e1a6c051827d04c6188c0f785e309e206d43eb8c5d051615140d5404d801e08fc051827d15ea098a007c04d0156003c03a862301460024492846b00ce152427980770d021a1413380a50e5e07b41268053161a24cc30388e4814b16bc2798549056901de235881f103a289450f84830c960292033c0a31252013600780750b5e05ac03b804d09e6152423580671086210442387e114f61f24687848304021a02033c4f30a923754364893d0c6e22fc0fc870b0d0a22b453b881f1a46019a026c0770156003c03a80a3127233144b48b33108629ec342804d04ce0b5c4764077801e05ac23580ab03e61a7403a86230146002464a85a71caa18f41b182670d0a207c40e8a25143e120c27886c3058a0b1c6d7909705c600dc03b416b801e02ac03a80a30012254c2a4816b1b8e255c6ae86c90bfa17ec42188e9128629ec3a082670d0905ae0078549015607cc34e80750c46028c00485a71caa18f41338685103a287c52286c905c618cc2f682d88157003c03a86230146002405592370b5e24940e286211082211c3e48d0f08d608a42a484f302d608048c841c59caa0d8c494816b88d629142798c988157003c8d7881d143e207c5498a25014600240b580ab04521524a2d40ab88d61a7403a8623014600242d38e550c7a0d8c24184f109e602ac3618917142e240a0b5c953126a30a448940ff91f6240c2a68af311ed003e00780ff038904ee349893881ff05ac03a800f01fe04ec0518e69079104ee00780750c460b5c2f184f10a52149c021883302e61a14839881f010e289460b40ff8d36028c004867b0b4e04ec1338685103a287c07f925d0d920fdc138c633191d096e2d483168357188c372843482d7003c051816b0356332c734945a835706aca2d884314f646ba0d5c0e703564652114c939122e25a40d5c25b146e2f3a0b5c00f00ea188c72a836302d606ac1338685103e207450f8ae9085228945c0854d15e61b2447b86371d42299469741ab82d6188c72a83631d923d2c342881d143e15346c5906b0bc505ae05180091272245c12d8685103e053e1058810801f053c0048935014601d40078dc702d61b244218a7b035505ae2a68952801f002434d85a7001e24920a7c009126a028c4a9891304b61a14428881c825311ac2a4832b0e6501d603a81290342028c00483c0825301d400481f508d208a403a817b001207d4051827d025205ac40887bf10821b243668633077a0b8c0f9814e8253391c094422980ea028c238416b865620445b6877f10821ec47228294825304a436640b18ad21adc8a94075814600241388075016205ac49a8939127611ac57d907b127a1a1447282670452391c52242298d0a0b8c897890f04521bb215ac46b03f2210c42088470fc21f246878483040313442b883e3076e0ffa0b5c0b1001209c403a81ab08d605ac3428e4703f313cc23586c90d9a22fc31b830d089a15cc53b87df0fba1f843e484851a463d020b5c0b1014600241388075035611ac9fd8e47014605aa0d5ca0111a102c603a82710146002440f881d104e28943e48a1f1a1e02c449a8939127602ac1f0858b0ae21de426040b180ea028c138881d143e1b2440f87c9144a002445f80b112ce2554279846b0c6e080424240b180ea09c4051881d143e1b2440f87c91aae192431b87a901620f840fc81ab12d107e64138d0f103e2894279858b08a106ae051881d143e05ae57981f9122d02c640e8a1f0d92355c57986cd05c618cc574800912ae2494489879b03e605ac489407584e201d4058893b21ba24f2058c07504e2002405881ab14024a7446c41ab801209c403a8ff1016102fe6ab89688163255486e895680eb01d449d81ab017e187483d86850162239205fc075017d06ae03a91af017f00247f8893480eb02fc03a8a0111ad01d613883db00ea02fc0d5881d143e1b34364892b05c618cc3cd892b03e60eb20d5d2a9276a246205fc271017e06ac5008b910d0a09341338833056a233a0d5c3db00ea09c440f8a25104e343c752881d143e002436686c917020b8c5db81ab03890eb640e8ae9029f19ec750814f1dd106ae3cd91a51c8a11da05fc009235e) (ReplayFast.packedGroup 6 0x4dc4aa88d112b6244c30c8fed11d224946fb801f085904de129902527fa2322087c25302133fcc47f40038012000c023c04704c608d40ec81f501f306d401a808d04ca2f7a023c00904ce011c07c893512b60aac1b340f984ce1a1440f8a4f01f20c7c4c882b5119903e6004826701031a1440f920910210146004893b0f8625ca023c00904ce1a1440e8a1f103e293c48588fb11fe231c5d48e51002b34cc6ff40038006076400a80198dce07a413f824309c1005600481f508d206d4046817b046a1b9c0128281076208bc23180150cb6194c0f381e10c62106c04083bd08aa0e3c0f982ed000a011c00840158dce37cc17a8161002a15941ec80f90ab1005613484fd00a1004634f80e90549000e00483050ade0064013801b2586028c00a8ad900221a0440f8a8d278e2b6418f8681103e209c544881d15d2028c3cf82af0a1e000c2ed88ef11ae252439f808d08d231dc0ad8696803707a45a440198012005c051801500322554474916312b5006600b80a30012005c00c801b12e6235c046879f1e660a9c49580a183e60bb40e3401b9fda3ca487140198012118c3738617063e1934913865d12e623d400281e714fe15940b0855907b1005600a8904802f1b9c0f48181077e09fc3ec82430bba27b200ac0091216028c8b188de8013002400a82cd002e0064427866d0cd2188c0e4918716f605cc2e940158012005c00c801b136e005c00c801b0012213c33480150c59006e00b871d0032005c00486230392213c34d86df1186005405188f9124a238c465892308d60234303868716d2207c2788a930211006600c81370032006c49580190036043c05082751195043e00c801b002a238a050c01700323d8440f8eeb0c5d006600480170dbe00642968703077a002400b86df003214b4381892b0142005400c8009002e1b7c296870311c6005405186030012295433580170dbe14b47b0881f151a2a4c2dc85b506c6185c2518e010d89028600c8009002e1b7c296870311f101465138bac8033006438e801680330064100403990ae00140b0834680330054051801911be23a481988c48033005c7fd892b002a028c53f8924802f01440878009002e1b7401c40178402073c087800900a2005c00a8a55003619b4050824d1252243400c88e2821f043c0e7c051026f006c1de4019925600646288f60821f014400d801511c6005c028801b0402043c12f816a821f243400dc0090dba1a7400d4051821e0b3c08783bd026e002436e862300a104de087801702f600d413e8201047e07d40ec801505025264279846b0a922d4439d8a2f0f8a1f3c24284d109a60f8c5c1854f0732348c39c8796821f005409b80090dba188c02881cf113224a40878200839f002436e81370c460144100801704a605ae2598924826f005c004816b14aa1a7449588f90012295434e81cf0402094c00a8009060a1a8c2a4868511c6207c413860318322a4c6878136839f00244d48a5482d7005400b825300120c143518685103e2a4c0b5801704a63fca0b5c8ff12aa23a45788ff8826f4a943f140178012005c0f68279026e1a741de801703da002413c8137059a1b740b586230c261b120e2c4dd09b506464b48b8b128d05ae00486dd002e0a4c0f68279014211b409b869d0cc219a48e38087002a05ac0e28ad9039e0644171888c8323002413c8191059a1b7400a81dd868a079c0bb41cf92ce254c6228946838b002413c81ed002a17640c7416ba1ee24a46ae8a111b8d04de05080090dba0a4c638870f1c76107429d40a180120b3436e8e311a29005e00486dd002e188c02883bd002e002436e862300a223e400b80a100121b7431180510402005409b8899021d04de00a80170142002436e862300a204dc33d85a703d601dc49241378142002436e862300a2080400a810e8143002436e80a0821f238c745892d0bfa3572050c623125201465848008802f05ac47c81c5002a07ac00483050d4624ac4718f61103e3fe45498af0802b005412b8051001200543118f590dba07a469890950e4e0a5400b8abf14720fc435f86c5039e19ac33687bd0a764fa46f9902d021e2c8c0424051801200543118f590dba07a4698827f1c9a0af41a28669168a28e200ac0511ff6080400a8f3103b90246300891080a3005400b825300a229a410040778a9a26c4342838f103a48742f44017801207a436e82cd050a2b7c2a0833110c204dc55d8303001207a436e8abf1472005a00ac259058e24b431a807700a20b1c0048091002a080423393a104b22cb44914091858e01dc004827f00a207a436e820108da02844b7896912ae4654279809112962afc51c901d05c62914128818a858f002413f81e920420af2050c20104b201442e780a0857b002436e82bd147218a49f386bc857b002436e853084031a6c00486dd04010966004827f057a0bb480e4077801209fc02881e914aa2184334866d0cc21a6c8a08259002a24b49d086350baa1fe44e487c5108a01da12cc00914aa19a433691410d3609fc0f4886100a224b4050ce8b125617d412c4051859e014400486dd077a1a7400d82c680a30b3c0fa800902f607a436e818d04fe0b5c0d080511cca408405084e105ea434c1a242d7801209fc23480cf03d21b7431a8be70e3a08bc2388abf1472145480e42cf8e020022163c1d904a6))) (q (q (ReplayFast.packedGroup 6 0x2f60048699001202a40118a69017a05748cb896d128223d4341881d143e1b245c088271a1e207c5498a8d149a1c342478bd6817b15bc054800308f2031c18f82b5017a2b6215ac6831a9a207c5468a4f0a6502f628c846f08c612dc77a80bd056a1a7c167c0eb00190ad693886a9106a29ec8b488e283af247c3ab8af3244a4df2063c00902ba1a0c40f8a8d0006031c00486d8818f00240ae8c6f017b00940de4023817a008c10389190d0a20744d092ac804702f453480a9018e081c0eb8685103e20745278a1f063e1aa415782b526a6176c01182d716fa2442011c685103e293c18f86a9055e081c2ed88271512207450f818d0756008c16782d79c5a13ea167c0e711921b347628774856b1a1440f8a4f063e1aa43538a8d000611e415a40c7817a081c063868483af075c001856f08f21a1440f8a8d149e0c7c35386a9056b136420285ba83af00240018519040e0b3c4a786010d06031e40e89a100121ab205ec009000629a40548479056a25cc47782d7063e031c303800912ce25cc8c78dad0d0a1e7c40f881d104e0abc5278a93143e2ba468786a70a161bac38f90c101261e9454d8431017a12d2063c00912e60c7c4b3830508f23534285850d0dd61c7c35b87530d06209c687881d143e20943a4881f1526259c8c781d72182024c0cb80c71536200c3d242d7801223bc4b984790ade146413b894915b21a1c40f8a4f063e353435482af09b21004202869111ad0ad6534800308f21a1440f8a8d056a0c7c6b482d38d0a207c52786a90d4e209c6878a8d0b76041420284d90d1a15343c684aa856b0024342881f152602a415a8698859b209c687881d143e207c5278de909ee185c1c8429588da155c693413195d2287c23682950262425a161c009063e25ca15ac30515e10a4e373827708c615b20dec463037902a616182b511ee241400182cd0152103c149860111fa0b4c51b80fe85a7146423184b71dea1a1447d881d143e2bcc47c854500150a4e4d288f681530024482890b052618040548ced001223f4182890b000613c416789030a161434158879e859b0ad447b82cd11f6424416942cd80120b0c482890b000602a4166860111fa33b400484f1029a0b3e79b84750fb10b36004830512161a0c6a6881f0a02140c52782b10d510b1e0b181368587237c0548fed12090ad6004890512160a4c301860111be23f40c090f3056a1a1440f8a4f17fa23e4153869f0cfd0ad623685570d0a420440e82e315d233dc5da4295943e2edc5994207840e0af2149c683103e2a3448280a90b6909de25b9235004a37cc0d98dc304b307840024195854e0282087c295103d011e23481c88007011c12c810f0006065413e81f5060a094c113800902f608d428380350002307497885530aa21dda12cc009032a094c33d8003021e093411a81f504fa141c43c83bd106a29b457690ae808f00240234243864a07d41318165801209f411a847102c9065608781f5000606540ec420784fe090a0cac009046a09f4283817b006a21e441a87e90eb216ec283820308fe2e5a087c19511fe2494087829304cd06560018207032a099c1298259120a07ac15e827712dd0966001819504ce094c10382b503d6096415ec02700350ad6004890b12064f2447e4207821e099c10388ff26fe07aa103c10f040e241413688d684ef00244b38973231e412c73486c90ba2446a103c003021e09341338253040e07ac1218277021e000c103826704a607ac136824d04860ad428388d90bea301c552881f103a1de450f89831c210ad64b4820b10a509de0048227060a25dc2fa8c07103a465c9048a1f15d234cc8c88f0d0eed090e1df85ab0d71081e004890b1206141c10380cb0d02207c05486ee840f094c8ac80091206242c2838267060a094c03489a302462bb483d8ea111be029c8a2410f832a043c47f419580060654342881f149e0204408887908fa28ca040c009010107e6004893108f6247a0cac0091216240c18f877081530024a39890a80431b9c1768bbf0fb207a413f8b430c3e090c45c88b6800702a40bd800303ea008411781a108d23e32010c003015206840fa817b03f211a4129824d03ea0764010800916da1d5441782350bf20a040ca8f2d0b6226441028263054e1b9c0f4855d0689065604681b48043002411a81f516da1ec40198755105e1f94408874504a6089c1d581d9004206541928204832b06d413482811e9a2efa010c009046a023c04685db0b721bf43a8876d090200845ad827703ae06520fcc0a9000605ec0fa81d9001208d40fc81a11d2211a4755884310222db43df87b11e1a0dba0fcc2af0a22023c10340a9800607e405489548527007c0f540a98012256c0548956840315848c8812d1b5107e6001820103f20a4c4b74295949e0142149cff125d1097e40f8a8d063e16d212cd3a11fe21a020fcc201000607e212bcad11c2107e612b81f90bea236413682b483f32a94340881f103a287c5748f3d04da23642348eab03f1095e00488dd241209b48134201920a000c06589070012242c5d486811d56207c40e8a25149e287c574933103f33c3470841cf89e20e1a0e4ca150d09071e300894282b70024498410f8012256c18f89551ff223a41b382ab124a007c49a40038006094c08782c303b104de15d81f8821f000c0048253021e) (ReplayFast.packedGroup 6 0x24a407e890c80db008c01782ed03e601b43428a35018f1a7c12d80bd8d3e2b044e18acb01c64c32036c2ed004e08b4865847300da17041c2837d22060ff2036c4a111022b2c79f90d90b8900be4948e8b1b59008e063806d004600bc0ec817b046a000c0948263064a04ac05e82810c0a08bc25b8035132220d43f487590b7607f41c99156825708d4131823f06562fdc01a8715113e129c68540bd804608d40ec812904c60c941de802f017a00d44c88557105e342c50f82e30d9218cc0954129805e008c0bd80030dce043c103823f03fe1ff40da410f8dce0a040388605045d031e01181d9046a031c11f840d004608d403681a1077a00bc0bd85f7045e17e414086e70fb218cc09482f310822cca063c02f0006008c036817b034217dc11785f90502076411a83bd0042098c19280c6804307cc25b86e7177e07a413f82ed00422a0c1ed40bd800602f4147406d804608d40bd81d9021e01b413141ff804600bc001851908de07a41de829b1be6196c22d8857097106b68818d6e82531a7c00185191e6e3eb413b81630ac60dd41bf804310ae04a20bec0030a3211bc0f482ed04fe0d140be90d3035905f60f9829b0d3e05f400282a506a203aa087c02302f600d40ff802f0dce000c23c80230ade05ec11a8b6b10821fcc3b18745006a0c142378519021e0ef434f829b1be60abc1408b7328a61f944de82a713ba20dc6a284d907f6185431b8d6f047e368c3e042af805e1b9c01181d903d2081c0da8e15047e17c488182e31f5e1e8a087c1a10c22355c087822e83ff11b45f2402f804600bc11a832504c60764063c035018d04ae0f9867b15660604334879c80db00d47dd402f8862008c238827d03b205ec11a800308f20ef401a806d108621043f4875915da293c892840f26a638d434f82a7005e1bac3c7871f0b7635bc11f820301260db41d78e2e80db008c001823504fa11c40ec8431086a11e436686c90c6618dc1ad8835105e1d643c3806d047e368c3838719040607fc1578e83012501b617183bd060a05ec11a8227040e1ddc140812b0c0a08bc03684f715ad01b60f9869f063201b21adc4710d92000c11a827d077a076401a86cd05c637a41d2846f0d3e368c1ad823e886b11c413e817b046a11e40d085f7006a00045aa8c1d10862104285850d0fd220144f0802f0f1e515a218c02308e209f40bd8235077a30540bd8235158a08d40bd935303b200d471a84771bd21a7c20782a70d9a03c41718cb7047d03c671683a50d9215443834009801203c2216c0090b0110a600484c8829b00240a640638012018a20ec0090961042e004810a881f002422e440580122d92018c0090061100600486ba87ff00247bf435d80120d721fbc0090ead0eee00483ba87e3002467943e1801248221edc00927650f4e00492d88783002488643bf8012465a1dcc00923910ede00486648763002493443ad801249121d4c00919450576004815c873300247d2423b801208ea1c8c009123d08d60048234870f00244a043798012242a1b7c00911b90d9e004895a86af00244bb4335801225b2198c009129d0c36004854285bf002416f42e180120b82181c0090c610a4e004897284af002447a40c799ae2642028c00912e637a44b340238012008c063896f120a25cc00182570526466c18f8051106e20bc495872d143e185424b8d5707be11bc28c869f09110a4e00480c712e6008c149919b092e2104179c31f149e201443c8615099a204216cc6831cea353440f84cb26110a4e12b86e7018e008c4b780030a320a4c9298fad0a8a0b366ad8684852714643738683104a27248cd919f021e39d212bc0c712ce008c8cd8dac8383152416640c783820a4c06340698bea2b4481c890300d2369412b802f024e08043d790b6818f07040638023000611e44838969232a1a1440f881d104e29ec5468a4f1526287c6878da526a61a343c68c2503fe0ee430087a506da3a7435285ba818f070414980c6809717d4341881d143e20944e4881f207220a437b804b024e0b9c28983350765012e2fa8ad104ae012c156875326b2137a149c5f50771031e06381c11746008c4838c8d127909de0048003096e118c3ec8bbf07a612942228fa517760ea2063c0c703d20704011800308f21a1440f8277063e15bc527880516d621e435493a109b2370c1fd939484ef11b4408881f10821a0c59993a10c66370a0e0c009004625dc2fa8009178a25da0ddd33d0085043e2a28fac818f031c01190f716f24bfa063c02321ee4bfc41289c9015300248f34071896e118c13b82931ea607040dd865b1be6058445240238152008c038893b021e2c5a038ca6900e2000c23c80c685af24e448b82e517ed0b4e49482b5865a2482147c46f0a32075e14d8df3051d02f615a800280e3002405e802314d202a40ad869f03ae01c44a78b91103a287c004896d232e2ac45b282e30cf606044434071801225b44a083ab232e2c5c40e8827143e343c5c086c90c6e2edc3d4807083af00240548a69004602f40ad800308de146414d8df3056a253c3008683103e207450f89a103ad0b0e004875724210ad625b84631dea11bc28c869f01d60bca0ebc0091282075c147c69f15660b442d58f25051d0a6e34f829a817b002401180bd12e646f4161879e817b000c5348479017a031e18f8b7d05a5)) (q (ReplayFast.packedGroup 6 0x8c03b8029011e045c1de408f88de008c03e886f0b4e404c2928129077901de05f807712060cd449c808f01ae254c073c4fd174d035e0478077066a240c05f8939055600a4011807d128e035c47686070d0e137c40f881d0a06293c50f86490cee15e206bc0230052023c05f8077066a240c50486850c6629ec4bf82d6811f01dc19a8903017e24e4155808f12a61a145d3881d1052144450f86f70876082c11b408f80ee02fc0148023066a240c07386850d3e29ec0bc82d680ef02fc03b80fd0a9203c41bc838706ce1a1445684f3103e20744138779011e1f2450f8d0f1e823a7406b8a77089903f6011802900fa21bc03b80bf0476169c2a480fd070e1a1440e8a1f18521b241c8863301ff19ec4bf85ed1bea45c207ec07701e313dc342881f052a449203bc02901e202fc01185a700ee03c434280bf053e03f4283819681fb2e9c091810a81e302fc011802901e211bc2d3815b0d3e42fc1df840481e3008c014846f017e169c342881f103a293c50f82b50d3e42fc07f832d01fa03c448742b5856a23e203bc367077e01dc33d8404853f23fc18388fa81cf0b4c47c40bf817e039c19a890305131a1440f881d149e316412dc131025b19dc23b85010d4d039e05f83351206039c09641c19e1a08da0bac69f01d230ba096c685103e254c5278cab04160722073c0bf0052008c07381171251039e237802300fa21bc2d390130a4a04a449440bf817e039c096816989660d9a096c0bf01ce152401180290b4e21bc342881d143e2ba452286c905c618cc0ad910310be0e3c70285e881cf02fc0738080824f0a7c40f40e7817e00a401180e7022e056a073c46f004601f443785a720261494094815a817f00a405f8685060a039c09188fe81cf1a14011812702ea039c96041278d0a20745748a1f103e293c33d8dad0a9a2ac431983a522e204b46fc40bf817e008c0148685103e293c09381171bd2185c197414f89ee29ec2a4877906e2268a08bc07d08de1a7c19781171595049e0118029017e1a144138d0f103a2ba450f88250e9201f447188f91246181c92e8371024e464205fc0bf0d0a0c140a78123003d053e342830503f902fe0f480230052169c437807d202611cc15e80be822f149408b40bf8d0a008c03e81c10a4a02fc094c69f022d02fe34288f901ce2432014c029029e04a405f8168825302fc094896911da17f434188251392096a094c0bf0d0a20944e4812906ae225c12b4129805202fc0ff8685104a27241448129120e225c46f4129860a04a440f8a4f0a0e1aac1538305044e01b405042af904a272404682a3912e2312144c68504ef20944e488e3112e24b20ffc95700c7018c47440bf805202fc0a7c23504fa07d4283814f064a00042388bdc829f07d413e8235019e000464840bf8052053c0ff89691206254c19a89390d0a2e9c412881d14f6143c28889c9143e204c13b80be83ff00a40a78685103e0a240ff829f87c220420ffc685104e343c40e8a1f103e293c28387791d3a07fc6ff88fa83ff207c5278507103a287c4138d0f1d3a1de483181ff23a90a2647f8367032f0cb449a414f80521a1440f814f0052065c00f8685103a287c1828123025509de4e08a848253207c5278507103a287c4138d0f1d3a1de40948d6b03ff039c3bb4197832e24a20fec9250246056a0cbc02911f20ec40ad868502eb1de440f8371149e15442434029805208d40ec827d034207f4014802303b2065c1de8281034209f411a80cf00022d54663884302ea326c19941fd84c600d45904197831a068413e82350b5e11c45aa88431082326c5278e3500d6176c3ff860d19b903f671a806b08ed039e40f881d149e287c71a80e6805303f401481698d0a209440e89c904b6287c09d812b16aa0cb448340fd8d0a207450f812b00521a1441289c902d2096c342881d233a03f4342881d16c2209c687881d15d2287c4128749232a252c47883710c0e049e093812d0aee12d41da819682d3008c014868503fa20944e4825b03fe05a447b890711be473c2c1425b92d2225c4764169804600a4182868503fa20744d08a1f104a272440f8a4f03fe05d45048289253e04a49dd816882eb0e0c34f8e6d0ce216a45ec80eb02ea0ae415141ff87060c1411381f305da01b45ec869f1d1107f640e8a1f079105a644b88e0825338d448d80e780d603c423b406d903a287c27b833f1489018e2fe88070d0500a60948685103a287c09580290d0a207450f88251392207c5278a7b00da008c1e4806305ae0cb409d4063943e07cc8ce813b02d20b8c5ad899109ee185c34f82a9062d00a6342881d143e29ec40f806d004604ec095802900c6039ca2d412b86ae0efc6ab40638276293c4c883c90c2e07cc1c18ac10daa19a437886cd05c63dec6f7806305d501b60368129920603f68e78dac80db01b41ab83bf059901b6011806d01fa04a4342812b070a0df40ff412b8d0a01b4094802301fa07a4095846f045a07f424e85a90a4207fe0fb910303d207fc34f84ee83ff20944e481c102d107f6342881f1526293c01185c50c2e1a9c27889c5089104a6011806d01fa1a1440e8a1f103e2a4c1c181e902561a7c09486710b522f64075816f0b7e1bc436686c905c618cc14f865708be440a095c68503823314504412995822b2c2928203010e0baa07ec68514f6) (q (ReplayFast.packedGroup 6 0x64046408180521b9c011806310de169c02e808101ce440c1978acb0a5e058c95e8107000a194477e85450b22199c330867b053a0b8c07bc9c7103a1a140da8fc7047d039e040802300c60174214808d0492018c014802309521b9c40f8a4f02b63d3c30b8acb0d52058c1538347163a0d32046c5a70cf611cc33a880d1cd902060118063005201746f986e710de169c0f490130cb6116c00282c702fe27b41c784a9103a2ba470f406380ba018c11a81d90102098c19281a1046a00d40008991106e20bc3968a1f0c2a355c26584ce8103018c02e808d03ea076404081b4812b2be4364408d80ba018c0d080f70052008c1a0822f012a1d940464095868208bc0d080f9011b070c1404081811a08d43dc906c80c70174031808101ca0254483809f11f9025604a82ab0d0a2e9c3cf881d0a0604c433b4095927a027c499408180c6017401480230b5e0eac1a0846d01020de448388fb11fe13f48999081084a0b9c04a4081868202041a0810d022e039c4ab41178c6a2822086c4b3126903fe49988e50bf61fc4343406381ee0174014802301fe0de4483809f00c623f207fc05d01fe0a2407240f98dce061c0f4810d0a5e058c9b480f8821b061c565804302de073207cc1e90dce001407c845b1b6a3bf2083c34d06920bb412440ff805203dc02e81070046155c1a0836708d60d5c07f86e7030e2efc0f491031596058c1a6834904fe0b8c1d441078052008c07b805d0682018c259895680c70d041d586e700c61a1440f881d149e287c6bc861704aa2cca031c01f00c503de1de802901ee017207ccacb21e103de0b58023068201da04aceab012903961ab8331013f17ec57f8f1c80ef24b4451892280bb00a4011805d00ee08d40ec80e5016e027c13181b51bee05d411f40e580ee0ef205cc67b224101de011805d0b4e00a403b869f013e159407480b90dca0a6c262851901f102e6074856500b6008c34f84630172146c28f855915961b9426280e5004a53441f740e582de30b42e640b98dca0a6a04fcdf301ee1b9404f85190a3e1564565810d0252001204fc0f71be602dc34f85a7020e001408b813701ca038c135809f07a202e209bc69f09d2139407193e4821705fca3d41078d3e169c22d8563020e13a443780e31966010a07bcdf30b4e118c372810b08c637cc34f85a7026e0094a6889c31966010c071826b01ee13a209bc07d1be61a7c09b80050ace42845658625035504de34f856306a2002a07cc51f01f104a60ed86550b26195a08bcdf30b4e001405b869f020e0394071826b01723c94333838b054903962d38acb0b12039420b81db0cce0b8414e410d8b4e116c2b186e5020e042e6598558820f1a7c2d384e909ca038c07cd1e3294103de2b183ee816f035c0b0856505e203a4008814703ee07cc05b40d78dce37cc07b816301ad03de3738df3019e035e56586530caa11846b140cf8dce147c15d8679020d01de47c815b0052017403b92711b3101de0ad8ba300ee293c4928cab234a072203bc0230d0a01dc486881d134203da03bc07d1246006447191231195017602e80d7046a07640fa807701f2098a03bc05d01ae07d40d080cf0052008c0008077050211a43c281f50502118c0da80251fde1d8c3f993bb047e042ca5383d682171a7c1c081ac8213293c40286a70c2a13c430d40d780ba042402e802901ae02047f9856f126a1a14155881f149e2a4c4c88b5b0812388c38840d780ba035c1ab895708d21a1440f881d149e287c5748cab038103c644b80f1045503fe533825681af008c01480cf00ee0174182806317462a4c34282af21821a1440e8a1f00c61bec94f85610abe1b2c9fe877680ef061c03b91030a3e2b2c0cc40cf877a49dc02e8029019e056c47c8921234a24b449291330d0a3aac53d8d0c819f008c47c86e7124a1a149fe881d121a287c74582770d96061c0f48bbf04fe0b8c1ed408f8266167202ec02900460d04047805d046a06841178325006a0e54354948b10690176047802900460d040678685104a272406b805d120e23f48e7942281af0d5c19883b9284501761a0805d0d0a209c544881f149e11e42b780d70fe203f62fe80f18bf6239a06bc94b11b223c449e8b5b1322102438881030271017628c846f0d3e1a1440e8a1f00ba2b2c071809f09d21514909945a80bb1464237829b0d3e0e5c15485450ac603ac364800500ba18cca1840cf8052035c011408f8052008c067808f0779033e28c8077019d023e0148023011e033c06bc34124ed033e373851908de1a7c14d80cf000a078416388571596035c124834b068a0cf488185970b0e0e1408640d78d3e033c28c846f05da07cc06b83851175035e881867e819f1464237845b0ac63bf42728acb07d20522047c0290a32008c1a0868524de01de0f481870dce440c26a8acb02c619e409b402d8dce19e4726834a805301dc11a8029048601dc01481f5005a08d4067857c805301dc13e802d0a9208d427b81d9004600a42d3886f00fa023c131832504760eec31986b101fe08fa047c27d046a033c305402d80ee08d4047802d048502fe0b281f4805b01dc11a827d011e07d428381d9060a033c238842b08d21ed441a882f10721f845768a1f1a1e42145ca8f0d154600b2047c07703b208d4011802908de023c13183bd0d3e0c541958d5e811f) (ReplayFast.packedGroup 6 0x20f2017c92d178a17f401780cb017a238c001817104f6505c90285bd1c420f042e682a727de19a467484f1001900be00180cb005e02f41098685103a287c08387430719041e06580f9125a1a1440e8a1f104a2c1c2b7892111c6232c4918da1003a0e5410d8452807f041c07e403d800600fc01e81630596046208fc0030ece09e44328025023e00fc16588a11bda0ddc726839b07ad047e0018865004a1d9c3738acb191228a46b0838103c21e4c1eb411780061b9c0f682790ece38c45658c89070a14ac23984a3083e102c77783e70b96393410c8347068a058412c4115800607b413c8e3119120e145658ac108be1242089c46f0a32044c001851908de058c165809d02b20472089c00315963b5c15486710816175c25185c113e1043600186e704f200fc0b1851f1bda19e4726410780061d9c13c81ed08de38c428c8acb19120e1420f868f0945039e12880250ed2000c0128279222a322445085a906ee0f7424680e70b8903f6001827903da11bc7188acb19120e14290873681f303f44a5860711e103de0018acb222a010c186817328e21734334867129360032073c6510481024e0358092819702f40658003125a17f443288e2819702f400180cb0d05036e00180cb904a272449688650635031e3a68002818b136435440c180d641c44bd906c817b24ac5e3892c8173000c0b68f530e95028e2788878812713dc3be408da4461a0a035c1fb000501a617192f080c71514084405da6620722010cde90d4e13f44a940198d3e169c20140098246244a001c0190006099c13181d904ca06d2001c0210032000c129800909c61c840ec40218032000c12980a300130af43a3820680070064129824d00ba00240ec81b504d20994140826303d21b9c001818703121b9c56583db02c63934604834c8007017400481d9003206d413282630dce09a414081a104a605ec001822f0bee2e2c0be84fe8007000c0ec8019036a099413182690502094c01084fe8013017400c8253049a018c48380a304ce07a4373806b030e473c03480091ad60b8c1a5834507b6058c16f8bbf03c5002600c824d04a6099c05181e90dce061c03483791086210464d942311fa0d045df81930c2e2b2c1ed800902c6073c726406b8032017413386e700c6241c00189050196301c412881d1392287c6ab85450aae14647d6843680c7017400c826d11b200640f582670dce07a4129824d00c6061c16a806985da379a031c01904da235c2fa8b5d04da2dac1b7405d8032094c02e81d9036a0994131827d034208d40318a4f077a00d435491250329018e3e5827c80bb018c48384c70032094c031890700d224140518267118e240c2a6806b16aa210c4238aed1a1e01740f982ed011a423c063408d8032099c12982ed1206029c06290d90ae6053405e406b920615341bc8267060a2ea412881930246141c34089a303162bb45e085d1095901a61bc8c07103e209440e882714f6272450f8d0f00d1018e00c826704a6089c136808d11aa23642a6806b119e17ec031406b8a9a0064129826d06de2d5442188410eb2293c16a8e3500d61bac38f8e5f08da024c234819281271a7c23c8093017a08142d482a701d6450a046c01904da0dbc46c88d725d217d412f406384020c8202ec4ff0031016627b8952806f2b2c3b0804280470fdc84040198032016402e8a69046a07640da81f51f1208fa00cc05900c601740118019011a00dc33d80b8806f07cc2d38ab3130a366c01b40b9804602e411a81d904c60c940fa87e7027a20d43198aed1c5645c205cc02325ce207450f8ae901332ccc1388e1e805337cc05c401980b2008c031802901320234373808105ea058402d80190cf6169c7498d8513ce27a402282c70c8a222a04cc0230052018c02c86e70102058404682f50b4e270c709910303ce036a046c05900ba05ac1de40818cf6169c6f980b90bda45c410480050742110c88f859b0b46194c08a8aca80b3008c03185a700ba00a403e8081011a026407380c101e62b2c4f483d301ee0aa402c81f7034a198463540f79be601f443785a7159627a402182a9036e32cc0fb81a51b3a116c330838b1d11039e04680810046018c43785a700ba404c07980c18182125411a40c1a35e207c40e8a4f1342096c16140998102023491b805d0aae03da046c0810046018c2d380290cf602340f9809905f2030414182451cda0df405940c180b619ec03e886f0b4e404c5598181018214bc0af824b02861d6a04cc0810046018c2d380290cf602340c1847303e621bc02e8df3000a25fc8b8845b074232cc73680430832015404c8617010a029c11c82a1054e039c11a87b30d51039e9738e5d10390236011806300fa00a4239886f0b4e017404690131566261429786330c7637cc06091cb02be1d6c2518545010e36e43ac8a7b04060f2a046c42901190206031802310de017401486e70102058407380f90eca0bc4881872a81f30ef4011802900ba018c04080e701f20924342881d143e056c089816100b2016c373886f020e14bc08686170f3e0a9c1a683470ca2051477e410d80fa0aa41d19066820f2b2c0dd40f98046018c040811f10de169c80980f3077a1a1440e815b143e207c527805d16662edc09640e782c2016c373807d10de169c33d801901ce10a4709832f1cda19148e585e881cf))))) (q (q (q (ReplayFast.packedGroup 6 0xb60ad802f005a38a4018802d018a03e404a802d018a03e40178681103e036c08b811f96d6030a086c0030ece12dc0638f530a560b246f690ab1c9a126c1ea8eee812b1a0440e8ae917e60a1c4ab4031805a00bc7148003005a036c017824d0ece043406280f90d02207c40e8a8d143e00c404a811f159632248d9851b0c662e7414c411f80061d9c373831f035900c601781170186045c01885b4818b00bc01680db023e22a4061c8ef04ea235a04ac003021a07b437381e103ce01dc2ac804307b21e0c19c800507d2130c9f7821e80ef158c0aa402d800600b443281e901b61b9c017824d063e01dc23181ad28122364130891a80ef000c432831f274201a6340881f104a2a344e48432805b036c016800310ca07a418f87670dce00bc1268069032e4e846e181ad0c660254603807712a902564ab80778aae0252034c00313f612dc03b402d81b6000c017824d10ca0c7c3b386e7018600b49d08681103e293c35386a909e20a9c14c80c50a8100b637387d9177e18cc01684f100d2187a016c0030fb218cc5df86e50dce0694208802d0a8239342b181ab0cc21392016c1e9005a1b9437382a706461aa44178a1f0d921514272866103561a820d6c81f103a293c50f86a9054e06b20d2c10d034903162b18e4c8187000c017824d10ca0c7c0f6856f08f2030c10893a10d020fd440f8a4f018a1a9a0d6c65b219a0d120d5c003021a07a401681a507d2130c9f78b3f21560c8c52141a5800644549d68042832f1a0440f8a4f1af2249206dc0db005e056646582611219036e18280db02b2065c08380f90d022074574814f12d23c744a34197a1ee28d434041599252000c06d886509ee11b411240db82b2065c07e80e701f2036c340419782b243dc13b868082b324a40018865060a00bc1268159125a07f4603892a82b3000c0f682110a421c94061c00303da0844290847303d20dfc251849d02b2030c1e68eef07d60d8433486d082b3000c23981ed042214841bf84a31dde0fac36886690cc24ac41b0839b0cfa39346f580048287245c13088d4827323b413a88d4805f00bc0ad40d9800619ec2ab8689103a287c5748a4b0d99021600181290b4e21bc237808480bb1b9c0384029800619ec13c81190c72009488a802902ea1764a608138805f00bc02e408d8476433c232402f800600bc04680d9085211cc63d8685103a2ba40ac40e18476119206cc00308de00bc04685a701b204a443780858086027429284a306fa000c0f880e1010a003433094d5098616440a18d12832b250c30388e882d7000c0b58acb02c61b9c16581290ab21e0c33c800503c20d2417183d90a8a29d20b5c5a70b8a478c0b5418b800609e40c582f5068d064e00186e50252169c13c8c7b038a000c2d385c523c619ec0c590ab27de130c2c8856b031f050c33e418b800619ec2d385c5222a2d141bd833b0c7604e46f9416b8b4e171409486e71e9e15940b0816b13c6010a089c00310de04a4021809d08e6044c29283f282eb000c33d8c4a825b1924096408d81b205d404641899266180449d4187800607b413c8767053215942b18cee8307000c40a85f282fb2b645b9894911de448c46b417592461804495416f9246249453e892a82cb053c4a9405989fa016206ec0dd000505664658c1f12190176342881f149e289449291a500b904a600185a728e1036606c81650006056406c812908c600bc03e84b71dea07c40b78175004a0a2c0de837f037e0c0a0bac003005e04a406c815902de05342148463096e3bd40f88025051632d431c81750cae178480a41758006118c25b8ef503e205d40bccf53018d05d60dc81b7052105be001802f0252118c25b8ef503e203640ac8a3729ea18cc0638f5303ca195c77790b482d715642b286f282b30364017812902b20596342881f103a293c50f8921124a057e6d0801482b3000c0a481ed0cf6118c01281bd196a053421480c71ea6124c24d93cf216a19d42ee8656829b146406341498006060413d82468263000c2d394711386010c28f814881b3000c01781290dce01c42318685103e20745278a1f0262083401294d101b2185c35384f11f26052600185a728e2270c02181630dce01c43c186791be600140f08dc081b3000c2d394711386010c88a88a102c61b9c5148f4f1b0a18cc10b80d9023a2ccc2ac4131805e04a418f879f054e020409841479be63d3c6e1839903c2079c021800508361152098c8e322c624aa040c0030fb211d49a64071800601c402b8bbe802f000c373801700e209e42d380811386206a010c0210d0904a609481310d0a207450f925d1b1504c60018129047600bc33d81310d0a207c40e8a4f143e2bac30b8fe70b4e013472a947129060f14931863322e104c601783ab00fa1a1440f881d104e293c50f8d0f1196486c18f86a9020a24a492e92630a1618dc3d24129805e04a40a381308013002448b4147800607b4342881f149e051482080e6828b000c12881ed04f219ec18f86a9054e04f401281b3031d04f61278002827302cc33e413791aa10ac4684129805e04a4098c685103a268457488cb24ba2ebc486412980fa286408cc00304f219ec03e824f060240642ec8177036e090208ac5030179041e08a80e68197427c0014021903e293c01040bd80d60ac2017c15b078e24b4065802f246e) (ReplayFast.packedGroup 6 0x4f4281850103fe0a3e23b8a1f0c9107fe4668c1f121d06ce57480508327012c18f811500521a7c23781b3029a146414786810536207c40e8df3151a287c0c9854509ca13a4792853d03a303ac0bf8351000906ce025831f022a00bc153813d063e46d440f8a8d103a287c2da819da31e4aa208ac115063e00bc340881f149e21e40828a8d060a06740b7417d8366215a08ac04b0166045402e8681103e2a340be41ad8d02207c54685b511ae07444774115863e0c14340802f103e293c43c8105022a012c0598681103e293c43c84f1103a287c014869f00d206b4171885705de311c1168d5305f506b6014869f04f106ae07489ed073a03aa059c0290392073c10881e900ae02cc03088570dce05ce0b982a0822b140405e404b80960c7c08a8bbd057d04560258305063e1a04017881f149e21e42808114809706ac02582b30359030e06181fe856700a434f831f009611bc0d588330d06207c40e8a8d143e16d4135c31f12de466c031c0631aad06ae014869f00960c140348e290d0620944e483a70d06207c546831f009628f401790e70157041405e40518aae02aa025c31f04d601440c68681103e209440e8a7b149e272450f88790096143c5de81aa8097234449a89550096255a135c05100520c1400f831f0d0200bc40f8a4f10f214440cec50f017901a60e48d6e80a3014418f8069236a207c40e8a8d143e16d405cc2bd12dd01a618f80290382087405c817900d102e63408bbd103a25bc50f918f1aad01460148473039e0c7c10882bb04b602e4340881d15d201445de88d7183e246205cc0290d3e14841f584e50a8a1a045de881d21b625ba028c02903920c7c176801305221a7c3738681103e2a345278050802700a40e781c303f609ac0e482ed2286004c159819d068a0d0c654859901710afe8cd80c505b10af621e893a80a316d402842bb848e0882025c273009505ce65481ec81631484292821502e6010a03ac1cf0d3e11bc33a406b80d602c2001c0750005013602680028573518400142b78fd6000a15ad3f900050ac6a0b8002855f122c00142ab8976000a06fc0df00050aa67888002853f4f54001429d8df2000a14cc9f700050a462a08002809f013c0014289884e000a110c22100050a1e425800280c30184001428580d6268a141cb0d000509fe3b3800284f71a2c001420f841e000a13cd2bf000509de855800284eb1d0400142719142000a136c865000509ae56e800284d317240014267a032000a132c40b0005097e54b8002812f025c001425b9dde000a12cc301000509562de800284a701ac7e6424f9dae000a02bc057000509267648002842308440014247889e000a121c855000509062d6800280e701cc0014239966a000a11bd205000508ae9e78002844b42d4001422387f2000a10fd28d000508769a8800284374d340014219a51e000a10bd207000508568fb800284270874001420da25a000a104d1150005081e8978002840b41d40014203a18e000a100c85d000507f6983800283f738c400141f79b12000a0f9ccd5000507c6625800283df310c00141ed95b6000a0f5c2790005027604e800283cf265400141e383da000a0f0c2150005076e111800283b3087c00141cf83de000a0e6c2bf0005072e160800283930adc00141c78592000a0e2c217000505ce0b9800282db05b4001417182e2000a0e1c2850005070613d800281131a7c04485590dca395416e800c8113000c34f8acb058202220dfc01508d23c3200aca1f002a255a0dec1cb126906ee47485fd12ad06e647685fd12d106de87c839082bf287c0af41ada1ee1a0440f8a4f10f243dc340881f151a207450f8825139229ec18f816f0a1e22a40d5c93b12de2b4430741a591d2180c4aa4197922e0b9484041938b6a4aa2024c4230091063e09189388307071c4aa416f8b6a25520adce0b001505668c685f50759028600182b7014105564ab85f512a9039e073807d020d05065278878818723a413a88d0805f1c5c3404029805e00a40ac40b5882a104c17e40b38c76115c32b402d872209841b74029805a00bc014807f1065028e1bd8e5480ff000c0a4912f225a0bfc0a08d95071500a600181ed005a19ec017824d00521b9c3b3807f0146169c0948017007a010c56584dd0ca60a6431d818f1be5028e03f802d005e093401480db004a047c02d8ad90d02207c527816f0146061a02dc0030cf6051c02d82f50cfa37b40598373073a13d203fc02d005e00a406d805d022e2b64340881f151a05f408f4029800600b406d867b005e093401480c301ce04e405a846d0a9210a463d807f05c60bd45228df3108645c4576899a80ff000c33d8a4300fe0d4c1ac8d871caa45c409a86410c8a0d2a05ac0030252169c0f6867b0326037456586250aaa0b2c26d88a12156193c9f782f51a0e02d426140c382b600a401680db060a00bc09c80c304a200940aa8ad903fa1a020aac00301b619ec0a281b3106a19f45768a7b014e41ec75088e881b7000c0f6867b030245040f48cd3102a0b4409e90f31b260ca2014c00303da00b4017824d1c6200a44378c88805300b4017815b006211cc06d802915b100c6001818119a643cc018411f84ae09d41b740db8d02047c40f40318006015c0c1402d805a00c2062c8d704e624ea04ac8d904e624f2018c731005d)) (q (ReplayFast.packedGroup 6 0x209c544881d1342287c40f8a4f144a03fc017856f015e36848308e071a66034a057ca1f0052073c49a890f119a34cc99880af0e0e19dc39e86a916e20a9c0648cfe805f1a0c40e8a1f103e293c058802f064e254c2b0855f1c0e034a017c683103a287c0078029170229342db870b0e0e040c00182a7005e0b6c28686768207169c0b88a8b13d103fe34f80dc81e300a400c80e58052073c061886f02520a2c1028043013a0762004c0e50072003c004813102d5002601c80e500521a7c0d683050d06207450f881f149e289400480f112a6368c6999133266200aa078c683103a2ba44d081230a9a2ebc46840e58072003c03e81128163063c49a403b8d3e14841f584e4807300e401d8683103e11e440e8ae9143e293c05881bf0d06207450f881f149e381c41289c91ad62b4417380d38e0e1c2c33b880b1a99032604382ae816320944e48bc31279003634f8275056a2ce4006403b8d0620944e4803b1786255a052c13b166602940588cc4807700a400780c300721a0c40e8a1f104a27240728341019203c45e288f11296368400e80d30c6e00ea069c683104e2a244128749103e293c38287070e3e066c069851304a619dc189879e81a70c2418786ab01a6040c12940f191b22ad446740e58d06207450f8a7b02762f144b49195149a16dc5c08da51cf503360de8dda819303fc49e40c382e20adc35a8acb013a0852058c4f70f75029646c8dd511a900e63418029007211e45f9869f013e207440f8a4f144a1fc448d806f266234cc057802a813f00a40e48a0f04ed01ae20380bc8073003c01481f7060a1a0c40e8ae9018600fc01c814f00a20d0440e8ae9104a27240788557014900e6014800f060a07dc061803f022e041c01c8190807f11bc01f81a900ea0a74132804b8162128a01cc14f0d05004e41289c905462362007c04b0526004c1b3836f00720e1c500881f151a2fd4035800f08ed01ae064804b00720e1c1b78273176e1c1c01dc55f1ce9003e03580250096095c00780e500260d9c1b78039070e280441486f7104e2a2440f8a2504e60a4c01481cf1d4e0544045801d019a0cc4053846307c2027c7e8803b03a60b8c1fb8363177a19ec27a86171586092a064c04b06de00e41c38a01103a287c6d0406b81ca012c01c838700260d9c1b78a01103a287c149881f151a2fd441486f7104e2a24139818d01a229e4366806b0e0e1d3c23b8151076501ae0a5812f268e01aa007c04b00720e1c009836706de280440e8a1f0526207c5468bf510521bdc4138d0f151209cc19a83ff01ca2e04526800f04ae1c1c38587a908ee262c4048ea6801f0dbc1c38273031a034400786cc813f05447d9831c8073012c072801306ce0a4c064809f08d600e412b811f10c500e6025801306ce027c23586e70052072414981c3010200e403082430662185c72b409f8096004c014869f013e00b409386828193012c1b7801306ce0cd41db88271a1e04342168549096613cc064410d80960a4c0098367076e207c5468bf5104e343c40e8a1f144a0cd41b780290d3e027c1c8802d1c5a293438387a908ee14240a9808b1d2e3ff207dc0eb03f9039602583570772012c4ce83b6813f00a40e481fe80e30b8c13c401380960dbc04f838704e601c400982930d06207450f80e504ae11b443140e5a12e0346171820707ed027e038801300960dbc0598257023e064c1c8809f00ba0cc46188c56813f012c149836f066a0acc7b08549111a207c4138a8d1a1e4e74174871280e3004c025802900e20e1c340881d104e2684687809f04ae034428c809b036d0346014833507fe0d741df857309e2026a04fc04b06de004c0388681103a26841c38029027a1bd41c8407180960a4c1b780130166047c12b8f61104e2a2440e8ae9143e00a434f81ad072202b41828da3013e15bc37380710662100400e835f01a21c1c07d873d16e1027e025829306de3d8440e8ae913420efc5d7401380960dbc009809f070e09cc03c409f8026012c1b783b90566027c1c880a90ff21f1460f409f86ae027c08f802503d60434072409f8dce00a40e481cf0386091c14881fb08e619cc1768331005a027a159c04b1aba0cd2009c04b06ae0a4c1b783b900260e241c34299839211bc28c823d0d3e0a44075835110ad004e02583b906ae0a4c009811f1a11004e01481c900960ee4237869f039e070c10881d90a42096c1f584e5002615140168e7484b3051c008c2f1002100e601481c9039e01840e181e907320ae4a088039048218ec70a423d8d3e07f20ffcd6f005106b601481c90cf607ac71941938cf600a40b7c1c903d60bb43fa8a6c816b11bc34f81cf0392070c10882bb04b2148414c825b09320fac20f83610b8e139421c80b4827b11bc34f81c1013642fc12c85210409012e18f804b0d02207c5468a4f10f200bc0b7850f020a04f405e417587ca185209ec681022b207c527815f1039012e18f8115027a20cc3418d4d103e207452786a9020a012c280828f0179012e18f8115027a20cc341881f149e1aa41538d4d09e2012c01481cf01360a2c0ec8087035a053401481cf00960c7c08a813d10661a0c40f8a4f0d520a9c6a684f101360a2c0ec8087104e2a245b5823c813711bc34f8175041e16ac075809a827b0c7c08a804b03261a0440f881d005e293c57482a710f2) (ReplayFast.packedGroup 6 0x11ec043803709fa2e3c03c800923e609840484037838600dc01440878052003c23d81c3002a007c0e481cf0102022c27e831f10f22e3c41781431e6604040438242811f1a140a781b31039022e01481c3002a00de34f80290392073c15c81d8802b00240098015006e062403c8273171d01e600488d70c02233a01bc0150026003c0a48083171d005600a80130012140c2808037031201e48d7828f103901e600a800f00d708346ec8206806f13dc2788013001e05240638083032e067a00ac013001e00a409e8083171e004c014800f027a020c18f846f0d3e11e400484f1002a009c3cf82a7020a08f407480e3006e15bc38883f5008607940e8827a806f003c0148013027a1a7c0e7822d05f6470463540158026020c237800f0052073c0a6823b0f3e0a9c11e80e91be6005424f81d903b6128c1e781a70cb50056237800f0052083c04e8075002a05b402180eb07d6171a00ac00f005203a46f981cf042606ac2f381a30465004e059800f801e0024014801306de0d5c2fe85fb04ae0cc40fb8275070e0ee41fb86091401004e0098015001200dc41981bb1a8e01ac27e868519d2207c40e82ad149e287c096406b802600dc00a883300d600a434f800901f2003c342881f149e1aac35382a70c2e012c07d406b80521a7c00481bb01f2003c2788507037201ac0fe80e301d62b2c025406b88c600940148205039a18947cf804b290616140054037802600540078029039e01ac01b938b08d613f403c8083235e2e9440f8087149e21d4157407980d6005401b938b09fa11ac00780130052073c12a82370cd2021c9f78811054a2e9442082e31ad6025201bc06b001e05c40098029039e09d401b808303b6021c04581d5001e00a413a8013010601ac00a80788117003c01482750026020c035801509fa01e66e38a0880d7003c0b88015005201e4035808b0dca023c28d8205042a4224134408f82e200a40e7808f03b64fbc11e408f80521a7c0b88205039618944f482b50b520b3a045c00f002a00a434f8171039e00dc41f81da806f00a40e681cb006d01e6014800d84aa08dc33785a927de0032035c015001e05c40098029039e46bc40f881d144a293c50f80cd00d61aac15381db066e09a2035c013002a46bc40e8a1f019a141c1144013802a0024007802903ee03e404780a5037613f42358079060a1a145d2881f0026022c5128a4f1df21aac03586a6814b00a40e481cf0022027c565804b00a1027e0b180ce811f003c00a8009005207dc0dd80f900f20c140dc86850a0e207c5128a4f0d4e185c025808f1df2101c060408f80520724028c69f01f5012e2d48dbc802b005400780090052030c41980f907061a140168a35007f11bc025402d813a0994565824e802b003c0048029060a07dc07c83410372039c01f8e29029e1a12007c08f00a20024016800f02aa1a1440f881d149e287c57484691a663c3400a85f51bfe24ea00ac02d011e0144342881d143e00240078155103e293c2348ae91e1a005449e408f801243dc0f48029039200b4007815527420c7c04f808f0dce370c148863305c6215c2238441005202ec978869f0dca0c4204fc02903920804176809f052207b433086e702ce04d429c408f801200b4007815521ee056443c8a51055500b600482930bea0d5a007c00f00a200249d08029063e02940168463096e46bc3cf881f103a0a9c5278a1f15d221e405c84f10bea236448d945b183e1514047823c814b003c0288009274243dc01481c1043a05e4342881d143e02a4052869e815300249d0802921ee070410e81cf063e003c02881790f3e0a9c0ec809d00860fd4342881f149e21e4082825b103a287c23981fd00ca03bc01d826b0ad604ec6d085f5084239ea028c009018a17d404a402d801246bc40f881d149e287c05c85f512d224f4a2d935318b5003e00493a121ee00a40e78247038611cc0fd8673001e0aac40e8a1f025600a400490f72742073c0e181fb048e11cc339800f05562074574881f149e0c7c016869f1bd20142016c00921ee00a49d081cf038607ec12384730ce60844110825b001e0aac40e8a1f039207f40328ca901de07b461e803a801f00a40e482ed02e500260078009016e02a4069836f005a1a0c40e8ae901ca0fdc5fc839081cb00b41c88367096603661b3836f00da0efc83c40d381520024007804d023e1a0c40e8a1f15d2026633d8029013203fa05bc00f015202dc072800f0152032e01481f7039201f40e7886f0252010c04e832f03b6170c23984a1094614bc11640b7816e0024054800f009a047c344881d143e00a400c83870c921c644138a89104a1d2403e833106de095c00e847910de04a402180f304a6066c1879096816f0024054800f009a047c01480d9003102a60048a1d015101b605b80288013003c01481cf0012093403680cb050638a40178832819701b4004800f00f20254007824d0052073c41981710406020c0658c6105c6345a006c2b103962b2c0064079849a00a40e781c903ee07647148201013e41fc330923b053d01b6004800f0052030c71488332632089c08b813901fa01b43404039825221bc02180f300fa00a40618a1f025a23344729123126500be01481c90cf607ac1008277148229b2004c079001200e400780f1005d032607f8028805f003c014869f0d06))) (q (q (ReplayFast.packedGroup 6 0x9f40da8305003e000c0da8023047e0004007802b050209742388e830006002413e831f060a05ec9a980150d4d00ae02b80b48047000c004827d001e05ec000802b04c611c407a802f09ee11b401180ed02361f6a017c67b0d3e01d404d85ab0a4214940758223008500ae000867b02dd00a603f80008047000c238827d001b31740da400180060024006800103ea006601a857c802706d466f907880030024001800f001a004c0d080c3050200d40008cc704fa0d04092822e801b000c00480130342003c01481f508d2008c1318001005e00641178eab001a0a042ff8b1918fe1fcc2b08a25149e0d94703802a805f000c1958d248033000c0048013001e1a7c014802304c600d4000801904ea00bc01b82e305ee1b2c03b88410dca042201bc2050d3e07cc0718219008500be23186250a360e04025815b202d0066001827d017e0a9c00c4023800600a40078013034209b41408023006a000c0e481f508d21a7c00c827d0f0a000c050823f039207d40e781b5002202b404f8c3f159615140258199001500a60018009001e1a7c00981a108de030c1408023006a00a41178b190fe62724422806280530e0c016803e8047000c0004019800600240e781f50a0e2e2497840138006004c2ab846d00bd004e00181a100260064131800103ea11a40da8e511d561c2c001800903ea11a475580350f4e008443c8835106e1f84396817517090086004850f0a22176a00cc003034205ec00c85190002000c00480c719fa08ba00cc0090006004c0da826302f609f4238815701ea006400180090342142c01a8001051a2d548cc8841100a012430a4013800605ec0098023001e00a40018009034200840bd40298006072437381a104360a440008163036a0b8c176823f005207d42ab8f788053000c12384730ce608bc2fb8b8a80470024001801302f609f427b85490031007e8268aed01250066001800900023072009c003001206840bd80130032003c00f8021a65a0a0200fc69f0392073c37381e904360a44a0881630dca215c03b86af0572139428d82408033000c00986e702f606840da800f0d3e0a6414080690bf208fc5e187fb0ed601c411840138006002413e800f002607d428380190282210200cc69f0392000c0e792df0341004e001827d060a05ec0d08013050217e45e18c9b000600240bd883526a621e400ac40f0a1a02f2009c003001e1a7c034823f08de11e40e481cf034205ec0e1821103b2096c01a800100ca0aa401d81ed0a8a0b8c42b86cd161e108442187e9174227aa007c0030779002611a800380060dbc009838704e6003c00480150d0a207450f8ae90132008a00ac0090006004c1b7838704e600541c883f7015a1fbc34240098006004c007800902ba0a4c300833102920e44068838706de280405687ee8027004c004800f000600a40fb82570c0e0cc400c807d023e05a2009c0190006003c1b7800902ba07e4009826102d10066014800f00061a7c00c80dd0722032c06c87c5104e107200cc003001205740098036802b03240074003800600540178e290072007c01080450ade1a144138a89103a207c5278a25003202bc7038046808b00540178e29001e007c0108685103e293c00181290032169c0468617010e1a9a010c003007200540178e29001e007c342881f004221640364039803200540ca8008804300a400f800f03920c1400c80210d3e1b940fe80e301d62b2c05180f6800700e400f800f0252169c4e18043005208140178019002a000c1458661047209c201cc01f001e04a42d389c3008600a41028015004a0c1401c80210dce118c0b194d1257a007c00781290b4e270c0218029040a00bc00a8055030a0a848798856804300540178e290032003c00f802100b21a1430b881f02ca39545128efa8073007c00781290b4e270c0218019002a0094014869f00da038c128817d03cd00be00f800f00320054014802f01fe20cc342881f149e00e414a86a6807300544198685103a287c40f8a4f0032140c09683f08033007c00a800f0052073c437802d040a076400c80cb0515006601481cf001e007c4378205005a07641268685103e293c40e801903d600e200fc01500120c7c00f81a5008a20cc3cf8b8f020a011a022c0150012007c0d2800f063e2b640128029039e01147148771171e13f412c805d00110116014800f039e19ec0f5807314d9007e00a801f1066002456c804517a2031a022c045002a007c4198009171e13dc02ec9670c0623b2022c015003e20cc18f800915b2003c01481cf0d3e011404d814d0f3e1a14153881d143e06743678603087d011600a801f10662f4200fc01500122b640078029060a072402e81191c522e3c04784f108de00a434f8289003e0884251822306ea03aa00fc46f00521a7c007849904b6347c1f6885704f1005600a800f0b4e05c44f480290492189410a811101864fbc0e782170396185c0fb8287003e01140fe82a10cc21a7c68385e90eb6008200fc029002a003c12481710c4a08542d389e903de0ddc04b4015803e0054004808b0312060c03c81151401022e00f800f002a05248d7881f103a293c4d0808b02be020c5c7850f063e02ac3cf408b91a2417c49a4087a35e20745748a1f103e293c9608137016220b46d080ad12a6082c2178dfe803f003c00a8029003e) (ReplayFast.packedGroup 5 0x9412f814700220ef200ac00b0002001404087d9177e071c6f98b2f0f050036302831f0589002e0018009000a07d413e8507001608fc18281b508e241e457682848017000c002800103d6002c06d8281004a016c2bf84f1030d002e001800902f600140fa800104fa002c1178369004e006c140860522d5002e0048003000a07d413e85070002051441a8839036a343c2388c82800b000c00a846d0016098c2ab8005047e3f4c4218aed189a06d2002c015000a0004094800d1ea6002c4378043005a169c33d847303e2128c1be86950832170c10a8428801b000c004800b04fa098c0028001025201f42d3800d047e00546148841224a185c124808c801b0024001800b04fa098c0028001025221bc03e804d01c2185c00a84f70a9244943ee800c802b0004002807d0109002e0018001000a21bc0948043005a0824239800b1ea6058c251811d06fa01541de400b80060004002807d005a21bc1048277047e11cc0948043022606d411680ad093e346470d83bc800b000c00f800b047e00141318bd50369002e001800902f6002c1178001000a01ac1408605006a00542788d50802b000c004800108e600d40bd800b045e007c002806b050218140da801d04c609bc00a84a306c616cc3f28a1f00ce4adc1849096802b000c0bd800f003e0014005822f000201ac140860508e600ac0e78015006a008c01c90bf036a0074131846d1ca2155c33d856f013a00bc15080d5026603bc09f8031006e12641a7859d0b3e191c2f4403980120b8c5629096806f155c1ef83e306c20e3c1858e1c8063000c01a817b09ae353c3e6402f8012073c0f08297048a2dac05387bf1b01008e12d80228057000c004800f000200d40bd800b045e001403582810c0a155c00a81cf041e16ac06f802309e23d4c2c7858d183a08ac1128d1a8047000c239817b09463dd41b180410b6605dc4de81db106e0a9c207400b80060024002801f002a003c0e7817b0002052423184b7004a0f742ab80c709e23d4c24d8c1d045608945cc40058012000c00f8015001e06d40bd8001005e08fc041832b015a05341178027000a0a043028b6b1a4100160018001005e11bc28c829b006a1a7c00280030656002c0284005800214642378351000a077c0bf810b035e27b40e2834f0945002e004846f054e081468585450076002a00fc0090006005400781b502f6000437381c9003e155c2368023047e31343df8a8d0056043c5b9402b8002015c03040238392000401881eb05da0774133401f802a003c2378519039208f434f81cf01d60d4403d4015800606d413e8023047e00544168262802b000c0048023047e)) (q (ReplayFast.packedGroup 4 0xef2008c00b0dce0004003800503c6005c0f5827f007a2b2c7a781610315002e0018009000a07d413e8507060a000400385a708e211a4582828517621efc3ee87e11e1a3ba43b9805320361302003c009000600140fa8019000606d4003823f0016020c195800503ea11a466840078006002400281b5002215bc005817b03ea001c1408035002a08bc1b4857f003a181425e850f0fda1e841e180210f55005600181b50016098c0088007050209bc00281f508d239440bd801b06d6005400f8835105e20ec3f08a1f0dee3f442ef86ca803f000c004800b0002004400383bd08c6006c1b19017073e0d541ce869f006a1aa415380eb03e50056001800503ea11a47dc80148037000c00480050016098c0da81f508d239440088007050209bc0bd801b003e008c41a883b0fc21bdc7e8803308ed008e0048e0700de11da00fcbb70eb9006e001803502f6319c00ac00300120014005826303ea0ef434f80350d5201bc64082a7084219fa003c0010292060401481c1000e009c0d8855903ad0046004800304fa0014005826303ea141c43c800d905e287c41c8d0f0012000c0fa827d0a0e11c465780be8017000c004817b000a002c008822f004e00540068280802b1b9c0028001038607a4027821f0cb615643c18df28023000c0058001002a) (q (ReplayFast.packedGroup 2 0x240058263000e00042d3800503ea11a400684fd0aae0ef45d88af30d9a2ccc11f82e30c6619ec8b891eb071e0482006c00d000e00040948089001d003600480030016098c002803503ea09f4283800d0d4d002e0018011047e00140fa84690016155c009400b800600140058001000e04a42ac878301ae) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h17 h21 h43 h44 h53 h58 h59 h63 h64 h76 h107 h116 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1292 u25 25) u58 58),(R u6 Z1920 6),Z2661⟩,⟨⟨(R u65 Z411 65),Z3962,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1408,Z2135,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1585 u127 127),Z2337,Z3372⟩,⟨Z933,Z1731,Z2465,Z3616⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3860,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R Z1319 u122 122),Z1958,(R (R Z2779 u22 22) u56 56)⟩,⟨⟨(R Z469 u76 76),Z3989,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1478 u85 85),(R Z2167 u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨⟨(R u7 Z688 7),(R Z4077 u29 29),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1615,Z2360,Z3425⟩,⟨Z980,Z1784,Z2485,Z3658⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1369,(R u71 Z2000 71),(R u120 Z2887 120)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,Z1513,(R (R Z2271 u76 76) u107 107),(R Z3207 u122 122)⟩,⟨⟨(R u71 Z729 71),Z4100,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1631,Z2380,Z3472⟩,⟨(R u70 Z1103 70),(R Z1824 u44 44),Z2577,Z3719⟩⟩,⟨⟨⟨Z315,Z3922,Z315,Z315⟩,Z1385,(R u120 Z2051 120),(R u121 Z2935 121)⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1533,Z2311,(R u120 Z3307 120)⟩,⟨⟨Z775,Z4134,Z775,Z775⟩,Z1687,(R u63 (R u43 Z2401 43) 63),Z3572⟩,⟨(R u120 Z1198 120),(R u53 Z1860 53),Z2637,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1296,(R u6 Z1925 6),(R Z2670 u56 56)⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,Z1416,(R Z2142 u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4060,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1589,Z2342,Z3378⟩,⟨(R Z948 u81 81),Z1742,Z2469,Z3632⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3864,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1328,(R u7 Z1968 7),(R u120 Z2793 120)⟩,⟨⟨Z480,Z3993,Z480,Z480⟩,Z1493,(R u43 Z2185 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4082 u29 29),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1619,Z2365,Z3434⟩,⟨Z994,(R Z1798 u107 107),(R u121 Z2522 121),Z3689⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3886,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1373,Z2005,(R u120 Z2894 120)⟩,⟨⟨Z539,(R Z4017 u76 76),Z539,Z539⟩,Z1518,Z2276,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z739,Z4106,Z739,Z739⟩,Z1637,(R u63 Z2385 63),Z3512⟩,⟨(R u71 Z1146 71),Z1830,(R (R Z2591 u116 116) u122 122),Z3733⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3934,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1389,(R u57 (R u43 Z2067 43) 57),(R u121 Z2939 121)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,(R u63 Z1553 63),Z2325,(R Z3313 u127 127)⟩,⟨⟨(R Z790 u76 76),Z4141,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1707,(R (R Z2431 u107 107) u127 127),Z3578⟩,⟨(R u120 Z1207 120),Z1880,(R Z2641 u116 116),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1303,(R u70 Z1941 70),(R u53 (R u21 Z2704 21) 53)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3981,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R Z1426 u76 76),Z2147,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z4065,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1599,Z2348,Z3385⟩,⟨(R (R Z972 u18 18) u19 19),(R u43 Z1751 43),Z2474,Z3642⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3874,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1347 u19 19) u59 59),(R u7 Z1977 7),(R Z2804 u117 117)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3999,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R (R Z1502 u22 22) u29 29),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4088 u29 29),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1623,Z2369,Z3441⟩,⟨(R Z1001 u116 116),Z1803,Z2553,Z3707⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3904 u76 76),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1377,(R Z2034 u56 56),(R u120 Z2901 120)⟩,⟨⟨(R Z552 u44 44),(R Z4021 u76 76),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1523,(R Z2297 u61 61),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z751,Z4114,Z751,Z751⟩,(R u65 Z1673 65),(R u63 Z2390 63),Z3546⟩,⟨(R Z1158 u85 85),Z1838,Z2600,Z3742⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3944 u76 76),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1393,(R u121 Z2098 121),(R u121 Z2943 121)⟩,⟨⟨(R Z631 u69 69),Z4042,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1563,Z2329,Z3333⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,(R (R Z1718 u2 2) u33 33),(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨(R u121 Z1252 121),(R (R Z1902 u69 69) u117 117),(R Z2645 u116 116),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1312,(R u70 Z1949 70),(R u53 Z2758 53)⟩,⟨⟨Z454,Z3985,Z454,Z454⟩,Z1460,Z2158,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u70 Z677 70),Z4070,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1611 u64 64),Z2356,Z3412⟩,⟨(R Z976 u19 19),(R (R Z1769 u3 3) u33 33),Z2480,Z3652⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3878,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1354,(R u71 Z1993 71),(R u63 Z2823 63)⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z4003,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1509,Z2261,Z3198⟩,⟨⟨(R u71 Z721 71),Z4094,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1627,Z2376,Z3449⟩,⟨(R u70 Z1097 70),Z1812,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3713⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3912 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1381,(R u120 Z2043 120),(R u120 Z2909 120)⟩,⟨⟨Z607,(R Z4026 u76 76),Z607,Z607⟩,Z1529,Z2304,Z3303⟩,⟨⟨Z760,Z4120,Z760,Z760⟩,(R u65 Z1681 65),(R u43 Z2395 43),Z3566⟩,⟨Z1191,(R Z1849 u116 116),(R (R Z2619 u19 19) u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z3952 u29 29),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1402,Z2117,(R u121 Z3029 121)⟩,⟨⟨(R u6 Z641 6),(R Z4049 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1572,Z2333,Z3341⟩,⟨⟨(R Z895 u81 81),Z4165,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1724,(R (R Z2461 u44 44) u64 64),Z3611⟩,⟨(R Z1263 u81 81),(R u6 Z1912 6),Z2651,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),(R u6 Z1921 6),Z2662⟩,⟨⟨(R u65 Z412 65),Z3964,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1410,(R (R Z2138 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1586 u127 127),Z2339,Z3373⟩,⟨Z942,Z1733,Z2466,Z3618⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3861,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1320 u122 122),(R u7 Z1962 7),(R u120 Z2790 120)⟩,⟨⟨(R Z471 u76 76),Z3990,(R Z471 u76 76),(R Z471 u76 76)⟩,(R Z1479 u85 85),(R Z2168 u122 122),Z3158⟩,⟨⟨(R u7 Z691 7),(R Z4078 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1616,Z2361,Z3427⟩,⟨Z982,(R Z1794 u107 107),Z2486,Z3660⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3883,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1370,(R u71 Z2002 71),(R u120 Z2888 120)⟩,⟨⟨Z532,Z4012,Z532,Z532⟩,Z1514,(R (R Z2272 u76 76) u107 107),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z730 71),Z4102,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1634,Z2381,Z3508⟩,⟨(R Z1105 u85 85),(R Z1825 u44 44),Z2586,Z3721⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3924,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1386,(R u120 Z2054 120),(R u121 Z2936 121)⟩,⟨⟨Z616,(R Z4034 u29 29),Z616,Z616⟩,Z1534,Z2312,(R u120 Z3308 120)⟩,⟨⟨Z781,Z4137,Z781,Z781⟩,Z1693,Z2410,Z3574⟩,⟨Z1200,(R u53 Z1866 53),Z2638,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1297,(R u70 Z1935 70),(R Z2672 u56 56)⟩,⟨⟨Z434,Z3976,Z434,Z434⟩,Z1419,(R (R Z2143 u44 44) u58 58),Z3084⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1590,Z2343,Z3380⟩,⟨(R Z950 u81 81),Z1744,Z2470,Z3633⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3866,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1344 u19 19) u25 25) u59 59),(R u7 Z1973 7),(R u120 Z2794 120)⟩,⟨⟨(R u43 Z481 43),Z3994,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1494,(R u43 Z2188 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),(R Z4083 u29 29),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1620,Z2366,Z3436⟩,⟨Z998,Z1799,(R u121 Z2528 121),Z3690⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3898,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1374,Z2011,(R u120 Z2895 120)⟩,⟨⟨(R Z549 u44 44),(R (R Z4018 u29 29) u76 76),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1519,Z2278,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z745,Z4107,Z745,Z745⟩,Z1638,(R u43 Z2387 43),Z3514⟩,⟨(R u71 Z1153 71),Z1832,(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3936,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1390,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,(R (R Z1555 u23 23) u29 29),Z2326,Z3320⟩,⟨⟨(R Z791 u76 76),Z4144,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1710,(R (R Z2433 u107 107) u127 127),Z3579⟩,⟨Z1210,Z1883,(R Z2642 u116 116),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3837,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1306,(R u70 Z1944 70),(R u53 (R u21 Z2710 21) 53)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3982,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R Z1427 u76 76),Z2148,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z4066,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1601,Z2351,Z3386⟩,⟨(R (R Z973 u18 18) u19 19),Z1752,Z2475,Z3644⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3875,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1348 u19 19) u25 25) u59 59),(R u7 Z1978 7),Z2806⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,(R (R Z1505 u22 22) u29 29),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3186⟩,⟨⟨(R u71 Z714 71),Z4090,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1624,Z2371,Z3443⟩,⟨(R Z1002 u116 116),Z1805,(R (R Z2562 u49 49) u58 58),Z3708⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1378,(R Z2035 u56 56),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R Z553 u44 44),(R Z4023 u76 76),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1525,(R Z2299 u61 61),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z752,Z4115,Z752,Z752⟩,(R u65 Z1675 65),(R u63 Z2392 63),Z3550⟩,⟨Z1163,(R Z1846 u116 116),(R (R Z2615 u49 49) u59 59),Z3743⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3946,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1394,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨Z633,Z4045,Z633,Z633⟩,Z1565,Z2330,Z3335⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,Z1720,(R (R Z2458 u44 44) u64 64),Z3603⟩,⟨(R u121 Z1255 121),(R (R Z1904 u69 69) u117 117),Z2646,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1316,(R u70 Z1950 70),(R u53 Z2759 53)⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R Z1475 u85 85),Z2161,(R u121 Z3137 121)⟩,⟨⟨(R u70 Z679 70),Z4071,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1612 u64 64),Z2357,Z3413⟩,⟨(R Z977 u18 18),Z1773,Z2482,Z3653⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3879,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1356,(R u71 Z1994 71),(R u120 Z2838 120)⟩,⟨⟨(R Z526 u107 107),Z4004,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1510,Z2263,Z3204⟩,⟨⟨(R u71 Z723 71),Z4095,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1628,Z2377,Z3458⟩,⟨(R u70 Z1099 70),Z1815,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3715⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1382,(R u120 Z2045 120),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z609,(R Z4029 u76 76),Z609,Z609⟩,Z1530,Z2305,(R u120 Z3304 120)⟩,⟨⟨Z763,Z4121,Z763,Z763⟩,(R u65 Z1682 65),(R u63 Z2396 63),Z3568⟩,⟨(R u120 Z1193 120),(R Z1850 u116 116),(R (R (R Z2620 u19 19) u49 49) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3954,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2122,(R u121 Z3040 121)⟩,⟨⟨(R u6 Z644 6),Z4050,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1582 u127 127),Z2334,Z3351⟩,⟨(R Z896 u81 81),Z1725,Z2462,Z3613⟩,⟨Z1269,(R u6 Z1914 6),Z2655,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),(R u6 Z1923 6),Z2663⟩,⟨⟨Z417,Z3966,Z417,Z417⟩,Z1412,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4056,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1587,Z2340,Z3375⟩,⟨(R Z945 u81 81),Z1736,Z2467,Z3619⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3862,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1321 u122 122),(R u7 Z1965 7),(R u120 Z2791 120)⟩,⟨⟨(R Z473 u76 76),Z3991,(R Z473 u76 76),(R Z473 u76 76)⟩,(R Z1480 u85 85),(R Z2169 u122 122),Z3178⟩,⟨⟨(R u7 Z694 7),(R Z4079 u29 29),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1617,Z2362,Z3432⟩,⟨Z985,(R Z1796 u107 107),Z2487,Z3661⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3884,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1371,(R u71 Z2003 71),(R u120 Z2889 120)⟩,⟨⟨Z533,(R Z4015 u76 76),Z533,Z533⟩,Z1516,(R (R Z2273 u76 76) u107 107),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4104,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1635,Z2382,Z3509⟩,⟨(R u71 Z1142 71),Z1826,(R (R Z2588 u116 116) u122 122),Z3722⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3926,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1387,Z2059,(R u121 Z2937 121)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,(R u63 Z1541 63),Z2323,Z3309⟩,⟨⟨(R Z786 u76 76),Z4138,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1704,Z2412,Z3575⟩,⟨(R u120 Z1202 120),(R (R Z1874 u5 5) u33 33),Z2639,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1300,(R u70 Z1938 70),(R Z2673 u56 56)⟩,⟨⟨Z437,(R Z3979 u76 76),Z437,Z437⟩,(R Z1422 u76 76),Z2144,Z3088⟩,⟨⟨(R u70 Z667 70),(R Z4063 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1593,Z2345,Z3382⟩,⟨Z951,Z1745,Z2472,Z3635⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1974 7),Z2796⟩,⟨⟨(R u43 Z484 43),Z3997,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1497,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4084 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1621,Z2367,Z3437⟩,⟨(R Z999 u116 116),Z1800,(R (R Z2537 u81 81) u117 117),Z3692⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1375,Z2016,(R u120 Z2899 120)⟩,⟨⟨(R Z550 u44 44),(R Z4019 u76 76),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1520,Z2281,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z746,Z4110,Z746,Z746⟩,Z1639,(R u63 (R u43 Z2388 43) 63),Z3515⟩,⟨(R u71 Z1155 71),Z1834,(R (R Z2593 u116 116) u122 122),Z3737⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3941,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1391,(R u57 (R u43 Z2076 43) 57),(R u121 Z2941 121)⟩,⟨⟨(R Z627 u69 69),Z4040,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1561,Z2327,Z3328⟩,⟨⟨Z882,Z4145,Z882,Z882⟩,(R (R Z1715 u2 2) u33 33),(R (R Z2434 u107 107) u127 127),Z3582⟩,⟨(R u121 Z1246 121),Z1889,(R Z2643 u116 116),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1307,(R u70 Z1946 70),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3983,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1457,Z2154,(R Z3101 u122 122)⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1609 u64 64),Z2353,Z3388⟩,⟨(R (R Z974 u18 18) u19 19),(R u43 Z1754 43),Z2476,Z3645⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3876,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1350,(R u71 Z1988 71),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z4001,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,(R (R Z1506 u22 22) u29 29),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3192⟩,⟨⟨(R u71 Z717 71),Z4091,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1625,Z2372,Z3445⟩,⟨(R Z1003 u116 116),Z1806,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3710⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3908,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1379,Z2038,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z580,(R Z4024 u76 76),Z580,Z580⟩,Z1526,(R Z2300 u61 61),(R u120 Z3301 120)⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,(R u65 Z1676 65),(R u43 Z2393 43),Z3563⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),Z1847,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3746⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3948,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1395,(R u121 Z2107 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1566,Z2331,Z3337⟩,⟨⟨(R Z892 u81 81),Z4155,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1721,(R Z2459 u64 64),Z3606⟩,⟨(R u121 Z1258 121),Z1905,Z2649,Z3787⟩⟩⟩,⟨⟨⟨⟨Z161,Z3858,Z161,Z161⟩,(R Z1317 u122 122),(R u70 Z1951 70),(R u53 Z2761 53)⟩,⟨⟨Z466,(R Z3987 u29 29),Z466,Z466⟩,(R Z1476 u85 85),(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z682,Z4074,Z682,Z682⟩,(R Z1613 u64 64),Z2358,Z3415⟩,⟨Z978,Z1775,Z2483,Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1360,(R u71 Z1997 71),(R u120 Z2839 120)⟩,⟨⟨Z528,Z4009,Z528,Z528⟩,Z1511,Z2266,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z726 71),Z4096,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1629,Z2378,Z3469⟩,⟨(R u70 Z1100 70),(R Z1820 u44 44),Z2573,Z3716⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1383,Z2048,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z610,(R Z4030 u76 76),Z610,Z610⟩,Z1531,Z2306,(R u120 Z3305 120)⟩,⟨⟨Z768,Z4132,Z768,Z768⟩,(R u65 Z1684 65),(R u63 Z2398 63),Z3569⟩,⟨Z1194,(R Z1851 u116 116),Z2632,Z3759⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3956,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1405,Z2124,(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u6 Z647 6),Z4051,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1583 u127 127),Z2335,Z3352⟩,⟨Z929,Z1727,Z2463,Z3614⟩,⟨(R (R Z1290 u18 18) u25 25),(R u6 Z1915 6),Z2656,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1295 u18 18) u58 58),(R u6 Z1924 6),Z2667⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,Z1414,(R (R Z2141 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z656,Z4057,Z656,Z656⟩,Z1588,Z2341,Z3376⟩,⟨(R Z947 u81 81),Z1741,Z2468,Z3620⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3863,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1322,(R u7 Z1967 7),(R u120 Z2792 120)⟩,⟨⟨Z474,Z3992,Z474,Z474⟩,Z1481,(R u43 Z2183 43),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z4081 u29 29),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1618,Z2363,Z3433⟩,⟨Z988,(R Z1797 u107 107),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1372,(R u71 Z2004 71),(R u120 Z2893 120)⟩,⟨⟨Z538,(R Z4016 u76 76),Z538,Z538⟩,Z1517,(R (R Z2274 u76 76) u107 107),(R u63 Z3231 63)⟩,⟨⟨Z735,Z4105,Z735,Z735⟩,Z1636,(R u43 Z2383 43),Z3510⟩,⟨(R u71 Z1144 71),Z1827,(R (R Z2589 u116 116) u122 122),Z3724⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3928,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1388,Z2064,(R u121 Z2938 121)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,(R u63 Z1544 63),Z2324,(R u120 Z3310 120)⟩,⟨⟨(R Z787 u76 76),Z4140,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1705,(R (R Z2429 u107 107) u127 127),Z3577⟩,⟨(R u120 Z1204 120),Z1879,Z2640,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1301,(R u70 Z1940 70),(R u53 Z2703 53)⟩,⟨⟨Z440,(R Z3980 u76 76),Z440,Z440⟩,(R Z1425 u76 76),Z2145,Z3097⟩,⟨⟨(R u70 Z668 70),Z4064,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1595,Z2346,Z3384⟩,⟨Z970,Z1746,Z2473,Z3641⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3873,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R (R (R Z1346 u19 19) u25 25) u59 59),(R u7 Z1976 7),Z2797⟩,⟨⟨(R u43 Z493 43),Z3998,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1500,(R (R u43 Z2192 43) u44 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z704 7),(R Z4087 u29 29),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1622,Z2368,Z3439⟩,⟨(R Z1000 u116 116),Z1802,Z2541,Z3696⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1376,Z2022,(R u120 Z2900 120)⟩,⟨⟨(R Z551 u44 44),(R Z4020 u76 76),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1522,Z2287,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z749,Z4111,Z749,Z749⟩,(R u65 Z1670 65),(R u43 Z2389 43),Z3545⟩,⟨(R u71 Z1156 71),Z1836,Z2594,Z3739⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3942,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1392,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1562,Z2328,Z3331⟩,⟨⟨Z884,Z4147,Z884,Z884⟩,(R (R Z1716 u2 2) u33 33),Z2435,Z3598⟩,⟨(R u121 Z1249 121),(R (R Z1901 u69 69) u117 117),(R Z2644 u116 116),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1309,(R u70 Z1947 70),Z2753⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,Z1458,Z2156,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1610 u64 64),Z2354,Z3390⟩,⟨(R (R Z975 u18 18) u19 19),(R u43 Z1763 43),Z2479,Z3651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3877,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1353,(R u71 Z1991 71),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z4002,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1508,Z2260,Z3193⟩,⟨⟨(R u71 Z720 71),Z4093,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1626,Z2374,Z3446⟩,⟨(R u70 Z1095 70),Z1811,(R (R Z2564 u18 18) u49 49),Z3712⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1380,(R u120 Z2040 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R Z4025 u76 76),(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1528,(R Z2302 u61 61),Z3302⟩,⟨⟨Z758,Z4117,Z758,Z758⟩,(R u65 Z1679 65),(R u63 (R u43 Z2394 43) 63),Z3564⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R Z1848 u116 116),(R (R (R Z2618 u19 19) u49 49) u59 59),Z3749⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3950,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1400,(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1571,Z2332,Z3339⟩,⟨⟨(R Z894 u81 81),Z4156,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1722,(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨(R u121 Z1261 121),(R u6 Z1909 6),Z2650,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3859,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R Z1318 u122 122),Z1952,Z2770⟩,⟨⟨(R Z468 u76 76),(R Z3988 u29 29),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1477,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z686,Z4075,Z686,Z686⟩,Z1614,Z2359,Z3417⟩,⟨Z979,Z1778,Z2484,Z3656⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1365,(R u71 Z1999 71),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1512,(R Z2270 u107 107),(R Z3206 u122 122)⟩,⟨⟨(R u71 Z727 71),Z4099,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1630,Z2379,Z3470⟩,⟨(R u70 Z1102 70),(R Z1823 u44 44),Z2574,Z3718⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1384,(R u120 Z2049 120),(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z612,Z4032,Z612,Z612⟩,Z1532,Z2310,Z3306⟩,⟨⟨Z769,Z4133,Z769,Z769⟩,(R u65 Z1685 65),(R u63 (R u43 Z2399 43) 63),Z3570⟩,⟨(R u120 Z1196 120),Z1852,Z2633,Z3760⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3958,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1406,Z2126,Z3052⟩,⟨⟨(R u6 Z648 6),Z4052,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1584 u127 127),Z2336,Z3353⟩,⟨Z931,Z1730,Z2464,Z3615⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u6 Z1918 6),Z2657,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
