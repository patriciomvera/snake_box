import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1040443) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 15301640197) (lf 55528894275619) (lf 55528894275619)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 1433745) (lf 3178765) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3408183) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 16643981366) (lf 132503030849709) (lf 132503030849709)) (lf 5436465223) (lf 132506789388457)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 188022797295686) (lf 140203907735783))) (node (node (node (lf 303109) (lf 139104060407996) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 1450129) (lf 3195157) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 10200989720) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 169328817643540) (lf 119860189937736) (lf 169328817643540) (lf 169328817643540)) (lf 16040845519) (lf 15906463915)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 999917328870719638) (lf 62129856716849))) (node (node (node (lf 40134926082057) (lf 141304359002361) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 14630838362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670172896167501956) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 3244321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 116559507521576) (lf 15906250925) (lf 15906250925)) (lf 1486237360290619458) (lf 130307497435301)) (node (node (lf 119307280490633) (lf 3457357) (lf 119307280490633) (lf 119307280490633)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 8855446076609906966672) (lf 13429788193594314162220)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 136903762026649) (lf 141303419347153))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 1333088032240467976) (lf 10201735192) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 15033860148) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228358203) (lf 15302656100) (lf 4228358203) (lf 4228358203)) (lf 186922681532436) (lf 139104127590605)) (node (node (lf 1335331) (lf 12080021509) (lf 1335331) (lf 1335331)) (lf 139650796044446) (lf 122610379350219) (lf 3080313)))) (node (node (node (node (lf 1335429) (lf 8389501021) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 16107044869) (lf 55528894341157) (lf 55528894341157)) (lf 14161633475) (lf 68725718556701)) (node (node (lf 1695879) (lf 3293453) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 15302008932) (lf 1400875) (lf 1400875)) (lf 1477224663142154248) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 116560715481146) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989319) (lf 136905372803273)) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (node (lf 4094124085) (lf 139654889193596) (lf 4094124085) (lf 4094124085)) (lf 122610110882003) (lf 140203907735727))) (node (node (node (lf 1351813) (lf 8523735103) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 1812111379) (lf 3227927) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447603) (lf 131954818023496) (lf 103916265447603) (lf 103916265447603)) (lf 62127843418185) (lf 130857723052202)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 119311441764505) (lf 13577312605488510795824))) (node (node (node (lf 110512261243017) (lf 141304358969569) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 15301927012) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 29139004465171) (lf 3178789) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980291) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 170428463505430) (lf 126458199326806) (lf 170428463505430) (lf 170428463505430)) (lf 14295916739) (lf 16175177933)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 136903761928345) (lf 9445818464107210014928))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 12080783412) (lf 101716705222823) (lf 101716705222823)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3244381) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559987) (lf 16913268860) (lf 105016045559987) (lf 105016045559987)) (lf 117112149942421) (lf 69826572574823)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 4228358177) (lf 121510733373595) (lf 141303956054201)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 55530236715075) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 3244303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 16107315312) (lf 102815948431523) (lf 102815948431523)) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 87421443301523) (lf 3277117) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 14027448519) (lf 9150666052579048063176)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 122609976631495) (lf 17114718415))) (node (node (node (lf 188423) (lf 141304358887615) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 10403094675) (lf 3490073) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 131951596797976) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769540) (lf 195720318328900)) (node (node (lf 1261025489527668744) (lf 3375433) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103915996995733) (lf 117661971955796) (lf 103915996995733) (lf 103915996995733)) (lf 132505178595529) (lf 68727060930661)) (node (node (lf 6375858207) (lf 3506553) (lf 6375858207) (lf 6375858207)) (lf 1135011022429913260) (lf 136903762043081) (lf 132507192107241))) (node (node (node (lf 237585) (lf 141304224686305) (lf 237585) (lf 237585)) (node (lf 1035923583082487942) (lf 16107233392) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630151012419) (lf 123710025195735)) (node (node (lf 46731190542357) (lf 3162407) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (lf 14698537163) (lf 196819964190790)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614280873) (lf 139652339056726) (lf 136901614280873) (lf 136901614280873)) (lf 14430134419) (lf 15906676909)) (node (node (lf 88521357631641) (lf 1106053) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 9150562459341049888920) (lf 9445818464106941382832))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168319113) (lf 12483436602) (lf 101716168319113) (lf 101716168319113)) (lf 8486430125394151096454) (lf 9371954918371161194702)) (node (node (lf 7822122132367603810436) (lf 3211569) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 13422362678) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217476) (lf 69826572574767)) (node (node (lf 12013854883) (lf 14227767301) (lf 12013854883) (lf 12013854883)) (lf 175926021685296) (lf 120410684874907) (lf 140754200232120)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831452) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 1187847) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 401425) (lf 3358995) (lf 401425) (lf 401425)) (node (lf 11745452195) (lf 16912621692) (lf 11745452195) (lf 11745452195)) (lf 128107668906183) (lf 141302345474209)) (node (node (lf 711652314142883974) (lf 3408193) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 138550948364346) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 8389107765) (lf 8191327264458147414166) (lf 9372026984762097385646))) (node (node (node (lf 1237127) (lf 140754603065534) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 14228185172) (lf 30239724199971) (lf 30239724199971)) (lf 7822338331541218279556) (lf 9298154428528259072156)) (node (node (lf 12013723795) (lf 3244315) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 1603340847750348836)) (node (node (lf 119307280507017) (lf 3490121) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353741) (lf 68727060930605)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 136904298930389) (lf 132507192074449))) (node (node (node (lf 368669) (lf 1157564759124345056) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 98531217785703672605851654) (lf 123710025162959)) (node (node (lf 83418980732527781374738436) (lf 3326247) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 3408215) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136351858458792) (lf 131956025983066) (lf 136351858458792) (lf 136351858458792)) (lf 1744981) (lf 132507057823949)) (node (node (lf 725166411895472272) (lf 10200743941) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 6376104027) (lf 2039929))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 14228267092) (lf 128105521225897) (lf 128105521225897)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 1835062) (lf 7583703085) (lf 7583703085)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 2214830107) (lf 3391845) (lf 2214830107) (lf 2214830107)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (lf 990909030104334484) (lf 16175194343)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 175925887369248) (lf 990912328639266970) (lf 1040509))))) (node (node (node (node (node (lf 548899) (lf 745531) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 15301910628) (lf 29140078370853) (lf 29140078370853)) (lf 14161584323) (lf 51133398294557)) (node (node (lf 1695889) (lf 3195149) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 1835025) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142154308) (lf 123710025212065)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 16912449590) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 136904835899593)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (node (lf 846779546229620890) (lf 139654083887216) (lf 846779546229620890) (lf 846779546229620890)) (lf 188022797295638) (lf 132507192058063))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 123709890928845)) (node (node (lf 1712273) (lf 3227925) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3359043) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 15034024008) (lf 169328347742228) (lf 169328347742228)) (lf 8781650092566125297862) (lf 16040681643)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 123709622509781) (lf 62129722499121))) (node (node (node (lf 79790579942186610048679940) (lf 141304359002353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 1835015) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 52232909938719)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 101715631349897) (lf 3178833) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 119861129461846) (lf 846777897163456660) (lf 846777897163456660)) (lf 8855446076609772716176) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 136904298930377) (lf 141303419347121))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 1333091880732508168) (lf 11274616849) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3506473) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 127558852591782)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341803) (lf 15436873830) (lf 4228341803) (lf 4228341803)) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 2617548835) (lf 12080685108) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 122610379350171) (lf 3080313)))) (node (node (node (node (lf 1597573) (lf 8389500989) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 945866985711370435) (lf 12839352759550854397980)) (node (node (lf 1433759) (lf 3326221) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 15435874321) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1477224663142137864) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (node (lf 1080961229026295952) (lf 117660227125306) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7449731143) (lf 136905372803241)) (node (node (lf 10537361557) (lf 3506535) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 119311441748167) (lf 17114718439))) (node (node (node (lf 1613957) (lf 8523604031) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 442375) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 15033630744) (lf 7315267629) (lf 7315267629)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 1261025489527685140) (lf 3342661) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (lf 12396576851988690042896) (lf 15839346858)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 123709622509769) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 141304358904033) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (lf 56630151028807) (lf 12913148743045081579550)) (node (node (lf 46731190509587) (lf 3195173) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 14698520779) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 170427993604118) (lf 131955757547606) (lf 170427993604118) (lf 170427993604118)) (lf 14295916691) (lf 16175177901)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 9150593986187843240136) (lf 9445818464107210014896))) (node (node (node (lf 1417373) (lf 3293443) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 442385) (lf 101716168335497) (lf 101716168335497)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3277149) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 17047486590) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 122610245066955) (lf 136904835801273)))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 46734412128323) (lf 123709890977997)) (node (node (lf 1187857) (lf 3260687) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 16643981329) (lf 11611234467) (lf 11611234467)) (lf 110514274869385) (lf 141302345474265)) (node (node (lf 118207768879251) (lf 3309887) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 118211661586583) (lf 17114718383))) (node (node (node (lf 319495) (lf 141304358756543) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 13422362631) (lf 30239724216359) (lf 30239724216359)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 12013707411) (lf 3522841) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 136349643374616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 195720318328868)) (node (node (lf 101715094462613) (lf 3408201) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447589) (lf 119860995244116) (lf 103916265447589) (lf 103916265447589)) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 10805829787) (lf 3539321) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 119311441666201) (lf 141303419363565))) (node (node (node (lf 368657) (lf 141303956250849) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 16643981319) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 139649252048936) (lf 7449485359) (lf 7449485359)) (lf 14698504387) (lf 196819964190758)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 15034171482) (lf 136901614280857) (lf 136901614280857)) (lf 14698569923) (lf 16980484301)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672815) (lf 9150593986187843141784) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 13422362641) (lf 128105521160357) (lf 128105521160357)) (lf 8486466154191170060422) (lf 8265145767599913156766)) (node (node (lf 7822230218758660702340) (lf 3375413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719401) (lf 14227767350) (lf 3288719401) (lf 3288719401)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 8117540287063797563540) (lf 69826438291535)) (node (node (lf 12013887651) (lf 14228168788) (lf 12013887651) (lf 12013887651)) (lf 175926021685280) (lf 999920078253867210) (lf 136904768684216)))) (node (node (node (node (lf 1089541) (lf 140754468831420) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 663569) (lf 3391763) (lf 663569) (lf 663569)) (node (lf 12550791339) (lf 17046683665) (lf 12550791339) (lf 12550791339)) (lf 119310502125705) (lf 141302345441489)) (node (node (lf 963853893275631750) (lf 3440961) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 9150666052578913616040)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (lf 8389107757) (lf 999917878962176150) (lf 1974385))) (node (node (node (lf 1368199) (lf 140754602934462) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 14362001415) (lf 56628003266595) (lf 56628003266595)) (lf 8412634141899923931268) (lf 9298167940976408625308)) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 11274731560) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 119309428007063) (lf 3539273) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571364) (lf 131955623329876) (lf 846777897163571364) (lf 846777897163571364)) (lf 132506252353737) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3342715) (lf 10671579287) (lf 10671579287)) (lf 4228341815) (lf 123709622493337) (lf 132507192074417))) (node (node (node (lf 630829) (lf 1157564758855909600) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 17046683655) (lf 26940786663433) (lf 26940786663433)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 86321931657363) (lf 3375401) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 10404369013426501156891) (lf 3424599) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 136351858458776) (lf 136354072559706) (lf 136351858458776) (lf 136351858458776)) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 1008894837821505680) (lf 10201636888) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866527) (lf 6376087579) (lf 3080313))) (node (node (node (lf 647215) (lf 3178761) (lf 647215) (lf 647215)) (node (lf 128105521160329) (lf 14362001425) (lf 128105521160329) (lf 128105521160329)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 30238247673875) (lf 3506485) (lf 30238247673875) (lf 30238247673875)) (node (lf 7583703081) (lf 15301640246) (lf 7583703081) (lf 7583703081)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 4093878299) (lf 3424613) (lf 4093878299) (lf 4093878299)) (node (lf 102816351084699) (lf 138553901154406) (lf 102816351084699) (lf 102816351084699)) (lf 990910679573102740) (lf 17114734831)) (node (node (lf 55528088969251) (lf 14630821978) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 999919527894007962) (lf 1024091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1702429936700833850) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15435874309) (lf 55528357437477) (lf 55528357437477)) (lf 13624729795) (lf 68725718605901)) (node (node (lf 1302663) (lf 3244301) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 1835153) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101424440460528091144) (lf 123710025179345)) (node (node (lf 30238650327059) (lf 3473719) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030833321) (lf 17046683702) (lf 132503030833321) (lf 132503030833321)) (lf 7449747535) (lf 136904835899561)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (node (lf 855786745484361882) (lf 138555109113976) (lf 855786745484361882) (lf 855786745484361882)) (lf 188022327394326) (lf 132507192058031))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 112713432342723) (lf 139103322218709)) (node (node (lf 1204243) (lf 3277077) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 109961363914776) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 13745439023113) (lf 3391811) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387141674136010772) (lf 125357748158536) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1712209) (lf 15973843146)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 119311441764553) (lf 1657386792662171728))) (node (node (node (lf 79791760533807327459983364) (lf 141304359002337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 1835143) (lf 96218610196643) (lf 96218610196643)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3293473) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 13893214411) (lf 129757943210148)) (node (node (lf 119307817394313) (lf 3211601) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307581975) (lf 15034138710) (lf 34638307581975) (lf 34638307581975)) (lf 14430150867) (lf 16175177957)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 4228309023) (lf 123709622395033) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 1333091880732491784) (lf 11275477032) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 117110136283283) (lf 3522857) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341787) (lf 16107962480) (lf 4228341787) (lf 4228341787)) (lf 121510330785989) (lf 9298240007367613317292)) (node (node (lf 2885984291) (lf 442373) (lf 2885984291) (lf 2885984291)) (lf 139650795946142) (lf 121510733439179) (lf 141303956185305)))) (node (node (node (node (lf 1204359) (lf 8389369917) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 12839492372788973043740)) (node (node (lf 1695903) (lf 3162383) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 84022336846697872777953286) (lf 3391803) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961228892078224) (lf 119859250413626) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7449862223) (lf 132506789159081)) (node (node (lf 12684861595) (lf 3539303) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 122610110881991) (lf 16040911055))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1105974) (lf 1368103) (lf 1368103)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 1234000593027235859) (lf 3375385) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 119311039013001) (lf 1876069)) (node (node (lf 1261021641035644936) (lf 3162439) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973740181) (lf 138551887888456) (lf 101716973740181) (lf 101716973740181)) (lf 12396716465226540220432) (lf 15973564586)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 136904298930391) (lf 1657386792661942320))) (node (node (node (lf 7379382255801213173892) (lf 141304224751857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 15436144742) (lf 783718705347707014) (lf 783718705347707014)) (lf 56630687899719) (lf 12913288357382577569822)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 131952670539816) (lf 3288719403) (lf 3288719403)) (lf 120410416439491) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973036613654) (lf 136353804124246) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14698602707) (lf 16980484325)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 34638576148527) (lf 8265118743802991411352) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 1187894) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 117110136348821) (lf 3391789) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 3342685) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 12013838499) (lf 13422362629) (lf 12013838499) (lf 12013838499)) (lf 4094042145) (lf 122610245066907) (lf 140754200363224)))) (node (node (node (node (lf 1597587) (lf 141304224653501) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 55530505150531) (lf 139103322218715)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 12550774955) (lf 16644186232) (lf 12550774955) (lf 12550774955)) (lf 119311039013063) (lf 123709890961569)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 131953878499386) (lf 12550824099) (lf 12550824099)) (lf 16040730831) (lf 8855486620552901755048)) (node (node (lf 14832378013) (lf 3162479) (lf 14832378013) (lf 14832378013)) (lf 4094074925) (lf 122609976533143) (lf 140203773452495))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 13422878792) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 9298167940976811344028)) (node (node (lf 14161191059) (lf 3162395) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 195719848296484)) (node (node (lf 101715631349911) (lf 3424585) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447573) (lf 15034122324) (lf 103916265447573) (lf 103916265447573)) (lf 123709085556937) (lf 62129722662957)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 136903762043033) (lf 132507192107185))) (node (node (node (lf 630801) (lf 1157564759124410608) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 16644104312) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 12080037940) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 196819494158374)) (node (node (lf 50029725442067) (lf 3539285) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614182553) (lf 125358956118106) (lf 136901614182553) (lf 136901614182553)) (lf 14698569875) (lf 16980484269)) (node (node (lf 123705863954585) (lf 1089553) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 9150593986187708924056) (lf 1728691))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 128104447385737) (lf 13422960712) (lf 128104447385737) (lf 128104447385737)) (lf 8486466157489772093574) (lf 9371954918371161194654)) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 14362001462) (lf 7583703087) (lf 7583703087)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 981886983952621714) (lf 3514795) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911276715) (lf 139653278580836) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 801734203301724323) (lf 14362001413) (lf 801734203301724323) (lf 801734203301724323)) (lf 1441185969645944864) (lf 999920078253867162) (lf 1153058409375531192)))) (node (node (node (node (lf 73733) (lf 140754468700348) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 1187977) (lf 3522835) (lf 1187977) (lf 1187977)) (node (lf 12550758563) (lf 17046839422) (lf 12550758563) (lf 12550758563)) (lf 128106595147913) (lf 141302345441441)) (node (node (lf 963857191877664902) (lf 3473729) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661720085) (lf 116561655005256) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 16040960203)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107741) (lf 972895731106496662) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 1153061708313116862) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 14362402902) (lf 56628540137507) (lf 56628540137507)) (lf 8412670170696942895236) (lf 1826911)) (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 130307766132901)) (node (node (lf 88520954912905) (lf 3162443) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 8265082710607389065360) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 136903762026697) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 1157563659344281824) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 17046757502) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 136351858360472) (lf 138553095848026) (lf 136351858360472) (lf 136351858360472)) (lf 186923151433796) (lf 139104396091597)) (node (node (lf 1008894837821472912) (lf 11274616837) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015844126878) (lf 12765570287955624935450) (lf 3080313))) (node (node (node (lf 9961593105864873607174) (lf 3211529) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 40136939708425) (lf 123710025212121)) (node (node (lf 47830433718291) (lf 3522869) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 15435874358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844221098) (lf 139653412798566) (lf 855787295844221098) (lf 855787295844221098)) (lf 1761367) (lf 16175194319)) (node (node (lf 29140078338083) (lf 1835013) (lf 29140078338083) (lf 29140078338083)) (lf 1450199766641705027) (lf 1810525) (lf 1024059))))) (node (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (lf 14161600707) (lf 68725718556749)) (node (node (lf 1433735) (lf 3260685) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 15301640209) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477220814650114056) (lf 141302345490649)) (node (node (lf 47830836371475) (lf 3506487) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 109963645616186) (lf 797232803100295312) (lf 797232803100295312)) (lf 5302214727) (lf 128108474212521)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 1540282755446259734) (lf 140203907735759))) (node (node (node (lf 1220741) (lf 8523735135) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 1543675923) (lf 3162391) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 119310502109321) (lf 9445746397716005126304)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387141674136010772) (lf 126457259802696) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62127843434569) (lf 15973843114)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 136903762043093) (lf 1657386792662171696))) (node (node (node (lf 79791760605864921497911300) (lf 141304358969585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 56629748359235) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3359011) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 15033761832) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3260753) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 170428463505446) (lf 125358687682646) (lf 170428463505446) (lf 170428463505446)) (lf 14698586323) (lf 16980517101)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341879) (lf 136904298930329) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 12080021521) (lf 92919941079177) (lf 92919941079177)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114947140) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 3195229) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584834534455803985946) (lf 16644833400) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 121510330785941) (lf 1957999)) (node (node (lf 1306066984232058915) (lf 1089590) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4228358193) (lf 121510733439131) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692867) (lf 12839492372788972978204)) (node (node (lf 1695919) (lf 3211535) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 16107044881) (lf 11745468587) (lf 11745468587)) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 15033909306) (lf 12550840499) (lf 12550840499)) (lf 14027448523) (lf 136904835670185)) (node (node (lf 14832345243) (lf 3178861) (lf 14832345243) (lf 14832345243)) (lf 8389107771) (lf 122610110881943) (lf 16040911023))) (node (node (node (lf 73735) (lf 141304358887647) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 12482723847) (lf 30239321546787) (lf 30239321546787)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 10134659219) (lf 3424537) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 128107132035209) (lf 59930162274341)) (node (node (lf 1261025489527685128) (lf 3227975) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996995749) (lf 139651399532616) (lf 103915996995749) (lf 103915996995749)) (lf 123709085573321) (lf 1941613)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 123709622509721) (lf 1657386792527724592))) (node (node (node (lf 7379454313395251101828) (lf 141304224751841) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035920284480454790) (lf 16107044871) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 47834057990211) (lf 12913288357382309134366)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 136350717116456) (lf 3288719399) (lf 3288719399)) (lf 13893198019) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973658265) (lf 138552827412566) (lf 101716973658265) (lf 101716973658265)) (lf 14430134467) (lf 15906676941)) (node (node (lf 10625473221738958618640) (lf 1089543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576148511) (lf 9150593986187843240088) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 12482723857) (lf 101716705222821) (lf 101716705222821)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 6641530511650192507012) (lf 3178801) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 12482723894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3162463) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916399648939) (lf 131956697071716) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 11476983971) (lf 13422862408) (lf 11476983971) (lf 11476983971)) (lf 1441185969645944864) (lf 122610245001371) (lf 140754200363192)))) (node (node (node (node (lf 1597603) (lf 141304224522429) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 16912449553) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035271) (lf 141302345474257)) (node (node (lf 118208171532435) (lf 3375425) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 4094074909) (lf 999917878962176198) (lf 140203773452463))) (node (node (node (lf 1122439) (lf 140754603065566) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 14227767303) (lf 56628540153895) (lf 56628540153895)) (lf 125908377247941) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 101715094462601) (lf 3457353) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (lf 132505178579145) (lf 68727060930637)) (node (node (lf 12819112095) (lf 3195259) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 123709622493385) (lf 141303419363561))) (node (node (node (lf 368645) (lf 1157564759124410592) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 16912449543) (lf 26940786663461) (lf 26940786663461)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 83417800140907063963435012) (lf 3309863) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 10404224882845128286226) (lf 3359063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716906541208) (lf 126458467762266) (lf 101716906541208) (lf 101716906541208)) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 123705863938201) (lf 1187973) (lf 123705863938201) (lf 123705863938201)) (lf 96114251522628260181950494) (lf 1794139) (lf 1720498))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 101716705222793) (lf 14227767313) (lf 101716705222793) (lf 101716705222793)) (lf 8486466157489704943750) (lf 9371954918371161129118)) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 14630469686) (lf 3288703017) (lf 3288703017)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 131956831289446) (lf 105015911276699) (lf 105015911276699)) (lf 972894631594852500) (lf 13503584176538181550126)) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (lf 175926021586976) (lf 999920078253801626) (lf 1153058409375531192)))) (node (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 1319057) (lf 3178773) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 92369177608216) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013061) (lf 141302345375905)) (node (node (lf 963857191810515078) (lf 3522881) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 169328817643556) (lf 117661166649416) (lf 169328817643556) (lf 169328817643556)) (lf 16040714439) (lf 16040960171)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (lf 95509714816837451367415836) (lf 999917878962077846) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 14630469639) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 52232909938767)) (node (node (lf 14161240211) (lf 3211553) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (lf 1486237360290627659) (lf 128108474179749)) (node (node (lf 101715631349909) (lf 3244363) (lf 101715631349909) (lf 101715631349909)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 8855378520966094717072) (lf 13429734148748914294828)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 119311307448473) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 1333091880732508196) (lf 10200743953) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 130857454854310)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (lf 186923151433748) (lf 139104396091565)) (node (node (lf 1008894837687255184) (lf 11275378728) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139650796044462) (lf 122610379350227) (lf 3080313))) (node (node (node (lf 1302673) (lf 3227913) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120453641) (lf 123710025212113)) (node (node (lf 30238650343447) (lf 3359031) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 16107044918) (lf 97318524526761) (lf 97318524526761)) (lf 1695823) (lf 132506789388489)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (node (lf 855787295844221082) (lf 136355548954736) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641372183) (lf 16175194287)) (node (node (lf 55528357404707) (lf 1835141) (lf 55528357404707) (lf 55528357404707)) (lf 13356277955) (lf 51133398294605) (lf 1040475))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe65228a8511322f7c5ee85fb16a61ffc5b587fb16d22fac2fe829d052a27fc3b3871f17861e2c1ed8b6306fe0c5c40d801910822d9c3ed89a7135221e44378983129a1b44221840b081a13dc038862f17eb157459a4beb97c2208438f883e97bb2f7c44c829b053a0a545ee8b530ffe1fec5b58b6917ea2fac5fc883310392fe644c8295053a0a6c5ee8b530ff62da45ef87ff16d62fd4392874d16c21cbc31e8a85148a27fc1bf8839062e210400c8b670fba269c4d4887910de255c4bc86b1081a102c221851d012219bc5fbc58116892fd638f882f10352fae392881310722f861ba87d697bb2a1452289ff0bf22fa45b587f916d22f74310807097bf226414d829d150a29144ff837317be2dac5f08b690ff62d4c5ec85fb17d319ac334809097c32f7c5b5889906d60dbc1c3829d052a2a144ff83a9074a2f440388be10fad2f9e43788f506412f963bd883897c3135c5708a85148a27fc5cd8725168a1d9c5e1878b033e2d8c5f08819107617f431684f70c7a2cd45f38b670fbe2f944d480cd10de25342af4be795c227fc52189fd17da2d845f88b2317d623cc47d887910ea260c5f489530da6114c57c823d047e2f9c0028bf3819a157a5f8c44d083a2fa42ae8bef90f2252a5f6c6c90d861c141114beb863e0c840fb80d30d922aac5b085c9040e1fc41aa8ac697cf2a0c521885f10c621844328881111e01f422a8be7063e23cc43c8be992ae16025f3ca8313fa07dc3648b6104121b4402e898301aa21e4479832097cb2d145418a4313fa1f7c4d389a910f221bc4ab898311ea1604369831f08aa114c0f18be497c327fc5228b9b168a2a0c52189fd10822d9c3ef89a7135221e4437898311ea1b4c368831f0642115422981e317c200640528be5800a218c57c8be390ca08fc5d04be183ee2a0c52189fd0a92100c59a86c901aa03345b08bb1800a08245d84bdf91320dcc14e8295150a29144ff87f90ffe2da45a983a900e22f7630f85f917b315542a980189777187c038489991322a1452289ff17762dac5ec8bc30e5a2f741c18381062a0c5c5e9801897bb29145428bbb16d62f645e1872d0e4e22644ff8bd1179a2da43fd8b5309a202441ec8bc907092f665dd8b6b11322a1452289ff07b60e041c287d5062a0c5c00c8bcd0e562f445b487fb16a619ac2fd4bd187522eaa5e6ca8513fe134c2648b530ff62da41d483a700e12eee44c8a85148a27fc3fc87ff16d22d4c5dd84d3178e0e0c5e4c315062e00625e3c7f916d20ea45e34bbb8e562eac1d4862107061f542fc4899950a29144ff8899031a2eec0b58bc517862dac3fc8bc716d22eac3954bc58e4e1cb416384ef00e12eee44c818d150a27fc5a98bc90ff62eea44cca8513fe22640b6831702c22d4c1be87fb179a2da45d5872691332a1452289ff113205ac0b28bc500320c541be8bcd0e4e1cb45d584d116d202443fc8bd091332f645b389ff148a2d4c3fd8b691132006418a837d07722f343938af90e5e1d345b087dd134e26a443c886f11fe25e41a38bcb0d6522665ee8171031e062c0bb8b530ff62da45ec8b6702a622641be8bcd17a61cb244cc3fb1506290c4fe87d5061e208457c8ae10e5e1d345b087dd134e26a443c886f113225e435986b1040208242068579166a107c20e805d16462204430885f000a033405680f9021203ec5a28aab08ba16cc2ce4bdd96a61fec5b487ff16d62f645b389ff148a054c5428a83148627f40cf815d07b606fc0dd8bab06fa1cac39387d5062a0c3c25e87670f16208457c801915c22d8c2fe84ed07f6100420286330b421f745a289a710f222644b189830bba1b4c368863f0afe08f411f844d00fa2c8c447886510c6001405680c501862aac5edc5bf0aed2f664ff8a4517b20c541bb8019178a2d4c5ea87ff0ff606fc5b58bcf16d12f165428a4513fe05ac0b28bb509a62eac3968b690ff22f125ecc9ff148a2a141be81bd179a1c9c39684ef17a600645ea816509a201c404882c517af0ba40fa4bd596a605c43ff87fb031e2dac5b4884110392f4e5428a4509a6133c5a980910ffe2f461ec8b6a979b06f45428a4513fe0bb404887910a362dac39587f90ffe2da45a9816517552f265a987fb16d21ffc5b5872b150a29144ff838706da06341b883a7074a01c457084c9098a2f240b381bf00321c9c3b3878b16c62f345b38bcf908220ea5e6c7dd134e26a443c886f130623d4369831f179708b40fb81f497932d4c3ff8b6b150a291404887930e4d2f1e54289ff0ff21ffc5b48b53074e132c0384bc596d62f0e3c9879101212f064dc88be977f223c5dec05d10ca220a5ddcbab16d12ee643080cd176f217c0024bb589a61caa5d9c0051763017442f89b511012ebe4d38bad938a23fa5d5c7550ea601c25d4c4d10cd217ca5d3c4650b2d116e22d88c7899a102a0f3cb61014a2a0c52189fd0fb6269c43c88c711fe255c4c185830b02040c08584531556200c58781e7174b08f411f8ba3800a01f443189b9111d079e0528a83148627f41a386d305b201f4447886510c600140f381f704022b841d280dd06812e86447807c973f21c44e04b9d88021c925cdc54f0aa200625ccc2470dc52e5e0728576972b10bc2bb4b938faa15242a580eb00322e46108833e971f03ac2bb4b8d843e1b1a5c5c0270162062c0b7807f00e1) (q (ReplayFast.packedGroup 6 0x17d25e6c28d07012f0e1ed83d90121258e3c38843106d249e4bc8899937e26a2432c10b02122e9240fc3470da60ace48281e793462622083c81f16d62a1452288990536079c04883db124e2da44328b35020e258c5a282b316c21c8c390883f10722fa44208b670fbe26a443788f5178620841c38bcd074a135457084eb063e2f1e0fb86c89787207c5b58a85148a226414d81e701220f6c0838723107e18f4432892716d2258c41c8841168a2d9c3ef89a710f2255c2c18bdf038606e40df8b3505662d84390829d052a27fc2fe88170aba157c1bf840d01860c3c36486c315f2088c081827304ea051c55541e7924e2da44328b35103e2dac44c810712c62d141598b610e461c8414e8295150a29144ff84c50a2e133c03880190752058418b882110360dfc3eb85fd03ce06540cc8841077202ec5b38af90aba1f7c20689a70d921b0c43c88ff06920d1c081822d15561b9c5b18237158e09cc13a814692c71c8c14d829d150a29144ff8b9b1106024428b84cf0a32168400c88ed81721f5a441c3db0cde20fa432c92716d2041c44c8295150a27fc43284ed0c5e01c2432c92716d222640838721053a29144ff8821179a0dbc00c885f8a961f5a40fc92716d2041c44c829b053a0a545428a4513fe1ffc5e38b5309a613442658bd900320244038816d062e18845ee42b3950a291444c829b020e0a544ff892716d20acc1d48071098a02440cf84ed09ae0a745e68019014a0e94570836b070e1c8c5418a4313fa207c41f88410c7a2d9c3ef89a7135226ac43c886f10e2255c47a891b0b061604190831f01aa034c100820900ba2204441886110ca217c44688a7117e001408681cf089e0fcc1e1807c8567249c5b48899020e1c84410857d124e2da444c81070e460a6c14e8295150a29144ff8a83148627f42fe84ed03ce01c40bb82b307720f6c0488bd315f213fc28b8519003220dc052884110862d9c5b2855d0fbe105c20f89a7178621e439a88ff00ba0d1c440822d10c21b9c42f8b63047a0012159c899020e249c5b48295150a27fc2768071031e18845a9817703ce17f439184bd05360a241af8a45150627f441c837f107e2104421830f0c7a14645b38b6515c202442af855d0fbe067c066841f134e26a443c886f12c623b42ee8157116a2184440805d0e6a0e5410482f90565249e083889905360a7414a8a85148a27fc3fc87fb16d62d4c26984d109962f6400c809100e2249c0b6831707b6066c1bf41e79132041c391829b052a2a1452289ff09da01c43108b530ffe2dac5ef8839106e0f6c0f34bdf929a21bc4d487df10822d9a5eec37f038a17d2493c10711320a6c14e8a85148a27fc3fc87fb16d62d4c2698be90032223e0b685f4903f226408387230e420a6c4478b69103e0dac5e3883916d5223e5428a450ff21fec5b58b5317d220da0f3c5190121041e44c829b053a0a541448a85148a27fc5ef8bdd0faa2e6c5ec8b4516a61ffc3fd8b6b16d2223c392872f17561d4c3a6874716c22d94083837f07b6024457c8c05003202d42a58b3503ce2c8c2a1841d0d6225dc4be887910e6255c4a88c010bfa176440e85811066110c29141e7966a13fc1dc8b6102ee1cbc3fd8b690ffe2dac5a28bfb0bfa176440e884116ce1f7c0f389a916c621bc2318979124e105c3584bfb966a2d843978bfb102621040ce8b6703921f7c4d489ab10de21c44a689791236157c35983f303ee0c746034bfb966a13fc5b08b45106e18f428e8bfb16ce2f0c3f08417181726bc604c6b117ff21cc4be4bfb96c227fc5fd8bff0e1e1acc5638225040e301e1a08ae0980b13fc1dc8177168a1f541fd8549080e2cd4493881d106e17f40cc863d17862fec5ff86b10d6610740fb8b2306821c3c5708207158d2ffe4bb897d10f221cc47f895118022ffc5914c0382060d22600c41d0ab92ffe37b870f16c62b1c5fec237068d2fee36e87ed16c62fec4bb887911fe255c1a485810206113455585c916452fee35886b3083a07dc59183410b922b84555810317df034c5f1c5830abe2f565f7895697872d145418a4313fa2d9c3f089a7135221e443788ff12f20d241a386b30212042c11681e3000a1b9c4318be316c5249e1dc8a83148627f441988410a462d9c29287df134e26a44d5887910de21c447f8979133e0d241a386b10d661ebc08481e3083e0be45d9410793fe291444c829d17ba2f645a987fb16d2223c392874716ca1d345b08a85175605dc39787ff16d62e6c5a287d517be0a6c5418a4313fa0de405f815d031620fc00c8bd5012218f41fd854916ce13fc59a87df134e26a44d5887910de21c44ab8979133e16042c186b10d66107420f81f706822b84100820900ba2204441886110ca217c446892d128a001422c852b020e1e943b6807c911f27fc5228899053a2f745ec8b530ff62da43ff8b6b17362d143ea8bdf052a2a145418a4313fa1d9c38f8bc30ef61e2c410881b033e0f6c5b28b630bfa21041bf8b67017e05743ef801900e2269c4d489ab07f6152426b887910de21c459a8983129a267c2ae855f0da61b44226845515f208f411f807d111a223c43088651102249c4a18863084614ac00287a501961cd402e4bf989f61c925eec89917ba2fae1bd87d697bb2fe444c8bdf17ba17ec5a987ff16d61fec5b48beb17f6204c41b4bfb8e4a) (ReplayFast.packedGroup 6 0x1a9a6b1c0d30abd358620e86b0976f320c358486190c22eda6afc44d0b0135763ed80d31362356e644855e9ab3034c1904d57883a1ac4640855c99931534664493d936a24f21d9c40109d610fa1d8c3b300d60ec26aac5470be9354e40e881b0c5e33ea68bc5391a2d354605c81189a8f13d427886c29a831e1469ec24b0dbd33365ef84d4996313dc21c4cab99562c8c2d68b1e995716c42e18b4498bb13dc21f4c3d8f0a1f425ddc09f014629f454285ad0d51279601c803d0b4228f24eec041026126ae3108bba926f171435448e188c61b7235bc9ab13ca31744ee89ed195627d4010801d0fc226bc43988e104ca0bec5048023126e121c2218c3d140a098411686b70dcd32ae62e89e513da25e44ec80f90046007c00e87e3135226bc4378873129a24dc2438443199a16a46584b938ef21b724f2cc5d13562774010801d13ca1f844d7887311c20984132823705f6281450486f319561ade3c086b7142926ae62e8d4712f2276462e89e51a7a350462e897913b20d3c07c89d3139a006c69e89f101d62e4c0a585750aee07240ca84f700e21f8410d89ab067e0d0c438830f070e246c4f483bb07e5353e69e89f09a9b0b843e44d4b99da1f6a6a4c9a3126d351e4f08021003e322a6a2c30f0fad350e22186e69a8327c42dd89fc9a7f08b41a34c3d8046007461e4d3d8fbe32cc69dcc7b135134d61618070995732ac63ac22d0dbd3176506897913b2317463a4c938ed234a263ac021003e34d46498d3913c20c8c47a886f0fe223741aa89e518ea277269cc3530fe134d60118021003e34dc4f0832311f621d43f689531a6934de1a987ee98bb31745064d358b823332699c5b50fe534c63bd8c1098eb008400e8c749a5f27144bb4d2d85f60f1c1f8495b935a256a5eacbd50b01337e4e289569927171c4fe4c7599be098262ccc2b12ed25e662c8c748d6f008400f88010ff21ffc4f48a1113f2324c0118021074a1f7c4d4886f129a25e465989f10c362084397874d0d6e28025e0cbc112cd34ae3a388189a5311343684cb58a8e1f5a63ac9f501f232d463a8a0c9a4f1d14362496f936a25ba44bc97310db01f443688969a4b260c4e28930996b316407c8cb513e9348e0b685fa996b31744fe85ad196a28543ff89f919ff153467f4c5d98ba27f265ac9d3139a196c2cf87ed107620dc60986d9036e32d2690c3ff08e12e6e5cd87d69a3f0e944104d1d82da0e123acc75900e1239643b88e491bf26b446f4d1b8046008435a4d19886a1b0a68bc7590fa533ee3ae8cfa973f2e7c47b4d158ed21b42689c7690da5344667e88dc9a1f19b43ca88369a1b119436e4c999072326441d4d0b85d20242684c6f10fd9341e22186d09a0b340448c4d0390ea26c43ef4d01937e23d267fc6510b3533f64df897899f71d7c0384cf9975a236a458c975116133de67587dc99eb1c243f64cf388ca167a678c4310ae133be47f89c5122d33b643889aa916b26d445a4ceb935626b448d4ce98e1e31e2673c1c507c933962fe8ce3870e2072670c30f06fd22de4dc88b699bf008400e823704ca281417d86f11411337639886b299b7134c2fc4cd9874a0dfa66bc65f19a5335610f87070d89334e3c8883699a326bc0f386d2999f10dc0384ccd8ac227c2665c87311c133263318cc789a217ea662c42b0ae1330e3b1807099831e0441c4cbf935232f64df89bc9977270c4794cb98b4e1fca65bc8f510de23741304cb58b5a212432d86a90b36167c2a785110fda125c2384cb38046007c2b04cb18a8a1672657cbad11e532b62a285a30cb6166a655c021003a31241304c5f98be2382654c6670b41329e1a38ca598ae23fa64ec5471939328e44c831e99431dec41b4c9f89a617ea64ec6110be923f643b88fc993716b46194c998cde1e240484c758046007c63a4c978ac23256648894c9927322c4f04c9190de323e4d487de991b31c43ef4c8b8fc226a44df88f50645322643a8952990f213c3f84c8588861672641c561190325f44d1895098ff254c63ec97511f531ee4df894c98f30d443f94c7797fe23e263ac7e1135221bc4a6856113e227f42a285a30b36196c3288a150ffe27e2639c8451035312e625848698e3269c4e1c9c5138531be22186e298db1b4461589a698d71ad4493c9270fc131a64d58c67935a267a632c6650b41318e22586d098c324dc62fc9a3135d3176424884f142a1fe450848d5934a235262dc7790dbd316608189e4921721e44854c5790f231564d387e098a7008400f832298a3119461c4c4998922382627c4350975313637587ec927321d449c4c4b926e31264398c47935e1f82622c74d1035310e2de87ec988311542c0850d0da130fe23286e2925f26944974c3d889a121a61dc63f08aa160261cc5450b4a167244cc7e1113223d261bc5ad186b1bc4619c8530fd930c611b8323185f1b54616c8f3185727144c14c2989ee01c2613c41d0d6930960cd863709da13ec3954c239092171c3f84bdf89da2f7a610c5450b4e166a60fc6c70d8a13e43ad8070983b1b1c36284f90871304e28f8c1298371e5c28f809098330a743964c17848e1be43714c158ef21cb2609c2ed012130464238836981f134c14e8018981b08b40fa4c07852e0e12602c4ef0bf12fee17d8237040e1b4c5f4c25f1306271446d4bdf89de20625e9c7d506e2))) (q (q (ReplayFast.packedGroup 6 0x157263ec8450d512eee18987d692af15142cb432f90de017c0318a850d26255c53e8bbb0b462a5431c86930bfa168c53c85ab14ea16bc5308db9065e2a225cdc21f0dde1b1a4a9c95318fa0c82197c74d0fbe35744d48a69137e0cbc4a6840d0ab90cbe4eb8a1d10361b241978219173536e620e8c95992a15724abca850d262a0443785fd1c0e2a542dc85c70b8629e45308a751c222a2420e855d129627144ab89831c5a2a743208db89c5b20dc3b38e2b8f1634a45464e25820636dc1e38875069138465408e13150a1a4c031805f1c0e2a542dc863910de20ec1dc85c714c229e42fe8e1114e229b47128a691c530e946224e278026005c2ab4e258206034c2af8e238692387e5d6894a9c2321bc41d808100fe0d7c1ee4e07950a1a4c43785fd1c22386c53c8a6d1502190454e86430c7e1f7c4d489af134e26fc4d189c5129a262447f89570abe157470f8e069c431bbc3614e1f9c3e0ee441e87671c4215fc1a286d69c43286404989d30b0a11342298a750b8a29840638ba50695387e1a48a190126274c2bf810314c2171453a840f10ca1b5270ec34910ca0d1a448c89100f9386e5408a850c4a383a70cc1031c2f11342c24e1598da1f6a708ca811c22384e3ff8a9c9c232a14349886f0bfa1f7c4d489af134e26fc4d189c5129a26844ab85811c22189453c855d081a38542e28a75083a113423d8a89151a20dc3b3877b15221eb43d2872f0d861bbc7094e15934e27144ab8bd49c270bec5324e119502383e3fd8a989c0f2a34701c78b106d36ee4218ca0997f1d9c3e74bd9994a0d222f3ca990bce381a5e4c545174d179e2f38831143a275c5e485e518322f625e4c86f143a275c3eb8bc906ee327a438c4b314e9179e437806300be380c2f38841108e212441f86370c76151c54c886f0bfa2874031806113ae32fc1be8bc9061e3824534872f0eca0e642178811138221c447b8321063e030c0fb85770fca1b1a65fca1d13ae1c7c3eb8e091791179e7018cbf06fe36ec2f387d6997f2a541878a69150a211454c83991c0e28744eb8bc910de17f4704872f0fb632fc4084e0d81f20d22704c7d509a62ed41bd85fa9c07018402f88171c060c3c1db4e03902e380c70487d700c6017c31c8a1d13ae2f642f38e0b853a0e12704ca990c22381e3fd8a809c0b1cc43584e03902e018c02f863b196a18da700c723070937fe3bd883e9bfb1dec42e4dbb9b761f5a6fdc0c3064137e64ae887390e6262436a4def8a921f5a437cdef10de2a643fd8a810caa2a126fac98910e624141a34ded846e0d2a437cded10de020c03f861b0c4a19ca6f6cded1bdf37bc6fa4df7938a266a6facdf1153137ce3cc87249be31fe454e4c9181d605424decc91137937be437808300fe186c31286769bdb196c5424c8581f232126f5c3870e5e206a6f4c3b91071379e2218d9e9bb3030c6ec4de1877237843d34de581f216726f1c3b91bc31d9c41c4ddf81ca0d026eec35d067d376e1ac80eb06b9376620685769b5f081c3594d2f9a5e23fa437c06300be21bc6d7865b0cca18ca6d7cdaf1509375e2da8d389bab1cbc3584dd39856252a6e8c4650dee16c425c4dcf8b621fca6e6c0d3064536d611b86d29b5f2a7443786510ffe2a026adc3471392240e4d68902930f26b44c34be3840e236e18f8c77184d21e63a3881a90eb257c4ba890690df2a1453c8a7d0c7a17f404f809d0cfa21d446d8a950fbe269c4d4887910de255c4a6855f018605245eacdb914c1236e041807f00c6017c46d86810cf2210431d48db8fe221d453e8a790c7a17f404f809d150a1a0446d8a6917c629840a48355018629943f68a7914fa2f5454482070646356c47d4bd58e061bac53a8a8d089a2f542af4be391b636bc53448db86a60d445368a6114ca040c2c1895712ba21e443988db129626243f68be314ea01046da8c01151136d637586fd151a2a4411b8bef85f6098a5f1c0a3013a1bdc54682370aba1b542068443096521d654280f914fa18f46da8a790bfa18f43408be314d203e453e887517de298243ac0f914fa027c04e807f143a29b408f80af02a20d545328dcd120e21d44af85829b9b0d2c1a4823707720f1c5468a9d1b971e2c41c4be3813e027403f8a1d17c6372c54a811d06a605426e5c0f91b6629f25f1c0f914fa030c5f14dc999be269a6e3c9a71b8b21e44ab8db89b87257c08183bb10ea241c1a44dc1992a157a6dfc10314d936f63f08a949b7701fc02f80bf02e136e65368db78206160a6daca951b67160c681cd0312bd36c604f809d00fe28740a480bb023d36be069855f14da252c0818dad90f2255c2c14d9d9b3a0c826d5c3a507b936a605180a10ef6369e3a387ce9b4b0bec3d34da3870e0c7a6d0c6550d4d367e3b386d09b3b337c4794d9b8aaa05ba6ccc767106d365e1c388209b2b0d443f74d93924e1aca6c8c6151039363e421881a923f210c40c487790ee247a6c6c44d0da9362e20d86b09b13040c6c3c3bb0691361642888189b071cbc4104d81846e1b526bfcbaf069135f61888313003135ee20f86b09af323fc4e288ac98cf319c4574d778b0a11f40964d75839a033c09548639372218a5dfcbbf00f935ce22185849ae3040c2c24d6f855a0a9c1fc4d6d81a615826b5c38907e535a61c4831e9acf07dc39786b29103220402e4d658c7a) (ReplayFast.packedGroup 6 0x9c07a430781420c1a185c0a106150c36050830c83b3027c0ec41dd813e0772025c0370095077e04f81de809b00dc0264c13807a304a08cc0390231047601c811c823700e408d425180760942126c03b0499047e01c811e887300ac21c40f7804e03da184c0a1061108ae014822a83b7027c0ed424f8076093a129c03b04a510fe015843e887700ac21d444180561102114c029045108960148224844f00a411342238052088a758c0271d610ece01583b29de71c143f94ef182062f62777c2b506113bb60cd863b1dd701bc1db4ee989a217ca773c4d10e553b9623686e69dc713443924ee18f9614543e94edf89a21e343924edd89a2148a76dc54d0b2d3b6631e86a29daf01240a84c6f845a31ba76ac7210bf126b618f88f7935a23da769c21d0d893b463a7872509d61b0a767c1bf06fd3b363a4874b00e13b2e5d5881a9d930a541be488d911a01f2763c65b10753b1636783469d870b6416b83469d830a54164488980ba25c44444ebf8faa0dfa75ec7cb09ea1f4275dc103069621d42c34eb9997a256275bc22d01f20d2a431c86300090b4616882cf068d3ad614d837c925326e44944eb38e1e1fba3fac70f0b921fd2758c0b1031603d2757c1eb04513ab60f881ef06f93aae02485c9029d3aa60818aa69d4f012425d4ea58f1620fa751c767107d3a8611e86d29d3f14d43514e9d853a0df274dc3871d3307dc18f4e1b862e386a74bc45d0b2d3a56332883e9d2714942594df78e0a1fba4c1cdf71305373e3878dce9d2310cc3614e8f870a0df40c68bc49d1b1cbc3d74e8b8e5e1c9a3acc75b0eb124b64da892c9d13151c30d881d1aaa3a1e2f982c7031a2f7c03843e18382071461043df87c2022c1ef4e85889a1f6c6e485869cfb18bc31680709cf718a431580709cef14042c04e3d80da01bc1d74dab867e0cec0cb80f0983b30746d4c02b0d8d279627a853c92c727944b18085010e28a46d48dab0e8e363a6d4c84717c9369e1dd834699331c2c6ca496392c636a44238c991c7a0b7c3c488471b5220dc32d896319ea39f473b8da69c7b36a44b180910cde34c26fac2130d89207e11b881e978708dc6fa86d093cb3a144b1884719ea36a42be831b1cf619942a6883b106e27945e187890122070471e4e8592c636a442387811c8a342437888390cde16343728d0b8076342a73dc9631b52211c3a3877b1b1e20e473d836b17861ca40088ccc9d071e241ec883892c719b44b14e8186061e243e84e7f804e00ac2bb4cf58b6233d273dcda9108e20dc41c865b0cda19bc73d87ed0b620f7416f8e7d8f961f443ae853c9cf7211c6d48839106e19b4337865b0e1239dc1ee82df1b4d39e62a285a70ae939de3df853d09e620626d4c8471b5139ce1038c591b5d392e52a80909c7b38f42d04c77831a17e2446c9b51119316663b831e981f1b4462c86b0929b009c0cb8cfa91ff009c015857880c32a347398a9d065e384c54c805f152a21bc03089d7143a018c2fe8e4b0eca39dc3088a790fb626a44d387fd137e2714538894d11fe1e2c2af87270e4a20fc061837506f2179460783b9018238345364e778f1639d642e88369c972a347398a9d1c262a6443787811c9539ce7098e5e932b26d44ca4e7184060e5418f4e6f877220fa640c55d19021ad2736ce410b0131f6420883680bf0cbc63e805e9cd7211c3f6405f865e396c02f4e6785f61eba438c0a3013a110c226887093130cdc363497d85f61eb202fca991c8e399c546886f0146027c02f80630bfa29e431d8e610d52171c2e18a6114ea11344be8a9113121b443b38769106e2a724c4c989134625746df858492fb2a34226897d1512028c05086fd0e8a1f4a4bec0a3014210742ae894b129a25444e289bf1346260c499897d0da2121c726876700822a44532870b0fa139a62f287d69ccf2a14197886f0c2a2a647338df0929f26b44a74e679092380a731c8411c0525ee4d6897a915f26b44574e47865e31f47318e47152a29f402f80630b4e16b431d4e63865e396c7314e6587e633bc1a44e6390de391c54a8a990146027c02f80630c761aa4730c8491be124d64d689349c8f391c53e4bc98b4a2f2272fc7f91531242649089089cbb212c6504e4b906e1ff47254e47865e391c72dc6111509396605e816e9cab1d347044e47865e31f453c8e4700be018c54c863b0b5e39545304e57802a11ac08c85a09cab0cbc2a6886f00fe017c7288a691caa0c3c1898d7d02de327a72ac32f1ca715343eb4e518fb626a447ac9bf11ea034c727c399064139363988d609c931d9c3934e479c262a644378e471c922a343ed89a7138a23fc07c8a6d1c9a37c26bec9d7143a35f43eb4e4d8f163932724ca6d1c8e03e47098a99065e153443785970ff22a743ee89a71c9227143b388ff1c9b20fc1dc83489c97179c5384e49888631b2723c32f0a9a21bc2cd4e1b816e0dfa709c32f18fb1854542463987720fda197c86f0146027c02f806315020cbc70d86330c7231f47094e4590861e0441b4e438b021b44720c1e712b938fe051809d143a020c25c84bb084e11da62bcc57130538f62388015002e38ee18c87d69c7305245304e37848e1b7a71ac6eb0dbd38ce116834d14d938c668185809c5f11ac2cb4e2d878e29b2627c0a3013a313a4d0c9a31341384642786a89c0f103464a4d3b9a76)) (q (ReplayFast.packedGroup 6 0x26aa7ddc6f31a193ee6440841310c53ede4008b6a9f6b07bc14f4fb38e9a1b127d8c5c91f453ebe4a9855e84b3096436a4fad812a02641324fab85a60b5c12f4fa9819a3702209c4130ab93e9e20e86b89f4b16c47a84fa38e061fb27d0c6c914053e7e3a68a029f3b1d3440c4f9b8b923d427ccc2930e4d0e461c88f9781aa0c827cac011001a00ea7c9c04104c53dae36386c303d23daa7c8c7451f153e3e3a886c89f1b01042454f8b8dd21b127c4c74d16e93e1e3a68a889f0b081c6514f8399fa3a2610386b89d0f207440c8e870be931de30d88190e9a186c40e8819058e151c47f8e8918ee065c0388bdf0bf202c478b4c77858e151c30d88ff0aea15e42de84f9087601c42008c769f0317fc7a34f7f96c61da45b24f7d8e9a1b22657ccaf1e853dee3178baa9ef31d0402e89929eef169c3f64f759516292c5df4f73840e376667e8d010d6a37641914f71846a08c45d14f6f87120c827b6c6c70d863dae16282229ed3351c29e4f678e9a3d9c73e88189ecf1d8c40d82c305721b24393872b085e146c6664f6590362f7c3194f63881a07dc3634633833618ca7b0c01703d230727afc2fb07e13d7637e87ec9eb7147c2374f598dd61b727abc0e90af53d5627288809ea70eec5824f518dee1fb27a7cda310352a065408011001a003c4a34a1d85f628727a6c7df16b53d2e400880316bd3d2639788189e8f107c2ae4f458f162d227a1c38914793d0640087ff16193cfe5b58b530c822d1279ec28f0e513cee336866f00213ce6289851d09713cde1dd838f07e13cd614e8e8e9e67127c25287cc9e6306fc0b84f2f80820992796c4370d913cae17382eb03e93ca612586e69e4f3b343924f25811e1464791c72d144a0a7a790c6f30db93c7e28e851908153c7601e80390b3904760e1811c9e37147423b4f19811a147408c859c9e2f06fc0b74da9805236a25c5c00b14a22e2a78acad316fa36045824f138ce2148433b808b03861e6436c859c9e2314843cc8675811619e2338c675011a19c2787c089010a19e2786c7b70f7a1c92785c7fd1e131fe458d4f07886212ca782c42709653c0e0e1811e9e030c443eb404f813a013a5c5c547085e134c2bc8725144a17e43a78b8a9dff001c00483189dfb2aa40818af69df7005c0f984d50e593be62bb81990ae1217e189885e94a321bc30c8a509def1fec3fe8b0c9ddf0ad43934eaf880210ac52c4a4d80260c4c5264e578dbe1b9c24c871a99df00a4013834294bb00f401d86e694b31c94512876494ab1b24510c1eb144129462f0861d144a01c2526c0e5067e0cf41618224949322040d1888c948b151c26984cb0bc210ec2b84a418dee1fca51ec207063d28e61dd83f0946b151c2178a3189a6102a516c5bd14531c0c3f94a258e4a0aec3964a21856e088a50ec3bb046e286e1a38a1399de0fc24fdc54f1cad00665058018938b27dc4e249bf93e626fa4ddc9e7137526e650989b8936f27fc4db49b5941e26d24d2ca171349268e4f789a2932f278c4cb497593b625d24b8ca0712e1259e501896692cb277c4b2495f93d6257a4a3c9fb128d02464eb80909283275c4a0492593aa249201bc025006d00b64e7802c922b006c48a49d180523aba4e6c2db1ddd013e012804e80970094025404d804a0132022c0950089010e04a8042808f02540234045805e0112021c02f0085011e017804681232744048401180220242007c00f0121003600680908033294400c49c5947a00624dfca39003126ee51680189373296400c49b7948a00624daca550031269652e8018934728d400c4997945200624baca21003125c6526801892cf292400c4965944a00624afca310031251e52080189283287400c492594360062043c087003102160428018807b00f400c403b8076006201bc037003100b60168018922b273400c40898112006201cc0390031017648a805c91b3245446c407d92e201f2002c971000923164b888c4910f265c443486b932e21aa434c99710d1248e4cb894690cf269443348cd934a2332454c9a51151228e4d288a290ff269443f480593722012490c9b912cd232e4dc88ca914326e445048e7936a239a468c9b511a1229e4da88a687fb26fc1fe40ad937e02b2486c9bf12c922ce4df890c91272714449488b9242222a44ec9211165226e4ba895e89cf268c2734805936e201244ac9bb1009139e4a084e687fb24941fe489392460ff2056c89b0159222e44e80ac80fb225403e4887912601f202ec88b00b92216442805c90d7221c02e400590d60012434c8690009219e433800490cb00c44324ba580662e9277ac7df16cd395e0088e568feb0d543fa4eab86aa3aaa66cc30f19b1306e01e8c1a821f00c408742fd81320bf20e7c097039d036600f80d884170084105420d80420832086c0310219090e0198242848300cc1204457806a115a22cc03508b1108e01184228843008c210452b813614aa022c01d0089010e00e80428a5b026c2964047803a011a06bc01f01ad3abe15b8eae9ddf028477749e581462792690c03d1a4132c60158cb098bb00ac62e4d518072354223bc03d08ed11be01e846e88e700f42394475807a11d2238c03d08e110f6015843c809f00dc02745438146150a29ec0a30a79150605185408a7f028c29f40ef804e03ba079c02701e503c601380f081eb) (ReplayFast.packedGroup 6 0xc3c3fe89ea8cff27fc4fb800b0012001c427867f21a61fc42e389751376207486c89e3061e27ac8598801142d43661c387d511fe27cc0058009000e0c6c6ce83190c7a2f4c86c89470c82285a869c9ff109e19fc40e838710321cbc3ea88ff13e627dc0058009000e0ca44cb89e721a618f486f8a031b3a276c1aa90e39ce625926cec0d31b3a36da83fc20705f641fc48d83f0a1a7001c00489ff109e19fc40e83290632002c8698bd3128d434e004800713fe213c33f881d06520c6486c90ea8cff27fc42789f7001600240038615128e439c86989a30b863d44871802b004a002c33f8f1b0965438e87190e921d71ffc50b50e993ce20ec86c83b91dfe42d41a989daa1c7190450b90d921c3200c4f550d393fe18944f989f7109e001c00580090c2a251c86f8a030bfa10742ae894b175a337c86987ed0b8e19f44ba90e10c82285c41d83b91806279a869c9f713fe18944f9800721ce437c50185fd004e00943f590d30c7a1a0c87189db1e060522869d0e70bfa27dc4ff862513e6213c003800b001218544a390df140610748698a070df225942ae895117fe1ac4640872f040e206c19489e2a1a710742ae894b185611345f886d10c82434a873c9f713fe18944f980070016002430a89470bfa213c03480290fe2171c2e1867d12ea27bc86e90e30c82285c86c90b2a1cb0e2484d50e3883a15744a58cdf21c3002c00480071b6e26ea86fc00b00d200a43568f9f20094376501874d2009436e37b846ea1b3210441d8c7d21af0bb41ed90d58f220242869c767106e285a868c731003131fe63f855ca19f002c00480070e161c244b28be313dd43365f9820904020354865c41f2193105c5d950c78056002c004800700521ff44af830f132e0e643fc8811142e1cbc42386c900321cc450150c58e5e1cc47d050c38a3217e2860c1bd07b942fe4f1830f12bd42f61dc8793107142ee3ea85a71cfd42ce4f589e70016002400383bb216618f485a90b9938a42de32d89fea16b040c1a48907113636da859c9e713d60eec42087f118fa27fc2d685c313ee27bc0818349120e226c6b8844d0f16281a0efc1df03b21a24858c1b7107542be0dc81da8e7b1cf41cd8810a057168c81550ad8ea21d3c03850ab81d60cf2854c38706810fae11b8103089a01046b8895d12c2332c44e890904c604bc1f5834ca14f1c2425d50a588a611545d150a387560eb40384c29903620641d583ad185134d640d88190d8a066c69a43e9929625545d6889d06920fa409550a1874e0ea473e807109f2206284fcc770c36207440c83a7075213e403850938586424a84ec1650bf1426e06989530ac1426629d84b8a12f0ffc23b50958a761aaa849c18d076d42461a48be797ce2402847c37f05720e12846c3991ce5422e1c78a1ca1131e94843cc690fb942160d986a2a107087c36250818692419c1e2888ca0ff25ec3594a458a8e40f43088fe90bea29142fc50458c4a206440e82c7208a01c427a907d8d421aac0dc81d8a08b064c0cb9044a0f7041c4018b0ea0f31ff483bc107161d41d6542800f001a26da5d8c201176141ce01a8bbd20d141c62d18570a0df0e4c3008faea0db19b43ca883ea0d706ec08c50698a1206c45d0506786920b541a55065888a1612831c0c5064126b61cc89ac999f15d42bb819b199d41863838049096d417e007801100714176013802b0af5416e2ce851d1a41416628f8d20a0af026c04a848b14e5415605780eea0a7214440e50518c4a18445ae504f81a63f42826c0cd10cd139e29484e6a09722744b050498e621eba823c7310f491cfe444873e815722d40555045909e18942bd86ab0d4a144c27887ed094214fa821ce790aee188c820c491207f0ffc21d503d8a8e18442ba503b912e192a467c34715fd231610681cf118a233a81cc5250d5140de1038260a06b026c04c87aca067027c0518e470d4d330e3b08cc2a0633eb41038a86a04f1064241486f90de409a817c027005627cc312857a90df027c051886f0d5540b6312902b8a8a15d2814c4d514b1409e04f80a30d51409601a80310b09408e295805d12912ee61918bb911014086265853ea03f3d0c5aa501d8b6e18442a38fc8974f16ac5d342d78fba2e12169c2d305ae098a118c2310da5406e20084eb087540662fa90179fd215e2801d003090540560a985faa027030c7e85011888a1602807c0c30af140362a3861b0ae9402e2d28574a0133fac0e74a298b9228a2803c4eb0bf1401636286c90e0610e25cfcb9f06411cfe4c8873ea007337c49850018dd61fca520c5c914813ffe2d88ba69ffb0e247af4ffb8886102a7fcce791fd235527f6cfed0be53fde3a286c29feb1b247f9ca210e552f6607c8bd89fe30e1c6c14d43845a350a7f7c041090d3fb60df85f89fd7221c4614fe9831602c40774fe7831615e27f2c6ed1a193f8e3a688209fc3110c2444fdf808612227eec0e303393f6e11b8ca69fb313a429e4fd78832122a7eaca69001a004400789969ee33dc436941a98a8a15da055c1a9015605627e9c60b10d625aa7e8c89906413f3e00789649f9b003c4da42a583ca0a941454fcb814e160a4bcc01f003a25e40964fc9886a15c27e3c1f917653f1621785709bf737ec2ba4fc38a1616027dcc88d1f722e827e0c41f177d3efe573876915c93ef640e881b0ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3fc90b7137119f647b8be50d12321c01580270faa001c00580090b1e26fc2bc8e7f0f0e20dc33e89fe8b1f002c004800711ee265c2c7838710f30e6443c89b8a163081c6c94e65838a06fc1c04c8781223a0c77f468987b63bfa2c7c009000e002c47b89970cfe26d42c7904f12e9163e0048007001623dc4cb90bb142e019401380251cca1a244e285af0b1e051c85790b103b5163e2c78115190e20da344ce6500160024003867f136a019401380250fbe269c4d98bad19be21dc344814701f2160c31e883b07720d244f3468983920fcc1dc8689107539960038065004e00940a8814d036a076c08f8ec7077239944f350bb80160024003867f136a413c4ed89bb00160024003867f136a009c01283c70fbe269c4d98bad10ee0d241f980f90392051a732c027004a399247bc30f11ee33bc50b4e6582a205340e480f91cc942de3ea802b004e15e431289fe9e07280c778c7450d9133be40089ea91ef23dc85b8ca0990b33dc1f948f7994227dc47b89e700ca009c01280071e0632144ed814d028e1a2634490ae990f1e243c38090990b002c00480070cfe3bc44da48f793ce0c3c4f583b907a22f9450b467f91ee278c6428cef061e19fc0338065076a27fc2d68c86990b19fc87d8c849e331b7467ac6e30f0a093265fc237068e24044828cfd199635240f386b104c6122c369872f05e2149465f4c8593fe44043f388f713c6279c18789eb0776002c004800706a225941a98975065219fc85d89f30faa33d400c8f19140e313437b8a0313de010420e87fd137220742fe855d129625445d68d49069232142434f1991ee278c0058009000e0d444b291010fce279c18789eb077619fc11b8347120a079c68986d3142e1d9c85b883699eb19fc3ea800b19ea1bc478c51018016002400387ed13fe43de424884f142e43763fc89b899cb05440a6811503b523de0038009001623dc4dc8ce5109e27fa863c283050e0b741844ce58cfe339487d87ec99cb001c004800b11ee26e433f90bb00d200a486e90c713de19fc85d89f3083a001c004800b11ee26e487b90fd12ea034c67286b10e5e206440d85fd070e43fe4a9856299cb25fc4c08c8911fa0c846728562a1fb16d487cc3550fe143de86389ef0cfe42ec4f9841d000e002400588f71372259410390e712fe260464488fd063e0e1c86fc81d0bfa1572863c0070012002c47b89b90e061c3c37b8709140625944b88019040e431c4c08daf0e5e206c1c3831f13ce23e411b8ccb219f0bec12f50c791ca279c17d8c2f846e097a47bc00b0012001c47b8c2f13461c0c3878709140642364b2801920971cc48464c2f985e43d44ff4c2f985e1fc41cc867f217627cc8258a03083a23dc0058009000e433c00c8731218e1be44b2820718b23a22863c00b0012001c00c867f217627cc8258a03083a11e447b87151c9a0d544bf89751912034c87c504b985e23dc33f870513fe43d482587f09e333c642cd85971aa202342384f198faa002c0038f190cba11c46a8859ca0970c6c3ea89d70ff2285c763865b0b36165c41b8357022a304a6d4ccbd18630e644084c2fa1f619fa47bcda9140619fc85d89f3005600940058009000e412c2d884b70fda1fcc221846512e223dc06989db06aa25944f38207073208dc617831e91ef002c004800711ee25941038c31137523de33f90bb13e61f540058009000e0d541cc832111ee270486385fd0c02251c4ff86510bea41ac67f504b9b52280c33f90bb13e627bc20e904b11f223ec5ff8c8921be43dc4ef90f90fe643ee2d689fea1f319fc85d89f30faa002c004800706aa158c2fe8601128e27fc32885f50b5a41ac2cd50f79b52280c33f90bb13e627bc873c41d21c7081c35a50df93de36a4501867f217627cc0058009000e034c4ed85b50fe60d544b290b387322f8a825cda9140619fc85d89f3001600240038e4f01a6276c2da87f306aa25944eec399147919fe0058009000e27dc4ff867f1372437c4f990b3132e439c4ba904b1406438c505885313ba1fb42e189ef083a0e6484d49dd81a6002c00480070de21c24385897113de259410389dd0645412e0048007001642cc4cb89ff21be27cc873897501a627dc01580290d8e1c0c375870513de25c44b28041089a279c0818d71209604b24eec44d0082034c47c88f311f6352466f8c89116212246af855f13ba149431e85fd039243b635387e50d45438e0048007001642cc4cb89ff21be27cc87389750cfe26e487190ed213610744d185c30fda43d642490f2a1c7001c004800b0cfe26e439890b3132e27fc86f89f321ce25d487190ed800e002c004867f137242cc1cc8996a1c7002c0048007213610744d1870f21c5439e0048007001642cc4cb89ff21be27cc33f89b9004e00942e3839921da1fb4878801921ce07240a48f03023e070441d90f38ff2285a878c6fd219e280a873c9ff0b8e43b43f689f721ce279c0048007001642cc4cb867f13720e641aa896505f60fe448d88f7130e0c7c1038a030e061bac4f7897121df11346c050ed8012001c00590b3132e19fc4dc90e707320d544b289e713fe212442987e7142e00646d483c7140643a6398907ea1cf27fc2e38007004e00940a8814d03aa047a51cc2fb1471437e3ea85b91cfd436636e90d38dc61e3c12650b3800e0024005867f1372) (ReplayFast.packedGroup 6 0x2400389bf0b7240ba22cc92f08b123de5d6834a915719ac2f9467f82d638042fb464581a641ba2c7c237065333443ee427981a63dba0adc007001600240ad89ba830f17f42af417b8ede191c416415b91ee3bfc4d98877135231ec4ff910913e605ec880815a82ff0fdc0bf83f082f723dc4ff910913e626a467e858f005600a40bd8d7b001600240038279003200ac014872f0e663e820adc00b0012001c13c80190cfe26d447b89af1342269c5d68187217223fc77f834913fe43ac85b8347045a163c4ea89cf004a006c014886b110222ac4b5888d18e60bc417d89df04fa4434844872f02b6285c422883b10360da4194831882b723fc4ff910d00160024003867f136a23dc4d38bad1dfe0d24875910913e6270c2c7880702b620b440086470c8a257c087860f061e35744cb510d8b1e002c004800704f200643b3876f142e4316422883698e7061c4ff8eff0016002400388f7136621dc4d789a10b1e09e400c87ad0f5e0fc43b7872f070e31cc50b50b985ea3b0c3d641878016002400389ff221227cc47b89a7175a3bfc1a389b310ee26bc4d089a918f6163c13c8019005600a40c382f519de42e41f8872f13de0e1c3648821140617f4600418791fe002c004800711ee269c5d68eff069227fc875910913e642dc07c89b310ee26c445889a918f609e400c87d513aa273c00d910d138a166c86285ab12ea27bc294852717422ef40e680d107e604c40c384810ac5443647f88f7134e2eb477f834913fe43ac88489f3216e26cc43b8cdf135231ec4ea89cf003644048828881111a140c73b510589b613742ae5101a1e60fcc0c0817d0abd43ce0c381830abd43163ea90c4a1d703e43ea800b0012001c08580ff21e542fe2d9859aa17308b4033802500520b2c119823f0612277c50386fb05013fc67f883f0a16f3bfc0058009000e23dc4d9887704f2006417c90b707e13bfe47f858f07720f1c50b90bf107523fe47f8eff142e18f40058009000e19fc47b89a7175a09e40138025078e216c3ff83490d1e1a1c4a380f9220a054467f89751c4a27da47fc00b0012001c31e8279003223dc4d389c31dfe285c4d98877175a26bc4d089a919fa163c0ad87d513aa273c00d90b90e5e1d3450190eb11fe20744f98387078e33bc1a48347105a0fcc35986b10ede068c0f18417174543ae0058009000e163c77f8a170ffe251c30a89fea17318f447b89a713863bfc50b858f103242e439283c70ece20b277fc58f0012019c77f872f220243ac40c90b90e4a1cac3c9910b86de0a7a85cc00b00d242e2880c58f001601a440d8821105e1c9485cc5190bc2135277fc00b0012001c13c801913aa273c47b89af134e26cc4d08bad10ee44041dc83491dfe33bc3d387af07ee0fc428281a302fe223445e90b9039d3bfe01280290016002400388f7134e2eb41dc8347045a0bc413c801905f6277c13e8349038a42e44ed834f1dfe0f64048865f13fd42e60058009000e040c85c5101a1d6002c004800711ee269c66f8bad135e079c4d08279003220e43b387a705a227fc29087670c7a002c004800702b627544e7801b0cc2196c04889f70f2e160c2c0897102163a8485250eb8b1e42fe42289fea16f002c004800707160e5485f4cef85ea3b0c3d3458f93fe002c004800713721ff44af830f132e23dc4d48d01197a33f485b87d5005600a488489f30ff21fec50b89470caa0e6419088110ab617f435885f50be6280c1bb86c90e3a20fa1eac6551075056e0058009000e26ec0ad80fb13b6001c00580090212271407c800b0012001c3ea89ff0b5e166c67f865b21d6251a0bdcf7d1405056e4ff910913e6056c880858e82b723dc0058009000e269c5d683490772337c4d48d0118f626cc4ff910913e633bc50b83d107aa257c1878997019a222c2b08323064205ec156838717e6275400580090036001c2fe84e11102207445a89b90c02056a677c83b1d8e18f467751098016002400387d50056009c2bc86110c4a251c883c7fb137144060058009000e23dc4d48d012202285c42289b90776257c18789970732440e0668320a20327fc1e391010b1f163c1a451018faa009c012800b0012001c07c810901f627144ed85af0b361a3c0a450f3938a276c862c5af0b3542de0058009000e09e400c8f03805600a48624cef8b0627da13cc00b0012001c13c8cef137221444ff4cefa1e609e4643c84b13fd21e614d872684f342dc13c8a17107220dc0e2800b00d2321c32a865f10f1321e0038009001626da43cc09109aa1a26172872c8b1f2ebc47b4279805600a478188f7134e2eb44d78d49135233f443c89e7078e0d1c67789e7216e163c0058009000e19fc1ac868904f21c3437a89f313de25c420e86b10e5e1f3c29284830d9e321a43cc00b0012001c4dd800b000e002485b858f11ee269c5d691010dbe25c44d98877004a00a41e38347046e277c14082f107e20e1c881834f10f2265a881c67f2205441607c867f004e00940a4910386b633be1878ceea20308b44f390bb878e0d1a85bc8f70ef6285c3b389af134e079c4f38c870ece002c00480070ef21b444b84c8788862eb44e1800b0012001c3ea83c7069220b407c863d0afe16844e24be58ab60c8a47bc00b0012001c33f867d8fbe26d22c7c00b0012001c2c789bf0cfa285c344c00b0012)) (q (ReplayFast.packedGroup 6 0x34045d688771f2e1a540fe83c305a20fdc0e788bf118221fc2224695878a042c1a441fd93ce38044f9800b0012001c4da83e913b641a42e287e1135234047cb89a719be26bc6a489ef063627544e78027004a07f443e8ba1089216042c2850301f2042424184890832103c021825506b2051c34e86951f8e0c7c1c38399103a26e27e3c9d5139e006c1018fc683fb279c70089f30016002400389b507d2276c83485c50472285c3f089a91a023e5c4d38cdf135e35244f789d5139e006c222887b10fe223422485810b0a140c08484830832103c4428863072a07f418f4f97872e3e5a222c7e1135231ec4ea800b0012006c0038445070e0e641ca89b9177a211486f44458fc226a44d78d011a920c8418f80cd13aa273c00d844510c607e40fe80431fad11164ea801b081e11142ae8483090e137485b804284730fa44ed90690b8a27bc70089f30016002400389b513ce27544e783c70fbe26a44d389b318f62eb466f8877069244040858ff1221a08e41f983f1039e0b447f5423993ce1f7c4d38cdf221a001c004800b13522eb463d83c7136621dc880834902161fe44dc89d5139e006c1c3839504722e845de90df8832437a886c6471f4311242c04239872a0e1c00380090016279c3ef89a9134e270c5d68c7b078e26cc43b91010692042c3fc89b902120d1c4d78d4907d227544e7801b05a23b0c11c83f7105a073c2bf88bd117e31144308bbd14063e842094ff1800e002400587f913720c6c4f383c71c0227cc0058009000e26d43ef89a7175a0d2407c802707d2276c01290690d3a051c1ac82550d26042c4d98877138626bc6a489a1135231ec2e289ef10a200640bd910d05ea3fc4677510da20227544e7801b1742223443d88bd0086073c1f983951faf2ef48828fd6a0d338044f9800b0012001c4da89e70afa0fa44ed89d5139e009c012801b2192155c8348a17078e1f7c4d489a7136633f463d89c3175a21dc1a4910101f2042c0a481c907e60fdc1c38399072a0b444dc86151b22214488650698636279c0ad806700ca002c00480070caa41a41dc83bb107620fc4af8845076e0dfc1be816b21a941a61f489db0636019c0328027004a002c0048007221e21143ef89b9076e269c4d98399175a21dc1f9906903920522887c9e707d2276c01380250016002400387df134e26cc5d68877069203e40a481c907e60e1c1cc8d91137137266e48d5e9ad70eec6b550d585ce4352886c82100321cbc0bd8fe31742280c6bd8bbca193056c3eb506993ce15f40ad800b0012001c07c811f03760d240e083bb06fe257a700c3e913b6002c00480070ab216ec70089b920ba1844886502f804e0094003814d02a23d260da811e9aef1be43f943e993ce27fc6bb85fd000e002c00483e9136a3d244dc8e51137e40bc4fb8103073227544e7801b0fbe26a44d38d01175a337c831831f0692419c1a581e320ba16146db85b720d227bc8328862a05f00ac01385a30a8a15ca7a4c007001600244f383e9136a27fc6bb85fd1e920e5c1ca838713aa273c013801b103a20844228a17078e1f744d489a718f634045d68349068e040c07d89c5205627cc069832303c63e7c2b084e121913d264ea89cf004e002c004801b000e413c4df905d205616dc4fb87df13de040c4d489a71a022eb466f9063063e0d24833834b0b0a41946db81e310c641a26bbc0070012002c1f489b51aee35744f94d7793fe002c00480070056009c6bb89470a8e18442bc4d7793ce3d241e38a17000e002c00483bb12be0ee44ff8121063635dc2eb89ff000e056c032865f0cc23cc4048829b07093d264ff89e7205e1ffc50b8f490cb642d44fb502f93fe002c00480070c7a3d2450b8641138a168c4974f4993fe002c004800702420c6c6bbd1070ab2019c0328625205e211440e8837075e077c41d86a707b20f6c47fc51501210fa61f489fe8ac73cc404882e707090fa64f3800b0012001c2b189f702063d2442788ff01a60fa46ce8953064235dc31e85fd11f6268c45885c30256072435243e98ac627dc7a488ff01a6279c08190f107d2061a7a4c9e70ac627dc081800b0012001c4dc83991e9216e42e189f313de35de069909b064223cc47d8cdf116235da7a4c0070012002c4dc8399004e3d242fe8953137e40f4886c7fb128d43de385835692a7034c4a98d629e930e644f3856313ee040c01580270af627cc0698d9d064218f447988fb175a22c41a4812b078e072450b88490d49158e2d6892f13e6158c2fe80d302420c6c0058009000e43c41908f49140643dc87ac7f10fda1c141ab50f1801600240038387073226e4427881c9e9316b449789f30ac617f4090831b0016002400388f917fe3d2487889b89e9323e45ff8121109e1fc43f683570e1e27bc20e8f490d61158e00380090016158c4dc83990b5a0484069832111f22ffc878d0f521e144263988810a1e30e6418d800b0012001c3f887ed06ae43c4382870f0032280c72689ee8ac716b4090831b109e23fc3f887ed01a60d5c382870f140627bc20e856312a225545ff88fd0d6237ac1904d79825a35e41a550eb849a1b7a85cc24d0dcd42de1018bbca0df03fc1a44fa1883613742414f6f8fbe37242c24eff8c3639fe2a38578922321ac4884e01800e002c00489bf0b7640ba639c5a7125f151473f48ff8016) (ReplayFast.packedGroup 6 0x26d43ef89b310ee1b941f882ab07e6269c5d689af1a9201944f1815b004e00a44f787a30836137c245825b13be0cfc1a78975024e0d223d1c00b0012001c33e89b50dca27bc04887df136621dc1f983f10f46275c4df49ef93ce002c00480070cfa26d43ef89a7175a02441a349d793aa006c4eb8bbd11e2056c013802900ca278c19f802b0cfa0bdc16782fd04aa0d742dd89fe93af0bdc0e689ff0b76276a3d1c00b0012001c33e8db913691b9603289e302b6009c01490a8805727fc0058009000e19f44da809113ce0bdc03289e302b600ac0138029067e0d043f18387135226bc4d389b319fa35245d6887706920fc41f982fb13be0d3c4ba8103024e27142d185ab13e627bc3728a071736280c20e8d610f46122a372c2f700160024003867d136a1f8c4d48c7b13fe279c03289e30122269c5d6834902b6009c014833f06820e1c4d9887707e20bec4ef834f12ea040c4e285a313e60fcc09185ab13de03ec0e682f9068e08f40058009000e19f44da89d5139e006c6e0856109c2103c5d9409180ca278c0ad8027005242a4048467f805600a477840918122282c4f383c7142e0ee43bd8c87107102460058009000e19f44da89e700ca278c1dd895f13ae26e43ef89a9197a0f1c50b83b90dca17f43fd894713fe384441f815b0f221e4c33f80908dcb3c0c408467d8dca19f44ff46e58016002400382f71aca002c004800700ca278c0ad802700520cfc1a889650dca006417d835312ea0d041c389e7141f040c50983488dcb002c003800900ca278c0ad802700520cfc1a9897505ee1fa44f386e5142e0f1c3fc89b9141e27dc85a89ff0c82251c700c6151a551b96005800700120bdc3728d65a1f62712372c00b000e0024372897100ca278c0ad802700520cfc1a9897506a2259417b89e713fe170c1f589ee98e718f469846e58016001c004806513c6056c0138029067e0d4c4ba835112ca0bdc3f587e913ce00ac36387811406283c4fb810318e627fc2dc85c313e627bc20e8d65069a08b4372846f0cbe20da6b2c041120224144838c7b1a9222c444d855d1f1a04bc2c185fd0a4a338e0e48d6498e70ee46604a0fa1f60bda4ebc15b004e00a4497c3a50681158e4ba810306990bde4ff89e705ee0f1c50b8007001600242b18845109626e400c8f0300160024003867d136a1f7c4d48cbd135e079c03289e302b6009c0148341070e26844f383c7142e0f141e183b913aa273c00d88111c2217f441f905d0ece1e2c4f990890f4e25c4304860705f21b445de85011741158e17b89e7078e158c50b467d93ce0f1c50b88490ac50bde03289e302b6009c0058009000e00a433e8901120a240c4848cfd18f6079c48d89b30fbe283c19f834106a20d4c1c3896512ea0fcc1f882f305f60bdc0e581cd141627fc4eb88531a1225c47ae8a030daa31cc49789be98e727544e7801b0daa1b4c2858ba1177a107c35889eb89ca1572497c00b000e0024684897118e627dc22687ed0e12268a33ec00b0012001c497891b19da19f44f3834901f201944f1815b004e002c004800700520cfc1a98975020627144ff8cff128e441c03289e302b6009c0148341074a4382497c9e7068e24bc50789d713fd24be4f3834901f201944f1815b004e00940058009000e00a41a0838707e607240a487e312ea26a4081812318f6271449789f319c626e41d289eb21921534401894699c727fc003800b001227146718cff128d338e300855e93af01944f189e702b6009c0058009000e00a419f834106a20e1c4b283f1046e0bec5038c35141523fe1ca831f07d30a9c1f841fd84921b920d4c0cd1115019603289fe80d316a40d440678dea1b7a032c06700ca0c6c03483b711fe285c003800b001207f44e2865b07d2276c67189d713ce056c0058009000e0ee41dd895f06fa435441f4ce38b5e009c01281d5022a05224ebc007001600240fe89c511fe285c32d806913720fa44ed85af13ce275c3fd89470a9a33fc2cb80f9022a0d2448489b319c620dc6098ec699c71f7c4248a0e91ff001c004800b00d24372222cce307e501a68648069142e001c005800903fa27142a687ff128d08e617683e480d30fa44ed8007001600240fe89c50b5e279c32d8845106e20ec2b182ed00d226d411c8445026a045447f86a8888b16bc4eb8027004a05242cf81d5182508e64f383e913b6001c005800903fa27142d78027004a2f640a64069801600240038c2306aa01a44b241fd87d2276c4f3800b0012001c2be81fd0b8e40bc1aa89650472285c42484450ac601a400580070afa08e450b8e0102b619542ab87d68ac7279c0ad80650016002400383b9077620ec41c895f0cbe198432a85629c23056c032800b0012001c32f86610caa3cc404889471006257c460c29b07b20e12034c5c7109201a441b883b0ece0bb440f8a071a121e547a880910a7e0754708444583fa08e450b88490016002400389b90ffa1fec4af89470caa20dc86b883a8473002c004800721ba002c003857d1c0208e42ab90c8847307f442789e7078e002c004800707d2276c2be85c7205e0d544b2861521e220643978239068e08dc5038c4d1a12280c83f80188473213c30a881921e22404680831f040e3e7a0fece0113e6279c1f489db0016002400389b520d217144f78239142e1f844d489a71366))) (q (q (ReplayFast.packedGroup 6 0x3ef600390a09f57001c8514f9f800e417a661c00719853e5600390ac9d97001c7654d35800e34d2667c007199d3dee00390449d0f001c7434f67800e3ef279ac0071f293c9e0038f669e3b001c79a4087800e021a787c0071e1d3b360038f2694a3001c5284085800e021201cc0070071022600380888077001c01d4e8f800e3c7201ec007007929760038a5c9cfb001c73e4759800e1d6273dc0071cf536ae0038e8e9b43001c7664d65800e36aa6a9c0071aa533ee0038cfa9357001c4d54c1f800e307a5f6c00717d901c60038070978b001c5e24bab800e2eaa5e8c00717a1320e051809f1b412ece0cd818f07012536866855e8f83001c3ea803d006e2504641872f1ef63fac4b38bb31f3e3f1c2de89b51aca00643ed89a919fa3eac2bc84b5129a1f0440e4d65800e3fac4b3803d1f3e2ecc7e385bd136a320c39780371aca1f6c4d48cfd1f5612d427a8ff09f8f2ecc7e389b50b7226da7e3c0071ef63f1c40e87d519063fac817857900763e7c4b3872f010e00dc3ed89a919fa1acc0fb905d00d603b44cb8daf12ca0a043e18308a0bb001c641894117553f1e00387d51ef6320c7f5902f0af225048344f9f97663fac7bd8c830faa3f1c2de85c10fca40bc7cf881c9f8f001c5d98f7b19061f544a08fc7103a4174252857920d3065c5d5505d9ef63f1c40e8bb31fd6320c3ea89b70b7640bc7cfc579032e3e7a817c4f908753f1e4da8bb31fd6259c7e38687136d2ece0038c8312822eac64187d51ef615c47f5840d0aea259c3978197103a1ac45ff89af0fb62ecc4da4ff1800e3fac4b38c8301121f042a0884f0d163f1c4da4feb8e9a320a7e3c0070d5a1f547bd8c8312823f1c5d58753087615e42b8800700721f5401e85a10fb23dec0cb80e9031620742e985f5108a251c3ff89a49f8f1f547bd8c830e5e3f1c2b8840d1817302c3ef4fd799fa1ac27e3c5b7136d3eae20686b09acb001c356879b1ef6320c3ea803b010e00dc4a0881d070e0b1c50b8bab132e08a477881971aca15e47c284a5050225927cfc33101dd3dee0038c8312823dea641cc830c4a26da781c5bf029132ee00387d51e05320e40c8bb3000e021c4108f5519061f5404489b5197615e43958f5d89d613527aac2b922153bc615f83089acb1f542ba8cbb91323d52641c007103220846b28019010a3bc431e89b714261a1c4d2903d190638447aa8cbb10593d561c380c306620c844cb4f038b4e3c726b2cd65136d3bc63ea85f517a639ce0c6816e9c230f1c4dd4ddd85721caa6c5c7670dcd35963128d8499c70adc14f4c83800e359263ac18f02e1285e50b8c83136a1f740038c750e9a259c4a08bab075a1d4c3aa8747007a00dc04489a918f6338c2fe862f1cf606644df843f0a820cf41a0822504e6157425a841d1345338e003894119c62eaa50bc007134a25045d58085010e0f94400895f0ffe285c66c4ce3875a338c40e4c75800e25045d583ad061e257c63a881d19c620044d24d658ece1da452e897099c721144db4c75800e25043aa8c74990f0cf41a083510449320e003875512822eac1d68bb3103a31d673d89b69767213c4db4bb18c920f2c4164a1782ca251a509c8451031282e20f84171761281e2c285090b0508d611a8fab0da508162c18ce3025507ee10281fb1765280e103832293ff080419149f7820604aa4f9c5c31ea1275e06989d693df196c698468d8d1a12ca4f3c70b1865278e3c7887893bf141429549db908a20e24ebc41d1906439a4eac76718e9273e42788f18b861fb23d1c84510751b961ca8209064d19fe23885a08cfb040432185828ac70e24739452d8c2a206217bc4110d690bce320858284b7202464a415b8b7221243f840fb8be60246290872480cb1e44334883e80571e2c3734029907e1edc41d402787e221dc4aa40258fc626bc4d08da48037234c120400985aa0022005c1e3063d002616783f0800f00ac50580070cfe280a003c00b0012001c33e89b50056282c04889e700ca278c01280290fbe269c4d98bad10ee1b941f882f104b6268c47889f700361c342968287045a0d3c2b1401b8122002c00480070cfa26d417b87df136621dc37283f304b6268c47889f7134e2eb407d83f102b60aac66f89a918f6259401382f313e61e8c00d89db0b8a27fa00dc09113ce27544e7801b0206072c6db834d0b0a1424117888d1eaa3ee2478c2f70b5627fa07dc09113ce002c004800705ee0d2407d810913b616cc4e247a380160024003867d136a1f7c4d98877135231ec048910082b7002c003800904b6268c048867d136a1f7c4d988770dca0fc417889a919fa00ac50589ef045a14b44b282570d65009e33e82f700ca278c0ad8027005216fc6ee452d804a00a4386828084b7002c00480070cfa26d43ef89a919fa096c3d18d8b0a591e8e0058009000e19f44da86e504b602443ef89b310ee0fc44d48cfd054e1aca296c09100160024003867d136a1f7c4d988770dca0fc412d89ef059e0fcc4d48cfd0056275400d87a303022ef447889d705fa27cc12b8fa684b7002c00480070cfa26d404889e70fbe269c5d6834713aa277c272801b0122002c00480070cfa26d43ef89b310ee1b941f882ab07e606045de894511e226bc6a4802b059e275c17e89f304b6107424584870a0214b24efc09113ce002c00480070cfa) (ReplayFast.packedGroup 6 0x28c04f86a70c7a21bc53c91650b8a44aa8b2cdc5152a38fc70980a3013e1a9c31e8a611b8f371c3f0516388061f5a6e2c86f0b7229e42d68a7d0b8e29842e18a7522c21cbc051809f1c261a9c31e874d151210743588dc512ed45867098818a2bf384c41048c5813e384c0518ba30c7a1a8c4628a790b76168c3ef89a7175a298453e8a9d22bb29b48adc3c7180523165d18a911c262a747f1838714da0f1c3ef89a9134e26cc6808bad10ee0fc41f982f905f6069c1c386ad010201fc041880114e20e9485d8fd50016413c6518f971189456650c809307e20fcc88082f5201138b645e81ce97472a747168ba29c2718541974ba3953a384c5448c8d010201fc041882d10021ffc3b3874d14e22a0439287270c2a134c14e8fe312820dcc2aa85f50d0e19445d18a7ca2af2eb46014e139522020403f80831c261a1c3ed89a9135e269c67e8d4913862eb466f8a6d078e0f4c41687ff0ede0d2485d8a8101f2455c530810314fa16ac2d1854d14ea29e42d0841d1ac2110c3ce8482a2af286404989d30b5e17142dd8a7d14ea29e408581092022454c5d081e310c5360e1d28d829c27384c051809f010201fc04186a31746455653e86512279454e20e8c6aa2a30aac1f8514f908a20728a6c72f0f3e20841c383f0a2971d1c6c2514982da0e0a8a3c393064137266e487daa28b020403f80830c022a1432a8a80a26705b42fc512b94ea113420e85810d6240ce67e89589d6f16b44374e3f94fa196c8194dbf9d5a093205dc0bb11d901865d18a9d1c7e2a6454287d90afa313c6df835914ca2e8c54e80a3013e020403f808310de212c54882fb0fba26cc43b8f3714e201843518e5b8caa36c63fd8a808bcf030c6e04061861e1b3403085e70fae204c6d883370d8936fe2be8c4f17462a74040807f01060d3c7ea8dbf07322a6471fca85108a21ba71cc3b91a7d36fe3ee89a7175a26a468080a1013e0274651832103ee030c1408eb70291313e04f809d00fe44e25d1ca6d1c7e2a3471c8dbf0dd22a443778a652266313c53a8a190126274c08581090fc6269c4e18bad19be450c72d901122820f4c5d14e5b8fc626a463d913301f2027404f810314c20524061912b0bfa396c2af8a7887a70f4c3b8882ca28708bc85d514199be44326dfd133189e29d471f8a8900c21f6c4d48cfd18f636fa71ccc4f14ea38fc89987df135231ec67e8e39151201846dfcdbf14f22a24040807f0106018c3ff87f910022a0454c8a710a8e15c4206843b0d62100439785f90e560dcc4104dbf81f2027c04e841d0ac2030c0a48dbf14c138e671c8e5ea27f15247e2513b88de1b7271cc74d189e38fc546913301f21f7c4d78ccb1352340463d808100fe020c36186c5081a07dc89d8fd51c7229e489f80c30ade365c193513f810201fc041900d227b1ffc5404e39813e02742b080c301a638e289dc6c503ee1b0c20680f914ea027c04e806321060864532913b14f210e42b083ff01860524530804104c208b4371513b885e25042a580e50aea4034197513982a2053c057811ea267020403f80830fb6269c66f858305e644ac54091331509313e71f8c4f00c244ac3ed89a719be160c71f8c4f22721f6c4d38cdf135231ec67e80f9151a1bec532806122562a24051809f013a36fc53081492276103425984430b0144ee061808100fe020c2b08a7901d6438e8718fd4a27338fc62780612256028c04e84b9226b110c718512b8146027c31e86a31509313e71f8a8d014602743768c4f097212ec53c8443081a340c051809f0b0218f454286a31ee317f464a4e3f9432028c04e809313a644d43ed89a9135e269c63d81e71386337c895913714ea38fc53c85830b02110c229845510e212e420687070dfe15845328a911f961da441681ad1ee144de66f8d5e9c7f1b342be8e3f0dfe10d454888710ed2444289aca8500fe020404186411502027c31e80a30d4644ce30a8e5ea2572a24542912b10dd396e72d832ea26303ac2ba512b8fb61f648958e5ea25f12e484b84baa25b11dc2028724a257269c4e189af03ce26a467e80a3013e027470988510d462a4431e87691a2634544168443089a21c41e38a75081a12e435a81e3134e270c4d781e70d9a1ab450c80a3013e024c70988510d462a44389863d0ed2344c68a8255105a2ec422a83c900fa235c12051298e9e10b4392851f0815449e1d2830f06f94496415864ca2470664658801501e1448614e872aa2330cfc19d81972231447e187833b223b0e841d18070a2370c4419f833b0d8a1b1c0cb84f922330b1c038511790da26625ebc71d058a2f5c6d5511587b21e4c41f51138df231e2888cc2b0da1443e1a883530095442e2a285a70ae1441e2aa8553137543ee27d819b00e143c618790aaa1cf437c3158e7b19f643861d3881aa1bf207440c83a919f5435e5d583ad1039435629d85b70d41433637a90c984921b7a861ca6d001e003400889baa16f2f2462890b583860462856c611205542a658c8da71605428e01180210d711cfe6808cbd18f60e646188bf31946096c7cb82af1416138c39f50a181ca03b40b8509f8a8e430c6aa506994c2003c008800d12e9417e0cb80eea0bb3fc41a38349046e040c557504595722b9456a8ae7143a2b5a7f8cbfd16913fae2528cb098530be45df4007800e30a27e3c007213d)) (q (ReplayFast.packedGroup 6 0x29e42a2865110df1f5c050805f14f2033c04180631df60c5c2b88941101f10bc75743f58f321c9a197c05f14f221bc2d18a7d0b722a542dd8a610146027c05086a70c7a371a050c05f14f21844197405f819e2a6402f8df0812721dc1fc40618c0e10642ae405f80be04840678a990142212c4248a91152a36f403086090c02181c8a287db134e26cc5d68cdf10ee21c454680930b061614503844307ea06c4719802a87eb209450c864d0f1625bc41f83b907e9024e05080cf1532017c6de8849152a212c5488061228a1f6c4d98877134e337c30386090242024c4e9880f0ece3adc41f83b914da2864462886b1186073c1fb43f5819e2a6404989d3117a22040e7839b07e9286650c809313a6299617a8c28901f21c454680a1019e2a6402f8dbd10922a544258a91013e01842fe80a3228a1a8c2e28a750fb626cc43b89a719be26bc6a489a10c02181c30488250242024c4e9889711022214435896f10fe230c53285810892203c536c10b14d9203e0678a991432024c0e7888d05ea1e2c3d3883f101e0ee41fa4a65835e15fc3268527091225f402148978e720be43d348718142033c54c805f1b7a212454a884b1522027c03085fd0146451435185c514ea1f6c4d38cdf135e079c3008825089a357c2c281af0da228640498eb70eda3e1a030c0a100be36f44248a951afa103444b806110e22a32030ca6d0afa027c04e808100fe1f7c0308c4f134e370466f80c3029203e408f878b0b0a004c22186e704da093244bc05f1b7a35f40508849152a212c5488121019e2a6404989d30d0e171453a8419083a1f6c54489a9134e26cc63d8bad19be21dc2af8897151a1e2c41f83b914da440471f8a6505f60fc41fb83990736221443588a31186391e06b81cf034e3f2a71fc6ef1b8b34fc36f4dbd94fa16bc6414d7d8142212464a8a94912f02844248a9500be103444b8c8310e321c43ed4c838146027c53e8e470cb61a8a438c9a719be26a463d809f013a21c42af8585018603e40a448978142212454a805f0126274c2d785c50fb629f453a89a9135e269c226840f18f6079c66f85810b0a157c0d780a718821b545d28a6c8143017c0908a19013e027404989d310de38fc2e385c5152a29d444b80a1152232543ed840d083a103c4d489af134e2a2463d89a11a92079c5d68cdf0abe030c6418a8d089a357c2c280f9035e029c0a38a6d1afa1d9c36b8ea1046e2e94430852710f63f7a6beca910c7a29b45468a190126274c41e83b91afa1cbc2608e1c9afb1b0c36482730e31320e0678a99010201fc041878b1cb620da050c89700be21bc2e28a750ef6028244bc0cf1532028c04f85fd228a1a9a050c0a101461f3c3978d570e8a2a2202fc8971b7a397c54e8dc5019e2a64040807f0106017c6418db097ab1bac3f748979b8a2f5431e80a3013e1a9c1978a6d1afa29844d38cdf0bae2eb444b4bd5934e337c5ea8d7c9cbf033c72f51418de22e4a892c5530fad3f0e069839917ce456a7c3c86d12e61932797c1010c92160a75bc50d1f85223e2aa888e9c2708641a048979432024c44b4dc59afa29840678a991432024c6e287f9153a212454a87df134e2eb466f8a6d112f040c6db90671806281c0d888972249383e1dc8c0314d937160678e0e9afb033c54c8a7d1afa2a547308eb69afb391c53e8a61019e2a64040807f01061fec54086510a9a17cc2698d7d1ca23f525d1c05d12e529a65e987d692d30c544a0493f85f63cba462c39b07e1183618783408983140c28687a4819f028c04f8e13019e213c4288845152a2e8c54e863d0d46183453e85af0b46298453c88c5151213047f148c5819e21444278a95108a2a7404f8e1301462e8c31e86a30c1a29f42d78a610fbe26a467e85ab14ea168c53c882b22be13061c3904f098120ae3978d608c1b027c70980a3019e213c54a884510a22e8c31e86a3153a020403f808300c6190454088c50c1a29e42dd8d550b6e151c2f984d3087615e46be8fe88c1b033c4278a95108a21445d18a9d15221f6c4d98877135231ec32386490c1a457c1c3893f024220ac8ac493f819e213c54a8083010201fc4228a9d0c1a457c4008a71074a3f541c3904f14c11836067884f152a027c70980a3108a21445d1863d0d462a744628a890e5e18342e28a610fb6269c5d6915c8c1b2a543ed89a919fa358453a44e789a617ca067cf87153a028c04f8e130d4e020403f808322ca45547098f87103a2a7406784c194d20e944008a70819f371454a8a890146027c70986a71f0e020c03f857d0cf620741c385d7153a4584397863d10de31548b38a790b7616dc2a38a6114ea1f844d489af19fa3404359906319be404439788071432274c10082090e8e219c548893f22821304190896914f2024c4e980c3019e15e4442860d081a139a8b3cdc5152a1f7c051809f1c261a9c31e886f19be160c40e838722c21cbc4d48cfd1ac226c445889a91a0231ec50c809313a629d42e28a6101fa034c6b18561064e27fc20b8a0b040e218c0c0887d008e04c27c3ce3f1c26028c04f86a71b8a2a547c3863d0fc2269c5d68cdf0b02110c6e5878b0dce08b41dc834714d945963a691609bc337841f8512b85f60fe27c3d1611f0e371454a8a8d1c7e384c051809f0d4e18f4437912b0b6e372453a512b951a38fc70991610e5e) (ReplayFast.packedGroup 6 0x17c007400d80be0032008c05f00213cee02f8f3a9cfb017c73e475980be1d6273dc05f1cf536ae02f8daa9b43017c6d04d5380be354a67dc05f19f526ae02f89aa9837017c60d4c1f80be307a025c05f0095013602f804c9827017c609407180be01c25e2c05f17892eae02f8baa97a3017c5e84c7587060df40de8c74a41f0c7c19186b50306138c442520d84121acc158831ea4172d743ff8b88a413017c71f800d0022003c01e86e0a40f1d1c394520580be187430c8070a40703ac0c9819521561f542ba5201858608a28ffc18d02e147f616283409f9b017c0088fcc9c97017c334866b1c9547ee02f821f21061b1c27c9118a3f30f1c5c151f78d4a1aa4279853ea3eb196c763883705da0f748b081b70b3e125c35451f380be196c763883707b6304c2cb859f23e3154408c511d80be44728f7c2c7058a0d0a450c8a1117d47b602f86f7096a12c42e4804aa3d7017c5d58726a3d3165c2d085b30231479e02f83a9074e0db403889ab099617da7e7c05f00223f3a8f2c51b23c715342fd89d30be647860c79144a3bf47742cd85450aa203c28eec0af02313b3e0e28ecea3b708dc10386b512ee26045d688e511fa0d1c12f83e7063d400e8018584a3b315d42bc85b70875475e02f86230c4e01c28eac6190bf1474e1e3882ca3a347342aa8553239f26e43fc89a4a39b47245c491cb8ff62d7a8e4c7f9238f1ffc5ae51c5970246fe3fc8b82a36f017c86b91bf175618ac08391b6a387017c0068011142d46de02f91b721ae46fc5d5862b161d4706395872505ce0a7a8dfc05f236e206c1d290d7075639ec58751bd80be003c006801112bd46de02f90d72366200c8db83ab1cf62d4a8ddc3bb1c3946e6172829ea36f017c40190d723663b2c3158b52a36b2c544018b58a367017c30f86211f563b2a86bc05f21ae20628d8c05f086a3f2436186c71df213ec1628070a35f145c20284d4a35b017c26580710c2e057c2fa51ab8df21b7a61fc6fb187d46a61098f2aa34f0c5c18a8996a34b1e5c41f51a38d4a1a9c2d5853ea28b06ec8a251a18bf6467e1bc872aa33b0bb41728726a32307148c8519b883a120a8ccc6ed0dbd465e0b28382a32b0a54393519388c2165a8c8c1bd0be9463e3b68f74a31b310470e518b91a223228c4c237047a082a8c3c39b05f20fc2040c9b310ee26a465e839d010220428c2c88119de22328c1c65f23031e1c41b517f888600aa8bec5190e4945ee08b808484ef070406040cf819e017c13b804aa2f31c8c2fd51778a7e1a828bac5ad0b2d45ce20e8c0ea2e30b0c1be4bd780be134c265816502da01c45eb8086a2df134c237516d883a45ae2268c0ea2d32c54588904b1579459e58882071579459656b838f208945860e083dca2bf17ec2f9818f02dd4576035863aa2b32c543988b10a2ab1ff46188ad6a28b02dc0b74fdf80be20ec7ef8836a253017c0068f9ea22f2cd43008b5289d3143c2748540a19b0ecc2fd85f3031e13dc31d50a5832e0eda835cf431a0a3ff2816c3db07122c62814c66d19a5081608180d3180624044838c7b1162226c2af85fd04092f9e5f38c02a01f017c0078011001a26e27efc1c118253f2e144872c9f6b0bac71fc05f1c7d18d602f818b00e118c6318806d0c6907ee01081fa941700845054f75806a4292261c4c322513d565028f749e4b148479247858f0a433279ac5a320593c161718fb480ff145c03f4eaf83e63d52671c1eb19c5398605b906a9cbf017c007800d002225c2470c8e11cb7017c0068011001e2972685c05f1a1538fe0078f349c67088c3644955913a2552715c1f7081a1b2a707c013043235926f8c399063d371e1e38bfc9b7b100c2a284389b530e1c6514d7d862a1f5a67cc5450fad32de63d855c99070e646514c65802603ba627c041196e3732614ca210e4d2a766d489a895330e3c51c4a958e0a2a22548c0eb151b0d3c19f4a898b822a161aa87f294fb0c5c3eb4a7983e2093253ac1f10fad29c60f88252922307ac112439f92220e7a536cd07096529862df857494330a7439349d38a9a31924b4c01301e925061a785bf01d63b5a068c0d11b812316203847690e3078c359486fa22e1dda40fc57b0aea152421d4261869633e4130432f802a03ba02fc05f1509033e85390970971028e20f8c9481431204098409f8e6a220204ec3c7103d01fe202847080c715443eb405f819e2a64197805f1cc22a5202fc05f1cbe2a7202fc09f0142028c02f8a7900fe29d42db86a30c7a231489a806281071cbc5e34063865e212c04f80a10146017c53c807f14ea16dc3518655105e033c04e808300c612cc7828435205102060c083f280ff033c54c807f0ffa29c203fc05f14f202042dd8a61065e1a1c72f8a9d10922a5446287db134e2eb44d781e700fe383c715883e8103397c54e832f1096028402f8a790146027c351882f0caa0204437407f80fe0cbc0678a99109637c203fc05f14f21d9c040832f10e22a744248a950fb61f5c4d48d0100fd231602f8a7914fa168c64140818106018c2a3854b0a92135460c894080ff033c54c80a100be29e4040807f01061f541878315062e3f544a08399101e403c19048718ece0cbc050805f14f2033c051809f00fe020c41288550b721a8c438867b0a8e40f42b887d70166203c4b44871813e028405186a300be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35b4559533186422d8c99880d315e63f6c5605331953e3f6c550532d962e2c248278aa2a6474c8c996929b0e494cbe5698b7d170e3f6c582532d8bee057c0078d0b05ca07d43ea85f2a6574c041d99325001e4ca61768724a64f005c21e84390d7e01b42759323a6464c960e281bd0bed4c8e009800f1a1605bc17285f90faa07d2980d3010a8e1344392929b0be54c869908fb716314c867db8f08a63f062c0b740918a32024298ec21103e936365a88b7d1b1a2cba98dca750dcd4c062689300a6332b2c5898ffd15c94c560a6814f032203d2980d301011a023c98a83e2a62f12942488596a62b4c040468017002619a4989816f00da10e424884a10f22148a989c6690bed4c4642586a0a61f2bb45c38ad316ea4c361038c6aa6170c1c42b87cea6132dcc5bd8ad11606476c575530795a62dd48258aeca60b2ddc2268b28a60709440fa530189a2448297fc85b10314bf619d8341069e03c297dc017087213ac89052f9920226a43ed8b011566300c5a652f7875201c297ac657036e1a8a24fc49f09e210e2979c165032e0e0a978cba5068d4bbe03884cb1d994bb618787270e9236848cbd11d232d4bae0e081bb07094ba617483e4a5cf06ec05b811ea5cb2dec3008b56a5c70544779804e89cf19445a843cf8aa6139a1e6c3cd079e2e82970c65d0cb24a7e007929ea5bf1cc46c952dd87561d7c40d492f861e24ba96dd2d5170e1e6c1c38d4b1236216c6b587dd1352269c6808bad0642361c0618123207a4b662dd8ab6a5af404c2bc52d58c363e72969c7cf0f920b6c15a8701060d24de29d8936a57316dc95c52d18cda19bc86152cf8fae0c44189803ca59b091c95452cb8dba1b9c377824ca5931bbc963c21318394b162068b9a8b533cc42d49130a58716a403480eb0aea13dc73e8fab2583086c1a152bf8b2e166c236811522514af648983d680d303ac03452bb8dde1b7a93fc46524fd264e02e89930e854ae637691b0a32716948c952b78aee3be407752b58d0e1a042b852b38cbe4312958c01108ce49d2033c78100cd4abe235803ca55b0e641f952a1a5364a82955cfb50dc54aa637786e2a54f11ac37352a58d56196429f52a385be1f3a3aec8190eba414a950c1c50a420bb494fc00d0022269294ec1c325314a6e29081c505da003a94cc78f0f1a44a294bc7d10f920b041835295919a2212949c4d323814a46235846d001a00f2947c19303b14a36008800d001e2712945c66d25094a2642e883aa50f0a1414182bd06114a163c8883ea50701c421b8570a50301b40c8853f0d4549fe37d86e0a4fb1444237527b8b76475c2ba527984320cfa93bc7950f2e44a293acf3b0a9e1682939c4610b3d1a76027814d028e1a742e551ad8cae46b2938c77f06061f32937c1f103da0a02936c31306222692813d105204d49ae073833c8f8f1f1c3de82c8a4d339e4885819709f201c2932d2650be9499e2a38d5524cb17cc0b284cb00e1462e1cc800907e20c7c47f82570486462c10640bf874e1f5440d82bb18ea02fc1c152638e5a289478252618aa615544b8525f87e2341418f525d8b4e255a764c3a71d91453e312914ea4b7211476352599aa61d7492a52578b7a1c247355255903620643168faaa4a7084c36352518e9e1bac7ac86df235e07bc396524f8dd61b0a926c4eb0e55492e40e88190ebb1d747d54f5b8dbe3d6c371524984321b22923c793001d0a6614c800ea48b18945095243908a435a920c1c907e548fe339883ea47b22646b4523b8faa08541d58340a4731d346d48820a46f1b9c36f86ed08dd48d63cb88389e6315147988b0b0a8e200c5a14f2da46a0eac1d68f2ca46b1f541a0922f0ace330c4105233870606f40b85231811e0f92917c7d501da0d02916c6ed11c1159636484370aca48ae4109227875248961d38070a447207440c83a919853cb60388cc31e593cc62a2854716863cc43ff8b509e8b30643938bd1058e13bc3b24f318a8a489c5a78f311086488c6a983a71cf93cc62a29227169e48943ee89af03ce152c2a489c50a8e1f54798872f0e4e44843b387911e8a33343698831045a0df489381f5070e2b74914c1f719453cc62a292250faa489c5a785470a9648ac1be838507523cc4914883aa45715145a59225244e2d3c3ee89b310ee269c5d689af134226a4680854b0a92271453d8a3b13ea0ee41ed83d915ea003c27f922b070e0ea41d283a707e60fc40388add05f2135c190834902fa068c8c2522b8a8a152c3ea854718ea2074914c84516892f2e5e58346a44f15142a387fb168548962a2854b0a920a744e252239086437a910c33b243f376c1a050e790a2439a90cc29d03e94546158915087d30ab41f4417395c216fc31292190ae215d421880e90c6a05cc1d3921d975620820b9cad71e2e05cc7438845243720045765219817e43ea90bc83910760b9c290800ca42b0de48dc52138efa1dfc00652118e4a1cac173877d1f9d43ee06f8a6080bf017c87d510f80be443a88cc05f2231447e02f911ea1cf017c87350df80be437a88dc05f2235001e02f80069f8f017c7e34fbd80be3ef27d5c05f1f553e7e02f8f9e9987017c6614f9580be3e52765c05f1d9534d602f8d34999f017c6674f7b80be3dea743c05f1d0d3d9e02f8f6698ef017c63b4f2780be3c9a78ec05f1e393b3602f8ecc801f) (ReplayFast.packedGroup 6 0xc5474753e1862a089a9efcb4f1606300c55a53dda0ea3b7633487911db90da618583690fad4f6e14a93d98ef61c9a8cfc6651db53b06187919e97c30f8c6768c5d19621bb437f8ec117c146868ce82950e4e1cac268879897c32f842aa85e5233a448439280890f312f868ce902d17c213448d04be1a33a2f829cbc1c1225143fe4d583a71ecd3b061f18c5d19621bfc38386bf19da13dc20683d906163b0430b8071052a0da4734872a9d830f6418590ff1d824e5c2f2912126b53b064d591e71d814e5e1ed83d90bfa18ec0b285fb09a200349d78fcc86d30dd41b482c8a05b178439285210f313fae2b58fea99db0f7c9cb919d0d7e0f8c27b90ff1e4a33b437e86eb0e0a40142a386110c364ecc1ee9165161e1ff481692f4a2cb459457550ff8bc220d43924ceda72e0f8c27b85fd081a3c9467686170c2218540388cb11fd612a4376870721fe15542f2872b052626fc64a89b4a1ff46741dc93b3274207040db8359029e4e5487f93d78ffa4ed2676c3e31e4a33b49eac61b27354f4e663800ca79f3b7c37787d70f164d5453c86e6a7674f341ee4f258aa63c92676d3970d7e0f8c27b8cb10dda1c1c37f93cf0bfa0ee42068ced12364ecc5848ac116763ff456d53b399da246c5b28d3b0fba2c5c9d98acea7a332544df53cf87724f3c3ea85e527761c94395863b00e220c415c8c44a79f1f5c780831312e226d44b28fdb13754f363eb8f0106260212792c01509a63c929e5c4911db54f266ac8ab6a78f3edc58d53c58c2e01c29e1c31106263a3a9e0c08727094efe58493bd90022d0287fcb1715d20e4c59e8ab315d2034c87f53bb8332066c1a053b985da20da9dbd3691f6e4ed664a8b08a7673ff457453b183ea021a9d7cc9516694eb62908010a72f0f8c9cb85e1265207141ee53aba66e2692773c2931dce003a9cfcfb7161d4e5e1f1939f272d4e969d293a996322bac9d3c38925e94e968b293a38ffa45a29d0d19d07b94e7e30d861127354e767808084a7372da49ccc7fd161d4e5e1d98c5d002a154c792539596062dec5c28fdb15a14e2e3fe8b16a6ef1ff45884ced920633b43ee8acf16f22ff458052a385da4a8a97acb1916062dec5c08a1d15a13c9679285fa9c773eac71d5007966e32545b8497f92fe2ffc64489af0fb6157459e4f25831e06f40b743e3a5ea0f8c803919d249a3c94217933926ee4e2c9b891ce97c31e645f053778a8e4e2c41a8be197c21c9a950c3770fad49367f183a707520dac92680709e4b401c8ce83e325ea3c949bb81c526e24a8421491cea5434ddc0e2919d1e4a4d94392852125424e463fc900ea6ef3c941f192f5079e223c8e74f2587c63c9441a87250e4e17ac5f04f2587c60f6c803919d0d7e4bd41dc83cf111e3c94044803b007a26ec2659365005640143838e5f1f9a3f6c4b2519fa23a0d02803c3e326ee151c8cf8821074e0ea41b6900700e1467e9ca937726720f8c9c8919d26e24bd48cf8427239d467e2a3901b233e17e29cad37726724e448ce88350cd219545ce9074a7274c1c5c15391a6ee0f8c9c5cd5506ee32d29bbc3e325ea0ecc99291331e4a4ddc39288352542148400890dd0e560dac41053878e121bdc3cc537785da2e740434f25a33e17da1f1d387267246741f1938726724ddc8ce92f5085e10d421b938b1e4a4e429c5c547233a35549c7816f00d606248dc872707c617cc26888310ef614fc3539074a70f467497a938b038a3c949c9900f270e20629c9c1c50ffa46f29c8c65520e94e2e9bb919d25ea0ee41e79373094a128438387030dfe4e349c78965136a00649c58fe3070e1f8c6758f5ea71f1554774800ca71b06f404285550be94e2e1dc89b90112257c4da87db136621dc83a86a303920e3c1f95373a6ca4dcc21c5389879e02242f985f526ca05bc25284a103121a8c83a538790660f8a9bbd19d25ea4ddc99c83e325ea4ddc99c919d0a8e2ea49c093858caa4e0e0089074a703151c2f985f520364c7c2528574a6ff0c8456b537d9fa22bb29bdcb8726f31fe45c2537787664c94994937526863c942f953758766004421f937380de47029b8c00d0a3244ce2aa9132a6df1f745c34ddf8626377a9b6c5a10b2e16d4730536b8fba4da658b936790022e1a9b2c4eb080210e29b1d1291a4216829b0cb1926bf20045c44ff195ea3fc456149d990022c2a4bcc97913b14d765858db715454d6e2a98555136d4d6604783dca2cf459c56b535781ca021a9aac49126a14d4e34286870f9d4d461ff846ea6974d2c3e787e510ad4d3e1cc907ea69b0d3c19e534b894213c429e50b98df242e29a4c00d00314d1e33493458be64d0e2a9855501114d060c69144a63f02c498f533f8aa61554043533d894213c4220533b80da01bc1da530189220ffc21e52f5a6024bd499c919d001d16362c6846ea67307140de8d54a65721643f852f5a602005c97a932b0d7e4c8c999800f02d607142fb84cb053a10e439386ed0dfe1e62999c31505d24c9e14b81f4a6470f641ed800ea5eb4c0499384a1092212a4252840d26561afc376870708661c0c37f9323233a003c97a81c5233a003c0de81c10b3e17d4999885b10324c8299bcf0b266b200458c53338faa467400781b703820ee412881f505261c8c038883710ba20847d58387032e41140a49331a5f231ec6809331167a)) (q (ReplayFast.packedGroup 6 0x50be3ed89b1116225e43b38b0f0fb626bc4d089a9116633f41b3937f26ba502c81a942b07762beaa15cc6b0d621cd494ad2950415502e1dd8afea6ff0eec579535d992e061464a52179c4a151c21f806f00da0ecc2aa8c8f275a1c9439594512381421672d8f2914b9389664793ad1bb638947f6901b094a128440c921710b6195c84285f4a42f323c9d68e251fda0ecc80d84a5201a030c2658821070e3eac820819f06d219ac9d5919f0bea502c0b48fe90ece02140b981e11fa228345498b1716f22d34580832111f223cc0f38bad0da61b446c3823f02123dd2712cc8f275a485ca2c8e25104220649c083870d0e40f4061941509963eac9b4937d0fba26a44008d0126fd389690b9459191e4eb421f843d076601b425284a90be617e4a0a91450c7a194440c868f0292315662a8b87169a2c047128ab298ab315466f935d10022d445828db7156d4d769ae8aeea42f323c9d68ddb28561c4425284a90922485c4108431201a20649c08fab032e216c1d7882f057247aa9bac0af0071485e9d6843f076601b42f985f9282a05bc8a2863d242e054c00986690cca4dd43c9872910420a241c381db02922d9c3ed89a719be26a44598af926ba50b61dd8366a857323c9d68ddb06d23b7ca15942f0e364e042528491285a4eac33c4c8f9bb60da464785470aaa317421f843d267a0ecc036806f094a1c94395945d23825144a2f94298cae50a2a2fc08d28be1e643359288a8bf1e2c990545182de0a6429085f6991f376c647945928a1517639282e70e55516e4008b10a8b32f8432a93f70be617d425284a107661a8c0d99380991f376c6479451a8a24deaa2bd4530ed251564008b14a8a720045895451881a1f744d48cfd266e4faaa18d00f26d71fe494f521798ba10fc1d9806d00de17e47f691451e2e004c2ce8f110cf21ca4047829e991f4daca178ddb0e221244a18866b09423b741b4840d242e50cc6479205286e51364938e04991f10346ed936b285e1c4425294310922128476e8369242e50cc218866b191d51263c98f3c991f15d4a248071289a323aa27c24503e951362068cfd286e3812a25c32115cd38160068e04a893038c3ed89a919fa3814a23c793288b3bbc0434e05a01e003c4b38e050031485e3358c5d087e0ecc03685f91e2e33b43c9872910ba485aa1dcb3f15d635b455a54319bb650c4206937b28762da2a21c20f03e951060458799282d50fe0458798a8771f6c4d48cfd287550f640887fd22b150eea1c87fd1c0a2c42a1cc7fd162950de3c9828f0e4d50d60b48084a8672c5c3fe8b84a863376c1b49288a85f1bec76f942b203610ec9fb872523aa01b43c781bf19d94dae6ed8369081a1c6c389849128564dac9d5d42f1d494dae9b58f0110be4eaaa17cedf1b9619ac417802b0e4e0b8c72d536ba6d64d847db89a922b22c448b38cfd0d7150b676f859718a2199c89492990e4e1b9c1478f04a8573b7c62e843f076601bc3958fed05324702a14c5f70d4606cc0b754278f2e0924373542584360ceaa11c8550d4e06cc0ec54219cb21f5aa0fcb1b170e2c143ed83bb135250664598366a807151c69583b31e19376e6ed93ad123e34ac9ffc851273d4fee1e38aee9bb710346ed87d50a8e317421f843d076601bc38687250e563c348e0877b0efa07ac14c93ff0cae4fea9ffd41916d64cec1a080c310022c5c64b8b08a6a716740578e8e9ddf0a643934ddba7fe10346ed84f718ba48145f0843b27ce128477793cd2831484e149872a9ddf215c777877f24261df49a5c00f136d3bbe77787ce9bb74ffc6ed93e70e1a01b403784eb087a4fdc2fc94151fda3c5c00992130e520a7c2ba808f06064d4c9a5530b9fda132c04594171aaa070c32b80c128064c2aa0bc15f02d2500c0384ddba7fe504c25484a5282e3fb41d985751bb6507c32b9320a83f17d40c580b1228a06cc0a793cd01dd505ea0986f3282e1d9c3bf92130efa3f3c72f8fcd0b1e430aa0bd41327fe1294a0f84310aea50542689416a83f0ecc392541d9e162c62a0ccfb7162e2c448b38c6aa82f1c9ca0b829928320a3ca0dd40f201d5066038829f01c6021aa0bc0ed01ca01c47cc93aaa82b17cc9fe85f8a827406c38b87790e494ffe9ff877b18ba2944a08c3690051503e0068fcf237a3f347ea940d92ce0e3c7c2540b8bea4e0431a80b128073e6404253ffa8061294386836927fe1dec41c87d71e1a1c9c1d981f30aea02cca035409a63e0d02a03c97112ca257c4da89bb280b0eec7ed54038ef6406c3925401969e2dec6af8b2ca7ff1bcc6e5901b1e194ff60df931e9e9305445268f4902992ebe5d78c02a7f7129425086a0a7f3168c67f53f7a03610ec27b85f2a7eb0f0458c53dd840e2baa9d6c61b18b933b6006816e97c3184462e43e396322c0c1dd939486d333b49d68be119da0f8c27b93f327ba1afc3758705200a151c902836923414f761f184f717c24fcc6769041087e10ec308920509421bdc8d083d907b64f729f2c54724ba4f942ce436987b20da29f0c30f27c14fce37e870908752f8667693ad17c14fc617282df05914fbe2fd818f0c754eb620085530e5646745ce83790bf607149d653ed87b219a400853e9852a1caa5f0c3e317c24fa467653eb96ea2e0c7028b88a7d3184408353e78e021c3421d53e58cc644a29f1c7d7062e) (ReplayFast.packedGroup 6 0x10342a1870107c61f6c4d781e71a92511ca3187fd160e2af45898ad7161611346418259090d518e1a083430626518a2a1c36901263fac6478ed9283e10d4a3784f70a8551be8cf8e950a3e11c22a1c54328dd511e15c8e49288d51be42e84731dba20ec335946ea83f1034a1985fd25b74ed43fe92169db3024c647861119621c1ca19840d0c223b6290bcc95167d3b662fe93d707c53ac63fe8abd1626163c5774bc18a9a19442f9409381262f049b44d4b90022c5a5e0cd4b191e1bbc3748093290220644108bc110b620841c38eb1086e3eac6968b1b17062bb496d8b049d633b7c9b292170e56195c14485f702a6507c696c7db136621dc4008abd162a34b45774d4b991e024ca40881910422f042068ed90e024d5421b93690a8e2064410885b01f611c47588fab070e352c9ffc801160e2c4c58a8b0b0ed251b29dfc1e71a51352e5c18b7d165e2d44576844d0fba352c7e889af1236030c6a481e7201a121c24185bb156e04a41fc87a10da13b6640c882117824ffc38c4bc1870e201c20685d7094a124425084350dda1c1c21986ff1f56216c9a09369277e1f744d988771db251545e08769290a4c625e0d4550fba26cc43b89a7138626bc4d089a918f6200455e8b0b15ae32546b6935d05f62ec44be83f9220a073c5e0860e9db31f744d98877134e337c4d48d01277e2a6c50a8b1b17062df45698b5115da3ff464b831f05f60efc1de80cd03f20fe47ba81c91db21602a47c5bb226106060c083f8a91b1474238548b81860d02a44cb1b290f1ff45c440b7816e00e27a9cf53163532a62a68ca8a90b0f0458952d3a5a61c9aa41c801161d5206049947f9e164d82a3ec6570bee06cc353547b81d215d2a20c0e924f503ee26880faa7630a640fa5373a8824c7a758c6510b463ac29aad36508724dcc392872b28ba01b40099451011a1e6272cc18d1cb14d063288eb0a09f2c5c5678b7928522dfa758c54d0bea4d042cf4e2589a2194c2f9489f8e4e3ed49d8879881273894647809310420e1c40c8a13123e1afc1b4840d17523ac431e866b0cca20bc9aa87d71dde1c9439393ab09d6273415c8eaf1f5601c478282cb010e05dc0cb8193014a02e482784390e321564998812116ce2be45a287e3135e352482b89a719be2b8481285830b023f4408580d9113e223422a8449164d413e20684a5095210d4383904e9d6338945d48c8f012620841c38a13123e0da42fa8ea50be60634275914500e23eaca1b82b919da47ac0d987671d6211c44e98b670fc62d144d781e716c634a45915331809a0d6c13e4eb1881a129425484350e0e4c5c758904fa08a0524996933126fe502c827946b959e2de4a14ca1d1601413e3f1904f13662a8454f887714713896049891f10423894a145465969236dc55754298a8e0e1c64786bf06d2019490b86ed0e0e50a439285eb107d50a62aa9429001e46f472f94651f9d389664780931426151c2aa8821070e0da43358085107e3a9471293650e5617dc144815316ce50b63ef89a9116644ae587942d15f1389604587d50d7e1c1c21993c1260522ae3f189a918f622aa155c7ad05561e92455cb3515c235b45554093991e1afc1b48e25011619aca088ea5115615342aa883b107e02143b3885d28d61294250870708661a8c18593c10392074c03882c9070e44ac5c28b8115a21f6c17d8093136544ae9c587db136621dc3fe8abd22562c52a35d4330fbe26bc0f3946b28f32dec5a78d29165951de3fe8b0aa7831c8c14985f7141f057c03848ab9c4a19ac2fa816902be22ac275807106d2323ca0894170e461d9c0dd81b31d4a023435f883b279a4f0421a84710a7e274c42e86a3076216ec16482f1141e2c645c28baf969e2c0c55a87dd07762eba507d477162e2d345808ab3071e0eec50754778fb651ae4d781e7288f1ff45838b131a522c2a9e0c40d26ca03d425284a90942052435193c1288e2b841c98b0ea88f1ff4a2f54118cd65042712ce2528d61954a235475801a058ca39d43700e1511e2a38ba91aaa1f5c05e944728e346f43fe900ea8d751ac71285471752323c21a836910ba51ba629cc5313c151be6e5883b107219943b38793001a392c007928d1cbe268ca36c7db18db1134636546b991e1c043749469a7320f8aa33c359028d518e1ac8311280d3fc65858af507763fc2a10caf11abe2bf2712cc8f0d7e0da471286552842155441f80292852518c2fb93650a361bb43838fcf001e46f472f900f071e519600c8a1d220d518e0b7806d031210e425284a10d45508671286550be617d49b284a509421a8c0c49420a8c31ff45844e2586d2389403290750f263bbc99f545996722cc46af8b1ca8531f54795933ea70b01ac0b18087053d38966478ba91c4a21749c253c1970a2cfc5758ab52713034c64b538597520da441c93890f264e129c4cba906d220f43c9800d001e4e2290bd36526e651740074e258dfe1dec77793729bb719a49e04c8f9bb6323c9d68e250a8e155440c843f087a4cf41d9806d094a485ca14945910b5517e9968ad6a8b3485c0458c8f1c4a151c1d9872b19c6155404281ef05121c949d6933d087e01b421e84a52852078425484d710420e1c980854d1bb60da4206866b275617dc3898e3d1de2054c12a831b04fa0d3ca17d42f162e2d345598b0107760d9c6018903121d))) (q (q (ReplayFast.packedGroup 6 0x1f5c9aac317239d4c461b4878b1d2a4f3a97dc51d0a421b9a930c315264e092c007469d852207d22e5c0930ba210342a385550b961a7497d843d07661c3c890945d132e259c044808524c225948ed90c2a6032dd45698aed23b62c1297dc5470b961a742aa809306d21bf43819365224252b47cfc259136d367e5be8ad3165e2d4458283eb156d1a7637586f70879172e2e58d9f2806024c6cf882110321a742a385cb07661554392872b295a20bc9aa4d9f8a8e172c1d980931b3e3e7c89091d0a20f4f745684f9f8a8e10fc7c2c06f1f0701b4a574d9f8d3a151c2e5930107664cf42aa8093295a151c1d98555081a4484a2e8edd262226d234ec5470b960ecc21e85550126174437986fb1b3e20841c3869d25fe52d476f912113c63f3c4da89971f0a259a6cfc5cb0a8e174421e86fb0de60ecc2aa8093081a44844da899712ce26e400c89650fb61cc47c189a88d3b151c7cf45cb8a9a151c1b49107094a172c6cf869d25f651bc8e85413a3f22bfa6cfc547220e12949b2854d0aaa4bec4da89a324c2271422687e1135e079c6cf8724a5f7024c88384a50a8e4bea9d6c3c715f9441e2aa85470ba2103488386ef0dda013ca0993aca6ab0dcc2fb469d8a8e17442aa86ed087201b407a86ef0a9a103440c9355136a26fc4cb8039192e0d64069869d12e94d5604985470dda4bea883c5550a9a151c2e8840d26aa10e49b2806d01ea52c4a5989b5006e26fc4cb89a3007226e493089c5089a441c3f089a9135e269c63d81e719be35b470b89750e4a05243b381c90dae0e641a28c84a967151c9b29121012552c62a3935526ca155404994b121ce284ca5654478faa511aa58c5470ba215549aa843900da03d42069413136a00dc4df89970072021464b80d303b605244ba54138a8e024c9aa92faa823508457a53558a8e1c1c25485550ba210349aa93ad936a26fc4cb8039192e034c4ba835926294d56049836922421f542f88e0a9d0b406c8904d658c7a26d44d1897512e226ec4e281031d09317637a9412980f3a3c78745d18ba2151c6a280928ba3024c1b485d118ba4d5465845d186d2024c9d6830f1a3e301c252843d1ca6174437585cb296a3b7c392878b296117460498369275a52cc60384a5087a1afc0498369275a44cc18785d10fd6171c6b245d186d2024c9d68c07094a10f421c806d0d7e01bc2e88d1f296a44cc89094af011252c22e8cbc10ba244cc1878719069e2a340a09410a88f003c1229326a8234484a2e803b061209f2603c09306d24eb48998c07288e44cc68f825928213e7e98083692755301e6038f9f01260da49d693012266347c9d594109f3f024c1b493ad22663e7ca2354b7936a021c0449311810a51327cfcc070126347c99e8369275a44cc7cf931128213e7e0498369275a301c21e84a9087e01b468f9301267a44cc20687131f3e5042a5ac16b0cae17da7cfd1330caa17dc351816b03b20d3c76e945d22423e7c7e689bf029a4d6e0618c96980f024c1b493ad180e1bf4375935b296744cca23d121136d4d6e89982592959301e35f809306d24eb468f830f180e3e2c376843909e2511ca59912126b61f5aa59c6bf1f162154350947d0ca652c2993d327001d52c6a2e9430a88f511ca37c6551d49301e0498369275a347c187946f180e44cca08d121239d301e37f843909e24c44a08809306d21f5c9ad80290cd217b46039074a623195498854af8ef64bbaa37c09306d24eb4899946f295b448404494a8a957194ca54c72528ba1e62a37c09306d24eb48999355087201b4278946f08e652a476e945d2242021483a54a986d24eb489987190d7e0c3c97e8655294f17dca4ec3730e554d5635f830f086644749aa53ad861e13ac1d9911d0d7e4d561be8ce11d820a5431a4093881a024ca428d5b293a4eb440c8821109a213c1c393551c7a10ec38786f7208a3edca52cb11157a2c4c8ed8aeea6ab024ca4e8d5b275a20643f288211f5613ac9aa8547282a40329aad49d1ab64eb40498821075a3eac27583ab290a4d5421e4675811e19d2a51c547282a15d2a28d37328a252865bd8b8115a22c0c04ec769013951463fc9373a1162e229aac6f70e1251746f9872523821cac2aa9387011a51426add48501261bf43758705293a4d542a3861b25aa208421b87d70fca0e1c2ba8197016603ec03887c126e63e642fa949f0ece18f44008abd16262bbc11b91d3078e356aa4fcb1b16fa2e0c5698a1d16095276a42947ea9372b9455c854315a937cea2e80fb1be5422e58d8b7d17062b4c8458b04a6ab024c38186eb0dfa52146589354a90b5214049884118ee206440d84f718ba26ac1619004a2d345a456b549996da2b2c7a18ae4a92f2b248458afaa92b006484590c2a927178441f87930e460c2c1645463a8c62c3aa48c8f3175a150aa42c369012609649cd54818ffa2da2a31cb6316ca2da4647cac721162be21eac34106760d4c078425990920f52049cc8f0126096430d8cb10e0e1bb430a840d16ce186c2fe93b5192a2ce45608af326fe3f6a12cd47f191e096404986ed19620da4752878b14a1511e42e8dca84b30964a194ed98faa4f0a12cc2590126323c76c8cb125b718449904feb88e2167a76cc5fd081a10d496d42599db209645b34543846e369a12cc36901263fac647941f086a51bc902856f0d7e) (ReplayFast.packedGroup 6 0x174401454c3848a510aa60d20529634fa414a85e909a2527484794b1070152fe01e80390b3d52ee1858f118c364814788840129574fa4a3f4f1186160da4788530d852a4c329f9c30b06d24f962178f1181263c44986c611240a1cac2f4949d211e0c5c4db4f11852a4812603c6eb0dee11022efc6fd0e1211022e8d30d061617849f985d10cca198c2ef86f72951177e2ef85d10cc6199498693f30616178427b84410dd652a233ac2b30a85177e2e886650ca20c2c2f185df06d215ac9028675084e024c847949d062e301a33ac30b261a17442f084f70cea4104a2e93e48ceb0c2c9028663261a178c2ef83690dd61f5c2178d2101264f94a4e8317010d174633a866b0cd20c2c2f084f71e2252ac2e8843ea9570c2c27b930d0cea3c4433586690bc21afc2e890049e2319d418592050cd619a42f093e9290a51240084675a7e64c3418584f72956185430d86751e2252faa55d3f3261a0c2c27b8f11295619d4a5d94bf88821bdc81654bba9560c2c90294bb0616178c1b494bea9573c4418585e117c25174a364f11a7e64c3418585e10dd652ac7888724a97f024ca4e908f062e3c3aa55d30d0dd64fcc18585e129554fce185930d0dfa13dc38484410c22186c90293f329772ed414a939a997f2c1455b8041197d52e617382e30dcd4c36986830b0bc210345da809128ba51b4008866b297252ec9dbc5fd081a4edaa5ecf0d103552ee33585fd052a26ac5b587f9242f485c5c254b9a61a0c2c2f0945d01220044335861b176a481414a947ea93b0c541488384a61b0c2c1b480930bc217f4206930d28de0c5c39589b5052a48149e8546f8bbe1f5a9f2c6670b4e4f92a36c6530cae0042a04ce7328110c2e1858401113d51061dd8b10a7cf2b6c1038ac0a44b20842159224a623509c38d4f9f934e337ca004d65a23a0df2534c3c71601227e2a98fed01f61746a2e80108b97211c741430b8b96024c44f8a6906d2024c98685d1113e0c2c98880930b9651bc7cf836901264c3418585cb0a32406c37b8d649f3f0da4049930d0616172c37580fb1acb52c43eb45d1913e0c2c2e580930dfa1c2480d843d0bf20dcc39487b71f8e174244fc30b0b96024c1b48e9d113e20846b2888f0be649940438089052a1c9c7cf93dd8f324e1c375901a9acb0da40498e9d06163594988c25928d94c2e1bd872a9acb0da40498e9d0b9635942fc8beb97d61caa44fc36901263a7441085d186161bf40498709203644cc4dc8089010e172c7f693f300de01b4a4e430ba622172c04983690616227c2e8930b081a51bc2759227261a376c3dd94b6a6174c4444f85d106d2024c185930d0b96103407d930b226652a4392882f104652da985c89f0ba20da4049830b261a10342f7882106fe0c5ca5b45d186d2024c185930d0b964f742e893e709d644cc2fc83730e521dec3db89a5103243722e8d3dd06d2024c185930d113e4c442e585d10e2e1284985530da24217bc705530b881a51bc27583b3244e5104a3785ef26aa0e1414a829b0e4601c40cb930d26164dc29eec5cb01260da474e93dd27ce01b403784eb22663fb4410808713720224a4ed4af26d53a7618a8e9ca7bb227c18580930ba20da4410840d27ba51063dd930ca7bb10349ee85ef06fe0c5c986489f86164c442e5809306d21afc07d889f0e025104a3784eb244e51bc2f78e0b293a376ea3785ef1c1603eca588385052a0a6c0388197239e376c9b854b1862e0dbc1fac08707e951067f1944126c6527632a946d8f7626da9b1d4a91acb17bc9aa837e913f1afc18593110b96024c1b493631fc6227c37f8d6528830c5414e8ead03e9359607d946d27ba13ac2f7936506fe0e0418b829500e2359432889b69acb3c3ca208d64a8db1dec33586650f763bbc4e289b512e225944d1844d0fb626bc4dd93cf83ce360244fd3631fc6172c07d86bf06164c440498369113d4d8e18585cb01260da49b1946d28de13ac2f78e0b244e4f3aa37d49d0bf151b62e580fb01261dec33587bb0e4e3bbc0438eaf0fad4d8e35f830b2622172c04983690e3210cc91380fb113f227ca5485ef279e382e18a8e0a9bb7070c060489f8cd61eec6ed831526c51eee335831702da23049b8430ba622172c0498369081a223c2f985f524ca51bc27584d102d60a5418587bb27ce227c1be8315136a021ca26489f852a05ac4478bd30586227c0b5911527c351347e647bb8616174404985cb24ca0a542fa816b0be613449888369081a1c4ca36837d0e4e4f843dd82c8a8db223c5e982c3261a4d8e78e8f2b001d0c2e04985cb24ca0a542fa816b0be61344447931106d21afc393876706161c1c534837d05920c5417f9363136a25c44d1946d13890c2e04985cb24ca0a5439386bf29620b243dd82e1061552c604985cb14d14c4604983691dbe278c9888315053a003c9d5c16b070931763798c5ca6234c442e580930ba24eac53e94b10df610f4a59c7c10fad52c62068a7d261b26d44cb8965261a259aa37c5cb01264994a01c3a710414f7689991cea7574eac04985cb279d4eae76f836927561e2c2488e9508dd4c462e580931afa172c04989e326221bb4377804f0dd23b7c2e893dd1fc6206497f8387074e0ea41ac926500e218f4343868f0ca2195c21b93711faa430c9469139137e36744ba53dd8b96024c4f19311279f)) (q (ReplayFast.packedGroup 6 0x46747055363a6c6154c2aa89b4a6c74cf487289b4a6ab0c2c9aa80911bb646740e293909bb70244a5484d30bde17ac2f084cb1c16376c9b153558616024c3f089af03ce47143fc8b7b0ed21b4c11693550aa615548e894ad053a13442f893aea6ab4cf487294ad1372132c2688315053a4d540fa53af9c161c9c8ce8798a6ab085c393926500e21e648ce8bb2a1cb0c5c0b69171111e17ec8d0919d0996134403890e500194cf6269840b0e4a147ca54530da2420a740fa84d10e4e0bac3cc52dba40a15e2944c45d0815131e2a985f50be605942638070a2e305b4447908f06fe17ec9028d5b03364576276863a98bb356c455445b88b60222455c6a709561a92185c0930e0222ac5f58879253e45c45f58879253e05ac62e8e0b061531761dc932e86171b24510830b044522ae45587010126317418786c90442457476783a3223a4bbc26587b928de13f262ec87917d629545da872b0bde4e440e28e0b26aa0e12455c87917d61bfc380809318ba45e44559171861e1b2410c9170a1cb070487248ab97d621e48bc86c902d607dc5108bb50e564a24265822300e24b6c18a8e0b25e6499c97581b727e622aa96dca212512088c038831503360e0a944c2c3042e0e0c18b89b4a2f300347e64c5d812631743648219061e45748b8c7d70aa61554042515d90f22fac9c850e583320302803c7270ece3ad2788c7d507093ad64d781e70ff251e243cc77f10f1388e8ce8eb49ab7184c9e24c5d98ba2b945bd80930d9207dc6414c5d8fb6269c5d6870101262fac36481f714421fe43938ad115d62c0c3bf82371946403c1a3838702d60ee41c04c4fa2e2088a603c07f0b4119fe00891290cfd2fae268877d0e492f3e3088570973b15c42bc80eb0ba527ee037915c91572de459e8acf16562ba45808ab30ba308dc62744679fb62c0a1b4c2c3076d0a462a685fb02da0a44146803d08ce1afa185c2c30701024e21f85d106d23a9421f8093061613dc7888c06812710fc2e883691d4a024a35fc553002205ac2fd40938616024c30d8615276e0c2c049861b13561afc18580931356186c21f86ed2995024e21f85d1061613dc45589fb012600542a984010bf6063c0b781b318ba4b6c99e8441219a129442a86a893f70c2c1b489fb240a2e74200930c973b27ec18593e9240927ee455830b09ee356a455c30b06d24f9421f86ed0ba20c2c27b85fd081a4d9421c85530bf6063c94491788bbf165c2d789fa887f17441b493af087e2f3c9f7443f97d6177c1d9830b09ee10fc2a985d1275e17ec0a989ab0c2a188400b8015088212a425290410bfa10349f7919f27d245140b7808b0366507c3898b9d176a0a2415a82b704aa22ac18d825304fa0d3c8038b3d16022d345598b17077615740818e22a00f401ca42897f0ece4ed43ee9467135e346c358832913421ad439981e3206a50ac1c6942e915703d40a488ab167a2ba455990e5162d519e64a8b38a83f52ec21f53ef97d6177c1d9830b09ee10fc2a985d1275e17ec310801527de05bc04694a917d6177c1d9830b09ee10fc9d789ab176a0ae4a5e53ef97d6177c1d9830b275e4fa44d553af861613dc5f585df087e154c2e88369275e4fbc12c90cca75f2fac18585fd081a4ebc8bc53ef861613dc5f585df087e154c2e890cd0c2e0ecc2fd80150882129499e93af02de02340d986a91e1a52a29d7c30b09ee2fac2ef8d5b887e154c2e890cd0c2e01c435fc3b327d1177e2e88369275e1afc5e785de8d7f4ebc35f8d5b0802154c5f585d1061613dc1b485df04b24fba9ebc08d036a47da2efc30b09ee17445f586bf1ab6154c20093af0bbe00542fd818f298d4ebe5f5830b0bfa10349eb8615275e2d9a1e0c3c11ea54fce0279466a7af1afc1858beb283d45e690b93d727151afe35f8beb0ba20c2c27b836927e645e4381900504b220ec9b2855310824fba8bcd3f329821afc185836922f226ac1d3949d0e0e524c9f4549da2f20c2ca6689aaa90b2dfc64a8b3aa2f34fcc5f585d1061613dc1b4840d290a124425084291dba527431d816503362ecc1bf883f0faa45e2a4ed1150bfa185c03893e90bd25274847831729a152165f585d1061613dc9b29484a7e71afc5f585d1061613dca678703200a4d949f954d3a23a0c3c1ea54cf97d6174418584f70bfa0da420694cf00e205940cd8bb306fe1f5418a83170bf6134c268829b29a302149e854cfa9820c2c1b494cd085252c29e8cfcd001e4f42a66cbeb29974d949f454c197d60c2c27b86ff26ca1744a42c43927e7154c2fd818f25134fa4038508d958208dc5794beb8ba20c2c2fe8369081a151c2b5861d0ade481430d86112512530441d8029107e1f9c3b393f317d6521400a8401084e17ec38a914502de06cc0a58bb5009a0ad415b827d045a2da49bb908d29931ff4589508d8da6261467e8cbd0d62202ca1e4beba512174418584f727e653041b480290c3648142b78547081a3594a6484270e1e42342f48beaa11b527484791a7062e4c248468966a993406c5f585faa98b086c19f54c18ba20c2ca62861d0a8e53040498015080217eca63c16f011a52a2a60c30b298a0da490294c1052a2ed26b2cec1061e0adc6b254c5a5121bf4384901b0616184430d920527d24c82a5dc77b17394a26a5d830b0ba20da4a6286110c364a22a62c3692976) (ReplayFast.packedGroup 6 0x244118870d0a8e184421f90710ff23e7c3ed50718c22151c838550f8136025453d844d091110fe21f901b213a3682a86c7f9165953aea759378aa17142c282919aa9a314e4a6854eb812208c4386879b0ff2284454b8b73165a2cfca75841d22a61f6c15789a918f630049ae84e51ef1401e8039378aa13151c2b8550780160902a75c92729d5541690293710be6132c31a8e7eaa072faca81800ea527005c94955038efe3bbaa80c7f9266953fe1078293059153f6021848aa9f7134c5124a8d81ba2a32803d007266d53e63fe8b06a9eb1ff44af50078c7a0244118870d200e1cbc3a592670fb626a467e87f916e653ae5968d61167d4a8e0b28d5b181a45c60c986a6a00f02448038bcea1bb132c890500784621c3480390dd29aa18f4933829529ea18f493394eb060a0a54037854729ee26dc0b6831722e2376c2fd82c309a2215c29e92a304ee037c1299330a1bb151c31e94f70c223274712888f02d653cc86e5007a00e4f1213bc31722e209dc00654f789a62fac43c86bea9df465c265872aa32f0c3c8cb8070a00f535431e82310e1a53bc6ad92650a9a1f6c8e8829d200d53be31e8295176a53bc44790dd29eb083c18a8f9903ea1d9c1168328a9e721e400754ef8bfa1fe4a7754f18bca4fa2a77cb2d1b722cfaa42c539290953ae1d08305052a086c1644231846253ac8268b66a9db15340b6831722e233241c286670536003278ec3151e3953ae1189378a9cf0c5c8b854e38ee611543685267a40a499a944c4d3251108c604887170462538c3a587bd0f7e368490294e720ed53a656b90b11579539e2db86ab032240f2a71c23129c641daa72c30f223a5332a71c0930122244438b45378e92132c29b84310c3213f2a70c09701320fdaa6fd195240908c611894d5209a2d8a118d4d7046153760068fcea9b7140436852f7a99a3b2497b54cf9f562082118c091179e533c83b80910fba26bc6658717298e08c2a66c37f06fa0594a5842318462119e3fc8b3e84631f744d781e727fe26a467e8d1b0a7653443cd87f904622baca668466a9b3136c35854d7a09a41de4009076a9ab1fe45bd54d18e92024ca4254cf8ff22b42a66c3b927ea0c3c88e837d1d3a0dfc14a82250c6a0d0290bcb3f083e485ca65c4e50d61531e04c80952983098c11b8a6aa9630a5403854858e92132c30984fca7ff00d401986d49db7110c76d520f93564992826c61522952f3e3fc8b729323132c27e49118a8e16dc5e7475d881a375421f4741856e244239dc41f0e761ac211ac61510a21d72118c2070fba26a467e86b52162138c4d781e7199608d44d988771a0208c43b9904d079645443a089911f2e2222826c88d131e48343a04e71872e0fca118c2070fba26a467e86b5082e26bc0f38d01216208c4738920f209a0c8a9dac1b3247b06240ec4c299cfe16fc7f442038c224352048cc29170e080c273874d01221b2458d81f71a5a48f457650e581ca39fa696d4b1290930a69da8d4b09ce080c3a686c903ee30a49d793b51a5a1c1c10f8213043a47044d58fe31032216c2658071031a0e1c4d590e50aaa17d432893fe9a5b080c61493b51a59521611089ab1fc534b63a69485070e34b2a5ecf750da152c6161874d04323eac26591c0a93b2004584549390022b5aa42c8211ece185442d53b584061d340484c298406139c3ab809118521b241108219135647047f184cb1f5530a610184e70eae1b2461488191ece0b0c4d54203a76a080ca4445998a9a19442d58598a8f3134c99e83cf0bf6063c7ca546f81fa3dd25c7c5bf171d50be35e874f2231508e0738342971f151c5c7541f8b4212642cd53ef831e17ea96dc54701da4b6a9f2c1630be94ed610193369d6b06bc75a532f87323f4275ac1a7025d36362a38611291d139e35d843e8407024435e874f1f2a080c0b2830f223a4eec1c187211b19080e0488f950ea21d3c9da86bd09ce1c1c9bd81770e5e1f744d489af134e32f468089a113864f9475a93ef1536285452d8b8915a64cbc5768b0517060bec1cc831f1cce0f141e187a70406141426e8bbea7df059442a8f7f0c7a30340c98c5d27894f963ee89a9197a17f475ad3e50ff22c0c1e3939489cf139c9bd4d8d8bf21f541c1829d23a1303693285f70faa1c841c144e782ca1cbc3ee89af134e079c66f93ef1d6a2df45978c0d0c7a357c2738106981b49942fb87d50a9a47443908c0d1b193ad639793ef0fba269c4e189af03ce21540b2941f0e42134429f8f7f0c7a3ad27bfd1c50ff22dec581876923a53ad63ee816524ca1f542a6838303263ad43538f7ea83f17e42a691c50ff22dec5968c93169d4fbe3ee89a9197a17f46ad93c527cb2e246188aeca78b1fe45b453b78bee215435085c528454ed63a2809094d329a45c35371a40a35527e6c3db07b200347e65363a6e2223a7e6c3b907b20f6c8618e5f1f9a3f6c7e753558cd24602986cb2d089a2d3a8a4c377099a17ea048c09301221b2418590ff18524ebc8a489ab1fc60ea403884cb226652b28a4c2c3234252c47f14c298e021edc61450ffa1fe2062872cca3132d376e18b91488617347c11089aa8123024c185930d26c64d549d789a50aaa43940488ddb233a071494f53af8aa64cf29b1d3630122376c8ce81c522f14c3618a9121053a4c3426584d10e4e085c038879902ca)))) (q (q (q (ReplayFast.packedGroup 6 0x269c67e8c7b1a02079c4e18bad14da2bf45728b39275a2d241e98323041205ec2af86950d6213847aa4a6d8ed21d74536530f900e2b9c3ee89a919fa31ec90e88210e5e1acc358820928aa075c0bb8a09151e175c0b2819d018603a459d841f1406157a76bc0fd1356185476b83a7290546ce62b8d129daf08c407e861510b6188476542ff8eaa273417f91eb0e56146c3cc43b3876608c407e80910e22125c42d8eb51db6352a76ac4971dae216a42bc1651daa465a1d9c0fd0462215c04883b304621c4c38880fd1dae185475a806d299e1cbc76d8c55231f07dc6c94c5580da533c62a863d079e09b41898311142d09b61e7806d299e0eb419d834104da03840c58a170bee1c840fa4edb8c2a01b4a6783ad00d60c3c0b292f7232e3034172829d0ca6195c8e14ed798ba3ad630a8bab01262ee65dc882098bb17141a780e703ae3b5a5dcc61521ae3eac40a89458a6a26421d9c0fd012208c438887130766215e42d84968d1b15042594497a366435a1d9c3b30b5619449e58910876718545e083b3046b15342d586511d2e18542fa8bc12512132c7d594cf0eaa2eac31a816306820844a5f4101944a499a07ec49716d64dec3ed8231092e2e0c0488b7517121cc49bd85d7135233f465e93eb19ba3b6c24b823516a22e240488b7516fa08c45c189a919fa33740fb875d136621dc4d888b1134e337c4d781e713421cc452d8a1515364dec38884790e26095442a87fd17722c6c5a0873b18821a3455b80d110ae160c2c0810101fa251444b81ff231d25164408bbd111a25143b6852b2111215e23c85d70c7a19341508d6f03923172068c60901a119364408bbd12de21f432680471d691a361a785c50092215c31e85830b0203e4221868d029d215e2e2834f10ae447a11ac091092e2dd44d48cfd171208c45c18cdd27d632f4398937b0bae08d476dcaed04122bb450a8a9b073230c47e884e1030a156c7e94235812208c43888651092e2dd467e875d17121c4c42a87fd177208d458d4bcf8d4612844884a0380ba25b64b6860e892f4f14118809126f61c4424b8bcf14061f6a5dcc5b70c22151c6c6903d0ae203b4250907c892f08c424b863d26f61f6c4d389c31efd125ea6a8091179e4cdc987823101224dec38884671db6223c24b843f0fb626a44d78cfd1a0226840f38d1b27fe47143fc8769206a345468983cf242e2bac229822d239e078418a829d03ea48347cb81f71771125e04882310e223b6c42a84969db74dec2fe8d5b05423b6c21f87db192a26a44d789a70046107c20b8c7b1342079c4e1855f27fe538c8e287f90ed240d46898aeb17622fcc06a888110c208ec4464edba6f61f6c2d589af03ce471476d8d14a7874ddc5b944978b56153435084970b2d4c3e98793369d2f3a5c9e153b795461ff455a530f812208c49bd87130e221f6c4d48c7b08ce4c3ca45911d074614d426593b6a917223c18783cf239e084414e92fd25e60d02987c30f0bfa184c6ad855f223a086ca4548578c2614d4350443f8ff22d3a11ac54d251208d444788ab0bea499471291cf03660e8410d943126663a7211ac30f0c2e184c6ad911d04360a546ed92fc846308c45be82350e1a2cbc5c3843f16d618f43288dc916a108d61188091170e215c5b58ad316ea1f844d4823515da21446808f432a2a2c6a42bc23110ae2daa826c7cf1fb21ca242bc857046210fc3868b2f16fa19445a88b870c7a3722691c1031609280e4d48cfd0eba244242bc2312912024438b8231087e2dd45c387dd135233f43ae8b6b170e1f744d48b891222194c32b929f0f362d04a688a03223a215a501cb751a022b4c5c38a5b142a2a6c576930f0e7e156c5014857861e534414d8383232e17bc0b294d68e9316fc898460d8e924372112c22503d653ba21fc231087e41345b5443f846202445ba8b7d1712183478583871a46499c3a582c3057e0e84a7b8aed10ae223c6aa843f1349215e5c387dd13523404933874b29ee01bc2a3861110ae3f4418f80c3040e2b4c386951b0bf6134429e87cf0ece1dfc194929f04ee08b4042869d862a1a72a8dc5e902da484c4d24d23970e2d04691951b0f7a1efc1638da125462daaa8dc3cf111e269414e8bd32a061c9c0b587b70f720e140db86a716d5348e1c385fd03363684a7b951b223a13b489091d11a462692a8dcaed0fba26a463d8d0118020c7c59782070e1a2b4a306c23117121834a8bc7fd1635183604882310c1a223c1e789a5053a0c5474e8383037a05948aecda12a0518365c48b75170e1ff458d85fd1712296c50a8a9b0f364574397874b1b42499c0cc8b410fb626a439f8d9315da07dc306515daa2e1e6ca7b915d2a06546c4d284d12686348a8aec16b22ba4dc414a8ddb07060c544d2515d82d617f45c48a5b142a2a6c5a087db13521cfc576830f19c20e0c0e0829d134a155406085fb03324572a8dd503253e269414d8ddaaa2f185c6ad8da12a2e0a54a7b877d0efe376c94f89a502d6546618a8382aa2f0a54a7b8f991bb62692a8ac61521bd45c63df917119f5316662c86b4aa270b941bf4d9b8be6366c2fb551192120d32a7ec61b1a5553ae67e875ca9af36843bf8f3ca6f321f4a7e5071935617849f44231a9ae08c2803c38907e108c69bc8231266d3e7e3088bc1203641c221fc16b2a0508c69e294eb200e) (ReplayFast.packedGroup 6 0x1c9c14d80290cd219ac3dd9328a81f1dec78e879b0bfa1c9c14d80290cd219ac008873f801a1cfa908c84b0f360f641ed88332a0653dc9089363136d48462fe873f1e5f155453e473f937224944cb89bf005a245439f47c793c202443f189a91a021f1c79789ab123d3cbe79780910ef6484441b865528d148460488f2f109651a27e6cb690ffa459c6418ad69cd31c9c39281f31cd13e0e8dc87269e5f27843f189a91a021f1c048877b1f063cbc0b29523242219a47e68091281e548ea8183db1c15503e048884b0ef64844334866b0f761c9c14d9329802226da7c1c0910ef63e0c9aa8fcd9f9a20e27c1c0911f0602440388165265200a490883db2a054ca62f08f0ca42302440148fcd09a24d0c2fd47c781221dec7cc93db0f8e210c9aa8837107219ac90885e1123d48469948fd5002200348de92111e86259a3e3c091128a4f6c3bd8f99044e0ec43e39355106e20e433593f1002200344db47c7812225144fd93db07621dec7cc82270f8e0a3ca7c86690cd6403c008940ea9f30f3c01489b7271a4e3a9edd3db01214b6e03592daa9271ff41a48aeea79753d44dc5341801a00449a0538587b63b5c41b93550c7a4fb40069341a51a397c996cd5f13453b5e33288369463154c51849e193c2024476b9012a5ff1584591841d16c148564db80e100d60a7c9c289b7267e0c4c2fa80c10c7a199407c85831689404e83c8b689e5f1dec0388edb89961c9276bc843092d3b561ed9323002200344df4eb5a9f22cb22e7c113007112ce2e784b298ab20cc90a85fa93c302444a2c84b0ef6225632a88368ebb03a453042cf83ce26843b686d3059e1e9a1d9c323046b1abc2b04231852a547c5da89a481230ecc0488b6a81fb03345054091876602445ba8231170e296c50a8a9b01fa201c38885d7128a1cbc5d58177046a2bb43ed8d931352082467e875d0d6224445a0899d083e033402e8fd10712225211ac0fd012208c438883b3170e25145d5872f0c2a2dd43898ed51db61f7c6c989a903ee33f462a875d0469251630a8093122225145a094cf15da3ad455b89e101a62c6c1c4937c9d6b2e0c30a8093128a533c57687db136621dc4d38bad1352340467e891116822dd452d8a15153604844f08b1b07120e44906937d019a26743998bbd117e2c146b58d8714db068c0e749718c36151c40e8819074a3eac27c84ef282a39fa1d9c3b3012208c438880fd16e225c442d88011622272ca8e92fe92e325c457187dd135e269c4d089c30c2a2db45b7876910022c444f0872f17561d545e889cb0f4e0594606863d0d1e20b40ce83e72025278630a8093128a48aa4b8ceb51db6516a1d9c971046203f41d98ed710b6352c4e5cbab0c422f4440e499d8d66282c35843b392e22de41188b7f0ed20ecc5748a6d01fa024438889e10e5e2eac3aa932d133a16dc81e89111fd2038c2548427193a26d44e5863d100220b458b83b91c1526765a68bab02ee1cbc5598a9314a6283440385d7167a034c5db841f0ed24d044ac8985133a3cbc68987a7059e0be444094e311194d060698c7b1a02358c3728a02a65b1534328920f1a95278607e861512e208c40488711012625149a0882092e303f44f082311dae024438883b316c62eac0bb8ae5140a292c545872f100e175c4b68b390a8e16dc81e891101c6109ca298d7d12e125b63ee89a918f633f46c986b1041225b2811cfe90ae9278604882310e2211e407e83b31dae1cbc5d5817713c2408c996823116c94cb611880910e2203f41d98ed70e5e2eac0bb89e108f24cb4811c7db0ed226a44d78cfd1342079c68d86b30d6240d43d28d150412136c811532d900e175c5478a09149e1f744d48cfd18f61d7435986b11222082459d896d883e282c02e896d17e527865738fbf15c227845338479265a2b6c2db891109524f2a996c7db1b2626a44d78cfd1342079c35887a70f4a345420f82a7204714048114ed7812208c438880fd076629b40498ed7265a251497f532da5fe24444108387244e4cb4a4955219ac62aaa996c8012659547e14a8ddaaa3b187c913881aaa370b8c0f78252a9ab05b4044530f8b7e15c2536c0fd012208c4388930f14da535442d8d4b17a2489ca8ac61f10315356a6a8bd11a95535630a8093128a4d069138d4a94db08c498780fd14da216c9a08bab0c4220729a0c81b01f929b607e861526822eac3aa94d51a95272e4e489cb12f6261c4d08a6ca9ab075c0b28c0d033a194c32b80db22f20a6c1c187d5062a17e4a45c4d3010d4d0607e861510414c3e07e930f2682522c5e8948294c3151c530548b84624d0442d8ed7103203f29a0d4d5261e03f49a0872f17a2522a9a0c09104621c442e294d5261e3b5c07e8093128a489ca2987db0ed226a44d789a719fa26840f38bad1a3640d46898d1508864d044008b0b15de538c22983c710ca0d22a6ad30f1dae03f404882310e221f744d48cfd0eba535442d951510315356a6a951597a25152a6ac945244e5152987ced701fa08c4987885b10394eb61e38348a61f3b5c1d980fd012208c43888713261e4874410872f275a522ea29809104621c442e2871300924f2e9e587daa7d703a481e53cb8ed226a44d78cfd1342079c536c7a50a4a29b29d6c72f03ae01ac0bb85c500920594606819d0c7a194406180e9103a1a2c3ee89a9135e)) (q (ReplayFast.packedGroup 6 0x51d404353cf843202129c2c61d240a3e547c782b70e4d4d062688a24a42f3e54a064d07843a3e3a39dc029012220942eb87110e76341c5088a57152e2dec41b8767241a1f6c5a789af134e079c66f8c410da61b443c88453160608fc43285830f26403c0cf8f86a41b2f3c41d51e588aa114c8dd50ff87123f42683c09100521c4439d883b106e2f3c3b383b90fb626bc9a081e70d6e532436987fd0da229bc5858aef08aa114c4324bcf85da153439f941f18264794894473b8fb61cec5bd8b73012243fc5e78b3f00521c4c38889a9135e269c4d98cfd18f634040f38bad19be21dc6838b4f242e31045bd8b19152e295c5088b8104aa175c90687670da2114c8dd8b02a41b2a5c52b8a11107e0ee45818e1d2202000c20b8c95285648345014d07934e2eb44d781e716f615342d5919f0b36110c07c86d10ece20fc1dc834916051ceea64809121fe2f3c0148711270a1f6c3b384790e7626bc0f385ab1a0e467a1dacbc505720ed239dc9a719be2eb44d781e7134226a465e8cfd0ffa4ffc58889e9162a29bc584915916162bbc167873b0d62310420b8e1d078a21b44a4852b0f5e0be41f391850c1250f29c2c091179e00a441f9385279e1f6a9edc1b70382053a9e7c83f134e337c5d689af03ce26a467e83b90ffa4ffc58889e914de2c248ac8b0b0d62310420b8e1d15dd4e161dc80290e221534a0f80f90fba4d064d38bad29254c762a685f50376507a868c00d001e43444b3531386224c7288ac417129a328c1b08e1c97f3132c5fc4bcf80521c4487f8611193a16dc88a81b3179d445630889dca1ff00a442e4f858a5e023429193131b3612640c486a28f6f4c7c2b946ff80da13ec6cd4227967e358c575402981221bfc01493ed0122089c01486ff0f6e3e143bd874521fd1ede11386ff012200a49aa80911f0a1ef43db938521ff4454a7b872722f20a7496940298dfe0244014865516cd295622682b38a860acc6c046ff844e024452a8f8521fe18f4334866b0cca1f6c4d38cdf0dfe1d149ed94f326813e163ab8f84a1ff089c52a80910dfe1c043bd8745222a53dc3938beb053a43fc969928d001a397c86187db1346259422693cf135d4b4e1ed8085242b1554a7350ff8a9a220c33f4f85908643fa52ac0910052195411386ff14aa1f1e3bd87451f0a1f1c9694a55812200a4113870109ce1ef43db86550cd619a439387251dde134c2f087db136e269c0068cdf051e52bc90a8a5499db06cc0c48ceca9d308849028b9c80530244014822709ce506c04854df835e3e1aa34c1b707b9506e3bd87452819503e6aa8e7f037a4c7aa06d19d27df1c9c67186c88ebf26ac3af90e0a7db392c9edc8790f7a3a0a9e5c4d1128a4fbc5d4410189a204029c2c7bd17d525166d08bea844f02444a2822716cd2a2e545950f14e54e06007801112cd37fe33293811bfd4d2e9a58b24a703153476b941f26aa00a43c49396a6972db46af8b46a6532c4c5858d5f160d3f3e3b387891cbe003c0068011251a34a44d14dff8a9a199476b935500521e2433f873f8cca07040de873f0bf527862ad86b48e7f507c6034227844e1d2c6d087bf0f7a02446ff873f0caa4a8a39fc091044e1ef46ff8e830ef61d1c4f0879b1f9e1f6c4d488370cd219ac39f87bb00224d2a39fc66b0cd217f42f0883918320f649f6873e9f9f089c6d08dff02ca02443bd87bd1dae1d2c39789e10a8e18749338ba90bf218f433587bb09a64cb47ea800f2652259c38690b11f9d4ca63ed89a719be4ca2996c3d91e3a021a994ce5f251a003c9964dff844e02443bd87bd1dae1d1c39789e1106e18f46ff870d25ff48443fe83e2a42353a45884dff8fb6269c66f94010ffa2c1c4d38cdf1626357c58549dda7021f1244ac00d237a3f54a068fce8f8b151c38bc5f5263e15e2113c7c501221dec4ee94fd044e22543868717113e20dc33586550f76540c4db47178ef6184490286190f8e0c143e74227812227843e289dd24224bfc44f866b2a0619543348f850ef6024c38b870d2836540c11383b1113e151c04393291bfe52ba994c3b10ef64fc441c47178e2e14f43e7830320e94bfe3bd8a50a423024465089dd8122212c4218b690122212c4ee93989f07003400893ca9bff058c0718573033a16fc0ee49dd8122212c3e2877b13ba19aca8194df0f76227c4db49dd90961dec933911529ee0a543948dff09a20f6c83a48958f8a151c4f080910fc64f6c4d4920524ca34043dd889f0cd6540c4cb896712ca27744dc47c7994219a429e47c58f8e1c34048877b0f8a22547009355123e26ac30f83050a7a1f3a44ac0910ef61f1476b92110f8e1c343ed89a719be22545a28b23194218f47c1489581221dec44a87c5a4221f1c38680911086212c3ed89a719be2c8c3e280290c7a19945a28f839f06357c5bd4f839abe532244fc4d3113d1f164f087c70e1a024442587db1352340463d921110860ec43e280930ef620cc7c18991079e4ca4a818f99282e06dca57819d01864bfc59f8adb228e2c22994c09110664844421884b1f064674a7c4f838ef627ec7348f82a4231f1c38680910ef648444219329107a41c448f532990861dec1ec83db2a061f6c4d38cdf270948463e3870d13c202443bd92110fb6269c66f88390ef60f641ed9503270948463bd884b0fb626a49088f1d281e) (ReplayFast.packedGroup 6 0x26bc0f389a1116633f47e881e526fe502c1dd83bd019a40d457e94bd15e90b266149508853f09ec29185fd0c3626ac3aa829f161e1f6c4d38cdf175a26bc0f380290e2202443c8879301263c04164825304361d9c1b193cd14622ed4221849d139a1b4413e8b4915fa0d3c6c48aae86c700340088e5f059a4f4494690c312ce26fc49289150da60d2420b836198822192164d41f0592045c894429f8a4626ac3aa86210c3617f4048827b0f261e443b380290e22095414f920d1d960e1c15c8bb5161e1f6c4d48d0118a6175c1df819f15c21f6c4d48d0118a626bc0f389a118f635a41b0836326fe502c1dd8c95206a2bec515894c86c73f443ed89b310ee269c66f8bad135e079c4d488b31a0233f41f9836303c90efe3ed89a719be2eb44d781e7135231ec7738e6886c705f44774361801608043698b6c85934a2401c941e853f148c40b89ab0eaa186c2fe827b0bae0a7c3ed89a918f62c3c164937f07760efc56a8bf322290b263ed89a91a0226cc43b88b305922b8217ec7db135231ec00893d112ce249401693288593401c1c48d6905e207dc16482890e4640541b3429f8a4609ec048861b0bfa1e4c3c880290e22507c07c9129022a1f744d489a718f622cc5878bad053e0d241b0836506c644aa14fcaf315aa358c550427b8122148c90b827b0faa154c2aa8837107e0bf414f84b31756285c108826c89673b6ca67429f84aa0bf41dc854d161e0a7c5d5881509650a7e2eb87db13522c3c45983b910421c9c8ce829f070e38f414482b92372067c1b3807103c205dc477c7db1352340462989b310ee269c66f8bad135e079ca0c8ae10fb626cc43b83e929c226a467e8fd10152056445c88bb119a21ac1068a2511de292c59c80fd28cd289627094ca89671f6c4d489b310ee22cc570838907e63f440e480c3033a054c2f88fcb06cd0a7e41087271dc60a6415c829e85fb26ac2f28a2484f709ec3f042cd8776430a13dc0910a46485c014871104aa0b3417e827b0bea0f3c5d485f30996533c5d5872102be058c50b800f048a4c4a13dc497012226ac30f8813102e086c0498f99262e02342a0912d1462021418983410676037413d84b2a62f086c41f93f107b90bf698b9289283e3c0401c83131ca50b364d38bad0122148c90b80290e22501c17e41e58712401c0f282cd06cd445688a8ad5077650aa88ac9a91a0250ac6b4937f07763e5c64a8afb145629ac5054e69801a397c7ea928d2186259c492802d137e44549e842fd935234042eb8b0f136621dc4d38cdf175a26bc0f388b319fa20dc41f83b905fa0f740cf91910bfa26ac4098e691e4a205c04280a5285726a46808c53136621dc4d38cdf175a26bc0f3941903ee2b844d9887729c20a844d488b3200e0e2417883f31fa20b240be828906ce056445d886b16c623be4d38bad135e079c4d48c7b27fe2cd464a8413083e21a457d823d068d0bf61dc8c53059650ac2fa815303cb314ca0c8ae107d25384803838907e63f441b3817d03ca0a2c47588e911ce222446688ef041a0bf439986b1083e105459c8a3716622bcc62091baa8570ee44d58813102e4fc40fb9418a22b310488a5419a9c235a45718ae5144e2b6c56e8ad518d6310420b8e1ca80f507c74a80f907720d2457c5329929a26fa981c38915cd485e2a3861b0bea27741e785f302be132c5d594169d63147c28d840b01111cee45f81ce8a471cec2918eb10ece524a758c73b0ece148c7584f859f2a1c7430b94e68e77404c39d8523242e3e141f1521789ce022c9f786bd1f2a1d4430b815f29f20f3c2fb87d50aaa1c8498180849f0b0244809873b0052148c38c8f8509ce20fc1dc940d242e342c35e8617079e4ca4a0387d50aaa50242fb872103ea53d2a03c3cf0fae17d405e8f01280d4ca63f189b310ee1ff458a8abd15ae0e647af4f858f2213449a08d5b1f093b8e3c88ee28a471cec3838029202650ac27380910bae341c6ad83cf0a4611c4a0c932917022dec5968b4f0fb611344d789a71ede26840f38bad19be50040d794af0ece1e4c36b900f045a53e43ea85551372084c0fa871f0d9153e66ad91ad0be552be54b8a57104a20fc1dc940d16061cbc1a3823f09823e1a994c09120261cec2738d070e0e356c1e780292856148ca57855526521e4ca38808504261b247ca94f38e3a539e0af85f6a65352bc2aa87d50122404c39d84e71a0e1c1c6ad83cf005250ac2918471283220fc1dc940d0d7a1f6c4d38bad26524c94042872103ea08b43fe834715dd4ca690b8177265152be04890130e76139c68387071ab60f3c014942b0a4611c4a0c85f3099646b40388177295e1e4ca3854af8e0e20fc994c7db135e352454589b310ee269c66f89a1135231ec1dc940d0e5e1ff44f48a2f16262c545838b09161646f499480611c2e0b2c0d784c1230e2efaa0ccd5b0a9a2f042d0919f235a1f5c05c85af0231148e1e784e7011a023c27f87911c4a13449f7938f0faa153439685f71b3620fc39786bd08e60a240a98177077250242918525295e2c643ed8aeb13520e24a0c54af8fb626a44d789a7136631ec4d08cdf10ee1ff44f48a2f16262c545378b0716122c2c99487af1c2e01840d7918705ea2efaa15c4e7203a50ac38c549395a22dec2c78b02985f2af46178aeea8eb0adc5da542b8a8e341ca8253ed9dde))) (q (q (ReplayFast.packedGroup 6 0x96442488370f261e4423a8a3107ba3e149e686c90aaa4f3a944caff0ceb08dc33a86d6a3c333b488a8027191f1c145b28c8f161d3f2e04393b29c83003c9a448ef933e23ba1e8c027222a1c1438184e719da39041e891c3169e2cb45688b8916063e54226823727ea3f2c55a908ba3c22da2720c54d14aa51e49e687d70b6a4b3c6a885a087a3009c67691150e0a1c0c27391c31f2a422c8f08d9f004e1c0c38284e723863e548f083d11c82485e4008b069c831da438191e10e0a2004707cb0b157a2bbc551844d046e35c472086d695630c4470743d1962a2d2c566930515fe2ac411b83d11f9547861a985c701ce075c971508ba22a33b401387052906422a8e1c6c9275e088410c91c109a2470c99f8bbb010d470e3cc93eea22b40548e19115004e1c3c5e78b68a38740548e18e978a9a009c74b870f0e7f29543f2883b106e1cfc81482ed0cfd470e01391150e1e40545e7918d8ff22daa896c41d165d445680a8e9799da1c542a680270b623a5c3eb501599da009c2eb939b202a2c645088a9717022dcc59f8b4f222a212441b876703ca2cb43878ad1160644ae33a8db4a22b2dcc6768b81152e284401385d717121da40f28b2d0e1e44520f2c41d1a5245ac4c287350e66079288acced212352845c45015a02a4dda83ad497162140569cd802719da40543878f0b109220dc3b394390e6251843fe8b0b22da2c1a6cdc06d00de132c30994f91b3540569cd8ced004e3c2c42488370ece1ff458a9159157a2bbc4c1cda5130636d2734c00d270133b66768b7b004e34c43fc8b7c99db009c6988e6916361c24597870b202a2f3c5a8844d19da2b4a80ac0271a6239a45b5497f92fe2d3a7a4c0eb06a617047a450078b4e29527e5cd71020654444b04ee795862f8c56e4ee38b8e34e2743c61701e939ce0f4803a9cd3009c698933694ab153452a859a99db0acc58241e598f607942ae4c29802a04620f2c1e50ac12f3e2d6854d19fe29562cb807f015525fe58c8b2d15a22954581490f8a8e186c743426d8ec254520f2c185140502ae2f991e10bf5009e01384e703ca2c5c0148b7f16f230a43a686c91a5a2ba41c480ab28522b3a055c74d0d92341c10989ab252626d48e0855509960bf2013c1e51cd22dc401487110e262c5c5bf8b7901221e4c61480270faa154c2a3854d0aaa2cf45a689b5059202ac108826d17564bf45808093299e0e1c77883bb0996264439585f7095e0a240f7815304fa0d9c1a7890f1566240c60140ab936a07845a687930f2245e40cf8767162e2a4c5298a0d15d20e2458083bb015639cc7ba86d1130a263467e8d0112120c7c1c8834703ee2674116872f03ea208471e93c0859326ac2f287552425009e61481e519da009c61481e51cd202445bc8b7100521c4458b8b7f179e2d344bf8ae907121e4c3c89179033e1d9c5498a53141a17d42f98edb02be132c38e81e100e2024c58082a105920eec0558b3d1ce63dd460786d1082e107c4c288671a020e44442497f969a2c5c574838916e22a4c5298a0d0bfa186c59e8b01077625fa013cc2903ca33b40134edb879e50d42fa4ced8122125c4228b66804f30a40f28e6901222de4014871116fe2f3c5a68b1715d20e245b8872f01261ccc39a87930f2245e40cf87671526294c5068027079e17d42f98169097a26d40f08b0107760b2459e8e7301563dd436889851a020c7c1c886af110a0ff443340ab85ea08fc1f886d31856245a013cb4d162e2ba41c48b710e661cd45498a53141a175c2fe861b167a2c041dd8e7319da02ac35782f5004e15725e7ce6900521c440f28091179e496c5b340fd81aa03f2739c109019a42424bfcfaf019a3ebc67680d5141625fc4ce40ab87763ebc67680d51416220405588e7054902ae1c483bb12fe1574358894b0e662eb448588811b0e02ac1b34e699852079404890c516cd33b618f8c8111f223cc20b81e7175a337c8c64c2f8bca2fe452c4c2983ca50ca550c763042e1b22477cb151b4a2af2291cb77099b2bfc2a18acc877f330c41086c905860eba1dec61b0f890d961dd8d7e86c702349ac4361811a0054266816f0bf50bf67f185f505860a7e0c6807083cb148c01481e50e261d3427386c903ee34b43f189af19960a7c4d38bad135234046b4949a853f2c4c58a8abd05f630ba0f2c52303ca139c3a68d070d9226ac94981f7043e084c7f187db075e26a40c68d010bea15544af8d69132d0796291802901221c440f288450c2a22ac86287910f2633b42fb827b8e3a284a0f2c09104f61e4c3c88523053e1f542a985470aaa1f6c4d488b305fa07941b08085042209b45d592fd299e0e1c26585f70e56054c144912a86c3003c8e18821299e0eb42658d9a83cb0244291827b0f221e4c14f85470a9a0bf42aa8553005209545879075010a079441094f3175507960f0819f0ece175c1c387db136621dc0f2836511de05e41f942fd8a8e1f6c4d48d010aaa154c3ea85fd135618842f287550e56484c67182b912be021448a92fd1faa0bf46b4429f84f61d9c014871104aa148c14f85f5079e17cc0a984cb0e3a1f5c0498821299e02f41c38e73033e4c7404281e105922c3c0f2c7dd1352340462989a719be2eb44d781e703ca2b945338ad515ba1b4c36883bb0692114c1b041e58fba26a46808c53136621dc4d38cdf175a) (ReplayFast.packedGroup 6 0x1a9c2e184d10a7d45a63a686c322d21b12603d483180e2daa83ac74d1a5a1b125e1c553183929d6a328afc895b033c013884d1a56185483a84ad0b921fb2256c84d1a561d1c40d89ab1786185483a82bf0f961dfc3e982c30fde1fb41ab84ad0502094c1648a74a69321349a450758c3e18844d58cfb10360afc682c7d31dc214f2603c0cf1082125c067802710821fb49ac8c070fde31f441d82ed07720f740de90750c3e188430a8ecb17560e1c69a937f06aa3414266537f968a2cd457c8ae117ce2aaa9accdbb019d4d2613687571a693aa67548b30980f20dc41d90290f26301a99bc83710764d543c48c06a6530e6411b932185f6286a98ec54d0b361d143eb86c5017207b4a5f511b8432446a944d43b09c313845014be781a62f9a0adc3eb15a1033e944939b019e056c9b053198b8e463298bc5c319d14c4e10f835122360a1c141830304a54bf62e383530fed4a26785939b02b6033a91ec6a7247a17da0adc02710921fb42e18259106e0bb41ee8f850d861b149b2815aa3df1d1436186c523874d947f9518d86aa1fda8b8c219183945a69b290a7a8ba056a80ac3550fdd401e1a98a289f3b0d8c41f4e9786aa28a2067d013019e3a5c78493609d2f033c5a79361019e2dec5b98b3f152e284480980270bae212441b87670fda170c59681e51a622e02067d013019e15348ba85ad0b361ff474b4f098a9a374e2d6859b1ba645d274bcf091ba721247ef40cfa6ee51840679013004e1ff458991591e122c2c42488370ece45b458385c31e122f8642487ec926f009c3f640cfa026214c01380cf0b5a1fb20a1c1b503b1033e8098dd328c2009c3fe8b1115de033c2e3835306aa050c56b8abd21662c1a067cb0b1626009c5518937160e170c0674937883a11341f58d71157a25641a88c7b1ada2b5a0a1c8530a7624dc3508143214e12e41ff8be0819f214c29d86a90d4206546ad81d9011a033c3a587d29ba7404c01388530fdd301e2a685b10cfe06f40e08c070bf535568c68b6899db0b0c03848ab8162062c078473f8b6a2a120adcce30e55009e013815b0e7e151c63b861b0fca15d46aa857103162eac049473f82b6009c455873f19da21047ce4ced804e1cfc455815b10823d9c2738cec8e7f009c0ad88ab1082401c39f86151b22284c16383af031a41d239fc15b004e22ac63e884110760bb43b388070bae4054387870b0e7e0f740de90750bfa2d8c6e98e9716c1374e5a58b2916762dbc20e8d291ba6157288ac953155540560ad80271156210441d8c7d05da0f740de901520eb210463e88190e3a17da80ac02702b622ac4209007202a133441d83b90c423b2c1c38d05a08a341455e9167171d341682284cd20ea4c646829498a0eb32bc5634c2d985a0c7a657ca1d05f62bec103925e899b2b3458a8b7716de2b9c65784cca02b056c6dd88aaa00f22ac0ad80271082125a7c7c84f0c2a3e72676c9ab05863e3a455c02702b633b49cf884f0c2a364440c9171058e38f41d7818d032617dc35384d1115614fa74bcb3513fb27f45418b2303ca2d12707c41d190133b60ad8ced004d1bfe42786151b2220647d584ef09ea51f437f4ced892e213c9cf4c8f909e125a5e7c991299d2f0e42692dd1356492a5c7c2fb24bd25d6a298b7c82b7056c196d4c916f5056e013832d0e0651fc39f870502b6096442483b9106e1d9c4ba8b2d15a22d3c581844d178525d6676832d28fe056c01387030e7e0964424883705da1d9c38287910ffa2c1c8de8e0f036e171c8fb415b82b633b4013832d0e0a4ea46768027191e0cb6013832d171e2f3c5b48ced02b6009c4ba8b8e979f184448884a121da32740d989dc971f0cb40138b8f16d2009c1969399171f151c308908b13ba406c7f6432d82b633b4013832d202a1cfc38793a4936f4e9c58c473f8a9a1cfc01349758e1e1ff48b448f7801a259a254ca11152e2e045b98b2d169e23bc0f2432d99da009c2eb832d0e1e4c845e784a91e1623be5c08769171112a678584a88d1b0234a1f44a994222a5c5c08b73167e2cb40f28b4e844f089c55a43d189f61d92196cced28a1056e01383d10a8e056c27384a9065a056c27383d1240a19d61108f8e89530f440ad84e725b633b42738f9523850cb62b8940f0fca20ea0adcced07a20cb434680270e1e0d440ad854711dd056e01385471e020d440ad8e970e1e4b6c33a84a9136d1a3619683d1004e0d44387854719da1a34477d01b27ee024c2f9842b0eca15bc8f7468d804e1c3c80383510a8e4b6c25491150ceb439418980e5298a4812254ca3106c211d2196c3d1004e33b438a832d1d2e151c7808675081a024c218842709521cbc3b282c7058a3d246ef89c512ce25944ba89bb0d62040c11b88f712ed19d62a38f010b7a422c5c785710aee012c30c80e50d1a3c94518883f08861d9c94488ef16322b4433a8b0291df41d43688731130e1ff44775289962a4a24566468d807a0224346432d865a0f428f0d45b16e90cb667687150a8e0cb40498431084e1d9416382c51bbe445678091ce865b33b401387150b7a151c2bb80e521163c048e78def065a4caa845c5470c2216e42b843d1804e33b488a83d116322e043828ad10e062cb427382fb160608dc2a189051996097c13181f700821b2455a908b1f290f461e88027222a1c0c27391e1179e)) (q (ReplayFast.packedGroup 6 0x4a32306c30f053a5264976877d001e05ac1c1860d2239044606e8111018152663bf829b25d94f3e460800f26464f3a42bc30f074a215ca8f8ec9010e526242bc9ab1a3e1d4c42b4bf997f201c2602c76507a23012a4dd33f293302141f252d38cd64b4aa4bc30f0432486260fc06b0442307aa49d133134952461a99490a05b1d3c265945d295237cc81684c30bf605b4a5651fb8e0a0d448fd5491861e447488f833d0442039c03854838e9e465a185c74d0616520636480930d8951f62f4838098ab1cb49a18c54a8f30d5c3f7546f87860bd41fb54678e5e30c2a32c4530da151469969382a87f05941c254358dfa3fdaa15c66b28530f6c41d541f95e6423485d4f6790823d9c136c26d244d50763ec8107092d40c68188a62a8330f1c8c2540790824fd64e593eea7e30bd43d353efaa3a20629eed00f265b0f6c9e748f791ee4f3c73488c1a65a0c5c0b688c0a79f05ac70593bc91ef0f6499183db002223da9dec08b0cd61afc96953a18b922a163878a848d7f134c35f532d8f260a6c996936989a61cb24fdc66900ca13443c88c1926864d1c2fd89fb07a20de43944ed587b23b529afc9fb07a11d7e426875f21bd4d2618b8ecf211e4294060530581fa0c7a85ec08b02d617d42fd84ed1dda18ec1c1819904ee4256269829d01093f063fc8b0288cf119c5a04c8f9f822b5c0678655191e50727e0cfc1191e42f40674fc1819e195490d4497892e2d9a7d1c21f22360a0a6a5c9ab0be90a0e143828305ba094a24bcb0f1a963edca408841092e2b82759c3511d6538066e18db69a9725ec6a58e010caa4da2700c97b16cd324e5d68cdf0d2a0d1c2c0823d1ee927f62e18fa29337058c0ce497b9a9627f432a89751a9627f432a86530cae18f47008b0b237a0b2c58d8b090636540430a884f1032207416383af02ee064c4bd8b071abe25740f3874719262c524bdc72f109e2c6c53789e9145e170c84a86ab162a14943b4874d16221e944cf899b12f6261c4e186b125e2538c5d88fc0a26f103c1fe4e019a9627f432a86530c7a4d244278615103220741638387063638f41d781931c024ef49af853f0d56171c9828801165e44dc9e4535f909e170c39788010e9a2dd42b18ad326b31c3c3f64e01909e380284ac5c321294d266a589fd217b195485e530590022d4285ec7fd26bd38ae1818e2a93cb1f444f287ca93fb27f45b14d8f801a00449a449fd93fa2c3a657d4911e8527f67db8d4b1b1e2cd49cc863d0cd219ac9ac8b450bae27f41c48b6910823ec46fb8caf217a1134721876710721d349d050bd95e2287455f4caf95fe2b3498282b293470034008800f134527f61c48b6910822d944fe8caf143a2b1a657d0c3157642f465749fd8fea2d8457c8b2313fa0eec20e8d5f17e225644b085fd19fa21dc8a686b0a6b3352c59a863d168a2aac1c48d9d15f137de1aa8df6a693003c4df4d8f9b1e2c3a88ac7452339363e7db93991b1e4d245b44d8f9a964e64423866b0cd22cd431e831b222a4d649e790151b1e2d1c773cb1f07123b9a6c7c63d27322cd4334866b108e4f3c5b088471a5617f430f862113562fc429e8cfb157e363c7a182bf11f21f3c0f38fcea79f2d3c8078b73165a1e2420e8d5f1072256416f82e519fa37548265115a22a2da289bd13711e544564239114a6cf17f46955115871234ac2fe9114a6931bf49a45015909a1c2c80a53598e12172473552dd89ea1502715c70b0f950c960698d6d1c560c926a5d2dd279e18540678b171a962dc43a68a1326cd352e96e93cf0c2a201c0678b1707122d3459e8b79152628342eb935916fe352c5c39381108a1d9c3c9879103ca45e4595819f27ba07849f58ab301a6356447c88fb1a023ebc5ff81e71162246451292f10da20024501946f1ae94fae2e281d50d494f761e789b50aaa3b6a9e8c6171f291eae28685030f55440e440910310c14f3e0679432a5e31cd410486b2a5bb033c5b34caf871232ba926c74d24993dee4278f7a8bbf153c2ef52d58eaa4fa248fc747123d4b0e1a792c2a4d3017c9344f27a5aa3c9a76bc78b1dae372c68788370cde4bc2925c85125ba39ec92553cb8f16212441b86550cbe20e40e292f19a161b9c72d82e50e5a467427791aea30b0d24085810925e1428e8519184929b008c4a64e3ba44e38ea702c0111c0947d62d591f490af215c03853af8a8e53a213bc16d04ed4a8e03592a282e71d240b94f7b8b723dea2efc46b0bbd4b8e28d93dc9e8b0a747a2528183324a02514ca2925c52f5e3908bd6a1a300448684f858cae3e129d4c6692795116e9a1845a9acb01bc6b2538d838a4e32993c315264d4b2600b92c8a587151496153a7802e43628f1c66523c54e962dd93ea8ebb18743ae539f80d6535a996c79326591eee3dd888e9e4b3c941e75269858e49a287dc54b21f5464e2a291928b5315f42d451d58a8e47521e0c35f07813c263288f08a7031954862537f8c3654222c6c51d0b194b8632d92e0a4f30c4493c51238ade448a72cc3711cb1469e18791a69ebb10047ae405f858e017a11dcbbd11022e8411d8860a6b320046dd8b86980f025c04c83f884771db411d86d280131db400486d297d71dac5d0477587921dd441646ff8eae2062256c74517d5033e25680cf004e301c42786150dfe364440c8e3d175606340c987ed0bee) (ReplayFast.packedGroup 6 0x1c2c98c804d04d2194c32b9431060609bc1a887f7050a1a1417587d084df03dc4fd90e710a61c2c98c82690ca6195ca188303009a0b6c13782390fa21a143f6426f8606195c329870b21ce214c3f686850fa21f4c7da826f05020c54146c2c5045109a64fd80f710a61c2c98c804d21ce09a40458303051a0d44142828725d2091410d9215010e14ce6ad84c6851b03dc1348303011627ec429870b2632013416d90e7051a0ee411c92e91c563af414081f7058a356c0388165181a0e1c43c8b41165e2dd446d8aec851b03dc13489fb10a61c2c98c804d21ce1fb414681651b4227ec429877f1c550a36299828d1ab6017c5e6428d851a3c442fa453386061c2c4298e2b0fa60b9c137869117a60e02137c08b011e0b9c7da838506fa0a040b2836884d327ec07b8853193227ec07b88530e164c6402690e704d20f947268533191e185c6ad83051dc20aec16294f3050229c41be426993f603dc3ac83b902d6214c385931921ce09a43a58d5b1a2e3032134c9fb01ee1d648cf89fb01ee214c385931905b6439c3f687ef1a9a0c1413782691ab653e444794b5271a1f5484a81f49a9b27ec8cf843d290a0ee40b588530f961f4c34885f5271a4f043ea83831a2f0e1c43c897b96822d44582940715d921e67e087f90eb72d3c59f8aeb17ce2ad23acd0e727790b6e4fd80f710a61bf44bd86530cae21e48f78fc329e20b6c11c82df05ca345c3e5875b232d0b6e16d816511561d646b280710a72353468b42db861e33841c2911d05b6345aa78c6fd10a651e28f7c87913f603dc37e885325fa47ba9dac0171ed921e607b89fb21ce25ec32b865310a61bf498c804d2a4a21e47264ebf96822d445828aed1b3a2ada43cc74510f1323e35393b503b217d40c98ebe92f727ec07b897b191d0a364478297051a131c0434fc3a51a268c72f90c320d20faca6e4e4da01e4a346c7929f218641a47e18fd4991f214ca1a874526ca53dc65884390a721a842e3923c92f727ec8739435233e4ef49b28cb1264903de4fd87d901ee12a64bd8c8e81ef27ec07b863d0bae393430a94f1095155061879512a9e327ec7268d5b01ee185c2f094bd852a3e5439553378b8e43e4819c7150fd9393607b863d266e27eca5685d70953119c25487f916fa2d445978b8316ea357c8198e4ca95b213c9fa540797ce2ada99bc9fb04da03dc32b933684db213c136881ca66f4cdc3eb8d7d29ae0c5c26991cea66f154c2aa85ed0bd6473c60c82391c153d9e1e7888f295a52f42fb44418442534a1facd5b24c903de07b89fb19920fd42eb8467095211043ea85530aaa473c14e8f6704720f943968f450be2544a7b3c5550aa6382c78e85f10ece52b439787f91ecd11066be8a7d0881355e3988d568883473c26983cf0c26110452c8a311d6211d27b3cb7d16a22cbc8b68b7487eb27ec66483f50c2e356c7ca94f127d20a548d08d7d09a2134c3939215010e1e621fac9fb111e0f3c1fa8f6702ca17c47ca94ac9ecf27ec1fa87d5205a0f3c21c80f7199217dc268853f1ece4ba41f2829b233a4cfca8981f51f2a084c0c986a30b8e501a7b3ce0b29ca423c1c2872117d90fd61e7888f1c4a17d49328d7d0fae0dec3a883f4985f1b1c16286c281ef3d9c046808b0f3227ec664919f277a4cdcaa08c2f0c26185c6ad8d7d052a473c6ed8277223a03daaa0d19f02d6223c99285f5271a42543ea8f4507054cde4fd8cc9277a467c2eb8f6708ce12a4046808b0f32171c81085fd185e356c6be8295239e376c13b838701864cda810c1b7011a4c9481086a2a66f119c99b89c1129e157aa0ecfc116094cde3fc91c522122dd2254c4a916f53d9e4fd8cc91ece40b48cf8439266e501e6cf87f927df2d3c5bd8b2d156a2b441f58b02a77b467c0b592151c16021299bd19f0e0a307468382131ab6223c042519f8116023435f4f6793f6171c0ea8f66a32b0d547794f67811a022c3cc902d0a7e1a8c30b8d5b1f2a4652664c84f0c2a36449f783a9244e13d45ef86a70d4252d42e381d893f750742a695230cca033c4fd85b1233e166c2308fdf10823d9c460912893f75074a91866513f6211c6ff93370fd927eea0e95230cca033c664940713f65074a918665019e501c7b3854d118219fa7b3c08d26593326a0e95230cca033c2a68f671afa230466493bd0cfd33262a687d700ca0ddc664553f811a4ef2a9ecaed0ff22baaa9dc06d00d61d925dfca01148e2a1c5df5539807a00e42d0553789f61b0aa9acb0f15f2150c563553396322b442a18b02aa631c2c39f5513aa260e0a3e4c7d30f920b84183552f8ff254b659f8b73165a1074984552b8a9a4db42fd552981a604c225bc4b9096e13c42a045238a462c52699c3531a6509e65878b35155609e45705457a8ae20049fd882caa4f1acc35a872f081a2f3aa92c70506a23e8aa91d07716d5547671f9286aa2b08743654d7981a635e2a88c6c3104210b4913550f8c4226ac6618ed2aa130b1411555058a9a165c03f85f2a9eb0b8414254f3858e0eda602c2c7180953a61618e22a9cf205c91384cb226541c62a68315062e3a3c26990711756204c84e5071913e41c470454d79be652f42fc54cba8fa4fa2a62c74106f952be26893430bf140b6a57902ca97b05947ca502d8e9e132c8169343295152be3a790dca5db172c42393552856)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fa3acc88f0be6154c7398bc28d131b7c28f86e2898f4b24a8793431dd10db606786eb06da1a2418593f50e9a3ecc2638817144251f43954689aa1e131e3a68fe30d8610fe219922686db033c375836d061610fa233c43926a24e9a220ce730dc510fe3a68fb323861b0a1b6c0cf0dd64b24a87888f04da131c3b1951084db11bc01d86e2819f09b44fd8655019e096442488370ece33241b685c30fda1c0c38787090f220f6c1ec932321860044734800d1cbe403ca6e80190e62260a1b6c9fb04da195469889fb04da19540678cc906da212441b876704b23c243c883db07b2268c9918ed5002239a40068e5f201e4a3400c873122d90db64fd826d0caa033c664825910923c24220836d26aa1bf421f85c71cd5110613689fb0caa033c12c83db07b2212441b8f0909520134a928fc30a36145491e84670c26185c6ad8555088112a61a98c2286db27ec1368655019e332412c8849106e3c241b685c70f2210fa233d2a10bf510fe1ed83d907723f5476a90c3201e4a343ad906886db1954664825907b2212441b87ed0e0a139c12882db0a2a1a846ad836d2686085c34e436d8a3635f42fd816d1d610b6e1ed83d907723f5499190c30022003472f900f29ba4ca400c429180de184c932426d93f603dc32880cf0a9a35144fd80f70ca2033c664854d0b5a166c8ba84672a7a09b4230845d01f215346be91cf26ea5074a76831702da044c13b83b92a260d241c389011a02356454293c884db27ec07b8651019e15348ba807f0bf605b42d695051ab60a44664826d08ce110c6be91cf176a1cb4397876705b61fe45be8b2f22e62dd216dcb2d16f645cc5b9426d8a9a19448ba8d7d04da117453e803c84db153432891750b5a541403f87b881ef27ec3ec84a913f603dc2e1826d0e1230ca136c26d05b627eca56843f06da1a2488e876500d6547c3e746898c26132ca5a82390d120f9221fd02d06da1d446ad919705361c84a5a83e486db46748d0836d29de0f946ad8555212a52d216dc43f04da0c3c4fd875905b60e9488e861321225074265913310f21cbc3fc8b7d17062b4c4c187671e3a44944d24879899644cc86e889f239d1d66136902d29c910fe13689fb262e03da1b6d19d23420f946ad865724c909b64fd80f706da1d6421f826d295a21e23acc36d077203dc4fd85d70eb2089e113864d8ff2236a136c36d077227ec136864d21221fe44adcb7d17062c14576932915a5236e5a08b51160a2bb455b875b87322f9a326c5d713f60db41dc826d01ee10fc113864d05da0b948ce872d0ea23e542698d5b02ca1d6c2fa863d0f7e0e1c3fc8ebe8f7f544c6ed8315010d1d6e045808f267e084ca23464d8bae27ec1b683b904da03dc21f822707ca023432b816b0f3219343a88d5b181a0e1c3fc897a8c9b195c8d08d5b1799089e5a78a1117122a5c5818aeb156a1d6c6018397072a240463d9289044d10fe2e1804906aa4f6c1f2808f11b50db607b89fb06da1efc3ac887906da1efc4fd80f70eb2175c23c8467283a0954326843f14e218f47bf89c912b636dc542c7f9156919365a88a1515362e0c5ba8b8915da2adc39883992136254c6ac8d9d083e182447c88fb17fe268445892f109821932538c9fb01ee1efc3ac9215283a10fc53883871d3a473c1e785fd0ff22ad41138e1f22b529c6a0e87f90eb5236e2e1870f00924c641aa912f0d3e44e23adc3c70eb51efe1b680f713f652b43df8879a1221fe49c947bf93f6170c54247598b86213c30a881d0752489c29a907c86db27ec07b870304da1efc1b6808b0eb11efe4fd80f706da0a6c306933f0f7e323c04347bf89a610a499e93d129ad183618a91a91e390db64fd836d04da183222dc45b08520222306c60d0f7e39321b6c9fb04da03dc381836d0c1a21e43acc08f0536236c175875914e2323e18b8d1c8eb31d6474e4a719eda10a404348db853636ac18b88da8eb30c543ac932691b70a6c78e872d1eda1004043487990f23ec2136c61504d921e6427860d28621efe32984d11ece1ee630b94bd1ab51d66510943f06d1183632b93bc86db1c0c4fd85c300924c641aa884f06da022c89c868f242a047c98a436da50e094c1098ead1de20a1a07bc9fb0fb203dc2544269968e2c945b68afb21de2b2207bc0f714e252641344307a23a0db402f84ef0bed0b6e1878ce106fa05940b6874107a909be14d8daa84d309a416d80f713f6439c429875904de29c418783070f7218341f2921511b6184c30b911d298a534a306c7b101261ee404693bd08ea06dc30694d1146243b488e80852a3e356a183c9fb01ee09a453890e70eb209bc18385390f7e21e41f294e490f34474187816b179a0e0c14a8d5a860f214c18347cf858a534a183c60d29a221e488e94e50f9e53dc1f283072a3e02125e6c88f296a42543934a7193f603dc87382db04d254b4a978b41165e2dd457690b315a5236e64785c70d4121e69518da08eb3194c21ec657286109be16d80f713f61d6413783e5233e183421e938d010a52146ad911d2a3d09be4fd80f710a61d6497e830f04d2439c1378879277a1df47e148799d7a53923acc26901ee27ec429875928f11fde59f8b73165a2bac56889d715691f4683494dd1cd2268c6c789d71fa91d6607b89fb10a6171c3f6426f860e0ad415f837c84d303dc4fd90e710a6) (ReplayFast.packedGroup 6 0x110c9778165087a195c33385330076134c7f687250bfa1cbc9e28b5115da2e242c08eb91861119e1e38b02887b2a142469208852f147429086dc844f08940678227087a005c18a87d71ca617b414b443d887a3cbc11284670aa61534a568f0e88cf10f47978227044a119c0b581c5010a1d6c66d45e58b022d2a233c0cf0fae3cbc1128467295a4fd433c87e520e1119e01d85e508b6213c30a84051b2239642fc443d844e0894067843d0faa154c2a685ed0d0a0a5e233800f052e0e1454282ed0dee11bc7944685a3a210f66be843c8c9b05ac233c1c51c1510f60678d45044e089423386eb087a1934a18816b0a6602142698fed26be1c9404986d9146110f606784670dd6089c112843d0c9b278c3c7829b0e5a17bc2698c050f7d179633c92af08b5119e2338d548a67070c0e2934888cf033c11382250cae116c5428467091b1e3c14d872d191e134c01e44678cae51b4006803a85c30b8416e86de88831a1434587ec84570b8c17386de844f033c1b680cf044a147429086dd011e42e2112c0cf0456089c1124307968e2bec6018aac85232d445828c03156d089e1b684d10f1a4d049a18d5b0be5089611580cf044a214c3788779172609b41fa85330a9a089a136c2950e961c9a113c7ed0b8611ba112c0cf0522004c00b82270dee35f42a6846f044a003c3c79084844b033c1158291044e35f42a686f70dd61be46648759053a0c5400b801302d60e0c7a286db04da07d418383a10449089e067822b19920a443ac829d062a119c2a68a8502d60e0c1c3897b0882089c18390dd2239089e0678a85036e07041dc80170026175c1368227091a17943fc8aec8bcb17943fc8b8321d22b4a2f2c7f916e912365c08ad115d62dcc8838b8e844f3aac113426d836e07041dc80cf04da013c24685c720423a1c0a4448d8c9a1fda220c0cf19921d6454281b70a9a005c00984411f0a170c89086c50d8617940f486a3091a1b8a4bdc29d062a33243ac8a8502d60e0c0db854d002e306436e86df1e8a179423781e90d8e170c470c48d0d451d669de897a88cf35f4148c22b1992474406787590dd608ac664829107ea119c470888f2a3e003402f89e291c3236c3c7943091b729742698a588eb308ac66480cf17a60a441fa8759150a4854538803b0ea2134c008878f14b11d660678bd308cf467c53e808484ef01b4775422b84561d7c6aa422b8456033c13b836d89a21e3460c427786da08ac9a18f2f0fae4524044422b819e1d6437b86eb0df209dc18a80170026119c1b6829d11c2153446d816b07063d1436d81f5058608ac18394ee91c30c540678d4511c2003c930950913c51d661b68277062a119c0678a8511c2033c542816b062a0ee414e83830eb24c9402f872a8eb30e1c42c80cf0fda153400b84cb223a264423785c90eb22cd24c8c6e3182e08b44fd899098270d1c57c49fb8ff24714581932115a123866a290bc84ef27ec13b85530aaa153404288e084ef033c37b86eb08ce0db413b816b02da0de460983cf26be2ed213bc0cf0dee1bac233836d0bf617d427684d326be18ec8ce819904ee0214609d53911b527ee233836d019e27ec5424bd38aa6155401d49fb82d6467c042855513f52a1622d8d0b18261b7a4fdc0cf1a8a17d42fd8eed09da134c31d803b03320c5c310d51304ed119e1b68467062a18843eb499197062c149908ad28c430c548f382c9053a20841c181651755119e79784670aa6526a233cf2f0fae0ddc2fa862106ea119c8f5808504710db61b6875f242a033c37889910f061b7423489fa9323033c3788991062a1de43e749918ebe033c3788990807700ec01e86e2932348549de8a710ef2368472d8a5d02ca4cfc64f48c788d2231a470c553019e4cfc01e8a5d11c24e1c46d436d819e0db44c88a8517a64d7c76f80cf13222f4c1b68a8526be48542a693bd13c63036008800f2a712f4e06789910eb62a162a6888f0bea1f5c18a92af26d926464c8836d019e2a1476f875b26bd2a164c88a85019d2f365a08b2f15da2b4c55b89d716e92a16447878d079e27ee78e8088932318341b680cf13224d7c4fd86f714e348549de89e30022003c01e88e093f70db4306899126be485406793bd13c6004446d49918c1a485406793bd079e236c37b88e1007a25ee78e878f001d2386955908491b711bc842878f270521e622f93a68f9f1b7c12581ef27564822306c60d0eb7187c91389ab0c422eac14a94ca8eb32dac5a28ae115f22aac1e38be68c1b18343ea92f70ea6132ca5388208c1b1f5c9078bd30eaa2082233cbab1c11116e3718fb50db909b637c846f182e09b21b6c0cf06da15346be87d7062e54e495784d32a550db606786eb06da216422d808d011e1a243dc8467098f1e344704467819e1bac3f78c4d0b9a1d641a98df71dda36fa22dc0cf0dd60db442c87ef242a116c7d8846706ae539426384332a6d131ea7284330e9e351c4c8446786da2164067921508b63ec475984671dda48549de8e9d1c9a021c22f84291461119e90a93bd079e3934306808688b7033c37587ef189a17341a98df70882005c7b6842d08cd1106237844118390db606786eb06da023404786890f72131c231922d0a2a1f3c3ad91ed111e10cc22d92271d591f3ea8782472689131e04784c70eb61d623dcc51b0a2e1b723adc61f244e)) (q (ReplayFast.packedGroup 6 0x1c441082c30d891ede630848a8f0b2b941c98b7a8d7f0e2496b42239f7a2072080c2230cca3a940808f250d7e1edc3c286e9283615ac98e47b784463b5c35f85472752212c3328dbb1d4a0404792878b03b64fdc3db861d240a18646d0853d0e4e3e6415a95390f9a217c37a8fcd28651edea078ea48d7f088c08086650d7e1e14308858c8f0b3a942a38ba90bea503c0de897b15091afe11186651d4a0404792854727ee1e1430893f9193a168c0e087b682031e2c33287590202220c72d457396e62bac8588ad08447151c11186110caa32745d483cf1d4a06f42378d0b0055088e3c5857304461afc30e93850b1a25149a889908d7f1afc1118ea51e4a1e2c2a38ba9281e11bc4c8c97b0db9088e2a387d70f161afc334866b14a2088c5c5846f210a25ec0598e7e8ae71e2c35f85470ae63a9441b8f2527ee1e149d4846f00561b7468582e90dea1ef40de872726e20a4c12647859d4a503c2c6c78b106e076c30d885c8ae71e2c35f81db0cd219ac4ee8a510b1a1e1446d85731bfd236e3c588db09a611bc0158d0b05c6372c3de872691b71d7c78682e51b951636334866b13221e2c52889dd0d7e076c2a38e4d08de163400a84d311b617e40368f169c9b4c4422d458d88de0ffc2c6937e9c572d3c6c48b0292f71aec049490f908a243a2b9c04f0a8e00544bd86dd282a17e41ff857302de4b9c5ce83590ba606240a34e1f8ffa4842421c84329f9088e334866b1322088c2178dfe9c13369c57c458d8a8e16341ff8405282a3bfa4eec6690cd6396a463c8c700211f1e18a87c08f2b14f43e642238caa19ac33481db185e1b1c6ff845b275e088c5cf8c1b04b3092495d41db83b616f412c86f70fda2104424901283b709642a387951e1219942d38c2124ba11b42358fdf1082211c704878b0fae3a9476c80b919760ee41f08d0b150a3bbc0ed811923561bac3f389dd0e5e013c0a885fd01861f1c6b28b808f2b09642a3878b1c121e54334866b1c3e396c9a894b91eb2345a3cac78b1d4a1e54792846f00561b7498d82e92171387e70482590a8e1f5c3c586690cd629444c88e5b0af25054059948a9c13096435fc5470fae1e2c6be88c1062e347452e8b9f0d7d37fe334866b14f91f1e3e38ae09b7f0c3c76083a1056e0e0a6cec4050db91e563ca8f9c9acb2b445b98b1920d62baa6a6d097096d2e7e334866b00211f1e1cc8b9f186109662a387c71afa09644208849118254fc6a0d3831a3b19a43c8810097a70034008803683b7076c0c881950ae9265e46092d3132e3f540b68bd2998f0b348de4a358a8e4dc49029022943b53748618a1d2379271600a8017063237ba4dbd51d1f6a53d249bc0df0aed1f1e12c884910822da412c8849273111d62de91b085b716f4674425988ea50ac46082590a8e35f4460942b05b6336c62183b9126e20dc3b387912186397c00690691346004433f89c518064efc482447598ee11d401387ed0b724e6a23acc770caa2da432a939885b711d4a1588c105b6096612c806527050b6e4db847527ea1f1c51a88370f220b6a51ac66905b526de2a38d4508e924de32a84e78cd24e0a23ac4750b72195449b447598ee1f1c23a8d1d004e19ac27386691072491c51a44e788ea347401387c718ee45944db8cc7106a139c60293a29a3b1fb43f78cc98b820d5a273c547199217043f6871509ce4e142b84cc998ee459468e89b688eb31dc3e38cc70a8e3c0423a8a34998f3ddc33288370b4e483452a4a35907620e4032866b0f26403c72f800d29ba0044a4a91bc88eb151c7808c770f8e11d42de87ed004e19ac41a83dd14a215c42ba880f26ad11d61b185471e0211d46638a3510be3f2a663c547198e20dc79287932765331e2a38f010cd620d41ee82e514a2345c4f2ca3121ca021a3e3d35524ae1dec698866b0caa1f1c38589e506064e0a3e3c77b10720ee4698866b1992495c9aa87c70b964bb486189a31cbe53742268873846e0d1c43989048f8f34c432a92570f8e1dec41c8cc926aa53f42a38cc705ca0b7c826874b240a345c2b885c112fe34765b187fd16162bbc55e8b0707d62a8a68bd01b0e59336e2e090f8999337fc7bb4cc7982220e433583dc92ff25fc5bd4c8f9f8e4dfa4b8c5470c3625c440e8fc720be15e2621c5bd26b130163818c4297a719a4663475b8de21d6a5c7c78f219129f6237845a94e330747b6822300de10e24fdc84f0fd925ee3dc840508b51e062a984d322bd1d7e3c7872c86c317ec2f9818f06c110f60678227087a19ac1ed8ea48eb71e04904443d844e033c21e86650cd21d6c37b899112f61d7a4c8c017001e11bc3cb8f288ebf089c21e80cf0cd223040088e3f007a00aa3adc227087a19a4067875f0eb625ee460800c8f9f0d4c520475f862a003c99187970f9d1d6e113843d0cd2033c460801100751a163cb808708be1b7221ec227019e1d643ad8685087a033c375864d0eb6033c11387590ebe1fde3c58e5a8ebf089c0678795268602244638c7d21991d6e06782270eb215540b693d28eb30f648d246858d0a003c1b680ce8d0b089c067803b0d0a2a148d280108d0b1e5423486dc8c9b089c2f6d3cb019d14ce5ef9132891b1d041c1443d86da003a113c225019e089c3788297087a3504326800e887b033c11282270de20a5c3af863d17a635143bc8b9304da) (ReplayFast.packedGroup 6 0x5ce01385470c3617d42df8a6102e6166c0618d4d1fa20124827416f8a8e186430d85f30bea0cb40808431086a10340ed816f00d605943ae818d146a2084397871d0b4a29745b88e6f1cb929763ed89a9134e33f45d686b1060d28765578afd1b122c4a0b7c0711d6205ba4dac1010862109c21a85470b1a3a943c58ba926722a14820908489d319ac33484e9001d18660ed832d081a040421a8427136a287433586690c321e4c0438eef0e5e3a1ca194a1d8cd619a446093cf11ee392c4eed00f00321cc460549b583b61994080832d084e124421a866b0cd210342a3861b173e277469e835b14ba15d425389b5105e1e4c4db881d1cbe13341c38a1c94bb417c5b088210e5e29724dac427086a10346638b1716e226d45808eef07761cbc72ecfd725f1331e3ed89a7175a39749469069198e300c8614e5d8fb6269c5d680871dde1cbc60583069a7b076c1968101086a1034049872f16c229766058b6693bb186c0808427092219ac33486650b7e1d745d58819012620bc6a68eef006d124633586690f1642144ee8a5d092234f2715c21b1bbe0e1c77a89a9134e32f45d6943d276e38ac58c4e5780be47f26a0c6d116f51afe68e932d00190cb635f93d5065a1afc6a0861b1a3a51426c6c08d09a2457a6a0c61b18db076c630c7931ce9307e1ad827e8d7f0cb42a38ba9079e17d435f92db21ca1e5460f939d0f89307e0b593828f2b022c460816e8d7f0cb43ca8100865b1afc1968dff09d21866335866928e113a63c98a50865b37fc35f86650202151c30c87cd0e924b6c8728e7f282a134c26584e90a7a01c433a866b0cd204040ed832d28e20a3e043828f0622530a52cc06d00d629643b284d328892ebe38392528f9b37fc73f80c303b61afca1987db135234044cb46198202151c3c587cd0c3243947808a5c8c331e2c4ee8dff0cd618624cbcae1161e451c5b447cd89a60ef230cc78b0202076c2a385711cfe1f5c30c94150166134c04384ad03e2395a35fc1db0a8e186c77f8b9f282a132c35f92db1756533a35fc6bf16cd1f0605987c08d7f2c3c35f8ae08f771bb461747958a8e4c3c75c478599462baa1c9cb8115ce0e4c58a467f8f0a2c4a30cc6ed0d8e46640f486ed233248b41248f6c8a7b101478d44ad8df643221dec45f08150c1e57d9441060d0d8671e8820865b1c4c02584b48203076c080836118c2243c5c2832d27150d860ed810116cd0cb60808c6103b6499c4608d1d1d620af699691788203318415e8e5d06c2318415e8611079e32740808547077a009c19694f902d21d444c88084865b0af463083bd193a4c7c81e85bb215a040448784ad065a1f6c4d38cdf0ffa2c1c5858aa31c322bba256cbaf16310ef663082bd06c218442a38ba9193a040493388c102d60a543a891291cbe268c3938cad0fb61d9c636928c86c3151c15e861118c20f3c64e836102d202147808c61057a151c3088ba90be6132c29f8c9d06c206cc35185bb079e4fdc75c43618a8e318415e861102023e7c5d483611b1a3ba43ed88c12186269c72f89a3251a41a466f8e1886c3318415e85470c223b840ed81010e220af47cf8c610c220f3c2a38ba9121e499c4608d410f764f3c4cb88f7052a38fc72f89a317a64a3486880190fb6412c6c989af29ba07dc0f382811a520b0472442bd98c204040ed83bd0ef600a47598361057a19fc3a284ad1fee307c76886c50e4e52ec9b893ed19c50af62a3808d0e96187490286191b423e6429e87cd056a0afc15e8bb51bbe021233fc3bd1d661dec6308ee90c3a48146d08eeb08e73e6404784d11e450d861de8eb30202076c014877b18c211cc1b08e951e4a1e54238867f0382274a3cac77b0a8e2ea4268861d240a478c6d085111c9919fe630877b1d2a04042a387950cfd0d861de877b18c20d8441f474b879e17cc2fa84cb02be3684a0b4361877a1dec08081db00523acc2398361011a31846dd81bd0e963f32239c745095a3da436287270f9a338c1818a2086c33afc63083bd1b763acc08085471daa1f6c4d489af197a35247758ba909a20d842fe84731dba149475a93770ffa2b5c585844d1906455435784829dd70ef4759810103b600a46308dbb0ef63ba430e92051b423e647c1877b18c21e5441f4ee98a8e3b861e793f70f891e562a38f2505be4fdca07861d0c3236843ca4ed59d7e0ef4759810129911d2e2a385fb26e23f643a583050f993afe63083bd1b762da2759cc611d5b1dec13692669a83318493388c11a3a3ac49ee43bd9d6635049cc8c610202009c2a38f0116d2151c30d8edb077935067598ead18c2499c1d0806f061e53341ed8d409d7b0f3c2fa84710376274a75cc54720313ace75993991d662da40808c61004e151c30d85f50be60ef4265815f1db605a40388bab104226441c382bf0586406c3eb8e7f0ae207c4077814125ae0a048224eb398c2499c7588ead1d661e44a284eb398c2499c75881db1ce93ac630d875528053ab60ed810118c223040138793011639d41dec5470c360ef41e793f7086e0bf47d94eab8e5e3a1e3ed89a919fa396635893c29c9b1ca415a87cc98c3076c32a8c6116cd37fe335866911824e0a6e4c19712893186080863d0cca19545918b631b922d125cfc61b0cd6151c46093631afa2e7ca594b8b96da2c946948b469323085c36249459986))) (q (q (ReplayFast.packedGroup 6 0x19ac334866517263c8446d447380520e4a183c665118218f4183885d1b960ba4015844303fa1f6c9cc8b848727518459f430796ce1f7c33288c10c7a269c5d68cdf060e2c542f28443005608b4a0588ce860f19945a289a719be1e4c460866b0cd218f42c084431e5200aca13933f045a0b8c393872d0e9a134c3eb90850626269c5d689af199626a468083071b4e2bec56a8f4315750c1e55e9167219d080e0148b3483fb269c66f8bf683b73b9c56e417385f62b420b7ce09161d047637d81fc82032ca46b08b6e817b157c59a4029820202f401486551096080a014c393240a02f43bd861d1b423e64a7d811d020214dc2a3816f00520214a0b831301ca03040e0883e82df0e4c90280bd0ef618746d08f9929f605cc08e81db0202210c2a38473005202145b3816f0b4a045c2cd416f907e0ee40db916102de2da43ef8307276e2d14081830082df16fc06f816e8053076c08080bd005204740b9839308e6210c3bd92050c3a36842488f991f05124629884d11c9911ce75680bc8727151c08e80bd0ef61d2c0b98ba9270505ce08080bd0a6e05cc30e8572860f269c5d6834906072c0c180c7fd15dd05ce460808b0a8e04742fa931f02020c0480581728603076c5b34173820205cc05e8547023a17d41e7877b118210d4206808b263e14dc2a384e90aea1f7c18089a9134e058c67e8bad010e0c1c6ea95028507022c0478a851d4905ce460808b0a8e1c5c08ec66b0cd24e0c05e82830a8e047408081db017a00a47808173084e217c04343019b4201c41808f3282e7151c78088c10cca04042bc90e513ca5054342853c823b02f40b9811d050748142f0939e82e719ac273411d817a04040ed80290a6e1dec08e84910eba02f43bd81010a6e076c014811d0922210c6ff83b108e6109c21a866b03ba0d6c1c980872a061cbc0b98e8106060914251828482e705cc14144919b4201c418087ca823b076c5b3866b020202f4239842709d207744218dff07621294419843503b600a43bd858d0726124408e458d820202f429b85739b4251ca274d0fb0eba457404344a58a6e1f0c180950300e2021c3ae81dd072511ce335866903b6040405e80290ef6210c6ff87cd0c3a481427493850bc23684a7d939f0e52392c71f900f17a6338c15a8281112904761ad83b10fbe26a46808997018606742f7872d28ba0b8c397811d25fd0e4e0b18fdc865b0124781428f80920a02014c6f300510a0e5748b1716e2158c56741739c3e15ca0b7c14b1e0601241ac416986b2052a08ec27f13a20bba088d03114cd02f605e8655020232742db8111016240f2088c547017a195430881db020240744878c9d079e2ea408e8911081a4e7408893e0823b02f432a8c9d0202407448785470c222ea41e7811103b616dc08e840d27c202140d986a3094602f432a890f0a8e18445d4932d020216dc64e81b307621a8c29281db203a50cc0dd94f90be6132c1e791d901863fa40a787dd06b226a44d78cfd1a02268447b87670e3a53fc17887ad0726512a08ec0bd12220402088c08b0f2629643ca40bd8202076c2a3832d086a10c405e811d050605bc18980e502e61294013828f0b1a11cc0468169136a17d408880c10bfa15ac08b8d4d1c56012a239c00d271e1e4423992048b1b04041968431017a05bc08e817318d90a3e35f876482e7004c2a3861b1db616320b7c32d017a04741478101084e10c40b78173086a10340ed8547273a45e44938e04851f0404213843102de05cc21a8547011623043c980871dde0c443b282c7058a50241a0856f0be9047605e8101065a10c42a386650cd219ac147831301ca00343c9861921f6047406085ef02c601c479e86bf858e0b146ef4619a40a178472b8f3c8b1b0394080861b299e3eac87d81dd13362eaa147c66b0cd202f4080832d0862109c21a840d03b605bc147944d1c950a3e080832d084e10c405e816f0cd619a421a81db0f26021c77783110eca0b1c1629119051e487a0b7c5470c36533c7808a16817b02f40b7939b094b230435f4283820210c421a85470b1a3a943c58ba92672129205ec28302de151c30d85f5017a1f5a252cd0b150a41043734283865a103408084350cd205bc335800d11820a0c0ed8665094a50cc3ed89a7175a2d9452e83070e622da2252c1010cd205bc335800d0f26294487d42838cd205bc335800d0f2623043328013065a04040ed861b21f612945b384350c3610343ee8a5d13521cbc680882101260e1c1418ae1094e0c84061900c85070d6c5b38a5d0e5e20841c392010506411451a94a4894b04042a387d70166403424784a50db905be30c816f02e7151c68e8d8c82df05bc0b9932d273526d6507937091ef3e643978e5882e71864080854711ee05cc2d281190b3505ce47b816f03b604041968435084e10340b994b7001e0a643c987270e5e2974a1948f782de1864080832d084e076c2df88f7297e318400748f782020cb4218875d00e216fc0ed843502de18644da8427081a05cc0138d4d006e003ca198eab286d05ce46093cf11ee27748bc416f83b6040419684350c3226d42188427081a151c30d85f502de05ac0af80850376009c0388bab10420e1c15f82c30fae07c40b98fe906b615d413f85a5099a4114a52946b146b1f6c4d489a71a022eb418f83071fe2081c55d8d89153d) (ReplayFast.packedGroup 6 0x250c8448d29220a14aa2eac9b310ee269c5d689a918f602041a39187069208f4085810917423ee43038bbc8b4b009c32a883e8a7b14947334423a8ca108a1a6cf6f1a860d3224ecf9712d911ce17d823320120fda1eac0270caa4e04176883a850b4ee47634027804e404a13cd18b068d07f637c8d9482df4eec1ea40278052009c06781fd1cc5009e0138b6680cf1ba436e4027893a019c0fe828502de15343328027265a179479281c1037a274c2fa8471259e17f418c84730fbe26a463d93b71ac62b82033c1fd050a05bc2a68665004e4cb40148ea50f160ee479281c1036e06f473a8fbb0b3617ec2fa85d5099618ec0cc93cd0a7a4fcc1168066804f05bc0fe854d050a199401381c10c323c9430f89d308e20c6401493cd04f1009e0fe816f0a9a0a1430c8665004e32a407c87dd134e2eb42d2402783fa00a40b782850c321534332802708ba0c6433482798fba26a468082788cd315349e64319822a42fa013c61f0fb600a40b781fd134e2eb441d82850c32009c2a6866514aa01fc2388ebd0baa005400b89ab1026094c3958e5319c60ad418c86690cd754d45b14669869e09fa30fc1fd050a05bc30c854d0cca00a4752878b1dae3c940e0919113a617f430f881308ca10e4a0687df135231ec59a8b6118022c8a2d2caf90b4a0d22332c00d181918662a6920f0eaa0a541d38ddb176a186474e95388c330f6c99180112a7105be0b78b668b1b31ec68093050ab905be0b7858d273514c63b685308a7b1f7c4d38bad182513860f7824c894b1e447ce416f82de12763c881fd0b1a3e7224cc38906cd080e0fb8d6882df2d140b7878b0b1a080c41285d709322be2101c0290fb626bc0f3878b0ece27c453b8a3716122bcc59c86d108aa14f20b7c20302de2be42eb88250b1a12663ed89a7175a12945b1416f840607f430c82850b1a0f740db91611e4a0ee457c87df134e2eb46e287df136621dca7089a918f644040fe8dbb100e175c3ef89a918f632cc4d98877134e2eb45878b6502de36241168aab0dce11bc24c849d0df6052456380c31472157c2b0838b09c118660fe883e894b1694252823f068d17be1a4810910d213a445d8159054516362c681fd0bde1e442688e7518324d0c9d445ef8bde0f6c14293828bdf16340fe85e5907e37f441d458d8b1a1e4414285e507b64e0a2f2c1fd050a20ec9c1919f02d6382c0428555241e539ca8f458d83fa163414288372706134460c9343268e483c40982950e511786752878b07b620dc72d84d106da4d0462a44e9910a220443384e90212419a2d9d03519661e9c3d2910514c916361ed883e8a6308fc36944e9911a21840848a06895b030c4974497883a325a248cb2b083a2dc2142c1fd00520a14067843d234a1e5c1728c1118fa20dc248854d0506467439686eb0fca4d7c27787650b3617d40359144892307f40458029050a033c3cb843d234a0ba4248808f0506436c0154285850a2d9a1f1c0150b190a162568793092e2d1474a91150fbe07f44608285095a125c5a28b0f0ffa269c5d689a919fa1e4c74a883709d2009c79282df05d20ee42a6808f16062dcc1f1834901f2274c2cd8471093612541408d6724e113a614187bd233912b60fe87931cea0a160fe808f11821e4c2988027095a17bc74a83b905d20b7c79282850a9a16cc27485e48b6707f43c98e9505ca153401384ad100e022c04785d71dde47ac39781771e021f744d48d0118a62a0c2f042858a9a00a40138b3915e62cdc3ee8fdb1352269c5608cfd175a0d2407c89d30b3611c42d9849509360a14140835b03ee086c4d595268bdf125c5a244e98f2620fc41b82e509d246722f2c08b0f02021a298c1fd0f26201c46084970052175c8d2883707720b9479291eb0e4e14c404381770e5e1d345a2854d1e021f6c4d48d0118a626cc43b8b3529c217865218b6112da2b822d2cb0f07762be22c6c45d23d1125e24b88c127350ac63ed89a918f632cc879888105620ab46c945739196082a256c08b011e1e4c3a68ed11dde50dc94993ed267e352a24bc203095a15f401488c1092e0b2c41285d7094b1f6c4d38cdf204a26a463d8cb3175a26bc0f38b6315062c3c25285811ede3104a6f453d8fc626bc4d381e7175a51948dd453788a61154432858285470e2c1f882a306cd124600a84910dcd12b62be81fd234a0b9417483b90f2e20dc7228b6715f22d943ef89af134e26845d68cdf0692042c01584430b0212b4298c5550e4e13a68f5881327c912b60fe8759234a0ba40158a8314860b943cb86cd0596022c0478825092211bc2568ac70e4e0bec39787ab10de1e9a248c553080a457a1c9c6eb08b507f6335866903fa4e0a183ce3f005507f60fe88c1273107f60fe8029019e0c1c6e5884116d10c1e01480cf0f2619ac334866505d20b94542802b0e5a1bdc8b741fd805218f433288c1060e125c2488393168a2c3c5b181fd006a115422987df1352269c63d8bad19662a0c8dd8af88923080c183849089cf103451844a38e9a3ecc4bd86c88923128c3328b450bae2094014863d0cca0b2c4608497100e1f6c4d38cdf150612445d689a918f632cc252c03516c6479457c44a3805218f433288c103fa125a248ca2f16262c2c57785810b061154085880517410c1e1838b670922110c332863d03fb07f43ef44918f26)) (q (ReplayFast.packedGroup 6 0x4eb457c4a51a8260d2457f49c580d62eac4e2809326fd27160358bab0cee146496a89c4946b01bc03f9041126e442c40993e900de410488588130b4e01fc4e2c545138a484c74742ff8df2283c387884f108226d42d38545146a442c9bf881305fe30842ce8f1300fe1c9217fca35221639f437c85a70e1e269450787e7102e509410d8545009a3c0477c8841136a3544045825305fe09f251ac6f90e1e1c144eec9dd13cb169c2a289e4941f169c2a28c431eee1fc466d87050df20d444d289dd13cb416c61049dd8b4e15144e589d3811a070c690925c9397477408c8575002a18b421d49b58e1621347bb49a58a8a15dc95b80af002a3084a46859c822f42dc6288bc9015e045c80686771e721484135927e933728c46f394fa926f17042a58936932f206c40e87551cf9027e399809e92db213c87c8a3d15a5254e40e87551cf5244642c8f768f8f2c146f68b7c854f0c5c3e342578d661e9c43882a704ae4a52487d07b16a523de3ea854f1ce60cea46dd11716d1233e32c92729183213c44ac81b10320e9c73d486980be4952421c6f90fdd202e0e18672900b15845a047cd88be10a425a46798faa102a339c673004e19e2048c02701211f0e00a811e8f7b1bb43614797903213d435547818a2a1484354475d81da01ac3c087950f2e0d0410c875d0f791eae2a487aa8f7b15ec2ba842f0f57152c4d2479780da3eac88e94888f2b16e45b5478181da01ac3ea926d085e15e43aed1d716d5054607683530b82480c0a8474b846e2fa46da4717909e206c40c86bf8c523eaa342c207190119a61aa8d768ccb19946bb80ce8ccb19a41138f5306a22bb45828b4106aa2adc58d838917ce19945a8466996d627ec8e6466595da2c1455b8b41044e2c6c1c48d5911e62eb46c380f919fe2daa32ac30f067a447c07682c500e118ee3758689246d187e3a691690c3e147c36c879900fe517230fc7250e4e101403f93650dde1b240f58a21255e154496746198faa3f122f7c7d50cb6374a2f6c3990c02254a0f8c1f10faa1a2436f878f0e3a3fb400745e1905e20c40e345a5804e1cb40f98f232372023c045923e8073165c2ce866d0cde02e401c91290f263bea211c7910f1611c21eacf950d92088410c91c109da01c21b2c56d03163fa45d58bce869b214486a4301a8ea4a4a15ed0f3064109ee0d281a3069101965a0912d16e900a63ee8c7123a5009e01480270bda009c32a8065011a023c3c8834d07ba20fa032c065057a009c32a883710761e4c8bc83db04f650ca15ec065004e21145c2938b00ca230415e4065804e19540328cd300ca0c041b280270caa0f54650943886cb009c32a806506ca0c046508b8087ab0d9401386551942108a180c065004e195470183d506010fd611086c487ab009c32a854d1d8e0a1433281c1037a0fd2180c36507aa009c32a8e030052175c18043f599fe274c2fd85ab00fd0f563cd842306cb009c32a861507aa20ec1b283dd04f7009c30a938104f64c921b2c9cb23ce208a055c52f1d4d0196055808f069a02341ee8064869b13443c880270caa30649a183f50bf653eca6a430380223902055c027108a212c211834d0b4a009c425884508460c0c2eb8029004e1954425884508460c042f080f906ca1ff401480271096211421185d70caa0c042f080f906ca518458987db134e2eb42a680270caa02ac26980f906920d2c1dc822d046e3a5455e87930e4646f48d681150376045c55185f52a72394434994431db22b5a1b2cb1906ca1f6a2f0c0270caa33fc4e985ab0d260f3c2384301904a178418087fd0fbe269c66f8bad135e079c41289e9145e29bc5858b13188217bc1a38349230a08fc08584531f0e16022f7cb130fbe26bc0f38b0b134e337c5378a2f188220941dc83c507863e1c2c183451d461b4a2f0cb0316f62d3c59f8a971422295c58c87db077626a44d789a7136631ec45989a103ce2eb466f8877220242a41a4823f047a042c0848f750b023e1c75b84c128ca17bc27184e519290d36013884b108a108c1a685a5962a1ff45c0434d804e212c4228423069a169418080271096211421185a50ffa00a401386550a9a1694a308ea51e4a0ee43ef89a7175a0d1c1a4822d01f200ac67f85af154639449678ad68b4b009c32a854d174e3a9479283b90f1621140148b03167e2c6459687dd1352269c4d98cfd175a21dc8548d87045a03e40158cff0d2617d4860919d0e5e35845b992bb259e2b447fe8aea869b009c42588450052108c32a8ea51e4a0ee42d283010052009c422884b0846195475283b91e4a0d342d245d58dde420a1a6d477004e19547528f2507721e2c3ef89af134e26cc4d08bad19be21dc1a683471806042c11687fd204a5384015923722b2020436f844308de160437d84c108e62af22d2c78b16062d3c59f8a9714ae2c643ef89a9135e269c4d98c7b13422eb466f88771b1242a46c39101045a042c01586df088611bc2c086fb15a211cc75b850312f9108e0138655005223042f093cf265a403c6c780112252003472f90c3124a24540168019007a274c3ee928d135e269c4d981e7175a337c43b8c410baa1cc439b825b1016002430c83b9078a16945d08767125234a42114619a30a0fc43cf94648bab26bc0f389a719be31045d689a1135231ec67785d507720f142d2888d0ece) (ReplayFast.packedGroup 6 0x4a3417d93831092249448a82370dfe040c084810b20d234e47ea8757068e0ee41e1883910761d9c31e86d71eea07e43a546d79cda1b5a3abc393251a08dc42489051996079c12f82071cd227f487789a28dff1fdc72f8237001e0034008830500320e4c94682fb2706212437f889b0b0618f41a589051206268448d883b106e0ee43b383f70f5a072481c46ff846e241c1a543939966003c008800d007a44a42cf83930cb64e0a1c9c00f001a004494f8e8f0a9a44f2182c00f0022003401e803718e2003400780110726334c94686ff20d20c1494f839321860044007800d0eae26e442694fd15021904700895f21ce4e0a3abc30526d51bfe663800d001e00441c985c119424a346848e5f089a430c182929f078e336c43994dc860b0e4c23c90c30022003c006875b108e334c72f928d089a12344dc8d5324b20e1c7ea830512ce1bfc8348cdb29ba36041038c2c8dff11e46b8810312ba25840f389091f9e37a41a44305908e496437e87571cd61fbc40c85b90b8239f43168357060a3412246c0271b610e4e37f86f1019e2a043fd8b930022003c006839312ce1bfc3788e5f0e1653744df841d218626e44b1928d089a0acc4af91db091a3f525c9c6ff0de2033c54087ff253d1bfe663800f0022003437f8b93150231fc94f8cf3251a258c67ac7fb201d33ce23c857d10061fec4af89b921ce40542e687ec98ff44f45c9c00f0022003401e8b93019d1bfe008800f001a00f437f89471e32033a37fd383001e004400694dd0dfe26e4873895f18fe492c7ea4c7f8022003c006839312ce26fc60ec38917c51bfe0078011001a26fc1c9896729ba1074300855d12a22ffc87189511a92252c6158011001e00341c9896729ba26fc20e90c300ce4bf472f9069046e1b4c7c687670a4a4a5a1c9c479286a003c008800d007a0e4c37f8fd50dfa00dc989843909e213e40378cc70f911bfe0078011001a00f41c980cf150226fc60e85fd0c0226e442686fe983b003c008800d183a26e44268757103232c4a1a4c1d801e004400689bf0dfa0e6460e81f7286a0c7c2068c7e99cb1bf46934cd38b4e3282663c853270532ce2d6938298e3268c9c185c318e132a642886251a5532862a28e8e99030f1c1cc932094b329648074c718e124262636c0e903ae0522630c5351e0d3156312857498a701ac14a91ea98a316ac2cf4c43a1ce257a61cd29926d1304e1e38349105a03e431e8e150886167a606c57709ee39e25fbc5ab19e52fa643286d497cf188c74f45958b2a070c22d4bd38b4e0d4c0a880eb19c92f3e8698f589753087c360804b09752e7e35086a9032a0762567c05f03362b3a57cc05f03361b24567c4f7080237740384aab8a9210bc2bc805f0d912a7e44f949294c329fc0138a9a94bb1fec582802715ed25ee4bd908a94b31cc49a74a558b7240f251ac06b0c6d283e58d843d16bd27766ce87b92275272e00b8f5a938b019ca91448d861e213486f83a5103633ec9dd818f0919019e37888531b2a019c00b8f19080a1de436f824d04561cb2033c6f110a6365464d87ed0b86019c8a0446f87060df40de823880cf11bc93e808f00cd0f067a983c127f526d677e8b428f072cb420e8b7286c30f1c57b40678f064a5a01dc03b04323e4201dc03b136a1bc40338361138926d61ff943488970f041a3403b8de200ec18991fb089626d43f689c5139616f42e189dc939749f423789cb049a1a224eec6f100760c4c8fd89b5138a1fb469b844b0b9a123ca1a49cb85c230f24e2ccf500cd26d642686f100760c4c3eb884723a10e4e03387830725112e378803b0aa22eea1b0cc990f66420a14bc23708961dac36b4117a11e42941bf41138c4a088a077caed1c9e2e22057c5a7141e210442781130fe61cfc63c80af022e0d84077862d0c36169c2a287d7136a0a5c33b81c30b3a11ac21d857701664ada4dac5a70a8a4974610846b017210ec95b40ef86c2044c39f8a0f1082169c3f9884f015e045c63c8545221639e447683ff087601b407780b30fad23b62a2859d0b2e070c4e543618226283c2d3854506c210dc21788ed1cf23ecc10e821300e2038c74748ed9cfa204c76943e184263eca057c1130e7e02bc1b0843513ca0f8473c849393a647721f0ce7d043a3eca1b0c113141e442c73e88132a2902be2d3811318f21cfc507884f108226d42a28361221615dc9bf92b70c5a39f40098015015e4d4c6108443235e18f496a88ec86c3044c39f85a718f2283c4da836105fe30e423088411842213c22184930cee06fc1f08431084e271491382a706fd2716610863d05fe30e422188ec892718f417f8431109e21042d3900d0cce3fa424988ed96d6515c4e4898710022c5468a8b12892741c491394cd2a260f921b0c5a7022631e439f8361201a186c7fc81c323b90d86089873f0b4e31e417f8427141e26d42a2836124ba124c476806b0c5e39e49ba91dd01160c2493787d691db0bfc218836124ba46bc213807111da169c2a28e8f01de15d4409921291db1514476436181f2210442785a70a8a18f40e191dd023219dc2ba808f102e0f9470d8b6b28ae27244818a5485ff169c4ee89a48227283c382870f0df20bfc96185a70a8a044c73e910b1cf203a406f807109f210ac7478d7d06c1044e420884f0b4e151451a859d0b2e044c08a89c494ab)))) (q (q (q (ReplayFast.packedGroup 6 0x458c36140f181e201c419e8c8709ee1f9c36140dd874a20743a580dd004e1d6e30d82268e970e9440e8e29061e004c76582bb80d6066464340dd874a206c40e84fb1c520c3c63a82bb1cfa01c40b7819903d6321a05ec30f074a0d4c878833b067a10f407380dd0dae0adc03880bd103613ec40e40bd861e0e941a9833d01ba0cec878843d01ce1b5c0f587d1056e01c442788410e961d6c79f8bab09921c943b380bd105a1ffc1b040bd861e0e941a9833d01ce43c45d58d1f0bfa213c06180bc8fa30224043808505e51d6e1878353067a0374878843d0b6a1d6c04480850cee52fa3adc30f0a9e1f5a36bc30f074a1b5a3a5c84f10822daa05ec9c9129e02f237fc30f074a0cec19e8a4d0e8203b436bd233224d19361d283510c1b1d4c32a44458b4e119437b8bc9060f3ce425b43039eb6101c371403d8cb60a12006c303253e003c008800d007a11141838e5e888b0044007800d137600b61799179005a5374222929f0fc6269c5d68dc68b33211450986bf103511162229382891b1d347fa4445888a003c008800d091a26e42abc845072511160078011001a26ec008800d001e257c1799179005a5014a6e4037846e3342016c303253e0044007800d006e39a401689bf004e2a043fd93831372211479342cd9a06385a01bc0370aae403a01bc00f0022003401689bf06064a7c01b914f270508361608308806f0c0c94f8011001e003422282f322f2083400c87db136621dc4d38cdf1352340401689bf059a00f44928915225238fc1c3832107e20fcc18f80c305ea080401b906920c6048c0e59383195a4a3401585851eea397a01bc1c90022003c006802d137e00dc89481490b764e0a222c4451faa0c0c94f924327051116007800d002200b422289be841b003c008800d005a26fc10684458c4a4e0a106c303123e4a7a016c303253e003c008800d004e2a04306860113724e0c42285fd005a435c7ea402d85e645e486187df136621dc4d38bad1352340463d8303253e009c540860d2706180c2ff82cd04aa0044007800d124a24540168347069223fc44288cd088a0c8c2b081e3041a282c20e810913461664946444586064a7c0138a810c1a180c008800f001a245449285ff059a0bcc8bc90c30fbe26a468089b310ee23fc5de88bf134e2eb41a4860113724e0c42285fd01a629b4222460d8022003c00689bb00220034007860d12be0c0c94f802710062a02306c0110c1a469c7ea82f322f2051c181929f004e2a04007800d1b821f7c06189a9134e31ec66f855d0dae259c20e89a30ff626e41d2934d20d236dc32646d79faa0c0c94f80271502087c4978cf48c1b0bcc8bc814706064a7c0138a810ab20b340078011001a00f44928037122a00b48948e3f06361fec4dc802b1cbe1f6c6e08fa91352269c4d98c951aba03546808bad10ee1034834834711fe08fc11e8c93251a432c734874d0d861b2413993150b5e4e0a0a3c011001e00344dd860d05e645e43ef89b310ee0b341f883f3034e0c0c94f8dc102fa07244d38bad1352340463d80c3001e0044006803d124a00dc48a802d225238fc1a3834905a2029c091802b20d2397c0a3823d069e3f5447f86d68c1b0bcc8bc87df134e2eb44d48c7b06064a7c6e0800f002200342ab89b9059a00f44928915005a38fc0c1860d068e0d240d780a70056397c11f823d0daf3ee4284850d1c2919369468599270518361c38303253e0a849c188451cf62072166c303253e003c008800d0aae26e4166895f0c1a21149c1460da7060e4e1c988948aaf0c0c246929e86074e44008800f001a26ec2ab89a7175a270c4d781e72706183472f864d06060044007800d1002310a326c3c705e645e4008800f001a249401687690c9a0d243ff81af1c2a1b4c284857f047e40ea306c557134e270c72d882507ca0044007800d0ece2004326895f0c7a1ffc3068946856b0ad4140464d8022003c0068e11105916660078011001a00f489485ab0b32167c54087ff25c117b661d844d17d2385a2abc2f30fbe45e21c9cbd112a50c1614a8e7a85e7003c006801127060bcc7ea83051372285c38b43058aae4daa179c557253e4e0c179884f27210bce007800d002226ec2ab929f227a00340078011060a4e0c1c994dd0aae4a7c00c82f320d2171c3f683c70bda25ec6478a5912cd17b6326880112bd0e4e861831b2706003c0068011006e44a4179906906aa336c2e3931485e7155c94f83c707264a349c18011001e00340818c030ff2241c4dc889b05e620044a394ad12bd155e9c183930022003c006802710922a0436b85b90b8e170c4df855720d21bfc18d85ed137233343a5800f002200344df80d313461d5c4b3841d213637ac5db47578e0a1d3446091688e971f44622874d0fae3abc39546ffa7061b5c2e189a30b8e41a40078011001a16e44df8393251a212401e8e3f1faa430c37f94dd07d600ac72f46ff87264a348618103001e00340088305003200dc0fe95251cbe259c226841d1ae2400c4ac895d19fa079c358879d1a511b5e9c188490022003c00686d712ca1bfc7ea83510fe11bfe008800f001a00dc894831b0dfe41a41aa8cdb26291bfe1c9928d0fda1c3c37c90c31346397c081844d0b0a25744b081e7121234a46f183488daf003c00680111376003c0068011060a00643fb8e5f0726) (ReplayFast.packedGroup 6 0xeba759c6fd109a215a16ec2eb05ba1f2a758c5b10dee11947ff85210b293abe2d88fa50dee119442c882f0fe6167c93b811506ad1b5e18783a5125e0e0c058818b0dad3ab65378a2f00f93aae424865b106e1b642cf4ea7a3ee01b40ca91769d3f0d3ca114e95a7d2314c28d8f5c9d1f213c38b4c75870e1d2a38bc71718ea0b1c3a54285908221cc2d68703050938ee71d8e4c9d0f21047d844b786a2087c2ea8287058212da73fc5ad17c139d678e8d10896f087c8634307860e12dc2cb859f011a47c2737c46b259d39b600b91708f73429c3dc8f5c9c4f389c7804d958e0a3652319c8190c66206a734c31106260212731ce6307560eb46618e289cc7211471c4e299cf6284a070c31301c20d02003ce290e9a435c622800703360f5271cc81b103a1d8c73d4d778e9a17521fac76307e929c632f8e38923f27cc92d85ad0cb600f46bb8d0f123d11a67b687ef06ae3e6c5e78a7108d24d4272fc3530b8e400272ec5210ce5396e6888d449cb30d4c93544a78e0a3e8c77986c7094e0132726c74d188a20640cd807105862be48024e4b82de429a722c6eb02de45a2720c6f90e7d38ee3a9881917be13dc2464e398cc200323dfc7bf2a2607cc18bc317010937262dc8c3281c72c6c3568e3901c60c6c36184372a2e2e244b3861b201a37247f14e2b90a624fc5c140e39c562c6c71d86c30d8a10dc217821d042601c404280e30aea18bca434e3b96361ab471ccf89290d38ae58d85471e95259e36186c5214e28843d5cf5d0a361c9a3cac31b16ea1e5471585470f56259c71c8f89171138e618d8e2b0a8e472a4b3c29d0d8637cc7ae91208f2b0c6c5ba8a951c7235f43eb8317010a1e544b34e398a8e1eac1098fb3239938ae6be87d71eda0c5c21780849c3f1a243718f5b26a24ed23bec77d0efe003270dd1ad1fd9384642788189c131daca6d87a49c0b02349184dff90c610545de4d2f9b5e34bc5fe4dfd861e0e0a24dc3550502013424d84a70cf137ce393851b0e5537b63c68ee49bbb3774187808f05360df417687d71bd3153c2a68ddf8e4e1cb427784d49bbb0c3c6ef833b067a1d041be8383037a37740064ddf861e377c6f3c29d1bc734443eb4ddf86fa0e0c6c781bd1cc20034336879120521fa42cf85170e593776058818b115605c42d3866323bd34462a8854f0109337666e8d11219d376e074819b0ae9374e913884d0c5a437a6e3c5c106a603ac0a64dc59be613ac4a2901a939f1c3c4e78b6a84af4bc439a82569b77435c35f874a9b63212442791cc80c70c5c0314d9d9b9e01326c7c38306fa06f41f24d8d89da46ba6bbcd0f1ab20f6c1ec800c9ab3343c41d92351a9b19bc0064d4b85da0f6c6a1c791001934f656c8d5f15b934d62dc8ca10aea3f14693c0e30109223e1e7888f010934765be8b0515a6150c58d4c9f8aa6327a681c29d2a3133d6425918299e707d471c837c936f4a1c04589b699a7152c2a48085056b10d45d7420f841e0ad4a214cd1836a0672177c00d04960a643c782ee998f092c79586de996711ac655c5970cb216525cbc43b172e02122cac59d0b2a165a650d1d72505324e0da86a2990f1b143618221086e01c263fc0ed0c4e15d263ace7b21ad31c6006824d25f5310e27791af188531be3c7800c811318045a140878aaa154c042c0850112021c0064c438e3a1b72616c57b0af215142e94c1f8c0215725dbc5c718692e4e5a0860116bd296626e8e66949b20044018b51004e2d0a516c28f183d0f362db8fc885a31e943d3852705a20f348378ba0942f07a412649fd81d626fe2dd8c549377009c4dd87270e4a46e403791ae9377009c3a78751235e46e439649b9804e0b948ce872d0e9e46ba4d1ca97156a2e944c4c0ff078a0d22016d2d10cde19b401649678faa10bc95b4965806200cc1a58a2a92bf189440e49538e0e34624a3ccd7001924964008aee850b245492d865b050a0d8c48fd46923ed245644a8cc30c560ea440e48fb8ffe2c12466cccb1a922fbc63784868d2f1c0c5168435180a443c25d8697131215ea42bc74d10321b0c27b8d348fa31f44427874b070e0e4c6ac88fb191223cc5d680d30636207c5838af110ae362465589fa90e716b44fd4857975a04842ac881f15e2362465587f106ae1be406787f6903f10742b047f790062c823e8c84f0b864d64090831b06ae1fc23a5c81d0c563b2a37fd01f1589193642787471a5618a43158615103639ec15c8bc50efa1cac26a8015002e102471d460d9a5639ec3a3881b05724f6215dc3631072148441d42279cfa159c91d40dd89f215c205ec0dd109e210405e82bb16d502f605e80150026037442082270a8e215a15dc7ff16a502f606e884f017a05be21e890e81e320b43ff876916b102f60788d1f01ba0e9405e8cc30ec203b432a892f0fd21b042bd40bd82de03c468f830f074a0aec306874b017a01c4076829d190d02f606e80bd09f213d49bf864d00961bfc3f384ba8e97347c5d5875301da207a306c0dd074a1fa430642bb81ba05bc0788d1f109a210442783a5224e18341878383037a443c3f387e908de0f94974808f25ba0adc2a485450a8e1b7c89790a1205e15ea15bc5710aea13e431a416f81e21d5468f40f181ba210405e830f074a204c3ad8c7501e20a5473e40f182de07ac15b87d101e2066415d833d0fce)) (q (ReplayFast.packedGroup 6 0x20bc84243d59dae20c41ea88490a9a210441985511a222da477b932307b611b408c859e87ab1f942c586dc86572aa45ab8b3316422b7c57b85d115890bfe95286a484e3322447140b984e2076c3a682a70dd602e406782ff1c7621043f2884f07aa0cac688854f0aa20f849b28f7d144237cc39384d50f3201b4276808b05da05c470583be87c3153c688874d091a44846de8cb11c7a3f8a1eac74d00fe123482c87248657165c2ce81c31e2645f433b42ff81720a9c0ed80bd000e21043f387e50c3e2ac468887d70b2e167418990b481730a9c375874d03b6169c2a28f270fae210405c910b134a3be405e83d481731bac21789e5017232ec0f981190e561c9c04592e2854f1d3413888731f660bfc18385a70a8a1fcc3eb832b03da1f04153900d12cd0c1e3a686c31f6645a49b280bd1fe50bfe3a686c31f6610bc17f4271815e1c1443982710e9a3ecc36182ff8802392a138c70507c202bc8b482ff015e076c06787050e7e21cc6e785b10e9a3ecc3618271214e10cc8d783068d0b1c1439f952506a236721f0c70500c60f84042463382ba3b3c1bf81c10b3d0bfe05782ff00c618cc04292c90cd7091c61f4633815e1c14439854f08d61b747588e4485ff1c1405782ff1eb2305c6888eb122d10bfe3828465015e45a215fc313255e4362134cf7b03b7326415f87090d2228f44c58691057e1c2c7598709009e0bfc37f8f4903b618f43788a3d0c66326442682690cd634a43b38c7d1a0a19044eb466b8d220afc3858eb30e12013c17f86ff1e9228f464c8985131a340448486850d220afc3858eb30e12013c17f86ff1e92076c31e86f1147a326442686411a0a19ac60886250f622062348c63305fe1a4415f87090e163acc4268b37163a2b0457988751662258c6eb8b4115b632bca0f4875889a0acc58490e7166918ce34882bf0de22ce43848eb305fe1c2c02786ff1e9218cc55c46ff85fe151447646338d220afc3788b3905fe3264384870b009e3acc7a4863303b50bfe17f884d24b20bfc05e8691193221d217fc69119320afc38486f10e163acc47d82ff147a2c745998ac116722bcc55393e7211a01041308ea912c61ffc5e642ff8d22326415f87090de23acc37f8b3905fe076c3198ab995722df237fc69119321bfc43acb3310062c2237fcc9910ea0afc64c870b0dfe0afc3848c9913160afc37887091d660bfc64c8ac91552200c5514ac987d6293458548fb8d220afc38486f10e163acc5648b2516da2cdc57d8aad05fe0fac5a34691909a23ec4b18af505762ae4925869095eb23ec2ac90e71932213469587470ef63d943924ab998e6076a47dc2bf0e1223ec64c8b210ffe2cba47dc8fb017a0f0457a8ab9083a0afc378870b109a2d145698cbf16f92d1647d80bd19323d0257ac8fb1572326415f86f1109a375c5a28f3f15e92d164268ee295eb2d8c5a28bf10bfa435a55cceb324962d8247dceb3057e1c2c3788c9913ae23ec3ff8b7c91f73acc15f870b0de232644eb84f311f62ae4561c7ff15d92ae615f870b083a3acc6978237195e42ec98049d796aa2b1457b8b5716be2b7c11b8caf217523b62e082bf1d6621346eb87f103b618f46108957026615d42bb862d208119362cb859d11da070c8ee857684d32d1c58f8af515862d245858543195e496456e41db99323acc0ed896304d22d54279c7ff16e909a615f86f103b6258c1348b7d28a60afc37890e716c509a60ed896309e619344268eb3057e1c2c378870904d22ae45828d3d13ae2bba69ec2bf0e162aec103884d21be28f42fe8e0f283d2ae615f870b0de2076c4b187091d662ae468e8a3d00ca4c0255cc3c717fa326415f870b0ffe2b12326c2bf0e162ae456a854315ae439c57044f389e6193457044f39202340467e884d1d660afc38586f10e12076c4b182691a7a2aec2798deb1b5d34f615f870b195e34be3268ac6995f24140f38ccb120233f411b8d81040e40dc23e86b484d32c9456c8abf15e22c9c5978207046e0f1c85d8d2f12021cbc6808f4e83b7326415f870903b628f4134898b8fee2c1a134c1db1d6621341348d2b0c4a2d82134c1db147a0afc378870b04d22c2c56e8af5158632bc5a4426983b628f415f86f1193209a475a8b1284d3076c51e8c9904d221d6577880315ed09a615f870b1932076c51e8269089a360437fcac510062af2342cadf0dfe2c32134c98b1136357a0edc2bf0de21c2438581db16622c745608b3915e6516411b844d1bf1076e0ed82bf0e12439c59182bf0e121bc43858eb30d0a4d2c4ae81e704d11a1642681db21be17f415f87090de21c2c20e855d1296337ca0886851abe34f48ed8ac28d0b0afc20e86f10e162b943428aca83b7326415f86f10e121c2c759884d10ea076c5848b0b160e374c58941db9d72076c3fb4eb990062cca0edc8751d6a374c0ed4eb590062d5a6e9d36717e1354e7a08d059e962c6a43acac916222bec9a58b6d10ea150a64cc2bf0de22134a7e80ce8d231a443bd8788947b21346e98d5293af200458247d396aa2c845628adf1552275c59942bf8e8e0afa3e4c0c101091e2641c81c5106d1a4600686730f123042319cb490c822d5a279cad515f628f455d42bf909a206440d819b0fda13cc03882bf0fa61a4468285bd0c66009ca9144f3909a066c03786290c5a13cc3e4816f1932) (ReplayFast.packedGroup 6 0x47e2e083131702047c29987f0823f0c4c5c081510b82112c05f85231202340408f452395fe2b345bb82370a460d1c8fc88410f8240ca08fc3131702047c5738151159a17044768ef90aee030c1908323260607dc1038b1516de1f0466187e70d9523b62e0831317024dfc08f8ae7126e152400c87f50af6030c0748321070e48723fac5490c5a39f43aa9213052637cc26a41518b8243e42e0831317024dfc0a88b588627201c13acb810ff647140138b5882a321040f7411f8b82112c07580e7023e05442bb87d50a9223b400c41518896039c08f80eb06a6170418987d5062244c463c808509ee0544567834282a3086c13a815100e10c4e07583530b822a4485588ed04360214201842b1bb601c208fc5c100260054189854b126e2a34898821f09ee2e5a073c0eb06a6170402781511922371c0da87f501ce047c7a48313086e42ac676833e81cf15140738dd68feb371c1a985c1192206d449b8069023d1bfe80d880f205e1c9236cc237206d112e22586d9004e1fec5ac46d9a37e112a30fc08b1b1d17266b381f4899b308c5b2444b970202fc2e48ae70896033c5ac85330fea1ffc5c18e87099a0e4c5b245c98a66172469c444b88960c6c05f85330fea13342a8c997074e2f4473e88188897172438189fb16c902fe2a891c50a6615445c180bf08d22dbc30f835506a62b343fc8b811f362ca45b28393162a28245278a8f17062bfc573820716963d0c47c88f317fe2eb466f82f714a2450c22586950212219c119910d1121187e3f885938b8e2d922a8d3cb16c911a66268df70dd63ec42e08d3708d23d8470f40bf817e3b5c2a880be8a67213c5b240e786a616d48988bd30d32324205fc0e7238a16d45c180bf1c821fc442794551afa018c9f192af0b2e16740e18c71011e52e461c867681cf0d5405f85b501ce2e0c3fc8b8117065154299861e81cf1f9c5c1945527c611ac9d340bf8b6a39040738353017d15464248b64817f154405f86f71f4a34345f088411d5d15462a686fe83df1ffc5c140e79a2215443ea8a4101ce04542c992990dce07a40f780bf11ee0cfc0cb8bc4817f1b3405f40e7948215142da8e41009e1fc43f98551262a05340a780e712e2167c23686d90b1607545b249718d1e42ba4b3c1c51509258e30885b90ca21cfc63c8ff8923f0f1c57646698b8219a247dceb11a190afe18882be91db0d445c8487588d61b723adc19705860ce41d74533804e1d6c21e8c8f103a1704913853312e1210e1aa8842909b0f6c0064831a7424cda3e0d2231cfa1d8c8704691909e2452183c2e904a10a16375830681730a743ea81f50d7a37ca01ec0b90b6a0a1401e953121f22d94424884f23890a1e3fc8b80807b0a1405f86cd017216d42a2803d03b61a445b2403d817e0a1405c85b50a8a153c3e0803d17021fe45c1865b10920a1c611403d817216d4429854d0d9a47342a78cf50cb600f4238800d022a167a3e0cb3516462b845b28b69158e1fe41cc8be316d62d8437e8e6a850b02e42da854d050a1f0487c884f121d1f0614285450f3602fc36680b90b6a15344878691909e0cae3f68e3b0e290a162a6890f0f3602e42da854f050a1fc4348865b050f20dc32d9029084647dc09a859e850b153442491cc817f02e42da854d017e43e47208db116c502fe2a682870656076c14280bf0dff2e0c30fc7ff16b102fe142884f10e602fc56a8abb15fa0bec3758afb040e0e4c3a583c1070e497a05fc285109e02fc569880107262af205fc0bf050b213c43981db123e0a1438a40bf8c3e21cc2a6884f017e24543758974817f0bec37f8b75040e02fc92f8393078102fe1c38389103a2c6c05f8e7a8dff0f1c4008c7505f6497c1c991668c3f213c0ed854d15be2b9448f8ac286570a1c05c854d0c3e0cac8e6461f8a9a2d5c3fd8b7a8b23196c41b432b976e16d45f0865b1092308c7558d0f026a47da143c54d121d09ce1e3925e848b38146f440b981720a1ca9140b98dfe0cac32c865d001a16b468887d5017209143e0884f0fe209cc9d840b98b5a02e4429859081730cac32c865d0c3e1c5405c828728fe1f4e2a685511a22162c94d8e0b23fe3a72195c5ad050e15442a78d110c3e0cac1ab87f1109e51fc3e9859f00fe11c428f8c188fa7046473081c11c150cae37f861f0b5a15442a7870b0f82213c195859f27ae04623e0c2870d21187e30f86ff850e21cc348c54d2399187e14385450a9a1bac37c8bcd0ffe1f4a0ecc1d90ba306dc8fb41d9a3ee3a9c0ec43d58ff22d7a195c4710a2202345cf42878a8a15342a78d1107aa0a1c19585d10b5a00f432d91f322c20d8c7f545d18a8a153468882870656174481493228ba31534587880316a516463f690f70fe11626336918086572104424883111b60cac4e08ae116d23bdc14e94670e4d0cae424884115c2253c46d832b0ff62aa46b18b3286572ad46b18b3e850f4a2c1ea85450a9a15442a78d110faa11c42c4883b107e210442482870b3e398470583099dee2da2143c849108e210402687e90fca1e4c19589b71ce607bc143820d06121cac03784d4865709445b4832b03ee07d414e8ef686571fec19545899a221f542c4866f001a164441c87ed0fe23cac13983568b2319bc417858b9a220a646f4448d8f220f863c9800c87ab0f546ac906d1d4a15442a785910cde))) (q (q (ReplayFast.packedGroup 6 0x1772266cb4f16f61f6c4d38cdf187626cc43b8bad135e079c4d089a918f62cfc0908a9714ae284411285b30eda2244446887f117a073c26685131ede1b3c1a5451399be30ec084857f17d2000c36a83450bb20fcc1fb82a91f7113365bd87db134e337c4d78ccb167e04845a78a971422160c6af94010b0203e402285c5088614dc5f78ad1009241840a4840d26b50896321810b0b050816079874d239a03863a2874d01e6038409c8313044a243c382874f17c2212423b84a50b86171c1dc83630a7e3bdc5758b3f169e2c0c1028ab489772cfc3fd8b32844b1d3425d8b6902721c1439f872f0e9a03cc0708313044a12ee09c870501e61d3473f91cc862704e438280f30e9a0c4c2dc8be12399038e3ca80e288eb1c1466984748313064c0c48d0282731d3407981392399119e2338b88894f247c56a422591b60892138c55d04e2097a1d8cf3b0b2d00b6016942905e50c260838308827304e4189c0f3121d08965708c311382253ca908b34828b357c59040bb8176046a0a0ca752842160c6af8103154904e62528477109203cc7ca874f0e8a0aec09c81d70b8e3ec40278ea70626196c5388661106a0664172872d02921f0c26a413981c2129442480f30e9a43d42d6814081c303cc3a683b101c20c3c09c8225095217bc0a243338c4e34d20a2c14117c21c0c19941418b860cca09cc0e1061e0ec43a88f9509760d44a92821f094e3bcc74b8d950e0a1a140a2813902820d0c54a86c7031a4d942d287930f2217849c144bb8e9a0384187874528c512d610c94971e3a4ccc12840e181c20ec408384a5909211dc1ed83d9128d03861d88f950e9e1d1407087030d7a50bc3f587e727761294189819303220d02070c0f30e9a038418444a581e61d34184449f843207d2070c0e1099a0ec48fd80f30e9a39fc1994477909220ec41c83378f2629c2199cef727dd03861d880e10b862f82070d1fb099a012c1d887d701e63e543a7874d0e8a144c1998363066e16c42de8e2701c21b0446284b4866f012c89784bb19f2103446d8bf512962eb45b18ef72a650cce3a2874f076211dc28991fb099a012c3eb80f31f2a1d3425283330fd23ce429943338fda301441c85b10c62397471381bf037203841998337033903863638429010a127c07045338fd220bc897866f0b1512968fd84cd00960ec43eb883b250a20fc3f487930e3e44bc5d4825103ea344223bd1fb099a012c1d887d70e9e1d1488c87f322361fbc3608d111092148c2e68513096a101c23b8f1b0949144e2a085130949148e42f8def010913368fd80f31f2a1d3c3a687452922396424fc3871dee4bd2225c6a30fd21a9a1e7c30f053a086474e93331b1d0ec63a6829981e64732112c351043e129c2e38ef283e338ac55b41efa5ca2ce20b9cb8f03dd058e6ad8e1a82bf084ca2740f38e9a0304013947e801f1d446ad80c11f2a1d340078013002a15540b185f51c4a34d43288657019e1bac5dd8a7d0fae27cc059868f07620672007c7511ab6003c0428553079e134ca368d35019e1bac115875e801f03040138f950e9e03cc0078311043244641a983df02be033c0768a5482bf086418887d70dd6331c729854705322f0c08d81ef03a6071a079c7511ab603047ca874f0c6a057c52a80cf0dd607c43eb85f1044a1e349318688801f1d446ad8f9501e6151c2a680cf0dd60a642fb84d10e3a277471a8f5902e6170c0f4800f0d8e074c47042998cae194c2f5822585e60a643af40f38ea2356c7ca85f90bea38948d6871d0ca200340b980cf274a03cc52a4173802e092c31d40f38182009c3a680f30b7225eca8080e381c62bb2060c0c1093e10f2060c2250c7a112c7ca8165004e1d4408386511ab6195c329800d053613342f584d30e3a0a1c3df8dab25e60e1c6858173170e2bb45a88533010a148c0604533a4524c9a0b9c225020e195c3298f9502ca1d446ad800d099a134c143829b0e3a36ac68587bf070e4bcc2f5865108961d343a2863d0ff22e045758b85160614cc0608085264e07dc109817304e514ce5a7852381f236ca266c4c7267e17e2263ce0b2536306224fcf9502ca1d4424f44ab8e9a2da224fc547240a12562fc84d3062f0a1c3eb4225804e1d346aa8f9502ca0c5c7058d03033617dc268871d004e1d343a2875126e208943a7885503260e1c1dc8c9f08964a8c352853f092a127c2558baf0dba1b1c9ca81f70ff22e1c6518aec862f3e540b28c9f050e1d443a6888f062e021402f81990aaa1882225cf9502ca1d443a7911d098e340c390844b0bf6327c2aa808488973e540b2874f223a340c18795131d9e112c00644c7a90653ba225c30f26861f5a18bc88f268613442fd818f02da01c42618084850f0c5418b41ef898e003208fc5ab119d02fe96692ca8033164c13a853304ea006405f844b21f234e419540198b82047c00c8b59004e151c0a88b8303de024c5d5828683df00645ac802717060a1c2e0801916b2151c0a88027023e112c05f861b1756371200cc5c100322d945f081ee80331ffc5c1801906aa133200cc7ff1706047c22580bf0e2a1aec5b28849023e10bc21b85d70b82112c00c91d719ae3d74a248a71001a07548fb40198b821fc42eb811f08960c4c09f81d70aea01c42a58019052637cc7ae921286271a94355865f0a7d0546074861d0ae9) (ReplayFast.packedGroup 6 0x2c6c7a087ff05fa05dc5d58bb885fb280c307873505f225ac3d787a71246277a158c80705623f443ff8387163621143a542b196321f7c4d48c7b1a020af467e89e914de2c3430a84b31622028c1588a0304122f9463542b18fbe26a467e80271a0218542598b1101462c6c63d82bd13d229bc517855f1f5232542c6841714160e1c1588d9310c21cbc0f08823010e0d946cd82fc8147289405144b389463a6c7f142bd81aa0af224fc80105fa2c221d9c76918250bf6a808f410c2a20047088b17299e2b5c17e8b1110a22c543ee89a91a023e5c67e92f118f627a45378a2f0ffe1fe424e87330766280c6cb858c86cb20043ee89a7138618f41e98aee85fb18542d8416390023d04a8085470c362c3c0b1882110320d9424f84a3086e0bf43ad868718a9127e30d8821070e206444f8547093e186c2a391d918aa1a1c6cd449f818650547e884cb299e2b5a1b2c61b0a8e3bfc9bf92b50b761a6c1b285f482c7186c2a3872f01e61d545d58b1102c61f744d48cfd0d62103477f937f0f8a065c3438d9087a72c3ca808f410c2a452c1e3882d09662b5c58795011e82185458a83d30b622c4424f87dd135233f497889b310ee1dbc1e389e914de28bc2d288d311ae3ab48a68105034639c426645b189463f8c0fb8da88b4b1da41e387dd1352269c4d98cfd175a21dc85d914d10e242c412144b3961e54047a08615104a27a45378a2f24962c541e091d30ece1dbc259872f01e62eac58881770fba364c4d489af134e26cc67e89a1175a21dc35893ad21760fa4206887125b62c24865841f020a428a2c9c5290915162e73483408aab087473d454b9e5a086407245418cba04545fb453381861f22289c0cd192d1366538883a899b1acc35882011bfd127e3ef89a7175a4eb449244618a7e144432c8956884711ec2ae4413908220e21f1c0e50fad08ee9ff823a84af016c12b432b83b60caa0a0c57d02810d9630d8364879b009c54f4231804e08c21d8c0e51a690d362a783b08667039419942d1802e4b1a164c0270cc907ce2a783e282eb395414341718622127a0a8c54702a103d607a87f482db153c65941678c4a0d320b0c553118d03de01380f681eb0b2404340e58a9203d2042c0e50109051e0b080848237059c04240db81b6021206fc0df010904660b68084816702cc04240b5816a021207ac54b010902c60588084814b02940424015802a03d2055c01502e1028600a817480c7005408d4013802605c2021c013023100fe7ca8df280731d341028b8516f600fc01c80a101e62d7459f87450afa2e0454b8a570e5e1f6c4d489af18f6268402185ff08260f3417f8c950abe399c3d787a5165a103456882f50ece23bc3b587690e0e018c211883710ba02ac0f98147033e21b44b9864e828f051c2c589b90b2d07ce2978461096102ae3ed85ff192a0ee420682ff165a269c5d689a9121a284426c880301522c6444183d9160600341a380ab1345018e477876703e5010e3a68745170208145c28b7b00721f6c4d789a1007e0284079872f239a010c3d3876700c60ee40f9cea31072196c42e40638e9a1d145c08b7b135e268439787a70ed61db44d98877134e2eb47ca8a9714ae28440bb83f707e22c0c0318aeb072a29241a44063870e1d9c01f874d1f2a03cc5ae81f31a8a344478e84b504323a7c03140438e8a1d347ca817701e62e145c091cd152e295c50882f9110a21fc168876b14ca1d343a28b810f420bec3ed89a7175a26bc6a480f316ba2da432d80431d4512aea4b8d1080870ee40cf880316320f64581800d06920d1c07c80ff0d9e047c021848916590b463a6874517020bec56880f3170a1f6c4d791cd03ce2d744018e150da62c64221822d16d2196c2cb87d51a22084c90c40a18e9a03cc8e6874d014216ac5b440a18e9a1d145c08b85167e1f6c4d789a101e62d7454b8a5714223e540bb872f165a0bfc16880a10847196c5b442d18ece1e4c3c887a50f4e0034293819f14c902863a68b8501e62d743a28b81165a0bfc3ed89b310ee26c445889af13422a5c52b8a111f2a05dc3978837107e21741dc85af156a108c84487a70a4e0be453281cb07e60b4457580d301424e22168ca11152e2ef44d38bad135e268452b872f06360e7c1688b0288471d3455a8745077226cc43b8b810956072c1fb83f305f6108a255c74d0e8a2e043b5876d156a0ee44d98877135e332c54b8a5714223e540bb8ba114ca2ef41f883e9127e108e0318ad085ff17fc20c8c9480c70e1c4d38bad0e9a03cc5ae81f311060f640318b0302324ac4042828704260a7467941f390062c6201cc74d007e00e40c8c5a316d100e601f8545040a03cc7ca874f0e9a1d1477c8435085e064467c8039062e11c421181f2832321545b486272056064417f41f3a51603cc3a791af137607cc39643cd8bfe136c64a403f89561d345a78205170a00fc55a80f316ba1d145c08b7b1f2a1cbc16b89a9135e269c63d89a1175a337c61d8b031b6e040c16686430b0a2cb42218ab50206295c0bb83cd06962cfc36785b2879b189c1e6843519a616dc568804b1d26399a01fc74d16d21d340798b5d040a2e143a28f9503ae2d3c5bd81770e5e133407486270b7615ec21a8b2d089a00fc07c82cc807f03a42dd86270af61034636803f189513365c084cd160513662ff8c9509b2)) (q (ReplayFast.packedGroup 6 0x2e7c09a87f085630f840e0847683b321242c881d9004e1c820ecc2b103b221240a087f106a22f84254870d004e0d8c9e5849d0e2a2d245578c731c010d8e3668562856311dc424870d03b20ac41b1871716050d8e0ec88490e1a05045f086f709520d8c1588837077218f41b2905d120e226c38b8b4f1b6e2ad21b2c84902821fc41a880270c8a2b121b1c8490e1a47d20ecc365109205045f093cb0e1a19fc385883103b218f432d849d004e0d8c390c64515ed0d8e52680271006380455441d9907a0d8c0ec467f86ca21240a08be127961c34013871513de158e38a81db1dee25fa1b2c84902821fc435e856308261e24959800d06ae20dc32d82e517c2009c3a583651756017c0eb81970d5612bc0a487c3199a1cb22b1c6bd10921c3424e867f004e1c842b18ef715a1158e424870d093a158c23b8849106e29c41728e8a8e431ff4575470d907220dc1ec8a708d9f04fc3cb467f804e2d54322c803094a0022192c8490e2d05069e5814083cb351c29f4141894a12742d68a4d094a11dc1dc85ad0b8e009c0a081e512020c9477b93de864b170c2dc8849064907960a084a5093a16e42e1884903ca1ff458183258eae001a0f2c5b90b5a129424e81e5028211dc2e185c7109203848ce8a1d14e2240c698891b16ee0c94565800715324fba192c0e10b8e2abc2dc8b391a0231ec25285c31092365438287570cfe0c9457241e58282129424e84770b72170c2e38849004e03840f2919d154a362453889031a62246c59486cf1b2a1d5c3228b2c8d9f2afc54c8b2d000f001c71d41e5889a129424e85ad0b8e009c3678585100626d20a0c4a5093a170c2e38141164a2db457d8aad089a370c6b84141894a12742dc85c30b8e009c0f281db0e1a31ec3fb814115e62bdc581841d183d05062e385c303ca1b3c0a0470d92b20506698863d0281079625285b90b86171c424802703ca2c9c59c8aaf083a1c344808a1c8e1b2ce463d855d1ada17f40f790d715c9079601385c70b8616e4252849d236a212438681410c7a1c8467e8d1b1dee200c41b8a7f16422ccc3b381e48e43129424e80271092171c2e191b50e1a050431e89850fee3664694470d8b72170c4ac895d19fa35240f386cf15e62bc420e844d1a52120c3ce86b08d9f258448484a5093a171c01388031b122aa2322cb2115b22c743228aa48d9707f473690d88d7b170c3878be08b97213441d45898cb2464a016c8470b961624016466d8cda353235bc84b1d0629c441b46a5835e1adc5d1864a8cc7199c331800c8d37188c73c46898b3a1a165cc8d108cdf19bc0dd80128cdf02dc0dd80aa89cb220404f82090d71137602d84e509ba133474493788ccb1dcc631465f8b8e27ea327c5b9186918ee66991b08c6b08b462d46318f9e039a310c6c5190e088410c83328c3b3c0404245ff80da13c483e45ef8b7215148858c7f20fa118627884608bd7170419745e1854e387a2ecc6f70a9a23ea2e6ce690fad16c60208ccb119a3d8c49f45a58ac22554096452d909e215a27ec7031a3112ce37e8c328947265c43490d6893f17043f9449d80122c3a1e9c70d1d01002600482fd963251fc158c0271ded002617e82b11636211430691b7162a2bbc56b8009162e20649e585b10c52189458987671c9a2c2458887d117f62a8c55e85c721f100261588b1b108a009c17e83d31cf618a40048b11188a16c415c82c30f221cac57c84d480130f4c3128b0905622c6c422860d162a46dc56b89e914de28bc3ee89a9135e26cc67e8d0103ce21dc7cb874b0b620e1c3b3878b0f261e446518fd1162646f410080cd0da22674004819f013e2234228886087a70ac458d82fd14250ac617e8f410c2a384458b83d302c6208424e8ad705622c4469684a285633d0430a82fd1c222c5c1e981631042127456b94cf09962c241588c95081a107427e8535160d127618d8e3d093d0f4e17e852d1e810bf65d581770eaa39ec3a68b110e8e1cbc2598b1707a6211424e83b90b9a2c2417e85a48b9b12cc58b874d16221d1c3ee872f175605dc1e988451b2646dc56b89a919fa1ac463d8a6f145e0ac44a643d3962a1f744d48cfd0d6226cc43b89a7175a270c4d789a11b262bbc5378a2f16360f040b183d3275a0fa458481af0982107c851449d8e5e1d3458884b3162e2bbc3a38b150fba26a467e86b1134e2eb44d781e71342364c5d58177100e29bc51791b715ae082424e8b1b1b963b1c5898b0b1c121a5485184db21121d9c2d8449d8fba26a468089e914de28bc3ff8163093a2c22259cbab02ee1d5473d874d16221d1c58a87530e5e213c3a591b7070e065c0c98ad7096611dc58d83c11e8241fc52a8abd1612033c3e88843154512ce1dc83df06c616c4259883523462c2a2d8c0271dee2c6430683650e5e1d345d58177106e20e432d83b90b4b2c2c259c0271dee2c645778b110e960e1c58a91b715ae41fc55e84b3162e4f2c4188aa304d21f4458444b393d229bc51787dd1b2626a44d389b3041233f45d688770d2a300c1a483f30212073c26688be86cb1d2c71482b90e4d0bf679a874b1032065c5d542b18562249c51242b18bfa201c4f48a6f0fb626a467e82b126ba1ad4358872f055e280c3ff8a1316350ac63ed89af1342103420e855b05fa0ac456b42fd960e17f440389e914de435c9258845162a) (ReplayFast.packedGroup 6 0x13c50a8a5b04e22e2442782970e9636ec24e838715da0bec1038f4311f223cc6808bff19962eb4485891905ee24fc12f8ab70b8e005458283c116a2361c117823307de03e408481c9029221840028197117a23ac1d78a6d054205e4145849884e308543cd873104e112be20686ad165e0a6c68b87670f1e45ac5be4271900e1ab45978f0b239a10f42a386111c4a422c00c840d20362d4435894b512ee0034615829b1a2e1d9c3c78d2916f908562e1856304e212bc42788530b222bb4a3f830f239a033c2a38a5518fe422c218842700e253940428295060e08540fa44af91e21c2413884af15da36ec2b185ee8bff188c83e45ef97122b4c5be8b05046e2dd45c18cdd03ee1cc44c1876726e601fc1878523053a3c7418381f48ba306f400944fd853a2f1468144af91e21c2413885630b86164425782971aa509c638188f10e06158c5be8ad3109e214c5c48b8305f604e436184fd0d8a10340678b4103ee2d7c3008b05046e09c22e5ccb711b9158e2e585d10ac6170c37b89fb0b2117462e186f713f62bb4a43849d061e0cac8e645cb8b861bdc4fd8b890b962bb434b85d10e9e1ff424e911d061e0f3c25a871f045643aa2e8cb41160a401c55b86f70f7a1b142068219179e110c2328b51020616144ac896118f624242ae8d890c02283a2e5c5c30dee27ec5c485cb0ffa12722e5c5630b861bdc4fd85910d5a1e54254459197062e24569904b16e9158e2e18c348a7f1c9c395851b09a914460a08f4b239a044c00444f19e561e6225ac37d08de363c17486de895f323c06744a9887a4732252c08f011619cc3ac447798fa259c20942698a3a31f2089c5b9109e1fc4312811312be09a42bd86cf244d11c64778b7a88c316b42a791750b3a197461443e18ef21c9a1a1c3432a2617d42fc851900190d0e0b58bdc861b0c341108ccf0aee0cf42178e68861b0cfc1868342865732d421e43279c163c741b6816b18dd0c365558e68858339f41d5862f1cfa330c11082c1068239a421786c8858339f4110862f198615bc364427d91320c9a123c06f0ec238ca122c83710720f64336421794e2172a107cfb7087a12720a1c217009a010c0468d210dd640043628357058249bc123820e8033151400a85ad0032050c12286810c46189c610925d20aa40fc2bb4245a21609141ff902b002a006421d806d18ca4dd40a1884f028216b467f91cc848b005481585450b5a45d42ce865d23b9050e2a280150b5a050c8ba859d0cba04fc8ee869a82873ddc0a1820d8a8a16b482141438b5a3ddc00a8143224617fc82041438b5a1fc47bb8019002a269437c83568033151400a85ad00323ddc3f885ef06a2188c38a8e6f027f15142d691750b3a1974034d1dd185210ec2bb40198b5a151400a801922ea167432e868123ba40aa00cc84f01de16b400c816d1cd233e200cc5ad0a8a005400c92b50aee15c48458623235e16b42a28c7f23ae05043f3804d23be023404580690e2a11c410d801704a609f43cc820d139a1ca2034c5451cdd00662a28015028241041ff806f0c4613c481580850032196432e84710df20c346a283df05dd00662d6854518fe30840a190ec802b16b400a8d3906a634cc00c8545226201a407586990d02188c514904124b900fe18787d71a22086414e84b51e5600fc3cc41359a8a344414e82451e39006600c843d002a16b46d88d38807b05048e64019802a16b469c884f026900562d680150032213c3f8803d027e0a5c15dc80109390a5e4278392827f16b442790fd02822dd45978aed15a6081c5a0813f1f4e260447e8c7512d904fe39788c1183a127201ec84f0b5a3cd4312813f0d5611848854019803200f437c80ef8b5a03ba09ac14128fd00f60a0947f028216b401e801500321c549f1846b0b2e19448e64019807a16b40a088730e7e51fc00c8b89026a528200cc141002a006439f87f9260d04d60b693e2802b00f42d68141002a21cc3f98297195605b423681e5026a4732158c197070104d62d6865119fe04d4099844b207a356c6588c2e852f16b443980ef8282473432895050c22033a00ac015109e03bc0a081d992f64732077c1410dd601fe06791cc802b1bac2d69195009e00f40a080ef19fe166c2ce865900fe3484238801703b200540eb8683052e1b245f682c3104652aa14bccc323990056375814102921aac0cc80150c4a475ca3f813927d1076629f84f500de2fb2077c5ad0fe200f409a80ef0c7a47dc354851122e903be2d687f102661bac8ca814103b21a44a9e8141003216b48ca86eb01f21fc409981d90d220484a0e82b117122df452d8a9b165e2b4c3e3839912b60bec480890512060f141e18d0103ce246c077829707f222340be8e2c85633dfc4e48903275907660a085ad28fe3cd4195414183b221240a08be10e06313425984a508ee038415d919d05610d8e1be836307010f763b68bea856329c41ee800c83b3076419b82b103b20504424883b05da34c46a183dd811a17421b1c0ab050d0ac60ec833705610c9657b860115e50ac60ec847705da0ac40a0884917c21fc435e8363064a12941ee8357036e4fac354862b0c4a12bc0a4801512d202cc05a87d686c7129442481410d7a3d440ec8767004e127477b8b0316f644ac56842b183b20d8c158436585da4e5a1b1c1d902822124046852f0f02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c20585790aee16e438e87230fca495461243ef870e24ec43b8099012e0eec1f743458dee07dc53586f1151e026404a809709320cfc1a987eb0fce297c257893b113a21dc097834507dd12be53980950136415c244840d083a110c53b802b0aee128c254c547239912665398099012a025c04d80c30932415c244841d0d5e110c53b86e701ce1d9c52f87a918ce04c224cc0c3012a025c499893b18f622740988a5f01d6207c53b43eb8fba26bc66583cd0fb2095404c80950222098c7d6822d03ee0fac3f089af1a9212a438d84af06820e1c24c44af861e39a4537845f0056200454d44a9812a026c3bc86f30dce3f8453944998fba33ac603448b884e15da23ac46b0dce165c94e859c87d7030c7d68095079a0954088805300aa01cc03a807700a22efc04b87e1135226c467e8c7b116204c452f80eb14ee08d404c809b1ac229cc37982b3151d0f3637586ed14e61ba45478a930132025404d87e1135e26846658d491f5a122c0fb840d1d1a1b221d8c1f725bd0b26269889f27d2356a14cc0f305323462007c07123ae33c2002cb6b001e170c1998005139e2e2416491ca8667001400789cf17120ec45c1847516ea1cc41998b6b0732170c8e686110a8e422c6fd840d181223e2199c005001e2dac2e18ce915d9003e199800f02f20014382852d16d50cce0078b4116d60014032833306a20d545768ab721360e641c48b89052e2c6a199c00506661be45b583cd079f213c3f743cd801e05e2199c00f0666076c0bc4333965e003c5a080cf16be2dd45b58b8306662e2414b8d04866718046ab421d8d861b1421b8213043a0ccc038400f801e14445b543b196d616e44f38004801f2dac1e68b75001e00145b586112902084c10e83b0879b2dac84585470c2216e4356901b1c4a528c7f68bc105e62d44257872f22420f32164c0cf0df20b2219ac55118ed0c460a08b5283b30a240ec430195360504541422f804e08bc0138b6b0c2a05e2118c427065e15da117c61116d50246013822f012208c41808b888123009c0488311000908c60138b6b1ab603cca408991058608c4a8b430d9ab62daa117c02716d6009c1868b870bfa285452d85d714c2356c30a8611066a0a845c48b4115da08bc56983cf165e381c3dd43cf87321f844d4932f194631ec68080d503f2018464a840f22050c360138005061a08be6ad821d045d0cd66ad8221045d0c463828090861b009c5b5430193561d8c4c880270c2a52041618231278d0bde3ea8e131a210ace3ed8c690f5d0a663768090845f03cca404215802e14fa107c547004e1f5c0f680b3201a15dc42c80930fd908363fc8b5c82f3473421e947e827304e4a3f84a902731c0c09c817903e33ecc3a68a210d8607663d5872a82f33e3c10741398e0602f483a80bd0e06038e7d9874d214e1b0c7ae84330852023c671853e800b00145b5407f8dee151447d406990f239a2020c5490aea15c40748bab244900fe2a285a724ba16740e18068800b2b4c10a8b2f000a2e0c429803f0c9e16e45be8041160a039c55b822f1eee151425987f118fe01fc09f8443041a0acc19a8ddd093901fe29c85fe808308545978ad3000a2e0c01f864f16fa076c5c48aed1b921bf45ba820700822d442268f15130a34046f8404195da00fc2a280051706193c5be8dc90dfa2dd45698207042a2cbc2dc81db17122c141cc8f7318b223744c286d908fa3c5201fc0051706214c01f8d09000a2e0c0ed807e807f08545978ad30b5a171c55b803f045e2df201fcad3042a2cbc2e38ab7008216b45a88b41000a2e0c37889c515da2f340698e1f1ed6103469185a4800b08545978ad3000a2dd40038b89007e038c2d685b90b8e1fa434386930fca2d0455b8d9f0b62254409c82f715621b0c20693650aba18045af80870be504e65768e1f1ada10347b540e3800a2dd4003829901c607c40ec80170f3600145ba8007042a05e421e8315053a4484393853f26ca146c13b924f1c461e62071c79b000a2dd400381f103b2038c09c830114424dcc0f691210e4e146c3cc82ed1c46424c70540e395da2dd437580e28603076400b800516ea5204364843706020a7429f4301800a2dd43cd86c50dd6001c9b941f183b2005c01f879b000a2dd4003821505ee086418886c50d921bac3f39279067607c42b4831726e507c63648017200a4d94890933a83b300fc0028b7503b20bdc18681f1087a520404383010b990c36072875d0c4232843f38221061a1b24217808483e32d7c0028b75000e07645c48b410c0207c4375800516ea001c03f41f196820bdc01f800516ea001c10a8b2f15a61b0c362840d03ee07c472f807e83e3172c0f842f7800a2dd4003829883b300145ba8007053200145ba800703b251fc17b91cd087a184444f80de85ef473481e843c83b300145ba8007171200fc576839915a608545978ab703b21b240fb8e2b11ba340418f41d9800a2dd40038b8902f20764145c0e504e310bc18b41d9887a472a0bcc00516ea001ca3f403f800a2dd401f85b9000e07643f6403f800a2dd413885ad02f2001c626879b21ea4dcc72d803f07460f3a138c215165e05e455b800516ea2b4c5a88b051b3e040c3758bd50b620d5c4ae8d730d9508be5a883eb160905e60028b75000e171c626807e800f213c7938006800b1e6c10a8b2f15a6) (ReplayFast.packedGroup 6 0x1b741348476805b181c7a34007800e014454b4007805a2a4c0298a7f000e0ccc19a4053805a014c5494007805a2a4c00380cf14fe014e54181410ffe2a6a028c7f902e9001e02880070ff22a5a003c00714c600b454986f900a60f3c541405380a2001c531802d1526026404a809706a20d545338a5f14d60f1c1fb891b115e240c8ad8a7b015e083a028c02d06022a4a016c02d151e1f744d98877134e2eb4088822d14d6369c0f88a6f1536085c541402d80a60154039807500ee014405e8bbf0fba26cc43b89af1342026404d802d0f5e1d9c3988a97026207c454d41318132025c31c8839108a2a0a05ec11102622a3c0ed80bd0fb626bc4d090350ece546c39340bd94d6001c53181db0baa299c088822d0fbe2a0c4d389b3175a21dc1e68da7017a2a6c53782f7152d076e3978131151e026404d82b282631d14541800714c61c04088822d14d6026404b83cd153604c41dc83f71236240c6d383448263212c16e84d882230fd453d8a8303b6297c08887df012a025c4d889b3116221dc09781f101f232b454d4111871e29cc0ed8a5f0222001c5318095012e026c53b87df050a26bc4d88a871a9222c495481310886034c24292c514cd076e08883f515060e3c539800714c6025404d81db14ee0a143ef8a87135e4aa46a48fe083b729ec2d78a6b1e62076c1e383bb153629bc32d8759257d076e2d78a6b0132025c1fb891b12063834656859b03b62a6a1a2c21714dd0446039807500a601dc02880551eaa2a0c5358111151e0f3454d821714de0eec1a241db8ca21ffc53f41118fc626cc43b89af13420fd453d8a830132025c81a81db0ece2a6c32d811089131cbc15943f5871e29cc2be800714c6025404d87df135e3524545848908861b8c37a8a8f1b1600b21f7c2c10af210dc2178fab0b150e3e1c78a82879b0f34535438f94d60e3c54d83cd878e0d121c7c38f079a2a5c1f5c8510c190f3667b83cc842f212c35b8e830f0e085a1e6ca6b0132025c1fb8f3707720f1c5378a9b10963a0c26c438f800e298c04c809b151e2a0c1e68a970fb626bc4d989a110ee1ebc05e872f0e620e3c53343cd94d6026404d83450fb60eec1e389af14de2a6c4d088450f5a1d9c386438f99aa2a1a1a2c7dd19d65382198d227229d0c2e0a3807085ef211444a4285812a026c20e87b70fc1097612e826395220844072425d81d62a4410d927a83b71da4016d0872069001e039807500a601dc0288055000e3d5404c8095298200b46248a92805b0c04039807500a601dc0288055000e3d540168a9703b62a3c3b49035133e261c6da8a6a822318e441f402d805a2a3c039807500a601dc0288055000e3d5404c809b0222267c3d687690601083ea948a76817b0e64603402d817a299c039807500a601dc0288055000e3d541078c0729c20e1c1c783b914de0c3c53583c7153600b40a08847107620e47678e5c841f246c088c8df00e601d4029807700a2015400394c71ea902f612a831b0732301c48d88df02220e64603891b11be33940fb8fac80cf109c2b840078662019c5498007150e083c54787451f1607dc05e420f8132026c05e87dd03ee26bc36289a11d19001e0338a93000e2a5c04c809b0fba26bc4d0820f20922a3a107c09900ce2a4c04a83310689019e0338a8282eb1fec530406782ea019c54781411536098c0f8d4e1078e29aa0bac175151e299c0038a970132025c1cc826307f105d60ba81f11f222a1a0f8ca67000e2a5c1988c5b045a07c41cc8ccb123a301a0f8c2070132025412e417583ee001c54b8a670132025c1cc83f9135a246a05ec7dd18be3eb2003c3cd150e0cc43a686c3081a09540038a93017a038c68f85fd0582325453b413985ee1f5a071cfb302720fd43a686c3214e038c27593651cfa533a09cc30b1a5902f612a8331079a2a1c00388570e9a1b0c7d981f11442175c0138edf0e4e1cac53087790f1e13ac400885b001a29bc30a865702ea493497b400790ae1d347d981db000e210405e81f114420fac5da820f02720a1205ec74d0d863ecc05e90750f710fae3a68fb314421c9c3c78a170e9a1b0c371848f0bc10f361f58a93079a3a3c54142638662026404a891b123a237c4d08262879b0cc41e68a8f0d5a095404c809b14ce044446e8ccb11be340448e899f1e86301c3d7903514de0e1c397876718a6208436e8725135636321f5c3cd151e0cc404c80950fba26bc4d08ccb04c740d44ea8262879b076c5498331013202541a2c7dd135e332c31a826286630fac54986f1151e014c02a807300ea01dc02883cd177e09541988a670222237446f8d01133e0d1454b8f4314de0a5c541433187d62a4c37b8a730de22a3c029805500e601d403b8051079a2efc04c809501360cc4116826311c6237c49c899f20ae107453b83ef20922a5a1f7c4a30667213c541433187d62a4c37b8a730de22a3c04a809b0662238c46f8939133e122422186e70ece40d2198c3eb15261bdc3788a8f00a60154039807500ee01441e68bbf04aa026404a82631f5a0cc419981f709320d02199c6f70de22a3c1998935133e0d1454b8a83109e1d2a1a2c09901364122199c30f14de29cc04a809b20ae122420e844314ee00ac400833286631bdc5398a6b012a026c1c383450faa0c3c734833114de0fbc82b8489081a10742218a3114ee)) (q (ReplayFast.packedGroup 6 0x11343b386d50e4e08b42e441b99d2a341a09ec8150c4a065c16380710f2e13d435081b909f215c42a4928f0d4206e40cb807101d604f41d78c610e1a306c78d427d8b8e030c2b386c9104207dc1c3827c852718b473e861b0526085234bc2071915158e0d981bb029d140e5af83c7017e2d6c8e6885116b20bec3ee89af134e26cc4d08bad10ee0fdc0d385030ee21dbc1e7450385f60f1c0bf8da512fa0d248a884df0a06158a348c7691b691a0e05f8f4c8cff2d6456280bf16b60bec3ee89af1366268443b8b530cfe1a0c5af8685070e0eac714872f1bc11a163a58b528d072b1417d836118ea0fc233fcb53158a02fc5ad8b590fba26bc4d08b5516ba1cc43fe8da5161a1d9c28ec70d23990a5e00291cd052e3d0225fc76f05f9124e71783168627442c2498e7886230504168c7f900090a2e2a285a722163be431b40bf817e0c4400240518e0a014418986c50d86084c145420d9442313a05fc20d017e213c5a940bf862200141068b5302820e4c7a0800481732b141dc91cd012e2d741ed83d9001a02fc419806116b6050483c4061958a473404b879b001a02fc3ec885d0fba2bdc8e6879109fe2d7404b8ac51352269c63d8bad06920d1c07c822d25762d5c28e8cad023e12ec5908061097e110c2d08d1101720b4225fc9a7175a0d1c5ab823d136621dc8c38349135e079c4fc80950102098410783dd127a041425f8301081e224a040c9b310ee02043cf817e8a3b2bdc1a3823f069247244fc8b4307ea042c22984d91c6102fe3c88af713f2091441b8b430c7a146428e8725017e08145ab8b5b0fb6269c5d68cdf068e14442c046798cf20a1a337d0d70d7e3b2a32fc2f711aa0902249c49313c919164e989e48c730c3c14e83e28c6b03942bc4227844e0392306c845094517fe0378a348bdf1cbc39545ed869e4b02042c0850ae91786047808b14f91766409947b1755172e14e84b48b8f15ec2bb8e7d15420392131c7d504c512ce2dc84b28b871fb42dac85316d105262e781488b673b0c29b45b1965a2d3c9868d291a4a3fba2d2c5bf0af506460c88b4e84d716942a3919f09a63fb4902829527d20b1c732413b827604cc2bb414b8296052413583588b5b2e1c1948b7c8b4b0a1c65a45958eda4fc22c8d0c51a96496a2c6c087023217e22c5cea106aa1b420a2c14516ad15a6180820e89bb107461386b1055e1452017d1890d69001e017800709b9139600384e48ac7001c35243dd805e001c1ee44cd800e00bc2664257800e095a04fc007013d14e600385ec8a6f001c017886e8a5b001c5f4451b805e001c8654515800e4a52288c0070a6d13a6017800709d1136601780071f0d11ce003802f08e512de003802f0b1912c601785b28477001c11d44af800e3de224cc0071325123e0039418891700bc0038a6481fb001c01780fc890b001c5014477800e00bc4ce4469800e00bc8dd43f5805e001c70e43cf800e00bc81d43cd800e00bc851439f800e0e7a0fdc02f000e07ea1dac007005e25321c7c007005e42021aac0071ee90d460039072868b001c7e94335805e218a199c02f10cd0c06017886085fb00bc0038ba085ef00bc003889085bb001c017888c856700bc003886c854f00bc003888680fb00bc003807c851b001c4354285800e222202ec00700b909a6003888484c3001c5de420f800e22020fec00710c907c60038ba483b71df476640f78c2203da0bac72d0a32377a0b9ce751a8904c637d8172825b37b46374097812e0bf2088c66f0b3900ee3fc8a5c806b39a43ea85bf01d6122a019c6590cba0032017c965005e3294529403188ca1bec3428ba6805f290c0f88a4b005e28cc37b81410b8627ec088402f948600c40988a5b005e287c01d85c1109e323c3ff8a3e806304c4088402f8262296c01d81db147600bc01880350066190451f8a432116295420680c3090e24ec44e812c806700d40ed8a3b00663aec515403b83b628ec0178035146e00ec1078a46807700ec50f81db03e2292c234817503e2292c01d8a1f03fa289c3758033148605042e3865f14b6465452b8a2b1902288a0fec1f1149600ec50f8e5f148500ee23c8121009a076c51d8a3703e2292c1308a470dd607f4513803b096e293c51185b112ba40920fec02f0062034c09681fd115909860ed8a3b146e00bc01a820f883a121c49881fd99be40920edc1f1149600cc0178035041e291c0ed8fa5146607f45118261146e1074243893b11ca2fbc5218c37149d09860f88a4b03b63e9410785a71a12006452141fd84c2287c0f88a4b03b600cc017803103fa1be45138f77145635e451b426183e2292c0ed820f148e00cc01780310b6a375c5158a2704d2098451142698df24632130c20704c104460888a5a841f07c452586eb041e295c4398a42841f083c3fd8a3e841f07c452586eb004e176452d82a7022107c69ff898d121225920edc13114b61fe452b884f148505d65278853148505365e2829d076904c60a08a4282231fe452b40bd81d6250412e8049069e075473487c3029902be37684651a1a1b8c25886c703d21454688859481371bcc61e82df1981026600480979dee200c5ae40958ff61b445ab407787b60dfc0ae8bab10362114083407582ba4872039c29d052a046c0ae84c900e101564e8828d0e4d014e0728d4480a31be43c581412026) (ReplayFast.packedGroup 6 0x145400080d7101a157a1a9c73119fa3582195c0bf16b61a0c4d48c7b197a0d4c3988cfd005a269c5d689af1342156419f83570ff21cf41cd92f116be0cac56f8089060d0d5e14c83cc86a718248799108867f269c66f89af13423adc2608e7721110cae39880271ac22c8409883db0cc23a92192c0bf16b6156410f833f0676030c1c38dc10ac202242068b9b16ad0c4e18786cd011a525c291430796fa009c5ab42b596aa009c5ba429982160d240d88db2851715849ae80d684cf0c5490c41ed9a221682034c6ed1a321d3414591b10b7a01a414c91cc80d31bb468c8745051646c42de829900d20ad43c58c4304b207b418b8f2283db01a437684350d8e117c18382670dc101a6376828b03da01a43eb430785164ae421a86ed1a321f341de850f25b907b637684350d8e3db40f687d70517334c3768d190e9a0a2c25442eb8386324a171c0e50ae215d42188d2700e10216072808485c309ac44f828702320e1484f829b00190b6e2a583ef0ada1b2215fc07d257909ce01d8b0284a315d42b880e9086e2512127cac5004e2b4a125c23f07860d1a0f7c1ef0c0a18044f8826083df27e4599860704c1022640480bf16b61f6c3fe8b0d135e26842ca89b310ee269c66f81e71666182430389f9100e1fe48e681ef043a08ac1309187112e0be41dc876b07f23c7416e84d9117a073c6db8e5b011108ae36683dd05fa1e942808094843b26cc43b89a7175a0f1413d83f2834b0fc40d283f883df27e43b3878b0f261e440f7800d0da2067c3d287a70a02122a10ac807239a212c3bd851c840b23d4599408981122cc200ec17905f61f744d98877030226bc4d0801d101236920c0c39d030100763ee89af1342085417d8ccb003a08141e28324842b1cdc52c401d803a0084132420585b20ee43ee89b310ee26bc66589a105f61fec0f2807d054e0acc16e8913118625243fe820f0e720e6c73387f907f214ac29b83d7039e08dc7c941e5900e236c286876b0ede142c0f78b931c623a9432d8b42836b08dc3bb41798fba26cc43b82fb101a0fc20b8c2610e75057e0e783f882b71e4c336414385b214da09fd2271fc615547d940f7a2a203ce1f48d9281cf0a7474e8277042902ce5ca83168127029c1a4408d849e094418382eb1e3901fe9538dde809b2004002404b8ffe0012021c11b06fd00561718179002a012c2de87090b8500560258b2d00fe169c2e1870b15a22c0c0268b7b046e0054596807f0626010c1718b8916d242ec3118905027e079c2218d8080ff2c0c0268b7b002a2ad45a7815b00961c2c2e185b916d10136025864f16d1012e02182e3011a013402586f9122201fc00c404b809a023400a80430096024c2228bc91ba21bdc220404d809a2b445c082fb16d216e41718b89011a005402180e70dee1ffc5ae8547148a351405940e785c6119c5818015156a16e45a787f306ae02cc1878639096a455c1c3891707e101365b485b9169e023400a8ab505c62e2437c911315d62c0c2338c03120234043ff920b20a2151c6fd804d08c5033e0bf805d8a5601744a4408d85c602348e6409380322da2046cb6905c611c45c48043011a5434049908b084e103452a85470c3a4c22049ca55002a0b8c5c482db0e1e3fa42338b0312c632749ef863d120627248e9408d80862dcc5bd82e308e2005455a84791aaa0064845930d081a16c45688c0f211616e4397809318f2291200ac08d05c62a243858cdb10b2010c5b9808d0cd22dec1718a890e1611c49d08b2d002a2d3c8e68d29211653ac4c2408d819e02341718b8901e6039c38494a081e72b445818b7b046e0b8c5c4804316e62bac84890bb0e1232bc59640cf811a0b8c5c48b0315a2010c5b986310de22bac8838b81019e1f542a380e50a920bec99a8273053a0e1c2378e9d01df38146ef40cf960618c45758ad1011a1bc45c0804316e6441c1718b890b82048423382fb266a09cc18b8397019e23744808919138e433c1fb822d04f611d45a7817b08e5033e0218dd916e5023624f83530b821fb404685b51701023602182e308ce1e6c6b2885921224734026d08b0c22151c1358e25062e0ffc22d404385c62e241e8804316d20234375804d09662e040678e5f152a2bac70f8f6b1606119c568822d085e0bec3ff8a1b0bc22d741c48a7906562c62067c08d16d2013437580cf0b7240041718357241603cc31040cf811a2da402686eb05c62e2410e87ff01e62d72026c04d087a02ce1719360811b0b8c5c4808d019e471a046c20505c6010c5b4804d01ee151c44f87d7050e4d82026c2e32415010e02186fd09c1010e171817916d20b8c02186eb0e0a4242021c0b307a2005465c85a7009a308492e8043011a06d407781e50896475c6178991028615bc88982bf1cad01367bb8cb9009a1a0432c865d0626003411582e1049605c41ab926f02bd02ce7bb85a70c8a1a0473c913f01660f8a322cc210b4e0b8c077816d26ea40f48e640ef87a203ba270cc9b16d1118e1c4849c87a30b8c5b48179203a4732171c14116d10a2e013878b0dbe1b74231845f1bbe0b8c270428385061bfc322848c85070504013828b221601bc27683d10e4a51743c8866d001a0454610424d8dd61e2c1418f591c6a3b448d7872524a209322e4c6d3112e46222b4c0cd01aa15a22b3d19b0f3a35821d7c7d51a52))) (q (q (ReplayFast.packedGroup 6 0x2d5419b8b5f059a0b7c0b485b71f921a0441c4001817e2d6c0f2800101fa2b7a0b4c33715ee0d145ae80bf16b62d645af82cd0d061ff458689a719be26a463d82e5168618f45998db71c6236cc554844301f21714386868b0d1e0cac562801d0abe030c6a2816886571714195804916aa1c1c25c4345866e2d7c16f82cd13b50cde5ac863d017e2d6c19b8b570ed200a457b433785ca2d0c166863d017e2d6c3ef8e31134e110c5d686e7045a42ec57b42e585ca196c8e48b5e85d3492c56f42e585ca0ba456f80a90617439c58642e9a4960b9632d8b5f068a2bdc32d8b5f078e0b941168347121226cc34142e58cb62d7c1e3865900660b3431e8683134e270c14d807e85bf0b3431e80bf16b60ee40e2830b011e0ba417282df066e2d7c33d8c8d00ff03c403f8b56866f02fc5ad82df16b20c2c174863d13f2196c41983d916862bdc5868337158a0e3c5aa87dd06ce269c5908cdf20220eec5ab917f0b010eee3ee89a7175a26bc0f38d290ed611a21c7c2d30ffa2d721b3c0bf16b62c340548adf168607943ee8b5d134e2eb46c48aa918ba19ba19bc0a915be09543fe8b5d05a619fa16fc30b077202fc5ad833710662bdc16f8b210a760f4c04d8ac51fb62d5a16fc0bf16b60b3418583371066196c5a1911516aa0f645868af705be0b2c1dc863d13f211e43f089a9134e33f45d68cdf1b0e042c0848367071e2b1437a8144871f2c344d48d011e862b7c925809686cf40443e5872f03b20ccc7d082f6866f2d7c19b834590022c3219bcb5f21ce4722185c1c514e20f92166c2cd066e2d7a169ce63122a2b7c0548b0c859b3d048e48393105e2d7c3b3863d0d06269c4e191d315ed0ab6a58853e854f0bb40e28521001901ce14d829500e6003426284cf06150a965a18af71b6e2aa2147c28d1185082e0728cc5010907fe084835483cb02fc5ad89f90e62079402980010fba2ffc4d081e7000608f44d489a70d621acc75086d5197a2eb40ff8347078a0f74494825d22120224512820b0ab211ec210425d873a0f9c13084db0f5d082e39880bf16b607944d08e67158a1ebc5ff86b310e203f456f81f70ff22d7c34189a7175a1ff4586830f15ee0d2c1a380f907ce02245488b53195a26d20f2c0bf188e2d6a0acd48f155103f639882011b25000605f8b5b0e621f744d48cfd00a61acc4d789a103ce382416789a7175a32f44fc81591cce1ebc17c80fd144a44246188b5307ce2b7c10580010692232455480ff05b903f639887dd135233f435989af059e079c4d08cbd03ca203410e822b01fa15ca0f2c731221230c41ce851482b302fc5ad87310fba26a467e80530d6626bc4d081e71c121ac416789a7175a32f44fc84db02b2442439e8c31073a14541308bfd03030f1417e41598e6202fc5ad87dd135233f402986b109b61acc4d782cf136621dc0f389a1101a087411588cb124203f456f85c901121e842ac81810c1503f63ee89af13421cc40f38e09134e2eb44d48cfd25e24cbc0c283cc80a702fc5ad87dd135e26844d48cbd19fa27e43988053112e411c35986b102b2136c56f932f186203f40c2834482b31e6c05f8b5b0e621ff45868b570fba26bc4d080530f4e056417a889704ba269c5d689a919fa201c35991cd0f160a920acc0bf16b61f744d38bad135233f4403887103b21acc85d83b904022d7c56f830f0f160a3a029c0bf16b61f744d38bad135e26844d48cbd19fa1ff4586873102b214143d782a703c2076435983b907ce08048848adf00a60792153c0bf16b61f744d789a10e62056428287af05f227e43fe876f16be01ec3b3825d16ae269c5d689a9197a33f458688070f361acc35882a515be4cbc61880fd030a28941a242a586360c3c10588c911a2090c1a383b9051f20fc6d58dcb05360a16538885c84bb02fc5ad87dd135e26843988da51cce14140acc0bf16b61fe40ac41d990e20d1a0acc7dd136621dc4d38bad135e26844d48cfd0e6233bc3bb8537133209ec1e288d907ee0d1c17d88710485032667789890a6d00060fb80bf0ffa2c34187838700022ccc12e922080370bec17a80bf16b61f6c4d38bad135e079c0fb89f90036029c06480c5059a2aa40ac8b20836b2d540d0c7070c75056617d8ac505e2269c5d689af03ce26a467e80bf16b627e436986d1045a1154147870716aa2bdc10e838f0916027ca6c90888037519436986d103c60d5419a8695003502a605483bb15ed02a634189a91a0235a40fb87fd16ba0e2419089b310ee269c5d689af03ce22cc67e81b511fe0fcc1f88ffd158a0bd41428b551f661d347be86ef0e0e2d5c59080a903b20d9a054c17d034202a40ac88bb116e0a9c1ee8c62850b05f41c489f904020a141528367034202a40ac88b9117622d4199828d013e1054358428593f223ac47488e7050a027c35884150666029c6c38af6836b06d45ac42158f5a1e9c15784df04c106d63fe8b5d10022d4c1f58b5e8273085477b402d817e2d6c4de80bf16b6181c0168adf18621f7c2718d3a805b1ff458683d5017e2d6c3ef89a918f6181c6e080c3104a135c88e830f005a04e415a40458c0e32543ef84e315390006090831b055a02fc5ad89f90e621f6c4d489af18f60d4c4d08ccb005a2bdc1ce820f04c2265443e8045000236947338bef0ff2141416981b4800300b4156828d114a) (ReplayFast.packedGroup 6 0x1f7c4d48cbd192a10340418adf01360ee47528b57135e332c36481f7043e2b1417d825f046e2bda041cc310106320a040c0b3108a020205ecec91cf502ce1dc809b06c220ec5af408186c22d7a03acd011f2e31ec67e80a300a601d42af83b5096e364c1ca84ae80eb156c372848480a7325435a82090909006e03a8b5f01022b7c0548b0d0036085c5ac401b81022b7c05f80bd16ba02a45868b5b16661f744d48d0101fa2bdc0008e4f16aa030c00d87d50165006e05e8b5d01022b7c59980bf16b61f744d48af7000226cc43b89a7175a340403a8b5f013633e45a1801b16ae1f5c75280e50772078413c401b817e2d6c0298b2101022b7c05e8b5d07321f7457b821d135234047278ca3134e2eb44d781e7134201d44fc81e504961364293876b00361eb207ecaf7166616ec55485a3168602fc5ad805316421f744d38cdf175a01d45af809b180638641dc8ea516ad02f60408adf166601d45af809b0c4a49148a7884501522c3419883a909ea1a8435385bb03bd0206599807516be02045aa860d16ba03f45ae809980022bda040cb3300ea2d7c05f8b5b1cc62d7404c8139061e2d643ee89af199602047ca8627074603b405e834081032ccc040862323ae189c33a842f055902061878b33010202f43648341086e10bc07682ac817b014c5908b3303ee087c10c8ac501ca24fc0ac4081a23a10dc3648219067218d203acaf7166601a40408b5500022d7482880bd15be04c45d5807482633d04034808116aa00045ae8b33017a2b7c0768f35168602fc5ad87dd134e41445d680530246456c55440bd817e2d6c1e3806901022d543ee89a713862ccc0008b5d175a26a467e90510f36014c04d89f901524bc41a48b0d01f202f490e8123136a168c1d9902b0b3e2d5c2369280824701b42dd80e90af6010421d40bd934e2eb41a489b310ee26a46808387244e0fcc190821d09ae048c0be8170810302fc5ad8b3301022b7c05487dd161a26a468087f916ba41443a68fe3070e489c18f8437178d02063fc8b3316ba41443a680759a3e3d02034cb5901fa2d748738b0d01520ba2029cb3300a62d5c0348b590136059c09c8b5c80d302fc5ad8af70b6e1f6c4d38bad00ce2d7c034876700ea2d0c0408b0d015236242a18adf155202f45624081817e2d6c3ed89a7175a1d9c03a8b430eda1dac4d988770b6e026c41f83b91afe042c08182dd117a43145ae800101022d540e781a106264ab456f4075813632b42c4883f01f207046c3912907b22c32034c0bf16b61f6c4d781e70b6e026c70a8db50da6110c562823f00d2519422a89f9017e2d6c3ed89a7175a026c2db8b5f00d211a45868cdf07ea0f1426c8db715520124630833116ba00040da4069817e2d6c5a18f310b2d019e05f8b5b15ee1f6c4d38bad13860d843b480291c2a0d241d9857f16850156072806705c5014e599806916aa1b342db80bf16b62bdc02a86f30df62d6456280530fba2d744d789b30262268443b83b900e9015605f8b5b15ee2ccc0348b550d9a16dc02a83b9028a2d6402987dd16ba26bc4d989a110ee05a409e8ac500eb01d47af8b5f070e453a0b4c06916aa2bdc366805316ba41442db809b14260f7c41089e3244e0f940db8be6827b02fc5ad806916aa2bdc5ac87dd134e2eb4366805316ba0ee404d8bc9168616dc09e882507be0e4c5e881690bb2074e6018aa882d31f542e580e4827b1b340348b5500a641445ae809b179216dc5af914f108a04f41b382230af50516599809b02ce05a45ae405595ee2ccc0348b5500aa2b14098814516b904c605f8b5b0b6e026c0b38b590fba26bc4d989a110ee01d43d18b5e80eb0bec312809b06c23d7c1fb838703922084351872f0a79015605f8b5b15ee026c3ee89a7175a3a945af83611c1a01a45aa8af7026214ec5ac86cd00a62d7404d8bc900aa15441b34055817e2d6c098853b16b20d840348b5515ee1f74366805316ba26cc43b89b1116226bc4d090510a6a14bc292809b179216dc34f81d307e20bc403a8a8105de09243c7808500aa28b203ac1c710022c34913807483a702fc5ad838710421cbc3d7908907da1d9c0e98e3701c9074e5a18c550bb2030c4fb8aa8826302fc5ad85b7013605a45ae90510d461a840e488450fba2d7c4d9836110ee0fcc1c3921d03a604c20b4c06916aa2bdc0a2c00101fb04e45ac408581ca019c042409b81fa04e45ae809b16be03f4400830a813702fc5ad87df134e337c1728b43013603f442582df0c7a33040a2409b95ee03f44258a710a760f4c04d8ac516ae08dc34189a7175a369c10b8b0c81fb0cdc5af8a71017e2d6c5ac82e516860b7c31e89f915ee03f459087e3135e269c0f381e516ae05a45aa805316ba211491a4169817e2d6c31e82e50fc6269c66f81690549079666f9011089a44442c3876b0a5905a631e82cd05ca2d6419b8b5f14e22bdc07e81690b7602fc5ad8b2116861f8c4d38cdf175a160453882e516860b7c1668443089a2d5c79480e50dce08b46d38b0d10720c5c3eb86810c3105a65908b43017e2d6c3f189a719be40444d78ccb135231ec16589f9166636dc7188db3028a110c224810b0212096417b86e7158a228c199822d05f62fbc12f847d03f20a2a07ec33716be29c416f82cd068a2d743fe8b0d01fa1f5413740fd96b22bdc1a28b5d0002)) (q (ReplayFast.packedGroup 6 0x2eb44e189af03ce26a468080450afa1e6c3fc90bb078e23fc7cb8349045a00b4562807f16ae019c12580f10b5606bc5908665079d01fe05f8b5b0036007456f87dd135e35244d48cfd01522c340228559013627e40188b21000e2d5495492c908d60a1c6f14007883a4e2464b8c95019a001c242402d808a02fc5ad801d15be2d7c1e380690fba269c5d6809d16ae42ec1168ded01522c343fc8b5d138615f43cd83930a0600a43b392a700fe0a1c6f3401d817e2d6c034802d158a1f744d781e715ee020400e8b5701061a445af408381020074016806915ee0234187804501062d740008b5509561f5a040caf7017e2d6c0168ac500d21f744d98877161a354c3fe8a3916ba0e1c0404083874a02064228684803b011457b802d158a15f405f8b5b013600745ae83a50b220e4c6a28b5f0a0634442a78029053a3a743b380ee803b0c3c0228af7005a2b14034801b0ab2026c05f8b5b003a00045aa8de3292e0a740408bf71fca4bac94c4081817e2d6c0168ac500d2006c3ee89af199608b45f782fb0ab22c847368c950db612042448726805b01a40408b57005a020c7318b5f00ce354c8db874d0d26347a041cb5501062c34016880116be21148db408381022d5c0168255063602fc5ad80690036156418783a50d0626a44d789a7136226cc67e89a103ce2eb44588877011224bc36b833b01862bdc1a78531155222ac0418cd9077203dc04a86b31c1207642b982fc812b1cbc1828d1e811307dc10d86b31cf6360a016c06916ba03f405f8b5b00362d7410f802d16421c1c3fe8b0d171a1034219935b1d8100b610f80bf16b6006c5ae802d0e5e1b24206825a805b02fc5ad806916ba1f744d789a101022d5c3fe80b9011202640164089803602fc5ad806916ba1f744d4808116ae26bc4d081e718f61e9404a801b00d22d742ac880d01122bda04ac4230129031e304839d1021026658680450ece35143a78a191a2100b605f8b5b00d2006c5ae87dd0ffa2c34022802d043e26c4458825513f23b0488f80c3069e2bdc55480d10106122c04c40b98a4e1dac3d24099817e2d6c0348b5d0fba1ff45868045135e26843d38767017205ca041c1cb01fe04aa040c045017e2d6c034801b0ab2026c4fc803116421f744d789a101022d74016808316aa2e6c37785d509f210e4397816d10ea177c2d78767033e2aa43d387a501a2149c245408380d202fc5ad801b0fba0d4c4d44081817e2d6c00d8045013600c45908d7716aa10747b890d7108a04f400d80bf16b61f744d48cfd105501160418adf008a2d7404c8b550102135c7d580bf16b604c400d4099810202fc5ad801b00d21ccc20f8c0a8103031c39780bf16b6006c5a1806901321f6c4d98877134e2eb44d789a1135231ec67e8b550102440419f86b307d20d5c57b40c7817e2d6c00d8b4300d202643ed89b310ee269c66f89af199626a463d8b55010601145ae808113f244040a285fd1cf632542af82a1082e098413488bf114604e456282fb07ee391c063812903f6099209cc9a918f6006c5a185fd0abe030c0228b5d01062b7c73d8629134e2eb409c821b1d822bdc77e8d87161905160228b5d01062b7c509813d9a3e354a09cc5fd1cf6157c1d580c30bd902660418adf008a2d747318b5f010202fc5ad801b168601a44fc87df1352269c4d98c7b138621dc0bd91010e9a026424583f1070e04c67f185fd1cf63254206867481332ec46a987671a3e314c73d408395ee02fc5ad801b010201a45a187df135231ec4d988772202269c5d689c3135e26846808cfd008a2d740548b0d06921a54601810911fe020c26b9105244e026453688bd117e04c471c884516be05ec16e82f50ee21eb204cc0bf16b601a40548b0d008a2d7404184d7244e006c5a187df135234044d98877010223fc4d38bad0692042434a8c7b2202270c67e83f728de0bec562809916be05ec17e81311fc61d340dc8e7a826327e45aa87330999026600d80bf16b601a45a187df135231ec04189a7175a02041a48109136621dc8808cfd008a2d7442282d316aa1ccc23b4083803602fc5ad806916861f7c4d48d01136621dc04088ff134e2eb41a4810918061a5463d910119be270c4d781e7008a2d7404d89f904c222fc0e783f728de122c0bd8eb716be21142c58e0316ad011604080bf16b6006c034855913f21f7c4d489a7136631ec5d688772202461c57b808315be0d240228205255a0a3c5364083817e2d6c00d806916861f7c57b87fd161a020c41289b310ee269c66f89af199626a463d809916aa02041878131158a0bec0bc8f5f0abe0e1c061834103ee097c116823704662d5c3eb802b0f16101c22192370b0a38c427f81af09b104c605f8b5b003601a45a187df15ee1ff4586830f134e2eb44d48c7b01322d540408325069e074a041c80723990206034808116ba020c07ec09916a9020e05f8b5b16861f7c4d38cdf0166020c1e18af6816706b40d885828107020c0408b5d00d202cc3cd80bf10aa1ff4412801b16b62d0c3ef89b310ee269c66f855913f22024303833f05fa0b7426c82bf117a36dc304848b03de0e6c0af4083816601a43cd80bf010221545ae801b16b61f7c4d781e7134226a465e83b9013627e464a8ea516ae020c397881104560e6c12e408381022d7403480b30f3602fc42a8b5b0036) (ReplayFast.packedGroup 6 0x16342fe8d5b240a0a9c1c2829b0cc64dec40587c9018601b43fc8dc1168102ee14a8383058e1caa04dd4fb0a420a549f482c707023994176801080a3009ca3f809b00a20462054c9a9135e33f40f386b1081a266a04dc0050bd2009ca3f816b02ca2e245c28315053a3064395877d09f6017c5c08071299a0b1434e822d1a160db48d98b7a809b0144013947f009a04642f48c18809b013430b8b68809b009ca3f84fd010e0134028802728fe003414d8bc50f7d0146002802728fe0144058855309a617f45c287db135e079c5b48d5b0c222cfc64a840d0f06266c1de8b7a80a300140548b4f0aa6134c2fe802728fe2e1464f863d00a209ac0e28b3f01360dfc56791350815014664f8017004e51fc05d94fb1ab6014433940bb9cba356ca3682c9052a0b1c17683808153134c013947f0152327c333866305365174396805f01a20e02054c4d3004e51fc0b2816b0162076c05440b182d605942a984d3018252f4a2e807109860032054c0051702009c269947f17122e145b987db135226bc67e81e7015228c420684f70d6201c439793e88153110c2358d1516f5026e0028b85050e327c31e8e31192a110c273406d800a2cfc2f38b8480a3021c026c4d116d2194c2fd404b800a2d9a01ec02700010016002849d009a001424e802710060002002c03d000a050421e8296807f0a6c4f18c430ebd00f6002816e802b1c7c2374005800a151c000812b002a00142a380f08033382c74e818d0151001618b800500a237bc1bd80190e56100401e8bb31fcd00f60028def06f600643958401099235f4058830f007a026c000812b0c6d00f601e8019800a37bc1bd805100322ecc27d8bab002a0c4400a86370ff208ba00ccdef061e001400c85790ae2062c2f54019884e10bc01f8bab1b4200642ba806d002a0c44025406d9bde0c3c19780c90fda43e438a878d0f1e0bcc13580fc803335f400c80c90b7203f41358e5d111d012e00a8859004e03c201fc0c90e3a001484e815d0002123402540059afa032402883171bde0c3c002871f0e3a0e04163805f17a200fc215842f00e21d941148197182a1dfc3d987b50f6215d412987ef0936332201fc5790ae2065c2f5400580a20c5c6f78d7d000a01b405f8579017600fc2a840bf885604cc03840bb816203f2036cd7d00a20c5c0588001000a37bc187832f0b8201b407340b181c22ed2036c551008200fe40b8e7d052a0e0201ec2c9022600f2002c0511afa00140cb819905c2208407e400580a2032418b800508021c8c5d98578800b35f439580e10002001405f80e6800b006402880c9062e00fc2e080bb0b7235f439580e11bde0dbca2e80050ce201b441093c480db15ac0ca8679038e147c179403f9afa1cac070806b022215d200cc0c90a8a006405883170a8a169c77c806b00da109c217840107fe00fca2e859d0b2e0544074927b069a045429086768163151418b85451afa006407f807101de02c421584c922164754088ce7d01f902c60588def09924c2a07fc0190a8a35f42d38051052a04442b88e7901fe04ce143840127d1044602885450b4e006406e83a7052a01bc088908f050e4fa45da8acf080a18dc2ce859708c204ec34087f0822301442a285a7003203741b88def27c5037614a837d07020a1c9f48bb5080a044200cc5451afa169c064805101ba1c7c38e926907c6351418b8381027201c45d58da11f2a005409980190cf215dc22e846b1fd20a0c16840198b4e151421383ff0032165c2f185fe8267169c2a285711cf2109c1ff8fe9003216742cb813302b64caa09cc06b17660ada06ec4fb01b9032606480511e3a038400081390826012a09cc0c900a23c7407e80e185360a541359267240a003428c909f0b1a0dec89240c980a23c7406480e126d20a1a070cdef02320e12064c0511e3a032407080ff9bde02c41c240e181c203240288f1d01ca0c3c143872d080215c42e0832f1fd20ac2070c05117661c9c5d580fc8193038406484fb09da1ca2064c05101c22ecc06440e180a23c7407285750af216f41388d168193014478e80e500e20c5c8f5826d101e15e42bb85b90c6d0146064837707c603241bc8d7d0a8e0ddc6f785d100da14fc0de80d11bbe05d47028d31017e54ec070805104990326064800101fe04ae05f804a81ff032407ec0e7000103c63fd800081df169c60640e78ff60052068c48d047103262a3826b004e08e424a8547240a53ec18b40bf9082154205cc19b076d02a6a7980e6813b447432a409b8ae217ac2bc4099800a2e1a02ace7d00a902567118d8e811b081c8588697063e060c04f40838d6635bc28d40818af20fbc21b86c1299d01fe6d28e670a0a0322034c0eb269901861168ca6808b07cc2e7402d9a220a746f9401d97562054917401b8e9a0a4c10c94cf086e3df2000cb53017e2d6c00e8adf01522c3401680450fba26a4680809b00362aa42d7859116ba393c6f880c303ee000441f848d022a07542cd814b04ce3442000c01d15be2bdc05f8b5b00d21f7404d804501522c34016859116ba00045aa8399136621dc1dc83d907b63d7c030401b803a2b7c05f8b5b01522c3401680450036026c728859116b900b60168af680cf1f744d48d011f2d001e3ee89af1a9226a467e92f1000d00b65af80bf16b601a400d801d15be1f744d98877134e)))) (q (q (q (ReplayFast.packedGroup 6 0x131426782ad00021fec5818b850a2e13fc1ba83b9004e01cc25e803f16e628440268b4f00a226a44d38bad068e0d24601822d01f2042c55a802b01b62dec3e4824b07ea08f40ff80e507fa105c25d4051800a00043fd82d6809b3444026403f800a0094013801100021fec5c28097239a1c9c392829b00762c0c01f8d11110620fc00683b90a2e01365ec85a0807f00448e6803b107e00140088027004a1c9404b8727053600043fd803f06d60ee42758401055a0a1c7ae8517081a2e1458180730fae4b2c07280b516f612ec9b28fdb0fbe325456889a90bfa236c3838c7b033a420c0eb943a807f001400880250e4a025c393829b239a00fc1ed800d0a2e13fc1ba83b900021fec5a78b03004e12f45c28a110d861f5c96580e516f612ec3ed8fdb1352269c5688bad0e0e0fd4596930d226d00fe00891cd107e00ee00891cd012e0094393829b14e2041a012c0050022473400087fb004a00e43a28027012e00ec122888310ba196c3ac9291259500ee002801100021fec5a791cd012e00943a2803916063e545c286cd04ea05dc39791c90fba26bc4d389a1175a00ec047808b07b20a6c12c84a5007e48d43ac826f1bbe2b4434786870dda0c3c3e1807f009e0d640a78ab48077001400087fb170a1f744d98877134e2eb458191cd04ea025c02683b907b6329c1a48c03001a08b408584ff257611cc5684025804a004400087fb00a1009600880010ff61cbc01d8b03004a54ec04b808b05362f141b140518e5e00ec5818025239a01360028839050a20fa012c005002200043fd8b8504ea2dcc0138097239a47241dc83d907b6003427f87dd1b26329c4d489af134e078c67e89a1175a1ac4677834901f201445a7810b009a01f429b88d7004a090a028c00500021fec04b91cd048a2174656811f0f0612ea026c005170a3f6c56887dd134e2eb41a480f91b2626cc43b83e9135e268467789a919fa1ac46538a1118060fd4085804d156a0fec20b841505ba2cb459f83cd1192037c8c4832d072e4902026c7e11352269c67e8bad0d6210441fa403b8022025c8e682170611009e002801100021fec5c280971832286478e8b0309de0ee40138d03070e447457587dd1946269c0fb8bad1a7e099a013c005002200043fd8097239a2c0c5c28f1d1832005c14e8ddf0a2e0ee40ba8a19004e00e4030802a804f143c00891cd012e17440c781892a76404c42586a68023009ca3f803b02d600441438119053a01343968dab14322f5c1f2404d804e51fc01d801102320a7402685e900be1caa026c02728fe00ec0b5877d04ea01442eb8011050e04643fc8091009a026c5b580a91c4a00341d88f2a812305ac0b280910161014601d802728fe004408c828702d6059402880bb0163030489085f1016102ee01d8051004e51fc0b5877d0152004408c828702ca175c026809b01621cbc38e85f325361484193918f09e102c686e80fb00e20034a748f2a8137009ca3f803b0152004408c829d0be217bc04d40a9800a4dea04dc5d7009a009ca3f803b02d61df413a801102320a1c04d87f90fb626bc6c981e703ee099c795822d1c7e344c1b68b7a8137175c026802728fe00ec0b5877d04ea15342a38767002204645c48b4116a21f6c01292df135226bc4d3824f03ee33f465e89a1175a511c05180c7112e13fc1ab941c80bf009ca3f803b02d6004408c805f01a23a72008c02728fe00ec0b581650bae134c2a980b1009a004404c8b89015217cc3ed89a919fa02ec3b3877d04ea2dac164873101361ac4183840d0f1e058205dd4fb17f102a601380110132175ca3f803b0162013426981650bc6227c5b5946d05361d7c3968b7d0ece1f6c04dc72f0aa6134c4d780a903ce01c436884f91ff500462eb802728fe00ec058804d0aa6134c00b816b02ca1fe4028888f113e1cbc6d0827500da26a44d78cfd03ce1ac4206840b1e3e110c0088d1505361d7c5bd406d800a0b5a026cb730ff20ad201dc02728fe00ec0268c9f09a6026a026c0270076154c26985f9009a51fa01dc02728fe0a1c01d8383052a340c0438343009b356c083403b80da009ca3f804d0ff200ec1d0911d0746132c0a6830d0b1900ee013947f00da01343fc8099070e0a1c576803b1c1605341dc80ba8077009ca3f806d009a09dc05f8005295e223c04380270ff20a1c01d80c900e2065c3e480f90386003414d838507720d2448489b326dd032614a82c70e4d02fe0438027009a1fe4a3f8099070e0a1c05c80c9211e030c1dc87c90fba03e44d38bad069200ea026c005004e2e14036947f050e02fc88e83a3099647540a6858d167e021c2fe85fb009a37040e18532817f00145758b85070e01b4013947f050e119c58180bf01c2053405dc19b2452009ca3f8e0b053a4ccc67380bb0be903860028b85004e51fc143808717b21f2205fc197022e53cc1b5872680db009ca3f828700da132c26887230e3a0e141c1919d07720d941538387223a003413580bb0bea17f40cd80b906d202fc3e480c301921fe45758faf167d0326013937d013102fe013947f0d3a02fc002822d170a2e245818ca5217502ee0028027010e02fc5c28aeb01762c0a05fc7f90076026457680bb8fbe269c6518bad179501b6013947f00da17ec2fb8087053a1cac02f8d0280db0014013947f050e02ec29084c7010e) (ReplayFast.packedGroup 6 0xfe002801100021fec5a78097239a009424683db0056382c052878b16f62e140cf87671422315c01dc6d30da23a8411f83548057004404b91cd004a123408d8005002247340128791012e00043fd878b091a0f6c00c8b73007244847ae8e9d070e2e1436481f704321e1200cc01100021fec8e68025012e12341ed80190e3e00ac1be8385070e2c0c01d809b023500ee008809700021fec8e68025091a0f6c00c871f00560df4975838516061dec356953b058e01c40a9871d00da1e4c93a804c8057009438e872f00da004404b80270cf226a42068fd68033001403686ad002200043fd91cd004a1e2c5bd8b850ef609d404b848d07b6067c3c98767142200ac388871300323a7402180510faa0c3c0138aeb160626a44d789b3065238540f3823d047e017c2f2803f0e460e040a981bb02ba06cc93a8b4f03fe00ec0d480ad167e030c2db832d046100fe002801100021fec04b801900a22c0c1878aeb239a00943bd848d07b63a74021878b0d5a01b40158711170a19e4206803f084e011c28984ba80a3004404b91cd004a12341ed8e9d008601b40284043850e010a028c37d052a1c8c028401980da00ac0308019000a004400087fb239a00943c58b850ef6025c24683db00da01fc0e192eb0e460a540dd8273070e1ab4388879300fa447457580b9022e3f442f280a9000a01fc00891cd004a1dec3c586ad0e22123400087fb00c6011c2e280cd05d62cfc250857a80fb01fc139806d00f90066036802b000a09cc00891cd004a1dec3c586ad0e2211e403680010ff62dec5c28275012e12341ed819f0ece28443ee83291c2a26a44d789a103ce017c2f280190636447426b802f18a22d3a017ccfd047e08f401d81ff08aa114c15982dd12562524464852b0f4a0aac04f802f02aa108406580ac80bf004400087fb239a00943c58b7b02b62d3c229805e803300141c3801100021fec8e680250f162dec5c2877b15d63f4404b848d07b600643ee89af03ce26a468082730ece0ca411f86ad0e261c44036819f14221794047858b03da2d3a047c0c320c6033455a8b3f03aa0cb2030c00500da00ac139838700224734012877b0f161ab438880010ff62dec13a8097091a0f6c0cf87930f221d9c50887d5061e0a1c1b78371004e2bac1fd872b135226bc7ae8d0103ce0c840479275169e017c01d81c70bca418c030408f800a01b400891cd004a1dec13a80010ff61e2c5bd8097091a0f6c0cf87930ece070c2f2808f015316ac1a6408f818628445a78063007617140668577167d01b600891cd004a00043fd878b0ece110c6a081e7135e01b2015c011239a025c012848d07b600ac143808f1d3a010a047c3870056004404b8287239a00942468273011e046c1b9809b800a00448e6802500021fec3c58b7b0ece2e143ed858f065226a4568822d1a0207d40fb821101230c7c575408f80fe004404b91cd004a12341ed8e0b014a011c0ad81ec808f001400880010ff64734012878b16f62e143bd8275091a067c3b38a11008d01fe0028011012e0a1c00087fb239a00943c58b7b170a1dec13a848d033e1d9c50892eb053a02948bd8273008f2d3c3ed89af03ce00ee298858a8057004404b802b0e564fa401d805106e609cc0238005002200043fd8b85239a00943c58b7b0ece1dec04b802b0b1e2b443c9801704a61ab4778807d223a2744516827f050204dc998407d800a004400087fb239a00943c58b7b170a1d9c3ee89af03ce35044d38cdf135233f4194823d0b1e005c5088277063601f42058d11169e01342ed851080fb001426b801100021fec5c28a11081a10ac21284bb165a4d7426e404787f600448e68097004a12341ed879324ea017c0e3800503920fec02f801100021fec5a791cd004a1e2c5bd8b85012e12341ed819f0ece28442c787dd065226bc4d8823f03ce22c42c58d411a52042422a82dd10f6011c09785e500c3075455a405f800a004400087fb169e4734012878b16f62e143b38a110c7a1f6c7218329134e11540fe8dac80a3004400087fb239a009404b848d07b61e4c1bf81530376057493a80711606013600284d7002200043fd8b4f07f64734012877b04ea1e2c5bd848d033e1d9c5c28a11009a4c3422a84250816152425d8051065226a44d789a7136608fc0fe81f119fa26845d68cdf0b060d2444580cb04ae0d42026c005002200043fd91cd004a1e2c5c28767009900ee002802b002200043fd91cd004a1e2c5c28767012e0c3c33c803f0076013662b8d40807f001400880010ff62e1404b830f15d610343ea91cd004a12343c9857d02b649d42cb8115156a4e240c88b3e807700143568011239a00943c580010ff610349848793002e094c4e8877b16f64c344e68a2c8057001400880010ff64734012878b16f62e1404b848d07b6067c3c8876714221c8c7ae840900560df41c08e65061e054c0dd8b030b422bac5a78051065226bc4d9823d047e079c6a0858b261a07fc0d4888b018a2cfc0618bdb156900ae00284c90812009400b86ad002200043fd91cd0f162dec5c2877b0f261d9c04b8387223a3bc457592010fb60ca44d489af045a34040f3831f1a82441c002827f05021e2c5bd8a2d06b64c3409b815b0b41009601d8024804f004402840258022473441f80050022009439280970e4e0a6c8e683db001a)) (q (ReplayFast.packedGroup 6 0x189407a8e7d0c5e18b44098063003a0f843f189a7175a1ffc68e4077802e006401a80eb068207dc04085bf001e1d24410857b01761cbc206807d09e5006600c921d01da005c03b8579084e173203ec9270d7101de3ea807d01c901be11387d6808f1ffc5b5401d861e3b2414a806f0c3e3814055811302cd005e00b80198c4a41ec07a4017802e011c00b914f1fc620843a384a3001e16a43f189a9135e33f40f38019011e0394798801d04c607ac0f4802506062c8c5b083af16c500667f188210e5e003c00b914f081a0062023d14f007a487407688211fc605a403b804701360ffc67c809d24ea022c0ee80a10339005e7f1882109461d1c031804b243a03b4397800f002e03942bc8d45081a1f8c4d48cfd0d624782025c0eb0b7627f4025857a808f011c042417398162dd20b2c0eb02c905a6410921d205e03b404d4085813615d4025c403205d003e251804b108a0264007817113f9003e251804b108a026431281690b6e021400b83ab075a003c0b8c7ff0175005e00b8e69243a03b403ec341067a084403e41698946012c42280990c4a05a40a380ed243a0e947d587ff01760304097416f8a8a168c780820a828f211404c86250ffe02ec62a85790d0e406c088409d9cc233446a84077874a0c3c68f8077243a1d543a9809d03ba03b403e819d1d8208440728147056e15e467c8427008d05ae13189fc82d30b047f1801b8e9a020400d83a51f561d6c16d820a82cf1df49034165886216920a0c6470281050e2db8625013202c45ba87dd135233f40938dd51041049e05d8387024e030c2bd8431244e0582093cfd1013102c604c874d01622cbc2db843504f902c60588fe3070e1d3404c87dd136621dc4d38cdf135e35240728f310176050c24184870b021614292863d024e0fcc1fc82fb15a6084c2b283c0824f072409392d90d45050e04c87dd136621dc4d78ccb088611342248b7d259a2b4c17d8f5f034a050c23f8bef04ca08b40fb826702c3200c58d414381321f744d789a102861eb20aecad3144239244be415b839a122a0acc0bb02aa3fa4000810709d64ad20aac0bb0aea15e434384eb0221036604980d882a30f0c0c0414f851a25aa0a6c819103a0b1c088810717be0a7a08ad45d2242003404380f1022103260638115224203220a5c771097d051639280c100e10506224858681b703f4681819d010e036c06280008193032404380c701de044209ec0fd000104ee91581628267032c099413981fe041a070c1850909032606480e100e104de0658d1e8267021c08840459a22166c18c804481a7034c11a8dcc825f04449fe800082570c8401d411b8b7e33c208cc6c30d921c1c51040598f4e137c3d6405780b2015a08bc5450c9902062a58080822b01aca5e40138bae004a055c5d7015502862eb80a08227175c26a40018bf20002088c5f30001041e2fa800081ff046400040fd82ca000207dc16b000103d630d800081e3195c00040ef8ca60002073c6510001038630b80008197185400040c98c260002063c4d10001031626980008183132c0004087810e000205fc54d000102ee2a3800080af015c12b40b980420852007c5b7001d02061608080803f007c2b440b58a9e11d2011c0230a3501be0378dbe80e70a7403940b181ea0392056cd4f00d902a68db8010814b17dc0004005800a16b204dc0051859025e002849081230014534408f800a2e7203fc00528bd01f6002835c80db00145064063800a216a030c00506b1017e0028b0080a300145bf404d800a2caa023c0050ba5010e0028b4c807f001459e403b800a2ba201cc005156500de0028718805700145bc4027800a2dc2012c0050e3500666058b6080230014015801100021fec8e680250f16025c24683db00322dcc01c8b7b0ece2e14581803f004e0c3c670837d02ba0a54038842d0d92087c2c78ad0804f001401f801100021fec01591cd004a1e2c04b848d00322dcc01c8b850f222bac013840d1eba10bc21693e9097601c49c4815d156a1f840e889a918f615742b085fd01860672013c005007e010c00880010ff62e14581802b239a00943c5809700322dcc01c8b7b008e1b2400880010ff62bac8e680250f162dec3b3803b15a200dc013403b83ee00ea023c48d07b61e4c3b387dd135e079c3688443081649d439181bb070100ee002801100021fec5c287e1002200043fd8b4f239a00943c5848d00322dcc01c8b7b033e1d9c50889a9135e34040f383230da200ec98680cd12a62cfa021c0050056005c00880010ff64734012878b012e12341ed801916e600e45bd8b850ece1f5468884030d921b0c1068707008500fe002801100021fec581802b239a00943c5801916e600e45bd8b850ece0e1c01f84030d9207dc3f0858f13522b44680821f012100fe002801100021fec5818387239a00943c9802b002e1e2c129801916e62dec5c2877b0ece00fc57580471de2163c6518ad103ee1c1c5164047807e001400880010ff62bac1c391cd004a1e4c01580170f16094c5818b7b170a1dec24687671de2163c6518e1515a207dc221930d2662045493a4043a61a385201fc0050056004400087fb012e00948e6801916e61e2c5bd8b850ece447421684c91ff63852015c01100021fec8e68025012e12341ed82870056382c03f8b03007e34446a281170f91) (ReplayFast.packedGroup 6 0x26844e188770ffe028c01089ed163e05ec5d89101011f12c4245873500bb01743d64021814610746008d6122a64d7430787350042053a02ac08f191a0004a4e882d0ffe18f402a408f80022c7459887dd135e269c0f389c31a52527441687ff167218f4045c0cb010e314c00d40878f1e1e3400680fb014a030438e922a80df01bc042c06300ed01f604f852b09161eba037c001009601bc03e407790020022037c001100e01bc042807728b50216492808713b101de3ed89b310ee26a463d8cfd0296485c20e8921192a1ffc88080a30c1d01be3ed89a7175a1d9c03b8b4715f61ffc62980cb01020ea48ad806f155901de3ed89a918f633f40428077163e021c57840778ffe201c20e80ad0aba028c8a980771ac1021e324810b1b6502163ed89b310ee26a463d8cfd0ee21dbc0a582dd010e27b488080a30109021e16e80ad2202027c6b0407d80fa2bca042c09f01e60982040cbab028901f63ee89a700fa52743b38c530ffe039c00d407d975a1da459c876716621ffca4e80cb18a6006c07880ef22b60034553829b13c647ac5e8806f83ae036a00dc0cb00de0304062922700e2006c07e8d0280975154a09804a80ef4d74157848480df3064099404b8002012c035c7ff008f1d3406480cb008e045406092268097201c02540638ffe039c02ac0cb017e009408380c101fa489c90e404b96522cec5b7841d0fbe26cc43b89a918f633f48808c9516de2ca45049153020228941f484ae808f032c41040418c86068c6d94039a592378a012c0e7019602fc088401d9cf6061c11084ac8037021c09c40198ece34a200bc397013d0006000806900022dac83b80018c4a0004509914f007a2f44007c8030011000631280010b76005c00788510a761aac0eb8cfb1031003e007809902e2026400b80010b76189400d82ba801f005c00085bb001e189400c8aed170600740938143243a10347ab401d8c4a26fc06180e9243a0e1c7e8401b8aa2046c2ec922a8033000400b86250ffe02ec4df811b01d22eac09d40179952006c0008099057616ec312801902e2005a00dc0010b76003c312801b1fc60e1c00e8aed17063f4406185750b8e1034058401d8c4a00042dd801b02c61d347f1800f002e489c05d80e51e6210dc50c876704fa2bb456a86410051006e0008121001e15643ee89a713662eb443b801b15da2c1400e83c116360d241c48d6b1fa205f453688a101b100762dd8625024648745d583871fa2030c2ba857b1d0a039200dc00102c600662dd8625024601042a8921d1756489c3ff80c102aa448406f40178ae2094421b86bb24550006312801b0b6e0004428853b20fa1aac0c990528003006c007800100be026400b80630085005e01d80390b6e18948ad89011a021ffc05d8c550186006423183208003006c2db800f0c4a000479a8017018600643ff804b15d9000600d85b7001e18943ef89a7175a00045768b83003a00642ba857b081a050a000c7df134e1ffc00040199fd200640cb83a718ca015200cd21d1a0601ac02a4001975a006c2db8625001e02ec2b88c55084e3fa40008107018e03c4006802500320a1ca89401b9952003c02380910132006c031c7ff002d006e007805f0072013431280431806040c4808905120e240c3ff8d011a92226c48d814100363f8c00c82ba8037003c01d8051009a01b4013801b070e0fcc190806f0252106c2c9401b801e00ec312921d132e006c0a3849d01860e2409540478c4a011c03185451e6a168c2b880771fc61d3489f8437032e01c415c872b1be6044a03bc5450ae2003c03b8197065e10ec9f18e3c80ef15142b88821205e0ffc08b4063808e003c31287df1352269c4d88d01175a337c458897900c63f8c1c387ff15da2adc5978b0516a20a448318103006a0d2c832815100160cd2031c00f0fbe26c44588979134e337c5d689a919fa011c03187ff15da2dd455b8b83160a2d4400e829125e219f401a81030786489c16e8d7509ae083a031c00f008e189490e882102ee1cbc3ff87df134e337c5d689af134226a467e8aed16ea2adc5978b83160a2d4414892f11c3219f401a83c3079a14dc2949088809743fc58d4047801e189400b87df134e2eb4023804b1fc5011e00780170fbe269c5d68047009700640124047801e005c3ef89a7175a189440e921d003600960b1801c803702ec09e80fd20364ad4083401981761894913815917be3ef480b8000802f02ec3128f3501ce3fa4083400f802e3eac316801b00320594007806900961662007c0171f56003c2518063008e1d4c31680bb0182044400081bf0efa1c92007c0171f5618b400780190b520594075801b07560e941c385bb02d6012c105857b1b0a406c012872b1e0a272c0b1949e80df0fc41f981cb02b500d63f189a719be1ffc5978b51089218fc2c04019803200d4034d07b007900d630680198032011c00c84a300c6005c7d583a50c5a0e1c00780bb0182044400081bf02a6059c144942c8033005c00c8fab0c5a0e94007816f0fc6269c5d687ff003b2adc00e8b0480333eac31683a5017603040978018803b2c6c6c48b50803302ec316857902aa13e492a4017802e006401a806f003203ac0408017006a00748a7834103ee16fc00788210af61cbc206807d16c1007600c8017006a01a4075808106821d04251800f00ee))) (q (q (ReplayFast.packedGroup 6 0x245a48a051f7e44049788e310146014c134841708b100b600080151671006e000880714122cec5b7800d15ce1f7c4d487ff00e900363ff83a5019604dc006921d0e3e03f46fe400d874a0c3c0658137243a1d5407e801b2a263b3c077800c804b11942d580310cd61bec32e803302da1a2408e8287016e0b9c11c83848043250c03e4019861e0e9401040078032001c02a80988033006400380850131008668f8e7b052a025200ec30f074a351409a8d11053a11ba00cc001000e00fc0268043004e025c028809900da201c00c802b0ed21ffc694916d130a1cd43998c7b0aba03842b04019800e026403b80158ffe0026065808b00de03c40778c53010200341d480fd0536544c39680c5050d001e000800916821f744d48d01000e006400a801d004200941e083870e9a2d041d2922715da4e2455b802d1d323df2016c5af26ca10b4392945d295244842e780330a3e167a012c3b9078200045a080210e9a278c1d2803315da4e2455b85af09261f54688802d0072382c0068061009e158a00ec019000e1d340048b83165e1f744d78ccb134226a4680840d1efa1b0c0fb801d006e341c10f8e7b15da368c7f1401d83ee103436186ef15a60bec49f825f04ca2adc11684810b5e02d40ae8e692492378a00ac019000e00040048b4117062cbc00e8021006a2c6c401874d0002032c05f802501ce00540839365031a0efa01ac00116821f744d9887700420e1c4d38bad142a011c9ae83a505fe2bb49c483f107e60be41468b05118629b41a440219ee23f8a00ec0070e9a00245c18b2f081a3df436181f7003a00dc10f8d0715da39ec91c401d881a3df40fb8001168210643a686ad0fba26cc43b89af199626844d48c7b142a201c00e8e2116362b4c17d8f5f04ca05fc1c5848109321eba00cc007000200245a08b83165e1f744d98877134e337c4d78d49135231ec50a8b51006a2df46af8e17089a06bc81380190042201464a935d0906121c05381250bfa149c7f1848b070e010445e815e8083229c16e83c30219008600c800100122d045a88b2f17061f744d38cdf000e00d45be89af03ce285420783c1160a14e4023401980122d440008b83165e1f744d78007006a2df43a681e700424d9400c8724804300245a8800116822e0c59787dd135231ec4d78d49000e00d45be844d204e269c66f8e171abe06bc3a689b310ee340450a8f7d0d8607dc01b821f1a0e2bb473d80671ad23f8c58d8387008e00841f8403580820f045a8800116822cbc3ee89a719be0104059874d136621dc4d789a11352340463d8a15008e0bfc0328c9526ba17f47f18d1f070e2bb46b6803509160fe40e788bd117e0b7416c80b9063d01965a88b2f0fba269c66f80b30d9a1d344d78ccb134210347be8e2103ee2b4c01a82fb04be099416a84810a6e1eb2020c00116821f744d98877008245a458d86ef15a63d7c7fe838702622bb2020cb5100022d0459787dd136621dc4d78ccb134226a463d8a15008e0bfc00e8c9526ba17f47f18387190a0fc401a8041091500763a68001168210347be8e2103ee2b4c17d8f5f04ca0e1c2408fe3003a057200ac0cb004a0304a6740078012001c58d800116ea2d045c18b2f100e0052010c0350915005640187dd135231ec67e8020800f0004004806516ea2d045c18b2f0fba26a463d807101361b340398007010e3e040008b411b7217f49ae84970afa1f744d38bad135233f450a8b05002a0f0c1e28aed09ca4e2406688a711a2043c8a9834b03c6081c121400780e601c4000806516ea2d0459787dd134e337c4d789a1135231ec50a8b511b724d7405985fd000e2c141e18035012101ce000806516ea2cbc049807281372dd45c18b2f0fba26bc0f38b7d02e61b4436987350e66454c22381f703c6125c061801f125e2bb2049c00116821f744d48c7b010e3e040008b411b7217f49ae84970afa1f744d38bad135233f450a8b0501260054576834909ca4e24453810f22a60c7410e4015874a0c3c68f80150269021e073808a80e701c41af800100ca2dd45a08b2f0fba26bc0f389a918f628544038b51100a36e49ae8d290bfa2df40038b050fba26a463d8f81136621dc4d38cdf135e268401a8225091612c41f88735073e0c748a9400780de001a038c00100ca2dd45a08b2f0fba26bc6a48a152a1601c40b987350e664d741308151160901c6597800100ca00045a08b750fba26bc6a4950b134e2eb44d48c7b19fa2c14039807116fa3b142b34071960a1d9c0008b41142a1b34629813500e22bb47c0806709ca3b0c4ca877680e72dd45a087dd135e35245a8935d00e62df40b9844d0f3a466a039c7dd135e3524a858767134e337c5d686cd000e012e11285b2800f314c50a88070116001c04080f101de2bb41d480fd2a820032004c009078201ac004804b078e01cc3ed89a919fa31ec04340719cf6039c05f8025020e030407e8070810f0f1c4038afb15e21ffc010406f8f1e1e34037808681230b7404f84b080e70004579406f81e20032004c00900ab01ac03b400980de00243ee89af134e079c4e18801105a2c443ff863d0196022c0398b8a8013012c037805501221f6c4d389c3100220b43ff80090c7a032c039c0bf004a041c06080c500e603f407f9227050e2eac2378a188123201c3ed89a9135e269c4d98cfd18f6) (ReplayFast.packedGroup 6 0x240058003000e0f04002801300ee2c145be8fdb15a5004e0098009000e000c005874d0b5600043838df5003a3ecc42b86c3070e38f440b875b03ee10a44a28193002a01fc651921a802b01240a44013800e000c0058009000a038c38387dd134e2eb403b8d1c800b1d342d58fe50dda1194057878d1f6605b400284330226429a004c00b0006001c3a680090032005434680d10036011c3a685ab00263f8c74e8e7b0c56344406e4013a44e0ea421982470026382a00ec8210aaa1b1200dc74d0e0e3a4409f400b8016003604c8077001a0262005c003000e002c00d87df1352269c6808bad003a1bb43838d1c803b2c6c0718fb304062bb200dc0770017000c3a686ad000e11e40008807008e0064004800d16fa2d045c18b51160a2bb43ed89a9135e269c63d8d0113422eb466f8f970532092c61d82dd1286263c00a87670962002c3a1852b055500563a68c530e4e39ec08c843f1fc5003603580028013000c3a68019000e1bb43de8fb3086610a4913813f050e288404a40038006003404c4005817e039c2cb4003800a002458d800700061f744d38bad135e079c2d58b051b0e369c07c822d002a006c5be86d10886167c40180e680372fdc00e878f00650056003800300021f744d38bad000a002458d8b051b4e08b46c383c116ea2d0450a89b310ee26bc4d089a91166340467e801b08f21d9c761801d16fa08f43b58803019602fc073810702a6453415186b10d66005413d821d020a0e34041401585fa005446583912311007623286e6801301dc002c00916ea00745be800300022d0450a80070fba269c5d689af03ce26844d48d0119fa006c2d58479160a14c401080050da236d4116805708862b4c0118aed1f2e007c00a819f078a0d2407c811f0b3e1f4c2ce401f8fba26bc0f386d108863a844d38bad134226a468085011c1211443d68733003e0c8c19081f707ce099c1a48d111bc9008e0008b4118f633f418783a5011224bc19d80c3069e22ac66c9513030e0f94319921c804300245ba8007000600043ee89af03ce006c00e8b7d160a14c45a08a15136621dc4d38bad134226a46808cfd08f21d9c3b58021002a0f1413d821d194e0d241fb82a9047a04143cf80230d6100860008b410b5605dc7cb8bab15da286468f83a50152344473d86810b360a540228e611bf900760048b7500022d0400380030fba26bc66589a11352340463d801b08ca00740128aed15a6081c867822d0dce1d9c0968da50a82034c55b401b9706003603b800980c6000e0048003013200045ba8b8316a22d043ed89b310ee269c66f8bad135231ec403800d067e281c39a8733002f2c6c50a83c1160a44046c4810904c209a445f88a3100629b42428d6b01ae157a006c00316ea0024006809900022e0c5a88b410fb626cc43b89a7175a26bc4d089a918f6001c23c8099142a0f0458291010532023c39984b0801b02640008b8316a22d043ed89b310ee269c66f8bad135231ec67e8eb70019005616e801b00b60082006c099142a0f04582910105323b0c07b801a8013000c5828001000e000c5c18b75001a02645a88b410fb6269c66f8bad135e079c4d089a91a0231ec67e8a1508f200245be80050da251942988ea11882144402b80a3053213a426c82bd005d00261af809900022e0c5a087db134e337c4d789a1135224346808c7b19fa28540038479001208947c08015011e18fc19f8a071c621cbc04f81090a0e113c00c88b506022bb40ab820113fe27842ee4015801200045a081770c062eac2af801901aa2bb2006c09916a22d043ed89b310ee269c66f89af134226a423c8eb7160a337c5d68d0118f633f404c8a15001a2df43b680a305320b740108177057a44045d58aed0772347c18780bc801b1b340258008800701dc0018043002e003401389c9002a01b402189870056519448194e30059009e01d8001007e009c02880070ffe002401580290c8e1154721402980da1ffc004802b08f2201c0148901130a5194016c48f00bd00a65d887ff19fa31ec68092f11f2e006c17a8029133e261ca32802d083e1ccc358402d890a2fcc11d402980b2017200dc2fd05ba098404f8d7a802f000c0288769002a00aa001c807003600b400b800d000628045a38ae30fbe26a44d789a718f634044d081e713861ffc5d8800916da0af4a7184b1001612641ca82af1945002e27189ea8007003400b802d0036001c23c87dd135226bc4d389b319fa34044d081e713862eb443b803113ea2b743ff8f9700122d243688329000601ec70485090a02027c014882d12fa1eb446883e72a0d000e19481e70da221dc0058079079620b40d581af034e0d240d483f708ee0bec04f88d1125a0904001845680170ca40058775059e192c4b7809e8017002c1e780288063337c4e18d0118f633f43ff8bb10146002400080ad000e11e4403803115ca538c04784a7220100c69788f9704d2023c24288a90c8e281c6ae8bf30052043200bc02d0036001c23c800113e22cdc598800d15b61f744d489af134e26cc67e89a103ce270c5d6887725e21ffc5d8800916720ca4a719465091e002c1e482f50f5a0164067400b8fba26a46808cfd05ba023432f8871002e002a016c01b000e1da4006802d006200545b640318ede1da423c88070fba26a44d98cfd18f621dc3ff88271052)) (q (ReplayFast.packedGroup 2 0xc0008005000e439c0b04007800600043ff800590a2032c05f80e70299000600188510e8e492c00090e7188a206471e8e7b01960ae41618df30e562be408940018006492c00088070fbe26a44d389b319fa31ec6808bad10ee00141e0807716822dd45a88b0515da23fc1a480a3002d00168738003801a) (ReplayFast.packedGroup 0 0x440018001007a155c007400380d20006a9180030002026487380768003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u61 (R u57 Z3118 57) 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3925,Z854,Z854⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨(R u71 Z302 71),Z3372,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,Z1812,Z2464⟩,⟨⟨Z481,Z3574,Z481,Z481⟩,⟨Z1193,(R Z4074 u91 91),Z1193,Z1193⟩,(R u7 Z1965 7),Z2686⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3944,Z889,Z889⟩,Z1715,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3413,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,(R Z4017 u91 91),Z1057,Z1057⟩,Z1837,Z2482⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4104,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,(R u71 Z2004 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,(R Z2222 u123 123),Z2869⟩⟩,⟨⟨⟨Z161,Z3291,Z161,Z161⟩,⟨Z919,Z3962,Z919,Z919⟩,Z1745,Z2394⟩,⟨⟨Z417,Z3471,Z417,Z417⟩,⟨(R u70 Z1099 70),Z4037,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1878 u5 5) u53 53),Z2586⟩,⟨⟨Z568,Z3675,Z568,Z568⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2061,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),Z2265,Z2899⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3980,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1777,Z2418⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1146 71),(R Z4055 u48 48),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,⟨(R u61 Z1432 61),(R Z4140 u48 48),(R u61 Z1432 61),(R u61 Z1432 61)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2796⟩,⟨⟨Z792,Z3907,Z792,Z792⟩,(R (R Z1583 u91 91) u96 96),Z2304,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u61 Z3166 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3931,Z863,Z863⟩,(R u65 Z1684 65),Z2348⟩,⟨⟨(R u71 Z310 71),Z3378,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4002,Z1004,Z1004⟩,(R (R Z1824 u44 44) u52 52),Z2468⟩,⟨⟨Z490,Z3579,Z490,Z490⟩,⟨(R Z1213 u96 96),Z4079,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1976 7),Z2690⟩,⟨⟨(R u70 Z661 70),Z3789,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1482 32),Z4167,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2197,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 Z3226 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3948,Z896,Z896⟩,Z1722,Z2369⟩,⟨⟨(R u1 Z373 1),Z3425,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1841,Z2486⟩,⟨⟨Z538,Z3633,Z538,Z538⟩,⟨Z1296,Z4109,Z1296,Z1296⟩,Z2023,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2253,(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z187,Z3296,Z187,Z187⟩,⟨Z931,Z3966,Z931,Z931⟩,Z1751,Z2401⟩,⟨⟨Z427,Z3488,Z427,Z427⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,(R u117 Z1884 117),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),Z4126,(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R (R Z1345 u25 25) u28 28) u59 59)⟩,(R u121 Z2098 121),(R u117 Z2782 117)⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,(R u32 Z1543 32),Z2269,Z2906⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z3984,Z982,Z982⟩,Z1784,Z2422⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨Z619,Z3745,Z619,Z619⟩,⟨Z1455,(R Z4145 u48 48),Z1455,Z1455⟩,Z2152,Z2811⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1590 32),Z2311,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3184 u58 58) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3935,Z873,Z873⟩,Z1696,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3385,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4008,Z1035,Z1035⟩,Z1828,Z2472⟩,⟨⟨Z501,Z3602,Z501,Z501⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1991 71),Z2694⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2207,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3952,Z902,Z902⟩,Z1730,Z2376⟩,⟨⟨(R u65 Z399 65),Z3437,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4028,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1846,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3652,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1301,Z4113,Z1301,Z1301⟩,Z2043,Z2764⟩,⟨⟨(R u7 Z706 7),Z3863,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u96 96),Z2257,Z2886⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3304,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u91 91),Z3972,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1758,Z2409⟩,⟨⟨Z434,Z3498,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4046,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u117 Z1892 117),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,⟨Z1416,Z4131,Z1416,Z1416⟩,(R u121 Z2106 121),(R u117 Z2786 117)⟩,⟨⟨Z766,Z3898,Z766,Z766⟩,Z1547,Z2273,Z2910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3333,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z991,Z3988,Z991,Z991⟩,Z1795,Z2429⟩,⟨⟨Z469,Z3546,Z469,Z469⟩,⟨Z1163,(R Z4065 u91 91),Z1163,Z1163⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1460,Z4150,Z1460,Z1460⟩,(R Z2164 u122 122),Z2815⟩,⟨⟨(R u65 Z832 65),Z3917,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2320,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3205 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3940,Z880,Z880⟩,Z1704,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3401,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1043 117),Z4012,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1833,Z2477⟩,⟨⟨(R Z521 u91 91),Z3615,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1263 u91 91),Z4088,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1999 71),Z2698⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1494 32),Z2218,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z3958,Z909,Z909⟩,Z1741,Z2380⟩,⟨⟨(R u65 Z408 65),Z3445,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z562,Z3658,Z562,Z562⟩,⟨Z1312,Z4117,Z1312,Z1312⟩,Z2051,Z2768⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2261,Z2891⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3314 u96 96),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z3976,Z954,Z954⟩,Z1769,Z2413⟩,⟨⟨Z443,Z3506,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨(R Z602 u5 5),Z3718,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4136,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,Z2117,Z2791⟩,⟨⟨(R Z786 u96 96),Z3903,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1575,(R u61 Z2279 61),Z3052⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3994,Z995,Z995⟩,Z1799,Z2433⟩,⟨⟨Z474,Z3568,Z474,Z474⟩,⟨(R u32 Z1178 32),(R (R Z4069 u48 48) u91 91),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R u6 Z635 6),Z3776,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1468,Z4155,Z1468,Z1468⟩,(R Z2168 u122 122),(R u117 Z2833 117)⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2327 u125 125),(R u61 (R u57 Z3106 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u61 (R u57 Z3124 57) 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3926,Z856,Z856⟩,(R u65 Z1675 65),Z2336⟩,⟨⟨(R u71 Z303 71),Z3373,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,(R Z3999 u48 48),Z1001,Z1001⟩,(R (R Z1820 u44 44) u52 52),Z2465⟩,⟨⟨Z484,Z3575,Z484,Z484⟩,⟨Z1196,(R Z4075 u91 91),Z1196,Z1196⟩,(R u7 Z1967 7),Z2687⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1479 u125 125),Z4164,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3945,Z892,Z892⟩,Z1716,Z2366⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3415,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1838,Z2483⟩,⟨⟨Z528,Z3621,Z528,Z528⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z4105 u48 48),(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,Z2005,(R u117 Z2742 117)⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2250,Z2875⟩⟩,⟨⟨⟨Z162,Z3292,Z162,Z162⟩,⟨Z921,(R Z3963 u48 48),Z921,Z921⟩,Z1746,Z2395⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z570,Z3689,Z570,Z570⟩,⟨(R Z1321 u122 122),Z4123,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2063,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1539 32),Z2266,Z2900⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3981,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1778,Z2419⟩,⟨⟨Z454,Z3514,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,⟨(R u61 Z1443 61),(R Z4141 u48 48),(R u61 Z1443 61),(R u61 Z1443 61)⟩,(R (R Z2143 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z795 1),Z3908,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1584 u96 96),Z2306,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u61 Z3167 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3932,Z866,Z866⟩,(R Z1687 u113 113),(R Z2351 u48 48)⟩,⟨⟨(R u71 Z311 71),Z3380,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4003,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1825 u44 44) u52 52),Z2469⟩,⟨⟨Z493,Z3589,Z493,Z493⟩,⟨(R Z1214 u96 96),Z4080,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u7 Z1977 7),Z2691⟩,⟨⟨(R u70 Z664 70),Z3791,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),Z2198,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 Z3227 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,(R Z3949 u91 91),Z897,Z897⟩,Z1724,Z2371⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),(R Z4024 u48 48),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1842,Z2487⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3641,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1297,Z4110,Z1297,Z1297⟩,(R Z2033 u48 48),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2254,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z188,Z3298,Z188,Z188⟩,⟨Z937,Z3967,Z937,Z937⟩,Z1752,(R Z2404 u48 48)⟩,⟨⟨Z428,Z3489,Z428,Z428⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,(R u117 Z1886 117),(R Z2593 u122 122)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,⟨(R (R (R Z1346 u25 25) u28 28) u59 59),Z4128,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R (R Z1346 u25 25) u28 28) u59 59)⟩,(R u121 Z2100 121),(R u117 Z2783 117)⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1544 32),Z2270,Z2907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3325,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,(R Z3985 u91 91),Z985,Z985⟩,Z1786,Z2424⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨Z622,Z3746,Z622,Z622⟩,⟨Z1456,(R Z4146 u48 48),Z1456,Z1456⟩,Z2154,Z2812⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),Z2313,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3936,Z875,Z875⟩,Z1698,Z2357⟩,⟨⟨Z315,Z3386,Z315,Z315⟩,⟨(R u117 Z1037 117),Z4009,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1829,Z2473⟩,⟨⟨Z504,Z3611,Z504,Z504⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1993 71),Z2695⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2211,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3955,Z903,Z903⟩,Z1731,Z2377⟩,⟨⟨(R u65 Z402 65),Z3439,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1079,Z4029,Z1079,Z1079⟩,Z1847,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z556,Z3653,Z556,Z556⟩,⟨Z1306,Z4114,Z1306,Z1306⟩,Z2045,Z2765⟩,⟨⟨(R u71 Z714 71),Z3864,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),Z2258,Z2887⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3307,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u91 91),Z3973,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1760,Z2410⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4047,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u117 Z1895 117),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,⟨Z1417,(R Z4132 u48 48),Z1417,Z1417⟩,(R u121 Z2107 121),(R u117 Z2787 117)⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,Z1552,Z2274,Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3991,Z992,Z992⟩,Z1796,Z2430⟩,⟨⟨Z471,Z3563,Z471,Z471⟩,⟨(R u32 Z1168 32),(R Z4066 u91 91),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,Z2165,Z2823⟩,⟨⟨(R u65 Z835 65),Z3918,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2323 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3206 u122 122) u125 125),Z35,Z35⟩,⟨Z882,Z3941,Z882,Z882⟩,Z1705,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3403,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1045 117),Z4013,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1834,Z2478⟩,⟨⟨(R Z524 u91 91),Z3616,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1269,Z4089,Z1269,Z1269⟩,(R u71 Z2000 71),Z2699⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1496 32),(R Z2219 u123 123),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3959,Z911,Z911⟩,Z1742,Z2381⟩,⟨⟨(R u65 Z409 65),Z3446,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),(R Z4033 u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,Z2579⟩,⟨⟨Z563,Z3660,Z563,Z563⟩,⟨(R Z1317 u122 122),Z4119,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2054,Z2770⟩,⟨⟨(R u71 Z723 71),Z3872,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1535 32),Z2262,Z2892⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3315 u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z3977,Z957,Z957⟩,Z1773,Z2414⟩,⟨⟨Z448,Z3508,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨(R Z604 u5 5),Z3719,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4137,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2135,Z2792⟩,⟨⟨(R Z789 u96 96),Z3904,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1576,(R u61 Z2292 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3351,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z997,Z3995,Z997,Z997⟩,Z1800,Z2434⟩,⟨⟨Z477,Z3569,Z477,Z477⟩,⟨(R u32 Z1181 32),(R Z4070 u91 91),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨(R u6 Z641 6),Z3778,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1471,Z4156,Z1471,Z1471⟩,(R Z2169 u122 122),(R u117 Z2834 117)⟩,⟨⟨Z849,Z3922,Z849,Z849⟩,Z1640,(R Z2328 u125 125),(R u61 (R u57 Z3111 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u61 (R Z3129 u53 53) 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3927,Z858,Z858⟩,(R u65 Z1679 65),Z2337⟩,⟨⟨(R u71 Z308 71),Z3375,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,(R Z4000 u48 48),Z1002,Z1002⟩,(R Z1821 u44 44),Z2466⟩,⟨⟨Z486,Z3577,Z486,Z486⟩,⟨Z1202,(R Z4076 u91 91),Z1202,Z1202⟩,(R u7 Z1968 7),Z2688⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1480 u125 125),Z4165,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3946,Z894,Z894⟩,Z1720,Z2367⟩,⟨⟨Z368,Z3417,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4020,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,Z2484⟩,⟨⟨Z529,Z3623,Z529,Z529⟩,⟨(R (R Z1294 u25 25) u58 58),Z4106,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2011,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,Z2251,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,Z3293,Z163,Z163⟩,⟨Z925,(R Z3964 u48 48),Z925,Z925⟩,Z1748,Z2396⟩,⟨⟨Z424,Z3473,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u117 Z1881 117),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z571,Z3690,Z571,Z571⟩,⟨Z1339,(R Z4124 u48 48),Z1339,Z1339⟩,(R u121 Z2093 121),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1540 32),Z2267,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3982,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1780,Z2420⟩,⟨⟨Z457,Z3515,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,⟨(R u61 Z1444 61),(R Z4143 u48 48),(R u61 Z1444 61),(R u61 Z1444 61)⟩,Z2148,Z2805⟩,⟨⟨(R u1 Z798 1),(R Z3909 u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1585 u91 91) u96 96),Z2307,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z3168 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3933,Z868,Z868⟩,Z1693,(R Z2352 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3382,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1826,Z2470⟩,⟨⟨Z495,Z3591,Z495,Z495⟩,⟨(R Z1215 u96 96),Z4081,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1978 7),Z2692⟩,⟨⟨(R u70 Z667 70),Z3792,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),Z2201,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z88,(R (R Z3236 u59 59) u64 64),Z88,Z88⟩,⟨Z898,(R Z3950 u91 91),Z898,Z898⟩,Z1725,Z2372⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3432,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1843,Z2541⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3642,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1298,Z4111,Z1298,Z1298⟩,(R Z2035 u48 48),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2255,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z189,Z3301,Z189,Z189⟩,⟨(R Z945 u91 91),Z3968,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1754,(R Z2406 u48 48)⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4044,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1889,Z2594⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,⟨(R (R Z1347 u28 28) u59 59),Z4129,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u121 Z2102 121),(R u117 Z2784 117)⟩,⟨⟨(R u32 Z751 32),Z3896,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1545,Z2271,Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,(R Z3986 u91 91),Z986,Z986⟩,Z1789,Z2425⟩,⟨⟨Z466,Z3528,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨Z625,Z3749,Z625,Z625⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,Z2158,Z2813⟩,⟨⟨(R u65 Z826 65),Z3915,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1601 32),Z2315,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3937,Z876,Z876⟩,Z1699,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1039 117),Z4010,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1830,Z2474⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R u121 Z1260 121),Z4086,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1994 71),Z2696⟩,⟨⟨(R u70 Z674 70),Z3818,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1492 32),Z2214,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3956,Z905,Z905⟩,Z1733,Z2378⟩,⟨⟨(R u65 Z403 65),Z3441,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z559,Z3654,Z559,Z559⟩,⟨Z1307,(R Z4115 u48 48),Z1307,Z1307⟩,Z2048,Z2766⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),Z2259,Z2889⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3312 u96 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3974,Z951,Z951⟩,Z1763,Z2411⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨(R u7 Z1127 7),(R Z4048 u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z587,Z3715,Z587,Z587⟩,⟨Z1421,Z4133,Z1421,Z1421⟩,(R u121 Z2109 121),(R u117 Z2788 117)⟩,⟨⟨Z772,Z3901,Z772,Z772⟩,Z1553,Z2275,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3337,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z993,Z3992,Z993,Z993⟩,Z1797,Z2431⟩,⟨⟨Z472,Z3564,Z472,Z472⟩,⟨(R u32 Z1172 32),(R Z4067 u91 91),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨(R Z632 u69 69),Z3763,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1465,Z4152,Z1465,Z1465⟩,(R Z2166 u122 122),Z2824⟩,⟨⟨(R Z840 u113 113),Z3919,(R Z840 u113 113),(R Z840 u113 113)⟩,(R (R u32 Z1611 32) u64 64),(R Z2325 u125 125),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3942,Z884,Z884⟩,Z1707,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3410,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1048 117),Z4014,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1835,Z2480⟩,⟨⟨(R Z525 u91 91),Z3617,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1286,Z4102,Z1286,Z1286⟩,(R u71 Z2002 71),(R u117 Z2729 117)⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,(R u32 Z1497 32),(R Z2220 u123 123),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3262 u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3960,Z913,Z913⟩,Z1743,Z2382⟩,⟨⟨(R u65 Z411 65),Z3469,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2580⟩,⟨⟨Z564,Z3661,Z564,Z564⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2059,Z2771⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),Z2263,Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3316 u96 96),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u28 28),Z3978,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1774,Z2415⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨(R (R Z1426 u91 91) u96 96),Z4138,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2793⟩,⟨⟨(R Z790 u96 96),Z3905,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1581 u91 91) u96 96),(R Z2298 u41 41),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3352,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3996,Z998,Z998⟩,Z1803,Z2462⟩,⟨⟨Z478,Z3570,Z478,Z478⟩,⟨Z1186,(R Z4071 u91 91),Z1186,Z1186⟩,Z1952,Z2684⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1476 u125 125),Z4157,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2170,(R u117 Z2835 117)⟩,⟨⟨Z850,(R Z3923 u48 48),Z850,Z850⟩,(R (R Z1661 u41 41) u49 49),Z2329,(R u61 (R u57 Z3112 57) 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3928,Z860,Z860⟩,(R u65 Z1681 65),Z2346⟩,⟨⟨(R u71 Z309 71),Z3376,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4001,Z1003,Z1003⟩,(R (R Z1823 u44 44) u52 52),Z2467⟩,⟨⟨Z487,Z3578,Z487,Z487⟩,⟨(R Z1210 u96 96),Z4078,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1971 7),Z2689⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,(R (R Z2195 u44 44) u59 59),Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 Z3225 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3947,Z895,Z895⟩,Z1721,Z2368⟩,⟨⟨(R u1 Z370 1),Z3422,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1840,Z2485⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,⟨(R (R Z1295 u28 28) u58 58),Z4107,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2017,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2252,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z164,Z3295,Z164,Z164⟩,⟨Z928,Z3965,Z928,Z928⟩,Z1749,Z2399⟩,⟨⟨Z425,Z3477,Z425,Z425⟩,⟨(R u70 Z1103 70),(R Z4040 u48 48),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3692,Z574,Z574⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),Z4125,(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R (R Z1344 u25 25) u28 28) u59 59)⟩,(R u121 Z2096 121),(R u117 Z2781 117)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,(R u32 Z1541 32),Z2268,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z3983,Z980,Z980⟩,Z1783,Z2421⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1926,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,Z3743,Z618,Z618⟩,⟨(R Z1449 u25 25),(R Z4144 u48 48),(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2150,Z2806⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z3910 u91 91),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u32 Z1589 32),Z2309,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3934,Z872,Z872⟩,Z1695,(R Z2353 u48 48)⟩,⟨⟨(R u71 Z313 71),Z3384,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4007,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1827,Z2471⟩,⟨⟨Z496,Z3593,Z496,Z496⟩,⟨(R u121 Z1249 121),(R Z4082 u48 48),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1988 71),Z2693⟩,⟨⟨(R u70 Z668 70),Z3810,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1485 32),Z2203,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3951,Z900,Z900⟩,Z1727,Z2374⟩,⟨⟨(R u65 Z396 65),Z3434,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1844,Z2560⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3645,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1300,Z4112,Z1300,Z1300⟩,Z2042,Z2753⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),Z2256,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z190,Z3302,Z190,Z190⟩,⟨(R Z948 u91 91),Z3971,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1757,(R Z2407 u48 48)⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4045,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u117 Z1890 117),Z2613⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,⟨Z1415,Z4130,Z1415,Z1415⟩,(R u121 Z2104 121),(R u117 Z2785 117)⟩,⟨⟨(R Z761 u48 48),Z3897,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1546,Z2272,Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3987,Z988,Z988⟩,Z1794,Z2427⟩,⟨⟨Z468,Z3545,Z468,Z468⟩,⟨Z1158,(R Z4063 u91 91),Z1158,Z1158⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨(R Z627 u69 69),Z3750,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1459,Z4149,Z1459,Z1459⟩,Z2161,Z2814⟩,⟨⟨(R u65 Z830 65),Z3916,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R Z1608 u28 28) 32),Z2317,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3938,Z878,Z878⟩,Z1701,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z4011,Z1041,Z1041⟩,Z1831,Z2475⟩,⟨⟨Z513,Z3614,Z513,Z513⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1997 71),Z2697⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1493 32),(R Z2217 u123 123),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3957,Z907,Z907⟩,Z1736,Z2379⟩,⟨⟨(R u65 Z405 65),Z3443,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z561,Z3656,Z561,Z561⟩,⟨Z1309,Z4116,Z1309,Z1309⟩,Z2049,Z2767⟩,⟨⟨(R u71 Z720 71),Z3867,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),Z2260,Z2890⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3313 u96 96),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3975,Z952,Z952⟩,Z1768,Z2412⟩,⟨⟨Z442,Z3505,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3716,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4134,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,Z2112,Z2790⟩,⟨⟨Z778,Z3902,Z778,Z778⟩,Z1560,Z2276,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3339,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z994,Z3993,Z994,Z994⟩,Z1798,Z2432⟩,⟨⟨Z473,Z3566,Z473,Z473⟩,⟨(R u32 Z1174 32),(R Z4068 u91 91),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,⟨Z1466,Z4154,Z1466,Z1466⟩,(R Z2167 u122 122),(R Z2832 u53 53)⟩,⟨⟨Z845,Z3920,Z845,Z845⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2326 u125 125),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3208 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3943,Z886,Z886⟩,Z1710,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3412,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4015,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1836,Z2481⟩,⟨⟨(R Z526 u91 91),Z3619,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4103,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,(R u71 Z2003 71),(R u117 Z2730 117)⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,Z1506,(R Z2221 u123 123),Z2863⟩⟩,⟨⟨⟨Z141,(R (R Z3263 u123 123) u125 125),Z141,Z141⟩,⟨Z916,Z3961,Z916,Z916⟩,Z1744,Z2393⟩,⟨⟨(R u65 Z412 65),Z3470,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4036,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1876 u5 5) u53 53),Z2583⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2060,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),Z2264,Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3979,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1775,Z2416⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨Z1428,Z4139,Z1428,Z1428⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2794⟩,⟨⟨(R Z791 u96 96),Z3906,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1582 u91 91) u96 96),Z2303,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3353,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3997,Z999,Z999⟩,Z1806,Z2463⟩,⟨⟨Z480,Z3572,Z480,Z480⟩,⟨Z1190,(R Z4073 u91 91),Z1190,Z1190⟩,Z1958,Z2685⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1477 u125 125),Z4162,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2188,(R u117 Z2836 117)⟩,⟨⟨Z852,(R Z3924 u48 48),Z852,Z852⟩,(R u65 Z1670 65),Z2334,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
