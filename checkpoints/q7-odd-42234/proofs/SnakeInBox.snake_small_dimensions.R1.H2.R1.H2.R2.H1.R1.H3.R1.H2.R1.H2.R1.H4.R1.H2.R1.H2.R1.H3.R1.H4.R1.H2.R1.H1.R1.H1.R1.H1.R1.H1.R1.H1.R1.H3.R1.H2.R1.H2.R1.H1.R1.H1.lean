import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2474026 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 202317522370640) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 1777817)) (node (node (lf 385055) (lf 141304157634752) (lf 385055) (lf 385055)) (node (lf 1333091880732491784) (lf 11275395112) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020744) (lf 9445746396616225063072)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (lf 170428463464486) (lf 6510223439) (lf 136904835915945))) (node (node (node (lf 873787397950718084) (lf 2023655) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 3539325) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 51133398278219)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 15436144742) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 10330320810210796666888) (lf 3309867) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362477609) (lf 138550545711156) (lf 4362477609) (lf 4362477609)) (lf 1679437) (lf 1035953273856082082)) (node (node (lf 14832607389) (lf 3490133) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764072) (lf 51132995625029) (lf 1941613))) (node (node (node (lf 1237127) (lf 1153058410315055288) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 10200743941) (lf 125906229469349) (lf 125906229469349)) (lf 8523341871) (lf 122060556427418)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 12886089792) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 1843297)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 136352327729216) (lf 417811) (lf 417811)) (lf 14027432133) (lf 125909316706469)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 990910679573102740) (lf 68726792429613))) (node (node (node (lf 630829) (lf 140754468831420) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441187618913386528) (lf 53332555767837)) (node (node (lf 83417800140907063963435012) (lf 3424537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 1187966) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 123710025212113)) (node (node (lf 10404369013426501156891) (lf 3350935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1387137825643986964) (lf 125359358771296) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 87046201075363972919820304) (lf 3391851) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860085) (lf 135254427353238) (lf 8523735119)))) (node (node (node (node (lf 548883) (lf 202317522141232) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 123709622493337)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 12483354682) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 139103322218701)) (node (node (lf 10256524826167014998022) (lf 3162407) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 50033081294923) (lf 6778806339)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 15101206735) (lf 15638241449))) (node (node (node (lf 303109) (lf 25233924184) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 50033349713947)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 3959775267) (lf 16912539772) (lf 3959775267) (lf 3959775267)) (lf 1613893) (lf 69825364451407)) (node (node (lf 10330573015638421438472) (lf 3440943) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3440987) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 51133264076821) (lf 892973))) (node (node (node (lf 9739988966106397196292) (lf 2072701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 1810525)) (node (node (lf 12013723795) (lf 3490067) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 14630920282) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 53332690018385)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 990910679573102740) (lf 138554371768492))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3195163) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 105563317338136) (lf 3288719399) (lf 3288719399)) (lf 15638077639) (lf 141302345490649)) (node (node (lf 102815008776339) (lf 3473729) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 15033417824) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 127008828350631)) (node (node (lf 106113677893785) (lf 3375473) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 66526963769429) (lf 7449927727)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 106115557138589) (lf 16711950553)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 101716168319113) (lf 14228185172) (lf 101716168319113) (lf 101716168319113)) (lf 6644342851) (lf 9298167940976811344076)) (node (node (lf 10671546515) (lf 3375401) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6107521091) (lf 6913024035)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 5704933443) (lf 7315677259))) (node (node (node (lf 1351813) (lf 141303956299961) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 57349) (lf 95119098552483) (lf 95119098552483)) (lf 8523358271) (lf 12765561280206010400794)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 15101321435)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446778294416) (lf 136351925076026) (lf 864788446778294416) (lf 864788446778294416)) (lf 6241755205) (lf 1603336999258325028)) (node (node (lf 6375596059) (lf 3342685) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 12544200349672429731860) (lf 8389501005))) (node (node (node (lf 237585) (lf 208915598639164) (lf 237585) (lf 237585)) (node (lf 2751782947) (lf 12885426181) (lf 2751782947) (lf 2751782947)) (lf 105015844126878) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 53332555800609)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 837768498751226002) (lf 138552693194836) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436465227) (lf 1062975421309026468)) (node (node (lf 53328528793629) (lf 3539301) (lf 53328528793629) (lf 53328528793629)) (lf 855786745484361882) (lf 16577667223) (lf 1957999))) (node (node (node (lf 1417373) (lf 1720444884026638398) (lf 1417373) (lf 1417373)) (node (lf 1035923583015338118) (lf 1032197) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557171361) (lf 123709890978005)) (node (node (lf 117108525703317) (lf 3490077) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 125354526933016) (lf 4228243499) (lf 4228243499)) (lf 15638143173) (lf 141302345474265)) (node (node (lf 837756402579759250) (lf 3195205) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 15301853284) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 8781695141208057757862)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 15101272277) (lf 69826438291503)))) (node (node (node (node (lf 1597575) (lf 1859763) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3416479) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 15033491552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 9298154428528259072156)) (node (node (lf 13745439023113) (lf 3522857) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719401) (lf 123157382692916) (lf 3288719401) (lf 3288719401)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 12684894365) (lf 3375445) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 12470404363979179180050) (lf 1630363545496207402))) (node (node (node (lf 188423) (lf 141303956054201) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 139269) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3326221) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 12080783412) (lf 3288703019) (lf 3288703019)) (lf 14295802051) (lf 15101321375)) (node (node (lf 119309428007063) (lf 3473717) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 119859653066816) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 128108474425541)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 121510599237829) (lf 7315693613))) (node (node (node (lf 368645) (lf 141304224653501) (lf 368645) (lf 368645)) (node (lf 6912548903) (lf 14630469637) (lf 6912548903) (lf 6912548903)) (lf 35738221944865) (lf 68725718605901)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 16644186232) (lf 12685025453) (lf 12685025453)) (lf 15503843527) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 126458467762266) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 1612349146651181126)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 16577519767) (lf 909359))) (node (node (node (lf 253969) (lf 141304224751809) (lf 253969) (lf 253969)) (node (lf 10920688686960707141640) (lf 1187975) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197728417) (lf 121510733455565)) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 10201579544) (lf 7449600047) (lf 7449600047)) (lf 1044953874766020804) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 3162439) (lf 2214830107) (lf 2214830107)) (node (lf 4228276263) (lf 138555109113976) (lf 4228276263) (lf 4228276263)) (lf 8781650092566125297862) (lf 136904835916005)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 1843417) (lf 7449976913))))) (node (node (node (node (node (lf 548869) (lf 202317522370608) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 16711884953)) (node (node (lf 647215) (lf 1157563659344150720) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 12080021511) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 123709890928845)) (node (node (lf 1677910035) (lf 3227941) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 119858042454056) (lf 16040468655) (lf 16040468655)) (lf 1044953874766004360) (lf 1859683)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (lf 170428463464470) (lf 6510223437) (lf 15638257833))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 51133398278171)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 10330573015638421454868) (lf 3326251) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 91880723694654925561987088) (lf 12080627764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5436448843) (lf 1876069)) (node (node (lf 8117414157133615939732) (lf 3539285) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120764056) (lf 51132995624981) (lf 893029))) (node (node (node (lf 1368199) (lf 1121531562716496056) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 14227767313) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 53332690051161)) (node (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 138551351017536) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 130307766132933)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 120960776315028) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 140754468700348) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 15301910628) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 68725987057741)) (node (node (lf 83418980732527781374738436) (lf 3490073) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 92369177608216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027382981) (lf 141302345490653)) (node (node (lf 10404369013426501148690) (lf 3375425) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363464594523139899412) (lf 126458870415456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 128108608643271)) (node (node (lf 106113677910169) (lf 3441003) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1108007568620961942) (lf 8523735087)))) (node (node (node (node (lf 548899) (lf 202317387923504) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 16711885013)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 101716168335497) (lf 12885426183) (lf 101716168335497) (lf 101716168335497)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 6107537483) (lf 6778806307)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 106115288703145) (lf 15101206733) (lf 16712016041))) (node (node (node (lf 565253) (lf 25233924184) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 12765570287955625001034)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 1032199) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 123157785346106) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3490139) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 48933972254741) (lf 8389501029))) (node (node (node (lf 9740061023700435124228) (lf 68726792364093) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105565935583406) (lf 53332555817045)) (node (node (lf 12013756563) (lf 3522835) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 15033171985) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 53332690018337)) (node (node (lf 7969822186296669536392) (lf 3359035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 1062977070778040516)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 14967054535) (lf 130307430383788))) (node (node (node (lf 1286277) (lf 210015244632158) (lf 1286277) (lf 1286277)) (node (lf 783718705347707014) (lf 16644087928) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691323553) (lf 105180088500219139439820828)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 116558433779736) (lf 4228259887) (lf 4228259887)) (lf 15638143175) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 126459138850916) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 135805189808295)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 53332287332377) (lf 8523735119)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 15101272217)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 14630469639) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 711652314142883974) (lf 3408169) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (lf 12175256455500821782594) (lf 811075)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 5704933395) (lf 7449894987))) (node (node (node (lf 1613957) (lf 136905775456441) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 1105925) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 12765570287405265141786)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 95669055742114) (lf 11274616849) (lf 95669055742114) (lf 95669055742114)) (lf 11953868503918561476612) (lf 123710025195727)) (node (node (lf 101715631349911) (lf 3375413) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 12544182333624451366932) (lf 8389500973))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 51133398294605)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 15435874321) (lf 12684992683) (lf 12684992683)) (lf 1630403) (lf 53332555735073)) (node (node (lf 32437673631771) (lf 3178813) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 14228111444) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 3359079) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 16577716423) (lf 909415))) (node (node (node (lf 1679517) (lf 1720444884026638398) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 1089662) (lf 1384489) (lf 1384489)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 126454038577176) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 3227973) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 9076843046387410583718)) (node (node (lf 8264866511433774596240) (lf 3539313) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 1777877) (lf 16040902862)))) (node (node (node (node (lf 1335443) (lf 16510632114) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3441021) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 52233044189267)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 15301640199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 9298167940976408625308)) (node (node (lf 48929945346069) (lf 3162411) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362477615) (lf 125356405981236) (lf 4362477615) (lf 4362477615)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 1744981) (lf 1630363545496010794))) (node (node (node (lf 319495) (lf 136904835801273) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 122610245001371)) (node (node (lf 3422773267) (lf 3162383) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 12482723857) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 14967070927)) (node (node (lf 88520954912905) (lf 3506485) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 128108474425509)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 121510599237781) (lf 8389501005))) (node (node (node (lf 630789) (lf 141304224522429) (lf 630789) (lf 630789)) (node (lf 56628003266595) (lf 14630821978) (lf 56628003266595) (lf 56628003266595)) (lf 1441187619047702576) (lf 68725718605853)) (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 16912449553) (lf 15906250925) (lf 15906250925)) (lf 1892551) (lf 12986944728738332016672)) (node (node (lf 50031738707987) (lf 3309885) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 136354072559706) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 1612349146651181094)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 135254830153926) (lf 8523735143))) (node (node (node (lf 385041) (lf 141304224555201) (lf 385041) (lf 385041)) (node (lf 1333091880732508196) (lf 10200743943) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 141300197630113) (lf 139103053766869)) (node (node (lf 7822230218758660702340) (lf 3359011) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 98967321215016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 972891882010476680) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (node (lf 4228276247) (lf 16644030584) (lf 4228276247) (lf 4228276247)) (lf 1712209) (lf 15638257893)) (node (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899516968988) (lf 16711950553) (lf 7449976881))))) (node (node (node (node (node (lf 548871) (lf 1657385143260282928) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 15101272277)) (node (node (lf 9961593105864873607174) (lf 141304157438144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 12080701492) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933327044768) (lf 139103322218709)) (node (node (lf 2080579607) (lf 3309861) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 123156577386536) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 6913040483)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (lf 170427658059798) (lf 12396644407632502292496) (lf 16712016101))) (node (node (node (lf 73733) (lf 25233924184) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 4362592315) (lf 52232909905995)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 3959791659) (lf 16644104312) (lf 3959791659) (lf 3959791659)) (lf 15235375299) (lf 69825498701903)) (node (node (lf 10330573011789929414664) (lf 3522861) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97318524526761) (lf 105565599039546) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 2214846491) (lf 3359067) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 46734814781461) (lf 1024109))) (node (node (node (lf 1630343) (lf 9445854497302006923448) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96114251527134608856825886) (lf 120960977551514)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 14228267092) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 53332690051153)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 12885934144) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 130307766132901)) (node (node (lf 14966579355) (lf 3539297) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 118761551593620) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 139104060407996) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 15435874309) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 68725987057693)) (node (node (lf 86321931657363) (lf 3522841) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 98966247473176) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 123710025212065)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 1387141674136010772) (lf 136354475212896) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448523) (lf 135805726957799)) (node (node (lf 123705863954585) (lf 3457387) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 135254830006422) (lf 8523735143)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 14564368537)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 12886007872) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 10268893331) (lf 3227943) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 5302214723) (lf 843875)) (node (node (lf 85837127663781805736280084) (lf 3391821) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 1008921229322190992) (lf 1117020816129425576))) (node (node (node (lf 1122437) (lf 25233924184) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592303) (lf 12765570287955625000986)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 1106046) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 12913153249393756454942)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241787981) (lf 1603340847750594628)) (node (node (lf 2080595991) (lf 3178845) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 51132995510293) (lf 7315693645))) (node (node (node (lf 11342651529) (lf 208915598770268) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855876) (lf 12482723845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105565935583390) (lf 53332555817037)) (node (node (lf 801725406134829203) (lf 3178773) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 90673421238059478307651620) (lf 15033573472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 53332689952801)) (node (node (lf 7969822190145161576584) (lf 3391803) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (lf 8707854109071898132676) (lf 1062977070778040484)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 16577716441) (lf 138554371571884))) (node (node (node (lf 1417349) (lf 210015244632126) (lf 1417349) (lf 1417349)) (node (lf 1035920284480454790) (lf 16912449541) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744817) (lf 105181121531399715726917660)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 119856968712216) (lf 7449485359) (lf 7449485359)) (lf 15637995657) (lf 123710025113761)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 9076870068535266394310)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 66526426865689) (lf 8523735087)))) (node (node (node (node (lf 1204359) (lf 2023651) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 136904298930329)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 14630838362) (lf 128105521225897) (lf 128105521225897)) (lf 5570617411) (lf 9298167940976811344028)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 116560312827956) (lf 26941189365801) (lf 26941189365801)) (lf 113813212455107) (lf 811043)) (node (node (lf 14832345243) (lf 3162451) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 6107586627) (lf 7449894955))) (node (node (node (lf 1105927) (lf 141303956185305) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 1089543) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956063) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 102266125508770) (lf 11275477032) (lf 102266125508770) (lf 102266125508770)) (lf 11953940561512599404548) (lf 123710025195679)) (node (node (lf 119307817394327) (lf 3391797) (lf 119307817394327) (lf 119307817394327)) (node (lf 434227) (lf 12483280954) (lf 434227) (lf 434227)) (lf 7315628109) (lf 1603340847750348836)) (node (node (lf 6375596055) (lf 3211615) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 8389501029))) (node (node (node (lf 630801) (lf 1711436585126035516) (lf 630801) (lf 630801)) (node (lf 3154452519) (lf 14227767301) (lf 3154452519) (lf 3154452519)) (lf 35738356260913) (lf 68725718605909)) (node (node (lf 46731190509587) (lf 3162391) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218155) (lf 15436226662) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 12986944728738600517712)) (node (node (lf 50029859676187) (lf 3195197) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834789) (lf 123159932829786) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 1892455)) (node (node (lf 53330676293663) (lf 3408231) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 14966907031) (lf 1040495))) (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 1187847) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 136349643374616) (lf 4228243495) (lf 4228243495)) (lf 15638143185) (lf 123709890896033)) (node (node (lf 981886983818403986) (lf 3293509) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 9076870068535266164902)) (node (node (lf 8265006124671624773776) (lf 3359091) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95507501207548606221221916) (lf 16711885013) (lf 16040902830)))) (node (node (node (node (lf 1597587) (lf 16712130791) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 7084401006900703232156) (lf 52233044189259)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 15301927012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 1826911)) (node (node (lf 48930482233367) (lf 3195179) (lf 48930482233367) (lf 48930482233367)) (node (lf 3288703017) (lf 126455917625396) (lf 3288703017) (lf 3288703017)) (lf 113263389532354) (lf 15504007363)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 48933972369477) (lf 1630362445313294378))) (node (node (node (lf 581639) (lf 1153058410315186392) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 122060556427466)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 12483436602) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 14967070879)) (node (node (lf 101715631349909) (lf 3522869) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 125357211287616) (lf 483379) (lf 483379)) (lf 14832738507) (lf 130307497681093)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 121510330671253) (lf 8389500973))) (node (node (node (lf 368669) (lf 139104127525053) (lf 368669) (lf 368669)) (node (lf 6912532515) (lf 15033171973) (lf 6912532515) (lf 6912532515)) (lf 1441187619047702560) (lf 53332555767885)) (node (node (lf 46732801155093) (lf 3375385) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 12986944727638820388896)) (node (node (lf 10404224882845128286226) (lf 3211583) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674136125476) (lf 138553095848026) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731147) (lf 1612345298024710182)) (node (node (lf 87045020344130017658339344) (lf 3539303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 122060287819926) (lf 7449927759))) (node (node (node (lf 647185) (lf 141303956119745) (lf 647185) (lf 647185)) (node (lf 1333088032240467976) (lf 10201653272) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 3457315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 1044949476048404616) (lf 9445746397716005126304)) (node (node (lf 4093878299) (lf 3227975) (lf 4093878299) (lf 4093878299)) (node (lf 4228177943) (lf 16912466044) (lf 4228177943) (lf 4228177943)) (lf 53331750412365) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 15101272217) (lf 7449747505))))) (node (node (node (node (node (lf 286739) (lf 1657385143260282928) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (lf 103916399665309) (lf 136904298930389)) (node (node (lf 1302673) (lf 141303889002688) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 9445602263833815416992) (lf 123709890928797)) (node (node (lf 2080563219) (lf 3326245) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 43435877294147) (lf 827491)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (lf 170428463366166) (lf 14027448525) (lf 136904835899561))) (node (node (node (lf 172037) (lf 3080313) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 52232909905947)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 3959808043) (lf 16912449543) (lf 3959808043) (lf 3959808043)) (lf 1017924579749298371) (lf 69825498701855)) (node (node (lf 10330573015638421454856) (lf 3359023) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (lf 6241755211) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 51133264076869) (lf 893005))) (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 122060489179290)) (node (node (lf 10403111059) (lf 3358995) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 14630469649) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 128108474179749)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 120960574849172) (lf 138554371768524))) (node (node (node (lf 1417361) (lf 1153060608667254972) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 15436128358) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3162395) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 102264782405656) (lf 3288719403) (lf 3288719403)) (lf 13356277897) (lf 123710025179345)) (node (node (lf 120409073885339) (lf 3440961) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 138553498501216) (lf 103916265447603) (lf 103916265447603)) (lf 14027448519) (lf 135805324288167)) (node (node (lf 123708011454623) (lf 3285391) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 1777753) (lf 7449927759)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 136903762026649)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 14227767303) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 10671562903) (lf 3309863) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 11275321384) (lf 16040583343) (lf 16040583343)) (lf 6107553867) (lf 6913024067)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 6107603027) (lf 7449976875))) (node (node (node (lf 1220741) (lf 141303956300009) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592287) (lf 12765570287955624935450)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 12913288357382577569822)) (node (node (lf 101715094462613) (lf 3244337) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544912) (lf 126456320278586) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315529805) (lf 1603340847750594596)) (node (node (lf 4228112411) (lf 3277149) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 12544200349672429731908) (lf 7315693613))) (node (node (node (lf 6198790635083801870468) (lf 208915598770236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (lf 105565935485086) (lf 68725987057755)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 1468216364241534982) (lf 53332555800657)) (node (node (lf 7969822190145161560200) (lf 3440955) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 1044961022799544484)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 16577667271) (lf 1135037413527748780))) (node (node (node (lf 1679493) (lf 210015244501054) (lf 1679493) (lf 1679493)) (node (lf 1035923583082487942) (lf 16912523388) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744801) (lf 105181121517887267174711324)) (node (node (lf 99516339658901) (lf 3440925) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 123155503644696) (lf 3154468903) (lf 3154468903)) (lf 15638077637) (lf 141302345490593)) (node (node (lf 120409073868947) (lf 3178821) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 9076870068535266394278)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 66526963769369) (lf 69826438291535)))) (node (node (node (node (lf 1335431) (lf 2023603) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 16711884953)) (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 15033171975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570650179) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 15504023779)) (node (node (lf 10805813397) (lf 3227987) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 6107586579) (lf 1630363545496207434))) (node (node (node (lf 73735) (lf 141303956185273) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 1106053) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 12080021521) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 15101321423)) (node (node (lf 101715094462601) (lf 3424565) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 130307766132963)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 12544200349672429617172) (lf 7315693645))) (node (node (node (lf 237573) (lf 141304224653533) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (lf 35738356162593) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 16643981329) (lf 11879686309) (lf 11879686309)) (lf 1695943) (lf 12986944728738600517664)) (node (node (lf 50031738724379) (lf 3244349) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 125358956118106) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 61029808365607)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 16577716375) (lf 909391))) (node (node (node (lf 918828892453732484) (lf 141304224751841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 1105937) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 6641530511650192507012) (lf 3244321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 15638143113) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 15436071014) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 9076870067985174806694)) (node (node (lf 8265006124671624741008) (lf 3391859) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 95509714830349899919622172) (lf 14564368537) (lf 16040706222)))) (node (node (node (node (lf 1597603) (lf 2040055) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 52233044189211)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 15435874311) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235326147) (lf 53332690034767)) (node (node (lf 18143619751945) (lf 3244331) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362477613) (lf 136351522422836) (lf 4362477613) (lf 4362477613)) (lf 119860593524939) (lf 15504007331)) (node (node (lf 14832345237) (lf 3473749) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 48933972369429) (lf 1630363544824922154))) (node (node (node (lf 1122439) (lf 1153058410315186360) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 82814444134824463330082835) (lf 3244303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 12885426193) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 119307817394325) (lf 3359031) (lf 119307817394325) (lf 119307817394325)) (node (lf 417827) (lf 126456722931776) (lf 417827) (lf 417827)) (lf 15906480331) (lf 130307497681061)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 120960776315076) (lf 68726792429645))) (node (node (node (lf 630813) (lf 140754468831452) (lf 630813) (lf 630813)) (node (lf 6912598055) (lf 15033475168) (lf 6912598055) (lf 6912598055)) (lf 1441187619047604256) (lf 68725987057749)) (node (node (lf 46732801187861) (lf 3408153) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 1032209) (lf 15906218149) (lf 15906218149)) (lf 15503777987) (lf 123710025212121)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674136125460) (lf 14630764634) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 6375989319) (lf 1612349146650951718)) (node (node (lf 87046200935750735069642768) (lf 3359083) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 135254830153878) (lf 7449927727))) (node (node (node (lf 253959) (lf 141304157634784) (lf 253959) (lf 253959)) (node (lf 1333091880732508168) (lf 11274616839) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 7822230220957885309060) (lf 3178789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 1044953874094915720) (lf 9445746397715736690848)) (node (node (lf 6241361947) (lf 3293511) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 5436465229) (lf 16712016103)) (node (node (lf 3422855203) (lf 3539315) (lf 3422855203) (lf 3422855203)) (lf 106115557187757) (lf 2040025) (lf 7315529777))))))
set_option maxRecDepth 524288 in
private def p2474026 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc6688a6c99bf207c01480270bd629545fa869d19bd35c640f85e71ae22914190845f12c632864538a23194135c62f38c929adf1a944394d6d805600a461b4d6b898e1d2a6b4cb87126d359e5c3899c9acb1f6c6b1c7050eb13586382875c9abf1c343ad4d5d8e0a356e3ed875a9a8b22f46a24d599a56244a6abc7171aab136c3b64d5390d6354662389ba9a9f34d446f4d4d8d421b5a6a5c30b0131352644f89be9a8f1f846a2c7e30109350e69a89649a831a9436d8d3f8aae21aa69ec95307ed34ee2f3881f107a334e01480250f16334a69cc38f108134de47188a3141a20a2635cc6b104d34d650c89349a67177c698c69d1a5f33ec4354d2d982a2964687c6b10bbd30c6014802718622102680c81f0bfe343a679ca710bce34042f3881f19ea302c4228a65073233ca695ca19139134a60148025103e21041c783991492291419a827d07022e844884d279826136c5328259148a33d41cc88429a4b04a45068d239386238a690c81f1a3f17d46494d1d903e2fd268bc5ed0bd6345a68dc821103e299467f8a689a33307c4364d1794ba21f45344d0b908220f43bf8d1718322992680ca691a02342a68bc029004a288c51488a7113e24444a1827d0702291419a8393149130a62f58c289943207c60c886f14ca1a746504d158702203c3b04d13898616fa688c93f144a258a687c83d19eb302c67a4d0d913e281a685c5df0d3a342667d886e9a0f259c682c89f140e209a473ca1111cd340e1e9845c9a0320845328cff8fb633f64368cfb9446229c67cca03104d33de5038a0912cd33d6532878b19e709645224cf1914e288c645886e99df072c2274ced89b61782675c45d0c9233a61e9886299cf0d1c1e54ce58fd621b2671c08502be22f4474ca1311d133863da8bfc99bf0d8466dccdb126533763f2886a99b7229c511886e99b309e45224cd788120f2a66ac36d0ea1334e13e8a4499a300a401383eb06ca24cc49a8937114e227444f8a2312ca286c436845b0ff6213a667ca0b17961d6a666c4c900ed332e1ed88509993228448b4cc7902624cc51289f4998b1e1441e4cc3897a16fa660c7c500ed32fe26985e0997b197c2db4cbb903e1e0465cc399107d32de1cc8c82996b1a744354cb38ada1472658c82d10a232be5028cad9432285a655c64f113a285c4284ca9886229c2653c81f0bf6329643e883c994717d44214c158056009c60a4ca189b6178a64fc38f107d32762ff883c99372e844994c998732325e3c58c5c992b22744ea4c938f163162648c78b1079323e350886e991b076c52e886f0be2322e34e85de984700a40128c2304f930d661a891699131af42f24c6d8056009c5018a05114e2274511899b0b6629542f885df0d3a31b25cecb9d127d321e4538c85944621b2641c78b107d3206338864098ff0d8463ec8a5127931ee2d98c7998e6266a5fbca2917ee227c4fc4c7786c231d649a8c73913a31c6502882898df105403b4c6d90de29c2635ca05143224d41b04c6991462682633c8791081273626685e0933f16cc4e689f1133d31961b08c639342270c49d4c618732317262fca191335317640f8c5b8bfe210a62cc3931085315e1f58bf298ab2efc49c4c538fb62fcc4364c51914e288c60c4c4f8716090414c4c4d8fb6312e416886d1893280c623ca25144530fe3828c3e988b1ed45304c43905a1d64620cc01140530fe0158029187b1cc461dcbd5105530e65038a0913d930de3828730986b27c45054c33973a288a486ca01121930c61c78361149130be1da894b914e252a616c337185700a4013836098532954613c4db1825308e48b88a1184530963bc883c9847282c4154c218c1620f260fca091451307626d877292fb28044be4c1b8e1a204a60cc7e510d9305e2668758982b163c2d94c138be617825e9cbd3126930462c78a54981f104c2434c0d88262182605c82109b617fc2f04c09866e0f841ae4c07866a09641b08c058eba300e4998c01944a274a5ffc54700ed2ff6382872e97f71eec3de806297f303b42e14bf78b1e204a5efc53d17bd2fd62fa85de97e70cd45118a29114e227c499896312860d7c22e811707052fc617382aa97cf260c508896e8aeb15d45f34bef8e0e1e8c3cc4bed903a206a5f5c7070f561e5a5f4ca1513bf28944ef4be7861e0262252c4a517cb1c7c0104be382ce05bc0b68be300420abc15880770a2e02625f1c16702da146428d8077055a02625f0c53f05aa01da5edc71917b52f7e29f885e97bb0f043204bdb8e3600825ecc2ad07992f5e38d881a97ab27245e9ca1914092f4657780dd16312f3e1c0875b179b25145e5c9f113b12f2612e825f171b2e340064bc7819e16c25e2c0cf06c12f0e0b78640978311241e54bbf914227325dec25907012eee44e893506bd2e9e006822b174d2ee633f8076976f0d341a78020976b22f45d9c0631763223c4584baf8fa61d6a5d6c88b01ae2eae444800c975300345d3c063111228444574ba587022e8e5018ba1944a24fa5cfc0850b0a2e665cc88ba973b229c5cdca0310492e66508898e972f0d1c1fe83ca972b10ec4364b938f6a2e461f5884e971f136c2ed44d189a2146c2534b8d810a223450988bc971722f40424b89909a2e1e44f8a1a970b27d45128a02970703cc2e24b81898e16fa5bfc02f018606440b8808700ed) (ReplayFast.packedGroup 6 0x28ec04d8103020a2f226ecc5ff15b1375e12c875a9bab0cdc1ea835c9ba71f946ba4dd184b22ad26e7c69d0c81373645780629b831a743508dc09b97007c28e4dc9995e20a26e3c7a51b8b2e245034dc381ba16c26e0c63d159136fe43684230791267e4cf872c9757222c5d54dbd8f5621326ddc82501ba283463485b09b730fac4284db781ba0d7a6dac2a5055218b4315815702b614442858ba89b6731543974db1885621c24c1ca11130536be24e853b099536b64288a151b57229c5118b949b5303240894c6f882e31ba6d1cda31b4f1a243e1885e9b4733046d14da583da1a2c37d4da390be21843458c6e8f9f152c03b868b0f9d36862a384ca9b3b36643e187c51b39367e38b874e9b3b2ee403b8d9b882e218a6ccc85f10c210545dc4d978bea2d4a6cac6a116b52ee63408bb89b270e5c0f7814c9b23104c1b84d8f8bee17826c6ca0b104d342e0798609029124f649e8d0b104d362e25d874e9b1310c467f489d913a26f436b4d87940a209a6c2c2630539360e105836e9b0334344124d7f809a05326bec24f0eed35ee27285c49af3317c5024d7785ba01da6bac43110d9351e1ca88409a7f271c3ed8d3b914e288c43a4d33909a33d66238a1498ef1e144214c2994d231dc40f80571482180c080884319ea30a2694cc5506c931de02b8a410c0631dc52481010052009c1cd8a51066a0d8449988a7144634a2696c43108b534a640f85df0d3a29c4678c43110dd336630b884699a7185c4204ca99802271a614c7850efe30a46694c239846299263bc81f00ae29041ca8603108604040148025192633d43c2877f148a09f4614ca651a522982611cd6d14c1257e46089e712bd2556509895494730f6c4d9c7a5109d0dee2118c1880af015c1bd8a691852245e0148027066a31da450c3db076d016e2aa8d3e80af0404614837b14d22924082805b1846009c0128057104229945388d370252073c614837b14d229444148a031416229c4508a23122e336460c405794e2292402d8025004e0dec5348c29020204146118a511a6e04a40e78057147220a45018a051416229c44e88a11446266c48b8cd910da21bc2b18cf114ba0784479888b13661ab460a8a550be232a266cc029004a108c1be843b149a0ff4241848106260e2c66c4c23984620845328a7108623132685c8a5141d323626d85e498db28444d94c2394e200940138829141a228c471812903b62974502889d1336280c4538a23127e10c46368c8d1022295460a8d0a80b70dec5348c29020200ac013805b14a2308c536887b14e22974696882114ca1f6c4168c4d140628141be88a7113a274c511899b0eb61d7c435880d099a1a742d985dd0be62952696c829004e00945018a05141a229c44e88a31446266c471812919e22682611cc2314e132f601580271979349e1a383fd06dd308e1bd8a69185229445248d27102e20845328c4d06fa10ec6118a4d148a0ff41c5836f048230fc5304d27804a009c1bd8a69185220a450688a311c604a450188a71446041408080571472349c52e81e111e6222c45d8d2d10d617e46454d2d947228c46a34d2786f62124360887e99e300ac013869d0d8e16dc52a85f30bbd016e1bd8a69020a30a40808cf100b6015c51c802b004e009451888291406281450688a7113a228c511899b11c604a40ed8a71086221bc43685630fb61f8c5328085104222ec646888b14aa26b42db8c150cd9342e51c8a31086221b443783810ac61ab417b89b91a03021444d88c499e321242298880994335c44354c31914e288c4d0c7d510d50dee2ff837a922720442d9437b86f604044898a51103e34e452483351342228449c8c30922729c41bd843114e2207c48949a1903e20f448b8d0119a5244e41e877f0f16299452282591a150dee2ff8ca10846207c6148101005600a4013802519e2294443e887914ba29b46938a550cbe16dc4cd899d1342227444f88a311be244c50d893b0252214442681cf07a61ed4530837b108611f43c38313050229121bdc029004e0e3c524837b06c1349e538881f17ea1784266869d09b6349c5324cf194e210c4650cc2902023284528887d10f229745368a710bfe207c0158029004e33c452a865f0b6e26744d0889f1146286c49d884d0f6a29843c28843071e292468ac33506c133c640f8bf518261a7426d8a650fb621bc514889f1286275c68a4ca18bfe29c461481011a66295440f8cf114ba34b4650899899e3009c01281db025233c446e4d33903e30a40808bf50bc21a740158029004e009426d8a6510de288c45388dd138e04a40ed8a5d10ee1b8c53685bf098e298438287b50e6534a66ac8d6c9a2f05bc1e84c299852345c5344d1b8826218a68bc10114e217b452a85e71952208468d8a6506fa209c3ed8a03114e274c511875f10d61334679c69d0bb932a66098d3309b61f6c5324919914a2462614c5e70202207c6548a51185234e4524833519e60df469d8913113a24d46184cf38bce04046148cf31a5130a640f85e710fa345c52e8a7114aa30a46098bf514ca133434e8d278fb621ac514889f13ae349c3af4d15903e304c2668d271a2935ce3f7886a922b282448a4d71988e271a668c78b108532a66688ca914e20404680881f0bce342a668c11d020232a46684cdf9ad22142668ca711ae2292419a8cdf14ba)) (q (ReplayFast.packedGroup 6 0x1c146fe4ea998022852753c08714f204bc06081129d3f21441148a2118fa0d7236fc6df0d3a192474f4ea590023a8e5118ea1944a27a274fcae11d1a2b7274ec84d1862285274dc34d05653a6621183d308f93a5e079814e9d2b33d44284e93909a33d44354e919a0a286a747ce67104d3a364d08e8b9446229c50a8e898f4a213236fc6df0116021c33d86850d7d3a1e3e98e858e1a1d62741c7d30eb1273608089cc9d030cd41ae4e7f8f96218273ec0cf1ce939ee07683749a9317bc6a44e79874203cc1d34e7784320aca73ac4a90b8939ce390881a9ce308a45fe4e6f84521cc2732c6031a8d390640f8c9c8dbf1b7c5668e410c922b84562869d1cc939b63d0872c9ccb399456c8e6b8bd239a64148e679862280a732ce591cc72b54730c0ab014a397e26d877f0bfe140272cc7db10d6288c51488a7113e280c4eb8e591cb62b6440f89f518b5396e2f488249cb31f6c4358a23114e26ec5018e591572396c72ec82715b1396e1ca838f15622b04715c5eb1c5539663ed886b1452227c4eb8a23114e280c49980a9014a0cd44138ad9103e27d42ff883d10f22b0472b824f04b22ad41ce829b15620874726c0dd06c127d63c2878b15a22ad43828dd68dbf2b84562869d0dbe1b8c3588ac90b1e27d456c881f108220f47228ad51c9a2ae43c28e590f162ad272ccad515a21c143ed8335192b0964409875b192a27da72bc43119e239561c08e539452394650489429c9b34e41c98ac1156a3934727c78515a1393612c843110e31c143ed88710eb6392e5148e499412275a722c81f0efe20f24facae10d622b24562858f0d3a19247228ab9066a209c50188a713e9391e63c85b09b7717b46dd49f5934a27d4511862b10261e4c4354e458dc63904570869d0152029c67c88a7144633c44378ac10846104c2414e438bda20a2720c06900ca1a6c35886989c7f1c1412e875a9c7b0f541db420f80ce28fc10782449c77229c4fa88128e43006c00e8720913b22744cd4be594f228fc38e8be49c7312a427d4d4983b620a436b8d49140d38de211886e9c6b0f4c4284e3388620e1a718c2591c5f0c8413f4e2d895238a2715c1db0dad38a626684fa9c4f0c844014e258cf618f2650c7070f461f54650872e9c4735c43974e2187a6219270fc393107d22be0318513130622ba70ecbd50e5d2e164098b851055376670c8dd89c3719d44314e198bce30ec3d1836b1c2f1c1c3974e158a3a191a709c42b191d384661d872e9c1f1c8440d496b945e1174452c8a512d5381e3f287589bf72e1c6fa436b86d637626fcc0a9014e02240438451090931ce13a8802970f2e1c4e5436b8bce31cc1b54df3884610ec2418403157937a61c08ddb84ea116a451c5110c65223e34e863c911710941c1436b8c02285c2f98ac506d62b743d585f9159a18d632f884c86d727244478ab50452089c11085ff1bf617cc5628ab115b22ae44cd85e7011601a40328a3f0c6a033c1b580f9003a02b4061851d1bb637fc53a8a3b013620b4503889f137e228c257800d1112222c45780630cc2075c2d8858f159237a432348a38e0e1cb46fc87a10c92219231ac9c90bfe2b644478ab50452089c11085f3158a37fc5588ab913361c8c2f38069147e17e456686350952132c6fc84890c9237cc4518e068c6b17fc4478ab5045237ec2f98ab90e4618d47048e0780d2019c70146358bce223c55a8229157217fc56c8dfb105a1b044e48ac51bfe2ac4110822713360874383808b010e29e403480650c921a4c7038df90c6a147425084af1be6228c1ba88171b521792706c4a90b8d382e3d088649c0f2ad450188a713a6381c1ba8e0988260e9a703ca79147e20641a4834b0042129c26684df15aa37f612c875c9bf7223c55a82291572285c10e8dfd15ba1eac2f98601158a37ec1e988530bf2197c5664dfd9bfa18045584e058b22164c5d44dfd911e2ad42ff8ad904522ae44e4821d0e46179c6fe85f1159a38141e9841308122b0455e81db105a281c44f842512ce1172702c06900ce0ddc2dd8e038f962192642c4311909228e1e9841311462b026fec11504522ae41108227043a179c5628dfb07a6104c5608dff1bfa29e451f80cf1be60dcc2448e0186920d2c0104dff8e0e1eb4258872c9bfb376c451c1db105a281c506889f1146259c471846104ee04a26fdc065147e0dbc1bb834b01f137e6383872d0b6e16bc3d685911be537de49f8a2511b937d63d5884e9be729d451d809b01a6036c5d44df1886237be1c08d191285223e44789c91bdb1c1c6f5c7a30e59223e44784a91bd62b52446ca13111937ae05580a50f06136c27e4bb5976a02126f4c69d0dad376e2fc8acc9137248c289889b1315225e16382c108c1223e38387a30fa609cc4e4821d0bce29d451d80a9014a026c39685ff15b220945018a07141a229c44f88a313a627b4471875b0eb22004401824f03f6122c295855305820a5c6f48ab9045a0e4447f8901120a2ac4445888f112e376c44488ab12ea003402584b301a604926f4c99b126a29d451d809b104a280c50388a7113e274c4f687591002122c29585531bd2223c44688b112e2003403184b3067603542c9835f031616c26f4ca7512f6133a6f3c335070537963cf87990a52144a6f1c1d5085e117a6f0c3930541377e06c835e9bbb0f5422e4ddb94ea) (ReplayFast.packedGroup 6 0x39842668101010e29e456a8e9702260e541ce8ab9156a0cd412c8383128a27c44ec8ee38fb61d7a74bcad5099a040404580691d8a2af43c2833d15a20e0c5e68d649b97021c53c808b00d221e4420839b1dc5227e44f899b15b2019403485f50bf61a6a44fcadd13362b6440f89430dbe021c032808b00d2177c79c8e971572227c0648f3f02e20d446e586469e7f19244a1899b15b21b7c40f85df0202176c05480a7147e29e45db84a10936191c2e283c1078a3a9c23e8ae1158238562188f34913f250c4cd8ad915ba1b7c40f85df1e72176c0438065011601a479f810d1036385444f81709c2b385440d4f3f903e177c0438a79011601a4089881f1daa177a74bc9431e72266c56c86df103e177c0438a79011601a474b8ee29e7b076c79dc32108bd3ce636f899b15b22b7405580a700ca01a4324869b0dfe21f45708ac108623cde3ea8e8b10d93cd619a8f291b7138562518e149e6722144204e6f8e0a39ba798c7b51aca3cbe754884c9deb17cc77a4f2d88463b2a795c70d0fca375a794ca1b1ca20e0a793c0ed06e13c864b689489d732f2c3ac4e77820217924cdc99b0be6250c5628eb90cea2b3473b882115aa2b8472d8a07141228a450589f113b2281450c89f70fb629d404d8a3b0e1a26843ad886d036e1a941bc88130b22164c5e44e779336179c75c8f21104a281c5048a291cee3bbc5704e7790320224033842315c210ec2188abd1582100c73b83c89e4b108c05480a7087610c455e8ac1080611f409c8f1a9e433c8440d86df0bca266c0438a790c0236a2790c4db1e413c8e06581709e43250c75c8675159a2b144cd86491cb6282c4f889d909a62b54266860115623c844068dbb1ba22ae2790c7590fb62b8278fc0dd0b6d3c763fe845e9d73266c03280690bf21a6a72cc821003a137c08985e49ba328fc53c8e011035266e4cd8add1d72209a4cdc9430dbe29d405380a5013628ec32486750cf62b3456285e91cb628145058a07143227c4504899b13b228a45708dd10bba177c266882115aa1f6c3ac875f101a1c3c4368e590b62110c35280cf1792051c0698ab09e271c0c5f28e0715a937460808ae1128619d4566867b158a396c5038a091406289449f8a290152029c789882115aa1f6c4368423087610c455e8ac11e3a100c55c847d1e360cd41cb8dd107093c7605480a7081211f41c68f1a9e2b108c4364f1395c21b7c4a18675159a19ec5628e5b140e28245018a25127e28a45028a191336176c4a1867b158a19d456685e91dde04044a1867b158a02a40538649084610ec2188abd1582100c23e8f1b021a3c5478983849e37021c53c8f19822636a478bc0c707953c5651f8a79021a0e5c55a825915aa137c5f28bb710353c4e51f8a790666204419a833d0b622ae455e80cf0812206c1ba84a304220082771c1131dab00740638e1492871b7c05580a700ca01a476a89430d261a6437f8ee31e2321ec5708ad915823c3e2188efb8faa33f24a1c6df1daa2b2477d8685159a250c56c8ae10d423bd47708ad49e1b08a41b04f0b904a3c26624886a9e0b0d4440d4ee1904e39fe5038a09145233724a1c94315c127d6772896892873bec3428acd1e0a3b8476a86df15921a844fa8ac1181e2ae440f83351be621bc5148a0912860e0c0808bf49be702a40538df2983f1c14511c7db102621ac60f89f893eb2b243508e7f07a610c46788a291446282451289d712c63c244208847103a2b543ed89f49e13117422d81db06422ac41ce8ab49cff019c0348e7e9e0f2ad43c585009e0b3bec3428acd1dc22b4476a8ac90dbe21e45708ac10d42207c21885db099a398c781cd651c9621ba780c6a113413bfe725886a9dfb1dfc4214efb8dbe3b5456e8ee115a2192477d8ad9103e2b842ed87b5099a213450d8a0913ae35947314efb9dc22b4456e8ef98c923aaa770ced51dc20194034869915ba19247758ad91def371c4134ef590422e3a779c4311bcd3bc65128a231ddf1f544364eed9d22332a775c7851dbd3b867768ee115b23b545708eeb10f62b042188ef10ef63bba778c0ab014a140426d8eef99fe2b52775cae11daa2b240328069159a1a4c76f877b1dd62b52776ced515921b7c05580a700ca01a437f86931dbe3bb43bd8ad49ddb02ac05386ff159a2b84775c7db01560294350886b145228244eb84c709f63ba62668e849dc31e147704ee794562024772c9f113dd3b8e43b86fe9dc3207c76a806500d220f443b86931dbf131c05580a50a0535e64128d790b5d3b763bd874a9dab17e476a4edb8e2e09043be874e9db310ac4364ed78f46385a607c0a9014e0e3c60748bf917e02126e2cdc510493b5603280690be61a4a716cd510dad2f6e72983829383270c4e048a790522b6244fc6df0c92022c0348ec50e0629e451f8be515aa227c5ed8ad0913f1f4c3d280ab014a213450a8a1b114e227c4e989cb0eb2182c7164ed389721712768c7a30e5d2fa65f487989d9f32bc42a4ecd89aa129a765c10107053b2674888509d8f1ed43964ec5803a05bc70a4ec385660f2274bc0a7014a182c1ca8e969d831e944014e2d9c5a1cb275fc5e719893af63d0874c9d7719244284eb9940e227c50d8eb09d6f18340a74eb5956203cc1c6814e9d670f844284eb18c923a22757c25907093ab63868ad49d57209c3da8dc49bfb))) (q (q (ReplayFast.packedGroup 6 0x3e0e5488ac50c0201340878501013215a42ed45e3969613dc5a688210f06136c5488ac516a63e247c18c5b169e3e9c4138a051432285c2f14fa795d62084562840310f63ea45a488190bde1db42f287d11f79178e5a8887f0f6a17e442785e307a61bbc23e4f83958a2a4427b8b4d1f123e445a78fa7104e281450c8a171f053e9e2018fa708f93e46410878318b53e26410878309b61804026829f0a02099c2f085db021e15a404c4f8396a21ed45488fa71f1211f227bc273158629545478ac514ae3e0c27b87230f123e9462e8b15169e0cd47db8b53104e28145058a1913e2285c49a89ef1f8a11fc240831306561f6c40188090f4215ec7c88aeb1f7621845a84fbb904e282c4f889d90fb63f1c5038a09145227bc5028a19126a0cd4436844308823eea7e3c25d0e221d6a7c8c7890c0201340f48f910a053f165628a5707a6100c20083ff06ba2d4403b821d098a213c7e0c7a10ea53ede3c48c5d169e3e9458a8335158a295c4138a051416281c50c89f1141224d44f78a291f6e2bac7e08313065611dc5a987db100620243d0852f173221ec5a485ef1f7e21945dc8b4697332d4c5618a8f10fe1b04435886d00b616140db844117313f063c48fa5162a0cd462e8b4f104e281450c89351f6e281c5048a29141627c44ec8b5318ba2a445628a571f82100c43d8fa9102e2edc26985e51f871a744d04fc196a61f6c43f886b0d3a3ba62fc8ee90bb9257e3ee87df010a257c2224fb78c0201340a5814d019e11ec1b0821d05413e667c983ca99e7207c64144f79f06325c5a784f719e62d4a768c6a119b92e665cc808499e7209c50589f113b227bc5028a1913922d2c38287db1aba093c7db8b4b0532087476844f7969e209c50589f113b22d2c5a987db1aca133467984f71f313efe3508f0a9f7b1a747854cf396a62d3c4138a07141228a46794fb786261e8c4014cf399e621aa7d4c3cb1f2611f2422c81f10893e6e2a284fa9f0709cc5488ac314aa2a3c5628a5702023e6c39187891f4a2c5419a8b5318ba2d3c7d48827140a282c5038a03143227c45048a25126a27bc514893f07060e142218441049e09747c18aeb1f5e2d447db83131f771f6c40188090f7a016c04288bd14263ee6458890117f608bc06c83609f6f11fc14c83d31f6708741ae4f838f12043c300804d021a0a7c14e8329046a026401084d71f053ea63c48c5d169e2d4c7d28b15066a04047db8827140a282c5018a1913e2289449a89ef127e0e141278fa91522295c3ed8fa71e2e11f408983130382200c1e587a110323eca7dbcfa5162a1e24300804d1f6a2d3c4138335140a280c50c8a25126a24fc1c2824f053e0a7423d821d178a053a7dac81f10853ece5db8fb189761d2a7d4c3d308ee3ea27d2c2411a4d3e6e5488b4b192e2d3c5a98fa51f36209c5028a0b143227c450b89ef1f5e2d443ed8fac9f5f100c2408f170376044a7d6c7b51006213c1898fab87a611fa7d2cb4b192e3e6c7d24fa986ba087414c4fa7837611e478c4fa5969e2d4c4138a07141228a450589f113b2281450c89f7142e1c145488ac514ae1f6c6ae8d6510da0de42668fa516a21ed4755884f1f46204c43586490c360f4c40b85d7168e0f241e58be30c793e9643d8b4908062a445628a571e2e044c0e081c9037621ac23e86a106562d1c5dc86409e2f0d3c78b4fa3909221fc7d0c86b0bf23e7e34e85da9f3701345a58c97169e2d4c3d187db1f353e663d18f989f3b134c2ed4f9b904e3e663828a05141628644f889c913de27647cbc72f10061d6c10e8313049e0a5a7cac4cd1f193e4e0dc818f03e53e4626280769f1f0a8c5f74f8d8af613ea7c5c787107d3e261e9884e9f0f1ed47c04ea19002274e75089d2908b1e2c4224f858fca2d327c1c4bb09fd3e064018f7f909e3df665689ea9ef713143a54f79810a22ec45447c98f42202a3e3c7c700ea1f227bbcf6b10c93dd62678f73925625e650889789ee31cbc39a870909653dbe50489d70eb53db619e843b076d3dae03980710f953da633d88631ecf190431e82e103262f7c03b4bf589b21dca226c1c703962fd2225c44d0126112a7b2ca1b137e199442881830dad3a967528b949a3334644eb4f63960a2da45958f61864210ac22d4f5f97a60d727aec68f0d1a01da7adc6890d1601da7acc07300ea10727abc82718821d727aac37306de067407c4f5380661d3a7a8c33d084a0e027a7c9f710253d3612c8bcf8e1a2f3a7a5c2350e993bae12c8eeb0eb1352e0218d4a9e9300bc01985c49e8f17d42e14f4584523d1473848bb942222ea7a2cc5506b93d0e24e851c9e83182c5ad4ca98eb232a43964f3f805e00cc2e34f398f56371278dc33706b93bae5e683809d730c844054e978e5a2e265c489ca9c03286c4264dcb947e29e47004c858c163baa4ceca091339266e51287d51909252650489ca913f266c56c85ff113d238650488e0913f2b8436f894313362b6444f881f0bb613342ef867b014e0294044808700ce019451f8a7900d2372c560844f08623a5c42d894910863c6c40d87030ec63bbc3ea8ad51d7228aa78dc0c91b52053c07e834706922dfc01084a10c8d252657081011e360e0c4a4896d145e398460c8ad49e370cd419e8ab9157a0e5478d4e978dbe250c4cd8ad9103e227c2ef85db1b962b042188841107a) (ReplayFast.packedGroup 6 0xa2646288210512281c4eb8b4e940f207c46249ef940e282451487d51e29231646289ee996f3a8c43649d796a6108c4eb48c5918a32da50bc773049e37ba462c8c513df0a245a984231df62d3a462c28908d23e4446249d799fe2d32462cb4d05122d4c3ed88c5169e272e2118cfc918b2d34144846916a6108c22982731586295443c8b510fb621b45148a271456282450c89f11396275c50b89ef118a2d2c3c38c5c918b1f6c6ae87050f6a2ff46b2825f0e5a213c16388c493cb27c44f24fa189b63e827dcc1bb0bc93e862fc84f89f3f11044364f998bde37227bfc04d029d35564108d54926f282449b4f759042206a78cc23f0e99320e50289e19432278260dc81d18b52fee0c78480917b207464148b19aae1fac04288bd142622c45fd8c1a9dd313143a94ebd90523a167c18a04917722ec0424e7785aa0aca6abc66519e70fcc4284c1b909e21341f983f10cc6018a5f1c2f905ee0e025ccc44313ef1a9c43749d981b20fcc1af49c983120d7a4bacd0513d922de03189b7116d24fe406872c926b067c37c48e38c9e2d1a27bc37d024512967bf8800851b04041c2428989ee0e2c58a8399169e0cd41cb84a516a6209c5028a19142e24d45cc8a03144a24fc5038a0914520a345a6878309b620845f182891f42238a144c32906560a243b988190e3e3b0a471caeb169217bc4108ac513ee20643b9824f1f7a39dc1c2428d91c6205c5f1827309ee0e645a7839707162c542528b53066a2b144138a051416281c50c89f11412272450b893513de27645148b9912ea2d2c3c4828d0906306c4fb428d902a0c4c1468ebc98372a440f3886b0d3a3c6477449758e0a35946ae8fd304be1cb42458974976f1c145a548e397c609cc27b8399169e0e5c1c58b15094a2d4c19a8827140a282c5038a1913e2282450b893513b228a46798b9911c617e460d48e396a6209c5018a25127e281c5048a29141627c44ec833511c63ee25ccc3d308062d4442787b516961e247e248e388a62bac5a98b491f7e2d1c4138a051432281c5048a29141627c44ec8fc7141a270c47189ef13922a445618a55151e2b1452b8d57169636745a88fbb10da0c4c1be848313ee073c5db84891731355e5618a8f1ee933ce27b8399169e2d4c5f188270bce281c5048a29141627c44ec8c1b9d0a13347cf886a918b122c4624be38faa2d4a5ccc1270246012c06888ab111b223400649f79f32120a4bac453158629547e98bfd0e5a08ac462c80310020c8c2958931096626dc4ba44a5894a2d2c3c484f707322d3c1c58b15104e281c5048a2908e60e5c575845304e6355c4628815102e20841e583c9169a2d4c5cc8a91158a295c43d8b490bde3efc5a38be310d61a7431e885717720b443a648c589ee0e645a7839715d60e2c58a84a516961e246ab833504e633cc5a68b53169e209c5018a25127e281c5048a29141627c44ec8a05143227dc19a845315862a3c5cc887b16923ee412f89a118361c3435386a50eb2021424a88c5099e25844c04fb9870a1d7c08084cd10d61a742f24b9996a62d3c4138a0b13e227647e38a07141228a44f78a05143224d450b8335158629545478b511f7621b41758b990f7a3ee41918a1312592e665a8880117322132679c78909b61c5c3b9824f19e53ee63de8fb89fc3193c7444d579fc2355a7efc7e516a5355e3e88b530fca355c5a644a5894a13dc1cc838b162a09cc4108b4d1fc62d4c5a78827140e28245148a0b13e227644f78a05143227242298ac3151e3f7c43d8b491eeb1e8c7ba4fe3894a3f865a988211f092ec61918063176224b27d1c063096622cc4b9ca0112e512967d184f707322d3c1c58b15104e281c5048a29141627c44ec89ef140a28644e48473066a0e5c575845304e62a445618a8f14ae2d4c3ea8fdf10f62d242f78fbf168e1e8c7de8f75169a136c67985e5049e3c5c3b98113094a07043234f759aba097c7ba8d649fbf2d3c5a887b510023aac5ccc52d17313f7617582e907013e8e3c18b4d09ee0e645a7838b162a209c5038a091452282c4f889d913de281450c89c908a609cc5618a8f1f462d245a98d5d1aca1f6c12f87a31eeb1c145fe872d10062004115848b064616047ba4fa390f62d4c5a88d650fb613347d14fdb81260aca7ecc3d307913f5e1e98fd5819e0d7a4b8ca1312e13f4e3d087b516a23f46201886099b31e2c66c4ebd9d7a200a7e7c0c3032203f27e6c04d02893f2e1e4830505653f2616882b29f6f085410983c89f5f013430b814c9f5b193c4264fa984ce15c43fb4f8999ea213a7c1ca19142e213a2f1c2d1079113de27b8b4d09b61e0c41085e30e2e3e9462e87730eda2c545a7824f0fa20cd4679c8271406289449f8385020217842f285e71f7a2d4a2f1c4f7169a136c41085e319e62d3c5a98f830bc217942f3869d1cd13e0e2f18cf3169e2b1454884f7169a1e0c5a98b4b1042136c52b8f8906523e0c7d78b51104e28145058a1913e2285c4f787d51f593e2626d8783104211fc2428f8907fa10041ff81bb022607cc00d85f90496176c14c86b704ce02622f1c4f7169a136c3c188210bc6316c5a785e10bca179c34e8825140e282451489a116a5178e2f18477065213dc5a688210f06136c54881011f222d3c7c188271406289449f8f17022607041e5881906661dcc7d3c24f0709)) (q (ReplayFast.packedGroup 6 0x219a83fc43b200d41f62d98361095208746cf48db9126236a83dce4520f341d45ba5077914a28ba83acaa908760964839ce53200d41c658e906f84b2401a836c32108b541ae1cd8846a0d328a45138a2f126e24a4452906786be0edc4eb845d02f202c40d2815f01c62344475506588760e0a511c70d1445418e38b8779103a1db2830c70d20bf1dec5bb505d81e2172282dc82920b3280c6238aa8a0af1c5c6b54de988560f546f48f1aa0ab0c644045053887e10f45da505181c6224c469504da09a2aa2827cb7704b22eba826ca29067a23c2825c15b175141263079032a08f23444595045884a2d12821c0a3013e1b6a820c33512a12b265648019002a005c4ca5021a042281281fc3d5207b0c84508503b8e1a2daa81cc4b5001a25da81bd00d133140d619b8950a0670e6c4205031945240be38388f0a05b249c4ef8db50f3140ae44888eaa053236445f502392a2289a80ed0232039409e0ee9025913223e2811c33720431c1c4a8501f801a260280eca271551406e19b8c5f1a6a25441b08f1b0e121c2c06f80d707ba2eac6e690198cba405e25885aea02b1c344a850139122261a808c8f303b9403e499900d8e0e38ea805c8e91715402636b8d410cba2ed2519c3d51465401e19e8380a00b2d943278b5aa00715a42b98500a0033fcc25185e09fff160c2c08bb49ffb03d420883709ff72da43278b5e9ff30c24186821a9fef09a43bb4ff58ae615bc2534ff3808a01042f04ff195522b9a7f7c1db0db1356e3868d5a9e9f2aa47a74f919f223fb63d58b709fd72ddc7f4c7d30f2d3f9e0e281709f23368c5b84f538e0e3b1a7a7ccf1164937f64d38da38e0e1cb2556c0311ea52aa621d886e954b10ec1da4aa196e22c3c6fe8b76953b130c27d4a998e3a1db254ac349103608441b74a9196c217bc5784a8d8b8a067c2df4a6f80360d2c5374a899d6621343da8b1a950b0f843da8a77150335a44274a7d806200bc1bb4a79808a010c3bb4a13841a284a53bc229181129be0768a3f86e60dc416e8246946f182c77e4a33866e08a41ae4a25884a116a50cc60b18ed284e168824494230cf421282590702344422d4a09844e2ff2503c3351f21280643d8da28043295c01049fd94a627f24fdca6f13f527e652f89f893e329ac4f849e794e6279a4e1ca4b138526de52189b69357299c4d549a794c6269a4d2ca471349265e5278996932b296c4ca4099947e02624c6ca3f1319262651e8988807f00b401f4035946a00d24b0c02312c127fe17e8a06809f00b40274049813a0122025c09d0095012601b8048809700dc0254099946e026200cc0190131005e00b8098802b005404c4021952200824feca8d004127ee554802093f32a6401049f1954a00824f3caad0041270e5428020936f29f401049ab954200824d3ca9d004126965408020932f2a240104995952a00824c6ca790041262653b8020811f023c010408d811a0082022c0450041010e0218020807f00fc0104035806a00824b0ca3300410246048802080830104010406392c2018a006c9610019248e4b08922920f25844834085936e021244ac9b7112926164db898892ff26dc4bf48b593ce22d244cc9e71131224e4f3889291972804465489194022242481ca011205236650088d891a3280446848ad940222b24b6ca1313092476509891c9203284c48048cf9426233a2ccca110b31246e508891a9213284448448d594222352478ca0911e1254650c8f4e8a6f286429b494d9432269a494ca1912990bee51282fa918f289446348b9944a22e2493ca2513490b364b682cc817f25b405f492592da2542472c96d11c906364e1818c9183270c46048fd938626aa104c9f10411204e4ff881291f727f440948f193f2204a477c9fb102516664ca85989197265c2cc4537931a14da17dc92705f5232649482fa859b2494166420991fa0822463c8fb04110636478818c918723bc0c640bf919602fa460c8c9017d22e646380be810b230c04248b591820212031c8b900c522ce4598062913322d4031400d9132003244ac8950019224e449800c91232244006495f8fb6257a654c70519512f2601d8bc89fcb032c7394e59803239627ddc0291f753d5e3828f5699b30e7466c4cb98f0e32e27d7c39d1f5d335e1a38cd69b4b21ec6d24109807204220eec09f03b9078604f81e083bf027c0ef40e3804e038a191c0a1064508b6014822c845f00a4117426180760982267c03d099d12d601584b4896700ac259458581461612024c0250091012e012804a81c3009c0704fe38f0a3172226c81f08993f4643c8fd09fa70e3c6934a078152281a7d2c38b1f49303e43c8c0e9b4300cc6d04da9808236a2613c821184d1636055858c81ef00bc07b40fb805e03ea07cc02f01f103f601780fc865b02a4196433181520cc20f8c0a703e107de05381f6809f00fc0274bf185722fc20f9c0a703e515d6022857482270104089426f808609ba135c04304d503fe01780fe865f02a4197424d806209320fac0a703e909b6021826c84e3010c13844cb8066132a125c0310495091e0188246849300c41244245806209127c9c0a71f253f3e0178fce9e8714ec7a14daf806636ba7e2c78710853eee382870f0e222226006822f1112284447f4f91901e0cfc116872e940f0b3c19749d783b61172462c0750841) (ReplayFast.packedGroup 6 0x1aa4329861f206540fe40f8603107a21043bc839b16c640fc59d50339596297454b833706c208945d98b8b087a0a9c3f683bd10da24964928a2ea01f2c1419b900f203b08a440f833706c228cc06e8b3b20662bba451cb67103e2c1419b901d16c2437c57780dd155228a44ce89371d7e16c432488a2a1cb1de4871c7db16c5437e40f8603107a1de483a8b62914733a41af4159866e16640ac8a7115562b7c5878b5316be163c32588a316f617a44148a051416283462f8d35129a254477289c11b8616c42d790890e06037c06b849121be1a7c35190e116e2438c6ea871511262eac47c8dcd03ba14ac36e50e389522b7c5558a71043a087c3a88bab11221e846e688bf0a561f6440050e18452406a86fc4910c5614946e687151755228e5a9864b0b1e2c3c45190c916e1436e1898808a107207c301883d10821de41cd908316ed228e40f833704520c5457c860310820e6c5a2842514660f5469a896520d9056619b85991146056482c86a10d4e1a945a38a5915262b1c2f48829140a280c5068c5f1a6a311c4e090cf171622fc45d88f321b6254484490dd1b8616bc2d8849101be035c5d988910a56080436e8dd503b94376330865d1765422619b9088a1b72d1c2f48ac71526296419b85910b26224410f8dd506c23c6c06f80dd0b460f740ee8bb321b3160c36e50d786c2432e40685a50e61422e105826a82b3056455486a1168e2d6c84590caa1ab124425a50d3903e180c41e877916b243463ed8b94a19f10f4866c7ed10d9431610f82251c09422e40f86a10d3a0cdc8458aed0c0621042ef839b02022ce464dc43b0706326c519508b8452207c06e836112722f2c2ff8e450bb62d642668d6498ab31541b04c6598c616da18ac0dd18ca370a0acca27129a28a419b908b169e29a45518ad716b6163c32586a111e218b4315815702b6056424c8a27129a28bc6da87150a16143c3c8888d175637345c583dd044a0c54166508ba1161a84862508ba11643165a390c521972d5c864c81f0bfe3312863c5910b262eaa862c3370e0e4312819c603206543161148a29144e254449b894921871cc42d28360a11742ac845509d907a210484e839b15e21de483a8af2a13b41d485d508b903e28a44ce908b0bfe0cdc41e8841213a163c3258a231b8642ec1cd8af10ef22bca85dcb3d0ef22cfa84ecb4b0ef241d45a6508b945e22945148de99ca224dc19b8de8a09f163c3258db491472c0c3508b010c96163c4514dc38bd6370a451ca7f148a2acc19b8aa91452289c4788929129a426c38a8db50c5a18ac0ab815b02b2142c2878891116622fc1ee843d076916668458599160a2d8458c8229066e228c5b28827140a1c1c84e48a38bea0cdc582822916d21c1c73e8941144e2aa421d83830f5b1a740808d1c8b33422c827859916362c5c3508afb21762c7c4138707156e2a0c524859b140a280c6958c4710de21ac21f843d0fd622fc4b988a30016088439787310f5a12ca451c94d218220441a283b311462242860d09b12a242fe2cb8890a17b10ac68450bb8d4217d440f89a11452394419e843b0706401c08082590bc2136c58e50b98aba2ed285bc731171614cc5d950b59a6a0d84067894d0b8639f4324880d0c59429e13a90068b33413c8458599160e2c0c35090a7161617d485a8e45161142d640f85f50e0e0cdc3f2886b145239447248759099a1784859c10120c9429e3509059a0b2209a2ccd04f21160cdc2cc90a70d3a1a845ab8b5b0e0e08a42fa881f0bb6133473e89d51c0e42c677a8b58a15f17d4856c81f1079429e2cc90a7215708a465050a995a62a7c5da50a796da17d440f883d0efe429683a8b6a8b330cdc2cd8e8f0d422d5c52c8ac70e0e08a44138a051a5634d44a8872f0e620d741b080b50f5a1ebc24783df0b32373284fc2291cf9413e845904f16bd42762f98e7ca09f2c8c5878b71213a2dec2fa881f107a0cdc11487071cfa27543bf904e9cfb34ac69a87311cfa0d8284ec33716e22c3c1148adf14e2166c4138a051a5634d41ae83df07ba1c1c84d872f0e621eb47d1508ba10e422c34e909f16d22a5c52e8acb160a2d545b28b190d521aac77a909d16c5427e845869d210e427c3508b5b1dea2d64851c7e52143209c6d58a02a13f422c34e908716f629c45558adf161e2d7c591869f0d463bd45bb909d904e28148488a0aa1371c4c84cc59512a142465e583370e1a25442cb859521221d6c3f488bf11220aa410f8208a123095c1298b8ca117421c8458a7316f62b845be8b23066e209c5028d35098e17cc84885c5168a033c1ea835ea12717dc2df508ba10e422c5b290931dc22d8a845d08721162de484990959dc22dd2849c77b19f64262845d08b163e424c7708b1ca1271dec5548a291a1a20a42f385ef15ca131c61384db0b8a04b427f5091898e17cc2df868d1eba31bc3e28860a117422c66e8a291a1a209c83a8b0aa117422c84890932129426638b886b212f1f446aa50958bce3d2419b8ad5134228a449b84c70b7e17147ae80cf0f8a0d8410e8752a123422c4d08a291a1a4244849c7171dea309c6aa857703921afa848c82916e5423e3a7874b05be0912846d06d1615422e4d08a291a1a1dec4138b72a10342042e1508987ba08941ae50878bea421640f8cc4a10740fc5a250818b7e033c3a1835f07a6)))) (q (q (q (ReplayFast.packedGroup 6 0x298c88cc7850ea537a630c850710d628a45138929145e22946f4893721fa0cdc615911907a63c6c1af83b70452087c06b80dd02be23ac47688e711e6077488f8415223629d4890d10d1121446e1148a29126e43f419b8c2b14563b94890821f045208745148937066e30ac0198a3514c622442c888f122361c0c3a85121a2262ee442f511f945a270455f88990cba1b5c2f3881f21394466283886b145228bc4528de9126e43f419b8c2b1292218c4308649113e43cc88d911906c1447630b8e44a23303743d08a2d138228a44a491190e6a16ac2589043204e1b5a88dca29126e43f419b8c2b045244663d08a2b1dca444c016803314c6445e400857b0f0a44562ff8502a2271e846ce8a9b159e4446401880106323ffa879c7a114a62ee43e290f31679443e22d90a71e3544362c8871311e1141e3ea8506a21703744eb8d4306bd402e40f86030bbe176c087810d02e2191c552c56d09421472283cb95148e2ad430c8ab3148a29fc55286a70d3a3d9c5dc82b70a0e2bfc6ce8b070cfe31bc43087070f4228a44a489370e5e43f480545078856141c4364aa58faa2a92650c42b0a0e21ba552c33710d6289c4948aa5087e32841ee82a507693286552843f10d628bc452910719422bfa7b4c5ff1c89328655a8a471b3a2c1c4358a29126e43f45158ee5066e3da4650510787aa075422e4aa590d6289c4948337220e0f741528aa4a2130f745238ab5066e08ac15d8b07076a36742158afe8a6f04046054507945224dc87e8a2712520cdc21583d516fe0edc1da8f1b06be02c40fe815f11d623b44818891113208bc257865d0a0e1edc2c18536a20f21ac5148937148e2ad487e900b1e360f5457f8d9d19422c1a87ec33707be40be06f835ea01728ac7728a27125228a449b8949148a2acc19b86191ed22bfc21583d506be0edc1da80d703fa057c47588ed120622646ff822e9ed329fc5238a45156a2acc6ce8b07044643d46e690c7205d2dfe51788a5144e24a45148937066e10ac1ea83b7076a0d7c22d80b102be0b9c805459982b216645bf8f6916f9428600c801500853da687e869d1ed24282882c35f02f60eda7b4cb510fca3da2850d0a116f140868828713204144163cc85290f3d43f682c8b78a1d3131c2e34f699dea2dd25bfc3a916fe29cc5708b0f16a62dec33d886310be3d9c1e982e1127a2dc46ce90e908392dfe5bf8f69169d43d63db8583100142de11487051ce21fc485b506983ba1b627b4cb01151e2b0c52b8ac520d21a7435386a5104e3d9c5028a0f177234ac69a8929114a3da459b84151b3a21845a587a121e708a470b4f69866e10ac1ea90f496ff43cc33d886310be0b8479f83a921fa268434e8f690c8218f4034808b16fe440e7a185c6927b08a449e8f1aa2031e842548734a1ff08a439a50fd8cf6218c1e98f3f066e18645149067126e326c5a08f1b15b236741148b6ca1e719ec43183d3066e2c2c87990f7993628a266dc41718de2f7c2a4864519b6171a879c67b1e7e2ad47e18f66993724dc686835f1052033c2f385c28b3305642cc8b51161a2df4879869d0d4e1a9440f85f5215e347408090f719362dbc3bc90fba1a22dd264dca6d15b62a9c19b822919362d0c8248af708762e541c189411a6a39f41b087090e1603444468d4499370cdc64d50f7866e28a47289064a1e743cc5b7908716a1419e51788a5144e24a45148937066e10ac1ea9066a1e742ac5864f6180c626c4337459987521664570903116a5166619b86190b322b1452b8b0115862a3c834869d0d4e1a947b3867f177243cc5a58d9d0f8a2cdc21583d521ee3d84436896712ca24dc494835f076e0ed4058817b21f30bcc67150f787aa0cdc5148a27145e24dc49488a521eb0d7c1db845b13ae11740588179062e038c46888bea1e743cc51490de9ec3295c562886107a631bc7b08b369ecf218c7b3885ea1e708a4878c949126e3c6c1e9886121df1e8470b506994ae2b1419b861921562d2c6ce8b3708560f54834886e8b330cdc1d4867b10c6217c170903100d23d1c2cc8b7f1b9d43a60c9819d0c8a171c819c56f1e8540c633d886310be0b8479f8f691146067403b8bdf0c8a336e0618fe6914719ec7a3459985c20f4c79f85f51e8e16fc067819d0a92107403b835f1be6336a0acc59902b22c8c58a8b1911462c7c2f48829162a2c6458b864b0b1e1a845028a03129a311c316862b10de21ac1d9879312a1228e58a8b19162e228c8648b1a9d7f207c2f385eb107a2104572877f07360cf458e8b1304b2395a451c33d0d422aa42c7903082b316640ac88a316ca24f475f500f941e209a75fcb49160a2d5475f8b610b1e2b2c52e8a9716d20cdc80790330d521aac8748361043a209c5028a0b18be42442da8b63095243b63bd8d9ea1d32d545a4858f1596297454b833701ae34145148827140a43a44a850eb8e1e1c445c650e98d561aa484d90218e2a223481050339d1e2da2807cb0521122b2c52e8a9716d2194c32b8bb3104e280c8078c470d521aac810d0cf1715403e5658a9716d2280c623886f10d610fc21e87eb17153afe2c783372042209a451c59902b22d245aa858f160a2da419b881f1146403c5b0903f15de037475f9033126638ec3868b630ef23272819c58f206616c44cc90e7988e437e3ea8b94a0670cdc1af83df0d56) (ReplayFast.packedGroup 6 0x9e658683370c3209e45bc9009168610ac1ea90b714662dbc40f8603107a1de481e8b74a16f34d480dc81f0c061242804c619161a09e46698b7889232504513838310de0404645427995b62a9c2f48829140a34d413c8b43085612446ea427994da2b6c2298aa7022a402421d8278a01317a44148a051a6a422487e8a0d1382280c623821f0922448421f843d10d2402203fc59900fe05626f4c0df01ae37344598bab115a094c676c04904f901fe03f8b0f19da2dec19b901b216e2be46f48b4521b30f5488550b7961e33b45bd8cd3216e2d12662c617198942de1ea908316e228cc69a8965208b0c84512501b961e33b480d8b7aa04338ec4e3872ea0370cdc8228de995c229cc6ce8cd31b322dc457c87a1045203741b087071b6533b65708adf155629c453983370c3217a44148a05141e317c69a892921ae229487e908916e236745a283d51baa0d7c10f80d71bd233b4883815f076d37a647588ed1122226432e84aa99db17a44148a0515c229cc56f8aab14e2435c5b88d9d208908263008cec80ff01fc19b86191bd2114c80d9137041217a44148a051416280c5068d3513c2332462389c1185643f48448f1b06c2035c06e90b7226244cc13c843f087a0eac80486a510d222ec8108dcca01317a487881dd201109e619b85e91052281469a836101ba035c84490fd185628344e08a03188e282c664892910da21bc35386a504f222ec5c588f31b9a43740ee90d884f30bb417982f704f20ef40af88eb115a012285bc3371a6a30ac6a290d7006e00ec13e4d45813a028414042098876442489b83370c3208242f385eb1a8a21bc436869d0d4e1a9489285db099a136c5b990f30e0a0f7c1ee90b7180d449641090e18fb62dca85bcad7154629a42ed913d09b625045b98d2b216d35162f38a29144e24dc72883610b3e25443828b731042136c76585e0841344dc89c886f10da1a7435286a715b229ac19b8d4521c224cc4a58209056e0f745dc83b702a21902104d0e1127224ec634893312962e848848ad7154629a419b8619227a16c440685910b2608241ef83b505e622fc15488908413449417982f7041244b289ecad71546035c06e9028a1c32b5c551833706c2035c06e90e1128240a2897c2ed05ee09ea870d10915ae2a8c56c8a6b14d234ac89790e09a8b2b5c5518a69066e1924330865d0c8205446a2893312960edc1de83dd22770bcc5da4d4595ae2a8c53490891a8944e68848ad715462b645358a69066e28a45138949126e43848978360a26f18640148229043e089488485e91052281469a90fd226244cc89ad121092210fc21e87eb223717a44148a0518be446a899ca3514ea367454d44918bd220a45018c4710de1a94353886d140a34d487e892918be087c0148337092208940148d45a1ba3512898ca3d013636745674491a22644b42c885af09222542896c893112223b445f815f225944265358ad91b3a2db280dc33715662ad45228a4714fe2c2c6ce85e9160e20a45028d2b1a6a44241b0901b225f20342d287330f423662884c5e9105228144948ab5148e36745838a7f148a2acc88482230faa4482896c2f3077944ae2db90c709623732894c3d302a20eda892c8bb1716373486e84b10b6d44862f48829140a34d487e8a03188e317c435886d0d4e1a9421e911b917622fc5c58dcd21ba12ac88988909bd301fc30c8de921bd435e69a8d2b0bd20cdc11490d72035444e2c980d71c8d12ae2c884ab0b5d43ce19b8aa315ae43cc4998ba112960e0c81480b7076d43ce19b90fd06be035c5518ad7205243cc4a0502987062f8c8148108a1e724a41db90f9076943c647988f5117643746f9c05b0da937a65148d0d1bd2396c5a04de9945224dc87e8337185628bc4528a271252343421583d5220e0edc1da8f1b06be07f406b8e5b02be2a8c283d12111d501fe3ea807e882b1f6c59f407f8a0e01fc3538415172a0cdc5148a2b129224dc7728c2b21fa422478d83d307aa218c430889f21e637a488d91129bd343c45144415972a141c1128229005201fc35286a70d3a0cdc5148a27145624dc4948ee521fa37a420a911b2226227c43183d30c8205446f983b6a2471a046cd511b8f4228d451e9110882b218442f83d3082a227c1af8bb901ba445e6698a429bd328a449b8949043e00a419b8de9087a10ac5298ac1157e2a2c45f8f6721e621841e9835f01ae44826f4ca29129237a488b8a53158243cc7b35117945e229484ec3d520d937a6514893721fa289c4948e51066e186443083d306be0edc06b80dd02be23ac46c85ab82120e0a03fc507066e21ac5148a27145e252449b88a5185642246f4807900fe10fc88391171e360d841e980dd10c6218444f87a121e616ac88d8d9d1486207c301909ca2372bc4669c39b103e334a2d5c72f0e6a20342d5901aa22f10fc4358a29066e289c4948e51043a08a4892911b222e448c4315117845221ac5148a2b1dca392444f87a1225236740168033222d44a63d0880304ea17fc6ad91279c8a2daa88dc85f113e446a892c21f145e2294883807f00f228a449b908921fa0cdc6158a2d1382289c494894915824494879886307a644341af83b701ae069444888b30cba160c36c5125944e24a45148e51066e2184891c3d3076e447e0d683829bd310ec6f4511b90c2217c20a8bb90066)) (q (ReplayFast.packedGroup 6 0x447c5dd8a1b142a24dc4a58c4718560d7c53b83b7076a21b443780b10d4e057c47588d101c61f943ca88f1119600148b08acf15a61de48574bbb9d66192419b83e1103e17d47a38491019e2eea882c33707c2441288fc619066e0f8488f8a1b142a24dc686894b188e30ac1af83b7076a21b443780b10d4e057c47588d101c61e5447888cb000a458456b91418bde20a288fc619066e0f8475986490cc6453c8b2886f1452289c49b8e51125230ac1db911f2281459675991650d86245c53451659d661b0c8ad915f10522a8a80dd15d066e0f8480d91059aae286c50a89371296441280dcac314aa186419b83e1203621bc5148a27126e3944656892907063acc1db81ad0cc6450280dca8f1586295430c833722be4584656901b15d5458e6ab8d6913b1458635286a7066e0f848af8a1b142a24dc4a58c4706be0edc1da886d01a243e28afc6a50d4e0cdc1f08eb3109e198c6178bb317161fb44368a29144e24dc4949141076d30be19b8c2ea08f411c071515d9586295430c8b4f104e456e19b83e1140a280c6568d351252311c7598d57076e21bc33186a7228145565d99155171545660678f46a2af1fac45d51558d4a12ac02d8663204e1b6a02bc027004a015c0925153898e1d4a8a8c4c70b89453e19b83e115ae2b0c49e8acf229220a45028d35229b0d7c06790e8a29724ec6918124a293179c5c051479e36422410f8ba8a28b13042df5141866e42241af8899016223b40af4c7598ea422275fc07f1d7e2da458790838cbe3acc50d8d0d126e0cdc1f08e5b06be29dc5bd80dd16e2420c57c50bd8e061e143a74ebf80fe10ec75f8b05228242f419b83e1228a21bc80e8a28a28b0cdc1f081b1076e253c80ec93706be29dc80e50bd960a18648a28acb14ba0cdc1f087ed217a21b28a2cb051596297454b8619066e0f848a18ce5217b28a45138937195a24a487e90891d660edc33390bd11ce37328a1c33707c222d445d88ed22863acc42786670cd23734617d089057e30bc4995143866e286c50a8937129642f41db5141866e0f848998a05140632b44948c47109e1e3e1da878f10d944ce4138b649d7f0cdc1f0865f1d6628544a58c47076e0ed4436886f05e6166475f8a1b07c224dc19b835f0b3e1e544784ebf8cbe3acc50a8c4710de1a94353886d07c20cdc4a583b505e60edc50f89c1143624dc4ce8cad0c3232f48058ebf156629fc45a8b8b11da057c06f83630b6207f48964ebf933a402c43786a710da0bcc49b83371e3643f4844835f043e037480d8ebe8b331a94353865f1d66286c68685991cb62c2a2ccc65f1d66286c49b861907c216642f48aa315ae2e2c47490bd866e43f41af80d702bd402e2c980d70b61166632f8eb31436267465e8a1f138228546238d0d126e0cdc1f08e5b1e3643f4844835f15462b5c10f80d70b313cee5e588ee9d7f2abc53d85989be70cdc1f08a05140632b469a8eb3109e422478d90fd06be14d410f80d719d7168c459889119b71c4c71d459982b212ae3528df282b322ec2558b8a80ff0ea40ac807f1646292c55c8b210b322c5433d90311ece2c7c34e8cdb217a2c4a66dc67b10be218c66d8f668b332c8458c8afb22662c7c21d8f3b10de28a45158a2d145e25247288ee5138222942cc8b131d7e402c57281db19d61b5a89cc81d0eed402e40f8603107a0cf41c082590efe2c722cccab9149636642cc87a10faa429c4014f3b8d3a44e4589900b15ca076c79d8963190e17fc722913f8fb62c72805cab914963d9c340867f0752402a89ec10117b544e655c8a4b0d3a3d9c5dc82b70d4e2adc5418a491b32334c3d08ae50faa17ac4368a29145625244708ee50b322004888880304ee1b3406d8128a26f3bc44b1513590c621843e28bb8a2672c6487bc5e9207f10ec81f50f384b22c72877c0af070540fe4148ef1140540262f488bb17164374804912d1c8d402606d80d309573734255888c9c831c2c384888c8b332ae45258d9d163643bc6cc407f82b20ea419b807f16d22d9c52f8acd0b322d2433d903110c63d9c5b283d30d3a43dc4d0459996d22c145658a97066e18642cc8b3b07aa39048048a3306be40765b080dd207e2bba804c3d508560cdc499894b188e0edc1da886d10de06c41798563137334044dc86ac9c832da4582859916760f545b283a91a0a259c7b14599959a297c6ce8b61045216646cc87a10e0e1cbc4e88c7d203916665668a5f1b3a2d841148acb152e0cdc5b28827140a280c69a8ba1188e0d8406b80dd087621bc4368563205209e60da838280ff05642cc807f161a2df413c8af720122de406e8a6d15b62a9c19b8e4106be24cc49d894b188e31a4879821f044a2aa435386a522622e2c21e83b505e621b2898d0dd1b8644b62c88593111943ce06e83370c3240245bc8e4106be24ec6918933188e252c2f58adb154e10ec1db83b510de21b40d882f30d3a1a9440f8b8b11d243cc0918101224317fc2ef50f38362075c363815f0b260c52720d0f3087608a45b791211c814496254874ea2431de45ba90738fb60964839886ca1e7037419b8361127631a44998c4717420f741ef85eb14da2b6c553843b10de21b435386a507060e045f1810304a243c645d8b8b117e22446e690dd0955402606e85eb14da2b6c55383370c3220a45028d3521fa42241b0821f2269) (ReplayFast.packedGroup 6 0x2d3c514893721fa0cdc8d18af51452394419b8208a3472b5c5518a69145224dc4ce80dd0bd60d8410e822916da1c5c8b984a923431dec3a751738b6e16cc32e90c4a0b30ea482c869d0d42465c5bc917316b5082641090b3041146263289188a33f1c1c5b650258dae1b540d381dd0b0640928ced07516e53c360678f0ca33710ac8ccc3d513ad465e67d90dea32b209c5bc51938a6a3d8282cd0df20b22c2c5148e51066e10ec83a838316e646460808c26a31f1b6c2c18f60a31b1c4c4a8518b927a43fc1e98e0aa313055c31650f98e2e43e28c3c7e516e946168bd8644a307071432250699ffe41a28c0c1dd116a23e28bfcf430c8945f636d852d0dad45ee0c880c301ed45e62fb9170a2ef09645b95175900220241628322a2e717cc8b8c67b0b7e170c320863d22df0644061817122b3127429d91588f2b02e405b89510f2a0ef28b6c49d0a7603c4074817122b3025428e49c9866e27228a6c8210bbd43e63bd8d54a1b30cdc1af83b7076a035c0d890f893930f7c4e44ffb877a0edc15e82f321ba2e2a6efc53517652eee41082089513087c1b048a1866e0f7c6ef450d866e436203fc82917a643f2002c07f000a2c8c57d8b191ff62c542868b170c9e22848a68a29144e394454448a1963e33ec8a6450d800a01fc5918ffb162a2adc5418a4916322bec30c9159177628a45138e511c9232b449489e11512198c332833d087645ac5d98dcd11ce22841c19007020a040c617825104aa0edc5d58b8b10961c4c3f5850d0f2d228619e843b22d62b9430788a0a2d70f8c42782bf07692286572843b0cca198c55b8a491b9a239c4508841103a3cac58e48a1867a0e6c1c18b13185e228282ac7e320a9453e21f843d17152a2665690af0876401c12c8b1d0ef22a225ddc00500fe2c8c7fd8b1522b22eec55486490d3a453a5ddcffb162a2eec50d8e5122d62aa2504c7c1141145ae34e8d1d0202419619e9064a2c710ac8414bbb95522eec5ca5159800a45645148d0d104e2c7a8acc00500fe4564591516190de10f421f8851109a1b5425583e30a5e2ed21dcc3b507720d140af515f8c1a2e028accb1f1ff62c545548afb0d3a0cf421d8ef5163a2e9612c8ba5104d453658b8b19203b1a845544bbb90a221341f183e517753fee7fd8b1f08764074656881f067a17fc248508387b6275a80ecb1915f63fec58f843b0cbe2adc5418a4910a221341f183e5203a17ac841886f145228b44ce8e5113821b5c36a852f1b9a0cf41c19007022e094486385b0a1cb2ae400a8019002e270a841cb1915f63fec58f901d0bd6197c42883e507c6213421d8ab71506292435386a5067a2eec4368a29133a39441c190070206094412a815897772c6435286a7156e2a0c5248bbaa03b2b9432f8ccb19a62c4a7fdcb190cbe2adc5418a491cb617a45028a03141a32b462389c110a2213425583e307ca3fec436886f0d4e2eee3f68bba9ff72adc5418a49087e10f45ddcb8b0f622eca002c07f000a2eec587901d16a63fec7598a1b126e29dc5b889af210e2dea80ed08316d1238e32f88e29777001403f8bbb160a2c0c21d8e6e9777001419b807f07c22eec5aa843b203a24cc63e894b188e28841db886f0c3e3aca80ec43b229240745a4833707c20d7c53b80cf16c2453450a8c4710da4394857514d9d6619247a3501d96aa0cdc1f086551d66407450d514996aa2d9474883e1066e3acc41390d3940a280c4948c47076e187c4374ebf898e367a5ddc00500fe10ec8828e6f14b22a4c563915b104e2d6c5dd893318fa311c510915f10dd2eee7378ac7152629648828ebf14ee2d5c8698aed22c221bc5138cad1775434e7378bbb142a311c8695011a08612ac36b88bb030240428a1d16301a245a435084ab0daa2e2c5d9888d0a4616543154ebf866e0f8421d8e6f14b22a4c5638b470cbe3acc50a894b188e0ed4436886f19ca0bcc35391429cdf193c3508eb319ea21ba6cac65f1d66286c50a8d0d188e396c6ca886e985f06b405b815e800b3afc0028b0f066e01fc1f089af16f630bc50d893706be29dc5b880cf16a6338e3059150985f2d4c58789af16f60f847598c2f12722efc5a9860b0c9216fc2548b811c8a2dc47378b76985f192419b915906bd26be5a9833707c224f45b8916b07c224f45b88b531d6619248a483e116a624f45b883372299001675f861900fe0014582843b1596297454b833707c226bc50d8a15126e252c623835f076e21b44378ce502f602c43f681b119c526be19b83e11d66213c29a8c2f0cd605fc0c483b706be24dc4a7466b8cd622644d7516596920cdc1f0893d16c245948b5ca1b126e34341af8829019e45a62f39150a2cb2d241f0893d16c22b2c52e83371d66213c324916503120d7c8a4cc7d141e452441451658a6a19ac4d887b300c5001675f861900fe10ec00291651601459e00b89a4a2cb2914559833707c244148b2886f1452289c49b8cad12523c6c75983b5057607f433188b3120637d41175165a20a29fc559833707c21a9c35291651436285449b894b188e0d7c1db83b510da02c487c51658d4a1a9c34e910514fe291455983e11d66213c32486630d86406c4148b0b229f207c2fa90af0b7e44ee27285daa0370cdc5028a031a6a24a46238f1b076a21b4164913a9197005c4f84005a036186419b83e1220a))) (q (q (ReplayFast.packedGroup 6 0x23445af862d0b2e16542e280cf06c2087c21b8439112223dc8344f619a6a08a41b080cf16fe42d45af4b7f8cf6170a468c67b17011e461048b0f104e281469a908914163b94501859b15be2aac5388b6911a20eac1d683df13c20cdc5bf919d0c4238ec3c8843922212dfe8c98f610a4e1e6a468c20911720f7c1e98b0f104e281469a9089141a27045018d2b0b362b7c5388b69066e2dfc5b8822906c2469432688b311a2038c2cb900ca34b464c7b0853121fd2dfe17c8adf155629c45b487d716fe19345d9917188722e2a5bfc64915f2114c5be859b15c22b7c5558a7114e63d84290852d10ca1f1403b80f10b86179c21c8b7e91730f7c5878827140a34d48448a0d1382282c5e58cc91dca2b7c5558a7116d217bc45c86d70daa074c6ca82f905ea0bac888827b0f4208741148b71098e1d4438187170eb62dda45ccb6907560eb41ef8b0f104e281469a90891406282c77283370c9245c445c8b7104520d8406791a38be6170a45ccadf14e219344598aab2136460c8ce86211c761c543c88891222203440d988b8a33b27844a68633101a1e7a8c1c7d10fa643e45bb51718c920f7c4138a051a6a42246958b7d0b362b7c5388f610a62462c5b88f638be62e02104ca77000a08247b1904f16cd45b649b835ea2d3185c63b51378f7620027b1c3a910f22cec21583d5226e3d8a53bca77209f10ec8278eeea16f32b44a050798f0a1d326b4cd691d65413e1f08a27203732b44d94fd59ad20d7a78dc31d0f7a200a31fcd1d1e8e030431f4ecb87c226ca6cac0a31ffd32867ea85c296ff410c8c086da94ef082419b800514ee2c345598a7f10f22bfc21583d516fe2c04650869d0d421a9440f850d15c6180c2ef810109220e0c69a89291e4243f486c8a2f10d9328643c8aff07aa10ac53f8a4515660cdc4378a27125225341da8ca1209e2c0a650caff14fe29145598619066e0f54215886f144e24a41da8a2f114a28a449b8f1b220e0aec6504b7f841229dc58683a916fe1a743508b030cf636525bfc59b14ee00141048b0d10f22bfc2158a7f148a21bc5148a27145e24dc452919b16fe2c0c19b83d5085624a41db815b02ae0ed472b835f0406406a5bfca2f114a466c571860f066e0f542158a2712520edc0a8867b0c8a190481985be94ef082419b80051d9629dc5538adb16a241e45a1842b07aa143457b910f0d421a9c35290b7103e180c87e8b7f172a124449490d8a21f10ac1ea886f145228bc49b8e51114a443a83cd0df1452392483c869d103e17fc2ed84cd09b62dd43ed90bd84b21d7a83cd0bd15ee41e48b2c39b229320748ad50bd945a27045148937133a29b456d8aa7066e03742f588a106c20874114917316de12a48d490bd11e142ee3bf8d5494ef21e453b50b388560f54190913708b529de53b90bb145e22948998a291ca20cdc57491490d3a207c30190b30bbd452621d9148a2bb25ec267515b8c2e3bf28a4ca291ca20cdc83a83830a6e2cfa8a1d12d12a1447e5c588b521ba23e483450bb93421a7485d842b1ddd42ee40f8b950fb6447a53bc33721be28a45158a2d145e267449b8ee51382229484488a11856466c59b8abf151603742f58361043a087c114917322622cf425490bb0d4e1a945c587e315162afc3c28a770ea542ee06e893718562a2c55f899d0bd60d848b984a904522cf410e91a911e21c0c3a78a232175447e59f90118bfe2e3a802c42b0a193b2e8028ecb16ba1a847808a291ca20cdc21d838320ea04048084ecb841200147658a2f114a447c899c42b2139447e43c8a291ca20cdc59c86a108760e0c83a8101184e2cfa80dc0e3119a426c5d54ecb84120cdc80d842b07aa0c84437845b0d3a259c68e8e511d95406e002820910f2406a882c42b10dd419e2b3858ca0373c0459c5005887640147778a291ca2406a51bc81d146d406e19b83830702040412c9011984e2dd2802c43b0c3208242cd8337000a21e433d87d510da28a45159067126e3944772900515d2183c2e180cf07020d841af82751c170f4c7058802a00b0ea430581150cf6170c2df917122f637ce81986449b2b17d431e86410b8616fc8b6917a99673f9c3224a778f424442441c60b170118fe2fa8f470b7e45ec07b849b0c7e01cc6594599a30618f2104c005041221244418df316ca0f8419b8a7708762d3c6ca865f1d6628544a58c47076e0ed4436859910dd29de56b8aa314d22d94585845307c20cdc88f8b5b200a1a847378eb3087e10f450d8a15143e24dc4938c47138230241af908914ee087c0678b6d203645a4808501b819e450a6f9c20920362a5c52e8acb160a45248828b491be644ca8a4c43b229144162cd861922c916661798598a03733ec104915b14fe2914559843b10de33943538827220a0f845028cad1d66213c331901aa2b708248bb915b087639bc8ae8b46a2ef197c72d8caf1d65456e1048aa90d42447c21d882714b22b1c8ad511f887644142cd843b223d082686f8a291a1a082489950598b1e288a104d0df145224dc82c8cfb169e43f458590891ca20cdc8ce86a70d4a468c57a8209087645dc1c051a395ae2a8c5348a2b1dca28a47248937133a03742f591a306c22dcc10e8229043e45cc3ed8b6d226212a48888b8b0f42095c3a887030eb5467658591a5233946a686285a1234f160c36a51a59616) (ReplayFast.packedGroup 6 0x2e0285acb3714662d2a846cb3914662d5a834c87b20d246525c7c5f9171d41c64138b4107aa4232675cceb00fe2c8c57d90710d3a42d28b9c3e3223e37348a3c6630f76213288fc66521ef0f9442850b5903e17fc2ed84cd09b62c743ed843b216941c603f8ceb164641c457d50e792e622ca1f1c3e321af1ef44275071887621bc5148e5120e20cf48534c739aba1ed46398bfca1ab0b2442750bd87c6213a85ac86d1452392485e50a78a6e0e0a848c1db08bd3fee2f4833d070640a42c980af016e3fec7234ceb80fe2c7c58c8ceb162a43dc5915069a1ce280a830c71104a61d6a82bc31d20a31ea44014ceb80fe2c7c413807f1646280c6238ceb0d3a3bd4812d0d1163931d64b88c75176533ae4d08b2298eb089c7b849af8856275a08fc77b20ad01fe104807f161e047c5428b70823f2c3c08f8b7b16d226bc63e8a211d66192432f888316a526be587811f16f60f845b48337181231d45a9865f1b6e3acc57c8a1b144239444528fe3073626bc5a24c7587c20cdc1af80cf161e047c6718b7a935f289421290a6927b270436c411f96d245dc4d7407f841200145be811f00fd1e4645688b2823f2c3c43c8b4506420f5419b8a2512ce39442128383142204046058b7680ff08245878adf155629c45b48b7b023e2d4c4138a0500fe435c5b845a38daa06ac36e407f84122df408f893d16d22c3c5bd8827141a27045018a0b1796332450289e11a6a317c5a985e900fe31d419b8005110e114c2d1864910ae17a4587879119d641823c8c5e915be2aac53883610f22391c2db8533218937a62c18533100133ae06e8af90d3a2b7c5558a71101a163c2c88ceb20a2160c6f49024a0a32be434e86dd035607744798c6d0d5e157c2b18759204b2ddc7b0c8210c022e3a675c21f218a431c2c188f31ec1168e5be8b0f174217a403f8c7515be2aac5388337204a414406b85a319d6418671d85af0e061c342548edd16ed33ae5878adf155629c419b859110ca33ac1e987a7228d4146710835ea04b114c5d08b0f15be2aac53883370f421e4406e80d70b4633ac71d87150e26223444888f51166160c7b0c6dd03560772675c69d15be2aac538880d0b1e2d7c31e85050f3a1e5c15382a90ac605640db82788b47168c67587151c751e463918adf155629c41b0821d22e612a43c885b1101a431429290ed1fd51e4632e85a10f2124f6104800516d22c3c5bd8b53104e280c5028c5f1a6a282c7728a0d138224f45d085e900fe31d419b8887204a19247b083d306ba0d7c10f80d715be2aac5389060a04b114c56f8a71204a1b5c36a8583113223e40ee81a907053d862298af9125234d462f85e900fe31d45708adf155629c4539833710ca1e843e187c500ee07a47b080cf01ae068c0a89061055241441de506199d61b542c18dcd218e336c5d54ceb8cba33aa82fc7131121414656f8aab14e210dc21c91110fae447a7b0c5e900fe2b7c5558a71066e0d8410e9173095246a48304e0da0be1d3a49ec7230bd201fc63a8adf155629c419b80dd06c245cc8d48dbb0cba1e46459897321aa38ea08fc20916fa2c3c5bd8337104e28143c8811f0d3a464c34e820916f62c3c4138a0317420cdc49e8af90bee0e0c1c0810104b2177c4108b76927b08245bd8b69127a19ec5af86a320d124f61048b69098e045434e85c722f619045af869f0d4642d208fc20916f62c3c4138a051a6a34ac5be859b155629c419b811f15f242445b88229127a0d841ef80cf1c1a2d7c3068f611cfa056c384870b20a142461048af9104e281469a8a73066e001484888570c1a131c2e280cf01d20d8410e8751102a1c6438d8ff2a12308248af8af8823f08245878b7b104e281469a9089141a27045058cc9155629c45b483370bde22848488b7104520d848d686490dae1b540e9811f1b2a0c6414051ad904e281469a833704520d840678d2b0b8e46ae2548deca12308245bd8827140a34d45be8337000a131c84883d310b60d7c8bcc0cf0b8d42461048b69161e2dec4138a0b0bde131c5708115009e281469a88a1211228344e08ee5066e45e484881d30dae4696324918ea12329c456f8a0b141a270450284c715563d8c32486d50af616042f984fb09b642428c7c5f30b7d418671d870320c21d3a8bccb6916f617bc263811516fa166c56f8a7116be19ec2e38865019e45ec3d087c306c21904322821d0ade147438c874f22f2074c8c786d6a2f32c3c56f8aab14e22da488887d320bd22e605781088f2308245bd8005110e1e440db869d161e209c5028a0b16fa2b7c5558a7116d20ea4834917916be1a7c45c5091a1222dda8bccaf90d3a45e2834c69d04122dec5878827140a0cdc834919396e208a42f98ef51cfa462e3828b769c1b19ec706918aa0d308245b48b7b022a1a748348b5f0d3e42d658788271416281456f8aab14e222e2834c69d0cf619048bd90e891ef17dc2e148b9a1223bd45bb479184122c3c4138a0d1382282c6648a051a6a2aac5388b69066e1e4449e835f16e2033c45c84c711ee2be4806c60d0b8923de84485ef11421b5c36a81d3023e365417a82eb04fd22e61048b0f104e28143c8893d16e234d419b835f019e1924874479184122c3c4138a051a6a422450689c1129a114c5be8adf155629c45b4833707be0eb445c8af90f2218347b08b71098e)) (q (ReplayFast.packedGroup 6 0x3ca621883351e522e428f5c7070faa1cb48f4ce271a5627aa8ddc70723763b5a63ac58518ea26428f3c84f109a0fbc1f6852d235d47964a4893723c71cbc8efc80f06b936c66d88ea31c4d11c6342885f10c60b848ef80770a8a1bdc380847123c306fc0f851df833a41a28eec5250965476e8dd872ca3b32b3400b801513f12e9e1118ba6a3a70fc43e0884e9e631c2c19c895098e71ed438287db18e621ac8e9875919523cc44ea8e49005614c46958cad13da2ff442791a91002062c163806300b61b144c98584a3a71f6c639886d10d61c143da803d0abe474c4f689eb129239246568bfd0e5a35b46ae884d0916457429881fb12e22234259859306f223c28eac03d23a9474e3ed8c7310d6157c01e886d23a606dc38287b52352200445d8d01131e26048ec872d177e2874426852d0d8a16128ecc55f23af122c2674c738fb61c143da8a29144e28ac4a48e49195a3b945fe872d1ada3574639884d109e46a440182c703f614c4174818b176622dc496890506462e4411651d59766472a8e9c7db0f6a0bd41758d5d13a6200a8e8cba11c760e0c1c0870f020604145e44c6387c219541af8c630b61473e1c68d26a39b070408951cb8abe47260db8b8aa38f0e0c17a8384a3870cec1af4ccd8b8617140d08ccc975f1c345d751c18e8a1d1c2a651b58986463a8d5c017003201028a5c1ef029d449e3548d72a21f00bc01985c8a18712a42df50b58d5221aa859c58f0c5942ae06080f6a14b17b406e908d90522f4e5e9835ea1130aec1175075840208ba827cc8714293c3606e81249b4b055c0c64d9b8f4a3e024a7c87d20911e3e4a78a290f1d00960138025185230ac8a58a409af70b6419645aba09e16aa519c7b5100123ce32c865b20a516ae6758b9f14662c342d5861111e52eb663488fa91e70cdc3ea843b10da28a472883830d3a040440f85de8b570cdc5d68aff08560f544378a29126e16ac30a860715c636dc58045ab975a2bfc1ea842b066e21bc5138929076e28bc4528a291ca224dc360835f08ba033c0bd80b1034a41a458080dd03be23cc46a85aa975b17ec4d08a291ca224dc4a483370876207c65383830202343c5818bad1602163c51188f116121c1c3bc8b06975b1a146d285bf23562c1a519cb9f19d6366c5d68a3321662d0a519c61110ee1a741d48d7b146624e469a8bbf12ca44cc83a8c519dae2cf2519c877066e314435486ab20ea3c3485a858f211210ac1ea8a33213a0d7c6db8a9b159e259c4b180d71ca2311c814886ca1130cdc6158abf15162cf4114908906c2235c5c5914f01ba035c0848bdb219d3c3619b8f0d07aa0d7c06790689e1b2cf47869068a0eb21dc8424da590ee41d48574c5196724234215909d184a258c6288b589af719d437d885f10c6066420ec2e108392eb643e8bad0c2236945b78229103e21f434e8337194e334c57b843b1af60d8469a84909af7207c06780dd16a235ec2ed50738ce2170a6d2cc2516ea10ec8394bad8c222eb421d90df14522524728900704b23b5c43e9126984b20746124d9b973e33ac6cd8da5221e2d0a6d2c6111b49420634588629b4b21dc6d250758d0a42026d2ce45221e41d459f4d9b973e33ac6cd86111b4941ee86189509b4b21f483d4d9b90fa18447228bad215642925d6c87d0c221b7c3c2883d102a2ab4500868b1b352e7e5d68b0b173e2bfc2158efa973f2eb45868ceb10f62c2c53f8a47156a2acc19b86c123821a742fc91b516061aa43558da5160e470c580858f0faa1c1c3d189511c7627ac51389c71002433c6ff8b9ea38b263c2c251c390f61a1437b857b0faa1e8c7524da58bf236945238ab51401470619b8ceb23822c048e18b0713421c1c5148a2712a225246868ded0b3a20928e1c5f910f6291c55a8d9d160626842c78a29144623c4584870321f2136c410877b0ee60c343fb86b71b4a28028e0c68522ee463c58384a9237f37b48decd71134142261148337211243f41b08bb301ae46b472091bb977e23ba8dccee5100146ce01b803b153608a413e51a9814602844044cc18f8633028cacd4504522b3a36fc6df232941c6017803314ae1a142e446df814e02ac36f8700a0d31a142e14bada0e241a419b8ceb175a1a748cb8a6b15b22de48d98b6d045246d45ad91a9169e163c38387a3204146a62fc868523521bdc3ea87a31a5615ec8dbc9eb100146d633a8f66a36717e46d28ad914d628028cac0a701561bfa52dcda5001e296c33a91b10c82079c0b84ed784523b5a5d6d069175a44267339194975b0cdc67591091d1e2bd40f78613134228a44a4893723522d3c8d88b5b0b1e23c43818bad14462dcc87c84db10421dec3b9830d0fee1adc2c486fea36319d435886faa35f16140318992975b2b5c5518a6916da08a4384870b235a0cdc84490fd06c22eb46e651ad89621edc87f519d944e2682884c33719d604547478ad9009e46744378a29144e252449b85f923522d3c06e836104522db48848b5b0b1e2544511870316e643e426d88210ef61dcc280830d0b121fda8cece8f15ae2a8c53483370faa21ac5148a27129224dc4a69089114246a45a780dd1b6e0d841d683ab045244245ad858f233a18b4293850f20a546a63429177231e46ac5b651938ca616ba834cceb20d241c621d87d510da28a45178d0d114a41c28bbc5f90d0a) (q (ReplayFast.packedGroup 6 0x4400989fb14fa297c9318a05195a49547444a7da43a295c0098011001e27ec9318a0506662064036803300de00c43e6875124950cbe43d886282c3004c008800f02c2040c521832f118300841b3c5f71e910cbe0b08103148602bc05c81011182205c017802d24c6280c623832f0bfa051c2ef81ef0d3a4974529432f80260044007832f13e2498c5028d35066601ac017802d14be495c72386490c96197c4ca89fb10c60f4c1a8835f2432292c1b3814482c3230493180130022003c19789f114fa297c90e8a5706662064019802f005a00c45028a031a6a2e841c1838502c2179c2f68a4314e610c421d89fd132e07bc1a3814f13860e5c06b89a506c208a412c8a632342299a0b0c333002600440078a0317420e0c5028d3518be283c53e8a5f243a295c2c98a730876110c4cb83471386035c05f85b306c20d7c0be82c707a6402c51e80130022008c00786490a62373443188e713f619540b0521d80260044007832f13e200cc0178f490b8e179c3248685247e27ea53ec0130022003c92080130022003c19789f111820ccc92b924514062e841c18a0518be164c93691130b62292c1a38a4f084a27f490e8a7d06a227ea936c0130022003c324865f13f6218c1a8926ba4ce294a934c0130022003c3bd8789244e26aa933c43114e5497e06b835e91832304539521da4c62814656921d10992306199925f14be2304529843124d2499c1c15269902e00bc01681010206290c2fe85df0dde051a933cf21141e498a460d25f14be004c008800f10f627ec9318a05141a32b490e884d109e19241e98f3f14ae29f432a89950d623cfc52b8593102e0ccc3208151118204040819265948617f42ef521d903200cc018921ca4c7004c008800f065e498641389f0a4bf004c008800f24be49069208020a4bf495c0098011001e0cbc4f892451406311c360887f110e0d442c98a7d1c8e192443287a10faa25d436289a094fb035c0698a4b14860e3453e525d99e229ca92dcb8b24b311045f1886ca4af004c008800f065e27c4019802f0bce17a42e28020a4ab004c008800f0c92197c79f8020a4a719ec2e3411d839e0404017802d0bce04740a38a42a4a310c41c0524fa182144a926ccad0e4a2132925ca63195a34ac0098011001e1eac383884d1bfa49262d08950a48f16b41b0472598be254439285ae8e570d8439585b6a48b004c008800f065e490e41489f0a48317cc7a4523f903200cc0188829140a32b490e884ca45308a4383872f138e27445df8e3b18fa282c1b0859f1055445e4558048a14f136c5334e1d84522ab670e88269273072c0e283cc865f29cc49c8a4b068e293c007801100262ab453e832f13fa104c4fd83d32426295c40b923514be197c4288a151296311c037806b0d362aa47b6869d0d4205443208994942321f469c432f955a114c5088a470f160cba7c1d0c711fe08b2508c93914962ab453e8347149e10941e983330642116c508896714ce301672890a6955b17fc55692371272292c1c78a53002600440078393134a2ab41a38a4f084a0ccc12c8381128a2f2c3c28a631aba29ca556c93914960d1c527838f14a6109440b83331032004c008800f155a20f4531906710ee29cc4fd83db0f6a3e0c2484939802600440078c0513f6445c43c88771272290c301922900d600bc016922aa43f1c243858baa927317fc0078011002630144fd911710ee419c9098a5701ba003c0088013180a27ec88b887914a60ccc3c2878b0efe298c4d289ab04520c841b089391992487a197c06d005a00c414e82a105fe0cba91ec5ff20cd445e40b9117193948ee1ce8840a22f003c0088013180a27ec19987850f161dfc53189a5135608a488b89d11ce21e8443083d306ba0d4449c825914a63324190827aa22f484c52b8333123231f41b080dd222e294c190921f84b209ea602c0130022003c60287850efe298c4d58c7314e5301e3ed8f80980b20645568a632426295c40b8333006600b40098011001e17fc27f8843099a136c4d58705180e0374521839d07362694529822907d60964602835c980f1c140098011001e487c4d28229180d487e9098a57102e0ccc0098011001e0e741cc8a5307d60d7c49b8a1b243e192432a865f132a297c3588641239a343a540ca8106bd48e6308883ca45b1ed49165233a46616aa91bc77f14cd48d643e86111a7148ce3c387812463298c917cc73135548b6114832123ca259c22d522b829e052c0dd81f4a45320dc833c033005a01bc27f90670a05489e12c89a4a44b1dfc3b7522385f22ed2910c4b1095e2ea290fc0130022003c6658997068e36e44e1521d8f421ed43a88a62a43738ec50a521983ea06e49088640a42f15bc32252158c2e051a1a8c011001e104c2018350a42717d47a45211837e07d2907c5f10b8548361158e16a4170e54904c0f306e1481e20c841b00ed2ffe430885f0832106c5ff4d7790c2217c3a681a11aed4816205840d1eba01dc2a4885ea06340c433d886310be102c206854900ed480e2c7864b1b85480606785c2a3ff0b541e751fd968a109459a51fb87960b4c1e851f9866a1c147388f4504b2271c1f58c0117421d6c1c283810366257a8fbcb45161e0f6c81e497592ea20028fac2ef04060aaa8f9cce7079e0c1c73b51f184821d328f7c321101147b638190c30e59) (ReplayFast.packedGroup 6 0x27046958a0f11ce28f451a80130022008c00780dd01a200840ae8b9f19f2265440685951e7e3d2470e87311756192434285e7059614cc12888c714be12ac5d9838105e22e2a75ec443070606d44374e6f8f7e43fc6d6c531109901be0378eaa823702c40ae406f84520cd44138a051a6a0d7442587071c3901b6539811b00de01b267cc335146a008c4a88f310e122eac08180d1017d0bee1f890d682ff110c082838280df004c008800f00de17e40bf87830f1248c20bfc033005a004c008800f0062140c27f857b09b626ac63987db14c63f044ba406fa4aa297a036c11b1d56298c424806d006601bc01887890f9a1d4a08dc273000a29cc0098011001e27ec08d89b7001e004400989fb08060ea4229817f14be0bec9204b9f806600bc9294a4f8d4221bc316842302a20f2a4e4c5f30b890bee2f78827141a27046918a051a6a317c5018335147a008c06e90a506c20b1c52782fb0cc219744e442fb988e2e6416384ab05f622a44a98a7703ae0fda53bc04b02510bee5d08a3d146a008c86388bb03f607f42208fdd17c60bea0bfc00f0022004c4fd887b02fd293e06e85ed147a008c6dd85b3031614c44e4c3f708d722644ac417f802600440078e1b10c626543248685248a295a08dc82700220e5c0028403066a0584036802f005a280c5d0811b028a05fc23583291d8505fe008800508060584036802d00620a5c127838108463f2a08dca0317420e5c0028403066a0584036802d002200c40808383070a108c12783c9052e0bf41594005949e046c002817f148629cc0098011001e27c44fd926f1386272452d8a5f03de00bc01685fd029e0e5c5cf4a5b887628f451a80230bd220a45028a031252311c5d090a710da33947fd49c98022003c009926f138629cc21d833d005e00b401085a914be29dc1cb89c9070604042fb814a93933c8450788290bce3d222d4c00f00260044010860920e105fe0098011001e27c44fd85a9004205fc52f85f120e116a60078011002627ec93780130022003c4f885ed138629cc21d8033006231342d48b9f14ce298c3be8d9e8b5303742f6843b067a28f451a8023105228145018d35188e2e841b08aa910da33941c1838103f606d45f18103171639048a1417f94e600cc01780130022003c8a08a03188e2aa4350927e800b17fc008800f0026046c4fd926f10f229cc0bf8a4f103e21041cc800482ff293c21d833d02fe17ec008800f002621e42d4895112820e0c1c08101103e21041cc89a5181609644d545a990f21c1c3868a63184a299a179c39b1cdd05fe0bf887900260044007858f132a17ec3588a5a82ff004c008800f0042181c838411b949e0bcc08d8a4b02fe49a4535417f8236292c539817f105228146868cad0b511e3e333884c8b530cf421d8161005e00c41ba83d30f1e213a0bfccf90bce10ec19e8161005e004c008800f0062311c5d08aa907060e0434e81010bbe20841b989ab0716489a08dc6c114e610ec19e8a3d146a004c0088023001e0f848a589f11392046c1af8933126e311c5d0894b143621b45548ce507062f8c1db916b1d66213c0da88bb0a6a05fc6e6411b87c210ec19e8a3d146a16a47598dad143628547288c4712960e0c67283b7015e046c0d690288b53179c0098011001e19242d4910f004127261f0843b067a28f451a80231d7a20a45028a03195a34d44948c471d6645ac4368aa919ca434c4e4853521b219aa8a5c5fb10fa0d4c539914b073216aa8a5c84706a629cc0098011001e48ca737c02f005a452a179ca73149e10ec19e8a3d146a004c008800f14be4a0c4e18e6f07c249547598dad1436285449b8e51188e252c5cc8ce5076e0ed41798b8b11d20d7c1c1817b185d4a0e5398a4f08760cf40b08a3d146a00bc00980110046003c018926906e60dd44f8838d07a626dc2f78829140a280c6568929188e2e84428911f22d60ed45cc8ce50702198c6e682ef1175118e1b9846306e94a062468512a4ff494c4ca4c638b1e318a93ec65f1e7149ee44c895907e949e632f8e8898c70374631526982c200bc0189268a4ef396c4f852758eb249ce5e58d8c999f09646678826a4e3100c1e4526f82c200bc018926d88260dd2934c38f06e5498e19e9256a4bb0ff41e452578e1a492e71d8cf8a43b1f4c3868c94a4331e243a751a186060cb2883c429220d429e21f89f69adf004c008800f0c9219d44ca8c878b1e16c20b0c16114e50d463f08d6e82c34864199926314062e840b083830202205c2f2835114fb1f6c853472b88be060c22d4351a4c6280c643816194e6004c008800f088210c421d844313fa265c1a389c324821f5490e864914fa0d449318a0d1382280c6238a0b1dca281469a8c5f1a560ccc40c8a3d146a00cc011803123421d444308a6310f6297c92b84ab21ea2e2c45d81610f721cac06f8dcca343498c5018c4710d6282c5e58ee5140a34ac40c8a3d146a00cc01887a1100215545c5816114c646843a752458b1e36ea8d0c0130022003c8d0521d94fa0d449318a03188e28146958a3d146a3cfc431886514ae21ec3d08a5f243a05845c5923f8fc21a94435521d80260044007926314162f2c40c80330062298c3a791a1a4d21dec6ad89aa82c305841998a350046468290cd2631406311c34e89a114e546867208e3b0e5e088c8964a7d801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x499c0118a4b000a294c0b0802f002600440078031005a39447908967141e209c4608a6a805b004c008800f005a259c686926107020e0c08080231496058401780130022003c01883730726269412c8c0b14cd047632a8850805b00b451a8a6a805b208c1c183810dca093c0808023149600145298161005e00b40098011001e00c41b9837507a6117422d81cf034e04741898fdd028e20b44db83a7140a045c0ed82730536317c52f8f4914ae211c4fd8d6f1e92295c0098011001e290c4ca858f1f9629ca521c6b10bba13a437c4847947a211c5394a3d8b1e19542d846e5802600440078a29145e343445286e5023a490c51ac023149600145298161005e004c008800f006223061b9837507260f4c83689a48dcb28bc4528023149600145298161005e00c422e836787a60dd205fc3e706ba01ae160845a8067035c05f40238066290c30080050066290c3728023021e01ac016802f028e48442ef80331486008c08780050dca00b40178147037206f40e7836714ae297c529816100260044007881f14e627c421885e914b620a44cb8a0f0796229468140238066290c0098011001e23040028a5314e610c43728a5f0066290c19a8a3d146a004c0088023001e29f42f386031bb627c44148a03141e311c5d088a5173221bc4368ce50d8e2f8c22e8b8b07ce437253ec00f0022004c0028a5314e610c43728a5f00d607d40198a43066a00bc016814702020e0c7288f211452283c437886d0d3a49dc539881f14fa176a6edca43066a28f451a80130022003c2f3860313e220a48898a03188e2e845cc886d19ca40a2674c903045d1bbe2af875886ff0cd450d8a21126e3944452835d1bb60dfa372ca73000a294c007801100261b944fd83eb0066290c2fe8335147a28d4017802d08621bbc1c18101028e073c22e896712c624dc623835f10da339475e80af20511bbe1f58a3d146a008c4a08e51195a34d44b38a29172236e41ae8db308ba21bc4368ce5059214d40c282ed03562ed2372c033148617f419a800514a600bc0168a7308623fec34e86e50dde33c489e81468dcb29cc7fd869d000a294c2188033148617f419a802f005a33c45148a2f1ca222941c18101028e073c3728ce908b93fee0028a5314e6003c00980111ff6207c41089f11b1226aa7fdc33514e6001452984311ff604041c1900f9ca228a47774ffb806649927e5ca3d146a28145018951188e2e844368ce507023af43ab88bf040e24341304fc1861e113a79fcf21201d3b0e1f58431066a28a451789371ca222941ae83811bbb09d46d9c3eb08b5343e1f4902e99ef20a467b845c99f310946ee4c8b8e1222425cfc7811085271625788908067003c0098011000a294c01989f11e1e29ca423ca3d146a0bce4378ce51371056644691ca81330fac06e865f05e500ce2ff800514a600cc52f921314ae298c19a910b07d20f9c53985eb01ba207c0ed884702020414081809902b2322c36b4159866a00145298a3d146a008c4df89bb138a267449b8e51188e22941b0838106a2117c0fd831b02b1026651e8a3500260044011800f0c9643744ca85e10bbe15cc34e86bd01320b947ff8b8b0db635441a84a63800a49aa46ec30907a1211e0198a5f2426295c2f580dd000a294c0ed8335024623745d09267070500ce2fd8f4914ae00cc32480dd103e0cd40028a53108e0d7c69a8a7308621242463c841107a1e1c1cf48478026004400783d307d627ec43b886280670014529800f0022004c01989fb07d60cd406e82f386be24dc50d8db880db1ed442a40338bf6207c08a800506a621dc420883d0f160e7a002c005001e004400982f313f601b453588791fa200c47e989c3006600bc2ff8cd3136e17143d0833502c2004c008800f14ae037440f8841107a206c1cc87370e06269453182291b660d82179c011001e004c0368a6b05e6484c01042f380da29ac53982f30026003c00885e7006600b44638a63108e13fc26d922e92771dfc91748c78f0a329c83342f380da29ac1798a63118e297c43e803300621e14308874f102a20f2463c06d14d60bcc53186c10f0a48f227bc39b1fc50bce0368a6b14e613dc521861705e6419c423cc73246d13de008800f002600c4002806d14d63f4c4e18a7308a631cc533881d108e26943d5833501ba08a41b08933174205fc49b8a1b1276348c6238a3d146a008c46391d31502213412a83f30cbe199c44c8bb311f22e2c0f084f719c9211e40e80dd066a28f451a802d004600c41cc8781053a093c3da8a8107e60fc446383610446211c4268a1b133a44ac2d848478cbe297c43e8611108d231e0098011001e24cc49b8ba114360e1442681010cbe195452f89950bf6343a036c00502c200bc018806d14960ff41ba45a98faa2fba037c26b0eed01b60028a7300260044007806d134a01bc5318033006216a48768a668b53209c5058bcb1e5501be1d4806f0b52254c114833508a6209c5028d2b1a6a0d841ae818707ee0b2c90645a9801e004400989fb04520cd451e8a350046209c5028a031a6a25346238ba106c20d7475e88c7148633e470e880d0e161c245d580b101ae02bc01085a9238e2e7c52f88bb132a1a84435855d0c6533e60c38453147a008c16583f712b61edc45b48c7866a08a44138a051a6a0d841ae81871406311c5d08ebd141a) (ReplayFast.packedGroup 6 0xa6c885873f1c414a6e40a883d0f0a227c033806925362b743e5885ea5372b845688c731c8a2b5294bc0670e3e1c5c04482b3113e2b445f283d300d24a5c7018adca533113c1e4529790321c0c1e98089010e022c3d583e1157a0f241e7816f0846030c5648ae1066a3bbc5148a2711e232b42c7884d158a193c9078acca52b3edc1354a8986722a22949c4410fc621ca3bac8150ee94a4607985c2a51f1cc44078360a51b19246de528b886221ca944c409250f0d1c1e452858f461e5a941cf2b166949fe00e80f8a4d30dcc1b7819d24d149de1a3836f24df10142038076a4d70d2438d837306de1d343a7819d0a9249a61708076a19b0bac86652678f023162932c84d10a21eec1f28dcca4c3205c1e583d103420b4c03b525587260e54027524f82ce068a922c04f09f9490e2fa85bea483152c0d08076a17f165485f523d868e482291cc18f02e148de2058860a467171c3a48374a463207c91a522f9dea309c0e481128d971b2c4288cf78d8e1b0c67b46cb9436288468688a510521b2c22e507186920d2c838522790da339442382ed1715485e01580290e69484e26a8044a42300bc19f8890a40f209c5ea8dec9afb10ec5ca83810fa235f2902d2170c8147265588017003200544db51b9866a0e028d5c1d90cc21b5a8a5c19d01ed376618f8bb497ff37642df4005800a2ffa818c0052061450e0029204a27b00149035135800a46aa660c005198135de0028d76999b00146664471800a11c27b3c0051ecd44ae00291349b3300146cc50a1800a4282047c005011d0236002808c808300140204091800a0242021c00500853fce0028ff2808b00140224a79800a29e2800c00520013d760028f5c9eb700147ad4f55800a3d523e7c0050f9d36760028d9c940300145004c6f800a31ba5dcc00517712f860028be080ef001403b510f94ea026c51d836581ba076c6048365025244c4876c8ab0095439e0d08195079943666568951109a355c24786630cbe3e8a86bd1b91415434e29f851ca183001440b8041008a304a838c005102e17d47f94dbf9b02259a3c9c19302e10ece00290c10766279c43c89f110f627e4209808d011e02446df899708a21e4c43287d5172a28a468690d30d7e27e48388371000a27c402080451cb617742dd8020a0e300140208045102e17926fec19f0d2616f42dd84fa8f2743041d989e710f227c4209879306de001486083b313ce21e44f88413011e26343c982df06e237f44d3824119820cb40cb847c9b7f001486083b313ce21e44f8887b13f2104c4c683471a4e0dc46df8a29133a343486b886523e606446609070a1af00140678347011a2634324819f21a626540b983cf05a23d7401085e9190d434e33d8e5b004136fe1a38dbf10ca00144c687d5134221b43508423132a0f241688bb89b7f0d1c3ea8dbea18300141d9887b13f2279c43c89f10826023c1c68469136e17bc4168a03188e437c4cb834721820f2473b8864a18300141a38cd7011a2634860819502e60f245dc82d106e94306002808d033e03e433d899502e61a8466b8aa9132d0ece0028413011e0ecc860838b065a0b6c43050c1800a0ecc209808f131a346c43082db0a960cb403b87cb033e09041bb50719bfa269a1d9c41310c6001420983b3090e2634838808d10c233042a587cb05be0dbc1bb8817218204fc7f950c183e61a1407c43b388260e3c1d989f0a0e3104c8388487071e27c468d83b390c20ecc4f350718826066c4315067832a05ca7afc3351ebe209a7c6c555239137f63ea87a1006a26244b087071bfa268443681b7104e25d45028a0b00b634ac4f08ee50e5e1cb43cb8bef100607f4295848d05e234040428b8b117e262c490888d0a262fc41a290c09bfb0014022803f145228ac4a48d0d1dca1cb441288010952179c7c643b387661e4e1a39197132d0ece002885d0f42263401a898912c20ecc66089a70e0e1f544138975140a280c69589e1188e37f43978bef0f2e26844368dbf00b614ac0fe82f1091a06dc4cb8d01117e0ec44c5924e87672174324868f0d161a040ca802113f226548f985e90b1e1a844cb8829140a280c4a68c47216618ac437886b0f260ecc71d502f86e20dd41c982469ff720843bb4dbf800a023c73b8dbe9fbb0ef47e5c20304c13d261f58854974f12c42578ba69bb70bd40ac4d6f90f60e9a6b4c257225e1d6a681c22704422ea2604c22306720d8253ec6111c8929ce6b48c0894d71f04533c3ed109d298e43b923886cb0f9c115836494bf0f5419b8f4494b71aac43740d9896603648734a5790fe1202529c7a31015292e0ed81229487197c5214a478efe13f2521c099146b20446e148c1886a2ed241fc879107d211e0d481ab10dd0d9e2b8851c83cf0c841f58f8082c3116c4278031995a2592016c1ef08f9008e0f386f880271f4c401400f85ea003a008c20503f60d72007c2e908b500160098011001e211c4f88a63005a179c0028a531052283c452802308ba00b40028a530026004400786010bf226dc0ed8a5e805f0d042c989508047008c5258161005e00c41b348478bfe00b600780110026008c525802d067a265c42389fb02c200bc018837306ea0f4c4d9800514a629cc21880231496286c5108d0d114a209c22d8a6b06420e4c523484782c200bc01886e588120dd2016c00514a6)) (q (ReplayFast.packedGroup 6 0x6bc56685e9255e49f456e52af8aba2b0444f841310ca1c8c95750499a561cb2753d0491a7203da6fcc01d01ed300e6018ac5113e1574560860b1cc22b546398add10f2207c8578f472486210475384e51825303e72588729807398c2ae8ac10112021c04587db18e62b7460790e51bf20e641cd8ab51562096419a8229180537e62ae8ac118e62b7443c80a9014e121c2018df89807393460192cea5af3a5443652d5858a0b2c23052d38a6a14bc36e52d18d3a3bd2967c7050eb54b1e3278dbca547082c123510f835e33aa2aec55d156a1f5465b8ad51cc24acc56c4fff8f72373265bc4310e0a096468c875a95731f5465b8e26862f0c5c45d4a0781520294150820b053d1ffe3508cf08abb15743ea92b3103e2b622aec55d15b2209c5018c47086221b412587d10fb62b543c18d548abb15743ff8ab1073a180c64992ca8fff15745628431035e2b3453a809b147617ac0ed87ff0d4a1a9c55c8967137e117422f82c306362e2c86e86dd1ffe0fa45034ab9926e23844ce81af159a17ac139910f140f1e2c2ff8c5915711ffe0d78acd03b617ac1398431013628ec6788a29145a28bc4a48e51138222948d586db08ba117c2c1858105861ffc96388b302fe240c5034f118fc620222aec89f049601943058c930f16210c1ce8f4701ee031440d41af9e222b740d78ac50aba2b646428ae115a231cc731455d835e2b14302855d014e02ac37c8ae122b71a7474750b9830a117271cc0cf06be03cc55c4e1987d6250e19a835e8dbf196c32c8bb28abb06bc5628671128506be2ae81af0156029c04480870116163c44f8ac90bfa38622aec1af0c261574967915b15822b840d78f1115ba02ac05380a50112021c04586df10fa2b6444f86f925461a74564865518f216c406790b9029d1576967915b15823c4456e8ae1035e02ac0538089010e022c2f386df10fa2b6444f86f925461a7456486550b1e42e471c8999133a311c50d886b0aba1f443ed8ad121f22b5285cca75013602240438a3b01160e3441390e5140a280c19a8cad129a311c5d08ebd10a20bec315886b25260fcc85c4e398156029c052814f029a033c2ea8e390b694b3e7888add15c202ac0538667259e213450d8a15133a311c49392d10bce227c7e186f8a5a33c4456e8667035e02ac0538089010e022c44f85fd0df21a743588ac90b1e18ac29285aea59f3c443d88adca2b706bc309915aa59b0fbc953c66910a1456e57080ab014e227c37c869d19e2456c67d8ad8a2b7207c05381af0c2a3c4456e859b15c2227c05586f90d3a4b341ca86df22b62b549538c7715a14b36044808701164394965839d156a3b0c67852cb814e0294032814f029a030407e515b872a456a964c6130df14b1e53a809b1476376618d8dd8a58b1ef418f8802a49b493425a52c38f4a079a960c7e31f3d4afe3de884f0586200a95ec23b06e9488e21987f110d906be7888add0156029c04480870116227c0d78ad90bf61be434e86b115c22b2432a8e6115aa1f6c745886a8abb3c4456e889f0112021c04585f925462b243da873c835f2ac42f6889f1e222b7453a80ab014e026c04480871476022c2fc86f90d3a1ac45708ac90caa163c4148e47140a280c06d8c5f195a253462385af023a2134859862b10d621bc29282cb035e157491152bb87b6213a95cc0f906e94ad62aa856310013c4695a88771e214ade10e8bfca56b17e436f52b3886233f2951c0ab014e386635886f89b8303745584bff8f463842125cbff04962b646e08e1915a12ffe6e08ad100d22ffc95292a2a5630dcc0608f549227429406e8912a55f019c03487caa55b074c36b52ab858a116a950c43115c14a6e3e987a319512ffe5ff84a91b822b44125920715b12ffe6e0889f17fe2b42741c67b128537067418a29113e4a6c5668ae100d2022c38c851d1b82268294dc89f15c226842fc92a0a52f1f4c6674e8384962b6438b8ad50e0602ac0528e491a1a4a5c39c88250bce3a0c27d52979a1a39241258ad90e2e2b5438180ab014a20942f385011d0713347414f1382de0f3a783c7ab0e5d3a5e3c482a09cff1eac7084dc79cfe2092694c6551d112f966e38e5a8ed31ed474b473d8caa2132125c5ff113e02ac05480a50112021c033808b0e7a2b142e180cf25562b44783871f17ca1dfc076850121ca092c3b4929705362ad476b82291a513c1e9558ad50e422b843e992ab15a21e8c44f929b015602949508c7313422b745148a2b10f239247728ac11e26389c2668f06a557227c39e888315894aa635f85dea54f21dc56e8c7315c11cf6034859b0e7a4a9456892a3913e2b8495092a3179628ac4d052a5893e132a951c0ab014a140c27d8763099a359456a52a1902a02ac053808b00d21a7437c8acd0bb63704251851c9a5b18f4564473d8e361c644c680690116147494d889f0156029c04480870e7a2b743d28d2d159a1be443e869d15822b844d08a27195a2134427865507b62b2455e929f82de1912696c73d15ba1e1438b8ad50fa602ac052865f1d12286c2808e49099a34b294ec271053534b638187588e7b205494d878510861c5c56a889f0e0602ac052887910ee2b045668ae1253a2ad419085030a021cf426688651c0e0f4c4ee88a51a594a7638d8717113e02a40528089010e022c1c9839d04e243945588431066a) (ReplayFast.packedGroup 6 0x2942ff85030976372c87450cb80fe2b440d78acd21962b646428ac50bd62ac497cc3951fc5432e0d78acd0bde432c55840138f42004a97bc01b04763d5297ac3eb1d014bce1a6881aa5e31e940334f11a19a3c42976c01b01ed4b863008502a4330e3c7f15215835e396c5664fb397663e32033cfb315b2019c874c24b041f207c40d406780ce2b140d78acd0cbe083c56c85e91b893ece0338ac5035e2b3475bc5e90cbe3712429c3e11501083e1998067158a06bc566865f0112021c045820f018a0d3c064834b157a43941f08853143624dc75b8db715613ade05380a52429083e03f8ad10f0a06bc5668067158a197c1078347157a213450a8c471d6e02241a4826b102e092c5708b950fa21f6c3b78ad49f330f6c8224e4f872a0dfe3018fb4841f3adc0d78acd00ce2b1432f807f15a2092c044808701164394107837f156217ac06e8e4f0e9e12a4632824b1d6e083c03f8ad106fe2ac40338ac50116022404390e51c9e1d3c1998db707c22af474bc34d09762632727c07f1c9d0dfe033806501fa3adc0458089010e439455a8ac5035e2b3432f80a7014a3a5c1cd8ac107d63d2490a807f15a202ac052810102720dfc2128abd069a263425d84d309f53ade0338ac5035e2b3432f807f15a202a40528089010e022c3c38de121ca3e645608399054208744268a1b126e3ecc75b8ab09f670ccc7264f99811602240438de121ca01fc56887870666019c56281af159a0fac5c88a1b126e3e641ce809915613e6619980a9014a3ecc1504eb79bc20e7474bc6032595019e03f8ad100ce4b8271cc07f15a202a40528235042a0a6a6f0c07f15a21e1c05480a51bc1019e0d78acd0112021c032808b243243940338ab10bde20a47cc8a05140632b46238fad159238e407b917b018a213c97483d3157a2f0c1e5869d084621bc5704e3980ce2ac403f8ad11f3243a264dc6a51ae5019e976806700fe2b4471c8235131a03a464d4e3981160224043921921ca019c03f8ad10152029475b8e97072e2b0441383eb066a281469a8e389d6f019c64dceb7072e2b040458089010e4864872833507d64bc450d889f19354bc603f8ad125d643a275bc0a7014a3ada977c0f307220dca90cc07f15a2131c03f8ad100ce09041259218a5db01fc56884c1113e463a7ccc1af159a3e64975c649109937861208de0a5d30f8442752e787160dba972cf4701823472971c43123714b866428ad880d30b1c161827a80cf4b8456c806715aa2ad44138a0b179609646ad8ae080cf212403f8ad100ce01a43e6811ea5c301fc6428ad0a5bf1de440e884280ff01fc57052dd873a334296dcbbf143a36f296cc20d048d4abe1599288a4b71024432446b88d60fe2900cc1709f5440607985c6a19706bc56685e70bd2227c9488ac49fbb092c40d4eb581e60dd2742c3eb1cbb3a14413493f98be34ac49f4e03803603f2645c4a9231d300e05480a501121e2c94e493f927e16ba5ffc01f09950dae19a838483bb1c2c0fd872e81b31c1c5ff407f9cba281469a808b0112021c1b590e518062b640d78acd013628ec0ee8ab10bde380c55a822900fe20344088e1d187a0d741b08e4d059614cc24780d88abb25dc259407f81160224043836b21ca380c55a8c0315b201fc56e855d101e1eac70e455d9476026c0458089010e0dac87281af159a07745588e5d140a32b403f8add23a6355c6958e03156a39bc4598f31045234d453a836112a20344645407f913e022c044808706d643940d78e0300fe2af455a822903ba2ac472e8a051a6a34ac2ae8ac108063ad41b08e4d019e2b1443291010b8d3ad66018ad901160224043836b21ca380c55a880f0f463872701ce031cba3ad45018fd7988e434275ac1af159a39745018c471c063ad40ee8ab1140a34d40458089010e0dac87288a1214e0cdc1398ba1125229d404d843b15522e541c190070d422f8c5c588bf11d224346178fdc9d6b06bc56686a51551380e0d78acd1cba280c6238abd247e022c044808706d643940d78acd03ba2ac472e8a05195a380c56e91d31aae280c5d08c47013628ec7eb87bf17663ad2861c7f110da0bd49674eb594ea026c75a4fd7835e2b346ab8a75013628ec426866317663ad619a817f24b5380e2ae8ac10e46019c034889f0806380a74cc2c306b935062c087e112e907762ae8ac101160224043836b21ca3ad474c8335158a045472e8a0d1382280c5d08c47140a34d469581af159a29d404d8a3b17323f5c1cb8ab504520d8406f80d72196254472088d711ea04240ee91c71a822e2a7ebcc0315b2022c044808706d643942ae8ac1066a39745018ba1140a34d405480a7014a430c10e8229156a0a5c1278381070a108c080847d1fae051274cc60d1d31430e19a80a9014e02947af836107a6033c23e8f2d02893a6672e8a031742281469a808b0112021c1b590e50aba2b0444f8e989d6b39745018ba1140a34d40458089010e0dac8728c0315b2157456081af159a179c2f4889f158a3a6619a8e99072e2ad4114920106c13a6605480a7014a05340a781011c723a641c14e5d980639721b5cc0315b2157456092d9158a3ad463892af15ba1eac38392d9158a4b6c3248d2b0aba2b046018ad91d6a3844396836b21854b6e65692af1b7a2b7275ac1af159a029c05285e70bde3ad296ccc0315b2))) (q (q (ReplayFast.packedGroup 6 0x3548c483e50d9a063271cc7d51645381e16e83c89bc31f9465b4dd1867a2c426e5d21b109937065968afd165e2aec5438abc9afb2cb41148afc9a9701c434d4d2d8f6a2cb2681c0c702e13216212908298eb004c00a913498cb1c1439648e391c62d2432a8b5498c7043407e814e980714f428e4ba795c2191c31e81950a861a6a570c5650a72163256ecdaf0c8e18f40ca85470d352b6679d8e86913b17ac0ed889d1b85292e06e8a4a95ab004c00b8019002a27ea568c4ff0a0215042654acd809a0a82564c30d00cb004c0324ac591c62132560c33d1af92af63da91f88b5709cc2d54ab58f4647aa104c35304111fd63d7920c8fe7205480047758026064403b47718eea1dc234ac7f3012e1fd2348c69100e61a52558c0a318e929e64079210946b00a46814a0780522e9a4c6c3530b55229e19b8c62913f027c8c045cf94ca42a21d0c7072509092e3868e06835f028c7c640ab807a472a054c71f1fed029e2f89068814b12348ee409b818e4732045c013002e005400c89aa811315cc3bf876c810f004c00b8015003227f203fc013002a006400b8a7880cf004c6a54065802e4282009c09b00fe2b4412580650f0a1e243bd8ad9156a2b54190882714163b94664801304b209ec10e87510952131c27883a080cb01940338ac50c020292033c08b0112021c2e790e5113e2b6403285e71052281469a833500ce2b7403f8ad10496131c741874f043a45e41b040a58136114c2e7889f07462ac40458089010e439456c80650bce20a45028d35066a01fc568824b0152029406e8e4d043a1d3c15084a9114e2ad2032c0ab014a140426d889f00fe2b4476f80ab014a140c25483a10136022c04480870b9e439456c81af159a2b142f48829140a34d425d8501066a114c05480a700ca281c1d1898d028e033c07e83610036087494e498d849604342ec898d1c72206a1d0c09b0116022404385cf21ca2b640d78acd158a17a44148a0508a62ad41d088a72596370244fc09b0b9e01fc568824b01560294642889f043a1d3451a8ab10c2e4b2c280839d099a2ad41908abd15aa004c4e98e86957b28d455885cf00fe2b44642861725960e74125889f043a1d340d7809b00ce2b740458089010e114c40e8c2510b2113c67587f7157a4a543b74a358bfe28d2472c8e5134528d608a824b00fe2b4444f821d0e9a06bc566809b00ce2b740458089010e173c8728c85158a114c05480a5103e3f8c73088c7073e300c42c829b1c72084c570844f079210c42868abc913f06bc566809b00fe2b440458089010e173c872824b0156029451a8967113e2ac40ed8cf9157a207c2ff881b0a060d3c74b489f80fe2b4464285cf113d28d60458089010e173c872807f15a2321456283350136029c05289371ca20d8472680cf1562185c0a3810125420e0a489c81f2241227e30b92cb073a2ad4731809b0642022c04480870b9e439419a825904f624445708ba124a1019e04d808b0112021c2e790e500fe2b440d78acd0496019c1f587a11b961d34562821d0cbe337c740409b8116022404385cf21ca01fc568809b15b232145628785158206bc566824b146a0e6c55883350bd6037444f8add00ce197c3d0874d0e9608742548c651c99227e04d8ad91582244c44f887914762af42e7910e9477100c4314a3581362b6403f8fe315a1244e03f8ad101362b64560828d87323f8a04dc09b1ba22b1204dc1af159a2b0403f8ad11a5a2ad43c4828d15ba17a40458089010e173c872824b0152029404d8a3b146a1924325865d0cc22b244148a051406317c69a8c471bc20874150874f072e12a47a18ab112260b1c45b895b0c7a2b841fb869d155137860458089010e173c87283350b36029c1b08e4d019e2ac41cb92cb1f9a2b843ea8f2510d928d60d78acd00fe2b443c485e90116022404385cf21ca092c05480a5105228145018c5f174228d410e82a10e9e0e5c2548f1f156128d669a808b0112021c2e790e5066a02a40538a3506c20d7455880cf07a60e5c7e68f2d08f90a360d78acd0bd201fc56887890116022404385cf21ca02a405380a500ce197c3d09215140a280c62f8d3517420cd46f08ab1072e0a8414f821d049e0d84067828d1f9937860458089010e173c872807f15a2037472685b7043a12a43a94a0780fe2b443c480a9014a022414f8a0704e128d669a8c5f0116022404385cf21ca06bc5668a351c99372e03f8ad1049635aa696c07f15a2022c0448d2d0fee43e253ac70d199d229e69a8c5f0116022404385cf21ca06bc5668a75013628ec2d985b71022197433090c506c1173e03f8ad1114e2b0490c85cf00fe2b443bd8789156a2b64696cad515c21f6c7568cce8b9f2b64865807f15a2092c44f85cf0976372c40d882115c22b544148a03188e06bc5668089010e022c7a187db13423efc34e8d2c8b9f092c05580a50b9d374644f807f1ec62b42453d0cb1ba228a468688a7219637445148d0d1fba39247308ad50bfe378455a82590156029428084cd0e1a1d727eec07f15a21e144534dd1a19601fc56890e915b2227c9788add1ba21e243bd882d156a2b545058a0f06423b94452801325f5374612580ab014a3f742e7c50309fa173c2698dd09fbb01fc56884bb1b963f744108ae11ba62b5297dc86507a610248228abca1d301fc56887850156) (ReplayFast.packedGroup 6 0x8c49e4c32b05c54f1e5028a031a564f1662389a11f214f0e5158ee50faa200a9e0c86f1ae21cb29dfcdaf276d4ef6432885f0806221a9ddcc7316c54ee606c8b6ea76f1aec31e53b58cbe2d829d9c36f06ea0e4407c53b18e0e30f29d7cb7d275b46fc5b753ab969646fc5a953a99dae2c029d3cdaf0c794e9632183bf10c94e8e19a8ba4a7430cd490e539fa7362c7a9ced20716dd4e6e9038b1aa73320842f051d18a5a19aa169c2a30c3226244b08091011e39dc15982b700ea0b4c3ea851d10ca18f456a869d0f4a21ac5138cad13c21e6c427884d0316149c33550eba3a238ec22090eaa72f1efc1658bb4a72b31cc4d350a9a42a42a29c9c1c703820f429c8c30b089d4e3e5ba865516b14e3693992cea71717a43588b68a2e310dc8b8508184820e2c1bb4a0190f64204500538983a61b5c0da8126a70f1ae435b9351802e4d4256cc70d15b11b961a386e4a2ff48148bf5385a65a0dd2846c5c70b7e033c2f3908ca20719ec895885f1982064c0ce9205220619129c1c4b709fa14e4253538180ee103c9954e8384663a0a9bfce9117254df62a3840ea6f718149b35379868a38ea9bbc81b06920d2c022537590320dca9b9c5f725214dc62fb936d01e6170c2a38f5d227a4dbe11e8376a6db03cc8064edf9dbe117a825c15720954cde26d9336a6d70c2c13553699b5e13f29b3c7170ef643a29b2ced70f4647a29b1c4b90b7d42862f990a0a6c3171454680f68dd31ba437185bea6bf1e0c14c535d86520a5a9adc64b11394d661f5845ca6af076c5b4535592fa22ca9a9c3d516694d4600a801913cd4d3e2bb81cb061e005a9a6c3e517614d2e99d8776a69347e45b45347920622ca9a2cead07914d0e26f84e1002a01123b1d30b00fe1d8c2f253418bde36fc79e4cab87b6420c6558964a67f067c07c533d80ee13242df533b8e3e1c740204f559eaa03e40388246a6730b5c19653378f061dc299ac6090d0e170a999c23b06e547061b98371147e47042075331848649a43a8532f89ae17726a9cb77161e2c8c76d8b70921307ec17782bb12111b666a986d8a65b0d2c1a489e69d37152c43c8e9b090611fc0cd839b00ee0b541e683c91f2606e41a7867502e53a6e2a582db00ee065487383cb05fa3a6a8abc7ed22ad4cae077837088231954318440f8822103c03b53298a9201da6efc3eb001e116c1ae80bf04ea24261308909045d36ce1f58967143628a46d9845d172236e41629227030a377a6a1c45b1a860d72993c81f0bea176a8f0c70123c21bda992c413102e0dbc4308d1b05be152c3e55323846a1d3a77fc7e51dfe356a990c23306dd23ce4d790770ffd1b7e5148a2713c223c41d78798887f28145018cad188e433c36f843f0fc242d221fc43f07c623cc45d92648dbf280c62390cf140a32b41f1886f19ca1aac45d8b8b0dbe4992980c70d26014c7e1e781c302e5100620083ff00ed4c76432931b881a102c03b531990c6217c2068cc0a62f142c5da4e7986de39e41ba52ab85964aaa035c2c700d54c5619f825124a14c4e51389291ed94c4615783c8a4832d943258b5a8027004c920525580264952930c01324c149a60099268a4ef004c93b524580264912935c01324d500160098004a063004c81851438026450a89ec013227933060098cc09aef004c6bb4ccd80263332238c01308e13d9e0098f66a257004c8954d998026366200bc013002d005600980148033004c00c4f5d80263d727adc0131eb51f3e00987ce9b3b004c6ce4a0180262802637c01318dd2ee60098bb897c3004c5f0404f8026013a2bac0130ae901de0098076a61f0b2c93d5067879e0f240e19066a61b16442c98bc8a617004c03280150032005c0228770a6131b8c3485307802619f433c8076a60b0dcc1198040a60703cc0cd85c2a6030cdc92552ff9166054c45f4f078e0e3c1a97ec7190e3627c297dc013227a2184978c2df06e9232e009801911954b2e0098f5d0f994a86009824123e21d3c2a49268a53b09645b1528588620e0a937c81521d148e60d88826a4373a1c5e68382a42b004c937521185ba068420f520d85c20b7c1bb51f98cbe36f28f5c71d0e3e26928eec0130efe13f427c8617009d47360d88828a397176c2f286010225459e009801922cd3df67be88009ad306546814d3d8182044a22ac2590e0a08a439889c713a230045d0891918fa4b3c3ae8381070a35a413d835d06c215840d982c308aa061c45d8d3ca303205c40c8773153245e6186826a8d0f004c341868700ed44d672592ce981f303c6ae51218cf21912887c013002e005400c8996919f233c46b50e98026131c5c0874b0e9e2a342a582df00ed2e7e40e8b9ea1971d2c3a985030e36013412250c5903a1e043b74c1d8f0630724e1c34f069a270a681c1c11a0542a60b383cea143135c2ed5001809a0a5a7fbc5811001242648488fe9fbb47d448d8dcc836328146568a38823718c431581b102353f363838b849f1b04440464f3b92a21242796ca2717293c9621d833d07113c7e0e080c724713b7e0ea8d949d5b0a8c3cc4e979db233d495d4e8384ca0a72731c5fb0bb5398621d818d92a2289c43a415b8cbe36f450e89e517de2fac50a89271dca286c4a48a1f0f561c1c3b48dff0e5e200440184af03fa0aec2c082e71b2a2e2c48e896d225a22345f8851302b6)) (q (ReplayFast.packedGroup 6 0x45b45145403966a2c8c413833717a54f065b68b7b16f231cc5b9534b898a01da065d34b098e4d2c3c280ca9967279c4d2941b13550efe7258c18819732cc9a5874701960efca0184231bbe1a7435886bb26a2006400a886f13e200844fc8a291a1a396a6efcbc3288618f21dfc097060e0c047a1929f0c8a023c1df8167097e4f02232c0111bbd032e22580cb08ca217a73dc34b1cf5032e9a587850195505e5ba8f2b1619118e2f285db0c06026a065d40308a2025c7a1844b26961d1c21180cb102e18f4322869d278e118ca23944f0efa505aa27c8272821511e5028a03195a311c4378b35288e2df2065d34b1966108c065869d289e1deca0bc6b10f12505c67583351621513e659934b08961d1c27884e509763fcc2f0834b0182118a065c739019551365979283a5062bf203fc7f700fd50465988b7b28222c2aa25cb7d16ea31345bc544996662df458685ab1641511e7658b22a88b2d8ca128b04a847103c1ba53c185c601da02bc057148138f619b8e3c985b30b452653a798322cfa065c81b0c8218f40659442a69732cc21184a928064e9c8bf816f077e2194a21863d2696111c34e86bb27814d2e9a593a7196645fc0b794032846113a9e0d35100324f02a21cf43093a0242a15cd7d16214f0656a89a70e0e1eac9e054278d3a108c25493dea84712e40475403812a509a9fdcb2d240e2cc29fac39106e14e9e9a5917f03864e969e393f4a69736bca01934b274e217c9d28879089d4e969fd8daf274e4e942018864a74b50ac9d253a78846510ca1193a680df1e0440e806ea8471a742549422927727ec4f3893b134d510e21184a9274e1a749ef4bd597aa3d4aa12c259175d4d2e9fd8daf08460c3c18586450c7a0efc432934aa80f39446f3534b89ca12a4278934b0efe50929a5c69d26954f7ea0393ad10de28a4686882727bd5106417881aa7f74fec6d7940308a14fee9fd844b1b3211962328864a87f064c68154319bda2dc29fdcdaf0c8a18f434e842309524feca11c77f28454fee278869d06160c3c272842309524d2e9a593aaa78f030c9fd534f904e2db29a5c69d275e1e94358934b20764f649e3886f14522524686872d269d4f1e34e938b278e20b29a5d3991042031c9a554258d3a508e3c594329bd737ac5b753b796a2396c5b353ad9f222df29a7ce5b16c1107e0398075083d32ce9db9427002e4d3c659871b0e8e5092659d34f276e32cca13801722fe0efc4328f430c7a1a740b3834d088e0c04183842309524eb49e79423207650fc5b7943116f950fe3d2943b10de28a45138949195a1cb4427943d967a0fac58d543b96e22c8c5a28f91170e2e4a7a2cb7116462c3c5bb8b451fda0cd41f58f44a847130c03b823705c54eb69a7917f077e21949db8f430c7a1a7421184a928464d3c9db9427002e45fc1df88651e8618f434e842309521c7ca12821d28524eb44378cfb16da2dec4378d711e0d4d3e9db9427269e005aa0bd40f10de3124a0b54278396070ca13543986422cf2a1bc9490e614fde3d287a316dd4d3e0498cb300364fdc8bf4cb3a76e32cc9a7871b0e8e509400b816d0396509e7a18642a84b0d34185941f8562086a9a7ccb3276e108c2548daf09ca18f40e5934f002e507ca12878b284e50d634e9433a076504ca0e943190de50be51489491bd550960e58017088e50aca12542da07628145018d2b188e1cc49e98872a8571ac43228887077e219aa14d42116f5509e43283bf0c89509634e842328474f646849421a40e2dc29ebcb7d27ae209aa0fc8210151502e5b88b7b0e0e502aa0ecb0716d6506e60c8e4b1e55506655a8b3ea8272c3c5be8b771f2209644e38c01175d500659b8b4b169a37845804cb3803e006ca008739099636bc0398cb30c7950069db94010e8e1dec3c487851e86504aa0bcceb104e2cc2a0acb31164e42945735413884618f434e81cb002e019c183821b06660d24a07886f145234344138b0b166250462d58b1ea81f2c3c5bb8ba516f5500600f84cb1b5e500c0399400a81b2c3c5be8b7116ee2cd45a283210fa60f6c7c35349a6922d4aa05c69d0e6230f44e38c4710de50269c58b52a7b34f645bd5407938e2efc6238a0b10de50164138b7aa807072c0e18642a803006c0b88644a7f34fe467593ff966a2cb46398b2ea7fb08dc03b53fb832205c29fccceb166518fe31f9326a7ef05c40c893f589e2170a9f9cded16dd4fc65b98b0b16822de46cdc3210fa6366a9f7cb63165e2cfc58e919915e54fb63868b4ca7d72de45868b7527d31f4c53a529da53a2c129dbd3b727cf02549f2c09708a14f8e6378864a27713c489d53e18e5a21349dad3b516954f7e5b68f5316f14f761c69208a7b7025c04a844ea7b32db45b98b79183235c47a953d797aa3e429eac86d27a71f945b553cd8f0e4f329dbc6bb276d4f4612c8efea6430e4c99053cb87260dba9dbd3b7279618f42b6932688ab2dbc5538adb16ea2c34590833508a92af656f8aab161e2dc45bb8abd16454f3e38f8beca7974edc3c293b7003e132c6d7854109ca1dfc35d93caa0771c1c81d53cd84de086a9dfcb7d1dfe2dd29dbc6bb277e4eda9e5c6950af14efe3a3871b069a025c40d864110420f1c10d878904dd4ede9df9205078e0efc9db863b0a2e059c9e580768ecf1d9c40d53cb812e025477a878d089e) (q (ReplayFast.packedGroup 6 0x5056a0a8b10a95730f439687b928734d1c11653bba8722c1a61dcc3b286a4eeca54c0951e8616625e9cbd3104d529e0608040a91b109459b53bb987650d4a4686b127754f561d38a3ea77730eca1a948d019612a49dd84f12932132c6d7807300ea19140b8801b056a1a540a8903b0d3a1aec9ea885f10ca221c1e98477062250a412787d510d628a45138e4912521d6c7b68b2ea77730eca1a93bb187650d42658daf09ca01cc27886451a064e62a49c6b50371521632f8b62a7bf0e2c1b953d9972a2cb29cac7db23172aa45974f53802a3d4a763cb7123163b1a7a9cad50116005c9ca9350846308c410d41b98c861be40dc817098774fdc2548f53187619242788da10cfa4b6c272878320761f54a2a8a2710d61a74a2c8505290a43ea61dcc3b277713c483853ad847a0dba9a7cd71275930ee3c184f1099601cc2728daf095230ec35884f109ca36bca2c4c3ba8b21a749d593af1876524c9ec8e5b27762d827a9c4a909e213949ef90710c924d3c96d878d28b61a747a95071a0e245fca4b85c2a7bf12a46d08daf0c7a1a749ef8c3aa94b1a749ef942898772deca048c3aa94710c459254a18bc203047f9549f9c963b62a4ec63d292e1912a4dd3c706e9374619a8dd0a93345fc5bf9497838a4f1a9efcf5316622db45bc87ab155235c46d14f53a7be209ca478a051a564eb26fdcdfb1ea552565b28af50bd62d3aa49ca05140634ac62390fb275a21baa47c43b16654eb621d948ea5b72dc45be92db2759524627884ef0ded43ee87d8b32a91f3d4c5964c3b96f630ec9d6548d8c7a41c46d7548b965a10ac59e54899ea64f4c5ca5481966610ac5a153d9966210ec9ec547584522c82a1ac67b1b414f5600a8170a74b3e4c24151598ce23682838c63d22b24e92225c4251679051e6de9070819751d425d844b28ea50b424f849d028e032c2a384a90f161dfca1a8649084652049ea54878d6615e29ead41327ee40ec9ea945513aa505aa40cfd10816113c430947d28ba5102a1ac423177201dc0b394350c8d51d60a387850196151c0a3844b0c9212a426585bd0cf64c1c3c5877f290251d2a42c84d290740ec50d8a1d129227943968fe916d552061a3921528a60dc411b88331c1d51d69fb83a908464f5422a545d868e51d20a3c14709765172a3fc6b3003151f6183830105c5517606584f109de051c24f849b093a112ca16945d28fa1a54a3f844700321aec2bc547f9772102c33a888710c151f6228945aa8bb051c06584f10936192421184a927ee5174a2d903b27aa51545ba8b7d144e30629a7cb6d0e0e4d3aa2dc8210bb5051e0a384c70196051ca2d84a90f0619ec324842328f93b1e5b88ec716f951f69fb93d927aa4e72a3dcef5184e1aec63a545b828e131ca2d54799042206c1a7834d1fe5516e06581470c9219ec254878d08463bd434e945aa81f2c8c19a940ea8ef113ca16c1cb285951d61a68248a8a70d1ca294147819613c42258da10e8e13cc272877b0f12051c33a86490846506c77b93eaa8e7511c5bc41479b42151c2549473028d51ae0e38c74828f1924211941b028e2ee4205912b110e11bc223844908d2209ca3a8a051416280c506810118be2f2c62389c1029a1774a22946b0d3a1aec2f485b70dae045c8e45475a8ee506a0a3c4232836192434d887f27d601c40cf819b034251d4a3b844702020cb40a383a5090d506e5bd8b0b28362dcaa3bc8271416280c5e58c4717425114a3585e91af220441c154759dee511aa39c547068e51a493b869b000a11a4443544796162dcc5a08b1f03cf1e943e981e69a7f0dbc1bb834b01f1112e69f84bb0895367643c8d9ca7cb33ac59a507996d22d4c5918b45113a2be2236c67700ed11460e588210d76019c00c830f0eed112e69f84c727ca072c0658d3f0e8e1ce42a384f120f21e24a238bb9089611446ce8c6f08da0c1c17154478d3a108ca379447289d51c635d8016a8df1ac434d946928db205c1a4834b1fe551ae5a98c19169951a60cf81a106e94f9669f84c7019613c427294690d024f92233c46708d21bfaa34d4690cee4f92a34c5470d3606542ee81c70c8e114404b8f42a8cf2c9c5a9898d162951961ed8b40a8c70cf490e545fa886191aa13c3e107b62c4a838cb2d19962cf2837ce511a1a209c5988b0b20de2dca69fd427019634fc33d85bd0ce2151c32484230952112c25c878b0efe517c838838f28c3103c1b8545ba7ee4ebc4268a1b142a2524623886f2759509ea2d80cb1a7e19eca13545f99d62cb459987ab27a9516e0658d3f09ca19f42dc93e5a8b217747a181c727c951662ee8d030c8d515e9fb884d28aa286c4b289490e5a2cb459e8f99160d51569fb9456a85b02540e18f430c8d4d3e5b6876916f134fe0658547095236bc2728da1254a007427894551a7e191c0e5934f103e178440d8da90896502e43c8cd2a69f072c2288bb90d3a0c3c1858ffb20760c041838423089631bc171821d281650b44378a2912921cc49a74f05a27a3c1269fc0cb0952516c34e8649084651743c5877f282640eca2c8deb1a7e2dd269dcd3b138d5066584941916d5517634e842327bd516e0658daf1b420074a2a8646a8b34fdc21193d5a076213450d8a151292311c9d6872d27a9515e6958cad109a37aaa2ac195038605c2a29d21506e94e969d28640a8a3) (ReplayFast.packedGroup 6 0x485403b83c9055e515a169c6c101da03d42cd83470992485403b83c919ce0abc0b682d313cd06e60028347019606e42a384f11b4248543a384e519ce0dd41b7946902de18dc07c812f0bb906e627881b88b9b173431e476586ea050c1b741b9800a032c0dc929f24b612a483884cb09de139403980750eca1e2c3bf8c4928ae41bc1e983fd20764fdc7a9872d177e34ac50e89eb1bea2c345ba9485168541be1a383c9041a2fea7a9d03b27ee2dac5b78b07167a4ed43e9832128aa41ba624d29f24b60d1ca1a945720761a54a438f5305620f241e983fd1b360cc43ea94190622093c3ad92c3203627523b2d071099601d403984e5000a032c0dc929f24b60d1c6248783297a21fca6485990eca0ff41e482b1065a11fc241838d03e51d96198945b0d761d92a64c9f10042269c4fd89f924fb17a493e4765868e1c7c00b826905620c443b2881a989352f4838800524b6032c0dc929f068e12a43c6945704664fdc34a863d0b321a7435d93af1ea60ac4131831107920c4c62483d30faa3e02a5ec005019606e4a4d548b969a2c046f08b36a7af4f5c5bd543582da1ad432150718f0a41c26cdcb7d16ee2c3c6cd8b44a0e31dec838541fa83e005a624cc4916f54ae61a383fd239e4ae2838c005019606e494f8747068e1e24262921528a60f246738775055e27c44d293e9135506e61a3853b1b5e48543a383c919ce514c0b78775055e510a002c005204a06e4a1a885f10ca20d443c948b1eb241c4265548b83724094a1a800510ca106c89e853b0266217c41b878b28825274a5e9374a3830cf4a26503da91650720dcc0050efe06e26d5cceb165a2bf45888b250faa4d920dccdab204a00143c593f9207a06e426180050f1640941c7840f14de47042de930706ee08dca2bc08f012202347a9503d800a1e2c81284a9207a470432492c32076515a961cb7516de2c346f08b42a3ef31cc59651c189e206e48b785c2a07b47dc5be4e55931a2c6a52fcb0f1646297c5a24dab800a06e43039073204a45648b741b9a04a00143c5877f03724fe48128da1287e36aa6e0cdd11caa4b0c6e04dab83720014812877f0f16503481e90fa83730014812877f0f1606e4254841f27ee40ec87d87d523822134a5d93b50e5a36ac4e354c1887650728e0ca1b142a3924a60441f96e22df45bb8b5316d21c1432f876883730014812877f0f1613c426580731b5e13bc6d080cb03721e2c278838f10fa2844a488817293a19148e0801b1fcd06e66d08daf099601d4039841f066206e29a7d34f134106e6a648247041a082c00d949303721a5435983111ea5509e7548e889cab37445998b75161a523c12c87db1ca94b0e4c68b1d15f609643ed843b1cab39545ca503da3ee4b0c4c69427163a2bec81e8b12a2df52748b7917ea99702549e352c395fa2cbc59a8b11164a1f6c96151f7966a47dc5bb54c9826652741ba4dc19b822c4285bd4c7216e332aa5ec211147d52163e98e26a8df109459f4a5f8f6a297a837c9eb100540963c280049e472d3461dd48516e92fee1ba836f072a03e2099c6450b323c8a002cc3b0e8e2fec278813309ca1dec3c4800529862dea002c6750cf61924254800527ca519c6758afd16562cbc2f487db1af23ace4068cce800b19d43408bb90cf6151c32484a9000a1064443946d1d660dbc067838d01f203042ee9025105a5324a5e50258d3a3a3ca04413398761dec0994eb3a8da508a099cc3b02662dcc5bd87db16621e2421d8b9520de28a2757cccb19ea3b62099cbfb187613c42a386490e8e1394263878902663abca37840f299644ec2ee819f102e03041b7812f01f13abea248eaf0d3a1ac467593e51dc22cba757c5dd020237444138a05140632b46238ba11d662bf47578b2e9d673acc8128b22a99713c42a3946f2846205c89d413389de139427885470c922204a65946f026617740cf80c10d3603e409586fea997209c5028cad298a5122099c4ef09ca13c42a3946f2276177440b946906e61a6c1d381330dfd53264128a051406317c62385b716a643445a654c784b23d42a62c851284e2c446dc8b24a967509c21c8b10a9530d2c4f8538ba0ee3b625fdcc3b17f6217c9c588648b9b173440d549b8d6218f29c5c4f109ca131463794b3110d43eea0b8e4b21f531265be8b5316d24e2c32f8825140a317c65685b718922142a27c60925212feea548bfb18754b9e20792e698930f4c067837497f71dec3c494bf0faa530c624943f1a622feca278ceb297950fe27784e509e21ac437c85dd03da4736681864098931dec3c494bf29864fac44094c5239a513c624943ea39b1dec3c484c7239a2fee27284f10e8e44ec40b864117f6526aa62c6b12921530e598843b283553066238b95289952fe5bd93f196ee4fa458751cd8d3a47343ea8d2f27e151960638040a7e34fc4598946516f1473659a8b7b16fa2d4c5a2938b239952f6620944ca9772ccc595865f164d52e6597842b167d28e659a8b7d14722d12a5bd39510d550fe6758b2b16222cd4592943f07d610c4365429594ae0a5424154b5864e0b8aa59c6b117f550fe7a78b3524722d125fdc641287e1772162c809058a200221cc3eb164910de0c98bfa87770edc1dd8425086e10e41548a5115162e32a58cbaf16c552be5a68eaf1601410e8218acaa95b11fc24183971f25))))) (q (q (q (ReplayFast.packedGroup 6 0x28546868c47104e501449d886c893b09645804455926e4bd2002c005033613949934231a8a60d1c16894b4800b063c33d93070b72066c06584c709ca1e3427784b9000a1a540dc816f0c7205b42ed85dd28ae15e440a881718ea0abc1318230886f2d0c6e98b74883f011402085dc8373191c0dc91fb069e510a0cdc49d031e18dc34e8547019612a440f86b10d761af421b84f109ca1e143c5877f0bc231d40cd841f10763d4c81d903d285e26820cdc19b17b22ee20cdc6490d36066c0d090e708aa0bf43c94f5396ee2c3c5a28b35284a2f34a634437893a207c0c78637019616e498384b9086e0012753c401079936ae5808b4b166e4d9458a44559ea64fdc81d872d177e28741d483cb068e36f422a4d999b564f9241dc8791b311e4e241883708f912760c7883b093a19d43c9869d095212ec7534fe78d3a3a9e9d58e5d1d4e4f5c5bd4ea78d3a209472d9409237e2d8272eca05140634ac62389a128612f7618483051ff52f662058bd8907712740c7869d0c9212a425d93f7275e3a7496d4793897212760c780cb000a151c31b92610d3a1274265939d0ef60d3c1a68e5c893b151c31b926109e24c1c21bc1b923f60d3c7f941b9869a0abc1e8418f8372007424e849f17ba09240c7863c8783183c948424990ca217c322859928820f043c9418f84921a740dc8bdd019612a425c818f09761e2c3bf841f883e50cc9a790fa831f127400e84a9097613bc3c5877f0c8a3a9c43e8fe7086e063c41d8700a7c315dc3fb4fab868e206a124c24903722f7425d878b09521dfc7534249849206e424e864502ce16645ee8fab27c21e2c40f94a5093e206ca2e84b728fd4f8634e80190aee1e2c24f849b003e12a403793e10f0a504a9f0c4a9134228a451389491c9232b4a0b84bb27ee40ec9f04fab897206e2124c1b9093a1664359801901962f74322816704921e2c24f84a909761a74753881d10360d1c7d589a128762df27d5d3f71452289c4a48cad1b462dbc58d82d316793a9ea09941917aa37ee63992c284931a74254887d294a09243c0839906523eac6fd42499d4e0922838c3c905fa11fa124d4a5003e0074124834707fa4ae41e482d1048d0926a52869d003e09243bf94a5095237ec25b83d320e152963a384bf28ff1004838d07100ed3a9e43e801d0c0e12f42e18ea7055a01da21bc4371fcd3a9e2008ea7102e0f225eec1b9093a18f40dc849d003a2f74a3f86450b321e4c432444b88962cb2a3fc1b917ba12ec25494a497bb06e425b8bdca8f72c541148b0097bb06e424e864502ce51ec5ee53d796da1e8ca3f48afa35622ba9e6c8271406311c697876710dd2f760dc849d0c8a059c2cc8bdd097212dc25484bb0d7600640658077055a1e0c9eb93cd068e52d690a83c8a90712dc03b53cd803e09249e6547f96da46f46d153cd8d3a456c58f8b79169e2c2c3d289a10faa3b0c7498b410cbe0ffc838947f16c94c461ff9071855a52d25eec69d09522f749e08d0514522684a144bdd897606e249dc431168120d6156907105c51d9e3f2883283731d9c00283a9037212a449d83d3106a18f43208ddf299e2f742828f4307861dfc20582dd012e4c449fb878b29061152988c739279920d649d8767000a032c819929f0c8a16641e083c326223f44205885f105e20d4a208ff30efe085c34a86bb002e0c443c58330a78b375c583539d8e72206a988c76712760f4c3bf869d09521e146fdd03b1bf61f544358a29144e252465689b31bd524ee3b380050196219449d8ddf299e0d34988493ba066166449d834d278924ee819929f0d3a24ec94f89e70ef21e1c9ce4c7f93a20cd463f539d93564f444d24e5d93e253244d54dfb96e237ec5be4d9b945234145b64767800a032c3b38d9b299a39748198599273a1ac49de539d8d3a0d3425493af273a26cc1e993c587920ac4a38539d943628544a493c49cbb0d3425494cf055e0f241e9840b27824fdc72e939ca907520c4d94d9b800a53343b381b90196366c9de886508161ac4a674d9b8f12366aa67c63d0c8214ec0b380769b371ce41a68747098a533c34e90330c8a059c03b82af07920f4c1ff8d9b0faa34bca3954cf869a18f43208f4302ce025c03b826f043553360028ddf20664a7c4f8876713561a74a64cee113cd51eea3d8076a90f05b41e8547b881621923b3c77b000a032ca43917f02de1d9ca3d53c3a7862682a5ec5730aee1dda3b3c71f069a45fc0b384c300ee0abc1e482dd0ece086aa3dc4a91bbe1a74a3d54878ef600140dc84a9099636bc03a8783253e166431e824d0d3a51ec35d941f869a1c7ca0f8269002d51ee4d391bf13cd086e157821aa8eb205c1a6905ea83b4e845874be98f4a2fa44d95071850e0c42837d4751619417e0478091011a01fa624d05f117d20ce2188b3e8bc727843cc42d387d626ca0dcc00501960d1c0dc82d30a8e16f498392150bc6514a169c4f105a61dfc0dc85c3000a0b4c92d80cb10652f5659e8431283920ce07680f518920d1c39c87470992206c419927685a713c416949b7868e0ff49ee42d385a606e42e180ed01ea4a44002925b019612a426384c3068e485403b83c9055e27c44d389fb13f226dc5ea914085a7032c00281b924b60b4c2e180f5068e130c90a80770792339c156816d28f50b4e2e182d301da03d4624c3470986) (ReplayFast.packedGroup 6 0x134400c4f819f021f3429f854b297e1f5481e4f81868e101416a83c908463beca5f45cd8b9a16fa78ac3310e861cdc78a87891f014bf61ff82d507913e0634a94bf288e1f547c087cd0a7e152c31e869d134228a47248d0d104e2dcca128b0a9f0301d41ff82db05aa3c4c1e48ea7069a05b4268826d28ba0c444654f1586621d0c39b878907523e043ea8f150f9a14fc2a59473207b223c6974f1585b60b541708f149f032dec5be8b0f1f02209a78ac695297e3c54a2387d512760f341e4816d069a517249dc93b16f5409698386409e2b503c81e939d204938d60b38420939739448dc45d7878a146c323451788162ee2198c789297e175c198881913964bf43c4816f16e638d433a925b0a2d38d69de8bb9288247ea28bcb1f0a2e2c2a4e5c7890662175c71a93bd1772102c3ea89cb10324ebca2a4e358faa19d442f887b1c6a1a749e64e3597865152198c78906622dcc2eb818f0ea23f7434a8a131e2a4ef45dc82dd047244ac78988871c6a27c278acb0b1fba2c7c28bc67510be21ec9d58b4086631e242eb818f0ea23f743ea86951426517c11c820b1772217c9de886510f610341988077104e162c501854d188e145c78a9272a8bf1d447ee8a130faa1a5412282dd10ca44ac7898675110e534c71aca13048a0b7478984d11c6a11242238018a75709647958335179a4942939c34d07a20c440b680169e270d3c7894fdda4b6090c5dc4e35848a0b5c50985b902da517a2ebc5d716f62df471a87190e36279c6c38b770e1a1e9465689e11d123fac3248505253d38d61d48b7b1c6a2c8c0c78751048252fa7c0cb770fa61c343d28a7115be28145058cad13c23b945e58e8913663fac3cc8f1b0eb6062c2938fdc9c6b2ddc3e9870d0f4a29c456f8d87195a278474489b305f63fac3cc818b0a4e22dc49091f5113749cc5d745d78c321f547c085d70e06226c34e89a11452289c5158e4913c23b948ad8a6915462dcc5bc92fd064a3bfc3d280ad0f2e1e6440085510a46124c28982032025226e1a387d511362de497e87a5294a2f0c21186491a6734cc436489b868e1f543c488271406311c4368423294a51522ebcf810faa0ea40c786190ea209049d5869d134228a45138a2b1c92343465689e11dca175c5b98b0b16f20c9483087a50e1a4f0c3cb879910022fc42a885230926226a2ebc18f0ea208ec12183471036063c41285e71c6a16fca66816f27460db42eb80cca99b0d1c0c794cd27461914a6a9214a99b063c0b3863b00ee1534274858b094e008472d89f89c6b0d1c3248637260e11b49d18e35276d4eae7c0818f0ea208ec12194cd16f21e945bc94d713e25324a6b89f1068e19249d58639109a129c50d94db899a53467248324a99b08ec12187d529a2108c4368a291a1a535ca668824a9b34c1c2e354d7868e05bc9d58bc2a99b179ca6686410c7a059c03b94d58a3214e4022803f09f553362f38347275618e4a6654d1848208ec1a394a504861f54a6886410c7a059c03b851929a7269453a89aaa9a30d1ca528649275618e4a6888250bce5336a66841ea9a30d1c5028cad27d621441e983c90566023ca66c4d3094d3e063c48f80a993190431e81670a3201daa5ac6490a0a18f27c0c7d5288e3e04381881928aa05bca5283d107961a7415183d3134228a4686882717d22de2a2ad45525f952960b78bc323f60f2c323930708da068429e869aa8ab1c6c38c87031356333c4d24f81a88e063c7c0816d0ea2284c2dc834d07a1511e3ea89cb28813e06a2a818f288e09141a681f914261f541d483c907a6529456b8b7316162de44d987a50e1a286c50a8f8117d23924623831d06320aac19289a110da247405554a587a64faca3fc82720362812a23ca130faa1a5403a82d705ba08e4a2e8b79288e5104753816f13e21344a2fc26d06220062a2ec9cb07920d3c13688270622282c5e584d122ce3cac04544d189a20242a2ac18f0ea13ede1ff8fb704355106211941a88f31bdc23c86f889eb1bf427a86fa8b73284c2dc8244a7030e349c048cb802a232a236c67308d9381e7038244a87719c42df54338fe222eaa17c24328a5504e28d8018a75f05bc1e54d4b80ea352a9cec82714063434623939ca757191c29e92152747339c1e7830705654e769d3886d227e30645698a9f14ca36cc5ba503d96ea2c345bc93a3164140965b98b0b16822c7c7618c18906b0b7421045b985ba0f32278c7190e360102192c24b16e5066e748884c831f1394002819b09e2516a002c005033644ea065d03d16e1001600285b91b5e063c0cd90250d0213c42729459000a16e46d7818f0a8e132c0cd90250c8e2ee427784e50196102c0b6878d0d2a15e400c8325106940960cd90252277207c89d534f96820fac58f5025831e16e481d864909524f04a2a8d868b7316e425d9024a5eb10ec8fe5295966a2cbc6e98b24a1f744f43b245b98f0a16e23c9d215068e2fea39cc81f1cc516e63a3819b031e151c06585b917721a0433a840b2256221ca3f84e509de1a543c98ec50f1212ec27887470e7244ec20f8817252a086a2dcc19b031e151c06585b900ee059c0d083cb069a0d3ca2f45b98336063c06584e509de1a542dc87938af218e40dc45b98196063c0cd85470c923b143c484bb09e244ec20f881727d652fc15787d507920f4c20088511436)) (q (ReplayFast.packedGroup 6 0x26c42a78c3b16ea2d9c57b87db0bde3c2a61dc5f318e61ed45b18af30bde209479c8a050c9232b42e185bf109e03d426184b907a601dca3693ac936330ec3ed8c731e124eda2a7c60126da153c25c946c8b8317046408c7313622d9c57b8a290bde3602640cb7516c62bcc3da86a50d4e17bc4128f39140a282c36286630cca32b4772880b1002213c17682c30b9d26c61c5835304e61c143ed8c7314da2a9c56d8b6715ee1a9435385ef104a28145058d2b18be3b945e58e6d21ea35946ae8b9513622ccc5a885f329e24c1c2df49b18bde1c147e3825f201222fc02e897d295612bc26745c18d3a18040268f9d0a9e30ec38286010d3a31cc9db8a05141634ac5e58e6d1aca2e9c714454fa6da4dcc9be93dc89d310dc10d93c10f1a13a45b587db1a5e17e43588b6f16d61f6c54d8acf14c21b04139861913622c6c2a78af1104e28145058a03195a34d47728bcb188e0bec43681b7066a4b044ec89b91f664ad45a587a10ce232040c7917b0b813ece3ed886d036e0cd47e392c11c9a26e411792b5120a1eec45b454f963617e454d8acf0d8218641cb81ef009a053c0a680cf021e0cd44138bd314060f4c6238ba110da4b0475e8423137211f42a7832918e926c635892c519f62dac3ed886d084626c49ec838b0d620ff4a648ce729ca542c1bb49b190da06dc211838b0bf22a6c56786c10c3207bc026814d27b2043c96083fd19ce26e44d8854f18e913a610d84e927823ecc74752e78af620027d9cfb3104d4b1697392c49f672dd43da8a65153e2b4c5028a0b140632b47728c47109a213c3ea818b1006200443682c3219a14b47d949b1865207bc026814f08fa111c9e3426384c64d72336c063136219b2973c4c328754b1630286711f3a4b9ca1d94c9287d10de10d93c1086e52445b58b3d0fb634bc3ed8b6116de2a6c5678a61104e28145058a03195a3b9462392c510da10cc8a394cca94b198c4265491a9222dd459f8b63294a209c3da8a05140632b46238a6b109a21ac91f886f0cc619943f184350b9d52965b18b7514ca2a7c56988270f6a28145058cad1dca29ac42686c50cc620043f194cca92331cc6c48b4298772dac5ba8b4d16c630ec8f0c5e91e7110de440821b278210dca48869d0b9a3b84a8445cd8c0a19c42e690730b7e03d427791e0a92319c4a48943a886f1ac410d93c1086e5294a84cb6b16ea2c749bf8b3ea94b10dc10d93c109d229845678a9b16de2cf458d88271a1a3c7e2188db289d3086c9e088270e0a1b0430c8a0b14062f2c62394b518e62b6c3ed8d651aba21b4a77886a886f220410d93c10f1a10dc5b58b751d56192427484f597860d1c2fc94c90c8254240b392152765065e0cb819906e110de21b94a489d317e427a86f709d23e0478f86409f3b205c7ce946ca94b086c9e088271406311c3ea8330886f220410d93c10f1a10dc59e8b4b0bf25324a84927707222bc421885ed189910de10d93c10f1a220421b88251406311c1a385f929925424777921524ee514c2118391294a339ca85c16701f110dea838437104d532611e823308da53245e19456aa1319cc2c586f6aa0f31cc5a84437940a34ac5018c47195a4fdc63285a7109a10daa82c67b231d00169068004a6f3431c9bc8baaaa0712bc2d08951068a0d0c5d55501866a1c141148f2b20f62752183c307079553fe15683c8a9fb277c4e351d98032476283dcd2b1a6a41eaa7dc01b01f153e61c5823d052d1c8639094f7869e206aa7acb2b066e2c62a79c0a3013e1b72a19c98109292e1e3fa8b8723a538162db85af01be3812829c6a50d4e447c8298dcd286621b2a78c405047a0d1c1b750bd8f8242f2a77c2f50abe06dc4dc54ed872e07bc24354eb965e332c59f54e98042197c4fc50a9868e42a403b54e7a27a218aa72c34f2949230621988c0a9c328243e094e0a9c71efca2f94e1970e18d2a6fc0490501537604f80a108bd53666758b2ca2cf00548b354d78aa61d62a6ad13d10c9414e88f9052a9a7410c56185e9159544be50689c1140a34ac0ed85ef25a61b742958c6484f744bc43682eb05ea09eaa66c6a50d4e2e2c5d9866507de2142a61c2570fe24b3aa5fc5350e5942e650788a5140a32b41f790b910a136b66568d2b0f7e36b463254b5807a00ec3ae52a787e64a9aa1dc605287539b62548e6d00094b6616892d891834b344605473899a04042ee545f89621efc396545da1ba076436e54558ab64a0224ac55f092a133aa23c5c7288318348bd541b84b24e32a07c97109654ebe1148f06a66327846568dbd296a2faa36fca270dbe406a95cc4d300894a5603a93308437086c3c494be9e2b03b42e34dcf84862ee4432421b8436373c3c494c29b9f086c78a4331972a4a5210dc78904360cc4660868102ce1f543e187a11b9e4ae29cec9e514554ae65b9870d1616506ca1284231276275475389e11d59373e3ea8dcf1a5d086e3c4821b297d40f633486671b993e0635885f90bb9086e3c48f810436530a7c0c21b1e2b1e243ea91970ecd32ce95a855f13da39241254767965e29d457e44eb8bca13ac2ef47458646202239bc0f529b11736338944e84df21bc3b3886a84373c5419887450e861cdc3c4821b1f0224eca0d421b868e086c3e680730a7e152c94f85cd2571086e1fe834705aa4bf478984230892111c137821b1966) (ReplayFast.packedGroup 6 0x2b92198c00504361e340268e29072e3b1c4f78b730fb61e8c7ca869d0c020cc46368c19172a108c59884031f2e18f42828ae10742278c4a48e4909a13e5e5dc8857065611fa7cac7a313423bfc9e18a29049e0c4c7ca43318662063c4f787a316e61f6c10d878d000a38a4763804d0c0231b466e869d0c7a141457083a109f6536c4f1433193de2dcc10d878d000a38a41cb867f177231bc19583309f2b252495b82968663063c3d1804d0c020cc410e82e3052e34c6182821304e127be10d878d000a38a469887d51d8e2d8c1cb8f0b13de3e3e447882693df19ec5dc885d10ae2d34195847f13de396a785c18f1e16463c5a68e5b111f281450189e1188e0e844d08505111d3c2e33d867f17722d34637832b0bd2396c06c8a05043a2784784cf8f05c53b1e43d81ef0c2646c2714c6011c521e8c5b987d504361e340268c6d12763062714c7d51c520f4c7638d31167e2d8c3d1882712ea34bc50786cd114a20cc22e4d318f4634c2763c21b20761f5430c86c10f463b1a714c7d51c52209c5018c47106621b2714c0051c52221c43087a11a6318046984e29843640ec3ea86190d8238a43d08ec7a40e209c4ba8d2f140a14ac2aa89e10b0a1e5c4c78983250138a6002867510c931b65148a2b129239247728c6c9a63086c3c6804d104e1f6c5028a0b1a563b945e58c6d900215ec268c7050fb639b490043318e0a1f6c5fe89c71a5630044f587591f2a200214ac00504361e3414a8b730fb613446988413071631b44328f6b1c52349c1984e85972a2cc2698c29506a6086c3c682730c321e8c5a08b730fb61c1449d8c191452289c5158a2f129239244f08ee5114a1cb439783251f8e1e5c400852b00d6154c1169281130a2412268c29516e61f6c002821b0f1a0e4402684d1082634c44328f6b1c52473c198c36f166204cc19890de9c531e845b98705043a08f43978077138e14fc623888f1341134610d878d009a0e4414a8b730fb61c140028b410f461344714840916623b645148a2b129239247728f969c530e444318865110e184ca4d86b10a7e3e749d687ca89a3001433d867509a10a56002821b0f1a0a542098a6718da0a4e4328f6b07160a4c693836f06ee0d2c099834901f2510c8c742938f4240ec10e82931c52179c7084a678826299c0268e7f9a6221947b5804d071618049b98e29239e0dbc099946d15c236bc25084fa9c5308f411980770a8a152429f84fb0c8a18f426985d31fca3fca698c38b08262ee411e832b29f20dbc1a4827106160c1423f885705c531b61c584130cf62ee4340823d1a7d299e43d8e1a8663141451389e107410a560028295000a221c3ea83311a623d9a198c7d50cfe2ee489e886105aa209c5018c471dde0cc4211928889a30014443821b0f1a0e44026860114ce19fc5dc868109a208f425484e51b5e49dc7f3945894cf3d9c42f88630d7a3dac204913d03ea2f7ca4e814e89a3180402683910cfe2ee489e823d06de20641a5834928da13443a2c4d309d3163427d42958d6219d43208295293510de11e8076852b1f5428283a113ca28ac436833108464a2492d816717c1001614a9405052a086c5b88b7d16ee1c1421b8b690f1a00142748b230f6a29c456f8a051a563b1c670822b0b9b32b4427835521b113a65b48b7116fa1ed45bb870514e22b7c9e0838b24fa2d4c2a78af90bde450473f8a05043a34ac6568d271d8e2cd488f83e31e72213c33183d311660dbc4b9932d091212ca036c6491e71001614a821b16e22df43da93c1168a00147428b22800b0a5421b8b6904362dc45be8b770e0a4f043c68273000a2be48a08a051a5639b48a08a051a5632b40ed87b514ce28344e08d2314163b942f7870514e22b7c30c84e916a617cc2e2918f019e1924094806d225e012c1f7879089d317bc3da865f259a517c6a48dcd11664ad463688ad0d5e012c9c44005852a10dc5b4821b16e22df49e0878d072213a45028e5b000a2d4a2e0d20d260d13a63da8b770e0a34ac6568e6d26da18d45a9443784364f04413821b052a2dc45bb8705140a34ac5be8ce11d8e1b043da8a7115be186421b8b23045613a227ac4231fb113a6656884f109a0fcc1aa8531249219aa21bc21b0d620a545be8b7116ee34ac67087051d8e1ed45558a7115be1e341a9843708a64b145a9945f195a213c42682c70cd249eca818dcc886f086c358829516e22df465687b50f1a2d1444092bb0b9a2cd497584f4852b13a410d85c116c210dc9e0878d052a2c6c4138b6f16d61f6c54d8acf14c2114c1398a051416280c6568ee5188e0bec6ab886b247e1a9c3a290cd1d811d160428d9512621d1214ac4e9043617045b0843727820a544128e5b1522153c5a54295843617045b78b6b0fb613a45b0887f086e4f043c68a051416280c62f8cad1796311c435886d0d4e108c71493d907fa339c7c982949c532d8491f83530fb62a6c5678a6108a6153c5a593b50c6a17a442892c11f8e2e543dd930f030e2e2c89685b0800b4dcc079936d000a4c1a640cb670bde2bda4d8cb630bde2bca2e0c21b0f1a4f0421b84e90b823a3c4d88aa715b62dd45b38b210e0a1f6c35286a7066a4e34413825f140a282c45f8bcb12fa359461dc49512a126c66398b63163a1a9435388271d56281450186630cca32b462391d32582173a2e0c38b0b82))) (q (q (ReplayFast.packedGroup 6 0x17a45028a0b01b234ac7728bcb2862200c4008e87175e12bc18f858103f608b478488fe9143035c503454d8d82086c0ac8b7116ee2dec3d187d3104e481c4ba8a0b0a562f2c7ec8e8686633e542c24295834e077a0dac67b10c6217c204913d0a9214fca4e85c682b3086c0ac8acf15362dac5b6829516c240ec0da8a91104a28145058a031796311c1258baf19ba306491f86a705ea34044c08495064b0de44a841b5843605645b58b6d0f1a001414a8b61036a0c9467d8b1b15362b3c66e8c19247e1a9c19a8441104e495c6808a0b13022f2c24a824a864b01342098e7e836b086c0ac8b6b036a2db214acb6b0fb62a6c56786190d82209c6978a0b14062f2c623824b175e53bc60c41b59b122cf20acc00504361e341398295066205645b98b1f15ea1e8c2a688df036a0c942298d6c864b086c3c6800502b20a5458f833115ea153446f81b50f462dcc1398b4111422d940ed87a315ae2a8c53480dd0bd632d466e93c31452289c18f88e1127e04a486e90ec836b2d943d18b730fb62a8c53482730c9219ec5dc81b5169e0adc5a080dd0bd631b4352899f0b22164c4d88a29129239245fe83250446407c26749b197720b5416d885710ba21b421194ad079a3a1246fc331052a001433a8f8f02b21e8c5b987db052a2c7c10d878d04e618645a788df08a626c49eb8eff19ba4f0c2588a29144e28ac174894913c23b943fa83a110020c8c2a8928113df261449849b1800a237c43d869d0cea3d9a46fc33102b2001433a821b0a9a3dac5b987db11bd25ae4b58c1891bf2d04a4d89b10a0a2cc41d0939d1db115360ac87a306622bd414a8b1f16e6001410d878d04e6063c2a68b6511be114c4f78d6d9ada22864508b4e9adb2d943d18ad7154629a465a8eff19ba4f0c51482e9129226743fa81dd064644c44964cb596ca1e8c3ed8ad7154629a434e863d0a0a0e844f189e513c225244ce8e49145627ac5fe87f51aba21b4400822305ea44c40d749ef88a62dcc5518a6904e6192433d867f17722d3c63782b7065603742f589ef18db1e8c77f8cdd278628a417483231292267449581dd218e370a4f7c7a316e61c1456b8a690d4a1a9c4cf89ef0e5e271c600930d1ab927be2c88b730fb62a8c534821d04460b8c89682a312f62fbc26794d113c5267e3d18b730fb61c1456b8aa314d2267c2d884af1332311c6008e3b10da0c946ae83390676376a46fc15904361e34139800506620a5458f818f0a9a2d943d18b7315ea221c5a0885f036b076c3ed8ad71546192433d8b4f01ba17ac49f88df137a27544f58a27149604a436b8d5d100612ac0da804b05d23de249fc5eb1a56317c69a893f17fa370c8058a071022343a2a6c7a316e61f6c3828aa314d219d4a1d8b4f13de21ec4338c6f0806162c2a68b310a0a0cdc1d089e313ca27844a488f1221a28ac4f58bfd0b26433c435886d1002088c44681ae93df2bd4a1d8b4f01ba2dcc3ed8b4113de2cc419b83d528a23b624f7c67516e61f6c35889b102ce19024d8c7a329361ac42fc85050c820e840b689e103e227ac97386f891431f6c2f9918f0b8613cc8bd8c6d196a19020acc21b0c3226c43d08159153e209c5028a0b140634ac4f08ee5188e40ec3ea872d12ea200c1d089a110da14ac02d90cd2502223e4b681ae82b3086c3c68005052a0cc44d888a10f4218643ea89ef1fca056444788250bce35062e18ec70b7d056678587d50e0a282c5018d6d1a823b94623805d100205643628cdc9fcb086c002829506621e344d888a10faa27bc3d086c1104e35065028a0b1a8234ac7728bcb00be31944008d651fb3154c7d9c58509163e564c78f0992f2133a4f7cf0913de3e3e302907328763b1e8bd917e9adb1f6c5028a0b1a8234ac7728bcb1ada2ff463291a9100237a46b2822b0b02018c2458981099d35063ed8a05141634ac7728bcb1ada2ff463291a910023594115852b0aa646ba450c7a104e61864324867b177219d415b903b02b22c745798b4d1c8628145068c5f1a6a348c76341598faa3e3c7ca815916922bac5478ac314aa0a248a085ef164e281450592071a8231348a78d351dca37a44508bb29f1f1f5455b8b1909a22c544128a051416280c69589e1127e3b945e58c471bfe0e844018d651342306491f9281219a25b405549b18faa26c47c74f0b904a3e5c7d98aea93df13444f74f09962a2b942f689ef911e20924d8c7d5043640ec1988295000a1e34324867b0cfe2ee433a89ef15a62a7c58e8af3169a2d8c4d88e431b763c2c06c9113240e28144088b3f140e34d468749ef8faa3c244f7815916922bac5478ac3164e3e5c3d18337240e495c62689751a82123c8a7852b281d27be58c8b151cb6280c62389ee9e131f5498d8f091f2a0a240acc1591c863ece72d8aee82b328145058a031a56317c69a89e11dca2f2c6238d6d235252d46b28d5d1f662bbc2f487a31bda2fbc66e8c192016077425782ef02b13e564138a051a5635b469a8a0b14062f2c62394b51aca3e547d98d89166d3ece06e8dbb181244b44d0897b09293e5e2f785ed16913e566c48ae89e132c6458a84d11cb603644308a05043a221c4f0832b1e113b1e5798a65153e2b4c324867b177219d45a682b716c626c406e8dbb181216dc89690c7096222ac6e6804b1c53075c09449ef972a2c42268cb190bde) (ReplayFast.packedGroup 6 0xb8400954e3976637345c5825b17552b361cb8acca95b027c0508460a923075436b425b8fbe096c3ad4ccb8fba2e2a3f4c4330fe221ca065c7e904be357a018c031019652b443c88771996207c301837f0bbe176c1ce839509a6135ca488d98924b10ac76c89251c7945863d08f08999745846654ee990b23ba489e4ccb8c82207c66554e18a7e1f2aa6dc39d06fd53461cf8fe2a2c300c433f881f0bfe177c8b085daa9932be4591850d1689531e473815ea74f10ec9d394bf9ca64192a56c81f019632724b5c1db12d500c640f8031019617fc2ef85db09ae134ca48cd691daa3d0c28e84f1292152ae935824105420a741948270a93f0aa46f254918a7e1d2a935c23b24d54ffe6498393102a205c950535d872a45a2892cd950db941ae10e91249cc71c643a54a67873a45a2018c0cb0062299c653881f1cc613345b78b7516662d0c5be8dfb293e3592533c0310196329c9ff906b16d6299c59e506ba0d62cfc3da8b770faa3a5a8acc5fb215941ae018881f0bf6177c0808c730f6a2d1495d833d2956286a829c87d0c2a41aa533cb71105e1e9474b4a5f8de6140c280849b22b1251e9ae8f3c81332ccc5908b6716a210942864031a922458c018916327f202645998b5116fa2d0ca40894714be414c590494787264b0a04cd16327f247dc4a38a5f073a37448028c730131251e1c98395128e299a9fccb6716c22d8c6398b68a2c70e3c1cc93f890a70cdc4294f23aa0e2d2a018c81f16ea2ddc79194b929d600c46568603072a42de6e88490a0a714341ce8af6999717fc04d85de928f197c4a38b45216e2c3a4a3c65f128e332c50d8a211ca222948b194c715c5251e21d865f167a294455f8a8b15d22bfc38285eb29c20964a7190071282251c7288cad138228a488f9052a9573944445516da2da36ca04ccb53168a0264591549181963172a46c0c3032203e2841d065161d2f1e1998811178e0dc204cc09915f100c65978b7516ee2d8c59f94b915e653ac018908294cf2d445a9948d15d62cdc5338d1122c551863d18b1aa8a32bec7138b12a81b19fc5dc913d05be21829ecd12b258a44f2906c3d517e5401659e8b2d16362dc45a58b61200a2bc28e6d077233513ae6758b2e81970014065881f09d617fc6b485db094215b428e80730cfe4732891c83b10f20e3c89184131a364c945dc8e651b830b7c9068dc106dd3bae19087a3278505c65b08b69160a378459d40cb82e2032c5ba8b6b16ee2cbc3ea93311e5939561908d429b83031407c40cb800a1e1406541bd831e16fa065c0050f16032c00281bd1ba2207c73184cd1b822dbc5868b7d291e37ec3828eea9b8347dc6e08b71161e2a145914a5fa89247dc72a8a5f16e1458626b84d30a3a35a272acc731ca937ee3ed8b7c905f1f6c5b84737988e1d120dec0cb27f105c63c28004819700143c280050f164584002860b0f8e063c39b944726da16fc33c930701960e3c2078171102e20bc1b782d708fe121c0de81f28e8b4f645b840cba81a37ec0654171a2c2001430587c7031e171407685bf0cf24db402794470e6e2104442840f152a515c0b88744a88f19c4a07c6070b7d4586002878522c14bde1a492f6a2c300143c5940f16de2df43ed8b33000a207c58685ff09d6176c08084cd1ac627747909160a81f00148fb940f0f1653045b8543fa94e28faa07c0050f160014a07923118e65032a07c005103e17fc2ed84cd18e62da45a98aa11d5247e2a01c2d705b20dd27becf7d109947de8fb8b34a7af28a49bece491bad4d7668894c6a2c309647925053a0a64582996c43b164d4b9e9e98b709ecf19ec7b352c58f8619fc42f4d698c7a35a432352b79c921d7a450c0df114127a64ef89e8a4931f1411c8750a40b090c3a8520195fa389c59251b1966e2c4c7268ae8a2632cac5938b11164a292c573512f81b22cf2879cb4b21e62d320b8c095003a146c0b88646a1e71f4c1d050d9832601da804d4470b7d3fa629894be9fcf1c3c25a4fe589a6472a76ac0c71daa191c7ecc53d0c813e566a586409f1f1d9c3e98b2e9e17206439d836e9e131c347f44e85a7ee066a4f7c9ef064539fe1c594609bb719240cd4d6d865611f265ac54b0c7931b629e864694cf2c9c24e9006933f43cc57d493f828e52ec9da87ab25762cdc8fc8b3a91bf2c1ca638b3c8e6f01c439b454d97420e1a149c81706e1086e086804082b30f4c201835f066e2cd2002c15904362dc45bd8b77000a1e34139854d16d2237c229893f16a619ec149899f1ed6299c90384a90b8e45ec07b92050c8a00748694a678c1a26c62df84a92841267e0ac8293000a086c3c6827316ee15345b488df08a624fc5a9867b16f6063c43293bd0b8e0f4c0679402852700140ac821b0f1a09cc5bb854d16d2237c229893f16a619ec5b88b7b0826299c149493f8fa62dc43d18b7b155629c456f8e5b0bd2281450580d91a56317c7728bcb0ff250c44018baf095e0b0419181fb125624b45d5890121ba402c11647f997963b943ef92cf05d2200a2d1c7df0ff2168c5c548df82b215345b4821b16e22ddc5bd80050f1a09cc5a288870f461f4c46f8b23104e481c4ba8a0514162834254857b18be34d45e58d231d0e133449f950516a524fe5558a7115be09cc2f4836515f2013430084fa91bf1f4c5b887a316f60d4c0da8b531cb6)) (q (ReplayFast.packedGroup 6 0x177c26b84d304923d1604d8c038c8e300c3204249aa8e207c73282491e89353e07f8885103e32424edc5eb2a611e4e07f8885210903fe40f80ff0e4217fc07f903b103e1e4c807869d0d7a044c2f084cd13b6551c6a790cb8faa09bc5148a2b1c923b946b18fdf167d276e81d827321962ddc5a98b4516e22da45388aab15be2be43e98c930eb22c8c4ea89db18be34d46918364a19709cc1378a29133a238449b8e490f1631648658b4d1aca2d2a865c7d52076432c6b28a65153e2b4c5b18b3f15e62c741b2c5eb06c9432e3ac8b6aa01f177cab1809b0226191c320809518053c1627f849f15a131de9b28b08877f0efc125479381fe1e4c5a981f728011e4e07f903b03ee551c63b87931a9f2ddc5a2951b161d1e4e34e881f201e353c1a384091e0a0dbc3c982470c6e0b7c92d500f872a353e6a7928a9fbf2c247eec7a31c4d353eaa387d5207609bc513802f145e229421894dd14563b94514893712921e8ca288e270e5e368c19a8d0f14fe281a63bc81f0bb6134c7f98d4f18ee3c162048a949a9f207c1ca8c7784922c8c5bb8b45161e1f4c9b242498492267e59f8b132a022bfa124c4310bbe04048078de7133e0e1a0fbc39d0f160dfa07fc81f1fba07dc38c871b0bfe3fcc6a780ff02de2d345a48b37162a2d4c7ef82490d3a21ac5148a2f1ca22294a9c881f02de092435d86bd2a162bac3c3883d18ee10c494f89d70a3a0f4c3e1886497b708fc3a940ff83ee3f7440f80ff17b6353e40f87190e363fcc0b782490d761af400a8819021a03347f18785198a050463b929f1e862b8488a40ff903e07dc38c871b1fe605bc12486bb0d7a005434e88191fba1e1c7e2883d073a31dc94f90d301fd31de5dc885b055a3c4a07fc16f253e21947a183d3081a1d4c07f821d019a040463b8b23168a2da457c8e811a9e292a63bc26f145231dc19a8b1d16322c4c572896b886225aa63bc9371ca24a148d842498bb6177c76a856d0c8d07de2ff81f7103e3f741248bdb873e31da124c1f71fba207c40d834d069e3c1434e86bb04921a04660867f0b1a3fcc3c284bb2195092640f881b069e0d347f9833304921e8466081670c8a12842f0810117b62ddc5a29545161d2f6e3ea8bdb25172cfc9e88afe97b74a2c2188bda8493559412488650a324c6a782c81f1fe6176cab1849b0942423c31e867f1e0a44ac41b916883ef3f742ff81f6aacb1d2c43284bf2635493e3408bb919823c620fbc787103e206c1a7834d1f8a20f47f9839d01f6558c35e81f70226178424d874b1982216442b924eaac7176c2ef84a10136191a126c2dd049955861708420aabf18d450a8c4704dd55767ea8850975b2eb46e1485d90ba28eaaadcb2127422c32aacc3351445555e1cd9168aaab09049e549c5933a23c42d78341067e2712aa9c4af14f155461a08890aa9f1f4ca8b5549aa922ddaaa6cab9160905c60b88b62aa8f2f545b84793868e4e8c1e7807500e24b643c94f239e462d324d5d2c316f9269638d871913f626944fe954713551f3603987ccaa971d343a785490f261f3603887ccaa932d145be8b0f2a8f1e94aa2c7d3284a274c7135543a84a2b8aa3bc78707264a82854c347242a49dc1b8824301de01da7eec34727b2102485488570cfe1a045dc8fdd17f649dc0b78f13106e335c15694770ea542a6204925b19821f0c3e281672152335c8f982b1089e072c32055418ea2063c3a6553fa3f60aca865d0cb0e961d4c28182dd05a2492438c8f13007d54f6216831b08bd0a064548dcd00920894140553b866a36daa9cc49d25c54b1689592c5263554de1ce8c76aa6b1984a2ec1d70dad115e4df89ed10120c6c22b86a70d4a2e2ca2e8dd888af28a44f689bf0db621cc22b8808a3d347a473855339c924f12a98c99d11c224dc1b2552f8636200a28bc85f0a2e2182a96c61725b954ae26684f8aa530cd46e55527a662289aa92c48706021202791cf2316a5548e3088c76aa4331cc59e54a984821e243a7926b254212eca54551f848249aca8ec2a1053a0bfc13851239b3a448aa8dc7d30f46545aa8cd42515fd545e71389d31bad54561d08dff0a25544e4c6884587322112a88c6112109543e514950d866a23c2a85c0150032005c01055098a8a1632a83c32b047e2b32a81c9e511dd079630981e50df553e62b18555100d497e6e6925f1755526606f86610b6151d606f85b091631ee41158bfc8b9b00a42e647ed8fda22c236fc7a50dbd49961f1926495731e8c55c447190ee11c29b8c34f28e93a6e33d8e9a8ec720843b1485d90ba3f42228c4df08a1369e1c893708823163c2084033867600ca500c87b1402369c6374ab1a42e2ac2888d1a922210eee19e83baa3cf028c8f34f05a6363c12a49d4352925489e05092269ee3485c7b844718c0e11c252fc6f114bd402633d90089f0700a47c15475903251d2838c44720e14e8e1a393a29f6f0d347db4e9ba93253aa3b1cc750ec5217642e8e9aa5f701d497d51f3868e47ca2d5c3530b55096e388825a846301d4118516f8b7a45ba228c71d08a1118e40f8462949717ac5255181803e4602445c335111500ce2c98032a9df0caca7c532186924c825c7c821171d4b2e2a592ca983b208460e52f587524bd2924c71b249153ae33d85bea8ab1494a2a533386924cca940c5252501270e1a389c28027) (q (ReplayFast.packedGroup 6 0x2074669881b078a191c2508e3499a7010c022877297bb0d349e74a4789b2477231cc0310e3a1c7c38b8a4689e321e465d44e180621c7438f8cd30f0213c216cc879147506e6018881d0372539495b82d915ba4e4c270834d17d913866a5905f2426129c29e869b21ce2f7415944638032005c78141b980624e4c0dc84e10bfe516a0dcc67f103a06e476292b683732ee433f881d10363b141a6937108c6484c0dc86391c694e4e5e18641103a118c95bc71d0e3e3c0a231c81d10360d349098462a4e7025c04a94130c793ea619a8b1a9dab4d945b84a4795ba2e9c022803f148d38d63b9876d061a1fda669c0310e3e1c745e1863d1bbe011457091dc97b313548c046399772129c31c8bd900df1fdc0374ac98faa2da2134c76f04d2084ca43930a934b16347628045007e13f2278cbc30c7a377c022803f15c213f224ec77315921db216cc031103a1c5c3bc88df10360d3c78192130ee61db424e8fa9230108663bc8717103a552c11d905e842f15c42b6876c806302f440f86b10bf600c443e8cd301fd00c605e86b10062207c2fd85df0e7213ac10b834709ae324c10c89ab2a92551c3ea95272729086640d8ed51349085e05e86b1006213ac40f85fb0bbe1ce427884d709a61a543908045069a206c10c821727260b64211811303ee4adcaa442d9869a49cc1e483d105b238d2278c6b10bf6207c27880fea247448c57b53959aea4e529e8c70d0f31392e5ba8b7d16862c346ba8e4b28494efe5ba8b7d16422c346fd8335274f09646f752b7a7ee1f5495b886d144e28ac6568ee5109e50f49ca83eb28a14e566398b3ea56f2dd45b78b43164247a458647cd8f9a558268bc34f1a2d4a1612c87db1bdd3e267c4886ea4c3498432052838126025c1848ac907a20f2414d8167106945f65968b2f166a31cc59951639c361d2c29f8076a2635074591512395e631cc578510faa422cfa739c84708b9386e3a782df0e9535d63ea8d748dfb0cd4aae44eb90ee19d470d85171476103498d854517be1bf437b94350c2a07c223bc04d099a21c205ec47700621a7405e8e73207613ac79193f927ee458c64b910e89d739cc05e85ff08ee21e4891884528ce4f94675900f09d62c44a808afc9ce702f423b80310d761a74739500fa9822cb2739c5ff103e3f8caab8785071e0e6427593e519d6013c3ed94b715fa21c45148259099a4ada6cecb1d16462c846398b1a88ef11dc35e86bb0d3a367473980bd201e3c8c9fc903b27ee443e842865f1d3a21345bb8b0f14361f4c9be508596ea2c3412c93bea01f17fc40f8fe311be555c3c28793107a0d3c0b7801508e711cc18344778bfe367405e881f01fe176c2ef839b021e555c26b84d31daa31d434a9457088e0ac41a683c9103e210440d8477042e49ca7a2ca6115362b3c5da4f03808a01042f24d9d817a207c43c8d9d10ba334c3908449088e17fc3c99471201d39ce64c80bc98af2c8419a8b211c9a2bda4b5c271053d217643c885c928f096457f48df8e364bca183c307079d13c62ef85db021a134c27892f31fe51e4e7f98113197d1276231864684932dd45b38af712d62d0a0b8caeb16a2315c58a40ff8bb6177cab184d71e8902f607f80bd04921e4c0b8849d166a47f45bb8b45161e251c57c449d817a1e4c12480ff00621af434e881f10e628a45178e51114a12743ed8cb70876237c78184cd0bfe17840898da91ce51e4e05e80ff1ea602f4124804f01fe00c435e86bb0d3a21cc5158a2d145e3b944e088a5093a17fc3c28793087621c426683be90e3140427f85410b191e4e3ed8b27221e2cac59282e5210912765b18b3f29722c2479e8af2849302f407f8f530c0602f407f80310d3a207c1248793072a210c1a98873145e229451389e114523924728894922621f6c65b849d0876237c6b288710e0a00f43d18bef2a322ae45fe81dd054a3e0c826449da65a2d2c24e8870a2632cfca5c8b09165e0c84832845f0202073c2f084ed029932de5928afd196e2cb23c9c79329b233ac27583dd9bc22bf2124c0ff00621a744398a291c9202f440f935d19d64a0c27540bd81fe00c434e881f0bfe324c6e881f7208621cc5148a2f126e394472488a50db602f41249004817b03fc2ff881f192607dc82180310d3a02f2124cdd107ba09246b284cd0bc2040488ac38320ca528a821cb3523fa2d4ca648b68817b37444398a29126e02f436dcb2b16922cec5778b1907aa36da05ec873145e229451689c1144e24a4514872304e618643ea83dd017a09221eed32d166e2bac58a9199164d02f649b8dd1017a17ac5738ae915ca0f54511859f06bd02f64708057126e374405e86db164a2a2c58993a7236210ec6f7910d1b6e040c12e8bab07ba40ae47f822e8db754d482188e100ae39446e881db22fa1b6c2c0902b0876466c22f8a8302fe3762815c1db0db616048be95352086238402b8e491ca224dc6e88a87162244c4726910d0e1a10c40bf810300d6538a05ec8e100ae39446e88ae715d22b9453d843b07aa3db4803888b235644345118c2f017a09748154873a72a2aa4a5188728493092459f5085949a2a1c57e8ae70642389c79e81db0bd654d440492d51a9f10d46ca479399d62c92124d4b915e62c742868b2e81ff17fc07f88850f264fdc9fc8f231a9e26ac124869d2abe5522124c81f0bb6) (ReplayFast.packedGroup 6 0x11449b855658d6255926cdd429134246fc6cd55658d3a4024884d10916f940264439008aac7090c3a651f18efa47c2ab0c9210555557e573953b16211e3e3dd878eaaa7479c75c554b83be117aa9fcd2b1b46554c7e653778e2e4dda620c82718823a1a91ccb2724722cda22ac45514353a0649b8e80aa7351a45fd49f593ea3cf2601c16d180554c625485b69f2f3e5c57585e915dd549ea3793eea4cb2cb459994bb1e71118e00a8462a07b0f8c81e9264aa432d2459b8b1523322baaa8dc4a91af1542e12c827eaa032b3410582709b8b4fdc6e254e58e3e28fa76fc72b1dbd25fe4bf8904a0a30c7c82854e382ce3302a6fc7d304be4b3aa6cc3d51baa427448483b4a9930cf47e64fe5803a3f92a60cb270bd22caaa5ccb2716562ccca49ce5b195e49e2a43cb2b084a2ceaa1ed43d16c54da65709368a8e30f5c5d954578642537aa1ed27916e94d7e1c5832904ce4d7a628cc5115fd50d62c98591225a22444bd84cf0b021b54162865d11653e0e695833d084a00bc4a8838100d628d40ee8f828ee31e0c3b8541f96c22c6476b8b04883b218c20e885e89431284323541d809a0a6a1d1c29b053a0cac1d152f180264bc2a09cb6f1ac62dd2a00c3a305314c8e3c49322a013440c804539d9e122dd29c9c23f05314d0e3bd87171c3512862b684a1180535fe1cb8d7ea5e71d4410e8c6a87c30f8459752b783a63652948c9e127a12f9e0528be72501402633d81b510be218c80482e10f954a369fb8d2b195a21349f95283a9aa44f497852458a6214ac36a522d8e0e2dba8f6cf5910c947ae3c69244a3bb2dd45b787d31ea9450e38e871f011d4026261853f2012191286bc811076d430638d82390e990b76660807710ca0b743a643c387862f84432503187224a821f0cb1d07c22dd220ecf6b083940468a1886282d705ac6014ff98e3a1c7c0464fd5961a389c5a147438e86063a7aac7a321ae2092789c34d21813bae1ff832708f91dc613387709d8b076422e4ec3868e514c20282d1079d2a662508a989d2b1c7440d4e5587d61bf268bc3eb1e920cd47ea4c918c1e54da5c1cd2b195a4a348f644a58fa612922e0c60f252203cc1ca85c10c1e0e545c1818f10853086a4e85c2948f163427c49fd872653c24f3d03129d5272e33d81b510c640c48a585c6934b182c64848c58f0a308241ac34b17d91f3640e90108dcf21dc41e469b842e128424e45cb9eaa28fa271c0450086023c3fb8770860b0e548a4407f8a861632037c03100de01fc38e871f060a05b40e5840688e71c5c40e84db0bfe3c142f08843026e013a182c0310efe138c018807f0e3e1c7440c806f103a1aec18280450b964d0c0b7883d08e6210a271c0310efe138a2bacbdf253d13ae38b871f0e3a47ac4f389a71dd627f2271c03109b600c403f871f0e3a20640378305012e02440b784dd889e11b2182c30500ce44e43b8430589ba4c2c3b8808f060a345a26ed3e10612345c0474407812602341a7846c81133a54435407f80de101c0e5803100fe024c04a87f7103a0d34044440780621dfc0188bdd006220740378199080d0da62188b4284d32c849718b42833315cc2bb876c81131dfc134407f80621dfc0448031103a38d403f8093033215d41b4407f80620224037881d00fe05b40e584d526e211b6a9f83d0880f15d424e807f03320da668b921286071b9c375883c83330c14184876e811300c440e806f0aee0222037c06f0062066438b871f0e3a0da443e8cbb06061a6c047808d0fee1dfc9854303806202445e18da106050da601881990e2e01bc27593f70e3e1c741b4869b011e02344fd89e7134e27f43fb87d526164cc43c089eb1c4e459a1b4c06f09d600c40cc871f0e3a025404b8091089e53920ccc03117ba0662181c589148d06660cc826b8efe00c20ccc06f0062066404b881d17ea085c323816f012213743b6856b04d6207430885010516210a126ce27161d066603780310332086643e8a7c833300c43bf8e55069a00c440e81990432507c049816d0fee0f3c109876e84330d34105820d0ede44e41e44199806220740378e551c6a1844421801b09d6066410c9215080e0da492a86730b16507ca498f430a0508669fb83d3103a0d3410c824d283e024c3fb82690ede108c12788c5134a213c71c89cb143508661a68265218a1fdc1818ff922720a44941419980de184400f801b09d600c410c87cd0e9a1d2c11c883509c611b40cc86f89cab00c43bf8031103a38d434d921298db1f545b849a5934a2c8c6368b1a934b26946368b45245a2c3a636c86d144e32b46fa49a5967a2dc40dc8b06918b2c345908b6f168641bc19a8e548d3705bc6368bc289c301cc46241b99d8621b2037c03100de025c270871d0e3e02440b78bc30c8e14f40dc8d4b0d360acc0d08f12837301bc27080310e3e1c74048816f0c8e2f0c29e8097012a06e498d8f131cee3f4422744e189c20d349e780308c731c1c3ea83c48baf0abc1e744e1837201bc018881d29ee206c2eb809080df2694037863909c205bc636cc6d1d8941b65a2906d161d15d624e80670aea1dba4d2c0310efe00c403787170e3e1c74270867f1b42269289cc30f0fed01be018881d03724bcc03750e78faa1e8c38383c58f2e4e74436406f903a53dc873881b078a191c82f84a100de0c3c1859138a1cf))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x366e0188c838d622e3a37ec3931646207c5a9839d15f203741cc8b4516be320c5b486e716fa0fac32a86fc99072d4c44bc58f16460cd45a28af916a62aac53886c103b6192c90185eb20f20c544d18c5f0d4631f445289bd1a1e54f444b9124878721241e14c4f868e0dc493b80f505be01da491c5492485234650385b2915f3d3c67a94c4911f0fac2188db91b66288449b8e51114a0d746ee92508ecf39446d945558cf61a1459486a1165514ee38b8f7488a3114451493f108ef1f545ca876688a334342288e5b169911466868e491cb6509458043c38b36054c30c83c316fa4fdc5b787d508a23a3c23b8b67240e209c4ba8a050aaa2e3c4f08be7273911de364897488a32df43ea8b6f245a4fdc5538619104a11dc7aa8a051406154469589e1188e4fcc3cc89a110da4a04178888e8787054c228867b0c7a3d9c32083c30a0a179ca758b7f095214ec25c916f299e030c9f18f130f424bf421194290faa0f1477a903a88a311440a98f670cf6190431e83c30cf618f428287d508ee19042f9918f1dea2dfc7a1853b097245bc5b58191018642849f18077083e313440a82df08463eda23bc82d19060e82228c82d140a34aca1884a92a090f0e443867b0c0a50ec5bf8f430a7612e48b781910186025404b931b1e260f0c94c415382a611444578b7911a22d3c5bd869d134228a47248a0116ca313c2f385eb0d762bd4491800516e6509412584771615313e5bd869d134228a47248c4f163e104c4918b73284a2c2c120838b06de2064a544c4f8d3a2dec3ea8a01134228a45138a2b1dca28b44e08e49133a2d9456b8aa314d21c8c19a910d12462dcc3868a2304963f1c017943500ba017c33090391c0923465bc8a010be619eca758b7f1d3645fc9de8191198122be35888af08a2054c34e8e8f11a22da45a98e5b14162f2c8c18923000a2ddc3868ccf0eb62c3c1278c4f0d7a1aec194935091a31a74747869d08a629c45558adf16d22d4ca048b23280a0cd45058a03141a3b945e58ba11382460c4918b770e1a1d6c7e387590196366c36a86d70b02069c468930d1b75366e330943524ad248e38b877b1211234619a81a7113e037c0c18bd2834f06a40d38382915f1a7445784510be62342228c4510d622dec5b6869d1342289c3838aa314d218645b28923169e00bc3ea89a1144e27845f783a114563b9451489490f461c1c40091bf0e5e1604257928103fa404a491cb6d16f61a7430c859b16ca1f544d08a2713c20e845158ee50f4620042c08be7237d114634e8451115f3a3c5be445182a61ac445784510d3a366c4918b709b371144229869d1d1e40ec5bb8b6916a650243e98ccf0f46396c62180d91eaa281450585811a563b943fc9431100612bc16083231ee6133a457c15308a222ba491cb611cd62d2a457d15b115d241e1278c1c915f1aec35e869d15562b7c5b88b6916a650249a880d90e0e396c10e8a05141628346958ee5138250c46ff84a9095e136c4578b2308264d7c587892310ca19fc2c68907005e2be4a9a8a3492472dc406c8227044208743d18b5316d22b7c5558a712a12241c57c95351b9a22cc863953e920f136c3008bbb071a13ec0968376915f37fc17287a315be29c422987f51dae2c3c3c183290ee22b343e88af9100654d45d844518d3a3a3c2288b708a0f4dcc57c44518cf6322c90341538d3a11440a988af16f62de41378a29144e28bc49488a50d6224dc5bd8b4112762a8c5348619110e2d9488192c522564f645a78b3107a6374458f8f6d076a43f41af835d220e02c40af81fd0a0d22be0a984510d3a22bc84a8b7c915f1ac4391869d110e440c96293d91ba2366c3e9882724ae1c346978a0b141a2d4c5388aab15be2d145b494091dca2f2c4e08c4323563f1ca1a415388a21a7430c88af14d22a8c56b8b7b12762d045b68b730fa61e8c13783bf181e4f0c31c8a271456097c18f8559092624a44f08ee517de200429185131316248c680806323ea054c1ec8f6c915f114434e91090d62402434e93cd20761a745bb8b5314e22b7c5a28b7116d25084a048e5b0fa6310c7aa84b1095e282c50685811dca2704267905123564d52228c69d2212114448388ae92131aec41084db1c6922be3aa869d1f062dec59889a11452289c51789371ca224a445288af067a2d0449d872322564f641e98b1f076a41141ae890923713e0e39187550d3a366c45793d89b3737444138a051406283c69a8929188e2e8445289a123fa2d1459a8b2329b20e02483c451258a22be358888688a31a7488495650d62114228bc1fd0aa21614116890713251146228869d29a61a7428b83530c321c1c3d18d9b14d22b5c5b28b4f16f624ec5a08b3113421f548df93c3209a18e418f8ea5145a12c4257859d0aa227044574d9b8d3a3a3c3d187070d3a2d4c5558adf168a2da4a108b352812396c25884af01b228145018a0d141e2e844e088a523563e0a28bd4d30f46145c5bd8b41163e2cc48df83d526e1145e3d18827240e280c9b88c4713422d149a98b2288a3221c34e85170f4211444318409110e218c1e98d9b26e34dc4a69cb6d16e231b469753718e0e4dc45a78b7b163e268419a8a29144e254449b85a506bd4dc63838827155a28145018a0d1a6a311c4e089a129a62d4c5558b231142250a228c6371772004c16a83cf079a) (ReplayFast.packedGroup 6 0x536c06485c526c2006c00e80c51c1d03263c594db103e17d462c8f0310ee21e425c84c30192304c68e84cd09ae1a746c986bf089a071481d8d851e0a3d3c3ea8a29145e392445280f70eb2549a782c4a916e24a6c5bb4d85a63636141e54d938bea40cc78240f7965a359459740c98bea207c3c58c5929b603245bf867b0c7e072469e40c98f16536c40f85f518b23c0c6c980c90d1e3d1c972914b01ed34465ca94a310d903de3478f768193130c25c80770192026c080887710f217d440f8ff301ee170c42d85d71a221f5478b8e511452402413740c9903e006c0648e0ea0132e542aa4f179ba244526c9c10110ee21e42fa881f0d3a072469e81130d7e170c04b885b089e3c5c6e88d1110e628a472891149a232d145b48b23166a47f44458d111b253bce58c8ef316753ffe32492429ef71a8459c45d7869a175a789d3ad00ed3c165bf867b23093c0e40f89a4822348bc6138ef5018204445bf86bf200615dc14593369cff1edc7ff4deb96ee09641b54d93968a0f548cc906d2a5a2be26c2c34f1e25360611487b523c933863bf878516ee2dc41148ce09adb24dca9d8b5293f3150c44149f18ca251724b5cbfd1006077416082752871141e5b485ef0a0d238e9208b4e8d2b2d8c66e8b688bb3238c5ae8b670c962d422c3cb1b16ae2d842c7935a8af31adc997457390ee1506430885f08163d6a28fc33909df1c544a844a587d645b221bd20b01e6216c89e84c30b910db663687448653085c28e4263aa0e4d2a0a5c07719823dea09ac819094d019e07383b2808318040204043872e0134a80829e808301041cb804d029635fc07381e30086019c09a85dd09a6107a033c04300824cba021c067008201341cb814b01e6033c6c98043200615cc2b487890f061e2c00284fb09524f0479193f90bd231ec2c78b5f16ba2d64085cc7316ad010e0208d7f03c601341cb814b01ce04d495c804d072e01046bf81e3026a364c0a580e7094a042c02141358466098c00b404380ce01341cb80410296039c0798d93004227e43f9804313f6307432f81350f121e2c4d391e113e104d6a558ad08217007c3f993990bc2207c35f80052a3a4e0c21b4067808235fc0f1804d072e052c07380f3094a364c20985410766042c269806700ee08f41958acd0f061e2c27780050d7d042e0858041009a0e5c0a580e701e612942a084d30765042e02085dc80cf12dc27d85872a12150c4324041872e0134300810b026a1e2c002854f021a043c25280670826150402084d306523e748e5836f102a08f403b84b706da13ea194c601021604d43c580050a9e1294033810d0a8201042698413021e01342778c750d7e0ca443d94ec89df025c2b4827109f653bca4142b58a961a4a033c2b50c0204d43c5810b0f12153c087810d000a0e5c02687c700ce01044b58233095213bc2728daf04c631d481d8f2327821a542bc86b727f2396c5028d2b251a238c6f540678c02129408581350f160014026801f09a6019c1b684fb096e103c03b823d29de51f413844a5872e03bc24fc1e91efd0db627784a70a72159428f406789a6043c08581350f160014300804d102a206424f8fe509f615a403394ef0d7e162c9c042b5826a1e2c08587890a9e043c08680050c020e5c02685d912d6007c26984fb0af635b403980750b16161c29c817318ea129c1948b9727ee0ad46c08f7f08fa0f4c1b68297049e361473f8a1b1c9234342528e831cb652c2741cbaf16e512962528b4c9b0b2de45a88b670bd247726c0c8190e0604ac9ba8371043a0a1c1e983110fa246dc6958cad0e5e39fc5b74d6d8c020e5c6b68f7f03d217426b6c39701de04ac6b6496ba8da0104119826318ea135c27d8587081e0dba2ecc10f021a042c3008397009a176409581e912d631d42e884b7008208cc131496b812e25ac00f84b704e253bc03b496ba8da4c122ecc54f026a1e2427284a90f16042c08780050c020e5c0268f7f019e03bc6b684b7294e07e4119826318ea3c8c9e085d910fe4fe424085e91cb60ff463d92651b02280c406858f0b22286c5ae8a93158e29649bc91728bb31adc2c584fb1b421be22a0c2330692104c9d94135821e18042a085d9026a135c63a41358c02176409a8329159a08cc08684d30baa3c0a2a0c10b0c020e5c02680f301de04ac4b594a70a82134c27f496b803e08cc9358d85002e135c5684541a94e12dc2078077065625aa085c601072e01343c18e831f6e042c63a84d90bb2140427f80f3294e15ac25d8f051aa9042e3c18397009a3a0c300810b038e078c0468f7f09aa03bc28084ff0a8235b62078d6d00ed3ede1338329053d0a0e14187729cff238c428496b92d61dae04b809306520a7c033847c8bb30e5c0268f7f0a0213fc0f485410ba3103c9b78076826b0e5c0268293026a0a7c23a86011efd04d62e88397102e0dcc1198e7f009a07bc0f181350c02052a09ac04d026a1764133876b00ca161c28045d984e2025c2ec88708ba30e5c02681450ba23dfa7c1c33b01a20d821aacd2b1e0e088c3fa8cad0e0e36f46fa8fe906aa0fcc4a888b3217e19aa76ec7171db93dce42f85450e012ea6059818717513d9e3c2860b24dd3a6e07a83950c1e4c0c0a74e6b8b1e2d7a702c87710c2217c344913c9bbb043499d92131ff51bf61ce839907261bf403790430dfa)) (q (ReplayFast.packedGroup 6 0x375a134c5f509b61dfc77a80b9a00621c2045c34700de2cdc59c864b0bd61a842c7808b0daa15ec05c8999188e249c52740b98b5e16c425480cf06e2495441b88390a05022e2c7864b068e26f44dd894d188e293a043c347081221844318cc10f8a0654a34823b2745019620c8860808b1e8c5a54015a6a21f5454e88cb04d220a45018c47002a022c435869d1042118a01fc99b140500d612c907e804335cc3f7855f0ebd0066408880d1bae21a45d2401584d22a74465801522ce20945058bcb2849005600a9350802f1a746a44015806a280c6238021010e10c405c8783002e006400a84e2806b2a7446582691051008654e88cb04d2006400b80150fe647649a8803f07662b544148a05006a265c7d289a700421a743508d8f26622652010c019002e005401f8035132e3e944d3835313860ff402287f323b22a74465935104d20ecc56a88291406311c1c5886f0042108c7fe81f314ad00d654e88cb0fe647649a88269002a006400b803f07662b544148a03188e2e645d08a05195a26244b08035067a2e545f18757117645ca022c041007f43943f991d9153a232c9a882690032005c00a898912c200d44148a05140632b469a8c4717420cd4022817f05f2265c01f840308020f4c56a852106ba213c6ab82c91b9a1fb4436886b08821a9445d403f808a363c00c8015002e4d448228a9d119609a44148a03188e0be44cb8995022a00fc032886d10d6108c34e8463102e20841e4800505660b441d142f9953a232c13488291406311c5ca843b15521f4434e8763017330640454045a1ca2a74465826910520cd400a80170032281469a803f18ea01948e48045072e0f4c1ae835f043a033c14b84750289011600b8019002a01148e4839721ca2a74465935104d220a45018c47007e019405c8d8f172a0be44cb4d8f8faa4d4205cc7f323b22a74465935104d220a45018c471732108c9a8833501711d5e3f0935081732a7446582691052280c5d083810706311c5028019002e00544c4803510da21bc67287d10d3a40a43b180b901161d5c4a842f987920acc19582d1052d011600a80170032439482289950fe6476454e88cb26a209a44148a031742311c5028cad08a60ccc40b82f91aae3af4022846285f32a740a98462808b472450689c11406311c8ec8269002e006400a8045006a31d434e886b10de363c17c94e91dc141163f991d9153a232c9a882691e6720a45018c471e013b86255889f0dad0c56325858f062935fe3008d7e8fe72a744658269002e006400a804518ea01942fc85dd0fe61a749c38c1d1b8e022a736c3351c992f6e12c886d1bde28a4407937c953b17fc00c881f002a005c7f94a19819e338a4fdc52520711296218833509491c867b38a1884d300642f38015002e09a440f8ff2883f162c54e42699196005c00a80190bce011463a841f27321a740458ee126a100863608015002e00644c48961006a0084a7485e904d221bc5cc84411cb628145068d0d195a27047b2863510a212ac9cb4269944e32b48fc4249849209a4284d1dd006109a65b385d92089092612491dd1c95092640f824907263cca124c249103e2214463424984922dd440e8781110a20f2124c81f0492221491d424996de1c143aa8b21066a2d0c5b38b7d08622bdc0ed8bdb075209a4127825d04be14241248721183212441e99361145e34ac919849b1cda22944fd845f069a139c189881b04220a6a284c33516fa10c456d8aa714da2d7484a87ff092225446c98bf3129a02e485f810507ce0fa447588bf1166057432685090c5d09a65a18b7d086209a47288a29183148ce2ed85e10d7a1aec04d8c751b520c1a917c5c50a8e3d1a905c69d1b252f6e590833517b547f62fc914ca3c321c42b58500a3bb22147b451cb96a6197c5be45d5904217540e4849ca36f066424e81c92731466606d85b0a31b207c73250bb89b6397c85d856b1c6945e68bc8772a30b205c40a838b2541460e40b80f5246545b62a3837528d216f43494ecf9d9e396a8adc0cf01e616c45a947e78a1e1f9c3cb514b90fa184442248d38982171c00987508a3f0e2ca784009995a317c2c7811d109a16bc16581870a66373444c806311a625dc00480e106ae463428f4009801202cc926451f98be402c28f8baaa257152463751098c0e41ca850c3d928e142565be86a116b935466a88cf09ff335443ff4a3f8e3e3fe48a180912615172e51f80c10b9541e662387fe91e72cdc5758b53164e23cc5a343179452289c5168a2f133a32b44e088a5197a4b3442686d70dba53cc22f852f25aa1a8435286a71b9a2a4c18b8b02a08b2bdc5a18b5116fa2d740ed85eb0d4238b43ff5043879e0f240e18fc0a02747f497a94a29fdb3fb45be500996ae1eac5ae4f7b88622ce27bbcb430caa2cda166c2a505993c5e97a900691cb23940944d4d90da28a4516899d138216dc59b8b4715d6076c6a64f0596fa37ec435443990a610e45404f038d0a4042294c84d10a214a40be930e9b2733c421894071451361619a83831de610c47bd4bdb96fa2d9c57b8b2116862ccc064919a82232d145918e1916f903162fa881f1e0621dc3c5884329b6044406240c992c6311c4b38e511e9e1eb488a40c5818a131c06441c58faa34445148e511e2d03263c58f0324863d7442b8bda818b17d440f878b18b2) (ReplayFast.packedGroup 6 0x41320f8c8210bce136c2f0945b039207c42e5c7170ef612720f8c01b09b6179c0f882df18ea1e0c3e585490a8a13e20f8ca9d1042179c26d85e101820d2c00e945b0392172c3c18f6b0f8e127456881f126ea0dd41458859002644f499b8f730aee1afa2e5c34b00360e9c2e54a9d803a006c41085e709b61784a2d81c9153a013c627877b18ea334c2a48f9a99a703041a5942298eb0b7c1234c4f893a1c5c568449d8332127254ec34b071603ac3e3877d15392fee4268b7c97f31a845a44bf596e22d843508b5697db485c530428f902e0dba141c28f05052b5622483c8850f1db414387768533112400a40eb808203aa033c8190e3a1c7c0338d9081d7104c1c5829915aa0d2c6c8836f01d60b7c03b854b1a352f0e3b78bf50fed2b5614c841307162b548408d1b0a963dac2e84ad58532024499f8d1a91c7208464642998f062084209838b152a0a6440c834b149e484c71a80950332396214cc41307162a5442b887b053202443d08d9106de206c29d80cf291a087416f87030e3a47cca7094a7293a323434e8ad5145225244ce8d0d17862d9457a88e316b62d3c2f58c8697871cbc548882895ab0db44d08aad16f52a7638b92a094df3dac6e087ca949f20641a4834b20bd27a6383836c853320743c08a1681230e2c04889c30a9214fc2a58f150532104c4f4836e942f21e464f49fd81b22d5a14cc0911386152414c49e984660234047c71d1d990236046808e93870e2c7fe840f1e250a6676d87c681231e0c40b834b06922064669838b09723b6c14c87cb05be024214cc8190a7e3b32048c7cb06560a6413384d51d9a1db410b87f6811f02440478014937715242e349a788021124241499b96a619545af4997969e19545ad407f8f1a01fc281499584b23d5a4c4cb7901122dea491d41d2801232e167832c918b18145c048378fa2285a418c0f30c1241a234bc58f1b9506860d08696800f088c0038c0906ba061c82347f3872201343c48241206249aca8f8d9f102e0d2c25d8cd28ec700e401d836a8eaf1a1443147498a823304345840d10c51cfe3c28721098e3d9c46292550a061bcc44144eb8a8e35da251c7fb08c111d61c78c6681f315242df408b81f20ecc045801b0fe621dc23a84a3076611d43f988770ec610241a39555009e022c0b280c319820dc492d883710721a4c2a185470a05128e1a38409079e4e8c03884ea81f30d1c04583b300361fcc43b8763081203e4251948d01d60f3c9d184eb80ea0b54349925a89470ecc045801b0fe621dc1a38409205e01d40388693250503e607c808b103e0ecc3f9887910ee0d1c2048e7b0bea031422692d9089e0f3c04b80c7255111d604587f3068e10240768e7b06e2090c41c8f5d0b850ece045806f12c22f0c94f90331e2903e6045801b068e102466b80c3046240ba045c763068e1024251925b01160ecc23a83711ed603e223ac3b3011601bc251925b068e10241c984751ed62fea23ad2d91ed6118a1d9c3b30946496c3e28409068e5554045806f0f421fcc43c88770ec6033ca4683cf060e339c9d182a308461c6c97b823b106e1d3c22784a9038e302c23a84eb168a2c3c3e993d113d25212275c7d510da4a44513447595e62ddc5ac8b4d16c61f542f5864b1a990ece20483470946496c3f983710dca20c439f881a8117128c92d87f30812022c66087c301ea313c37288390e921722045c08b0946496c30587cb0fe61d8c2a4854529d60ecc0278475106e140a274c60b29d5022e251925b0f421fcc43c88770ec60d1c204807500e20b543e289fd189e4a241e784630116013c41b8839106205b404d844f1036025c381914310e2551c68e84cd0d3a432c587954f16ed128e3f9887910ee1d8c1a3840910ae258483388cb1eba1a3c4fe868d05a20abc027836f22da13ac41c88310eae206c04a84a309d1232ea9c820d05a213ac491819f11960dc438c88311035248e27580f900ee0dc48178547106e398a3f9c40910c6248c3f989618cf601ba491c40910c2218c2a58087068e006c465807723e6030c97d48cb80e2067c81747f388122184431854b010e0d1c83382d51eba01dca9c819f041a40ba3b1c34708120e5491e836f06e201bc07780e708c60b4403b876310c2152c4314763868e10241ca837101ce0dbc91e806f01de118c10682d110f23f6c3abc34702e60c1c2278ce689d70244047808d1539118e1a3840908c5138e1e783a3860e0be61068fc8811721e443b834708122cec5288a8b167a2d140458395247a0dbc0378b37043a2ce432586a10b1e0c1459f84150e0a21ac5148a2712923924478894d0e6235746b28205216618ac2578559099e02ec80f408b90f22d1443b8b3b08122ba404583a316720be4324925b076611d441c8bf910f22d1443b8b3b0d420d1c94584eb17d911d61a3840906de0dc453792d901ea118e98f928887670d1c204839326424eb41b880ed01ea47cc0b9809303864aba1d1c40910f221dc59d8b4515d2022c33d925b07460e4c4918c4e8747102443c887716762d14574808b009e21e45a28877103e17d413480ff0d3a4a2a17cc40910f221dc59d8b4515d2022c1a386a105f20e8c513894d0c5a05441838ce7089a113a1d1c87913422d1217cc879168a21dc59d86a108122ba4045880d018a013c57f89a1145239241348b3f082a))) (q (q (ReplayFast.packedGroup 6 0x4045258df71b091e465af8b590fa62bb406e85eb1672076c5638a5904e626847668a291456197433088e11dca04a402590510f21225e06280310c96480c44b8ae90d42236a45ecb170c9622f2618c999188e022c062803118622d645af8f7b183130c644b86a11861225e0628896a483207ca7b88df011909961328c1ca47b1c5c91dc4db08c6418a91ccb29164e2b9c9018b10a467143c98b44718c0e11c44205213a5ce4f128fcc68918dd2fe65fc8b46a3c32d642c78b4ca3b32d5c2c78b4aa3932c0c2c78b0091e7072469e85c48b0f4cb45a9450da026161c81b88f30b1e2d5459c850d165123ce59b8b49164e0f544795037962e163c58a45878b0e40dc58b8b19162245e48cdc6a1209940de6e8919b16762cdc59c90372405466e6e891c90e0e23c471d89671266466c36d51c996562ca435087071f1146be59c842b16510336066808ca33b557c59351798e0e2c6a2c3cbf50b0e2d2a8b9cb35066e2c8a735ce6b16a513ae275885e88c717fc3bf84db0f9a15dc2ea4191868e102437283cf01860644231516d88622ae24c2c55b055624844c280850d56515269dc43b1a75459e656894d10a218b41e981510799363e2a580131b1d45660f786130e0142463ea8ea48edb45e43b650778856384c83b9090a24b221c9ec510b8dae4adc36a50e5929a4672757c551235d0ad643182b510c1106e20d8eaea18b02e42ed48718bfe1e1472f84db21f215ac438502f89be4dda80fc78526ba205440b9047203e106c817505f90ee381482f841b1981387e3c38e1ea1331c6c122508186920d2c0465067a2da219282fc86110c61f147ad50478f8a558a822c3950c2a4b7a65cc879197140c640a881728ed40be1ca932a865b120424383010659407e3c2814a869f0d3c0464fdb8e82171a7e4c7dd29ae20027cdc86d25ae289c32a8cad1bea2d5a7cbc88d095a2eca7c5c347079d3e26a878cf09eaf0e6c3904f158736319a789cb23103a166c3608ee10efe0c142ff84db009e11cc8f0876c9e0b192c5af4ee19dc203145a94ee18f16166c48fcc970bfe1bf2102c87722b102ee38284af005639242c78d5d0fb623c4a5a886b040a289c515894d13c23b9485991a90176224448f87a327862fbc6da8bf09db7081438286530cae25ac9108edb0e6125ae45887b912d53b6e1028335287127ee43b8b490d422d4a45ecb231932207c03788bd13f61a8473dcd51162d22f6589808b07262d0c4428f8b117a443a4fdc9fb1aa30e4c64b49fb903e27ea4d1c06f0c921a440458c99103e268c58a8b19162e2c4c59186a113f73544a968e2b15c9268e03786911932022c1398e7b13462a5c5aa8b3b16d2163c4fd81f715de3b6c5148a2f126e39444528d85066a10c47369251020623c405f8fbb049e1c0c60e8b629db7268c64c8b3b14832da42188ac910d927ee0fb8e7b00de268c5aa858f16d2326459d8a5d152e192457780dd066a364c6788e63020628a45138999126623c44a685b51cda0804315848d0e5227ea4d1ce7b00de1a4464c808b0c9207dc44b89a314823b3659c8aed0bd6076c6a886d6948301bc32486910116326473d81f7112e268c2c78c311b862ba446dc58f1b8629ec5208cf1066a364c5148a271cae23c44a682070c5618b424c81ad016e236c0844c319862266244bc89716bd268e34e86a115da268c3e68b58934703743508b3903b617ac5498ac714b21a9c35287db1ef60cd488583e907ce3b342d889a318be22944de953d22493b369868dee9cf707dc5a4806f168e2d4c64c8b370c923b345758b4903b61a8452a8ac3151e3fbc2c1858108621ffc6c98a2f020a22944eb8e7b08bd3b360378b471ff22cda227c3cf0792070c227458795e2161c59e4eaf9ed6218273dc3e91bb1398e19a8431188e2e8471d886d23721c0c3e887db049e43145b14e59903e1e2c64e4e098d423a4a6c7c3cb25fa065403b4d679e0a2dd20f9c73d1ace28f20cbc19703e510f63f8843d10d935de5548b2a9adf1c3c84c4d4d898e4c8a6a4c1bb0345334e5bc8b7b16823abc59840238d72008a627c71d09be265ea2d86b70bab4e642ea945a8ddb1a1c99e42918182179c9b340c183e2208426d85e70bc2516c0e486b10182044a0f8cf97292903061488783009e179c26d882128b617840e4801d03e20d2c00d85cb0d3a03045b68af5169e2d6c2f58b650dda313c4cb8e09287d313e5bd8b79153b1ed432a8e9c932f219c6b7943e8ddb368437084fa81830a443c185e709b600740f8834b0036209c5028a03195a311c4cb88210bc2013ca2d81c9003a03041a5801b0b961a74a1f8375074e0874123807505ae132c27d85690b1a1bac37680150dc2120c185886708460c3c4378ffb16e21c0c9fb8aac932f2084a2d85e10392172c34e83d3287e0e9c20989a113662df2148c5e709b62084a2d85e10392007406080c70696172c34e849d15a21c0c027899705220a141b8933707a615dc00a91390d7e0c241e88a9d189e103c89e901327ee35246694a9d953a2cc24cbc01d09b620842f3945b0bc207242e58ad1009e127438180c1018e0d2c34e92b106ea4f7c14583d3266e1f442bb801522721afc18483d12026313c89e93f719a635245bc8997131135262f6923916a1334e57c8f8915ed313e2c58fa109524fec72e8827153b2d3c5bd8b5b0b1e) (ReplayFast.packedGroup 6 0x2bf41908453149a2a1c4358a29145628b45178e491dca270445294c3240220244f88f3d0f72353a915cc6723ee2cca905c6b9021e47f2901c0db1c8d2306966878f1b9a23048ab886c976b36b48618bb4a3c71ee41f3822b23c547b63f191cb886621b28b7c6a7108e1b5a8b0c6a72559002662f80091479450e6de8b2ca2770cec06b8360a2472034408907a921f243c1304f979c821cbc39682231f2d3b7e1908de30e563b7c45d8e7f1d71447638e871f294d443e2f990e898931e6c3ce87d90fae3122884cf090c3a2132472c8e50b6125ae030896a9f93549c597493f909224fa767c7051f912ea60138ba88fcf530493246db8e0a545a283c50716f5101e32f8ece82eb53d436d416f8e1a1f9a0b4c169080d03b62f59534811b03b4046416582ca02320b4c16901190396072808c81d303a404640e781ce023207dc16f0119030e061808c815b02b4046401d803a03ea07ec01d01f905ce00e81728037006c0ba509f803605ca089c01b022541de5818655160141ae7bb8b38a0bb135c30085dc9a2f037468b5021941e22945058ee506423ae422f857b039e1be27f9cb7d1bf60da44364faf8c9652426b3d0951acd3d6662b8b509e9341ac2da4f2796064a145ac436986d22df2782cb390b1e2cda22acb1716ba2ce422a8f4899572d445a38b2715d62cdc6558b489d9b2cbc5ac8b0915e62cfc5b1832120ed3b1e58286a116053a7e57786a115d90466728891504fa04641c24e95a71e2d3263fc48718fe1202704c423090137de8e58b6898972df46fd8c4a9b43197c6e14575973e15d46124d99a8222f765ee911c869f154c3af434d869a0d3a6c2c1ef259136062fc85789ae317a47234d41902217a42d847cf8826346c430819f281a330416f854b0f9e4b2c3494ce189b618040a9945a99bf203442685a10e5932ee16d80769907104c075886098ff0c0499c4c558c9e3822136c3350e0a427a105c20b04d91d9e3b391b89817047c263885720ba33025eed16511092dfe19a822920412a661f583351d3d293e3bf8bbb03ea0436086933a948f337c1ae4a3f903a1dfc26d88371aa9258606287cc921325bc4bb891b11762eac0318bf10d46165c8c448a38f1636746708b0e8eeb4c1c2df85c322fe130c3ba483b81e648aa41acb630fca2da231fc0c7032620d43e39447031e19c4303881f0d62536c62c863e906b031c0c9878b0f9b17d440f90af0d37210c2bac3991109118e0c9860b08c50d9e40c8f2706cd13a658984311645118e0c9834b0f022074063837f173e20f41cc88852212511c3388ec687672d145918fed172105ae0b5864728864d821a5c60f073a2e7a0fac4631aa9064e64c80311906031c284416b803a02540b541338c220dfa063c1f5018e2ee41d9819309d21064099823d07264f2c1bb834b267d15c67898b688adb013c43844e989d2031c33a83b303ea19fc01887810f261f3426d85ff1b421aec52344e989d2031c33a81f500de3662274c1f5006221e47b440c7818e0ece0fa8031103a54b4099c1f500621dfc3e684731211031e0638d5103ea00c409980c7106a07d4018877f08e50dfe40e9266818f04cc1bf8645018e07d4605803086ff0dfc0fa806f02660074018881d076614742b7856d0c82031c2f243b38a7e47b21bfc1f5006220ec43c8cbb10c6013c63785451cbd04ce0c98132865321dc53e419383ea48f40184133865204cc7b58865032619121b3c71d0e3e0232099c32903ea00c440e806f02660d9c74a808c86cf0ca40fa803100de04cc9e7432983ea00c440e837f06521464046871f06ce2194037883b1eb2293c40d437f83ea09aa1b3c1f50062207429f877f06530d9c54c8a3f06510d9e2b887f706ce024c8a1869a83eb07d4274916f114507d633d82d903ea0ecc58980c50bea490c7a38aff06fe033c0788961167a08a463f8ed686ff19ec6a041f58c1631542ba88770cf60b641d985bf16fe12a48bf816702da45ec0fa896117ba0dfc7d795470f4650642188c651ae23bba1bfcb7f076619ec2df917f22f604bc0808c5502ce25846c0837f241644ea6c0cb1b22da031457d4bdd8cf616fc8bf816f103a2f7425c8ff298ab0ecc33d8b230c1616fc8bf816702de25845b88ee1161e4d943e984b916ee2f7404649cb98aa368a4b0c4c919824c722bac96100de279c431860f263615d44e54d43879e0c1c1594cb9a6323d743e2923698631f6c6f84bdb8eaa2c4c57d8b23227e10c45ed488f866a223a5f9c3350862350a5c9cb9307d6360450d4a4ba21e2d0a520cb1315722c6a4fdd12315f1244e3de83ed180d02665a1809915ed236e9d08b04917b1e8c5b048979e0a2d4a0e2c78729b607143c9c01f003a207c2ff84d30bb617840e487928f23080c6f241c58f2248f46a8881f19721e1ca6d8a6320263b842ff881f038a3bbc0808a29145e178472488a5099a092c9f74791818a48f4018881f19721e1ca6d8a631346022c9209319112e1e4459b8b4d162a29545618a8f15d62d1c5a9833508621ffc5f989fb1cae289c1e983e707d2364c12f89e110ca04149199160912f031440f878714c648f4381808b006232e459d8b1916922d545b488970b1e3e2244bc81f0f0e298c5b48cb916761a745208913145204047288ef28f230314018808b117a30c444b8b3915da2d7c3c8869d1226)) (q (ReplayFast.packedGroup 6 0x5ca3f7cdcd1cfe08ac39a46ef9ae61fbc37749cb908e07824e2c77d000922be4128caf254d1eb619a8ebc8a1b0b1c78344d98d5610d443743dd8fe23e7a0a3c729248d04666e88fcc806700cc3bf8119028e00cc1a8c81d0bfe3da426d887d218a013c1cc8b9e83eb3f8c4388399009d04660a38033164a0d4459981190e2e07d208ccae702322c9c1ee80331a5a345c39c8b1086a30d440a38ae7023200cc40e8a630bfe136c8628b3524aa013c91e81930a190d4660d8032828f293c019411982322c940a38b1107ba0d445998b35115e1eb470a4351818a0d440a3811900660e7c51b4119806635ac019883d0066207408c87790cde0d440a3804f0ef2182c26384ff0a0613644fc466f8c0e329208cc033107a2cb40a38afd285637441a88ae7028e2c4459987b507ba00cc40e8a4d15762a1c4268a4714360fc41f98949126e1cd439783610e06034408c921f049e37342958f7d0fa248921a8c03306962bf40a38b1107ba4594592835116662a6472a8a1916590d460199165164a353c1a58afd10ee2cac59a9013064227141a8866e938b353c3078c0a8cdf10c4019834b15fa0c840a38b111ba2293455d8a87165a50ac5f983e7018e2ca43ff86a1145628bc72b8ee5114a095476f4147828e00cc4e286070cde0e3c592839315fa21dc59a9013184a272a0a3c9c50c0e19bc1c7839324aa2ccc39f8afd164a0f746968147143a3b9475c857b1cbe00ca4e2c66f24aa09a4019466f946e00ca1eec3dd138a2c9c3248a4d15762a1c337887710fa2ccc59a8b251bc22c4425280cf241d378601989c5164e0f74303837f15fa19bc59a887d164a404c39f89cb95722cb2337c03314fa0f765958b35139619bc331864d07b9272e332865107bb0f74599466f938a2c9c019866f164a272c5998d6b90f2353e3058e449397353c3378b25138a2c9c32480330c1628dc44185c30b7e0e3c5968d2d019e12a45888dd12856272a6a7c66f164a27145938033107b0e6451b466f965627145938033103a114c3bf860b107a22143378d4f12c22bf26a7c03304e6351e02782688cdf00cc4e28b2708a60d2c1828afd1622374480983211a8e19bc1a8c5810fc23b9c1a8466f80662714593834b15fa0c844248a4d15762a1c337845f08b61b1c1f38bb31716095472b466f92ce258c7288c4724a21ffc12a866e9a8f114c0198de312ce394429b9114938b166c4e286c10c960f74a5d4c538efe07d24e2c033103a2cac3bf86110dce2ccc32a88c71651185630a8d46918f136c358945a806700cc4e28b2700622ca43c288c70caa192c59982051655231e4e280311652353c4638b2b164e314c57385eb164a076c59a86a11c5a448a463cd4f00661e145978611166a1f6c46390131a2228a47288e491ad64ffc57e4d6b977a203c6eb48c79a9e1844629881f118d353e0198785194e114c6298ae700661e144e28031165e2aec5438b2b1a9e0e3c1cc8dd124722bf4027899904b230045d08385177a041440f85ff218a257c266875e9a9f3f8c0194c53806607dc57e8b2f0f0a271459380311652163c7278dd12439231e0198ae7165e2c44463887718a652cc59949f9898e54242c68d6b0ea601d484c49c5806627146a7860b0e42131c3c292550a0613fc2b389f90b19353e4e2803319b3181c39f49c5965e271457e803316222cd43ed93ab164a3364027860b210e131c3c288790a065134599857b0f4a3a8266ccf57006527164e2839316220314599839929660e745738b2f18a72c9459a901318a52716390803291a317d47da461f8e320232019cb2f23ee2ccc01983dd818e2ca2019cb2f23ee2ccc59a87db07ba179c4688b2b0d4200cc43588791452392430f4033966a2cbc8fb8b3307ba179c4688b2b0066448c5158ee5166a47dc59987db165a03143d1920091a300cc342887720d216fc431885f033a0b8499443dd965e47dc59983dd1656207c019884510ee181c41e8b2f0f164932422c8770d0a181c2df88632256217a409c87714220e3c99243dd966a2cbc8fb8b330fb600cc350886b145239241ee88790c16187e422944c87bb2cd43508b2f23ee2ccc0198b2d164a0f7457380c51a9d0f765978b350fb607dc65b403399b22b9c0188b35165e2c9c594858f165a1c144e280330bce207c1ee8b111ba238ec4998e6d233a50ac8a5878b29661b9c59943dd903e284464983dd164900ce597803116522cd466c8b2d164e2b9c4e2803315ce2cd4593858f165a1c145268abb150e47dc3ed8b3310ee3cf45928d111bc228a45138a2b1292267472488f1005e3b946ae8fc71db616c42d780db12d64882019cb2f0b1e1c1455d8a87162237448b080dd11e238ec4098657145226644998e6d11a252dc081861f00653cf61c793250c223cf28b0cb111ba2037471d89990b61271659586a1165e1c145268a87296e17ac350864b0b1e28a45138a2d138a253401789c111d642cc076916102b933660188b35164e2cbc5968cd9164a07dc1ee524d964a1f4c59687a30db62bf278ac6171e293366594858f166a2cb4382839b0c2e47dc3ed8b3318ce21e49928cd91ba2325457e52418c1e210a891c6a110e526b611191231e6119be45d89ad0cdd48de1638f70a457158c17688ba9e7b0e3c91547398bfe207c649804f1ed2397c3bf84db218a1bac39c4d4f8fb6) (ReplayFast.packedGroup 6 0x503c3ab8e050a9244f2562c26b16a60ecc5628877210d2fc65088f52958b0ecc5be8ac516460b4c5a2887d2a212b161358b5319b20eca1e0c3931f890ece1358b5310260ecc1e088d1a10e1c84442838f0732013c2b343c184d6204c5be87a516d22d4c56f8a710dfa2dc49638dbd16be192433286630c7e2c3c30585bf0952368c4e38d2b13be27ac5f58bef1e363b044008505116e018c2c089211316144c0058bf1075230821d9c26b10262d4c1d990870f0a3d9c3b28884876723441358b5310262df43d28b711b7a19241e08b2307664ba48b28abc91a309ac4098b7d16d22d4c1ce872116e218fc9638b5e90272d4c4098ac511a23b8458748d18dfa2ddca058b4518b605045b887a30db505063c284c711a205048064c5b968a09cc41d8b230ace3b52562cb5310261bf47708b0f103e365c0278c5b16462b142b38ed51689316e04584751ea52b16591887916ee2d4c6cb942513aa09b48438b7090272d4c3bf8d6b1dc22074651881324aa09a2409c81d194615c6527839e84d7204c1358ac518b615b62b6859b1cd63b845bb881f0ae221c65bb8f53011644c22b8c879193e44c22b6c6fd0b3639ac5b488970ae22dc438b881d1dc215b430b914921f221c426d81371c6a15dc2ee4571903a2da47708b0f0ae22c8c76b9365139e2d146348f151b862be22b8c3530ae1316e5b4927916f92b164098b6924f2316a135c59b04d6204c3c28b710f462da42cd8e6b158a2df43c58b0f0efe2ddc8989463011600ca409c59b1a8e316c5be8e6b040a204c74d877f0f1644c45bb4e9b81161dfc3c58f529027329c74d878b16e21c1c3d18b0f16fe18444098b229d371de43c38b77246244c26a3c7a51092166c426865516be00c403782191471316e0638b7c8ecb0e6c92046fd9f6a1d9437e8f0307360d4237ec7651f6a207462d8d471f6a1d943e891dd0dfa42bc6aa8c271dea4474371920e8dfb1d943ea8fb51a8e47742fd87d10dfa3a6a6a3cfdb1f6a1f543b287d1103a298c7708d551a8e11ca7edca4f1f6b1f545f04f9fa07654a2781c81f0eca316a773c58f20293a6e2398d549c9f47347094d43822e4d62666c71d0e3e0232238c60710ee21043428f030eae393c23847658faa1d9265dc607142120ee1ca860f1d3620ea5f0c7d316ed1d963e9877f16ed19b66fd8b748363209c5018c4722fa1d144138a0b1dca46a45018c47179628146568d2b172a29c45be8b7703623aac1f187b50e0a537c7f48803109e375c9a6463b9416280c5e58c4715422e5407b435b96d22b245ca407f89621e8c3838adf1556212403f8b2307ce0fa43368aad0a0a281c1ad876480ff1c8c2cd84a908a6208c1e98b35068e18ec33a8bb90cfe221c03292fb281a49a416a83cf0c6e523487d8391028204bc5dd905d00fd19b63d1870715be2aac1f48aad140e19b43b2cb690bd2444c324863a8cdb19d4a4d463b8962114c41183d310c6221ca4d872307a621947b584531046218c44388490b361e8c59a85050a7e2f84a7082b705be0d6c59192770dca0d1c7c59289291a1d9431d8423104e0e448108b0e86b71b043d1870715be29c4555861907d237343368827155a246c502822306b632ec62f90c70b622ddc2f388c699771e8c4138a0513c21f4c9c691f50f3529ce3ea83a092470fc486a91de8ebb136445d915721691cee58983350eba2d0438d87190b7e171454680cf01861cec88c88190f42004c2a58cc100ee2d0c16a83cf08711cee40a875d16821c6438d85c501d2030c2df8649151a2c4c40c821d0e76210c1cf823f1eba2d0c2108a731a8600ca3aec823199a2c4c19a8717167e1c6c38c8819102a1c0c26385bf0b8a2a3406780e901862ba43ae824f04b22bfc491821d047e0d843438d35167628148a049238f12248c3a9854b1975333630f91508ebb2c4c19a80cf1dce13343ae89d513ba34d4790835f07020f4c21183cb2025234e4698243199a17141b884c12101234e1b988d306ed27e6400880b05820bb45d84567898e1e14305850309fe159c4fc4f738fc21aa46974f578faa3442469c81911a6420220ccf5d08323d5a30fc71b0c3d3d5e3478f5d1982090c7ab83751032420426087509eaf3d74121868f198216f47ab4f3d99720d1c79e8f5d0cf6215c121906706ea3d5e3a892490c3d3cf61a3925b19821f0c07a918328a63f6c40d4bd78f721cba2bec69f0c9a15f436a421589b61c5c410877b0ee61db410a8bd69e6f20845dd8601021e172ca2d4cfd9c7213a467e4bcd979a2ef25c9cb7d168a2dc45c98b0e9dcf37e497694a09dbf4e546968a2693a755243ea8edb20ee41ac74a83211d82274c7954edb9e6e20cc21894272a313a8616a83cc97b72f6c58e4e7386d24efa665c9e10c423c223efc7df19950c3e187946a9cab1ed495d4e4fa636172409e8f729c5b38b45ba4e4581ba2bca716c8491d2a3a226f0caed01ba2d1a6b9c06f162a1cf458b4d2d9a5632b4396884d09523ffa68bc96f01491eae3d584b4801319540044cf38cb63b224fbc43513ed331e21a8e72995f063ca234ca58cb633ca612c335198e54ea60dc16d172d302e35e86bb00292fce476811a91cb03744724a9999d600ca277c33f09dd043641093990bb6043c086849c9433286c50a8d0d188e20a44378b5b0d422d920e0ca190382427a50cd4650382)))) (q (q (q (ReplayFast.packedGroup 6 0x226445988ed1122123408d4281845216ac5eb82c3243e0a022d5c8b71166256c456945707ed1426338816d0d6a190218bc183030e04a2137cb03162e16ac594424981d217120aac3b3033204440aa88850a1217642ff8f69231a09245258f2327f221c44fd826f086217ac0ed83168a130ecc284815582aa1046182873882ab1b041d98199022200c45258f2308221f544358a29144e28ac7248cad129a3b9446d8a6d154e2b6c5868b6f16ba2dd4a0983211c4e10cc40487b70f72154c2c2898f132222ec5d9865702aa42ca46dd2cd0f1e234c5678b5716d629849dd91d90caa244c4048eaf0c5510cea6187f1086634623b4c7bf1712517a208c1991e4604441d98a4b00621b0446d891f271e2c245ac8a6515a62a7c5b586ab0d521ed44698a1b143a28544ce8ee5124e389c75c87e311762e2c4c785850962148c20891e10ed1247e0cc81110766292c3ed8c73160e10c412c886d186228a4407953291b7066408892c3076748c41d948d398e61ed49c7884c8ed31da42da80b11c810ece088819907661dfc018884310e217649fc8f2327ee3a745b78b5d16ea359c8df80bb145121c69fc8bf50d4242546398b589087104c43c841b05690ece1c78c5c8333083c90c820f033200c40378871006506660ad8199009e0ecc0ad884316a22d745ba858f2ab5210e0ad820f219221f42ec819902221f5446d88d3162e210c58c48db968e204c5a448d38faa208c745886b10da3a7c0db8441066a234c5aa858f03e9234e06e955d07e60fc42f586a1004a2a4c6ca88a38f4a3df2438cceb0aea29f220eccf50e79083e107804f083a0ecc018441d82b6083c02783b313a6392a1d9c81f0765093644290c8841f06640adc111041e031c3b7884529a210745ed815b16123b1c8e4955882b7056c59b8b1508620cd49d5824d1699211643c90c88edf1e14102420f818e022c80f8785041e1c0c40a8717142e417c08887d5009e34447668a291c9217fc60b90c4841f083c82f8785203e013c40f85ff09a64312107d081041d1cfe5ec90808e4303cc46942ff85fe11f230bc26d13a9070e0e1909e8aeb21f467544f78ee6084c3b6430b8792410c227830b0edd09ae4f38030833309ac2cd85750e4213dc088826b0b3615d437e86170f0a1cfc0cc803113a51cfe533881d206200c458b88d116711c8630b8b5d006201bc40e830525ba5122135c6170f0a09ac422905310e22d4439f8721073a4d9c73948718f0a09ac4229053022221c4390839d0c2e1e14829873b898e1cfc08886fd0f0a228c468873b21d12346218904f05a5228e39f936717b521c637e8b370f4a10c474b886d0066289c6568b9125f235ca422c277169109ae08886fd0d8209dc1358b5110262d1a2bac1110b1e211436086a10c9615d45ee8e8d2ab22dd2422c111108a195420e881f0c2e4b74aab8eda908b4be4088859b0b1e1bf430c878516ce2c84829833506d221b45148a2711e232b480a8703147e38b22bac6fd0d4215d4421cb2110271e9462a4575a6ba0c1481889a11452289c7248cad24f2505a135c617104600c403783050aea36620adc273018e04440ad887904d63dec19a824d1e4d09ae063815b10f209ac08886fd083a192c350858f04de28a45138a2f126e39244a688a50c5650945328ad3153e20cc59f83351bde0c8412a8de3017e343c919441d8c2e1e140ccc71725be207426d90bb1c6a04dc0cc905c84d709cc0888b551676163c46d8b63066a10c4126c717147d07d646d8b6282b71e1430b90ac8223093450d894902b62c8c08880c71dc22c3c76b8b710f0a0814135411183ea056c1268a1b126e252420e8b7d022221f46538a7d2a22228a088cb2316fa17ec40f87a51026269408880cf1e8e171467186e309522dc477a8c6516ed204e5a28b7d161e2e4c0f3937b16ed10760fa85fb103e2df40ad8b23049a286c5a98d9b16be39ac32a841d10262dc4a9b9557042a5522409cb7d0f4a1c1ca94441d96fa2c8c4a48af9083a2dc476b8b0f22962d141f58d6c883b5444a91841d10fa0e7a0fac1f5161e1e2c4b081f5161e10763c5891e83eb056c591824d143639244ce89491dae2dc440f827716a62da45be81f5168a22145218cc515f107d6aab942503ea2dda13bcf67210e2344aab888482b7093450f89c1142a249c50e89e51dca286c470894915be29c455586fd103e3544587841d16e21e8c5f783a110262df44228f071f220e3c10e8221044e12342928fd300660a9c91a8b691d82200413b858102b6166c5f389090149056e5b48b7d0e0e1e8c56f8a7115562d4c6fb815b10e2210c3bf803116be39ac351902c90e3179c30b938915f1204e409808b1aa2207c308832917e1204e0638b5f1aa2207c1a98b691026163c2ff84751e2621c2422ce27168910766a88b0f049a286c724841d0adb50945bb441d9aa2207c9ae804f07671e1438b90ba84d715b4409424d903e21141358b530766181c5088d1f083a2df45a28ac513660fb45b887a3109a062c38383b30d8209ac56f8a7115561bf4587824d13da27ac4a489e11e0e3fa45f582211b9a19ac288862117560d044784845958a10745be8b7104d62d4c1d9860716460b4c5a2887d103e21041cc8b0f150a29f455e441d958a09ac5a983b318421a1443b8845281e404420e4c21876609ac5a9868510ee) (ReplayFast.packedGroup 6 0x3b942cd8adf14e23e8c20982b70582089c7ae8803161e21940488be080ff01b4591800f08262dec4128a051a561cbc10e872300fe089c587838b00820ddc1b7908124fe01cc0cf8a6f29a901fe4128a051a561cb45a984af16461cbc10e8a0b1dca24a4424845316d22b7c5388aab1b9a22cc45b8bb312b60fec03f89510b26431c51a81fd161e27e41c585811a4e2cd48b883b480ff29c45558a7880db2df403f87b5280a2814656806d059b37dc5fd406d80fe003ca028a051a562dec166834516fa1ed42f987070e5a12a403685be868b2dec5b485ef0a9e2be2166c59b001e01fca028a0b1dca281469a8cad1a562df43da8b7b16d22b7c5388b2307ce0d141668b0f21fe387438489231cde3e8a1a2cb7d0f6a32b4591859b1a562dec56f8a7106ae08ac1a243e787e6199442a43579c221cd4426884f0e12199433183f11f450d166958b7d0f6a1c8c56f94311e0e1c1c2e642cd84e62df43da8cad164634ac2298adf14e221346ab8f070cc61b3c4fc407f96fa1e9403f41f981f6086c066407f80fe2df40cd8b7a80ff37dc5b8807f234906d641280b59872202a03fc07f098e37da03fcb7d16f638042638d0d16d2396c5a9400f96f6003c05a807f036a2dc40fc84c71bee37245fd41f996fa2dec4148a05195a2134324918f1bed06d6007807f16fa2dec0da8f391bee192464541b596fa2dec4148a051a561c8c7c8407f96fa2dec5b485e70bde17a457c8b5300fe2dc40da8ef926e506d65a2937f164501fe5a284c717024db4324807f164502d600787a516f901fe1f58ec8802f1dec002401388324402007c00f06a6004c59a8b45110e2dec5b48a71155602d45af801716e201fc5a988971cd617a40fc94e70d2605dc166951b16ee2dc40da87a11db90b362f48e5b0e1a1f4c6bc8a0b140638ec6218ee506860d142458de9207106d62f48b7114e22aac5bb8d530e2e1dec19088270e9e282c5068a0f043a3b944e08e271d7206d43ec8d9507ae0b320fcc5e916e229c455585210f86131476e8b7717c2396c3868c431af2280c71d848b06860d1481c407f898e10642e3861f01ea330466a8866802f02d40078b4516f601fc00b8bbf1b19005e5a9872316f62da4a1884a9002e17bc9b68af8802f1c8ca1884a916a62dec5af8b69104a06545028a0b129a27840fc936d231e3bd457c8649002d07e65e58ee50e0e1e8c56f8a7115562ddc5f08feb1abe1fe487a8bef20a2200c24680a503ba242203fcb7b00262cd405a8b5f16d217a472d864b0b1e28146bc8c5f00fe16c20dac6a31f5d0646385811b868638ea05ac00f06a6004c59a8849168a221c5bd8b6915be29c45558619224a06d45b88b530f461c1c2f48e5b1c2228145058a031a5627845e5943100fe02d47e68195023607ec0fe8221175e2fbc3ce8b0f16ee1f4428284db10421dc46058d691919046e2c984af14e22aac08d90c7001a23fc4c58190832b16043eb8f54832312bc38387a316f6186456f8aab250254547f5879d0fb233841528b8b15f208b42149340816b12bc72d8a0b1dca28144f08c5f0f4617a43838e1106860d146a0800d0cc2262c91082bb20a21e743eb928080ff1694a64400f80262cd45a28b7b1646209c5028d351baa08740098b69110e2c8c9f28b7b22e6003c5a98b35168a0f5403f8b71240e2f4c25480cf139101fe139872322062d7c03f877d1d7d01fe1ea8a7115562ddc5f088272602281450585970b2a34d47728bcb20a2357c0088888801f09cc59a8b4507aa2dec5388aab1cb628145058d351dca2f2c6ea835f01ae01fc0078b77016a2f849809051218e40aa05ac1fb175d003e59a8b4507aa281469a835f01ae280c5d0800f016a07ec78b40b5974229c4555811b0169003e50788a51a1a0c6c00784270fb20a9c464411b911a44b466d40b58eaa09cc48582611e2d01fe5a28b3516f6396c5028d3521fa37546958adf15561c8c503943080272da444385ab07522d145bd8adf14e22aac03f8b71258a32e40438b5f16a639ac59185e91cb6444c7238a051406037c62f894d0b5e004c1ab83e7213638ec38a811b112614945f9401399722d4c5b485e9258a39ac5a280871cb6281462f85af0952283c4528a0b1dca25345918e4701be444c5af931907522b7c5388aab016a4c6c00985210322046c38a8339170906468288edd17c102d64f08d35010e2c8c9628cb91cd62d7c98c8b4516d22b7c5388aab10c20ad43d087c5032a02d440c833306ba405410e8e0c816b0f2c18383cf08460acc151845b08ba07e418d831f03aa48cc624407f968a1c8c05a8b23068e102420d886110c6152c03b82df25e20b5493b819125120f3c0da8423104e481ca468a0f00fe0e44452906c816b0cd405a407f87520f4c03f85ad16a502d64138a051a6a280c38383a915be29c45558e3b091e02d42cb859306be2d7c5a983d30b5b19ec431448fa40e1c1c4138a031c76123c5058ee5140a278469a87a3155a088c1158895001a24844bb85ad0f72343c25945ad9bd214942d645ab87522dec56f8a711556192498c8b7110be218c3d082e107a64c6c204870729c214842a48b23155a209c903822b0446281469a89e10b562d4c846833b0f7219445af925329d6510489047b98e0e22dc4598921112212341d085ad8f3a1f6415545ab8cc216b48e18a068237)) (q (ReplayFast.packedGroup 6 0x2e023bcc82714163b943e991a88e871e24120836f1032362c84047418f1249ba393c7890e991bb699a80f10dd90a4640b887b080615046c7886282530a4456b88271416332409446d3813a027c561858f0c9617ac47242918e860a444f6438f87d652b2148c915025301e403d805300fa014402a81290b9e028404e950a82530a4455b872705222adc094881924760e3a148c129068e2aec56f87d508763bbc75191a882530a4456b8129043a1b4a148c05300aa01e403d807d00a20a447a28129043a02840518d45122a27b437e87a310090a4609484db0ef61c5c139888915ae20748318773061a422a094c129156e0a44393cad70e4e1dec1c747278e4e0e3e03e807b00f2015402880531e8a46546ac8ed6852304a455b874313da252476b8acf0ef2367c13984c7033104a61488ad702520dcc1ba838f07a62afca5689691dca1d0a094c29115ae20740678741155e04a42f38855071e3bf242ac74313e622944f6891511c2028404e809f157e0484a6e837d04fd04a61488ad702521d0e37e91a882531d0455780cf013a027c4f688e102511d06148830515ad0a463a08adb0522028405187a503691d063a080cf0522027404f8825141a283c69188a502522abc3a1836f071a2afca6e843115bd1d0e1e98413295a2afa3a0c2910e822b6c9368375157e0f4c6df94ac8e830a443a088288523208c029807d00aa01ec02880790142027404f8743019e215456d82911e8a1c1c4138a05141628345078cc91a46229413f8897155e03048c88120912f179c050809f01e62b0c2f48acb118e2b1c2c78951067a0de455d845f239e2afa148c71705221dec0779047029521563a180cf0bce21540798ac30bd22b2c4638ac70caa3bda444c77b0e4f1c5c39348559046027404f8aaf0182309c4138101141a348c09047c98d7234f23a1c74315b60dd41e98413157e341ca564743904e1d065028cad06ea0f4c4d947278142028c3698827043a282c3a68ee50f9102d605a88268da7209c61a8d448d3f4334191469989fa361a31bcb690bd22d4a2d6c38b1a4d16ae5518a69171912b61649347095916961cc8fc48a4b52fc55444fd995a3b2a256c72720e9123e03a80710d31109e25c8df90b890fee26d876c87cf04445bd41f9822250145028cad07ce01b434081f919823b721f3c6490cea3a245be41f98a8e12a432486750cf62da45a981f910321c5c3a080bd16f617a41fd83e716450fee89e8375019e0fea1f3c6750cf607e438b80bd16f62da45a985e9095219241f383fb98f216da1f3c1f90e862ee43e290c10cf62d4c06780dd07ce2be20fcc743177219ec5a9867516d2411c0888b2316f617a44148a0518be0d4c5b48b7b0cf62d4c2f4874317721f148608649095216dc06780dd15f20f9c92781f927c90f9e40a88190e32086c30080cd0c6e177a0fcc67b16a619242548b6916f617a42db80dd15f2033c3a18bb90f8a43041f388190e3207e21f3cbb9081619ec2548b5316d22dec2f486490b5e20441a987430f8a4304aa0924f05a22c3c1f385b9079e108c1a68ba5093646045bb43e78e862ee43e290c1097603ea1e1cdf31bbd075e6a5927283a705b45e041d18b021a7c36a4147901e051a03fcb7b104a28344e08a0518be34ac391806d1092003c5b4872f0e5a0874254807f03a215ec2c083c303a62c8c20983e715f2075c36b869d084e17cc1fd442796f6209450689c116d2003c0368849140a317c20983e715f2075c36b869d02ee348c5058bcb0e462d4c06d84271a7e0e2c09191eb085304044714427899a134c26d908106de0e2c55043fb9f3a0dbc1c5804f09f6140c26d878c87cf0e341bb836f051e03cc8ad90811cd6134c30081530bb5074e254821d16f620945068d23140a317c5b48adf14e22aac1148223161e074c2cd84af114216c4805888d1cd622ac0258e2915f201341ab41d3961e0d4c0bb84a9104a28344e08d2314162f2c5b48adf15562d4c1f386190be6463c2e28f5d0d1a033c19581d315f242ac0eb89f1184e1a8c0948b7700961fe47bc41d383a601342668dfc87cf54145af43c396f61c8c1e141d196f61c8c0e883c38ca219845af83c316a507464128a0b1dca20040da82ed00ba2814695872f043a28344e08c5f08a62b7c5388aab0dba1b540eb81d1256a2be40428b8b12620c8c70e82211646104c1c6837701e6456c8968b5280ff2dec4128a051a561cbc3968a0d1382280c5d08a0b1dca003c2298b6915be29c4555807f00c214c4256852b21ea491436e81b5256a06ac176889f117e02144988323044209d444883410123040c1c2407f96f620945028d2b0e5a12a4397821d141a348c5058ee518be01b4007845316d22b7c5388aab00fe08a4111822b161e27e46e688b30af616044bc88ad009602445a984af1142431c2d886d3099e0f9c5bb878309b613f4026812915f10f9e5e58e8686af180427d850309b60012048ca7115be22cc4b984a9104a282c5e5859b0966122c4e480cf01222be40e9860d06563d742df41d3872e013456682970f06093c6b08b76812320945068d23141629c45558125025204040e98d950ff2309c5bb407f96f620945028d2b0e5e08743968a0b17961c8c036800f1646104c03f80910912122c840938527ba0dbc046838b15420d1677a8c270392044a048c8251416) (ReplayFast.packedGroup 6 0x1a544898923123e2c145b18ac914e9248e10880e70e32091a48fc21d082601041c68823104e282c5018ee51796311c48a84cd09a6039c11d8aa113423bbc3bc86a10d9227f248ac60109f21e3411d84a701cd244e209860100820e3403380a309b6208495187771223468489c847c8d2b180404b84d7211613e427d812d20ba15dc34a82470f1a08447fd469584763c2c7fa80e688a3180440c8333102e0d1c8408f9d09a61a7441385e1140604040878c4717420e1435f824f297a114434a406588260cb413e80649197039c1b842fd85fa232a472ccad12a2214491648db8a5a1612464c60d04d509fe43d827e912f2d7c5be8b5316e2222632a8eaa8f570ed41de817d185d1de6211886921b611f23b1c447250e0bf423e426b84d64f7213fc41300820e340f7827e8e73163c3258d708da708dc07345d59982373a20fc58b0ce61be21c7c61303de0e341b78371048608ec07393810e3212dc269858b094e14f437c41e5a10218340f2427f90c209f624382db065909ae84081e581e63b4a05ac48f065901a60f7838d0df607948ac86b70b1600542079524807b1adc35c801480771c7c41084db1b061dca01cd0df161d00de88e94e4805b02d4551827f151600b41c78a03174200dc54b827d007217bc53d854f04d500e6028802d007a2a7c77a869d0baa136c01c8aa7006e2a5c1c78a03188e282c6648a05195a343413f803b14623eb45498c0b15562134427886b10de3d9433187d10ee229fc8d98069087649ea01bc02d007a2a7c3029367006e09f601c87a5154d00de1c78a0b19921b4c53f91b3150628146568039154e00b401b8a7b25d64dca01bc6d314fe0e3c5058cc9006e00ec13e821d005a46cc541860504fe2a2c01e8a9f022a013c26d8c271dea107c35c840f1a7a36a41ba46d3805a18141c78a0500722a9c01e8a9f0f061b4c54d87b5005a181401c8aa7007a2a7c26d8b83132d1b4e016803d26ce2a7a01cc0390bab00b401e8a9f060b1c5c3bd910e807309fc5458305152e21ec016868514762a1c05a8aa3007600e45558f3f1e490c1605a8aa30baa2a0c3b189451e42332450791b314fe0c148a08a7a8bab02d455180370072175453d85ef0da61ce40678d3702491ce613f8a8b007600e41c2838706660cf42118d9124da2a1c938838b25b11b4e05a8aa30bde2e722eac27f1516104c01680b5154600ec01c93dd06663cfc1c2438f816a0e3a2a6c69d171d09fe05a8aa31e7e00ec01c838708622aaa016c0b515462aac0168a8b151e09fc53d85ed1052280c5d0803b007238ca016ca8f016a2a8c13f8a7b0bda00b453f8aab007600dc01c8825140628345d08d231e4a1d8c1c28125150e2a0c19980cf07fa0e2c1b84305807a043454f427f807a2a7c016810d14fd00b605a8aa3104e00dc01d8a0b199209f413f8313141a348c5018ba115562a3c05a8aa3007a2a7c01c8f2506d60e141c38a8715060ccc211843115160ff418285e901822a5c1c6802c860b08745438a8b07fa00dc01c8375239e033c0928a7a821b1e0c26d8601021902d601e8a9f1ed2153405a80c7152502d62a6887915162aac05a8a97007a2a7c01c86a1060a1ce42ea43058a9a2aac05a8a970d4221e4545803d153e00e418285d48a9b00f454f854d15160d463bf916506a1153605a8453110902d605a8a9b10ee21f42fd8aab154e2a2c3da86d30a9a29fa369c03d153e00e41bf8f291505153601d8037007238bc218854d122117566c98a828ad7222443640b5807a48f454f403d8e1a00f4a5a89dd1e421d8a01ec0b5007a396454194b513ba29fc05a8f21123200ec01b8039070a09f419e821d00663f4c7178a8a83cb1ae40f2439d8be6454201ec03d016b02d4551438f904e2a8a01ec03b007a2a6c555838f18e6357455389dd10f23c849718a8a871f2a0c555803d153600ec63987db1aba2a9c5e58879011628ac5458ed9150d00f6555838f0eaa00ec01e856b073a21f454b87db0ebe2f2c515886b0d422a4c13b8030873b29fc545803b006e00f41ce456b871e29fc01d8037007a21e4545839d8fb61d7c4ee89191c5d0e3e1c78d5115050e3e0e28aa715561d541c78a8f00622a4c32a839d051a2a2a1cec1c5154e00e470a438f838a2a9c40f80390bea16943b18a8b066a38544a083eb0c9234d4650426b8ec62a0a124d153047e3d72094c0310c0e21dc135411f8e361c6412440b5807a3102051c77b0e2e136c6aa84f90ad61752050c33f2aa1027e24689710f5502760fa8b1880fb1f941df8493078901ee5938b33023a2ca203cc093089d0156333901680a7347c6ce405180a6014456b8129156601541c9839d156e2abc03c8adb018a00c456386d3159621dc72c407982522acc0288ad700aa0e4c55b8335073a2abc03c8abf07d60e3c4b38965126e32b41af8db7019e2b0c75d8f4680f304a4559805119322b5a029c05300ab04a45598051192e2b5a029cadf02522acc0288ad70142027c1c98399156e2afc218833508be30144b3405180a6015403c807b00fa014404e8f45104e282c77280a10146294a04ec07900f6014c03e805100aa1de40948ab30e2e02d48f88ab7013a027c08f8ac310aa2abc2f6882901ba3492444c7d121f1215626d8f36816b1e8405080a301691de63bc85ce903b17cc2638a8c900b1e8c4ba46878d0e))) (q (q (ReplayFast.packedGroup 6 0x2e46238ec9296e266a05cca051406253462394b7161e2d7c59a8b771cd6266c316833d075a2e92033c54f007209fc0f7858b007601d4411860100820e3408a86490a8e3b241e9832d26123e741c7878d2a560c4201dcb3316ea428c5be40398c02153c0208067007600e41e9840f07fa14840958723098a028c01685d9104e3b245028b5d14da2d445b38b3316ea1ce42c785e9067a35bc4a88d7901721c44057903882570f4c4138a05195a01ec19e83d30bb2209c7648a0516ba2d442c788e48173209c5028a03195a2e844288385161a09645ba4039871a00e405c84d3026902e61c68039051e0ddc05c86010bc204b40958135a1020dba095c4b709f614e409a836e807302e403a80670a9e1804020838d104604ac1238855098a04c42698719094e14e427d8827140a280c6568c47174204ec14983710bc23eac1998101297252bc1c2943d04b200e209dc13b10fe31fa098d081119504ae2a78067007617640208823069208ec1088f7501df3a149f540b9807618041c680b9025606c407781e30d7e400c098813b05261782077c1b1025600ec300838d029a05242f080ef102e0a3c03b82d705a208dc23e846f039605cc0e986be829b06c4095803b0172019c2a786910c0201041c6810f0d7e400c2b4812d09f20ddc0e08077029a068c93584bb28c907061c683770076153c020807105ae0b440e0847d08a2074e1e793e6836304ac033803b0172153c2ec860100820e347ce945b0bba0dc41b7938101de04b410e82d10486070427f83cf0952209c502903b25b634ac398900e825700ec05c80670c0201041c68823099a136c26984d70362074c0f480770256177c14986d3051d04ae095821b046e0dda0e9c823071a0454237926b0622074c0878015088e295a0e9c1490bbe03bc9fe828e83630e3435f81e30396295a0a6cbff048d02e605c81e900ee078c01d80670c0201041c68823104e280c623806d10fe06c434e86bf10de135c211814d05ae11fa0d8c6011f3a06c426d84e50f1a3c2c94a414d86ee0a3c09585e08173019c300838d104602e426b84ed029a053c08780ef002a01dc193887f090d02e601d80670c0201041c688271416280c5e58c47174202e47ce945b0bba04041b8836f270203bc16882d7038211f41e7842323820e0a05cc38d0d3a208c036887f1c1221ba01dc601104602e41ab840f01ee00ec002820b28b500ee300803b04163e7201dc38d01720d5c207860100ce03dc23d803b08de074c00a87630a9e082c23d840f071a0dc49c093c71f29074e300854f0d763e740eb93808077180403380b906ae103c07b854f00820e3408a801f069249ac01d84cb09f2074c166447b821e1af42ee42cd904e280c5d08c4714162f2c5028cad289a0ac47f682cc83a71d8c6058ba681ef1804020838d022a208c26684db09a60014840846f24d60c440e980f686af02e403388230c0201041c6811500ea21fc105832d07fa0d5c26684db09a60c44237800524d511be073821b02910d5e03985dd28b2340c7ec4311904e28145058a031796311c5d08aa105622cbc596899515f90ac6028802d12520cf45ca8aa90876419475e85630f2a40a20d8c6011f3a1774095837081ef0d1c1fe84d309ae00542238307250e0ac407d40b983c6019c300854f071a208c43f820b1f3a2e9c07b84d701720c4400a40f78c02516c2ee80050262140205cc38d00ce078c41180b9041618047ce81e9039e153c08a845309b6134c26b8005002a0b9407b933306e2086c20785df098a20548b18cb50e9503de028802d104601b407b8f2327f245f40d888270bd21a9c19e843b0cda28145018a0d1d6e317c6568929188e27049698cbd223e45ac8aa420b98161a74033882310fe153c1c6820b06ae0ff41a3907086af208c036860101ee3cdc9cc87e702021492105c067104621fc036838d09b6134c840831101ef33eca5b40b9904621fc036854f0c020e3409d812b17760014105869d181602e426684d32102039c9358f2327f2209c2f48a0b20b62f2c07b831187fa41c2105cbbb000a18042ee8ba709a60d5c073926b15b9019e3008041071a208c20980670c7607a40f18693027604ac5dd80050ba63e7482e85dd06de005426687cf0baa082c237847b25b24a1c18845d38c0202e426985d3152a039a349c8490d2518ee4248601071a208c31d86939b22054c7ce463b882618041c6882301de18ec7ce836f0baa1a4c432863d05be5382349c413071a18047ce836f01de17544118bb905ae08dc23e80e70846134ca2d85dd000a04b427f8827095228145018d2b188e3bbca18463b9092054a033c0410a9e114434984130c0201041c688231b220dbc09d812b0c76025c26b905d2116400c2b4857709f61d1c3c680671ff518ee349838d1b2204ac209836f03c607a4020854f0c021afc00a85dd056a133426d84d308de11ec10580e70476083494483118622209c3e8863a8d271a4c1c684130c021a5440c8817068e42047ce84d30bc2043c35f8ff527ce152425d847d05b61f2a34ac041071a1e8420988231b220dbc07782df19824e0449194e1254615242a286951226136c4888ffa92270874411903b122a209c2668a051416280c6958bcb188e1cbc5508bf513411a4e020854f08260e34411886508a236441b780ef0d2601d42a185470a7a) (ReplayFast.packedGroup 6 0x71c2ee85e727ee4f040cd944a8287024c6058c890bb604042f38143105228145018cad17423a2459083691bcd050e5bc8b41163e24ec79a413982d2007c0b68093089211b440b814309423ee42248c1b02da050c32086791d4e409416780950c8e3d0c1ff8169003e073423e81390be605aa09cc139025e17120a1c449183605a400f816d037e08442cc83c30a32171c2df82b308023a9c03882cf1bf2050c23e421182d206fc224816d1836142433d93070cfa19e41ff8ea7059e269c23e8211107221fa108c1bf08fa21fc1cd8426841b2dec5b8938d16ed05a604a86bd180500160b6809504220014122834d081647ec1e88815260e166428e81690a7e0834aa0424589821c6400f8211000a05b4049846d068e09141599024848b386c4e282448567007c0499307056616642e389390a324c6c0ce8401084108460b68093103e237c1089307204a16640e5917f0b8e102c28c80770566067449c440b91be05a2108c16d042213041a6942d23f5084640f88df02da08448fd8819068e386c3c382458b721d441708ea08423072c3c28210800b05b40e59025285a084400281cb02da4094a1693428423025470d87191805005e1e983a9258a10242058651002e216c58f8245138a247c962885910b64c6c3a583c3097e03ea00bcb310ca20844206840b002e052a48fc21d16f61c5c38c821116e603ec3f286410d3a21ac7408a288ca34b1442d88592a821c5c38c871b000a03ec1e187528bc7178c4f546338c6618bc2478651027508ee11d91ce922b07640ea94c70259244e1368940922309dc0cc42cd859a23b2484c3e91d8923961058d1691a72edc5a6427d90fa0e6c0f794ed04f9232e54e8b6a8a5326a450d8a290c5a18ac5548528918f452c0aa48c1841604b245fc1d3025922ee5b58b3d160e4eac58d48b79452203c7b745ab961231cc58340a18626100423f402d805a0282028c0510b5512b602884ac916b014481347b980a200b43dc428180a200b414048b3805a014478f48a180a24742004c02d00a200223f7c0510fdd0bce016805105e51d7601680510eb91f7e01680510fbd227e016805112112266028802d2465225e028802d1f2d2256028802d2455224e028802d17691d9e01680510ecd223e0168051111d2246016805111812236016805113091fb6028896a8f9f0144850479580a239fa003c051000d1e36016910a8ef300b40288ba88eef00b40289220894b00b402884a48a530144294435580a200b41aa476380a250e23a3c02d00a243c23a1c05120791b86016805124bd1b4e0288bb088af014401684568d2b00b402889da8d2700b40288dd88cd700b49bc463b80a200b445045a3805a01442d145e180a249ea2e6c0510b990d96016805106c91756028802d1371174e028802d29990eee02883ba8b97014401691708ac700b4028904a8a9f01440168db289ff00b490f44f9805a01448ab44ed805a0144875443f80a200b421f44e580a200b497f44cb80a24c3a25bc051261911ae028846a891f00b485f4487805a489a23dc02d00a228d223cc02d00a2281a0d7c02d035d02ae02880aa88df01448ea4451805a44b220fc02d218d103e02890dc875b00b4720438f805a44421bbc02d00a2446a1abc02d00a2453a196c0510cd50c9e016805122a90c46016889e85ff00b46ca42d7805a014481442d1805a2252006c02d00190b360168892851f00b4446427f805a2242105c02d1755078e01680511715075e0168051117d074e028802d1175070601680511a0106c601680511169021601680510109053602888988293014445b406380a2018a09dc051116504d60288bb2825b01446e6412b805a3eea07bc02d00a2257a077c051005a1fb205cc02d00a236d205ac051179102a634e818c80ff0cf4598407ba3162dda034cb7b16622dcc5b687052099019e5bb8b710e0a01fa01dc71d0e3e3e3201cd27f294d00de1c58742804700e43008023118e482c1c6827f0a9e010401d83d3081e0ff42c5803723fa11e408086490a8e028c44b88271d92280c5998ba120c900de463882109b6172c44b939900ce206401b40679042209c5028a03195a311c5d08ac100f500ee01c86010046231c13f882109b6482c2a78f610d3a1adc2e58015112e4e64080803b10320ccc4138d2f14061f445d08fa70eed00ee011860109b64e641c68041007207bc4108371223a34bc3e8877701524dac17f4023871a00e40f786010a9e010441180230d62001420f8f9d081e02e407b8f8106e20dbc0968c7f09fe297c6d7949a804700e413f804100760ff403480230c921b8c05c882301dd008e01c827f071a00ec1fe81ef0a9e180402080670b16008c37c88270d3a1adc5028a03002a311c2238fc308fa2d7c5be8e6b13360bf48b34067807209fc1c6803b07fa07bc2a790a9112e3c8c4138a051416280c6568ee5188e3f0c6c2857b13421de4436866d19fe234c5b5403b807209fc2a7860100820454033840f0076209c5018ba1025602e444b917d062251cc832406984fe07bc300854f00820e3405a80688257180437086eb00d102e63008f9d071d00ee2a7803904fe00ec03386010082209c09580b90d3a36147ce848f270104ae4138a05195a00ec764807b1336428c74a4067807209fc0f7854f0c0201042c5803b00ce1be434e88271406)) (q (ReplayFast.packedGroup 6 0x24740f144578f4a278c50d91088767035c06f88c086cb0b4448740eb882603ac432431b801a157218cc397093d0b6e1aa8d86856b08a4635428b8cfa133a13ec22311c909be3e98f0927a243d4401889f014909362ab91e6839321847b582b4821707245aa881f0216093465d8364821709f4088810b04dd093613e8111021609bc13e811102162c0c1268b5707662ce48d78ab882c31ed4190816084fb09f40e48b55103e0a2c58b82db167232ec46342db849a2d5c383827d20122d741d481c90222042c5818a590dfa0c8455a8e271f0e27b44f583ed07de252465689e11e0e21341108fe9028600bc3dc428b849a2d5c13e8b5d075204440858b0314b21f5476b8b87138e2efc69589df143a27ac5f78a731d1226cc7608a330a4e0fcc18c8551025a246c4c182ab0016144a13ec1c916aa04440858b03049a2d5c40f8877011611c42a08b17168e08a476b89d118fa0c6c59c82d908063d6c16d827d1cda2bb20e4c205168e1b04088824d16ae0a2c5ae8c7316b207244428d4e839304441268b57051607245ae44558fc2078a145c205168e207c411836510f20a2c01984551e8234e222ac6c1021633aa18dc10b06362c0a1b2c10b02222c0c59c831b849a45b45ab42058222081418d808b006610ec2cd86c102162c0c1268b571572210c59c431b82220814126810b16ae2c0c137828b16723dec55c428b904621e441c420582222d742cd86c10bb2042c5818a59040a2ce44478b170b36042c0aa420582222d741268b57039331cc1a88b588217207c08582050f0217fc64b84db27324314a2d81c905161afc2bb933682170814194810a840b042c40f878b14c62d64085881f2a5a2bb422a8b3916aa0c6c5a38273049a2d5c52c81110fb608144e389cf13a2311c6348d2318fa3b641b2803301162c5a102c11116aa0c6c5a3881f2a5a2bb422a8b39040a09345ab827314b239ec3ed85eb0cba198434a88b11452115c09685810d8a21bc3f4843503a51156085881f07321e2c41f410b863608142ec914b063608142ec810b16b211540998b1688ab2ce418d811116ba2d1c12683eb1ef61bf47cd410b82222d74126810a8637207c18d8d1f162d0c6e1028649018a17d47a38b5d019e0c6c48f8b5886372e7c1cc8b391c3224dc50d82d2840b08145a3831b018a2d7218dc24d11322c5c1028b4716ae207c52c87b5123e2d641a5878115da1bcc51088a506362d54337811116723dec2528d431e510c6e1028b4706362ce41cc88b6863708145a38899162e093448f8b590de628844528a1f138228744f28a1b126e0d2c5768b570f6a212452c845307d6076c4eb846106360c7c37e84550e0e2fa45f58335190a10bc11182ab13b20bfc4908fef0ab6021248fc24d16ae31cc08848b7903e208c7a08cd0913308146908b46840b08140fb8aec840b081473d485ba26a21b2102c81f14b2037410285eb16aa1e2c8a58a6302222ce42528b5c840b207c3c5885b16ba08141cc883e840b2ce442d8b5d0f1609345ab827314b208147708b550d2a076c7bd8967137e28a436e8f1d10d9216e06e885b0b62204464b83992aba0fac59c485b933a286c379c24d1b7a2d5a126c24d167232640cc8503a192093459c887d10f209da126c11103731bf422990c910b6221444c88b7049a2264581885b16ba114c8228b171ef606e2126c8992192114c027824d041e1e1430584c70a061bcc92148b796b21f6c5818f7b04b23c9c45b886c849b216c229824c91b7284c703489990b62d7440f8a592a5a226458b84a5019e338c6f048998f0e0e4c62e485b88a6216c441c1c5041e1064441485b88a621660e28141041d20e65ad808b162e044442e8423066a2d6c72c8f691e4d20761a3925c8edf2254096472198de4f22367c2a7054a2262349c97103c519f64be81d68ca3183c1ca87208c3f260c096461d979a50922f1c7a3167910de40f860b1cca079421b456792721afa0a0c0c50ede159c0a0804e85d30ba436942498f1209222acc7891ec6092640e8cc10491148e09a813b12f609fc267810324350cc624985591dca1f6c4008523066116ee12c840c8b730d2438f881a8b330e449b74509878644f225fc08d0b851286209832e88db51f4a7f41418282159a235cb650d3a1a847128b5a884325b40f1440d8ffe394c928440b81ea187c90280768803074c8e243c38d1a46d2167c1c91b510ace22f82c308d509160ea869284232c5c9448b28839b17c45b340038006072e38687db196621ac5148a271c9227843ac85591e11000e3ed81cd0422268400189e313ca27846868a1d13d6209442688010d92236a001c1cb19fe06dc0e0898b03c61f6c78493d11d22213c426818b057a149c30e81350006144a108ca29144e28ac6868cad13c23b94412884d1e12200429386cf0b0907360e587db131e34bc386897903a606dc1df807d099d072e38687db039628ac77790cd05e2178c76041cb8fb63b945e5880305d2356a0dfc7db1416280c7728c47219a200a0b5c7190e36039a0b4c22507e23d7a0a9c2330b59050e0c5832c8273484c5b54005812605b40b4801f000a0d1c23681cb038e190481284a10cf23b0c2dd85dc800b05b400288490cf6031c0a98640800b05b40498005181612849934005827200140b680931816190425086490cf2050c93088210846) (q (ReplayFast.packedGroup 6 0x43434e953b1fe11126012859b1b36042c424861102aa04dca598111023a32b4019881f162610ac85b443380662634088421994fa367209bc8490b360094164806f021619540888137229608646ce8a4b1b720fac50d8937062b07dca9d89fa84331e2c8a582c90c22207c7b484db021a4e645c78c4f01361bac35b86b9069a206c7d08015254a138418341379092166c01282c900de042c32a858f0f4a04dc7cf8d9c826f184440f877f09b608642398c5d189e38d41cf8ad1026e15e2164c61102ab207c6498154840b00ac01385b48387070c1e74193809e207c3bf85ff09b643120bdc0b102f60572012c4330326081401241f38a2200b2012c1110b3600c408586a11092197c411819902aa367419a8025022a16ac4658c730fb609642dd8e9314c202244358def0f7a1eec1f98a2d0882110c45a82ff1279009642483350d42163c32f89fb0bd603746e18025062a07ccaae899918be0b241f98c47137a1122102c77f0326166c2398c52832710cc32f8e8b086604442cd819300de3c04085419388ce10cc08888490b3600cc27e8a2708e21a840c9820488e3044434d94b688cf166c0c9878b18c2042c40f952d0866044432f8d510d422b945898ff91c551126949878c8867166c40f8a5d0866112458c81110332299c5e884a506522cea224c433103e166c42481551c3e0ca4442443390924fe4424869a873710ec0bf90cf05e50ca62cd828d0331080619b8ed9124a28a451388f113c218a453941b9933224cc83e4129822202a443b881f0652184437388410f0a1e2c2198615073622ec088812917b6112408581b914a2105459f8335040106e60948111131a00cc2b986fd03721e848f444498252044440f8aff160e2c2421883350e0a1f6c4c6886d196e28a423891c911e110ce05d80a884031e8c76b91bb138e16542cb8c0113be358c830816f0de502ee08880bb0402108c42e843b0065080619486110252207c37387850f1602ec23a81b90dfa40ec08581110402291457d8b0715c60cd43d1843310ea06346078a29144e16542cb825f04ba39444f0828f02fe05bc0f14433903e184437387850f162c1c3d18afb066a2914194812903721bf481d810b02221aa419889c712661fd46d18bfd0952088c219947b239237fc257950d12a2148c4f189d521fa29cc5f780cb111910ce34292428663277c71d862514e5080619486110252207c37387850f1611d40dc82011f521872100c3290c2204a440f86e70f0a1e2c43b884108ea06e437e81110c3a09646e88c0f10ba1a74223844908ce162400a41b996d62c2458e833504523b5c8dd89d123c231f45e2906881770ca443b881f0c222104373878b0f0a0444360839f011600cc80986fd01761a740dc820116d62ae45844201a02606e48098ed91452403c7288e491aca133455c85dd0202420a0dccb3f15fe0cf430e40bb90ea28a45138a2b1c92278405d9519167d02ee772900f1fbe432c53987a3066102a61008b5103722dbc5be80a916ce1a6c5ba80311ace21c4219810b0bb228a40aa906f129202ec61b469b86a24772219c5ff103e324c590833501522d9c1008b5103722dbc5ba80311ace1c145fb810a815317fc40f843319262c848a5820116a2366c085858f03722dbc5be8369066a1a6c5ba8a3f171e1bf438180a88d371c148118ff2886708045a88d9b0216163c0dc8b6f161a0554590833508662dd433684ff8e0a3252219c20116fa1dfc2398f69147e21f41b443038866077a12ac7e304aa37ba136c4ff0e610806100826d0bea0c0c3c087cd215e313c1a28ef5184e529c37185c2860709b4100804f04d3207c1348ef51cbe1dfc1814433836223e2136c1b90c1610cc34d8b0d16de2dd4336881f04da32ec3f4426d83721a6c586826d16de2dd4382866d16ce4f5c6b344338d362c340dc8b6f16ea09b45a1810b0cda10cc41f8d6288672df45ba8433064219b45e58e49145627b46b3912709b2389c40481d30f6e471241fcb7d0372182c34d8b0d168619b440f84cd0bb61a744358a2b1dca4fdc71348398b0a018c4c9469b83722dbc5ba866d103e1704305805306d23fcc5148e511c92379c4e68d628b830e6440f860b19a109b640f860b04da17044d2878b0d351fa659086178e0a185c6eb45c18c16080440f90850d3a03fa136cb7d0372207ca23826d0f8e063c33792c284db06e431f4201903e54b4586860f03722dbc5be881f04022dd412c87e9129e2d9c6ae89d5179628ac6b385c104da2c823f4c201037226aa100c77f161a183c0dc8b6f103e1d949208369072a2c841008a4f16e9080619a8913177906e63c290c90bfe169444281b9098e43a42e286e90e321c6ca538d1c837343242ff85a5110a2d0c3c28c5d0e462df4536881f16a206641398a6707260da459083351b3606e441c858f0cae194c3f48963126602fc62b813b120608bc1008f3a90731e1462e819907262c8419a8b7d16a2207c5338af701ba17fc2d28369168606e42c787e9133224cc2da8c57095208743a787031e751fa65be8369188e38ec7f9886d0e06425c5ba47e1898e047c87445a58f0a329c40f85a512211ee64ea89eb1ac63f1c76786f3851e457235fc70512a223bc56c88fb23b627544f589e50ff2122c47e8fc71d9e414413746959af612022aec81f11bd0d261a492bc893f) (ReplayFast.packedGroup 6 0x1d6c3af870f099d094e0858b5b03022c5c1298b5d0e1a2d7c3ed8453199e1d9c581855916ad1d9e38287d30a45168e1248cea84a7060458b82530fd22ca2203c3f10f7a101a12bc7dd0b45094e129827304ad0ba62c1913684af042c5ad8181162e048c4138a0b17963b945028cad08a62d5452c8baf0fa615cc76082fb1aae0ba2129c10b16b6060458b8123104e282c7728a0513c232b41d48b5514b22c0c3b3825304ae1f4c2b987a520ae4f446ab81492ac11d9e085889b16b515ce33187b1033506062b9812316aa0d4c209818116be1f543cd8a051416280c4f08bcb188e3bbc86f8423165208441a382a317de2d5c7d2853b0ecd15ce1a9845316ba2d7c0dc8a03188e437c2b946f5a6e62bb2091c1230dea1fcc5ac46f58dea2e3a1dbc0cf0461057e21283d5066a28145018d3512522e84687888b1ea20d7c00883b701ae06b40af895111d6164413f47f396be042c5ad8f7b19fd1e7e77a8b46897f4d8c25f479b821620a45ad4767960650945ac46f58d3a2d7c73381b88c3f27843cf457f821634245ad446587d61d9c19a84648a47209c5028d2b1162282c5e58ee513c23b5c3d192070f2e200c76787f913de4a02246c7bb25690216042869e816b41940bf81030169073e19a92588247042c5ad848d162e048c5ae81cf075228045ab8b5f0e0e1e8c0f6c7d5155a481c4138d2f044608ac5028a0313c23bc41d08bef05e222320e7cb5f165210ec41f412382162d6c2468b1714b21e945af81b90faa28145018cad13c2311c17d89b31d123bbc4d083f3039e0bc40f68667168e1924302812283db04d40d78974839f1e643cd87130a4e156c30f851282471e940858b5b03da123458b86c114b206e43ea8003140a280c5068b59195a311c6918e8913421a7437c81cf03de048c2cd88a1100a148a091caed02162d6c5a38de10bda048c080914c83db07b45af810b16b62d742bd87d50f4a25d20f6c84116be15fc3fd810b16b621ec2bd87f3090607b437a807710ce1f143ea880516ad15fe2bd857e9083042c5ad8b5f08463bea179cebd17c60bca41fc10b1df62d6a3fdc58b18dd1fce344854510cd0a6622382988fd313f450281b88aff0c4c0858b5b104e282c77287d51011148e1828b5682cb05941e5448d891a0d4c2298b5f0ae6042c5ad848d16be209c5018ba1188e281465686c114b20ea421d833d20ca148c6728ebd02020e340f78d0b0afe2d1a2b9c10b16b6209c5058ee5140a32b452c87d50f4a26cc7448ec112ea062c161852d0bc114ae95a85d4891b2d7c5ae8a0116ae1e8c383810b16b61f542b9882d1eaa28145018d2b13c2311c6f68a730f323bbc4d0805b0a56123428982f112da06ba2b9cb5d10f6104c2b98757168d1f2677a8c270f92483a291cb291742311c291833d24b11f362c591588f6f330c25f477f8da6200a2bfd0cf03a61d0a281c2410a061fca217c42f03c507760ee833f070109ae0c385e08303042c5ad85e70bd217bc5a3826b15d902c621283d502162d6c0dc8a0f114a117419b8a051a6a0d7c0c0909d08b602fc6ea892914b20ed471e81fd034a02c4173815f11d623b4481814d036208bc2bf87d710091c46388827e8ae7042c5ad85ed00462bb2016c4af0e5200b471d41f981a616ca0dcc10b104e2d6a0a2c14503f21dec38b882121f2136c3b9830d1816179404d8640828b2c8c1828af916be39ac3bd830516a604445bd85ed066a03740a28717104243e426d8773049e0c341c281011b76192c5b4938723f905165d081b881cb0e5c0728144813332ac04c802503e23744a598573282a20a45028cad09fa047458b4731804a02a2379c71b1a991bae17e83cc8dcf20a45bc40138992004a36acee7169d1b46608848e8c2b097c21683808bd7283c4528a03174210bc0d3845c88c31fec3ef81a988b606a423045bb99d204ea2beca03188e10c467292230afa2e940eb834111b204222bec259104e2e8c1c3457983be11822b9caf516622d3c5ad88a7163d148e5768b2908760cf40bf82f28a0705ac9ba44e1886211cc67b8cf088e728a45178d0d114a20a4368845c88cf119c09441b5866a471a030c0610afa43d43db85830c9a06d436a86dd05da1a8c0ed8323010b02144984471941a27045018c4722dd10e65018ba1188e0ac4502441597963924515845713410c56233833502e2181c088881f1092292c3d284150a0641cc18a80cf0871105620a8b3f14a211c43d289a114463a4c6658a2688e31c3434e86ab0d52115c2ed8e4911e213343b085950b2e02d2233c1110faa234218ac607103e19c4a23917f228a237c07d4171804a2d340b88314889310c43b34171804a2cdc0b88025166e00940f38b0082e304443c387db004a0d4c424843110da536c0b84315804a05564248f22826f09fc4c340fd81fa086a012c59b004a04dc6cd810a826f1954744881f004a0444424859b026e1e1430881990b4a055432a952d062a163c50d8a15133a24dc2248335086238ec57491b10e0603747a44449942a311c50d893710de21b434e87db171e2cfc57983eb2a750c562748e89142a311c437886d0d3a2e3c89f4137826e00cc01286111092166c0888155062a21f48a5898d04310c5609b8033022211244c68137089200942cd8d9b0216212430881552966047450a8c47143624dc18a8111171e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3345b18b3f163a0acc3508ee0819b030c01280a90252268c16c806f0162163c01d903b02221e2c0668335144625443508a271ba62cea066c025015204a44d182d901162c641988b128187030c0668171051207143984171819a0ca40b880cd018601bc058803b169a2c04a1289d5195a068442280a883433f845a44171818601bc058803b025204440128b4d1602105479540cd818600ec06681c51aa202a40128171162903367f180cd018601bc058803b073e022c1648141815200945a68b0116923f847549424819b207caab80c3103e180ca9b803b26ba056c0548025169a2c0458a81e7166d030e40f80c3003e1c6426080cd0ca232443c2908e819b030c2608719103e17d454685c51f5637e2061c81f11be030ca53839c8187030c1a68d1d019a023484384c702821ba413b40c38aba030c1ce410b903e183c0de8764816f031c34d403b816e00ec2088a3706a215c201dc0b7107a1e0405b834b021642bc62983451dea309c3c988190076118c88e946507b213747a383070dc60682085c0c5016f081c01280a9025201bc08580b710f2100c0ad81c8816f042c10380250152022c03780b10b1e02dc5898aff066a46ec0ad8b3c816f081c01280a90216044437e808b00de02c42c783a9104610c44368a2906fe192c35080b715f6083c520437f840e0094054808b02522524085815b283d042e0888207004a02a40e28207004a02a4278808b025201bc058858f103e0dfc5898b3b02162cf419a952d0e0e2eb4574437f8f02081c01280a909e21bf40458129086221b45148e51066214dc779433180de0094054808b0dfa10c44368a2d138202c42c783a91046192c3508e2b016e536c572420780de02c452a8351166e081c054812901162d2437e8b15066a04442188bf90ffe10345148a27145e24dc4f088a5017e242419881c516960114383863917de3e2428582030da204ea198c6fd033236aa103c84900de044410385d917f23a32103c1110bf60d4459b84310dfa21b43d288d114562c54772837f1c4e2c020d6c331138d0576467810882172cdc3258b3a816f0cd46788d931f12395c5148a271852081c49b894d0c5a18ac05b81ad093209fc475817b0216057207cc54b01f10fe662a93f887b317d491742f7a37a4eba16bcb3b16c22c649b28b04856700940948b630b1e192c44e8af3103e2dac9b2952d161109ee0ea843508b9070e0e183c88423207c707401787ce1a8405880c70d3a005c43294e30c8106e60198b308303144428588c082471f64a97410b87d20d7a070c7dd1fed02c60c08b5f0372280c62380b11ef621b2058cb5f01621f945ac40b196be06047bd8b5f01622c5c0dc8a03188e21bc34e8ba10852379a058c10b16b6048c5aa80e115da17bc5cd818116be311c7bd812316aa060459c8b5f13ee038457680b110de21b413d821116b909ee0c08b3902462d540ed810b16b617bc5af8a5910521b2c50c8a0d141e0fb44e088a508be0bb42e992d3294908460c08b3902462d540ed810b16b617bc1a988491052283450789c1114a117c22e88950586254c1fc818b0ffa1b72070c0b116520d1c1a98b5f02162d6c0918b5503022ce408a8f7b04f6212420480e11e7a1e4473c92d91606209c108904300f2280c9ed9391188e159c4fb857d16b217dc41085b91bba177a070c10b16b6060459c80b116be048c5aa8a59168e17a472d8a03141e311c5d088a513ee33c44368ce505ae038472386610d8e197415984e081c30bdc46680b301c2061c76240b3816643ba17bc8d503a622e417b838685af20442c982d684f7042c5ad818116722d7c7bd812316aa29645ae827b168e17642f48e5b143211c45018851188e0fb4672889084f7042c5ad812316aa060459c8b5f1ef62d740588b29068e2964079937326da19242a3921528a61e4410e8b03037215fc7648a051416280c1f68cad1992311c13d91470ba502c60858b5b02462d545af80b10bde0f5e21c8826816302c40c08b3902162d6c0918b5516be20a45028a03141a283c2388c47174227044528ed907ae0ac21dcc42b090e1164474813505720ee21ebc181167210ac0918b5514b2076c4d7845f0dba0f5c1ec82ed05fd02c632481811672042c5ad812316aa02c458b8b5f085611cc4378a291a1a396c4148b470bde1bd2239c1811672042c5ad812316aa11cc1ec83d70c9210ac52c869d0d4e1a9436186c7105228145018a0f1a56311c4528ed908be0bb444a81e3025a103c29a8531168e3d8c5ab8c65216111ce215847319ee44123cfc60d22a11e6e20c8f628e5320343948c7a8f2303cc9fa421584e6085238ac86507a64232129c1370a2506065af87d516be06040858d2f16b506061298b590d3a3bd40c047139f961eaa0c0cb5f168e042c5ad8181162e094c5ac869d0f3620a45018ba1188e281469a8c5f02462d5435286a714b20cd492c81e303ae23643c8880d0e2a1c4ca4c8377051e035c89d82c706bd1e464b68181162e0cd45a389e11a6a048c5aa86a50d4e1a7452c802f12a21644228879f022a04241c1836b10d21e423cfcb4704a62d644108181162e2bb46468e6d020207ec1b5479b82462d540858b5b0bd21e7a129c10b16b6048c5aa8253168e17a40c08b1714b2396c5058a031796311c38687d31abe2d7c4d08c9b0d4e0cd425b8b848ecf) (ReplayFast.packedGroup 6 0x2dc4045800f08060e7406780f1198221942de811f25e5022e0538685019e03c45e98cc11c4101be00289b71062003a019c00516460f9c3918af916fa0ea4538859b066a00cc342867b1eba003c05882b708a6209ca108a050f461c1c84d84a9155a403411180cf17a625442cb848f0416255c4b783f700be12ca019c5f713620f9a018c41910c5009634a8484800b022c0028199051a00c2002c08b00620d442ff80050066207c0128f1500de11d405d8cea804b02a40128f228117207c018809d0132182c23a8cbb04ee02a4088800500660cf421d808b16d61ed4248903b1a59022e0888005006610ec19e881f00620264305809d08ea32ec13b80a901164a142d5409d81160264305809d006216946ce8111016e00c40028575006502de01880052a2600ca04ec00500662124062812919d502661a8803081171704018c0bd013a00140198ceb006202743c5896080630014809809d017a00cc67581f7016e00c4045809910b2401205bc0bd013a001408890130bfe374440f8a3f09b61c0c9cc85db09222544080869d016e3c146c990368117001404e80bd022200cc8098dd1011600c405886a110e628bc4528fc92a421f6c382858f031902f605e80c3086e04fa061c81f017a10441ca91692076022c0028033006202c4061858f23360442061c411006202c440f80bd072a54b48b486fd011600140198b37008a2c0408886a11b6102f605e87851106030a05ec4110116001401980bd167e2dac579946f1aa22c2437e89f51fb902f605e80b102aa1bf42c7841120760014019833d11e228a45ca8110817b104404e80050066207c05e80c70222347c30580a90f4a404c19e8491195a1f946f792bb128d05566a8800500660cf4208903b0116055457f8a45160e109437e87a3179e097435f85950b2e00343dc89771a56278439680a50741055612c800500660cf40ad842508961bf496781550f4627542ca8597125227841d08bef02de18a41d583ba82b70014019833d08222ef44a28bcb20761bf46eb4155967a13fc57f4141a1023e7426982cf182504fe079860f072a207c920809d107600140f284f324120dcc90885c88267076412241178c661934317410ba8b60b3c9cc40ff8f321b3c3cb40c3813a207c4428c9c81170014019833d013a03fc58280c301162d8a061c09d018604540c980ff992e030c08a8393000a027407f80a9018a05d4499894b1742311c0198b3b16320f54a7a811115520e6c73186271ed903fe04e800500660e4c58c84fd12ca25040858b6101862cec3da8cf901fe214a085c0c3013a2cec0028033103e07143c380a9004a0f6c5a485f518b253d458c84fd1282259467c82d3143624dc1af80ff822e222a061c09d103e2bbca9680c28193259c514872b08be339426c830281870324061815b013a00140198b0516762d84088842b15710326061809d15de10dc04e80051531030e04e8b3b015203240618965160a00147cc8032819302740fb8aee81870274577802516922cec0028033195a13f458c86511caa2d8204ec129004a027406180c9162a04cc3088129004a212440f83c11e4503260948025013a119c59b40c38252009404e800500662cdc58080c3162a044427e89652265030e04e812910920b2204ec607000a04a4088881f013a3484a5990131ba2406c248409d82522124088809d018628dc525800500660f6c21585ab02c20c845b5845b105e4e2a061c0050066030c19e9255013a04a4424811104d203245258f990b55030e04e81290222001401994b308662bec5898b1b0856058204ec6070e7604a2045d4870c3901be40f839918cd014e09f81968077127c155400580de17d400286fd00a600ec07f80a90116042c04e8b3f1626185c57f409d8216027406186fd00a6001407f80a901160b5c06380b1007601bc2fa903b028231dc58e41418b3605045228afb0f460cd435f85950b2e1ee469589e11cfa1cb413e83a082831b6c30b94608217030c02980050076551a07fc0c30f4a01bc0028053007640ec0888edf2a8d0276037800500a600ec061903b02520444aa387a51dbd01be0028053018600ec03781290222551c012948a80df01bc05880530076050400286fd00a6030c0458dab00a600ec045806f0162163c04e806f0162163c01d80530186022c002903b0222551c5ed86a11f12267a002c5ff018600ec0028849018e022ca05840310f20b6442e8fd1025207247ae844d1ed60b540aa842703860842002c0c3007602a40128f2301861f1c05486fd00a600ec81d881f000a19bc65d887d195e044410c80b1066a16ac07f8b6b1dae06b417b40ffa076033620a8dd6800b00ec06193f902224fdc3e380a90dfa014c40f80cd016200143b289b7021616ac0c78d9d0c924c1c80683351a66213415b80cf0886286c50e8a8112923b941f98bed071d0016002881f02aa03fc3ba86bb18160ffc15682990791055640f834d1b5232fa066c6fd01521e9401d815480a7033406280a90076030c02987a50dfa18fc058815587f20442029c0c50152207c8a5831500a50336061803b019a05c40aa812882e303341448b3701862d2c01d8b4d14aa01bc058881f16921bf402285ff19262c5419a86bf0b2a165c3dc8d2b13c231945fe827d21e5033601280a90252268c16c86fd011601bc05880c30076)) (q (ReplayFast.packedGroup 6 0x1c9c40c8563079504c62ae80bb00e609242b88519000a02f406381b902620edc3868b95144e00bc4948a2911e24434728843b02b605543d487a703ee3db41da82a70552107c13f808909ca19840bc85a483ef10ec3d083d310ca119c2268077047e0e6415183bd02fa0224473841f0f560974792413183721c340ad81550f4204fc0fb8b951452289c8868929005e04c415f83d30252218215fc43b1eda0ed415382bf05521e9c13f891509ca169635285810db104c63d08649026107de06d865f03ed168e0e080511316527a28cc0bd0a32031a2b8c005017a01cc2b8816103864e9a2bfd31910c2113498d45718ae206e40b080bd0e1a001412480c700e6056c12c857d0846110c2208c951dfe356c2c785930b221a944ea89dd03c6075c0288d3513c23c844b688d91bca0a8c0fe881d018a0dac73681088afb058405e8259000a37ba2b8c161017a00140398570849309241db457589fa3cb22b8c43b1e99146e38d8f4a88330a8c40e403b85e200ea124c51b0aba02ec0ad87a10832100c43284630d420c144d08a291c9209242a9c0bd284a058220cc4190aba3d8c05d44198372157405d84190b4514c638b877d1e31146e2ae87a501b602ec28d81b9025232e228dc0db0176146c20c80c50492082228dc0db0f4204c2279c305017912461e983eb10ca036a245c4670a6112261b8836f047752341d1407380e6031c2ae80bb00fe0cd40628393076d01ce2ae80bb07ce1e843d48073101e1e9409480db0f4e13cc0dc80870aa504c6094885e81131ea43d3812c80e701fc04483330aba02ec3d08335018a473c1fe838d047642a40988073076e2194297851b074502262ae80bb066a0314044848908320eda244c07f066a03143d0848881130cd4062807f0f420224244d25b076f1e9406d4349a9f60d22044c1e7018e157405d807f066a03147d2816107fa114c199815b0112036c1f3853b0c920cd40628811017a0964a1280b71dfe275451486a118be3bbc22684670b62108c1db8076811319240f380c70aba0cd40628341067e0cf406183330176056c0aa88490f661ec424883e70a7602f4002825901121a9c352848b1832108c2208ce700a25234244834901f5122e4088a29144e26747248cad0b6216bc771885109161de2044c7b119ba022451684cb138203b22b3c5050909158e07d87191035157639184ac8aa70cd406245378d3a238a298c44d00ed0e8e1d18f8a8a5f024c17c80788a3705cc226451982b61a8482c40999042496c1a385b91036119c226871d00ee03ec1a88099223a238c1ffc44b07fe0052283c86110be1134637450387be04b227fc661233113ce09f8337018a20440ad815510c244f442f8649089a1a847098343144d13c603f8e6089c31214a4b80b089bb40cc7a194cb08e9084623180b104220544989886e89a7250c06244d18c1a344a260c71f28f107560ec81d5117d055e4a689292312055c86b4343929a0d0c288862a868725344a890b30686158a256c7a30175127e0808c8c84b7133c4bd8981051e096c0e043399d2237d2052ce87195227547248d2b129a27844f6872f0f2e2fbc0b790f51006144405281fd00b90b9e41480c48573200c297880880bb0b9c15c405980ba0162000c339000105062f98140877701c41dd40038f4a000a00dc6190035126630c909e82e718640b944918c321a42058c6450161121631e80b088eb190405840fb81f602c2239c51b016111ae33c80b088cf1a04058416782ce02c20b6c16d0161118e33d80b088b31464058444d8cfe02c2225c6bd016110e635a80b0886f1acc05844338d6202c220ac6770161104633a80b0881b19cc05844058ce202c21ffc6bb01610fe638e8821003e137c3b642b98572227a02cc0590fd9001e62580da8003000400343d99092371212ac44104a90f0690b8896828307940a043bb85c237021d9c827018d0e9e3f381b8874b4ee406d439fa8420f9a1cdc821205d0e6603a8720872b009c1d9409f8a66027a03ccad500f10e4e2048f3c84c71e24131437f80561dda1b9c0290ec50d4603a8ec286974edc06d4331805212b2194c30d27c10c563c4950686070e2c2e842f78e364c8a16cc4471dd50b5e64080da85ab0e4428142d3922e0552132c71f04c90b3e38b91f0859353040dc42b389a20312146ca91017509f661f815484ef190c05842698c8e02c2034c3e7017a1f6c0aa80c700d21644228892d12f6133c2a99174800b00148704245800a1b9a10cc0050da90836002820c84230014235420f800a4f52007c005001d01b6002806c80ff001403f4051800a0142034c00500d1019e0028066840f00148cf41f7800a334a0f8c0051311030600280c083cf00140f841c9800a141a0e2c0051d05070e002893a837b00149a741ad800a4f020d0c00527f506660029410832f00149f54193800a4ef20c7c005273d05d600283a682e300144404161800a2c2a0adc00516c905560028a68827f00145a04129800a221a08fc00507490446002887e81b700145bc40c7800a2d3a062c005163d030e0028af4817b00145b940bb800a2db2045c08b26e502de0028e491a1a209c74140a98952412204ec5ed0b5e16c406d8776813310141568f8a81174db42a3879125de369c90a921080df209c1f34033800a2be42fb8b7d07ce01bc59183350066) (ReplayFast.packedGroup 6 0x38e3508d2e816702cc071442d885a10ba281cb3d0bc61cb20cec7cb0339029681d815502b602ec00880bd0fa602920cec0771eba170c0ce886489e313c40dc449396fe058205cc0b910f61a243e640b982b602e435085028173056c05e87d50926031c008815510d6289c4a689e127a20a8c28182190b1e192c19980b90c5a06e40a88403079d140e05e801107ce14c451389e11e1214145148e491292113438684850d3a140c062841310ca1f0c05d872f1aba4f0c13a804102c1140e22680bd00220f9c2988a2713c23c2428280b102a2121434e87d527a228a472489490926031c38685210a0606e40c987c3017639c43978d5d2786058410e824f062601341cb82968a0724a40aa82a5055240d420f85031ed914c61f3844d13421a74242853f0326437c0dc44938d1a13421fdc15b1da20f9a17cc85f10c60b84242847517be4362177c7170ef60fea0a5c3e710421c5c3bd84db0ee643e418687d102b6004417c849301b60bbc514908b172a21ac436823f03721a8421181c30296100c0b383cc85df208438b877b09b61dcc42a80c321f20c34177449390421c5c3bd84db0ee6215406190f9061a056c31a8a1b05df24dc10e908b1cda0904062428b904246dc2ed424b80220f9c05e800519ba1c346af824b0dde1e5c9e886a705de124c14545198f3a1e643f585128a03195434b44fba2721fdc184881c81fb11043f8825f10b5010e02180fc89d726744788fe70b6913962c78c1e89af03ec1e744ad8c0201346318d7e892321ec20b91f90ff6456222ac6610cba0fdc0a68958889319746f485b6886f4b0443581af10d90c8e49689b50646020404186ac884b1f8c22a441790f653b4433832b1eb5105643d841110cd0ef61de80fc878f1cb439a870b058e0dca1a1c44108860c9a07cc0f918dd025e0f780970f8d053e02687a1026e031c306846309a216fc03b84a906560b7c6d182a1052e271c3c1824f1802357405e413782aa164c2c8810d017a072c3dc8d2b13c231943978a73044604dc940410f866a254471d88ef23b627ac51389c713ca200c4d08b950e5e1fd43cc8a73219a088c446409790f6025c3e58545068503f6300804d1afe043c0a7801501fa06743b5410f821e35fa00bd0df10d6005c0dc4277809a1e24970409786560b84a764043809a025c08684d70c0202f40218f7f0a02400c1898fcf0af615944038277043227aa1dec04d0f1216243098f7f200624d21dbc4370909021635386a510d2202416290cd01090ed630687e087131f6c2f48e5b18862e146e38a0b0b22164c2af86a71796096a07ece0301f90d0e43d8f5b0e01039602684bb01ca098a027c5f3231e4db426d8ef5009e13ec2a185690b190b3e5028d2b057e2c8c036800f2862104c25488c90be6309c4798ef4857f280c6238295a5a22682142c4051189082e3d28b74837b0c142ac8789098e463c324910f073a1bcc38c85f30e82528426694a70bbe1a740de8be10ab21e248878703073a17cc26386f30e821c64a5084cd231e1924a5385df0d3a06f41058b77284e1d62105c0db16ea19b493a41bd8faa21ac5148a271c9232b47448e8716e9046e3248c870821041e2c78155129a0d0c85981b902a20f3a044c11b0cd501ce206841500ed004603982cf020e031419a8089038604fc1f38285018e01cc0aa87a10022036c20884910faa3bbc3d487a71bde28a449b910d1a1e0afa008c0c5066a04fc0aa87b30f6206f42a78449094a24dc886801101be1b82083c089052a01cc3d083b70822496a044c295050a031c03986c102aa1e842c787a501b60e2409f84ad0e920f9c0e18eef1452267404480c524b60d1c20486490de23d6c34486e30486514c23680cf089e16d415784a90ea2205438c94a70bbd02267778a2f114a163c51384ef1452394449b87a70f520cd49718de712a2426c6878395011204d41b0820b11ea0cc413a81070206552a1ccc44103a50a5614a838980e60b3e25687a51402036a14ac07f03720a140638155027e109414a80c507aa1ea43d383e70faa3bbc6f78a29126e443487e82bf80221b8214ac4ad037204fc212807f050a031c03986c10f421e9406d87a90f4e0f9c7778a29144e28bc728910d1252229414a82cf017a0864208843310ca44a423a4295837204fc212807f02aa05841909315222a2894395845f0f9e04b447a820b02060a52142c4ad00e61e948bb80da80e701cc1f341f78c96163c5d6413186e20dd4120817480e70a142ae813103ee031405d80730ef61cfa142c55d026214ec05d424990aa079a0fbc0730262157405d81f70372082629d834d0ef60fe20fbc20900e7157405d81310e2e1e843be87a501b61d2c039812909d501ce3d0855d049204c43d280db03ee3bbc514893701761c5c3be874d043a1d2c298851b059e03140638073050a39b43be80c3072e01347db42859042031c10e8eef145224dc05d87170efa39b40618e511786093c1428389020212ec0a580e583d203920fbc0bb0a621c5c3be874b0a360596211877d0e2e12ec0a58417087606e41a6816482630924039855d01761e8428c813103ee0edc094857e83ef1e842ae80bb00e609242b88519026202f43868005076e100c4328467089a01dc11f931107320ffc15182af02f2108c1e38c1904d2289c282861e82f305e440a872682f3))) (q (q (ReplayFast.packedGroup 6 0x3b946ff820d0e5d07ee26e8b4516a62dc459a87a30e0e0f5c0fd917316460f54a108aad0c762f4a0fdcb4506a62dc4a1081fb104e20142548a0b0af63b947d08fdd0f062c3a1ebcb450d821f445f087d7048e2c3c5b887070f4629c4a108827155a12bc2588a0b14063b9411083d71d71091e26d824687af1614335898e848f1dc401e8b8e841b2fbc40090510a2d01f6360800500fa0f9c5a98b710f461c1c1068b231c3a209ca108b0f141612c41df8ee517962f845bb88010eb23b3c7d9420d80fa2d140028353048e07ee5bb8be116e21c1c3d183e7104e2ab4a10820d140a282c0fd8d2b1dca2f2c02c8fdd0eb23b3c116897f23ad01f603e85e31e1e004203ec00500fa0f5c1d48435018a02f400283b9144e0cd41074499838621b221ac0450faa40ec21a8b3d16d6209c4ba8d2f19fe281450581bf035e27847728bcb123a1e6482891f50eb510d63ea8435167e2c4c29188270b1e0e4a21ac6c119f61f5443691ed086a10064ba920700b612c420043d787521b041df831f0022178c4138a0b14063b9462387d50f461e9c77791ed277610d4404805b08010c7e18f813f017645b40b0431f904e01145028a0b14063b9462389e11a561f54a28880318a20c7c9dd83d1935a055a1dfc4db0bf22e3c13287830d7200f462793990ee20d34a3283091f820f4203ec7d500fa004495985e280fb001412387d520760ea41eb813f017a072c0e18eef077e01f45148a271456133c72489e11dca25ec0e2879920a224748fa43d79df6108c94482a310664f4468289e2848f10241a383d71ed6091c372836f017e04bc5dd424787ae3dac204834707460b7c297807729c2162c2a4818f1f4212643c1824687af496c2a086e3171d0ee60e18eee872728145058a031a5627847988ee5188e1fd40ab407981b23f340ff8156803f10241a38f5b08224bc403c801f01ce02fa11bc839101108662c784b12325083e4f082191e1207b6282818e83b7195c901418f886610442424045808a2d2c58a870703d90576660816708e9055e4d08eef0faa4ad40db81da817f53eca4691f280272cf46ba8b70800b0014009813f060a02f400881bd2a8a0582059c3e71da228bc4528a291ca224dc09f8155038646e4484833504ba02fc0c0401b923604b2009c0b30026006c002800f025232e40de87d517b626345958d2f01c61a742aa82f881670c1400240af81021f6407f4005800a006c0074005800a006c009859b02ae056c05780b282af33ec009801b000a02cc7a7869d0d423bd4a7a8b3b16c22cac58c948716c61c144138a05125225443138e3c816717cc002846301e9001600d800f003602cc0ad8013027e081c0ab86a119e228a451789371ca222943508011018a04fc0aa81c312120cd46c992e31f1202fc0808597184e02f4002825d03020f12059ccfb02ba3c040c78cfb0d3a02ca0c7c01b1dea0e4a0aec01b02af004c23181570be6463c11b85c282af134498d842e8167006c10740af8d4204fc0dc842b018a0f547a7818f1c9e28a45138a2f1b2639440ab88a5015e02cc883815c84372084a2d85df09be130410d42eda9c2064a107ccf11675063e09f84d320f224ca078cb1b28c2368a074c5bf0972130c8bd82ec814f059c660401b814e1824342801311ee0f0c8c78f6301e212a425c80e9031e0e7c1eb801b2026083c07a401b814e1a1447b918f097203a407883c30c120f5c07a801b07710f5e03b834d26360abc03c83c908664f6c28e8484814f1814009868507ae04fc0e183e701860314053917b1ec6463c25c84a907860bb4777920d03410f5e30280130d0a029c8bd83b99ec6463c25c84a90786508426e82eda6360d340ce91ff10c908de8bd828a841f02ec00887d5040e439c8df8625021d076e01d8bee83b328145018a0d141e24a46238d23114a015c22d845d03b24d5c57c41d990de21b4672884705da17540ed81d907722b9a009c5090025079641085b881eb0f5c2e14031902e0502009c013109203d408a80f30c1a079405387911d6a00c496c821d041e118c7ae82370b8a12a425c850b0436309c1c9850f00663d4a287d03b191e2f54a1b8a288a17108c9449012841f4dcc07ac0f5014e00c42858f5d0be6171425c9081041d142e07a91a2851702c4819847481eb142c2de846301ea004c007828b0faa038c1c9428b8be6136c0278ccd0f060a2a285c0f5085d11ce3508e8e81eb03d41e180770be61a148c784bf097242042398079002645dc342918f0952508426ed0131df501e615785d700f21262239c685231e0f0c03b85f308660f5c2eb8485013636047a14031825200c21ebc4e109ba16fa1dbcb6907ae2caa107c375046e083a1c9cb69167620d4959420f86ea08f4107401f803e47cc0b980931cee01e213dc473076d084634e85e500bb026c6a48da880270f9c009813f08623bbc514894900ba1a144188011017617c42df84a918ca1f2405e405d8faa004c05d813f08623bbc51389e117de28bc452894d145239444a48ab902c2439c2828011040e05542cd815b0252084443184631eba017406180f30b310176288850f0a16076c22f8da303ba0174259421182b610c40aa83d30812117413d81b903b203fc108401387ce04fc2188eef145e22948bb813f02b60e4c09481b900620f4c89e89af0026030a217c12910c5) (ReplayFast.packedGroup 6 0x268435586c10faa1e8c960840087ab161c777401f800a21ec00f8a3a87a310441c943bf812e12421dcc005082212821c9c9a114e61a742b343878f460e4a1bcc9a11dde1a74211848525fa538200fc68b000a21ec00f829a86ef26345968d7d01b10d460028a010d0a17c42df84a9000a21ec51d835086b31a143e44351905a50849038a030faa1cda170c00510f61a1451d850714021d5c17094e118de13844dd432996922d8c2c79256864b540c3cc42dd851e069e0da86a3034e1b5a0dac8d703c604240da411786b231ea000c61b0c4618847f48001022d0b4e6b7871112a10b361ca872906c105d61a381750911080e04d94a706a24e8a0ead545017906fe5a68b0127da4a5a0bdc77b0e7e14ea094cc5f2016317c2c785af095e3cc4166812882db33ac0dc41298b1e317c094413390323ec41a6408f9a56023c3fa8c5f0e0e26b420f895106760dfc2d983592761048e38387af024504a64a685b102f642ca091c2270e5d02ce25b8324811f37fc0b6407d94062e8421490648053396c5058bcb1aba280c623870510da0de41c440278056009c014928f149100fe1698a48800b00fc04780bd002201f409f800f0faa04a4091813314563b947138161144e278478493d1145a27045148937000a031c391870d02b6055401781bf016606e403f84f105520a9420f88ff045e07542cf81e705aa0d8406241d5a35604b432e91a6816701f40ad808704b602cc06241bf8d421a94353825b037201fc153910d0b4504ce1fd8ed904b606e2091c03f011e02f4386807d001e1f540088005018e056c09f81550176072c0df8a29144e28ac51689491c9227847728da31bfe1cbc7438baf27a23c247ee880320a207f48eb813312f6240448e896d026a103c11691f52502037c1f48da4811f00fc03e800f0faa023c0df8a291ca228ac77288210e2e004409f8e2702c2307487c81c3049e0ca424f8386811f01f4007803f0faa0044002813f040e02ec0df8a29144e28ac51689491dca27047ee816113c21e5c2828799018e056c6d1872f20a2048c40084a9095e07f42a8808f021a099405681e700a20dfc35391aa837f00fc03e83b9001d00fe413803f00fa003c3ea81291406311c16e8b3b1e02096c688403f80fa001401f882503aa2cdc2f48b3a807f00fc81d807d001e1f540028a051416280c69589e11796311c16e8b3716762cf42f18b3f0a060ddc2f489a117de0e8489781bf0eb60ea410182bb1119058e4f08d2b02c637b216ec07d03ab3c3c007403f80fa001401f82dd166e2cec2f48c3300fa075216ec2dd00fa003c00283bf07a2396c56492b287a32d248a0885515d50efe01f807d001e280c6238f5685bb00fc03e800f000a011416e837794a22cec3ea8b3d164a17a40ca8825140a280c4f08c4717de429c867886d07620aa40f184511f990b7616e85e903ce521c5b0810d2a990b7661982dc863f043457842dd80fa00fc0eacf57001d058e9408a72808b3c3c59b403f80fa04a40229319007e218498d85471db900fe03e8129008a4c6400780051982119c0b1803f0bd23c3c59d403f801e20a45018c47007e3c0459d403f905200fc00741c79e022c620b1c473169101161d4807d0252003c00281c70536011416e88bd0bc6518472d85e914063434623831f0c92444c3d18a610f5226843d391ed13ee48fc35081b103aa3d1447683e901be058c461431f80fa064c0e3c82100fa00143d08f6b05ba10241a381c70a9601dc97881e5103602fc38e80e685bb0ea4007831f008a0b7408681e685bb0ea44148a03188e004c5018c4714163b9450289e1001e0b741bb912f04560bda1bbca051a6a34ac8f182f68617078c183c37708a2526217bca03188e282c7728a0513c20f4216ec00f22f22c4c58c8e391c221e6491f8eef13ee41440fe803a85371024430425ba63215fc2338cc0838f01f4204842e82db1fd4096415f8b1e195ca3a40a382da10e423a407d81460f9c00281c302be02f403e80c5066a0044777820f144d01f6051815f017a070c1f385f900fa00140088eef1452289c724820f284a01fc0e3816082bf08dc03e4131969a2c748528af28147028c809807d000a08dc12d81311ba23bec5388b4516a62ddc59a8b230e1a495c413858f02bd096e8098efb1ea504c603e82370146404c00281311df62d4c5bb8b350b1e498a098c24105aa1e242fc8005082210cc23a82f91f3a52347748130846f17e43bd84db0e2e265a051c0a304b608dc9f8425b8536028c03e80050f1208dc5a98b7717c22c8c3868827066a49d450284cd1dce17e42088433031e083423a881502ce458c26282dc846f0a6c05180050faa3c3c5288b37167e2c4c67f870d104e0cd42218a051416280c92b802f1796311c2c886ef04b61d62051c5f900fa1dec0518c4f098a0d3498d8236853717e403e8409068e08dc0e393f10faa3c3c59f8a7515fd071e1a38409000a1e2416a82410262523466b8f8b060e4f6c67789ff1a62005414d81c70bba139c17b91f30ea508de3bd84db0e2e20841df84f70615083621985da84030ae411b41ed83c6074c09a87950962319203ec00500fa07ec09f83e70faa02ec10381b9041a031421590e7040207b2106c00500fa07ec1f3813f0372081c05d87d5018e0044360835308563b648738ab91452289c515894913c2)) (q (ReplayFast.packedGroup 6 0x118c432804d0c1a13442df87cb09720cac16f834d05420a5c1bc8783049e02dc51440e381c62d820b1c029000a008c03283a9104e281469589e114163b945018c47051a0d6c4138a051406311c91f92c11732058a1adc827140a34ac4f08a0b1dca280c6238f01051b2b2445e8b190fea2fbc70b81fd02ad016602c8afa82e734d462f8335135a1144a4c8b8507ee0eb2016c82714062e8462387ad066a4b045028d3518be34ac354821902be163c016402980ca00a40b9828d07d105ce0328029104e280c623807913421a9c350923f140a4b040b1c1c11316058a014c173068e00a4032800506b631b45b0828d160e20b45058a031796311ca12886d13422dac21186a1103a026496c82f724d90d6e0b98005104e281450189e1188e0c2a04cc347000a100c04c8f6b03ca02fc63a926c86173bbc3ea842308322fba17bcccd1ee905ce0148065104e2814695941f1406311c5058ee51a6a317c1d4800502e6079c08c803f13421a9c35282f718da2bc458d8b0710da037482b844115120c2a17bca03188e28144f08d2b05ee38e4a3080f115f645e49608797155a1e640918221111905ce0148827140a34ac5018c4713c20194a0f817318da0a347df837a82e70194a0f8f0108c60e4a02cd13f199e2c72014c35b00ca05cc0f388291406311c4d080790d421a741b68a0b17963b94502802907aa00e44d086a50d4e1a8462f8d2b1dde01641ab896d02c500e600280eb04ca238c233844d00720c0a0f6d0d120fe419419e843b0e2501666118b2d15ce2cbc3ed94df259e016425b84ff03d90d6e0028029071605cc11d402980ca05cc0f3803f105228145018a0d13c2311c691835b134201e40ac869d0d4210241eb87d5172a00a21adc06502e6079c41483a9000a0a241c38a051406311c4d086a506b6100471c8b1b100a058c4b68436880301940b981e7105228145018c47141a0ea40028289070e268434e835b1a46278401f83d720760bdc7d483fb87122daa17bca051a561e8c17b43d783ce1e0c26d88e30202026c134850526d2011c5398f0d15e10f4622a878c870f28146958b61117a2c6417bc7f505ed0d6e0f388291406311c780835a80532cb459787db00510d6e0f38829140a34d45a4858f16c22bbc58c8bd1066a39343948b848477001420983471a4e08ec6c8407da0b61a7403e417380ca05cc2f3828d0776209c5018c4706b6118c148c29101e90d6e03281a1000a0f0c63780650522067434782b7084e0d341d4835b0faa209c7808a05141622f45b189e11dca2f2c71f815682e705cc1c383bf88c617cc07a43bb800a0f0c018c03113850e1e0b980651052280c176cc4703432684350807882e70194002840303420e2c28f85ad02a60d1c6c88f5d05da0e8c297808d1ffa05cc3ea8fbd090906860d0837b88c60a420d0c0651052280c6238a0b1dca28144f083a90be60f0c0ce82b71e02068458c435b984e3bd404d869d1c6e0f2a148c5f301d2170a0d0c7d501c62d8445e80d90446055a03cc35b165501960028a0100ca01e42f3838716a617b457c8097161e00140118b23066a2dc43d19228812f0efc002406580ca28040024065834201e42f3800510f61f541c3809700ca209c5058a031dca311c14881ef1a5e105c34e91f90df50a464138a051a5640ec1e881190bda2bcc6678ae280cb025c1c38079000a21ec00f806507a1025e03c85e7000a0efc04b81a100f20e1c4138a03188e00141e8828907ae17b4148837b15e5025e1c380790bce001443d84130716025c1fd8f5b077630321fdc4a100090f464138409140617b462390df15cd0e1e03c85e701f106861e880791042068420a88271406311c1c390df08010e1e4138a03188e282c7728a051a56179c002887b0752100c1fd81190bda163c1c381ef082f1f544d08eef0d3a108c37f84830af6436a1c3caf1070e2b9208cc11916951056002887b018201961c681ef00c906861e880790bce001443d8685147616fc2548415034226349cd44158d0a4dcc1ac43d180f20f4441083510bce0f5c6e883fb0812163c4138a051406254462389e8881333ec1ea4401965a2c440d08b27104e16741c343fb800a21ec208818f0866083437b853915490f5e2f380050752100c14485ed07ae163c04b8af115ca0e1c4134097800a025c20b43d7800a063c10684150a7e2a921e8c0790bce1a142df84a9104e4b4472e40f98d0a001443d875701f2217a1a8c00510f6320a03cc005140201e2197c1d703c609fc09a86532015056681f8b1082371f5406c8ded14e63bbc4d08bef1f9a07f417882bb0762223203cc07916e21e8c1a88b53000a0f44591882b140a34ac62f8d352862385c31d815902360cba1e8cb530772007c2c794c9166901e61a883fb20761f544128a051416280c6958bcb188e308c03c8b4b16d6306466e8c43175e02ce0db855f016501e61a88825140a34ac5018c4713c20f5c03c840107aa163c1e84401800a21ec20181190b1e10021fbc00508a6212406b913b06be0b1c1fb44018822218a1fdc8291406311c2a689a082332c5414493a880f30fec08c83fb1052280c6238a0b1dca28144f083a9070e01e2016cb8503c6074c0eb83ad0fde00b489d40799c72518406c8803058201e21fdc351003e0f5c1f4cc3306d90f5e1a8801f105a280c62383d50772) (q (ReplayFast.packedGroup 6 0x282c7728bcb00de2ddc5f08baf049e0c543c4804d09160a7414f821d0626382c7af406f821a00ca030c033022a0074591800100ca01840148b0f104e282c5e59425060a2dda030c33516d229c45a986370b1e1ce4325882901ae28145018a0d213613bc5d089c1051e07440d34033803a00040328b6915f245045058bcb00662c3ca12814516ed00ce032801d16d22c8c57c914114162f2c7728a051a6a317c2f780010e4629c4139802916a654ec06e8e6d058e05145bb8be11f8e112411788ff120a107ca4c8148805306f4000c01d16e22c8c032806f140a282c5018a0d1a563b945d089c128421e8c76b8b0f0052000431b810d00cd000608a8b711a561e8c70b82231dae2c3c25487f50e0e27844a68d35066a2da453888490b3600042f385c50b7e00cc0678463166a04341af909b07be2ddc05780e104dd00062cd8115095229c40008463212500060ca8d2b0f46385c11187f50e0e253469a833521363f342cb800105b900a600e8b2316e201940378a051a561e8c70b82231dae28346918d3518be2da45388af90bde00a45a9953b011e526418b845121d900a600e8af916462dc4032806f140a34ac3d18e17044650842548ed7141a27045058ee5066a2da4538859b0052118c38a85c71ed645ec6fc8475016215bc86940298bde426c0308fcd0b2e0c6a00ec01d0052008c002405d800a0e3485487c3089a064a014ccfb00ca05cc675801d0052017442a8f8e80bb01e4071817300ba0074014800508a6058c324848b01ea17a40c140f5856e00fc4148a0b1796060c07a8afb284a215458e40f5905211c491f8a031742282c5e58ee5140a34d462f811502ee444c07a923f258206d417f80df29322a24228418390aa06fa0bbceef13422c0404292c105fe2154a4c8b09096e2eba0b1c06500ba058c01440f5941a27045058ee5140a34d482a86dd06220cd406f818306bd01e60b9805d0052019403c88271416280c5e58c47288a3bbc07a87170846064c245877b0266430446d874c82e7038c02e801d005201940028315091633ec4d0869d0c0211d42428fcf15c20c64131827682c7064c07ac25b13421a7407a40e380ba0074014846322bd01e658c898d16550176239805d00ca00740148b19066a2154194405d81c611cc00e806515922c644c688271a5e2cac505869d1796086ca22401d8052019400e816303ce20a45058a031796311c02e807902b205ec23b4159800a104c043823b068e11a41e5948d02ce08c4660848b032501e60d083470a763c04a22405d80f201940b181e7003a20a45018c4719d6268435286a70d3a05cc01481590faa3e3c02e8649037e05dc58e870d00b105de0f388291406311c5058bcb1dca281462f872302ee05e6aa18af282ef03746dd85b70892164425a92c10d25056603c8163003a019467581e71052283469180571406311c5028d3518be00a429d8333041226840ac946715ce2bf491f86a71c9a4b040f18225043e0c1a03cc06502c6079c00e88291406311c5058bcb00525114104807882e701940b181e7003a20a45018c47140a317c0e38f331692057c0f38829141a348c02b8a031742311c5058ee5140a34d462f8aef15922c145a4833502fe4b0406e90571ee6426c544832e82c700a43cd802902c6118c7b1416382c600740328cfb0faa071c7808b0503ea3acc5b14163860a00a200ec029000a00740aec413006d03d642b815c803b00a403280f5003a038c0f388291406311c7808e690d3a029c0b18158814f0174053823f0915058e03280f501c6079c734869d1052280c6238f01140a34d43ea802902c6087411f848b00ba37441ea8e4d172a2b9a0b1c06501ea038c0f38e690d3a00744148a03188e3c045058ee5140a34d462f803f0faa09cc014800508a6029c6e883d51df602142c186c50f12058c3a687530e0612a41c48e450b6d058e00284530f423304401817705d61b4c1608e98814f0014201825b0f12017442b848b0a360cac988827102f211a49c9405d800a100c23a80a710c9007607a806501c6079c4148a03188e3c04071806503ce20a45018c47104200a43be80050a7605cc11f848b00ba05642018193069a2684660801d09be084202ec0650052079c4148a03188e05cc10e853b0666281469a835d06c20f4c0678865198201740b141738e2e1d346cf87c509160a2c04d81639f86238a07ac06514ba2b2458c833501ea2d8c4138d2f0e1a33fc92b8a0b140606dc2208bcb188e3f1c377810983ae123c2ea40f580ca2c6419a8aef00521c5c3be80e303ce2d244148bd1140a280c62f8d35188e393403c89a1043a1a743a68d9f095216dc2d986490b1e0572071c5590053038c0148cfb06d900a601480050046038c014811500ca37444138a051406311c5d0810913421a8407a84090bd205641bb827302c503d623185f701e9058e4138a051a5634d40138a031742311c494923f25823af40e981e303ae254c474890d03da2c441648173164d04261588b2a81c70014014802302c601945b08c6d14c200a408a80051f522c6c0718b07104e34bc12a8a051416280c34e86a70d4a34ac62f8ee517962e840f181d720ae509446c8b6b043604642f4840f222604241b58251060d086e2fb821a81c701945b08c6d022a0014071828d0512298418f903b07f50a3600283970806) (ReplayFast.packedGroup 6 0xe400b83e70d4226849e18a291c46392413a81c5237e12a402740398002005c01c83e7001a058401e81b921be28a4724942502f602f201ec0010072031c0ad8017010e0f9c01e8151008601740ac40438c961a8487290b2807b0d1c002841319ae0e8c2348d268073000410380110176031c0ad800d02c2055400b83e70faa00e401e807f037210ec84890df21ce16042c18a29144e388c886802f0442094a01ec00508260d1c01d821d239e0dbc1ba948d19ae11a420d80bf053500ee711872f29fa0c2a01cc001018e056c0068161000a005c209864b0b1e1a8427889a1278646fc1a38a27063a12c44f08ead020d00de01181e6802f00e400083e7006e056c00681610faa00ec4d080170d42118a01dca291c9250942794039800203140068161017608a41f3803702b600441038ed71c46271c4d08c0113be1a7477a824a806f0004006816d000203141f38335001a058401b80bd0072487201bc037001a082201cc0c70b22164c19a800d02c2095400880bd0aa615f412c81cb13aa2774221805103ae34d448c821f115a39b467640378002031c062800d07ce081c0088161017608a419a815b02aa1f5412a91bb1dae388c83d8b9910d6164c2c889d113d61a940288c7d20ae302406f838e806740ec09c40298b1e20ac6dd8a050cae194c69a8e6d2a760b1c2dd400d800a00a4209803700520eec000800500520e2c1398453008208ec0068001000a00a41c582070066056c05d83e70faa031c020823b0372079c061815500fe437c5148a27145a23c44f089c10b1e2fbc01c82a7054a03ac34e864901da1e32006c3e7037202ec05e87050fb6031c0aa807f172a03f45148a2714563924478802f1dca35947e38591001a50cc0344033800a00cc500802906a2000410380bb017a0f9c1dc87d50022031c00f858f037201fc27891db064a2b6435486ab23ae0a9c33e4029800a00a45008001017600a41f3800510f600443ea803b007a031c34285f10b7e28ec77a84a903721a7469d8da2807b00ec000802907ce081c3ea85f9021a136c0238b8f048e4e642c7869d007a1adc35c809b1b520c3c46e84f08077000402180c7017a00a41f382070faa004405d80c502aa0cd4107894113aa537c6ae8fc70bf2025c061817f008e163c19288f123b630944f184af057a05bc78480b5111a00ec0c64047800a21ec208843305f1010e01480338be203e2014c02900020f9c3ea8011018a001419a8033008e1e2403083970172180418a807703d20c640cf804280c3000405e870d018e0cd4391827307ce05540618061037210ec86f8def1452289c12e893711e2278420f8e6d27a223fc84440618002056c1f380bd0e1a031c19a80c303ee079c0aa800508a621241d480a70d3a0ffc4d082e51452289c516893713c22704736953b27a203b415d83d0808f0004063833507ce1f54002877d0e2e099460e824f029637bc3a7874d0f8a0592019c1bd0053000405d83e70faa056c01480c7040e00440628155066a011c05e803301fa072c08781370b26164406187b900c226b43538050808f000419a80c7017609cc1f3815b02aa1d54410810d0f06099426d80c301ba07dc023869d07fe112c24e89a105ca1dc418488190e3a28a403280ad126e394488681b918120d9483f4065800a111c938404783ce136c4718101013609a4282936914e6011c4f188e1024901864d091bf144e28b483d89c101da11e2014c59b000202ec10383e70faa0044062800500c202f408785f3078631bc0328463033a00a44328071072e053a032c011017a072c0ad8155014a1a842cb8595099e3bfc4bd825d051d0186086800101760f9c3ea806108c617cc148406180020f9c0ad80050d42268451389e117de0a8c2f983c3184e136c0858c6f0202026c29283cf037100ce35084e4805300141e18c6f0be6000405d918f0b86219425480e90f4231940dc8fd7138d00761d6813501a208ac1b040018066019400e863700c22c3c4128a0b179615b4014806102f60002030c029000a0574000403380521e6c0004029803a00a4587882714162f2c2b6806100ca0074019863716a62dc40148b0f104e28344e08a0317422814695800116d229c4002802315f2508438380d9032a37fc257822101322cd419e94c9005e114423d89b50b9603b413c86ae80c3019400e80330c6e2d4c5b88029161e209c5028c5f00022da4002858f0c961ce410c8d79004612bc57c84ff01a611ec06c4033803a00a4587882714162f2c2b68065104e00041a982ce8053007400280010826019401480610c6e01bc075803310c901be002838b0826122c233844d047a0c0c1b79081004649fa030c0050826118c0758865039200ce3d0806680530004002838b003a2dc4209806516d229c40148b530c6e163c3258e5b0e7235e45028a03141a033c2578c5f174227046c88023178e074440c834715f22cd40698191051e1c942e58067120e401a014c3bb0003000400e8b2300ca2da45388005006601840148b0f19d64f944138403140a282c62f8d35179650945bb8717060a2d4c31b877b00de033c03c8edd10ca1d3409984bb0916284c11c84d680f3096c00284031982215c0f48167034501be19a800508a6212468a8bd3043a089422a95311b3d00a60308033003a00045918065000a0e5c01486371052))))) (q (q (q (ReplayFast.packedGroup 6 0x2d82028c00100a2007403693f9104e28145018cad13c2311c0478b751d564b1c3248392811f0004028806d003a209c5018c4714162f2c86187050dde28146ce93f9011e37ec69794130d4e07044c083351875023e000806d104e280c6238a0b179628146958c23195a4fe48e98d570072209c5018c471731021e3df8663033501e63328e8880a3000400e801700a236742cd86c1104e28146958c2306a901c63e0884f058e1cba037c8271406311c5058bcb140a01a41f28cf280d332b485e87050dde224c21d8a5a80a3000400e8b750e0a2df459086c1104e282c5018bcb188e430c0008b7516fa209c5018c4714162f2c3778a0514da461c697886d036e075c2ea83351f8e014202ec00127ed007600b801d00ba2dc40008b7d104e28142cd8a7100da1b041aa406580022dbc9f985a914e6268477782f10ab651540db842080c31eec32c819a80bb005c02ac2bf104d01462478950807b10c4232401f89b213e48e5875c803b00043aa80170b362c845248b1b164600f4139801d08a633f200ec0551d561ed44138a05195a213c0c58a03188e4b045058ee51a56007c3318b9900a2007416389711ee1015675587b5104e2814656884f0316280c62392c114163b9432c8055026a014426c801c80ab209c5028d2b0a1901464138a031742311c5028d2b026a1784485833d087641fc92c81dd04c100f60008b231636292459080170b362bec4138a051416280c6568ee5188e1ed47558027109e062c01e8a6b1d7233c436288a0807b00045908eab15f6209c5028cad0f6a213c0c58a491646009c5018c47258234ac00f86c10cc648fc5cc8ceb03ae17844b99236803f1ed4383801e804f3aac3da8827140a32b4427818b1406311c7b9843f258e196401385e1025a47b426c81d2804f209c5058ee5140a34ac18e8ab11015007e0c5872f1fd20b1c19640178002005c0d68001002e0f9c05d80db0f6a00f4063815b0cbe213450a8c47143a3b9450d899d129203140aa801f066a2e64013403d802e031c0628005000202ec06d87b5066a081c2804027a582011c00e81350782199c258859301ae16d200fc3f10456479200ec1e3084a016c5194017800200747918001003a005c00f8b6f276a2d8458d8b6b0bd2396c20388af140a32b43c78026805b163c1694027800228344e08b6f140a32b44268a61026a095c4bd8a03188e282c5e58b7108e2313491f8f4505ea1d9a00fc01d002e00b40008027003e17a49fc402d80ca0076000801d16a22d2c58a937f166e005c4138a051a5613f408c83a6803b005c00e800100b9007600e8017004e007c0f385e9021a015200ec001002e009c1a58a05135a280c6238d3518be2d9c2f48a6d00da48fc19a8b992582078c22890192932254400e8050804f0004590927d1631005e00b8b4b00022d4458a8a550d820b6a00bc001002e009c5308b6f16362cf44138d0d11662dc2013c017005a00046ce806526fe292c5a240178002018401384530d82209c00b8a051416280c5308b6f16e22dac6568ee51796311c95382fb0f1e20bc67f813510d606dc01e80ab035e3d143af8809224e0964191403d81064334100401788a6209c5028d2b1846019401e8335104e281465692a723a6280c5d08c4714163b9400b87ad24b21ed43c781350da6109440140658002209c5028d2b1846280c6238a0b179619b45be8b75271a21b4a09886b0e0a02ca030c001004e00b45b78b711f52011c413800116de29845028a03195a311c5d082fb0f1e4b043d681351e8a109443586a9000900b6013802d0bda00142c7888900a300045368b7d15ee209c19a810d140a282c5018e3b161a41bc4c68d2b1a6a33248ef91ad056a44ec06f8280805b009c4148a05195a001469480011052281462f8c1502be08642c78a031742311c69a8d2b16fa00b47b981cf0f5a0cd482d812903a62e140a387ee804f2c8c0008b2116361ed44138a05195a34ac66f89e114063aac01385a701e1009e623811a803f20a45028c5f1a6a32b48e980511a56009c00f4051901e014202ecb6f276a2f945b0401f803e20a202aca5d002e2c12028c80d0e161c2402a82cc809f199c3b4404787e619a406f955c80870fcc764818917a500f65bb870514e2209c5028d2b195a26b4a2f91d3254e04b420f9040803f28144d6801e80731c143778892803f20945028cad23a634ac457945f025a107c5c2833b06fe045c61e40178452209c5028d2b195a34d44d691d3254e39bc89d812d06fe09b2006c4330bbd00162198b8e8003005c0028a01000a005c43d800d007200040b083e7003e1a14a278a3b037201fc21d861d06b202f200fc001002e00e41f387d5001a0ee41038011017605840aa801f018e06e42c7807f09e2518c71d88f123b60c9435586a9017a26644f184af05520a9c07f841500a2195c06a85b08073001400b887b001a00e43428a3b0002058406280bb037208a419b82e11dae46ec4e389d1188e277c63e83e7241e1f5453980cf17de18941b183ab10e900e600080bb018e031410383e7000200340b08ed7138e277c008801714e6141401c858f031d00e60068492802f005c01c879b002e00e40028413007a118c0008d1b10ca004405d820707ce0efc3ea834700760de410e8a271a4e278423484190f3100f60008207017600440ad800d02c2) (ReplayFast.packedGroup 6 0xb1c2ea822f00b6240c497803e810b209c5018c47025202ac071886c810700040428192807f0b1434f880880030284000803f16ee0cd441380611ee6010c5028a03195a311c5d082fb25821eb42e7403f800e024400083a908a6209c0308a051416280c6568bcb17420bec652803f01de2c3c6f58a7104b204d419a838112ba25ec0d9844501ee020c3b340ef904e28146568ca505f6280c6238d3500c21f6c7b9886b0d560cd41ee8c2b117d00fe4138a05195a329417d8a031742282c5e58d3500c201443918273000629c419a8d6f007e2be40de8058807f0cd40b74001800e1b040778b77066a00fc4138b091416280c12a8ee5188e2e843d68b7713420004295403f81de0cd45bb8a6500a2001c360845304e600fc1428af302622d342f680dd07e6390c5028a03141a32b46238d23019622ac47a89cb14ed00fe0488051000e0e5c2fe803f00b103be0038433104e28140018be10f4a1c340ac40cb85f61e3c953813481230244050cb1d00062c8a048c091104e281427e8f8e81230144003827301223744050810b037a016409840a19ba2114c4138061008628145058cad1a6a3b945e582fb185a032c3d287d30efd024613980070d82114c0488b7702a22cba048cdd1104e010c5028a0b140632b469a84fd1dca311c5d082fb185a2cd496094b70f5a1f6c2ea848d03050216003805102e601661cb81ef0f120ef4256403f886607bc20286ed01461be424282d90aca0052003c0a1007e02bc09c882514162f2c00394250149001e01f80a1027202cc2298273015e20945068d231406311c5058bcb1dca02b40368129000e371c2218441193602140eb86cd115a25f402581270ecd00fe050845301de00fc58c8a5d16c62c1494e8aef104e0cd434c8169174a28145058a03008632b45e58ba1070a041408180f71bae3f1c387827f02761eec426852d12e900fe07780a1007e292458e82b315ca2c8c57d88271b8e016412c8a030d4e1a94406880f17420244276403f88a603bc036817b031e17bc8a087db1b8e33fc01f8a0514160cd435386a5088232b4772804303c60bec174813482df052409d8135120a053c1178f8304fd053e12e8fc7070a04143ef40ef84e60284229806d01de44fc58c8b1d05662b94697882719fe110c22086a51416280c50681d303ae3b945e58c471a4622a44be808500961d9c366812786fa049a077c06d04e6114c0778a5d21c62d8c697882719fe0cd40db8a051416280c2208043195a3b9462382fb03061eec030852a81df01b422980ef00da09cc0b8816f228200fc0a78a051416280c5978cad1dca311c3ed83dd1aae0bec1748182814306340508193814a4fa4057418d81420454229817b80da05ec58c8a5d21c62d8c582929d1a5e209c67f833502d206dc5058a030882010c5e58c470ebe008423780610ba905ee0bd913f163a2bec697882719fe096435386a5141611040eb8bcb031905ee0bd818f96120cd441382550086280c0b48c47173248fc2b985ce82f7209c3ed8cff140a282c5018a0d1a5e32b47728bcb188e270435386a51aae0bec174818f007e0c9c03182f502f5063e35286a70fb61b24788808503ae09640c6c97d0ecd05ee4c0876682e706f402840a180a209cc08a845300da05c405080d9025202e405680af19fe209c19a8443088234bc5058a030f121a947728bcb188e0ed40f180851f8e0a2436286c922260e24387828e8143114c08a8171075201b402882730142292489f8b19163a34bc413817319fe28145058a0318be32b47728c4705d202142bd86c504ee213465881bd0952132c0c385b716290286229811502e20354036839704e605ec52e90e316c633fc41383350882108c5028a0b1406010c6568ee5188e0bec0c1852101420ae20c1c1350da610dc404417b80da114c08a817101df03bc0b9c0510bd206f4144417180da05cc0b880e302ef33fc0574173963a428c588417180da05c48718575165505c66e8806d02de053c01f8829165e28145058a03141a1f6c67f8cad1dca311c4e0804305d20bec1a1416f80da01442f481bd05923e142ba416d995a447c853803882cb193c5a44163926e34341b082e682bf1074435415d8f42066a0acccad13c221343cb86490acd054627e8a2712820cdc21d82f30ae9053e27e8c7081df20a401f8a05140632b46238d5705f6451c077401780a20f9c0a586c1018a02ec0688155002e166c1aa8a27052a03c2077c0ef0259052e02880c5002e02ec0ad80f101a20f9c1038295170e1ed45148a271c4625242e68da281df2e64077886b10da1a941cc40018002082a0a3c00122f904e600082d6826f0004122413380020732036c00100d904a6000866c824b00046fb40078002001a08dc0011eb104660008368822f00045254111800207c2087c0011eed042e00083e0820f000491640ff80020e9207ec0011fa903e60008f2281eb00049fc40f1800206b2076c00127e503ae00094ba81d3000451c40e38002523a070c0012901037e000944881b700040cb40d9800229b206bc00102e10356000811081a3000406d40bf80022d0a05cc001164102ce0008af6816300045a840af80022dd2056c00116cd02ae0008b7c814f00045b740a580022c3204dc001166502660d4857880a300040288b6f003a025e5b5800316e1023e0008b6f1f5a)) (q (ReplayFast.packedGroup 6 0x5e00b814707b6007400083db08a6404c4138eed140a280c50790b90c9234ac6568c47114a4dcc61192bb08b611749558535026a076424381c8802f008400b8031104e280c623803916e240745b04039904e28146958c231406311c6568025258e2da2012c06f16c61a8403d401780022cfc59e8b45002e29449b9833d0c9200941f28ec880630004018802d88d646d2014d2590b9d00964138a05195a42f45018ba1188e282c5e58ebd007100865978a4d166a2cac5968705104e28145058a031a5632b45e58c4700e21bbc5cc8079112500764138ec9140a282c501864f0cb62f2c6238b6314ba2da40348b60802f2cfc5288b3d164a2d1459d8ae9228228145058a03195a2f2c62390bd02d9001e1a98001800e0f9c0038001027e03140aa80d1003a1d540e18017066a12942a78723126e394401e896512c632b46238b911b720bec8f68ce51d7a1eec0c488be800f001c591800119f9001e00380ab000e000405f8431003a01444138a03188e15aa003c00700a2007442a8144800f0074410800700a21c5c3bd90f909b61f443b9824f066a37c2003c001104e28146568a5100422cdc5018ba1188e282c77283350086014400e8b4525821eb410a800680430144182801d8002007406880c5027e02f41f387db11a1007600080510e4600740558b2316ee29c45a2882707d60cd45028a0b1406283c2f58ec91ebe010c6568ee517962e8445282fb172218543dd8029027604d47e3890303c608bc12c834f23dd0076010801d004a36245328d05116500960008025004100a62518461030a04d2012c003167d0086000811902ed00760008b1d09d233fa000c017000208dc00e4001800202f401280010042031c05e801d018a034401680c30f4a1c3406e827307ce1f6c360815501a2114c0148433066a0564023803f150225044ea89eb144e0fc40bf886b0baa53e42af869f0da63b8c495866704ba107c6e540298b1e037413983e70fb61b040aa80d108a60cd402380290d521aac01f81b103ae078c47c88ad019607840258a1b142a23842768103024100fe12f84411bdd00b6000802101e2016400e402981a219542c7804707ce1f6c0aa886b0222057c5148a2707e21eec49b88f102760cc489d802c8043000405e8021004b058400e83e70fb61b0406280d1066a096412a8def08861e9405b81cb1dfe115c2ea4021800206f4078401d800200940b0815b01a20084063865f003a052c1f380c502aa0cd412a80470faa215406181e701ba00a41f887a50c6a3a4c50d86a70d4a26740b1900b043e1d1a014c0dd0cbe2144aae8a1b102226746d04025803a052c00083e70faa03441f388210efa1c5c0ad90f904ca307413387a50fee4f8462a8095042e238c7f2946504d1008600e830502950076000801d033205841f380bd0fb603540ad80c501a200840618025018e197c06e833504b2047caae8def07a6108c240847f1f261baa012c021000200740cc816107ce02f43ed80d50296031408f833504b237bc2118001018a03441ce84c7019e45ec8c786492aba0f4c1e682fd08fd0086000801d017a05841f387db02961c8c0ad80c502aa034419a825904aa37bc2218021018e011c12c87db004a28a45138e49195a41846eb82fb0f1e1c3c1ca8028804b1f6c64d802503ae032c4be8a1b1c921d9a010c001018a0cd40aa80d1073a457c06786492aba0fcc1f882ff114500761398001003a031c01080c303ce000406880c502b6197c06e83352aba0fc402383e7017a1f6c0a5872302aa00fc3dd878f1d2634cc50d86a70d4a11044ce8e4902c607046d0900b0256260424a84b70ec100fe09a813b004a25cc514899d09d616dc2c884b48053197c3ed80290f76160c7be40298fb604b409a813b004a25cc5148e4909d63f1c20f4021800203440aa80c507ce056c0a580bd003a031c19a8020804b2e640124021808e197c13987db08a600844f58a2705d24b040c187bd07e2301c1608a468043011c32f87db0e4632b417d80cb0f1e04b409d8973004200945148e491f8e107c4a884eb0e1e0e52012d2c11936078a010c04d0f120e5c139845301022e6422186d3145228ac6f78e511dca093c1c18809053a04042bd823501ca09da00ec1bd02950006000801d046e0094000803f027204dc5018ba1188e281469a80b3104201b400e871701720cd4182877b21f2136c01080b107f21f443b6877301be36dc1a6886d042613d2012c001003a00fc0128829060a079a012ca03188e00fc000801d0e2e00a441080d500da1dec87c84db0fa21dcc436886b061a108c34e811f05de009447181bb022500fe0008855003900a6000806d003a00a458c810d056620a45028a0318be32b46238ba1247e4b0458c8b9915ca0acc524830500422c54408833f068218d427f87bd0e8d00a6000801d00da00a44148305049100a6000801d1406311c5d0833500431c5c60e90f9049e1f441c2886b020214da00ccf7300c222fa003c2fb01961e3c21281828003000400380a5015e02e404180b3104e280c6238a0b1796036409480ab1a5e21b40db8ba1188e0cd412c801900420dac08184ec800f09cc00080af0172020c4138a031742311c5058bcb1dca281469a8051000e1b0422981290156073c7e381bd10da02e40598d2f036e014439180d90162046c2f6953b0052) (ReplayFast.packedGroup 6 0x35c21980090bfa01d432486690086028c37d86f703d614e42b2808700ee005415683c927220c044138a051416280c5e58c47002e00cc9ca804b161d005e02c80652001003e00b8855008e003c018805d0335003e00b800900ea14ec02e819b008e4ed43248029001e209c5028a0313c2311c1c94047808e209a07ac0751035015e7679552802f015c00b8827141606fc5e594932889015e0708056802f005c02bc02701f203d432f85e907b1009e02e8056800f001c01340018406000201dc03b000103ce185800081df05d400040eb800e0f1a074c4fb0001039e205800081cb0794000405380a60002071c7b70001038616a800081bf054c00040dd82d60002069c81d0001033e8548000819716b4000408d811a0002062c0e70001030e1b380008183030400040b99386000205bd185000102d600383728143500c000409f9f3a000204ec0070bc1026e1498000812b08c40004091936e0002045d4530001022600384ca810f48540004085a5620002041cfa5000102065cb800080fb001c116407b86ea000203cc371000101d61a3800080df0ff4000406984860002032c23d00010186120800080bf08cc000405b8716000202cc3910001015e00080f31bb623da02ac0010bfa03cc9b686ed099250ba028c1df03560694859404d800e2814656873d023a0b2c2c7865518be08145018c47129a343400483a9167e013429483dd224e017c35581e312aa0fd2026c007059600241d48b37167e17842c783dd224e14a40c3817d0d5616d4318809f03c5012e5b88cad1a561e947c88cdf0e0e048c277802f06fd011e5028cad000203cc75888f6808710cc242402598be32b4012404181160002011c0410001002601180ab0136002402187170ef6038c19e882109b620dc87c40438086008c4138a03188e2814055809b008e02c42c789e1014e041c2d48eef07622542023c009004601164138a03188e0a540554043804600fe4138a03188e28144f08d2b00ca02aa01ec4d9003100e60008821073617f41064037988a2fb2018c65502c9008e000800900461dec38b882109b643e471a80950aee3f94840853a804700c4011803703f624fc03682ed142900de0008009104217cc0a0803705ee39d41cf40238f4a00c4004800500da00dc0118045022a3adc1db403780aa002201ac349000100c60008009005200c40608829140a28346568d2300ae00d46948b53087e2c9a01ac0310052008e000800901820014011403180121e9401480010be60d146ed84be804720a45028cad00123a24092807d01d5008609a9116802f0004079879e8013002400b80af0156038467f4017801200844138a05195a03a2004c08500422cd40048b77104e28144f08cad0f4a2f84426884f27a23c2438683af0c42492a004c021166a2ddc4138a05195a00240188b53002e29c41f1878f027604d43a1833d14062e845058bcb18be1c8c000897314e2008c57c85ed029e107c925870f096a07e413f4031850a01b2010d197004100a60118000803b01d400084c71ec600741ce402180062cba00ec40b0c92057200bc66921ed002604280092026005c5b58cff16e1005e0428009002e2cd45a283db0671005e04280092026005c0a3801d14ca2cfc01e8b4c803b02140a38827140a282c5018d2b195a2f2c6238ba1184642f401a816d0041002600b801d0d8200245b58b71165a29845a58029140a280c6238ba1006a0082014c001105217b40118af0804310ec19e8c47174200a45544009803a1b0400b8031003a1b0400b802114ca2cbc5a6803f105228145018c5f195a00dc85e8039001100fe0008b4d0bda008c5794037965e10ec19e8c47174201ec014d25919ca00fa010c01d104e28146d680290d82209c5028d2b184636b40104029800e34ac3828cad00e2308c2298017164e1e940cd884f0cd21782012c007023a09ac51e401d8002005c01b88291406311c00e8b6b16e21f943a2401d905228146568017269220a450689c114062e846238a05195a005c00e8b2f16c62d3485e865f223e2e6404384ab067a00a200ec82914062e846238a0b179628146568d2b002e1c1413e90c300e21bbc00e802502da35dc19e803f9d7a1752018cb7716a629c4018403d87b6209c7768a051406283c85c8667195a311c45290bd220a3b64663876f08b5008603787a5004100e62f6858f0caa28f40c880d3013900c659a87a50e0a209c5028d2b28be066c32a8021904e28146958705195a01c4501819b109e31941f28143095e04b466f8088803b209c5028cad01d6450a00bc017003a02bc05580a70e0a026c06c86c1104e28145058a031796311c5d0843d0dde0cf4554907f1d7a254412e8108803b005c2f8801d16ee00845b8401d904e28146958c23002e17c4018843f003900d6893833d20fe0ac46b780b480632cbc5968021904e281465680211d6216fa010c827140a34ac25487a518c9007600b81470be210142df84a9104e28145018d2b188e3e442f884050b7e12a4a444017810a005c4138a051a56308c5018ba114162f2c6568f8f003a2ddc5b48b71161e2a84382833d010e447c5048dd7177a04d42b085ca803b209c5028d2b1846280c5d08c4714162f2c00e8b6b006a2c1a00eccad217a00745b1807b010e447c853833d24b21a9445f401d995a42f40b680351609))) (q (q (ReplayFast.packedGroup 6 0x1c00180bd07ce1f6c0ad88130006056c05e83e70036001c00187db0f4a1c3400a81b900de005a00ec1bd02c1006e001800701e2131c05e81bd005a463c1ce816101ce192412c87a11e5e0712008c0030021000641080f501ca309c38e80008033140406340178006001c03a80c70cbe18d46998a1d084627949a2401580060024003870d018e197c31a8d33143a28544f28c470f32326c15483b106ae11446e540139452289c32d862111e232b4277834114d60602004c00302a9001e0688003800e004c00180ab015e002408c8cfe8013000c00380090106064a001c0070006004e004800f80ea14ea001c003104e282c5e58ee5140a27846568009075229c45bb87a517c2066c4278baf27a23c2495f818b23ea149c00d4003904e280c6238a05195a317c003800907523bbc211800308a6020c00780170032005432a858f023a1cf400982050f62022200cc0070012209c5018c471dde000c0418a0b1796108c0078f01288a007400c4003800620ca007c009001e01bc04180d301020bf40b38021050a523401a809501f601cc03b84590085008606a93a4803317c4343401794162f2c00781788027163c2f681da800f001c055800f0166004c05885ed014e00241d480ff104a28145018d2b13c2311c07685a914e6268477782f1057607f44464013800e004c4138a03188e02ac08c8eee8027004c00380448027001c00c8009015604a400986c10266005c00fc07501be02e434180e28033001c01f4017800e0294057941b014d004e003800f02723efc0564007801e005c00380c1104a281465689b307a6004c00480ef0012003c00b8007018220945018c47140a2784229801916a603cc5a54019801e005c00380c1104a28145058ee5195a3a244d9818b1a5600dc00483a90cce027416182c71e0e31b4760401384e6003c00b8007018220945028cad00323a24009810f0caa3c3c5a94013801e005c00380c1104a28146568e89136634ac4f08012803309cc0078017000e03044128a051a562784656800908a60a2400c89b31d12004e002801e800f004c01087a50b36005c007882703362814324864f1a5600dc3e4806d160a001c5b0401384e600843d2801700120094413819b28fe281450186490cb6193c32c8d2b188e004c07584a90b7e009c2f88b68804f209c5018c47052a005a012c82100ea01bc02d80df0172032c0618079011a12f426f84a705060a1c28a853d05321fdc071847d012617c40294021802e0024007882101ca03d4613802d0e3a021c000401f83161e945f68125276a3c1c38382c71fd204b405a8983001607f428c4017802e00241d487a52076025ca3f819b104e062c5028a0b140634ac65689e11dca311c61180710e5a3fa404e812d130600843ea89a1003e51545f54021961e52145bb4017802e09cc01087a52076005404b8025104e51fc0cd8aad07de0fb45028a030cce02d46958cad03fe337c71d4025822e2d1200cc825140a32b432a8019109900862298009002e0a2481d87a500120ea4413819b140a19a43338d2b195a2784611884f013a01c415e8b6b16e24f4c9e840198b1e195400483a9104a32c46bc8a05059600ac2998024802f1e9481d8017104e280c62380970032179c2f8939500cd005e81d87a5001201d406f80b90196087400b802c8033066c4138649140a02a42df40178336209c3248a0501c634ac65685f10e5e023a007c00f0032005c42a80da8033038400bc00f005202fc4138a0b1406283c6868ee5188e229400b80a500ba03f475c85570052003c05f8321022a006405f80ab023247b43ff80c8803302fc055811923da33c422f88470d9a175200bc05d002e09cc014800f104e283c4528a0b17963b945018a05014e02fc06c800900ea0104058858f0032043405740199a561c147678bfd18ca38ec01784af067e0b441478905085a01ac03e4017801e00fa00acb4d00062d4a007c009001e005c00a803900420154014819b104e19540878a05140632b4623884f07da006200ac009001e005c01080550052009c0cd88270c922814656884f07a6005432a81be802b17f403a8433002a010c23a80d70df614fc0b380cf00ee04f4034807a8043005c42a8020803300a459b8a5500322d4a010c0090052003c00b87a1002a045402a802700623b244138a0b199200842c78a0518be081450788a5129a0b2c36087bb00660fbc09d814d115a23e402480512a7a00f45bb8e31161d00f64138a03188e00f2019c029009a2d12010c2cb166e29545808b4d07de1eec0108e30806300a400786c1022a195432c865b021e212c52a8b01104e1ef41908a0f029a229447c8098804f038400b40158bfa01d421980d7002a10340398087019e01a4236808b089e04bc06e82af0bba1d4424d80c4802b10cc2fe8075008611d405186fb0dee059c29c8565010e033c03b8015027a01a415680a105c5005e00786c10052009c00b805d0062066c4138655021e28145058a55160232b47728eb9049a389a018c10d002e009c00786c1005201740cd88270caa043c0188a05141629545a58b4d195a3b945e58056806300a432a86590cb6043c52a8b4b0766234c5a68a051416280c5568d2b195a3b945e58ba100e23b3c09a80b5085a077200cc4d907de4b0400c4017801e10cc5c7805d0336003c01380f90052) (ReplayFast.packedGroup 4 0xc0088007040e02ec00083e70faa437c21d86df1a6618848734001801a000400780070022000c00683e70faa06e421d8d330016031c32f800502b5002e00683050003000c003800900220f9c3ea80bb040e00540dc8075000204fc0e184991a66439c5148a270a4e252465689e114d626cc5f783d307de0a8c0a48063089e24844bb82e50556002c27781fd0e66168425940018006001c00880150372081c05d83e708a60004063801702c2013c01d82270032287450a89e5188e03ca00cc003000e002405d8dbd136619a404e40178022000c00a81b900de0f9c3ea82070002005c0ad800d00b601bc03a80230196019402f84e300e603eca46871d04f6135404d80e9050d00060068003002a06e403780910001005600380090022000c10380bb07ce1f5486f843b144e1b7c69990e7195a125c29389b3217a0f94031898b0a261544752400d800e000c05e87d30e1a1e9400a80c7001a0f9c0e18d33078a192432f86550a0a010c0ad40158006005400e800700061e9400681d5027d005600180f0801b000c00380bd07ce1f6c078800d0e1a00540668160802b000c00387a5010606f403f8018801b000c00a80bd01e20a142fc8433013e004400d806101c21e2402d8085016e003200dc003000e1c341f387db02c23cac0ac89d4802b)) (q (ReplayFast.packedGroup 2 0x16006830500060044003800900020f9c3ea80bb040e001409f81c3093234cc00990e6800b000c0038011000a06e405d83e70faa000462a815b0c0a007c0b0800b1436287450a89491dca279462381231e0e08840ab400b800e00340018011000a06e41f387d5000231540ad8091017636f432487c8800b) (q (ReplayFast.packedGroup 1 0x4400383e70faa000462a815b046e000c008800700120f9c00087d5000a031c0af86a90caa34cc22086ab03ae1cf450e89e50176081c1d081f30a01) (ReplayFast.packedGroup 0 0xd0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474026 : (runProg 6 (evenMask 217) (s2474026,get4 s2474026 0) p2474026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h52 h53 h56 h58 h59 h61 h64 h91 h100 h105 h107 h120 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474026 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u7 Z295 7),(R (R Z3312 u120 120) u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z3946,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1636,Z2365⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1850 100),Z2487⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u56 Z2019 56),Z2682⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u107 Z3039 107) 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3879,Z849,Z849⟩,Z1533,Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3968,Z1003,Z1003⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨(R Z548 u28 28),Z3524,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u56 Z1181 56),Z4061,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1905,(R Z2537 u117 117)⟩,⟨⟨(R u70 Z679 70),Z3713,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1423 u91 91),Z2122,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3101 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3903,Z886,Z886⟩,(R u27 Z1552 27),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3990,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2435⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4099,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1944 70),Z2577⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R Z2165 u105 105),Z2771⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3206 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3925,Z921,Z921⟩,(R (R Z1613 u28 28) u64 64),Z2342⟩,⟨⟨Z442,Z3434,Z442,Z442⟩,⟨(R u70 Z1103 70),(R Z4014 u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1789 107),Z2463⟩,⟨⟨(R Z604 u5 5),Z3613,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4140,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨Z763,Z3803,Z763,Z763⟩,Z1488,(R u107 (R Z2220 u105 105) 107),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3861,Z814,Z814⟩,Z1514,Z2262⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3952,Z982,Z982⟩,Z1640,Z2369⟩,⟨⟨(R Z496 u43 43),Z3498,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1854,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1348 27) u59 59),(R u100 Z2042 100),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1537,Z2294⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u53 Z1022 53),Z3976,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1693,Z2396⟩,⟨⟨(R Z553 u28 28),Z3539,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨(R u7 Z694 7),Z3737,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2130,(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3158,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z895,Z3907,Z895,Z895⟩,Z1563,Z2329⟩,⟨⟨(R u65 Z408 65),Z3408,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),Z3998,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2440⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨(R u121 Z1251 121),Z4115,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),Z2586⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R Z2169 u122 122),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3933,Z937,Z937⟩,Z1620,Z2348⟩,⟨⟨Z451,Z3443,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4019,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1831 100),Z2467⟩,⟨⟨Z618,Z3617,Z618,Z618⟩,⟨Z1306,(R Z4146 u127 127),Z1306,Z1306⟩,(R u71 Z1993 71),Z2636⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,Z1493,Z2235,(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1519,(R u100 Z2266 100)⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z991,Z3958,Z991,Z991⟩,(R u1 Z1650 1),Z2376⟩,⟨⟨(R u107 Z513 107),Z3508,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,(R u53 Z1869 53),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u57 Z2072 57),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3085,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3895,Z872,Z872⟩,(R u27 Z1541 27),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1710,(R u107 Z2409 107)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,⟨(R Z1215 u120 120),Z4087,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u6 Z1923 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3749,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R Z2140 u58 58),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z900 27),Z3913,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1586 u91 91) u127 127),Z2333⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1773 100),Z2448⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨(R Z1263 u91 91),Z4121,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1962 7),(R Z2592 u122 122)⟩,⟨⟨Z743,Z3783,Z743,Z743⟩,(R Z1480 u125 125),(R u107 Z2206 107),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3235 u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z950 u91 91),(R Z3937 u127 127),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1625,Z2356⟩,⟨⟨Z460,Z3456,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4025,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1839 100),Z2473⟩,⟨⟨(R Z627 u69 69),Z3633,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),(R Z4152 u127 127),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),Z2643⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,Z1499,(R u107 Z2250 107),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2943 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3875,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z3964,Z999,Z999⟩,(R u1 Z1659 1),Z2380⟩,⟨⟨Z529,Z3515,Z529,Z529⟩,⟨(R u56 Z1170 56),Z4055,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z673 70),Z3707,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,(R Z2086 u43 43),(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3097,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3899,Z878,Z878⟩,(R u27 Z1546 27),Z2311⟩,⟨⟨(R u1 Z383 1),Z3380,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3984,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1721 100),(R u107 Z2415 107)⟩,⟨⟨Z563,Z3568,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4093,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),Z2570⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),Z2154,(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3199,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z907 27),Z3921,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1601,Z2337⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4010,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1778 100),(R Z2459 u64 64)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨Z1277,Z4134,Z1277,Z1277⟩,(R u7 Z1971 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,Z1484,(R u107 Z2216 107),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3303,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z972 u28 28),Z3942,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1629,Z2360⟩,⟨⟨Z469,Z3472,Z469,Z469⟩,⟨(R u7 Z1130 7),(R Z4031 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1846 100),Z2483⟩,⟨⟨(R u6 Z635 6),Z3642,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1333 27),Z4165,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2005,Z2675⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,Z1506,(R u107 (R u100 Z2254 100) 107),(R u56 Z2862 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,(R u107 Z2259 107)⟩,⟨⟨(R u7 Z297 7),(R Z3313 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z3947,Z978,Z978⟩,Z1637,Z2366⟩,⟨⟨(R u27 Z477 27),Z3491,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4039,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1851 100),Z2488⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u56 Z2025 56),(R u100 Z2683 100)⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z854,Z3880,Z854,Z854⟩,Z1534,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3973,Z1004,Z1004⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨(R Z550 u28 28),Z3525,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1184,(R Z4062 u127 127),Z1184,Z1184⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨Z682,Z3715,Z682,Z682⟩,(R Z1424 u91 91),Z2124,(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3102 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3904,Z889,Z889⟩,(R u27 Z1553 27),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3993,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),Z2436⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,⟨(R u57 Z1234 57),Z4100,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),Z2579⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R (R Z2166 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3926,Z925,Z925⟩,Z1614,Z2343⟩,⟨⟨Z443,Z3437,Z443,Z443⟩,⟨Z1105,Z4015,Z1105,Z1105⟩,(R u100 Z1826 100),Z2464⟩,⟨⟨(R Z606 u5 5),Z3614,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1294 u58 58),Z4141,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2623⟩,⟨⟨Z771,Z3805,Z771,Z771⟩,Z1490,(R u107 Z2221 107),(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u100 Z2263 100)⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z985,Z3953,Z985,Z985⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1860 53),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1412,(R u100 Z2048 100),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1538,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),(R Z3977 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2398⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,⟨Z1200,Z4082,Z1200,Z1200⟩,(R u6 Z1918 6),Z2560⟩,⟨⟨(R u7 Z695 7),Z3739,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,Z2132,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3178,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z896,Z3908,Z896,Z896⟩,(R (R Z1582 u91 91) u127 127),Z2330⟩,⟨⟨(R u65 Z411 65),Z3410,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z3999,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2442⟩,⟨⟨Z577,Z3589,Z577,Z577⟩,⟨(R u121 Z1252 121),Z4116,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u107 Z2201 107),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u91 91),Z3934,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1621,Z2351⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4021,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1833 100),Z2469⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,⟨Z1307,Z4147,Z1307,Z1307⟩,(R u71 Z1994 71),Z2640⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,Z1494,Z2236,(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R u100 Z2267 100)⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3961,Z993,Z993⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨(R Z521 u91 91),Z3509,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4050,Z1163,Z1163⟩,(R Z1874 u5 5),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u57 Z2074 57),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3087,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3896,Z873,Z873⟩,Z1543,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3981,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1715 u36 36),Z2410⟩,⟨⟨Z559,Z3563,Z559,Z559⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,(R Z2141 u58 58),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3183 u58 58) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3914,Z902,Z902⟩,Z1587,Z2334⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4003,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 (R u100 Z1774 100) 107),Z2450⟩,⟨⟨Z583,Z3598,Z583,Z583⟩,⟨Z1269,(R Z4122 u127 127),Z1269,Z1269⟩,(R u7 Z1965 7),(R Z2593 u122 122)⟩,⟨⟨Z746,Z3784,Z746,Z746⟩,Z1481,(R u107 Z2213 107),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,(R Z3938 u127 127),Z951,Z951⟩,Z1626,Z2357⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4026,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),Z2475⟩,⟨⟨(R Z628 u69 69),Z3635,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4155,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),Z2644⟩,⟨⟨Z787,Z3832,Z787,Z787⟩,Z1500,(R u107 (R u100 Z2251 100) 107),(R (R (R Z2853 u117 117) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3876,Z840,Z840⟩,Z1526,Z2277⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1000,Z3965,Z1000,Z1000⟩,(R u65 Z1670 65),Z2381⟩,⟨⟨Z531,Z3517,Z531,Z531⟩,⟨(R u56 Z1172 56),Z4056,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,Z2117,(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3900,Z880,Z880⟩,(R u27 Z1547 27),Z2317⟩,⟨⟨(R u1 Z385 1),Z3382,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z3987,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),(R u107 Z2419 107)⟩,⟨⟨Z564,Z3569,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4094,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),Z2571⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),Z2156,(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3200,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z911,Z3922,Z911,Z911⟩,(R (R Z1609 u28 28) u64 64),Z2339⟩,⟨⟨Z434,Z3427,Z434,Z434⟩,⟨(R u70 Z1099 70),Z4011,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2460 u64 64)⟩,⟨⟨Z599,Z3603,Z599,Z599⟩,⟨Z1286,Z4137,Z1286,Z1286⟩,(R u7 Z1973 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,Z1485,(R u107 (R Z2217 u105 105) 107),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3306,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z3943,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1633,Z2361⟩,⟨⟨Z471,Z3477,Z471,Z471⟩,⟨Z1132,Z4032,Z1132,Z1132⟩,(R u100 Z1847 100),Z2484⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1334 27),(R Z4166 u127 127),(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2011,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1507,(R u107 Z2255 107),(R u56 Z2863 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 (R Z2882 u52 52) 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R u100 Z2260 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3314 u120 120) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3948,Z980,Z980⟩,Z1638,Z2367⟩,⟨⟨(R u27 Z480 27),Z3495,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4040,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2033 u36 36),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3881,Z856,Z856⟩,(R u27 Z1535 27),Z2287⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u53 Z1013 53),Z3974,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1685 65),Z2390⟩,⟨⟨(R Z551 u28 28),Z3534,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨Z1190,Z4077,Z1190,Z1190⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨(R u7 Z688 7),Z3733,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1425 u91 91),Z2126,(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3905,Z892,Z892⟩,Z1558,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z3994,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),Z2437⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨(R u57 Z1235 57),(R Z4101 u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),Z2580⟩,⟨⟨(R u71 Z727 71),Z3764,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R Z2167 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3209 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3927,Z928,Z928⟩,Z1617,Z2345⟩,⟨⟨Z448,Z3439,Z448,Z448⟩,⟨Z1110,Z4016,Z1110,Z1110⟩,(R u100 Z1828 100),Z2465⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨(R (R Z1295 u28 28) u58 58),Z4144,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1988 71),Z2625⟩,⟨⟨Z772,Z3806,Z772,Z772⟩,Z1491,(R u107 (R Z2222 u105 105) 107),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u100 Z2264 100)⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3954,Z988,Z988⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u107 Z504 107),Z3501,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1864 53),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z656,Z3672,Z656,Z656⟩,Z1413,(R Z2061 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3885,Z866,Z866⟩,(R u27 Z1539 27),(R Z2299 u61 61)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨Z1032,(R Z3978 u127 127),Z1032,Z1032⟩,Z1699,(R Z2404 u43 43)⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨(R Z1212 u120 120),Z4083,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1920 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3742,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,Z2135,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z897,Z3911,Z897,Z897⟩,(R (R Z1583 u91 91) u127 127),Z2331⟩,⟨⟨(R Z417 u105 105),Z3412,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1079,Z4000,Z1079,Z1079⟩,Z1746,Z2444⟩,⟨⟨Z578,Z3591,Z578,Z578⟩,⟨(R u121 Z1260 121),Z4117,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1952,(R Z2589 u122 122)⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,(R Z1478 u125 125),(R u107 Z2202 107),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z948 u91 91),Z3935,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1622,Z2353⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4023,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1835 100),Z2470⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u71 Z1997 71),Z2641⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,Z1496,Z2239,(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2936 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,Z2268⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z3962,Z995,Z995⟩,(R u1 Z1655 1),Z2378⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,⟨Z1164,Z4052,Z1164,Z1164⟩,Z1879,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z668 70),Z3697,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u57 Z2081 57),(R u53 Z2713 53)⟩⟩,⟨⟨⟨Z88,Z3095,Z88,Z88⟩,⟨Z875,Z3897,Z875,Z875⟩,Z1544,Z2304⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3982,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R Z1716 u36 36),Z2412⟩,⟨⟨Z560,Z3564,Z560,Z560⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4089 u127 127),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1925 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3752,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R Z2142 u58 58),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3184 u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z903 27),Z3917,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1589,Z2335⟩,⟨⟨Z428,Z3422,Z428,Z428⟩,⟨(R u70 Z1093 70),Z4004,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1775 100),(R Z2456 u64 64)⟩,⟨⟨Z584,Z3599,Z584,Z584⟩,⟨Z1274,Z4132,Z1274,Z1274⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨Z749,Z3786,Z749,Z749⟩,Z1482,(R u107 Z2214 107),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3237 u59 59) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3940,Z952,Z952⟩,Z1627,Z2358⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4029,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1842 100),Z2476⟩,⟨⟨(R Z631 u69 69),Z3639,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2645⟩,⟨⟨Z789,Z3833,Z789,Z789⟩,Z1502,(R u107 Z2252 107),(R (R (R Z2854 u117 117) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3027 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3877,Z845,Z845⟩,Z1528,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3966,Z1001,Z1001⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z534,Z3519,Z534,Z534⟩,⟨(R u56 Z1176 56),Z4057,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R (R Z1901 u69 69) u117 117),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2119,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3099 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3901,Z882,Z882⟩,Z1549,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z3988,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,(R u107 Z2421 107)⟩,⟨⟨Z565,Z3570,Z565,Z565⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4095,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1940 70),Z2573⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),Z2161,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3204,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z913 27),Z3923,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1610 u28 28) u64 64),Z2340⟩,⟨⟨Z437,Z3432,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R Z2461 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3608,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4138,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1974 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z760,Z3792,Z760,Z760⟩,Z1486,(R u107 (R Z2218 u105 105) 107),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3309,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z3944,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1634,Z2362⟩,⟨⟨Z472,Z3483,Z472,Z472⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1848 100),Z2485⟩,⟨⟨(R u6 Z641 6),Z3645,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1339 27),(R Z4167 u127 127),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2013,Z2677⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,(R u107 Z2256 107),(R u56 Z2869 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u56 Z2883 56) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1513,Z2261⟩,⟨⟨(R u71 Z301 71),(R (R Z3315 u120 120) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z3951,Z981,Z981⟩,Z1639,Z2368⟩,⟨⟨(R u27 Z486 27),Z3496,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1853,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u100 Z2038 100),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3882,Z858,Z858⟩,Z1536,Z2289⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u53 Z1019 53),Z3975,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R Z1687 u105 105),Z2392⟩,⟨⟨(R Z552 u28 28),Z3536,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨Z1191,Z4079,Z1191,Z1191⟩,(R u6 Z1914 6),Z2548⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),Z2128,(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨⟨Z141,(R Z3104 u122 122),Z141,Z141⟩,⟨Z894,Z3906,Z894,Z894⟩,Z1562,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3401,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3997,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),Z2439⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,⟨(R u121 Z1249 121),Z4114,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2583⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R (R Z2168 u105 105) u122 122),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3210 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3928,Z931,Z931⟩,Z1619,Z2346⟩,⟨⟨Z450,Z3441,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4018,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1829 100),Z2466⟩,⟨⟨Z616,Z3616,Z616,Z616⟩,⟨Z1296,Z4145,Z1296,Z1296⟩,(R u71 Z1991 71),Z2629⟩,⟨⟨Z775,Z3823,Z775,Z775⟩,Z1492,Z2223,(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,Z2265⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3957,Z990,Z990⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨(R u107 Z507 107),Z3505,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),(R Z4047 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1866 53),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,(R u57 Z2070 57),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3083,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3886,Z868,Z868⟩,(R u27 Z1540 27),(R Z2300 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1701,(R Z2408 u43 43)⟩,⟨⟨Z556,Z3547,Z556,Z556⟩,⟨(R Z1213 u120 120),Z4084,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1921 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z700 7),Z3746,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,(R Z2138 u58 58),(R u53 Z2760 53)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3180 u58 58) u61 61) u64 64),Z188,Z188⟩,⟨Z898,Z3912,Z898,Z898⟩,(R (R Z1585 u91 91) u127 127),Z2332⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1768 u36 36) u43 43),Z2446⟩,⟨⟨Z579,Z3593,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,(R Z2591 u122 122)⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,(R Z1479 u125 125),(R u107 Z2204 107),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z949 u91 91),Z3936,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1623,Z2354⟩,⟨⟨Z459,Z3454,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4024,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1837 100),Z2471⟩,⟨⟨Z625,Z3632,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4151,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),Z2642⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1497,Z2242,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2938 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z313 71),Z3326,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3963,Z998,Z998⟩,(R u1 Z1658 1),Z2379⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,Z1880,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3701,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,(R u57 Z2083 57),(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3096,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3898,Z876,Z876⟩,(R u27 Z1545 27),Z2306⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3983,Z1057,Z1057⟩,(R u100 Z1720 100),(R u107 Z2413 107)⟩,⟨⟨Z561,Z3566,Z561,Z561⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,Z2568⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R Z2143 u58 58),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3198,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3918,Z905,Z905⟩,Z1595,Z2336⟩,⟨⟨Z431,Z3424,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4009,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 (R u100 Z1777 100) 107),(R Z2458 u64 64)⟩,⟨⟨Z590,Z3601,Z590,Z590⟩,⟨Z1275,Z4133,Z1275,Z1275⟩,(R u7 Z1968 7),Z2607⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,Z1483,(R u107 Z2215 107),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3302,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z3941,Z963,Z963⟩,Z1628,Z2359⟩,⟨⟨Z468,Z3471,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1845 100),Z2482⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨(R Z1321 u122 122),(R Z4157 u127 127),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2646⟩,⟨⟨Z790,Z3835,Z790,Z790⟩,Z1505,(R u107 Z2253 107),(R (R (R Z2856 u117 117) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 (R u107 Z3028 107) 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3878,Z847,Z847⟩,Z1531,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3967,Z1002,Z1002⟩,(R u65 Z1676 65),Z2384⟩,⟨⟨Z538,Z3521,Z538,Z538⟩,⟨(R u56 Z1178 56),Z4060,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R (R Z1902 u69 69) u117 117),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z677 70),Z3712,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1422 u91 91),Z2121,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3100 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3902,Z884,Z884⟩,Z1550,(R Z2324 u105 105)⟩,⟨⟨Z391,Z3385,Z391,Z391⟩,⟨(R u6 Z1067 6),Z3989,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R Z2432 u127 127)⟩,⟨⟨Z566,Z3572,Z566,Z566⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4096,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1941 70),Z2574⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R (R Z2164 u105 105) u122 122),Z2770⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3205 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z916 27),Z3924,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1612 u28 28) u64 64),Z2341⟩,⟨⟨Z440,Z3433,Z440,Z440⟩,⟨(R u70 Z1102 70),(R Z4013 u127 127),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1786 107),Z2462⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4139 u127 127),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1976 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z761,Z3801,Z761,Z761⟩,Z1487,(R u107 (R Z2219 u105 105) 107),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3311 u120 120) u127 127),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z3945,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1635,Z2363⟩,⟨⟨Z473,Z3488,Z473,Z473⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1849 100),Z2486⟩,⟨⟨(R u6 Z642 6),Z3649,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1343 27) u28 28),(R u56 Z2014 56),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z800 1),Z3841,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1509,(R u107 (R u100 Z2257 100) 107),(R u56 Z2875 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474026 ok2474026)
