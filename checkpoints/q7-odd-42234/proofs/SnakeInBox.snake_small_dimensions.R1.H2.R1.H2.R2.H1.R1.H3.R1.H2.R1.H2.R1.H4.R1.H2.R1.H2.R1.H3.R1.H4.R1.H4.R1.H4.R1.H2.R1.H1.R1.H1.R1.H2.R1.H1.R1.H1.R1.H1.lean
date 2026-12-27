import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2429178 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7919566904) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 704519) (lf 1400875) (lf 1400875)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 15301640232) (lf 132504104607917) (lf 132504104607917)) (lf 15638077577) (lf 6913024067)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 15435874390) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 123705863938201) (lf 3391859) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 103367511432038939215151126) (lf 9372026984762366017710))) (node (node (node (lf 1122437) (lf 1711436586065559612) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 17046683655) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (lf 129206509478091) (lf 1603340847750348836)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 139653010145376) (lf 106115288703129) (lf 106115288703129)) (lf 15101206733) (lf 139104396091627)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 15101272277) (lf 132507191877809))) (node (node (node (lf 630829) (lf 115457101795695841518534718) (lf 630829) (lf 630829)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 1144036915530023070)) (node (node (lf 47832447000599) (lf 3277089) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 13208400242012120989734)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 121510733373595) (lf 974931))) (node (node (node (lf 1695889) (lf 141304359002353) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 15503777987) (lf 141302345490593)) (node (node (lf 84122774184073) (lf 3473717) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 128655746220096) (lf 135802102669479) (lf 135802102669479)) (lf 1695823) (lf 15638257893)) (node (node (lf 14966579355) (lf 3424615) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 121510330785941) (lf 140203907735787)) (node (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (lf 35738222010417) (lf 68725718605853) (lf 1040503)))) (node (node (node (node (lf 1335429) (lf 8389615723) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 15033171975) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 16912449576) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1044953874094915720) (lf 15369789635)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542185) (lf 17046683734) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 8264866511433774596240) (lf 3539315) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 1777753) (lf 9372022478413690945710))) (node (node (node (lf 73735) (lf 141304224522429) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 327697) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3211535) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3424597) (lf 2214830101) (lf 2214830101)) (node (lf 105565532881048) (lf 138553766936676) (lf 105565532881048) (lf 105565532881048)) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 15235113123) (lf 3473791) (lf 15235113123) (lf 15235113123)) (lf 69823216705591) (lf 1794139) (lf 141303419347121))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 53332690018385)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 846776247694688404) (lf 125356808634426) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 131407277777063)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 48933972369477) (lf 9298240007367613317292)) (node (node (lf 810742502000967812) (lf 14630821978) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866543) (lf 120410684874907) (lf 1007667))) (node (node (node (lf 1433759) (lf 141304358904001) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 14027382981) (lf 9445746397716005191888)) (node (node (lf 119309428007063) (lf 3424567) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968320663) (lf 14227783764) (lf 135801968320663) (lf 135801968320663)) (lf 7449747535) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 990910679573217476) (lf 132507192058063)) (node (node (lf 1035927981061849222) (lf 327687) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 11806208974138999439392) (lf 105180088500219139439820828) (lf 8523800679)))) (node (node (node (node (lf 1597575) (lf 8523833435) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 15435874311) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 9298167940976811278492)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 105565196386356) (lf 3959873587) (lf 3959873587)) (lf 50033081294923) (lf 15504007331)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825639449) (lf 128657491050586) (lf 3825639449) (lf 3825639449)) (lf 12396644407632502292496) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 6510288983) (lf 1657386792661942320))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 12214255633) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 117108525703317) (lf 3326223) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608782372) (lf 123157516910646) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115739) (lf 138553901154406) (lf 34638576115739) (lf 34638576115739)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 55528088969251) (lf 10201636888) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 104576584825608357357961290) (lf 9445818464107210014928))) (node (node (node (lf 1679533) (lf 140204310388927) (lf 1679533) (lf 1679533)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 12986944728738600517664)) (node (node (lf 711652314142883974) (lf 3424553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855654) (lf 138550948364346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832738507) (lf 135805726941351)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 48933972254741) (lf 69826572574823)) (node (node (lf 1368103) (lf 15435874309) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 990912328639266970) (lf 2023651))) (node (node (node (lf 139273) (lf 141304224555201) (lf 139273) (lf 139273)) (node (lf 8781505959783715651750) (lf 12080021544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638077639) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 3359035) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 126458065109076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187757) (lf 990909030104334484) (lf 140203773485287)) (node (node (lf 31339370061863) (lf 12214255623) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744829) (lf 123709890977949) (lf 7986798647)))) (node (node (node (node (lf 873787397950718084) (lf 8255135803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 16107044871) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 53332690034775)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 123157382692916) (lf 12550840499) (lf 12550840499)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (node (lf 94298575369917379513745432) (lf 126458870415456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 87650737709102135901454371) (lf 3441021) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808193998979228) (lf 53332287332377) (lf 132507192107185))) (node (node (node (lf 684626317392527492) (lf 69826438225983) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (lf 1679437) (lf 1892455)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559979) (lf 139653681234026) (lf 105016045559979) (lf 105016045559979)) (lf 6107586627) (lf 139104396091565)) (node (node (lf 55528894308389) (lf 12080685108) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 122610379350219) (lf 9445818464106941382832))) (node (node (node (lf 647185) (lf 1153061708850118846) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 48929945346069) (lf 3326257) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 119859653066816) (lf 105015777091751) (lf 105015777091751)) (lf 14832738501) (lf 9076843046387410583718)) (node (node (lf 12819112095) (lf 3506533) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 12544200348022960848916) (lf 61030076833839)) (node (node (lf 56628540137507) (lf 16107217008) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 68725987057755) (lf 1859763))) (node (node (node (lf 1187977) (lf 1157564759124213952) (lf 1187977) (lf 1187977)) (node (lf 91880723694654925561987088) (lf 14227767336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027366537) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (lf 14966989007) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 3457393) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 52232775721031) (lf 140203773485231)) (node (node (lf 10920688686960707141640) (lf 12885426183) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691323553) (lf 139103053766861) (lf 16577781943))))) (node (node (node (node (node (lf 548883) (lf 7919566904) (lf 548883) (lf 548883)) (node (lf 58826892337187) (lf 1106006) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 15435874344) (lf 864788446912544912) (lf 864788446912544912)) (lf 1044953874766020804) (lf 6913024035)) (node (node (lf 50031738724379) (lf 3440961) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543159) (lf 15704342614) (lf 4362543159) (lf 4362543159)) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 123708011454621) (lf 3424627) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 103367511405016791359471638) (lf 8855513644349823500462))) (node (node (node (lf 1220741) (lf 14020088513050138345532) (lf 1220741) (lf 1220741)) (node (lf 1053944579064430763) (lf 17046757502) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570617411) (lf 69825364451415)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (node (lf 105565532897460) (lf 126459138850916) (lf 105565532897460) (lf 105565532897460)) (lf 16174948557) (lf 132507057873101)) (node (node (lf 12013854883) (lf 3383707) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 123709622493337) (lf 141303419347177))) (node (node (node (lf 9887797121271134814212) (lf 141304358953199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 15033171985) (lf 15906250925) (lf 15906250925)) (lf 14295802051) (lf 1843297)) (node (node (lf 47832446984211) (lf 3506467) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163571364) (lf 12482953274) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 14698569923) (lf 8855504637150434525356)) (node (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 122610245066955) (lf 974899))) (node (node (node (lf 1302663) (lf 141304359002337) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 15503843527) (lf 141302345474257)) (node (node (lf 101715094462613) (lf 3522869) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 131954281152576) (lf 105015642742935) (lf 105015642742935)) (lf 5436465227) (lf 16175145191)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 68725987057749) (lf 974951)))) (node (node (node (node (lf 1597573) (lf 8389615707) (lf 1597573) (lf 1597573)) (node (lf 96218878664867) (lf 15033491552) (lf 96218878664867) (lf 96218878664867)) (lf 106115288670369) (lf 9298167940976811344076)) (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 17046683688) (lf 1466419) (lf 1466419)) (lf 1044953874766020744) (lf 15369789603)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953542169) (lf 123159932829786) (lf 35737953542169) (lf 35737953542169)) (lf 1712209) (lf 1941613)) (node (node (lf 8265006124671624773776) (lf 3252619) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 53332287348821) (lf 1974385))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 1187880) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3244303) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 139653278580836) (lf 1531963) (lf 1531963)) (lf 1728595) (lf 130307900350637)) (node (node (lf 8338730055520019054755) (lf 3539327) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 52233044189259) (lf 141303419314385))) (node (node (node (lf 1679493) (lf 141304358887615) (lf 1679493) (lf 1679493)) (node (lf 8707709976289488486564) (lf 15704342545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 53332690018337)) (node (node (lf 100615582834835) (lf 3227943) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 135805324288167)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 51132995625029) (lf 1957999)) (node (node (lf 1026915284114751620) (lf 15033475168) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866527) (lf 999920078253867210) (lf 811059))) (node (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 14564253893) (lf 8302034753247350751392)) (node (node (lf 88520954912905) (lf 3506487) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 119860995244116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5302214727) (lf 109412288176133265261609034)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 8117540287063797563540) (lf 132507192058031)) (node (node (lf 1035927981531652230) (lf 1105960) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691421881) (lf 123709890978005) (lf 8523800663)))) (node (node (node (node (lf 1335443) (lf 8523833403) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 9298154428528259072156)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 116560312827956) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 15772442819)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 138553095848026) (lf 4362543145) (lf 4362543145)) (lf 12396716465226540220432) (lf 68727060930661)) (node (node (lf 2886000675) (lf 3375485) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697948) (lf 53332287348761) (lf 1657386792527724592))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 12215001142) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 123710025195679)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608782356) (lf 125356540198966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 327685) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 104576584825608357357961242) (lf 9445818464107210014896))) (node (node (node (lf 918828892453732484) (lf 140204310257855) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 10200875032) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 12986944728738332016672)) (node (node (lf 819742003801809030) (lf 3522857) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 93696104730989123407855638) (lf 139650460008506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906480331) (lf 9076870068535266394310)) (node (node (lf 6375858207) (lf 3391845) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 12544200349672429731908) (lf 69826572574799)) (node (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588751548590) (lf 999919527894007962) (lf 2023635))) (node (node (node (lf 270353) (lf 141303419248833) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (lf 15638143175) (lf 9445746396616225063072)) (node (node (lf 119309428072601) (lf 3391803) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651826838) (lf 128657088397396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 87046200935750735069642768) (lf 3375473) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187741) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 31339370061861) (lf 12214919222) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389105) (lf 121510733455565) (lf 7986667575)))) (node (node (node (node (lf 172037) (lf 2072701) (lf 172037) (lf 172037)) (node (lf 129205167055019) (lf 16107233392) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 69825498701915)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 837756402579759250) (lf 3195211) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719541) (lf 128657893703776) (lf 106115288719541) (lf 106115288719541)) (lf 15101206735) (lf 68726792429645)) (node (node (lf 11208532131) (lf 3473789) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 5973385241) (lf 141303419363561))) (node (node (node (lf 237585) (lf 14093884496544902529118) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (lf 5436448843) (lf 13208400242012121219142)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559963) (lf 138554572243056) (lf 105016045559963) (lf 105016045559963)) (lf 6107586579) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 12214902838) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 122610379350171) (lf 9445818463007429755056))) (node (node (node (lf 9961593105864873607174) (lf 1153061708849987774) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449600047) (lf 105563317338136) (lf 7449600047) (lf 7449600047)) (lf 12027664488512300269574) (lf 123710025212065)) (node (node (lf 48930482233365) (lf 3375413) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 9076870068535266164902)) (node (node (lf 14966595743) (lf 3539301) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 121510599237843) (lf 69826438291535)) (node (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 53332555816989) (lf 1728691))) (node (node (node (lf 1319057) (lf 1157564758318907584) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 704552) (lf 106114751783085) (lf 106114751783085)) (lf 15638143173) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3309887) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 14630469718) (lf 31339772813353) (lf 31339772813353)) (lf 16040730831) (lf 131407411962059)) (node (node (lf 123705863954585) (lf 3482023) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 52232641470535) (lf 140203773452495)) (node (node (lf 10920724715757726105608) (lf 12886007872) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744817) (lf 139103053766813) (lf 139654554501302))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 720952) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 14630469639) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 15704342568) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 972891882010476680) (lf 15504023779)) (node (node (lf 50031738740763) (lf 3522881) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655849) (lf 16107044950) (lf 3825655849) (lf 3825655849)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 123708011454617) (lf 3473779) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 103367511432038939215052822) (lf 9372026984762365821102))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 1053944578930204834) (lf 10200743953) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644392003) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3326221) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 4093878299) (lf 3375445) (lf 4093878299) (lf 4093878299)) (node (lf 101717040857240) (lf 128658162139236) (lf 101717040857240) (lf 101717040857240)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 15235080355) (lf 3408255) (lf 15235080355) (lf 15235080355)) (lf 69823350956087) (lf 14564368537) (lf 132507057856721))) (node (node (node (lf 1286289) (lf 141304358953183) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 15033573472) (lf 12684992677) (lf 12684992677)) (lf 15369543875) (lf 53332690051161)) (node (node (lf 47832447049751) (lf 3522851) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 135805726957799)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 125906229436579) (lf 704517) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 122610245066907) (lf 1007715))) (node (node (node (lf 1433735) (lf 141304359002305) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 123709890896033)) (node (node (lf 119307280507029) (lf 3359031) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 138551351017536) (lf 135802505322663) (lf 135802505322663)) (lf 5436465223) (lf 16175145189)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 121510599237781) (lf 132507192090799)) (node (node (lf 819750800901554310) (lf 10200743943) (lf 819750800901554310) (lf 819750800901554310)) (lf 11806208975238779568160) (lf 68725718556749) (lf 974935)))) (node (node (node (node (lf 1204359) (lf 8389615675) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 15301640199) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 8265136760400524181660)) (node (node (lf 12013707411) (lf 3350935) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (lf 1044953874766004360) (lf 15772475619)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543157) (lf 125358956118106) (lf 4362543157) (lf 4362543157)) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 8265006124671624741008) (lf 3449251) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971869) (lf 5973401685) (lf 1657386792662171728))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 12080021521) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 117110136283283) (lf 3260687) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538930286643) (lf 12214517814) (lf 33538930286643) (lf 33538930286643)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487979) (lf 128658296356966) (lf 33539064487979) (lf 33539064487979)) (lf 5839167571) (lf 139104127639757)) (node (node (lf 1351717) (lf 1106053) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 52233044189211) (lf 141303419314353))) (node (node (node (lf 1417373) (lf 141304358756543) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 53332555800657)) (node (node (lf 100615985504407) (lf 3375401) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 128655343566906) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 128108608413863)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 51132995624981) (lf 62129856929895)) (node (node (lf 1026919682161262724) (lf 15301640197) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 140200551833775) (lf 999920078253867162) (lf 679987))) (node (node (node (lf 1695919) (lf 141304224686305) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 15637995717) (lf 9445746397716005191840)) (node (node (lf 101715631349909) (lf 3522871) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731147) (lf 109412288176133265261609002)) (node (node (lf 53330676293661) (lf 3441003) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 990910679573217428) (lf 140203907735759)) (node (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421873) (lf 123709890977997) (lf 8523800631)))) (node (node (node (node (lf 1597587) (lf 8255266907) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 15704342535) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 9298167940976408625308)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 12080300084) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 15772442787)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543129) (lf 139652607492186) (lf 4362543129) (lf 4362543129)) (lf 14027448525) (lf 62129722662957)) (node (node (lf 3422871587) (lf 3391869) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 5973401625) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 12885426193) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 126456051843126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 131957099724906) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 29140078370853) (lf 1089576) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 104576584825607806998102042) (lf 8892402629997261095088))) (node (node (node (lf 253969) (lf 140203773386943) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 123710025212121)) (node (node (lf 819742003734659206) (lf 3211569) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027432133) (lf 9076870068535266394278)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 12544200349672429731860) (lf 69826572574767)) (node (node (lf 56628003282983) (lf 15704342533) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 1810525) (lf 2023603))) (node (node (node (lf 401425) (lf 1157564759124345056) (lf 401425) (lf 401425)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (lf 14564335813) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448523) (lf 130307900334283)) (node (node (lf 106113677910173) (lf 3408241) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 52232775721043) (lf 131407411994799)) (node (node (lf 89462576903014139050622984) (lf 12482723847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389089) (lf 139103053766869) (lf 17114783975)))) (node (node (node (node (lf 303109) (lf 1711436586065690716) (lf 303109) (lf 303109)) (node (lf 129205167022243) (lf 16912449543) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107974297) (lf 131956428636256) (lf 101717107974297) (lf 101717107974297)) (lf 16174948559) (lf 68726792429613)) (node (node (lf 11476967587) (lf 3506557) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 6510288921) (lf 132507192074417))) (node (node (node (lf 368657) (lf 14093884496544902529086) (lf 368657) (lf 368657)) (node (lf 15906218155) (lf 704529) (lf 15906218155) (lf 15906218155)) (lf 11953868503918561476612) (lf 1008928926708908190)) (node (node (lf 7822230220957885309060) (lf 3178785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (lf 5167996997) (lf 13208400242012121219110)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (node (lf 103916399648939) (lf 139654083887216) (lf 103916399648939) (lf 103916399648939)) (lf 14698586323) (lf 139104127590573)) (node (node (lf 88253503491431971867082756) (lf 12483338298) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 121510733439179) (lf 1007735))) (node (node (node (lf 1302673) (lf 1153061708313116862) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 12027736546106338197510) (lf 141302345490649)) (node (node (lf 48930482233353) (lf 3391797) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505339063) (lf 125357211287616) (lf 135802505339063) (lf 135802505339063)) (lf 15906611405) (lf 9076870067985174806694)) (node (node (lf 10671579287) (lf 3359079) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 119311307530389) (lf 69826438291503)) (node (node (lf 100617059360931) (lf 16912523388) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 68725718605909) (lf 135255098540210))) (node (node (node (lf 1450129) (lf 1157563658807279808) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 14630469672) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825655861) (lf 15033172054) (lf 3825655861) (lf 3825655861)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 3539313) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 10920724719606218145800) (lf 14227767303) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 123709890928845) (lf 966744))))) (node (node (node (node (node (lf 1204357) (lf 8523849851) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 14630838362) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 3422740499) (lf 3227907) (lf 3422740499) (lf 3422740499)) (node (lf 1080969475564880016) (lf 16107044904) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1044949476048404616) (lf 15772459235)) (node (node (lf 50031738707987) (lf 3547567) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825655833) (lf 16912449622) (lf 3825655833) (lf 3825655833)) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 7084274890716363292816) (lf 3506547) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 103367511432038389123694614) (lf 9372026984762097385646))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 1053944579064422562) (lf 10201735192) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (node (lf 105565532897432) (lf 131956697071716) (lf 105565532897432) (lf 105565532897432)) (lf 16175079633) (lf 139104127639781)) (node (node (lf 12013887651) (lf 3441023) (lf 12013887651) (lf 12013887651)) (lf 69823350956063) (lf 15101272217) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 141304358953151) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 15301640209) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 53332690051153)) (node (node (lf 84022336846697872777953286) (lf 3309861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828761849185206420) (lf 123157785346106) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755205) (lf 131407277777095)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 125906229502117) (lf 1089622) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 122610245001371) (lf 1007699))) (node (node (node (lf 1695879) (lf 141304358904033) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 1035941177349128326) (lf 141302345474209)) (node (node (lf 101715631349911) (lf 3408183) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322647) (lf 139650862661696) (lf 135802505322647) (lf 135802505322647)) (lf 6376005711) (lf 131957033582820)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 121510330671253) (lf 140203907735783)) (node (node (lf 1035923583015338118) (lf 10201653272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238511067168) (lf 68725718556701) (lf 974903)))) (node (node (node (node (lf 1335431) (lf 8523833451) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 15301927012) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 9298167940976811344028)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 15504007363)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639465) (lf 126458467762266) (lf 3825639465) (lf 3825639465)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 48934106603545) (lf 1657386792662171696))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 99516339658901) (lf 3293455) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834789) (lf 119858981978166) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 6241624093) (lf 3359063) (lf 6241624093) (lf 6241624093)) (node (lf 34638576115755) (lf 131956831289446) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027) (lf 139104127639725)) (node (node (lf 24741763391523) (lf 1187973) (lf 24741763391523) (lf 24741763391523)) (lf 96111964126363120197550110) (lf 51133398278171) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 140204310388959) (lf 1679517) (lf 1679517)) (node (lf 3288719399) (lf 16912449553) (lf 3288719399) (lf 3288719399)) (lf 15369674949) (lf 12986944728738600517712)) (node (node (lf 100615985488019) (lf 3408169) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 131953878499386) (lf 34638441930791) (lf 34638441930791)) (lf 13758980293) (lf 131407143526567)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 51133264076869) (lf 69826572574827)) (node (node (lf 1026919682631049348) (lf 15301910628) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833759) (lf 999920078253801626) (lf 13651140118577370775602))) (node (node (node (lf 927837191354318982) (lf 141304224686273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 139648178307096) (lf 16040583343) (lf 16040583343)) (lf 14564335815) (lf 9445746397716005126304)) (node (node (lf 101715094446217) (lf 3178809) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 125358553464916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989319) (lf 109412288176132714901618730)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 972894631594852500) (lf 140203907735727)) (node (node (lf 31338833174565) (lf 12080701492) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421857) (lf 139103322218715) (lf 7986798679)))) (node (node (node (node (lf 1597603) (lf 8255266875) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 15704580202) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (lf 58829979607107) (lf 8634112179769926238370)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825541145) (lf 125359358771296) (lf 3825541145) (lf 3825541145)) (lf 123709085573325) (lf 68727060930637)) (node (node (lf 6644129827) (lf 3416479) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 6510288981) (lf 132507192107217))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 8338874188302428700867) (lf 140202833862815)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464594523139899412) (lf 128655075131446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173263995074) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3342681) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559987) (lf 138554169589866) (lf 105016045559987) (lf 105016045559987)) (lf 5839151123) (lf 139104396091597)) (node (node (lf 55528357437477) (lf 12080021509) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 122610379350227) (lf 9445818464107209818288))) (node (node (node (lf 385041) (lf 1153061708850118878) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 100065759117336) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 123710025212113)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 12885606464) (lf 105015777091763) (lf 105015777091763)) (lf 15906513101) (lf 8781695141208057757862)) (node (node (lf 10805829783) (lf 3457381) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 12544182333624451366932) (lf 69826438324327)) (node (node (lf 56628540153895) (lf 15704563818) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 53332555817045) (lf 1859795))) (node (node (node (lf 663569) (lf 1157564759124345024) (lf 663569) (lf 663569)) (node (lf 62126769446953) (lf 12885426216) (lf 62126769446953) (lf 62126769446953)) (lf 15638077637) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3178813) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 130307900334251)) (node (node (lf 123705863954589) (lf 3441009) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 48934106587207) (lf 140203773485263)) (node (node (lf 10920724719606218145828) (lf 12483354682) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744825) (lf 121510733455517) (lf 17114783927)))) (node (node (node (node (lf 565253) (lf 1711436586065690684) (lf 565253) (lf 565253)) (node (lf 837765199746654370) (lf 16912539772) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 69825498701903)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 128654940913716) (lf 12550856883) (lf 12550856883)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353743) (lf 132507057873125)) (node (node (lf 15235063971) (lf 3539325) (lf 15235063971) (lf 15235063971)) (lf 35738356244527) (lf 12691792317210438565912) (lf 141303419363537))) (node (node (node (lf 630801) (lf 14093884496544902398014) (lf 630801) (lf 630801)) (node (lf 11879686309) (lf 1187926) (lf 11879686309) (lf 11879686309)) (lf 11953940561512599404548) (lf 1144037465621381278)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 105565599039546) (lf 103916265447573) (lf 103916265447573)) (lf 6241755211) (lf 13208400238163494748198)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (lf 14295916739) (lf 9298240007368016167116)) (node (node (lf 88255274378863047984037892) (lf 12885991488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 121510733439131) (lf 974947))) (node (node (node (lf 1433745) (lf 1148553160883421374) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 10201251864) (lf 11879702695) (lf 11879702695)) (lf 13893165251) (lf 123710025113761)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 126456722931776) (lf 101717107859607) (lf 101717107859607)) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 12819095707) (lf 3408231) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 121510330785989) (lf 132507192090855)) (node (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 68725718605901) (lf 2023543))) (node (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 132504104607919) (lf 15033172008) (lf 132504104607919) (lf 132504104607919)) (lf 15638143185) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 15301640278) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 129207851638955)) (node (node (lf 106113677893785) (lf 3359091) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 103367511432038939215151174) (lf 9372026984762366017742)) (node (node (lf 10920724719606218129416) (lf 14228185172) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171377) (lf 139103322218709) (lf 966712))))))
set_option maxRecDepth 524288 in
private def p2429178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3a5b3c3491636202458f8815161617d45d24b638d161f725adc76d10c2215a4b1c97b12c50d261a48b2116c62bf21a4cb5b163e0d245ce821b043a08545228a0b139620445d08b0b095e12b42538b9f003201bc0298119054e17ec5d44b6396b62c7c5b3837516c52d9e5ad8b1f173a0d2437c8b6b16ce0edc5b14b67973a0d2437c8b5b163e085452289cb09a2014c09b8bb10dfa2d9a5adc349173a086c10e8215148a282c4e5880710162c8458584af095a129c5cf801900de014c5ad8119054e0f2c0a1834c97631f54417884706992ea61a681670b992d6e1a48b9d043608745228a0b1396201c4058b21161612bc5da8019115304642e64349973a087450589cb17520d243ed8b9f1616204459088a9069a0f1c1db8ab115b62ec400c854116b52eee4498956976314fc5ad4b9581820b4a5c7c5810aaa2ec44974b5b8f7a2d145ad48a99396282c5ce821d06922e7c585880b163e22a44088b2115fa1f4c1a38b67971e2162454c9cb14162e7410e8349173e2c2c4058b1f10222c8457e8ba90de62e3c4174349973a086c10a8a451416272c5b383491642201c4088b1f1616045c08c811100de2e545c480530e0217e428385ca86932d9c5ce821b042a291450589cb06922c7c4058b0b022e04640888bb511522e5402985cb177313743804349973a2d9c1a48ba9177220d44188bb30dee219458c87dd15b61fdc5df4b6b96d620ca5dccb67173a085452289cb026e014c3038ba58f7a2e0a5b3cbbb173a2ea45d285d316162044590880b163e2ee45e0882516ce21725e0cbbb17522e942e98b0b10222c844058b1f0e0220bc3e8868d10ca217c58c8adb078e2efe5588bbd86062d925ddca0b148a2e745d48ba50ba62c2c4088b2110162c7c37988a90ee20f2c58c834d053e0a644178ab11532219456d82f916c92ee65dc834d0faa20d4379885e97730d0c4188847106a1bdc3ee4ba597522e7410d821d042a2e94585881110162c8458f8bbb177a2ee45df884d10612efe5ce8215043a086c5d28b0b10162c7c5d4881116422ef43de834d176e0a7c14c886515622a6456d82f90ffd2ef63798849105d2eee3ec86f7105e21341a64bb98e0220945db834310a61f725dbc34d0faa21625d2ca451416272c2e88bb51642201c58f8ba50bf6014a5d4cb9d043608745228a0b13960d045d48b2117462c7c4058b0b173e174c5dac63b0c7201ba5d9c7f50d1a1f725d8c89912492ea65ce8341043a08545228a0b1396201c4088b1f16160dfc0298ba58bf217445cfc5450a8600625ceca4513962e745cf87d70fb20d445d28ba91642201c4088b1f16160dfc1be85d1175717e40294ba9974a2e745cf87d906a20d4c3eb8a451416272c1e583c9115201bc3828bb3163e202c58586390ba52e965ce8b9f0fb20d441a98a451416272c5d08b2107960f2403784a1095a2ea25cfcb9d148a282c4e58b9f16422ed44548709174a0d441a782a5054e2eac00c4ba5941629145cf8b21176a22a43848703173a272c5d98bb1163e202c58584ad00de0f245d28352976b2e7c5908b9d148a282c4e583cb069e0d4c3ed82a5054e00645d8870717662c7c4058b0b0c76174a5d9c37f17112ec652289cb095e12945d4cb0b10162c7c1bf837d00a52e7e5ce8a451416272c4038811163e2c2c5cf84af17420d445d2c2a5054e00625d0c807163e0dfc5d04b9f8e0e2e241bf85fb06a21f6c2e84b9d948a282c4e58b9d026a2e9408b8119172a2e9c4548b21100e2e8458f8b89173d2e9e38187090492134c0294ba5974a2e765ce8119054e2c2c1a5881116422d9e1db8b66973b291450589cb172a2ec408b8111173a0064152834b174e1c0c3848b89095a2c7c037880717512ec64e58a0b0f7a2c2c4088b2117620064152834b078e0edc5588b7315b52ec65d989cb14162e545d8834b174e2eac3844bb18f7a2ec25d9cb0b10222c843de83cb06962ec614f8299175f2ac454c82fd0ffd2e765228a0b1396045c0888b97095e2e243848b1f100e2e725d6c26b03552eae5228a0b095e12ac585806f10222ea61e48b20974f057c5228a0b139609bc03787770a022c845cf880710222c7c585811117112e96585880b163e2e8e1ba837b15b62a643de8b98974329144e5880710222c7c585837d094e014a5cfca451416272c38387050d261a5400c811902262c2c4088b9d964222a63bc877700dd227645488858086221444e4b9b8e9a1af25ccc30d0ffd21fe43f8004972f1a4c2578706972b1a4c34a801897270014021887f131e226a5c8c9a311c92e3e4328b6396c62b6a5c6c58d0ff92da64078b2116d220c25c5c5890ff92e26397872d00a52e1e25686390b952e1614c836f06992e0e5a287fc97031fb41d4883c96ff1c4c5bec365103d2dee3f786ba96f3117c254843696ef001402d8883132222a25bac8a900b52dce18187fe96e322444cc4b6f885610a43804b6d8fce1ff25b5c86316d321945b3cadb16c62bf25b2c7e30ffd2d8e3f287ff062629fa5b0c7e50ffd2d7e059856e96bb2d144004b5b860620025acc30d15512d5e5a98aa916ab0c4c5394b53860a0c0c53b4b518b122d145a7c44f0ad12d3617b82c316972d24554830d15192d2617e830315212d1e57f8591162d2d165a18ae90b222bb25a1c5970b1a2bf25a0c023011604cc08d805d00a5) (ReplayFast.packedGroup 6 0x2e965d286ec990b0c9c1624a3796ae1ffa32ac5971001027e17e8b64808b28fc0228a27190a2d82022c655008a28dc04f807b00f202cc19085a501fd320e1aa88208cab19545174b8f901a0d744104655947e2d84023c30f1455011651f87e5008a2e645174045947e1f9466e809f008a18c4522859119062f6c51385a5171d011666f8a3f0fca027c02380450c2219543ff8b8f86060c545c78a33144e032c0598cbe99cf213c3804ce586062fba5fdc80d17f5338e1e3885899c316545ed4cdf813e018402e85f50bfe18f266ec09f00c2017431f85eb0c81336e5e6899299b31e344d0c9a119af268c4b94cd5816603fa669cc4510413346622883a999f26544a54ccd8e9a19fc35d4ccb853e0d2a662c09b1989332605682c8990716746414cc7864602cc1934cc5887215ba661cca90fb932ce4078cb283db07b43c74cc18b2e1ff2447c1d70f9e1af4447898091d326344744961934e22664c689608aa31f3c4bf889911b6254415a85510d3d32f618f80fc9903166c4014c298b36320a475c935129e23aa04fc09f18523202654c013002a1a5a04fc655013d2e3e03d807905ee0c5407e8a26813f28ec51f809f171e289c51f858d195132066608a3b147e163404f806100ba18fc65e8a37171e289c5ed807d00f60bdc1838c80971f16343f2807b00f22e3a65ec58d0fca01ec03c8cbc998328ec51f858d0fca027c03d807900c2017402380450cb218fc30a8865146e32f66418a27171f220407e409f817e28ec51f86170baa01ec03c8cbd145e1f942c68b8f0136027c6618a26997b32f451f807b00f201744f187e50b1a33040698cc3910203fa660ca3f0b1a32fc0658a27147e32a63f28ca8997f01ec03c805d13c6034406a831d01fd32f605f8a3f013616345c7c52d0fca2e3a65dc7e50182160265cc2770f1d32de2968552996b067c3ee4cb38e9e20ea658c545023532be2968554995b078436e4cab8bde20c2654cc851001329e25985d2994b2184417490590c220b244bc8971209328e3ab86ba9943187441d4c9f983e208a5b8cb7112a930a62c48c28993b1d5c35e4c999012326264dc31710053266388881e992f0c145f74c958cf2324e386869a91072644441489d913a016a648c2f71009323e37786ed09821262646c80f0eae0e945da4c8b8fc61ff2644c30d051e0d5c158489b9136010a643c2fd17dd321618b8a2a99070c54400488185ee200243fc88110fd30a66148a3e990328cc1de841697cf0d9441048918d36255444889991039124e5f38552840b081410485b30b62040c083849709262e4a63fcbe50d3924664c78918872710a4267845287230e4c026839085bf066c16f82c698fb14f42e64bf790de31ec5f4873717ed31ee418882f0c12309a5f4c38917d131e60ef86d498eb31d463bc6030e7620b263acbf9105a20bc3028be898e7215c42d83c1174531c626e80530c0a1d1a635c4d908a5319e633873b0e7a31aa637c6850d6531b663387390e6e31ae5d5805318d30e244184c67905a20bc1c38baa98cb055c0b18414975717ec5d54c638eda14743dc4c61877a216a62fc18501f931762d3867098b70e141624c5988c61b4a62bc30f10093156189880498a70c4c3ff4c518dc61b52608c13d09ba3042627c30d17b531362c4880498971f9c3ff4c498b122002623c81d188b2f8c4c94c438c3a31063f683a5107d24ce4c68932925f268c4974957979a2542449c957107a224c4d44c3f8d0e1f7261ec311100130ee3f087fc91ef139c47b4c3985320dbc1614947860e2fba458c947111b016c44688b0986f1f64381475b8fd21d6c41d4c3582320d4a619c73300a530c61c2883091a7225c4694c2f8fc21ffa468c98d11a130b65f1895097bb007c00e8bdc9857113c3574c298fca1ff2613c737182130963fb83bd17e1308e18a8bda98432dc446f4c1f96e224a260ec7510cee1aea60dc6770d7d30061d88c0098330a7c1e3834c982f1dec42b494997c6252260ac26b00dd304e46e890091ef13a441d436d91ee0db246ec99711b9254e4cb895298231ce40294c0f8ea220f247fc44b0ad1239647289a311fd303614c834c98170a7c1ba834c981315fc278883a980f1d4c41d4c05870a0c6c2094c0386f60d32600c29f05dd2ff600f801b17f92ffe228805297fb14b42ab4bfb86b220825fcc73d00a52fde303882c932b265c4ca4bf5876e2e12447c88f12bd2fce30d883e97e30a5c18d82ee97df1f9c4004beb8a7a2faa5f6c4af0ba52fae2f585cc91c7225c4714be9870e014a496c7e31005225644a892c97cf255c4bd892a924f265c4934be5977623825f1c9a313412f8638989cc97bf17644104bdd8cee1a7a465c98b119523c644c88f097b71f944014bd990ca20b25ebc727105d2f56499898d134d24564c589148c431fbc29a862108b215fa5e9c86517a30e144174bcf851e0d741584bcd934625725e5c4d900a52f2633b869c978f0e040294b6989a22da25e2c6b30d62136c39a8052974714145d14bc38efa14140374bc1843a1c225dfc6790e1a1bb25dac7e110792ec633c87110dd52e964c98969934625a25d1c26f00dd2e8633c86ee96cf134c11e805286930d2458d8809163e2e8c5b34b9f842e0d4a5cec4d30ba12da6269882c867f1f6c19f85cc96cf2d9c1a48b1b10122da458f4b6b841a)) (q (ReplayFast.packedGroup 6 0x27ee2dc85f713ba014a4fbc0ad13e70b1c1628245039527be14789eb861206e415849e7873a0bfc1f149e3895e10da4eec701047a1c22472c7f111c9275e11c81c891cb0a441ce82ff03ae0b4447283e2939306dc5e449c790e231d200cc9d9003126fe4e389e29347270c4d14997937e265a4c8c9bb132126364ee898c9317272c4c5498993c226224c3c9d7130d26164dc8984930726c44c1498193a626024bfc9cf12fd25c64da8970929f26f44a74945939225124d7c7f91a8126b61d88c0a80df26bc03748fd935e23f2018c021006100e6010803880df26b40374011802201ba007c00f00dd0036006806e8033286c00c49e3940600624d1c9ff0031265e4fd8018932327cc00c498d943e00624c5ca0b003126265118018930f285c00c498593de00624c1c9e700312606509801892ff283c00c497193d600624a7c9f700312516503801891fb278c00c406580ca0062031c063003100de01b8018806b00d400c403180620062033c067003100ce0198018808723f4021400591fa001246cc8fd11b1016e4a2805a914325c4450488b92e2222a444c9711111221e4c58886916b262c45a491b9322246a461c98d118524ee4cb89809273265c49d48f3932e23ca457c9a3115d241e4d18938914b241c45248f5920e23d249fc94f127d24d64a789348f9f26243e748c5930e1f3a461c9830f9d22be4bf87ce915b26143e7419991860662452c8c50331016e457805a914322b402d4043914a010a44fc89f0085222e4508042800b222c002488991120012443c8870009369e26e805297831a545e04205902e08126d2c7eb0ff903063f980c092af19dc4ab4c1180f630425dfc095177d34462a28d1099030c446404cbf8a8a32fa639c03718e531b64378c6c99431fac65042df85420b7a1e9c6e107a535061508d409a630c7c6984c038532300a683c7f91a0d337e2c68bda989f16446274bc3806e2f0a0b8c07302e105ce03981728147006c051427980ea09e20dec01d037906fe00e81be818f00ac06341db805a076a22dc02f08b51176017845c887f007c21f443d803e10f2288c0770a21144e03b85128143006c0504c6b900e2df25d8c809176114a63fb8cde88cf009c6354285806e119a03fc07f0a5102de01180b68173008c05c40bb804602ea03ec07d05090a0e03e8282850f01f4143428980fa0a220c3c07b030d063603d818c807300c401c418980f606225d1c0371745034601980d081a700cc06941eb806a07aa0f2c03503c9035601980d4817b008c05e41cf804a073a0c5c07b031507a601a81e883cf00d40f34453804e114a0e5c0250395073601281cc839300940e44cd780f6335a691c4cf1a450e4e0138392861705bc18583e49b47050c30a8da180a20e626cfcb6515e1367625685ca9b3712b43834d99830a19ca6cbc721105d365625687009b2716744024d91895a1a343b9870092f712b428449499292194a4b7c97b12dd363e37c85d091bf263446f4d8d8b3a30f24b5c99712d5362e09884129b131fd442c4d87841a09c26c2c59d1001360e0b0834c9b0314d45744c11905e30444184d7f8e461c9402948a7914e016a451c043128a228a6bec8091af71c3c40f4d798bb22baa6bbc7b309ae1ee26bac3551aa1330e661878c9ae732cc6228cdc9ae3201c40f4d6f8cee2bba441c883000930de61b834a921b262c4864d6d84360d2a65dc7cd1975242e4c8890a9ad70dd44174d698b2a200a6b3c1a303420d2a6b2c9a10f1d358e40585d91039358611c834a9abf0bf46254d5d8cc2103a6adc5210cd5356610e834a99af0554098818892bb335c4ae4d578a6a2baa6aac8731aa7149c3dc4d518f1e330e40f899512e930ce22686ae8e830d4c1a58135174d1cd639a8c328e7f1cfc0288740977f025c661498f90122efa488c98f1221353e34e86a10cf610f26a6c6770fd21d4435e4d4b85220ea419a4b81970220f46a4c3a31551351e6a387ed0fe62c226a3caad0fd62af26a2c7e50fce2ab26a1cb330fd62c026a0c1e105e934fe027804d0e850f562e58249026a2da402943d38d0a118c36c42f387aa01a41e942eb85e61f541754cd999b22e0269ec6090c0e014a69dc6030c0a014a69cc40307e20bb269bc04f00a20e3a69ac16707ad34ce16382c3027e02e2698c3bb019a0bba697cacd06b22b824c0c9810f9d305601a8c149a5b1dbc1e488589a570f3c42d4d29851e0a345534d278b9a173c21984b29a4b19dc33c8b2c914f263c4534d23885212ca4abc6bb12ae1a6a690c023027e309a68fc85f10ae0edc43e4d1d8fca330245dc05b018e22b44b888ba9a370f1c17a4d1990121c4440e4ca1900e328268bc8071039345613b87929a270a5c1624c1f903a307c2a94929931a24a266dc77110ad25564c68954983b201c3898c1d19b62072476c90711d9344600a808f194d343e407883c9a1b1bfc1a94d0b812a046a684c7e31981341e3428d05852e1f72681c7e51a0316443fe4ceb90c21d9c6754cff85521f7267ec961107533ee17b87fe99f31a9c3ee4cf78b22201267ac7e5147d25e64bd897899e71b946154cf1874620f2169c70d19dd0306060830119760e9447582d299df19e434e48ab9156016a676c58917b533ae3fa885699d31cc46524cdf90ca31824a6c94f12993376404870f103932fe00a8119194d) (q (ReplayFast.packedGroup 6 0x178471c4ee19326241c2d84edf820e040c0514edd912a231276dc67911853b660c2866c916314f42f5856c8c5b22c43164ecb8c0a20c2169c1b905a5391671a8e31151238ec4388e4514f626d45158a890656188c53e8e571d8539165438e3b1c8a29ea714ce290c0a3b2a76bcc95185a32ca722c813051e0cac7228ec3971a29e2722c871136a28ac2ff8e571c5a29f45428535196639144d38a83118619e47618a809dab2eec4564ed3805200b450681b903f53b4603b80750f213b3e40983ab1d9b1d5441e4bf98e762fe2765ce291cb60e1c69d4ec98cfe24ea763c5111d8b010c4914ec387421cec5f488309d83113c5a786850dc231bc72887d303361b5275fcaf50b1a2c12754c5a11d2717ac29e8b4e8e330a84754468386be1c6440f41ed9a9a1c4c0f68bc883a71a0c0e986bc9b63242c44281b71a9d0e863708e92873f0e7c1d08b7682db05b40968650914314f42fa856c82e722840b94a138d0e14f42b685690fba029c1508db0855314f454389b5107632cc3a58751150a2a0c34687dd05460a8450982a8984330845c74ebd98420aca75dcb8f199e193a75cc52d0afd3ade15182a1132d391e1ab8e469d6b24ec2958cc4968337842e84a13968212bc5098eab9d56172a757c54505461f722edc5db1d5d3ace1508eb18d2a1f72757c1030b653ab62d984bf0b693aae0b085d0918305c4450c8a111813aa60ee82ec9d4f04cc04580b69d4b1c9c41a4ea3861e30ba750c2010e0508b61af881f045a0cca74fc3ad07562dd274ec71d13913a6e05581449d3316945a74e1f889e1ad2276c9991326241c2d985b1020e0cc42768e1f118528be517800d0022003c4c24e978b222c2274ac995171d35e62f18d789d271a146154e91889e31ba747c5d90c362e3c746cc45107d3a2e2f4888b12813a26227856e9d0f003c4b84e858102028a741c64510013a065b8881e8f770a043dd45378b2228f2042c537010a1602299c4490ad10276299809d0aa939be4b188ac981318a4604461f8c3e39ba72bc5f5105a20c429e8e5707a939fe5508751153939f6418882f0e7a2eaa73dc67d0cf6220a73cc757163539de0d0821e9ceb14b45844e7395ce0e7455e4e71915e254434e41ff80e201d40ff425982021732129c25304b207da325c3e50c962002737c8f70c9d39b63a88ade964f2c9c3a78b249cd719e4581450d8f1e1e3413a850c9cd31a5410987029ccf14b42c04e6582b61052731c011001a00d2730c6ed09821bba72fc6870e561ad272ec591160d395e1c48be916d2136c2e88e570ae10f56418882d07aa173272dcb89105d396627f8d229caf022c6f04e558ebe1b4a1adc30f051e0d6a298c5310a6621fa29dc53b110d394e70c87fe94932924508889c9c6f38dc5524cc592a6237434f8cc50569394635986af048e0722727c27707c50d6e1ad81b5836a0ac2726c1d71939392e48c889a9c9308141994e4784ee0c241f14e458cfe1d5c49d89a5107534066808e439c6229ea720c53f089210da71fcaa31c622a2271dce3b1c7b29ec7188a949c773404719ca1b0ff934066808e329c730eb41d5889c9c6f38c45454e359c361ffa719ca7f1c630c3c3ff4e2f820e2e4a329c07700e6194a716ce290c12181c5c48be9105d239613b88e49c57204c40c8b149c5320b441883891711389e15081e69c4b375449d89a49c472c0c3b88b009c3f19ec70f4e218aaa24a449e4e1f8cfa2dda70ec5350b01386e70d8313061a29c270dca77061e2a4270cce19060a0c3c5464e1994e20bf453949ef86ae27ba70bc81310222b126eccdd91c2e2c2c3118afc9c2f186c30e8afa9bb32c845848619162935266a48dd89c2b083c3824e13843a1d02287ca7f0b2229ea286c50f0a1a2272708c47508f61ed2707c0b507060b12706ce0d14e60c5c52b4e0d860e0c145294e0b956e1c445594e099a8e1ff2703c161023938160ad81889c07114435a4e0184d209b40d54dff83be1b726fecd7f0e0137ee03684ff1bf31c244ee821e9bef1b8c3694df5901a20245664df39a8a1ff26f8c50309fe10da6f7c16501a537b628182849bd7202c4048b10993b19fc3f48c9c9bd337646a48dd50fd22ad26f3c3a307522aa26a4c83f1baa35226efcddf1bcb2ce43888b2a9bc71d343754de182c2046a6efcb391bae2caa6eecd251bb71c4434d4dd9957e31045534dd78cf21a6a6dacdb5166a1c445934dd58fda0ea441f4dd380d218fa6e8c02500460b1a6e7c6951b9b0a6c3ee4dcb80ce018c31f4dc98f361e8c3804dc7901a201c5694dc58d261f726e1c16501a123ae3e387c90b0223ac16a4dc1889612126dfc443090936f60b280d49b771a3c3694db985361f740cf82c29b6f0b14165829b039536d6387871316492d0629e8687089212bc2b8870113ba17443948b409b672acc4ff8a8c9a83350457e859514c536c60138449055136be2b781410ad127ee14e85410fb9011602285f313f536b6405880d158936ae03e82431b5308dc3814d418b22167452f4c75816603e2605c98b0b2226fa4fbc013053a27da511c80d171e20743898a9a943f1b5423986dc94372a642c88a94942f0d74406871313fe308440f42a9855200cc01a82ea942717445038a0f809e046a505c037006a1b722bec57d05a9281e38089dd0e91280e35a89d7833a275a4ffc1b9179d) (ReplayFast.packedGroup 6 0x1c4c4ec8049137a2f3e6108bce80931d8447c87f7078e216442f886700913cbe2c485ad004a273c0058009000e1c444c68f2d8bfe302a776c68d0eea3bb2795c77110b13ca643088589e4f05740684f0b83ce09b47854f258826103c3d688748b0314d431185809e47147c3d84f219022188c41f4f1f90c2216a6e8c5350c321602010c0211ba13c760058009000e3b8e77187fc9e37172c78cc5070e013c5e3bb863910bd052e0a4814b107d3a7e42f879b10b5274e18f80d0832b09ac0f3402784ee0d946a84025832a274c01280270dc231ba308c31f030a103a0cac00b0012001c4b8819516c901be434806e832b008417b830f1d3d06460be866a80df0ef442c404b832a064415840498042012402586110b7618ec31c8f0700dd3c561bd82c89d9320247644f019e02260a789c5dd101620821b1c52f0bba15520dac36303693c461e4834a9e1f086c1a94f0d8b123392785c2650e053c2613783d89e0f086c1e483529e0b1d3c6874f0382ae0352780c595137d3af675e881e9dff079436e4efd8a7a15c277dc5e510393be616383eb87d60b224ddc41f0931195617e865491f323e44dd4eeb8fa6215a47cc7e71dd61ffa1b5c88b11f20daa77bc63b0b953bd63f88ef3860a1ffa777c37506953bae01082f705fa3a7e6e889b898e71d3433f888e9397098c03e49c390ca31ca4d8c86310ad189619e821e80471f541db886b0c62216a010c00b0012001c0108ee31385008677789cb0012002c0038e9f132e0bdc01180211362264414b8eeb130a1ff418886249363002400580071d3e265c17b802300421f9c18387fd0c4b26c42c486249de321c44184e9f80160024003830d06063a7a777ceeb0ffa002c00480070fb6009c01185890b2e15bc4d14eed84361c0a775c00b0012001c771c7e5137d3b7e1d282d09387002c00480070fb6009c01188010b1215bc76089c299e3204c6784ed5861e26d2763c16702c20d3a5adc63516b53b062c689be93cf09dc4f34b7b8cfe2dea74fc991052e26e2749c7130031395645789929c8b13fc2e84df982b6062a6d3c7d5058a0b0c4178831015e091c6d34db1862e2f6a5bdc74d16f532e6395872900a513de027804d0e8d10be21784f70509116622b845916ed31ae1c5838d00a52f2e417882d07160e345e54c1d884e0a12522c34d04760d4a4aec1550cd51f2e1b2830903721f2a276c6750fae13b434d49578cf21d3c34d88d79972254c4ba48d58cf23b5416943698a2236c44904367903e20741b48367098a3b1a3e5c95511be1a743e582b0918f056c0c348a3863a3502323c3c7069510f625e843c89870d2440c8ac6883b3b5434d4257948a003c006898a83db1a3472a41bd900e1c4c33b87e90ea206f441e825703da1aec4ab8c1d12be226400f84c712a626544bb8bc9103e3b443c7812f0462228c1ef88d704f207cc5b241ed8ea21fa440381bd107619dc38984ef03da25dc4ba8955132a1a6c40e841d0986244c22d85790ff9130e263890b087a153c3fe41ed900e1d443f481bd107613bc017883d04ae054c33b87131da21e34453888d123e245c0f6869b1776266c40e84c50c8e14420f6c4ef083a130c22d861d0a2106f63a88677100e1c4c4d389a51352255444c899512f22f2434d8bdd1a9a07b440e881f1da21e3c1188191098e093c097888511462354463827918d606f212bc7510e26095c1288d4d12ba1e3a5ffc32118712f1e3bd885e973715b42b7814317fd28ae7078bc6942719fc5cd49378d561ab426f48b98fb237e241cc00f002200ca3adc5a70b422972312c18501fd16be312875a8b5b008c013857289db10e42b444e58a4a19ca1d1c28108290aa629785b283770a043db41978bfe20c2063ce3b1c8a3a8c54380c7055206ec0cb42b78c4629ea0dfc58d1ccd065e53c89b314520d74409828f0c86065c41f8617037e264c4788335020229ec3118beb14f906fe4f489b314520d74409881f0b5a1c4c2728a7c832f0d7414789a7134a237c4ca88f3171e207c3418333066a1c5c38981271116228c74588b7118e16bc4618197037e0ac415b83111dbd031e06382a91072185c1d18a7706ba204c617831114a629ec3118a7d1d86061454385eb0cd6142c2768cc28b3f266c4bc878c89db2a1c38984e59d262a02063c0c70553162440083110b4e294a063c0c703771ff42c68a7a818f2a1c617831105ee0ea453983ab075a0e6c4f489b31452206c4098643065629e40638999132625545f1883b19661d2c3a88753150a2a0c446893709ca2a043fe859f03760aa453e853509d90aa62f582a883772a1c540871313d228a4409883b0ea63a7c4858a79075229cc1cd89b310360cac2ea82a914fa3b8c2ef81bb1a9d0aa6543883b0ea22a0c3fc82a889cb26d45158ec1074218042fe872b00a5031e53c8a87185e0c4452982f706ba204c5c7881f0d061c5c389870f15022a145098a7b1dd6204c41d89a912f2269449c89a712660e8c1d583a9075a27a44d98a290bc2221445c88d504f23b8c29a879109ca138c2c385b5020e031a775ca791d2629f2509c5d5075229cc1cd89e9136628a419587510ea62a0c77187f9142629f2774ca7914f63b9e2c6880091eb090403e45ad8c4e18941ae8813051e2e3c34185ad0bbe178419a888511ea2dd44d58ece9dcb1c4c3c64ee38bbe)))) (q (q (ReplayFast.packedGroup 6 0x3e8e30e8cb29f431fdc14f83c705d93e7e00980b69f3b1f945c64f9b86ba207a7ccc7f50fb93bce3f38ef29f2f06740e54f9586f620d27c9c5a50ad933d610e8702808f33d402347cb8f9626645be87bd0ffd3e463b08869076e21627c7c59d19153e364328c309f170a3416a4c518fea1d9c6284f89802a02da7c3c52d115d3e16669883c9f07178c68b4f8183960b0a7bfc6770d793b7e0e781aa92cf1c4433c8c990d3a0d540d682c291db066c0e542ff85fe1fb41d2867703ae1af44b3896311da26a476f87c910793df643c87b69ef71c844164f79843e3dde3c387029eeb004c08d4f738fd21ff2713c2ef1c4e0baa630c7f718c13dc60d083529813150c3ee492f925e2f8c60448a98a8a22a27b7c1c505913db64068359103d13ce05c82c889cf139c279878c972b0e945ca4f6b895e172a7b4c2c7011234ca7b3c86f186110c621882849daf218c4184ec582320d4251fc7110d39011e5c58047147d307e3f08ed68a273b1428948918e26224251dc70f183d289e21584528db704642e8407b92a624c203cc0ff01fa022406a40618fa21b6a02fc7f90fb9011e3f2804680bb02cc2b6404780f601e402f805d00c21ffc3fe82f70b1a165451d8a2701fe02cc0238a2e9ecb122c60e848c9ec71ca422387010a0a10da7b0c3b11ebe04cc5c24f5f86360b127aec37b05320d2a795c7f51e5515f63f987cd0af93d6e5538ad31c9a2b320cac2f1032a0bba7acc7e91a1d3d5e10e87069e9f0b1c161813f1e9d3d5614c82c31ea70ddc1bc80529ea30a6c34582c705861ac4359813f09b63d3e1248052975b1a543788247175a1d02766c2a5054e2642128c2511d993d3640e88210e2e0d8444d4f4b8faa0d341a981430476014a703c353026a381a7a4c68b0d693d1e2a28543132114ee26e814300a514e629c853a9e8b0a6479c4f439e86181469d8c2706fa20ba7a1c831105a0dfc6134f4197120e344184f3f8a4e16843344f3d8782216a79dc8650efa0efc42c4a339466003c006801113213a0e344868b1321192e3258e831041192e4cf88970c953ce605982c4803f149c4398672803b007c00e86a09e6b1fe436a8f350da53cde3fc86e30ebe07b436a8f3588c2078401b4e458a7a391463e4f338126370a798ca27001e004400689829e5f1f6c3e982ed05e2058c068442f891a10bc2444f2d827e02da78ec85b1b860bd25e5c8191275001e0038bca9457001c5154c6b800e31aa41cc00710712fe60038bf89973001c65c4e5b800e396a716c0071c592e6e0038b9a87ab001c1ea4e7d800e39f2731c0071cc5395e0038e569c27001c7094065800e01926e5c0071b9537f60038dfc808b001c0224063800e018a019c0070065019e0038066806b001c01a4037800e00da505c007141534f60038d3c8e6b001c39a4d3b800e34ea3a0c0070e8135fe0038d7e9a67001c6994c7b800e31ea638c00718e1309e0038c2697ef001c5fb4c67800e319a4e3c007138d2fa60038be898db001c6364bab800e2eaa5b3c00716cd2f160038bc480a7001c0294ba7800e2e9a5c4c00717113c060a18137069d3b8e408862310753b562d280b69d832614714ce3112e1369e2d280f69b0b133c258462584761892625c135023530866058ee298231d2c36e494590da20b247cc007006a00cc47c8871128a304414b82f10ff226046058c8a982323e44388bc9932227866058c9712e1276611c821e928b23e4438898b05ee0c846c9898291fb08e416448f9800e23e44a2838500ca20bc121807c91f30e14418800711f20e140318035006623f44ec841917920a5c17882c51b4e27825e4c007070a276420c88fd11f2396c4a28063132220bc5fc84dd0e86091c165897113c206140598b45192d27860c485ff0171276617b831b1896264247cc007070a23f402689d908320c6c4c887e7186234ec69e88f893b30e1409e8830928b0e144378945139f1ce4417494590de0e144a28830939304e420a4945800e251418d89910fce0c844c182f711fa34ec6c2898a937b04f40c4494591fa21bc1c28945050220bc0038c270e6236dc0a08830928b001c4378385182210622d6c00711fa1c9c3978b89071a25142d689c90282072c16445ad800e251447e8b89071a00d401b89cf106216b44cb89bd0ffe2d943ef89810d1a1dc436e49cf800e251447e8b89071a1cbc3048d3b0282268c4c582c50b2e32424e4c00711fa2e241c68945106216b44cb89bd185e26224dec2f7062a0b1405789828b5b21942d649b98d1a1fd436e4945800e23f45c4838d052e26443f38945106226e42d689b493730a5c4c887e710ca26d65b98996928b001c47e8b890e5e182469d88f9934633044c545ad931223f400587e10363302c3fe400b800e002a06ec8631059009629386e3090d00265e489c9001100860ea82530d79002e4388e28801306c45c9400791f2002c00480071e3a00944dc8021063a3c02010c025004226e2012ced51e3a002c00480071d820092024c0dd07d10096003800900163c744d189bd131a16242d689d90bd6251440585d5004a273c024881d133225544da81b90d3a1efc3ff4049804a273c02481b913690126003800b0012268c78e85890b5a3cbc4c389bd131a012461789e093b3002c0048007181526f62c485ad001600240038f2c8093175401289cf1036) (ReplayFast.packedGroup 6 0xec4449503b862629ea7a2c2f7033630e4449ca7b06262b5a08fc2f706060c1c56b8a5f06de3d1204bc5a50ad2112c2b686d7012e110c4c280b1023e046c6f083d500d6172c69186951712084c38188931f522a943b89039953a286c64548938b4a218c55287e111252d3e108834a912717fc04b85690ada2d3c21c8443089602c436b8a9b130a40e47ff837d042220d4418834b184e2e24431839b15422a7c5528c95101e1d3c44950399bc23f1408d81550cd611e481bccfb01f9025e04b853aa06b0bdc1638e18a0671d8c3b2800ca06340c4349869512e140c6380870704d21d8c6c14bdf8b5236b45ef453b814e3e4a023c0470a753d2e0238f4a9e9f011c7a74f55808e3d527a1c0471e853d460238f509387011c4e1400b808e002a003c047000d28ae0238a2a98d7011c6354839808e20e25fcc04717f132e60238cb89c5b011c7164b9b808e2e6a1eac04707a939f60238e7c9caf011c72b4e13808e384a6fec0471bf9003e023800e801b011c0064011808e004269ec0471a791cd602387349a77011c69d4741808e1d026bfc0471afd34860238d2098f7011c63d4c71808e31c2613c047184d2fde0238bf698cf011c63349c7808e271a5f4c04717d131b60238c6c9757011c5d54bc3808e2f0a5b3c04716cd2f160238bc49747011c5d14053808e014a5d3c047174d2e260238b8886d708d41b544c985620ad434f812b0992227a817c6e30ed240b62318060a057011c6ee800d0022003c01b8060a05319dc34d5027808e17dc2f98052a04b0c345b25023863a40860599016947f19e451f49eb8f8627aa80fc247059140760238d3d0e89406e584858d19ca322c55e87f9166540663e887d320093d4e0238f52a02f011c79c82c7145640461228143072936de12482470595144e05783211b6d05b6327816d0a253d8e0238b890e053a1e023854300a62eac25185ca9b07011c0088e8689e3011c3fc82f10db23d8c36a43df8b12322c56f836d96022f6c1898a8285f704dc7e242d1956a3424558422f82ce360a010c2fb03ae1fc433b81b90d3e25444ad8bcd1722234c4718f7f0d7e0b4416a802103ee0ac415a84f102a208bc1ef812b114e0db2804c7d50fb21b646dd826d03c938ae2d0856c8f93011c2fe860100a51f1e2f985d081831f243e3861d018120ae4158b3f10162c52415c80710222c4a302c0471e824044393882b17121cbc09b81410c0a0a641a882c9043a072a302c0471c563d048088b890c122b043029009158d404e383870104d2087a808c0471c5620bc1bd8f41071634ec56390071c2e2b4c69e8ac120223cac6848acaa023011c715882f06f63d048038e1715a60e2c69d8ac71a7a31ac268900d0ee22b2c6848ac09cb7011c007800d0022253a715c0471e82401c1958e2b1032396c1c58c6b105634f469d84d115d62c2c809900d0ee24042806c701201a1c1280ac7d110a21c02809c8191c563cac808cd09161d403e02387611bfa1c1442c900d8d2a402e133821e9cb7011c40c8f41200e396c3028b0b0c122bac804c7bd1981401e02385f90bf631ac72d4f41808e3d044165005808e113c5a786af0d6636bc26e824700a5400e00b84ab0441400602384a700a617c408585cc9fff0a9c15289849ffb00540684ffb8efa217a7e2c15d1f893fe609c81869fef1b7c36a4ff58bba345a7f9c6e10da93fc608883509fdf165454a4fed8eae2a7a2a4c5490d3d3fae1838a8c9fd3059c0af85cc9fcf1f9c5b94fe5879e0f345174fe3830a19c25f7cb4917dd3f863b688569fbf0f041df8a2e9fbb0a0420c4fdb82c6026201cc04700713f660de8aa09faf08dc1414fd584021bb2678ccf1188a3db27e9c1e30da933464048cd11a313f46122834a975b011c25784a7022204640298bad00c90bfe3ab82fe9f9f077c0d54ddb8cf2376a7e6ca8f05222a327e5c4d10965395672a881c9b6736cc5394fc982c60f427e3c5d30b9604dc08d4fc5811e046a7e1c047001a20e26bccd7915da17745854fc189ea133403f4fbf8726174c2e5813709b21852737ce6f19993ef61e68fb89f771ddc42b4fb98ef221627dbc26f0f053ed6023800f002200344c64f6382c62e8a731c26d1bbb011c7314ca3806a00cc17a49578e1a255a5cac3131b2529263498b9486030c0452446e98dd237723c0c59d1f691dfe3f48ca28daf011c099805280c3018436b460f8efe01b43c0460b8c16013c307436980ee0da2639c7f118e528ee4048a3a88b300bc22c40c78556031a116c80d04593a3e4068e8e972b12747b1492f8fd624ba524c7eb1729230603988c091d71fcc47549d193a229225c0c81317013ed618a88049f471fac7d146558fc220ea184c7e70ca906d618481b48d0720343414db18b2a36c22edc8190bb537ee2838dfa994719fc6514f9b901a3e6a79bc68d1e6d3d663ab8f58995f16346574f218fd63c822c0c7eb0b0116be40885ae837f1f940df4dff8d2237fa6eac8131ba9352e4098d4a9eaf1a547ab49b98ee226e221ec41f0879191e14f86469c831a247204e7784ca39da312c1a70c4927660ce89d89f67011c007800d002226027d8c047001e0034008899698b331647d74f27811e3c9a7d7c047001a00440078a0a9f5b029c04c4c15808e3052731c00f1cc53eae1ba88309f531f8471d4fa7854a1f727d2cc4f145d)) (q (ReplayFast.packedGroup 6 0x267c44b88f10a8214fc4df81e1031e08144338b0507122c1c56b811f15860d643e987d70c9623544d748f186b21d2c711870f1aa209dc53d48d58fa61f6c17685410fae3cd436e885f08da19646e180e30ae5192e0f0884b079e1b7423189e6840b063c56b903b0712150429f89bf0fae21f43ff87e31a8a2354580418f95ae40ec1c48b07023e150429f89bf0a7a1f4c29587d7031e08142adcb651601081657d8ad715860d6457e8bdf1326241c47885d9103228f450089c50d72081442d8857073609bc711877b001e0f3c5568d450522192c724420595ae2b0c57d82050c7a01b43bd850310b21b740f083d0840b185c35c8819147a28044e2816502ce21644d78e23155a0814148839d0665063e56b903b07122c1c08f8ac306b214f457d88190a8214fc4df87d3031e1c2c40f899f112e156c4e18b05191231fc5b28b030c6a2c04795863713cd270e81d85410a7e26fc3ff87e31a8a2c043eb88d583c231422adc5410a7e26fc3ed87d70f921584123823d049206ac1648a95061a387a0c7c389160e2b5c08f8ac306b214f457d88190a8214fc4df818f147a28044e2852b11aa2c0c4e185d51042264c483855b0c2e18d431b85b30b62003c0828107092a125c1268b768ab7047c561853d15f620641c48b0715ae150429f89bf138625cc2ad86010bfa1f6c3e9885b10ae09bc1e7800f0ef613ec5808671204a061c8118a9493872b5c46a8b030fa632245828e4310b6215c137876d1386003a721c6350c6e003c3b78859079a25ca644cad706b21f4c6bd899f112e31fc31a8637001e279c8278b0120762d924f3c00f079a2ab44f38a7a98ff2b5c42d885704de270c007877b09f60f7c33449c3879e05645568f0d0cd923563e988d50ef21ddc007863710b60f3c4b9cfe7155923563eb8eeb0e0618d431b86098432003a2afc5ff01b90e263ed855f12e62b5c1c48385059202cc2b088311f1a21c45848d4118750e2654a903d023e2b0c54a828f12e62b5c2af8609160a0e2457f853d15f620642a0853f137e1f6c3e9852b0fae30bc58488651c5a2c0c5b28b011e76270c0d581e11a8a235453d49c384460e1c11e882e92e7270c5848973208e2a524b9c9c31612157c4b98c2e9387157c1c48aff0c122c1429e8afb023e2b0c40c85410a7e26fc4e18a9512e61ffc3f18d45160207844028c890166158479782bf18fd32262c487db1c060b241638d3d18d6228c2b984db01b925ce3ed8972938726fc3ed87d7061a387c0d587ff061a387c4e181b914f5270e3f18b011a8a1efc1008357051e1f4c3eb8c8911c2236c5dd88f10d3a0ccc386839b1606388c78e89af0432217c0b28fae8abf0e2457f8609160a047c56185410a7e26fc3eb81ad033a270c54a855f15ae0c3464488e117761ffc5b28c2f0f7e2c2434e870b0e1a2c0c71187028abf270c7218d3d0bfe0e1c123882f10ca157a721c9c30712390c7d4883110ca41427d4c245039d390e81f89c38a8214fc4df87db038234f453d89c315ae3e341c28b09185e0bdc18b8f3914bd270e2a0853f137e29ec0e08d3d0626270c58487ff100a35142c48c7f18d60b046ecc44b0ae531fe3ed883110c635044518f3893870c4c617460997ee2b5c6ec8737184e182463f8a9518d620c443089c298ff0e2457f8dd90e421ce43858bf715ae047c2a0853f137e2b0c1868b030cf2387c72181ad18fe3222721c7db0fae06ac1118e0104ce390c8238b089c871f4c7944dd997ee2b5c2a0853f137e1f6c3eb8dd91a7a15847018a95061a411c5848ca5047609140d58e1f8ffe1f8c6a281e11601380e3ed81c107160b226eccbf715ae24144e1cb090fc2314c53d497385ee0c544b6c2c70166297a2afcfa916110e262a0853f137e0e240e28a9514f60c3c3eb87d30fb6157c5b283a11601157e0e28a9514f60c3c0cd86ab16ca2c0436a86d91c861f846a28b0917860f3c4d782ed02ca03344e18328871314f457d811f1586206451e8a01138a14ac7018a95051e0e242af870b0e621cec39e8b050e4e40745818e1f10622c043f1874d0cfe409445788c315ae25cc49e896d10e221943c68c8b0dda2bf46ec864d0409387e1c4855f0e7a380c08f85410a7e26fc3ed87d30fae387c0d5904983c22e9670c8ba49c3f068470f82228abf1f5c41a855f0d69387e7008ff28713047c7018a950a8214fc4df87db0fae4124026838915ae0c3470f8727104e4094580904b0356088c133904f20a330bc584504f8fa641363be8858a0970c340f08ba49c3f1f5c70f50498fae2fe470f5047861a30ba701d04707160e3470150478fb60b24823856117f220d2823c7db016a0b22822c37306e2014a821c6e118b1410641a8f4386fe0df40294e038fae014c5fc8e029c0f21b47a14ba59a8a1ffa08fc11f0a8214fc4df853d0fb61f4c3ff88050f7a1efc3f087e31a8a16245848b01078e26bc0f08e071e3a3f0c0b2815d02ae033460c83531a822e9411d8a950f92356c7a94f1d8fa61f5c3bd885f0a061b72703c3c7042e3fec7038646978f1f4c31a8bc6974b0f1c7d0889315ae350478e8dc301a2218c433885f02ba2c1c582874b1c460d4c1b2870f04022e9440f4893863e35044358f1c823f224c55682fd023e2a52449c893207f2a5481ec30f14f53d161d882ec91270bdc2a0853f137e1f6c3e98f4505da) (q (ReplayFast.packedGroup 6 0x250423186350ef6190c40285890b362ba42f4851b1b7e370408f85a90a122ecc25b48bf8ef609cc13b8b0510ce147c37187b8917b1c3c228c2771aa107f6008800d001e26fa024c2970fbe080c17782f705ea074461280e50fca192c72181e31bba1dec31a8c7f10ba1144561886310ce2c0c52f8ad714f62c1c582870f06b209dc7b68999133e234444b81fd00922012325c203184a03943f28a5f15fa1e0456b425997f60cd42ea82588c1726545ef44518eee217a219c05308a215a2171c6d503c63162101c2e301ca1f9452f843315ae080c1e6860a840703943f28a5f08662b5c18a82e301a2024c04487e31602387c3df87df0f7a29ec3258b070f022bf445e88591a0e1974433865915fe2c1444884390ad6080a45ec63115f617542ee8e2b15d1192e52f885910c62e5457e460b9f8618d43c08afc88670b8c07287e50fc62c0452f82970fbe0c6c53d8fa9062e3f0c31a81ae883708fc03e42e388361f7c3f287e31602039406880890026387c14b82e30d0a217c16d89f285c7387c36e82e310bd106e3ef87e50fc62c04231864b1f85080e574859b100906be6a0880481cb0a5c3ef831d19fa36647218433019a387c7d4883901ca019c0f0869108c61b720ccc5a30f9215b20b8c1c5058d039621980cd1b321f7c14b831d19fa390c7d488391c3e1f946448ac301ae106c34784650c161b7404d80b301ca03840e882e314f605c456b83131e6a1f9453d83130fbe11943478e491e1905c63ef83dd10be1f9457484e1140228f44e287c30f821efc3de86170c6a18e457e8b4515f6175c2aa8925124e2254483894b0552176c2d8864f0ca2041408384bb02e222f445f891910fe221424d8203035e06627d4c1e31c830f34176460b9c8633f421980cd0c16387e3bd877d1f85182e721868f086633f43ef86dd05c6217c14b831d19fa390c21980cd0fbe36ec34786dd05c6078c6cc88391c3e005c27f860b1c8227ca305c6390c6a13fc27c829718b6005c3058f2f858e0b144f989370259387e3f28a7b0d1e1f7c56b8f2f1c3e3e863ef885e9c3f0c4c79a44339c86366467e831d052e1f7c17882ef03c607841e78035182a1a3c3bd84331c3d3cd631a8f0c9e5f047c3ee4ed790fa215a219ccfd184a1f943ef8e43063a0a5c1788d9903c200d417783cf182a119456b8a7b06261dec0598ed708663c3431a851b0a113c365a288049daf1f7c721831d052e0bc46cc81e1006a1a3c3ee4e8f838e3d3c35a4e49a086146c28483930909390e3f187e5160136663f187e516021f7c18e829701960bc41778cfd079e30541e680a500261dec6cc87d71c3f410c4f94d99814a0c7400982971a0e27ca67ec7e10fca2c22644c7e30fc21f943ef8b09063a0a5c1e38fa105de03340658b0103c607846ee803308ca1dec3478c7f1b1236ec31c863509fe32241bb836f06f20dec08e887d06a637241104c89863a191c60c811d009a02bc11082cb0e021aac0e54c7f878e217a609c6332001304614e829b13112fce12f807c92871c1438081a9043d240e18f8c008fcf02bc162454d8fc214e65c68afe85ab01b40358053023a12b411982870e7e092a119c7ad0f46092a096c3830702014a041c0830b99036629e8c7d0107172c08884a700a5012e146836505f2240c46f82b3056224044ca88e9112e28344e68a4716fa2f9c11984cb025a227c02188b512861f9c3e7854d0106028c6728d8d01b217a416a804b0a712f961f18c1305612dde2ff8ed694571f8c3f38ab493ff279c52d830314ad279e18a83071551231e33988c70cd1270e40b8815158925b6417882d0c0e31aa46ac2d317ca27fa449c23b0445192e1e68ffa8a331d5c67e8c9c871320c4416873718d5063e0e286b4823f063c5848c2f031e2c243f087fd040a2ab481d8ad711260ee42a0853f137e0eec007839b05ee192c582818f16121f8429e8afb023e2b0c40c87db0b120e244c98be317e620fc57e861710e6147c33486710ac206141f78a5f058a0c447f74389840a2ab481d8ad711260ee42a0853f137e0eec007839b0c962c140c78b090fc20e24583811f158614f457d8519152a0c447478b8f14be2bf42ea88730a3e366228cc205155a40ec56b88930772150429f89bf0776003c17b864b160a0e24583853d15f6047c56188190fb61f4c46a8f2f1e720d5469c83ef145620845ef85190baa19cc57e48d585ee150429f89bf0fb6066c1638a7b01660c5c52f4893840a2ab417b85410a7e26fc3ed87d31125192e0c78b09185e40ec56b878b031e2c243f0811f1586150429f89bf0fb61f4c17b8205155a192c17683bb0772003c46a88f1818e2a5246ac7d30fb60bb41cd85411e5e063c5848389160e14f457d811f1586206429f89bf0fae3ce40598355058e071457f81bd0e262c0440f899317c6118c6088bb48c970bdc0c78b090fc2047c56185410a7e26fc3ed819b14f6031c18b896d1529063e2a0853f137e1f6c3e9818f0c960bdc1028aad077a224e17682ef14f60c3c18b8a9514be02cc16f464b8ffe20145b28d4516020ef40f0889305d908161828a7a831f2b5c81d8b6515ae40ec3ff864b1602063c1028867160a0e245838ad7023e2b0c1ac853d15f6206440f870b0e260e8457f464b87122c1c56b903b100a16245808d45031e08144338b05023e2b0c29e8afb1032) (ReplayFast.packedGroup 6 0x15fa129c5a11911093614a88ae8453164455641f78ee2217a0dac7d9058d05ce3428efe82db3864402414993fe2012094c1031c5d036e1898e4e804f009c6a240498dc60182013c7e50f861f043ef87bd009233f47218a95138a28f453d830f004e1e2c3b380db0c2e01bc56b8129029221644308867160e2bf41b2817315fe1b7c36a86d303c6140c0fe863b15f617645f389991326267446f8907129a06d415985b103ee193c25d84e302d907de2c48b45023e40120b9c7e500922a543ef8cfd004e390c3b3806f15ae29ec06d8129029221644308b0706ca219c18787bf0f7a06e44f587cb11c2237c3888bbb13322c0c34f8805104210e42c48d41168a175479b811f014e15aa0a4c767079a0f3c0fe85031bed04a63f28049152a29ec721868515fe06e43468b0301b633f401387670fbe0c3c3df81290f961a74583895b10c2238c42c89ef078e2b0a094c7c30fbe1c2c3888b0710c2329442c835507360f341e78be503fa09cc27c87b681b733f472180270ece1f7c3f28a7b00922a54187885719d621a45838ad701b61a343428b0315fe1c443e540db8fca33f472180270ece1f7c42f83cd079e07f442b886715fa21a456b8c7f158633ac5838a7b00922a5418780db15fe06e43e58711179e1c2c58185d91b222bea06dc7df1c8633f4013876710be0f341e79042804f1f7c3f28cfd1c8629ec0248a95061e1f0c582835b004e217c63f839b079a0ef41e78ac315ae0d5c13b8be503722bfc051c6852085009e013835b0fca2c147218cfd00921f7c051870b01b62bfc389870d160e2c0c34687030e0213fc094863d03fa12bc0f183cd1e76086403282a305ea0bb4095c0cb065104a672187e501462c1406d8aff0e1a2c0c346835b0e161c043898b0700922a5453d81b9061e33f43ef83cf0c76059442c8afb135e219456b8277025207dc0e886dd05ea10b41518a0a8253390c3f280a3160a036c57f870d16061a341ad870b0e02123c38a8049152a29ec0dc8617004e2bf41878a3d138a1f0c3e087bf0f7a233c4a988dd12721a7c15a82b1099216c42da88051b26153c09588b51d09036e7218685004e0d6c3ef86e10daa07842ed40a38c2e1f9453d8049152a0c3c06d8b070146201206dc14913321f940138afd19fa012454a80db0251028e3f28049152a29ec7218589004e2d1408f8c8915fe06e418787c3160a1efc34e895b11c60ac41aa82b50256026c4698afd0b3a2d0c0a48977127a33f45008a3d138a1f043de88a10ada2bec2ea8d3d0b6216cc1148101010230640518ac3116622dc082888b0a1a124412988a68293009c3f28a7b1c86012454a830f0f7e25544028589168a047c6448aff03721a72094c7bd1f36207c6b18ac306aa2bec14f822f0c7207f206dc81b004e0d6c3f28a7b0fbe33f47218049152a0c3c1e6885910fa20141e681e31a820c7c7d487190fb20a8c45f8a0a804f0d6c3f28a7b160a1f7c67e8e4300922a541878a01147a1f0c3de86430fc60ccc31a81fd049a078c1e6885910c621ac5838ad706ca09dc46a8b7d004e3af44cd899f12f2225c4028d1507c60fa4274812901b605240b948d58e1e1c4c5818aff0d1a3fca199c7c30fbe1ef442b885f18fe26c4435839b15862c1c56b8e47142e0d744808aff132a23cc3428b7d1af60ccc3858ea116051f8e1e7863710bd0d6e3f28a7b160a012454a8e4319fa1f8c3ef87bd0e961dec3be8e2303fa0f3c1ad885b11aa218c4358b0715ae1c3c01348d58fca2c141ad8cfd1c861df43bd81fd0fc6388c53d87df00922a5418788d70a522c1c40285891a822d14698811f053e322456188d515fd322634286e12009235e3ef8cfd0fca390c3be877b03fa0f3c58287e31c461d2c53d8049152a2b5c1698aff0bb60a840f089af05da033419442d385a61c3446b45db9912390a1adccfd0fca390c3be877b03fa0f3c0a387710fc6388c3a58a7b00922a545008a3d138a1f0430b863b0c6e059457d8afd135e176c561835b15fe322634286e11911176e0b0829f06a608bc11d822086b70b4c386895112b6254c48388e312ea176c1ad850c99131f9453d8049152a0c3c728844f1e19316601a82f497670a84031494b8ede3ca24a0c3cd079e004205bc56f1b5e02da45fc77d08c21b723f0c77b2059192e64882f0845b055c11645e987620d32265c2610f6d01263f087e500922c22116c1670a0e09bc0b7c00d002226220abc50702ce09bc00741278776305414b831b07723f0c17840e58eea1dcc7e1404980920f3c07287e50fbe297c53d8127160e055c31b8afd062e364a0abca5f062e216c43181ae824f01241e787e50fc62c0407282970fbe049c56b8bf1063605940ab82ed02de0e0411684b78ece21a442e422d8fca297c53d831717e6105c43581ae840712bc809416f8826103c4348bf3047e0b0a093c7e500920f3c53d80e514be0a5c3de8203024e185c0b086370c76350457e8afb02de1764328894b132a2fec4108ac306aa3032101c7e50fc62c043df87bd0e961d9c7118b050e1e09dc6a8878f06aa0d644ba8ac312d63f541a5412780920f3c7d0404981ca0a5c3f187e50f861f7c3de8203184a01241cd83c7079a192c52f89c5160228f456b8ac303fa0c543bd8635007229ec4d88b0706b222fc1f18901132a23cc5fd8f6d045a0cd426581271116))))) (q (q (q (ReplayFast.packedGroup 6 0x174431785070fae14ac3e9900d195a305c65ac83507e220b21f3c6390b9d0b961c986e31a4a173c31782d58d962e0a025c06d054a012c1f38e450a7a0d1c16a868b0d5a1b7c0d587dd05ca07aa616c69f0dd22a7c0dc8a848d9730b43658b0885ab0f9c722833b05aa012c6a2862f09f2141c1a3853d054a32d41d88d4707e6358c79c8e529c9f201c4078b3687e70fdc1f987b6996b20d4036828300a211ec3718cb49c8f0c8479c4e2f9c1a201216ac04b07ce391419d88351a8a04441a3853d0026172c24f850109ea014c23d86e31c5e19a443982d50382390e0138e371c3630ba717ccb500a5388e1d88e529c3f35046a14cb5906a0a942b68e1f07620a043fd8cb50495387e43c87b7047e36bc3658e3501663d546a08c909b5f24943274d99964a1d5c5914d459c8a044429e806b002e18e4692849f09ea11ec23e8d451b27219c3344d45878e014c1db818b1a89358e6a08df29a8b15b466380791d4e07047aa43e780961b941f34d439c3620121f3ccfd002e012c1c9845309aa11ec1f3879b0cd22f3a692c6390eda0f9a68ac5cb19fb18bc5e7428385063df2652c7dd03560b943fd4c959516312644a8aa4987b01b403582c3059202e45ff831d07b100865948a1d149e2cc45448abb15460a340104c11967e2c1c30e8b1e97fb2c6430e8b0093d72cf4582861d163922fe0f581aa8d971fa46a143f99a4a2c9433f8b2286cf201c4048b3880970d9c22783670d5a1a2c02582a508720fe428184ff0c5e141c7ab85570d96305c29587dd117e1742365c68b0d961f4c36e81e1142d1b2e15287dd0ba21b2c1a381aa87f30d9c356868b009610e4608847b08da11dc37083f9095a2ff429589eb182f2d1460b8b3f1ee62cc260bcb45182e1ff4616c7ef1a852ff615287dd0b9a22fe3fd834705ca06aa1fccf570c1e14221b3c04b06ce391445f85c709ea11ec1fc89eb8cd219ac1fe89ea87f30d9c29e8e45068e0cec45f84fd093e0444029847b08fa140415286e70f7a0fe25d7caa3151222560138e3087f31a4444a8d4107f2066c36e89598fbe1fe472943f98d2201b4035824b03560a1c1f983f903c201e245fc3671c8a0cec41a8111068e14f4025806d08723d5c2e586170a0618bc283847b08fa112c0298c19054a1b9c6da861707361a4444a8d41117e06b40cd86dd0fbe2494403883f134e25543508b46924b3a5c59048bf8d22004c0d5824b03c20a1c1f983f91b7a03f244ac69118921a440d581e11be51ef634881c10fba1b2c0d54553907e30b434d4367809610e41c98f5708da30f43eb852b0fa60d9c30b85c50c5e141c2a98557906a20b41ba887a8aa730645a2892b00d61b9c152839b0dba06840f08351117e351c1b789250aa6178c5d743678872012c1c9801708a6014423d846d187a14ac3eb8f5709aa0a942708c110b9e0f9c1a3833b0e96183c36481ab039e0d9c334866b07fa21da1b3cb4506ce2cfc6d28b0686cf2d146da8c17192a155c4a8836717c62be46508aec8aaf377c3f58b8286cf25641b388950762351c2ab436792b22eec4a98895133625d42a98bfd0aae1e3476885e30f7a0d9c56d4c959b4a2cf261ec5cb0ba218bc2838347187a1b9a62ec7fb0fb930f65a28691187a31260cd86dd0fbe1ff22abc557013633ec1624c3d8d220a940d581e114c5306659d8b3f166e307c594492b95de2be45798c1f15e92496492892b17c62eec6ef8807107d298e6a38b828b332bfc5828c951605012e31c8c110095163e2cc858f14ba164c576458f8b16163c531459995fa2ba42cc8a5e982f2bf45748b05160628ee2f18a3a98232e6424f90409733173c19d88348097012c356868b0c720f1c152806d173213b40f581ab068e173c2e685011dd52f9e2c4864e979f2d143274b998d5a1a2c31c83b7078e0a94036887d08f611dc370844d0cd607ac0d583390422014c09c82c916fb009c71a46cd8d9a06aa025c63900960cec2e78e450725012e31c804b09da1b9a5a1c47b0cd2285e5a28df289db1fd460b404b8c72005c425804b07cf172c29e845309aa11b4284404b908e0edc43e8639078e0a94035839b093e12b427a83931c8a14f42d088b1068e1f743358ff90dae02cc348819f02d6092c13989ef0096009c5cc8ae4809736d4025880915c24094596404b8cea285c5dd84ed15ba2acc025830d07cd285e013899b0ffe2df417e8aa893df009c5468b490ffd27ae24f89cfa08221da4e3c63302b219aa4d8c2f705fa0bc4519493d822204fc1a848e38bd63cfc2d0852710e622c47fc866a91bf0134008800d006204f40a0814311be3f0c3ef87d510020bdc16280f5145e30f479848df802200340188fc30b1203dc798859b0b3a268c3e4898a91af014c2538dfc91ab3d4c7f848bf84d60f62459c15d011e0352445c8731fc51f9e2c68b088fcb0bdc3e5c0270ffd1f0e2a18f6a8f831c3c40480270e9a19fc35d86ed12d6257a3dfc8711d96271a0b7c00f02dd139643984e48f17135426c86728e2b19fc737464f804e1ff22edc3b9082d17661c589ce8a1b0a6478a44e98a7a391469185d089c7304416444c9804e31242b444bb8bea14f473e882d0e4e2fe409a813f1c8a1744691857087d31d8c3b28fc287c71edc12e8fd686b7014c09687e686af163455643338dc21e0a15ac52718b90ace29a86190b22) (ReplayFast.packedGroup 6 0xe4c7f78477009610e41f5849316fe0f6c1eb9079141e41d42e586170a0e3454839d067073641ca800d001125541ee14b8c5a9a2b21bc69983ed10652dfe1c98fef20ee283c5bf85ce89270e4c7f7846d09260f6c1eb9079141e41d468a507988ee0e4c2e885cf0fa61f6c2a185450066372c01a847b1ee60bc2249c39320ee10e45078492a0ef18e42e590758a861514033449387ce17442e78011001a30547da87d70a561f4c42a8631134626fc12b898712fe1b742c585e309261ba2507c011001a283c2294d3390de1eda1f5c0690726012c83483eb0b962dfc833861704c209bc0368477073610e469990739256009c800d00120e32e345845067a0ce204c4078acca0cf2b4c40b8b389a671edc436863e96ff213441643eb8726012c83485d10b9634cc8378b7f077201a423d806d08ee351c31f8f730dce01a41dc8f2f04d609bc23683eb0dba1f544f98e529ee70fdc8334f2f81163dca1f5c3b908ee0e4c3ec868f144e0194028808b0396394c1f58f2e96ff0e4c83485cb20de01a4135826f00da0bcc83683930ba211f423d85cb0c2e11dc236839b087221dc60c863f0ce604c40c3811b1f8a022c07d82dd063a1b9c36e8675004e2dfa837c631179d41b66fa8ad1102e2cda835c2910a5a31ca699c06908fa11ec130826f00da11dc21c87b7109a1b8c6999051a08618fa699c39b109a009c82882f316fa21e481f82970cc206b43ff82f720d603f44f9808b1a6541ae04780d11ee603fa834c5430a8a0192833c3f50ce5324e5948b3719262cea832c02715ee330458f504b95ee2e345834ddf9bbe2cfa2a6c54d15dd390e027805107292dfe6da8b7f107e269c4d28955132a1a6c40f8add06ca2a6a5bfcb2b154a2cf45738ddf16e22dfa5ccd04b157a1fc4599464b8382092a025cb990c9614f40258fa1001e0f0c1e483b320c2390c831c47b00b94186013905a9733012c3258fa11732003a6a8c70f1aa13e860b3815f18f92e665cc864b00d211ec7d0505f8306014a7d0c53d00263e8427450479b6a411c594505d957a357c5524b998d2a3fc2325c04b0c962e6434586ad1c9a413c007811702ce173c691821d0e061b843728786a09f0a941358edf842e06aa726c3c90796003a5ccc64b0096005c1cd843908a60e4c0288f5708da2e640b38157001e30541e48e4d1dbd411e59b870d16753b7e0b3800f07860f241d98217182a0a948238f95209e3b7a82dc9ff0ffd413e3eb8835067617425b9c02715ce2dcc55e504787363d5c0138367054a40fc0d681ab0fae174419d8e53207b1ffc17b82c2a077009c81e4e4d842e185c15286e31bfe1a4449587df0356073c0d68f9506ce3934800c83f1faf269c4aa8b8d0b3139365958b390cf241025cccf57054a0e6c5cc85cf0b96045c1a387d70fa6003c60a826f07660f240d58dff035a3f5a592ca8116462c945598f5912c239327ebcb4106cf0d9c8274b4187f21b2c81d869f0ffa25445f18bcd207a20fc4e38b8d0af22bcc3bf8af0938f29ec6298ad68c97005c009864b0fae1a942298393009e2d042e5464b809611dc23d90010d5a1b8422686e51fae348c7f8800f138e059c7f8800f02be17345a287d30fb6411c3c387030342192c179816d025a416664882c28c972d140b1864aa0af371c4098ad097fb20fc41e89eb0ea22ff2823cfd5142d3fc613782670e053f5e7eb904702ce003c60a826703560a6c1508ff10d96394a82aca8b154a0c3c829cb651665411e2e7810b001e305413381ab0fb6172a800c04b08da005c21c845307263fbc0278fd70026003c08d826f0b9e1c0480085d10fa637fc31f9047105a21b43735047835a0e6c82390519b8e413e7278b3ea0971fa43f68ab4a08f0fe4820903aa08721cc3db5041804e185c34f87fd12a22f8c41f87e78fce2be281fc3f90c2e1b2c81d869f12a22f8c41f903d9516314c573503b8d9640b629c8aeea003004c08d85cf1faa3fc63188a169faf3f5c7f7c16702be173a7ebc013001e305408d82670ba21f6c0d54fd5879e0f340074fa19ee615b27bec2a11d0a02d40e080529ee704cc08d4f6b9d4e088e5f3856c8097088c29e804b00d6004c722811b02663b2e23d856c83471fd436e81a30fb90b963ee81ab0fee07aa111c04b00da01ac17286ad0446127c256850109ea13fc23d86e10dca3b2c1ed83d705423a1479bce970cd20ff43354ecb9d9619a433580dd10d60f4415088bd1e6a3b5e76b8af11526409456a4ed7804e2e3476b4f3585860b2418e8ff8917b0d5479a8af315ea2bc453c8af715aa1d3440488bc9e6b009c79a87fd0b1a2b0c53d8b0716022c0c56b88170e9a22f279aca8715c62c142c6831317b53b2e5a28ecb106a31ac5ec8d429e5303ec07e813901753c5633f86bc9daf2c0456b902515293b2e16a8a169d7b2a2455d8ef516610b563fb83bd1dad088e02582e500d601b411183db0dc20a841eb86ad05aa18bc2268e851d2d3a865f488349d2f1b2c71d4e85825a39be18d82c29a8b2b0c2968ac085ab1b8403580130b9e046c098847b08ee19ac16a422385ca1ab4345804b00da01ac009863907ce172c08d87db009a04cc09a8131059211ec23684770dc219ac2848777044606ac0f583bd1a4b2d146a142e5809601b403583930026005c229804f02360f9c1eb83db08da014421c82e50b9e)) (q (ReplayFast.packedGroup 6 0x11ec23b8fb5137e26d44c487eb1b3a1c0c3468fb3037a00644b8907f046607348318db1130541fe79f90829b3b26fc4c487eb036219ac33483fd0f3621da4dac04b01ea283c45487c300ca019c7d08037006a0f1c1db89b9146628ac4da4c73941e03d402583931fde1b6c6ce8f7320fe141c639507f8e021c143eb83470ba13dce1378b6f00c936762e585cf0fae0d1c3834a0f941e113c07a8a0f0d4a3fc40258d9d1bf6059c0068c73804e31ca6cec0f5141e1a947f8804b0f8630f46648c5f8a8a36740064c3d82be018c2a285cc941f30f402580f5141e3e8429e8cb518be003483f8e4498bf30f402580f5141e3e8484b83d708f611f423b844300ce26240198dcb03fa3dcc3f587fd0b2a317c4c15097809603d45078fa1187a14f45c38011001a305401b89b91f6607f43f78cb50c62420e008900d801a06c265ac53d20fe173261ec04b01ea283c7d0853d00da09bc7f88b6f0fa21f64346806508f611dc29d856d1e5e31f461e863f0a7a15b4130826f196a0bcc82186e69eb7255434f87ff15660c1c5324cb5811202b413583b906520bc261ec53d0a760f343188d62941f0e4c7f7830b07d641d42e58dfb0a0e289c028900c87d70e4c50780110ba2114c3eb805120250c2e1378e15201903d61f580f5061620d41be837f089a014a185c3eb089e0c2a5bfcb99132226244c3801912e226045bf844792c23d62185c04b07d61ab407a830b213632d422383b1004e3d6c83590931dba150c00885d10c5e0cec0888345168a30f40b64edd93462e344df4a3b9152424c2e54447996a426c51d83d8861701b4133826120d2348c36d85d100ca0cec0888447061528ee7ad909b078628ec76e506b801a13fc36d4edd9dba350a51dc6a5053e1ab465a909b087211ec23b844d0dca3d4c7aa88771e6a0b743398a3b0fb91b6e2a286da9eb722a484985cb0a8633264d18f9d137d32d683783c9213622a4849802720ee31ce00884bb83fa2e344d140f581ea32d41f5844f097523c60968553853a332227ac55309ea2a522a9cd29018e2b346a28aa7159629d46398ace89eb2a845478a8d153e2a4c538906b153912ee25d909b09ea0f6c0368d23009641a407a83eb0d5a154c3ea85d11e5e3be45d2455389ea2e9402583eb01ea12ec27a855321360f6c0368d2320d21ab423d8477089a04b431f8f7305963cbc2e84553a1360f6c83486a50aa5162e5658f5b14e913d625d80f521360fac02583b911e21f4c3ea87df0ff23cdc84d86ad0b96162c27a48f181ea0ee484d804b11e23da60138f378ffa3b765a2862f002200346a3c1fd168716344d1498d8c5e2e0a4a7c7851f5d23c607a909b07d61ab402588f10fb6150c2a2858b004e268c01a8033130a0bc4640831f130523c61f586a50096154a27acd2309ea11ec79b458b9d0a0c6c2678db51e5e173a25dc0f507d6012c22783bf077a41b484d86a50b1612ec42988470b96348c27a8b428fe704b4164458b8a86151483a8f4703fa268c3f98b8d03f912ee84d84390aa61f7431c88550c620a2c5198011001a3ed47d7825703fa1fcc4c389811346162c2f1852d0cfe3b7465b40f587d6113c07a430b8496014a07ad09b01ea0f5c0368d23009641a417983eb0d5a0c2c3fc82dd0ba23cbc6da8e1b21310cd64788ac286172df407a804b21360f5c17983eb0d5a0c2c18e8db5014a425a185d09b07ae09ac17986ad0fca0a5c7b482f085af2ce43878b3c81eb426c1f586a500960e6c6a384490a7a13a40808f2f2106213431c863110a612ec3ee906d0516025408d8065132e26340188033129e262c09883d106b2341416b83351fca03d44798f3112020c2a841d0830fee154a51dc52b0a8615144c689871346262c4df80190b1628ea6a3d06f1a8d426e0358d231fdd426636587fea12f1114032509595ee423e66f8b0685b703dc16d80fe9a8f012c6a390830a861514834806307a1420e2e685cb02be348c83ec06d07a1351e1f586ad0d4a012c1e787f70aa61f6c2a18545006a00c4019909305e2173c797811b026a04c4164847b01ee0ca22a9c7dd0b9a172c04a909287d7012c1cd83eb0a7a3e8483e84e902320cec41a90930b96420c1d983b1076e351c1b3861708724254317816f0022154c7da508387d614f483e804b09d2046484985cb067620d47d0908f212e420c1ec50978a7a172c1e490770c6228cc00881fd0fe606c2847c617073610e41e183c706ce4254317816f0022423a84ac4431b95424e691842900cd36d614b82c697fb1b2c1fc8daf17fa269c4aa8c930ffa36d434d8b469fdb3fb454e5091957a0bf4552508f9f6a009c2a9c97f130e19e43888552a11b0c6c4f9508b945e3cc41889089804e2002843c06d0c7d42162748f2f1161420e2218064a1032cdc3ab8b30a0ff3cbc765507d87d613a40af8f2f0a7a3b2a83cc7ad10d240fe0e68b598722092a1f5cb5907d6012c1c98fef20f240fc67e800d1466009c3ff83051b0541e61c98fef076240fc67e800d1f62009c3ff83131b0540fe1c988a90b96150c83a900193463e740fe4b7f83ae284a5acc3eb0726012c1cd83b30792099c13083c320d217442e5811906760444032883516fd2d265a48b589a2b33045904b7f88721104029824b035a345430b8b7e9a2b0d9c371903e96ff351c1b3900089272b541818aaa87d7) (q (ReplayFast.packedGroup 6 0x9c5e785f10d96308c66485450172366c76bc86b1fc5366e0138a36999334cc79785d31a46140403683d110d619c442b818507ea0fbc3ea82c30179308e04d906d0baa0e6c21c83bd079a1fdc1f9852b0fb6151405d80b9063a0b0c1aa88f1a09620844cc899f1252225c2ac8af514f2036c56a46cb89b22f3c2f880530d9623c43ed8bfd804e2e5681a87fe91e334cc01388f107a221ac33883f507de0b2c5d248f19a6601b41338261077e348c12585d30722046c04a87ff05ee0b1a365c3cd0fee0fcc3ed86ca917b0c746da46cb877a22f41648ed687e7410483f87dc86170a7477c40f580962ff407a81670b720c2c1f98b6f07fb141c00843f397fa012c07a85b90616059c1f99027194a158c2b385f70bd616ec2db84d9087211f423b83fd172a18fc1eb8dcb1b22141c365870513b223c471d4b958bea059c2ea88550c7201140068e5b1f6a19d44bf8019101a22421fec167194a009c1fe863f07b6372c83f80990196418a1fec167109a215431c81bb172a0f421f9c4d908ce289c00b8dfb002103d65fe804b08da11ec23e8477199214f42f585f70ace409c2218c2307e603d42f583fd02c6056407b8d139a8238221fec3db1fe21a3437340f587fa01ac034909905421a5473480f50fb90ff61fe826f194a30840068d910dcd3296109800f0d2a366a1fec027201a0ee40c582db20c50fce81385f50bd614f43718ca50ff60fcc3b283db02be174c37d90a317490fce17985eb004e409c29e8e6903760fcc1fe80ff1a26018c4fb8e3a9a2742941ed4ca5804e344c3b28763194a0eec0078e3b1dff0a5c8464ca5804e3bfc84c821305421a5465281c11c75344e73490991dfe06ec1f983f11a2638ea84cc16302be018c15180989847012c5fe8cc90886409c2b385eb08ee11f423d846d213e308c1e083bf004e40343bb9098a01b25ec734900c984717d42fb85eb0a7a308c85050a59fe20c2c03280d30fb2170404c50a1a04e17d42f5853d10fa428413783d11f92056407b9072a14727ec6e7806295230d741ac8a90a14339a442b87d10faa40547f885c107a23f246cec09900c5308e1e683cf05aa308c3bb86fb1b39427e0258bfd08ee11f423d84d908da1d845b784530bd617dc2b385f5204e25ec734909f10d206ea84fc027172a427c1e88fc902b203dc193806313ee2df284fc76104ce09847f887b70d2a019483c8cff99f627da639cb65166130665648bfb15b92e561e783cd1faa062c00682571b063ec416d8b9513052ff65fe81670c2e33fc0258c730bea41b481385630ace17ac2ea839b0872306431f864f00da13e42838d4107ae0f6c23e81bb07fa0b6a60cd047183220744cc899312aa2f8c6ef8027107d3bfe1eb8879099709bc2654bfd98e6110c23e8cff009614f401385eb17fa159c6808eff1c66427c69983daa13f1364096904120fe3d7a719c0271c653bfe01383d702c605646d3906297fb012c63985eb08ee1364236856319fe409c2fa85d5087211f4135826f00d241b40138bfd05e6427c77f87d51c7604b47238d62a13f009c84b81bb07e60ff403c906297fb009c130826b04de0e6c1dc88790f6e425c5fe87f91dfd420e03683da99ff012c63985f520da17ac2ea843919fe059c42a88530c7211b460a84771dfe18e442a884d02ce420c84ec0112137009c84cc00f2019420e13087b7004e425a77fc6750dba0fe267fcc730a7a34cc02590270bea158c2b385f70bd610e423e846d08ee33fc77f9040a0ff0a8415180669dff41b42ea907f077a009c84190970cea0fe43bd8efea12f411c3fe8b470d362eec4cd881d1cbb397458f4a0fa08e283a77fc7f503463bfa841c8690eda06ea83fc3d103160b6c839c02720c735043fe50419a66348c6cec00d192534ce035815f1a46174a611c3cf077a1fdc0c587dd05b60a841518eb71306350461189be99ff012c639856308fa17d42b385f70bd614f4036806904de0f341df8d230316174c08d808f01ee33fc42b8bbf0dc621f267fc7df20b531ce02584d908720e4c23b8467144e00542a189b518e6174c67f81670c2e2eac6ce801107ae141c83982811a6536760b385ef210d33fe2a18017002a21344298639128220bc6358cfe98e7012c26c847d08f6289c233847708da0e4c21c8c731b3a059c8208cfd002141068368e8d8c2e0e6c7468b29166e2cfc60c8679004e1b8c5988a890a321ffc0f790409d1b0984137806d02ce185c2ea839b0c7e009c32c87b7208e24ac40e8e8d20e136661fc881d1332264c4aa8be31bbe1a6c6cc883c9b3b012c664c4670a860e4c00a8c93936a174a639c015136a150c2e9816710aa214c31c8631182a00444a086150dba0efc51580d5028204f407b905a941f254c4ca881d192526d609b815f0235012e4da844f009503d63628786809703d44da86a51fe2283c0258c7302ce41ac2228cc898e703d4507804b0f8622a466449e19ea60b224dac9e118e63e8450789b51b3a41ac025847b08fa110c03389bf0c7e3dce4c487eb0066019c29e87fd185e165417b898300ba03f45178185061a3ec24f0cc731f42283c4da8d9d20d603d402583c710aa18e43188a3316de27826cecc730a7a283c07a804b07660f241e18eed1ee614ec5cc905a936b31cc7d0853d141e03d402587c31152036463e806512fe019c10a833b106a) (ReplayFast.packedGroup 6 0xd9c81d883d134e2554350854c9d1b0f2400885090ef61b9a2dfc5bf079218e400842db81ea110c16d4e1f95660bf454d405f853e017a699c2150e0d0b6e16d804b0d9717bc5e742db8096136437180bd01ea10a4213847705b611ec2a1839b087234cc7df85d30be2045c1a3833b00a62e5c1b38e1f035a2d041d8888b07f2009c7ad87fd134e40343654e1f8466092c265879d1b3b14240084d33817a03d4214842708ee0b6c025842b0872059c2df8ff116de1d8c00845bf82ce0d9c67e8e8d00210b6e1e483cb002218e43b6850881eb02f416d83b1009603d481383710bd6009c2df43db82ce34ca16dc04b09b202f407a8567204e0f6c2ea85eb0bea0b6c6ce8e1f1fbf009c4f7c9ef16921ffa735ce6b15fd387e14c8f5304d608e40e08351022e046403283d89b3b14f4227829f08721b9c3fc80270fba19d43468367212d0b6e07a844f009603d42f59027017a009c16d83b106e216fe5d28299066f391c83142db80961364371847708fa0f6c07a90270bea159c2fb85eb0a7a11ec05e8879099616fc16d87fb07b2058c08b81671a6625ec3ee833713c30a940e6497b8fb21a546ce4337842a1f74381879d066d0b6e1e2818b05b6387a2dfc0270bd6409c14c8f53058a09ac11c8351022e0f6445187fc87b7012c07a85eb017a0edc2fb83cb03160f1c813856708f6136423e85bf048a08e41ed8299058a0d4419388b31b4d16fe13585be91e318e43bb897a8b7f0edc1e383db864603fc839426b8532278207ac04b08f602f426c839b0872119c35286ad08da11dc37086e501ea009c1ed85f100a63a14307826b0fb615142df85bd0b6e14247ef88f116fe38d482783b5001d3f7e0298f531df20d441088b7e9d0b3fc410a8dfb8e061c1c60bc4ad0f0d09ae013826b17af394c478c027076238d2135c5ef06ce0a647a98f5511e21f741648e8505ba21dc135832687b7119c26c843917ae0f6c29587db0a8a16fc2de85b7182e3fc47ab870100ce1e1a60bc0270c1e305c2848bab06fa39f41a8887b04ce08441da84ba87b7009c1ed8e5297af136414c83f31eaa185400383f710f50f6e14f83b10fba0b747aa8d2486872eac1be8e7c81eb012c23386e50dc211dc236847d0d5a1a9423d80bd078e28ac1e483b7050e0f2c26c80f50c6217c402983430a8a16f406a83db06463ca40c386711096142472684ba87b73d4c12582111db90d0e1e38a2b07b6394a19bc343066e092a1edc3b7078e0a647a98f550fba0b24193884704d703b433840f5878e2d1451587fc817b012c07a86a5017a3fc41358017184637ec0b3801084d72f5c05e80f50d4a3fc402584d904d614f42de80270e021c1c37086e50f0e41d410980530be22e0a135c04b04d617ac7ef426b809611ec5eb80bd01ea1a947f886ad09b211dc37086e5004e3f945e785f10bde014c13583db0ff6406c82a9099171a0cd2135c26b1fc541065c68db5866a2c22135c3d704d636d27f2c5b90e02141c3c34fdf81ea3ade2278bce9b6b341416e8db49a8f1fec80d4bd7817a03d4352804b17ae16e442a870097af02f407a86ad0d4a012c26c8c2317ae17c42f5805308f611dc0138d470a8a16f438382131db9351e01380531fe23f7c5d28ff1079e1fdc75b8ca50fba41fc1518d469fbf324c7ef83d11dae04b474282c305960a7405c4fdf82b2406c423867097af012c05e8c2301ea113c5eb4c238a86308a5ebcb45017a03d43528ff10d5a012c26c847b08fa1b840138bd721421f4c3ed85bd0e021ddc7f281eb20820f048518fde9fcb0f3c7f28e6321473f0c4d88802a143009c5a28ff109b23adc82083c11992185409b85d3095a003c0068a2f1466095c84fc3091345410619183d11f92056407e90729d6f0f3c1de87f70fba41fc1518eb71b060c4c4014bd7a082427c3ed85bd07e61c04383861500a6212c11d8bd6a13f324c3ee8dcf053a420e4c089711dea2642820c7d5108e0fcc8038614a0371f746e7829d00c5324e3fb8d04984700542578c92817b03d422280bc85e717c402940bd85e602f402580f50d5a1a9426c84390dc21b9483780271846009c83388f11fc742645c687fd066a1f9a478c5b70c2e17541cd88f1052e0a6c14e8b7e91e3009c1cd87dd0ff60b741eb82c31b6a0d5404d88f11fc63fe657b852d160d3f8e0138c8313262f8c41f86cb20362b9a7b4c0651ed102f607a844501791b2e57986cb15f13be616482c3063a02e274bcef9025a02e465ec32105851b2e7ac8af087e705040a182c8861701ac84140bd817a0bce22780f4817b03d435686a5009611ec23e846d08ee1b8437286cb004e308c013906709b20e6c05e82f30616050430a8e85197a04b4161808d07e53a161fa83f70ce10c2e179802720ce0c2c65ec4f520a90c2e1cd8bfd06160fce14d8b7e817b13641f981410c2a014c13583d7017602f4044818519790f5e14b8e8484d721dc33881591ff20f5c135826704c2092c1c882b9014a2d660d5806487e7183c01384d91d2e17c40298b5907720eec1f987db0b7a3f8a1f9c3b9004e41041f9907f05ba0b9c77c80fb0c9e403484ccac115f2031c549500d8b36163452f4fe39df2142472d8a2f018e05ba5acc8770ce205640c383d7117a099c1308b589d2f185474b8143052e0b22365c02718461b2a664c86518cd308e2f78b828d97)))) (q (q (ReplayFast.packedGroup 6 0x9c23d8d4b1b3338d40138d989683009c8278e348f5b0ea423d83e30dc6009c5a0804b07d615b47e684ad089611dc65a863f20f2413c83783910fa21a5437f87ad039a014c119824b0ce6231c13e80df01da389a83cc7652066360c6298fb0a0df1c0c827860920aa083c41c505580a6087c0558064a09f02d405680531cd2265c62989709f9b172c36185d087d7114c1c9804f00a2172c2e881611bc2342c7e280132066404c38287d11cee0bd21f1c3a907c611b423b88f10096009c3b08467204e159c1f58fcd0c7601142dc87d90e0a385411c823b202f0b2441c4fcd8752012c013876108ce409c2b38e9f0fa21f54381823904760b247294839801a360c7188a2e87d71d843fb8b411d3e18ec2dc8e1510710f8e1d4876100962e1c23b83e310d2217442c81bb0f6e18ec3e8827f0e06003c10f43e388ee11ec1d4876107d61f443808703094e0e4c2b68f03108a0f8a781c5cd196a1b5c04588019cd2018a1f5c47b07d6012c1d486e30ec2216440087d91b921c0c1c981a70ada02344f3c981132e2ef44c8480180960ea474f863b0dc60fac23d84771832009c23e87dd0d2a31646fc89e7064601e470d8d411001279e6f4856d00ba02b46a08983137e279c5ed4de988a60e4c0288e430ba2072c694cf2f0591316602784530ada02d40558e1b16ca26021f5c02707d62d0614b82a105463b021f5c04b07521fdc74f863b0ec22164037847b170e1f7434a87ad07d6112c2b680531e5e17445a086ff20f12d0602e80ad1b8631621f5c39307d61c142e882651f8a0bd23d6c04f08a615b405880b501560ca46ef454d9a523f321d4c04b08721eb42a687d30fb614f42a2846708a611dc1c9802708f611f437183a9105a21b45c1441d8fb61f4c17a82ed063a3cca1d4c04f1732185c7818dbd083a2f3c01390671a021ffc72982f701fa06147218ebd1bd20b0c4d381ad12aa0ea45a04f03979e18cc31787e51bbf0bbc176803303ba3f0a5ccc0270b9e046c0aa866b1705251619080fc8a9b153459389450a9a2dbe5938a9108f62dba5c8cb3315162af43f3830512592dbe5938bcf141f13a445086c382c23cba2bec7f90fba1b0c17a454d8f5a012c21c8b6f0c2e283c607863308f611f423b86e3202e107401390671e061ffc68082f700f206146f48ebd134e25545cc854c883b0fe4013906716562b4c5848b3f1bbe37945998a8b157a0a444a881d7060a10745e68b910afa1afa80bcc0f0c66421460786330c5e009c6918453202e1742811c185003d405e028804f1bc23f147978e490026072c80b887304fe1edc7318cfb05d5405e7218fe58ffe0bdc1658e1a9e071ffc78185a31c193c0e3ff8e0d00ba3862719c1e305e920e600688391bba0bd2507cb6f0f5a012c23d847d08ee1b8c0138a0f1a0238cc2258e530ffe017405982f7202e27dc07d829b006538ce680802708ce114c1c9804f0ba237847e287ff01160bdc07d4a0f9c66112c3f28f03141e36cc811805c9e07283c6d989f71b96370c175819b058e159c05a8de109d138ce23384530726174402780511bc23f140b080130c7e01b428381e705060bac18d8db297332e643748ddb860a2a12680c02716e50ea65cc83a91a012dbe3d68b6f1bb621cc6078d4a9bb711f423d8fbf1bb62cd42b38db31a260c8407f89f71e0603ea6f9cb2b16722cfc6ef8b711a31376e7df844b141e36cc096831b166a159c1624db3804e38ea6a5c47b08ee19a2680cd0115912e665cc8ab29a03376c5664b99956e382c6eb4b6f96de303c548c5cb166a0e4a46ec8f311ba36cc5488d4a91c701742e58b2f11c52dbe3d684391f7e11ec3718fe517323af43fd8d0120b638cc02e80b30baa2dbc3ec8df29fcb3efc2258027141e34047198b352046418a6ccc05d20c51eb602587ad0fa614f48378e9e8f5b1eb44828b278bea119a3d6c47b08ee3064593804b0f5a21a46cc8e8d0ede3d6e13f87b69d1b18e431d909c9b3321a423e8fbf1d3e217422587d50ede1db43ce8b351a4617dc2b385d3116636647248155082e369c1924e49801a046a6ccc12d1c8e335c20a4c198c62219c3348c0f8bd6119a3d6c6e3183218ec31c8c0f0f5a3922607cebd08721f545e78c0f1b3139260138bcf0fba394c6f9c9fb053606c26ccc4e91e5e15b260ccebd08723efc74f87d5166a303e2ea856716df41b401383f907fa26644aa8b6f168e37ca5b7c69f035a2e5259ac5cb196a2cbe0358d22964f012c37187f71d3e18ec31c8b270f5b1a5c0d4800f034a1dbc42c87ad04e12c9e02587f71d3e18c43ee8a0fa0fe0a84151806513c3018c84e45bf872641bc2e5442793fe2d921fecc19104234646974345868a1d443a78b2c868b2cbc3ab8b3485b718bc28440f585322782025c0f5088a012a05ec26704c2092a025c0bd01ea0b6c221804a85b710ac21485430e0e3fc45b783470ba6059c1fe404b80961b2c05e80f50a860f6c02584d908fa11ec23b82db0856109c21485d5073610e482385bf1f7e17c40298e8d06ce0d1401383f91b32283c5988b3b167e269460743459d1a150c2e9834506760d1c7248b270766004428486c50fb92dce70687fe964f009c1cd8b7307b2098412581ad208e3d6c59386a117761ff44cd89c71a2e163457b4e49a08e0e6c1e183b10ff2004414380271c92092c3a581ad1eb7) (q (ReplayFast.packedGroup 6 0x25ee3ed8e0120d1257609f89c88cc305fc07b46538ca6290a1c7cce70b950cde6918b910c722172080c337164e0e3c2a2853d08ee0e4c229804f08f604045cc8bce82030e3c29e845300a2013c1c985450fae0cdc59381010e021c1c3de901282030cdc1c7853d07262c9c2a28453009e046c2e7847d08f620b423688350202012c4ae86310cc221c43178d370dce009c2a287db0fa61f5c2a6894f1cc641a4700841d057a01e482d495d9fae0e3a2a6cfaf1bfe282a1c7c337164e04041c7806b1d56348c253883517d211ec23b882d0a9a21ec319895d0b99153619b8b27071e3aac1c9847b114201ac69184a7106a11f4635863b0b9a009c0aa815d206e3a9a1c7c1010dce0cdc593897b106a0e3c2a68cb5105a19744588fcd094e31ac3178027202e20e24bdc38f020225ec373454d820215343734a0f9a8205222bec089006515361c78337164e012c6c8897b196a11b447e863e871f0cdc593810100962a442a6862f1a4617447e6857d071e1b9a2beca0f0cba20b21c7c453009e014423d847d1a16046c7e28013105a20d42be88710cc20e3c07b832713e515365b78337866e15343eb853d0a8a119c22984770726013c028847b0e021c1c80987bd1fae2e663198b989faf14f45e747bd8236182428385ce8a9b1ef4607854d0c66173423d847712b91536080854d0dcd3dce38082690e0d153619b87bd1ee63f5c3178c0f12f611ec23e844b202e0034007854ca02f1a343ba86ff0e06083c82a856c9faf1ef460785cb196a0e4a7bcc2fd0622295a7b9cc0f0c62172c2e6847b08ee0e4c335815519693cae0078f789e071de470a4de9801a37a2713c6ff00c937a67da8fb3001e25fc00c8713205108a61148ab09b930bdc20b4d9980d21e1c1f54d4980d21e1a6a3cacf171e2a826a2c779041e1c0a68ece491767045403149af85462eca3dec33702021b9c4bd89af0ace1ef481348fd9a3a07da3dec6e70d1a36cc3de8c21053a27ec3628703047623f20fbc7f503ed26be19b81010dce11ec236897b0896012c4d78d1d1b66364431f868d0ada406c05680b50d8a372c73480529a3b1a346c88f2b0c7621244dc87f50e0609947d74d1394ea2a3c561830f16c126be19b85cd02021b9c23d897b0896012c2b68cb51e06022c0ae80630d8a26bc6e78ba492f71a346c8846708a60e4c02887071d5618248094337820210e44bd853d08ce114c23b839308da013c23d83369733173c335815502350cde2a2853d0fa61f5c83686e71732185c5e786310c6618bc013894f125641a46ff90710e960cda67fc85f1722172a632c8770cde05540c34c59956606f455c4bfd837a2b8a59acaad15563474558497b8202012c23d897b166a159c8138027181e38ec37387bd004e33fc61047bd85361ef40e08b40966b2cd427486c30ad92e462808d22968308ec164497b8dce119c2298393009e01442e585d11f9a3aac6f08fc51a16004c2be81cb17f90ea60138fe2866f3f5c41d41018752040459383370fae14f47bd83931b910cde1d486e308f6012c0808b27120a3dec63688350f3621b419b844b114231ac7e68f03027e0e3c2568e6904763d8c3e887d90c7e372c0348165014e079c17a83e99a8205b21f1cabf074a2a9a19bcb2708a60e4c02885cb1d56421c4a14101875204043eb853d08ce114c1c980510e021c1c6e490130ec61824141cbcf0c66352a080c3a900960f8c080828309b2119c2b39027181e0a043718db3025a0cdc1f4879b082a3194208815512f60c6c6a343e99b6604b47348063053a42347238d12866f136409686e308ce409c1408c0f0752012c19b879b082a104419089bc866f13640968027181e119c81385671cd20fa42568b410e061f6419b4b41825a083c11c8fb305961eb617b8b6487d3385438288b913b21fca141c10107520fa475584a7072611ec141879d0dfa23746d987ad0ad923760be801e8f5b02d4056812d00a6192c031428387520fa4755847b094e0e4c1f58c7d0ada18cc6d980b5015a0a0a2a6cf7303f90fa61d4804b004e15343b290330ec6398c1f4800f12e21ffc17b830505d628ca2a6c3a908ee11ec08083e30a9a112c65a856d1f9a12b431f8873003e06ec82f46ff8d2a1824381454d88a60e4c02885cb0e021c1434a821f00da09fc828410187c60ea408084d908ce159c8138c0f08ee1b8c013854d00d21bfc3d685c10df61bf46d9901b10021f54031809913e6033c064832690030a6c0e081ab058e0b840f547ad8f5a018c08a85d302ca38d414e80988f5b1a5410987068dff009c2a6887907d639a43db8063046e08fc12087030fb225ec16480cf1ca5153643c854d0ec641e22a6c7b7046e08fc13e82410e061c143ec84ad202d0fae085811505072004029412b85ea0bb4095803282030f8c1d486e3004e0fac08082831d561bec6a38e34850704041d4847708f60f8c141844b168215b2141c06908a60e4c02885cb0c660a0a080c3a90dc604043b290330ec6360c7d98fb106262d92080c3a90dc60f8c1f5802708f6012c080844b0ada3f34256904f20de1a5437f8c59107207a4029827d04e1040675e8dc7004e114c1c9804f0b96174438086170202342c33a86951bd22e442a68d49134e269470d88c311ba35121f5c3a9004e11ec02583eb089615b43d68b410f36389c3198d989c4f) (ReplayFast.packedGroup 6 0x3cd63b088d69e57001c0258d2f0db6374a78dcf5700ce3ade3808f730f0d374e3568299089a3d4c135834b181a044436b8ef90422420a697c299099e0e4c7a986ad0696303413581190dae08541089092942f285c0684c5580da374a531c1e305d9199e2be8194820314f47e684e91a4601ac79740919676178c58e400782021ab404886670dca315401385ef1c7617bc2fa84d9000e21ec1eb8a6298ab040404886670bea17bc0138b45199217d46cc8c551ce9199e33386e10201199e08086e50ccd32f66e388208ccf199c048810108f61364356847d089e009c7f18a371b3204b41eb8cbd1c123bdc052832105860a6c5a2818500c601e265ec12d05960bdc1908ef710052fee5608b8d158528de3ff83131ce9199e0808eb7012211ec08086ad0d4a012c23e846d08ee1b9433347bd819a3f0a333c0270bd618c433387bd10b61fdc51b8ed720651ef62f580270be221ac6cd87bd1c692d66410881d1a5e1c3c5678bfb15c51ef63fb82971a0a151477c4667804e17ac31884d90cce216c3fb87bd11e3009c3ff8e75060a0c4c554466789b217c4029823b06aa009c2f586310baa10e4333886b072223c48368b59197a324c2e988b3206e416a761c2f701f932f629587d30fb6217c4bd878320ea06ac0e881eb0ffa3bdc45e809b197a257c3ff8e7506262b845718a1315bd39d67618a7a997b249c4ca855910422bda5acc0270b7a348c649806b20b61ffc17b807891e323c438387030b7a210c6498b590fb9124e2498804812304040488835089a009c6358be91c69024608086e50121231e572831315110cce317866885070bb407182f48177168c02e409185060ccc05d8101118e024227ac70f0f1d0ffe16383ff05910246370844f1ce61134013906d0d5a366c27a812d1cea03540698091197939d622786e120da298c0138e7309ea11f423d8e75030a251273acef71c1139ce5998dab95163bd455e4d9995ae2e3456a49d3959e031c55048c781760a0c08086ad009611ec23b844f089a231c1eb83a8918f21dc5e786690ce618bc1d489d30276231c45e80df063a0294175803519cf07746ee428382021b941414ca59ce62b4a5b7c7d31d550a0e05d8101089e0a0a50bc16502ba173a472ce7515f10a0e472847b08ee0a0c0c88a1691cb0a0c356847b08ee11340c8802707ae38ea141c87705050cce08086e506651ef60968e52866704043708f35066602ec08086ad0d4a012c227844d20a22dbc43a8d990f7a2394593c4ad1e35239602581010d4a1ab405d83331e6a113c8288b6f10ea11346cc87bd0c7e23924dfc27b04952396080847d08f602ec352804b0b9a22cc79787fb0fba0254685804d19ce198479583251b9e01923dec7db0a8a26fc472806d095a3c6465287010e0e1ef42e7807d164d366603580691b321e1c6d5841502ea056c02985cd1cd226fa5b7c101089e02ec79a86a516de1fec3ee9055053a2e9282acba5004e0a6c76e4b6fa0a211dc23d81910202113c79a80bb0d5a1a943ed8545137e2394256862f16de173a4dfc545134625c44df8f470b1a325a828c101089e009c8288b8291cb182447250518176040479a88770d4a352c319862f0ff641443ee8b59174941462e18f731a6d3c662568f18a0832a941868ae69cdb39b45714f35866602ec08086ad08f611dc22780271e6a113435683d7089e3f8a79acbcf10ee009c33986690c663f8c4e9c2971e690cce4e98333020211340968ba4a03704d468549d382021b844e94b598faa0a6c14e901b00ca34da4e9c0bb10ee0ccc080844f179e040423b847b072202ec3528d4b0ce604ec3fd839504761c1c2e187dd1b9e0a744f343338176009c1998101089e11340969099089a04b482049c9895a18bc2e548e58e06398c5ac87868c4b1f6c3e98ddf13a627220c8c63303210cce0808eb7017621dc08083910d5a1a94025847b08ee352c33986330c5e04ec1ca88c7047622f418e870301be398c17540bb82021a9402580bb106a241406e88e50c4a0ccc82a9050a0bf17342e886391a4541563fb87dd05420a8c8498c4b0ba118964728101017620d441680dd0d4a2e1c82a863b108a21243ee86ff0e06189403282a320a141564728b87020202ec41a882d01ba1a942e685cb026a133c0298d45047639247b188430fba26bc828c44f142d27263ed87d305ea37744e48034a09f217c5c885ce91cb040405d80dd199214f441a844d18d6349205dc8e50c7602ec29e8027179e11ec23b866b02f640ce3fe8ef7a01a2ba42ca8a5c87d3042c02940bb8096239431d8101202e0ccc0fb80690d5a1a9477b85cd099e04541f580630dfa02ec3ea82e48177239431d85cd022a042c0258101202e0ccc0ae81550d4a1f7480d89af089e02ec23d847d08ee03dc33583e8866718ec034806b1a46172c3e9833310bd405e31d806b00963a7c3e98ef70b9a133c691876107d537fe006810f1b17351402948e58202113c4724d379f623f9c5194ce7826a362a5ccc30d21112c9e098841491cb040435686a500962f3c3188b270fa61f6c2a2885b10be3a7c435897b16de173c28086e11cc63ec46c1800f1f86396c7d98fb505ea0d6400c88e51e8d2dbe08d813108f611dc3354b27979e18c42e680271e5e11ec23e84771a9619ac4358131030e3f1467d80fa93931f6c3e981dd05e9))) (q (ReplayFast.packedGroup 6 0x39642e8802702223aac152832b08720dc40e78053089623f43e88027054a1fec5c1862f13c123f60098b8306aa18bc27284011bbe008447e8cc120592e7e0138007139e0a9409582bd00962e7c5e34c19868a20ea5ffcd93000e04ac4e782e100320af4025847b08ee2ffc48280271832417c08882a51d1a1dbc10b834b1ba60e6413e827103ba394a6e9c76f10d23d6a5ffc007054a04ac0258cff178e1f441088fd117fd364e17080190dcd328e4c2802713612ffe003812b054a1f7480b8bff0c72211423b8ca297ff0a942e58bc71a46084403682e485c3001c09589cf00320af402582e0978f172c2e684cf0222014a170c6a5054a1f743ef86ad089e11341708e590ba204440298b9f84220d2c174c3711c690b8623e847b054a1f743ef80130b961734691811100da014c36281eb05d20b847949032939f001c0958a3b1cb21b6c013804b057a26144d8c7ff0b8b00cc01a82f705fa0bac4c84019800e012c00c8d911dda1714152821d001e256608b83528b8b0064003868d02560af44ac85c5129f0a9c3ee40198dc6006247eca9f1abe2ada2e2c985066722544b840198b8a04ac00382bd00960ccc2748117023223f44a7801892f732cc3a78d64929f1a4415284e90222112c02982110696091482486c4803310e451d8617003123f63fa8cff0c7211b43668691001e1df42a646cd8c62019474643338b8a04ac00382bd0872114c1c9846d00a21b6c75585cb039e185c199801919fa103615286911aea077c007401992fe00644c38c1f13110cce3fa8639081a1f64199440d881a1a446ba86c90a9910364c2803500660194013840c8d8b08440d545c5800e04ac35282bd00bf017c5d243339f320a947b4412b8a7a001c01383330256381c5c145bf930a00d4019806500ce018c206c9b10ffd0cce02580070d9a04ac29e845300a20af40e7802708f6013c236839308ee0b4c5e7906f0fb61f5c5cf839910e60ccc65142d38a7a151476e412b82561b34373412b8a7a1b34229805108da0e4c23b85450fb61f4c00382bd00961b8c0e7840d106a0dd416985570b7e3d5c4c280350256357c7a345bfa0de15143e987d7129e25ec31786c485a714f42298051057a073c371846d072615143e987d7000e012c47e85c5130a25fc505801912e2261c4cb874b05a51036366853d08a6014415e81cf0dc611ec236839308ee1514003804b139e009c84285450fb61f4c3eb894f0b7e25ec29e8bcf0a7a1f6c3e9862f05b619ac33486c910ee10340c282ed1dee05b24a7c06500ce018c4a749cf8d9a14f422980510dc60e4c003804b179e1f6c3e98631178e21ac42d46cd97ce273a048c09115e91b1636287db0fae173c28483410d991b163ed87d70d92141c0d583410b9d17163ed87d30fae1b142e28d671e3a35d22e2c7db0fa61f5c5ff835303561714364885e973f41bc3ed87d7069a359c2e28d750cd21e6c16d4b4f92d61bb24e7c53d179e009c2a28edd0dca11343ed82bd000e012c6c989cf0c5e18cc2e28b9f001d273e23b87db000e012c3358669139e10240c18b4e9b27009c3e9863110b635864358e349a9716346454983843a0d4a15ec00700960a6415e898309b2159c8138f531ac209aa592cab315ba0e945924d2f85320dbc723498397ce260a5a7cb4f00a5260e0258007057a14f42b680ad016a017414c844b1ea6014c013834b0422260c4b88957862e1ffa15ec00700960af426c84671ea61b8460681191ba50af65f382bc8d8b045c31d904e8b7f1a440358069022e2dbc3c2835303421b7215ecbcf1dbe0af4371845300a2013c0038f9508ee012c69786db053241bc6c985bf0d8a0dbc1a5895700ca08824abc29906de0d2c36d819d09e51b163718439051221dc81d8d4b0c5e1b144b8898712fe00644ab89968d8b0a64348800f03be085c13883530d8a17143ee45bf88a6014431885bf0cd221ac5e34d93800e012c697906f0db636447ab8eed200133063748b711931328e0078d751c02097c3db49e1801e07746ba441d804e330215ec2bd179d102e03389e0857b3b7c2298051009e001c7ca8477009634bc36d8299087241bc83c8d93210e0af420587d10fae1a5c27985cb034a40dc81d862f211a377c17a831d142d0af61b383f9004e0a640d681cb11da06741a5835506de0af481b903b0d3e25445dd8be3133610742e5861710761e243ab8c9916611e265708c53150910763e982ed2119102e003804b1a5e1b6c76f845320f211dc6c99087009e11b414c841d003e21cc1b781851a960d2c05c862f0596102c82182690f1110766c9906f004e1b6c14c9037207610742e5862f1dba003c6ba81dd211910766c9903b0db640dc14c87d3211a3be420e8ca2a11b009c7b8cce7171a0bfe5808a7b15ae2c0c17f8aac99cf2bc453c8ad515e60bfc555441d8532339c2e28f710839339e83785cf0cd20d043cd81ab05b6339a843c027210b3d5c76e50799dbe1b9a837c1170c66173a82ac7fd20a32bc42c68b00a06f009c8164bff8682085c82783e717fd3cae1b38b3f16662cf45458ae716720b5c3a684509dbf1b847954d759dbe003a4bdc7d30a9a25ec4a74bff8c76003a5e3c7f50db618c45e385cf03ee217c7fd81170e96003c6c18fb51f62261c00c822104ee20243878d75069513ce14c836f17fe13ca6c9c6311b25) (q (ReplayFast.packedGroup 6 0x136415e8a270726114c2a180211f7e17c40298d330ba6045c0138017002a11ec23b846d009640ec71a8f5305320d2c11c83fd05b61e6c33881871256263418e82ec931b3dc4592492b9df21fea1fec3fd03cd1ebe6f38ca48d5b2b345698acb157e323455342bd857a111400343a38746014a2deca7b16022c0c55681d71e290c9651b8d98857b16f407a802100321364025847b08ee111415e8b7d179e41142f88053004621ac6308ed706960c9411b84108b7b009c07a80210032136402585bd00a604440a18f01069a1f6c15282a70ba6424c25784ad0436018c25d45bd8dca1a940108019009611b423b8445067a183c35685090b7a17040d846ad8096006435286e5088a0cf415e804d01ea009c356802109b232fc5be81cd0976045c68680628977003c25d42db8a86174c08b87af05b6361c00842db8a3e0b6a3d7c7af04fa3672459cef710091eae1358299047226fa205c76d10ba1eac284433d9a6608542e084ad1a1a291419e834e81eb110c07a8027057a38d20d8c5d31a1a2914153909281eb110c2278027003217ac81385f709b2012c003904501ea0d341a58119042206c207ac0f5054a0a9c0e6840a8caf409c38385c113c229122dbd045069d0ff6132898c83530df45b54021803200842f78ca2804316dc5e785b719ce185c00c85d5087218c401380211b2624ac6f98b8d16062c1460f8afe8043006426c85f100a6196c32b86590352178c2db8ce70baa012c21c827d0f6e1d2c6c980210c620d9c01386330c2e412c6f9883b134a26541fe8cbd06aa22ca010c5b7003213646c981a90bc6196432b85f100a609f43db876b04d2339c3188367004e16ec2ea804b087229141a78377208a00846f94d93888a06a26acccd1153d2dc65b88a3e9a530d3c8228fde99cf06a421580190b723dcc2f18ca3979e16de22181a98032012c00382bd09b216ec7a585b719ce114c0d482a7054a328a673c5bb204e17ac6868a45054e339a686c2a504220d4a673c0651d1a372a2f1c62f0c660042267cab10bc62aaa17fc34b04ba10420e6d045099e014a010c32b07f20a2c14f8021164a30b467382ff1f0e254200cc019039a10a42a185ca99fb312c694466186520bba0e6c0190852150c00a81cd0cc217447558c4b10692dce3ff83051ce9273e3fa904c8cc3198431889cf0031198600c84290a8617440e680151bc204c47e68eab088a2dcc330887708f611dc2218673179d198600a8de1009a312c00b81cb08f611f422180270752198418d82ca96e7012c00c81cd085211142a185d1002a3784098804d1d56312c7e6801716e6009c0e58fe496e722cc3f28f24916721cc317841504fe0042330c8b30cc22dca0e6c0190882073261bca93037229e20e6c0190852150c2e88111039a014c5cfc37d1069073600c81cd0c62273e01384431705263612f824a839b006421485430ba2044475581cd0886110467e80110856012c029820d131a0a644dfcf53069526362a1805e8a732bd45c68b04899f08344df41cd839a0064214842b05c2185c21c84cf088624ac1fc9047004e0d9c29c89a7183241c229cc9550d3614e2267c4450031073600c84290a863aac2e884cf022207344c684411ea526365be84412089073602581cd05320d2c2208027002e014c10684431e6d08ce5798b8d160507362228027002e0734220844300a608cc106898d0021133e00c84290a86174475581110096133c14c844100a63d4c1a5820d046e1b3400844cf804e006421485430ba23aac222811108ee110402984cf002e07344e78011041a09f412549cf8a0e06ec71a46cd89f2141c3db44cfa08a38d219fcb0905d32e3457c42e18a863aac5938f73002106a635287dc82572a9454e8519153d00660d480190256001c15e804b05c235645cf86cd067e330436d82e913090cfe4e784cf1ab223f4318833f18411b36025800703520b846ac82bd1a1a00645cf804b000e06a41708d5902562c9c61b86db0d9a3ada61bc1a902562c9c00c8b9f0096001c1708d59057a171c1a689b1054e1b325cfcb9f0096001c0d482e11ab204ac15e8c369ab33d5c2e38982986f30dc686c7d10fb2330436d8985006a00cc17a8d5f132133063ec85c71a1930de4e784cf139e171c01389e106a6085402983731c692e7e0d4800700962e7c5ffc2a51ab12e7e17081a9000e012c5cf87d906960d34117821504360444029802708963cda5cfc47b05c206a40958007057a012c5cf87610e02009c71a85c710d22eda5cfc027173e133c2e3834d069e0a9c10a8dcb1c6a014c0c1801e91fb273c2e38983164e0cf41a982150436014c09f8ca311fa41aa19ec2a7067a01947bb49b1804e3adc2e3834d054e26c47ff4b9f8db63aac8188e311309278614f8e52939f17441a0870693070a944c148fd82ca026219fc63b054e0464783906a85d326042e28b6485c30b8415e81a9000e04ac04182150032012c373802705d20d2c61b80f50f3a092a170c007035204ac04182151152006402582e106960a9414f908285c306a4003812b01060af419f8371187e1f7c71a41a98352001c6c98027057a0b84419886f1c690b8601383751c6906a65ff82e1057a001c0958b9f1cb217440888eab1b26006401389cf054a012c23d88fd0696359c4eb8211035235d4029862f08962e0a47ec0271c6a) (ReplayFast.packedGroup 6 0x144026823d0f3623f41cd8e97076a0ecc29e81eb0d8a2dfc5bc801091bf014467d8e8e8c4b14f462e460f868a2ed2095c0190d522df43728ba5053e0ec43cd8745009e137426986db183e135c30783670e16009c31286171c6e0d1460c87ff135225e473a830f154204ac0f8878e8c4b1b6c1d8829f004e173c2e581170fa6150c312850920ea11cc46f8d6708122e0a46fc2f505da0c7c50b479b86e208f41a545e990ee19a42d38c648aaf0a7c2f44467a04e31f219ec3cb078e0f24006833c885704441cc433d87920f2c19e434388ce41da19eca331f663bd46c1404b8c723f8200cc0070096006434386b511be0d0c21582d3067a2eac752837f00a6129c36d8f1a867b1a1c1228e85067a3a92215c6870f36275c3814343868620b21c9c37d175500661c986a70d161a243ec86e50096009c4c5855717560df473e887b003223e461c811907ee291200cce230fb210ac00c498b804e17bc4168f95131526361e283c3001d0e4e02580070d6a237c37280270726070c5d5882d0aae262e4388e3487271ad446f89d70c1e009c0e48245106a39f447e85ef10f63b044eb81c9048a23f42a18b7907260ed41d98010930b0a941a982711303045c00748fd854e3b1246fcf95038e2eaa1c9c1c9048a08fc4eb834b00420a7c08b8c0e85a7150c1c9404b80961a1c3728027000e23f414c86b5038e0714169839311be3c6475b84a70b723d4c495822f20d6372c7548edc91bf1a1c1c98981187e020c78d806700c601941799027094e237c30a48fd80961a1c3728027130a3c6475b84af11fa3fc40b389be91fb3c6475b84af0b8e170c2dc84a7130623f44d8498580961a1c37280270ffe26342a185451e3612b42e4898b1309263637280270ffa1ffc0258687000e0e4c4c0898d130a070c4f08082930b26141878970931b1a1c35a498b843a260c3818ff10f0d26061538119080a22a42e98e851fe2129c2568053131a00321c9c4af086e1c042828eb68097012c01387fd0fce3aa449242bd861e2a2a025c02700960af435382990ffe0bdc61c82c70d121a2c2be82f70fa206545a9905b014a3a0a160cc4710790af602586e506ce009c1c98617183226944ca80070d6a071401382bd0a8614f42a2906900c63cda15ec0070d6a07140e382990fba0d9c01380070ffa162460685691302046415e82c101321fec0658ef693030a640038981057a17445eb8f529303001c08885c700a6137c2388521086e26044d18d091315303614c85d50b76409c17982bd190641921c9c04b000e1ad40e281c7004e0e4c169c54305a50e4e1c98c0d0ff93156813857087270a6408c8393115130362c489e10b9a172c088805317af128c2668037006212124f0d02705e62d1249bc5430b9a172c08884a300a5101e2ea848f0b95012e013840700961f443ec868b003204641a98a45044209943ff8e5305ee0bb2202c119115229141a685d3204e0bcc0a184d10c29006634586890fb21f4400c8981006a25c417a8ef51d05012e2038007080a1ad44eb804b022e24da025c6b513ae101c4f081c9054a0d4c1a581110b76171c025904509be13e42908c55001d10162038007080a045c35a89d7126f00841528352880f009c5eb4405981a001c37289e103920a9400989d706960d4c09a804b00a6307c0e4819b13ae183c49b800f04e2101c2028b6b179d307e29e90270ae23b542b44b6b85e62c9249bc0070a2a127c5b59027126d27864eb8027048a2782607c1e904e200424f0cbd713c20d2a5bccb7900cd303600386b4881319a4204866a96d7009c28a849f09be0bcc5c14b258cde11fc336402193ae00840e44a2786420d6a4dfc00f001a38a4517498d82c6050404c4945853e3b32495cff11ad90bce2f682f28f5712b43b187008d9717ac2b4465795120c5c53645bf853214f40098119115202b41c985f3038e09aa2ccca45204d11f65f3856888ef326c53744678952019a229c4a9002110ae08c834c8727174c2688f53057b30341a882670441017e0dd8052809709141cc4021848a0d3a00cc6890d1600ca003c04b01ea008402f81f70fea217c5c8877b10b63fec00c82bd0726001c2218027179e102e4358324872706c42338c0f0a7a0b6e2e98117213906c62a18011022e174a02fc01900be17d4365405f81ea008400c82bd00be001c2a184290ba604dc7e2801502360554221802708ee3efc23d847d0dc619c43fe88771fc6251477b405f80321364010804b072614f42b390270f56009c02f85c1148a06c43ec82da80bf0e4c29e80f50042006426c80270096409c2b387ab0ba6046402f87d10fb210ac34885be87270af400c84d901ea00842ea84390726289c22986e30a863efc013904b0be2014c69982331be6411c68b899912aa16646eb8b8d15dd0b6e10a8656857b1b8407ac0f500321b2c07a82bd003213642298543002a11f423d839300423efc2e985f1004e0b6c7e2811b02aa1ff43ff8ec31ded0b6e025801909b203d415e84530a8600847df846d05b60e4c2e981170dce102c43380110ede217216dc01909b203d415e84530a8600847df85f10726174c00a847b08ee0b6c08d81550ce21b9c013887306490b6e15e86e70032136407a82bd08a6150c0108fbf0be2014c23d847700960b6c822888b050221cc77b83fd9922104216dc0f50032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc54287890ffe0bdc1828317156e29a414b83a9135a3ce21d7c53d0b421b2a118c2391f2d07be29e85a10bd6238a02dc2af004e016c5418c530ffe2b7c1828317156a299c14b89b120a9016e40782af0032009c2d4875713d6016c4d98a2903de20ec3ff89a711321dfc3fe858904622a246368a77062a0ebc5294231901e20ec4d2896b132a269c4aa8cd1147e1ba464c8bb1098e08c409784eb1c9626ea0f7c1ef18da29dc3ff831514a61ff42c483af946e14f42fa805c83df185c3ab8a890ffa1ffc17b81ef12be1dfc2bc8a7a83df15ec3ed866680b71d5c40783f90ffe0c4c18b805b18da296c1d7883b0a32269c0f789550d3e2b5c21c8b8d07522b521d7cad7171a187456a88f915b5016e18282f707f20ebc02d8a31149e0a5c2bd895f0efe1ff42bc8a3c875f0c5c3ab880f107614644d381ef12aa28fc34f8a6d08720ea4825405b860a0c4c3ab880f07f216a41d7895f134a1dfc3fe8f5912ce25445dd896900b50ebe18b85a912a626545ee87fd075e29b482588f918210ebe3748e9d1a32326426386450a9e04bc745405b89de15e402d825517423984210845b0932246c489405b89de00bc0a9805b115623ec48a83af0846116c4568421065e1bba4b3cc9d0efe07bc2bc8a3f160d15ee4a9899512cd108e277857b0846116a4f5c01915020abc013902d185e0c4c182831715ba2acc53282971363391c1d489ad825a136c07a48e391c615a24d5c87312c3061415a47c18262061a157c2af004e2df45fb87c112332a4c5c68a948f8338c473a443d9dfa169475342af804e38fc5be8019055e10f43e046ad8bd63cfa21ec0270d5a151c1b383f9004e16a43ab8961087a257c4d2877f0ffa20ec2bc8e3c887b254c4ca896b185a28fc5ee8d1919322ec42638231025e10f4484890f1232010c02c89ba92c32a047518a9a855f009c1578a9f1c622a123e0ca851d462a7a157c027055e1ab6541854b9c622a72157c757174a0d9c1fc8027205a0abc4d287fd107616245a28ef70c2e149c44542af8e22254c4ca896b185a28fc68c8c99186e0d54376854b040224ec14582af065a2a3c1d8834a8ccf25ac4ca8d19080e2ec2286c7150ff90b4e09382ee82570c4c18a8a528033006409582d30a1a1f047394345815a3bf2169c019025617a401382d30cce2fe439e89bf067d0b4e00c8ae71666409455240198bd204ac16987270d0e1ad43728019004e0d143568385038e2eac75246ad801638ea1a2c727068a2df412287270d0e071463584a720250b4e169812b0a1a1ab43e0c29706360e1416186ab038e2eac41a46678dca04ac01386668d5b0b4c2868297025617a43568bf90e761aac39e89bf1e9e0bdc18e88b28d5b1b94013850d0256199e1a28c6b0bf220b443d8ea906491436095802716fa319c4388e3a868b20d473e85ef10f50b4e5d286e5003204ac2f4802705a62fe4355838d0ffe0ba617b8bd71c190b4e1a280270a1a20d41aa838505a60ba46f389ab112e199c5a987fe8ccf2ae453980db1551143601385f9175631ac0e386b50fb240f2174cb810d59006609585e900322fe439d86ab0e7a0ba428689bf1eaa02bc17b88b28c1f01ac3198d2685d304ac00c8bf902220ba22c5c96f13510ba60138e53135a38d216bc31315c10b4e2c589610d5904ae5b982d302561b9401382d71c6e33ec3438b09052e17a46078667038e071480984a700a626fc17442d795162cfc569880d167a2ccc59c82d71c6e1d34228829715ce0c6c584860f132a35ec66e83550baa1f04162460f8e9a257c3078f148f8319fc406896b0dd61bb4247832d1f9a14ac764460f92ea13d40f88b608bcf179c2f2889a8a73174c09b8cb888a30d6422843a98b4a2d7a169cc0d07522dcc14b812b20ae1b942f480270ffa1ffc17b87151d5239d477b904b0a721a1c607866705a6071c0e28ff12016404c60b870285a71a1c1698667136207141758575819600ca29ccea920aa14e43a887ff0aea08cc4d389a90e1e22644bc878f03e232722bacea920aa183c60c857513d51c562c48b4516be35022bac3ad07561ff42d486431d5208cc38784e70c5a15e42ba87c1065e1c52316ca3d140218b2333c2970d6a0b1c3e886890d16199a4f5cb0513d62e347548af4981b04ac1d485e9004e29d43fe87ff0b120c5c52c8ac316be2e345604b73875217a401387fd0ffe16247068b5f181a17a43fe858916be2dca607c6ab0e523d3a606caab171a2ab25ebc0af05952dfe34086ba96bf14f45af44e789ce13bc4bb88990efd26c678589b103ba37ea1d4c12b0dca0ea250bca9305fa2aaa1d4c0271c763aa41d449e1911629ba4dfc53d016a31524d8c1a11e15262e187831714a923e629e85eb017517a635480f48257009c00c86ab02561ca465c81110bd22e9471a8625a08a155a2f4c11105323d4c1f983510df21b6c2e887db0a8614f41a8821d1db913ce55181eb85fa2aea095c6e500321aac35486a30e1604ac0f58625009e134c26e84d70db60a6447c84f30bd123e6013853d1d5215c405990628bd30d9c0138ef906aa3cac5e785e90c2e30644d28995146e207c57245e98bd2173a312c2990e8a3d4c1358f55009a08f418e88fd069602e416e853d1a0907ae09586e500321aac35486a31b360a640f58745009e134c26e86db0c4a13ca0f5c36f0532) (ReplayFast.packedGroup 6 0x394c3fb8c6100de012c31d876f213931fe57b8c6d8b1a2c1a482c6310d5922b601382328b3316ec2cc47a59dfa27cc16381c1204d1e563fb8c7e80bf00643d2805f115a18c42f78794915b1e9402f8549179d22067248011194d1e563ca87d307a91e5642b879512091e9e22984b280bf017c192c0270649017e00c805f0c621e94356405f804e017c5c14789879a216207ac3cf1f69017e02f80270ffa1ffc3c48e351a820bdc07a84db016636dc3a34789804e1ff43c48d408f4b2df400c87a3000e219c1c7c0270a19017e00c876100be1e8c3d387a51afe1c8c6828881071e0edc7c890450faa108a440c6310be2060c337438f803232c4013838f0c72220484e83bf170614f44ae8ecb1df9220601385f7027a050c5a2888108310e3e0138b830bee0e3a41cc3c911f6019223fc7f71f790e3e29e85cd02160abe65a825680bf341445680190ec234144348cb1071e14f400382af00be2e1c2778dd308fe15a2277c0271071095e29e85cd1e5e15c202fc01910d213bc3b08cb10f562fdc2ea85eb0bee409c02f850b0a3a31b430b85b9008a3c0c349800d1cb6095c7da8a2f18163aea636ccb118c221741df8c23198113be027805109dd0b8634984af05c10e3e15780191a0a22b4636876110d232c43d5838f0406339c037804b10b20efc6604ce7804e18563fb8e52871f1d844348cb10f5606ec673851d071e01bc42c83bf002233021c7c051009a18543e887d30fee0e3c6a28a33095e28bc12b800d213d22b600c8761076e3e4445687d10faa1c0479a84a706e6108a682c2af16f9339e3b0863110ce149c42b87b70fa236a2456c0190ec239a410a8b970e061c1425688ad07920f1c1e58cc1801a420a456c7d119823a7a157c2af19ce35fc39288ac937f01344df4ce7855e001c1d783a920e533463ea82c489df3cd4277805299630f0431d885c8af7150c2bd44ef8fa2129c80742af979e00643b0863110ce0abc7758cd109de32c2668cd7f0e4a17c45b581310b9932c643387610c62215c3fb87d11dd6217480a8ff10e0612bc6688cb10b9933461f5834707a132c617982370a4e1eda651c0b118b931ee10a8c7b172e262264dcfab1cad32662fa853d106220b41bd8c6b09b6134c646cfcd1df9320e547831114b131ee10a88fc98cf04640334c658b4a15a262ec53d1f25315605888b0923324648128d9898a72b7c1868a9c987317d45e74c378222363c46a4c2d90e232aa60cc49f09460a1260bc07f090930368038f4097bb277406c49e193c22c62158c53d08ee02cc1d482b1204d016e0de8b1c8033016c00c86e6971b08740d549e18b222c02298c13902760b1226fcaf5037a2bda1aecb05037a2c1a0f7c48f09bd016e02d81ef004e2a2c5c6835d0c5e18cc4398527161205bc13f89e117ba16842f58673030a14c25eec7e71005278618b830514de2af40c283b91b9114c66b48a6e83df07bc6368b8c83df07bc1ae44778b4a01721aec05b1b5d0ac66db80f483df07bc5c688730d5907be02d802715f234540f7805b171a21cc5ee8af883df016c57c81ef15a62cfc6e3801916562ccc33b802708ee2a941ae828f05622a2a23bc05b15f2009c23b8d14849b14c4126887e88ef2e3417982810bda04b4439805b15f2009c545852713c230340c28476981b1f9420c4bdd804e2a2c5928527030a278423b41ef80b6009c71b805b171a2ccc1b78c0d1a5e29bc60c8bdd03de305a60ccb330bd6305e7c78b20981b016c19fc027067d27862c4859b13c11b1615286c497bb22a43e18989043a0a945ff835102be04445d8cd7f0f552e3602d903a97030a941a84b7382ce3992133c267069923862e58cb10b9d236e106834a8a9317d463d8f7b105a309c690813509d23bf2158c1b9061e0ac447088db177622bc2a4880296bf004412b4adb9afe1d9470a494f9952253a51bc53d0ad127ae561828f1529278e14f83b11377411421142af8a4a0aba4d8c71d06be35c24d6c06709651eae34a87ab135a003a101c0170d26080a4d6c7650dfd25a617e8a9892cf1a4c25789dc92af129c7ab4405854e10147ed800c92272354253870691ab0a6446a805291f71a541528e1291c73d5c5ff86ef894e4112325c2a70809036681380d88a9f084c325454b83ce0bac5d2405b80b6153c2a587250f461e946bf90270dde009c71d88ada04e14f44df80b51d951bbe2d08673027222c22a5c54f004e1bbc541854b000e009c1d4895714cd1bbe013854f000e1bbc4568a7f1c760ea47c78a52915b009c2a786ef115a1ff43ff830f143522b6003850c8f130ea471a475b85323d4c21146ef800e0eba374c723094e148c22585f309bd1b2e0068d828d3f31ac41a454f804e39d42a78bce8ccf009c62946538ca628e42cb8a428a9f016c0138527055e1f2c17b8313060a0c3c18b869f0a9e18cc31786668d3f2b545498a5d0eb621cc0968185003e106414082f28ccf366443987fd171a3bdc5568a9503fa06141dc8645825a104a2a7c527055e1ff46cc85890a9d017e6bf805e88470d341a5811108450abe3918007055d15ee34989e28af317b4334454f8a4e21cc277888b0ce21d8c3b2817d1e6107560ea875d1efd13be293887309de1c940dd44ef80a6060c5b544c7825a0a5c1d88f610696108e10a8052855f1c8c25385ed09bd016e01382af00b6)) (q (ReplayFast.packedGroup 6 0x13743a447fd806e019c60b46a78afa27ca351c23f04820b222f4c04f00a2129c2f68d1111c1167e2cf881c8a1b066c01a43ef852e049c6ef42fb9fda2a92174c06b009e17b424f88e0855f0bcc68a42898a7a17d41ea4227920a32c2112c5cb05f6174a101c7c31766173209acbb9140d02f600c80bd0a7a017c10183ef08e62f3a05ec2030032017c1f78473055e17a405e89050a1a08941ea85cd0b96212c42185011cc60a245a28135106a089c5fc86ab052e0ba209acf2f203604d47e282f50d4d0a2602f83ef0032080c23982af19922df2112c05f0032080c1f78473055e17a405e89050a1a2eac2fc873d168a08940b681c707161ad43ec8288844b080c2fc8bab00be0fbc05e8905003211cc157822519260a5c0e3838b05131a2416481e91e5e174a112c0190406017c1f78473055e17a405e89050a1a332469241e98a0212ca05ec2030032017c1f78473055e33242f480bd07aa17342e586a30ffa20a43e887d5108e089c4138135071631ac35a82891d0e127c0e281e9044a09c468e4227906a2fe43558226905317342398b5110be3fa479786a72036342c41a86ab05d30ba440246a78fba1a9c81a88048ffb11cc5a8816c8d47080c05e85cd0032017c1f78473055e2d442e587f70ffa1ffc229882916c61f7435188351896023c64881949053342c83f804f0965089e09982c8817b017c10183ef003211cc1578cc90bd22eac39e822710520e2c0e386b50fa21f64344868b1b3a217c1648327017a029403148298032017c10183ef08e60abc2f482270bea2d140b6422797561cf42fd85f919921fdc3fe87ff10ae220414388290952089c83f8cf88a1b17d412b447390c617bc30a89050a1a1f4c2a28cab10b6312c2398fb68a1b17bc43183d4855f3f5c15744738a02173a157c05f07de14344828473055e2f3a286c3ef004e26bc2398a910a1927be580874d160926be02f83ef0406006423983d50b9a21947ef87f70ffa2efc625811b1a7e20d245fc06b20f91ffe3fb83cd10bd1ff63fb83cf10bd12a603580150952046c2e943ef840600641f788630bde2c9430a87770ef234142e780dd8de2037230ac5ef10c63bac1ea43ef8406009c00c83ef10ca395c5c143ef804e0fbc29e8b8287df00641f78203004e11cc1ea85cd0f86172c42186fb094e1bc43ee88350d3e025462589af13dd10f621e8a3688e730e410143ef87de080a205ccdf15850fbe1f78bce817b02f41e843ef8a7a17d42e682af0f86172c08584a717120faa101cd690406017c754847300320fbc4828b8b11be009c3fe87ff0b123bdc17b8ed7030a120403c43f5863a03421f7cd6904063aa4013801907de102c77543ef803235a410186150bd2009c5ca886b10ba215c65887d10faa22fc2e68b251e5e0fbc1fa8cd0972b35a41018b8b9d520c9230ac0270c2a009c6b0885696d71414280843700cd241603580690f05237e4358c60917f237c17947e390d63cf2239c0190fc61de41018d690d0e11cc75485e9004e22fc3e987f70976279c68886b5038e394a45fc0190fc61de41018d690d0e11cc75485e9097622fc2a1854500c6279c35a81c51209279e65c86f10be22e2a482c5430a8a018c3bc8687004e1ad44ec81c30e0e129c02981771ac22daa45fc687004e1f74688872b1cbe08e40e38b97135e394a25dc0270022003425d47e38032080c6b489e70d0e17a403489050d5632e439585f1021634443e185cf0fa61f6c2a286f90fc622fc03149e78032080c6b4868708e617a401389e70fa61f543fb8bdd0d5632e42f885cd1e5e2e525eec6870d6a1c043818905094e12bc11c8d9905e617324f3c019040635a434385e9004e215c42f886b17ba35ec2f88b7d13ce1f6c67d8c0e93cf1f0c3ee85cd012a373c14b89e688e71ddc2568d8705e611ca6cac7771b2934461798c130b952e2e08585ce8a7306043354203804e080c5c14229811e34442e984d10b99080e6d4805f04062e2c3c1826d00d23edc6b485e904ae17cc03f8539096610b41144d83963e340c58342298a7a009c11487fd0ffe16246a082f70ade121407082ea971736a46b4802700d614045c185398bd2009c29e85d31e5e2e2c2b74203979e00646b485e91b52080c3fb822884071ddc3bc8539040614f434387dd135e08a2101c53d04061cac72f8239172d14e60138257001a409c6c18e5f1c62071c5174203895e1f0c29c82029b53006402f82d51ad217a41144d9d8fb21a9c16149058d0e24126ccc6ff1bfe01926c9c67f1bc5363e2fb90271972397c11c87029b0f12b44ee4d7b99722f7216ac7f705aa217a113ce5f0d6a089c1254ba78262238207ac7f710b609bc07a423b974e08ec1ca4bfb804e2fea4bfce5b1f623db4006800f1d2625fa5dcc4a7177108a601387fd0ffe1c5450d82fd045135b61df83c11f6935a602f86e688e7146c035850907ce238423981310cd5359e013904a9a431dbc1df885c80bf1b9402f4d198796018c325c5450c9534562e6866f1a0b05540988e4899cf127c0294cc189a2174a65ac3051559329e63e8efd02be3cba113c68b044d2f763438ff1120b1c0c4ec86b4856312b45ee405f8032017c48286310562009c29387fd0b123b5c77b4905804e0ac45c1406f8fee01ba158c01900be21a4482801900be009c3fe87ff1a820bdc1588869004e) (q (ReplayFast.packedGroup 6 0x4542e94f558d0e37a2158c777095a2f041584f518a7a17347538efc973f17d43978b9e9e9b21947164945928a1fdc5194f478e0a08dc3da4f4196be07f47d28fb09e7b0c741774ed98b463b621a0c53d0bea172c2e6811106821e541e38f5d17223a9c76f4f37878e3cda1fec88107820ff279dcadf19ca2ad279bc2cd0fee0a7c3ca8a450ede1db408b894496cf1a2c0e186b086830d045b388349e6b0a7c69c8646851321941444f2d81660b2a795cc8b1f653936152800f042e39341a54f2999162cc2792c1151b913c763b887f510ae07dc34690270bea361c5ca887d07823eba6ddc7f500d636ea78dc68f0d22018a354c6a9000d3c5629e85cb00da01a46918256972b1fd43be8b951e17215c1df887c9e03218c1444ecb90d2273a2a4c8610a912f763fa86390c763eba5b5c3c91d960192106d0270be617d42dd820d0b6e21f21a1c7f5068500d629e86851bce1abc6f487dd17ba24dc153803486872dac34883429df333947d84edf8a7a17d42b847859542225454344d58a7a1e1476f8443006200dc26a4edf8a7a15a42f987fd00fe3b7623084829d9b08942598dc9009e3f12765c2a70b313b1614c826b06ee08e41a84dbb90be057c6e485d3085a36ea761c565013138ce1e68e32983b307426a4ec18a7a15a42b785f3008a029c34987fc9d770a7c2cc4cc3859a0f1c41c8dcb1e2e330a758c6390c760042158c53d0c721ddc25682b10ba61a4c6334d19801a00440184139831604e409e856c998734644a2474d90121d346614e9f8a7a3a7a752c0a70add3a7e7e6856c9d2f15ec1a280649d273cb41a74e8f8c7213b24e7c3bf139d3a362a184af1f8d3a1e3ba87089d0b174c2e5813709513a0e3be806508c236ea73ec3c9172939d60348063054e3662669c80719a620ea739c5c7094616da732c5030a0e1b4a730c4a30ba136666cc83529b43399457a4d0f842a1c94381478582321e144544cc1809e368265fc4ad0ee62f023c2ccc1197d1b567308c1517461b52202c26708091bae13787848b17203c375858b1a1d00d601a80370db1328e2308ca29ccb1d3c5794e618db2398c3694e5788c211142bd4b6b8a0213f436949858a02379c2e981191c7a2daa041c0510bda020a215c2a5130a0d2c1a982410855394e5338a6c8ddb19fc37648fd84ce23f415280649c97146c3354e3f8d121a2c0324e3d8d121a2c0334c35854e30d2622c807107e31146b84e378faa1f4410d87409c6b201c7c24e3185e624da714c7d31e961732712c8a9042e083449b80649c47060c0a24e138d0e085465c87069bff37a435784d300a50b0640382c086bb0d745804a6794ce29ac0de8a649bf70bcc0414bfd97fa2b7a6f9c04706a137a635982470d5d316655e8c59156935ee6a381170c96260c0314d4780d201ac6bd4a239446351a525ca9d154a2a8c7ec8a9a93ab013c0268748913b275450a8a4b1139291e4e68a0d148e22726f3c68b1f4d099e13383509bc717ec6134dd78e222a7a6e5c2a51d611356245848909aa01fa6e4c5d31f9617323bfc1a505e9111e223877e9b8b09241cc492b848a24aa6d4c033006a0bc26c2c4ad20ea1742064c0a501920262619c839001e39346c2413382662bc25cec749104e2e72399c73318653676027804d0e892f1602681c71789262636d898891ab1ca446a4d1b8d6a001c35849459bba00447e18a33128a346a6ccca4504412dfe3f7845716fd365631d8d8f8796216a654cca91d5d0e4e4168393105d36361e58d84907320e415381191e0d361608b89831a3301a431d8d191af712bc0d848398ef2086c41c8693095e1c22604c69318110d761ae8afe98b3316455d413382662be26bac80d10262cfa5fecbfd15b91c6640982911c491a9e14b82ef0e321a9c8348dc49ad30bb415180d09ac3043c0a24d4f877e3ee24d1c00d0022003c4d14d4989ae01fa692c5a702f619b2690c8670ec2149c3d84d158d06345267dc11519f52d861898b608a33203c28c45138706144a0eac7e903a930a63fc8c2898ef21b42ec8d3b07111efe43887bf18ee2fa2004c01d00110da600e83689a3b00446f44d15901a3d3261bcc3700a5101608c840490031f444004a2b803a353a3fec0310ff9114640684508b7b28ac2de4cfb9b2a37fa5accdf516b1025e23b809699b3204c66c443d8bea10f21f7c31b07dd0bfe1d982fe99f3009c73a49c7804e271a0d1c691034514663f48518975b1be45d64513809a144a4f3c63313cd33263438d8e96f341d45bc41018ace040261ec167187932b61528d749947005c80440c18b26030262ac5a318a932062fb8ca295b7013456d48398ef220e23f1c6370fc5298e3fc8a629847308c3e142b3804e0aca61cc027190114ee2a0853a98531a446564c178fee3ea2607c6851fe52f7626e901c977315047d647c78a7a1f1a5cac7f51ff52e2e0138d8c9707009c61447af86561eba5b1c8691a4118563188614946f17d451b4b4985562d225a8c31b20f505c614d8170967b01b48014b258fea3cea548c83720ad08b642a822c885310a46c240478492011a4e9c4d30e8526be0e28f508f8319bc3e085ce92fb234c4be48e19ee6137e4ec870680b72c7c58b8b1900b62c82099c4df15dd02e604581330171212e1428486908f2efc00a854503d2174a421c9d3167920a60358d48904f) (ReplayFast.packedGroup 6 0xe4c24f821087273a1422780df006a36cc22581a90faa0e4c32787cb1a820bdc81042118346113c22581a90a7a08442fb83f1172224144238fc68423113c29e85cb0b9a3c5467f8b9104222efc1e888572126312c1fb8db88347113c22581a90a7a1fd40d182d5052e2e443ee85cb0bee12a20d1c44f089606a45ca873f000e0404221853d068617dc3d38d2303461b3a3d3c7f50a7a174c3d381151e36373403147a78a7a174c7e38e4900261b3e0f287e086871fd42e58cff1722348c1ed83d110ae0d0c09683f7053a0b120d4c1010a7a17d42e685cb165e06a2254c2d50fee14f45ca877b0d1e1b3c6e48ecd05ea057c72443f18a7a215c42f887d07ee0fc41df83c11b72220425480670d2e27ea2dfc7150752052226ac7f70291127e16a8ca9120a2e447e3442d8b1205b21a0c6e10d0a37a20f4c4fd085a37220d1c017096607a427e81a2850f0b545d24211920a057c42f41c3809e128c031811a813f14f46328f50806b037c04f82110b7e00d4143844f0532409c2f981c706ee06c442781c304d6393400885650ff90a1e06f8211013e113c4df828709aa00d42df82990a7a172c2e68efd022e0d040288377109e070c3d34341822e1b5c24f84d30682192e0e28f48868324dc4c8806510690a1e2fa8bf91f29084604f80df0c96110c22583410e7e084481385671d8a09ac08c81c1184108462258f53053214f451d8bc7039a08440e0834b04960edc1434341813e192c2258f530532037c29e85f505123e5423b8bc7048e0d045a681ae909f0f2446d464b871e027a0e6ce251e21027e06f809f089e07342fa8ba509ab00d4227853d0fee0b5414f83c70fba26143c1864b1c7d0d2600887fc838701b4227853d1c7a2de40e18211054a0b9201ac44f0fea1b8401a41cd8a7a1734454811106f906c61e581171489027e42785f50e7e409c06f853d013e110c2b1800703622e943fb829f078e1f7442d8697034a21f41088f34836314f43fa8e7d1a3e2e443bd85d31302135204fd073109e17d406f853d0b4a15bc0538855013e06c416a81cd0f0506c606f884f0bea169481381b1039a347c3e88b7904220d241db8fde8693347c3ea885d06960dc443e41cd8a0a13ec60141b1909e17d42f980df0a7a1e0c68f864f0362174c7148dc90796114a0d8c5c1022e06c40078c0a813f037c42788550bea0f2404f87f705aa0a7c1368282813f213c2ea85f70be617d432783f9208e1cfc04f81cd133220741a488090b222c0a0e6c9550f96387c5a581cd0d39027e5518abb013e2cc20e6c1ad039921562d285f50be6409c29e87f51a3e1dec03f88550796045c6ca85d31b9221f42168dbf0b6e41140bc80ef046e103a5b5caa31abe2aea42ace7d1786003c68c8484909f14f406f85cd0222172c454837d17221e545d240df81be113c74248498c7618e4758800f0ff920d67d9856b9dea1b2a106cb6d128906a634f8d3f0e86342c73940df8c7618e441a81a91092083442a884f0c7618e429e877d01be15ac221844b1cb22dac2e8843d0f96193c17b8d4120420a7414d8c0a96d72efc032829b0fba067c67e8b479ea639322b5c38f01bd10f614c859881bf06a43be83f904c609a4424820d0c7618e47318855109e1d2c21e85d50be601fc06f8439088615ac8368b468ad716ec8138d0d16d5037e2dc85d507f20834013853d0ad6193c2c48d41143627845d28c1f0f960bdc18682eb05da1f6421b856f08aa037c35d841712be2b9474a8abe8ad716ec2f98ebb1a5110f65ec863b0c7210f4221844b1cb201942b5864f0b123a7a2b5ce4d208a2df221ec1a90efa14f421e864f0b1215ac7e68fc118ba300a21ec1a904d2215429e85691dfa16947538e92841b17d464c882d106210f41248742835318ec31c88351b6606a42fa85bb0be614f41068ed500260a7405680991dbe37bc7a5c7e520413b7e3fb83cd10b23bfc43e4ed5835208346d990271d0a110c0808065053607043f282c69d0b0e3c6d94b478c9e2d1c3c28891175d31e63fa81cf18f108362dd85f3079208347a588589ce71a7c635901e98bb10b46f64c3588c210da60fcded18071b9c2414bd98a7641ca0d4c1a9004e13240808c5d20c52ede373894f8072121a0d4c63b0c7206a441aceb1213511f60078c20835306a41c9c53d08ee41ca0e7c68f0d2201920d4c3c90352073c4228393208a20d408c8bb6872714f4225847c839f06a40e7853d0726253c41ac6390c76411472680650886132629e847c8727073c1c9440d814e16942b5439388960144027853d129e307a0d4c1a9079221f442c837f8fee3f7a1bec53d0ad23b5477e41cf83520f2431d86390fea362443e837d039e12cc8228e84839f21f429e80510896073c2068065054e046461a826704ca34e470c84c886fb14f422184610d1e1b7421b82651ce506a660183c90a7a2f641c98f95106a21147a1837d06fe112c60f81a90ad23b7c00982a70a7630d42c4857d04ca3da2601c3c90a7a1cfc69f8f6108ee0a647c68f5d180632646a08f2704ca21147b4c2f502913d861e4863b0c7206a421e84b31e863a1636d8e4d00c910f629e844b09a610f42e841a9802a110c60f843d0351343e1df877910b92d0668780d8917339a429e806d095a3a140338705117202b44ec8b409eb71f0c2e585cd094e042c6bf83ea9eb3)))) (q (q (ReplayFast.packedGroup 6 0xd42a4853d09d211dc6e180c91bc2312c74f84f7058a11d46e98326813f01e431d8639006a1c5404f8eb11bba003c01b80490311073e0e386b6831318e431d8f2a80931d9c024409f80f226fc31d83a90312370c38a8035013e409c13e81cf10d20efc1c08414839f05243fb8297079a324417740f3879210f204fc079137e18ec1d48189006a3bf404f886904fe0efc20b82bf0829027e03c8efd0752370c38a853d013e3f340a48c93019210d4032409f87920a640a487f705de0bd415f8265069501e631d8639213a027c22180350ede019403c902704fa082c5d280df879a07741384079806a1dbc04f8e590896113c2a480791d9621a413f83bf00be1ee442c87b308ea1f543a3879b1d3d01e604f844300ca01e46e18d41029203263fb83cd03ba0a8417a4079813e13a422180651cb2169474f85a5006a1dbc31d86390a920f247268111042e37141cc8df90856001c13e81dd0f6a0c8c23c8078813f18ec31c809f1d62032204fc0350ede14f404f85f7204e16e413e80df00be2df443483bf0f66011c20884151c0a03cc076856e83470c8c07c40df839e037a0aacb6513c2422206fcc3518a2077c032409f806a0df477e8b7d10d209fc1df895c812f0edc01189ba806b025c3188beb0b4200d404588b0806b00d429e80970c6217ac2e584a71d523c045f587c3170e16840d188f91c56027c031815501be19b44359060813f027c797875b076e06a61e38d36834700d404b863117d63aa4780853d0bd62e1c3e1809f0192018c04b86310a7a00d42f585a117d60554336886b01be3f7a064ca2f001e0cca04fc0690ef206a403286950345025e01a853d013e113c225809703d6084c14e820309520a141438289022a03248394289801a317c3bb88b9204d0a1e04f844f0896025c109803503d6080c142877909be1f441f8428585aa1d22101c0130a7a17d410182848427027c0f5846d012e112c22180350a7a0a24143806304260e4a143c09f012e07ac144844f006a110c225828707d211b421c853d1f6a34741fb8bbb0fee330c1f7899b12fd0fde0078bc8851300d4221844b050e0fa4227853d00d220e43bc80650dfe0a6c3a48249048e33f416485670b990a1e29e85f505121a7c6358477171216b405a829b01be32120f5c097013e112c22780350a7a18e431d81eb00260a74056800d0ef20a1476f82870a7637bc04c85c7021e014c70a82d58492091c2a94287a04e16e41a48e14850b02b42fa8f4d0d3e31ac29d818d1ac22e220f5c63b0c72027c221847d006a027c221844b012e07ac31d8639089e14f43bc80650dfe1a546e7829b01be127c3a482430492091c0d1884510a63d3c23b82c90312105466341eb8a7a17d434f8c0d0b5a21146e7409787ee07ac04b80350a7a0a1c5d282d5050a1ddc37d8f590019137e67d8d4508cd0a1e01a877907ee07ac14344a990720832236c0350a7a1fd478e81f70d1a1dc45c38fa1182a1b5423686dc83d707ac839442795121c4c54341eb813e113c1fb80350c72025c31d800d0ef220e430b844b0872320429d80530baa16ec2dc8045041e3c0c33a87d90e16011c1218247177202fc0658427077e09c40e884a90f96387c34d8bbb1336193c50d8f9b03d512a65638acf151e2b445618aa7159222442c882fd11d5109e5a687ca87ef025c2fa8bd8812f00d41fb809707d314f415880ee87270fa42334097a0e6027c2d2809707ee12a422180350a7a0e4c05e8426812f027c1fb8443006a14f42fa85cd0512137c08b806301be3dac29e85f50b9a025c5a487ca89bf14f41fb85f50b9a027c225803509be320483944df80a62e7c08d44a9888600d429e87f51e3a07dc3468771170e3e8436a846d0a990fde1fb9072893f18ec31c8695001e1de402243f7806a027c221838f0c7214f42d283f7084f307401880df17490fde04f8035089e110c1c786e6872730cc610438f8c7618e43fa868d0ee215345ee8a0b08da31e21a4c047203d027e1c7809e850b1fdc757409f8a7a027c0709072841b0ac46c6800c81c31694752409f8a7a027c5f380b681bf1fdc759409f81be027c10680351e3a17d42f9853d0b4a15bc1a480e101df01ac2568fc681c302f403f8f65090603840778285002e308c2a54349806a0ac46198d8d0691083601a8f1d0bea17cc813853d00da01a441c877900fe02f416a8cc9041a0e4c00a83f10fa21f544ee80d3050a1704761848287e33c2c42f4393806a01b40348839041a3a341428bb6841b02f429e85a50ade120c0538e8d0509027e06f80350a7a2e1c3e185cb0b9a129c04f89bf068a15a402985890352083412b8ca700c607dc109c6950536070410982e48423109c79d420d822e08320d4c0691072046a04fc09f01bf00d406f84c90b7208441c781a88423409c2fb8687199232e472f877909bd06a626481a90c7213242f9807f006a35041088779008a1a342188bb6842318ec31c908a835317cc01a853d0b4a15bc05388490ef2011434a8ec08347013c0268a070e9212bc71341879ef23fac52a40df81be18ec31c8035107230cc7588ddd001a302c01b89b91e55037e5f38a36806b14f401a85eb0c6216845f58ea91e02172c39f80df1a46001c035851b09fa19a4335848b10d604c40c380eb1161037e1d780359b6600d406f853d1d0a113c22581a90346) (ReplayFast.packedGroup 6 0x113c2218065053a02b42b680df021e02646f78c910d4d037e6bf805304fa3842055c53d1b9e20e42b883451d2e3f347418c5c8113001c01a80ab0112032681385b915b502ae31d86391e81022601a808f000e1ba43b08089012a3204003808908fe283a04acd7f00a609f43d9408d9afe362a044c63b006a001c06f844301ce06342a4809507220384422808901560e3c0464089806a001c31d80df0886039c6a086e90ec214f46bf80530f5638446a280650ada1f64346808901920842073c53b19022ec403240e18dd21ea413e87ab00a60194640818d0155037e31d8639006a001c26490270b722b6c27740ab821e3a6a04ac63b0c7200d40038549107230cc1068eb1128a302c5f74079882a03b42084007806a152429e808f000e037c03c8b6310d202ac22784430896038409680e70b96174c2fb90270502318c04a8d05136a1052055c007006a01e44348b6301be023c29e89bf0752350405590270be60a041c08c6307fa0e0414c83b7036226f420a40ab800e00d403c886901be0ea44df8b63011e14f42e585cd19ae03cc0558ca70ece055409683a281e70ea401a886916c60edc1b78117096e217420a845300721db43d0884a80f3037c0038035011e14f403c85f7204e17cc079844f0886159c08081150fee0a5c64983490d46046c3b38b910eda1a5c1128fd50efd046e3fb80350a7a1ffc42f87b507b614744404115941e001c06f80790bee409c2f980f30886159c08080350ac614f408a8b910ede1db42e982251a0a1f9463a4115800e037c03c85f7204e17cc07984430ace040401a808f022a147445f885f0faa0d2435187b4822b001c06f80790bee409c2f980f30886159c0808035011e14f46e4811b00d20f6c6dd811500c6217c14d81c11002224c164411b8a7a110c7668dc90ace17cc81385f70316342c4408da7069209f423c87b4820300d414c8f531e6e09ac76281b1058a070408c818b064e00c40198da681e701e481385f701be00d404780f30e6a073a079c0f301be0ea403c85f30bee001c01a808f0a7a04043fb8c9302361d9c3b7876d11020f3c42d879f0862253a08dc2970fee17cc2fb80350a7a1ffc42f83cf1102046c65480ad0fc20b643d2411b8bee14f428e83a91f8e046c0f4894e820316fc06f40f381be0ea403c9027000e00d479b8a0e80f3037c0038035011e14f42e585cd08ee01e42278d2300d601b407981010312069467f8bbf07a2424c62582971926067c16441a58202348c035844f0fee0c9c66889f718950626080853d0b96348c27e806d1722112c22787f5068630a43f08cff052e0b644f940f38a7a037c23b800700f23504225829914762f1c7a981c120b101e629e80df08ee001c2e685cb006a023c1a289bf0ad2162479380790ece1dbc3b680f3194e06246ff868b0d12070c4d6418982921fdc14b8c9305ea10d40d2869681e7045c77c894480f3037c29e85690b12001c23b8079194e135442f4079800e037c29e84770b9600d404780790a7a173408b847703120f2481580f2831314f42e68117053211dc2e5803510be1fd407981cd1ea6055601c85231832121a079cf3116be3e3c7d940e790d22e44691851d18c61ec4140874681c300d44348b630a7a0edc42e83370eda0b6a06fc007006a2df44348c61174902ae01a88690a7a32c412b85f7204e17cc1408c631101027e28e87b4812b3c94440408d9a8242246458c5280f3147427e894e80932d2c0aa4007806a023c31c863b000e00343b780491cb201e414e80ad013e409c046827d069221a43d9408d806a023c00386390c760034024876f1cb201e404f808d012a283a04fc44b09d21b6c74f810f00a609f416a8e10812b001c03c829d006a1524024844b0c7218ec006853d08ee03cc7a54079809200d431c863b000e00343b7808f0a7a01e42fb90270b76159c13e8b7d10d20efc3d98859008e1f5420a84110132039c702408d806a409c13e844f0ede1fdc1e68ca903c601841388469047a1ed203cc0491cb2112c01a86390c76001c006876f011e13a403c810f00a609f404688690f7211d474f408f8dc6017a046c0350c7218ec003800d0092112c274810f00a609f4047809500f239643b7853b1d3e350423a847b0f72211406481488093001c01a80490dca023414e8345015a409c1a481ce811b14f4003804901c2350401a86e50c7218ec006876f011a17dc813873504fa1ecc4348d42811b00d43728015002614f403c8efd01563f3439a84b30d6e01440e44049806a18e431d8007001a1dbc29e808d053a0d1405683a9204e16ec2b78099069209f46f787f719521b8c0f1809f0091023601a86390c76001c006876f0a7a02342fb902704fa037c7658869077e017c3d98047082a038470240df8c7218ec003800d0a7a03846a081490fee32a41518329182d023601a86390c76001c006876f002a14f403c808d1d9621a413f805f1aee12cc64640c9879a198204fc46f0f69023629e8007081a350431c863b001a3bf4044808d02921fdc7198ca880f3005401a854902321b6c15383c9069a12cc29184d31ba63302003c63b0c72427404f844b088601e431d8639006a1dbc032829b168e040406485f7204e09f40e0820b06921fcc06f80070f6a37e46de84791b4e283a064c6390c76112c2218065168e040414d8e59089e)) (q (ReplayFast.packedGroup 6 0x163410342c999be156a158c0f5006a18c400387f51d1e216c0fe89a3128a0044006800f076e1634672899685130044006800f130d09b6136803510d6271a136c00704da00d44358f9d15a90a1653b831714b509b63e583131f3a001c53c4005942633345bf85770009095e38b8efa840f322c55a41a9934607f412b8944834b2bcc2c68b0281ef3394570408f81ee0694047826c81eb00d431883cb022e365471487d30bda1732047c007160e2bdc01a86310fea3a3c42b885b01ea35b404741a5840e040405e80350c62001c0d481a508e62d6c13bcfb3050a268a0d2c1a9040e02f40d28277050f3ecc142cd4b03f909de01a86310202216c2f786150a020f9c19d8caa834b00d431881a5040e17bc30a80071346140427d87c10b4e19a20d4c207006a17bc05e86311d1e06a40068cab1896173c5b48d26840f00d4318810110b617bc0af8fef16d2183a0d4c0350c623a3c080885b017a36540d281a881ef00d4431886b01db2b943338a8881c300d43188615020209bc42d40bd806a18c407b80bd0fee0f3442d40bd800e00d431880f701c209dc05e80ed040e09645b1827d9f3a2c12103caf50ede21741308d5281db001c01a863101ee09dc0768af31606352c59640ed81ee00d4318827701da001c0708259077e21743a5885b0fa637d4103827104fa257c7ce85bc84fb1c3c01a8631132a25ac66e84071b2509c60038aab1dea29e2101cb651f3a080a103caf11602045655a858d040d038607b80350c620f2442e826910b61f541a587f70fa60384822836f0bda172c266842d0811038607b80350c620f2442e885b0ede1fdc076800701c200d431883c910ba09a442d87d506961fdc3ef8277000e04544568355006a18c4003870f0e9a142c48c83df0af23d4a08ac00715e2045458040ed806a18c407b827704e203b413641b183622c1a13bc7f50efa215a076c0350c621854076877d08e509c607b80350c620f2442d8101006a18c473e826d9662001c135cc7f191508a6288827911b2248a080c7d3006a18c42f783d481ef00d44358229004e09ac07b800712322bc40808b0081ef00d431887ff04da0f343fb806900da03da135c229000e00d4435825984b22b5c5568bbd160109660c4858d19163cea12bc58d16d908ee3e88d1a8453001c01a886b0c621df43ff88f0844b1fdc31d8d2a842f1dbc04a41c3801a37247e3800d038612ca109c1171b9103be25687d10fa6361c38480ef0026087a108c6830bce3452103c2072111083616687f7078e3c5c6bd894484172c0477a8a7a840f0c145414203955a0bf454a41eb990e2a8a0f4c7f7079e25040068da8839f0f3c0c641cd8d2227ca06dc7f709da036c42d41b1811e2bda079c0f32111069643283b706ea216c41787d50f362eac7d540db879e268a002c817115e0a54149839f102e0a541498883000a232448e8c8f040e0cb406d81da834708e41104115822a2b7a0c6c297019a3cf2070caf5160a2b8c0708ab883173e74500418995aa05567f38aaa82732654479835904b1046e3428ff681db33ac07640f386062d52076c76f00be21840768eeb01e504560708ab48203314c66f40f7852e03dc17a8545045103de14b82ed07ea0bd2079c2610f66378c1ea40ed8ede218442e40e7861e337a070c30319bd037e01588ba8193104420b9045025a092409d8396812b1fdc3c4408f99be2b941818aba811b225453d4089912a29e2037c277151101266458af0806f2bb40df8afc806b2f3c003c035000e18c443386ac800f00d40038761011e01bc2fb90271afe00dc43480c8806f01bc8138035000e1d842fb8d7f1cd2259c04680890dd2152429e8049006e025403183eb053a02b404c816310be1f4411d870313b2154a04ac035000e1d84047806f204e17dc6bf80df1cd2259c0468fb1001a302c84483130d9500de0248035000e1d84047806f204e17dc6bf80df1cd2259c04680890dd215246c6820d0202346401b85670aca1222024c06f204e00d400387610bee35fc7348967011a0224047809501c2018c073804910be05641e78fc9141e169405381a280931fdc02440e783ee1a341e781e518a103860038035011e02340378761204e17dc6bf8f4101bf14742568f46812b00d43b0854905622d046c6902b0fa20cf442f406f811a022401a808f000e1d8429e8b871eb640ac7d9809500de02ae2b58a32812b14f40038089006a1d847ad808d170e025423b8f3116be1e047d840958a7a001c5c3808d011200d43b08f5b001e023c8158c5f0f8602540379082812b14f40038b87011a022401a87611eb63d02046c089006a001c37487610a9214f4034883916c61ffc04a85f7204e35fc046896715b6083c13e87ab0fb21a1c2e08065207e02b404c8f4b01a5025601a8089000e1f0c3b087ff16c601a40738a0e811300d404780070ec218e431d808910d20254758800d001e302c05585f7204e35fc064c2810f6502ae01a808f012a1d840378a330a7a02ac5178477128e3cc2055c03500de321c5194095806a21a437487610a7a09fc1df80950f7217dc4ae8efd08ea15b2044c63b0c7214f404480ab1f862d7c0078fb11a321e0479880b30b4a04e407b40ab800e00d40648007011214f423b8d41015611fc0a440ab8a7a022423b8d41000e00d404786e90ec221344228dcf0156) (q (ReplayFast.packedGroup 6 0x321b5c54506bb150c031406594de2af45848af9060e337a031c06300c9019e3478c3480cb019c032800c86b3136c2b8434582be103a1a1c10b0ba10cf63b5876900190cee4388be908250cde2318df6866721ac4e7432d846e01f20f2c19b03c90c9e2978e5486473c845ea85808603409c23b42f5a04e323212dc83b04b620fa172c5dd0736053c20985b306aa24fc4ce8f1285b70c841c2841285b3164432842d5801a18d47dd42b1879e0032157cd3d0ac2380a144c06d07b10a1e2b4856d09b61b5a0fec6ab17ad03f61c5882e801b003432740fb877a0baa018c5211b8100363e58589001e004400680311f860bdc07e8fb1061a0c545178f3101f607f40598b4281fb003c008800d12e20bdc2c4800f002200340188fc3062e3cc407e8185181509f64378d9684ef15a42dc84368417190c5838a6d0b26082a138c5fd1ab509b601c848c84d70e14398886f105d09661828317157a29bc11fc297144d08ee29f84490ae2011c35a423385c22622112c80b0449089e30e8619044b2af40028aae841729b4572820b157508362678aba84172cfc60880c1188207a64d388e9126632ec18040f791ca00140f480f715d1081e65287af07c508167058aba8407379459f4201961a2c4c3888b1083d303dc6ab41cf900e345c41084c1024a0daa0e1c1c700a506a63988cf2831b059408a4003911a245c2968e670afe22ec001845c8313424484441558fb21f6c21b413988be045631e80050c7d040622f84848033001400c40f381ee03cc2aa40f78a5e14b457d40f588c6145424340f39af2175c58940e186ba2c2206ec01501a9036e18387ca81570014545409790e217bc64d408f800a0cfa041cad70b1a2b5202fc7e7211100d657387e719c9008e55d80079fce2b92002c005006a18c4136800700da1ddc04780ef10ad001e002826d000e00d431880db00be020c0118259012e1f443e987d50bd2343c055885101ba0a1c0708203156a2a7417e82c881c300d43188d1102fa343c06d8007025a1054209823f046e090c1ff832105ca2e5c2be80b902d10376002826d000e025c0558851006a18c406d802300be020c12c8d0f0fa617a457889a302fa2d9417b8645142d02f60e386b0815700d4318800701b6017c04182591a1e32c413b4097800e00d431880db00be020c12c8d4f02aa1f8c079858d1e55020e23f81e880bf0f7401a863101b6001c12c847f044a017c7d94023815600d43188839041a008c04b83b70312020a055c0350c620404070885b015602f40058fb081b71fd466d40bd806a18c430a8c0d020203843b8885b015628bc8128fb2815700d42f7861501ba3fba047c4ad0eee00d43188bc120ea37ec2e9896718cd017e02f80350c62012c3fb8b65061a0c546a581fd152a073c52f405f806a18c402587f7000e268c1e78b65061a0c54549818d14b9012e3bc87fe809309ac59840239072363469b4005800a2c0c0038af30b1a09b40558e8f19162cb2002c005006a18c401188df155a09b40558e8f0415008e13680ab1d1e00140118ac3011e2b5c02f8b0513de1c3c2288a7a800b001413680ab1d1e01246a580350c62237c1384049806a18c446f8007022a2bc2002c023006a18c413680ab1d1e138404780070b52096416687f710ae012c3a580bd01b617545ac89991336264c4cf889912de225c7ce867f004e270451c89fd15822b5457a80050091036e27d850100d600d431883e7174e19ba05ecaf115be16341b640ab84da02f40558b030512089455b8ddb051200d411280db0fc61fd4596800715e6163449640db956e001c579858d01ed02ae1368007017a00d431880db03d204e405581fd15ae089c07a81a9211103d61028aac8157008c09c80bd04da036c00380350c6207a405587d3038603d410083c1044e05f46588cdf05ee105c3d08281055d070e01a86310022003c0e14201806a18c400389a3044e193c0d4c9611ded03d607a8ad48157215c079878310b606a43f180ab1f6506a67d881590352337a09cc0bd04da036c0f480350fea04e40aa41e9806a18c446f82251f6105560fe87e315ad04e60038035017a1fd4079858d01ea1f8c5199089060a1b2a07ac58d15522d4c84440f393461f8c56a40db811e008c1368007017a00d431880db01e61fdc11289a3002237747e1800f03fa070c3ed82f105ee337a079c007006a18c440d83dd01ea41b401380f315d22b0c5808aad06b20a441ce81551d9214ac09c4155860624041f28b8302d60ad452f4139806a18c409c40f3800e00d431883dd01ea03cc0aa41a9856a27fa0c4c7d310b505564d184931dee05ec15a40f58f0609643fb885681b709b405e80db03fa08944b940db817a09b401180db006a18c43fa885b0b1a03cc11289411faa42240e182f70fb607a2079c58d01e5036e01a8631000e036c0aa4023804e001c11980bd011e001c1368023056203d402f813184fa2bd207ac0bd000e09b407a84ba80bf00d4318805f0a3e012c3b687b10f721f4c12182f30cde172c2e6813119cd008e1588809006a18c416a80f5000e1c3c0d4820703120edc011885b10ba1f4c3a585010b9617542f682f319ba41143cd899b069625bc10082390dda263c11d8b228313062456b8d4b15bd081e00380350c620ac410382d58fee0f1c42d420787ba06241648303155a) (ReplayFast.packedGroup 6 0x2a2a001cc39004e201c41d825b0006286458e80910b2e2e64328861f02962302001c6530ea6107435c8c39004e28245a28b5d15fa00dc17e8151000505fe0138111000a1c2c5498af9100e0d7421b839b06ca35c44c98be30caa1d2c384821b15da0e6c5c58a5d02fe2b546278ae882ff41140bf807d08290d96088835506ca0d3c1a68ad504361f6c2e8807d027a105221bc00515f22a4c0138c4506ca2b544f18ba4880b260c0ab8bc086bb1c2c25786f9054e0d4c1a8839b06aa3112184c1b119720444395830885bb018439381b1197204443958729163e0b7457b83098a7a409c2e88e45095e1be4153843706a50b76551811106122aec3128ae5061a423a144c111053e0f8c006822f078a050c1a986f906861b6c1ae41b180c232e408880050e561ca4393870b08ce0a244c183c107360d5482281430b9e12b44c6840505ba06c2202ccb902220a241e08143000a1c9c38f8729208a21dc09d80610cda16246a142dd968a06240138c4517de089a144ccb902220f24153872b0e4e0f442678063008e05042a2840480c332e4088872b0e523d4c16e83c10df201842e983c90a8a018a030c72b05ba1bcc65c81110e523d4c1e0829904ce0014117800d20ea0a246c28503187e131c1f981e50d5601843fd42dd8d0e235448942898d0e0a6400290751e3230fc3948cb91ea61d6c61b814119a20b7414444cf87a241d425685d3026e04640298a4900c50a9e15282a6899b169480c44c9888a3b72172c18505c90bfe1d88eef06ea0bfc196841089831fdc176825f087912ee26e8413082204f41218052896f3e3426e882e8837104c130841a895302cc7c6832112da36dc69e441f816622f2091c5b30b62048c20f8b92893f0a340dc8e7089270e0c2074489963239e459044879d021a82105c20b163d089e5588227155902de29e84870ba6424c05b44878a8a00540358f2482b310642088159137911966f58465166d0e9614683a517c9121624788e088fb2ff4572447b9ca629ba232c8151625085e3bb87790019033e5ad80cf042e0ac21eac09900c5033e4a583ff1e3d00ce0678032872f270c566881916210e3e0c2887308310e1e37287328623085c21e426584fe0efc20b4147950a1c4454040cb89ba011c1ea409d9b6629c41888a5305fa386c70c82f7004e061404e887110e621ac5448a87028e2a2c0638a7514f609cc1aa837306e2032c3e987f915061d440de8a8104ca29f43118cd3191617742c4839f14f109965458a87150606f45408ea919f1032e0138a711c360bdc70c831105fa02744388a8910e62a1c4358a8b018e29d40a38a53053e0614139835506e241141b98d3112060bb406581d104ca04741c38a851afa26644c9889917c632cc30b8e3100c607845098a82870f0e1c14f8c091bbd0e1e17985170c5e0b962d3866a84cb0d4c0d0826503ce36642e2800d0d1a039423284a10a2e0e3c28484db1be214fc67c4273853e103c1398237069509ce14f807d04ba0d2a04eca53030a29c4013809d028e105c2098273004e051c120807d13962fcc1728a8b0fee2162172c355004e051c54380c714ea0a7c1ba8a6305da2a245418e37100e1d446a88a84828f0ef41d88a8b018e29d204eca53030a11bc23a809d0b461f241408419082e011c1dd800d0a3e1b34338409d94a6061423a833b15121754237802714f2051c006851f013a02fc53d838700a2013414086130832105c0028355008e0e6c54582e503750e1e2c6833b15120bcc53e838708260d540a18f13072e26644998581037e2a2c30b876d0f290e1e1cd83bd06462a2a19dc3871a750276529818508ea17545388a89013a104c20c839b077a0ec41408a8b14ea0bcc5c78a7d13262f8c7908a7a813b2a24529818508de051c006851f08ea17540138355008e02741cd83bd07da2a2c82182e58e9638d204ec14306aa2a24529818514e228a44f4841704820bcc1cb8a7d120614bc4058f130fee264c53d8a8b17c6027431182e51e41051e5298475030a29c451489e9028e0eec066833b0826105c5448355028609041cb82f3120629f43fb8a7b013a2a2a23ac5a7204502763118535100e009c2c685dd1e2626644c9892912662f8c497809d1cce096c45d44739db62a121c3c3871fb90cee0c283bb0676180c39b882c88df09fc2ed443d8fee31843f1843c88db1fdc1de85290fc6216431a82630019117e0c2886f06420e1420c85130502309c69d845088bb06142d3867288a71d3c66c4451870a21c4419443d8c6a00320fec1fd197110de0b3811488671a2c0e4443185360a74031442d815e0c74162442b8152018a1ffc63507fd10362838114880f104c20c826100f90ffe31b800c834f23f413381a7054f0a9c03143fd8ec61d9400643f798263aaa1facee110390a26035828887e3162424143ef85320d421f5c29919290fa63eb83e78e06140438343e589b215ba1f1c3c31e1d0f7e1a8834b02be0f621eac34d0f3604dc02943d18f8622a403143c98a862fb21e0c21d17010eae3ae83ab17690ea618d82970b122d1472380b3025a22f4225856f0fa6150429f850d05d90e8e1e083bf00190e7e3e48432873b150429f8063038a3a421c9c7131fe90e4626b8742871f03943808eed0942003200ec01d13990d8e1b185dd193d0e2e3ea82c286fb1dd4006436d876a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec400c8b310402188c28c40f3a08e0bdc1b282d7004e0a5c38580050fee0ef461282011a620bb405f8b0705f20994036876d03ce0c2416f8b1f1cba026c0598dd115ee24c449380f284cb398c7da885d04ca374c32f818c85f3305c17c800c85af231c0a382d706262b7216bc1470e220b5a1bfcdd715350d9632b8147062e29a43888a6486bb21cc09684130822060c140805286130ffc42e42f9a08e1d9c434870b05bb1b8c28e87b085b721a43b383b71b1107a627882ec8027058c00941c98336072207dc629180d01fe2278d4900fe30ac35b8051086503060608c430b2618740f440a985ba0be44318ac3077e01a403682db01522a9c23687f7012a398c1808a590b2a0c2432d8831080235a407d4309980a320c8444301830a0c7c20b40a985ba0be45928acb10c62b0c3f78005158a14d41808acf0f7e2b241df8acd0e1a19e405442db85ba1efc56482f9164a2b2c4318ac30fde0014562853506022b3c1df8acd0e1a19e446f8aa701530d74054818505b62a3c24f8a7485f30b74431843d07fe2a9c17c8ac3061229642d3851b1dad0d7652c83098b2a251a180c86306010be643182f907fe0e8c42e83010f050be61ff87f509da1f8c72d42dd94ea199c55f40a9843202a416e839684332b4402f80051b5902a60548ad310c6002c17c40a9815221b41ae8bfa815302a470b85ef105902a6054872f1a7621c46188d1281532afc18480a915a61c843968b8906ba2b041bf8a8f18d608641b2437f861a102a054c7f701510c2655383090f950be63028abf06fe00146d68ad101522a9c3028a8f05f21f2a1aec813106e419c70b8a9106ba2b1c1d285f500162afc29e83cf1f9a1f2c253830d07550f3e2fa853d1c550eae34f8a8e874b002c55f8b8918aa0d9652c83150f950d7670b8a91102620dc833864f0bea190c2c4859d1d3e228452c84a701622e24750887b10590c26181800b157d0c0663b80cf154e2a3c5fb8ac1190e0bd62c68ac2819f1fdc06742dd800a419a054c863015211fc1ff885a85ab10fc2ac412390d6117200dc01b024503ce2a380f28467001411942778a8609da168c00518f50b2629e82f485471fb438c429d800a3ada144c813075509d60898e74847f0dac51d4219852e10b2106c53d0601081e3f58ee283bf00143f341b1853e0f8a08ec53f0a65034629f811c815b0a840684063815a018a086c10d00c5044e0898062814f029c03140a5814a018a08cc11900c504762a080628117022c03140d18546018a049c09300c5005600a811c8027004c06840d5802603520d3ca7d0bba29e20bfccb907d104863938121166205de5838a6d0b2a322a090c1210e4e054672e8f28809701b403481150095048639381211971052e435847f087903be058860101dd0486024810f816218042d180ef889e15ca069c2a7187d02a623f83cf05a9026620d8418801f0264007864f168a113c38a40999b66003e754800e80df0bcc1fb400f800a009c38f80030e561ca4037800f10862a1c1898305062e2b8c55c823f14d5024676782751ac9003e037800f004e1c9c0018cb90e561ca482a800505e6017c2d4808f0c861c2c04c80911acd02663a8899b132625e45f18c8b0f1a20ec2c48ef70a16185c29c409197f61c2c40e875119e21a0c7cd80910bca131456a8a9319b22aac14b8c8b144e3bda048c121012202a404c80c79f3a28e2054cf9d138102667ce8e8a81232ba456b8a95191640345138a7b052e32d2037c00f0592367a030c10f00c5017e6ba8dc715a1003e38f80030d0e017c7548061095a1be4378806f001d00de52a80c714b1003e00781df000a009c60787d50ff206ac0e2803680df0184378805f0e560bcc65c868702ee18cc60987d3181e066c3708c6f0da611a4235866a80c3017c39582f300061a1c030806f0e1239dc048806b0c5e03bc0514091801e2dbc607406f80be1dcc4f3800e80c30864743405f9d52017c72b806280bf1cac65c87270e3e000c394870b0d0e043c17985450b9a18cc002802700c21f543fc806f015202640698181144e0514103835516ae18cc30b80050122311402f406f804e00da030c005004e151475787dd053a00de84c8db51c32337a001c1b100c232e408880050e56000c17986330c5e003401b84af054e0f8c82e81b1000618cc3178cb902221cac179800d006e12bc153821b0d0e1bc43a08c150e52069c8228355127a0f8c2e1802700c21c9c38f861706ba2cec5518abb15ca2d24048809900c632b40d6806f0749024658380d319be2bdc2d188b0806f101483485d080070c2416e80050e4e1c7c43a80610362185c3958cb90e521c2c343802702fe000c01b8c45083a2c8201bc027000a185c088870b06aa0f0478680372122201c41f89a5132a345c7c18969041900de0138617022200143858625051241046c28807107e175462340038e3e32e40308727000a21d418481110736000c1aa834f069a1be43ed829f0ba23c3417b84bb1695000e343871f0e5232e439580610362185c393800510ea0b74184817f0006107454c40038d0e1c7c3948cb90e5601840d886170e4e001443a82dd061205fc090870b000600dc5908d09166500de01388071ae2264c5f1883b185e0c3417e8e6d13c60b42001c617006e35c44cc8993133a24cc5f1894d000500de00287e718ae) (ReplayFast.packedGroup 6 0x8c43f282c2816b1c04253812d0e060b8435880bd033a0186029842b00c2388a032ca8b1892042c34680c90ebe1c0425387031b22102c170822d086204b405a804d050239a4107836b001a2ecc61e8f5b02ca18cc0ad83d504b6103c052831b00c902d6085868d01921d7c38084a70e06102c17088d7011e04b44df80b509c6113c118410b9516102c064822d0032225455282dd011e14f408584a71f9a0512085c2e100a604b44df80b509c6042c3d5844f0395051617084311d561eac1fe90130e0a1a1c10f825d046227cc3d9840309c5042e029812d021605d40a242dd845a2a2c44a8aa50192102c168808e817b1a1c05e42d180a20b84096843105ba391c68042c9852e3d7a12dc0270d1a1d7c71d870304b639a44b3812d13b2018c271422386420e3a064c40b192a08cc064808f1afe02d411140c9801e206c6d78c9501920b2411989c90ba217345ce84af0df21bd431982470862003419f8e2b0fba018c7e787fa859308b4007881b05a21d2425384db16120b2420d42d1845a32546d787e504860e046db8f2f02fa0d12064cc95103636bc1168297063608cc06482d1048e0e0416142d186360a5c007874900de013c7ba8f2f13e508ce29e833e81930c6c00789c90ba217345ce8265094e0e041218d5d019108b61f58233045a1f5c34986950dea1bdc08c8df30ba108b6116821b07660d2c1b78c94845b08cc168836b045a032c4dd83d1094e17446d785e3023108b6168836b076a05bc256822d13ba1c2419c834705ae409c047422d895a0dac119822d1b5e174c6fd842d02310b46119821d05a22f041fd816f197e141c27d8daf1666126c1d88daa893708cc065834b17ce10221fdc3b512b10b4637884ad06da23ea119c233054a1a544718f5707f60ed4256816e846736bc168836b09360bcc153811904661bbc16b442d895e259c3cd822d085a172a168c37105a1126e34984af05c234cc179449180a61f2447f42339eae08ca244c5a701f111b64358d4f08d911fe43587f50ee20efa236c86b077e1f8c3bb800c877f216442b83bf07fd11a615584690f9511ae1558469861e027216fc7d705bd01ce03980770c3a16444a48ca0887f0014502443d90e238b221bc27f10e606141c78417008e132a219c051009a184a216c00508172c24002840b0bd6106e7ce8af8836b06d43e5440b800a36ba0dac1b5000a0af615e8aa4836b0bdc002840b083606d416580471a35102e002840b0837071c20ac2f31b5d102e17b8005082a102c1614415800a011c68d86850d121a2c00c80a50d6e29bc26c8315025a2b9a205c297157a0c14545423f86d608fc72c85d085a716941694401852e39ba1fdc3b31ee6129c4dd43f78d5e37a43a243ed924a2b9c84483e986262a2a1f1c6e100310f3e33e83c3852622ba1a1c36b028604fc1a184af07a90ee63fc8a630f7a0bba1d5c5eb022e18cc63e43a9814e15ba1d2c2650c210e8e00b869506fd096e3b28703041e235a0a7c67b020e04a473d849116e902063898d1713262f8c4cc8929107620fc12d8753029e2dd448d8081097a10ec24d4081912215640408e7a872f0a5c6518430847702cc11d437f8e061c1c28084b086fb0d2c1e283c300190d960368069022a39f2184ceb91262249c65b42f9814a0f52173cd3d008e090c0ac42df8d4a15ba16ec31b052e14f41628fcd095e129c7be806285af0b5c13385cd0ba213fc00642d7822e2ea204ac7db0ad101f61de831f030a0c04209824100fa272c04a42d3864231d211dc23b038e2e6c2b782c5089210c211dc2c704760b2a130c98311f632fc08b837c84771f6411d8430847b0ffc6c7800c840b08f41a74203863a3ce20f3c8671a5a0ffc42b41dd822e2e120ddc2610019051e40d80790f95049e14087c881e721cc19e8f23067a003413f87b2813f077458b407980f2051c182820506ca06ec04f904705ae0a5c07987f91a620bdc531800d067a2fc417681e10aea1a3c19b409fa08e03cc1b28079028e0c1410282d703760a5c3fc8d31067a1c2c09382dd05ae01e40a38305040a06ec07987f9024e411c1b282971a620cf438583fb0dc6027a0eec711163503ce03c81dd0c9e0bdc1b282d700f206ec0a38305040a079c14b80270b1216342c880f3083e3ce40598355070204b4476844b05da15cc1cd83bd0baa1f2410184891c69079e14b87d303ce3ce4059812d0c9e162412fc44b0add079e0ee8f9d01e50776581871115fd06ee03c8147061e0dfa079caf30e222bba03cca8900f20c3c5514079951201e4182820480f30b5c823807910e6360a03cd04705ee0d9416b870b01e6080c0dd8b0700f203347da846f030a0b7a03cc26504021fe4175807900d2079c0cd841f1acd01e613282eb052e398c7da81dd04be27cc03c87b70a4604b2132c3b907760032100c29705a506ee079836505ae06ec8238309040106ee823851d01e6080c1b282d7052e1c2c05f82f904ca06ec1738a2718760ea463f85fd08b90c2628389611b05080658390470a3a080c17b8297166e1c2c16e87b10f6e2cc400c82010c4614640e882eb07da3ce46b34265960e411c28e820306ce0bdc01382970e160be416e87b10f6e0994840801903a20804176862307360fb44208f39134e2bdc49981be85f32c1c283896105bf39746d24265a08e147459b870b05ba)) (q (ReplayFast.packedGroup 6 0xa3c0dc8ed31d6a233a089c0eb021a28242ff85a3021627e443881850ce610f422880b308be0c846db8390821b193c2c88a008217199c4f440ef8ff234c419e82e281d7062c4fe40e793da0c3c4f440c990d60c4403e40c7805600bc2c28dd10c3a10fc510402d860a27a2014ca010192281429a80c70fde1ae4015802f031627f432785890b22165450489e5005a257c4b28953126a161c30b8623144200a4506867701ce40a421c80eb143a202c4ca87cb05ee207c49d8355055a0a2c79c89ec81d7218c2ff866d0ad215cc075842e81cf1c2c073855f1439039e3858a0d0e26051c6908a18805316240638699089e00a40659004805b162406387ef005a00bc60d86bf141a19d42278029200903260648d03141103260648f9d13f903262f5853d000a2884327859513ca02ec4f68ea313d1031e06380bd817a27b2063c64f0d72006450285350fde00b4015802f0b1216442ca8a0913ca031c5068c1b12ca24d42c386170dce27a4293888b0cce27e2063c58d13fa16544f285911412162422780c70191032e345868907510326059856f05be15cc3ed86b506921f22063c0bd13da071405980d10add02f644a89e880531f5c35c8589141a10bc35786b3005203442c689fc805306b450681c513da27a401c8589005a00a4017858d0b220c3c4fe8a0903f603bc466873519722f3450c8b7b142902d61ab8aaa815b1d5c22384210b1502566d68819162501de10e821502260424252805280eb01a4035837d07bd01be3fa806e80e717f4272406f90ce079c696876d047901961ba87d51f56032c4174059821a014a01dc03b1451015e0568443012900ee01d806f061e0c141898317145a28c451a8a25147a193c2c4858d0b2202f451c8a4300ab060c101403f853e3d1201ec297070a39ba01dc05500ae00f402c803b007e01945b289d080e3110c2b440658f960194037c30f060a28b414b8a3080cb01940378a4f0f960c141898a31146a2d4405a864e80df00f401f805500ae016401d8073148e009c08581ad00de227403a8071147e25444ad8be311a607fc0fc82f7060a0c4c0e88a31146a1fe4176815f07360ef45288f05205e2932039c0730fa61fe45188a3d060a33dc521825302dd01ce0858077018e1a146fb876714a228f4039807700de042c06386850dc21b646fb874b0ed6066c3b38a5103ca00f402c803f00ae00ec02a889d101e28f40e88769147206b4064862314820dac3ee40c98b1a009c03a80711076269c468893303ea06fc62b82f7062602fc51682011469031e0d68a4d0dc21a14064807500e21b6436981d10e9607e44be8ed080ef28f406383a10e16039c5268a3d08c6042c0d6803d00b200fc02b803b00aa01bc44e807500ee046c0af88d112ee1e4a0afc07500e207fc0fc82f7060a0c4c0e88a31146a0994176411b804e0e843858a4d00ea1f4c3fa825314a2290c30e897a81cf28f437080e70fa61fe4518830519be28e42668253035d039e07383a10e6a1a142278a3d08c21b84085807314a231440cd8e51085603442b7815f19d901ce03985a502e901ce1d087350d0a06a45278c8901a207140cd8a2d02360c3c3a58ce100e628940778a4281cf1184342810b147a28e40c880e7145906461c381c7038a014c2158cdf02bf0bdc18982c5070628d2085c0650c9e1f2c17b82c7016b02f451e406f80de019405a815f0c9e16241cb810b147a02f42ca8a2506423ce40c1c12d0bfa37620bacdb1144905be66f8a38828b134438340b58cce28d2037c1450f960bdc06486e10d1a0c4c18b8305061e28d45128a31145a0e145a88513052e0b0c5c48d31046201bc05a86c71ec505160a2815f948614dc3274145949e1f2c01e803f00aa015c02c803b0dc2291c1898317060a0c3c51a8a25146228b40a2871302bd051623f8a51100e01d403b8145133625e43c9815f8dc629320a2c297103e0d541018a391f3a28f2085ca3d0b1a28e2072c4430add02f62ca858d017903263fa87f914a228c41828c2e817b28e40598a24816b1a3436e80e505e101be34686c903c2078c052800d09561c02032c89514590186064840b05c22a2c6d78895154a018403287010e06129c256806f1cd209643e5406f825a0dac0b7406585c210c4343869500ca018c04740658fca27ca030c06f166608b45458895154a102c11980610d0e1a5437d8ef51f9a3bfc55e406180de019411680c9081636bc5458895154a20a405a878704c609a41708431053a129c09680bd0496380403040bd845a2a2c0328895154a01bc064840b1b5e20a405a829d094e04b43c3826304de0064170810b028a2cac05e8060828b08b4064840b1516225455286990396193c16887e6821704b42a7805303061f9424940b585c210c425689c90c5e173c3eb82e91e5e23843f9406f8192102c1708a8b112a2a942188daf0d1a364405a8775001a18cc085823300de05d42e681c102ba057c0d586d1112a2a945f88ef31579042e6d780c91b2202d43ba800d0c66102c37e82330b9502d60648d910d1a2a2c44a8aa51b5e102c17087010e06129c09680b502161f4c0a2816f82ea05bc107806082eb2ecc31985cc828b39a4037860882171a343818d9105c210c43ee836b0c12068450f86dd08e2064205aca8b112a2a9434680c90e02129c096870308160b842188daf016a) (q (ReplayFast.packedGroup 6 0x1f9420740a7876a008408b853d095e3aac3e3902700eb08542db405b828e2072010c117034231f42338005054e29141da80d3042a01d41228047078a00843e8870300b606ac36887fa80b7034c08b81a108ce085463e8005054e29141da8075008e00843e887030e960f142fa83550756058c1cd85d50a7a0f540538005004e082c71a83ec8043045c0d08c7d0bea0eac1538467148a0ed4002887901a6085403a8241008e0f140b1853d0ba600846e587dd07aa1a3437d80a700321ecc1f6805b18b1068606982a70a7a059c0b28599035e3aaa0a4c5a50ae5034e29e82a700d6084c0b385991d5612cc027811706a609d40d0822f0a7a045c27485690b1215c40b2816701a6077405982bf05d60522069c53d022e13a42b485710b4a3e7a010c11700d614f40d38021054e034c52283530fa2409c2338eab02ca06bc259827509a6067468d41af822e0d3452284a713060d0c02940218042000c5cb82e1042a409a010c4490d12005c0d3811700d2366414c802108ce06a600b80690a7a409c1108eab0ae23b1c2518f43027e41141cc40d39bce034c13a402180421ad41248204834f045c0b384670a7a06a40d781a70032059c08b846703520d040d7c11702ce119c0b1853d0d520f6c2248003054e2d9c1ea41a9822e059c63e84670a7a159c1f181a780d637a47aa86890425067e1b581190ba106465a7897480cb21941db806482ab1f543e9805d1a5e02cc1f29020829f0554091403b9ade2bc2014c0290076053a00dc0290076006a0c5c03b0421037e01d80de830700a41264129805200ec094417580763452004c03b005200220b7c03b08b105ae01d80291c71057e014888882ab00a44434145805221fa092c02900762dd2091c029007622aa08dc03b0052229a089c02900762232021c03b0085043601d889e821700ec44240c18076226a02dc05b08fa0384060847a81ff2a0c54081bd150d03f60cf819d028a0e8a075c5a7129d004e178801305d9039e7ea82ec812b025410c40d58862035206ec385080e039c07e40d5814a0b12063c25d065902f62628510816b1694017409387262bfa02ac01f0f9500be0728e46805b201c112401f803e169402a401f805e007c7238054803f007c182802d15620d54096836f070a0e0455d80550166112c1068093155a089c2b98aaf02d617545ef8ccf05b1024e00f8305070a2aec1c0836f06aa00b4558802705a6083455680bf155e16440638dd0805b00bc0c285a7005a01547238271025900b600f8305005e00b2040c03b0052177429788070e260fd440e899317c6241c65980810b6500b601681850166391c169838102ca03740cc80d50125015600f8305005900be00f8305005600b605a864e805710c43ed85a50179007e015801f14fe00bc2d2802c805f00ac00f8a7f01ca00b620e8a78803f10c414c87db14e60c840c285a701ca29e400f8355025a0e0c1c282b9151203e47e2802d151600bc53e85ed1cc100be14c8a751e26264c5f182b71ba900b63ea87e301b9007e2d380e514e600bc0c282990642015400f802d10e220bc073c4190486101a00fc5a7030a21cc00f888b086e104c1ff830b02ce1902072c4310fb602f605980e4805b29f40c2832101ae0f7453c802d1516048c4358433080d00b614c8a7505560adc544852f0bba00b46ea405591f233e2017c185053229d421883210a16148428d8527025a2a1c0178a810a26014c02a8a8b017a30b42138cd908a61d2c4b38a84817b1484017851300a604b4293851b030a0c8405e84190826026413d82430596003441780b302ce10cc69240bd8fb6198c23b8cf880ab1f5443587e3083206ec209402f8a4e146c29084310fb21efc222802f00aa12d41fb847102a9015619081850b4e02f429085270f7e10c4222802f15122a1c096850b0faa11b402a8a8a817b10c422287d90d6a1abc15d848101fd015614c8a75101a1f6c3ec870b03fa0e5c8028a83034e1d442cf402f8fb20f8c357800f07ed00ae539802b19f100b601d8a8910162a1c4d989a7134a24a44ca89391042207412b85b30b6208d40928427039e227c1518107116a243421280a105a900ae19080270b4a02cc6978e4714f6316c1638a7506aa09140968a89101a0a44106844b14fa15bc2b985350fae03442ea84dd09a2071441088e1150211cc4cc40298f9600a401689f080531f2c01489e5062e27a2014c0bd052e03ac02a8029143a042c4fc8027005600bc2d280b31a5e107c1018a0106aa0914096820d089628142b985350bfa160c50480c78c1624c202ac7cb01ce28042ca89e50b2228242c487cb021627e407580b313d20c144f8829700a9025e5b98670805303ac0148a11012e0e840868a09012e042c4fc80eb004e00a450887310e4e286450a811310ca288408d8a050a7a32245008589018e2f547d1411b812e1cc450c8727142a042c4fc811310ca28840868a09004e00bc30d8cb3134e24cc1598a008227025c08589f90e762fa4075873d1a7a20c2086c09702161efc4fc409793d2042c4fc810d141221c407585ff1f5627d4506843d142a19e404b89e5062e044c4f68f8d185e2882089c317141a03ac14781b91da6422446785890b2a047c6624097941a042c4fc810d141221c407585ff1f5627d421e8a150cf2025c5028815004e168c08989ed061e) (ReplayFast.packedGroup 6 0x254c34d864f08720fc20d4c1170222150c25786930006384c7b980531492003202ec64f000a017c08c811706d616246368af71ffa01745d74075800a017c0ed81cf204e06a42f98074839f2c1c57b800500be073c0ad8b8503ba337a0e7c005039d064e63f805f211207740528a6d03260c5457283b1170907765518c570139076e1b5800500be174425384af054e0b5c8228f5315ca2e6455141cf90560dac59f8e4f095a174c31781a0839b20442da4147828e105a014c67d0051068e002802e82bf1f640af419d833a068a0e5c4b1085213442b841c9842e3c220d4c53d02b6361425685f3204e174c8228215035e0d443ec8d8680ff1a5403f416f8d2a33d2017c02f02de2b620cac68b0d0a1f442ba831d032902f61db81f6805f00bc0d4406590de0dd41db80651e3e21642068b730f3235aa058c6bd0d821a0422d402f81622c2c05e8385005e193a0e3c38504f9070e18d829705d906fe04f8c8a81e3168c18e80f080e30344038812e817b02f458940b194fa02c43338ad8837b0c7c14f83b8835f09bc03bc1670a0e003202cc21b042a01dc00684a1167a0162058c0b103532a5c0d487ca82b70ecc1b640b18162056c0d78b65161d06be0d780db162906ee1dd835c835f02c40ad8c2e81fb1c6c08540b98172155a06dc7f510d60ccc3f183bf0ef6003205ec15b0f9502c65898385035e00f405e8b1516ee2bac0588aaf00aa251c53040bd962606bc01e88371c122c4c0d7803d155e0e1405e8aeb01fa036c53041af96261efc0d5c87100162f44074824718e1056e40d82f7035606840ad8aeb035e2b6453e8317060a298455780b30b4603c40aa841f052e0b2412288ed025a1f2469c852108b901ce0c285a300e604b405a418b9d9e046c0c541af862629f20d5ca9703530c3c53e41a1813e193a0b7c66714f9030e061816e827f0ffc43e402f8b12165c2ce8aeb005e298205ec59b00aa2982058c58d15f501fe1528b8c806f01fc3708685006e40142d285891c5d01fe3708685089e01fc14b82a11ca101fe3fc86850fba00de01b844f06821b841ce802700fe15cc2d08e3a80ff009c3e48e3a806f1f4c22783410dc231bc1ce81c9181e0f4c3ed8685185615740d581a9006e02c41418cb9017a1baa01bc7db0dc21a1461587d3089e0d04637839d0392303c2ae81ab035206842b083d313ae034401c8f9f1d4e123409f835100fe00dc7788328806f36743b882f7004e36d45ed8595006e29ba0d5c44f0e6a1e5c058826c83531b841ce8ba4834f397484441a18dc21a143fc81e9089e0d043708c6f03c207240688d06825f034409741939576251c53640cb8b4a032a095c12b050902ae0558a7c8323061418e836f0762104c4398272831f027c84441878dca113c2d0852704d905e618d85250a3e09941ae415f8d221a3c05281cc8143040c050815f116d05a61b0816a82c70f1c47d414791ea104a0a1c29b1edd03f61908f2c81cb39fc10340cb889e33cc3eb80ca813f143c0b18b451a8202cc2c480e502d216440bc88a3040622f40a180f113e60d540d6853d162e2c2c26181870ae61754023814701fa397404f8b1b16e2208a0c3c1690b222d146a08179028614f458584c30b12228c0788b170a7e1f5c05988bd046206b4072820306aa10e42258c6b1cba121c385837f013d05e66a080551b3505c6231851d091505a653d81690cce2b5a0a1c58900ba228c07880e501663ce445e89f30ade050c0e0844b00a505a65a2811f1a8216240468a1b005e02cc12f812c82c7225450d415b9f3a2bea048c755012105663a98124828305041c682c480270a840094147855e034209cc297040504be031856c81e302cc11d817101a103a61c28ef081c7309c4198d3d05020562069c1c307ad02f61e682b0816f1f5c0c780d0815b1a543834001800219fc40787510fd2139c41d89a7134a22644b586bb09d6364a000c80f0ea21fa405680e3196600044b7896b133625d4327881d0f1a192405e4001816e034c0a981231196044c48e8125101e1d446c986ed000226644cd889912f23274617878f059e064c0f881da800335c440e812f045612fc2d5810b00021262071c9a5135226544b589790c9e20746c9878d097e193428840ad81a602dc40787510fd2247c49180ad0236236441d87cb0a3225ec1d389a503e226544b582791ae208ac37640d3816e19fc40787510fd220f4160844716ca162c4d389a5135212fc2758899132a25ac4bc8c9d0c9e35c4376878f0f1a193411583e103e208a2056c67f0fd2244408d81530c56111c056845a816f19fc40787510fd202dc4d48f0504a209540c884f4816f1d444bc89630f1e093c64e40a78b1209dc1d78138804314f403481170042005c05b80a7053236640b384670ba60ddc21a83ef0fba08e43f2838a814f029c05bc0210a7a351c25786931d56409c10a8d3304923b1a053c021002e045c03480a7053e0f146cc40a79fbe008400b811700d20ed40ee80a71b32034c14f80e302f202dc2c481872111038e1da81dd022e034c63e85f30b6e119c11b80a700d614f42e98d2306e2008400b8169081e0bdc0718c4d016d038e07480e30add034e05383b503ba008400b81170a7a056c0698eab047e128c2b88569035241142db804d046e3e24078840e81a70ed408b90270be60dc42db823702b6)))) (q (q (ReplayFast.packedGroup 6 0x3b6256802e81d712bc01740e7894e00ba06cc36b005d033e29e802e818b1fc444740c3852e130205ec31f04e502b640583f481570d7c0b440a7818a030a051c82505cd02561958a22811f1b8c077408b8b421242043c7eb01f50216190815480ff1fdc073407d81d6120a03bc86b00f901d614f82fe80df21c419d406588620652030ce0700c9017e13281bc80bb1b8c0b8405986360802025c385096d012602384ba808b1b84264403590ca12a2018c769066d00b643483108047168413840218b4200c200fc861019d00663fb8e40802b173c01740118ba600ba007c813107d001e70e8535010e0214462893f0b65001677b8e2e8007000c232800506cd000e001802f101620ac00387711662025410b83cb001e006400f801502ba004455d830305fa2b941b78aa2803f000c017880b1056001c3b88c72802b000c017880b1056001c3b88b31012a085c1e582f7002a2aec3fb82ef019a05da00cc003005e202c41580070ee22cc404a821707960d340ae80111576357c55187cb06060c1c572805514d900463fb87ad05dd003e001802f1016025414c829f16d5001e001882b012a001c008800f0d261c0c10d8018801f000c4158095001e0a9c7838007000620ac00cc3ff0341003e001802f10160254007801100321a34598869301161f5c003882b003e1c1427f81cb1acd007e10d83ff037d006638180590e01001e001802f101602544158795157600643e8800710bd0066001802f101620ac04a87951576004400787030e0201643e5801586060bf45728bf51545001e1db80068023000c017880b012a20ac0088cb902421fd400a837301b602f400c829f009608bc0514019800620ac017880b0022048404a8015017a036c65c800f06ca2aec3fa8173013e140c08a810917ea07aa00ac003005e202c0764011801e000c017880b012a20ac00889d5003e0a7c3fb83c70f2a0064011802110fa01a410d81b10cb219743238741002a09241cc868d025e0122011c0031056052c0d0401f800600bc4058abb00461f2c17e83071546007c5364023800600bc40580228043216409f885e80331fdc67140118e46000c017880b012a20ac00887f7078e079c42c87a302a2000c41580950f2a1fdc14f82cd005e202c3468fd31cca2ebc4a28f53045d0046001802f101602544158abb002201bc16d8ae50606069a008c003005e202c75e400f800600bc40580951056058c55d88fb000620ac04a83b7005e202c0034003800a017c010811700220a9c08c821d0d2a000c384874102de2eb4256815b131a0f62001c00500be00840088119043a000c2e0800f0159000e002805f0042045c1fe80190b5200441538119100e000c022806115ce36bc34a821d022201744e486f1001a3a1c01680e08007045c08881b500050066010800500be004408c82a7022e044400c80350007000c7ab85c900b900d60108019000a017c08b83fd002204641538111008a017437885cb02ae09845ff82490c9e1624143803480bb1a544ab8b2700a600344958e00808b14f402288071acd01160028232801f003c002805f0042045c1fe8011023216a400c8047104e201c5ff824700c2072403f8ae703c202ac18990528023001400885a9167e01845738b09005b2d840554011900e001402f80210352044400c82e11afe005c1e8805d095e1a4c08b864f0f9600b417b8051042a259c28381af0022398c3ad8e8705d6292c17e8c58806b00140ef8133100e31b2016c00500be00b471880d9168900b6002805f004204440298693022e16ec17084db005a201c63680a715ed00b6349805305c2136c05381de8043001402f8021095e150c0e885d1100e00d481381df005900d61e484af026900b6002802103a2201c02f802d053e0a640c4402d805a001401081d1100e150c25785d100be291420a402d804207444038543095e17441e48693035e01140474021800a017c153802106a20f0410a836b05ae0bcc8138bce80431f2c0028021100e00b40309040805b0014010880700be16a41b78ae7062602aa010c021000a017c153807515ca1f2c18a830d060629b45518abb005a00d41b582f880eb0084002805f06e241142538bc1033e073c03a4035800a017c010802d0aea29b458385950c9d00b65e08983095a2632010c00500be0a9c03b84a7095a1bec37e86f106a60d447f8815b1ea6003401083c51696001484a8807006a00b203bc00500be01dc2e985cf06d608740568047078101de002805f054e01dc283840506d6067c1799027035e0d3404f818d07aa064c40380611b462b9c84480a5062a29ba03bc215148a0d4413782490e0e1f5c03b85d283a3001402f84af0a860f242e8864f039e04d609a8966839f0bcc8138b1f0b2e2bda09ac5070d2608546998249069e3b1c13780108033001402f81110b82006408c86930352073c6fe8134839f001402f801902321a4c2e08117167e073c008826f1ee6137402384230eb630bc14f84f2839f001402f8019023206a408b83fd16761d2c59486930b82044459f87c5004e1dcc2828b310af610e426c80531a661c2c34d895112a62f344ba86bd185e1e3c0f88a8880331704002805f022e044459f87c5054a087434a8bc1015a0ff438584dd008e003c59d805308462ca412386c51746074460a8cbf09f62cc400c8d4d12be) (q (ReplayFast.packedGroup 6 0x614227810f019602f465c9045030e280c011817f06a605840a540dd807611a40ab800b02c600f45528001153e1a1c73f89b70f96009c5478a9514e206c406e818f01ca188c29a89a7134a22644ca893916fe074c341844f021e32e435a81070bbe04a424281cc820f05d407b81070289063e0ab800b0196058a06ec1551529032e06780ef1d3100f60058784801f18ac1d6800e8077063c235903880171f2c70d803d1b6621cc01d800a807b1f2c01e846b02ad00f63e581b10f96386c2348a95034200f40658154807b06844398469152a2a94005803d0c2e188c0778ed8807b11a454d800b0f96068455280dd004e386423a803d0baa0bec6ac403d90e600f20d1c3610bc232f20cec6df0d0a065e19e87f905c5064e1d88cca8313189c00740038006064a0bbc0030311053e001814e82e7000c0bb4005800a05ca0aec00302b904fe002813e800f000c00340878006021a042c0050109016e001805a832b000c1e74079800a01e20bec0052021006e001801a82db00147fc40e1800a03820b4c0051cb9058e0028a4a826700140994159800a31fa0a3c0051c8505060018e54827b000c756413780060aa209ac00509ed04be00188c2824f000c49d4117800a276a07ec00510ed03de00185b281d7000c2d840e9800620fa071c00515c903760028aa281b7001453640c5800a2bda05dc005166102a60028b3e814f00141ca40a3800a2ca204bc003103d0236001882281130014544406f800a2b42030c71d01f900f64d58475024e1f24132872505021b3201dc5a10dc6149c01d803d0f92092412187b9067a05f404b405d800a2c1a025c005175d00f643986e30076149c3dd87c880771b8c2d0847511ba00e419e805d1aaa09fc006402f800604940ac88f71dc900b60018362803f00146b3400b811206bc005858d0119002e02581ae8007000c002c027000a02ec01e4005801600f463b800480170374002819d007a002c017806f014611ac016801f1dd100b603780a308d62bbc7738afe803f01bc051846b003e00b40d28802805b0a34235803d033a205433c80e315f2270403080db01ee2ba40548af100761f3c0eb8163018a239c4af8f8b0d7e1d64053401f814611ac01e802d003e065455b402d833a2be40168aaa803f205401e90890b36007c70380ea803f295c00f8a6e8147055c552406f80de0b345d2406f807a0674051818500de03a4539406f807a0674051818500de03a4559406f807a381c01e819d0146061403780e9156d01be01e819d0146061440880eb05ee01ba075c03d033a061440280eb022e03a4555411781c616344f540eb833a061454680e9863e01be0378474814706c4459403d807a028c0748005033a03ac1c28ce917a6309c2898d6281d7067400280e904d6067405180e9022e001407581c7005e04bc5408a7f15162a145398a7914ea186c33c852f054504be64b8b34822f01542c740eb833a071c437813681bb06745fb80dc81d3027c051816c81c714bc0dc86790aa24222051c0051c760a5c0ce831b0146067443781b31ece04bc0a084dd0269028e0ce838510de391c70780e2809711ac402402f833a21bc017403d833a2fdc002403582fa0eec20b402f82d21ce4613811718d100160ce802f10ca03747c680350f7e06ac2ff803d032e001201ac19d005e037402583851f1a21940d18035026a013409e87e5080d00d601780dd0fca06745e98f8d006a028a06ec02f08d2055a03ac265077100460758010805f068403a864f005e1f9a05dc7bf033901d605d802f0c9e067443880271dee061418f80dd00ea42642c68334805f02ec3278589033a21c42ff802f01d2061418f8ed90ce613e4132814b00d2051a074c0e90f9606c64c5809c832f0c840c280dc8177193c0ce80bb1dee01545d240bb833a17fc5d287cb070a02ec706416f8a5e3602074c19d0bfe03a2017c19d10e217fc7d5843d019e05a43df81970492274c5f4802f06b100ee01d8bcb158104de1c4837b053206c461383f3026e05ba0d9c3890bb2045a0d8c37b105d06be7ce8a9481130224549419d833a0c92041c083062633e2041c0830c9d045608a800c82a7054c316419d833a2df2072caa501ca2a520d4c1b71455053e14a832f1742125c24a814e833b1f2c095819d0c0e069e0598148833f0fa45734149889605220cecb5718d604e4095412788ea049c180401383c2004a0cac01f1671064e3e683310b65063634386951f0102ee72387db017506262ee832682b31d540ac41838d1a1dcc0c1418786e20dcc1cf418381da1c020bbc3c3030505ce028804d027d042607d810900a505c61c38bc506b504660f88790822f046408b805282df0fbc133819c82d320bc416811717d1058e33c820903660764452412f90de2f42017c12f0d8600ba0afc45708760c220aec93912760aa4149812882b70c740a840cb830e043c39a80ca82af01dc5be41559f3a2a4a03bc1a1174a055403b8a7113161f2a0aac02d17490546342815e820b1fe434881e103d100a6082802881870c6c06140bd876202f2051c5ff01450006387800080cb1a24032404b90ca012a0a5c5a90c8104fe2d48612826b16a4306402f8ba200ba097c5cb005d04862f9802e823317ec01741178bf200ba08ac633005d0446317802e821317c401740fb8bda00ba077c5eb005d) (ReplayFast.packedGroup 6 0x2c23480090f960bdc14b807509c206841668151030a035c001800707ba009c75f80710a36118c00289991336264c4aa897912de2f8c483801d1d9e003c0b7803d023604944778909063200442c68aff0e2602040ca8617002606947358f050e9e053c0bb401380160a5c03a87731852142425584a1025a0352008c16f1d9e00745778ae90e26010431180291e41003e28d8ebf0b1213840368643004e027433585d50212003c00881a50b1a35cc0a98f04802329e4577871315e6368427a81f319dd003e3b980ed13b9001600580090f960bdc14b80750342001c28d807100063afc2c484e100da061432180270d06003c0d18013138200144d389a912aa25e400840138b1a024a008c01d14f22bbc3898d170bbe04341b4890d0f2607cc515400583463b3c01e818b024a2bbc0308004801f027433585d500b6345c38580108013001c00180e11f3a04ca003c00b0f960bdc00480391c1a0a5c707800701a600360d0800b0bfa168401b85210042003c08e8ded038a1024200400780161f2c0048e0d0072025400182f7000e06840098eff00c6002c06882971c1e1684007808b0bfa0e041eb84611b7e198c3328098800f001c533831701fd00263e582f7001602cc02a803b0b4a02d4015841f0a260214096838111da0524225806705e20bb4090856f1b5e027c05f839b0646047a002c9b11a2e068c2ef810a8007000c6cd800b0122000e00187cb05ee002409581a1000a002c36f89af02b6149c2d38197008a05ec06680a501f100163e58009000606840958005033e009c005815b052e1fe417b86e30a4e169c0188197020a0ee40bd80cd02ce0e6c07c866b014a175423086d303da1d2c03c82c08013000c0d0805700061f2c17b81a10012004c01c800b0ff2013c02f806b077601641ae80330882118401240098096000e3e5800316ae000c3e582f7034204ac041800b052e02cc09c841f0b4603c44f98147048a05f40cd819900a61f4c06781810a4e0bb433580691a69001607183130111000e00187cb000a001e06d831701110016001806f0f960bdc00580d7015202ec08b802700aa00bc1668089014619dc0438073030a26ac23a80ab018a01740ac816d0c2e17540af80051262257c31080070b02075405f80df0912053404d8e2101ed00162348027124e24e40938caf026e0a5414980a08007002c3e5808f0f96000c01c81a105ee025c00581790b4200143e485fd07020d741eb82c904ca07042b3810100c5001600588731e7e003c00b8ded004204b47be82c88007002c05b81a100e605bc0c288730f960bdc01382b5004611d430b85d500062ccc4ef8ad315162c245958af90cee16340af8005001a12e400d836106be0574060893102e6001c4a880088037163433b8027011a00b44cc899312aa24cc48381951d3a40a4003801a801b002c0c2812d027e02bc24482cb017e06b470e807b0d39001600587cb05ee00342c6807308ea00142ea818510e60ad430b85a7004611bc0bc80270e1601e438e871b017a05743c584d112623ae422a807d0f3a250a006c475030a21cc15a846f006a0e3c00680470d99000e005807308ea00142ea8023030a21cc15a86170f960bdc237816f004e032c3278d17015a01c44cc8993091e2f8c48380e90736000c2098049025e03241fc40cb801601cc00285d510e60bdc0c2846f0e1601e405e84d10192104c1dd83fd128503261aa8cd30e96250a05ec00b00e6001414b812d06ba04fc0c68265015e0f9c11882ca816f002c3e5808f0f960bdc0d080ab012e002c07780cf0b42003c2b4856d08963df2055c00b02f221cc0c2846f013a19bc07d8109025a0a04111409d8222045204bcef70c9d0256545831714dd02463e5808f80aa3832043c1690c9d00765f0801c80ef1294382401180160c6c14b8011030601d2008c00b06360a5c3fc818304ca01640e18a631e4e078400680d90066059400840138ff2004a034c06d00d2052a038c2f51581019e00587c9034e014a02fc6e3067a03cc6aa813504fe0a04029800d09b603d202bc00b06361a140ce83870375013e00586e3052e0c6c08287f90d1a07b4018819708c200cc02c404b80160a5c0ad808e8087002c0648054807f17f429085a101163ccc334403b8016113c05985a51d1215cc06880b7008e050a011c00b005e015200ac0fb009e1a1c01180e7002a32e475b401580d604447ba8014805f002c18d86e5052e01940b8402380a21a1c65c80e72025003e00585a100e1002e5be803b00961f2c15e87cb08d22a540aa8023006e2a6c0d081b1030a02740058aa1136e008c70c87f905ee003c5478c01007e017c05e81e1208a03442ba844b093a019a007c02303420bdc70c80770c4614d43898547004e02440218975134a021c0078f21005e242c02b8999132625544838041005300a42f0810301ed010602081a88053042c2ef813d0006050401480ea80af002c04a80970bbe02aa021c02303420bdc70c80770e26168c2a386430016254c4ca89b1012a17542f085df00ae042c02180751242243c2708511145605ac0f98f2113421e4a03bc5a301de015c03a81110a360b9201ec3ad031100ee23480768047012c3e5802308d62a72011c7cb1c3200f401d800b08d2055c0b18aa500022a7c34380dd053e0ec454a8c8b0b1216542c68a551526))) (q (ReplayFast.packedGroup 4 0x3a005c0d300150046164800a801f100400540099c1e002a003c299001500161b7800a8007000c6cd81a1000200140018324800b002c20f8139048a0de403340038016000402a8191034100063e5800302561f2c00180830076000c3e5808300161f2c0018b57052e000417b80b3083e04e44f981c111da05f4053801900fe14c40d085a307fe392a001c00b00021f2c0018e0d077a309417b81a110d6030c20b8411027604b41c0864f007e3bda001c00100860682000c7cb0002020c00587cb00022d5c0958139083e0914053813b02fa02cc00180fd05ee169466a857308f219cc0d040018002001c04b4001801601540008007003d00060058005001e0a5c3e582f7000201d40d085170dc2118c226807c8003001c19f864f0016000c00280650022003c00480070a42113432184b900a21f2c17b802700e2414400081a5002a1ca435a864b0026005c2c68a7b138a006c4d289951e260d541d280d5018e272c03b401b8ea2009c14485af007a062c09181131332266c48a8923113225e405885110231005e0b787510972270453c8ae9040e188c4d389a51132265449c8b7f03a61a0c0948107039a17540f7401389422382008c007000604c2007c00b052e034c0268a268013001c5e74005800e025c0058055000e0cfc003801f0c9e) (q (ReplayFast.packedGroup 1 0x1f2c001812b0f960bdc00780030002001c00480391c1a003400540058002001400180b90021003e001800f02561f2a007c0030002340400281930462) (ReplayFast.packedGroup 0 0x43e580030256000c0028e0c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429178 : (runProg 6 (evenMask 217) (s2429178,get4 s2429178 0) p2429178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h60 h64 h84 h100 h107 h122 h125 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2429178 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1004,(R Z3959 u107 107),Z1004,Z1004⟩,Z1625,Z2368⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1204,(R Z4041 u84 84),Z1204,Z1204⟩,(R u100 Z1844 100),(R u57 Z2502 57)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨Z1381,(R Z4126 u107 107),Z1381,Z1381⟩,(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨Z778,Z3835,Z778,Z778⟩,Z1518,Z2193,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1053 u69 69),Z3977,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u121 Z1257 121),Z4059,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1881,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z633,Z3690,Z633,Z633⟩,⟨Z1413,Z4146,Z1413,Z1413⟩,(R u100 Z2048 100),Z2781⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R u100 Z2260 100),Z2895⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3237,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1720 100),(R Z2434 u107 107)⟩,⟨⟨Z484,Z3472,Z484,Z484⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u6 Z1915 6),(R Z2619 u52 52)⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R u121 Z2100 121),Z2801⟩,⟨⟨Z876,Z3917,Z876,Z876⟩,Z1570,Z2311,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3292,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1775 100),Z2471⟩,⟨⟨Z555,Z3568,Z555,Z555⟩,⟨Z1357,Z4097,Z1357,Z1357⟩,Z1958,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z727 71),Z3787,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2150,Z2834⟩,⟨⟨Z939,Z3938,Z939,Z939⟩,Z1598,Z2339,(R u60 (R u57 Z3000 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3110 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z3963,Z1022,Z1022⟩,Z1629,Z2374⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1215 u84 84),(R Z4046 u84 84),(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u100 Z1849 100),(R u121 Z2522 121)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨Z1386,(R Z4131 u107 107),Z1386,Z1386⟩,Z2005,(R Z2752 u125 125)⟩,⟨⟨Z787,Z3841,Z787,Z787⟩,Z1523,Z2223,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,(R Z3981 u84 84),Z1057,Z1057⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z453,Z3384,Z453,Z453⟩,⟨Z1263,Z4064,Z1263,Z1263⟩,Z1889,Z2579⟩,⟨⟨(R u6 Z644 6),Z3710,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1427 u84 84) u124 124),Z4151,(R (R Z1427 u84 84) u124 124),(R (R Z1427 u84 84) u124 124)⟩,Z2061,Z2785⟩,⟨⟨(R u65 Z837 65),Z3884,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1547,Z2276,Z2900⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2440⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨(R Z1320 u122 122),Z4083,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),Z2627⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,Z2119,Z2805⟩,⟨⟨(R Z892 u84 84),Z3922,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1575,Z2320,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3299,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1826 100),Z2482⟩,⟨⟨Z563,Z3575,Z563,Z563⟩,⟨Z1368,(R Z4113 u107 107),Z1368,Z1368⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,Z1497,(R Z2164 u122 122),Z2838⟩,⟨⟨(R Z948 u84 84),(R Z3945 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,(R Z1613 u64 64),Z2351,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3117 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z3967,Z1035,Z1035⟩,Z1635,Z2379⟩,⟨⟨(R u65 Z408 65),Z3333,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1229 57),Z4050,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1854,(R u121 Z2529 121)⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨(R u60 Z1391 60),Z4135,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R Z2033 u36 36),Z2758⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,(R u60 Z2229 60),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),Z3985,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z460,Z3390,Z460,Z460⟩,⟨(R Z1291 u58 58),Z4069,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1440,Z4156,Z1440,Z1440⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨Z849,Z3904,Z849,Z849⟩,Z1561,Z2297,Z2906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3255,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,(R Z2458 u64 64)⟩,⟨⟨(R Z522 u107 107),Z3510,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1344,Z4088,Z1344,Z1344⟩,(R u70 Z1940 70),Z2638⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2132,Z2811⟩,⟨⟨Z898,Z3927,Z898,Z898⟩,Z1581,(R Z2327 u125 125),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3306,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1158,(R Z4032 u84 84),Z1158,Z1158⟩,(R u100 Z1831 100),Z2486⟩,⟨⟨Z569,Z3589,Z569,Z569⟩,⟨Z1372,Z4117,Z1372,Z1372⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,Z1509,(R Z2168 u122 122),Z2843⟩,⟨⟨Z956,Z3949,Z956,Z956⟩,Z1617,Z2359,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3124 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1043,Z3971,Z1043,Z1043⟩,Z1639,Z2383⟩,⟨⟨Z417,Z3341,Z417,Z417⟩,⟨(R u121 Z1249 121),Z4055,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,⟨Z1396,Z4141,Z1396,Z1396⟩,Z2040,Z2768⟩,⟨⟨Z814,Z3876,Z814,Z814⟩,Z1533,Z2236,Z2889⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3231,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2422⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨Z1301,Z4073,Z1301,Z1301⟩,Z1905,Z2594⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1456,Z4161,Z1456,Z1456⟩,(R u57 Z2081 57),Z2794⟩,⟨⟨Z860,Z3908,Z860,Z860⟩,Z1565,Z2304,Z2910⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3259 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2464⟩,⟨⟨Z531,Z3551,Z531,Z531⟩,⟨Z1353,Z4093,Z1353,Z1353⟩,(R u70 Z1949 70),Z2644⟩,⟨⟨(R u71 Z720 71),Z3782,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,(R Z2142 u58 58),Z2819⟩,⟨⟨Z913,Z3932,Z913,Z913⟩,Z1585,Z2332,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3313 u124 124),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1184,(R Z4037 u84 84),Z1184,Z1184⟩,(R u100 Z1838 100),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,⟨Z1376,Z4122,Z1376,Z1376⟩,(R u71 Z1993 71),Z2736⟩,⟨⟨Z771,Z3829,Z771,Z771⟩,Z1513,Z2175,Z2847⟩,⟨⟨(R Z974 u52 52),Z3953,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1621,Z2363,(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u60 (R (R Z3076 u52 52) u58 58) 60) u188 188),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1011,(R Z3960 u107 107),Z1011,Z1011⟩,Z1626,Z2369⟩,⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1210 u84 84),(R Z4042 u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u100 Z1846 100),(R u57 Z2503 57)⟩,⟨⟨Z590,Z3616,Z590,Z590⟩,⟨(R u60 Z1382 60),(R Z4127 u107 107),(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨Z781,Z3837,Z781,Z781⟩,Z1519,Z2194,Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1054 u69 69),Z3978,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1655 1),Z2394⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u121 Z1258 121),Z4061,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1883,Z2568⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1423 u84 84) u124 124),Z4147,(R (R Z1423 u84 84) u124 124),(R (R Z1423 u84 84) u124 124)⟩,(R u100 Z2049 100),Z2782⟩,⟨⟨(R u65 Z832 65),Z3881,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,Z2262,Z2896⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3242,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z3999,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1721 100),Z2435⟩,⟨⟨Z490,Z3485,Z490,Z490⟩,⟨(R Z1317 u122 122),(R Z4080 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,(R u121 Z2107 121),Z2802⟩,⟨⟨Z878,Z3918,Z878,Z878⟩,Z1571,Z2313,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3293,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1778 100),Z2475⟩,⟨⟨Z556,Z3570,Z556,Z556⟩,⟨Z1365,Z4098,Z1365,Z1365⟩,(R u7 Z1962 7),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,Z2154,Z2835⟩,⟨⟨Z942,Z3942,Z942,Z942⟩,(R Z1609 u64 64),Z2341,(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3111 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,Z3964,Z1031,Z1031⟩,Z1630,Z2376⟩,⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1216,(R Z4047 u84 84),Z1216,Z1216⟩,(R u100 Z1850 100),(R u121 Z2523 121)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,⟨Z1387,Z4132,Z1387,Z1387⟩,Z2011,Z2753⟩,⟨⟨Z789,Z3854,Z789,Z789⟩,Z1525,Z2224,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),(R Z3982 u84 84),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2401⟩,⟨⟨Z454,Z3385,Z454,Z454⟩,⟨Z1269,Z4066,Z1269,Z1269⟩,Z1890,Z2580⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1428,Z4152,Z1428,Z1428⟩,Z2064,Z2786⟩,⟨⟨Z840,Z3886,Z840,Z840⟩,Z1549,Z2278,Z2902⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3246,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1105,Z4005,Z1105,Z1105⟩,(R u100 Z1730 100),Z2442⟩,⟨⟨Z503,Z3501,Z503,Z503⟩,⟨(R Z1321 u122 122),Z4084,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1925 6),Z2629⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2122,Z2806⟩,⟨⟨(R Z894 u84 84),Z3924,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1576,(R Z2323 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1827 100),Z2483⟩,⟨⟨Z564,Z3578,Z564,Z564⟩,⟨Z1369,Z4114,Z1369,Z1369⟩,(R u7 Z1971 7),Z2721⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,Z1502,Z2165,Z2839⟩,⟨⟨(R Z949 u84 84),(R Z3946 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1614,Z2356,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3118 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,Z1636,Z2380⟩,⟨⟨(R u65 Z409 65),Z3335,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1234 57),Z4052,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R u121 Z2531 121)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨(R u60 Z1393 60),Z4138,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R Z2034 u36 36),Z2764⟩,⟨⟨(R u1 Z804 1),Z3873,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1530,Z2230,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1076 6),Z3986,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2412⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R Z1292 u58 58),Z4070,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1450,Z4157,Z1450,Z1450⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨Z854,(R Z3905 u84 84),Z854,Z854⟩,Z1562,Z2299,Z2907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3256,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),(R Z4015 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,(R Z2460 u64 64)⟩,⟨⟨(R Z525 u107 107),Z3515,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1345,Z4089,Z1345,Z1345⟩,(R u70 Z1941 70),Z2641⟩,⟨⟨(R u7 Z706 7),Z3776,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R Z2138 u58 58),Z2814⟩,⟨⟨Z902,Z3928,Z902,Z902⟩,Z1582,(R Z2328 u125 125),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3310,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1163,(R Z4033 u84 84),Z1163,Z1163⟩,(R u100 Z1833 100),Z2487⟩,⟨⟨Z572,Z3591,Z572,Z572⟩,⟨Z1373,Z4118,Z1373,Z1373⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨Z761,Z3826,Z761,Z761⟩,Z1510,(R Z2169 u122 122),Z2844⟩,⟨⟨Z962,Z3950,Z962,Z962⟩,Z1618,Z2360,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3158,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1045,Z3972,Z1045,Z1045⟩,Z1640,Z2385⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u121 Z1251 121),Z4056,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3663,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1402,Z4142,Z1402,Z1402⟩,(R u100 Z2042 100),Z2770⟩,⟨⟨(R u65 Z821 65),Z3877,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,(R u60 Z2239 60),Z2890⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3232 u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2424⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨Z1303,Z4075,Z1303,Z1303⟩,(R u6 Z1909 6),(R Z2615 u52 52)⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1457,Z4163,Z1457,Z1457⟩,(R u57 Z2083 57),Z2796⟩,⟨⟨Z863,Z3910,Z863,Z863⟩,Z1566,Z2306,Z2911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3260 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1130 7),Z4019,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1768 u36 36),Z2465⟩,⟨⟨Z540,Z3563,Z540,Z540⟩,⟨Z1354,Z4094,Z1354,Z1354⟩,(R u70 Z1950 70),Z2645⟩,⟨⟨(R u71 Z721 71),Z3783,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2144,Z2823⟩,⟨⟨Z919,Z3935,Z919,Z919⟩,Z1586,Z2333,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3315 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1191,(R (R Z4038 u84 84) u107 107),Z1191,Z1191⟩,(R u100 Z1839 100),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3611,Z577,Z577⟩,⟨Z1377,(R Z4123 u107 107),Z1377,Z1377⟩,(R u71 Z1994 71),Z2738⟩,⟨⟨Z772,Z3830,Z772,Z772⟩,Z1514,Z2181,Z2849⟩,⟨⟨(R Z975 u52 52),Z3954,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1622,Z2365,(R (R Z3050 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z3961,Z1013,Z1013⟩,Z1627,Z2371⟩,⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1212 u84 84),(R Z4043 u84 84),(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u100 Z1847 100),(R u121 Z2516 121)⟩,⟨⟨Z596,Z3619,Z596,Z596⟩,⟨(R u60 Z1384 60),(R Z4128 u107 107),(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨Z784,Z3839,Z784,Z784⟩,Z1520,Z2195,Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1055 u69 69),Z3979,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1659 1),Z2396⟩,⟨⟨Z450,Z3380,Z450,Z450⟩,⟨(R u121 Z1260 121),Z4062,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,Z2570⟩,⟨⟨(R u6 Z641 6),Z3707,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1425 u84 84) u124 124),Z4148,(R (R Z1425 u84 84) u124 124),(R (R Z1425 u84 84) u124 124)⟩,Z2051,Z2783⟩,⟨⟨(R u65 Z834 65),Z3882,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1541,(R u100 Z2264 100),Z2897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3243,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4000,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1722 100),Z2436⟩,⟨⟨Z493,Z3486,Z493,Z493⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),Z2625⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,Z1466,(R u121 Z2109 121),Z2803⟩,⟨⟨Z880,(R Z3919 u107 107),Z880,Z880⟩,Z1572,Z2315,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3294,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2476⟩,⟨⟨Z557,Z3572,Z557,Z557⟩,⟨Z1366,Z4100,Z1366,Z1366⟩,(R u7 Z1965 7),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,Z2156,Z2836⟩,⟨⟨(R Z945 u84 84),Z3943,(R Z945 u84 84),(R Z945 u84 84)⟩,(R Z1610 u64 64),Z2346,(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3112 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z3965,Z1032,Z1032⟩,Z1632,Z2377⟩,⟨⟨(R u65 Z402 65),Z3328,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1220 57),Z4048,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1851 100),(R u121 Z2525 121)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,⟨(R u60 Z1388 60),Z4133,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z2019,Z2754⟩,⟨⟨Z790,Z3861,Z790,Z790⟩,Z1526,(R u60 Z2226 60),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),Z3983,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z457,Z3386,Z457,Z457⟩,⟨Z1270,(R Z4067 u107 107),Z1270,Z1270⟩,Z1892,Z2583⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1433,Z4153,Z1433,Z1433⟩,(R u57 Z2067 57),Z2787⟩,⟨⟨Z845,Z3898,Z845,Z845⟩,Z1550,Z2280,Z2903⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3247,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,(R u100 Z1731 100),Z2446⟩,⟨⟨Z506,Z3508,Z506,Z506⟩,⟨Z1322,Z4085,Z1322,Z1322⟩,(R u70 Z1935 70),Z2630⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2124,Z2807⟩,⟨⟨(R Z895 u84 84),Z3925,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1578,(R Z2325 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3304,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1828 100),Z2484⟩,⟨⟨Z565,Z3579,Z565,Z565⟩,⟨Z1370,Z4115,Z1370,Z1370⟩,(R u7 Z1974 7),Z2722⟩,⟨⟨Z755,Z3805,Z755,Z755⟩,Z1505,(R Z2166 u122 122),Z2840⟩,⟨⟨Z952,Z3947,Z952,Z952⟩,Z1615,Z2357,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3122 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z3969,Z1039,Z1039⟩,Z1637,Z2381⟩,⟨⟨(R u65 Z411 65),Z3337,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1235 57),(R Z4053 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,(R u121 Z2532 121)⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨(R u60 Z1394 60),Z4139,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u100 Z2038 100),Z2766⟩,⟨⟨(R u1 Z806 1),Z3874,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,(R u60 Z2233 60),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1077 6),Z3989,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R Z1293 u58 58),Z4071,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1451,Z4158,Z1451,Z1451⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨Z856,(R Z3906 u84 84),Z856,Z856⟩,Z1563,Z2302,Z2908⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3257,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2462⟩,⟨⟨(R Z526 u107 107),Z3546,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1346,Z4091,Z1346,Z1346⟩,(R u70 Z1944 70),Z2642⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R Z2140 u58 58),Z2815⟩,⟨⟨Z905,Z3929,Z905,Z905⟩,Z1583,Z2329,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3311 u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1170,(R Z4034 u84 84),Z1170,Z1170⟩,(R u100 Z1836 100),Z2488⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,⟨Z1374,Z4119,Z1374,Z1374⟩,(R u71 Z1988 71),Z2732⟩,⟨⟨Z768,Z3827,Z768,Z768⟩,Z1511,Z2171,Z2845⟩,⟨⟨Z972,Z3951,Z972,Z972⟩,Z1619,Z2361,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1048,Z3975,Z1048,Z1048⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u121 Z1252 121),Z4057,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1404,Z4143,Z1404,Z1404⟩,(R u100 Z2043 100),Z2771⟩,⟨⟨(R u65 Z824 65),Z3878,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,(R u60 Z2242 60),Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3233 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1093 70),(R Z3995 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1715 u36 36),(R Z2430 u107 107)⟩,⟨⟨Z473,Z3469,Z473,Z473⟩,⟨Z1306,Z4076,Z1306,Z1306⟩,(R u6 Z1912 6),(R Z2616 u52 52)⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1459,Z4164,Z1459,Z1459⟩,(R u121 Z2096 121),Z2797⟩,⟨⟨Z866,Z3912,Z866,Z866⟩,Z1567,Z2307,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3261 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1769 u36 36),Z2467⟩,⟨⟨Z545,Z3564,Z545,Z545⟩,⟨Z1355,Z4095,Z1355,Z1355⟩,(R u70 Z1951 70),Z2646⟩,⟨⟨(R u71 Z723 71),Z3784,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2147,Z2824⟩,⟨⟨Z935,Z3936,Z935,Z935⟩,Z1587,Z2335,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3316 u124 124),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1193,(R Z4039 u84 84),Z1193,Z1193⟩,(R u100 Z1841 100),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨(R u60 Z1379 60),(R Z4124 u107 107),(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨Z775,Z3832,Z775,Z775⟩,Z1516,Z2185,Z2850⟩,⟨⟨(R Z976 u52 52),Z3957,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,Z2366,(R (R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3106 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z3962,Z1019,Z1019⟩,Z1628,Z2372⟩,⟨⟨(R u1 Z382 1),Z3321,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1214 u84 84),(R Z4044 u84 84),(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u100 Z1848 100),(R u121 Z2519 121)⟩,⟨⟨Z599,Z3620,Z599,Z599⟩,⟨(R u60 Z1385 60),(R Z4130 u107 107),(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨Z786,Z3840,Z786,Z786⟩,Z1522,Z2196,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1056 u69 69),Z3980,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z451,Z3382,Z451,Z451⟩,⟨(R u121 Z1261 121),Z4063,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,Z2571⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1426 u84 84) u124 124),Z4149,(R (R Z1426 u84 84) u124 124),(R (R Z1426 u84 84) u124 124)⟩,(R u100 Z2054 100),Z2784⟩,⟨⟨(R u65 Z835 65),Z3883,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1544,(R u100 Z2267 100),Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3244,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),Z4001,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2437⟩,⟨⟨Z495,Z3495,Z495,Z495⟩,⟨(R Z1319 u122 122),Z4082,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1923 6),Z2626⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,Z1468,Z2117,Z2804⟩,⟨⟨Z889,(R Z3920 u107 107),Z889,Z889⟩,Z1573,Z2317,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3298,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u107 107),Z2477⟩,⟨⟨Z559,Z3574,Z559,Z559⟩,⟨Z1367,Z4101,Z1367,Z1367⟩,(R u7 Z1967 7),(R (R Z2695 u84 84) u124 124)⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,Z2161,Z2837⟩,⟨⟨(R Z947 u84 84),Z3944,(R Z947 u84 84),(R Z947 u84 84)⟩,(R Z1612 u64 64),Z2348,(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3116 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z3966,Z1034,Z1034⟩,Z1634,Z2378⟩,⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1223 57),Z4049,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R u121 Z2528 121)⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨(R u60 Z1390 60),Z4134,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2025,Z2755⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,Z1528,Z2227,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z459,Z3388,Z459,Z459⟩,⟨Z1274,Z4068,Z1274,Z1274⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3716,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1439,Z4154,Z1439,Z1439⟩,(R u57 Z2070 57),Z2788⟩,⟨⟨Z846,Z3902,Z846,Z846⟩,Z1555,Z2283,Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3254,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1116 7),Z4011,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1733 100),(R Z2456 u64 64)⟩,⟨⟨Z512,Z3509,Z512,Z512⟩,⟨Z1327,Z4086,Z1327,Z1327⟩,(R u70 Z1938 70),Z2633⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2128,Z2808⟩,⟨⟨(R Z897 u84 84),Z3926,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1579,(R Z2326 u125 125),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3305,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1156 71),Z4031,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1830 100),Z2485⟩,⟨⟨Z567,Z3581,Z567,Z567⟩,⟨Z1371,Z4116,Z1371,Z1371⟩,(R u7 Z1976 7),Z2726⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,Z1508,(R Z2167 u122 122),Z2841⟩,⟨⟨Z953,Z3948,Z953,Z953⟩,Z1616,Z2358,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3123 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z3970,Z1041,Z1041⟩,Z1638,Z2382⟩,⟨⟨(R u65 Z412 65),Z3339,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1246 121),Z4054,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1869,Z2537⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,⟨(R u60 Z1395 60),Z4140,(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z2039,Z2767⟩,⟨⟨(R u1 Z811 1),Z3875,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,(R u60 Z2235 60),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1687,Z2418⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R Z1294 u58 58),Z4072,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1903 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3732,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1455,Z4160,Z1455,Z1455⟩,(R u57 Z2080 57),Z2793⟩,⟨⟨Z858,Z3907,Z858,Z858⟩,Z1564,Z2303,Z2909⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3258 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),Z4017,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2463⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,⟨Z1349,(R Z4092 u107 107),Z1349,Z1349⟩,(R u70 Z1947 70),Z2643⟩,⟨⟨(R u71 Z717 71),Z3780,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,(R Z2141 u58 58),Z2817⟩,⟨⟨Z907,Z3930,Z907,Z907⟩,Z1584,Z2330,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3312 u124 124),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1181,(R Z4035 u84 84),Z1181,Z1181⟩,(R u100 Z1837 100),(R u57 Z2490 57)⟩,⟨⟨Z575,Z3598,Z575,Z575⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u71 Z1991 71),Z2733⟩,⟨⟨Z769,Z3828,Z769,Z769⟩,Z1512,Z2172,Z2846⟩,⟨⟨(R Z973 u52 52),Z3952,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1620,Z2362,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1051 u69 69),Z3976,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2390⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4058,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1407,Z4145,Z1407,Z1407⟩,Z2045,Z2780⟩,⟨⟨(R u65 Z828 65),Z3879,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1536,(R Z2245 u36 36),Z2893⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3234 u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1095 70),(R Z3996 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1716 u36 36),(R Z2433 u107 107)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨Z1307,Z4077,Z1307,Z1307⟩,(R u6 Z1914 6),(R Z2618 u52 52)⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1460,Z4167,Z1460,Z1460⟩,(R u121 Z2098 121),Z2800⟩,⟨⟨Z868,Z3914,Z868,Z868⟩,Z1569,Z2309,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3263 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1142 71),(R Z4022 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1773 100),Z2470⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨Z1356,Z4096,Z1356,Z1356⟩,Z1952,Z2674⟩,⟨⟨(R u71 Z726 71),Z3786,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2148,Z2833⟩,⟨⟨Z937,Z3937,Z937,Z937⟩,Z1589,Z2337,Z2999⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1198,(R Z4040 u84 84),Z1198,Z1198⟩,(R u100 Z1842 100),(R u57 Z2499 57)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨Z1380,(R Z4125 u107 107),Z1380,Z1380⟩,(R u71 Z1999 71),Z2745⟩,⟨⟨Z777,Z3833,Z777,Z777⟩,Z1517,Z2191,Z2853⟩,⟨⟨(R Z977 u52 52),Z3958,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1624,Z2367,(R (R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64) u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429178 ok2429178)
