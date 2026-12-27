import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 14630838362) (lf 57727112241189) (lf 57727112241189)) (lf 56630687899719) (lf 9371954918371161194654)) (node (node (lf 1433745) (lf 3457327) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 10134659209) (lf 3342681) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 15705227350) (lf 1515703) (lf 1515703)) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 9371806279240076607646) (lf 53332555817037) (lf 679987))) (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 17046757502) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 141302345474257)) (node (node (lf 1450129) (lf 3277113) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 116560447045686) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 3228003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 14765695172) (lf 140203907735787)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 17248526497) (lf 123709890977997) (lf 2089179))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 128107132035269) (lf 59930430972003)) (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (node (lf 103366442524836) (lf 125356808634426) (lf 103366442524836) (lf 103366442524836)) (lf 16040714443) (lf 136905372803273)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (node (lf 12685058205) (lf 16644915320) (lf 12685058205) (lf 12685058205)) (lf 14430027926) (lf 9372022478413690945710)) (node (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644392003) (lf 9298167940976811278492) (lf 141304224522429))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 3288719399) (lf 17046839422) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 30238650327059) (lf 3211601) (lf 30238650327059) (lf 30238650327059)) (node (lf 104465954168998) (lf 138551887888456) (lf 104465954168998) (lf 104465954168998)) (lf 123709085573321) (lf 13429734148748914294828)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 11732696719070832541726) (lf 1794139) (lf 132507192074449)) (node (node (lf 56628540153895) (lf 1187975) (lf 56628540153895) (lf 56628540153895)) (lf 125907571876035) (lf 105784551419033653416149022) (lf 141304358969569)))) (node (node (node (node (lf 548871) (lf 3227907) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 15301927012) (lf 57728185999397) (lf 57728185999397)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 12416458901) (lf 3490139) (lf 12416458901) (lf 12416458901)) (node (lf 16711622837) (lf 139652339056726) (lf 16711622837) (lf 16711622837)) (lf 102157552558725185994768402) (lf 9298240007367613317292)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 17248542909) (lf 68725718605901) (lf 206716307046456))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 4899528773) (lf 1013431976714698912)) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 66528037642281)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860077) (lf 126459138850916) (lf 68723570860077) (lf 68723570860077)) (lf 120960574849172) (lf 132507192058063)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 1153025970829459616) (lf 139103053766869) (lf 1794235))) (node (node (node (lf 1122313) (lf 3162391) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 15302008932) (lf 7315365933) (lf 7315365933)) (lf 1044945627757707400) (lf 59930162274341)) (node (node (lf 10182981059645553156100) (lf 3211591) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 1117024664621465800)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971885) (lf 138554572243056) (lf 139100905971885) (lf 139100905971885)) (lf 5839167561) (lf 62129856946225)) (node (node (lf 125905692565667) (lf 1916933) (lf 125905692565667) (lf 125905692565667)) (lf 111063963566275) (lf 53332690034775) (lf 210015244632158))) (node (node (node (lf 1679533) (lf 3309863) (lf 1679533) (lf 1679533)) (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 10256777044238822162438) (lf 3375445) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104465886920854) (lf 123159530176596) (lf 104465886920854) (lf 104465886920854)) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 12819325087) (lf 12765570287955625001034) (lf 132507057660081)) (node (node (lf 88858040197222780681601030) (lf 12080701492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111747322053) (lf 123710025195679) (lf 17249067233)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826474012186542088) (lf 1917063) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486189767) (lf 6510321745)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124826914795126800) (lf 126455917625396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 101165808402568) (lf 3342685) (lf 101165808402568) (lf 101165808402568)) (node (lf 34638710399003) (lf 15705260122) (lf 34638710399003) (lf 34638710399003)) (lf 51132995625029) (lf 62129856897071)) (node (node (lf 15100813471) (lf 57349) (lf 15100813471) (lf 15100813471)) (lf 12819243169) (lf 53332555767837) (lf 17181909176))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 1053937981860438178) (lf 12483436602) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436416069) (lf 1153045214430625952)) (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (node (lf 33538661834789) (lf 136351656640566) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 3506533) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658617006051033448476) (lf 138553766936676) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 5839052823) (lf 131407411994831)) (node (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 123709890928797) (lf 208915598770268))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 1917073) (lf 11879686309) (lf 11879686309)) (lf 50033081294923) (lf 13134568224772871192612)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (lf 62128917192783) (lf 1941613)) (node (node (lf 10805813397) (lf 3441009) (lf 10805813397) (lf 10805813397)) (node (lf 34638576148527) (lf 139654889193596) (lf 34638576148527) (lf 34638576148527)) (lf 8120885321) (lf 111225344864161882050265136)) (node (node (lf 1026915284114751620) (lf 16643981317) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505183301) (lf 69825498701855) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 91277957943850287122169894) (lf 15033172008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (lf 8855378520966094717072) (lf 130307900350637)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 17114325175) (lf 12765570287405265141786) (lf 9445818464107210014928)) (node (node (lf 127005875298467) (lf 12483354682) (lf 127005875298467) (lf 127005875298467)) (lf 7822338331541218279556) (lf 140202833862863) (lf 141304224686305)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 32438613270563) (lf 16644104312) (lf 32438613270563) (lf 32438613270563)) (lf 127008023044291) (lf 123710025212065)) (node (node (lf 401425) (lf 3424567) (lf 401425) (lf 401425)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (lf 15906611405) (lf 57731273269289)) (node (node (lf 50031738724379) (lf 3375457) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 139652607492186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6241820693) (lf 69826438291503)) (node (node (lf 1843361) (lf 1089553) (lf 1843361) (lf 1843361)) (lf 12685090977) (lf 68725718556701) (lf 2072811))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 10403094675) (lf 3309887) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 136904835915977)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (node (lf 12685107357) (lf 136354877866086) (lf 12685107357) (lf 12685107357)) (lf 12617996332616565440534) (lf 9372026984762366017742)) (node (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 139103053717661) (lf 17249050845))) (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (node (lf 15906218149) (lf 16644186232) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 14295670933) (lf 3244363) (lf 14295670933) (lf 14295670933)) (node (lf 11437260579666835849238) (lf 126457259802696) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 8120967241) (lf 141303419363565)) (node (node (lf 30239321546787) (lf 17046683653) (lf 30239321546787) (lf 30239321546787)) (lf 97926681079912863791333380) (lf 69825364451407) (lf 1153061708313116862))) (node (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 16107044904) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 131407277777063)) (node (node (lf 118209782145171) (lf 3490135) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058262908968) (lf 119861129461846) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 6107603027) (lf 139104396091597)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 14967070875) (lf 9445818464106941382832)) (node (node (lf 1035927981061849222) (lf 14228185172) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8412670172896167501956) (lf 122610245099679) (lf 17249018097))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 15033171975) (lf 31339370061863) (lf 31339370061863)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 127558852591782)) (node (node (lf 12416376981) (lf 3359067) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 12819341497) (lf 68725987057755) (lf 203416228479026))) (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 327697) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 3557187603) (lf 117659958689846) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 3260771) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504365) (lf 136354475212896) (lf 33539064504365) (lf 33539064504365)) (lf 14765695124) (lf 132507192090831)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 17248493729) (lf 139103322218715) (lf 2089147))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 7315267629) (lf 15033171985) (lf 7315267629) (lf 7315267629)) (lf 128106595131529) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 103366442524820) (lf 126456320278586) (lf 103366442524820) (lf 103366442524820)) (lf 14966972615) (lf 1117024664621465828)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (node (lf 16980091061) (lf 16913350780) (lf 16980091061) (lf 16980091061)) (lf 122060220711062) (lf 1974385)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 9298154428528259072156) (lf 1153060608667254972))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 4228259887) (lf 12080021544) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 47832446984211) (lf 3342673) (lf 47832446984211) (lf 47832446984211)) (node (lf 104465954168982) (lf 139651399532616) (lf 104465954168982) (lf 104465954168982)) (lf 132505178595529) (lf 13429788193594314162220)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 11732696719070832476190) (lf 52233044189211) (lf 141303419363537)) (node (node (lf 56628003266595) (lf 327687) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 123710025195735) (lf 17249067257)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 15435874311) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118210990497987) (lf 6510338141)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 87970997764232) (lf 3178845) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711622837) (lf 123159932829786) (lf 16711622837) (lf 16711622837)) (lf 1744981) (lf 1957999)) (node (node (lf 1297054836638056464) (lf 3473791) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819308721) (lf 68725718605853) (lf 141303956185273))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 1153045214564941984)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 62129453998121)) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570860061) (lf 15705342052) (lf 68723570860061) (lf 68723570860061)) (lf 1761367) (lf 132507192058031)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 1153025970829394080) (lf 121510733455517) (lf 1144052859522465978))) (node (node (node (lf 9740205138888510980100) (lf 3211543) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 1044949476249747592) (lf 13134568226422340206660)) (node (node (lf 10537312403) (lf 3227975) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 1117024664621449416)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (node (lf 139100905971869) (lf 139654083887216) (lf 139100905971869) (lf 139100905971869)) (lf 8120885333) (lf 62129856913489)) (node (node (lf 125906229436579) (lf 1917061) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 69825498701915) (lf 210015244632126))) (node (node (node (lf 918828892453732484) (lf 3326247) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243495) (lf 14227767336) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 12282159251) (lf 3391829) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 17114325179) (lf 12765570287955625000986) (lf 141303419314385)) (node (node (lf 88859811120685952352403462) (lf 12214255623) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 123710025162959) (lf 141304224751857)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 16107044871) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023060679) (lf 12986944728738600452128)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 15704948788) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 101165808386184) (lf 3211615) (lf 101165808386184) (lf 101165808386184)) (node (lf 33539064487963) (lf 131956025983066) (lf 33539064487963) (lf 33539064487963)) (lf 51132995624981) (lf 69826572574799)) (node (node (lf 1319069) (lf 1105925) (lf 1319069) (lf 1319069)) (lf 17248542897) (lf 68725987057741) (lf 16712007864))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 1053944579064430763) (lf 13422362641) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 6913040483)) (node (node (lf 5570256915) (lf 3309885) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (lf 100949364644900102929465414) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11658900734477227884572) (lf 139653278580836) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52232641470535) (lf 131407411994799)) (node (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 4765294659) (lf 139103322218701) (lf 208915598770236))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 16107044881) (lf 12685025453) (lf 12685025453)) (lf 50032947060803) (lf 13134568226422339960868)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579666835947558) (lf 119860189937736) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 12684894365) (lf 3457393) (lf 12684894365) (lf 12684894365)) (lf 34638576148511) (lf 6510256201) (lf 13577312605488510795824)) (node (node (lf 1026919682161262724) (lf 16644087928) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042054213) (lf 52232909938767) (lf 17249067231))) (node (node (node (lf 385031) (lf 3457321) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 15301640232) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 14429905047) (lf 3408215) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 136353669906516) (lf 66524279119913) (lf 66524279119913)) (lf 8855446076609906966672) (lf 139104396091621)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 17114325167) (lf 14967087323) (lf 9445818464107210014896)) (node (node (lf 127005875364007) (lf 13422362631) (lf 127005875364007) (lf 127005875364007)) (lf 8412634141899923931268) (lf 140202833862815) (lf 17249050865)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1342097980676988962) (lf 16912449543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 663569) (lf 3522871) (lf 663569) (lf 663569)) (node (lf 1080961229026328720) (lf 139650057355316) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 50029859659795) (lf 3490145) (lf 50029859659795) (lf 50029859659795)) (node (lf 11584825526706189451290) (lf 125359358771296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704818709) (lf 13503521126143398363182)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 17248526521) (lf 105180088500219139439820828) (lf 2072795))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 14362001425) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 136905372803301)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 122609976533143) (lf 9372026984762366017710)) (node (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (lf 5570617411) (lf 9298167940976811344076) (lf 16980484285))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 15906349229) (lf 16912449553) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437260579116744491030) (lf 15705112648) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 69823216672815) (lf 1549291054145634376) (lf 132507192107217)) (node (node (lf 56627600613411) (lf 17046741118) (lf 56627600613411) (lf 56627600613411)) (lf 97926681115943859833552900) (lf 69825364451359) (lf 141304359002361))) (node (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 16643981352) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 128108608413863)) (node (node (lf 118209782210711) (lf 3178841) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 123159664394326) (lf 12416639157) (lf 12416639157)) (lf 5704933443) (lf 139104396091565)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 999920078253801626) (lf 9445818463007429755056)) (node (node (lf 1035927981531652230) (lf 14362001415) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1630279) (lf 140202699579599) (lf 17249018081))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 15033491552) (lf 31339370061861) (lf 31339370061861)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 10805764233) (lf 3391835) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 12819341489) (lf 53332555816989) (lf 2039929))) (node (node (node (lf 873787397950718084) (lf 3293449) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 1187880) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 141302345474209)) (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (lf 7449747535) (lf 57731139051561)) (node (node (lf 87421711769747) (lf 3309923) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (lf 14295793812) (lf 132507192090799)) (node (node (lf 6644097059) (lf 12214255621) (lf 6644097059) (lf 6644097059)) (lf 855787295642878112) (lf 123709890977949) (lf 1925339))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 1044949476249747652) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217803412) (lf 15704997946) (lf 101167217803412) (lf 101167217803412)) (lf 16040714439) (lf 1080992019110461640)) (node (node (lf 6241361941) (lf 3211631) (lf 6241361941) (lf 6241361941)) (node (lf 16980091053) (lf 17047568510) (lf 16980091053) (lf 16980091053)) (lf 122060220711062) (lf 62129856946281)) (node (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13624713411) (lf 9298167940976408625308) (lf 2089087))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 12214255656) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 10256632915856606773254) (lf 3227987) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167352037526) (lf 117661971955796) (lf 101167352037526) (lf 101167352037526)) (lf 132506252353743) (lf 132507057873125)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 12819325111) (lf 51133398278171) (lf 132507191877809)) (node (node (lf 56628540137507) (lf 1105960) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 123710025195727) (lf 141304358904033)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 89464347826477860678582308) (lf 15436144742) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 123157382692916) (lf 62125695672361) (lf 62125695672361)) (lf 15906480331) (lf 57731273498665)) (node (node (lf 101165808402580) (lf 3195229) (lf 101165808402580) (lf 101165808402580)) (node (lf 2039993) (lf 125358956118106) (lf 2039993) (lf 2039993)) (lf 5704933445) (lf 69826572574823)) (node (node (lf 1319071) (lf 3506559) (lf 1319071) (lf 1319071)) (lf 12819308705) (lf 53332555767885) (lf 17181909224))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 129205167022243) (lf 12215001142) (lf 129205167022243) (lf 129205167022243)) (lf 5436416071) (lf 9445746397716005126304)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 15704965174) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 3424613) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723570810925) (lf 131956697071716) (lf 68723570810925) (lf 68723570810925)) (lf 6376054855) (lf 140203907735759)) (node (node (lf 11476983971) (lf 13422362629) (lf 11476983971) (lf 11476983971)) (lf 1153025970560958624) (lf 123709890928845) (lf 2072701))) (node (node (node (lf 900799099506311300) (lf 3227927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 1044949476249731208) (lf 13134568226422340206628)) (node (node (lf 12147925139) (lf 3342663) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 139650460008506) (lf 34638441930775) (lf 34638441930775)) (lf 53331750412365) (lf 16040960235)) (node (node (lf 12684861595) (lf 3375473) (lf 12684861595) (lf 12684861595)) (node (lf 9298010295745849426076) (lf 138555109113976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510272585) (lf 13577312605488510992464)) (node (node (lf 125906229502117) (lf 16107044869) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 69825498701911) (lf 210015244501054))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 14362001448) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 61029808136231)) (node (node (lf 14429642899) (lf 3424597) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 126458065109076) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353737) (lf 139104127639781)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 12819292335) (lf 12765570287955624935450) (lf 141303419314353)) (node (node (lf 100617059360931) (lf 12214919222) (lf 100617059360931) (lf 100617059360931)) (lf 125908377215173) (lf 140202833862871) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678565896) (lf 16107233392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 139273) (lf 3359031) (lf 139273) (lf 139273)) (node (lf 11879702701) (lf 131953475846196) (lf 11879702701) (lf 11879702701)) (lf 14832738501) (lf 66527500755017)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (lf 46734814781461) (lf 69826572574767)) (node (node (lf 15100813469) (lf 1089543) (lf 15100813469) (lf 15100813469)) (lf 17248542881) (lf 68725987057693) (lf 140754200363192))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422562) (lf 13422960712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7047028745) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3211583) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11363464596172608782372) (lf 139650191573046) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 15705358438) (lf 12685107381) (lf 12685107381)) (lf 52232641470487) (lf 140203773452495)) (node (node (lf 55528088969251) (lf 14362001413) (lf 55528088969251) (lf 55528088969251)) (lf 5033730115) (lf 139103322218653) (lf 208915598639164))) (node (node (node (lf 237573) (lf 3244315) (lf 237573) (lf 237573)) (node (lf 15906250925) (lf 16107315312) (lf 15906250925) (lf 15906250925)) (lf 50033081278531) (lf 130307766132933)) (node (node (lf 12147990677) (lf 3162443) (lf 12147990677) (lf 12147990677)) (node (lf 11437260579666835947542) (lf 123158724870216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192781) (lf 62129722662989)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 8120967253) (lf 13577312605488242360368)) (node (node (lf 1026919682631049348) (lf 16912449541) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042086981) (lf 69825364451415) (lf 141304358756543))) (node (node (node (lf 647175) (lf 3522857) (lf 647175) (lf 647175)) (node (lf 11879702695) (lf 15435874344) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 100615985488019) (lf 3424599) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405154423445291048) (lf 138552693194836) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 17114325151) (lf 14832853147) (lf 8892402629997261095088)) (node (node (lf 819750800901554310) (lf 13422878792) (lf 819750800901554310) (lf 819750800901554310)) (lf 8412670170696942895236) (lf 122610245099727) (lf 17249050849)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1342104577746755618) (lf 16912539772) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 1187977) (lf 3178809) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 102266795671606) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 62129454227529)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834533905444192282) (lf 126458870415456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200348022960848916) (lf 13503584177088541343790)) (node (node (lf 2885984291) (lf 327685) (lf 2885984291) (lf 2885984291)) (lf 12685025441) (lf 105181121531399715324264476) (lf 2072763))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 114912455614601) (lf 13060754226330580041762)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893198023) (lf 132506789388489)) (node (node (lf 6241361947) (lf 3506535) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 14899929286) (lf 9372026984762365821102)) (node (node (lf 55528894308389) (lf 15033171973) (lf 55528894308389) (lf 55528894308389)) (lf 6644359235) (lf 8265136760400524181660) (lf 16980353213))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8707709976289488486564) (lf 16912621692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 129757943210180)) (node (node (lf 7822230220957683957892) (lf 3457359) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (lf 123709085573325) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672799) (lf 1549304248285167688) (lf 132507192107185)) (node (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 112713432342723) (lf 69825364418639) (lf 17249067261))) (node (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 16912449576) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 7896026205551422750854) (lf 3227993) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 125358687682646) (lf 12416639157) (lf 12416639157)) (lf 5704933395) (lf 139104127590605)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 1810525) (lf 811091)) (node (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 140202699579551) (lf 17248952545))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 1908841)) (node (node (lf 10805747849) (lf 3440987) (lf 10805747849) (lf 10805747849)) (node (lf 1515701) (lf 138552827412566) (lf 1515701) (lf 1515701)) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341473) (lf 68725718605909) (lf 8121032761))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 1153045214564942032)) (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 123157516910646) (lf 3691405347) (lf 3691405347)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 102815008792731) (lf 3342691) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 139653010145376) (lf 68723570860085) (lf 68723570860085)) (lf 120960574849172) (lf 140203907735783)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 1153025970829459632) (lf 121510733455565) (lf 1925307))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 7315234853) (lf 15301640209) (lf 7315234853) (lf 7315234853)) (lf 936859236700815496) (lf 59930430971941)) (node (node (lf 10182981046450943836164) (lf 3162439) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366241058964) (lf 131953878499386) (lf 103366241058964) (lf 103366241058964)) (lf 16040845519) (lf 1117020816129425608)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (node (lf 16980091037) (lf 136355548954736) (lf 16980091037) (lf 16980091037)) (lf 6510272597) (lf 62129856946257)) (node (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 1826911) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 4228243499) (lf 12482723880) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 1892455)) (node (node (lf 10256777031044682629126) (lf 3277139) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096552431766) (lf 119860995244116) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709085556937) (lf 139104396091627)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 12819325103) (lf 51133398212635) (lf 141303419347177)) (node (node (lf 56628540203047) (lf 12080021511) (lf 56628540203047) (lf 56628540203047)) (lf 125908377182403) (lf 140202833862875) (lf 17249067249)))) (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 89464347790445215167578120) (lf 1916935) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393167559) (lf 6510338129)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 125356405981236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432133) (lf 66528037642343)) (node (node (lf 101165137297544) (lf 3277149) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 5704933397) (lf 62129856897103)) (node (node (lf 15100813471) (lf 3539327) (lf 15100813471) (lf 15100813471)) (lf 17248542905) (lf 68725987057749) (lf 140754200363192))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 837765199746654370) (lf 12482723857) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 1153045214564843680)) (node (node (lf 5570224147) (lf 3195197) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286643) (lf 131953610063926) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 136354743648356) (lf 68723570810909) (lf 68723570810909)) (lf 6376054807) (lf 140203907735727)) (node (node (lf 93469629776035) (lf 13422862408) (lf 93469629776035) (lf 93469629776035)) (lf 1153024871049330848) (lf 139103322218709) (lf 68726792364093))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 12684992683) (lf 1916945) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 13134550210374361710628)) (node (node (lf 14295408787) (lf 3408201) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (lf 62127843434569) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 3408241) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (lf 8120967255) (lf 13577312605488510992432)) (node (node (lf 810742502000967812) (lf 16107217008) (lf 810742502000967812) (lf 810742502000967812)) (lf 55531042021443) (lf 69825498701903) (lf 1720444884026638398))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 14630469672) (lf 7449600047) (lf 7449600047)) (lf 1053962173263995074) (lf 13208364209916567371846)) (node (node (lf 12282224791) (lf 3490133) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 15705210964) (lf 66524279136309) (lf 66524279136309)) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 12819292319) (lf 12765561280206010400794) (lf 132506789224625)) (node (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 123710025162911) (lf 17249050873)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 270353) (lf 3408183) (lf 270353) (lf 270353)) (node (lf 16174686383) (lf 136351522422836) (lf 16174686383) (lf 16174686383)) (lf 15906480325) (lf 66527500754985)) (node (node (lf 50029859676187) (lf 3342687) (lf 50029859676187) (lf 50029859676187)) (node (lf 11584834534455804051498) (lf 138553095848026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241820741) (lf 69826438291535)) (node (node (lf 15100813469) (lf 1187845) (lf 15100813469) (lf 15100813469)) (lf 12685090993) (lf 68725718556749) (lf 2089213))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 99135754491495030974873608) (lf 6778806307)) (node (node (lf 10134659219) (lf 3277119) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782356) (lf 109963645616186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 132506789404873)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (node (lf 12685107373) (lf 131956831289446) (lf 12685107373) (lf 12685107373)) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (lf 6644342851) (lf 139103053717709) (lf 1711436585126035516))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 12684992677) (lf 16643981329) (lf 12684992677) (lf 12684992677)) (lf 1486230763086635074) (lf 130307766132901)) (node (node (lf 14295474325) (lf 3195211) (lf 14295474325) (lf 14295474325)) (node (lf 11437233557518980268054) (lf 125357748158536) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 69823216705583) (lf 8120868937) (lf 13577312604388730732592)) (node (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 52232909938719) (lf 17114718431))) (node (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1916968) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 131407277777095)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405189058262908980) (lf 139652204838996) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 5839167571) (lf 132507057823917)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 14967070923) (lf 9445818464107209818288)) (node (node (lf 1035923583015338118) (lf 14227767303) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412670172895966150788) (lf 140202699612375) (lf 141303956250849)))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 17046683655) (lf 96218878664867) (lf 96218878664867)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 1319057) (lf 3211577) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 3195235) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844155546) (lf 15705309280) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253) (lf 132507192090855)) (node (node (lf 6644080675) (lf 1089576) (lf 6644080675) (lf 6644080675)) (lf 17248526513) (lf 123709890978005) (lf 2089195))) (node (node (node (lf 581639) (lf 3490067) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 128106595147913) (lf 1876069)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 123157785346106) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 136904835899593)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 16108044400) (lf 12685058221) (lf 12685058221)) (lf 14899929238) (lf 9372026984762097385646)) (node (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 5570650179) (lf 9298167940976811344028) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 1433647) (lf 17046683665) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595533) (lf 68726792429613)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (lf 11732412989545260630046) (lf 1549304248956256328) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 1187847) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 69825364418591) (lf 141304358969585))) (node (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 17046683688) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 130857454854310)) (node (node (lf 10805764245) (lf 3277145) (lf 10805764245) (lf 10805764245)) (node (lf 136901614297269) (lf 126458199326806) (lf 136901614297269) (lf 136901614297269)) (lf 6107619411) (lf 139104127590573)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 140200551833759) (lf 53332555817045) (lf 811059)) (node (node (lf 22542605918217) (lf 14630469639) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 9371954918371161194702) (lf 9482770506747171700960))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac06f802f005a00ac01482cd0d0e1fec3f787f9137a27544e68849134a318c4d4829f064e0aec445888f1026205c467892f17be26b426b843707f614c42a089b490930bb44ce42f781d21ec2166c2eb0f2503a65f9897480030b4417589d100021fec3f187f9177a26f2000c9d105a20bac4d087930002264416680e905ee21244b8889c859b1fe44e687e313b21fec4de82eb01be265c4c98027059a30bc4d6804d021e036462f4c2f8d722f7c64489c497bf1a1c35f86b9190d0b464e882d1102b0c343c842d193a20b4440a830d0fc61fe45dec9d9139a17342a689ad0f261a1c35f86b9138231dc4e242d193a226d418680df0f260b445de89ad0aa620525decc2f03ae2ef417289a485a3274416888158ff626f2168c9b501be274429f85c7061a20544d087930d0e00b4015802917be0a7415c888911161f8c40e881313b2260c437899d0f9a0b441084bdf936a037c4e8853f0a82130c1fd8687005e00a40008991134a03a4424880311f615745ef888b111e204c40b88cf125e10dc6468c4c97bf2f744d48bdf05c523c64b488f4902b2054628486d930a23c240ac8150fc627643fd89bd0b9a0c2c06f854d135a1e4c4ce886d0d7230bc61c89a497870c2c3c94815936a0c2c3c9879101be265c4c98027102a26946148bc3072a075c0888c2f0099205618587910ff626f43c988151362154c4d68bbd185d205618587910ff227343f189d901be265c4c9802701b220546454c8f976e24a262fc553136130be34386bf0d72317c6174c8d8d0e1ad435d8c87990e2712645c04d021d3226386892f0f96205c4c54c5f938a317c4e04c8797d62702642c07d06be22de41c8947116d22be4b988ae99071b9432f4bd78d2e1ab45eb4c538946314a40dc81b12dd2f5e5eb89c4922f0cd4160483d922e204603e881110793206193831898ef1c345f58c770f9121b634387e313b200b40148c0b17860d3c0eb87cd130620744ce886d042131fe1e1841e902b14fc2a084c307f6171c2098815138931f614e82b898f70bfc3c94c5f98be2faa61dc6f500d521d640d887497c31b943ba48158e1a1f244c18989103a2054436893917c2269461d86750d2626725f0c30317c21e4c0eb8c2e98f31c5c3e4487192d221c263bcbf3125131d65b987b497d700bc0168bea98e70fb432e4c718df21bec0a8806a98df1bd43bd4c498df23122636c37118152dce5b9888c98d71c34634c6330cdd319e319867298cb18cc38686890ce1318e1b282e298c317343e64c5f925621ba62ec4130cf924663e48bf31231316e140809098b31aec3c64c578d6a1e3262ac2ff0f21314e25287c8985f00b40148687185d31461848790989f25e44454c4d89ae2732625c5e30a7d24ae4bc892a98931bec0354c47912a21b261dc541082630ea5fbcb6f0e1a2fda622c6c10f19310e1f686609883104c2a14c3f87d214825dec1d7177a30ea61ec81512cd21464b88850987727140f0899c987307844e24c378f9a12c43e5483580fa048c41a885392e6214a61ac6d30d122eca619cbf50f9930c638987c8985f08444ce4c2d92d624ec3384c2b87de01aa614c2ff05c5309e40b8872984b1e0c444898512ad308e37f806a984306ac1184c1f90a625cc4254c1d8f6a306e4b28c1992f225da60bc7fb0f1930565f988889827171c3e64c118fbe1e32607c813126d30362e587cc98170bec1714c0989da18ba603c5ed0a7d2fa65f48872980b17e42a24c039036224a600c34500d52ffe3e689d891df25944bc888b0571206640c88ee97fb1fbc3c848eb92f223aa5fdcb9f111d2fe62d7852097ef1f2c5fac96317e726144c14bf18da627025f7cbb712c52036406812297db160c3da4beb8c66193a5f4c95512d5219e4b0886697cf0c0c3c74be5862e228e40e88a297c72f7c1744be1932e264c18182e706de0db40484bdf932e264c1bc837701212f7614f8bdb805a00ac15c4bd986061e425ebc9ad17ab104c2a04bd38d7a2f461f6844c979f1ac43c64bcd86121fe43c74bcb8bde18ba5e4c837119725844654bc580fa2f1441a4bc787da198a5e2c80710f2086a5d2c7e90bda18ba43ecba51115203642b880d10fa086a5e1c2ff05c92f0635a8bbf8fee1e325dec4130d721a0a5ddc94710f92ee614f832705692ede4c28934976b0f4c3274bb38c6619325d8c7e10f212ebe19f806a975b198432f84970dee01aa5d5c6610cbe125c1f84ba9898a0a140484ba792562e964bc89649277255449d4ba38362198a5d0c54915a92e7e40b892e973b07841694b9b900a00425ccc1cf0cc52e5e343878c972b0f2c2924b93906a2e4602e8829900e20a25c7c803018620064008010971b004402e880112e2209a5c5c2d31713258c44ac98511292e1e34d864c97072e0c4194b8591aa2e0e4b888de97030d543e54b7f882614f25bec3d315a92dee0f281e716f3004403e880512e620d25bbc83500f92dd63d88b73902a25ea5b8c0f30a812dbe347878896db1a6c3c44b6b87da2b525b4c0d90a492d9e548868f15292d96576868f15e12d8e5a9852107da2d865b08afb0ab22b425b0c54f0aa22b525afca9f0aa22a8a5aecb5b165e2ce43448b4696b72d6c594868f16592d6e345869b166d2d6657e854f16352d4e5a98b5796aa2b942a78ae896ab15542a58afa96a72bcc58285471645) (q (ReplayFast.packedGroup 6 0x34d2409ccc700be018c2e085c3102617dc698857d0bee259a673c3ed16d1259e52c8a5d12ce2f466708a2892cf028c04f862f19ce25ec4b48967197a2f4469ac7fd14a932f667e8cbd145934ce1c482c09a63028c04f87fb0c5d204e2fb80a3013e017c0318cc70b8218bc4098d2f8fd22982409c5f70146027c02f8063198e170431788131a5b1fec52c4d298f4e28c2409ccc700c6017c2e18a41147a175440989831a521a1c35f87c914b228944c4896912ce1e2467082f3145134ae35f89829a53260c35986bd149a1c3452a4d2797ea1e2266bc0a3013a1a1c3478cd70895349620c853c9a2b028c0508d149a4715645224d2193161d544a9c95512a5347e3598c729a3b1af46394d1b8d7a1dea41bc83700f93466357865c9a2f1c2c3bb4d158de61dda48dc91d12352f463c48b6f17a21a9c5268a3d16fe28d2687c96516dd33de04f809d061633ea674c6d10cbd338604f809d01b20c1c0894cc3864e1ed25e8cb6d0f1215445248687130628d22fbc5f713371e7c5284983814602745e8497783c20b5a409c551146917de2fb899b010601fc302859f0c0d17de67489770bee1e4452c45f799d2330c51685f719c22974530899b0b8e15f467e881292ef33a46618a2d0bee338452e8a611336171c2be82eb061a2964409c81314aa329c6878a48903b1c343e448138146028467b86870f12258c4b2881d1026260c4bb87c90f621c2c368877699ef028c0508cf6994f2db43698ca69a1f343c689c81d130634463e6835519d5343e05180a1013a258c4ba87890f621a1c368877b14aa1a9c5e88a349a1b1f24685cccb0ce932b63198cac9a132edc4ba4d078efe19c2674c5f7010601fc6744d058e9a340e4c18d01930a253267fc0a3013a1a1c351844d07da292267ec09f013a0bac1778a2919f703640894cf981d21ed267bc77b0ef21b443858cf58f6233ce07487c899e3329c3c44ce78f6a339c1938a3099df1a9c3c44ce98c2e33a2676c365146133ae6738a3099d315cc3014ce78f4e2942672c09f013a338e0798305022133864cd808300fe16a42d786028bef17b402f80630bee1e5c2e04b95817e2e5266fc0d3058d33760de8bb299b70f2c2234cd58d8233520fec1fd0e9d3366368864a99af104c5264bc9979201f266ac5531469334e051809d08261ae42254cd183c219c2607c1e10f0619c46078958999f0b4c666c989113325a444c4ccb931233264b48938998f1e64528499b94a21e644cd4cc3813e0274660c0f30602044265ec09f013a0bac4f0c0f30221266e4cd806300be17142f185c2933728e451e8cbd013a330c04f81111986027c04e805f1336331c30b830b02160374010878d147228f4051809d01062784031899b19820fdc2a48a350d72108c2234cc18d7e3302663ca39198e28f2661ca3d1472330c663c5471489330e51c8a3d197a28e430b8cc3013e027402f899b198e03ac18280dd0225331e04f809d00fe278407e80b7198b0c340894cc3813e02746618cc514b20c2c0894cc58a9628f2661ca3d00fe278405b80fd18aa32f2660c549146932fe4368962997b152c52c4cbb974e193265cc1f10d0932de0f88682996b17343e44cb389ae1d5a658c3d10c9532be2808800995b07843394cab97120b525cdc321058120164b98804900f201c1e78b9a97272e4c03e4ca9853a0b52413c82700b9329e5ba896690070f4c325480190062002652c07d0e3620ec48a894891ab25c446a4ca3878a12241fb4ca183520b741624c9f8f6a25d440e8983170131be15c82bb05d60c841d74c0189d631ba1a3c34718013276249848f0cb9326e39581ef0cfd32662098ade992f065c2da862a9117106c4454c95893201ac2da8706992704a42bd4c91892a0fc2645c023083219f4341872b03e9317e24a83f697af2f5c62f8a690d3e2b5a62fc6ab0d3a29ca5f1c72b0ef12f5e5968add0d4a29e24c9c7970f362d3c1bdc5cb162905d60ba818107550006000899d06f60bcc4c989a0977b0d0c1614817882219f21bdc99d102e26d4000854b1362153c4de8551135a2ef4297899306f52ef600086a9192227324c9c307102e26d400080df0a96153c4d889bd0332224a40bc99d0002037c4cb8993004e205c4d6804d0d5a15644de819917c614fc08885c7060e0dee1bd89a0902f267400080df132e264c40b82f105e626944d08c0b06de0db462f8090902f2f5c4ce80df17aa15044e2840f19162ef44d289a105fa205a648c001132e009c34386a313820fb4330865d04b21bd403580d70b6214a2646c5eb0c4d205e4ce80010d2e205a439c6b70cfd205e4ce800101be00b40148c8b0f1226944b5881705ca21cc0eb8210991700044ce802d005207841088873102e32264b5878897af267400080df17ad224e06c810c9037224c40d878898ef152c4d84c5f881e1502626c1a9058130e61d082c091a725544694c2f8bd62ffe207854297c70bac06f8bdf83320442445c7290cf90dee00080df005a00ac014878912c625944b5881d1026205c4c1888b10e60ae45ee8211053a26a40eb89a505d20d3c1bd8bfe977b000406f802d005600a45eb878912ca25ac4098817111621cc15c8bdd04220a744d481d717c62692497c1d70d09233e1f685289093075c33f42d187da1492000c9d105a20004298c2eb0f21000616889d10002) (ReplayFast.packedGroup 6 0x1eca4f2c0670261273e02380450d0914de29b82d692e306ac4b849b78d521e224d7c1bd177126160698979858a0b0c12b81d092d325a43d849738d721e4a4b8c24d039d25a655f8583157925860dd8bb292bf1a246354025939e00924aec9b712bd256e4d9895c92b3269c4ad495793ae25624aac9bf12ad251e4e98954924f276c4a349259396249a491c9af124924864d18922923f271c490491d9386247a48ac99f123922ee4d58914812326ec45d404180620102026c031009900a604a80390051007600e80908037006c048401980320242012ca150049257e4fe802492bb27e4012495b93da00924acca1d0049255e502802492ab2864012494794420092493ca11004924964fa8024924727a40124921941a009248fca09004924764f28024922b27c401248bb94020092043c087004902160428024808f011c0124045808a0092020c0410049022604480248087010c012405d91760172008c8bb002121ae45d886a80fb245403e4825922a209241fc947107d20b64a3882c901f251c407480b928e202a41dc961107520c64b088309013258440448fd92c223f2430c96110c121364b0884c908b2584422482392c2208a31ec9730c7924364b9890c91af25cc46b487992e621e242fc97310bd210e4b9884290ef25c443b48e792d2239a482c97912b1240e4bc8904914b25e445248e5930a239245ec985120522ae45e88aa816b247405a4909923a242247cc91d11f112ce4aa84b284e32554138478392be1e0a473c95b0f0523964ab878291bb25743c1463d923e18f2440c9270c7920fe491863c9077248431e4839924a18f2284c8e70a1120c64728508896723742594271910209c205ac83f016901f641d807c905b20e403e405d90620172415c82b00b9203e416805c8023203c008480b90160042404c809002137263478dc78d2e29e2684c6891a111c3e386870e991f18cc6474c8b803a322a5bdc03d16f5200e348880296c71e145b14d638c66358a66ec3011ac1325e3468cdc89b31fd464b40e78076039a148c09905210a4e04c82928317025c0c540c78056031a147c099051d071601681c4838300b40e041c3805a070a072c03b01c907a601e81e883d700f40f54407807e101a204c03f08110f6601783d887af00bc1eb43db805e0f6a025c09b09b100a6014804a819300ac06444db8136136a6e2c6bf0f25357e18489169aaf028c6ab4be18d5e2f8263fc04718fd324601b8c9098bf00dc62f4423808e108a20ec047083910860238420883f011c20f43f5806e0fd2026c041009913d605184f489df028c27744f3814613ca278c0a309e1037601980dc8537028414d4ba9808e2ea20fdc04503f507d602281f481fb010c07e43f1806e0fc20eac03503a907e602281f883ef01140fb43f7806e0fda1f9c03707e50fe601b83f883a300d40e841d3806a074a0e7c035039d351e2448d469abb357c6ae4ca3806e328a6e1c54d159d370620d86849b7f06643184dbd8ee612ec3bd4427884e1d326d2cda5159d36ee2a68ae4911b25a44464db98baa2b9a6dbc6870f2536d627f8ae49b671ba4375806a906720cc03e4db18b2a36be19787b49b5b09bc13682d29b570d746d4c5d10f99369e0a282b6905f017448a882e9b4b15445724da3987a1e226d0cacf0ab22ba26cfc58315cd124e3b984930ef1341626b8d05196936760cb83aa9b3718cc5754805900a0042414c28f00ba20a444248c392c2230a6cccc5d15d9365e131826105a523064b988c09b2b340c3a74d938b061ec26c8c1e50c7619c245bc4e70c511c3e387871100fa22dc1b14b8389b62e0c03e4d8f8f4e2bba6c6c5c70a79362e205853c9b13064c0894d878aa22b3a680c3210f6524d668089349b0b17ac29e4d8388c60f226c0c4ff15cd35fe3fe84ed0ef135f63a787b31af730644a74c3b87d61972381c6f718751c0638080690e05231e4b888c69af31934329863507ad24e64b489390ce135de1528355063135d60f882e89ae706040c2853e9ae30d742ef87cc9adf34145c04d6d90fa0ad26b5c5b90b6e01aa6b4c5b30b6a01aa6b3c39b07120b826b2c43f0a81358e345878917de19ca6b0c36f01de0b8a6afc7a10f522b326aecb191ab71e8c55e4bab9756356601b86609aaf124c277495992b21e0a62dc04518b5355601980370a49354e55b8d518aa62afa6a7c29f053a2a726a6ca190121352e3198b34906725c44194d4997f60ad26a3c3c508d5323e3378c8f0c95351601980370a4d213e03e80e51072251c4274b75853e0ad2496c64b16ea24b26a1c6890c952f8605180a10e3e2f82476c96911d935064b4892c9a7334e44c54d3f8fc61e4269ec7f918ad34ee3fc8c509a131b4c6358d090f6123464b488d0913722f444d4d39927619ba401c6330da6200a69bc7b91a631e9452848138aaa28e23dcc5f70146027c02f8063102616f42e187b90c5d34be5fa87c89a5b349c3e64813998e204a4b3c68918d6332c3e648138bee028c04f805f00c617043178d2d12ce204c47accbd1479204e4098a4900be018c2e085f70146027c31789670ffa295452e857d14821b4c3d8897b12d223d4175809d09fe154451a81110226037c28f844707f614e42ea8d2e92cf17dc051809f00be018c2e0862f1a5a17dc02f80630b82204c5248a5d0afa028c04f862f194e))) (q (ReplayFast.packedGroup 6 0x223475dc2b71d7302fc2914eb784d220d2757ceaf06313ad654688150aaa2a5a2dbc5b71a5d3ace20986b71d631c7c33e4eaf9156263a756c6b10d763aae58e870d16413aa640a8555169d37b614487548b6f16dc7528dec8b231554573458d8b2216345c84ea785e6399e14f8e669d4b15547504ea3857214563be85150c9d3a867428af49d2f1e2434386a30d2e1ab43548aeb15da2b3c578841318ba1bcc39586830cbe06a45b881f49bdb3a5c6f64e9f902a2c5274ec70d17013a6e1db83d89d332fec15c4e97902a38a274ac55315a53a4e27d84fd10012ed63528bb49d1f1e645074e858f322bba738c55514f538ae079810c8b6f16dc6974e1f8b8e037c29f45b78b6e250e70f8a988dff141c40445b79ad61bfc7158e8d0b6e38cc73881bd05e60a7c351878912ca313c15a896317e61f3418889431c2a2c5a73fc4ab1725385662782b9017e240c2918e750afa1df42b54943837a0bcc3518c4f057202fc48185231cea15f43be856b1c411b8e371805d128516de7198e710b6e1a1c346869f0d4a3a14722878d1cfd16de74785b71bdb20545a645b79c5238fc0de829f0f1a384462b87910b6e261c3e6860197b238522dbc2eb189e0ae405f85230a4a16dc1f98023078637b429e81830c02180c342808f05ba07d2747ce5f1d1e2d34748cbd915653a3e7148633037a0a7c3c882eb1cea261c3e683031c293a3670d8a7c9d173784744c0f317a93a1e6f98a650f122fd439f4e858f1a2d3273fcb471cfe2ce2741ca4b14162e4a740c1bd1ce939fe35b8e7c9cf71ab456b4e778afa15b273ac92b189e193c5ca82b88dff1bfc6974e7381e614fa37fc6ff1ad639c62e58e229cdf14144824e4383be076c5bc46ff8dfe35ae70b8b508dff1bfc697ce0f1649345669787888dff205471586ff153229f45a682f31ad62cec34b878912c62fcc3e4870d16922d0c3728d1d1a2935ae6b58e43131230f43c486ad0d522b845a48b7f17aa222c73d4e438f921c2c62e8d149ad71acc68ac55915c11bfe37f8e1e938f0fb45ea84130a4a040422446ff938e39cc68a8989187a38a46aa8e4307da260c2908d6b0dfe1972721cde10d2e39c268ac6670f92390c38586f31a2a1dc43b9829918d639ba739c9c71ce6262461e8e290d0e1e241798e1a9ce7199c72186bd1ce5271e73a89c71cfe262461e8e7d1c5215646f08e71146a1aa473b8adc9cff1f24714870b0ab2317472249c79aaa0a7c59c8a75149a271c2ac82f313122b6444683ed0a4214946b580bf0dfe0ae40d886649cfb2dfc5ea8c5d098e39ee0c186029cef31ac379888b0cba39dc1f7877b068e0a646b587c29cf3198432e81cf84b2073a73bcc9d09dd271e3e4870b138e293472186f30ee21dcc14c8e6f9ad632747374e759c7e1acc739ce450ab238a2738c78905e63782737c3470f8539b629087c307de0d1a735c3011cd303cc1714e67864606e415a419b842a084c0cd81ea9ccb2cfc26b8ada9c87390c3e44e6395ea39865928547160d370e5938b090a8e2bda5d0cdc317422ba26e1c5471b85397e39f835505da078472d4e5d913237ba72dcccd1bdd396635d865e9caf0d545ce4e558d621afc56c4e538d7e394618687949c9f0bb45ce4e4d86aa0b52725c9870f913926262841c9c8f1c2c3b84e458f322b6a721ce3f0e1a39063cc8b3e9c7f1e6459a4e3d969e2c9c2a78b089c770fb45714e3981ae14a271bc3e7079138d62a78e0e9c6738bc5984e3185161d52717c799165538ae40a8e2b164a2d342a78b069c5738ac7124e2d86b20d5c5c94e2b9c1e153c714c7991681389e5838e258f322c02711cb171c431e645884e1f8f322a4a70ec11f1719386e3cc8a769c3321144154e178f322d1270ac3551c271e645564e118d721e325e4c03f06ae1f242578bc90811383e3cc8b1e8123290400e801900360242706c29f1209382e3cb8e098f3e2d0a703cabf1572151c55d4df99bf20482702ca87151a151c5444e038c761022427c357109d213642688369c031cfc48289869bff062c407885a91b3115c40488d89bfb18cc4824dfb90b2062a6fbc6351bed37e64298b769bef18dc5bc4df591ae115a6f9cdf305e20bcc5404df394c60bbc5324df19be237cc58585d515f537ce2e585cd15f137c65938b090b922c624c9c993164537be15282d29bdb14941e185409bd72c8c2c18b149bd312e4261844a9bcf29c42a78a6c9bcb13542688b929bc7036c1a082c29bc329c42ac8a689bbf2a7c39f8ab69bbb2c9c2c18b189bb72ccc3518a7e9bb31c0c03583ef0cc5375e13f8283035d37560f786849ba72ac4564873f169d374635b867c9b9f130c25f83c89b9b011c02185409b9732b456244238986108a6accb1f0b062c42656c73f155928465088b3e98d700d46ac473f86aa1f3233bcb3314fe2cf46568ab48c0317fc26386030116060c39f86770a8117fe300808d0bfd28861ef8446943b1a7c3548b2e943302740264a158a4a148c24a85c102aa044c221804c94231b4c5954a0d94f62b2454b89e9165d27f64f889fd0da62c6c2c18b0c93f32be42c18afa92d325a44fc87b0941328142e08520940b14940ac8520940303e417149fd93e227e63d98327151a160c54549f592aa153c4ae4985803e26124f8ccc30f621b4c54749ed951a2a242a78a9693d30c9c36989af16e6) (q (ReplayFast.packedGroup 6 0x223444c8c19114a0b54661831902ce164c4184f4593ee28dc4d88561053e17347a08ae51e87306477b4f418b9e174414f832719861ecc2c98be5172220bc5bb89411e821f2c4c48987111a229441883189e830a7c19382690e2a0c5c37088a7111a26ba5f2c29f17c9386670c80c6991728dc4d889b31472158457982f31e7e1e242ac8b530d0e1a5c3548acf15da322c5784f3f853e0c9c4b289631832313c4528bf3198636c418c87cd0b2617444184b8386aa2e0c5328f351e7b2f6453d4f3b833a08e410d4f398b8e173479bce7314d93cd61aa8a65069e3cce1808f318a9e39a45364b839e2616dc5c182eb0f2216dc7898f2d17053cbe3698d789e5b0bcc7924f2b85321dea792c7a516813c3e0dc82ba984b171c2e68f0e9707205421a483b864e22345ba81b3135e0a7c15b8e6717b60d5c1ac8cc31b62164c418880f1056209c42388771066031c00680ab11ce086c18d88ab131e31e441d48258366086a266caa11ce62b9221ac355086a25ec61e84cd14ae28ac3c4854f0ab21a5c51d8a331d12292a266c327053e10d44bd888d056e02fc5ba81b3135e399c4bf891b12ea2fcc4518c3d06ae0d541ac8561184a1e242a78559099a1a5c35480590b2a04fc09c831b104a1564792861318a62e0a792c5cf178937ee1f68664984b2bcc5588b2f0a4a0fb450c8adf0a9a0c04582883981e6043a266c97b187a0d543c4854f0ab21a5c266882593d627ec4f98e8914151336193897b111a2dd40d9829f056e399c5ed897f123625d45f988a306ae0d642668593104913361ab8359099a2e4442c8b770316173c6298612899b0d5c1ac829f064e2d8c41c84cd0c263b3c6fd4b6386ae0d6414f83270b9e20e67678b76886b0a7c1938cc31b6215f42c9886b086a223461e8bdb16ea399c15b89af036620bc40780bf108e2204063800d015620e447348818a462bca41cc7890d2e20e2435c32714ae28dc40d8a470ab219045194825906220bc792831a886b10d442a88250a9e274242ac54f142d20964c48cb50e1617342958cc30b2615f419387b31b620d5c1ac830f16a6153c2a68adf0c822cbc50681bd135e1b7c4478b91184e20844428b7700520a4463c821504162ce434388488c830fb42904435998615f41938435160a206c5b18afc886b0d541a78641086a19ae73589ea8c8339ac4d2450987ce148221ac989114e330c2c983270f6636c41ab83590ac20a7c284860b0f9210d418d823d172220bc5bb887f12821c4c10d86e1034e30944d744358f920d5c1aa8359053e0c9c418888f1112309c472864103721b7c12188550246002c006866b18f220e4440882510d607ac21a466b80fa20dc41c88230cd610d242ac85510ae208c433882d18f210d40d281ea8c832e44417880f10ca22145bb894110ae31e4389812305221b8400581bd0c8207ac1064831853e399c15b880f014e215c09145099312229c6618593064e1ecc6d88357053e182c418831b047a20bc407887f0436003e005800f0a1120c61ab835506b202cc091885510ae208c4338831105a203c0078c790372399c12181eb111e309c21ac20d041610d40144f139e263aa67548b269e530bcc78dc815169d3c4e2db8f131e363c72793c29f064e1c5438c826916422c7418b86b5114e22ac446898116ea26bc3d981b119d22c6a792c87f04353c8e14f897b12ea223447388a306320c5c0d3821b00ae06e40918f2181860aea78bc29f064e3c7c61b8989130e223460c88a51db2399c66183190b2e3c5c42888269e3f0a7c193882d1066215c78f8cc30f66165c2cc882717cb399c11e8be511113c7e14f897b12ea22344518f1706313c763d28b1e99172f544458e8918ba03c40768c8b0e56006c0214f1b853e0c9c2c78cc312ea228c5f98319062e1f2c3e68269102a39c278cc0c5057539c62e785d10b8e39c4771c58f198625ec446850b0ac20c9c5a98555142e295c5bb88531e2e0bb47714f17853e3b6415b80c302453c4e2db88151e2639c45384f1386ae0d541ac850b0ac23c344de8a43154e2c8c1798f131e2b1e245a985570d2e2b547448b1c9e270bcc14f832712ca306462788a519861ecc7538b751db20adc24281b30186209c428887702463c4610d831a9e1f39cc5824f0d86aa0d3c2aa8ab11ddb0c047764f0b952a1c345484f098aaa2a32783c6b718b93c1646b8b76900f3c0c472864f0552201a781c6370c6a2012780c84d02de0b5277fc4fb09fa201277ec28907593bee2e6881c9cb71aec3588b4916761c340f08e5b0f953be60d6822e909f0d644274ef7912e261c16a8e1f0f993bd627b8b089de72394494864c9de33bbc0f885450bea3b4a777c1f108363b4a776c50b1cd22d4a775c039007a0842774c09501320852773c2d515610996132826d04193b961348b92909b0b546d6884d01cd3b8e7398ab09dc30f2c3314ce5945a339451e4edf87a6194a76ec74f0e9a0a2c6f24edb89ee239a76cc29f064a031415b45b78b6e3b5e3cd8ec69dab05e41d54ed3803a00640224ed1856e04e418c41cf8cc219740d481ce9d9f214c43c821b0636029c0914ecd8dca3b22765c6f10cc53b26357865e9d8f1e945a149c78f121a1c35186970d5a153c5988b3b15c2271c5834ec58daa13543a64ec38316184a40dc1bd0d46206c5ba4ec1837a194a75fc9891d7b) (ReplayFast.packedGroup 6 0x39327a6c3551ded3d1e1808f339cd227b2794c6870d461ab45478c7315092e2e34b81e117161e226fbc97b12ea22f42b58569023e0c542558df711cd3c6e2e38e729d53121c2774e9f9452006400e801b1241380e3d28a92922337bc540480d8b6e20344888a7f1e5229fc1938ddd19863aa457b897b187a22345938b75135e06c45998f1b0f1215643438c4315c5244640685b71d3e0bac4888a7114de3d9c1a7835514ca3d1c53882eb1e61244674f880d0b6e0bb41798e031e66244279ecc1919853cce7b38f731629380e74f82f305da380c488c911154d380e74f82eb0f223a7c17582ed05e616dc4068f4d06ae0d641a7829f162a37ac4e88a1714ae2ac4661897b12ea23c445e8bf30f9239a458284ff0a9a239c2b4856b09560f0408f8b77106e213c40288cb1c0614e26cfc58f1b3d11ce1ab8359053e2bcc58a8deb142e295c27c85cb198625ec4ba897f11ce22f45f9891b0ad215ac3e484ab07820464408882d11b6216c22b818b08e6184a74fc80d0b6e3a7c5388a6f1ece0d3c1aa8a651e663cf2789c4f90186239c2b4819f1e253cce7998a709d3f20342db8e9f1eee20547bccb0b053e0c9c5918f7b1ef2330c7ad888911463df27bcc97b12ea30f45f987890f961f3434386970d5a1c2c7bc8df09eff25944b188a51efb2fcc18c85630f993dee5918ae90b0e330c4bd8975187a2fcc5a987890f96155c34386970e163de656a8c5d16393dde1aa8aa717b23c565858327061e2c8c40d8b1b1e2a3ddc601898112de25a43c486d10d0e1ab46398ad49eef0c9c591881b16362c2c78a8b7503623ddc4bd8c3d0f121a1c3568c4315a93dde1938e671646206c585835706b2290c4de8a03061e25a466184850b162e444178b771282176437086a90e2634527b1c8a516d53c565918355154e2ba42c38cc312f630f478a4e9f901a16dc7b18f67137228fc79f8e9f1eeb1e242a785590d0e1a5c57c8ad31cfa2c3a7b1c8151ec53dce5ec8aa49ec70d541a78f63053e0c9c3d6830f1ed6160c2e58cc312f625d44468c3d17e60adc4d780bf1ede2cbc5588f718602148c292849507da170450c815502253dbe3c4854f0ab21a5c6efcf6d0a4a0fb45688e6b1bbd3db65548afd15ae3a245944f6b962a0d54552834f0a9e39ac57c4f698d0e197a7b1c29f064e3d8c7b389b913fe28fc573858f198625d44518bf3062e1f2c3e68c3704d2174478f4f678b06172c6618f6581d21f321bdc58f198625d45f9855506f61f327b1c8151b313d8622b88db00ba27740084f5f860a37126cccf5f15ce2bcc2c185cb198625ec4ba8c3d17e61e243e4855916a61a1c34b870b1b322b3a7afc35706b20a7c193858f198615544bd8975162a274450b8a57111a22f45f985cb09f22dd415b87c90ad2239c0d980c31e2712ac1e08b78901b203453f8f291e253d760b380ad02453d6e193829f056e02fc7acccc31eaf15f42914f139e26203459385b714fe38ec78d4f5583c219d27a9c6330d1a193a793c169106138ee57b829f064e206c5998f2712f6223415b80bf0ab238ec2924f27864e206c5998af7198615f42ac864115c52e0e14f8eba96d7029c18d883f84ce086a406cf130ac216dc4068a7116d62e0c41aca43137a280c14f8327107e2c8c5f2897b12ea22344518bf3056e0c643e587cd186e04e40538f2702d620d25f2c29f064e330c3d9848517ca242c09e814506323b9615b888d114d20fe5748a43137a0a7c193883f1dca25d44518bf3063205ac3e64ee5853e0c9c66187b30afa12145f28ebd1216229c09e831896d72dac5c1c2f3102a2c8a5b5c355154e0d6441f891197b22c8a485c59b101e243a41fcae9053e0c9c40d8b1b107e25ec4468c3d056e1e2405f86ad16d6149241fcae9064e206c58d8a43137a0a7c66187b30afa3af4453883f028a0adc601896f0f121ab43208ad4907f121414f83270b36242c488890f10a20174733823d1112300c18d896f02461e24005800d01661a5c41f88e4901b3c4c2b085b71706203477282eb1e8e3d461758a251be6153c5368e731cd217e42fa836d003a00647a5c01b12293d1e3c88a7a9dcb2674511829f064e3b4477287cd1312261c4468c19114a2dd415b8cc306320c5c11c819d014e164c417880f10fe215c7a581229dcb3b444f18a23053e0c9c2e885cf1e9225ec4ba888d11462fcc15b8319062e1f2c0538eb69a9b0a7c4b28963189e22945f98b75062e1f2c1238ee4901b0a7c1938f47101a0bac17682f31e9a1f344c48987111a229418c831718320a7c1938cc31b621ecc2be8593047a1e4455889d114ae20ac4228d4d160a153456f8641165e06f415d80a7018d353652c8e731cd217e42fa836d1a993d3e00d89469e9b1e44612cc25156120367a38561053e0c9c768880d1d7f0a7c1938cc30afa3d2475f87cc9e83174419387b317ca330c2c98ed1053e3d044078005007627ac42b82d50246225c45283189da30a7c1938ed090d7158414f832710d620364bd8975111a228c5f98b751cce0adc18c83170f961f340d980a704d21744406486b8ac20a7c1938cc30f6615f42c98be510d63d243e68989130e22344528bdb16ea0c6418b8827036620c443b8f4b80ee086a7a4c60b19853d1e40a8c8a9da336c44bd8975111a228c7684f45946e26c42b0829f064e3d143e68989130e)))) (q (q (ReplayFast.packedGroup 6 0x6f4319870d09a239d2463cb17069e0d545598e6912e637145838b3b118e2cc2435c37b1dae35342db8b17061a1fe45a485cb0e7e1f3443587c89a9b0dec3f785b68b03037c14f82b916ea02fc05283250216031c0c488470c26160440748c789fe18cc47344d193aa286c285842512e6371459d8b310c66259c7628c65120a193c1d9820303b60f5c3aa88bf09a2231c4008503080d322e2e385cd08e530966e28b30938f0a7c1918f0e90d72acc1a7870d167639a44b98647960e17fe2a68ae088e739cc583443586061fbc559437b8bfe191c53d8b2306f60bb4558843515e621ac58a84731ecd21ae591858f198625d45f988a3064e0a7c75a87cd0f960c6418b8c370b8e17441348ee2886b191c53d85ff0b6e1eb41bd82ed15620bac52b8a1713a22c8c3ff8c25086a2c546f58f6719860d3c1ac835712ea39a45f98b050f9213fc2a68df715be2cbc5a083ed0d7a1efe372865c886b191c792437b964629ec193829f10d610d4579837b0b1e330c4ba88a317e60c6418b87cb0f7e1f32435cb2314f60c9c3d6829f10d62c546f58f6719860d544bd8ab1111a0adc4d780bf1ee22cba323c5ff0c8e29c41798f1d1e2a3de23dfc2691ce1191e32382f31be60bac2ff89c714de1efc7b349c785e63d423dfc34f1e61191e2ff83270aaa1efc4c48987111a30f460c8bb90f121ecc0d886470d0e1b444e38a6b1bc237ec53949c78bfe1efc4c38c19198615544e384351916367a4e3c5ff0f7e261c60c8cc30b06262461e886b1ee91efe2ff87bf13c626745118f3518c21f2c3e68c3714da171c2e889c70f1237843058e7316fe330c5328a7512f619a472e49c79da20c9c4b28c1919861ecc2c98d4c8f7f17fc2aa87bf086a3d9c6458ae69327306c66144359b323c3421a47bf8bfe1efc2e5886b1ed63dd44dc8a3f1e7d21ae28584351da2142c21a886a8f7f142c193881b053e0c3c39f87cd069e10d47b58583198625ec4468c3d056e02fc7b745ff8b6e17fc4c48c3d0f7e2c945388b2305e61e2435487f316411efe3df85ff0812264c2aa8af49327262461e8f4705e6155474b8b528f7f1efc4c985ff131230f474389c714f93a1e3df85cb1f1e1e6c7c547bf8f7e102273ec6af0de6197a71cc3011c3703cc7348395022116162c28dde88ab2e444138b7710021c4c22a84b28f7f386c2ff8989187a1efc53e82f30f12153c2ac86870d2e2c1c5708e7d16751efe2ff8989187a386c2db8f8b1d161efc53a868f16de3a1c175854f14da39cc0798e690a820dbc26186028f7f1efc71c4e8b8fe629e271cce870a9e3a2c53647bf933e289434386a70d3629a453983ed0cc2197412c87bf0dfa38e40354f8b8bfe262461e85b705e61e242a785590d2e1aa47c58f8d0fe62cda7c6c6a90d0e1fcc73e8adc9f171aa47c94e1b8bfe262461e879b14fa2d344e3c2f3138d17fe2ff8d2e9bbf04642b544778ad611dc2b845ff8bfe10267148b4c801b031c00680a5081214e25c4c29f189e240c15d80c7001a047c406c4570ae117fe5c4873f0bfe2acc180873f15661f341a7854f1cd22c1a2ffce1b101a2e243e6834f0f921cfc1798f8b1f1a1aa4389870d0f1225944b68c4f12362f74753879b0bfe14ac33585591bbe0c947cb8e6b14553e5e1ab8359069e3e04416885b1f2e39ac5524ddf85e61f341a7873f053e0c3c40d82b7017e377a761cde51d853e362db8b891f161f341a7873f1f1a1e6c73585fe9f37062c416885a9f3307cc3424f8b97121f342db8f8b0e7e3e642ac8b611ce62a7a7ccc7c90e1a1cfc2a78e2516fe39cc5554f979bca2e440c585810c253e560f682e09f271fcc5814f8b8a9e3e2a5c4cb891327264c5a64f91837a2cc27c6c7f3155d2e262e685c70ab23e3453e8b0715c20bcc7398b7f15662cec1aa869703c21e245c48dee9f1b15642e58f8d1f1f1e6c5374f8d8b8e0bcc7c687890d2e1e6c6f88ad316fe2c3a7c6c5c7053e258c44a879b1be22b4c7398b7f154a395c5874f8b86aa1fcc6e94c99853e3262412c8250635374e5578e73160520364068b2516462ba46e9873f0f9a0d3c55383011cd22d526e9cdd30b6d3e263598c5c9efb0d547398aa69ba7171c6e98ae89d6f0a7c15b8319062e030c0b58eb69ba72d542ab8ad51ce62a9c5c087f316421c345bf8b1c99330c946d3480d8b6e0c3c4068c990e7e374c7bbc555154132667bb85cd0b9e174414f8c9915ea28dc4fb8af315422b94179835517023a5c4b28963189e225442682d51bde36b4005800d014a02bc0f08b77057224140de863c993317342e38555169a2ac45828b810fe62d1c3868b390aa6326429e4f7b83660ae27bbca7b1e8f15545354eed92d624ec33a480d8b6e20343e48eed15ea2bcc3f98af10ab21c345678aed1d122d4a776c7cd1d6b0d3c776480d8b8e39cc5a945b78b6e203454d8a63151a3dec54585831d6a3d1c4c4898711323df27a3ca8d1516172c7bb4eb59d6a2a1c531830f152e3d1c4c48987187a30644b486d11e523e1e3c489ed05d637cc7998e7301e615041b6836f09863a7a7a3ca8d1516172c3e6834f0e7e3d1c5404f8584360c727c1c3290f6608f418b4e318e2a38c27c0c35906ae2dda7becc190f1a1e44175830315020d546f781e11522315c35889f115293dee4068e029eef1cfc5ec8a809ee71b7c4b04e4d854a) (q (ReplayFast.packedGroup 6 0x12943094581942a16044fc41378f920a7c308835706aa0d641a78aa115e21c4c7c0882d10f2230442d8e6915ca3b0c2a68059026e2b3c309874b0e8e371457581bd1af120ee2ca883a948327dc509870d0aa6282c4b989f2812f28dc2c78096942b1c4c4fccb2d1b8a2b7241dc5930b1e38b43898af087ff0d5c1ac8327198636c43d985930b1e160c4d88a3713ee2bc436d86d3184a38b457587130f9226244c58cc91076254c6db87931b8a1d543588acf04062bb41ff8674904b2ee4793882492cf2e5415d49418e2e0ffc69c8c7880ab0dec21a83270f5a0a7c2db80550b8e172c4a08df114820c343c98e73142a2a9405f835505da0adc6278ef6928317342e885cb0ff20c9c14f894112ce27e41768f491da225ec4ba888d1132228c15b82d50632029c0738c1f1eb927e62e685cf0ba2172c2e38327053e14042c6860b198625ec4ba888d11462fcc18c83170f961c5403e882d10fe215c4fc812300ae04e410d81b3057527e600580a7138e086a4b3c5cd0b96171c14f89cd14a62c0c6e98e7305da3d0c7a049418b9a171c1aa88ff1ce61e9455648ff8f4a2c02335c28d0db61d3a308c02b005a0aea2c6c9eb1ce627ea280ca2b1ce628ea1edce73155d04fe0d98b6280ab10d4193837b053e16dc1878055027e0c341ed8989130e226460c88a5198636c44b489fd0b26160c36d89b9147e209c428861106323d74280858d154914062c18dc514322b4c71c85008c23160c1a78355154a39a46e2861087b710d402a87cd0e7e0d3c1ed803f007627fc335858313f6330c27f897b0abb23c429c43db827e1f2438687130f9a0d5c1ac873f06f610d402a830d0a160c9c3c2829f07b625ec4ba897f111a228c45e891b1282259c04b84d5905a3e0447f887911ae135409b8f9a89ab184c26b84d50aba13fc47385690782115a04bc09b012e184a4eec7cd06b21cfc5e4884f0a71259e1a78aa512ce39a4569854d15f125061a78583154a259c734861195a614062a689f887b70c3c6618db112d2164c2c186db137228fc716413f8b6e0dec21a80550ff2284c589830d0b063d9c661834f06aa25d45578bf30a0101561bd85b70ff2142c21a8327027e26244c3898b1a82223446888f1183222944a98cc31b621ecc2be859312821b6c369830d00aa00fc4c889dd001200e4503882b0c82230c4f983db09ae1aac21b4055864e1ecc36d8cc30b2615f46d8829f00aa3afc18b8523017e0aec10482050afa148c05f82bb036600b46f286110ea9379638a821b10fe20bc6a6c7a5149d015619387b30db6330c2be8db1053e0d3c1ac835506ae01546f58523184a02fc15b82bb041208143aa87130e1a37ea02ac35706b20c9c14f8523017e0adc15d802d040a309410487550e261c3402a4c25813637924a0c29f139a294c29180bf138e0aec47dc82f037a1b864a086e0827f1fe43e6873f0f920d3c186813f142627ac3868a0b12e639a44f9854d13f504fe39f830d0f9a0d5c1ac834f0f921fe43c28c250e261c346a68dfb12f625d44bf888d1146246c09f8a2b1cd228ea09fc35706b20d3c28583271f0220cc43c88fb1caa165472d813780ae0a7c09f8137104a0aea72ac83311f6142c7cd8e551cb7184c26b855c9cab15f42c985231bd602fc4e38b909bf71e4c1938cc31b621ecc2c986db0da637ac74186b1155239a457e4deb934a39a44da4d4d861a1fe461285610f9a1f24389870d12ce3534478888d1a8201562b089670a161e4c3438dfb1f0237ac460805500b2153472a8ad7037a3cba6fdc54d146537ae3c986870ac2259c1ab83590a160c9c14f8f811022210c466854d1caa2b5c0de86d3057619343be800c9a9b1f2438687130f9a0d5c1ac832712f6330c6d887b30b261b6c36987931a9a270435889c49a9b3a0c358854d15ad259e1ab83590a160c9c14f842512e627145258f81106637144608db7165206f4369896712f625d46a0888d114635e432682bb00b6016431b8ece984b1f341a7873f155e14062808e6916051406280854d15b914063c9868714a627343e6835706b2142c14f842512e6371459b8b2d18f206f43198f81106623044b3897b1a82239c64b864f0a021b741eb4967864e330c6d887b30b261b7c41344d18d621e4a21ace8d06f616dc26887ef086a2bd2463c3050f2510d63fc8b49118e262466489670b8e17345838d4d0ff22d2429e83fb08262cec349870d12be19d459881e1086a37124b3c98713123534186829f184a366459d8e5f1566371459889670c660fec48284f716e22c1a6ccc30d12e53096664834f06aa2acc4b98b3b1b3230945834d999b8a03cc59882e703ae3192612c4f711ce18cc6124c8b89ae1c343a648c78ff22d2446385c70b9a2c1c6458ab30a7a2e043868b3b08263532463c7f916921f3439f87c9069e2acc21a870b0e1a2cec4638d4d8aa62b82463ca5d13ae1ae433e867f081a10440f881f312ae21ae76980f505c5163617682d48b032ddc416858d10b63b0a268ced71a9a2c5c2e5837b0a1616dc3fc8b49061a21ac4c4898d111a226448d84d114322b8426b854d160e38e43c98ab306aa0bb472d8f9113aa296c14f8e670572160405f82d5021e2acc079854d160d1346435898b12a626246648d41130e0dec76b8d4d0b6e2c5c18687f91692172c14f88c712e62cec3498dc51662) (ReplayFast.packedGroup 6 0x216e1e2848907e516164608b91037635e210cc559150907fe2db829f001a276450f8a5f14fe0864193885b169e1fe45a581ff166606f434f86d30f6625ec4be8d4110e222344a98c971d82193415d8b3d079618d431b80bf0a4a2bdc1e983d50b0a03140618ae31042202435c8029105619ac146870b1092083a0ffca7f10b62d3c0ff82eb1b8a286450a4a418aa62c9a50acb2705da2ad41758dc515c6153470d8b0892830e5473441ff94fe07fc5998941135d07fe0ff8941980626046618ddd11a31e945a241ff94fe216c5a78b2703fe2bdc2a98ae30c170c346e241ff864e0a7c15b80bf177206c453f885b169e2c9c4a08ae3142a171c307860b0a9a14946618b09079625ec739853f1132234429e8ab501be0fec16b820103fe10da50aca7f10b62d3c5dc81b11282286442d8b4f177206c4193829f056e02fc4a08ae3164e1fe45a584d71eae330c186811312fe27e60c489679236184a4a0c6bf1885216e59382f30aaa38ea41ac55515ed20960d88ee08ea72e8c15c474b817e149a2c6c3ed0ab22b8a1ffc1bd1d720ae21fec26304250dee2d48640843335ac006c5b706f61fe400685b706f61fbc592832714e2290c4de8a03053e2c8410c83fd15d21d2c3e68c370f961c54186858d12f625d444688a3063205ac5bb83ff09f2239c2c28b1b1d5a1e4a3a5cae9130e30642c6ccc30b0e160678e8b0a8a03069c10d43fd8a02171c2c082ed154e39cc1fe45818a02142c193829f13d220d458d85611be21604661897518322fcc77b87cb154e3ab44634581853e15f42b18523063202fc77245018a160c9c52189bd14060a7c3e68989130e30644528cc30f663e0c18c83170da21b64369813d121620ac417805d1636209c08f8565108a21fc46d88e7034e086c400807b0c722c74358865f03622e2210cc5b706f600343f78b21164a29c41aa8aa70606086457485010b8e1d2c4bd858d1efa223457d8a03137a290c5748f81064e0a7c2c0458d8b8e16323a5c5c706aa2a9c1938a43137a280c66187b30b2e166436d8e2d0b1b39cc2ee8afa8a030034574837b06aa2a9c1a785b70fde2c941938a71148626f4501829f086a14044bd897517e61f243898f810b1a39a457d458d95d226f4501858189ee239c2c08b1b0b0b06f47908f028b0337145d045678b2e16647168519138d140614f832714e22ba450189bd148610d41aa8aa706ae330c3d985870b2e166436d86d31c5a2c6c38987c9130e262c452895309aa371450c8ad50d56133c5d0875515f6081407982bb017e043a26ac82f10fe0c9c14f8824886b0c9c4448c0317e626043e48cc30f661c4c2cb85990db638b210cc00d086a0862259c6391c8510d62e38f7d07fb3c746f8421986f616dc00687ef06aa2a9c181835716422c941938a71148626f4501829f0432261c4c58c19114a330c3d986d90db61b4c58f8b1b1b8a286456a86ab0f263ab43588b1d0f4a2c2c71c858b15f638b441383fd099e250443b84b30c76159c7884219864e29c414f87c90e1a2c744b98ad50d561e4c7568b1b037a1b4c3d9897b1a8222344b38ec0801b003421a82191ece04fa266cc19112d08661bd800d13c6288c21a87850b6e0d641aa835714ca0c0c3fc8a791e721e4c10c8687198625ec4be8975111a254c5f987c90e261c344198a75110622744b986b105f229a45398bb909ae1b4c0df828f0ead08662c1813f94de01563d28a76801b10d41bd85b700aa00347b38327053e04fc2e385d10b9e173410c858f198625ec4ba8c1911322fcc3e584cd07fe28ec28082ed1ded133601d803d13f60b6c252ce7313d50ffe14f897511460c5c134831912f62234308807d105a2ddc43f88571e4613f477f812303663c6210cc13f0b9a171c7b38ae7099a0bb47688f44827f1f344c38c191986163c6cf87a515dd04de32f86630d7e0fc204bcb73198500361aa87f9001a171c2e6830d012e1334280858d06aa171c2e68dd3053e0c9c661897b111a25d4451897d12a61f1c09b813f04321b6c146860f0ea5086614f8cc312ea228c1938359018a173c7c088530b96030c091831b12f62d8c0d3850f11cd04fe15d8209040a06f430785530eaa27e209bc29f064e172c5dc82b71cce3b6409f40978b1e133202bcb73056d0036193830d07fe25d44bf8bf312361f2404b800d0b0629044ba8bf30f920a7c4bd888d0c2225fc48d88bd11460d5c1ac878500ae13e42a985851bee239c2b48581142a0f0402d8df51f01015e3e4888d06ae0d6414f8af10e261352006c3ff12ea2fcc3e48a4107fe25fc48d809712ea2fcc3e488a312f623c4446887106ae0d541ac8327053e04dc02b805b0372271c252800d0186151c2a9883b1f02204441b8f9b10a6238c41188670c26048c01484db06361c34146874b043207ac107483b8e261c5c5578add16063a2459b400d86ae0d541ac834f15422bc4389870d1f0220447cd8843119a184c73480c709ae2b94281800c894b0d5c1aa8359069e163c5508af10e261c347c088111086233473480c715ca140c2a6800c826f0ffc4bf891b012e25d45f987c9053e0c9c4bd888d0c22228c6a0883b026e129402c80c5057606cc0de855310b628547c0485b91da230477f88e71d361472252c7c9053e0c9c446861106ae0d642a98581037a0aec061850f11ce3c0c42c8f810316))) (q (ReplayFast.packedGroup 6 0x2d345e489e105e6258c2e388951bea066458384b30c5618bc559849106aa0b5427880df096e150a5c7c5b71c762e3c71448dd973e23725c7c2f30d5226dc4b58c2709b23b0c4b28c4f1caa2e3c2ab82f3136e25946278e551d093b9601c803d140e3b8e0de8210971f0a7c6278bdb125627cc56b8acf037a397c15c8515171e241272ac2f3053e16bc72a4ee1813602643aa44d98b8e13643cc8ed795b63b462ab8aee89b316bc26c809f014618b226cc7991396136272dc35718471c543e544d99cb6136437ec6fd18453b0e77481bd148d3a6e0cc8301075139b617684b31561396e2d78e6c9c7716dc7148a191c761e6472d4e5d8aae2b5a72dc2f3136e258c5f98b01096632b26c3c54b1b0d38ee2a88e448bef17dc7614e25806600dc4d985af0a5117de04f80a30bee18c26f5c55115b536de2ab8af0971f18d431b8b8e8967066466040b59cb621ac20485c70b6e0bcc4db896b12c62fcc05a8db70f961c3459d8deb183d02d617989b712ca313c753829f17b625ac613892b0d5210942db8e9b1c763b6405a8e2f037a397c77482b9172214544108905005218d431b8211007a2e3a05ac5b70b8e0a7c35482f3136e25944b58c4f17b638ec49d8e3909f2389448285db0bb225b43cc853f0a7a037c1fd8413081e1ce405a8e5d141e293c38684b30ce902d627c829f0186047c05a4ec3813e028c3174e3b85e626dc4b28c4f053e38ec0de82b9017e3a1475fc5af0a4538ee7178e3b1d093a6e2ea854b1d353ae64198eb5903e00a274dc2f3136e2594627829f1d363a5c2d7879b07fe2c3274dce3b1d2f1e6c5734e8b80523a1e10a821104c20a4273ac54b15e1396e212826d0b6e21ac72d8a1b14b62d345e482f30d5225ac4b18c2717e61f3439f87c9069e0d641ab8ab30e1a1c4c41b882310ce00a40cc83011dfa066a72dc5b71cb638a2738c29f064a3c625c7c29f1cce3b6415c8b8f104d397e1ea86d51d81396e212829f05e61aa44db896512d6258c4958c4f184e2fcc5ed87cd0e7e1f24385870d0e26396c742854b1cba3db40de8ee9057214540618eeb100e3e0272ece251f1238fa72dc29f0b5e190472ac3ff1c5d21ae7208b4884db16dc4358a19053e1fd450d8a5b169a2f24179896512c6313c452889517e6399c4f081991bea2c1c6608ab306aa0b546f78b8103b230dc0b7826d00fa213443f80ad1f0937d62a88ae093c32f244b18bf314321cfc5598199060237d44f08b069beb2b842a88b4c90d716dc6fa886a9c7716bc3204e398f36388270dc5d50a962c4c69c8af09bf72dfc5814df58b8e1fd45a68b4917920bcc4b58963112a2fcc6db87cb0e161c3459d8deb160e104c342854303ae03cc6f78ab29bd72d0c2ea87a5162d36de4a985c706aa2acc239835515660c040cc87c7069e1aa417985c70baa2c5c2a58af50b3e34e43148b310996206c3aa832105120e9269cc59f0c81307e5bf8b0690d721ac60f87cc90d721ac60fc989187a1fd45e4cb4d16920bcc4db486b8f921c2c1ab835506b20d3c212829f0fea286c52d8b4d16922acc17986a90e1a1c4c3c48b3b106e25944b5882310ce313c613802903320c040cd8289074a0c8440d82b7166202fc359810d0cfe19f407581f1081a255a2dbc5b70eb21fe44354ba38d6a1e4a435c1ff15362a3443585cb1713380c5454b738b261b643d84a298b2a27f619587b490d716dc5b981ff152a1d6454d8a8d14c621ac21286ab09ae286451487cd1312262c44c8cc912a627f43a686d3151e0c342a68a890f261ac45488b890cea19c41fd877f0a82037c07982db15012e2618681d703c22a0407989e1072a0b9a4feca950f9a261c60c870d15262a4418687930d621e944fe4a2983fe2a6c1aa8a81069e298c5468b730eb22a54435854d15120c0c7344a158652244636d87b290d72a1443587cd1312262c6a088991992254c5148b8917462a046cc8a9103c207f44888a1497472e2443587cd13122264514898b12a633246a0830312e62a4450a81fd98ca1b4c0fe8bb297130c345c44a298e161c3454886b90cfe075c4b9891185d60c0c488486b944e279c4d0834f06b20d545408303171221ac3e48987131630644a9866b1452165476e86d3142928a66e289f090d728a44d1870b0e1a2a4435c867f0cfa07c40f9840d082221ac0224b898d3e28566e28a8e8eb32dcc3d681ff15362a342db8a970ffe28543ac85c70b9a2a2410c8a9714c62f245c48963112a2fcc3e58c1f150237cc6f781e11745307e3858a930a7a14fc205840f01f203ec4908e9f03da0a5c1b6822b050d2f26531869717472dfc5484759942a2a5c53187cd131230f45c486ad0eb22a125c4cf87152d28565468b890b9a28545444b9586521eca5c4ca97151a15641aa8a81069e298c5428759172a258c5f98b890f912e5654b8b950f112e261aa8a81069e2e245cac2eb1e652e261aa8a8106ae0d641a78743152e289c4f3878912d6309c1808b890e2e20cc40f888300522e541098211047e0a425caca8103ae0b9c07989ec97132a141aa8a810e86289c4f38a9116c61adc3858a291346127433f81f103e633747694b6386ae0d64652494b92961c6a3acca97151a298c5c487591e522d8a5c4ca63152e1a5c548868718ba27b25b9c1ff12852d8e2aa8a86942b0d3c1aa8e6b1501076e31d81db0ce1) (q (ReplayFast.packedGroup 6 0x16643708889056e02fc0cc874902d6177c0b78319160a229c71588991dcd1d26193829f1e2e20c47578e5a8dc30c9c14f88a317e60c6472d8c3702d63c7a26ac20107b6171c1aa84cf956239cc58285d504020f6c7928b1488ab1b4c3a643db864e0a7c17986a9136e25944b589631832313c452895317e6330c3d98a150c220ad472d8c990db206cc1ed831706321f2c7bf816b1062379451f43db99320a7c19386110f8e3b8441384d510ee158c7884201968e0bcc52989cd14260c9c14f860908aa08044448c0311462fcc4c0831706321f2c661826902d6158c78b8be484032d1c22a82f3064e206c5968a531426171c14f82b7017e133c578854b16060f6c1798327053e0ad410083270a960bcc14f82b701861f2c61b86e1198625ec44c8f008dc30bcc14f83270c7b146415b44cf85e63bf222ac2f3064e206c59685c708aa300c4b787890d5a1a5c56e8b371c3637ea22ac355155e0bcc193829f056e02fc22a8af1033238ac2a58b0288ab0bcc14f8327056e02fc1aa85c71c762c4c2ea8dd288a712141dec82f0dc108260cc8e2a833702d4193829f0b6e20ec104819b0f9a26244c3888d187a30644528cc30f66285418b83190da21b6436983bd05e60bb452c8b05165e2ac4736819901e601347158c4b017e2c5415d858703622f1c57943bd827a0a7c193861117720adc4db81b314ae209c4078877108e086c03b88310b0e3baa0cdc34f06aa066c17582f3160a39a4558419b86ae0c9c14f8f0f17b60adc73380bf033626244c38c3d183222944db8cc30f66295c2be8c990db213542c3888083370a7c1938f0f056e02fc1ab835506b21f24386819b14ae3b3c4db845516c625920cdc70d0e160d54187819b141a2c145588b391f120ede50c84b283371c4c3868e67053e2f6c1ab8355064e1aa44db896512d630646138cc30f66326436c8749105638b44338039033508262db80b510760c9c14f845305e60bb44e88a1714ae066410487cd1312261c60c88a519861ecc50a831706321b6409e8b91104e2d044258cbf11e213fc08e811f11ce03940d38539077a2002104c45305e6295c50b89d1041222246018bf313021f246618a150e262d042b38cbe84130d5c22982f314ae285c52c89d105da0bac193829f099e2bcc27b83b71312261c4c588f1183222944a98cc3142a157c2cc85970e26203c417885710fe14642c382bb053e08240d9820504361d5418d84a11eba14e21dbc4f7053e1f243868713076e02fc0618113109e0134212855f12f623c44738539077a27722afccc3142a157a1dbcf81064e0a7c4e382bb036606f42af8cc312f623b4473851d076e18f22afc5990b2e38b2267c45305e6295c50b8a5913a20bac193829f0c12142c7968b150abe261c4c58c19114a254c66187b3142a16242c586d10da6159c413880f165e1c4c43b8847099e0aec063800b16d5133e0d88209040a198c3aa83ed099e2b7a2afc4ff06ae0d643e4870d0e2620dc47e88a9017e044c02684250abd22a67c08327053e271c15d81b3037a159c661897b12ea239c45e863d078215a22b3c5890b1638b2229c327053e3c3c15b88a908a61f344c48987187a30644db8cc30a322bca229cf150ace13fc22a84531312261c61e8c19136e330c2c38af288ab295c51b89b70b0e264a229c7c90e262ee40d98e67053e0c9c15b8bdb13d23e0422a89b715e63b6406185871c5a201466184531e3325d445e856888ab1f243898f8110f21c341ab8359053e0c9c15b8bdb12ca25ac60c890519861ecc31e83bd193216243a38f6308a9159e1ab8e67053e2f6c2b38989130e30f460c88a5136e330c52b8af30b32165c26a456786ae0d541ac8f150f92159c3868ece9e2b285c786c54b13ed3b3e5dc81b31cce295c78689b703d6259478a88648acf1f24389835706b22ee40d98e67053e0c9c15b8bdb1f023c544b289b715e63b642b38ecf198622ac4c04f15853e0c9c15b8c19114a330c64c8ece9e1f0c9c4448c0317e626044b787cd0f92330c3d98a15136e1c4c5a086d913a2285c52b8e2d0b1632fe3d28b1491530c9c14f82b7017e38ec45487cd130e2d8e60c8f5891530a7c19382b7177206cc7338bdb0a1622a44c48987187a30644db8cc314ae2c5464c8589104e203c43b88471ec6031a454c35706aa2ee40d98e67053e0c9c15b850b13d21f24386871316c613fc454886503d63c347c0803f0076285c29c8cbf136d3c3604a809914ae1aa44db8be9042522a6421887904363bac18d88a71152239c484863d078215c2775c11f0232031a5b1cbb90366399c14f8327056e2c545b189b71932264a5b1c35706b22c544ff8a3f136e3e044b288a51d9d20ee5a38a1314a60bcc7758b031e1a22246018bf312de1f3439f87c90f121ab434b883b16c53c361798327053e2ee415b80bf033238ac55783550e7e08064c48899187a37bc10087889c570c047154efd8a4614942be83ed19862b744bd86ad1b453bae73a82f3064e206c5968eeb05e6300c4c0896f19861e242be86ad0c822b72775c2f3064e206c596829f056e02fc2a882d115b93a160cc862a9cab10ec1e183f29c77167c291483d907a17826fac62b0c6212e427840b5816a2f262db8b8f8ff620524f0c7c90e1a2cd205ac0b51d1909b62f785eb1da502d605a8a1904da0a7c2db886b171e) (ReplayFast.packedGroup 6 0x3a842e382f31202206c3dd898108e61e24356869715c2158c59d85d5183d11ce1aa8ab30b8e0bcc14f8965189e0adc05f8e3b162e175423949818fe216bc71285f70c4e13ac1a347bb8b8e0d541a787ba92030d541a783210b8e1eee42787f10b5e389475f85f70c5631c43e140b585e6015414f85b7016a296c51b87f10b5e1e6c51f89011036291c3dd86f30f852406179829f06420c443e186f3148e06f43518e1510fb25943c440b585e60d541a780550b6e02d440d887d15ea28e44d98aa115d61fc4379879911560d141a38d6909d618c43138399073a0b8460087770cf20a0c263874091571fc43e18d6905320eac31187770ef61c2c3438d1490fb0bcc1aa834f00aa0a7c2db830f10fa1eec55987fd03320c041d68253069a16c406b86310c5639a471d810d09ca03bc30347bb8fe216bc71285f70f763af42918989017e055c3e482b70e16300c4b787890d0e1dcc3b8825309d601aa43ec355069e213c2d78900909f2acc3fe8e9a8e930a643bb419f89da2f4a05ac2f306aa0d3c14f8321109e21f405a8c3d0f121ab434b86a311561d242b0819f0b5e16c43dc89d716762cc457087031a3d067e0cf89018fe238942fb87c3189222a606b852290fb0bcc4ea89b117b61fc42d78c030f8625bc37987890d462702427c99513be286c4fb87f10b5e1f0c62485230ab70544283c3ab0ed218c205ac9890f92241c1888323064a0c84179835706aa0d641a78609115602d43c486ad0d461d2443e8e2d102211dc48084ff0ab502d61a78355064222ac4c487c9120e0c44191832505e60a7c4b28c4f016a213c7c08e2d108611dc2838505018e3dec402484f85e612ac2b8856d09fe15f41ff884f084a286445487f111fb1f0c3798e2e91572bd455087f11d35157e0cc83a8816b2594627832105e60d5414f80b50abe06f415c80bf1c722acc1048b068abf0d542af84251c722864454cab3027f12cc58340b5853e15447508965189e0bcc05a884f037a04fc15c487d895639dc427c19f1c8a1904717455f8abe1d2605a85630fe21f0c3cd86f31619158e58b8b311a722b8209fc0bf027d157e74b8af4847307ac148820c833f2cc43208ae0827f148c05ac5af0b3e2c5a02ac5b7016a066c53c805513c626745118327053e157c0cf8a7b027e1f3472d87cb186e1c3453b8a750ac625ec4ba888d11460c5c18c816b105a01f45bb885710fe3cec5dc82bb1ce20bac061812309f2239c78184d114e504fe4c38c191986161c09f419f8abe278c5118327053e1d240cf897b12ea223461e88a317e60c5c18c8e5b186e05ac5bb885310be21e411c8f3b1be60aec73880bf0186066471581230baa29b20cfc5c713c626745118327053e330c50a85970b322e44427888d0c7a067c6f9484f914e262418c8e5b186e05ac5bb478790fa0ada3a4c55f133a288c193829f0f9a26244c3888d187a30644528cc3142a0c5c2c385970b3229bc4178863047237cc2a588308abf278c4ce8a23064e0a7c304855f0e92261c72d8c3714ee158c4bd8975111a228c18b831902d620b403e884710fe3cec15d80a70272031a2b1c9e3133a288c2b1884e8abf26745118327053e157c3e6423996da0ad40ce82390385157e4c48987111a30644528cc30f66285418b83190db21b4c09e880f105e242c42388630aca239c0d381c31dd60aea02ac35514ca080402a85c706aa29947398a6d0baa04fa21ac69b14e5067e2a58f3680ab29ec1aa8a6514f201540cf897517e61e1c3e4870d14ea152c7448a6c833f278c511899d086a0d545328327053e330c3d98a150abe161c2cb85990da61c4c537882f0f92218c4c4819f106329b4250c5e31ce5067e27b851911ce0aec072c19f0385015653d8a7910620bac1aa8a6506ae0d641a789e3133a288c3048a6b01ca25ec4ba8d4117e61f24386871314ee29d440889010f0e10942508a730d36156c454805514de13fc6fb48a994f229cc36989e314461f243898f811182267402a8a6f0ace16240df8d788943267c51284a11a3e16c42d686f100d51e1e50c8a690966154453644a19cd2190424fca6d0aa229a2072ca7b14f220c4175835514ca0d3c1938cc30f66285436c8a77115239a4536884f0f92262c4a9898712062624478835706aa0d644f1899d1446162c5c8884b110a0a3c2b384ff0f0e1d54250849f0a7215c408f80e49153278c4ce8a230e26159c427c7a514dd20c61aa8a6513c626745118327053e20c45358435056e02fc0cc8e2b1077152c5364831864e0a7c418897b111a30f415a878916da06c434386a714e6310c534483193c626745118327053e330c3d98a150da21b4c53988310f9226244468c3d056a1e240d88f6890631b6438987451c5a1e2443e8c98833716dc5c7819a8e930c9c14f8c19114a330c3d98a150ac60c6436c813d12151b860d88ce889ab1fec31344cf91fe2be21edc6d30ead08063fd8bd8833702d42db819b04020f6c2e384d505da133a26ac4d504020f6c52b8a1713a20c9c14f86e10bb2176c2b1897b12ea22344518bf31772399c18b8e5b03662f122b1c5db0bb20c9c14f8cc3142a158c2c4858b06322e444558b77131e396a370c20107b6295c50b89d1064e0a7c58a874912f625d444686e1056e2bcc05f8e3a8e9308041ed8a57142e2744193829f0c12330c3d98be50db2))))) (q (q (q (ReplayFast.packedGroup 6 0xce0198031183f0bac31e4921939626ac00b8015002600d40ff8920806b00cc01a830705892fae1628383058d2f9644d82d697630c345d84bd3901e22c419849cb8f3e272a5e3c78911ca258a5e2c1e105e230b44db4baf84f20a6a5c1c3591b512dae3cc89ca96c71c4c2e787c8941b06644fa49dd86b636b43e549d79a8a256a4e9c9f5128d271e35181bd19761e224e1cd5512b526ee31a8637100110260de840893673524760499f8e1a35f241cc033006220e24cec7fb18a1264e1ea83cf1719263e472897493031bc4377806a92df078431c82d701c620224aac30b129b0364161434b880610145bc434986920d2c035478391361e0a49ac6e50ee124060de8a7e91fb0b4c0b6870e900724ac4a7458580961614470460d9a822234296c64d08fb1dfc15a4431948a006c00c8954884f18dc15088e687670cb436f87b284c318dc150890483fb1b4c31986890e1a07f43e482610cde323c6848937199200bc240892b183225445d987b31dc21d340a3824500ba314c30688e30862012a130c70d03fa1f2434486330da6109c256826112a2253c6a08c190c961ec41d9847d119214b4203447d8902230428b83d688f70bfc170442d807e2402130c70d03fa1f242568427007e1f2c47e81710d1218cc3698ee10e9a20cc40888df119a09843258b9f12fa1ec423e860d0095098625683b308f6101c2e6804a83fb1c3434486330da626244c3898b1a82332460c89531766192c5f58c6503fa1ec43d98ee10e9e09142408261028e20a2213c70d0d1218cc369842d0f9226244c58d4112a6109c325442d8e1a200c38686890da624d4216874c926b00fc38686890c661b4c4a8894f129a350460c8bf31766192c5f587b10f661f2c12283d1028e23f4480cb911035200e34486330da63b844a8894f1a82306432588030f620f2c51b857d0a4123f638686890da609ac1318c65126a1d3a427c7e31029206e256866582e22dda308c2d504d60b5a300c5230a4a056c61545079bc62eba11cc6570cb2126a0cfc6a30f11013600d801d008500de02a85b7061e00dc3d682390ffa0c9c1aa834f0bee01344038506809b067c02a85b7061e00dc3d682390ffa17dc1aa834f009a2aa20cfc0550b6e0c3c01b87ad04721ff42fb8355069e067c283c04d1561067e02a85b7061e00dc3d682390ffa0d541a7819f0a0e28642ab8601153d141e02a85b7061e1eb43fe84ed0d7a206c4ba8bf3033218c4317815b0b8e0d343e486f71c8d067e17980550b6e0c3c01b87ad04721ff41938355069e0a7c0cf8a190c22141c4bd888d187a0adc45580bf0a2a2a7a31ec199022518465508601860206641d6811304a61842283c3270f661b44179830f0f5a0d542838c0312de22ac54f860106020664764811304ae18460ab834c8a0f330c193857d05e62e0a0cfc0550b6e0c3c3d687fd0bee0c9c14f84ed103625ec4468bb9056e06c405f819f15420c040cc83ad0c62094c0ad834c833f1af40cf83ed006214a433285b10e0511ce2ec8c78847300dc1938355069e01542db823908e6201c30844738ffa141a11cc23906aa0d3c02a85b708e618463fe88fc88e70d541a780550b6e11cc2ab87fd109d11ce1798037064e0d5c1aa8359069e015414f85b7103625ec4ba888d117a2fcc3088bb9056e18f40d887fd0bee1af4276865f18d611cc38181550b4a0ea431785c70f920c044f58a2b1e262a9240dc5b700aa1ff42768cc30afa36fa403c2f31035157e38f867e847301542db87fd006e0c9c1aa834f0472141c2af881b11f908e602a85b70ffa00dc1aa834f100e08e4427855f11fa22ac4b28c19189e3d6a47ece9b156122ae35687888abf0bac2af4865853e0c9c75d484f9d362a7a403ce9b154108e635e84ed0ffa17dc0cf8031047206643bd8631053216c42d6806a8fe3139464647bd8f4a351c2bd460195be2b6434b878884731ff42fb87030b6211ca01bc0550b6e00dc11c87f706aa3a422b1c3cb0a41102615c8bfb1ea508e63fb8600816b0fbc68c403780aa16dc05a840906aa0d3c1878239006e297455987fd009b066418083ad04a60d340ad81570c62044c276804c806f0bcc190881b06aa00dc3f885f713860d142b181991ad21eee2758630806f1ef401b4563868e00c401989a70a2b06641808112806f0a7c17987f10bee00dc3c4868718d60d1c2758c0109b30e7431840378fe21bcc2fb832112ca258c6278bf3056a06c43318037068e13ac31386310b8e0e7468b87c884730bcc1aa834f0472206c42787f109b2141e74d8aa889b30a7c179834f0fe21bcc3e185f70a16158c34386bd0f12259462782b50362198c01b8c9111560f0c2ab854b0b8e14f4568423986aa0d3c11c884e88e71ff426c870284731d0c1aa8357064608e423944d9832e141a11cc2f3053e18fc0de86a30f1225944b589631256313c6138bdb05723b940618515100e241443288850c6e18cc11c44738fe217dc2398e2f0fe20d3c2b186bd09b1158e3f886f30f8631ac6b482990756188c3bd447385e60d5423987890aae152c34386971eda0d3c3798c6b115511ce3f88311069e259448188fd0afa168c2ad8b0d0de611ca2adc4f90ad511ce4dd88aa816b0d3c02a85b7016a274c52c8b4d15e61fc42d7852308e60d1c2758dbe88e71fc43e1855b189102d602a85b7016a) (q (ReplayFast.packedGroup 6 0x28c67e41ff83fe1ee66708a3883ff1ee4051c0a314a2020c040807f1d3e1f1403081ff1a51028e0518cf71471311e16b8c47042117de3fc8c448147018452280a3149a331c51a8cd30bed331e03085531489028e0518cc714b9028e0518061148a07f42c78a550ff20c34050809f075a0ebc1a7832119ab33e43e540a380c2291405180a10e161c3452a87f919aa1de2688c06100fe020c29e87a50c0533f652c86a31449336e3198670944306a40e849398dae209a474c1e112711ee652c870980c23a6a2fbc5471479018e38a875480c323a451c809f0f72028c66d8a350c5217dc0308a590fc2020c03f8cc714ba34ac5248a610fee29540fe8a4d19a634c43034061813e1ee405188e9147218a404e807f010634445308ee70c0e018467e84b3145901862fb8d3511d228e466d8a350f72027c05186291a22020c03f8a611dce181c3208a49198e29742e3809d01020184031874303fa2db43848a4d12c6104c5f98a210f9211a4528870b0d9e1a143d38ef89a2317dc04f87b901461f4c3144cdb8bee1ee44748a390146027c04e87e90ff61ff45308a5914aa1a9c2a88629147a171c2598a2d19fa1e24689896299af162c2c48b909307007c09847b991d228e42cf87b891d334446638a5d1e222984051809f013a020403f80830bee1fec3fe8a5914aa260c69b8557147a18a47738a350966171c0488cd7145a161c27c8e7f19b623a44768bf312f61f24778870b0e1a29247c48a4c9cff277c049808100fe265c04182eb060e1e2474f896512c60a7460c890317e622544cc87b5116215a43e48ed3065e39fa66dc0a3013e02740898111017e14ec66d851c9a23331c52e8f1114c2028c04f809d0b2e3c543d8897517e617dc3fd8a59130634dc51e86290966171c6888a2c9e2b331c52e86d914aa1ff42fb4f138b321ed202fc09f013a017c0898111016e0372788c5f70fc229642a580a3013e28f469b85ed0c513c3e38a835b0f953c060e582c69dfb1c643e54ef1998e297469b809f010201fc0418de51dce29540488eef8da63a5a773c0a3013e18a42f1898314793a6e2aa8a449a47348c52c492d8da624b274bc5870f6133fe2a98a3899db0a7414f8ced1459260e74b8a4d0a96153c2a88a39148a28d42fb8983149234dc74d8cff1449260e35989829da70d6c38a87ce9d9f044c08880b701f92f8652a8be114a13abe0de8eb69d2f1f1429580a3013e01fc041854b0a9e154451c8a45146a3a5c5248d390c0e1ee43144e9b8f8a14ac041807f013e028c31486070ac23a6c4b28c1912563aba75ec0d90a453ade327877f05713abe2a58a390c12024c040807f132e020c67087f50ffa3a7c52e8a550da60ecc3d987b1065e242c4ca8a249d37027c04e808100fe020c3c482eb0a9628e408980d91d3e0bcc5124e978a9e29142fb87fd14aa07f43fa8a5c98430d9417d80651d22052c0a8831f074a1e9c1398c2105813a4617d82c28a6f1e0429b4e7785ca32341714e47858a0b040ab8e469ce30b04736c33b067a01aa733c2c50582197c3308157092e391e12d806a9847098c6114e2b8f621ed436c832b104d2426484898c9c4b0a141c0808d0e79386e24c815b00d51bfe28286fe829315ec3d48173029204c270ac7290bd613226fcc5710ad205a409e8df89bf713b43134cb18dba32c24acca2d0036006400e89589bcb13b43fe8630925f00bc01686528a0f0d545c082d30e1624ba009c0130a0d0d26009834884db004c136404d8026013237ec0130df9260600989808c03004c3004dd980263bba6e6c0131da536ce0098ef09adb004c6ec40878026021a042c0130109010e00980428113004c0444045802601126b4c0131b99011e0098046939f004c4e7470380261c0a64ac0131ad131260098db2975b004c64a4b99802631221a3c013068d2e360098bac937f004c5cc406b802601aa4b0c5d50f91251e2448468829b05340984839849a08ba332c1510755128e3cb879d070100d6177829d1ada1e22018c4a30cc9009e0e882c6802f2ecc4b081b5171900560db82a10571004e00b8015002620e44a38035004e152c4ae80310aaa12cc4df4839806a20e46f289be9073009c00b80150026151c4ae8305107137966f28df78ff61e426f2c305004d025e04b8bb89ba71fb43c64da98b161ed26bec5db0f9935560fe80249a930ea41d2876d0ffd35161e686350c9d34262728770997f17543e648399072009a3c7c7e30f1d05960b181650f9932ee1808c8f81e6318a646c28103ed31c614181f698d70c04621c199074930b62be87b096d7064431449db8b0e1ed24ebc4d70ea9272e43081c2938712b433749ab8f9a30dc41e49a78ff21b043ca491183ea1a12013c911004d268e255857093330d7416a816f0f99265636e8ec1124312043d84121814e0482488c017002a004c3d3892491630cb448841678666203c4584035802a004c00b89c2804f004c00a8017004e2dac4ab4027935624844d389cb004e00d44d140338b2e1ec2013c9db06aa0a944cc8995004e0c9c0198167056e22244468bf3112a228c4bd87cb0e7e30dc16a8dad06323e0c66187b302de20cc242813d104d059e1938355054a26644ca89d71986327c4bd897511322fcc45182d50e7e30dc18c80a502ce14bc42649d7802e0054009857d0a32275a615ceb71215) (ReplayFast.packedGroup 6 0x3cc7348cdd185e01fa7a3c5870add3d163b6876704b93d0e1a0833f00d53d062d88c489c9319fc72486829e7f072c3314cd789ca36fa2b3c96512c630645f98e5b19ae159c38985d90f91159e1ac8a150ace20cc7154cd792c62fcc72d8965183228543e68c370bb620cc5bb8cd71c553ce6115801a9e6f07c4364476b8c521dac3154f3586720cdc0354f338d66020a797c36505c132963e58c3719493cb617582c51be53ca606785229e4f3c9c539869716513c9e34586a314e9386e59886a314f9017e02f8e1a9c8f017c7234e7180be39c2733c05f1ccd004e02f80128693017c1a4426d80be09b2026c05f00991bf602f86fc9303017c4c0460180be18026ecc05f1bb136ce02f8db29adb017c6b6401b80be006a00cc05f0031007602f801c8e07017c3814c9580be3252624c05f18912eb602f8bac9733017c5cc434780be0d1a5c6c05f17192ea602f8ba880d7017c0354b7b84922f4a27dc4fb09fa2dea791c6b70e5210443404f218e4e21cc33e841100fd3c7e319868b0c9516ae30b85ba8b4f017c2d585a700d53c5e0a9894c9e2b017c00e8f4e9e23130c2638cb89df3152c5844ef1954e078458e4ee78c5618bc24884f0988b1fdc6224e6d80be39b2769c05f00262532754c25b04b20b2274dc0d51d070c1c1614e7f80be00747a5481b80be0b94341881b0cfd35ee6bd874c9cbf0a0c0fa4e4380be16b42d8806a8f9f1f3c6658cda9177017c00d8019003a22ea70ac05f07da190432e8661140a126412c806a9b9b12f41e38468944b05ec5124d9f8836139470a4d438d5e19fa69bc68b152134d6207853c949b06145264d31950a154454441c183c207940e0416b833218ba090c56f0ad205ac0904d2b85320eba694c05f0ee61dc414c84eb192a0d1c3e140f781ee0212691c4b51d5134464c38b8085b70d5415282da99fb06443154ceb8b6e2a0a660c1fd1529316e02f861d032e31243bb413982723d825e2c1f30cfd29761aa8a59920a261c3e84a558bbe1f340b68538949b179474f4a4997e622f43e687c90ad209bc2558ca4948b07cc18182e0947b2a0c1528a80947313dc4c7c98f0f6128d656081bd14cd28b656386d31581289605d813093bf017c00c804c938f18cc6a149979b3e2ba42c38b0a92af03c429f491f80be006c00e801912ad20e6224844b091e0fda40dc1811751205e1418060902703ec29f406180be018239dcd9f0f61141e1528506806f0ab401b40558f8a0152006c2ad00191ce602f814b00d516fe39c808f0e7516ee2dd80670b7d161604d858483371f140cd47dd8d2e2f121a5c03f069501561568054801b1f1400647b9807a390a3acc2f3138d1c264e28e82816b1bd405a45018d3e397a051c68d1ee500c604d8030814300fc40d409f847a140204ec27b1df1024e0d588388123017c00d8019003a247a041c8170103017c00c801d0036273a03fc05f18b5018600d8dcc80bf018452c830d00bd0186512807f0e12028c5248a3d146a0184522865d07da204a03fc7b90f0a018403f875919d501fe02f80a3149228f451a86bd14aa020c040807f0f723a7c17986b3149a26dc4b1889512ca313c050809f013a0c0451681e1053a0b5c16980df069e024452e87dd07560c8467e40918146292451e8a350d7a2954041808100fe1ee474f82f30d6629340308a45136e258c44a805f060228b414e81e105ae0b4c0b687c512d624ec4b28c4f18321a1c4ef8093132e024436d8a390db21c3c0ed8bc50cea18e46d8805d10562e44466896f116a101c03d83629473020c040807f0f723a7c14f8a3d146a028c5248061148a0c9c6618555056e15f451c80bf119d017e3dc8cc100bd33de17d837105c1330669b8a3d146a028c3208a4897c30d546f747b9947a28d40518a490f722964528c30b1b8928f65288be119ee10940418cc118fe0184522854d1a2228f2660ccc101462924682c6b119ff0c343c94cf7909e3302672c7e318a1018e61180628e1329440518a490da21bb43844be581e60bf41724be180c2291469b852119fd1c2652e809197c2018452280911472028c524870914b20c242a98dc514692f863848a5901220c3402f470981221c225e8c5cf18f128c619387b28123028c5248a25012228c45268bd114b21aa45f04bd1944a02445188a4d014629246958a350d562f82518c0a314921a5c34c8a591a5628d20ffc24504820832048c1ff14b228945e88061148a020403f808305e61e244b28c190f661ec4193858314621ea404841ff83fe2892530c675053a2f9449f41ff814629240ff8a5512ef1aec3fc8e5083ff020c040807f19ee3a7c0518a491a5628d40308a45013e027426b884f061a298408880df0f261ac4526870d0e9a34144a88a3d19ca22640ff82ed12ed2fee17681bd1d822fec5ba4d138356074267ec2b7017e042a676c81f0052084a384c70914711ee60308a450aaa1ee2670c3cb0e95334e4bd87b299132e7c6444cc7803e0372660c0611a4514b64958c4f0a5932f601183f693370a7416b40a38146266c53048f58b1e24b2439c72710e50ffe38c87cb04d6336a0ffcced053a39ac51640a391ea25946278083010201fc0ff8e9f014629640308a45013e02742aa854f1a6e28e451e8cc1197a28b414e83ff144923d60518a5900c2291466385550f12153c47a8a38998f))) (q (ReplayFast.packedGroup 6 0x415657a90538aaa2c92828c7a12025413e57a904d8a962c1a821c3f507f200844f25037a06e410a825c441091e0fe281bd02d0f423c4414082850d0a40dc5a0504995d6411e2aa8b1aa06f352c1a783cb0d0e1b1c220838b058206c481b50439e220a04142868504ee0a1478886c7088214f481d8b52a05b09dc1428f430712123c3bb4ff9829218a27a5cf4b15d53c4621d83c307e90e1e3d483868fab071c12e4387870e1ef400d827d00fe1f5432c81ae8f7b06140be87bc8fab1e943ea808b050209f40d7801f070e351c8168f110f420f2c7fc502da05a15ea788c2851e2210ec6ea4f11870e351c3d0808b0faa008c00f834f07961a1c1f9806700d2123c7888131036215ec3cd85c720861ad45a2903d1fd5410e82186caa08b284432987b315820c9c547504384ee0a143bb81d507123fea3eac7a90fa908a611481aea083171c81fcd4b168a2cac3e689891a82192c81eca11168540e60fe8b3e8fab0e1c3ea86591e221e946a350338f9a1f2c7f6870d1fdd1f561c39033088210ec01183cb07ee328c7f080671e2201a400f81310af61e943ea85c700360a140d8834f0d0e37546a590390d822cfc595864f125227865f989e1168940e600d8dd5207140ee3fe8776a073352c0d88687168240de59585c70c9e24a481acbf30f9a3f167e28af69ff306c41a786870b8e352c7fc892917e61f345a247d5803e04c42bd801b04ee0a143ea87771baa075462886c2a067008c1fa83f10cb21224788cf111fc306140be857a9e23006c03f827d035d0e1e3d483870f423f8421d83ed07d21e94046808f1e220e02816c14b0a45409e0068ac49e23023400f852302963c44813902d0bca404a816c523204e1e6c81686c1040240c6812902f8b6e2b345608ac303fa2b1a816c6c320261ff46fd5027a032036c0e3806a9e2332e478884c10af5052e0a581309fc302343d4808f0f420e041c38fe10cb20fbc80c90270bca40ae3d29012a04f1e94046808f070208cc00f90270d9240a61009012a04f404c27287fd0c5a05241c884c10eed40962db8aca9fe72d8456f8b050a9a2c8a119c08f011a007c3d281f1035e3c441198065026215ec25e84c119713f8604687a9011e1e841c08023003e0f2c34383f300ce122424781310af61e943cd85c70bea17942638f111fc23fcc1c590238ff21e42801c5b715062b3451a9002a00f0a7c6404bfb942228c45338ec1158111961938bfa870f008c8038659070e116c25e8465097e408609b901ca03f189c1ca8628a03b14f480dcaef20232d04805c54b1601043e087811102a20372802caf109ee2c0a778cef114e10e1e80386590f52023c04680230f420e0480590050d7604dc1818069202217943d28233035e0b7c35f8a19070e0b04809c5b7158940163d49007011a023c3d08381200a3f6480950199e86405e17d82c0a02b2aec27b8ab8a027402c808c08d0046007c3d2857b0b7e04c403383f108761104264500f8046007c2bd813100ce0fc4806c43b0a79402e32c808f00461e9435981f107e206bc0348232a00b1ea480380230d7a0fc4046801f20090e1e1c38110a00f1ea4047808d0046007c1a783cb0d0e0fdc65183f500ce04c43d08381200e1b0435c8fe98f421e943cd8bd90af6352c3fd85c70bea2d0c5088fe8a013192c3d88fd79fae2baa803c7a9011a328c00f802307ee401603381311fb215ea801d0031a9635047fc500393121f32800c7cd131235045958fff9a96193c54981bd14ed3ff66f9878887170e3c1c587769ff70c1c4a64ff98c9e2caa7fbcb4f1f8f3f1c57b4ff5960e153c5924ff396863f9e6a58a11167e2d147f389e09fe32d4458385cd16493f6e7f781fd1fb62bf27f7cb1d0b9a2bfa7f6cb4b160617345904d4b9a962caa7f5c7cd131235047ef4fe99b861f347f3c9891fcb35047ea4fe396b22cba7f0cb6116813f7e3298b2a9fbb07f458e4fdb8b9a2c6a7ecc5f50bca2d4a7ebc58f16353f563258b2a9fa7123c1f84d559aaa247207ec17b017603f27e8c4f10c5211ac0a44fcf9676161c5874fcd80ce01a41a64fcb9432044a7e4c7fd02d52fbe3458cdb17de1e227e3c555164d3f162aa854b164e178c584435186a20d4c5bb49278036249a3ddc7fd0f753f0e24784950c613f061b683ac9f7f01ac7a18f4e9f7b123c2784fbb892a3d0a7dcc2ab11c93ede07889de9c3b046470e4fb5850207d27d9c6b31c293ec653886a916413ebe0798fad86020b9a7d5c419008d3ea640b86829f4f03ec1b782e89f2f106c1b7836d1f2d3e9636987b09f4710643424fa184ee1dda493c019003a249a7cfc1f1196e1a142638f9f1aea060c4ef8f911bae072c3654f9f898e0614142801a9f3b0cac4144f9b86de01fc17d836d13be0b927cbc01b1f0d3e4e399873113bd3e46394872b13bd2186430882a9f1f309c1094f8d8f3e2c427c5c7270fce1f627c3c41908360064023495d803a006400d895c9f0b07cc6ec85449efb1aa453a4f7b80d60fbc2904f7989e218a27bacc191b253dce33f81f301053dc6128829a9edf390c2914f6b83960b127b4c1f306fa0b8239ac7350e6e277a7b1c2c5058625e411c8f429eb728640884f59839a391c33149199232184a7abc27505353d461808c629e9f03541614f4b8f12152c2aa82eb0aae2bf458d8ad714e60bc45548f4997ca) (q (ReplayFast.packedGroup 6 0x40a45ac864b173e25f43d88ff4871b40f41c65029965e2d344968b469e231e6c788501f8fde2f6280ec7ef10293d9614c90409e230acc24a83f90886317c825857d07961a1c3d08f11030a3d9400e901f1fb13d962be8687203e2d0c13b8285011e06142e3857d069e407430286170eee40f43d88f65168940762e3834f0d0e178c2e2815902aa15e417581129e230f2c15984951e220fe42be8687203a407e36086b91fc13f968058aee9fc32d0c81e88bb9a9622ea794caf5160e152c5a648bb8f623f944bd438d98321ec45a142b38f4a0aca1c3cb2f169e2d3482b8b3885671ea43cd8fe1056619641c387a111760f9c1f683ef1e521aec358901f0702023c0438d4709e2107c83190290c0a1fec1c68790a053148c05b8540a03f004c8144f29856622ec1f387a11fc20e1c80f8f290701407e1f683e71fc20db4816901f1fe6179482c502d86da0fb47f0907120d63fca813cb350e1a2cfa66fcf4319bd004e17d8013058122ee3d082b30cb222ec35d8a4d06120b041c48c509f0f2d143e6898718322c7c5a187b51903163c5774a4d98de2d1245dc7a111760acc1a78a4d0b8e32043438a93168a1f344c48c3d168241ec3c44c81870e0acc3d088bb149a3f841c0808f05020a1432c8c811f0e1b2422083eb204e3d0c302838d0581409e32c843b07c235a42a080b717d53e1e3d08fe111760e041598659069e1a1c81690270581320632c86b30d0a0f0c20e8fab019a2faa526cfe10702023c6a38659069e15ec0a58beb1a8e15ec08a868716823ff44b288a51526353c5628c81168522ee1b687a11fc20acc32c8a4d0d761afc8478f8720f222ec809507986060b041c48bd89f0f0c0c32c857b02960b148144a4d86da3f841c38f87203e2d045a985e5003a00644ae854b12b522ee2f28a4d124e015445d506f8e7a020280fc36d20f13e1e1b687a11fc20acc32c908b1f0e41bc846901e93cb27946d2501f8d922d4c220901ea11b1af480987fd0c4e123c272801d07e141be35786b320de417a841d083159541be5a08d8720fd417e82f8af69f0f3f841c3836d1f0e4034837908ca11f12241e283f0a0df14fc837853ca11b277c63f8544a117406417d8489058a052c2bd4f879fc23e1c29e508995922d3c02a8a96a10f3d0c163508595962d44841c05515314206577905f20fe152456d507f95760154544506995de2b6c2a48b00a0bf2b8c2a48b08a08b03cc17250359df22bda813c2eb0b8e2d043c4903512c53f860468d471fc13fae5ee8c6f952601545624bdd8b6e2b323decbdd13510ace3d482b289ab0f7c7f942b38f3613543de8387069e1e84637902707023894047828120d23fac2f1906d05661fec3428791071a110436242b38d0e0f2c2e38b451d7a2d0c3e68987183226246a08579208a41741598a929fd70d3c1e585c7207a1a1c75e8b4520fe3faa794cf29010d409e3de836d204e417c83e507f8b6e28d651a8a82a0fb2b1475e85b6a04f409c835c7bd20c6351c25a901ea067352c5a08b45206626246a08b431422192c5ac50278f7a2b148318d47078a02247ff89850b6d3ffe17d901298df1e8426a87bd07961a1c81387fd20d60e040478285050209dc83487770bc61874833907d0a4602fc4ce879105d62d0c5958fff1266300c5498d4f18de0adc1938a34a0fb1ef43d0906b0702023c142828120d2409c13b85e30ffa1ddc22090670d8d41ae81387bd070e0db482f84d5204e1ff43de8dfb10b641ac2bd507385f625e2813c7a109aa1ef41c390270702023c142827720d213bc3bb87f90f7a0e04047860505020a1483985230d8e10ec1ef8541016e021a83dc2ef155941ce29186850786011c0699012a04f1e8426a87bd070e0db4839907920ea2d1475e902713d941e62fa9077803a00646b450758ff22f62839c7bd0a46052c2bd8d47078a02240699050a0e314fc29e89df20df03e420a8046a0db10ec8325001a002416a835c14b1c75419e35b90668f7b02343de506989aa023c0458d4720c7418c2bd50678d0a41961e1841ca0c7052c29144ef8882123c27744d58f52135282fc5e520bd40de0e9825c9fd300640124bfb8aa62bea4f2c54b0aae2b422bccb450f9a262461e8789168113563cd84d520963c4465183870f422fec0be85792086110c4f284c91fd21b0435c85be9fd315e43d0817d0702052c7f485bf0cf2418c17280bb029240da831c38d05f62d042db90619572400e2aa8abe93cb007400c89e507ed3fa63d083810d6e32347f484c90ebe189c82882fb1ec53fa64ef874107160b925fdc7a109aa328c1c3834f07961a1c2bd8185070241841818bfb0d821ae473b8fe913bd2fee26a87a1194615ec0c28381070e418418185c720960d3c1e5868707ea0fe400e80690bca131c8018b4516861f344c4898703a2350460c8bfb20ba0c841608ceaa0070c0c1a786870ff21ad43bb81d1070a0b048015061830a3f6482fc01d20b3006449250418fe61dda1c6c38f0719052e05c814aa06f02ec0a5811289ab0a041428f11069e1e843cd8685206e416426a438d871a18c226ac3cb0d0e41048258f1107961a1c29e903f168a2cac26a8b431fda07f47f7505d94221eca82dc7a11689416681b828504ee412c3fc8776a06f3c4414082850d0a40dc361505783fa2d1a81bc28504ee412c81b903b20a1) (ReplayFast.packedGroup 6 0xeb41838fcc9deb3bd457b50ef99ba02346a3808b0cb2110435983eb03f6425c3ff900321d643b27b1cf630f9143b62bd8c93025e05cc03580850756092c0d750eb8bf22d4a874c5f90a79439e30e83aaa1cb16dc86050e389e2425a866c0d71edd2e2e15282f1171542ee129834ca16b0bbc3c3500387da0fac7a18b590b6e400c84450978bd22daa3a6c31702d2048a121c75504861d3241fc31b107e0c62848c4410c5119960ab8664939f0a945584081810237544e747878f0e1e2205bc0b7008501363d2804ca0af163c58e4fdd95822e045544f639aaa1c34557873f158d3556561873f1555249e00c891f0122006c6aa89269e5b2b1c6618a9498731b4c5184ba7974e26da4e9d0bd0f9515de2f1853c8aeb1544571439b955207f4557439995de2d0c5a28b410aaa2c6c7ee8b2085bb2a842aa8aa6809b01340be87a107321b2c220843b0d861a1c16e90ab1c760e6c3428575216a171c866810385d2040c170439b8d861b2c34390e30b8e17a42f2906f03e6433216ed0130d960e641f484410d860b748558e3b01b6034c035839b0cf215d485a85e50e7a09fc04381c7035d15d62608d468737110421d89cf0736071c2bb90bb0c520e8c61c42dd87320b742b98ebc85bb0e64365843b0d861a1c8068b451d7a147c2d3857516820b74385867913a625e417590571a29274e0e381af049e0b1a16ecb450d0a274c4c280bd05d60b7484849d396822d144e98f63038e3cb4848d0570af13d8e65c89ce87330fdc03483991ec6075484b908916b242445a250978d861b2c21d900d0a8217e42fa906f1bae3fe607680429ec7328c62f86cb212e3d8c2f1901a9ec7110485d857b0c523fe41d1801f01723d8a1cccc5f0d9610ec36186870d0a0e6480990e50b8e17a42f28081168a07cc8448df30af1439636590e3888243860cc862887330fdc03486c30d9610ec3428a211946317c2209097073203341cdc9cf1baa3fe42f485e500350e6616282c707360e64318404d8f4a013286fc1911bc943562db8ac91582299c51a8a8315860bcc86a50dd864e0c6a86dc541016e35a25c5c355171543660758042a1af07845f750d58f122e9c7a950d382960b1a51ecd4f147907b617182e1008607b44ef50d1860e044285cc3551541013685c804d2156433e0cc8de49b470bac6d1485b93be0b8a026c7a110b642e4855817d07ea01342e38687219b43245a250cb8e560a5c81d50c9968215e475e8df2809b178c2f285e9009a1b1a833c1f305d101368338019009a018417450678e5607cc83350c58bea17e42a08a0113be3e546b450b98f42216c2e38687217210ec8628b451682430c854d0a90f11431e1aa8aaca1532ab41788a769e971e241758d4b0b8e044c16183a1073a1ddc38587c9131235048548f4aa18b15cc5b890131d7a2d4a861c96317e6372a860cab70ab22afa2bcd0bd0af142fe5658355156542e61fa857320f9216e3d0885b092a317c855906a90b71e8485c87fd2176216a85ecaad06aa2b1285dc4410c4d42e683e83f5216f40345a9485b90b60fcc1fa848f216b15ec314817320c542ce24a90b18af6289429f50af837a2a62856c2970eed42ae2cf8c5ea153193c5a08a7703623cb40cf50a78aaa2c7a0bec7a902f9429618482c2a147179426450998a7a42642a050a18d761b041f9509f84fa09dc12e509d953e1564553509b8aaa29c284cc5f513bd425e5a09095963e1554577417d8f4a05f2849cab70a9a2aea848c54b20fd42365ac908920f7152c83cd07f16110ace1788b8a82fb0acc2b9817c9aa716dc6a9505187ce0f8481450418b4a01aa492caf509ee2c1a2e2c5e317d617120bec17d0cb20acc24a892507860f841f387a1208240cc29e8b5920be41fc2a48ab700aa2a12820c92502fa0f9c1f086bb205140de6618a92a0673d0c18382c0a0533b5c5a050218b8a404c5f5c15902b60b1a492c17d056624943d08bea9fc302348204beb8b3e147c32c8beb20253e8629e8ff29e232a4c6618ac4924b05f432c82b3192210ec4924e259e860b025accab915ee01545434925892a40820b5c7e902d513be17e82c482fb1e94159857302f90e3e7a182c287173d0c1644383850a3e820bec7a105663c442d3851f0b3e12540be838307be404c1848f43130a0b240e38924870705f41c782b3092a395478887a10b52169c28f857d07961a1c1f9802307063f8411a838b1c4a24421c5cbd920e60e4c1c49036870708d414c87f90f2231441c1903682fb0e3c15984951caa3c443d0853d0b52169c28f859f069e0f2c34384ef07be0e2c8198ac50b6e3d0c5ac83811c4a06040be8beb017a1a140e3804496b33ffc161438b9e2213bc22087a1056612542cf838f0a3e1adc8098f4316b20e04046874107160b0a5acc49520a23d0c74844ef8566125472a8f110a7a167c7f9438f8566125472a8f110a7a16a42d3859f0afa0f2c343808f050a0a04277838f07be1a147f98fe10ff21d221c7c2b31e22167c04784ef092a39543d0853d0b4e16a42be83cb07e6110c5ac86c10d720e3c6289028871f09dc13e8389071e097481481c7130a021a814d02f16852d66140828501160db48148b58a0d72b142db90599e863fea82bcb1f0b9a2c025acc68716b21d241c583951d9d41060478380a05b007400d9058a0531a146a54b59a07a)))) (q (q (ReplayFast.packedGroup 6 0x15e61e287a50f5215ec010814907ca15e432c87a11ef3110c5264579811a3de21f1ce3b07320f8c2bc8d4987be42da2bcc3c50f520f0c6a4857b0af23d2e0a58523208535261e287a10f4a1ea42bd83c30042196480984430af305cc6028ff28887053486943e39c7600841e2839902921daa1ccc79b0f5238ec0be86870f421e941f184431a921b2c1ef8fd916a617e400e83990b8e2bbc7a5857916893d2e7ff85c48af32d04556857905e2426a1ccc7a10f4a0e626a4c7a50bc635241ef8aef0f4a40426a4c6cb08870f9c1f087a520510f8e3d48e3b20de0f8c34383cb0f421e9482886b721aa0f7c1ee844108860f0c0be8f4316a617e42a08d4916e22d1486a85c71682430c07f8f4a87c741bc71d87a907c641aa836c2f1154141ae3d28b411b4341b46d043e38f4a1e841f1906aa0df433c3d08e3b0f521e9482883c307ea40a42f486870d8e171c2f2801d0e563e648644d498b8e41bc6a48687168a0bac7ff8578a0df1ff42f283ab052e0072836c5550aae2b52833c557153d416e25c84c70eed415e2a38af09a4334843e4503395b62c042a68b1ea057409c3e4500f8e5e1f9c85650039bd62c027f6cb4116562a4c53b8aad037a00d27f3c4c3098e1a12114c22903de006a7efc225035d3f6e8138cf29faf171c68a4fd1a15e29f27cfc29d15593e1e3fe86269c771ea40844d01866a3fea656caed1947152c57f42298452006a5fdcad90aa22bfa084c79b0211093e2a38afe821304dc009824f02121ad41c586b917f526164c489871a8230647ef81b11a020b02084c10900261e844c28d3b2055261609b89850d89317e5a28b43167e3f6c7f349d396863fbc7f689d303fa2bf25fdc3f3092a3af24e9cfef0b9a07f458d4985821204dc3d09031049e0fa400981370f420c247a1898513a6147c2d382c9038e021c0448085124d27860fe8ac093a73af4127446598de11922e2c1f305c10fd63d2905a8213004c1278e3b026e42ac1fa90a10fee123c31881090f2111965998acd16a22d2c53f8a9b08ca2ad21fac38b049e04dc8558ebc849f093c009813707ea1b041c5c7a518de416a127c013026e0fd435c86c107ee317c3d0817d0d0e0e2c1e588f508e201a42e287a5207a352c5a1902713a641743d8824f1fae051c194864b12522fcc5c08cad0f962c7c4d28a2b13d6173c71649d393a625d247acb3316a22cf45a58af7164e18cc47a45c58612328c614847b02e6288484582c10b8e0c843d28b43167e41744f089748717267400941378f36004c32c87a1026e0fbc2e2851f07162fea712ca3d15962cec5a48a7d15322acc85f81e10e1a2e041768cce9b47153455f4cdf8e1a19d25fdc59f20550e2e184838a8b8b004c3d085c50f4a2e3c8094ba1861238922e2cebd026f004c32c87a102fa04dc3d285c500ce1afc8478c910cb20c241608ba1064226745a28bfb19be42c25fdca1917f5337e2e390bd1f0d2e861848e6917412fee1848c5107423b3c0b98110974326741d145c58d762932232c6d308c90e8e5d08ad117f62b92026caed20ae2cea009c79b1e4a1e8402683a300261acc648859f0a3e125432c85c487471e840098495009a19641d186bd1922147c2cf8cdf1592421c2db4cdf8b3e171684390e487473c943d08013009a1b2424a86590d0e10ec1f683a30b8a14f42e385e30b6e2f745338ac3158e2a0c38682f31a2917162e2900c874740cc1d14b8b81022ae21d1d07b16b1004e3cd801285d32adc2a88aba8103152c55d40138f4201343d280130d5e02045a08b45025f2cd45628a7717162ab2040c7a1009a004c35786bd025e1e940be808105d20e8c80987a10f4a013400986bd0d5e02040be812f1d7a0ba617485e32026289617d8e6885d30fc4033908f201e15ec512854505d2107c04781f68103013400986bd02fa3fcc3fe8301033218c43b783ac802704bc3d287a1009a004c0409003074641f225acb4f15c6156459343a38bc6418c6a384bd0a79020680180811fe6020432c868716822d141f78c6f1e860e8c2e38dcb1312368c16043a387de337c7a190631f3e3f4425a862907460b02801cb4101023b5a7cfc62709e212d483140818cb21a1c3598b45204e2d040408f9f200640342e38d1505d60b046f94f9f8bc64032649c19921a1274e5f989d284672e04556408187da406a009c12f0f4a1e84026817d0026324c364865902fa3e7c07c80430466351c8378dd7010214ec831900e9f3f419c6d982e899271a1c21d86b3201a431417585c7168a409c68a8b408027324c3d0812f0f4a013432c817d1f3e0fbc0098a4c9f9b2b1c02a8a94817702ec0214f9f8d923f3484082fb1816422c162860509863e7c05b4fcd87e2123c033908f0d921a1c7e68a250af6171c2f2906d20de07cc342870b05c20bac17d90891a2a2d127e6d0671f9a41bc2f282e3074618a27e6d06720de17943134c938f42013432c83ed07d640648464c4b8b6e2afa097c7a5009a02346a38173025e1af4357841f180a3fcc2f487fd19f9093e5658abf0b1e2ae20b9c1831f9904be3d2808d1a8e05f402687a102e60fb41f786590d92425c2fc857b192604bc0bd806b010a1514625867b0ffe43b412781aea12f0fb47f9808d07da0fbc8714fcd82f615ea0b9c08d1a8e43bc1f8848f212e43ac3ff808b00d20a6c2bd81730756) (q (ReplayFast.packedGroup 6 0x20c2337cb35025e2cac8148d4b0d8e1e6c3438d8d12ca258c5f9866e9b1b171c53b878905e22ab47398d8d1fc919be5a185c714ee1a1c8258c29163e1734580866f20c70bc4834466f8b8e30a458f85cd160225ac49d866f14ee1a1c83190699ce62ab2831c963112a25ac49d81e10ce60b64828c3fb01be150a337c6870f8e19bc6c6cd8d1601412e2e38aef20960bc4556854b1ce62c02825caef12d624ec1ff85c7141e293c2a58b01214e20c63fe84ed183220c43688c2d0c4d410e1ea86dd0c9514ce25685330776101a820cf43092e004a81fc7fd2067066460450298f362d0c097868716562a4c53b82f30f12259462789af20431ea45624fbd8a9e2c7a7bcc8c507ad36362e385cd163e1ff42cf8dfa8cdf345433783fb1b1920c62b0852b1ef21c2c4184f798ffa13b42f1874907e6189a418c78912c62fcc4b5893b1a2a19bc3e584ad02e2155441e412f8f4a2d143d28b4117421ea409787a518de1a1c7bc82fb1eb21dac3d4812f0f4a31bc3438ba10d9220c469ccfe515de178c85348318f4a1ea47bc88311ce63ef2418c7a51ce634e2097cba10d7a04bc41844d58ffa0bec275876f09ca3d0c7cd83a6825f1e943d4812f05f63d6426a501b9f360b8a26ac4d50a42368480d85e313c93d660348f58a0371ff426a862b0c4e065c275806a90631e6c3d487a50d0e20c45a14d539aa61e22808cac717022aba806c54b15ed3fae2cc8597104d39d673a8b029f7b2da45a94d399a723f92723c54b1571195e32b86ef1c8d3eb631c866e9ef32b146a990a89e2b2adc2ab8ab89c77152c5ac4d53a04e258c5f9823298bf0a941594453828a114a615c327053e0c5a4b7c63b12dd0ff60ef83fc9853167c75e4c1f8aa22c02602ca6705e22a725d0c655002520c6549812f17421e241798a691bc215444184ba18ac225944b18c19189e22945f98ac50b6e330c5188609090a29dc193829f006e3a9c17987cb0f9a30dc5ed8c99149e283c6154a4595c2154458349d3a04e1f2a4c2c72f052e0a1a26fc72d0eed0de626f877686ef0de41bb801a85ef0bdc3e54911963e23d62a78b009177102c1e4485b95260bcc53b476b8b4e148239ec627074218a2302c3071f7d168e00c8f1489ab169c1f98da087f3006c00e801912ba154449143f38b4241021ccc3651f590e361b38d48871720cc44182908293167c290413183321daa084c74900d5009e01384950026042435886b90d6a0e641f9851f0b3e008c3d087a50f5213547f541098262009c3d287a902120f0c29e8149203505f655181378a962a82009c79b0f4204c40098027092a04dc1fc817d201a0e2c3d487a50afa2d141c689872056274c4ce8c6e82fb004c09b8027092a0fe4098857d07961a1c3d087a5201a05f40098027092a04dc1fc8131201a2d4c09b80130262412c7e4417d870e40f445d904e826f1e8409b8027092a004c1c587a90cb21e945d08a4c826f004c013817d0b462d4c3d48137026223d20bec7a9026e0f840be86c8846b337442d417d8f421e9400987a9026e0f8432c8131004e05f4343857d11ea28640118021092a1cf42d2806b046a0c847a1860501ba25ec61e8b41183e1e2211ac2990ffa0eac12e8623046a09fc3a448f5878614f239ec495204118163da8f288b7f2ba426b8ace8b53409c5a245738c460eaa220ca6b03c22a82009c7a1004e167c2d48131092a0f2c34380130882395429e87a518bd004e00980270b3e147c24a86bb2142008c3d287a92026135618589788027009c09884950026110472a853c88f72b6c221c559163d11061f38e3a87c7011c02185428027009c2cf87a909aa004a1ccc6b10d720fe21c5c6bb0d820fe20b9cd5316b1053656c855715d9052e6f082f1213905262cf84d4826315cc013c17d07961a1c71d802100460f141e183990f4a1e6c1f1857b0f521e8423281310292052c0a686b9201a16fc47a903113a6009c045847a829b1e84821808d011605cc39e86c51fd630a4488414b87860f14010865907c2404c2218173180a0e8a0a4c7a10f5215ec0a486290882123c278904b011a19647bc413188ca0f143d080230f520f0c1f383df0715009e098814b029a0194013438b8d8a418c046808b02e61cf44888c29071515e63fc857888cb1fe440a43e38f421ea41f185c71c761e941cc83c302fa0f2c3438fbd011e022c80890290c0a40cc23286b90a8223d407990bd207d11961e586870d8a2d145a1903d148a119418489851b9540ce32c83e51742404a814c3cb20521a1c3fd8bd9133a1192814d01107c2178c83450119f7a0f2c1f383df0d0e1b145228ebd08c93ef62e39011205240cc835847ba0a22d0c0118fbd07461ae40fb847b205d41ae2fa85f90039414601186b103ee3ef423d9012a06740441e183df206617e484c5029898e1cf2808c5e50bd20072804c1fd1655400635c8a189fff2a9c2c78aa09903320458f4fd98d720e8a7dec3c3004624445a283cb0d0e40ac4c489871a8230645a18fbd207a352c8044fbd87c20e8a7d0cb2b1e972a4c7608a769a930a5c1d543e38f4a1ea41f183990ff21e842bccc5120250f8e3d283990f521ad43fb86bb0b8e0f2c343879107ea0c1418590bd20010e6671d839907c615e46a4857907863e822bcc021078a052484883c50af61ea401081490af23d2c0468fbd0c51) (ReplayFast.packedGroup 6 0x165c1278e0519ca199447f8b5914a20e8a5accb590f36151c7dd4b598f362bdc65790bc8fa31aec3ca4665a1e22f322ffc5ff1649179e3fe82970dca1c943b945979e4a03768818e070b2e44342f385e50bd2199406e8b3c8ccb199406ec2ad01ba0152332c6330ff62ccc729905e8b2f440c70385e70bca17a42e385970cca1e6c59d466595da2bfc27b82ad01ba2b0c1938b3d053e23944ba8e0d130e292c4e28a0b166e28c472587b5106222c43e684850e2638b22cbd1031c0e179c2f285e90b8e165c5669015055a0374563870d0f9208044c48d4f11cd165e3cd829f2206381c2f385e50bd2171c1568b590b2e2c1c5a884f7120a261c06e90390fa2080485f4597855a17a42f285e70b8e2d643328597182e3bd483c84f70a92417c8768adc9deb1afc87f4597853e3bd4472890512ea261c661883114620ecc2cb86d314262734529906b1695199615680dd8ff6066418685f714323b3c089811101d6277c06e829706da19925acd10716b20a5c3fd911f03320c341d68a1906da3b3a88fc2970d8235fc3928aee9c0f447c7034d579aae1dca88fc7a1055a16da88ec6c117cd4426074873ea20f006400e91069247006400e801b1245441e00d895aa20715e479250ed8e1a392a86ec6d7037e2eca00bc68d002d38ae50a8e2aa18b007c8814f478c12003274dc3411d35308627c8f468b531d0c2d4433d867a308200bc92f002d161649785849dbb3b8476e4d79925e35e201bc7c5006d0e2e04c838a924f007449350a79b8a3f2a62dc68b07fd066e156819a83c718ec0f1461f8c3e316a820c68d20813d2617e8f489a531ff46944f218d6e3c826d9c1f31b653d9617e90c48b53199c2d446fb8df63d9281bc29f21b937660f98dd8a00b1fcc8534dbb8fce43b24a3c2fb17790f161e2894680bf096c02f41e38e22078c3384a61814e20fa2bcc79b0af2305c6dd857922120bac1818309223a44043c6853f0a7a1fe406f83fb19d643f45ee85b70e1a2a7453381e10d262982728ce510d321a4453c4e5195ba1a4c5344dbb8af239441848dbb1ccf1fec3ca4dbb91fe40147288caf0a8e3c72657c3091b75140e2818cae9cc7072c7334dbb9b7637145674e518af2231c7288e63220e44743d28ac516022d14813911f130e30648719036a23f32d45c08aa6a23b15e488a511b83962eaa888c54915c140168888e518ff615e47284ef5a00a07f477a51198f3e2cd288bc79f160144563f1878ca2272bac5438af113d229aa888c7a1220e443c8844fbb964a2c6c58e8fbb164d443e1849030a17b42f4575510d8f4a2b12883c30d0ff2441a885ca7f1c9a2992884c5790f25441624c9104a20f15e43ca510589221dea2bcc79b0af1440e07c8e76a20316dc56150ff80aa2cca2bcc5790f4a2cd22d3c55315b1093e576824f163915e63d085a70af1293601387a50e0115e62bc87a5149943f67e68b4aa0732d243868b5097432cb43868b328b4f40e487e8ba10a4204bc87e90391742169c1848f589fbb3f74599476b97423d643b550fda07215e43d28701004e2da27f4c01b1fd140e63d2812f20721afc4ce90f29b7736ec57450fb8aa62c8281ccec70f4a1e8459587a50af240e45a24d7b9af61ec24f0c9e11599439600c90e493c3278456345798f4a15e287cc553164943de0d48044a1eb151c56850f18d820e8a2bcc12f0f4243c42bc50f395de2b6c2a98b1ea1e32e3c09750b9a1722ae2877c25104ae0eaa814c2ed152d28e62c78a389db73b6c5824fb7839a198a0c0c481205105de0bb818102213e967db853e809b2cdc594804d1f4943b639783730fb10cee55c84411bde2a82112c33b044943ae17989aea1cb006c00e891ca1c732045a150d58aae2b82869c1970c5926161b9898487c70f8c076853e825f1e840974e4b9c1a392a868ca872193152c5444d8981aa3622862ce7317ca39a42fa85f900fd3aa675485a6a18732a45784fbb83fa2c82654cb691d7a3eec7fd466f8a962bb2116c2ef195106be11681ae825f19bc09786c282a305440a982c2a17b2bc40fe8af4a16f2c0c0fe8b06a15f113c24d4fb98156031a7a2ce931f722002112c225038e3d12337c66f11a142b62ab8ae2a157155c57b4ed5830a3b52854c29f14b1316e14b872518b5429e37d83450f8510c600e8430a1433cd41b383aa9d4724ac6278ea31209427655d829f1511426e55f829f151941a65ca9068a133164c36e87b0972b1b7c5ca50978aae2b6a848c557150d423656b855715d5422e0ac806aa103146c15c466f8cde3c920b2c1650c251f5617d82e0844f089c3ea446788ce22ea83ec0270a4141ee3d38ac2a0df32ec5414e7f803239fa835cc791c5a1f32834ca291c59237e46f84daa0c7152c51d504b95da155458e426384ca1f2c131826b041907b617d840f08163e6c50081eca083077c38c8cdaa05312143254f138b42126a490cc1912561b744908f1e9b1b00fc01e86728cdf1e943374cd98a962baa418c32f1e2519be09786c70d0e352c8148b2b0cde20c466c86870f120bac69ccb692082253266cc96512562da4009c68707963364009483194ee2cd46a5879b1061344e1268d12906334e44b18bf315de20c45a14d398f1234e48318fe490631f341a789650aaa2c7c3fe883105d606646f283a90b423d0a418ca4f141e1f2438c900b0bc6))) (q (ReplayFast.packedGroup 6 0x471e2768446a0ef35a44ae4091812241dc00d801d003201044ef851f0332042a83bc3cb003a006c00c8ebd1d3e30441fc86bd123a39fc17981bd1ea62e7c4b591c89823006c83b49158b46006c00e8019008e277c48a854107f124562d1801b003a0064023804113be112c276854113e9018600d801d0032011c020868700c2024448a85a30d161a5434791c6922b0184048801b003a006460880250d262452608c01b003a006460880610122247434689149823472c491801b003a006402386870082112c2768431089201844ef83ed182203744ad86030a8e150c4ae51cb80c2024400e801b00321a6448a40618032018400d801d008e1a1c34151c98f121a1c00d801d0032011c0208b6f0d161a548e3cfe921ca248c224844b07da13b44ad85550861471600d801d0032011c02083f913ea13b435b844a9a4317543868d20a3870fec2a151c18f4e2d0a763cec7162d46fe29284950a4546f624784950c5922de2d688b6a37703c40768c9b0085355e5f191210e56355a8dcc53b0306205a8dbd123102e060c2a051b58642276a8d9cf71074946c63f78f16a35f1e9c5884e5f9cbe1a0a7c8cbd51e0e03c47c84c1d983a1e228d6ca3f0f42297a254c4a908ad46ae291852507de170289bd13702913c5e78b8ea916d23af424a85c099a7183466951a9959a469e3d38b44a34b01942e051a396a2172c58b4ddd9bba2d427ffcfff156546864c488991c9946063d38b1e9b0336048c08ae4a33f161c17b519d8b0e2bba6c0d1811b012f8e8908be2a3371ad45e14f259ce639a40798b71098635cc792516d96a240e43e44ba9975245b28ccc7b10f6a11e409d8b7aa32f2a9c2e58aa4a32b2b1c560895f1585464e2ab8b4e92731b5449c49419282338a47ecb3d0d262ad40f082ed053a297c50f87b11af625ec44c88fd23232ad459e81e11335463e0e6806aa31b06a4724518b837a1a7c369860ca31326045a245638ac63c7a8c3cb21163a207459350f7932e2c5c592857f15e9415e1829187003e008c82b895517b2036416290f71acd461e31f830512f2036482b47c192aa03643e08349230b0fa429444c1898211aa8c1cb590aaa3eea8c0c4f909ee2be28bfc547179b2f34584517d8d6619728bdc4bb098e18ba78bc0db06163c5c089517989f22c628bbc0ed1f561a125b2cabd0b962afa0b1d15f0aaa2d920b0c16302c20b528bac55915b93f163d08fc487a70f4c57951738f3e2b128b8c1cd0cbd3fa600e8fe8a0cf419c55040338db200ca424c84905a5444e8898ab8a2df1abc33e4feb942a3fac71551658e2245928b6c1ad03e945ae0f08212a2d3048c18d5167849a08c28b2c1e719b5458e2a589faa2a31a9c3548a68943b10d45a39151165910d650e843514f50f4e56f83d3165d2df65748b7d163545863458b2aa2bf2c743478b2082a70e9c1d68f351e86096c0a9834ca2bb42ec56c915b8d422ca22dfc5bf15e144f689e8ad90d4e2cda8acc2990ee5455e7938788a2ab1adc09751538e063472761ca271d86288a8a8c6a314f1453e53e86d314f145365988f5314f9452e5988c691675452635988e891df23bc3c45147881a0f228a2c2730125450e0e68ecaa2831a5489fc69714d144f6347869515b91b863708bb8a277072432f50bb8d161a5456b4f2d875242ec1d64d4796622a643ac8a7c8e0b13046a3865d0e0a3cb289ccb490d362cc289bc655004d44d61e88b92a2671a843518a68a263156456d512f9a8230d2896c69f12593aa675e80d906163aa41858b69004e1e4a895c9230a9a10c220ec41d102d44a655b8ac70d56299a1e3c4c1078e205a893cac71bde2aba892c30b12e52f9e3fc8be69937326c00d4cf999f21f22891c4c3098e19f2890c27904ea19fa5d4c27b04fe19fa03fc81700fe2ea433f4045808a011c341511f883614f288eca8f053a2aa240bc683102e19f2260c4c1097a19f2888c67f098a1a0a887c4b70c5d15e679a83a8821f1c2c66a40dd821e03742f187a90af1443614e910783c2333a881c1970c6143fe19090f38f9a03a43d94e03804639e206ec10f0f0a1ea406e899d1c0543c65608ac3159a2b1c0fe8acaa1db0a548504ecf861a06647674fdba2222bd2796c8e90cba12340354bcd979a2bfa474c66104b219721cdcab507362aaa087c7a1021d093e4f88f2c821f093c3d485790b8e1e947ed85f721da352c3cd8b591f7640f488787930d0e043c47450ed8c163f6e3d290f299832a4454d8a9919822a3a474cb3f1686163c7ed87b1167a29fc55a897b0b5223a27edcfdb0f6143164e48a0f149e2e4a85ec9c1140e291c5c950b781e60c147928e68a0d703ec4ef505f8896112424784f2809b013459d50158aa62b727b2c55315ad35962a98a84821f03cc18287931aca3d940798305218a043a728ce51166e29d43558ad89f5b154c54f4f2580fe0b9277ac043008a0b92127c7850f52093a667cccf0f95015e02b87b49ce31fe488e47d18ff21f425accb5915d930ee37a8c3a8e0b019c03287049cdb01940e68b8c9c9739b473882c3039a03540354e0d8cc6009c32f49d78d22275a703cf5f074538162018fac903f207c413802903720852700c6bb0f7d32be1fd8444982f0ebc13b83a8979b42dc57e439b87362aca5acd0bd15ed093e1278b5291ff0a9470046658582165e0e68604849f) (q (ReplayFast.packedGroup 6 0x35d2809c6b923c51dae06e87930f4244dc3b587a920251dae06e876b0f25478e8f18c5ca403106433e4f6786aa3d9a8ffc08d032217bc77351fd850a00628fdc7e317b115fe2bf8af6a3f31e5c5a251f78f322b126b0cd6100313fa67f48ae6a3eb2c3c27c8aeca3e72c3427c8aeaa3e329bc27c8a6a8b7b01a403285bd200947be3cc90128fd71fac40a51ed961213fc58c50b9a1722bda8f5c6ff105547a6046808b0e81479e533829f14c502f605e808481eb0dd41d5404381ea010a8bcd17915ed479614182750ee5478e35c841316fe131c8db4f5b83321ff41d74db397ca03cc66e8db298771af461d47078932096462487030e0d3cc614b83730759043e0878df305d63cc453385b706e23d6a798c10f14e237cc17583651e61045660c89030f6a15ac1908115063d0e7e3ba839f0ee13d6e7348de6821f298c1758df3021e1ff43f48a7f00aa335e533824b8f4e29da075c3a51eae0194125831f0f5233747a880eb0265043e0cc8a63021e335c1d683a919ae094e1298f579eae0b8266bc37106ca29fc02a8a66821f06647e08cd7021e390c14c83af075a017c1b7801909ca416c317410f8332335c695810f14d534ae6958c94821f06647e091e30032139466b857d14c629f408783a9069e0dc41b28a7f14ce330c4ba8bf30f9a171c7e4410f94fa06647e091e30032139466b857d0642017c7ad834f06e20e1453f810f2075478e1b78f5b9cd220ea66bc1991f82335c00c80ef033237947ad4d2b868a34aa7e0c2971f8147860cc87f3060e0d0c1d78e9b05322e6464a91e09cbf397c33e51e18686477e3fa87c2a3bb046418c51db8f3e2a4a8eccccb19a1446e011911a921324242b451458cba0f940354fd381aa3a4221cc4391fa541162f89044a247463c1604e598dca3962832c3a9075e09dc14d4217842e1b3a822c5f3003139262618183003123f626b88fc878b1dc43b984e5078a45143674e03a2221a0c72490651c051c96391872500313c660eb81e1156a0c148224dc19e321ec23c1c2a50f0637ba4afc7311b81236620d91230a7915fe2bf8b18834718cc1e783d5005e332427c8c650e1a257c4738d8d0f92068c4c389030ab615a405884a711b1475e56e8ae115ae07f456c51d58e1a2582373c6e71621474e2e58cf4a3a3053c03540d181a202128e7c7a7205545b68b68b3a88531ac42128a1919ca2c9c756830918a210a44a08aa688532c743558cc9084a28640f08cd10cea1df41848bfd18a223b48d880dd21ee2ba48e780bf085214728e7cc510612429c1d082c2a39b1c641ab87caa397160c78c8d92a1a71ff486951c98f4a37343674e6f8c7239ba8e3c3751baf0dcc00c4b6b8bde2daa0f7c1ef1bae19fa8e2c419237314f42f591b78a8246e429e4f7b9c863dea236c4bf08d944ae32f865d039a0fbc03550e581b616c429150d7a36e14f283bc6b320bf448c40b5011a0222d2a816c5cb0e7d3fa62e58ae89deb2ccc58d85cb16193b4e49789c09d9f1cc4765c73300313ad61b480189d5f17545834e9f892e12642904e7f93f628ec4da8b0716122aec581856715f1387e37484eb0ee1386679a83690755374e57b8587163137463958729003109b613685449ad3175458b48a783c2358a1e0c4111ba1069e453890712f60c6418b85690f6e069c1e08479047a3872689cb310d3e29f2609caeb0d362bc2608c24b05352f7e59b8aaf21ae29e2506cabb054a2a8a4fac5210a460fa406d806a93bf075c66740ed911614f429f80ed01e2326c7d5495d8fca17b43ec495b97e622544ad873e8a6b2fcc44a873f0a6a39324adce1f1c99249e35e8e14924706a40fa491f89f2263a48ecebd16d212547694015836e002c00a82b50286386248ac0f117a91f862fe85fb00311ee601d803d133627aa2d1c7c904de1f322a3c6b500a911261838343075110c626b85831af50dfe55a8961154502261bf8018810f0c245fe40858112021c042801887f337a482f434b9a260b0211dc6d31b25065615c82b5028609240b3409185e207845f04045869e304a020cc790e2e12b433a40258efe0a8415188090f7220dc38c8670803b258c44a81e105e225ac49d86970ce21dfc16b82d302da18e433a81db184e1544071834b10023ad41fe401b863a35dc11d821a8033007400d8019004a01041828ef4808301147f48019003600740128d6912ba01042fb8ecf2255011602283f8808f06f46694045808a248c00e801b003235a44ae854d08621fec01240458e860244012801b003a00640238041032a0fe43c5844920be374c1f687e1008a249a1fcc815004906563a1802512e6371469f89270f3240b2048c01b003a006402089df12b630444ae854708622f7c186802480c3035c0ca810a804b006c00c801d1ad2168c48a801b00320074048802500c2011c02089df12ba0fe44fa854b12b6247474f87890332259473f8111021624ac6278301017e035c4ac8a0d053a111c15c84e7036206f403590e51d9640b248ec01d0036006475e80d90afa16bc292891f07da329c48e4a0d87960fb4757891c922b0bac00d801d0032011c02089df0222150450640918b46006c00e80190122256c2a590768123168c00d801d0032011c4ef80910a824712048c9150b46007400d8019012235a44fa40918036007400c8047008202448e38d6907f1) (ReplayFast.packedGroup 6 0x24ac60c8905186a0ac43d94bc18b8e18ba526c7ed1c21223e1818e6682c333fc40a888f1572058435c8ab70ff6354251ac5c716fd223e0b0888f060a28044b98abb156e08046d1488f82c2366455b816114ce29345418a9d05da28f444789a9145e27bc4278815061a2e3c56687f90fde134455f8ac722522b2c5608a35145a135c6bd8e4f18ea1c4c38a897b12ea0cb41978d4111322fcc7608999226929360b089e1a24a415a447c9e1040227843fd816121262ae4708905702c2424c55c89e10f1a299c3c882eb179e2b043438bc1158e15f45418a3d146a148c29080bf07960ae44478b9f1d822b143698799159527865268ac7157e1fac565858313c1293642c8743157e424c55c857d02c21eb42c18abd061a14842688a4d0f25424e8fb8acb0b0e27864f08ac4a0471fec7084c318bba30c25dfc4130aed062e35d8bbe82c3062c0b08b8f157d062e8b9818a93c31e9455e491992322b0a08bc117102124664f08859a3ee2b2a0c5cac3061a2ff4565902313c105864bb816115720c342a98dc5156d0586563830d158626a4517884f1b8a2b345339129156e2864849870d09ae40743128acb1506441c55e85cb0b0610c43e4891919f21b6436d8989031205045c8889919c6216454e8a3d03160bb40b051078f4a1daa876cea901b9381e0db8e0704c143760cc83010759429e2f6853c9dbb1a7436b81bb1dbd3afe76a91fd07553a8e2f780f118812e4e4908c5b1725393e51687b09c6f0a8c06182b89c0f1df43c08ea29beb26048954dc79c8614826c2c79f1681322e1f0914696cb1fa46df4619882646e2278cebf0b5e035c28486fd1ef644ec06744b78a461424067446d89e212dc6c240f78832142471b853d0b5a11b205bc0b70bd617bc00c80f70a42148c1f780d101723cd40358221063d03de2d68e430c2e186487640b78a7a14fc20d80bb016e03dc29180190b5a390c1108f35063d25be3bf896e933f1e1401b41338d124372069c68922c902160698084825704ac0424125824a021207cc0f90109032e0658084819f033c04240cd819a021205cc0b9010900860108132803f007c099496994de161c53548fd96de371c3c448cf81ae16c446746eda34645b232bc7a71571055e54580551579054e4c0815302ae0c0c50286550f25055e0a98f5f02ad13363d38abc82af28640a989810402055a0b9c7a714cd055e0c98ce31c0d054e30581530f3e1bb43d286570de2260437786e50da2055c901817311fa2cf454d8b1914fe2ad457b8587053a0bb43d884cd173923f60b99203032e1fec4b4805511fa2b0c79a830d20c925a65458f0b233e2a1a47ec17311fa1c344ef48fd8ff60bdc2be8df482af054c3cf86ed0cae1b940ab817396a22a6459d8ab314fa40e488341578f3e1bb43728e5102a61e9432b86d10b6e055c0b987cd1312261c4c588991832254c47e8a8d163a2a9c538829d1c9d23f66c98b13161e322c56941738f4a1e9c5b2415791fa2d420a9c6e50c16394450c8969069e1e7c32b86f113021bbc37686d113be064c1868edd02e6054c1d482890642055c31e8bdd2202267c84241738ff605ca76ec30d1e6a0e9414d8273063e1ce48534969a3d61e7c37687a50cae260409a86ef0dca1b4472892030f4e2f74712896912fa25d44a98bf31ec6465c0b887c723c60d54808866b135227bc76e8abea4071fec2d88df5832e37d247ecb4b153629fc5718ddd11fa2c9a685c9610802342a883c29d05da441a8f5c6bf1c29478e53885cb14dd195e18486570f25474e7e78aec9f570ebc7d583a8a1ff0d3c1d4446787c2119a6cace5b05163652096c12d010943ee1a790fe9eaf006439880828c97192c19f8f568c970b841d382751ee20b02288c77d0f62144432550c389320ea41d3815504aa01aa7d5c2771ee1277e7d58af113be2b745c790fa9f57430c4278faaa187277c82bca190c4b18946284ee39aea2b1a75cc0d909dd15762ae8988989b160c8e949df93be0c346268b130f4203746e28ea91d722abc1008bfd0f5240c275ccc4d1626277c06e830d1b8a2cb47548a95166e3ae453c8e81853a18cc176868d1d013ae66268b1313be03747548a95053a0c344ef8c4d1626371459687a11696109459b8a53142629e44c38937112e21bc0f082ed0d1a3b8c820804113323ae2626c815061a31346e28b2c989b1fbc5a487fb1642160c82b830d13be2cdc6268aaf1a7e2d2c14e8a53142627343198a7905da1a340de8c75065a0cbc861892b1832313c4828ea3132a00548f550c38d1a07844378897126e261c1068999208201041c54ee383c20bb43468ee2a0af0c3469f8b4b152a313455789df166e37145fe899d165a2d2459086330b962cfc82b87a713c1415e47f84f92185313618689df1ebe2cb442791e3152a2f641008b2120ae2c0c0798be51cd239dc1c48c4ca3c73d7c4ef82ad061a2ff45a482011aea40ba69ccd3901b9277e40a89df16060c343fd8b210a9a25cc56e471b80ee01e438d4ef3853a06f477947958d721e524efd01313be3eac6288a1923c618961858ebd2362189467d51e395ba2bc47d5899d21f53eae5a58d751f9931d663a82b49aeb1e9c59f49df8f3e2cfa341c6830e16277a500c3051ce62dc47d58a011ae93eae5b8841b1ce6061485b4f859f2e0dbc341905f05be3e126bacfab0a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6414b806b0032060c03043bf804e3c9c25e85c714221b443d684df1622425c2768c79168a0efc4b184ab89c61e221dfc4f90b0e46e43d68bf3117a1f243e685a30ab615a40b484ab1e26138c1df44df8bc6402a25eca110ffa40cc84b446f9c863a12235d00f0e5e13b436387728463139426f4027804e2d0450887f91422009c62b8b4083431e8c56240278342009c58f854f0ab22c0448a8ada82df17bc4ab40278f5a456c55681a1004e28443938b4502de29dc271819f165505be0c88a110ffa1c2c4b18bf317021f2456285c701c318bc0c887fd0eca13ac70c40278342057c04580270f5a456c556866714221d0c36880e1163e1ff43b8877309c613b459584eb05322b6c350806b141e293c3c4896317e622542218b4502de32941a78355158a3cd4093831f046206b433f44438be644a20d0ca111ba21b440138d09163e0386508854f0ab22c047838ada804f1eb48ad8aad0cce28443a186d10d0e1adc27184430f1225944b18c1917e6225407087a1004e2d140b7846f0b8e293c59584bd1ba2006424e81a108d6478c58f87a920d112f652787ad22b62ab43438a110d6e138c3c4896317e6225407087a1168a05bc333874302be478c1aa902088df03843d687a1168a456c556868709c61e244b18bf30e7e4082070c0e114221adc221878508de006425e8b450e4e1f9c7c589170bfa3fca25ec4bd088611bc00c815f0f5a2c443438a1109c61adc56d878912c62fcc4b28903189e1e148ad8aad0cce46e43a185a31a2a1cfc56283bf1e2601c403a89c916561b7c2ab882b15de34045498fed053a00543d786ff14910efe027858b183a04ec2b6856b077e12ac22b8a0f1e0912f6221846f0032057c3d68b1101c21a1c50884e30d6e1e244b1889517e6456c55691b90b8e3e2c5a285cb0bb22c7c3fe819102de3c4c2c58c1d06420eac3b7862e82df2774152816f158911be2378b1f14221adc898446f94221ca424e87ad1622038434384e308861e244b18bf312ca240c8ad8aad23721ff448b8b4508de168c3e6835d1e26162c60e813b0ada15ac22784ff1b3e2c02237ca1109ca2c442e385d5160234946cf846f0916189a235c4e51a6612f476840e18d0e28443d684e30d6e110c3c4896317e603843d18b4506d2374400c834f0f9a068444a915b155a199c3a18a4f02de478a0d0d15b155a28443688d710bb636ac5808b11163e106c699416f93ba0a745498d011dad03861a78687142229dc3d684e308861e244b1889517e62594452915b155a199c3a18ac5054a283c52780e11bde07740b78ca5168905be59586df069e46e43d083751622006424e90c506564772070cb2b0dbe2724562834f155a46e40af83810f422c443c4811d00f20a944b28963114a240c44a8319063a37bc16a87af06560684070816f0ada15ac1df8f6088871eb450884e30d0e456c556866723721d0c12f8443069e0d9c1b98b450f12258c5f98895186e2b1415289991e26013c8f14443888611ac5a2444394221cac35b8adb0886257460f446b94220a5c04787ad09c61a1c8ad8aad0da21e244b18bf3112a46ec58091671b560d746a88b1f0f9a2a4c3fe90cb0b8e176c2758d2516223d0c23583ab0f52188c0cb90b0a2cf284435b8adb22ce110a8f1ca0f1949459e3d68a1109c61a1c3c48965189e097c8ad8aad23721b4486584eb22ce3c4c63a8a93060e393a8b3ca110da2432c27587ad09c61a1c3c4896317e6456c5568c3722ce0d542ec9021162146ee50886b71bd5459e50887fd0f12258c5f982970e7e2b140cc90a0a2b7459c8ad8b00a3731b74595516799ba459c5b88dd91f5d0b7e16f8684a33f17ac2f78018a2b728448ad8be78d6a2f9a8adcb410aa2284456d915b07831ca41e05197a1260c04171515b95b60c048ad909305c5456e50886b722b6104420680ef193643628adc0ef14221adc6e8867ca0d31b745078a4f139241a456250bba176456a26fc7e709bd36f63b98dbd0e8145ce3d684e31e4e30728b6c5b702c1428e14c8e429a131ff46e88d09214544a61ba8f8aa16b1ff42f585ef2147374400c82970ee53e6e20c841b23753c4e59586df218934ce3fe84e5214617943a4845b1a653b463fe8f130e9234ce03583f321a5138e81e82eb14ee42d48948b4105e22ab46998cdd1ba2138c51285c5160200641e08dea89c740f46998a7722522d041788aad216a33746e882eb0da23e6c8b684e315b60de44a68ed086f33d0c1c28378a2db44a485a903d05d61ff41c4894d16a629dc8948b4105e22ab4699916781e63e5c2a04d33a16a29dc8948b4105e22ab4175903d0da2459c5128be5191a06a46998be5144a32340d48e6701e645b41c282c0a2db36f482d8bff0d8d459e58082eb216a44a45a085510a96153c56d8aef129a036419f8f4307d214a47218b1ea2cb0fa429251358dbe293c5c98b34a25342d469d903ca16b40f453b8a9305e62d043fc8530a1270db41b780189ccf3e6c5124e4f8ffa3d0c1d483a7032e369e14c806a922f41143ec44e38d6e138c3b8427b866a0cf417d836518c60b840bd831f04f606b48b3891682f7369c0bd801e9b4f02ec0bd802081eb064407a4c799f92403c82249c398f21c5c4e1481b90360b826d1ca8302c22b2454e8a3d21693546177829d133131d614e82ef065e369c60e4bcf8c66) (q (ReplayFast.packedGroup 6 0x115a2c6cb4f164e20d4599858d16a22d3c5a58b2711a22c646c9897b187a15645718521140a17045258b4f1a3e2cf45b78b69170f2a6c1798a7e9497019c8c4458d969e2c9c41a8b4f0b1a2c9a40fc6b3025d0aa620384a7095a15a2120c2a911c9059e0de86a905e6059c5c382411376207a520c5c5046928e68078acc92ab424c63544518c6a047c70e8f0308a22dda09cc99d027120160fe86d31f9e1ec209cc60b002e2f0c34386b901ba40745ac8fbb21ee165c09c89df01ba0ab44028a47161a2ca45398a07138247cc3868cf90f920c844c48987131642944768cc91832240c4a980bf03b600cc2b585690cd614748cc83b51c39201606e81fd0da647d453a8b0f138a292c50587118f6237044ba88bd0ad61b4c3d8897517e625ec47687c90f9a168c389816916ee235c3888475079e115a388d12d0a3a029c781413993aa29f45988b49162e2cec5ad86ed09f218cc4c48987131635044768cc911ce068c4818953229a452c0ed851d0ad615a476281bb0772129c05481388b2f3eec77a85970b96468c0fe8b0e8ce7258458045979626172c590457f81d23a5a201cdb915c90aae75187311f51005e00b860b1481045e1f585970cbd02c608b823a802f2d145c780170f4e2f7200bc017224a290200bca7f171e2c9c5208b330162005a08bd12f12f502c62fb8b4b010e2d4436983090f2614ac59e86330d1a10944ec8a1f1e3232a469c909715ee45e42bf873b176e2394896897b0ce6336c1e78d41095e30d420381b1036a23246af88050556058200bcb3d171e29fc00b81d703c22ad45ec8d6712aa370a00bcb8f164e29045998b3d0c6617dc5a2879916a22d2c369909714721e0445e8bb7161229fc3468a5f143e19cc66d840508061c444688b191be2377411d91cb0ad644b44bd84750162350422b8017022e236a51ccb091472239457b8ea923d9425e3698b3d125225d44e38d9307962c645b480dca0d30724035502181b21802520cb8f1432290457b8625234e2f72520cae3171e2902808c2750749403e6618a9aa0173a0449b4ff38fee20527f6d0cd1ef53ef60c88e189f3f1e9c0b04f9d8ff616da732c08f0116181a4bfc57d0c811e3e184878e8313062467f46ab8d560a3436d8cb2831306244bf808718df1e746374d25819e042a4bfcb450f2e06260c48b8f163d06260c48f9d15b6154c57787a1168a3aa43d48c6e83133e7c358903d1f3a2d0c427830d16562c4453b8adb14322d145c78b1f1ab239943d885cb12f625fc446891b0aa615343098aef16020624500862502262ab454980bf05da34927d3c5a916793e7e59f8b35109e16a27cecb3f0d7e40f435c8b43204e2d145d88b1f0d722cd453b86bf16561e84588823b12f6350464b8ce515252d6e81c8b3a81a72d6c3c4896317e643c41cd8fdd20221e244b589531dc2258c5f9893b12ca30644958b8113b22d4459e8ca7142a1b4c31980d303021d3c3d98cd11f393e2e4b5896312762fcc33b8b8123293c4e358865c9e0b424c2e2801884a70dc4180819921ba094c1d44ef786863b9e7d582c08c030b140e6860105852986063800b14c1332e8ea8ccb18c93b4638985d91a2937be1f38662970f1b5c5c34dbd8bda18aa6d7c41317aa03c483b853c9b3f075c4af4d33a3824212692c1bd1f3e0ae262bd19d1621307e3d38b2a925b161c4964bc98f4e2ab2508c58b105527e62f6853d221e3b9a4e4c06b1c86189c247852092bb1e7c5564813950615de3d38a92840f1f145e48a9510262a3c36987b3065627c45ca87c51982298c34f8a2713ce268454b85b712ba081c5df8a8b0ace3a247fe420794c61a7c50c8a85040e12cc7fe42078a16182434f86d3144e279c4d0896512d6159c495895311a62a2c48585770902134c1fd86530eae081c21b495d952e2a5454786d30f8a33045438e9715162efc48ac5571509204e4bd8c3d151e2a54531869f0f8a33044098a971ffa16dc47ac0f309662f5450c481398320c3c3e28813147a2a041aa85b70ff61e441758ef690271f145008cc08ecb41d4556472b8bde204a394c583163d17ce17e894c897b39cc18280f316e2286408884c302f242da255c7a302c111ae07a8b4108ca284207ac0f5163e44c423591610f5a12ac23580271a9625944b5896312762fcc6c684bd16550b3e1678904897b03d458f84bd168a11ac5e88c190be62c0401389c90aaa2bbc6548a931b6244d45c18dab158a32ec55645f381ea3ef225ec0f5163e23d401387ad1e4e12ac0138f27097a25ac49d8d35142236ec3f3846b004e352c8e380190fb21c2c33881d71f4e2ab46688a76897b03d458f87ad0f422c442c18a110fce009c36885c7097a132c25c91c70a9e2c043f082970e5e1dcc34384e322e61e24190896d13f20eaa25ec0f5163e2844368900f0fc223d2237c58b1b5d11ae0138b34877f15f460e40f594221ff40cc83bf15de11ac819846f1d0a0a642be80f5004e2b6c85d878514221b443d684e30d8e30743b98dbd06420a141d540f58f5a0efc5778a110ffa11ac7429033004e2b6c85d8fc909ca15f423782991b76006407a832109c63072235ca110ffa1e1401386d1097a411414b846a897b1b4450880270ffa066479385c7077e2bbc3c287ad168a138c68a870b097a18c426fc7491c8512f63fe84eb09da13943638a190ee6) (ReplayFast.packedGroup 6 0x48e2cf8e848167027c09180ab005a18f44528c19064e28c43da8247090a04f411e8c2b033a23ec60c8a31064e1ed424280ab048e00b431e882b0dc2285c14f88611ab202cc482423d815600b460c8a31064e1ed424282470c7a048c09e880f1142211c3708c4f053e0d5401b886105f20adc48285131f7104f6370809f168e229462783270f5a0a7c156830f026a165409e8c9916460c6417587fd03320d3c7964123989e306419382ad0f6a048c64c831b021d048e11e800c816702ac60c8a31048e0c9c3da84850c7a00b4417887f101e215c452829f107e02cc091807702d23daa11ec2ad0636043c14f863d015600b460c83270f6a28c42428861120a091c417887f0c12229462782b70a26242c11e8565000e20fa18dc0ab183228c412383270f6a1214016809f0c7a313c87582f319320ef211ec0ab183228c412383270f6a1214016863d1ab22842055cc4f053e0c9c15d802b013e18f460c8a310f6a12140a280ab0c7e0ef4627829f064e0aec60c87b50a32313c1938b75055a383411e42678ffa437211ecc4f053e0c9c15d88a5183228c411e831b014e3e0c3da814516ea36143708b4f06aa031c421889f006e0be2055cc4f053e0c9c15d8c190f6a051401582670a2602ac0638c19064e1ed451884851b0a18f4452829f1082211c428880f076608f47c18b3306360d642b2812284cf0a7c627832705762dd437082ad04ce3834597426798320c9c3da814514621214015863d114a0a7c1d98261101e20bc42b884710fe298441f85871771039604f8d85061e0ab487e409f8c7a22946278c19064e0a7c51887b51162121404f850b0e9a162c07282bb00563772072c74d114a30641938d850e8622c43da8a31090a18f42c5802d105e21fc133856510c6027c2be8c4f053e2414072819b176e3aea3a6c09f0a1630641938d850f6a28c424288b10c7a313c156874d1e6200b443282f30b6e3264304890a90cb1d347988c1914621b4c19387b51162229443d474d98321b8451886d10da60c9c3da857d013e142c627829f162a2cbc4328880813f306431e86e1139627446c2874315e63fac43b885110622d3c66183270f6a28c44528c4f053e066c3a682bb0a26030c5dc8905013e0c624e5ccc3183236143a18a310da622c419387b5114a3cc47d48af7033621ee3a6813d206e099c0ce89cb10f51d360168c1914621b4c19387b5090a22c431e88a5053e203c417886110ae218c43f89050386099c059874c9f533cc40168c1914621b4c19387b5090a22c431e88a5189e0a7c4188feb105e214443b886304ce2ee415b82f30386002c3a6c19d0e992ee660c8831064e1ed451888a5053e144c0618905024605a45dc4f31864e313c1568e0d16e9027e1ab8359013e45a25dccc2b200e2ee404f4cc398320c9c6c287430f6a28c424288b10c7a2294627829f13b6162c57b89b113ee203c417882b108e21fc0cd8cc31ab3306419387b50b1628c4242863d114a0a7c6ac8f309ed73cec6154f3d9626276c5784267864e0a7c18c903704ce3cea798c86112093c66822862a9b0b3bd43708d849deb313c193829f18323b1415b80bf0f421e7c3da857d0a46315a762c2ad1c192de679890448e5b285c4e88b7884631f943ec91c70462139414c83911c8618b211ac30106e236ec3ec872d046938f62ac8ad29c1b0bcc0874ddd905e20ac43f884514c135662b286ff033a40da5eec7a11f191b865ee86e1183228c46a6c79f08d52186123886101c92f766a680168dc3313c60c8bdd0f260bac3708a3097bb353460c83270d62005c5ee87b517621e7c6ac4d4d80aa3fcc0064cc394c20aea5ddd1a10e7d2ee603b81228c7b18f452b84650c7a295c60c8bbb1456294c31e8a57189e30641938a310da21b4c5238cc3177206c47068a3f00aa2fb452f8bb11485330e1768a2297770c9c1008a4317da353451f4865817e0aec0d88e0c8c7b3cf42be863d05e6288a31ec63d146e313c43246458aa228ea31ecc191986142c627858f0b0e290c51f91ad0c8a295c06e8bbb017e18f4523818b00a918f66278a23135e0bac1768a2b0c7a40044474bbb8a160374038806f00da014c0278051064e0a7c15b82bb05d6134485e81bd144519165dd8a228943128483140e58c8a03925ddcc190b0e46b4518878500de01b402788a5189e0c9c14f82f3006e0adc61590070186144c091890510ae2eec04f4dc38b1630726dcc2970ffa06647ad83ad00be0e0a66dc06900ca170a639cb9108f2120c090851c8b7716ec00b8b51167a2d3c53f86970afa31cc1908c1c98e7390c57b8c7316120b0c0ac80cd00d612542458cdb11762b8a66dc017232531ce00b854b169d16ee00b8b4f14fe0bac17982f115362ad46468e3d14fe005c5a782f315360bc42dd8f430b5a31cc57b4c8d97ca32347344c73802e2d3c6398ab48b7729fc00b8b4f05e22ad41798a9b0be62bdc2dd8c738aae152c5718f49161131ae2be8cf097bb1e8400b812e976f005c53f82f3169d28e655a82f114fd1636223844d082604ba25acb4b096a16344b28b2716a21b4c60c8d93103f234458c458d969e2c9c5b6855515ee32a45c344b5969e2d2c599858d0da22d1425a8ff71a3e2cf453f881f187a2dbc1798ca91535207e3688c73103e37741f68b5112f62da43d38a3894973dac7fc4835876a))) (q (ReplayFast.packedGroup 6 0x1f342e3812285cf01b4037805100e2013c02981cf0e12026404a809b14ae1a5c10782cd0f1225ac613821307b619b40f08a2b03ae258c436834f0f8e3ebc51d83010a960b9c51b80df0a72154427f854f146628fc52184ed0b3e1ff46df43db80da01bc0288071009e014c0e787090136295c34b820f059a34542e383db0247153c2ea8a43147e1ff409190331b0d0f6e036806f00a201c40278053039e1c2404c80950136295c34b820f0f1225ac613821303c228ac51d8f1b1a290b36107806d00de0144038804f00a6073c384809b14ae1a5c529870d1dc2254461e88fc85570d0c80b423585f608d482281991f81083e52f879f149d074e613896b11f9026e04d8a5b01cb1e64155409b971e083c43883db01ca289c2328a5300da01bc0288071009e014c0e787090f5a026c52f81fd148e37140e9409b81ca289c3d681d314861f148d68583041e21c41ed846514a601b4037805100e2013c02981cf0e121a4c04d8dc5217a1b4c1668d7a87b70394513806d00de0144038804f00a6073c384846514a61a4c04c809505d60bfc10981e114550b36232879f0311083e2328a5300da01bc0288071009e014c0e787090d26026404d820e81cb1194529806d00de0144038804f00a6073c38486930132026c072820f92a21d540c4870d041d03960728a1914661194529806d00de0144038804f00a6073c384869310e21a0451582cd146e03741ed8e73171e338c5b884c302f247ec30142cd88ca294c3668a4700da01bc0288071009e014c0e787090d2621c43408a2b01ca0c143c98a33059a28ec25e854d148512f604c809b176244dc52f8d21147d0b36036806f00a201c40278053039e1c242328a530d2621c43408a2b097a03962328a530d9a291c35f806d00de0144038804f00a6073c384869301ca06c4166895110e21a047af8a2a859b294c04c809b19d21d5a072c46514a61b3452386bf00da01bc0288071009e014c0e787090d26026404d82cd10de21c40728951145e1d543d38188859b0b3477446cd80da01bc0288071009e014c0e787090d26026404d81bd0da630d440187568d0301b4037805100e2013c02981cf0e12026404a82ed22d50f6e2a48a3a839f01c4037806d00a6013c02881cf21890aae028807100a601bc027806d218907ce2508a43104a07cc51d8f49146507ce2ab874c839f07cc0e78bc314ae0f6c52b82ab146628642ab8a370c7b0c1c2b2c19919f50aae52b82ab0c3228ec4128307129a13567a185ad23090aae52b8a370a9628ec20982ab18b90f6e2508a4283a728cc50c8840839f073c513879f0f4e159452f41cf839e074c7668a46841f1e7c52f420b85e6067a0e9ca270f32296c0e981d7041621bc31e83da841706f404c80950416083c17986a514ae17dc51941d383e6157a0e7ca2703e601c4037806d00a6013c02881b112e2073c85e81d303aa06a4034825909aa294c38f91c90d0113563cc8a5b03e6026404d86d30d3e135452b867f0e161d444a786e107b5188e37285150f7d073e4b88a2703e6188c0e787bf14a5073e51389710c4606c40f984d514ae3c4c0e786cd0cfd188e0d8865b03e6145452984d514ae1e7c3d380170acb015451744d585e6135228ac71f0f4a1b3c2448dcd1d61135635489b717d23ba2163c96b033d07ce3cc82c700a2014c036806f00e2013c2b290bd0d0e026452d81f31486135452b86b50d72294c51986d31966253c60c823b0f4a28fa26aca4305e6289c250c555195228da0f9ca5b058e0bac028805300da01bc038804f0aca42f44308a5705e20bcc5158a271d3633740cc84a10da21b4c52986b70ffa13547e08a191f92006428a81f31fcd128666e86870132026c250897d12a61d5c52986b70c46312450c81f30a2912863d987b1064217cc51b8587094228fa430c2c705d637da1edc7a7145d0b1e1638a570d7228cc50c83db0f322674420ca430aa63c5c51b43db858e295c35a8a5300a2014c036806f00e2013c2b290bd0d0e3b0c438895107b61e6452d43db8132026c1ed42c78aca1a1c04c80950f0a21044b58c271d86084c77482c703ae06c451586230d96218451d882509dd218620986850a82210e07d8f928c471adc3118a3290830144029806d00de01c40278565033e42f2163c5650d0e3b0c77481b110821a1c16383210f4e1e7c51787a50f32297c1528a3f14b60d543c48f7f183921063438099012a084c0eb85651d86209451d895f01b228dc2ab85551466290c2098ea31d961a12412c54b0e9b036451b45658aca1acc3588a570d0e1d3451382f31466295c04c80950aa2156451d8a430a7a15042f78f930f121a144b581d71f1d1d363588a570d6628cc2ab8a370cf7036418386008c8b1a147c982e483e719e40f881f3019a006423186cf0f4e027404980692031159633d83fb0d6628cc35786b10d0e295c2b282f105e628ac513862397ca19122b2ca5314ae026404a809b115625ac4a98c2711a61d5c77484370da2209228cc9ff12c227ea289cc23051d121605582f310f9114e0c886230e4a40ea18dc3071eb50c6657b8017169e3f142aa8557164e40fc57142f980d6390c61f42478f4e2b3211ec7030dee4332055c6e11b0a02cc5a78c4f064e0a7c5db82b7015629fc75390eb005a027c31e8c191462114c3da419d8b622e3209ecdd90cfd) (q (ReplayFast.packedGroup 6 0x27ac16b82a51abe05821dec0130a6200120e9c93f11360014009879105d60c0c3dc415386020dc47344005942e001428c4009833227e2002c00513d6002450981530779002600289eb0012280c0a9803d007e358c50385550ab227dc49389f2801300144f583db0012074c009803d007200fc613893b18ce19d45078a070e161b943bb828913c60bc410943db800a27ac01e8039007e132c27689f30d2a09d461388d3127610dc63385570796283c50389f70dca2da433189e703620bbc10889e284eb27ac0e9c96b0f12054e17889e2800b054c13a8005140615544fb83ed16d2279c00681d2800b00144fd815304ea0f6c0048f1b00263454507870b0e1a284c27686bd126909d6002827513f5054e00289fb140e054c13ac9f30ab2280c739872b0bd609d20a9c00513f6054c1758b71081e424c73443db85d600144fd80f3002630bc13a818f0bde0444317843d0a8509d600289fb002600648498faf04ea43721e2c5ef19f9054e01f803d1ac5004e00289fb0026285c1ed89e70cc215bc3f48a1f0e1a12841e2893b13161f2c1a789e305e2054a252c2f1094915be50183db13ce004c2b78a168cc30f6c4f38013142e284c3fe8a030adf155465489f68abb156450143db87b6146650f879f141d13562aa8a0287b7004c50b83db097b0bcc4f144a1807a00fc3478cde87b70f1450987fd0fe6280c50d83db12ca02cc0e9c1d313dd0f6e01f803d0026285c6b18a070f1215542ac868713ee38544f943c58026285c1dec03d007e1a3c3868eed16dd0b9e3d389ee8027004c157c7f91425004e1578a1f0026281c0fe87ef14350abe0098a07007a00fc3d087db17621f7c4ff8a1b1406284c344823b12f63324633401380261f8c50f40138026278c01e803f0f8a1fe43fd8f9d1426280c0b0870d0d2619d449d898b0f92172c3d489fe83a71e9c50740138026287c5d88a0314a227cc50c91b10aa627da009c0130ff6280a0a9ca2513d5004e333801321da27fa009c5cb178600f401f86870d76284c3868d0c800b074c0028a1f0026054c3ef8a130d26278a0a9c2af002501d63dc89e68027285c0e980098d2e278a002c1d3141e001450b868f0d2a1a2c50989f3140e1b9468e8f0c800b00fc0a489ff09fe00ec2ea853911e226244798903183201d40048007000a26440098a03103a284c3f58a1b0b0615a42b581531b261ed436f86dd02763d820a9c14913fe13fc01d803f0baa14e447889890026280c40e8a130fd6286c4798903183226441de4013807e05244ff84ff0076175429c88f1131214ac28c8149141e074c00986670e161c345098153140e1a344f141538fee054c7008e590f4e0f120e9c14913fe13fc0098667007a00e401d8991007e074c50b82e714360f6c29c88f311ee306448188d31276319c33a8a070e16283c0a9865d07961e7c50f870d14260ef450187f70ee2132c276843713e50ef602785831b261ed42b4856b049211e409d83bc87b717542e480171762280a173c1d3142e0b9c3f58a13029227fc27f852b007600fc3f687db143e37c42ae91d485cf074c50b82af80261e320e9c14913fe13fc009852b007600fc8b189f70aa2153c4f98a0303a624dc49e893b125623e44b585390baa287c1738a070c660f6c78f83cb17f2286c60c878905d61ecc4828321055e25344f343db87b61e5c50d43db8da2281c369846b14261c8427687e50ee10b9e0098e1483a7004c01e803f18ce385450341498f4a283a009c667007a00fc34381d3142e1284503863318ce24dc49582e714261b044f9854913ee0f6c4ff8013029212f21edc1d3142e0b9c50986c113e600fc01e86870942281c633893d11f200ec27f854d0a72280c2ea8bb1002d0b9e01f803d0d0e12845038c67127a23e40e98a1700760f6c01f803d0d0e12845038c671276262c49e88f905ce279c0e98a170cce00ec26a85390b9227fc1858d3889ab13fc4ff87a11df6287a250c1d3142e1afc4f984a1097b153450144a183a62e3c50b42e783a6285c343803d007e281c633893712560b9a1edca031762287c0fe8a1b0f3627fc27f85d50a710b9e2328a13140e278c64b86d3203a286a0e9c6870cce00f401d803f0f0a04bc4ff84ff0aa2153c4f98a0303a6281c633893d11f214e42e3903f0f0a199c36141d38a9627dc2a889f30d7a0fb40e986670f0a1b241f6854f1406233c173866283a71a1c0d881d316d2279a0e9c9e3007a00e417981d304210b9e4c08a0e859b1acc2098c5d088a12ec8db4059809e17642ed878912ca306474b89db0492161c27c890311d62ddc46b82cd00b2050c09d851d106a15ba166c04f10a613e448188eb18e5083e18887cc83e71adc5f141cf95722b2c4ed8abc82471a1c32e8b5c81cb35a4583409b91b6115a04cc66107862eaa04ac75b0c6101c62d687ba80df1fa44fc404f809e288a028c57d0932345c66a404f8136295c02782f305e2289c51580511476152c2a8854f104a28dc5198a4309aa17ca036cd2b1bc9014e2e3903e80a3026c52b804f05e228ac1798a2703e612841048a42809f01b4037805100e2013c02981cf0e12026404a809b14ae1a5c0728a5b0f1225ac613821303c228ac0eb8301024628ec5f28c8f144e12145174123841e026c52b82cd00da01bc0288071009e014c0e787090d2e1e244b18bf305ce) (ReplayFast.packedGroup 6 0x1e9c3678a67089e242439f4211869e0a1413e87cd130e306448187b10ad229dc368844f0d9d07160cc83070c560f146df85eb09ce00647a18c1681eb1fa46de4075800e29ac2aa8a71007606642a58a6d060e00f403a8a7f0f422e943f48cdb09ce3d0c8324075860e001c535854b14da1554538803d14f200ec53e8075177e16841f98a751e8607f453981cd058101d6532800714d61554538803b14fa0c1c2a58a6d007a15f45378cdb01ea01d44ba87b1229e29cc16082c30c0a072c24a848b1176033203aca65000e29ac2aa8a7100760c1c2a58a6d007a29e40cc8075038a092c60241c597e629945c0870d01ef2dfc53a40f58afa0c847a1833500be276c2458a6712ea0a941aa8c9f11460c5c385821714ed01d653e8a6b0b8e178c30b8a6f19b64194036c321066a276c8848a66807b13b47e48db9233d00ee0cc83070fea01b477b4039993a1112009c70b1701001e06c8ffb22ca3d0a002c005046a03dc65489e6800b001c11a8005141600ec4b18895002627ec6548e8900e9004e00985311405004e003862513c600ec4b58c270026285c01e8039140e1a8c1098289038a281c0038e8f1436004c50b8005141603d43698a130d6e1c7c6bf41c5807625ac61389e30ade279c4b28c191d1e286c11a8073985a3af201dc03b13c500fe76a862e807700ec0038013142e1a8c3128a068077004c3c48a16800f004c50b89f313c6001c4558013142e00fc11a825313ce278c1148a131d1e0bac17889eb1d72378c3838ebc800f00fc11a825313ce08a4509800705d6378c6248a0e800f013c4b1889512d6309c4b28c191256004c50b89f3007e094c4f186ad04521b447478a1b00e600f401c8007007626441088213036208fc148888510be071413a89eb05ae1dfc6588b910f62051c3d94275846a094c75c89e684a7278c4f98013142e0bcc4558013142e0bcc4f986ad0452284c01f8e8f143608d40028a0b007a00e44b2896b12c602ac613889513de084c77287b9051202d4381836506023cd40c983a4845327cc11489e713c6004c50b8e8f14361a9c1798485136e27bc4b188950f7214647a8422993e6094c5018235016f286431e403f93e6004c50b84a113e600fc2528a1f04520bac11a8253140602dc4f38199143233ea114c013142e3a3c50d8253140602dc4f382750afa329c1148a0684eb3af411a4229846a43947bd833f1ff503de00984bd142d02de21b8a0704a6280c0028a0b0e8608d411485e30bde02dc07b805505cd08a60028a0b0a7e14f420c80f1016f08d421b8a07000a282c1298a0304ea1d0c00c89e300aa19844f781b104520d9c05b44a593e6094c50182750e86001450587e9180e17b48ff87351bae1f6221bc43713c500fe01f8a12886f06f4330403f93e6004c50b84a113e6094c501816f13e6094c5018275007e006213ac005141603462f5911e807f001450589f301a2094c5018d0913c6374411a8013142e281c3508039007e432c26584eb094a185429083cb1caa10dc7cc88d304e9129611a8013142e281c3508e8f143600f401c803f0a7a129472a819f0a4225944b5857d1832309c46987b10422192421b42d99b760062068c9f30026285c2ae800514161abc16c82350cba0f9c76480b513e6342428f806b0cda03447b7466d8362072c4f1866113cd0496068812502b919860098a17007a00e435682f304222fa4455451f8ffa0a6412b8ed51d090b6611a800514161abc32e851f0d0215f476481b1016a3a3c50d866113de025c16c89e68cc308d40028a0b016a27cc79a866d0ffa1982340c2350026285c1758601097a279a336c57d000a282c11a8ec903621abc05a8e8f143619b46848e4303220a6473683af1c32279c175809713dd19b64f986618026157450b4625846a00147d98a0a8adf281c0098a170d463b92298c01310a914660098a1701e612862a889fa846b278c0098a17046a1aa450986ad13e627dc0028a0b09423acc50744d585323252250c01322c6285a21eccdd07b737447b943bd98760b667368604846b27dc0098a1722c6004c50b8005141608d417882f313d6279c0798e6717ca023c20d81f104da0abe7448da0846b004c50b8789007a00e44b2896b184e08440d882af13d60b644f38ee5197627bc11a8a1f000a282c05980551cfa286a16cc2af13d600e401e896b184e08440d889651832001450582fb0556286c16c8db313fd0b664fb8b9b13b50abe01c803d12d6309c109828912c6225411a8a1f13ee004c50b803b05b6266c16c89ef13ce0d3c19a855514060c1c6214235846a27ec4fb8013142e001450583bd13e60abc26a43bd93ee004c2ab8a16855f17b45bf42538026156450b423593ee004c2a58a1682931fa411a82528027001450580131b3227ca009c01313f615345c78a028027001450581491c2227cc0098a07007a00e401d8a0118a227ac4f3829d13c60bb435281bd188d05263f782af0292278a0e9c41321ad052650d8005141636644f98a1903a605244ff41d3800a282c50089eb0026281c34f86d30ff6280c6c9855312f627dc438862513ce0bb47724013861a00142688a0a800b00140098b97000a004c01e803f077a18cc5078a0703a619d43cf8a1f0e1a316450943bd9b1a074e49f889b10ea0014009803d007200ec0e989e713c60ef410881b118aa)))) (q (q (ReplayFast.packedGroup 6 0x2ef407f818d01ea1e5c301853e849703d43cb834301ee01b4183879d0f320b0c160824b04e6022c4ab8f71030a0e92139c6031b1614f406683fb0826072c7938789167e3e2c8138fa68497023c7f091b282d71a1436140f581ea1e5c03680f5000e1e140b58b528423033416141a584e630420b5c007060e06643f48235041e05ac4b283211e8630642738b650afa1ed4827416b8f4241947d582110752336c84f8f18826f1e140cf8fe281eb03d409b833f1ff62d5a09bc0f516ae03648b2860481eb03dc0368199026e00ec13e806908e2139c07a87fd077a43842e38e650536092c18382ad041e258c0d28bf3061e0cd482783a502d60d3c3e68dd282d7083c4b18bf312ca240c60c816a877b03d43fe803b04fa11c409b80f700da0ab43c2857d0b5a083c4b28963034a30644818bf3061e3ca40b5c3bd078a152c0b543c594da1aa458143bda06a013c6c08c1d0f620ef44d8840315ce2dec09d856a877b013c0028c1d0a9626d457c8b0316f63c3c09d80590ab503d601d827d09ce01a409b819900da0c1c6df85ad01ea41941078335034903d601d827d09ce36fc24c85ad0afa06647e1862f00d204dc0368307077a03d419087ab18760f143438c1d209d0f1618385c700760e7c222870b0e3e108c79380231a2a16ea1dec03b04fa139c6df85ad0f4e3f9213ecf431ff604dc0cc806d04fa379466d860484fb0c1c107896518320694725827d15ca2be45818b07062f3bbc57e42e796322d4457b8b4b16660b762c38ca684fb152c57a8af115d6329c3d38c56834b258c5f98e7f201a152c85c8cbf15cd04de0cc813704fa40fc614860901ee01b4107896317e622543d481a507ea35c45068998834b083c4b189651716013c002889517e622942b08307054a234472689dd06aa2f8406f8c3713560434416807d0a6a035442b887f11ca01ac0d28237043609d618b831d02763d72114c34f0f8e37b41d24137860e17942f48019026e171c61480f700da2344107896317e61cfc3d48b8a841f083c53689b71605083e2a5878902d729ac3548af0826f06642768db91bc903de0368229156605ac07b8275183a0c847fd8137041e178c0be420f826e1e8407b8229156605ac0368275183a0c847fd903f078904de55282dd009e03dc1148ab302d601b413a8c1d06423fec55084f90f12258c5f98965120630644d282ad0b8e04dc2b4856b156a083c8cc42dd954a03dc1148ab3060e05ac0368275183a0c847fd819905ba336c1738fc9155e329c554821702f90b9e276862120c90b76002804f04ea03dc0cc8229156601b4183816b0f1226946f2862b21c22abc3f484e7194e2ad455485671c962a7213ac0f704522acc13a8aa50b0e092c550427581ee06642be8de50f4230a40be85e305cd03de11480f70afa3af47ff40f784522acc036816b183a0c8407b416b94ca1a1c351816a81ef03dc553422986863fec550855500762a9a07bcffb1eed01b6654806d05e203dc16e416b8d522aa41de8aae81ef066413a80f71ff622dc7a140f784ea01b417882290ffa05ac07b8aa5078b05f4173c19904fa3d0c01d8bbf042e0e6a13ec4e70b4218a207bc0f700da0bc4550827504521ff401d8ab302d62ad42c385d90baa176c551827d16fe0e6a13ec005009e09d403682f104521ff455786a900762acc0b58ab50c122694212821706423d0c19a87b508e20fac602897b12fa25d41668cc912a62fcc4518aab239a1c34408807d16ee076c33588e310fe2e4402581190eaa080c683883e842f066418382c1058607340e580cd0c0a0f7420584e70792122c31440f780da0bc455082290ffa00ec559816b156a05f407b8217154903de13a806d05e208a43fe8aaf00762acc0b58ab5060e1e145df8aab073604bc3868e6304fa15f487084e701ed09f667c8321155a0b0c23380cc842f2abc4d2821684eb01b417882290ffa2abc01d8ab302d62ad44d285c704962a840be85e3154a085e2c3823f1552085c1908f4319f20fac38682cd1555085e18382c1058607340e58605019a0fac2058217079108fe02780050b0e13e43698710845301b417883070332092c11f8229155d092e06c8ffb067e3dba11fc06d0e8608fc2e382f102d62ad4183803b1566066412583211e860cd419f84e70c6215f424c848b19f21c2c3868aab155a1b3c0be809d04a7104c342424b84223eac83283a9213e06144ac84b90bca336c318423f83320c1c317903309ce3d0c773416b80da0bc401d8199060e1e843f48235026e05ac31584e71e863fec03a41378fd20c1c0cc90450bda0dcc55183a91e86139c5b285ad026d08d63f4819916f240ca114cde5007a05f210bc461155908461d7825520c903d60cc87fd1bca3f246dc83a9007a41147f081850c0d01d666d906480db0c1c0038a6b0a9615545368a71033200ec53e80751bca29e407a8a7f00da2efc2f18a750c5207f42738a7301ef3d0c332406d800e29ac2a58a6d0aaa29c40cc807501ea29fc6f2803b060e01b431484e71e8603dc3328a7281ef29e453e81fd01ed01b65378a65000e29ac2a58a6d0aaa29c40cc807501ea29fc01d8a7d0b8e01b40038a6b0aaa29c401d8a7d033201d42a58a6d01ea29fc53791f112d2171c2f785eb0032084418383a504f209cc53b8a65042e1b4474b897517e61cfc3d38c04842f) (q (ReplayFast.packedGroup 6 0x34c60e8f3d039e374c02691d281ab004c01d80f5033232a407b806d060e139c5d280d301aa18a42e381010f12258c07f8bf3183a3d8c6e941019e4e0fac02440ff92ca258c4818bf31ec629fc58c8acd167a45e46e9856b054a0c4415940d580da03dc07a8ca9002600ec0cc84e7174a034c03487850a560c1c2be84950092307419090650b56085c3618caf0159034e5a48acb16762d44026c35517ed01263438f271cc61114205829a802732a4036816b0026012419080d300923d0c03680f701ea32a40b58013066a013461d816b01ea01b407b8ca9002601247a18335009a0fac1668162809b0c8402680d51f62155460940d58642034e87b8c1d20a901367c890f71e4e1e244b28c190f6a073c58b8af516762cc415284f91bf9012618382c101aa01a407a8307009207441f5821108160f24243844701a60b0a024c1b101ea32a40b5801321ee14ac07b806d060e008c0e581ab035207e4741804d1e4e01241fd840f01fe1f844c2879f032503fe056860306d205fc18f40499e4e171c024878912c62fcc2a080ff020209cc41c40498fc20dcc4c28048809b104c2a08fe70d0a03c43eb860280931e1479386c30f1204141fc896512d60e94024892b1832309c144804d042a29e453e8c3514e507e60d581cb01ea32a40b5801321ee01b40fc853d12ae104c207879f1e4e00646dd819283f30354033801301ea14ac07b806d0a7e255c29e817b07f6104c20780ad00320d9c18f4193968640f467840d581aa03d42a0819301ea004c0fc822501e2180c6f481011d05064e06a853d01e9035607a801303f208940b580f700da0c1c3c283fb0826102c20780d50496064c035853f01fe3fe40e382c884971e1429583070536398c056853f01e200641b383a9074a0a5c3ff40d5860e180c29d818d030a04341d483a501aa369c3ff4225860e08943f08373049a064c0358295049504162a0810507f109363f083730bf632a418383a9074a1f9c14a84f300d6035408682c90a76111412682519cc60f8414d424d997a0742112cca9060e14f44ab8d8b0a7e103c7fc80191cc636ec1fb84f3089a040416141f981ea0c1c3c282a70326063403581f9049a14f4112840f05b109360c9806b060e1f8414a837304971f4c1d341f9831a1a1c009816b01ea01b418387850f12258c5f981f9096a1ffc11285c70c061f34207834f04fa09441d342258496104c21d8f590d8507e60c6801301ea14ac07b806d060e1adc35e829903f20e9c11286030032092c1b383fb01590896207824b04fa096482d41f985321af435b806d01ea32a4343878912c62fcc4b28013031a064c07b83070ece0e543af81f90496171c30184bf04fa09343678d4b063208945624319854a1cfc8bc890484fb09f41644225863e05ec2a041f98ebe1af435b852b07f6103c0568019044a08840fc8286854f05ac07a83070f0a0a9c205840f087e0a6c088811301e2035400c806b052a071c1d283af213e0dcc3b387fe854f1a1c0b580f5195201b43c4896317e614f418385c704e61f841b987d3075109ce13982a7069e1f347e342a787521db41d242738f0a12d43ff8107a1fe1f32009c0f50f0a004c097810722aa09cc29e4107860e004c0838f4301ea1e8409790e9070600643d4852b01ee01b429e82731f220a5c1d2834f071e1e9473685411e4e0c6406f8789054e32aa1c7cf4f00d50e0e2fa853c86333c9c3c48963112a2fcc4b28ac500362d12097c7a101ea14ac07b806d060e1e141fd8413081604bc14d8e630f5202b2083c01302d61e143d080f50a5603dc036830700d2041c3ff827320ca0cd429e83fb0826102c056829b025e398a14dc0cd1ff20432083c7a901ea3e44274878522aa1e8407a852b01ee01b41838107021a0a6c22283fb0816292c056429b89d21e148aa87a100da0c1c1e5849707d61e947938d4b05861e24162839f12ca258c0d8870b12562fcc3278fdc820f13a43c291550f4214ac61d80ad07f6112c069c1010a8102b602780051e4e1e244b2896b12c624ec5f988950cee02b41528b810e7e0d5400d89990962002c42640ad95862b044538a668037013c00288a5054a2e0439f83551c9a27744cc84b1109a01f4056887f0035004e3c287a101ea03dc03683070326063406991550f520a6c1fd84130816103c00c82970632041c0668e631e4e1e244b5896312762fcc33b838309d2163424b87a50eea004c56243839e8601ac0e382c086330c1c1c7818d01ea103c00c829708261e148aa87a9032632a4036830709d20c642e3853f020a163424490b286330b0c3d083a10ef6124c381870b1e4e345418c429ba2aa0a6c274844b020a150214dc3071e860b0c13ec0ff0a81092e2a180ff0585034e07a87a102d601b41838785096a092c13987a10f521e9429f82c50a7a362c7fc81cb0826409c069427382d61e143d084b501ea32a407b806d0b8e1ea413984130f0a1e8425a854120c2037c5dd42739ec6262461e81630f11092e3d0878519520c1c08380ff17aa04bc29f83f908160334731918282d71e6c1a180f519520c1c3cb816b0fe616f416186050df213a43e18495049611241c18d730945092e0c6810701fe111c29f840f0c0505ae125834301ea0c1c3c28bbd0582041c07f8273011e103c5ff89231bd212e426384470cb205aa139c24b060e) (ReplayFast.packedGroup 6 0x1e8c00980070a9e16dc310437783e2040c791887306ee312a163c785002627b46f382f3000e153c5a98b610a520f2c1f68b1b0d4606f41638633163a2c7c35b813712ca24ac32986d10a2a10f45b080070a9e2c7458f80130cc216dc27746618d6e2ea443942c79bce1e1400989ed000e153c5a98b610a520fb458d81bd0d460f2c179864f173e0b1a32dcdf1230d19263cc8ff48c7b22a4035415b9c6a001a009c78516a62d840ad801316c118967078ff48c432c7c277c7a7157d001e3c28b5316c2001c277801313d913be7138aa3053a0bbc3108a6d15fa1a8c27746238d4606f4477462187da149450280bf1c2a1af45368b03136e259462786230ea5001e3c28b5316c2056c4f68007124e29b457d86210f2e1e745848f471575188657e86a3160e13be242862082b73af417e902101b2253427789790a4a056c0e383e900d5001e3c28b5316c2189400389ec8c4b189457e878516060f145a98a6d05e6067c4b2892b1602313c0de82ad136a18f41e5864f0ca61dfc36a86d30f3e16dc0ca463d855a149405f82b90f4e4272312c78506022c0c5368b5316c20fb48108525140a27b405f82f3136e259462786230c4a198c3ce81b1213a0ae2312cb07013e1882311c9811601188658086018f4e2aea2decf8d0ab916ee38a8d948b5740ec27284eb1f7a00622aec55d171e2c2a2aec609235e05842db855d1a762c4a2aec0170e86055c00b855d161a388458b81fd161e0c244b9856f20ae2b9a2c6c713039d15be5888799002e2c5c2ae8b0d0b1a2c4c0fe85530add16362fb8e948adf2b4c6cc8b0e8abb15bc40a87fb1616182c2ae456f902a1f8c00b87f916221e9c0b0830b00aa2a2a0abd1af02ad159e3e28d5c8abb2b4c2a98ae68a77463432f45358d5e188a298c09d0d9e19e4638451f868e477a28cc0f91ced141e4df830b86164082281c7c118a113ee03491a4883b023c045841c89e70e7c2b544e995a21a6457f44cb81b20bf4300437da31e4062044c37d011112fe06d8fb700d512f606b815c892f125c32d901889731c344b5896312a62fcc611874e837306e419680348963051c12544a79e4e33c2252c46b0f61121e5a78b3317de2cf2172c2e505c6075c24344a38fce0dc43ec44a180ea2392249cdf314f640a4558409b9206306487b87b10f6a15ac2b486db0db204ec1dc84a700ba026a244cd9b15d9121e1a787ce88cf08fc594440f920e25ec4c4856b0ad21cfc207445183a20402226c1ab0201112e53a81fd14e5013e027872c82cf013c6ff4005809e00140b34449800a013c2284447800a013c4d5443f800a013c6424437809e00145c9442d809e24e200ac04f0029069e002804f034d0076002804f0039009602780050049108e002804f1325103e0279198832b013c0ca440b809e3faa201c0050a050fe6027882887ef013c37143f5800a3d121f9c04f17a50e2e002838a87bb013c002883c877b013c0028ca486a3013c0028350873f00140278e1c872b00144dd438f809e00142b34383809e2dea18cc04f09f50b9e002804f14910b66002804f1bf10b3600286fe854f013c7154031800a00c214ac00512dd028602780a08513013c216427d800a3bfa139c0051d2509660028f0284a300140278f80849b013c0028e2c8497013c4854229800a3092112c005009e2132008c0050021085e002880a83f3001440441d1800a20020e7c005009e2dda0e2c005009e20da0d5c04f000a20ca0c9c005009e204203ec005009e01f20b5c04f101d058e027882e80bb013c02e412f809e20aa082c04f17210406027882681ff0014027870e81ef1c0c89540f5a26639ec5394027804e33c4899908c81ab1b3c24591c881a71adc30c40ad9c8627d203ac9cf159101b66aa8b3c80b32d3c5648b39165e2ac431988fe809b2a8455c8fe90e7d012607a80130092104c853803b81ea004c0248bbf08263a8c183803d007632a407b806d009a0c847a1833509ce0164620873d01be15f424a82cd088a0b9c3438789183a258c56588951c9901665df84130bd641dc17391b70d0e1e244b2896318322fcc44a8507039d013607a801300922efc01d84131d460c1c01e8ca900da2dfc2e385eb20ee0064173804901ea104c183806d0026066430c86871a2a1c2c3428dd51f6a4042024c0f50026066402485e3025e14f2024c30701ea004c01e803b00da012419a8075009a15f430b82170f4e3c9c0c9404d802600ec07a8307007a012419a80750fd20664654806d00b2139c0808b6b0c521e242e385eb12ca258c00c8bf306ce01341d28b1916a245e46e981a502290166009803b01ea0c1c01e8049066a01d43f4830f033232a40368e4b1e4e0b9c5ac878912ca25ac4b18c1912a624ec5f9804d21c2132c8e780ad0f962d6c02c8bf7100a2ca202cc0051e4e273453c8b13166e2cb48208058815b3c9c11487c717be2cb2026c5c7239d00f60cc803d1bc9012607a8013007632a429580f700da03547a18049009a1e244b1889501a6085c03a87e905ce43c405690511c9901d601d819919520c1c03a81c481a7185430d81c4809b3d0c0cc83070d0e3c9c731829b07c223a41c740498026066407a8307009a1a1c79382510091013603680f701ea32a4009803b03322e9406980d51e860c1c3c4804d01fe171c8708cdb071d01363c489651832))) (q (ReplayFast.packedGroup 6 0x4e450c894118a9059e04d8cbb22d9026e285842902b6026c2b780dd0d621ea40b08bc30b6d026e2148d0502b6163c00b84d1130e30643d885cb09f2240c2b484790f6a09242b5813b085218fc04d802f076a017446283d88137151c2688989199223b44c3815b002e172c27c856102ce1eb4285858f0a3a154c0158a9f15b22b745348e510e1a026c7aa454792ee10a2268c15b002e172c0b384d11a0a10a21ecc55307b112ae4b8831e8853059c0ad84290b7a12ac7d6815b002e172c27c858f0a8e26244c38c1912061ec43da85690ad611e409d82491eca154c4d68ad902c618cc45988e711fe0a741984547802e056c2e584d18f9211942d3870d202912ae0ad8017085216f42e584f902ce163c33384ab0e86151c4ba8bf309a23eb22a3c7f90d6a1ec425286d10e3e157c3b891e51a4607d40d686ce89a336ac17344ab802e172c80a8553135a2b5c11f8a6888cf062467984a48853059c0ad80170a1603743d481610852119c8cd87a503122e047d644678a1603743d4816108ce005c2a38cfe88cf059c6b2815a8853056c2c7898718321e9425243a18b92184a0b3c15b1b32059a164c7a708d5059e2fb816684531e9c2524167802e142c06e85bd0b961eb42c7860b02720e6c660829d13be112c17682c903fa1c340f08cf5138233e43e48ccf0db61b64197898d06b60d740b3822912cd0b264e2846682b70b2430583a105921eb421486b902b63eea214c3a116422c6c369850b0f5a10a406e8b1d1f7616f4319868909f212ac553878f151a3bcc53844ab8a16265c63d83a116421b4c54684d112f61edc19384aa89a32a346a08c9714e110a66cc82c8874317dc164c46516423c742de82c9109e2c9a164c55d09a225ec56a850b059233fc538842907450b262ae84d112f623b46a083090b0e13e456a850b16362df434e86d30a3a194c05f8c510362286416483a1022515763e285b723020582268c5870f621b4c58d8b1f0db61ed4019850b14e20c2456a89bd07461e4c2688ead08522c744c484730f960f7c7cf44518fc6394a1efc32b0499068e0d180e485cb1e7407241a38fda20520c5cbb1002e1e640c5879d218e05820c5c7eb149a2ec43f6879105d6021c3cc8b350312005c53b8aad221a2a4a072c45101ca31140c582ad1c124704812418b88a203943608bc31531039622882e515ea062c5988e0916a22d240728b251b322cec06e86ed0b2e1a242ae90f7131229f409c8fd11a82068c7a940e585ca2bd470480e508a20f7c2ae84f91692062c5988a7d0272344c54c820115660a742ff8b3b16b618cc60745ffa0461142072c2e501ca1ea4704845102724212072c0e51c122d240c58b510aba2c1c59885ff19962cea2ffcd9908a103961728af501ca1fec73040e583ae114418682e51c1204e454c8a7d16a20394492818b16621e5459d8b5b0c66078455982e11e5e0d3c854816088a30b9457a845115c1077638a81dd199d172662985c88b9b0e5432745c98356237a277c04b00ba238a182c63320163342172c4ef118e080459282e50d72280432342e589de08045929075118e1a1c5ec830503162cc47048b5116762d6c2e490311d5203644a691a312f2359c65082e48b932cec83a8b49060a062c5988e0916a23cbc65d81d7160e332c76344ef94fa062c5988e0916a22acc2778b3b03c22e3c40a8b250ff22d2463289371276262c3768ea91d022a62277c9e119fe1ad47048d32882b2d0c3d390828317105470491c109de062c18590848b731ac44634415882a2c1c30585fe89df1054583860b1fb510564bb860b15c2105457a8451971e43e220acb8f0c16286468291c11c122d4440a8f17061a250471243df977e03721ebc7a715950ec60d481f686f701ac7a1815905850dde1bd8df10f3e0dda061c0c3018a11421bdc7a506ef2c7c58082c78b9a172400b87a10b79056e3cf8b1e826f10546c140139e162582003c78516c22d4c003854f002627b46f382f3026e3ec4590815b16360fb416385250f12258c5f9837b1616035c37e8d1f163a47543cb8b26858f1e145a98b61000e153c0ad8b1b026e379c7d8801313da0bcc7fa84850f122afc4b18bf31f662c7c3d187a50cb5056e003854f026e2c846f38fb10f0a004c4f682f316a606f4163837702b63fd43698ca70a2a194c2be8ce086ef1e14003854f026e2c846f3801313da0bcc1638b1f037a3ec43bf864d0da61922163cba7164104de3c2801313da379c003854f137a2d842128b5516a60b1c1d883df06ee347458d8525017e04da008c77f05420a8c32780111ef104de0de86a305e604dc28a89650efe0a84151892b0eb2193c0e88483117e0f5a1bbc78516a60b1c5b083df140a188a163c78516a60b1c1bb85b90afa2d8427783ed140a1c0a2dcc5b9173113be6f38785002627b4003854f163606f4351874305e626f45b084251fea30746788137065e0cb436e896b02c60414613888710423a2a1bbc0070a9e2c7c3cc8de70f0a004c4f680070a9e2d4c5b08ff505e6347458d8377135e13ba1bbcc4f12ca067a163c78516a60b1c1bb80ce8c47001c2a78c49163d0dde3c28b5301ae02fc6f3801313da001c2a78b6106ee2a9c14e851522a62c6a28ac2f30c450dde3c2801313da379c17980070a9e2d841bb8b1d0d2e02fc28a909b157e1e1c19386248a2b) (q (ReplayFast.packedGroup 6 0x9e63518a6e808f09dc58b8257162603ec545804709d63cd455e80ab12ca09e41b5c5910b7a1e2458a427984ae2c4c02384ed15a616f43368b14808f0c8412b8b130ffa09e4368805f008e2c348818702808f29bc13b8b170b2216f458a80fb15161a8c02342798642095c5898277162e16443fe85bd162a1dc43bb8687073a30742be863084ef08b412b8b1304ee1ff41b5837304f218743b483aa86e70dac12b8b130ffa196a1b5c25716261ff41a385b309d61be426c877684ef1ff413b83470b6613ac37c862d073a1dda13bc7fd04ee09e45cc87691b3909e627587fd1a52147c3b7857284ef1ff42ae87c321a62e6212bc27704f22c6471c8b1701f626e4311825684f316f458a8e39162e03ec545827712ca3bd46ad42778b220dca116c5bd162a03ec5458681069e03ec54586090b7a2c5413c8b191c422c5c116836b16261394276909306ce2b4c5528abd1a9e02ac44b89871aa2277413b436b845a16f458a82791632388458b834f01f62a2c30489b90e860e4c4b1862317e6225455e87cb06ca0d9c38a8aa509c20a744cc8ad304ef1544223422d845a09e458c827706d60e4a116c5bd162a09e458c8e21162e0d3c07d8a8b0c1226e43fe8b130726258c3118bf3112a2af43e587cd06ca1c54552829d133208b4297844686e716f433c8b1486d70d3c4b18bf303320e4213bc5bd162a09e458c8e21162e09dc1a7903b0ef21b443438cf10f1215f44b18bf30f9a171c0cc862c86cf0d9c75a427986d60dd41b99045157a006471085bd162a03ec5458b171dea259413c8fc9072716f458a8679162509e62de8b1509ca13845898cef15a509de2de8b1501f62a2c13b827907260dac1ba8abd003213942708b1315a61a9c3cb8b17013e21f21c9cb1904f20e4c07d8156872709dc07d8a8b0b7a2c5427284ed0ede1da4537801915a634a41b486ad162e121455e439197821f3213cc39104ee41148cf8af91632171c537834f01f62a2c2de8b1504f20e4c586465b8aba1b9c3e143939866082a13ccb190f9a2fd413c439187220e4c31742e18ffa139427580191e8636ec1b9829721cd03ee07d86cd154903ee07d8b130596196c37d8ae685bf2c343458b0e84f71b74082426d98922c4207dc25701f62a942de8b151c463e3458c85910dda1e244b1889517e6259460c89b906aa0a947268c371332037c183819911261b8c5734257a35e2af207dc0fb04f62af207dc5bd162a388c7c68b190b220b8458786ed0f12258c5f980fb0f961f343858b1104ae177c57c8a2506da424c7cb895f19720b7c13642579f1a2c6471185bd162a0b8458785910dda1e244b18bf30d12259460c89b904ad1a2617d849d06af424c52040fb85f616f458a859113720d3c1ac85c5181629bc35a89b715ce25944b18c1917e61b8c24e8c31003203ec57c42e19c463e3458c85bd162a164430489b916de2fdc386868f12ca258c68a8c1917e605c43448aa505f609ec55e835705c2095e371825715cd0b862c885bd162a2dbc4b18bf312d624ec2ee82e08d1316f458a8f8d163216445b7896317e63a743448abc8ddb16f458a86a914dd0b862c885bd162a2fdc386868f069e0d643e482e10dc30f740eb804084f71e9c13d46cd8d6a2b9c2de8b150aaa1b3458546b585f6095c81086e084af0bec12b45918b7a2c5417586b50b221bb45738a6f05e22a9412bc19901b2408475c8cfb1d22095c5108a191e86390c6b384e71b7d1bee0cc807120b11bb62c886cd0d691b8e72d81ab08151b362de8b150a96155c57c869915a5164635a85bd162a2c2c53782f1154a1b342c886e18b7a2c5406c8eb920e606a45f280068d9b16f458a8b0b0d6a0bac2aa902115cd1b0e64680f31cce28947cb8dcf0a891afe31989c3086d1ad62de8b1515161a061798a6e8c87467c73942798b7a2c54537827905d60bcc54590210c8509e62de8b150a961e242a88ae70d2e2b4c7d98b0e82f316f458a8af90d021dec3b8827902f2411400341798d021dec3b88279098e00640bc81850b8e1c2c58c8cf9064216f458a83a914de0bac2a588ab15ce347456946818b7a2c5435e86808d3f3e3458c46999e920122344cd010c4a196c57346818aa22b4a33cc9b714dd19b63568a6e8cd716f40038b148ccb18ec0fc466196fe2b4a32dc5bd162a155c324c04915a5190e2a58ae687c32c343d08b32878f1acc20980fb01f20f841e383c88a07015c05f82d0816302c454088150ff2213c55a80550c8502c640a8cff0f16192406c8ea906162a9455489e120ae2aac3608503155e0b14559839b03622ec40588aa68c932a8404d86479c262aca321cbc902c118f638187488c4b066417e833506ca0ea43fe80ea8c47259404f838f151517fe71f8b3a8b930a6470c45a7853a18422cbc07d110d163e50286fc8adf0bec27584e52126393a2afc4ed1bca157637d8c948a8f06642d78071200a18f2268c963112a2fcc4b28be103b2006a23cc5d5047d0b562bf8cbe814b029416a4429831e03bc08843d9803213942f58fc885ff0ae4444889111ca2064321851c81372e3c04d4217842e211a0adc02f0056147204dc84f02b641d404d41678b962fcc45e87cd0b462f442b58169087d056e04d815b02ce0f6417f8f5f0aa643d21ecc50b02ce3f64463809a85ff1eb48bf41678136142c0b3824985fe) (ReplayFast.packedGroup 6 0x10ec290857d0f2e27c407242518b06240c60c80b902c22854514812f17da0b342b583131cde0e7a0e4c309220d06b60d681c9171e2b520e4c0b90392408c70889730fc60c248b641c98bee0c346e28d3f0f222ff43fd8fba835b18240d6830303f617dc6e28973203e47ec3c980e5002e1a1c128804713be07242254251817205848fd8ea90b6d072607282c70172058427f858303921c3438989c516521b4c11d8f7512ea261c45e8c610ad6094408f831504b2263a0e4ccb5189a26244c386d30db61b64664890313822ca470281db039107ee72281fb01720584427881513c23e720fdc0b902c2213c40a80170ff201548eb830b1509072616380b902c213fc2c184f2835b0b1c05c81610162213c80e801701ca0d543e68987183202ac0d69057150906b640a87f9203a0394427860901723664305902f1ff63aa41908bed008d05ee31b8448825702e48b641158f4a011a05cc465022a2e3c3d38b01163e1e7407287a7017205ec2be8583008e04ac3ce80e50f4e0d14380849882f72e3c3ce80e50f4e04543d1801706ee119c2a6860b15b505562748a6c822b11943ce81150f4e039405c81551762005c6ba90091669055608a87a307021e9c0c480e508d602e40d68016822b1e741a4811500460f9c2848a05171e05ec3ce815482f701a474f850682ab02e43d385c102570c343b54115a3d6415c095815503923f7c3d491eb0f4602e408a81fb011e022c20f853d171e180a0aac1550f52011c05c81150f46005c3d380b100d63dec1f791bf1d3e198c05f865d03621aec549829d14ee2c7c17685cb057230548154155a3d6035c50c852302aa3312095cff9017214fc2a084c323d6107a05cc11506d610c421086d109560b947d986b11e26197c1f783e712e210740bd831f017244ec39c91d10a4502e6255843108421b44172836b0d62197c4b881151f663c4c1f3841d02f60c7c3ce878d0f5204ac05c417b91b235cc03f40b982f602e429f91ab0c2e148a20ec53b1c0610740fa42e588421e9c17244ab88421e9c25582e588d60b92255c4210da20dac78983ef1e6910863d387a3002e2e3c3ce80e50f5234f40c48421008d126683e8cfe886327841b54421989a2c7a1c0c7a9008d0dd63f787fb01ca10c45744201898e12ec31441f78932122c36741ad989a3eea08ac7a90f460b94023820107020c0c79783750fa21e9c0fb81ad06ca005c65d837720562c044c384ff0e5204520fbc30306d60dd46e283810402318c79787ad03ee023c65d90d908420f9c28483c9091628221bac2cb06ea1e9c3b2439d9832364c58f43818b722f9c1bac201002e011c3d38b1f0b06172c233436b8f3a0d2607283458136363a179c161159102a600b8b4e814b02a4052422585fa0d247e99122803730dc152801b0016089216fd0d91ced0226512808901e617ec5ff42158d52085213cc2a303f1011e1c08b0f008e0b7a137c5d10e361f22070c1bd04c5011e2de8047162a03841378047068a2a2c8d7800d157909be58c85fd000d03862e385bd008e2c541798b190c0612741ce8b0d04f216f40238e21162e164458a834515162c2c4dc836b01c234544b2896304de30640558bf3076642646d88abd020a0dd40e7439d808e0bcc30184c707022c3c04785bd162a2c2c7998e3c85e70e0458782f30b7a011c58a8b0b0fc21cdc1ce8f891c790e762de8e21162e0d145458b15161a159c193880714dd0e4e33886750c72101a1c8c243051d0e0671183451516011c58585bd162a16448d78abd053e02ac193855512ca2b9c1b583810ab21a2c2be8ad30a062c321bacdab06e90e062de804716162c541b585590d162b4c3208b0c86eb2a9402385bd162a0dce65d8006868b1b341a2434786b63bf21a2c047161616f458a85590c910bce023866a813f027c68742df808e2c2c2de8b150ab21984003426d81263b2212bc68b19e105e60c9894a82af1dcc30d877481f713b435e877881c316f46968b14808f011c34f409586022902023c0fb02ae011c070875b050a2c5c12b857d012a434c1364095808e171c04a8b190e5e411204ac04701c20a1458b82570afa16443fe870b0b7a2c5404a81791a290a163ad875d0ffa1be45cc83470b6a065c1d5862d050a0614263801884af164402380e10eb61d7436887fd0b7a2c5467881790c6245ec317805f1d7d05e607080470b7a2c540cb81910e06374416f40e18ffa038456990330b7a2c5412b8b17008e03845698a6f05e61a5c587872716321a8c5868687068a15f427687fd0e16171c85a87c917ea05e2179c5bd162a03ec54580e115a629bc17984ed008e1c2c81f8c790b8e345458c434581c2433c569425781c22b4c27687fd1b7e16f458a80e115a61ff402385af192a2b9c1a282990a962be40cc903f04ae0eaa13bc185070103860708b1084af0a148cf422d853a2772070c7fd008e1c2c2de8b1501f62a2c3cc87210e3e1c9458b8b19161e06442c886950f1234544b285c70156038455e404781f62a2c2de8b1504ae2c4c13b8b1706e629bc58886e5008e2c3c34b8374824f13b435e8770808f08b412b8b13008e0dcc5378277162e1ff407d8a8b0b7a2c543578d090ee21dcc27684eb05322b4c03586ad090a2af409384ab1d910dce58880fb151609dc58b8b0d06e60dd61b58965015613321b9c5bd162a))))) (q (q (q (ReplayFast.packedGroup 6 0x156420346558caa163a35cc6b9197e2fdc57f40139536004c54441bb837635e235ccb4b197e2c0a35acc890ca511b6247846c8d630664038469fa19e428c86e40c78b963452052c0a5018d0c563c083150ad51a7617682f300ea2972349c16b121d1a2619a831f003e0e02340d05304b119e627a860b1e860a643758453075d19de2c3891e8b5745ec2d5466d8cda021a338c0ab1a2119b63d382f31ece0452335c55304a10f8e8cf91c507c51786179828f8f4e021a03bc88512260a3c03b807b0bc1198608a80868cbf0e04179458d8e2a16322d7ce970701147e8cf8fa489af16bc29083ef0a3d0e4626b839113ad196e2c385fc8c971c5414746498aa60c12311c7a71505165e3cf808686731e9c1794337866e0ce47bd42438ba2173c3e387550486308c2cb82928c3b156417645c58d261a3c18443f58922190204fcb3f013e2b12171c5c520d60b8a120c24107e9186e034806508d1185e3f287d88c1713d429d806a89ab1ff427686bd18761dec26a851e85070a5c14187768c0f1abc684427f852e09fc3bb46038ace33f22fec4e50aba18b22fdc5410c5517e62768d1a8bef15241284129825210d2292c29d0362066429085251c8602fc87782b9069e222444a8b9c8beb1ff414c82971c8601ac82281970c5517a661d8e6d1f7d02c65b483e716d23af424a859f17d6053c0e580b08bcb0bf473184fa8407080c3aa45e383f60c142a980e91b5e09422e1c3e70cb917061f5917c8ae70c142a98f9104a1116e2b9845b00310476166812e8233047408c844c8b7f132c4f245bd8fca245a2dcd15114f21ab456e45b5919e454a2d9c54b150d16960f8881a88ff1d3c23f875485032f941408a248a27124429041a78efe069a149c51305250056011801482f704740bd45a185f6192a001c2a1000503ae1b280ea8ac31584303459f8ac217022c8c5610f5515ee2b0860288d315842e1401f8ac2007a010c561004104b62b08468808f04b402341298252011a22fc45f008d15ce2fc80468acf17a4023455d8bca011a2a0c5e3008d14ee2d2804689eb168402344918b3e011a22dc5f5008d106622d804685df008c20c8e5e80a31244028401585fa1b0a001c003002908b6177822c83bb0d6c0ee40eb860203aa21ec08f1aad0f7e19483de849f0c3c12743898d6e10f21bcc38906f111b623684f48a5f0c046b045079a8e0962281c4490ced03960728302818700ac06144fb85fa3232279c7f51a55108e017842289d3415412c4095a126025226cc2fb2035133602f90c2898f1c9c6a143c5878a09220bec17d05d9130e378917089773fd412c44b5a2be0c12255d06105e5128689c8258893331dc1814493980a0bca244c47b010d121e78a82f288cf3b5c043446597f6068a228d0c105e5112e70d82588893376c054443b9bc20c2221ccb6703910f0e1e18438821f043c18444358af6011a218c55115091086347867081633fe405840b38e7e02cc4c34017802e124a20ec01714390f4e00b84868747005c2504387802e12d203ac01700e9013e00b804e80b3005c02c4123802e048a1bbc01707a50dd600b843486d7005c76d4349802e0e1a1a2c01721110c3600b8f36806f005c01b430b802e38a2184c01714f50c1600b8b228607005c4e842ed802e2ac2172c017168d0b1e00b87fe84b3005c5a64251802e2b7a124c017160907ee00b8af28393005c54b41ad802e1b220d1c0171671062e00b8b2e8313005c3654161802e1b1a09cc01716b904ae1598a9c81d3005c5a940e59362152c4da40dd9532160c54640bd83ca36446b184af0e3902e600b8b5f156102c606580bc8137005c7944087802e2d02026c3210362405a00bc46502560c2409c84250f26013400b81c90d89005e0958017010e026c5b440878256005c043899d09f63af204dc12b0612026c24a837a813704ac75e8016809b04ac4f08017825634ec09580870316277c07280dd01362bac36981390d3a10945c785bf15d202e40b0884f002e07ec50080b11ade06243d2873b01d2013206ec9df171e04ac09c80b9203a039404d89b115d220543f1801703162f0c34386b114d603745768249008e3fa4386804d06ea26244c386d91992076c128418b971e04e421283a282571e145c7812b109e02a2095c7c5025504e605c8161027209640d68acf0136068c0c585b684b306b409c8acf0136021c072418b8f3e2b6c09cc1391a7e06b409c818b222a1b043f18c5105d61e5c05c80e50136444a0c5c4510273182c0d6818b027202e40b08259111e16da12cc259027202e40b086c1058e07ea09cce71027109661818259174604e212cc6b9111e04aa0c5c1ad1b3202c40c5901d03f5062e0c580dd1b02005c05c81610fd631140728df10136122447f418b817205840c58d3b188a16da0c5c2591b3202e40b081fb010e062c2db42598606407c80989a703f7039404d8b58835b06b40fd8259195217dc6cc82e50c16330400b80b900aa0582172c0b902c20b1e3d681a30b6d09662fb80b902c21f8c6728d3f1ca60bac12c8a89160629b457e89e91c4d09663f1878d0d0e38447298ce523f602c42fb879f03122cd412c8a79165a0c1454a42598f3e29dc8fd80b10bee339405c8a3d0fc6394c7088d3f05d61e7c59a8d4b03121e34343816119a2078449b893f1832226c16b80df0a82) (q (ReplayFast.packedGroup 6 0x81c5414053802a2a3c54c800d152a329c2c3830b2191003612b8597002a095c0e4805304b20c14054800d0cda0bb2006c0e919760034179425780a6095c6d043b999762afa15dc0152099095e12b84fd00a6095c7628f0884af005402982bb15d22a1c5758af501d20ee457b8bdd0f3e3e442c1846b04ae2bb21dcc01501d22bd457489b107722bb4345878912ca25ac4b18c19015624ec5f98895076636c42558bd1086e354465d8aa087731c3c07442bb80a6411c00a80531e1215545928083937a082c538405380a607ec20482eb002e020c12885490492041e3fe81991f82190a041c3b908120bac02981fb0392062c0418309046a02a43fe82eb034618cc0de868d207e066401e85c704920dac27b898911ca24a4444864f0a360aec19081068a1b068c0c5868d061110261dc80530106062c0d1863303f60724204850d0a36239444482b909ab06f418444098772020c029818b034607ec0e483090c6606f47a984091252143c47243b980a6072414f85e085b30cbc2cc80c500ad014e0298a87010613f45758aed002a1a2c26a8af484c3098462d8c190766248405589030baa11bc65f8101086e0b640e883b914a913f67628a8685ff0cbc60e81450f0d039e8ed829f0f462b02029c0831e4e014c0738bdd0b0e1e7c23591db1d8a33c2073c0151c12014e0738e5d01ce020c0298f2705fd0c6e3d38ac085ff0054598854b15fa3b143c48965183202ac56087fd207e06642a0919f13b60c841c6427d802a4352073c0831e4e020c02982ff01ce3b1413e8273967a18cc4ec878912ca24ac60c8e0720860ecc418810104e6241415184231202193a13ecec501061e244b2896b12c624ac60c8e0712762fcc44a8c87076620c41058a750c6624844e18101086e09cc6a8890523ce32ec53240e7802a2d4459d80150c661a2c4ea852b1d8a1e244b2896b12c6381c49d8bf3112a270c18d890509f213f413e85411ce62acc6a880e68637005414f829d159632ec55942ff80a63b1404181a705fe1a2c65142ff8f1225944958c87041620ea0d3c0150135030e2768dfb0c62187c8cf4053922a005454d80830de2432454c8619002e2a043c48c3d152604542c384f9002a268454c8053081d020e18d8597063607ec0e480831f220ddc1db801703163e441db82ed053a094418481bd01861df42878e991769030e0c58087002a3e44128829d061206f40d386a5143209643fe8199018615f42c385fa8187005431a863704b20a742e681bd01863b0449489311266225440c8c030a3a11f44d780bf06420bcc085838d01be03c44cd8d9f0031030e36e80c305fd069e46e8bb481070c6c0e4818b0106005c04381fb0492152412884f70152005418481bd0e3e0bb414e84ed0d6e07ec12c83030ffa433c81f81150ee215f42e386d10a8e0ce419389af06aa22340d3454791ca24a444490810ca1020e18d81fb0492152412886b70a8e1c7c5e28cdd010517360de86df065a26ca2afc57d0cb5151e18d808689e702ac56244d78fca1c9c3cf86b709da07cc3bc8771208a09545d6862689ab1e244b280ab0cae2bba18dc31b06872bac577801515ea2a1c53586a3090a195a18dc01506363b142ab83431f222b8456b89ad041629a21a1c0150a960c6c762809b15fa26d4536820b8d4606f41058965125630646278e07076620c44ca8e370202108c2e640e1845a0384532431b8a96155c5448f9115090c2e2a08b7e854300545a1428585320c6a00ac2a1002a135c3cc8343002a0a8437984d50f32119a00ac799010e0a8414291e100290a1618582850542151c00a42858f320d0c3cc8e3923f21e7415084f303320b2c51e8aef158a13e41aa8467207e157c14285c70e16352c52c428583321fd486784ed0d6e157c64a82851e5513ce1508199155a0c0427990cf08cd1866180803c85430a8430c8654836b06d410642a18f320a84043470f9d662bba32ac79d0f2e47ba1f2c19106de0eb21a1c087002b1e5c00a42ab9a961d6453b4225860e3622091c3e7008d005670b86550686048c3878947055608940e580cd07ca0054003470f8246186432a870780763682150c7992129048e71c87990246195484a41238caa1e6458f885b068619542448fb305420fb48138123018d11ee84982e286871c1c1a1847b0be60aac32a8da1000e3a241d8c28107622f92383c6550b6e1e643838ac48733037c0eb83988e0f19541b9847b9c8238bc3cc87070076195423d47078f3a195400b8a3d16da25944b18bf3112a1c1c3cc8dcb0b9638e2383caa7157e001c4cc8355170214ac00d46558f3219545a246ff86023c9232ac79918de1fd418381991ded18661a18ffa8b4f1a1c30c8bd689e313e46da44d789ae195427840e79096073c07385a68ccb39bc332890489b72e1426d44478e3e350a18cc999088d0b3e18c82ce805f00bc015802d1d6e268237ec55d0e811be6385812715b51bb64cc86ec8de334dc54746ed93ba0ef2373c6b30c311b362a0853c89df13bc3668733233d1b362778843188113be2098f990d9911fe56389cd155e449c152899906322412216c47f09dd0f560e781ab020a10b41ea89c68d9b467c5bf46cb9fca021a364c2510d8f15240fd46c58a920922361c567003113be27787548d830624424458f9b6e2b72150c3ed0b1d09e615082788d77) (ReplayFast.packedGroup 6 0x1b4423581af033e03d20d7c015166211ac53984850635038603b80e1089206ba0dfc3cb0e9614520d7c01516a229fc5a28485048d05ce2a78b2681c301dc00280e102e606bc343841d0d4603d40df8a7103b3313438581d59e0e001a0dfc7fd219e03242be8e4300be1ec414c89751afe2fcc3858dd112c205d45ea8a6c835f199c285878912ca02ac66b814599e2162c3c48965125624bc2c48c190766058c4438869020204144b1889517e625ac6138903189e06f43ac814504c61df41ca8d5118fa073c05385d9134634520b9c01501c201dc5a4844b14fa3f4428387890d6a1df43bf8b430c6e18d44b28515120614b40d7801508961e244b18bf312ca229453e8173027d06be00a848108ea0f442b48ae10baa3acc5834173802a0c8c1eb413f802a050c4ea8163020221fc45981d10666029c4cf831d0f9609a410d40c5802a470204dc01513aa031404d40e180ee199c002850b035e1e2409f896512d6258c4958c4f184e2fcc44a802f037e11ac05580e102e600d636f878912ca306423786dd02c6221c148812f10d204144b1889517e625ac6138c4f037a051410680351aa207643d781cf059a176417341bf802a2acc3c4896317e622546a8822d0cce2d0c1de87a7217d06be00a86d10896107407a846b033f3acc0648006827f0b2c03b8667000a142c3c4896512d6258c4958c19189e309c5f9802f027e11bc23586df0dba02ac0b18869110e05cc0a2c1bd04c60a44106800303d504fe00a813f0b6e2b2c65d84ba827f00545a486d101922b8450c8551027d03263fe86b7219e13b47958e42818b05140a382bc81371a4c2ce407780ee2a0454780050a16032400a8a99194e298c0cf896518321b4c3d9814713422a6c04d896317e63c3c44a896b12a6229449586a3018a18242c98b631b5616dc0e283f3118609143558d78818b051c36980c50efe18dc4cc808310a621e4457890d0b36016c10d833106aa09d472640c981922e22073c3811505037608a846a819f0d5437640c9802a2a545478a63033e25ac6138965183224ac351807715022a6c4d08a99000a032467887b30afa03742c4858b219e2a142a88a8901ce08dc1228b9503fe07543298a831526075c0d783cb0e3e3e8c067852881cf13441f940c9802a2a3c531819f12da246c4b18bf30d4601dc5408a9b13422a64002846b0dbe1b740648c1d01ce16dc54683830b9636ac0a085a30ab20e82073c015152a1c7c36889a115321ff40068a850aa2039c195862281cf13441c140c9802a2a545318a8113422a64285857d0f5e03742c590cf025e2a144228551019213443d38da280ef2a6c03b8005151e298c54980150a162a644d081150137329c3698b6d12ca30643d981470d363b441c7823b0b120fcc5b6896b184e254c4b2892b0d36091414686530eae0854219858480ef2a3c53186a3002a1e244b28c19153201dc5468ceb0136364c1c0409b802a0b2454c4077802a2a5454c809b19e215f48678076818b051c3268181048a092a050c2970031026e00a8a950ffa2a64368846b0e3e003403bca85143215442598a88801b13b435b8770800b01dc0028597000a00340508005031607ec00680150152005c17582e504b20c0c1848345047e318c2ea80f3049101de0028597001a1074002818b039207ec00682e500ee25ec04d80a187020d1204dc01509f2031412c81c90da6026c4468d41084e0282062c01504b20724197918b0611028600a82590da6072418481bd1d8238dc2114077802a09643698e9700ed026e19681bf0c19020e0e7858d18a6115203bc01504b230e432f405389f21992002c343000a411c0028f091d8a014c0028f090aaa020a029c01509d2001600283428067145422b8031814e176c2b84005802a00340028bdd00622cc4019879f01ce352c81e8676806700545988bdd0b0e476c3cf903d1d8a00545988cf10a96169c57e4031800a476c76280050f3e2f7400682a10b0e329c59f4005806239740028053001a3b1404d4031802a0034002813900a6182421280c50f12026c4b2896b12c627045988b2d16662ca460c895312762fcc0558831116200cc5d08bf7020a1f240b888b502660d7c0508031217a152c33a875508e6078403b413380f6308c21640c59d8a014a04dc01502721e244b2892b190e026c055854b21e22f3465d839b04e60a743c48965183220c41d98963112a2fcc4b5893b12a6082c6a889dd0d7e2cdc3698033020a0fe42c6874e8137005409c878912ca24ac643896317e625ac49d8c4f16b62d245a88b3b17de1f2c8a587c90c6604cc1ff8171095a0f541678ed9087d00160028e5d00a63b14006800517ae014c3c48965183209f4055858f090e1b4c2d74005802a014c0068ec5000a2cc45968b3301362aa488e82d9018a10743c440c5802a2cc44e0896512c630645f98895116200cc7878d51020a152c85e858d15fa1f242ec830a8137109433382cb0a963db2002c053001a026c18584f9040e00142c38ca7139a082c53c4005802a10944ea84a116922d445598789053a25944b5896311ca29f47e880551256313c613847d0a02145471b80c50009081e00a84ef207a107459f878912ca24ac7a58517194e2d0a04dc0150a96003404d8e75194e161c2674053802a00346608a9b122a00540068a9900a6005c2a58a891976))) (q (ReplayFast.packedGroup 6 0x17d40b08778828f1e7c58087a317ba13fc3cf86330d1637ac0a38a671de608d41808a9c828f18cc14f832711ce25ec3db81458afa433a09fc92b0156325c3d18a66827b00547048034826b1e8c561411d8c661e244b28c19076624ac3698ca7179e30d43d98181036e051c08e84b0818702ac8d4409b8dbe1ecc122864c80ef1a2c3c4896317e625ac49d8965008a0cac6e1404598322e5434586331386248421b824d1af900d602280c3005e0044002803522ae25944958b3d14fe06f461a8b4b192e1b447a98f27183226540558acd0766321c4b5893b184e1ff41c0846f01360414584888500ee3a1c0b08ae3028610ac3958502813724ac0de8f53186a18cc60c8995076613fc2378905020a04bc13c8821110a0f347454035802a004401780c3008a455c4b2803501561e9c8784035802200148ab896518320ecc793892b190e258c5f9896b1276182428587fd006a04f431989c312420514392809b02c2050c3688c4919e22ecc3d98135049606dc158813f025d051660c83b302be06442f784370c5611bc24841438ffa1c943b8877309ca028209ed15712ca02ac83d40359e4e455c4b2892b190e258c4368bf312d624ec61380ab006a18cc4e1814314ce29b409e83808287455c4b28f2712d6309c4b18bf31256321c01a86331276270c055860112ca24ac0de8f5307963c9c643896310da2fcc4b5893b0a2604f631984ff120a0a8c13040358e8602ac2858a75158606f41318381006a0512022c0c30c46005454d80111e4e2a443c4896314c6225466080c301222a0402280050e561c9404d83b681934564035409b8ffa026a022c01500222a447938a9b19820014544878912c610c4531889501222a045f987fd207e011434f40c3805e0044549846b055501de0618e430b5a1bac14c807708a63864392409b81863d0403bc4ed09be030a01fd03f219e1a7c72190930dd60a6482d402f802a004459d863316a229f454c8f2722ae141c4b2896b12c624ac627893b17e60ffc4e182a1005e2d240cd8b5b17ee1f7468a8171087d00be00a8b3b14fa3f447a9848315321d0c1eb801513aa00bc75383f680671adc27690cf0192390c12d82550ef237440c8803e8063005425d4011802200cc018841d01ea1c9c0ea4033802200c420e80f50e4e1f9427681f308863c842de4031806200448ed878912ca02ac3cf81a0806300547048010805f0c944034011800a01dc0178011166600545a88b6d12ca24ac34d8ca70afa1b4c53f8ec1037e1d62008c011022a00540188077005e050c1ba878912ca3064458892b0e860014285903d163e12947698db10b2604bc4618b2b0f1225944958a77037a15646bc40318286004401780770c12045400a83750f12259460c88b112561d0c002850b207a41742528ed3096212047d04011805e01dc002850b0022050c1ba87891da206544b2892b183211bc458809b0da624bc11d8031020200cc538409b8f1225b448d896317e625940ca89c1163604142c185cb018e3dd42c6874702c900c611d809a8023050c017874300222f5c03b8005031200c40178743002206245eb8143032a01dc3c48965183222c42378963112a2fcc76889c114e62b5c59581010aa22bf406891b7027a2aa488e81dd133206aa0cac6d90b1233c2018c78912ca3064458846f12c622545f9896b12a624ac76886090a161b4c653809b125e16240828101110a00c42a88033052629b43a780d1236e163409e8d5114c900ce46a878912ca24ac497896317e625ac6138903037a1d641318d450efa1dfc1ca8033035500c63c48965183211bc495892f020223544b18bf312d6309c4818a771e9606f43ac83cd04c61df43bf839508ae43140188514828700540178743082904f63958ecf0279026e34d809a827f0b344824011884a1824017874300ee0014285837500aa004404d8c1f1581026e3c48965183222c4237896b12a624ac76886d3194e24bc2c48163020a04bc44388e11186012c6bc84550eae06f43254011802a2cc401783750f122594495807714fa2d0c7e8896317e6240c4528c4f0e860154002850b0022141c760852d0efa1dfc31b86350796145405f81430a5215f47218237066604fc456847510a20482008c01513aa109430486d50dae065404d877f0f020a74008864f15660ed42778eaf0ad107ae0558381159906fe3bf81be835f150407640e1802a2912017c00501c201dc0178b2d03d616dc0d741eb802a29cc5988491219e03d424281af87022b02017c0e1005e045459f402f805e0014070807703d6081c06e81af1f2203d20d7c50b0f1233c44b2892b183224bc1d987b31f2206bc197843b049604bc0de8559118635e2103c01501c23b1a0ffc0151d8d07ae0178006835f42644ca8a70805f00140708077092206bc3fe802f03b3150474241af81c20e0487e402f800a1244304850b219e03d43c4896512563064627802f035e0ecc06e87b10f6612c44ca849e835f005424890cf1489067e235839c81c301dc00280e11666067c00a8b2d166206bc34380f503d6076458d41eb802a2cc43fe90cf019215f4721805f0f620a644ba8d7f17e61c2c6e8896102ea2f5457e41af802a29cc5968b310f1212146788965158215f42c18c1916361ecc867832115ae154457e80d10ffa06641c6851e833f00545968b31000a) (q (ReplayFast.packedGroup 6 0x261c125903f0c32171c6aa424b8d2e092c30c8a64848f00dc56186bd04f6091c1588788858f003c0bf82c70ffa36fc27285611d090b260a680ab12ca45043c442c7858e003c0bf80370ffa0b2454290910a46148428487f118fe0fbc09682cf15250b26163800f02fe00dc164813d05b2155c75042d98ffa148c29085090fe231fc1f7812d059e0a82164c17f058e003c01b82c9090e02ac4b287890d0e09ec76b42c98ffa00dc29085090fe20fbc00c812d05910b3e37287250d9e3ce486d42c98ffa08f40cc8fed096e18c489d821f0ec21a1c36782470f110b1e867817e85631a5c53342a389da1ff46f28627032e467c38182970bf1003e01b800f02fe0a8c1588251001e00dc357817f035e0b24363824885630ac40bf800f006e0b1c4f282c9816a124411e85231d9212dc06b9068858f3ecc15ec1151fc90ac60bf800f006e1abc0d742a389da1ff481f90cf0ace14ec3058dd10c7909b635785350dca179c13642918f12152c34b8a6c801f0e04007817f006e0a4457b80a90aae2b8c1498b4485231984007829113ca0a4400782a302fd0aae15d8ea0854700dc15182a105271ff435e84ed0dca09ec2fc81910ace0a6414942a3806e0a8c86880ab17150a8e3fe84ed130e40fc86785c70a76182c3e487030e161d22149c60b0c590a4601b817f05220454007846685231ff42a08dfb052214ec38142918ffa15046fd85f90532182a007c661006e05fc00785b501c205fc00780370b6a0e0469885b502aa0a3608a824682ab1e240aa84650aa244fa13dc6e5028505fe0bf825484d316243d8417f84d205fc0748f911b4105fe2db803702fe09a213ac53512e23b320bfcfb3143202d4357800708a2222c79a90d706ce3e6c1c0853f0af605fc0c6831f021625c406b8b8c84d316dc2f082691f8e16dc134874304f60a3458e8a8d14e21a5c3c4896b12c6309c49d8bf3112a2c7453886971a5e03a42ab83b9154e3bc41a38d510372010413a428d84d216dc2aa827b8e862a1c5768ab914d61a5c3c4896b12c6309c5f9889515d22f4453586971d4203a42ac8cbb154211041a38d51037209d60d5838b19d909ce75080ab157109a62db803704d21e9c137c927091109a656286e51a3a1142132c2631a5d086e0f2821a84c7156409e426184962a7a123c4f312c900de001859704c200dc1238003031600143fe830900661a9412842618006143401b425b8ec618a207ec6d121e5018672181990d623cd4035806101fa12f212cc36503321ac41808578837b25846b8858c806f000c0438003015200dc00181c903160ce40b3832709aa334a01bc0030392062c0b38303022a0c2419c81bd0156025c01b886f130e162c3e687cb186e00bc2ed8265039d091e0018597048d095e147834484ab16dc2f0424b8156225c338866917c1091e00180870f4e000c2db82f2802b005430d4245802a1a02058c015016108ee00a8590846b00542cf4231802a11a2116c015070d08a600a84e2842b00545ad420d802a475a105c0151799081e00a870483e700541cd41e9802a33020f3c01516b1076600a90e283ab00547f841bf802a13a20dbc0150691067e00a90be833700548424181802a27520b4c015058d059e00a8258827b005457040c3802a0d3201ac0150e0100be36f827a8007000c59580111e4e00540018b31151e1e244b280ab0635003e24887fd03b1000e00a8011006a000c5ee800f16762c742c1879f08d6129a007c01500061e7c3458bdd006a1e244b2819f1685000e00a80350022000c09c8fbb19821e244b28c19001e2cec59b80ab04760e04878400f802a00d40018387002204e43c4896317e625ac49d83ff0c66270c4a9896519823eec0079039169234543e5914b0ba206ac0c98883119a00bc187843f053a1f7448283910a6500be00a80350022000c6609025001f00541c381390f12258c5f9896b127625944958c87112a30647dd80ab076636c487886bf1aa20dcc1cd4003805e000c09e800f018505966d681e707a5030e3458789018625920afc6dd028f164c678400f8d161e244b286331256306404d8011190e258c5f9896b1276240c01a80050a1624844e18c5b028e36c435f812f00ba05ac2e88dab108a219c46588db0f9a05a4003852b02be05940b3800f03d2358c1dd86ba82cf14142c184570ad905963c08fb90a29057e01a868b0f1200444b2892b190e18cc60c809b0156258c5f9896b1276051c6d886bf0ba236ac003890502ca1f341a7838102bd05962c1816682bf39ac51e41478d161e244b280ab0c4104fe2ca85cb0a0a15b430984570ab2136a09ec035151a000c34580110f1225944958c87183200bc09e8a290b2a08a4541413d951a2a6c34586330f1225944958c190136258c5f9896b12761afc5c18812800700bc0088b3d000625948ab4003800a142c0088035152230641d989c5163a42646d8813d189e04bc00180ab07022b0a001c003059904f6008803515222c7479389c50e861e244b28963183202ac84c8db107662b0c082894507022fcc2e5858304de0b9a014c5590051047629b8d62806b04fc0028011006a476c88c868b0c12142c09e87a310fa1a2c49580ab190e2b1c345811c827f00d4002801123b604f43cf846b0fca4464345813f126e051c2f6853d07f631a438586170462471c74f84e51a6a) (ReplayFast.packedGroup 6 0x10fc60c8953184e24ec5f98e3103be0ff44588e050cea10bc01282ff0265015e1b98005045a3f348808bf70a9e0d3c735907880671564697400f8dfe001a002c00f002e015c07687fd05d601840cc80051f8200cc3588a19022610a406b8dd1003201ac27282990e9218c402f8f5a81db03b42cb810a81df0dcc541405780ae1e7c0438057001e3b148ed405780ae049c124800f05d6005c085812b01de286436487fd03323f0435884290226006406b84e522f61c0c08440ef801e005c175810b0256049c04386bd219e16d40cc827b052603bc00a810d1876422a095c10b0332049c007801705d600140958a1902c2021c21481130286035c624412b807e021a093c12700ae2a24085812b0b6616d4218412b824e0014007810b00ae2a2400b8551150a2a4c01fc7fd007d049e762800e82170954076c057000d03561958da8819330645148b830d7d015e007801705d63c9201bc6871c29003e007859700ae003c01b80c8819706643f384ed219e40fc63c805f0be241148e38d4881931e7c7f24037819200dc2da8057001e1e7c80140c9800e015e007879f010e003c04c800f0f3e425402b800f013317b46dd816f07b1015e01b800f0f3e09ba007c099001e015c01b82750d9502361398a8680c31ff40cc83011f820184046809480c31abc6e880190cfe45bc27281f1082e1dc486c870301960432007c03702fe003c02b809900c1030e38180c881670dfc4b08b8115750186030826d0475026601b805702fe02cc06185ef01161abc7c8818f01e20f8c2a18099143206a40858d43198e056412d862a818700dc357888b1ba2006440b8c9b1f12480489080370d5e030c37a83f11cf1030e01b86af0eea0f0c68c40b38d5e222c059808b0a3d02ce357888b003244846e8823d02ae03b2038c57f0f9101862da80610165015e02b8071051d02063688cf080e305fc01b808100e22c242ba85b52019020602b817f010201c406189e500c328640c887fd04b21ac42e480608187020403889e5010201c402b817f006e02ce3fe825903321ac450c8f3500c20e3437b82990b560062038c057001e05fc059836900e217bc0c887fd01e23f24315818709d6053c11840718bde06443fe80710c56428c70c40b380ae031402b817f006e1ff40cc83d9052e0e34850832118021eec34383be810305fc02b80370b6a02cc04081a6816705fc01b85b500ae003c0598097195a05fc04b80370ffa030c148896518323a5c36881270f4e47a2061c5b50ffa2b945778a6b0baa1b9434b81270e163452059c5b5010232b404086bd04f616d421287fd15de0a444b2896318322fcc74b86d10df219ca040c6bd0ffa0a8c01e80811e6a0e5c88240818ffa40fc0cc838d233d015e02b82f302ce072405588f3112e0a7c0d180a901aa003c0bf81910102094405982490baa13fc200853901be04b2059c1670156225c14f81a3042e02a2040c1910ffa0bcc0b381c90156225c14f81a3006e16d4867903f002a060c0c283091cae0bb4180810d07520564061405781aa02340bf80370ffa015c59e8a9b01022b8c2ab8af70aa22c242f780f10e5608f42a18ab5083e31fc6f7852514fd02062da80972069015e06a817f00ae2a0c0408a870a962a2448a809783221ff42768bca81032a4401b85b5150a1a542a887891512258c395889515020244531405781aa05fc00780370102025c02b8ea104fa025c02b81910ffa13b45e581a680af0b24193829f03221ff427690df179618bc2be85c70306015c05980bf02fa0c04086409783221ff428585b5012e17fc09e85511c4e17bc3158e43053204ac19081750a7d04ae09e85511c4e28640c08e8c812f16d405589650f121a1c0aa81910ffa17bc315857d012e06c40ce408183221ff40958487157213b45e580808257216456181910ffa00dc2da824b05d21e242f789650c5630642be8e4302561ed206ac1b305e600dc0bf81c9041209440b380ab112e0a7c0d180a901aa07ec2a48249042f0c2450c8e5709660bb206ac03702fe003c0e4820904a2059c05588f3112e0a7c0d180a901aa09242ea84ff080214e406f8199025b0c2450c81110602395c17640d582fe1ff401b800f041204b404385b10e06390c3fe87250e92139430a80190446035429e412d8a46148428487f107de107c09682cf010d082635e827b010d06ce0bf8247041209846b54181853e060425986470122225c62788a51cde2dd415b8d770366047c10b8eea84c304f42a88e270bfe04f434a878912c6225442c8a191d1a024425986468413091c163857d02fe082454d8a9115062a1434a8cf10f121b444b18a93112a1ff439285570aa22a1c5448a631c8602443a48a810c2a39ca104c247058e15f41048b3d159a2b8c19386951839082612382c70afa05fc01b820905d20c9c04b89e5183a06c42d886871719082612382c7041205fa125cac30d2a2ada104c57d006e092c14f8327012e015c60e81b1017e1a1c0ce814d04121a54130424b8afa2b0c55b84870d2a390c60e812b85320c843fe81991eb60eac5338301069e28f40954247848e05fc01b85b50d7a09ec7f24247806e0b1c2be82471ad62a6c566809703620b645a2424782fe00dc12386bd04f60a82123c17f058e15f412380370d7a09ec5494247848e0c9c1258c1c85b31af4641424b8156)))) (q (q (ReplayFast.packedGroup 6 0x258c0148bf3112a2662052c00b013e000c2958005061616e43c480a51536298c54084d101cd0296002800b00060c2c2dc878912ca07ac002800b000601540cc830b014a0e0424340a58a821244290846d0c51015e04f8005152a2abc5a580571dc5007e0cc8fb301a23fb419b8a1906ce147c032822101160c7c00f80210176349204fc00311ea002a031c38f1025002e0018063002e002c6978263002234bc7d98ea4803b3e2400e870b1fad018e0058d2f00c6098a03dcd930f62161c574400b80f6002c8ed80050b7210ec24287a308a101ee0018063002e00446d7800680c7000c74480068017001c2db800b002e3b14837400b80162a3400180111b5e086200ec4130d6632dc1e385448017000c00885b7000a08b400587891b5e16e2005c003002200144b289631832313c5f9889500f600ac6d785b9001622c400e8f0f1aa231d40318abf00520e0203dc00319763a242284063916236c45b181cf16e6041202bc29d01563d32014ced1032a113200ecaa70c3a2a7a005c00522ea2c82001c00b00060312005c0050006382c0cd40038006002c7628a908027045459a400b80162a4c3d3801d0016476c00281e900522a6c78589a10d1e2a0c02b8a8914c6434403180130baa13fc4c489870aa2332460c8903150a38140ed897f00f30a9c2b5811f03a1018e8ed8005013e07a202bc01d0006005c016c4b301e6286461790931cd5002e7628003800615dc02b40038006015c00587a31679002e076807b00062bfc01485d500163df468a400b800a409c3d38056800701ec02b830f000618fc014801d0c121a3c5b7896512d6258c60c8c4f120624ec5f98895116203b40ca846f00c603bc0158101025e035c46a80a509fe381413c8665120a01e4005829512ba0dfa005c00b005604bc13c816b108e058c4318105116a29940e1854b01c600b463e40a58c120c3c03180fe805b02943088362805700ac0168c7d1349035e01480570f46035a07fd117161103be30480030c7e0c3c0318b6f12ca3064237868f032a22c44b1886d12d624ec4a9890305961e8c58489d9020a040409788b510ee235453f80d71c0a076c0fc821d00f20d8407785d3039e0a2c0ef827081df13fc4ec868f0aa203bc2028675073214e2077c1cf051610b203cc4ff00f2175c08d880c81af1e9c2d4406396de259460c846f0d1e0654458896317e625ac49d8c2712a6240c627870d17ee475476887c902e226d4082810102c604bc45a81cf10a223544318f0f0972078c1358063059a10840e1877f0c720ad415c84570f5e048203dc057005203bc07687a300f62aac59e8f7d053a1e240ca8ed105fe25944b18c1917e622544588f0f1aa21c2203dc01d00ae1e8c07680ef0a560c3c01486090d1e2dbc0ca896512d6258c60c8953184e24ec44a88b108de042453f919113b22ad40f08105053a0b4c45a88c902da0d8c07f807b1b2e0ff433a80d7072504265b78965183211bc458896317e6313c34781950e1a3b443e485db02120a741a38bdb089904265b7896317e625ac49d8c2712a626945328105116a018a077ccbb00ad03b61c08056813f1244320843080af015c01491db15362a4c00284390f122684541838f0229015e014801d013e25944b589631832313c0558953184e24ec5f9889511621ef45618a670d1e03b42378195020a015c51e8a9d158a0784159879f13362b340b6847303ba073a02bc68f032a041445a8609000a0b2c02b80638d1e1c345fb8d150bb60d7c03181df02660ff4217867481db0a3404fc9b716de29d202bcacd0f3e027a020c5411ce500a60028a951aea015a012c5df06b21f3200ec01d004a191c70589431d8a3a3400285ff11fa25ac49d886b053a258c44a81e105ae037c2e2822d042a345433a85c723860752012c01d1a5e00941b88e6b0a9e389a012c005003a21ac2ff85c512863b1411682150336345465d81d4803b0014012801700521f145ee91db008226f458e8b21096a2a9c5388ef111fa06540dc829d056612144b2896b12c60bfc7378953184e24ec44a816300ba0b5c45c88cd02da03fc1b1801d0cea01ec6cb83fd080e035e21787548083009401491db0082035c53a86a9090a04d206bc007004a005c01491db17ba160c02085c5183a0c9c1978cf10db606543e2852b0f46001400b88fd12c622544b5893b12a625942e28a3d153a26a45338e6f02c601740f082b31172233416b816d01fe0d8c33a807b1b2e275c2034041805200143d180568053005c00285b7045a00a454689bd1d562c7459084b5154e29c47788d1511fa2fdc14e81b9003a05c44b5896306b60bfc49d8bf30cea0104144819507b900a600b800500523c2c21c8a91152a153c68a8ffd17ee25ac06b89628053005c01480ef0a9e03b2077caab14ea0a744db86a903ba0bfc4b181b917e636ac5b187090db2051a076c017000a171447e870d17ee25ac4b18d1501af254c49d8bf30b9e174438685590c1e018c12181c5087e0784030c8cb072500a600b8005166e2abc53c88fd0d2e0a740f082b312d6258c0dc835d06b6309c49d8bf3008207141c588230052084a012c02500bf054c0034057966e2b1c53c8697090900962db80251d8a03ba012c005045a16dc1658057151a26f47558b1d164212d41dc8a711a2a23f45fb8afb0bbe25944b589630bba) (q (ReplayFast.packedGroup 6 0xc01d814c81a3277461b80d0812b020c30480af003e14ac319868b03fa1e244b2896b12c624ac49d8bf3112a321c62d89c301ce01dc076809508fe0d540f940958c121a2c3c489651256321c4908077012a038c23540ed954242e4152831881cf02bc00f80d681c7000c2a087fd03320c1c33c862a81af000c01d848681a326641ee40af815e020c0018e330bfe1a2c3c4896317e635ac062821517de1f2c0eb834f0fa902be00180830c1214ac79380af16522ccc56089c10f1225ac4b1893b17e647340628b2d17420e3c5fb87c9069e0d6437087d4815f007c0418f27015e2b0c59e89c50f12031459b838f01760532062c00305f6041a057c00305f6020c304801f0d161e244b2892b190e02bc57b8acd017a1b4c0838b4a8173000c2b787fd05f60f9405c40bd8c661a2c3c489651256410c6788587012902e6368846b0e4a1dda057c68b0f1225944958c870106182449080af017102ee001872b03da1b3205cc00305f6041c48c40af80ee02ae06e8094813f155c10640958d161e244b2892b0c66306404d896319e21ecc78f832b09620f3c08085110481020e00f8005003e412400f8fc71e4e455c4b2892b190e258c4b5893b003e12ac8258c19172a2fcc06480770b01007e00f85ff10b235ac74680250c8e067c62f40298ffa000c872872b0052424c1b685eb0fe241c44e485ad038e4062014c0030ade0bec87287d51c9e01a474f89c90506467a00fcf270f1225944b589631256309c49d8895190e009400f8b3d156a2b345998a7f0a06020c152863303c2028c5ce816505ae33444828353095e0eec057838b038a06d40fc401f804a3c9c3c489651256321c4b1889517e6007c2958029012a0e3c015805d155601b41528b810bb227740bc40958006023637d8918805325944958f270051020e65386d30afa158a031c6fb00050176015807715523f741aa801a80ab124475e4029892214841e5811508d6352c7ea401f802e14ac012804522ae3c9c4b2896b12c625b461e892b1832240c49d8bf31236321c02a801f12322b0c54e8acd14ce2afc560874308e624840518dab17da160c2e58437028204ec01440559e4e455c4b2892b190e258c44a896b1276306402a805d167a2ad459383e114fe140c31982a502be28a40518cd1173a0414257835080bb3c9c8ab89651256321c4b1889517e625ac49d805d165229cc0488aa880bb30645ca805d163a2aac036815f14522e0c15289dd0b9e113202ecc19172a03245388091154d01560018f2722ae25944958c8712c62fcc4b5893b15862a745668a67157e2b040518dab17a210dc2ca8c1d06423fea022c5ff10b235ac7198d2f0c8e067c345878912ca258c5f988950f962e0c00d401f8f12258c5f9801f16662c6c8168aa8803f1e244b2892b190e258c44a8bf312d624ec00f83290656011459e8ab5045a2c9c31982a50e86057c0b28905025e058c16689490179011603b8b1d0b9601b2014c13f081d009600183b11d71007e3c48c1d12ca25ac4b185830b1624ec5f98b1d137a2c9c0228b1a802f0ab400140118aaa34ba005c115155900167528d2e8007000c2cb800480131b642698d7a800b001412b8003802e476c76280170f3e0a8400b87a30f3e2f740028011000600244b2820e8013306404685871e21000e00b800b00061fa400285ed16fe0022008c0030022005c8ed879f000a3ecc2dc878912ca02ac0d04017800a005c062819a802f00a45c38029003e015454485b30006005c7d98430802f10c4547800b0332043c0028a951342000c00b82eb004a2a0c6318f2f012a03ac0f88f3521b20fa422c9146804b000c00582eb002e018c2ea84ff084a1b4c28586a90b7601744a789871862009465f80831182027c4bd89751a8222f402d80a5814a162c6ef405b80b606ea052c1050b1211dc18a898f02f615a204fc005049e1ecc2c483de80bb000c00582eb002e018c21286d30a161aa43048005125630645ca824f0b161624082805d06ae2384462849d009635e41268205197e340c3ab406389220d5c02bc55d09c2438202acec5005100ae1ac8d7c8053001405c802913422a5402b8a9a8053007c0148b09201a00a400f8b09000600447d98574805302e40018011003e001405d805500c63ecc107896512c630646278bf3116211bc015817d0052027c1e24063800a16e40314055800a015405c800b0332007c00180d1041e259460c80a501d60c844ed8d8e814b001402a80a481a3002c0cc8003002200147d982e9066e03aa05dc0030022007c0028b0301763ecc2a88adc8173007c05c8a8908622a2400180111f6616ca05cc01f01722c242ba800300223ecc00f90348177001473a40b9800a0154001801f0702029683f82e9000a00447d98e3a813f25840de874504d20412031c0290171007e00f82eb002e000c00580d108f5015e5318063136d00a614e878905fe25944b18c19189e2fcc44a88b1005600a200fc0570006004400580a51b5e027c4d08a9b150a1a9c3c4838f1506007c848409f8006002c0088daf014a015c04f80bb15c61a9c3c4896501562b3400f90aa8177001400180111b5e02ec2dc878912ca258c60c8c4f17e62254458846f0056419c014cf0f1aa200a205dc00b000600440028fb301a23fb428f823704be007c2dc8055153a28f44d4878905fe) (ReplayFast.packedGroup 6 0x34540cf8d2f0baa00b471340138016004c0298ea1000a0a842ab813d012e069a029c0030df6002c74680451ad621642ff8d2f0b96014c3238091199a1cfa029c00b008a004c04a8030808b07fc005c01300162cf44ec8acd008a01b41168b4b16de1a3c4b281951832240c50a805d15ee161c27c840b010623540978085156a0a947378bc700a618ec08f807909523082042c54b005a2c2202ecb45167a2d2c347822d000643946fa805d007e06b2040c00305f6378c02e837c80db002c009808d15ee3f1c77c8af7215a025c5a240678df6001a022c00b103d006e64980028017000c036800b0036019c02280810f1200ec89e408192c603245f983550d71011603380450036002c03680130102083c072838f1ce9020600182fb1bc60df4034805d204e0be42dc87891a2a2cfc2ea89b5071d017603486ef05f20172033c115002601b4005801b008a019c7f283f5022a44f46a940678026002c02282bd00060fd42df405d800606b489540458016001a00dc00b0036001c02289e50006004c005801b000e011401d804113c9011600180130b6a05544b18bf3008a02cc3858067032e0d0406d85b11e02149c1f3805d024a09ec11d406780061ff4381806707de3d0c061806b00ba0a64113823a80cf000c3818f3f0cc60734721806b0a4e13ac042849b08c208ea022c0030ffa0bec2b78de30e060df41f785ad1e7e149c24d808508b2198c84982bf07520e9c0c880a08037000c00980450036010401d40458026002c022806713ca000c3fe8491022a02ac38180811e7e072c1f78d6d1e860a6412e821f01761394301801881771ff43a486fd0c4d020605580810e0602ec02ec00307de0f9c32c805c8177000c24886630a4e12fc04284eb08be08e2055c0030922065c1a080db02ba149c7808122810303dc001406780ce01b43c48963008a1ff444a8bf3002610942da829309da02ac119870b0df203ec3688703052e33c40cb853b21a6157c361404580161e244b18bf300ce011403681150101019e001878912c62fcc00980bb0ffa15bc033870306fa13d47c385c70aba159c3e4909300321c2c14b828304fe0a1a033c0030ffa0bec03381970a76393c2fe90928177002c08a89108083000c17d86bd0bd1002e001800b003600ec001800b0d0e1794009401ba2822b643568a74801714ac036878912c62fcc005802b008202ec00d80c9934a0e3c55740bb80da1e244b18bf30016010401680bb069e39ac1aa8f630b962a9a05dc7cb181a3aaa020c00b011a1e240368041018a01da055caed21720cea04bc6bd012e09ea03bc0030f12258c5f9802b0a560c1c01e801b20cd0106001896518321c1c00182fb00822bbc4ed832100ed010603d86d100060bec5128e6707621c8c1bc82c080171e244b1852b00da02ac30480bd0082002a055c003011a1e244b18bf312d624ec0558707000604544e9902720560d3c2e387d50a7a075c1fd86751669019600182fb00ca0d040a8906481031e244b18bf3239a22544b28c19163e28a4040401b92c622545f9896506aa006c5c040ab8006023400980ab0e0d02065c18bd1039e214c43c808101222ab2055c0ab015e1bd400180670502399c1d884fb19ba116c20c86630046260c6488434815f000c7a18fd306f902ae00186bd0bc900fe00183ed0c8200fc168409b99ce000a04ac00305f6378c1be870300d20fbc79f85190b8608ec23081370a62424c3ea408d809a004a040c963112a25944528c19221629947ae82a506aa2f8418e8f83043501b6009808100da2aec04087891c8e2aec561896317e6001c04691d505d216d4563408d87ea0ba2040c2b1158501b63c489651832007c55c806d13b60c8406b800305f601de1d882c080db007c25584870176035a02ec085210d013633d8002807f12fc2be8080803f32a400140138026007c0d380131c6617fc3458633003e389c6b588590f1225944b1890317e6001c01f80e109fe175465f8961120a08540a283148027000c00f8013009a2ca45998ac11552001c1aa8bf7165a015637d803b13c9013600b8013003e013459e89d916122b3455a86330d160a943c4896512c624ac60c8905112a026c27f811d03ca100c42e81c101ba2eca026c013009a0174073404d8006004c00f804d00761192026c003003e00fc003868b0f1225944958c8700ee0232022cfef00d9004e00f801315fa336400f8013007e3c9c0018b3316522bf42a88ad7000e175417d8de31a2a1c2c5958ba118921ff42b787491c86433a01fc00300aa007c0034013803e01140268b3d15fe19bc0098f2715fe27143c4838f0aa22cdc59a8ad9007e001a026c01f00ba2c248068003003e0174584868b0f1225944958c1902e6018c5a586d3186a01343d9405d80ba0112041c59913f90176345878912ca24ac64380771242258c5f986331832026c4b5893b019202aa022c01f12322aec00380631c8d007e02e80af003e14ac2ff88591ad638cc0228ea10c8e18cc3458609054a1e244b28963120a13e405e405d815e14ac0418609012a2ca45998ac113822aa4068896512c62fcc44a805d0179034600187890076457205ec355054a2fcc44a80d10e7d02560418609015e007c04a8b3d15ee27645668ab50c661a2c05e82a50f1211ac36989651696241427c80e2812b02bc00f809501cf))) (q (q (ReplayFast.packedGroup 6 0x2164005878912c62fcc44a80270c8e067c1528b810e161b02013c0011ad60044435801d027a1a9c3c4896317e600a4150800b004e389c65f8557008e3a82013c189015900760008d6b10b2002c0138fb30d660074323819f054a0aac20986831f1100760058027000200444358d6b1d1a1aa47d9801d034d009e000801110d635ac42c800b1c662db44b18bf3112a00a40138647033e2e045f08cbf0e16075c1298e26804f0004005802705423a840d384ef0489009e001800b00520004008886b1c662db44b18bf31ad63a247138cbf069e00d2008c0010016004401382a08053045400082a0802300040148ea104fa00040148ea10016004406982ba805300047198d6b10b201ec09e86a10f12258c02381ff17e6303465f8d2f1c4e00a44ad8646808f000c1a7819f006b1f540368c0a8003000401a80470f3e119a023c001008e00d42dc878900de01ac0398487006a16e43c489650b0e23ac27c815b12c622545f9805d071e42b2035c06f006a011c00585b90f12258c44a8bf312ca306403586090002199c08a8b45158a2ab46e58b81054a02f46b885dd15de36b424c86e302f101be01a80470b721e24035800100de045401a800108cd01be4b288eb00e6161c27c815b010a163c1c7848680d7000404140538006450c6e34001809a0002023c003001600d400086af00d6446c029802700de08ec00186af012a182c88d804680df00d46d0806b801600d400080b50d5e02540358a190071014e00186af0fce131c0378052808f02ac4f286af0a820bbc0508077086a011c38140778d5e197404a87fd0c0e159c0c88091237a01aa029c1f5011610f41708be28073089400140278d5e025429a809d088d000601a8001004e00e403b8bdd17ae014a03bc039004e00d46d0809913c9014e235919d19e100e601a808d006a00e45eb802717ba0004235872919e100e601a802701ea2f74000846b19e2160c0318b1e804f00042358027006a2f5c67887890072014c2c3807280a7009c0008039006a2f5c3c489651832258c05b8ac513ca18245a2852b017a00b45564039804e000401a8bd700a5009e0448001006a002c01380770072161c6d24039811200d400080f50f122d145628963112a2fcc00580270afa1d0c33381d9007202ae00182fb0ade3e1c2b3855d1e0901de0008035158a002c044807681431ff417784c109d6123431681911a1101de01380f5143202846d08587096601dc57b40a18afa07640d785410261022601a80f50e860004235800b0cce1e244b2896318322fcc44a8ac50f660c840448039168902262f9800280cf019c001403980722ab2039c9b101650006000803513ca1e7c001803501122f5c3c48963112a2fcc4b28c1912560454055805d0186028403940c397e23b4a055c003011200d40c4800b05f6169406c907280031e7c0058089006a06240568bd70f12259460c8115003e000405540ad80060bec2d28f8518160b8c07c87312401000601a8bd70f12258c44a8bf3022a017400080ad166500064b18895000101760058667169601745634089811200d44f280030112019a05dc4610d9d022608a87430f3e007c01a80f50112020c3c4896317e6225405d80d700ee42b205dc00b0cce2bdc55c803915410226001801f05f6041c041c0351b41017601c8aae80af3a6c0014039854a033a01ac003006a0124044805d000d00d600180490006002c01a8057092e000c8a482fb0d660d5c3028411007100d60018049001601ec02b80350da210743c48cf112ca161c4958ed3010602ca01ac00300ae01ec00580bb022a012400180350d661b4417d85a5040e322c744820f12ca30643d98321042102ee02b807b00163ecc08a803481672bdc0598ab8816f320425240ad85ba2bda055cab9145a3a5a000c0c9071e00047264057800601ec005803b060e33741ab8083015602b420e846b00ae1e246788587158a26c457b80b3871e2bc2056c0030d66045c8be4057800600ec005830706ae01ec041841d08d633c42be8057190102ae047800b00f63a247678f57041e3ccc34380e5022a39d40508cf10b0e2bdc1c78ab8814328b4369838f1665020e001830706ae104466e8fb31ff63ae420e8321067e28843228082812b39b400140918c16159c094407b800601241c4800a80df000c39382fb18da128c7b481831c92417a01bc0030d6e0bec2d28eb107820f6c206804309b1002e01b8e0b0015011600181ad0bc900de005807b006e011404489e5033201ba044c0030292012201fcebd000500de03d808d011200dc03d8089000600fc03480ac811301ec044808d816e000a044c00b008a01ec04480490005022600181390fd20bec1b8879f0b420e9c19080838f12306c82e407b80f6007c0df407b810636840018307204201ea041c0030016017c024407b8016455c4b28c1900f6007c6d0407b80062f740248cf718da01b46a6807a80db000c06c8ca120e50116005879f008a0a8202ec08900050106001804100910116005879f00ba000c022800b00da01240268da080db000c0a980410b7d014e235800318d63af2022c0450016014c04c80cb13c9017606580992005014e00180450016001c6d0815300910116001800b0f3e11ac5ee84a70b061bec58f40138996000a005c00b0bfe35ac0228013042a21ac3478bf7018e) (ReplayFast.packedGroup 6 0x16c00f81fb003600cc07881d707b2257c342917721963ce427591c88053000400f8015010e00dc12881fb0d8a000400f8015010e00dc12881fb018a192200ec001003e07ec182866b002a1adc00f81d301d1005600085970002021c3d38001010e00040158249003a07ec2fb8029002900ae000808700020054184805b003a07ec17980a9034600ac062809705da28640f0803380a21ff400281990036037c07882db07b2225c14b8c19236a0eba015c001002a00740fd83050cd600a635e8c3b0076009a00ec04d002b0004147800100a20154014805b0346062c31980a905e6015c0fd858709f20c24346803d049217542a4825100be005403a83a30d3a0dac49487170e32241c05190430232156a00ac4ed0ffa36fc00a801d19ba1c9200ec007003a1ba4024401d8ffa001c0cc8fc100ba07dc1178093013a008c00e802b003200cc081403d80020c2402d805703f613e417980290346062c31980a9005a0bb403a835503c224143c1889705d60b6c06f803d1432006a02bc0630053017c3d38028807f47643e440298002016c18280a90b9600a40fd84f900b21bfc074402980b600a401f8057092a08d202fc001010d016e000866080ab000418140518002059a001cf3f0005012e058800280930dec001404786fa000a020c29b000500ee2618002806b393c001403386f2000a017cdf50005005e00b83f280570b14001402996d2000a013c6050005009673180028043378c00140198582000a008c1cb0005001e17e8002800b0c1c001400180021e8c0018001000a189401d8d010f4e119a002c003000a000468081690e0e000c183833506ca0cf407583a7031a069418f868907020b0c01080cc800b001450c80030002340419a8da113ca06643fe801b071a03c41ec4005800600043d1803b19761894003400180060004013800500920042002c003000a052402f40058006009c000800500760046008855714d20bc454f4011a0da29aa007c0031e86448a005c0030332130c7318225053626048a240058016009c002802d034d002e00780af004e0004175800b06ae004447a89e509ba1acc20883eb088900460058027055e001a005c027002200b481a80030016003c0128019015e0044013802d13ca139c1f584250c1211c4034800105d62e2c6568fe5022a1bbc3318f3f005200bc2a58a6d136a00ac4c38c1913b60c844aa8211034a2ebc05d402b8e1a4734239802b0dc607140c9897b12fa232c4718cc912a60e4c0258202805f13c43868471136229ac57289610baa26244c38cc91832240c70281db142a0e7c03c85710afa42ba014c08f08ba024c36784c507920b7a012c011004e00b40058e748023000c007800b00020bac116816900ca0df40088006803337247be4011800639a45f280f31cce13ec1d885e5069e0c3416083eb17fe0c8433185c701f9003e0018027005200ec4f28003001600a401d8189143200040128a3909260bac01980110332471400d81130536037c078800f0006006403f912103de0afc1d2400f8312106c888867d03ae3b3c100857d001d00a60088027005a40d4008802d004e069c00b803300020bac1ab849d002200b4165800b083a009c4f28e75171610942708411005225ec4ba8d4117e622f40618e5b057a00ac0d581cf113a22fc17a802f0a962bf411f85c71fca000c1ab873119721324231845d1e860842017c4f11cb6030c5758ae50da6016c2ea80a5197d00a6019800105d60d5c008802d004e279427084251716002c73a849d011e0664304841d142a00d406a8041136200a44c4898b1a82254c01740418a960c5a017c0c314d62bac36987b10b1204bc2c288c30eae08146bc402981aa396c01586e3039e2bac0178028806b00d4314857d022a1292019c0030022009c005800103ce00cc105802d0d32027c51c40338a96079a018c565000500a65ca87b101aa1624082400b800600a4005803b006600c2014c003001600041758a390076286401280310ffa066401440318006002c383802780060004175891c804b3a341788646801f12944bd889905b62ab2005c02500160004175800f020e0e244f2402580020bac007810700cd002e0138025027a002c0138265004b000c01286fb0d32069a012c1bf000600ec0128030804f000c008802700aa000c00880270df627940018047004e004437d903500061bec86780150afa01040cc87fd1812171c00082eb09e2014403687b11b822e2c4bd8975089e2fcc45e87cd069e0c541d484cd11ce01ac6a5406d80061bec00a857d0ffa0bac0cc86d104520174245806b07520dbc392834b0d9d01ae0018321070a33e438586cf013a1f5202ec0030df600541bd405184ce3d6c05c90fa808f000c013801100aa004400082eb000615bc3fe81991f8200d431684f50c163d0c14240358aba1b0a019c6fb13c9009e00180110ffa00041758027147200ec0cc8a190053044407883d9052e0ebc1d683211e860d3c02887ba804f00b4008c011000d007600190930a5e13647ca90d88023000c00086ff0076052a005c0030aae1bec75040018002382c00088591ad60044435801d0016191c0cf81ff027a1a9c6b58d27027a1a9c3c48c0d12c622547268a1901be006c697400b804e000400e800b000616fc09e88f50065009e000801110d6007409e86a71ad6)) (q (ReplayFast.packedGroup 5 0x1e000800d000e2864128802703f600b43624007802e00243598007004a004c39883568027005c33e8f73082210340219196801b0004182800d04a2004c2a981fa8027004c004400d801a05a400680170012019402389810b8100263cf87a7001a000402a8051002a02a40c586d3083a0c24179801f03f600a41288377022a13e42c38e97004225ec4ba877f0c6a18dc11f85bb1a8223b445185d90bb63b7476f851d035601f402780a70182040443f80091e761f1c18e40298002005402a8051003e07ec054818b061204540148479049100a600a800100a2005c054801f03f6062c36981151d2e25d45f982f300520bb451a873e8053005c000801500aa01440fd818b061213bc18285cb047d009e0038030804300040288015031607ec1bb892c802f0004043879f0002021c00a800100420bb402d81a3002e094434880a90e1a0c240f080271a160922013c00d000206dc00b8251035a286402681fb0aa60c14005c005001500860008087001a000400b8251036e06b401081fb0d8a00340224021800e008401740178002021c006800100a2005401482ed00b6009c0d180a90e1a06dc01581fb0b0e0c242e28033049217544b08071007e33e44c386db0db218ec481801680670054006800100a2068c01482ed036e0c240f085c500b6009c01581fb0b0e1094054870d0a5600cc74b807105ee25ec2ec85db06b6332403081c48067014400a8001001a009c29581a3036e1714184805b005607ec2c384f90052109405487a70002005402880550db21b6c17681e10e1a0bcc03a8e9d193e303c4c48987065618e46648903020a19d446482a880570fb402940298002021c006800100a2005402d8027034602a438681b7010207ec18485c50b0e00b412485d512c201c467c8989130e1b6c36c8cc91206076c00b4027801a00540288001034602a438681b7060a016c2e58583189a1f2436d86d91312261c66489030612171467c81db002e026c0fd4017802a015438684f90ab604ec00b8311073e0c4c31c8a58803b00ec32e83eb004d0056006800105c900360008087003a003400a87a704d9003600080870002007c00a80050056003412481fb0a92094427681991bca36e426b903f0d6e1ff4014871f0f4e387c13b80348057003400f80e8801b0004028800d003e07ec02d858709f20054002802b0ffa034c0cc8377006602fc28e88ed12f61edc1908f5b07520a5c50c817707b100ce0cc801501a600147e5402b8002007c0fd857300290036000801f002a021c38f86d1003a1ff4006825103f61b140008087002a007438f86d10f4e0bcc3fe800d14321e7c054802905da) (ReplayFast.packedGroup 3 0xbe1e9c3cf800101520bcc00382ed06aa003408a801303f6005412886c500020bcc054800705da0454006801306aa005450c8009007226040008017000e003408a82f301520bb40098355002a002c50c80090332001400d803901e23b3c007801d0046004400180191922423c247873d0d9e08ac8cf401d802e01a40788ecf008245dc2308530801728640058008802b0004028801703f60024359801504920b54368801c802b005c373800880270134004400d800200241828115001a09442a9854d03f6012c124400d8002005c0048fb30bc5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h84 h96 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z955,Z3962,Z955,Z955⟩,Z1754,Z2431⟩,⟨⟨(R u71 Z302 71),Z3540,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨(R u76 Z555 76),Z3732,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u96 (R u76 Z1407 76) 96),(R Z4127 u53 53),(R u96 (R u76 Z1407 76) 96),(R u96 (R u76 Z1407 76) 96)⟩,(R u57 Z2078 57),Z2800⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1586,Z2331,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z3978,Z1032,Z1032⟩,Z1797,Z2475⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3585,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1225 57),Z4066,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨(R Z601 u5 5),Z3769,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1481,Z4143,Z1481,Z1481⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2834⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1629 96),Z2357,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1837,Z2542⟩,⟨⟨Z428,Z3633,Z428,Z428⟩,⟨(R (R Z1317 u89 89) u122 122),Z4083,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2690⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1519 96),(R Z4159 u53 53),(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2858⟩,⟨⟨Z866,Z3925,Z866,Z866⟩,(R u1 Z1659 1),Z2379,Z3200⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1116 7),Z4014,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z486,Z3690,Z486,Z486⟩,⟨(R (R Z1370 u89 89) u123 123),Z4111,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2042,(R Z2776 u53 53)⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1557 u32 32),Z2276,Z2891⟩,⟨⟨Z907,Z3942,Z907,Z907⟩,Z1722,Z2404,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,Z3966,Z966,Z966⟩,Z1769,Z2435⟩,⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1163,Z4053,Z1163,Z1163⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨(R u76 Z565 76),Z3739,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R u96 Z1414 96),Z4131,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2086,Z2805⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,(R u96 Z1617 96),Z2337,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,(R u44 Z1801 44),(R Z2483 u108 108)⟩,⟨⟨(R u1 Z376 1),Z3595,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1234 57),Z4070,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2665⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,⟨Z1490,Z4147,Z1490,Z1490⟩,(R (R Z2169 u108 108) u122 122),Z2838⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1636 96),Z2361,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z141,Z3422,Z141,Z141⟩,⟨(R u6 Z1077 6),Z4002,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u108 108),Z2560⟩,⟨⟨(R Z447 u12 12),Z3644,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R Z1321 u122 122),Z4087,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,(R Z2698 u84 84)⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1525,Z4163,Z1525,Z1525⟩,(R u44 Z2225 44),Z2863⟩,⟨⟨Z878,(R Z3929 u53 53),Z878,Z878⟩,(R (R Z1687 u105 105) u113 113),Z2383,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3505,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1126 7),(R Z4036 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R Z498 u12 12),Z3707,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4115,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2049,Z2782⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1563 96),(R Z2297 u61 61),Z2901⟩,⟨⟨Z919,Z3948,Z919,Z919⟩,Z1730,Z2412,(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z975,(R Z3970 u53 53),Z975,Z975⟩,Z1778,(R u44 Z2446 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1187 u32 32),Z4057,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1946 70),Z2653⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3749,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1431,(R Z4135 u53 53),Z1431,Z1431⟩,Z2122,Z2813⟩,⟨⟨(R u96 Z775 96),Z3895,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1621 96),Z2342,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1053 u69 69),Z3988,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u44 Z1810 44),(R Z2487 u108 108)⟩,⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1274,Z4074,Z1274,Z1274⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨(R Z627 u69 69),Z3782,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1502 u32 32),Z4151,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u44 Z2179 44),Z2844⟩,⟨⟨Z845,Z3917,Z845,Z845⟩,Z1640,Z2368,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),(R Z4006 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1854,(R Z2566 u58 58)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨Z1339,Z4103,Z1339,Z1339⟩,Z2019,Z2753⟩,⟨⟨(R u70 Z670 70),Z3828,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1545,Z4167,Z1545,Z1545⟩,(R u44 Z2231 44),Z2882⟩,⟨⟨(R Z894 u84 84),Z3933,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1705,Z2392,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1132,(R Z4040 u84 84),Z1132,Z1132⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u76 Z507 76),Z3716,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1384,Z4119,Z1384,Z1384⟩,Z2060,Z2786⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1567 96),(R Z2302 u61 61),Z2906⟩,⟨⟨Z939,Z3952,Z939,Z939⟩,Z1741,Z2416,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,Z3974,Z1009,Z1009⟩,Z1786,Z2465⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3575,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u96 Z1204 96),Z4061,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1951 70),Z2657⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,⟨(R Z1451 u61 61),Z4139,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2130 44),Z2824⟩,⟨⟨(R u96 (R u76 Z784 76) 96),Z3901,(R u96 (R u76 Z784 76) 96),(R u96 (R u76 Z784 76) 96)⟩,(R u96 Z1625 96),Z2348,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3611,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),Z2681⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 Z1510 96),Z4155,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2196 u59 59),Z2853⟩,⟨⟨Z856,Z3921,Z856,Z856⟩,(R u1 Z1653 1),Z2374,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1102 70),Z4010,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2583⟩,⟨⟨(R u76 Z463 76),Z3665,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R Z1347 u59 59),Z4107,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2033,Z2767⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1550,(R u44 Z2240 44),Z2887⟩,⟨⟨Z900,Z3937,Z900,Z900⟩,Z1716,Z2396,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1146 71),(R Z4044 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2627⟩,⟨⟨Z516,Z3722,Z516,Z516⟩,⟨(R (R Z1400 u12 12) u32 32),Z4123,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u57 Z2070 57),Z2793⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1572,(R u125 Z2318 125),Z2910⟩,⟨⟨(R Z948 u84 84),Z3958,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1745,Z2421,(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z3963,Z956,Z956⟩,Z1760,Z2432⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u76 Z556 76),Z3733,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u96 Z1408 96),Z4128,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2080 57),Z2801⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1614 96),Z2332,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R Z3981 u84 84),Z1034,Z1034⟩,Z1798,Z2476⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1226 57),Z4067,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R Z602 u5 5),Z3771,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1486,Z4144,Z1486,Z1486⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2835⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1632 96),Z2358,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1073 6),Z3999,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1841,Z2547⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨(R (R Z1318 u89 89) u122 122),Z4084,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2002 71),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 Z1520 96),(R Z4160 u53 53),(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R (R Z2221 u108 108) u123 123),Z2859⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,(R u65 Z1670 65),Z2380,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1118 7),(R Z4032 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,⟨(R (R Z1371 u89 89) u123 123),Z4112,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2043,(R Z2777 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1558 u32 32),Z2280,Z2893⟩,⟨⟨Z911,(R Z3945 u84 84),Z911,Z911⟩,Z1724,Z2409,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z3967,Z972,Z972⟩,Z1774,(R u44 Z2436 44)⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3742,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R u76 Z1417 76),Z4132,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2117,Z2806⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3884,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,(R u96 Z1618 96),Z2339,Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1803,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1235 57),Z4071,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),Z2666⟩,⟨⟨Z612,Z3776,Z612,Z612⟩,⟨Z1491,(R Z4148 u53 53),Z1491,Z1491⟩,Z2170,Z2839⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1637 96),Z2362,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3424,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u108 108),(R Z2562 u58 58)⟩,⟨⟨(R u76 Z448 76),Z3645,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1322,Z4088,Z1322,Z1322⟩,Z2011,(R Z2699 u84 84)⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1526,Z4164,Z1526,Z1526⟩,(R u44 Z2226 44),Z2865⟩,⟨⟨Z880,(R Z3930 u53 53),Z880,Z880⟩,Z1693,Z2385,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3506,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1127 7),(R Z4037 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),Z2607⟩,⟨⟨(R u76 Z503 76),Z3708,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1375,Z4116,Z1375,Z1375⟩,Z2051,Z2783⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1564 96),(R Z2299 u61 61),Z2902⟩,⟨⟨Z924,Z3949,Z924,Z924⟩,Z1731,Z2413,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z3971,Z976,Z976⟩,Z1780,(R Z2459 u64 64)⟩,⟨⟨Z315,Z3570,Z315,Z315⟩,⟨(R Z1189 u32 32),(R Z4058 u53 53),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3752,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1434,Z4136,Z1434,Z1434⟩,Z2124,Z2814⟩,⟨⟨(R u96 (R u76 Z777 76) 96),Z3896,(R u96 (R u76 Z777 76) 96),(R u96 (R u76 Z777 76) 96)⟩,(R u96 Z1622 96),Z2343,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1054 u69 69),Z3991,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1812,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3603,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1280,Z4075,Z1280,Z1280⟩,Z1979,Z2676⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1505 u32 32),Z4152,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2181,Z2845⟩,⟨⟨Z847,Z3918,Z847,Z847⟩,(R u1 Z1644 1),Z2369,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),Z4007,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1857,(R Z2567 u58 58)⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R Z1344 u59 59),Z4104,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2023,Z2764⟩,⟨⟨(R u70 Z673 70),Z3829,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1546,(R u44 Z2234 44),(R Z2883 u64 64)⟩,⟨⟨(R Z895 u84 84),Z3934,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1707,Z2393,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3512,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1139 71),(R Z4041 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z510 76),Z3718,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1390,Z4120,Z1390,Z1390⟩,Z2061,Z2790⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1569 96),(R u125 Z2305 125),Z2907⟩,⟨⟨Z942,Z3955,Z942,Z942⟩,Z1742,Z2418,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3975,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1789,Z2469⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3579,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1212 u84 84),Z4062,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1952,Z2658⟩,⟨⟨Z593,Z3762,Z593,Z593⟩,⟨(R Z1453 u61 61),Z4140,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2132 44),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1626 96),Z2351,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),Z3995,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1994 71),Z2684⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,Z2214,Z2854⟩,⟨⟨Z858,Z3922,Z858,Z858⟩,(R u1 Z1655 1),Z2376,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1103 70),Z4011,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2586⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,⟨(R Z1348 u59 59),(R Z4108 u53 53),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2034,Z2768⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1552,(R u44 (R Z2245 u12 12) 44),Z2888⟩,⟨⟨Z902,Z3938,Z902,Z902⟩,Z1718,Z2398,Z3291⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1148 71),(R Z4045 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2630⟩,⟨⟨Z519,Z3725,Z519,Z519⟩,⟨(R u96 Z1402 96),Z4124,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2072 57),Z2794⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,(R Z2324 u105 105),Z2911⟩,⟨⟨(R Z949 u84 84),Z3959,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1746,Z2425,(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,Z3964,Z962,Z962⟩,Z1763,Z2433⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z558 76),Z3735,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R u76 Z1411 76),Z4129,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u57 Z2081 57),Z2803⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1615 96),Z2333,Z3052⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3357,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,(R Z3982 u84 84),Z1035,Z1035⟩,Z1799,Z2477⟩,⟨⟨(R u1 Z370 1),Z3591,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1229 57),Z4068,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1968 7),Z2663⟩,⟨⟨Z607,Z3773,Z607,Z607⟩,⟨Z1487,Z4145,Z1487,Z1487⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2836⟩,⟨⟨(R u1 Z808 1),Z3909,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1634 96),Z2359,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1846 u108 108),Z2548⟩,⟨⟨Z440,Z3641,Z440,Z440⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4085 u53 53),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2003 71),(R Z2696 u84 84)⟩,⟨⟨(R u6 Z651 6),Z3820,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1522 96),(R Z4161 u53 53),(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R Z2222 u105 105) u123 123),Z2860⟩,⟨⟨Z870,Z3927,Z870,Z870⟩,(R u65 Z1673 65),Z2381,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),(R Z4033 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨(R Z495 u12 12),Z3701,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4113,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2045,Z2780⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1561 96),Z2283,Z2895⟩,⟨⟨Z913,(R Z3946 u84 84),Z913,Z913⟩,Z1725,Z2410,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z3968,Z973,Z973⟩,Z1775,Z2437⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1176,Z4055,Z1176,Z1176⟩,(R u70 Z1941 70),Z2651⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3743,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R u96 (R u76 Z1420 76) 96),Z4133,(R u96 (R u76 Z1420 76) 96),(R u96 (R u76 Z1420 76) 96)⟩,(R u44 Z2119 44),Z2811⟩,⟨⟨(R u96 (R u76 Z771 76) 96),Z3885,(R u96 (R u76 Z771 76) 96),(R u96 (R u76 Z771 76) 96)⟩,(R u96 Z1619 96),Z2340,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1048,Z3986,Z1048,Z1048⟩,(R u44 Z1804 44),Z2485⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1269,(R Z4072 u53 53),Z1269,Z1269⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨Z613,Z3778,Z613,Z613⟩,⟨Z1499,Z4149,Z1499,Z1499⟩,(R u44 Z2175 44),Z2840⟩,⟨⟨(R u65 Z830 65),Z3915,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1638 96),Z2366,Z3158⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3425,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u108 108),(R Z2563 u58 58)⟩,⟨⟨(R u76 Z450 76),Z3651,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1328,Z4089,Z1328,Z1328⟩,Z2013,(R u125 Z2728 125)⟩,⟨⟨(R u70 Z667 70),Z3826,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1532,Z4165,Z1532,Z1532⟩,(R u44 Z2228 44),(R Z2880 u64 64)⟩,⟨⟨Z889,Z3931,Z889,Z889⟩,Z1696,Z2388,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1129 7),(R Z4038 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),Z2613⟩,⟨⟨(R u76 Z504 76),Z3710,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1377,Z4117,Z1377,Z1377⟩,Z2054,Z2784⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1565 96),(R Z2300 u61 61),Z2903⟩,⟨⟨Z935,Z3950,Z935,Z935⟩,Z1733,Z2414,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z3972,Z977,Z977⟩,Z1783,Z2463⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3572,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u96 Z1191 96),Z4059,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1949 70),Z2655⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,⟨Z1440,Z4137,Z1440,Z1440⟩,Z2126,Z2815⟩,⟨⟨(R u76 Z778 76),Z3897,(R u76 Z778 76),(R u76 Z778 76)⟩,(R u96 Z1623 96),Z2345,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1056 u69 69),Z3992,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u44 Z1819 44),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3608,Z391,Z391⟩,⟨(R Z1291 u58 58),Z4076,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,⟨(R u96 Z1508 96),(R Z4153 u53 53),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2183,Z2849⟩,⟨⟨Z849,Z3919,Z849,Z849⟩,(R u1 Z1647 1),Z2371,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3445,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1099 70),Z4008,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1863,Z2579⟩,⟨⟨(R u76 Z459 76),Z3661,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1345 u59 59),Z4105,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2025,Z2765⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1547,(R u44 Z2235 44),(R Z2884 u64 64)⟩,⟨⟨(R Z897 u84 84),Z3935,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1710,Z2394,Z3247⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3515,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1142 71),(R Z4042 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨(R (R Z1396 u12 12) u32 32),Z4121,(R (R Z1396 u12 12) u32 32),(R (R Z1396 u12 12) u32 32)⟩,Z2063,Z2791⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1570 96),(R u125 Z2312 125),Z2908⟩,⟨⟨(R Z945 u84 84),Z3956,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1743,Z2419,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3976,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1794,Z2470⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3581,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1220 57),Z4063,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1958,Z2659⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨(R Z1454 u61 61),Z4141,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2142 u58 58),(R Z2830 u53 53)⟩,⟨⟨(R u1 Z798 1),(R Z3905 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1627 96),Z2355,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1832,(R Z2511 u53 53)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3620,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1997 71),Z2685⟩,⟨⟨(R u6 Z642 6),Z3791,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2856⟩,⟨⟨Z860,Z3923,Z860,Z860⟩,(R u1 Z1656 1),Z2377,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1105,Z4012,Z1105,Z1105⟩,Z1881,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z472,Z3684,Z472,Z472⟩,⟨Z1356,Z4109,Z1356,Z1356⟩,Z2039,Z2770⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,Z1553,(R u44 (R Z2247 u12 12) 44),Z2889⟩,⟨⟨Z903,Z3939,Z903,Z903⟩,Z1720,Z2399,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),(R Z4046 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z526,Z3727,Z526,Z526⟩,⟨(R u76 Z1404 76),Z4125,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u57 Z2074 57),Z2796⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,Z2329,(R u57 Z2926 57)⟩,⟨⟨Z952,Z3960,Z952,Z952⟩,Z1751,Z2427,(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z963,Z3965,Z963,Z963⟩,Z1768,Z2434⟩,⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨(R u76 Z564 76),Z3737,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R u96 (R u76 Z1413 76) 96),Z4130,(R u96 (R u76 Z1413 76) 96),(R u96 (R u76 Z1413 76) 96)⟩,(R u57 Z2083 57),Z2804⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,(R u96 Z1616 96),Z2335,(R u44 Z3072 44)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z1037,Z3983,Z1037,Z1037⟩,Z1800,(R Z2482 u108 108)⟩,⟨⟨(R u1 Z373 1),Z3593,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1231 57),Z4069,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨Z609,Z3774,Z609,Z609⟩,⟨Z1488,Z4146,Z1488,Z1488⟩,(R (R Z2168 u105 105) u122 122),Z2837⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1635 96),Z2360,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1076 6),Z4001,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1847 u108 108),Z2554⟩,⟨⟨(R Z443 u12 12),Z3642,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4086,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2004 71),(R Z2697 u84 84)⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1523 96),Z4162,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R u44 Z2224 44),Z2862⟩,⟨⟨Z876,Z3928,Z876,Z876⟩,(R u65 Z1679 65),Z2382,Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1124 7),(R Z4034 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,Z2594⟩,⟨⟨(R Z496 u12 12),Z3703,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R Z1373 u123 123),Z4114,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2048,Z2781⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1562 96),Z2285,Z2896⟩,⟨⟨Z916,Z3947,Z916,Z916⟩,Z1727,Z2411,(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R Z3969 u53 53),Z974,Z974⟩,Z1777,(R u44 Z2440 44)⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1184 u32 32),Z4056,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1944 70),Z2652⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3746,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u44 Z2121 44),Z2812⟩,⟨⟨(R u76 Z772 76),Z3886,(R u76 Z772 76),(R u76 Z772 76)⟩,(R u96 Z1620 96),Z2341,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1051 u69 69),Z3987,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,(R Z2486 u108 108)⟩,⟨⟨(R u1 Z383 1),Z3599,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1270,Z4073,Z1270,Z1270⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,⟨Z1500,Z4150,Z1500,Z1500⟩,(R u44 Z2177 44),Z2841⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3916,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1639 96),Z2367,Z3178⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1091 70),(R Z4005 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R Z2565 u58 58)⟩,⟨⟨(R u76 Z451 76),Z3653,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1333,Z4102,Z1333,Z1333⟩,Z2017,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3827,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1534,Z4166,Z1534,Z1534⟩,(R u44 Z2229 44),(R Z2881 u64 64)⟩,⟨⟨(R Z892 u84 84),Z3932,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1701,Z2390,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),(R Z4039 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1903 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u76 Z506 76),Z3713,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1379,(R Z4118 u53 53),Z1379,Z1379⟩,Z2059,Z2785⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1566 96),(R Z2301 u61 61),Z2904⟩,⟨⟨Z937,Z3951,Z937,Z937⟩,Z1736,Z2415,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z3973,Z1004,Z1004⟩,Z1784,Z2464⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3574,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u96 Z1198 96),Z4060,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1950 70),Z2656⟩,⟨⟨Z584,Z3757,Z584,Z584⟩,⟨(R Z1450 u61 61),Z4138,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2128 44),Z2823⟩,⟨⟨(R u96 Z781 96),Z3900,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1624 96),Z2346,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1822,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3610,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1292 u58 58),Z4078,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),Z2679⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u96 Z1509 96),Z4154,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2185,Z2850⟩,⟨⟨Z854,Z3920,Z854,Z854⟩,(R u1 Z1650 1),Z2372,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1100 70),Z4009,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1875 u5 5) u53 53),Z2580⟩,⟨⟨(R u76 Z460 76),Z3663,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R Z1346 u59 59),Z4106,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2028,Z2766⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1549,(R u44 Z2237 44),(R Z2885 u64 64)⟩,⟨⟨Z898,Z3936,Z898,Z898⟩,Z1715,Z2395,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1144 71),(R (R Z4043 u53 53) u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),Z2626⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,⟨(R (R Z1398 u12 12) u32 32),Z4122,(R (R Z1398 u12 12) u32 32),(R (R Z1398 u12 12) u32 32)⟩,(R u57 Z2067 57),Z2792⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,(R u125 Z2316 125),Z2909⟩,⟨⟨(R Z947 u84 84),Z3957,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1744,Z2420,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,Z3977,Z1031,Z1031⟩,Z1795,Z2471⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3582,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1223 57),Z4065,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨Z599,Z3767,Z599,Z599⟩,⟨(R Z1475 u89 89),(R Z4142 u53 53),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2161,Z2833⟩,⟨⟨(R u1 Z802 1),(R Z3906 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1628 96),Z2356,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1835,Z2541⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨Z1312,Z4082,Z1312,Z1312⟩,(R u71 Z1999 71),Z2687⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 Z1518 96),(R Z4158 u53 53),(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2857⟩,⟨⟨Z863,Z3924,Z863,Z863⟩,(R u1 Z1658 1),Z2378,Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1110,Z4013,Z1110,Z1110⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z474,Z3689,Z474,Z474⟩,⟨Z1365,Z4110,Z1365,Z1365⟩,Z2040,Z2771⟩,⟨⟨Z686,Z3841,Z686,Z686⟩,(R Z1555 u32 32),(R u44 (R Z2249 u12 12) 44),Z2890⟩,⟨⟨Z905,Z3940,Z905,Z905⟩,Z1721,Z2401,Z3295⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),(R Z4047 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z554 76),Z3729,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1405,Z4126,Z1405,Z1405⟩,(R u57 Z2076 57),Z2797⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1579,Z2330,(R u57 Z2927 57)⟩,⟨⟨Z954,Z3961,Z954,Z954⟩,Z1752,Z2429,Z3311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
