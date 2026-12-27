import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2472232 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 486447590205374506) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 12482723845) (lf 123705863954585) (lf 123705863954585)) (lf 279255615845777434) (lf 396363501956268052)) (node (node (lf 1695889) (lf 132507192058031) (lf 1695889) (lf 1695889)) (node (lf 31339370061861) (lf 12482723857) (lf 31339370061861) (lf 31339370061861)) (lf 105015844192430) (lf 15101272217)) (node (node (lf 47830836387863) (lf 141304224653501) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (lf 14027382921) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 5436465223) (lf 6913024067))) (node (node (node (lf 873787397950718084) (lf 1071985919098699946) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 16107044869) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 48934106488855)) (node (node (lf 1712273) (lf 141303419363565) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 16107044881) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (lf 43435877294147) (lf 6376087631)) (node (node (lf 2214830101) (lf 3227955) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 16040714439) (lf 7315726373))) (node (node (node (lf 1237127) (lf 110016824881924623630434348) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 12214255623) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 972895731106496662)) (node (node (lf 14161207443) (lf 811091) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 128653061865496) (lf 3288703019) (lf 3288703019)) (lf 46734412128323) (lf 68725987057755)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959840803) (lf 131955623329876) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 3293515) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 8855446076609906966672) (lf 131407143526599))) (node (node (node (lf 1679505) (lf 62129856929839) (lf 1679505) (lf 1679505)) (node (lf 88859811084653856798556166) (lf 15704342535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 14564384981)) (node (node (lf 99516339626131) (lf 141303956054201) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 16912449576) (lf 12684992677) (lf 12684992677)) (lf 13893165251) (lf 123709890978005)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 126458870415456) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 123709890961617)) (node (node (lf 14966579355) (lf 57349) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 14430134467) (lf 7584161833)))) (node (node (node (node (lf 548883) (lf 131407546245291) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 14227767301) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399648939) (lf 121510330785989)) (node (node (lf 1433759) (lf 1080995317913796782) (lf 1433759) (lf 1433759)) (node (lf 3837174995301750325284) (lf 14227767313) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356260913) (lf 1794139)) (node (node (lf 47832447049751) (lf 140754468831420) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (lf 15638077637) (lf 1826911)) (node (node (lf 120407194820755) (lf 3195179) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 6375989319) (lf 15772475619))) (node (node (node (lf 303109) (lf 62129722712109) (lf 303109) (lf 303109)) (node (lf 15235080355) (lf 16912449541) (lf 15235080355) (lf 15235080355)) (lf 68723839311931) (lf 423386749323591702)) (node (node (lf 3422724115) (lf 132507192074417) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 16912449553) (lf 102815948431523) (lf 102815948431523)) (lf 3615931174303144902723) (lf 122610245066955)) (node (node (lf 7896026202252887867526) (lf 3227907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849709) (lf 14630469696) (lf 132503030849709) (lf 132503030849709)) (lf 58829174300739) (lf 123710025195735)) (node (node (lf 6241361941) (lf 3309885) (lf 6241361941) (lf 6241361941)) (lf 855785096552530070) (lf 62128917192783) (lf 57181181870116))) (node (node (node (lf 9739988966106397196292) (lf 139104127639757) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 810742502000967812) (lf 524295) (lf 810742502000967812) (lf 810742502000967812)) (lf 103916399665325) (lf 53332287348821)) (node (node (lf 1220629) (lf 1859795) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 12080021544) (lf 7315267629) (lf 7315267629)) (lf 13758931139) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 123159664394326) (lf 12550840499) (lf 12550840499)) (lf 1053962173398221003) (lf 436900847076180048)) (node (node (lf 4228128799) (lf 3244369) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 5704933443) (lf 1071984270166999206))) (node (node (node (lf 1417373) (lf 7584210991) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211759) (lf 136904298930391)) (node (node (lf 117108525703317) (lf 140754200232120) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 15503843527) (lf 121510733455565)) (node (node (lf 50029859676187) (lf 3162395) (lf 50029859676187) (lf 50029859676187)) (node (lf 270246767524986900) (lf 138553498501216) (lf 270246767524986900) (lf 270246767524986900)) (lf 13758980293) (lf 9445746397716005191888)) (node (node (lf 8191210140627843104918) (lf 139269) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136351858475160) (lf 8043744303020015894674) (lf 136905372803303)))) (node (node (node (node (lf 1335429) (lf 131407411962059) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 14630469637) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 121510599237781)) (node (node (lf 1187857) (lf 1974385) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 14630469649) (lf 1400875) (lf 1400875)) (lf 292768064666533920) (lf 50033349713947)) (node (node (lf 87421443301523) (lf 141304224751857) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 12482773050) (lf 16040452263) (lf 16040452263)) (lf 15638143185) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 3326251) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 14027448523) (lf 15772442787))) (node (node (node (lf 1351813) (lf 68726792478797) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 119311441748167)) (node (node (lf 5570224147) (lf 141303419314353) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 100065759117336) (lf 129204361715875) (lf 129204361715875)) (lf 15235326147) (lf 999920078253867210)) (node (node (lf 18143619768341) (lf 3326211) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 16107044928) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 123710025162911)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 14027448525) (lf 495453140528414790))) (node (node (node (lf 368657) (lf 1135039063399416012) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 53332287348761)) (node (node (lf 29139004497941) (lf 2039929) (lf 29139004497941) (lf 29139004497941)) (node (lf 3984766962290204688420) (lf 14227767336) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 954875284410613892) (lf 68725987057749)) (node (node (lf 101715631349909) (lf 3260687) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388643) (lf 136353804124246) (lf 12282388643) (lf 12282388643)) (lf 5436448843) (lf 436899747296051232)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 5839151123) (lf 1908841))) (node (node (node (lf 253969) (lf 7449960527) (lf 253969) (lf 253969)) (node (lf 1035927981061849222) (lf 10200743953) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 4362592287) (lf 136903762043033)) (node (node (lf 7822122132367603810436) (lf 68726792364093) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 139103053766813)) (node (node (lf 50029859659795) (lf 3178785) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447603) (lf 138553901154406) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 10200743941) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487979) (lf 51132995625029) (lf 136355549880550)))) (node (node (node (node (lf 1597575) (lf 1071986469458690250) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 15435874309) (lf 3422904355) (lf 3422904355)) (lf 855787295844221082) (lf 972894631594852500)) (node (node (lf 663569) (lf 508967238280806448) (lf 663569) (lf 663569)) (node (lf 58827026554915) (lf 15435874321) (lf 58827026554915) (lf 58827026554915)) (lf 1597507) (lf 414381199000682522)) (node (node (lf 118208171548823) (lf 141304157634800) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 1044953874094915720) (lf 6510338127)) (node (node (lf 2214830107) (lf 3260721) (lf 2214830107) (lf 2214830107)) (lf 279253416822489110) (lf 13893198023) (lf 7315677253))) (node (node (node (lf 188423) (lf 68727060930637) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 327687) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 122609976631447)) (node (node (lf 12013707411) (lf 8892402629997261095088) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 117657945423896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161633475) (lf 999919527894007962)) (node (node (lf 48930482233365) (lf 3227913) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187603) (lf 119860995244116) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 1008928926708973726)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 15101206733) (lf 128108608643271))) (node (node (node (lf 630829) (lf 1135039063399170220) (lf 630829) (lf 630829)) (node (lf 56628003266595) (lf 15033171975) (lf 56628003266595) (lf 56628003266595)) (lf 1135011022429913260) (lf 66526426865689)) (node (node (lf 83417800140907063963435012) (lf 66527433523256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 15435874344) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3227925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6863008549520194945170) (lf 128657491050586) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448837) (lf 123710025179345)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 14698586323) (lf 66528037642343))) (node (node (node (lf 647215) (lf 132507192090855) (lf 647215) (lf 647215)) (node (lf 57727112241189) (lf 12080021521) (lf 57727112241189) (lf 57727112241189)) (lf 4228309039) (lf 16711885013)) (node (node (lf 1237015) (lf 68726725247036) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 14564253893) (lf 139103322218701)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 136355548954736) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 876643)) (node (node (lf 53330676293661) (lf 12080021509) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 48933972254741) (lf 59930565173291))))) (node (node (node (node (node (lf 286725) (lf 495454789460115498) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 12483338298) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559987) (lf 414377900465750036)) (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 57727649128485) (lf 12483436602) (lf 57727649128485) (lf 57727649128485)) (lf 105015844192414) (lf 136904298930329)) (node (node (lf 47832447000599) (lf 141304224522429) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (lf 15638143175) (lf 9298167940976811278492)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 6376005711) (lf 6913024035))) (node (node (node (lf 1089541) (lf 1941613) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 16107217008) (lf 15235063971) (lf 15235063971)) (lf 35738222026805) (lf 47834326425623)) (node (node (lf 1204243) (lf 132507192107217) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 16107315312) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 121510733439179)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 50033081294923) (lf 6376087583)) (node (node (lf 4093911069) (lf 3277107) (lf 4093911069) (lf 4093911069)) (lf 105015642841239) (lf 16040845519) (lf 7315431461))) (node (node (node (lf 1368199) (lf 139104396091627) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 999917878962077846)) (node (node (lf 12013756563) (lf 811059) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 131951596797976) (lf 3020251173) (lf 3020251173)) (lf 5704818755) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (lf 129207314768067) (lf 53332689952801)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 1728595) (lf 127008828350631))) (node (node (node (lf 1286277) (lf 7584211047) (lf 1286277) (lf 1286277)) (node (lf 88859811120685952352403462) (lf 15704580202) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244535) (lf 136903762043093)) (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 14430036163) (lf 123709890977997)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 128657893703776) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 141302345474265)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 14430134419) (lf 8121032745)))) (node (node (node (node (lf 548899) (lf 130307900334283) (lf 548899) (lf 548899)) (node (lf 1008894837687255184) (lf 14228168788) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103916399648923) (lf 121510330785941)) (node (node (lf 1695903) (lf 1080995317913600174) (lf 1695903) (lf 1695903)) (node (lf 3837174991453258285064) (lf 14228267092) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738222010401) (lf 51133398278219)) (node (node (lf 84022336846697872777953286) (lf 140754468700348) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (lf 14027366537) (lf 53332690034775)) (node (node (lf 120409073901723) (lf 3244331) (lf 120409073901723) (lf 120409073901723)) (lf 31339772796967) (lf 7449731143) (lf 15504007363))) (node (node (node (lf 565253) (lf 8389501035) (lf 565253) (lf 565253)) (node (lf 12013887651) (lf 16912523388) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 396364601467912214)) (node (node (lf 5570207763) (lf 141303419363537) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 16912621692) (lf 129204227498147) (lf 129204227498147)) (lf 13356277955) (lf 122610245066907)) (node (node (lf 7896026205551489900678) (lf 3252619) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97318457409680) (lf 15033172032) (lf 97318457409680) (lf 97318457409680)) (lf 58829979639883) (lf 123710025195727)) (node (node (lf 6241624093) (lf 3350935) (lf 6241624093) (lf 6241624093)) (lf 828762948696850582) (lf 62128917192781) (lf 59380205125668))) (node (node (node (lf 9740061023700435124228) (lf 139104127639725) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 98967590576260) (lf 1105984) (lf 98967590576260) (lf 98967590576260)) (lf 103916399665309) (lf 66526426882133)) (node (node (lf 29138736029715) (lf 1859763) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 12214255656) (lf 4094009381) (lf 4094009381)) (lf 14295802051) (lf 68725718605901)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (lf 1053962173263995074) (lf 436900847076180000)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 5704933395) (lf 1044962122311188646))) (node (node (node (lf 1679517) (lf 7449960551) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 123709622509721)) (node (node (lf 117110136316053) (lf 136904768684216) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 15503909063) (lf 139103053766869)) (node (node (lf 32437539397651) (lf 3195163) (lf 32437539397651) (lf 32437539397651)) (node (lf 252230719546621972) (lf 128658296356966) (lf 252230719546621972) (lf 252230719546621972)) (lf 14832738507) (lf 8302034753247350751392)) (node (node (lf 1318945) (lf 1187845) (lf 1318945) (lf 1318945)) (lf 136351858458776) (lf 1744981) (lf 16175145191)))) (node (node (node (node (lf 1597573) (lf 131407411962027) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 121510330671253)) (node (node (lf 139273) (lf 62129856946225) (lf 139273) (lf 139273)) (node (lf 32438747504683) (lf 14630920282) (lf 32438747504683) (lf 32438747504683)) (lf 292768064666468384) (lf 423388948615282762)) (node (node (lf 100615582834835) (lf 141304224751841) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020804) (lf 53332690001999)) (node (node (lf 981886983952629915) (lf 3178801) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945622) (lf 14027448519) (lf 1053968771877191842))) (node (node (node (lf 1613957) (lf 8389533805) (lf 1613957) (lf 1613957)) (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 119311441748119)) (node (node (lf 3422773267) (lf 132506789224625) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 13624729795) (lf 999920078253867162)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691421747) (lf 16643981376) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (lf 35737953558581) (lf 15101206735) (lf 495453140528414758))) (node (node (node (lf 630801) (lf 1135039063399415980) (lf 630801) (lf 630801)) (node (lf 30239724216359) (lf 14362402902) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 66526426882073)) (node (node (lf 46731190542357) (lf 8121024600) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 14362001448) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 53332555767837)) (node (node (lf 101715094446217) (lf 3293455) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (lf 5167996997) (lf 123710025212121)) (node (node (lf 3468267126628559306774) (lf 3211625) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35737953443865) (lf 6107586627) (lf 7584161895))) (node (node (node (lf 385041) (lf 7449960495) (lf 385041) (lf 385041)) (node (lf 1035927981531652230) (lf 10201735192) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4228341815) (lf 15101272277)) (node (node (lf 7822230218758660702340) (lf 8389492828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 123709890928845)) (node (node (lf 50031738740763) (lf 3211553) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740181) (lf 131957099724906) (lf 101716973740181) (lf 101716973740181)) (lf 15906513101) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 10201636888) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 51132995624981) (lf 1925227)))) (node (node (node (node (lf 1335443) (lf 1071986469458690218) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 990909030104334484)) (node (node (lf 1187977) (lf 508967238012370992) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 15436226662) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 423388398255423514)) (node (node (lf 118209782161559) (lf 141304157634784) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (lf 1044953874766020744) (lf 6510338079)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (lf 101717107957927) (lf 14966972619) (lf 7315677221))) (node (node (node (lf 319495) (lf 68727060930605) (lf 319495) (lf 319495)) (node (lf 3020234789) (lf 1105960) (lf 3020234789) (lf 3020234789)) (lf 68723839311917) (lf 122609976533143)) (node (node (lf 14161191059) (lf 9445818464107209818288) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235375299) (lf 1810525)) (node (node (lf 3246879176145877778452) (lf 3293449) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 1008928926708908190)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 16174948557) (lf 128108608643239))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540137507) (lf 15033491552) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913244) (lf 66526963769369)) (node (node (lf 83418980732527781374738436) (lf 66527433523256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 15704342568) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3277077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 141302345490649)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 14295916739) (lf 62129454243881))) (node (node (node (lf 9961593105864873607174) (lf 132507192090831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31339370061863) (lf 12080783412) (lf 31339370061863) (lf 31339370061863)) (lf 4228309023) (lf 14564368537)) (node (node (lf 30238247673875) (lf 68726725247036) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 15637995717) (lf 139103322218653)) (node (node (lf 87421711769747) (lf 3309861) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 811075)) (node (node (lf 53330676293657) (lf 12080685108) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 51132995510293) (lf 59930564976683))))) (node (node (node (node (node (lf 286727) (lf 131407546245347) (lf 286727) (lf 286727)) (node (lf 725166411895472272) (lf 524293) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 414379549934518292)) (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 57727649128457) (lf 524305) (lf 57727649128457) (lf 57727649128457)) (lf 105015844126878) (lf 16711884953)) (node (node (lf 47830836371475) (lf 139104127525053) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (lf 15637995657) (lf 9298154428528259072156)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 7449747535) (lf 7181459523))) (node (node (node (lf 73733) (lf 7584194667) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 423386749323591750)) (node (node (lf 1543675923) (lf 132507192107185) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 6715326495144419672198) (lf 3195139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 14227767360) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 58829979623499) (lf 6376054863)) (node (node (lf 6241394717) (lf 3227961) (lf 6241394717) (lf 6241394717)) (lf 105015642742935) (lf 8781650092566125297862) (lf 59380608024644))) (node (node (node (lf 1630343) (lf 132507057873101) (lf 1630343) (lf 1630343)) (node (lf 94569074278532) (lf 12482723847) (lf 94569074278532) (lf 94569074278532)) (lf 95509714830349899919622172) (lf 999917328870719638)) (node (node (lf 14161240211) (lf 679987) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 136349643374616) (lf 7315234859) (lf 7315234859)) (lf 5704884293) (lf 51133398294605)) (node (node (lf 84122774184073) (lf 3260685) (lf 84122774184073) (lf 84122774184073)) (node (lf 92484965266054652776169490) (lf 138552693194836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 981897982156300482) (lf 53332555800657)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 5839167571) (lf 131407143297191))) (node (node (node (lf 1417349) (lf 62129856897071) (lf 1417349) (lf 1417349)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 119311441764505)) (node (node (lf 117110136283283) (lf 140754200363224) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 15503777987) (lf 139103322218715)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (lf 3984911095072614334532) (lf 141302345474209)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 101717040857240) (lf 14698569923) (lf 66528037642281)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900334251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 14362001413) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 117112149942421)) (node (node (lf 1695919) (lf 1080995317645164718) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750325256) (lf 14362001425) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738221944865) (lf 51133398278171)) (node (node (lf 84023517438318590189256710) (lf 139104060407996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 15638143173) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 3260715) (lf 120409073868947) (lf 120409073868947)) (lf 31339772796951) (lf 7449862223) (lf 15504007331))) (node (node (node (lf 1122437) (lf 7315742797) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 139271) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 423386749323493398)) (node (node (lf 1812127763) (lf 141303419347177) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 10200875032) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 7896026205551422750854) (lf 3260675) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 131953275027600) (lf 15435874368) (lf 131953275027600) (lf 131953275027600)) (lf 58829979607107) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 12396644407632502292496) (lf 59380607778852))) (node (node (node (lf 684626317392527492) (lf 139104396091597) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 48934106603545)) (node (node (lf 46730922074131) (lf 1728691) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 12482723880) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 68725718605853)) (node (node (lf 119309428007063) (lf 3211535) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 128657222615126) (lf 12148170899) (lf 12148170899)) (lf 1053962173398212802) (lf 436900847076114464)) (node (node (lf 4228112411) (lf 3227993) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 6107619411) (lf 1071984270166769830))) (node (node (node (lf 1679533) (lf 61030076833871) (lf 1679533) (lf 1679533)) (node (lf 819750800901554310) (lf 16912449543) (lf 819750800901554310) (lf 819750800901554310)) (lf 4362592311) (lf 16711885015)) (node (node (lf 117110136348821) (lf 1153058409375531192) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 121510733455517)) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 270245118056103956) (lf 131956831289446) (lf 270245118056103956) (lf 270245118056103956)) (lf 15906480331) (lf 9445746397716005191840)) (node (node (lf 35736342749213) (lf 1089553) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 48933972369477) (lf 16712016103)))) (node (node (node (node (lf 1204359) (lf 131407411765419) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 15033171973) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 990910679573217476)) (node (node (lf 270353) (lf 508967238281003088) (lf 270353) (lf 270353)) (node (lf 58827026571307) (lf 15033171985) (lf 58827026571307) (lf 58827026571307)) (lf 292768064398032928) (lf 423388948615282714)) (node (node (lf 118207768879251) (lf 141304224686305) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882010476680) (lf 6510338135)) (node (node (lf 981886983818403986) (lf 3211569) (lf 981886983818403986) (lf 981886983818403986)) (lf 252231819058266134) (lf 14966989007) (lf 7047241797))) (node (node (node (lf 1105927) (lf 7584194637) (lf 1105927) (lf 1105927)) (node (lf 2751766563) (lf 10200743943) (lf 2751766563) (lf 2751766563)) (lf 35738221977645) (lf 122610110881991)) (node (node (lf 10134659219) (lf 9445818464107210014928) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 10201071640) (lf 129205167022243) (lf 129205167022243)) (lf 14161600707) (lf 999920078253801626)) (node (node (lf 48930482233367) (lf 3178761) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 16912449600) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 122610245099679)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 16174948559) (lf 468430992672604198))) (node (node (node (lf 368645) (lf 1080994218401956012) (lf 368645) (lf 368645)) (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 66526963769429)) (node (node (lf 46732801155093) (lf 8121024568) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 14630469672) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 68725987057741)) (node (node (lf 119309428007061) (lf 3326223) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (lf 6241755211) (lf 123710025212113)) (node (node (lf 10805829787) (lf 3342697) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 6107586579) (lf 8121032807))) (node (node (node (lf 647185) (lf 7449927759) (lf 647185) (lf 647185)) (node (lf 26940786663461) (lf 327697) (lf 26940786663461) (lf 26940786663461)) (lf 4228341807) (lf 136904298930389)) (node (node (lf 7822230220957683957892) (lf 8389492796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 139103322218709)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 136355146301546) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 1859683)) (node (node (lf 35736342732825) (lf 327685) (lf 35736342732825) (lf 35736342732825)) (lf 33539064422427) (lf 46734814781461) (lf 61030211084363)))) (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 15704342533) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 990910679573102740)) (node (node (lf 1319057) (lf 508966138500743216) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 15704342545) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 122610379350227)) (node (node (lf 100615985488019) (lf 141304157569248) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 128655343566906) (lf 35737416605737) (lf 35737416605737)) (lf 1044953874766004360) (lf 6376087639)) (node (node (lf 4093878299) (lf 3326257) (lf 4093878299) (lf 4093878299)) (lf 105015777091751) (lf 16040714443) (lf 6644342821))) (node (node (node (lf 581639) (lf 8389501005) (lf 581639) (lf 581639)) (node (lf 3557105701) (lf 12080021511) (lf 3557105701) (lf 3557105701)) (lf 68723839311901) (lf 999917878962176198)) (node (node (lf 10403111059) (lf 9445818464106941382832) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 53332555817045)) (node (node (lf 3246879172297385738248) (lf 3326217) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 1008928926440472734)) (node (node (lf 14832345237) (lf 3244363) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 132506252353741) (lf 131407277777063))) (node (node (node (lf 1286289) (lf 62129856929895) (lf 1286289) (lf 1286289)) (node (lf 56628540203047) (lf 15435874311) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429847708) (lf 12691900403601495457816)) (node (node (lf 99516071190675) (lf 141303956185305) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 16107044904) (lf 12685025453) (lf 12685025453)) (lf 12027664488512300269574) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161576596) (lf 3293461) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579237) (lf 136354072559706) (lf 31339638579237) (lf 31339638579237)) (lf 7315529805) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 14295916691) (lf 66527500754985))) (node (node (node (lf 1302673) (lf 132507192090799) (lf 1302673) (lf 1302673)) (node (lf 26940786663433) (lf 12214255633) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 47830433718291) (lf 68726725247036) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 12214337590) (lf 7449600047) (lf 7449600047)) (lf 13356277897) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3326245) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 811043)) (node (node (lf 87045020344130017658339344) (lf 12214255621) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 414379549934633028) (lf 495455339820105802))))) (node (node (node (node (node (lf 286739) (lf 131407546245323) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 1089600) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105016045559963) (lf 121510599237843)) (node (node (lf 1695879) (lf 1080995317913796814) (lf 1695879) (lf 1695879)) (node (lf 2066251531580122365960) (lf 1187904) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 105015575691422) (lf 9150593986187843240088)) (node (node (lf 47832446984211) (lf 140754468831452) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (lf 14564335813) (lf 9298167940976408625308)) (node (node (lf 102815008776339) (lf 3162411) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 5302214727) (lf 7181459491))) (node (node (node (lf 172037) (lf 68727060930667) (lf 172037) (lf 172037)) (node (lf 12013854883) (lf 16644087928) (lf 12013854883) (lf 12013854883)) (lf 35738222026781) (lf 3468384250458863616022)) (node (node (lf 1812111379) (lf 141303419363561) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 6644392003) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 14362001472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081278531) (lf 6376054815)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (lf 855785096552530086) (lf 1712209) (lf 59380608024612))) (node (node (node (lf 1122313) (lf 132507057873069) (lf 1122313) (lf 1122313)) (node (lf 98967120789636) (lf 12483354682) (lf 98967120789636) (lf 98967120789636)) (lf 95509714816837451367415836) (lf 1777753)) (node (node (lf 7748434236364146507923) (lf 6577340466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 138548666662936) (lf 3288703013) (lf 3288703013)) (lf 11953868503918561476612) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 3293453) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282405043) (lf 119861129461846) (lf 12282405043) (lf 12282405043)) (lf 1053955576194228418) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 6107603027) (lf 1071984270166999238))) (node (node (node (lf 1679493) (lf 7584211023) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 4362592315) (lf 15101272279)) (node (node (lf 99516339658901) (lf 140754200363192) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 12080119860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430101703) (lf 123709890977949)) (node (node (lf 32437673631771) (lf 3277079) (lf 32437673631771) (lf 32437673631771)) (node (lf 270246767524986916) (lf 136354475212896) (lf 270246767524986916) (lf 270246767524986916)) (lf 14027432139) (lf 141302345375905)) (node (node (lf 14966841503) (lf 1106053) (lf 14966841503) (lf 14966841503)) (lf 136351858475188) (lf 14698569875) (lf 13282196226605860044840)))) (node (node (node (node (lf 1204357) (lf 130307900137643) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 14362386518) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 121510599237829)) (node (node (lf 927837191354318982) (lf 1076488969238724782) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3837174995301750308872) (lf 14362484822) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533936) (lf 51133398212635)) (node (node (lf 84023517546408279781031942) (lf 1153060608667254972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 15637979273) (lf 6510338139)) (node (node (lf 837756402579759250) (lf 3309867) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 4058707078566841499718) (lf 15772442819))) (node (node (node (lf 1220741) (lf 7315742765) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 423386199232135190)) (node (node (lf 3422740499) (lf 141303419347153) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 14161584323) (lf 120410684874907)) (node (node (lf 1253401) (lf 3293443) (lf 1253401) (lf 1253401)) (node (lf 131953275011216) (lf 15704342592) (lf 131953275011216) (lf 131953275011216)) (lf 12175256455500821782594) (lf 123710025162959)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (lf 855784546461073558) (lf 12396716465226540220432) (lf 1892455))) (node (node (node (lf 237585) (lf 139104396091565) (lf 237585) (lf 237585)) (node (lf 30239321546787) (lf 14228185172) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 66526963769431)) (node (node (lf 46732801122323) (lf 15168323762) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 524328) (lf 7315365933) (lf 7315365933)) (lf 14295867589) (lf 53332555767885)) (node (node (lf 88520954912905) (lf 3244303) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550856883) (lf 131955757547606) (lf 12550856883) (lf 12550856883)) (lf 1679437) (lf 436900846807679008)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 5839151171) (lf 1071983720075411622))) (node (node (node (lf 918828892453732484) (lf 61030076833839) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1035923583015338118) (lf 16912539772) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592303) (lf 14564384921)) (node (node (lf 6641530511650192507012) (lf 2072701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 139103053766861)) (node (node (lf 32437673615379) (lf 3277083) (lf 32437673615379) (lf 32437673615379)) (node (lf 270246767524872212) (lf 136354877866086) (lf 270246767524872212) (lf 270246767524872212)) (lf 14027432133) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 1187973) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 48933972369429) (lf 16712081641)))) (node (node (node (node (lf 1335431) (lf 129207851638955) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 15033475168) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 990910679573217428)) (node (node (lf 401425) (lf 508967238281003056) (lf 401425) (lf 401425)) (node (lf 58827831877675) (lf 15033573472) (lf 58827831877675) (lf 58827831877675)) (lf 292766964886405152) (lf 423388948615217178)) (node (node (lf 100615985504407) (lf 141303956250849) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 1044949476048404616) (lf 53332690001951)) (node (node (lf 1286173) (lf 3244337) (lf 1286173) (lf 1286173)) (lf 279253966913847318) (lf 16040730831) (lf 7047241765))) (node (node (node (lf 73735) (lf 7584194605) (lf 73735) (lf 73735)) (node (lf 3557072931) (lf 10201653272) (lf 3557072931) (lf 3557072931)) (lf 35738221977629) (lf 122610110881943)) (node (node (lf 10403094675) (lf 9445818464107210014896) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 990912328639266970)) (node (node (lf 48932092846103) (lf 3211529) (lf 48932092846103) (lf 48932092846103)) (node (lf 3557187619) (lf 117661971955796) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 1008928926708973774)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 132506252353743) (lf 495452590436827174))) (node (node (node (lf 368669) (lf 1135037413930401964) (lf 368669) (lf 368669)) (node (lf 56628540153895) (lf 14630838362) (lf 56628540153895) (lf 56628540153895)) (lf 851282596235411612) (lf 53332287332377)) (node (node (lf 46732801187861) (lf 8120893496) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 15033172008) (lf 12684992683) (lf 12684992683)) (lf 56630151012419) (lf 68725987057693)) (node (node (lf 101715631349897) (lf 3178773) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (lf 7315497035) (lf 141302345490653)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 14430150867) (lf 7047274537))) (node (node (node (lf 385055) (lf 7449927727) (lf 385055) (lf 385055)) (node (lf 31338833174565) (lf 1187880) (lf 31338833174565) (lf 31338833174565)) (lf 4228341791) (lf 123709622493337)) (node (node (lf 7822230220957885309060) (lf 8389361724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 14027382981) (lf 123709890928797)) (node (node (lf 10404224882845128286226) (lf 3178789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 138554169589866) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 843875)) (node (node (lf 53328528777241) (lf 1089576) (lf 53328528777241) (lf 53328528777241)) (lf 32439015923739) (lf 51133264076869) (lf 61030211084331)))) (node (node (node (node (lf 1597603) (lf 1062978719843958954) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 15704563818) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 1761367)) (node (node (lf 1450129) (lf 132507192107241) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 15704662122) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 141303889133792) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 52232909938719)) (node (node (lf 6241361947) (lf 3162419) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 14966972615) (lf 7315726405))) (node (node (node (lf 1122439) (lf 8389500973) (lf 1122439) (lf 1122439)) (node (lf 3557138469) (lf 12080701492) (lf 3557138469) (lf 3557138469)) (lf 68723570810925) (lf 999917878962176150)) (node (node (lf 12013723795) (lf 9445818463007429755056) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 126454038577176) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 53332555817037)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3691405331) (lf 128657088397396) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 1004422578034032798)) (node (node (lf 14832607389) (lf 3260747) (lf 14832607389) (lf 14832607389)) (lf 66524816023607) (lf 16175079633) (lf 128108608413863))) (node (node (node (lf 1417361) (lf 7584211051) (lf 1417361) (lf 1417361)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022027194524) (lf 123709622509781)) (node (node (lf 117108257235091) (lf 141303956185273) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 16643981352) (lf 15906250925) (lf 15906250925)) (lf 12027736546106338197510) (lf 105181121517887267174711324)) (node (node (lf 7969822186296669536392) (lf 3326229) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 141302345490593)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 14698602707) (lf 8121098345))) (node (node (node (lf 1433745) (lf 132507192058063) (lf 1433745) (lf 1433745)) (node (lf 57727649128487) (lf 12215001142) (lf 57727649128487) (lf 57727649128487)) (lf 105015911309471) (lf 16711950553)) (node (node (lf 30238650343447) (lf 141304224653533) (lf 30238650343447) (lf 30238650343447)) (node (lf 4058562945784431853606) (lf 116560447045686) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 14564335815) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3162407) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 5436465227) (lf 7181492323)) (node (node (lf 87046200935750735069642768) (lf 12214902838) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 270248416591036442) (lf 414379549934632980) (lf 495455339820105770))))))
set_option maxRecDepth 524288 in
private def p2472232 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x323636888f293c328944f083b1192a00044f88c618d0a23aa62bc68511d12786512800113e21a1462b89fd191a27844fc8029004e23ac63080f9192e0eaa62bc9e118ad32563e887ed186d323600089f113c227e4014802707c231544fe4c8b8d0a23b24f0c00113e20f8c07c868511d627d44f087ed1932322c4fe4c8987c623a263ec3e311d531ee339861683a30f4446b400183a2289400083d913e900060e88001144931e621483fa98e313ac28d4c658056009c63240018002235a4aac6610c7d24ce03d893312a9074665b81d0987b10bc1fd4c37988e28620e8c00101f207440818c37196630f45024c3b9876280261ecc8903f632d450a4c3793fa30dc50a8913140a28a463e89f9183e0f7c1268c7a986f32240fd8a0493d3232c40d49e18fa200a40128c1f049a31e2495c18d0d7112262ef8ca083a332dc506866d19662814506866d141a000407c81d1141212244958a1492cb0f7c475492b8056009c6514489804e00940fd814083a3283400080f90bae19040158029004e00942758a19028207ec50a8913122e28a4510877710661eaa000c13518e2000209bc18d083d043e3ee88d4800300045128a0d01f219645048137184213ac64a4001940a04dc00086471965000664689fd141a04dc09a80f90002278461b81d1021e2594495894f08c231b44fc89e913c211bc233807b140215f461e824d13ea00a40138025050e12241b74c37993627e44fa8cc3143230dc6634cc983ce331618784849987326c4fc8029004e00946618a150cae30e450483351842139c5008c3d06de10e45148911049a0a2c3ed8a209937307c1ef864711d6325e3e8824d192d32365068cc5026e03e46468647193533165068137026a03e42368cc498af315c4fc4cc7942a244c63e8a28998b27d46628a19186e330c50a4cc593ea095c3eb8c969987245c5108cc18646125265fc82311e9327e4268c9e996f32dc5024cbd90c632ee3bb87b099731ddc3da4cb787a627d265ac67518ee2822658c77710c61f4c3d94c71820627f407c8029004e191c3298651026e289450a8cb3122632c45028a2908c231b46384cb38052009447287d10fde27d45028a2106460a3a658c917140a288424a832313e932be2738c20995b13ac3e34cab861e023a654c6c10e95329e3f488e4994b0f7c4744ca38c02308c2e18a1119431ca431f4c9f909e01ba64ec7ef11c9326e4728c998fa2325e014802518f1325650c88d50fba27d261bc657186d324e43587b69923133c30a4c8f86760e42646c24d183632324c9c99312d327744b44c8d9432095c4fa4c8b84ae2862644c027004a0502643c1e7090d25ae4ef896a990b19e44754c838a861ada640c42106dd31fe226841898e331c44fc4c7d8052009c6384c7b8052009463b8a090cea23ac3e88c79851627d263bc02b004e31ba63ac91307be31ce33f88e898e310e41b74c6f8b8a1802636c34707be0ea2635c42911ed31a639985410d71319e266861498cb1b443024c6389e21912630c33106d5317e33188ea98bb198c4744c238056009c6114c5b8bae190262cc66d11c9315e014802718ab0ccc1b54c538e6a1912628c5430d71313e3348c1c989b19b44754c4b8efe312643587b0988f1ddc01580290f51311636088f69887119c2474c4186a60d440104c3f80f6098c4a7898393b6260a61ec34f075e27ac4f1847f08fa023a61dc335187300a4013836a986f282461ac4eb184130ce2698c20986319e4472458d89b618942c687b0985f1f2c616c4d30c4930ae0148025051d26d64ed89b498531dfc4634c2789a61ec2612c6bb0d25308e2e386009843175c3308640983f0d1c1ef83aa983b245c4724c1b89d61fb433687cb1192190260cc4db0efe21b43d84c1792de26364ec898c982b0cd42178366982715d40374c118eee1e9a607c1bf0e0615ac2bc881e981b039430b4c0b8b8e231a5f8c56b17e130262eb86630c7d301e1998369092204c41c94c0585d60a7a5fcc5a117f1300e15a882098031de441287fe97ff21e44104bfd8ef220ac3fe4bfb90562eb25fcc313011d2fde3c6802097eb1de44014bf38ada1ada5f8c56d120d2fbe466840b0d652fb6152841a97d704240838be697d32af406a8aee97cf096c12e8ba5974a00325f2c0c90bfd2f8e0df841897c310640f386b297bf06343594bdd89a616925edc10307252f6612b839097af191c31e8b8097ab1e244674bd38fa223925dcc00d047e2ee25e8c6ef00dd2f3e2288bb0979b0d541ab80209797206c41082e50ada01ba5e4c66f0c812536187822e92832534493c05b124e25025e3c85d0f652f1649180cf178724840064bc18f1e150c40f4bbf8f1e1e440104bbd81ae2eee0068bb980b624844ee893e976f27744904bb58fbe1e9a5d9c9b913ba27125d8c84b109201ba5d7c833175b10e447a4bab89d618f25d4c4e1174f14f425e4ba580f624944ef894c9747253403d4ba1896212b440c4b9f823619025cec7d911a92e6e3ef88d497332e0446b4b9781d618625cac3bf11ad2e4e3ec88d297230f2c57e4b8f97162bf45c6c3d515952e2e1e183bf159d2e265c38afd07962b8a5c3c3b9077e2b9a5c2cb8316de1f4c5bc4b838faa1f7c5b64b8197022e0c59b864f16752e0e32a864b16912e065a18b510c922d9a5bfc02f016e06bc0c7807d00dd) (ReplayFast.packedGroup 6 0x58a6dfc0f91b7e2a3a6e3c64b0c5137163e8851c9b87027404d807d1466049c09683dd02c5370607c8a8f00fa28cc05a812d194a2a9c6dfc64b1b7b17143144dbb819203541c08a7a9b7301f402e8db7818a06426dac1030c5136ce19188969a132a7c6d888f90ef2369c5518d090f4d36c647c8a9f1b4e36be3f78aa29b5b17142fe4da98446233a686c8f9153e1de46d68d0d0fde36a26d6c7d11a1b19fc54b86791516191c38a8d0c9b57179c0c74d0d8b8a028404d8d0c9a17342c3124da78ef2369a6d4caa31b4f20943d34d09905634244888aaa9243248453986851b3f2a9c3238d8d9abe234a6a7c517097e18026a2c4211219248647c89211a9e2aac6c68aa70cfe2a5c6a288f29b2f1c543a44d918b8a17fa6a2c6d11a8936060f8874e927f016c29789b9127d353e06489211b22353c6cf8d811b2e2a4a6d2c2690f9d368e13487ca9b3b028404d8d9c9b2f2a7c32388f9152e365c54587790f4e357c6c7c679154d36060978d4f1b22367c040807d00c201744f7890b0c2203c400e80bb016e151c35c873d1b1e36026cfcd9f15263686372890a9b3f028404e808100fa1a246cf86110cbe1cfc3b74d9f8d12032432380a1013a020403e8a8b0b8e199c39f876f0d7617fa6cec7d10a2d366e2e385fe9b2f171c35e85fe9b23353c323806100be01746cb8d9b1b22215448686110e01366e030805f0ec6366a6cbcd4f00c2017c6cb86e51b3724546ccc8551219365e6a7812f0c8e0204030805f00ba27bc54b8d8f154e244442a8a87121a07ec35d861101e2007405d80b70a8e1ae4384874a9b1f363c490c647153e20ac4128aab154624846c8c9111b2136561eb88d69b27151c35c492190462a7c4128aa30142027c040807f1241353e3238d4f1b232a9c6c2cd5f1b09363e47c8d8d953e1de46c3cd5f0f4d361654383d711b1357e3f18a769a9f357c54f8d851b0e208c4128d4e9b17151c35b4d879b0a04bc47c8a9f0ef2361c4888aa30f4e36263f08a769b0f23e454f87791b0e1f443d34d8780ba27bc33c80f706f6239a6c2c0c90c8e2aac33f8a971a8a360e2e286d10bfd36063368aa69aff0ccc6a04d7d86760e4a6bdc275112d35e61ef834706fd35de3ea88d29aeb1f444694d638762235a6a9c85b0f6535363f188d291f3354c553864714ee1f8c6b688f89247173c5e148f991f2354c5538d630c3e29dc3f1823d14f608c43238d4d124535660818d5788c60e4a6a6c09d013601f451980eb070605641a68347025923e66a98aa71ac629dc3f1823d14f608d411d8a9f0c8e2a2c6ae88f9152e1a04491cd5714e5248668488bb0fd6223a47cc779151617146a4861f0462191c3a08687124217f42ff87a301920e0c1c28d4d084223e455549218ef217146a48647145e27ac04886d10da62aac02d893f124624846a68d5906fe130c226800d150635ce1a188c69a9b05541ee83851a9a29fa6b8c915121d358e6b18a8e9adf208c4864d6d876223626b5c1fb08ce12426b4c2570f69358e6b18d678cde29ca6b2c5c90b962eea6b1ca771aa62a9c3f186471aad35861a5834d004135763bc882d098a1e926abc3d911b5354e53b823d14f608c46a98d571aba357e3368a8e9abb191c54f8d591a89356e3f4891111cd353e6a78aa29ab31de42e28d490c0203241c14d5787be29fc33c866d15162a3c2e28d569a13028404f8823104a34226abca9f0ef2191c3008d4901920e142108d4b150611345558d55905623d26a9ca77047a29ec11a823b04622a7c3bc8647145e27ac048805d13de19b454786790cfe1a145458a9714e6131426185c51aa617fc369805b127e248c490800d014603c46a4838307be29fc19f88c69aa728bc4f58091019a034c5dd4d5188da0e4a6a7c0a1013e020403f8911117e22ec3f4888e9a9b11345418d4b8676231a6a4c331118d351e210837e9a8b19e45454d4389a6145a6a0c46d072134fe32388d69a7b1de441287df0f4934ee0068981124b277c4924d3983f6125a69bc1f91283250403d4d3589a618aa699c857117134c619983929a5f200c3ff85570a5d34b60f9846b092931be06a8c6e9a5721ac3d94d2988461242693c3cb066a108c1b34d25866a2a0a691c2311a43208c6084d1f8b8a347638a86249a3724fc02d4d198c8e19b43428a8f14e6345e2e28d1581aa17fa689c64711a534461ec8a769a1f0ce45e14d0d8c4a1804685c4d3097e145a5e1c9231785342645f8aa29a0f10e447b4d0581aa0da2634c5df18d1340e14b829d0d2a1a4c0b681750a5a14945dd4d018ef233fe41587a4937327744dc445b895a15a4268445988b601a422c4cfd843a0e841c14cfb8bb21aca67cc90b12121bfc64f4cf78eee1de45b7887916e933d605f812499e7177c2eb870499e3220413387c899df2fc42a24ccd89e63332676c57900de1bec42b4ceb803e13c43e387cb110209b2674c66d0cfe2d22673c57509a1339644088bc99c71f4c5a54ce18c7e13fc3224bd18de22f4266fc6810ee1337627487c698b7199462d4cdb8796235a66cc6130a39335e45f830711693356273864099a723341d44cd18e5e139c3214ccf89d2333643f87c6999709a41d54cc789a61f3a661c4fb0c3132de1268390996b20ac50e4ca382be186427e864099431dd412687c899370f8c4734c998f121f1a64bc3b111d1)) (q (ReplayFast.packedGroup 6 0x184c53b8323092a237c0b18dde9cef39145438911154635d473b83b10142027404d85150c26058c53b83d314e539de2698e771cf72a6c73cc7d3197939de1d88e6f8fda23aa722cd751726028404e805d00c21aec55587030ee239bc6e18e449ce329cc7248a7a9b87245c5438aa70796384c6e14e6f972602846ba809d00ba018438187710d7639c45538e6f0fa22aac35d8b9b0faa2a8c54d8e7591e639ce050809f104620ac45c8879153d39c67368aaa9cdf2e4c0508d75013a017403087030ee22aac35d88d5154e39b648b8e449cd7218c3d84e698bae2eaa733c8631545380e230846d08ce380a732c3d511a9359e050809b0fa21f646b3851a9cc7192c6fc4e6192261dc26e1cdc314f5397e2eb863c9ca712fc2fe4d759aea394c33f8aa69cbb006c00f85e89cb7108c19a83689c3338642474e598ef21e9a72bc8c3072139561c98beb0721253e4a7807a9ca7191c46b8d751a2334443408a729b1f34445394d759526017403087011b1e183c3308a970e1e191c54785cd0142026c31284d31aea145a728c4731af9393e00e818d1b25393646685431782105435c4e49813a026c1f1867d1c6538f611887a69c7317346da4dc3877e0f5c6df8a7f14e6044c0758dc29c5b1f44713c8d51c3f0f5453b4bb7801a2edc4b84b939c3e2e4c040807d0e7a1b8439f4e1f9726389c70f8e3d18ba2a9a70fce271c3e2aac5c986bb076239245538e391c5a2a8a71cce391c971f4446a4e398142027c71c4d698eee35a2724c66311ca1fbc7224e4791861eca713ce271c3e1aec040807d0eae1cec3508e411555391647988331545390e44688189c8301fc03e8a87090e23dc2108439085229ec5418e3f8692106271ece2714fe2e4c71d8d5f11a938ee04e809b07620ee41e28a7b14e61994719c0eb02c5389e5c98e27154e38cc71ace13150d38ce7198aa31c3e2aac7138aa70d76028404f88d50fa238d471cc8bf1c6f208c4794e359c4e387c3ab891a9b8b028404d8dc49c67387c55586bb1c5538c621788f69c5f1f9446a4e2d91aa1f9453b4e2b906623ca713ce1f1726198c71388eb11d21d5c714c7ef1239389e70f8aab0d760f7c5438e259a0e29ea711c09d0136046c710c3e102c1387e5c9808100fa1bac37a873a9c3b0ccc1b34e1b82ca1a5270cc4211c2f208c4844daf819236ba70ac0e50709384e04e809b07620efc1eb8a7f14e6046c33281609c23046c62d4e0f8cb63652706c3e701d60fa26efc1fb14e536be25f86189aa3376c4674c27847a30425c9cddf1aa22a2c6d78a971726309c5514e0b847a1ea2704c813083d381e3388c889c0b19544694e03950629fc1a784189c03028404f88bd11fe22e26ffc0a1013e24443f488bc984f309c5538dfd922236363f78c58984f19546c64b939aa236bc54b806100ba1c042ef869f0d762e4c53f8a8b184e2a9c6fdc6551bf31f7c4694c279122028404d808100fe01844f7866d1bb22a6c44688631bf22a7c3e987771bf6134461385149bf701fc02f801f0f1e2084467834f056d37e6431877f1bf21f443d98a77104a35ec6d34df98142026c28d84d30f621f6c53b4b9395161c245c94df790461e926b3c4eb15352e4e5c98a9b1bee2a9c32a84eb0142026c46988d70fa20f146b3851a9bef2e4c6f4ca9b1bb3028404d8b9d89d61fb4336851a9727218c5ce8b93154e37a46264b938caa2e4a5cec3b11bb229ec6fa8b9d154d37d61f18a73150e37ce32b8df183f61d2a6ecc3b106662a1c6ec8d409bdf03541b54de98fa229dc6f1c7771b93095c3d94daf9aa22a2c35d87530eae1ca454985c71bc62a9c47488e51bca2a6c6f48a7b1b5e2a6c3bb87d11b9229fc6f6c333118d372643180a101360f8453980d50c0637243d84de9994a29fc53b82570fa21ddc6d788630f6537963f688e49bc7379453d8de3150d1f763ee8a769bc735443948a931516171c3a986bb0796378a6f2cd510e522a4c54587530d76171c6f28a7f1bd6378e6f48de29bd70efc5434de98142027404d88d50fa2146c28e863b097e056c06486029bcb027404d8a871bca379c539811b02c1379e32c8d949bcb0ec41ee8de391ae19645394de180ba27bc08d812101e1377e6a8806100ba1c1c39487049aa3020403e873d0ea635426e9c68515162a3c54b86490b8a29cc68c8a7b068e374a6eec155029a031a6edc01b003a1e4a6d8c7d11b61376612b8a769baf028404d8081146601844f784f509a2145a5fbca3313de1e2c5fb4dbf813a026c1d883d702c229ca6a8ca8b151e36fc5538d510d76375c5398a8f0c9636126ebc64b013a026c0ad8dd5819236426dfc08100fa36fc3ab873c9b7f36fc4744dd39b6a29fa6e6c42111ed36fe6a88a8f15161c2435d809d013601744f78dbf0eae37346e98a7302b603d400e88e50142026c0408a3300c227bc26887ed09ea14526e9cdcd14f637463268d169b9f08f41b74dcd8b8a32941f18a7f14e637060818dc09b970c8c1464dc9897e371e26985149b7f020403e873c9aa3020403e873d01f22a2c54785c50e1235446e38aa69aa32a2c38487571b7e03e454785c51aa229cc6e0c64d0c51354653d809d013601744f78d5102260f8407a81629aa303e404e809b00fa28cc53f812d066602d40b183b11aa22a1a6dfc09d013601f45198dc11b7e2a9c652812b07c6) (ReplayFast.packedGroup 6 0x35863e987a4979b2aac5c980a1013a01740308707179a19fc3b84bcd8d7639b25bfc705179a2dfc4f786eb00c217942688de1152e1f7454586490b8a1fb438a80a10136350c3124b7f8e0a2f343758de1152e1fb45bf87890fba187c5c986bb119e35842a186b91d12393447f88e50e2a374a6b0ca8b13de01842688bff14f6028404d8d190a392ffe4f78a331ac12f366f08b7f0f121c145c9805d13de28cc03086bb15561c1c2ec88cf17fe2f346208e891c812ffe3c4805f00c2150c35c8e89082a39345ff88589bc31fb438280a1013627bc03086e10cfe146c28e84e509a1336620a88ce96ff1fb45bf87dd00ba018435d8cd9155623946f08917152e1c1c54387151a0e29ec7248a731c0319446f84de1953e2dfc66c8aab1546209c6d8c6bb11e533663ee87050142026c37286eb152e2a2c2e286490e2a3a1a5bfc7050142026c4f7806119b21e2c6d88dbb0dd613445bf8e010a2d36ee0308dba99b3018466c8dbb80ba19fc33c870699b31f7430f870513de018435d86e50dd62a5c68487151ba6233c2f284d11b3a1c143728a970fba1c543758a8b0b8a191c6164bbf985a1f1a5bfcaa314ee1f8468447dd951e1f74553866d0e0a2a3c2ef8b930fba2a9c31e84d30c7e27bc5198b7f02423a044678775177e2a7c5fb8cd91536239443587d10f6133665478b930fba2a9c38285df0c7e2dfc0908e250c7a3a0446786e5152e1bac5458e2314e6195c6f080f912062a1c0fd8cd9073e0e046dd8a7b079204ea740ce811d46310266cc07d00ba27bc519808100c2232c7228e97082e063a5bfcb930e0a2a3c3ee8aa71c4a177c31e84d30c7e1bac04e809b00fe01f402f805d13de28cc0308a7f150e121c2368e99120624445518cd911d61f445bf88cf0eea1ee474887b115352dfe05f8cf502c603d41a4834b16fe0084751c4b30d71336653f80f907620e4c53f8333067629ec54183e319b13a6653f8b930e0a2a3c2ef87dd154e18fc543846d11d20ec453f80f900fa28cc74c812507c634c453d4e9981f2020403080bf017a3a8c6be8a829c4b38943ee8aa7151e017403086630cd21c1a712caab1c4a29ec35d8d07150d3a5e74b88ce9c4b1c1474c86e1152e1f745538b93151e177c31f8e2500fa28cc7248a73024a33d42ef863f017a29fc04080611d4a11842398ea315053a962ef863f017a2aac53f807f00fa02040308a87090e07ec1de8ea3150610a42484ea39c9e107c4678e9f902e1ae274ccb930fba2a9c55580a1013a017403086bb0e0e39b43b84e25951e1f7455387050bbe2e4c35d8e250dc219a431f863d024237845438aab13de28cc6838a7b07be0d1c1c188cf17ee2efc25b82230f25389654787dd154e017403086bb1c4a1c1a74bcbbf096e364a712caab0cc62a1c7128e2991d238a44754e2587be38926f5c7770fae382a3eeca8f172601740308e991bd63a8c4698e970e0e1f7454d8e698cc239a274bcb930142027474b87050dc22a2c2ef8b930ec618fc543811b1d3d3a8e38285df1726191c31f811b14e6196c32c8e8f952e1b845454e4580fe017c4f78a331d1d37ae6f58e451d3937ae6f58a7f1726028404e805d00c238ec1e2870714e619ac3b84e4595561aec7228aa31bd623cc050809f104622ec43c882b153d3a5e33387709bd729fc38285df172601740308deb1d463a5c383876317553a5e5c98e9711ad3a8e53f8deb1d393a863bf886b1b913a7654d87dd11a93a6638286e5152e1bac54586551d3229fc6f588d69d331c1454785df17263a7474c863e9c031ee43e08e009d3319bc74c4e9f9bce29ca74eca8f02363a6674c8a729d37379c5434e998e0a1b9454b86eb151619546c24e978c8e39a274aca73023629fa722ce450c8e37e2749c817083d3a46431885f15361e2454f4e8f845a2efc15c4e8d88e60e4a744c07d00ba3a0e061818e988327bc5198c409d0301f402e834f06a6063a731c347119d391638285df1726359c722863f023629cc7318a8b0cb2234a731c7050dc22a5c32d88d29cc30d3c4674e459ace29fc6f588d49c271c1437286eb152e35d67028a8a99b301f4519812519ea02f420c47059726028404e809b00ba01846ba8cd915161c043828771122a39845518aa7150e1f7c7318a8f1bce235453983b1077e36fc0b18de114fd33666ba8b931c8a1bd454b8cd9154e384c55187df1d062a6c3bb88631d013a0e7348e83151d384e6ba8b931c263a247348a8e9d1708f41b54e899c261fac66c8aa71c8a1bd454b864f15261c2c2e68d750142026c743c6251c5b134c28d4e139aea38b47098e858142026c51980810a36147426584f49c2733645538a9b0faa384c5434e838c9e234a716ccd9154e38b45434e139c262352740c7b111a6134c3278e5f151d377e050809f10b621ac45d8843153d336672286f5152e33646ba8ddf193a2a8a6efcddf150d39fe1998e7d8b9a380e3bb88c69bbf380c2108e7d14fe11b447483b11bbe123a73ec8e907620f845398a7703f639de19184969c0724244118de515361f4c43188971bbf0c8c53b4cd99c8a35d45c989111546336454785d70c7a134c73c8de899b339dc72286f5152e2a4c3878a8712222a8c4818d750142027404d86bb0b9a1a540b28e031bbe134c317862501f21944539816102b6237c66c4ddf8142027404d85150a36))) (q (q (ReplayFast.packedGroup 6 0x26aa124c03104910136016804c8093024c024404b8126012a024c0370091012e01b804a811f279c04740198032023a00bc017011d005600a808e8043299c0104a4394a6008251fca4f004128ee5258020946f290c0104a3394de0082518ca5b0041278e535802093bf298c01049dd947e00824edca370041276652f802093a328ec01049cd948e00824e0ca57004126fe5198020937728c40104085810a0082041c0830041011602280208087010c010403f807e008201ac035004126ae4f18020810f021c01040418082008202dc9ab00b500364d5800c933b26ac4ce4991935626424bec9ab12f924f64d5893c92bf26ac4af407b93a201ea497c9d1125d26964e889c09277274449d495d93a225724a2c9d9128924c64ec8930925b276449649a393b226fa4ccc9d9133125264ed89489253276c49449a193b627324cfc9db134925e64ed897892b3276c4ac493993b624e24c4c9df1375261e4ef898892a327744a8497f93ba261a4b0c9dd12fd254e4ee8960868b268c1a24951933e0d124a4c9a1068901ee4a9807a928b254403d405b9292016a4a1c94300b524c64a2805a801b24c4006492f925e0032496c92d001924a6494800c98071e446014c07876e301a675c01919d52fae01c8bea97cf00ec5f340c581860312727c5e71c9d389633c8e2499fb0d4467e4c938efe324a75ec0451d793b2e1a88eca98ff0d2463f4c278fae309a678c78d19e13d2e3278cda821b00e40864327812e0c9a0fec09503f907fe04a81fe81b7009c06d4325812e0c92120c0290481042e01c810a84c300ec130425f8076097a131c03b04c5137601e84dc89bf00f426f44c78056131a2d6c0990b59012601280488b5f02642d7404b804a012a06cc02701b1092616a82489c4719c47114ce78066339a67ac04119e913d602284f48b8302842e040ef805e03ba079c02f01e503c601780f081eb00bc07a432b813e0caa196c09f06590cbe04f832e840b02741024209813a0822026c03f0099082e04e820a980b0b046024bf9808a2fe2092c0410249049e0208126825701040954129808204a2139c04304e509b6021826c825b010409640f7805e03da125c0310495081e04e820684e3010c138426f808609ba268c03309a109160188244848f00c41234f03805e3c0a73ac5691ce9116e019845a9e930e5c1c9824d118a34d43e64f4791860cf412087a69e8b07ec1e484909e8706fc3838f4180da117a79fc64f11ad3cf62a0881e9e7713cc3e74f39916e165c45f4cb7996e1f2a79bc5410f12220c40c4f358a821692799c3b717b53cc627586670a253cbe40786b69e5b196c0e84f2b8ca6235a794c2a506293c9e0d984189e4b078420c4f23908a211c0374f219762242278fc2ad082d252e4a5807a9e3b0b6415c4f1b8dae110447b4f1983520da24a3c05b13a2251a78bc71d1e2b17343124f1391821e92788c6c116712496492800c9e1f0ec446a49e993d2105a786c2ef05da0e42785c2b3082d3c264628db49e0f218c44b4f05904a2cfa781c0b7035e03d2124c21f04913c062d38e2c9dff089c11284169dfb1d1c44e4efb8d8223ca77cc6bb0e953bde0818ab69deb108447a4ef385aa105a778c309083d3bbe12d87830f653bb62dc876a9dd70ad420b4ee987722352773c4bf0f513b96271863c9dc7177c4674ee189a63b6a76fc65303a13b765c088d29db7169c28a4ed98522107a76bc83311e93b5641988969da7173459c4d518b6a145a429c41f082e06c45e5485190a201b442940c5818a35424d8c9dd13613b463d387ad0ef6131a767c7e11b653b3619d847307f53b2e13483ae9d9301ac03488549d8f1764375890b19f63b1635882e503622fc40374ec38d761bac3a5870b15d93b0627487ca8907078c0f38c088903120c04484809b471e346d14ebf91861ec2621c323188536de1a788cf082e107423f8db69d7b11fc5fc4ebb8dfe1bf40374eb98df21bec03747138e261d3c2c086249d6f01ac036845699a70f8408d8cd302c2141475a4cd3836a081c0ed81d919a618fa75ac6410c8623341d48cc907553ace0f384849d6319246d64eaf8faa2352756c38306fe06ec0784eab963a10a45974cab808632aa754c5d719f23a9e01780330c313a9648388bf037e3a8e16e84569d330cd41998afa9d2f175c33186169d13078c3224e858d661ad425c85469d031ddc3bc8b6a929727744a54e75895a151a736c67916b9390601781bb193d384e01780330c3537d654d8d0b15562dfc55387dd0e0a1aec7098a970dc22a2c3258df511a5384e6858b7f154e2a6c3ee86bb0c9e234c5558aa71beb1f443ef8e751545342e5bf87dd0c3e1c14050809b0d761b943758a9717022a2c2e28df50fa21c5468585fc9beb2dfc7098aa69a3301ec085895113b2259a65ec33506cd2dfe65e87dd0e0a2dfc37586e5152e1aec54585c50c921c543128e531b8d32f65bf87050dd62a2c35d8cbd1a3229ea65ec7dd16fe1c143758a8b0dca2a5c38a86bb0b8a192404e809b0bfe18a43a58df5019204c407c815914e52f360988d9096ff2f3433c8cbd15461f745bf8bcd0c3e38963f78e849ba720ac4794dbb8646227265ec7dd16fe2a6c5558bcd1b76187c6e98777106632f46e38de1897e1e9265ecb7f15361f745e68dbb0c3e32f46e9c7d11d09371e050809b1b8d) (ReplayFast.packedGroup 6 0x1df43bd85cd11a20fb452d90130d861afc3128629201200f44f08fdb0902408655a901f8cfa40761f088e887df17341f78ac913f228f453c8af91d864064463862906620cec07c8ae307520ec46518ae7020207ec3a7871309221254212831912961d2c2ad81ab1a3540662338ae69d8729e451e8a7b13f227ec2e688c30ef61df43bc8af315ce119c31290190d763b0c75d86930e921a540fc82bf0aa2406e0ba8bbaa03329e451e89f91216241c210882310860fec1fc8af502e605d476789290b160bdc4a743ef8b9a0cd41f79017918e405651c89f5066a17ac3bd877d159e119c21183fb1e8a05b40ba8aad178619f44ab88e901b640461d8836887df0cd42e688d107de404446390138efa1dec3bb85cd0c4a18a434a869313c205d47f65011866a173446386bb202240327edc3cd01fa3f6c65e50118efa1dec11e83350b9a23443128629007a2784485842106da32f41fd80a5076a0f340b9892512c6042a1f7c3350b9a0fbc463500f92b2250a1f7c3ef201b296c59a43ef8efa1dec11e83350b9a17ac806869502da05d41f7836d197a009c1d883cd11d2036c33e8957146a2f0a806c6bb14b608f44858421197a0ec41e688e90cfa2ad2805c6791bc9402604c80950e9d401e56b8fe715dd40163bc88c6a00719e44744ffd8d2a3ff43494a939526006400a80171381400619a88c69faf31dc2e286bd0d26161c7f54a919fae3f345488b19162628045228ae5162e2c5435e85c70c9217f46c886950d26130c06b80cf1ff93ffe7ec81769ffb18943148ff30396231c0bb83371ff724a44b64ff9838e02b40cc81769fef20bc1684ff587c2239a548cfcd15222ba45648aef13f228f453c8aed15d61af42e386490bfa1a5434984c5098605b40ba86250b0e3fcc463834112523fb44de89430fae14c44178a3a9fe71ddc3be8fec95232a447f2cad11fbf296c5924a91866a2a442e38fdf15ae29d44fa8a3915a61af432488c70bfa1ddc3ce8ad91fca3f8a7f7c35104dd3f7e7ef8fef1fe3296c5934fef8c923f9e52d8b2a9fbf08f42e38fcd1fce3fbc5b48a95142a296419a88c70eee1dec3be8b611fbe3f961d88fe49fbf0cd41b58cbd01ae033c210842b1252242c4a186bb1fbd3fae3be877b0eee00f46c880cf1fd53fbe35e85c7066a231c6118d910d261ddc3bd877d019e18947f6c03d0b0e3fae26f8fe9801a26da7f3c23d0b8e2d245288a8d141a0cd44638fe30eee0ec45a58fe58fda239a548cb5515aa2d1c54883b1079a315c55d4a918b8a08f43248a9114aa28447f1c335118e0dac65e877b0efa035c067842b1786346c7f0c6cf1fbf13142fe4fdd8a6224a44de4fd79f9a3f5a7edc42b17753f5e5c08fd7168628945b38adf14d22d745908af70d7a171c19a8a5b118e17fc3bd877d0d2a1d2c053819b01aa2f0c0b9897103f93f5e7eb8b1916263f545664fd992d62e8a7ebc8d71fae2b5c5688ac915a62b5419a85cd0d7a231c2fe879511a53f5e1e78ae915de3f563f18e049fa72e8c4c485309fa3235c7e7cfcf07aa0f2c5644fcf959e0f3c5734a5b8846296a7e6cfcd16aa1c745a44fcd8e1e1c545a34fcb854e20727e4cb670d822d727e3c5950b3e146a7e2cf9f096e19027e1c4631f8310a42474fbf959e3ef63f08b309f770ad44294fb991ae23543f18fb795ae193c5694fb58b5616a44a04d3995ae2b3c69c8aac8a0f141c28688b8878b0f1456583d915610f161e283c315593ece4158b089f63020403e873a9f5f0c34188822e9f5b099c3e74fab856a3c8c40d4fa99e4620627d3c08d0b363e964108a47056d3e8e3f587c69f43167c2cd84bc9f3f01140208640825707940954f9d83f61d32695c77f1a553e6e5b186c116b13e66233847315f93e5e42e87fc9f2b07840c74f939d0233fa7c8c7790f493e3e419882b16e53e362d1888d1f17022439e4f89806200bc1c147398f220d2c46747378e72022c39b4f87810e020c39e4f85914e22b440c4f838bb63e063c788ce9eff07940934f5d899614527aacf5d1ea93df60f2812c9ef71e2c3e34f798696233c111837e9eef0e041c3834b04893dd67b98acb077a2ab27b9c3d307762ac27b8c5d90c2e18540768e75031e1ada7b7c6510e953db65378ae29ebb3d745a4865315793dae3c7879100413da67b387030c293d9e30c81bd0c293d961a68f638bba233a7b0c12107513d7e169881a9ebb193c32d8ab89eb7279c3278a309eb3270436089e69eaf12b42668cd294cf006c1a68a669eab2d9c5a8865115893d4e5778aeb0c9e2bda7a8c3590082010c1d64f4f80d6063a7a6c031005e0e1a7a3c04500861f3a675c77704ae231c3da86230729334e40c8a4710b1328e55783e115c529be11e8c1494d71f4c56c4a6781ca298e1c1838105c2091252fc6791cdd296e19a83c714af08f41b34a538cf623ac2eb811b19a6328a527c4630776123a525c5430979291e40c82d91041290e0fd83d3092d28fe19d846307762f6251dc23b182128de1998f4694671e2c675402194460082518ca0f148528ae5058a3e943f281c51d4a1393fe28da4f7ca2b1465279e50b8a3093c7289c4f149df943e277a4eec9fb13b9276e4f989da93b3286c4ec49d193ee27424e6ca031399270650989c0811f27bc04749bf93de26fa4ddc9ed137500fe016803e806b279401a49ab8046)) (q (ReplayFast.packedGroup 6 0x2b3a2b2c1031559148685d833508ce108c7ec848f07f60fe465e836900f2029c108817912da25bc49489991262130c19386cf0a4220d42d58564a17b171446350a1a1422b3c1d883c918ae2ab2850c9f714ee42ec8508cbd0842242c48486f11762327c56d8da715b942ee19a842d2173035c1b450a1947227d453a83350d122b3c23384231fb20da41fd83f900f2033c108817912de26344988d5d05413f6619a846708460fec1fc8369091e029c0bc82eb1fb13f9616890a11fca429a85bc019002a010a853cae120de2df27f2d0a71fc942b641a85ab112907f60fe874ca14f429c85690b5879e42ce1e38b32a16308f43f08da6a15b42b485350af847a1eb2856c6eb121642ae21090a9847a32f2853c6eb121610842ec833515be3f3c1b488d70192191c30b50a185a242847ed50a596f6218c5b85035866a119c81a50a1a1423f92762c90b120e3b1435950a187da428476350a38b3639d2850c6eb1216241c17283ed00ba115a763c6eb1216241c17285d91c263b1c80881bb00de2fc435b80b71f2940462ec86eb18bb19e430b43ef81924042168cc5d07de2ba45648aef05a23f5457b42d195de2ba41688647192e0fda168cae915de0b4457643f78c8e195c47288e919461fb419d8af115ce0fce12b8d4085a31c3c53c8a3d13f242841a183410d7a171c2fe86950d261d2426184c507ee05b41f9857f1786271468d85af047620dc18f82d0a1431c3c51e89f91fbb1af42e388c70bfa1dec3be87790d2a1a4c3a484c502ea15fc7ee509f96ce42768378ad6a13721e43e343ef87de3b0a84ccb2b147e2c1284bc6471bc942565b0886316c94226210890a9fc708f47f150078d7a385e2e38d1487df31741f790072112385a849c6d30d9e249a827c335209d42461e7908f8caa235a846c36b211723042fa87a8a11341bc803508386a6233a70bce17168a2d7c38786bd0b8e28a453683352105421e5d180ad1249385e19a8e17168628945348b5d210b171c35e870f2107231c68a86950d2605b4840c17502e6129c52d87790efa24940068973138607f43a685510afe14c283ec5c90b962f0a70bca5b1c2e41ee1d890238cda23a270bc23d197a10848118e170fa23162811c66d2045385e70b87a6a00f2b4456a85c70d7a1c3c8038adf0caa17fc46b81d10e9603241d88b89155a07ac337811b02b9401e56a8ad10d7a171c8038ace9a2b195c68a50078e1e28e44fa83350c3e119c21188c707f60fe43498f4502ea05cc10d84a7155a2494338896311d20434746c3b107c20e4c5654c5da00e0fbc62e8ac915f22b9c2338e8d15ee41b63f18e649d1b198c47483b11d1a07ec6518ea9991e095c6f28af09d1b198c47483b114f61254248832308423aa457a4d398baa24a262ec3ef18ba41bc69c49d7940e2a1c597890912161bfc5d848419082016c4eb4d3994b634e43e89077166534e669c8a5b1666296c59686631bc934e652d8b330eee08f419a85d70cc641ec4744c5d98ba0cd42f583ef15aa2b6c567846708460fec1fc8f4502da05d455686651a722b7c7e788d50faa1f4456c878920ad34e65568423066a23a41d883e1091e32f41b48acb058e3c3411b80db054226344ad4c5d87de317453b8ad51a721f4483b8adf0faa2b643308e69186a415c0f2878b0f1a1cec83689d09a7341f456f866311d234e46f28ad89a730ec43318779147227d419a85d710d630a42ea85d320d234ac3d8823709a62494320898101f23a341d88acb04be0f841768acf084634e283ec7790bae41f456c907f11a6196c556811b186941fe5c488d4a0fb21ac46986470cb62ab43d888d509a62e7c5c44c5d98ba0fba83dc3b120d131768378c5d0fa241dc83cca5b166541de33188e4a0eb2a6452e894098bb41bc52d9075076231745995075847a1de419a85d720d2198c5995073978626b426350718fc62352837c7e320a541b67e38115009941ae11e90698f5236bc1b550678bae1994832c11b0c7d418e3c290618ba6231a82fc25504a22e9282ec42306d1416e2d388baa0b3349c141848ea0af39a461a8cad0b46079439d50558646123a829c3cf11a9414608d83a8a09f10ac826c23906cd412e1918a42a0930c8c44d50479372346a822cd0307f1410e81d8b04a08306fc380503f88e60ed481ec257191d40ee7cc8c8ea0730c8c1e3848ea06f0ed45ec503588460da41fd8f450922066405381c502f2036c814c95912d92a464ab80da87df0fb454883ef205140ce7f88ae0a05340a45648af71ea63532818c8cb075140be19a902d8b9a231a814d02915be40ae7e78fb8a053296c5998ff1879e3ee21f7cfcd07de2b4c7f88aea87df0fbc56a8aed14b62ca2813c0db125a256a80bc7e911cd0fbe80b83eea04b380c5b850178c8e173480b8aef0ca22abc6f28af10eee40746a58ae2a02f191c2e683351d86405c19a8a5b118e408e3bb8de516593f9e47483e115693b0e7f38ad687df401c1f78ec3202b2be47edd00d15c13b0e23085cd1fb62b244fc8a3d14f23b0c463862506820d0c80a8929137a408c34987490d2a161c2a8816d128614c47fb8ae6a04727e451e9015125229e436186bf12862b9c7fb8efd15e5405626c900b15e13fde11d8425063a0a5c7fb4efd8d76242c48384211046210c57a87e106463bf42494fdb8b9a0cd44639015047a) (q (ReplayFast.packedGroup 6 0x177c86d5117885243da88aca7b002a006400b89dca2272bbc368911198d62b9a887d08f15dd44266478ae29f9304c43a543f787ee0b44889910f079a0f3c1da83f705a23f245aa8b0516ce2af480f91109f93443c1e683b507ee0b448848fc921da2c0c80f8aba9f93443c1e782d107ee3f22788c6d11e213f267e48e30a21f0fdc168910f22272b5c8768ad4a2232cec3638e30a21f29bc168510d8bae1862516c5311386016c516800ca2130bdc59c90ed8d8238c2854c1cb015a05e2316c7770fae1ea21fbd0ed0d120b441fb8ad70c5a42a454a8a15066a10bc71888f50ac6413c36ec4a3033e0fea316c4671655128e36e8931139d0fde876868905a20fdc2518ad10c5a0ec47e7900315bd408600b89d08c5b27d453a8335085e3c6c65e83691c620fec1fc82c30422029c36a89471262263c4b781791aaa01dc15044a3866a10bc3168a6f07620ed41e783c7079a40841fd83f90d120cd42178e311e3623d436a82c52212292447486470cfa04f480489f1128624c44ac896f094544265128aa51286256411e836d014e036a881c01713c5408638a9021027a23a2810cb0d22062b12316ca6f078e2c92251d0f501b605e41b681cb046618b431484a31251403e80780da87ef119c1fb8ace816318b431280b102150fde87682d114de0fdc88483cd20423e62885c7ef161540862339020a213119c59243f785a243b453783cd079e0fda883c86b16dd0fde5528a2508ea0cd42178e311e3623d436a823d1aaa20fc4988d1b12b625fc1b680db000e029c1fb5105847a0db40648616a2071c2438a906716a104f6331867d157100963fc82a08003009c0128001027943ee08d815ea1eb17440568628a1db0b4417b8ad714de42a61e38b2aa1130f3c854505b81ae0db280cc5df0ce2419277ec33521760da406781789d531c943144ea58e4a18921fbc2a107fd0bde3688e3085a30fb416882f7159229ec57c83f715d23b1c57b8e19a0da2b9a1fbcaf915de2b247ea8af720320fdc1d88ae707a6315c55743f7a1f62b9c70c8aeb07ee3aa455781fb0e9642242484e198c92171487a90fb15ce29e451e89f907da18942698e1910b63a9411a823b20b62bd4191886910be123c24a8af3084e07cc77e8fb50e91416e53d89fb21da242448386bb17a21d2416e905aa1db29e451e8a7b13f227ec4118843193e2bcc0cb87791aba1e944638d1b098643b2752c85b15ce3a9457a83231b4e218c1448af315e20934880c7890f9d38662e2862515ce29e451e89f907da386457a8ea5046a08ec8808909120e108435d8491091e1d2475881f303f20c642c084c51281440653c8a3d14f627e44fd88231086327c57981970ef235743fe8d1b0f4a231c24e90ed86862f0a70cc3231c323b3a752cea5120e208c42190ec9d4b29ec4fd86bb0de21d2464f85a712121fbc7524ea9991619c47548ae2a1f729ec4fd87090e2a2bac2ef8ec50de22b9c87d8aaf03f629ec4fd849509220c8c2108af5193e242287fcaf510c62bc287ecaf310be2bd287dc5df191619c4571863f067643e607c8392a1eb1f843eb8af515e236346538ae715d6191c3428715155e07ec3a590f521131aec84450f783f6124287ac7d10922123c0fd827f155e323c7fa8ae29fab2bbc7ea8ac8a1e71fac65650f189d61912877c77d0ef62492876ce5915e543ae38a8dbc85ef0bdc7614fdb96ca217c5b142f785ee3f6a874c46721b1439e8498d1521cb17242e58924a1c719b431f50e18b8a36d2260c94b1746253c4948d1b212613027f2c225056d0bde7f282f705a1437e06b80cf1a36250c5e190dd92720944024828aa1b3108c7a24c8b8ce2407217bc2f7191643647e78adea1b7046c86a50d999160bdc85a50d78bbe434c13486450e6642da86ac66f09d61902869c26909e642da868c093012e0a3a17dc3fb02ca1aca178c2f105f60a22867c94b1746346c84984c50c09322e17b86891fb2322a866c5cb019e17fa260c5c9098217f2865c5df2193046c860c66f0c7d3f667ec908f16653f6682790bb066a30e42338423133e123c1fd83f9197a0da418c82830422033c702817914d226364b6896f125226344cc82a09917322c56742f785ee3f641da83c7079a4302863ca7f14e6388c54750c58c923642860d0c115f9430e3368de4a1832ad43428fe6a17f218c5964c1782f2305c15050ab965e217c59850a18ef22d327ecc2f721560bdc52d890b12122dfc7ec50878d0a379283dc66d0a393f6641186f1140e2ec464f8b2f16621de411e87e10f4d26662e483db8f0a231a17bc2f70e2a2b4c83d83da8b171e44155881a87b727dc53b868914ea27d451c82f70e361c2438a8ad30bbe3b145e882bf13310bde51c89f514ea0cd41ed8acf08ce108c1fd83f91e8a0bdc5568c8b07623f6447486470ce22b4c2e288c70c4a18a410d858b094a421a645c42308ce28e44fa8a750d1232f44cf823f0a410f6e1ed847719162b3c7ecc3b1066a108c1e483fb155a072c47486470ce236f45694c8b87b611dc567899f884610ae0f9849087b727dc53b88d1066a1a247ec8057057e10ac5e88907047e32f41b683b1019e035455683db21421f4464543db87fe0fe40bc847308ce25b44cf83daa143208c1608297112e2b6c4218adc9fb342843e88fd90762239a7ecca3913ea29d434489998a42) (ReplayFast.packedGroup 6 0xfe41fd8a3913ea29d41f686891c422b4c29083b31cde2b2a290c3350846119c1fc8cbd133e0b0c2904e6f8d0a0f8408d91191d6a2b642698e789c43108c19a86490b8a189487a8dbd118e12940e5821b124a24a44b1896d02160ecc77e458f8bd602c44ae8ae1159e28e44fa833507da43a4556858f15aa39bc7108aca9cdf0cd4211846707f605d40b683f90766350465e836905e6084c161902e9c4329dc1f0878514a62b6473e8ad28b1f43a4556867d066a108c23383fb02ca17ac34485d90dd640d435b86b30c2e18541d984ad0b36037c73a8acb227e2742058c95d05a2163c058900c985f19c447549458b8a189213dc7ed195902c648880b103fa454c19a8b2516522814524908484670f843c241fd94b62cc2058c689227608cc8a98335164a2ad405887090e2a2c9c2ef90190ce218fc7cc8afd01f20ed41c940b1956a0cd405881fd076225141d88a49140a09ec3c285a9165a32c43bb8e7904a2231c2e285c921ca26364d984dc928b2ad44318b2d0f0b1a1473741fd83fa413c5248a85140a0cd44c68afd207e0e4c1c88b2d01f2093460d8b270c923f8a0fec1fd156911d608d86711c4107f64318b2d0d0a1fb461788eb049a0f846478afc81632ad45248a85140a0cd41f6846108ee11cc23a8f9907c207f405887850b522e8c34288eb0fda2cb4658877704a243944634785956a09ee34288eb0fa21fb444d8b2d04f632c2058cab514922a145438a0710ce218c4a28933165a259c4db8785164e19242e29137016107f67cc847508ee29245428a05066a413c85d81fd10ce263655a83e114922a14502868511d61f443f68b2d047a1ddc8568e7906d61ea424d90de83fb2e8c4a2909312ea07f2119c335168229945108b3108ce108c1e3899f091e0da465e83fb07f2413c18c80a70466263477e513b866a0f34874913b1649451e1a98351143d3ef63368baa8b1f0cd42f591470b1e29b45148b5f166a119c21183c7197a0da482783f907f643a4247823302da05d418c902e8b1f17ac4ae82d112223ef48a6858f22a7119c81cc4232071163e2f58911229a0cd41f68b29156a454c7cc8afd076a0e4c1c8903f209e03e4126824f0b1e2cb2617c85b10be1f243c48b2e8b1f1c3c5248a85140a1fb461a8b270b9a231c31087750b1e30ba8a9c3e1150e297c5298b2d1cfa2c9a8a6c33516b629945108b3108ce108c1e38491091e0da465e83fb07f2413c0fc8319014e08cc817c0db12ae25fc5e1906305413ef6168895d122204bc8748a87166201347de886322a64532809c3e514bd3ef687483cd11a20cd433c8fbd0fa21fb48ab4fbda1d22cc41e683351f7a40bc411901322af2cb411e8777118e170c834502f912a169c28e84bf215d404e8748b290e1e0f3411e8da7197a2cbc2108789121a415c35d8b270ca2404c817515392222cc4503885b10be218c8a98b2ea2ab164c2e05153965a297c8a8c78911be1f241cd8269119e3e0c2ee8042a28f17ac3449147228a2cd28a3c5d90d1225742f5833505a22444375914516621f848a38ab50cfa185c30a80c9097e08f41b68421121a208c8575147866a19e41e686eb0bb2451a8a7cf950d6d45361f28a5f1659452e88e8e96a16710841b4509f81923172848ce97223a33ea840c5990a8d3f6689886b0976f0bdc568495d85a22574477891a92bb427c4ae908115be42cc4ae9081168629a45128adf066a42ec7ec909116ba171c35e9007176e231a7ecc95d21023f628a4c7750f653f6656f8b430d123f627f1c5c51fc544ee06a8e8aa10341bc56886551fa141e62f3908292bb257483c8ade976f1a5484086928c431b0c89d458f8b9a11cc1c8839304a6188408381091f6a163c35f869303fa129c5db458f924e346c5d18bc310ce149c2c750a78ef22dd24aed0a71e5a17ac168906f15aa2574448891ea25b167c39d495d866a2b3c7e784670846349c1fd83f9091e0da4163816d02ea0bac19380db12ba266a82cc42320b1429e853912d0bd61a2456f91451665451e30b80c91d1545161e39034a28703e461a514188e62f6a896c6890bd60fb4796906f155a4504569912d171240d4567512d8dd61764332861701be03a430a8e1320ce1ccc08d8641095644b402251419e962b3a89fc351227b1e444674d6f884235ba89dc16d0d2944e634a85550d3544de46384a509bd331e1268cc6a26b07840635133a23a1ada898c1e10d6d07f67da81fca25f25144ba512d9f2a0d4435b88cf0f2239d2895c74f0ab61d2a894c26b0f9d449e28f8818a24709941d3511d835e02dc0775113835e186a78cc3351e3142463878ad5167242445ae4f19885a3c627a8cfb50e9d31e604c80950ea11e162ef811b07520eb4765835304d63d4486b84f118a50fde323865517022b142ef906485a30b441fb878515de2bb436091108f0b0fdc168911315d229e451e89f915de2b24344911d22221b5436b912315c60cec2398431124e346c4b4897f18f20f041c98c8f01fe03ec854824f04a60fec2008bc3174623c4150878510e214a43fe4c79867611cc2188aaf0cfa31e2218c43111ea0b141fc4c7988e61b5c36a8a7913f2346c4b488e906760ec41c98ae7215231e2892d0a91d99448e574901f155e400c1d8911f15cd448641f8a3aa23f119c88b511d87ee386657b8e191591446e7328ae6a233))))) (q (q (q (ReplayFast.packedGroup 6 0x470e229845500dd304e484890708a6115460951c1889e114475d806f0aee241a8dfcec70dd6242c483844f08a215dc03751bd8d7a34528ddc1850d6d2eae2e2864d175546e62df851aa36f12ac27a51b585b210728d9c41905ae107a8d8c1d50ed546be1798213053d46b671f841d06163c728d5c439078e08f48d1517f8eea23248bf87a48b0b1f8441983230b0a22728d4c7e11f21469e21e81f5092d46961c9918908d6252a2c2c83322121614767510991ea23cc21e843b0ab644228d1c7a72343230c1b351698dea241c48582e522d201bc2b9919f8ed21dcc0ed8204a2d306dc0dd9168a33b0f7c60f83a7016a11fc093519b87be0f747aa51998aa6131a8cbca97002e00544f34bb9846e2ee284dc7892135465621f883f11e9464e3be8337118d46461ef83a694a7218c3e98777106630443d28c471962294c47988f5226e225c165820f0abe0bb40d58927128e26544bd8325175a09028c7c42f06d146360ee8124a3171e2c3c689dea3130e4c17c8394978f1dfc5e34fa591963e928c3c4cf1d85461600b80190081460e43c87c8a30300bc019861ca2ff12fc30a517d8cfe45ee48b8c9ca2f316fc3b95177922a241a8bac5c70d2945ce05a80eea2e316fc3b44e7d922a242a0fec1fd22d639f28b7c21105860a820e8c65903a145ae8b581fca2db1f6c43191369c433884561516b907629bc1e38b3092a71c945a842d182ea05b406d41fd82d60b440fe8ae1066a2b3c21189530d0619d45568ad1192f0f246824953959e108c233833507f6244c3a08c9706d212448b580c90336029c0e28ad3201a2b4406a8aad03fe322c4b88acb12a604341c9516b95ba2b3c2118467066a0fec1fc89130e820da465e8491091e03240cd821103d6071418d916915a2171406a88c7155a07fc3bb901d12e22b2c4b082611a8145a648986f50c3a1dcc28488e4a2cf171480251658b8e40128b1c5c515a1458651f8b0aa2bf06dc8aec2e508ad456e2ec86e10c2d275e3f09159161107f6168816b03fa2dec8a98b3483fb19fc0fe9153140e244c5c9823d0fc2275c7f38afd076a456465e8b2f08423c8437d890a93af07f48a987e1047a244c19a83cd22b232f41b5842101aa275c5925159847a369a8abc5c718510b461688adf15ba3f3c5cd51518c96234a8a6c7310e5e42da8a2c23d051544de04c80971135434611e90d097272e4c89b513b805e00cc50586f50c392e4e04e80a117261dca806c6f51c5f175c30b42d1a16a0b445bc900d16650b4685a8e2f216a2cc423382d11cc944de04e80a10ee144be73c8b3ca2471bd4485511b807a00e431551199bd62db2884c5ad220b016c4e550ed8d361a4c0ba816d0d8a2eea82dc335085a416a5e2cbc51a35437e2628835215d42163bc9059904a1e92827c55f177540fe36285fca01b119c7e4c42320a935165968e69164d2eae06a86008867199c5d542d196f24164598416b85a202c40b5900d1a8a2bbc2198ac89f6b1fa44754d7b87a6447a219cae718d61b0457686d115d2176436a86bb085223d4219846714f227e43f786790c2a355441f84bf15e6249c7da8d7b15e21f5c3bb862d0f6609d413b848e9af71fbc43c8d7a9f6b119c53c8a3d10b635ec578887510ee18b45d181f309220a042494d7b93f6297c3c487c907624544126910888671b5c21988f69ae70d448914d4585a205ac477891c979b2f346de4a53996220cc6bd8c108b1f1b44715428d9b223f246de416b81622bbc1688af9201a244457a816b0e121c3c38a8aed15d6177c336863d09a613ac73c8af082d72b245738aef02d60a320b7c6bb1a8905ae57383bb15c60ec45778467064640d45578a79147a27e434287850b1e2bc4431902f1cf21ddc8568cb11d9e226c13b8255106e16a4316849b02de2ba40b581f30926109c68d907d1ae62f0a0b5c5a904aa3ed482f842702d60d0c1fd416f95ce29e451e8a7b13f22bbc1f685eb14a6131c57589ad12962f0c0f9816f020a074a146c46715920c8c24a81f3091e10942139035155e29e451e89f9207e1f8444d85ab1f6a249c49b8049051a094c12a8ca30f0a2bc281fca79147a27e4564886910ce2e8c29089270fc220d444e503587a607ec24a502f8f0609443d9500d81622bdc56487e30162446c5644fe383f6036a7eec5c70bf93b0e2eb86610c293ad6052810c976f199430b495d8bb21bac30b40b181623b0a17bd12f03fd009610d8024816302c417b8bb705ee02c4477895d05a20fb475a90ed10762b7422c8acf15aa17642f589f714ee10bc19a903507620f2471888f507f60fe455686bb10460594148867d0c2e185447580c901d222c41b6823105ce01bc77ec5690d6d3ad617b8467159d39f62178ed715b90bde0588e7d05ee43b48a28b249cfb02c473e895c9d1b175c2ec8fcc9cfb17ac21783351c4243b48a28ab5165238c433e85d90d764412737c7ef11d538861e68a6e933f173c312483b885e3b5a18fc31f1076225a2c7c7d111d5148604c8fb48163257419a82d101622b8456784670b1e2b4429087090e1e1c5456a8ad30bbe43645568671203218fc56580f907660e4a290cacf0846119c4888add147227d419a83fb07f243a4556852115aa171c35e817502e6231c349821b094e24944b18fdd0eee192456c810d1d1a1e12290cacf08ce43a455683350846) (ReplayFast.packedGroup 6 0xbc927c6eb249b176430d49a79262269a925cb9b00414806019802d0fa24802924c64b11ad491e0078013002228ac33b913aa48b198c753c5d71d4d490e239833b17b5490634289f2a47b004c008800f145619d489d523793fe48dc91e523f8db223ca91ec0130022003c91dc8d50fc627420fec35b03f9384e0098011001e1b4470985d9145548e624e852e888724c44d38442a46f05641d883b91f1227ea91ac0130022003c35d86e51b3627020d1c4950346123a919c5590ab636b2918d1fb092206940d08d90a3f706ac1b8c1a71b2105660ac80110026003c8fd8a1e82b3004c008800f02b200841b88b9b13c547ee0098011001e0dc44f183cb077e47ea914c2b31035384e0098011001e1aec3688e13145504d60f580f9005e00b4323813502b627ca0acc1590762004c008800f06e2278c4668033005e235491487d10c8e48c430c8a0b0caa16fc50b5231806600b4323851ca45748ac479522f8bf60daa916c87921e548ae46387990bf948a60098011001e0dc4912c8d713c505660088013001e0564515922506e2278c4668d131d4d47ae49b804882b30044007801302b247ac4ee522580260044007837113c61f8c4fb51eb80260044007837113c600cc01691eb11ae235432386550fa2285c900c5bf0a3947ae0098011001e0dc44f183cf13ed3d360f38a0383c2106a0acc349068e3d3421091eb02b109fe0f5849082b3004c008800f06e2278c4ff8a03066200bc0168a07077e323c1c98491091e03e40f5815913b6274409a827f11b547ae1a389ff069211cc5014371a3d627ec1a483711e9a4894900806500c6244422e5201a402489600780110026287c0098011001e008491289f6a44f41f44bb8240a44b47ac4fd834713fe0dc47a683491406118c21092238776415290ec39323b7093407c8c1a86e30dc433691daa42b232c905c7c70f96220413651dba3b6482c8f589fb140e004c008800f13a20d1c4ff83491406118c1d8833117b148066c68370a3b747ac4fd83491406281c0098011001e23948ed8913122e27bc01091e588523b5a8edc37123b6282c4728a07002600440078a1723fe24448f289eea3d70dc40098011001e48544f7921d1222244c8f589f30ce24804031802f005a058c0af8119040d48863bd877d178547ae1b891db1416035400780110026281c1e4833123d548761b8921d18b1487e35d890aa43b1f44007801100260dc433687ed0fde23a44e889d9004208f41d8837123b6282c198836b01aa27cc1f08a0713fe0c8c90dc257051148560098011001e484490a5219802600440078917140e485e5d780209e0f0c8c78350fb805e00b487d521586e248541d88c4ca42b0cc40098011001e2744503823d241b10e41b351eb9d1627428f4c43906d145063f792129faf1dbc46e876a86e300440078013228227747eb920d141647ac4ed80d523d20cc41b4800f0022004c1b889ef2282277421c8a1ea42719fc47251eb8022003c0098fd706e227bc34191eb11ca48463f7920580421fb490251eb8022003c009914113ba0dc44f78a07087227447eb91e9122e008441991f4a2830dc48a091eb13e54506507834713fe0d2450191e906624502907c323149d483646686751d4d482e3f68a1aa3d30dc40328063076248244fd834923d1482650383c713ed481652989d886e33f5c489837118e547f62e28dc0a3eb08f43f091a286e30ec4008800f00263f5c48991f512160dc44ee83310842295c4e851f59fae244c50780130022003c37a8a0b0cfe37948fe89d89fd7095c6584fd7941e23340318033005e00b40098011001e285c7eb86bb23ea27bc7f5920511d218644818a0b1e9a277468b89f3240f058c0af81d7040d48167f58a0f142e003c008801323ea27bc7eb86791416481450d86bb0026004400787850fda276c47389031e9a345c4ee5205941647f63bb91fca407210c40c51598026004400787d10fd200848ac89d09fd7283c0078011002647d44f78fd7119a47cc7f5891111c2480646f91ff806600b403391558a32455428e4d178c92345a7f5ca17141619242e287150d76004c008800f1fd6276c8ff8d1513b947fe1a38db513fd47f62e28d48a3f7284c1a389fa9fd7282c35d83310026004400791d71fd627728fcc8cb0736238c3e551f78fda1f228facfd700c6019c47788cd0e0e47ce33c8ea6a3e3294c01051ef906600828f6c6d118d547ae032806306920f8c8f4c45d1e99479e26284c31775479636880130022003c63589cd0692341c4ee51e39c5600828f0c6d111ed477632490e09faf478450780130022003c8ee8fd713b9477650b88cd1c26282c32489ff0b8a1c546da89f300c600bc01680130022003c1f18dbd01f205640f591e30e961af44e04fd7941e285c4668e13141619248f089ff0b8a1c541988db513e6018c0098011001e3f5c4e091e323ba23347be812d03ba1aca8f1c8cd040e07548ec86b29fd71c5432485c50046231c31287490b023faa7ebc7150c9217144638fd70c494786008800f00260d1c4ee834f0162280a8efc59b0d6d4776017802d0d0a056a8edc8cd0cc63a9a8ecc1db040d475e1f18c56a3ab20fc21d88fc9c5f197c71751d3847e39628e8c3e3239f03ac1c051cd80d601a442b51cb88420e128e4c7ef0a39471e25a859309e9471626c84db1749)) (q (ReplayFast.packedGroup 6 0x24440108033005a4a14944874f0b4e19b428e85150fda134c943528982b2003c0088013200627bc3b28a0b0d7a27042ef88cf12221c24009800f0022008433680130022003c475863d09a61ee4943ce7913b14a1693d80130022003c3a587090e1e27042ef866d0c7e49e607c813aa007004400780131f1227743b28a0b21f2281a3b2d27920064a143b28a16a50b004400780131f1227742f5923d243348644f74765802600440078a0724f21d944ed9245141e07ec38a874b0d7619e48c0528388de11c44a052818e3a18a293cc013001e004493c89e2a4ff1c3c3a5527d8b9a1c2c31447658062018c017802d203e19f40b1815f2302075c3b28206a1f700c433890faa4f70044007801307623e244ee89d1078e287a7c4c1591f1149e66a689f6a4ef1ac4939c5a3103149c608d866b091149b63ed8db2a46f0c3c137517190462eb287bc24d075d384e4ed86590ca649b217cc2f91c253b5e10a820f06cd384e176848e93ff0cfc2e588c68b071d442c185ae826b02945dd4031802600440078031246e278a047c24d072d00c650389ff08da004c0078011011e27ec0ac802f00620e0c1f189db070a108409a92711c2628c433490f7142d384e70981350e2a19fc50b4e13940e27fc2368013001e004404789fb02b200bc018838307c6276c1c28421026a191c938849103f6285c3348675141e43845054135801e0044009808f13f627fc09a833b139a49dc4f78159005e00c476b83851c26373276bc00f0022004c04789fb13fe04d419d89cd24ee27bc0ac802f00620e1421091711dae00828b8c08f13f605640178031070a10844ff800f0022004c09a833b139a49dc4f788f7011e27ec0ac802f00620e0c50389ff08da003c0088013026a0cec4e6927713de49c435d918114161b1c4e09237144e0f8c48b8ca713a2276c4ec825722e21ca49398a0ea4ef0564017803124eb11341c2527382060e5a09aca0713fe11b409a9271811e27ec0ac83b11f1149b65188ea71455490636388f6a3972444653413593fe0e4c09a839084ff171c36385fe826b03e4503802f005a004c008800f04fe07ac09a815b13b607ec50b9225011e27ec50389ff02b200bc0098011001e00c41c2842113a2123c12b83231436288c694c917194d09fe04789fb140e0564017803123961242047ca0713fe11b413f8647140e27fc1d980130022003c912808f248109fe4ff827f011e27cc1998a070766018c017802d072603e4694815aa09b10d48264d3b9a760982925c43506ce0b1c2474d2983d6081c0ec81d5140e27fc1d981590026004400784911a521084936510d8cca443287cc6d11a0d3306159841e8bd319bc0ad427f940e003c0088013198227bc21c808f13e617a4518866b13fe0ccc1d9802f005a11b41c980f904fe056a660ca0713fe003c00980110766330448989152496278a660ca0713fe11b419983b321f23302937c3091035330604789f3001e004c00885e9146219ac017802d02b6057c0f58cc0a4db10644e64cc1801e004c0088a0713fe11b42f48a3107660d6c1f380130022003c4e88d8d19820082930c2b31041491e18984868bd3004c008800f13a227fc50385e913de48d621c846d06660ecc1b3839104ea499a8acc6c71a0d17a650389ff08da004c008800f011e27cc923861f0d06274491a83330766244c93085e922b22f644ec515982b2004c008800f11ca45645ea89dea4c3491c4898a0713fe11b40098011001e023c4f9868313a20ccc1d986e524c2241c411839104ae286c65391f5004149ae234926984a60e42933c439091d497e15c841ca4a30ccc1d9846b02120e4a85cc4372171491e0098011001e278c91a8a0b0c9627fc50383b311ad34a61d984631a5148d604789f30026004400785eb0cee491c4f791810d76341c503513b83ae04b2047c00f0022004c04789e322760744505513b940e27fc23685eb246a285c0098011001e023c4f189ff140e0ecc603843911ae27bc323913aa46b004c008800f011e3cb44f1408f93fe281c236808e9a0b10e4682408f940e003c0088013011e27bc21c9235142e07ec4ff8f5187661242047c00f002600449288a310cda281c4ff9235142e003c009801124a228c49228a0b24ce49a47a28437086a2444010865703f6497c07c80ff011e1d2c384870f0c7e177c4e0408f93da279400980110046003c35e89c10bbe190431f859f0e121cd404782e91ea149a6097835b24b9499e503846d13fd498e186841ea4bf48d450b800f002600449288a31248a282c32b80d5140e07ec4ff83b30275494691a8a1713fe004c008800f0ca2497c5159251138217343858db4a4bf27fc0818651140e07ec1d980d5027548d64ff8333140e0ecc931923d01aa0da492f8a0f24c648f432680d5140e48d493052638cfe281c0078011002627bc93192658d76341a931ca07087227fc19983b3006600bc30e8d05141549860098011001e108421c89ef1226242a92fc6691d4e282c503800f0022004c92f89ef087227fc19983b31a09497e334812f06b6244c92ec3e511d1019e0318033005e019c30c91810bb21c0a908c0130022003c90851dd8e2a477292dc67f11d9496642f8c00a4af09b43e7525590e2252a929c9ad126a012406a84c69eb311ec07f83929c27004c008800f142e384c7ac52518066) (ReplayFast.packedGroup 6 0xd1c90a87d513b1336e66d800f010e1bf43758545138226fc75d86bb2302279c50f8331119a232c0418041008a00d44dd89ab0842113c16b89cd103e277c39d870f08ce191451885cd2089336e00791fb13ba46044df8a1f19f224444f18a0719b547ee00786eb137e3aec8c089e7143e23340418041008a021c1a3845314261cec67c8645122228c44f1864f1729460637a9176940f003c50350fb837a1c0430986110a293e9616a82b6944f003c5134f898f962762787c84f12113b6e0d981909d4f00844ef885f10461de400787df008a00fc3d288d3112a12fc3238eda9c270efc7574bb99e1e0dfa507c00f137e2ec422a8a0f13c62ee44218021143e2e6c1d883d70702039c4ed4bb9941e278c4218021068e284c50f83bf1735289e42d88631e8e2762511c2450709283e00789bf1762115442188491096283c511824506fd288e0078455008a00fc0438245070a03b40de84d11216244c4708a1b8b821452507c00f1046210c010884b137e2ec450f80410086307c5098455010a021c4668349141e0dcc1f189db13a2286c4858bd119de3e9442d8ece9437003c47f891311c2279c7cf8617146247745154a0f801e01040218c1f142611b44218021109626fc5d88455141e244c4f38f7701ce276c4e88a17864640d2507c455121606f47bb4a078c8e3d6c4668f9e91fb10e447e49fb898a130c5dc49ed8eee056409d82f113d927de2df87eb0a2d04ee6088a3b027527ce08087270c5127b682f8ba305120b2449342f184aa0bc43d94159847604ee11a8bba80631714300823d005a130c1b5836f11860ce48fd87a712520b3c4a1402d846e0cdc1b54023820604ea009c67f1bc9004609183a8801f00c40098011001e008c323802d13f605641ef83dd1c26278a0accf89005b48240098011001e00b491d89e2805b056401189ed142e00b44fb49ed8062004c008800f0cae19244f98a3107c243ea016c0230c8e00b40098011001e23a44899218805b056401180310026004400783e113b6281c32680d5146200b494089d882b3008c32380130022003c51591810d7605644f788f313da27da0acc6472302004c008800f0dea3a9c7ad8a0f02b2289a4f6c00f002600444f6907113c527b60118647001e004c0088a2b248a283c0ac923d13de20cc8bd8a2282b3191c0188a170ca227cc1f09284804700c40098011001e49ec0ac802313e60f8491240658f1222149144023a4f6004c008800f02b200c4011928a805f20fc21d88f48047003c0098011004628ac097802f143649ec4f6806513de48940078013002228ac91e80670cf21fb48ff521783ba049a900c91f1211019e33c91ca80cb05640178a1b06b6019493d80130022003c90b8a23244a23bc0098011001e27448d586792402019a90bc0130022003c4e891f38fc246aa032c8ef002600440078823106620ac51189df0f1221e4018806507d61fa484d87c904d60cac45c84ff0b7e019a4f6c00f0026004450f4023802600440078023143d00ce3f188da8047035493d806324f603544fb823d004500b63f68033005a13ac33685188bd3244c909402393da008c1b5836f118a10dc30084c524f1018e21a823f06dd00be50381590062004c008800f24de0f7c4ee85e9145600bc50b8675247a460493289ee805f003c009801100c617a451585d913820564018926f07c2276c2e1802f141e281c0fd870b250d018e0098011001e485c8f980130022003c4e88a0702b249ec01883df07c2018a943c159006600b4312874f09a6169c28a88e30a2d47ce0098011001e28ac8f9926e8bd3004c00780110bd2276c4e88a0702b249ec0188d77144e0f7c94489dc93cb04044f24a0b82e611940e949e58e3e36f22f4c0130022003c0ac803107c2485a031c9dd2512276a017c0130022003c0ac803124f627940178a1724e24a3a017c1590062004c008800f250e4a34031874123b2056493d8031005e00b4505811b0bd14a364f2803100260044007815924f64a34947d28714154a36865803094170044007801313ba274450389db07d64914505928981aa4a0611e8c270c5a0dbc1b582cf086e4a024f2c00f002600444e089d10fae4a244ee823d18220044007801313ba2744503815924f600c493783e1248a276c50580d50b8e08f43bb89ed0046231c31685ff06de158426186c9086a2792945c9fb07be4892944c00f002600440ac8031250f0f7c90b528193da008c2b09279898627964f28d1aa4df004c008800f242f35dc4f15211888203441b74c7398e609ba801c6d11ba13e267c489fa98e70c449374c578b9a4a024f2c9e500460ce419b8bc282b349ec0098011001e0564912476583f604ea0acc0130022003c0ac8a170eca27bc4898c728ecb056450b8011001e004c7c489dd140e1d9448b92168ecb056450b867f242223b20acc011001e004c7c489dd00621d945058a0702b2400c4738c5713b649e41d483ab0fda48da93cc1fb01aa49ec93c4c5798ae400e3a0900313e61a14942c063005e00b49035003a50a283c38a87651416004c008800f200627bc48880211f122774503927b01aa07ec68b86d30e9e04ec009800f00223e244ee803124f6056407c8101075211840fd89e500463d1424a843506361482942ca070026003c00890fb13b607ec3b28a0b1f12277406a900313de))) (q (q (ReplayFast.packedGroup 6 0x1f546ba52bb80be01843c48856a20b44142d74d9d938e16ba6c4c8330f4934ce36388f29a134aec33c8d091b122a8c95d80a101360184967866d0fde4b2a684cd09257619e43e892bb0142026c03092cf1a6619b49654d338fa2362455187891a661f046ce4d338142027c02f80611bfe34ca6c4cd891a122a6c96492d2a597375c25b8516a5932dfc9658d0915364aec050809b00c2237473c84d30cf24b3c28b4d09a5761e2468452c78d0a19e407b52bb96fe232403f807d01024b44545861725922a8c95d878917ee2a7c0729115216229da95dc8c916fe4b44545861509624b245518617019212fc03f807d01022a6c3e992c70f2226fc06f80e514e6445454383c925764b6611e8a76a58f2a6c54f92c91546217441292c6a5934b244888aab11922dfc9688a8b0c2e1fbc96c8bf71ce64b6a96cc06111922dfc9688a8b0c2a12c43f792c9122e244455586170142027c03f805f0102389496c92db137e1e4442b888f11714b6e5558a8700fe01f404080e5175a445296cc8c90142027c03e8081104620ac45c8a9f10221e444df80b7016a1adc96bc73b0c7d4b46050809b00c217ac96792d123922a8a96ac91325a7294c55552d180c217ac73d92cf8962134273dc0a10136147428a87b909a639ea966c18d0d6d4b2664e8aa316fe4b2455592cb920e208c74892c6a59332745518a531bca2a6a963ca871d9e29da962c66917254b0e77f826c817f030405f88ce879f357c1e751e9866647a21a2c92d06894b060b18161016a04b295fc0a1013a1c2438a876b152d371e03f807d0102018454585c50c4a371c25f84d108b617f425786bd0d622a4a95ec0eb0c2d4aee3d488c306d50f3e04e809b00fe01f404088d511a60ec43258653151629cc0b180eb222a0f3c53b52b98a3646dc28e52b78966206295ac44d25670d2420b52b1904a1ff2957cafb1d422c72956c3ab246e0ea2955c01d01e14aa615a881ea5470e0c1bf81bb25454a9e1a4837f254b1124225806ea5470b94037494d8f22201c171894d10a54a861aa835714254a7e1f1804ca53b013428b529b883a05948ba52998bae198c30a52978bce179450952958af206fc0374d398ba634e2949c349239d4a462758c3521e61f347bd81150f1a010a947c7cd060622e2946d28b0df63ab464f844f12113ffe34d8693039a067c7ff528b9216241c2288c9ea5132ec422a890aa34346843d452878b7e19cc3b4528594fe005c00a801914254a067348c3503ca049293dc02b00521eb2937c7c924de1f1a93cc7eb10f2426c3e4926f89ca09a4022524593fe0cf4494523d81ca03b40c851df8bb2477c67d523b8c9248224d1c531134625ba912c0c11efd48665398017003200544ed521586660ecc1c845ab8b561b3c6cb520983f21b4c3a551ff919a0e9c1d581e3024d471e28e91c70a31470e0dd80eea3832d3c58a9039164d46fe8c083910726095c0818abea30b2b245788ae315ce28fc5725181969640f458a5169870602ec6ca4c13864225024cfc49b133d003e0078c12a29b003c8df50e7801e470286bc00f2385434e007914ca16f003c8c24f21801e3c82822c00f22d13b160078ec49f8b003c8694fbb801e42da7d5c00f21ad3ea60078faa9f3f003c7dd4085801e02127c3c00f1f0d3d1e0078fa88107003c0414041801e0102043c00f010d010e00780429e47003c7cf4045801e011276fc00f1e8d3aee0078fc49d73003c75d4ead801e3ae2429c00f10a53a9e0078f229b2b003c7564cf9801e33e2676c00f19d9327e0078c9e97a3003c5e8406f801e01ba5e5c00f17952ec60078bb0979f003c5e74cdb945e02444f5804b81aa07ec01680630282439c49b804a920b216c3fe47d9837e06cc20d4375801e010c02288cb06ea1f2c4ec8ea70cf2278c3238d7686eb3a9c33c800f1d4e1f6466d88cd137e2414485850d0c3639040dd8bb106e924160078041008a36540078ea713c6336c4568021120a1d6c30f8f869d4f003c66d8823137e3a9c64f80211196287c4e88a271d9d3a9e0078cdb119a1f6430a8577097e185c4118045007e03b40dd89dd12163a9c28d87d1215e2742753c00f19b6021c45780210b82244c3ae89e3120b224466d89051d4d281e33d80ee920b003c02088cd008a191451887d919b626fc5078bb113ba460430b80e91dbe276a1bac2e5119a215476484cf0c2a186c33d837501dd1f660078cdb137e23fc48286f519f2008482289e30fb2281a822c00f19b623fc4df890519f2008437f8f2113be208c33c8de513b2274442e8ecf143d36566108a3099b736544f18cdb00421f6482286f5140f281c46950fb8cf6056a6cacd9521f628c26cac00f119a365287dc00f208a1bfc04186f50dfa081c50f89e7010e336c2e086eb13821aec0208045007e1c2c87d867902b638044ed5045920e24348228913001e23344df86790c2e18540dd8375099e01bc4ee844f01622732822c90d143e336c01089e3208a460632387d911a53e262b485448fb3003c4658043008a1f443ec8f88a08b233430b8421066203241ba89dd07960da26cac6631f3d336e0078083008201140439181143e336c483890d1222278c503904523fe1cf462d8d9513b547fe46686b317de47ee0d8818ea08b003c50f8a0713ce23340418041008a021c39d864514623d2c46989dd0fa2) (ReplayFast.packedGroup 6 0x1c1653f8a77013a028404f8aab0e0a3444419882b1546248454f4d118e0a2aac53b807f00fa121c5d68a7b1a222a7c3bc8e9d15464a6c47a87ff084210a414892b315054a6e04e80a1013e216c43588b911762a6c3f4891a9d3b217c7674d11813a2a5c53f8aab14ee0eec2368d1115461f8419188f31b761d1c24a4d11813a29fc53b87050142027c490cd11117222ec3f7891a8e0b2aac53f8a770776017c030885910ae34444908705154d38d618c894a924329fc53b8823175a29ec688807d00fe121c050809f12421fbc45e492180fa01fc040809d152e208c77d8a9312420d2c47a842108523bac5414d1190b621e454d8bff8eee2fde3eb8dc8924324844508bf716fe1f7402e801d0a861ac441086b719b23e525fbc7dd17fe233a490c5e70bca26fa382c09d152e1f7446a88d70faa193c54d90f3151d0f3e4218906813b02444f5874112422aac688809d154e245c5438aa30b0a29da04ec09d0e0a02841e78a8b0ce61dac03e808117ee1cfc71a83cf151619cc382809d01421dac040807d17ee1cfc94d84eb1d394a6e1e78a8b0ce6028404d8e4b0a353fbe19983689bd3063467d4d4f911a206a684c01b031d1c161e78a8b0dc21c121e7ca871a9e1a041e74c71887a2e4e36d88f6879f2e4c55383cf151e34246388e9c9727353c3418921155617ac7f78b93122e2a8c70f8de89fdf01fc03e8081222a3fbc1f08a7f246a29da7f7c09d013601740b18161016a03d2748c3e111d5387e1f1878498e331c4547864b1c3e235a638cd4f0142026c3358d0911aa1f446384e8f877e0e5a609c31b1825363e1d48fef0759361634988f30a3e3a3a6a7cd8f014202746c28e910ede1c245c985c514e61934314862509a619fc2e28a730c9a028404d8aa711ae234c09987d11a9d3a465398b7f1d21419e112841e9f63307c2434f718bca233a781c3bd0666349274dc67f11d53a5606a836e97bf179c5ef4d8594e6361455189171d233a6c5534e8788e2074a6c2cd8f14e619346c287d111a62a9c3f68de9a5aa2a6a6c2cd8f0b8a29cc32680a1013636145538b7f0cfe4afc7434d8f951e363c6f48aa69d1f208c40c4de9a58a245c55192d51bd139ee4198d329c77196446b4d8f94e619646c788d69b7f10a447a4d3f8876123a490cd11122624845534d2588da2f6a689c5430d6134465c98d13154e34446898aa71a7e2e4a689c67f1725248648a892097ef028404e876b0e522fda490caa30fbe344c54387df124134261df8dbf07ae3a52490c8d5079e0efc6df83d71d2a2a3a3eecd250fba2a6c0308921259e028404d851d0f7214523eecd09154e1f54689806112424b3c3ee8aab1c762a5c5c989151cf62a8a722c383016a365271dcd09154e24849644dc58faa38120f8c1f10e95367e25b84f49aeb0b2424748939046224c4868c498842123a5fbc3cf151d2486040807f00fa23243ee8aab1a16349430b892109622fdc3c889bf01ca44546848aa70f122a6c3ea80df14e60f4446a4bf7953e367c5478bf71a4a028404d851b09d62a6c2698d09154e1f543ba8c4897ef367c54788c90fba2aac6858d250c2e24843e884fb184218f405a8bf71aea29dc6928921097e1f745558d0b0eea01f404087a50f52208c11e8907121a29ec48a873b089a3dc26cfcd251a120f3c5534d759a121fc2692cd091b3d24863ee8aab1a16232430d86151242342455386471a49202e0f784908fbb3424553880b1aea1f7454d4d758f5e37d23eec7dd1aed358e0c6841c8fbb1c143ee864f0c963a3a405cd09154e028404e880b1aea1dac54b8d630c9e195432d8a8f151629cc7349067153629fc71d8eae9ac735d46848aa711de358c3ea87df15362a8c95d8e449ac723246ba8dc51516185425884bf1ac61dd403f807d01021ea43d2882b153e1e444df80e525b244526e2cd09154e35d403085eb259e37144694d63901602740508d750ed62a5c6848aa71196232430b8a8b0da2358c5398e9107620f4453d8dcd07013a464058d7511920274050876b152e185c5458d09154e19547484d63901602740508d750ed62a5c46486171516342455386550136358c0b14e919a12235c5534d758c8e34245538d251ae9370e41e88f29a4b1e246924d759aea1dd454f88f91b0f20ac3d34d759a12359e6af8aa69017342455387751016359c3c48a9f11f220ac6c34d679a122a9c40586471a4b35dc54d480b9a122a9c1e78a8f10162a7c6928a971aea2a8c7488d67104e234c4798745112935d66928a9710162a7c6848aa711de017c030882b10ae39148bf8d749a4b202c54f8d09154e0f3c547870911de232403f807d00be0204030872917262a4c6928615097e215c69e8aa31b862354722cd09154e028404f809b0fa21f5445c851b0f822a6a692cd09154e2a2c2e386c711962a1c6f38a731a4a391447b8c6b08424a6c5414d25953e342455383cf151e23bc46588c9013a026c03f807d00be0174040801b057204540ad80dd21aa3c0c88a845f153610746928c289017342455383cf151e028404d80610f122a6c52987d51546202c5438fb1259e145431d8dbf11a93ec65c98d09154e370c46a480b8f122a6c5298aa30f1e1e444df8d09154e0f3c54788c90142027c54b8fb12596185430b80b7016a1adc610880b102213ec45c52cb8f122a6c6848aa72593)) (q (ReplayFast.packedGroup 6 0x49160dd845ea42f107c112826ea3eb017400b8019002a27ba8e9c5190a3615bc26851c583c62fe28d4c4bf0a3146761888db8a333048c31f4db980ba36e28c6c04300820eba675c7d719d5462e4198c26a24320948d440b186b602c21fbc5eb07ed34961de8d249f271fcc7c950ed905e474a7b0c3531ec1222602e81af00dd221e443808d11113ff62e68ffca1bf171c87650c791864912841c3c723e941d63288db482b300a40ac49fb805227ea82fc03d23892f363268bcc87ef195c1fb504d8076417a806c34f23393d5e2588f569fe7286483a4fed8ef24ac2682c3c91a09279632689e49fcb0f1c8264fbb8fc2437a51dc7d714753eb62508fec9f4f129c7f94fa58b463e9a75dc8c91d753d8e3eb91209e671e2493c4f138f1a3eb2738c7912551399e32f900c9cb312748cc4025858a0092713c3091fc9389610f8fa49c4702f48c64e1d8f12462a2c9c5190b2614726ffc05d002e005400c89d89bb3017400b80150032287a66eccdd1b8d375e05e92169b8f017400a8019002e3b7a655c05d195536e600b8fba9afb195446d4d67968a37d45a94d5f88720f2474a4d378da23ac2688c3b31c3934362368c4184ae48525dfc355119d2dfe0f98d3695571c3c360874895470d1c08d83dd07552a6e00d80ee952f0d1c6ca8e4500364ab2547c0f91be92a2e72e88ce950f03541db836894f710a49074a73885e23d2517c46d242927ae113826c937f087c12249a7889a2432223c9a7088d248633d86168fbb0ad440d470581d60e12177c4631af9083e32d8d768143124424b82ef064d027600d821d1b29026e78985fc81031df410787a680ff1f7c6d3407d935e131a030c3331e65017e00e80ee80bb2a1c4df870500fa2a3c7118b7f0fba017402f85d71d2e018473180ee80c3175c3ee908280bf01f454789bf00be028404d806100fe2a6c4318aa30cda1fbc8e4851b0956134203fc9bf00fa2a3c02f885b0fba09ea03ec61f137e017c42d870500fa28bc49087dd0fda3d8c937407d813a2a5c53d8a730e0a017c4df885b0fba01fc03e8081151624844f583df222a345c36886bd15562a4c6888a9b119e1fb42f3926e93d72a2c53d861f0e0a017c4df89eb10b624845df807d1536218c55187ef1bae007400f812725592efe2e2809d152e1c543ee87ed177d2a9e3f687c694f71c144df8a7b04662a6a541c67d1f6929ee4df861f00be028404d80810f5e218c55186850fde29de8e491b70a3527ae04e8a9713d6187c328864914e62a2c1f08a5f145f2a6c7128e6693d72dfc1c4809d152e1f7454790c70cae2a2c2eb92990996310446742c985920b3c24b49bf954e357c713405f80be359c382805f137e2a3c3e8807f00fa02044f58a770fc22a8c517911514f62a2c33c91cb155639645d64a7b8e0a017c3e889bf151e27ac53b87e11546020403f807d145e445453d83e114e6027454b8d1701aa1b445558dff239621e46864a7b813a2a5c52f8a8b11ce1e144888a7320062aaa517c09d152e1c541ef88eb11ce1e1452f8647122229cc5178a8a93d727ac02f4a2f955607ec368874a937f26fc4f5ca9b0fae29da4dfcd5f1bb22a9a04fc3df1899017e02f809e81231ddc3d9405f813a2a5c02f846715061c141a7846107121f74517809100fe01f44f58081137e2a2c4678a7b0c9237d407c8c6d075244541d883e114e629dc68b80d50d9e00c266dc24b045d29ee04e8a97151e431c0fd929a937f1c144df85d7257526fe382834f0fba233c1a7807d0bb217742ed8db9137e107c11283a7075e27b61f0812680bf017c54d87771c4e2a9c53d8a8f0f621ecc26984db09b2093404e808100fa1cf45478a9b0eee2a5c050809b13da2a2c71286791546145425f8a770f520c8c11e90351ce127b604e8a970e2a2dfc3828a2f012201fc03e89eb010217ac2e28df50c9203e49048dc7183e1a1488a8a731a2e0f244f980fd0d9e27b466d4a7b9c4e2a9c02f8a9b0eee1c141c4809d152e187c86381fb0f66093494d8a7b25771f747304a7b813a2a5c03f807d150612148748a7b25670d1c8c8529b813a2a5c03f807d0102177c2eb8a93151643ae38786571ce71af43a54e498bbe398202fc05f14ed027e7138aa680bf1c1404e8a9700be24848368aa7013e2aac72c88f3175a3b3c47a86d114f62a8c210842915160f7c7da837f07022a0c7248663048a08748ce4e5990662a8c3f48e729beb19248754ddf90561de46aa87a70842342e118837e953f1b046e94a7f843a091204fd06d154e1ebc6fa807f00fa020453f8a83153e10842269115013e0f1c82a8aa2953f242c486891110463b3c5514a7f8e0a027454b8a7f013e0f7c5518323206a1e145394a7f813a05aa490c09d069e0d1c0b58a828e0b29fc53b83bb12422ffc54d870520e22a9a47cc8371a351c163828a7f14ee23e404e8a970fc22a8c6ec91cb151e191c34286790e2a29cc8708a8a91f31c1404f8d0b1545027e050809f1bfe1fa448891cb10f222fc47c8a9f10463962685ca77064624843828d0b14fe0eec236848f084224344118ece92431c1453f8a770776216c8388aa71a222a6c6ff8aa30fc22482688c863154624446ef49218e0a027454b8a7f14ee0eec8388aa710b6342c2368a2f13d637fc551832310d2224c81a81a3092a123c6dd8a7303e6148421a8e1f14f5) (q (ReplayFast.packedGroup 6 0xdd29eec1e1069e107c79282d705714f6e56b87e516c94c361a9801504d64c329ecc35101054c063309300a7af1d6c3ab86149e3b08b478e53d58a8620629e9c4f100894f4621c84908f7313cc75e847d08fe1ee29e7d19d0f954f3627887cea79730d409093b0a7930c1445d538f920e4e3c73e53c78b46079c1898016a78b0e7c1c053c3a7621f3a9e0c885110642da9dfc87f110242da4bcc97912854ef627884f3002a01129ddc1b704094ee600c8015002e28c23dcd3551b8e1ee44648644a76f209c44b53b584d63f1432253b3a5f2146a9d8c78d0f1601029d7cd95275b03c49d5c06904894ea63e4826b19b94e9e33b931d0c2d4e9640e8819045a0ada92ac87324a94e8e0738380a743193c36888f724921c54245874aa73f0234045806f032215049ce832d10a20b9a9cec8b1115a0b9a9ccd3990d654e6e2ec8cfb27331ac40c2853b00dd04d623687810269395646387811ca94e5e4648821148e389a9cac5e50bce27629c9c3e125f14e363318e5e9e3f113c78f536f9212241c37e90d6826b10e41d9833307220e4c6838bad24960da476b81a90ac604d28e0c2d7057504f62eb813d08ce2c9a303c3df14bd04f62e185d70bb22c9c3038b5318d610a48e0813d26d62d442ee85db146208346df936f06760cd45808aeb194a245c4198b4ea6df2d1c36686cb151a294450683fb118e10c40ba89430ef624a28e0cb47188a2d2209ec5d726d62d442ec8b470c8e19d409e8b491f9a32a60fd8ca88c0f175c9b58b510cf2181c2eb8b2707da4dac5a888e912224dbc57591c115a54dbe2eb936b16a223a44888b4f11d61f442ee85db14622334464936f1572474407590d7120624041c1861d0462087c25f8569103e1eb44128b4ca6df23a44898b4912222d3c50b8ad28c0f175c59383ed26d62d441d8936f15d60f8c1ef8ab916022b4c303938d1692244c1f19044a723242c483938f909a435a9c6d181206a472c1918b4e8c0f0ec42eb936b16a2181c33a88e112162d249c5c4211ad54dbe2eb8b2714b62b4a9b5c5d726de175c9b58b26a71307f45755387a5f214529b5c5d726d50ac61588016a70b3d54469538387aa2e6a9c0c8cd0486114c1c2537f964e41b4569537d883a077c0c8537b919a03b41c25379921a4dde2289375889e01ba9b9c52512814dc61bf8e0d07094a3648a928ca6df41c4569536d8fc62b4a9b5c3d515a54da656983d5164d35d61678d74a6cf0eec19e824f1a814d960c8806f03be113c9b1c2a9082d4d861d8838317114d7e43d887d00294d769ae878f0f2227429aec819103e0c3443d9020a6b72324219492181be24829acc7d50fc62b624a6c7e315c1017602e894ca52b017494a529f80ba4a7a951c05d25454a9e02e92a6a53b017494e528d80ba4a32945c05d2515003e02e800ea29b01748a650e780ba439a86bc05d21ad434e02e90d29e430174790504580ba4112762c05d1d893b1e02e8ec69f8b01747e24fab80ba3eaa7d4c05d1f513e7e02e8f9e9e8f01747a3401780ba005a00ac05d0029006602e80189d73017475c4ebd80ba3af2756c05d1d59214e02e88529d4f01747534e4180ba390267cc05d19f133b602e8cec993f017464f4bd180ba2f425fcc05d17f101be02e806e979701745e54bb180ba2ec25e7c05d179d3b6e20e841703be3b6a9abc7eb10fe13a43e6535580ba36e400a8019002e01143e65353908620729a8c05d0dda1ba4037534f81d606dc0dc91cf119a185a9a6c3dd01d64cda6c3c7791b0d4d2e02e90d712124d261718384a207017400c9102a68f249449383371fc94d1646485770af2186a9a1c46d16614d0631d812aa67f2c1412b8b60a67b0efc46a533b8bc6049299cc9171b194a9602e92a4a66f473c1c1933585c24cce0df845ca6630b941718386a65f1e2c3c689d0809b01743f685170a261a14026532d80ba2ec440d532b8c7a19143378124a6530174228844f080e01bc5e8853b0d69408602e80192041471602e83ab0f9647143e4532783664b22992d3230c7e175c2f180f0a64702d40924f2583ce3c92990c8cb0f963dec98fc31104d94c7602e86f30dee01ba98dc3530036307c1ef80b514c54c6637486b6a62f207c40c830d056d4c5602e8017002a00644e65313903220743c8830b056d4c4602e86ef0de2435c790528980ba4a244835135919623240f29134a61f16642598544a61b04841d7530b86ae0d544ee5309803a049a964c1dd25914c1e0c2841ca60b1f545785303860a22e2980c4e70c794bfe21d8321091d4bf6497897aa5f7078c06351058da21c5432485c51b5a364431288f311ee365c26281a709b620fc8824a7794ee4be602e804ca5ef05ac57252f594a62bd2979c2d306554bc60598176a5df066c51652ed83e61482975c6690c794ba613587c8a5cf1b446e952e58c92347a971c86b15e54b8610c82a0a5bf21ac5ff52dd95ca0cec57152db8ad6151a96cc6490e161d226abc3b31aad462e58f8acd23162c6a96ac23d15993db67b68acaa5a70ecc1e38acaa5a301a438352cb90662c7a964c0bd031d4b161de92bf88c6445a85bc05d002a42da95dc777257535863bb8d60a5771ec43eb92b18fa62b72788cf1116761b1c5aa52a9a5361ae435881b30ae21c1a94dc5910ace170293cc45b0d721ac40d985750e0d1d9606a83c90ec9) (ReplayFast.packedGroup 6 0x142425f88bb0fd61fbc3e894430902519448d948d068e1ca43af823111aa0ec4a60816114c602dc6ca54c1817a049ca3f8162a97f17942f38084a97b3e3c47a54bb8c821cf2a5cc089011a52bc31b873ca96b2dbc5298b78a02b405459154ab9a16523aa51d151167d2ee6035806d08b901fe03f8bb92962005ca5194ab00fe2ee4a58801727da101c48685d9030a0d54182830b097e504ca5a87d1296f4e7ca2954b5899e01bca59c24305cd52ae03f8bb9296252ac00b54b183ce077c67d54aba94652aaa57c39f295b247447454ab81122ee42ec801b0a1a185ca3f93eca9471e44a49549b86aa0c3c8a7c2af045d2ee68a7835500fe007c25f87d109a2116c0368e7109f6526c0f393c7002e32ac1578f1317721fbca5194379d0250daa54cf8f16ee20945bd4bb983ce005c23e82af19560d545dc94a3934e528c66d54a7961a47f456254a5878a2352a51c8c92943243420386b697731f44738944306aa5234118822f11921adc2038bb920fd527e1d8837ea93b50648a88b7915be44845ba549b9ce20d543e886b50d62062c20988c9002e32ac189822f1e265266118948ea88351045b65497967e2bfc5a08b3d15a2522642f8bfea29f007c00d94891192134422d806b229e1ac2a4ac16b20fe2c827e0c3231f8107465908b1303a22acaa49c3130616206aa48d07f22d72b7c590916b15ed522603f84fb003e12fc268845b291601aca4480170626206478982312919523e74087a8a91b3a043e887a8a9135224a45c1e703be1ad2a44c01b002e32ac0c7830b0d6e23341175487a8fa52160b59483963652065298b1ea8ff06bc0c7547d82d62c8aa3dc335187951e62ef863ca76f0c8c42e93b6a8ef057c0b081b501e951d63bf87b2a8e72c7c5988af516ca43645615471968217145a7533fa67e2b5aa37cb4115ea31bc561546d967e34ac59e546b962a171458954698a1a13ec31e407f80fe519e046808b090935b65c088d3288501fe03f87ef1ad94e7e7408da98f523e4c579823d15b535b66d491df080e4e7c2cd807f0e661cac2ca85a3030a35b2a31cb751a022df26b6ce710bb212fc3e894210a1a133c6b6806ea73f01fc6d491df080e24340c284130bb2006c25f87d10d6214d42a0859d0b2201bc28687eb28c61da49cf824328cb5184a21546380de12fc9808d6d921a185c48d88bb05b6510c6b694619f9e23526b6c0eb254e3d546b6544396ea3e4c5be5107a20e2dd26d4c07f0fde36a2a06c8d316dd36a603f808d003e12fc3e884d108b601ac036856f1ce21fac6d488c90bbe503439585a32886092c4d39458a8870d5400d9461121a510ca2e546197020d54202822f049a234ca2acb751a562dbaa06c01f00fe116c3e884bf09a201ac2b787eb1b5223247388e810a1a1ad4a06841310b6229c3b4945528bf08c43d454559d020d54117824d0f6651526d4ce710d6e1ac420387330e560d5400d890d28ba36a4a21545d9702516ea2988d31f262dd2a2cc32b28af246c45d545596c22dbc7028b3ca8870234045837f070a03c41ee848680ff0d5403f85d923be101c0c28413099e01bc6d49442a8a72dc457094519bd62be2a27c85f0ff951365b6944b96e62b747508b0aa8932d4c38a8b68a88f2d8438a8b4aa88b2d3c38a8b64a887023419682e6a87b2cb45b0943995b2285c55f407f80fe0d5400f84bf0fa2134422d806d1ce21fb4a1c88c91d0250f4a1a89a7121a092c202822f049a50fc6588ad9288344845b5543f96da34ac5b9543d9d0250caa1cce710d6e101ca1c543b96f62dc45708feb161d50e65df8775121a50dea19943596f641645bb54339f1e1e92a18cb812862234c5be54319702234ca0acb43282a2d9aa17ce71110e1692a13c273045d01fe03f85d9284d50b65a8871516cd50ae56e8b7920de2bd2a09c78d119d01fe25f845b1ce213eca1388c90b86177c03f872b0b46504ca12c91f120d504ea0f8b81283a022ca0994250bfa1b44a14ca5316c1504e3e7826927f101fe25f845b003e1344036850d284e177c4648e710ade0d543e894130d6a50342098407110e1ef41178231049601fca0dc9190ed101fea0d8b7b16fa01fc5bb5427a8421fc2a12caa116da28845a79423a20a2d92a0dcb81284650747c7941b11821e9aa0dc6010bfa032436883810762506aa11c8d316f150863c68bbea83f2dec5be8d3d16ed507659f8b411a7a2d0aa0dcb9b16cd50665a88b4f1a7a2d32a0bd41728322adc3288b3aa83319243268abca82f2d2459b86571571505636885fca827504429a9378a8231ad4203890c8f7f1efc117540f975a23cc59286d11655502ea058af6a81b1ac42ec84d10ade13ec2d2540b95c62bd45c38b9aa81311440374a27944e218c42f8e1d13b1501e1d883b907564a12a02c3492239500e5f38390a80315e440c53ff80de14ec7a353fd8692206c4228ea7260f4a9498353fb83c6077420f53f9861e121a9fbc1dd017a04b29fac6ed1d2d4fce5b886c716ad0a2e11e83c705154fc63ea80909a271794689486f84aa21bc3d953ef8ade15d43b94f0f88a63c3a93ac34924e94fb62ec91df1cea1ada9f5c87b10fa42da66fc5bf19bd4fa64658382a7cf4dac332c66525794436075910ca5db4bb424a501b82da406a9f2c30f04d94f8e22d8516a5231fac94853e182260faa9efc35306a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52a4479941eaa63517c0f3807f17221b8428486eb2a5f121448d93c986264f22a96c91d1949517ea2f8b910bb25484242552982d62c7459194e91b0d517e03f8b910dc2142427d860f26a21bac35d84bf0fa254a43f787ed09023a04182830b123a329422c945f05cd54a63e88305061e0c4c48d88bb2a5252c2a95c64325921ae2a94c7750f9e3a02a93c35106a6021aa92cb690c9e2d4aa90c08b03be39d435c551796fa36245bc4b9180fe15d422d84fb19ce4b3c00e85e50a1a2e44a8b95210d71548e39e808d090954860f385e5090a079c372808d0e7a120477183a30c81545e03f8ce70a121aec25f87d12a2e079ca9180192a4250caa91c6bb0fa25484a2b5441a8822b62a2bc7d128ae2ddca0f87790fd62dc45708d2b299e09dc3d45457860a0c4c04681e70d76515c39e875711763bf2a2bc30506261aec39488f328ae3e3aa90c7ef2a3f1fb4a8cce812961545e03f94ef99ce179422d801d17221ae2a58cefd28693d3e5a28b5322a22df277ed4a911e52e460d981df031d2486952838480ff3d3ca8b85d900fe24342278451080e3bf4037407faa2e52c47a794ef1242540c2ec807f0fa21434265808713de2e4451895110fde1fb40108a531bfd544604385d92206234c46a865313b64af488a83cb1bb12e46a818f229243545c2ec8f4f172201fc25f8313061611f4a4980652a22544c465818d0a761074286892108424a9430b80e300de113ca8c87ef28a6547647a88332a372c2c56e8b31246a2bd2a8cc7d128a6529457b94f195be2ccc91a8b0ca9df545ca588f4f172201fc25f8d1317be4e6c67d8085010e010402282ad080e2434286850923ea190ca77881b0eea1e246ff8a5300421fbc8819519250e53c2a77c0450082190c04280870fa2545488194ef0ed2229c48c55198fa245fc3d4883304624e7401055179e9e2e4403f845b29164b34a8795112a26168c00c87d11456021ca8a91032a021ca47029196aa2b1fbc3f6888caa27206440e88c908261adaa88c31317420212a87c6b10d6a2324209881eaa1b177ca73531383be020c2f386b29e9f4c4c03f8b911e9e52c424254f1803200543e894eea9931764a6486b2a62701fc5c88f4f29621764046831306160c14a49950b1742232c29d80850a1a13ec28489210c2e51fc07280b501c633ec610873d2626091c8cf891329e14c4e2ec861726261202a5ad4b516f94c4e05a80e5061e0fac1d54f4f88b6522ca858f4f299a1ac47d285a3259e01b49894f4f88b63d3c00c86b709a223240369316aa170c4c7e59312aa13278c5158e0513cd541e5ef9505a9da1ac2a81c0150b364b362f392ccaa03278c5159151146153fe74b8663016a190270ac34d1c2953f65bb8b0f16e23a8457054c5a9fa531457554fd9d3207f458e946b18522c6aa62cae515c62bcc57494c515e153ee322863d0ce2388a957cb1b255e2b32a7cc64b145553de4458dc6a9eb1caca0acb8111a650528c0cb0123022b4aa79cb2115ee0cd41fd54f181ca038c22c82e700dd538e59181fd15f14e269c48b14800300044f854df866a108c1fd54d382b60e7c0b14b9197221764a71807f27da0634a7686b1080e243420894b10fa2537ca698486a9df3d6c46954df897e11f4a6f872b00323402a6fc5d929be233c2588f870cc63c8aa6fc4bf29be132c7c354df8e6632ac85b94dea9db39d42568086a9d70d1c1c154e9a5aa2b92a70c5d929c21ad2971d2e315e134068fa8d0113bd538ea718b90a9cf1ccc00c80151e45538ea5885d929c65282a72c63f1cbe42dc09084ed0089538ea3f93eca9c351fc30b54df875653761d894cea9b74fb4a3f915aa9a7132c04254c9a8fe52862868616a8232ddc4358b70a7872c845cd8b1e972301fc22d93c3299250444838b91122652825c8d3c308b653245c8807f097e536ca0889072916247c39594d2a9b74f0c22d94c92822241c03f89152943536c2f294a0a9b7116c28694d90bbe179c7c354d98d6e0634a6acf231f0d53265c893c300fe5324a6a94c7897e1f44a6354d7802a0082902d20513dd535603f93c317221fbca6454d1a9a2278aa64c45b29165322a69c019002a440ca68c9df1a7a0082a64c4bf0fa25324a1980151bb2440ca6783d52041532622d87d117be1ac42f285df299a523651589e322a24ee25c8d3c308b601fc189830f06160c14a5f86b7031a101c0c28085121a52325c3cb87161a0ecc5994b87970e2e42a46c4fb097e1f4428684c900de0b9c118948d298e5324a4e548d8fd65232a4ed49d2839533e46a9462a7874f0c22d948b090953362f285e7010d3d3e00c80151e9e1342a65cb770ef250d2a19c7330e562e044698b4316ea2df49738b66a787116c03f94bf0d6e50cc04493c30fda0314a60d1fb12194f0e044845b00fe52fc35b94330d621434182830f0626023428484fb097e1f44a60941d2786532c82cce81283245445ba905916f1532e394891f0c82243c0d892c8a78712fca0e850d09f61f449e1949ca98322ec48a873d0c824b240d8890ca867116c03f94bf0d6e1ac4a609432a8ff02dca3f54c9a83e3e3c9e18e810f494f0e32080bd278550ce1878313097e1f44a1994c78fda50daa19c4fb097e1f44a0f87f10f9e1dd4a1954c58676530e2e28c28a82b2e045a18b7d16a21714a0a54c18112143c28683050626) (ReplayFast.packedGroup 6 0x207471383aea81b0054810931522064454a9a9088a5bb1acca648889016e451e2c580829d33134422d806d17721adc122947f0709043e03584d10c2e03a407680e32a6227644e8810f13c535b61a3835106a6451c4ee89ef13a22734214908913c5340603584d10c2e03a407680e307d6536a67fce9925b9030e03f84bf0fa2030c46488cd0bb2177c2f38ce709a2142422d806b00da14343f58cff120e243448a8eb7170235b435a8d01049a3b74a0688d315be095c5864edd919a0ebc1d383dd244935b60c792c90112020c15d8d6d04e652641174d6d875e0934680cedd28a933fe740806d00d634046b68cff299e41fc1d88bb9295535b66b6872d0e565374a6dc3a9074e010413290b699ff2dd467f8b7c9a031ad40c7808b01120754447876b28b1030e68095232aca14349c284d108b61adc0358f950fd6376c06188cea70b4fb44ae934d83c251fa3ddc8cf0f760eba680c7d1270a340428687eb097e510ca37872d29b612fca37872d0e5639d426886b700da01ac7ca947f003609145dc9337a99e0ec41c38fce9a034e1403f84bf0fa2143428784fb0a121fac680956d269a510ca4a88d5257a03ac1d8933714ce057c1a58040a69b12fcab68ce709a2116c03586b728863e5496488d5016e0ec40af4d01897e55bca6e95731a0254a49a692bcaae712fcab88d012a52299c7c38f7f075a08741c1861301da3e549f655718e661cd43208f61216e35cc791556f99ce134422d86b700d601b496481e10c821cf404685a328b155b6a529442aad72d9c5628657168555a65918473161d44ee0b18a672276057aab3c50d0a121da29c2d38528de55963588f3508b5558e58e94e90ef21ea27b6cf6d2a6a3b329c2c4bf0fa249e428687eb270a3cf4a2194a52a52558c95e53858fd649e427d850d097e1f44a3c8d01288654a49c28f34aac71aec5c85385a69a4e12a99cb2308ce2cd2a93c23d15f1548e3758ce6a9cb00540c7546f8dc2339a79ecb7d15c22c3c1e195229e6b1ac4a64808b1ce93406a93835106a602140418d009afb2cfc6be8b62972323dc6e98eaa925724ac431885f16d524ae5b6886b16e501fe5c8892b1e6a1794a7284b11e7a01fc25f87ef0fda1f442f2946f0d7654cca8c555f8e561692a99ce61089e121ca199457119d51be5e89436925751bc03f85751e7a1fbc5c886bb097e13442ec86eb26a21fb4156955b11961e4449586a7083a108495288f728a524ae40e83132a2a168c4958086a8df01fc2ba8f3d0fde1aec25f87d109a21baca8f5457869254caa19c30b060a0b9a92fd46f169d480623e834f24bd3cf65c88f3d1e6a132c9004f35896212b42f2881f29262e8420986b903ce3cd2900c07f28ae2e44a198bd1089e1b94900552196ea42145bc543397223cf403f8509096212b425f94330bca5482a8bcb750ef2545aa2bcf3d09963cf425884ad172201fca2b8bd12abe5586156881eaabf515c5c8807f17a21fac79e84b10bca12fca72844f0bca1f44aaf8e61090d557e18583052abb5264173545797223cf425684b10bca515ca90d5210d71554e2d28018aa43104446754579e7a142403f84b1097e079ca199493174221ec00c543383ce1f44a1994570031539e5a6871516c553960f39520a793233c1ab83551e453cf603f8b912aba1aec3758f3d2792176425f87f1283e1e240328487119e0d5c1aa8082a8b7021424353c98bb20d3c25f87d10fe2233c3ba878929613cf603f85750fd6142428784fb2aba4d4437586130dda1b842ec850d172212fc3e8891b27925394a738f3d090e078c0c581e72a42534c467945b2a670d5412354d391961e44a99545b855a233c40d88a92aa53cf623f834f040e534c1f58f5528b60ab479e9237075642dc9f585411039539ea73848703c6079c32154e788fe51e4399801729cd539637093510bb20d24952838112420b54121841d03160634350848713c653948cd88d292430d24490555d99ce01faaadd493055a556640d881f0a822232aabc4130d7155560f190b6aaa7103c20182e6aaa31a7c40c85a31119553e0b59314aa9b233c39c834d0105552e373806eaa93079c3998cab00320c4c3e75547968a17145a9554586960d347915543870a0dfc1ee80f0aa832d0c6d68b50aa7f06f40df8384aa7b2c540818ab2aa6f2e04a9b5539845e0212a97cb1303fa2ba2a77c6590c962ae2a2fc3dd29d53cd62d1801897232e4403f8f350d3e542c7594f35a8be2e4403f84fb097e1434287850929de176437086ed0c261bac9a884cb2a5e3cd4240553791a645aaa57d2cb11e53cd6a9c8f35295e0c4c24254af8b161214a49950b010a52bca9b4f358d763cd41898f3d23c6005479b87f0a3c7478c4f74f3d8556005c3c88f3c9e6b1aec3e88f3529261dd410394d31eaa234ca8b552f8dd61b842ec87ef2a5e1202a9dc8d3164154bea979539a27e078c0ef808306a6031a79acf350b1647d400a91e2aa6f232c35380c6aa6b10bc2148ae6aa67031c04155319f9e3dd4599552396e22df40878ae0a97323545908adf16de40f4586545f972201fc2ba84fb28be079c34f87332a16006485b8c2109a1517e2ef9468972301fc5c886e128be079ca91953128be079c03f8b910dd6183c37085d909f61ccc32090b72a6652e424055338fde54c603f8b910dd61aec25f9531283f)) (q (ReplayFast.packedGroup 6 0x150439586b0aa73206c8ce9539111955de5a58db5157d55d65a68db51581559646683af1b72478c02154efa9de2d445a1864d158953bea778b370ca62adaaa6cb2d1cee2b6217ac3ff07f60bd415054c988722c42a53cdd9267a4a12a31cc3913f14b069a38ba2a3032c545808b2708c646028f1c8cd04ca0eba8d8cb63178e2d823ddc8cd1f5e52fa3afca3f161903be5a486d1166d030e06180ef2a461eec2ec85e7120e1344284845b00d614343af956f123d07460e88ae492f325e41205059aaca2bfa3afc7bb0bb21344036806b08b6179c46480ef2a461d7c40c881f2a224c5a3afc0ef0f76176422d95230bce1344035818f0d6a143c286890709f624342ef80c300fe12fc3e891e30ebe1caca0e8eb720b2177c38485e70bb223344648f1329ee4674a5f8faf1dba0de496094a6a1130cec5864f139b8e3c4c76f47bb81de548c06187bb0a1a1424483891f0e5a46c435947bb81861fc4077952328c624343dd91e32992241c3ad915b295614ec86b872b0842553400a9315222a440c8449020a8c71eec06194630fe1529ea528b51294e2d0aab9c0b5008155962318b248f7703bca9180c300fe55948f1872b1cea1adca5595730f761fc2ab9d3850eb6241a3ddc4d100d601b4286850f1d06063c964801b120e24343dd875f08ae056ca18c3e914c534f65848b0d1a7a2c2a8f1c0ef2a46030ca1240ef897e03bc8f188c90bb2179c67384d10a12116c035806d0a1a206440f93172a2250c4ab7c72d297555b63688b60a863177c2ec85c30fa250c2a88c18f0562168c35a51e3a3c651bca88872d0d66143428491b0aa23030ca8887f0a85350a45a2553b90320c3440f551181de478ca9d87290e5651bc3e894630a1a133caa68015002e54449dc554d8f1222146b6881b054e55bc30b553ba3c651bc35894c908b547c600a91f51bfe005c8f842b799ce134422d806b00da1adc7ec92c91f2a006c3208f8d0e7a207404682b6aa632d4c5a28af918de2b1a680c089111a340296ec6b10a82185ca6492dd29bb022444654918312020a9ecc35327b1478e07780c3097e1fc4a3194910d761fc43c487d12a624fc47b291e2a92303bc06187f10a1a13eca3194dd097e1f44a4895311e6e1cf43c4954caa63538c0b594e925961eb2a48c0ef0d66030c3f8850d28c601fc3e88617299202dc0ee80831d961ce4a4854dd8f123cdc31e8c350e6a42dc9e0881b0f9e0a9c71354638f123cdc67384d108b601b440f8fd905624c5a077c0c3097e518c07754bb8d6a1dac0ea818ea8c7177c2ec87d128335074a319151283152e65298b0aa92b294c5985455970e502aa14cb4114a62cf2a06d42916c9451e57f8e05160903be061807f097e1f4428680ef1e6a1aeca37914702d6538c58e8b1f0ef236228a3c7d10fe24fc48a391e2a7e30d2ca094f359e6a4fb49a68616a6c3167473a5147a9ba299a077c7f1097e1f4467384d108b601ac03686b10d6e52ac7ec8f9525923a0c00d87bb048a518c9b094ce8187030c0779523228e23242ec83cf08b63e128a3c0c30fd613ec286807f01de548c3e883cf121a229c48a9147099e257486b94ab25ba06ec22b85410b160b5c99688cb1d321cf404481e504de0ebca4a53a5962211b457d5147aa46134422d806b00da1ac435b8fd9274a3e5405e808d297503be06187d101de232446685d90bbe179c67384d108b601b43f58819103e3e1498b887b043e0ac48a3872d2acd451e5c091471b1d4f8619d90bca28f01ac5dc954306fe0ec4a9d8f9929713cf621783fe9d33190405a8f229adb1e44158881a81df030c3e880ef0aea339c309935128de142474c8f3d228e20446b651479eda020c0c486b903ca363c1a680c69edb1e44155881e9e7b3a6448d8d010b1622ec04182d305b60b7440d88cb29a60e1408e94949d33246c74c887b2aed3a6645d82d305b60ca416e881b103a232c2a083852ae538367ec853b0112340467d81e50e5a031c8a394589a0305fc0c4914700dd0f9e5ff9284821f0ebc1d393e1008103be061850f0a1a1f44680810f07ce3f6422d88110c2e3834077872d1adb55346c740ef8d6606bc05b92c903aa0584aa680ee87cf043c06185090a1a0f9c26795790c2d0f9e04484d108b601b4358872d28b1043e68080c30fd6043c42d887d26be21ec8108dff22064a1412b93f0821f030c3f58d011e7a13ec287850d00fe1f441f384cf0c2e52ac2a0956d2aea1e4440b810f281a09c4037832906290f9e79e84d108b601ac35b94ab1032059474192c90eea1e443208e9907ce33fc0af9531118e3db4a354d0181861fac27d850d00fe1f44a2a84cf0c2e35b4a5595291a0255e442d8815114e2044abe872d1b1e03947c380ed2af601baabecd6d099e14343e886b32ace222405b80831b1e55ee95e82431eaa08bc12688d301222dbaabcc7d125ba1cb4ab68d8f82d651845904d018186143427d87eb1ada54a403f94550c2e52ac2a084cf0a121f44a64873d2aee55b4aba84590f22205c680824700de4e741738773233e0ca40a181511b1d55de43e935f2042440c7328dd8aaeb206cab682b12ade0a9cab9d40d23e955be03782b701c60212ab6c0ed01ca01bc2c58a1f13a239944f155298c82233c0908791008152ae358934d0d6d5156268845b00d601b435886b703c23e5474192c926be) (ReplayFast.packedGroup 6 0x169420687be8f7b233446487bd0b4608bc20686b49de74abc46688c908323bfc355914f0ed2229caaf4e7796e62cbc73b8ada93b70ad420f458f818601fc1a4858f13b615d43099351254a3bcc49049db8a1a276c3f6858f0bb2185c06189db134e01fc07280ed0692133c3f7948c93b714344ed551190562cba4edc58f018601fc2ec861701ca03b495e83490fa2133c952806f082e0aa44f189db13a254261ec88d4a91b4a940378417055234022c7cce70a1a163aa43c38502aa0dfa2c7c0c308b64b344d384bf0fa2163c3f787ed1a0239c4a1b4edd8da22cfa2c7c4fb018601fc22d92cd134e0d2425f8edd0fd6521c2c78e7129761f44a0a85df0c7a1ccca4654bb8f1a022c044818b1116107c11287ce8b1f28ac01089ef0b1e279aa4cc2310f59521e76e80c3134e01fc22d92cd255e521c3f584bf1232559c395948d13a2277c8908020a91b0d243c68017055e107c35588cea90f030c22d92af2b524b343e88f371ce20194a464edd8186269c22d92cd097e1f4476e95091ce235f47c98b7d15c2399459a4d7d96ea2cbc56d83d51af93b7606189a700fe116c9668349097e1f44ad492af25ba526476e88c90f261ac4114872b28da536c1d783dd1f1546365ba8b2f20da2b6a76ec7d1097e030c03f845b134e4b3426895a90fe2142496e806b09f64abcad492cd06921f4476e86b10e56540400b914f04ca51b276ec7d1259a56a41a4946d2a863b748c6546da886419c8a893b796962b4c5a692df1601419e59e8ad1167e4b7c57f4eddab520d249db86ab20ce3b729dbd2af0d6a1da420688a7045e557cac652dd9ce25402957c18b0e5a1ad28d8d4bf0571453e8a78016a30b3c4c3dd94f69e6b39c404382b7903254ec44640c380fe12fc06182b72a46241c48688dd11be244448991b11d6e13ec26885d912ba3cd43f694ab03764b742cd806f255e46140b58acd1bd62c6a957d5711f1a1cf42c593d903ca4ab28d8c0c3056e548c48388dd121a435c2b491b10bb252ac4ae51b1856e548c061890d08aa435c2b48e8308a6241c489891111be01fc25f87d10fda46c495788cf2956570c9f452af8fda1f4446485c329763a0446392af06762b2c58491211615426658c909915ad46c67418c6d232203e4964824d14fe1ad435b95a31f1a4e5c740943f125651b43d991b1271337d45a542b781861fb415b518b82d6564cacb8acd21622b927c5d583024d0ade06187ef056d36260468f8a9a030214043808323e10ade68094871a022474061850d056e32948c586bb28763bf4286891d194a50ec2ec84bf0fa257043ba8d892b5d462e68080c30a1a247465282b70bb212fc3e892bd231653f47c995a4a3170adc267850d0bb2185c076806f01ca13ec68092dd23161ce474c518b9f0e3e342c54d0181861fb4680503784d60e9a680c0c30fde4e240618509056e19d48ad946f00fe340407480e3036a1dcc3b588df0e561cb48f880851ae64eda680c0c3056e19d48ad946f2ba2030c9c482b7099e142433a915b28de176403f8d012af247c4a8890372b9a462aa88c6752b9655ec6b988cb2ae64ab29c4c0c3056e19d48ad80e50bb251bc26795d11a0255e439c808523e10ade06187ef0fda0adc9c49486a9771fb43f7953b1c86206498b881f0bce54540459510a76f33fc81b95d323154e2615b80c30fda1fbc28684d100da01ac22d850919ce01fca5d93b719fe55a4a9795a90eea42f49c453b78fa252ec9db55699c86206498b881f0bce55bca8854bbab963a0c1d4958325921ad435b872b0bce536a15bc0c30fda1fbc28684d100d613ec22d8ce70fa252ecab488c90d621adc15b80c51f2955a625f845b00da01ac5dc95c90462091410f881f291d52ee06187ed0fde1434268806d00d6116c2848ce700fe2ee4a5d95c904460912a5dcce708b61344036806b17720cbcae48245043e087400d881f2ade52ec443872b062a47c281ccb0b159640e457e503799fe2dc45708af9161e55a481b55d383fa2bc45648aaf15c6095c1e0847307214edea7e95cd276d57462ec94ab27da39d4ae7c08b28fd4ede5668b1b163e2c449db8b1cab9b07f45788ac915ce28fc5714e43aa7649dc72155c19eca1ce4ae055cb91be0f848cf55c99d0656ec1c285e72955462e8c58ae4ab8f2b645968a5b15e1458656e9161166157161a383df29d6233cae1c22314c557064e889cd1426287c51f89d8ab7f0c8c76a55bdaada2cf2077c0ef16a555b6ab68b70ab770e141bf83e301e13a0e46686b71fb23a0aadcc8d52b5b0f54ad655b7964a454459355b591ee54d457295b39a0e2c42a64d53529922b92ad8c117216d56be58f8c6b166156b656995aba2a22b42ad4c5df0e521ac29efd3df119d569e5518ac4ab4b2c745bb8b63165e2b6c6bd8ac0ab470d1c8288a96ab430e9c0a383aeab3f19dc95e559d9b7242dc1d6438787620e1aacdd2c90d6556662f39564ab2f2c7cacac1fd15e9564e58e81fd15e5564605e8040ab1f05ac58c558d84ca36e2629c5df18a5562e5918b190da22c4aac4cb1b08ce2cb2ac1c1e52b05561e5828715160156162368b10ab07077435a55818e5a1ad40ea876eaaff03a430b52778a8249daa9cc2b12a7149ce2a09272a17f42fc598557d83623a0aabdd57b119d3406abc872d1a021acaabdc35106a627340fe89dcaaf3))) (q (q (ReplayFast.packedGroup 6 0x3f64a6053379c0a2b5a7cac12d095a179435b89dd003a3e540d684b10d5a12fc3e893371232143428484cb0ee64d76a0e952126ba195456b8e6516554d764699520a66f04b44ee84ad09621ab42f286b7003a3e540348fd923f652ac00f84bf0fa21fac12293372885277609684c913b94c2e573846d15c54a5e574823d15a149de48684cd26e924fe904893e93bb04b425685e50d6e06144ee9375121936a66d4939ca4bf0c0c17349dd825a12b42f286b7030a3f6426584c90fa212fca7a8019096201fc03782a513ba0d24706d2a5082d36a6a2b841693bb1794730907f15ee53c45be48a9961a11b459947bd8b2a168c45d46ad8bca3f6493b953b003104b645487bd0186163c25f86ad1b52108409695072b922fbca09844f0fde52f4a29412d9b521ab445487bd0186163c03f870921464b3435b8fd9030a102c20689dd089e241c46e88df1222244c467877529aa504c1148887074e04b43998017065e0c52096c44f00de12fc3e8812d099e03d4287815f282e501c4959497276e171446387a524be36f4048838f104a2c224eec0c30f7a22a46d486ad21461adc20584211c1a504c25f87d113ba3a04a5e9434a40b3984a134e0da14638349024da98d5a22a43de80c30b1e01fc4868da92a0e57241aa93629b53428c7ec84bf0fa21fbc90283551dfe105c157822d002e167c2d187cf1d0236a4a1a5205a1464b349024ee996c64cfc6954e0d8fd24b343e8879313be27644e88e611d42284a356c8a90f7a030c3568e0d17be1ac435993992b522fbc0c5840d05c21fbc2a080c31dd21e44a1795389dd31fbc2a080852a2a4a5c40d4e0d8d5a22a43de80c300fe38347748451089e241c03788dd122615a4a6c4ee993ba1ab403f80c31c1a1ef477492cd2bae4a5e3c48d009dd301fc0618e0d11521ef42cd8e930fda353c46746ad91521ef4061807f1dd624343568bdf2732021404382ad2a2a27a266cc415103d1ab64ee807f01863bac45487bd0d5a4b3435b8d010f12336440f46ad8d5a10643f683571a0127763f788a9a52e50543de80c30b1e01fc3e888a91c1a2774774939f1d264b3435b8085010e1034446881c9dd350544ee807f01864a5c4548e0d1dd23a4c48692cd1a013ba694b87bd24ee50544ee807f018622a4706858f0fa256324eed30b00fe030c94b88a91c1a1ef42c787d10a122772706ce710d5a276a4eece0d11963a4c96689e313ba010c02083af1dd2284a749c8cb0d5a3a4a706d5d70ad2116c9bb95d70d5a55a420f82ad0566205403781bb2af63834a81530ba52e030c03f930b1dd70d54775530b91524a5c3de80c30b1e01fc3e8930b26b94e7eaeb85692bae1ab44ed92771a9e107c15682b300de06ecae0939f2a05353e1ab8409010a353aac6c2b726171ab420c8357261656344f1535da59a3f649ae89e320a62772ab4c357069e55a2aebc6b72bab103440f49db86aa276a9cfc1e5018d22a62c7929701861ef49cc82ad0d66062c3588541282a01fc3e887f1273e105c4f4945711520b9a9cfcbdf17de0b84abd87911f3e3ebc00b5297a73e163c3e8890d097e1084a309296aba72b644358adaa73f163ca0a8e81097e1f449cf55cb95ee2dd45be8bfb166553d639994f4ab931ac43598569030a01baae1cb0908da2cbaae0c9e313ba563646a804100860ec41dc83ad14255056061807f282a3cdc032958d06aa0ad400b95af8316107aad4c7bd01864e64ad2c44f12195636a0a80c30f121ef42c787d12af6560e1ab88ceaaf7278c4ee905313a155a683f89e2a82b1faca0a54d196ea2bcc7748b08a82b1ef4061941527da0634a1094d0aa4f217c44b54d1897e5342a0ac7bd0186163c25f87d109a2116c03692cd1fb21ac412594d1282a50961aa942ea82b1ccc3959425282950be3c6914f272b099c00b518586aa550a3dec0c30b1e12fc2ec85e70f7a1fb422d91851ce24e528c2c5d909a201b42c787bd04961fbc287850d00d6116c3f685e70bbe2334464807f097e1f448c2890711be244ca1795692b060ea4a3b9526aad303d41038163024e0ea4a93d4072a4e2bcc6f58adaaa4f24aca0394171a56093411782911802497aa5dc33328bb2c2c8588acaa85f179c9cac9dd272a37ac4e851858fa212fc2ec87bd0fde532c2f387ed1a0252a42c784d100da092c27d845b0a122334061807f230a062c77a8418a30b3bd48c2540796da1efca1e5185919a232420c8eff0d5650bc8a747bd8bbe1764061858f097e1f443de890d084246149468b8111a64a5e56f8af7047a42d48d04ef393c627740218041010a021c0418021280e2e6a3dec5d908b6179c46688c90186163c3e887bd1ce254ec4f189dd008601040438083280e23523dec07f01861ef48c285d909a201b42c7824b0bbe143403584fb08b6142425f87d1252e3bcca2e539f8f524e7c96ed52715c13bce22f8ef2a52f17642f385df0fa254028c2c7f10f7b1764268806d09f6116c28485e7119a030c2c7807f0fa21fac12592dd121a50943de8e7113c62774021810f1dd24a5a3ded2af0bce2324aa191850e561ef296ec5d909a201b42c7824b0fd6143427d845b0a12179c2ef80c300fe12fc3e892dd0bce23344649543297646143e885d90bbe5054395941aaa870214043808329ed52369a18b0a8f7f2cb42368b068f7b1ef446688c90d6a) (ReplayFast.packedGroup 6 0x4d422c7c53d0031143603692d08a131ae42b592a5025b38fc20e830b057103d6170845e81872dbc6258b74801f0af43f6800e80ff179400c818b0d71003e15e812d0a121bac3f586e500fe030c25586f10bca03d425686b9259200740c78c530fa254dc48f800e80ff04b428486eb17a20af407a857500fe12fc3e8939d09f6116c96795610a1a1fac31e949c8a130af407a812d0b1e030c00e85e5095a1ae40d9818f03aa1fac265850924f2143448c87708b1f04b42ba80f500fe1f4445985d90c264d446a78d8f095a1a9c8d991d91196163a6c7c8b30bb20af407a812d0aea01fc9a886131a9e12fc35c818d1b1e36a446584b10f1a3bca6d4c7d11cc2558483f95169b1f1fac15e48b3825a15d427d82bd01ea1aec3e8845b259e134428687eb0bca18f493c8f4f0dce01bcab08efc8b1f0ab477442bd9166363c07a858f025a15d426885e50fde116c35c86e50de22f4400f801d259e12fc3e88da9031e022c04482b7065a0af48c590d72ab936a607a858f025a15d426885e51b1e51a43f788b30dca116c35c86f117a2143c28692cf0d7612fc227956103163984484820727ee237c0b094849b1f163c22d812d0aea13442f280f511661bc46d486e509f61434a958d8e9b531fc42c7845b025a15d426885e501ea22cc35c818b17a2113c28484fb00fe36a4484475596de1d5456f4da9914e4dd46d448b39f0a163c096857511661fbc26885e5003e00742868509259e116c07a86bb00fe1f4493c86b90dce4b240c7808b0112075415b826f0ee2237c1d68b9129f93e162c7812d0aea22cc3f784d10bca4b3c22d80f50d7612fc3e892790dce01bcab09518916704b42ba858f09a2179407a92790dce116c35c801d0a1a142496784fb097e22cc0c7952b011607543b8925f1f0a0ada92fc7d1280e510a459c12d0aea163c26885e501ea49e4373806f08b64b3c35d84bf0fa2558474094b10b1e04b42ba9457259e116c26885e501ea49e4373806f2ac21ae40c5801f0a1a142427d807f097e1f44a3292a50692105c16a925f1166229c3b8820528da0f741d35475966610e457b5457825a15d42c792cf08b613442f280f524f21b9c03795611d02143427d86bb00fe12fc3e88e490c8652c42f286b91c46007c3e88271288622cc4538cdf0286353c83f525fa4be09baa1acad316962d34580825728e9507e5908c6b1665501eadc95b6a73b233435291b29e534a941a495ba9c1b2b4412b8afe93bb2bcc6838b2e9167179435c818b11662774794801893bb16dcaaf48b391660ca4aa9458f8b1e132c061458f825a163c37586bb00fe12fc3e8951926a227741568bc08b1f1fbc2c74d4f92420d2416a8e0c93bb1bac9a889dd11961e448d9818d1a012776ab082ad0d4e15044ee91b31a9e106a9bac2a52aa53df602280410c85163e265812d0dd601fc25f87d10186163c7be9464a3b31ae44ee91b306ae53b27bed351055a3ba4465879123660634abd4ee9a6a2207c35389dd2ad246ca34ec71513cd0e1e16b881e81eb0e1c09686a10d3e1a742ba807f097e1f44a0f80f50e521ccc39a94570a1a13ec3f68641259e42dc15b8ee91dc6462c1a3944d1d0224aca2087a50122209456d825716113ba69ba8bed17a1388656e8b7b163e388457a437795a22cfc8588ae881eb507c1c3812d0d421a742ba86bb00fe12fc3e8939d17a21bc437286eb286a362400e801f0962143428787ed2aa203d415e91d9065a462c00790d711be233c1738377068e058ca038ee9292e3ac49db40f5889e46cc63f834f121203d47be88df02be5216a0b94971b5a4eda9ced41f070e04b42ba807f290a3624a5b84d1259e1c1c00f87ed00d23e34aa882b90fb24e72a5bd485025a4d442659435825a1a8403f9434a90b507c1c3812d0d3e1aec25f87d128de12c4a0e953b2a3d50d606189dd23660d5c7c3541f8fde0e1a9b1cb6926bb2c646358b2a870f5214096838726c61b94a2b84bf0fa24d72a0cc30d06121f3a92fc30924bd4d8ea42807f025a1a841c38bd1286a5064a178bed0dca515c25884bf0fa21faca0f8b7516de2b7c9b1886b17fe2c341a38ee2a83f3a0425f94610f52235411883b11716568c57e8e6515952fb62278beca83304b41c386e528ae363e35d8b81097e1f4446995408eab37ac57b4387a90a04b435d84bf283e04b42ba94570eaa1c1c0df81bd00d25214a1a801f0d4201fc25f87d10fd60914a0c8d8f070e533aa0cc6bb1c7e10641a7945320fe374c5ba4755a8ae521425f87d10e5250640969457290a1aec3e887550e522e447a74755825a15d4a1a941d0eae1d54373806f065222ec440830d290a1a8403f84bf0fa2106c22494b6a90b50d4258812d0d3e12fc3e8953b283a50bca2b8b810d76234c5b38b431d622d42a2bc4cb286b04b403f80c30aea1344350850d0d3a4d4437089dd23660d5ca6a49dd86aa0aa420f412d825a00742f284ad096250d44ee543787c23e2aa1ac90d0d6e3f64467840b23f53e567678ae093bb3e5409684ad09621ab4a6389dca73b1f4425f94cb003e4e743f6826f25665212a17c7330e6a0062a13c5a311155076395872d003150561a488cea73f2c143688afe9dbb3b745b1539d896212ac00f9257097e4dd63e89436a6c705acab14f958fde277609684ad0bca1ac409684ad0bca00744ee8f950d6e)) (q (ReplayFast.packedGroup 6 0x2dbc3bb88910fa22ccca3a90b514b63d8c34e8b21069e2ef42ef83c3091239245b38791271e51b44f1810f031a3bc41374bbd96862df43bb8aa514d228945a885c5271e1ddc8d09193118e0dbc26183391779422e5a18b7d0eee2b7c3e892c116ce4e3c38c871b2115440e1ab92a0a1172bdc11e8aa514d228945999475216a440c845836ea5832b7c5a18af7047a2df43bb8aa514d228943e88b3328ea42d434e848916a21c9439385c5271e440e11e87772342231c1b795f509860ce406b92c08d3b2ccc6888b0c8b77083c5be800f16de2b7c3e885bb2a6e36a45628b670d3a2c846bd8b3292a7016c49389cb12a5360643a84db0f61254e5d185af1b011a76af78777254a57b4230869d1ec62ccc6d48b672a6e2b142f58aa5144a0f4c0fd903509220c5c21e895316a23d543a5912b11e2016cae087a492a7176433083c31d8618649a880e5055a52cc4f1469dabde57b46d4869d10b621ec43e8bff245211fc58645bb841e2dbc5a187f316fa1ddc56f8aa514d228943e8868916663d8c4a985bb164236fc635883d0db61b4402d894316ce28fc4e18b0d09122d4488185330b0e21d43d844898e521222881c7770b8a231c1a183411252130c725c4d9095116ee56f8b7d16663d8c3bb88910fa20d248818b670da24e3ca3695ed00da14ec2dd8e4b10f621f4914818b1b9a1062725c91b1c9551b63688aa514d22894afa8c7100b6249c4e594070afa21d45ff8b0d288711fc23e9228a80f2e8c2d781f30e99440e2df95b7254a57b4881872d0e5648a4a3682b30f221e3c970cd6313c5254e5be800f0e12254c29d85bb0af656dc35d942d0bbe0f0c35c94071ce206344f1495396fa2d0c3bb8aa514d228943e8895316ce4e3c7b195f52bf1254e38487f3154a29a451287d122062c842338429280e1b6c36c8a3f2bea2c34970848912a54b867b18947124e263c5d181cf07fa4b841fd540798d62c82881d2a52bda0d24a038bdf1a26543c4f185410f220ad47a7841d0316440aa03cef3055a2f046b1841d13c61a9c738539ba6a24e6a823c2ab29650f0e3c78543280d083e82383c3041e211c75395a320a74d442ec944301da5282107c3c30fa2083c56c950920a62bc2a84c00f0fa254dca848abe841f1f441e1800f2bfe083ab00c049051d083eb00820f15ad5806a30953720da234c595865b156957b61a492a52bd957fe0078da8abdf211429d85bb099e1ba42bd420f841e5184a9b8aac9bd3025404b84948d3b1c2495283492bfe344c6f4939b1d86162c34e95eeabff4d4415695ff1039408600a9020abff1a9c20e55b9908614ec2dd86ef0af550262dd857aa66f57b478f9408a4e3435c48643c38fa20f0c56893370fa22b3c46a8b8b07ae2b2c55692712b710f0e8368b2520da0f0c3e895fd9c0a2caa9fbc9c50b5d392ea2c88bb060220721e1ce4b07aa0f0c1ec87d127ed57b620c8417030a57c2adbc845001e57b2244c5bf0cce122409193eb2bf6211c45695b6a1971c245958afd156a1c548658b2694971e3c52555fb8bbe51e431f84e709c604846b68f7cabf31c6438d8ba3124e1b5cafbc43d11ed4fde59293f722a24dfaafac25510ee0242af9c5630f494fde9fb8afcabe30ab403755ef855a162c5e08a30abdb211429d95eb8dc615eaaf4c03d00761ed2af3cbd1273157963728915079d34fe18e8d3e972711045c95047a08e46326e1c6d51b8536a62ec86731b5137de3e884bf1bee0af2215c927088e10ac5d155df85aa26fa9c7c4c5107a1e92823d04715b241b459652398dca24549c75047ab461f44344886b2bbe27d453a88d51a56093462588d30c8e3e4c5708acf17160f5c5658aad154657927c9cdd31b0e3e4c6aa8bfd0abe0b2c0d58587208e48e2af2d5b90bb21bac95e55e395a61c5456b55e19bbe233496855df9d0223541ea83c307b22bf455a8d2b049a09dc55187a9164e12fc8a89537164957761a38dde9a1f343c1b555db8dd6493448680c91901576606b95d7886e0dba0d6c1d5035a0812ae4d24d0cf64472ae0c99f00f956de7798768ab5308f46c355a38fa25182968cdd325a22ff2ac6c0f9075555ee09084e3008955a65bd8b1f1b7e2cc2ab1d563159e542455a556391aa55761ea83d715595566072924caaa7022c3968e84aa971c54593554187a6123aa9cc0fd20bd54de33d8b96aa57044c02054a3a9462d32a90c7810f612e5e2ec8b96aa2f31cca8b82652ab1547e32285030c7d510e2ec80ed288554665e089e2aa2f08946395501885e0cd41fc41f583ea2502a7ac5d90dc2567aa78c41d101e4b3435b88cd0bca17642ef841d056a5402a6cd3990d6a2334407841ca99f0c8ca9354cb971e2352a63c24d1a5553069a88cfaa96f151c966453d882214f435c54b1889e2f42a4ec47f08fa005aa42c355083e0c540c580169ac70d5c6b1546da926079c91454658a8612f440c85a1056d515e73882b5045e150440d83111119510e9a8861a8a130d240c6850917bd501e27184bca7ef49c455a53758bca1acc35881850a6e01ba968c6bb0a3e1ac2950c18d17be46cc20c86b926a23bcc0df856b0e0d497e779851097532ea404345118ede14443b65229802a440a83fc8cd083d3e161a792a09e9f21f49144f0ba9263c2a779c6e32a953ba62a0887b103136a637086149b1f10fc47b48b3a366) (q (ReplayFast.packedGroup 6 0x104a8f563fa4e214ec40c55f38abe57cab1ec77715e158ee598842315e93e5e3bf8f96948f1504523563989b22faab1bcbcb05ae1172b1ac1d903c60582b19c8f311ee4b2c4198429166147be00a801723dd58c6a388d4b1615500629d9400ac5f01ac2bc8daa8ebf1d7c5b751038bce440ab16c56b0d7158ae5898e0d191e2bfab14cac904ae2bc2774cea71dd1589e084905ea9cb0b8c4904a3b905e28ea459c6a111653b7676e8b768047008c5a64d93a9ca00646c956259722562c76e882b1b7e2c949738b2a80472cbc5b18ac1161207ec0115623816a049aa9ad53511e9264e0bc8993064d1ab63c785430d593a7e464818d1d3e358ab10c74b26b9292e2f28a4aac3f2d4c077961d964e31ac58a561b822a0102176c86501220bb444b5619838e07fab0bc6eb0bb2242c483844d21ae15dc2b694ab2499585646290b8ac1f1ddcb07561397621bc4b08cbcf1215583e60889fb0f4958365a8960b8b8a4002b04c5df06a60484a8f86a1018d581e30b8f932c0b44749f656038cb6196459d55ff855a358aafdc1e50e7957960c68086abb717643758df70c29570629d9376ab732ec448649a5934a25ea797c1851e5e043aadbc0c92695569e2ef834720ca2a8c82887330e6a32aa988d3112511568e598933d161554de9989350857b1764a5980eb2a6e0af49a85557877234c2aa2c2b5045d030e06187f0aa332db45b88b3d2ada38aaa89c1b5036e0e02772cee52a89543e5598ab518d62b1aa84c6e30b721da2a78cb4114a62d12a6ccb4f14a62d4a720ce41120d52ce33d92bc857b4cc415e54a1908a1d52a36c2450446087c1695459921622b4486540786aa10729f5c30b083116362e28777118e3e442c689f31a560d0c261904ca7ab0b8c9514dab8d6236ac35a53c5854a105a983c5c515fd465e00c9196a5f73a9c43e8fcaa11b423446352e1803603c2960cddb2b054a865e8869f0d42497e22782ad2ac2232c20e523988460f2c247508b96320cd4577505386ca18027c9c5d90c293d3e8ca8d1a9b531e44774801710fa35b2687c87d002d31063c78543148d2ef658d886f98d62cb23aac53b1ce116ee29d81bd00dd162e51586d113cd0fde1ab92a125f60052169c10f0a76207a107c1850d71043e1a4930700dd030e1078b6f15be030c41188ad021e213c4268bd1184e2bdc86b890a821f083c0878b7d0186208c5908dbf1665043e1078b7d0fa21a242dd820f018622b44118adf16de211c7538845021e414c169410f96fa208c5a183f716de2b7c0c287d11de6043c394858b15ee08f45be8f6328ea42d45de458b86924a94a7843f7991a2d9a087c1851de6497c0db94d88187083c56f87d1001e043c2c583f716421d5406185d90dd6243430a8b331b52108433d8b67158a0f4c6b540c396ea2dbc0618adf1a56095c586825104aa09345908b431aba2ccc5a18aa514d228944488a5b1fee2bdc91c8b6710de482468d8931128641f44ad8c29068624a426184d70c02254c06c486f96ce3d3c5a147558eaa1bac6d48ec328591d565908adf16862ccc5b78b7510d61ddc5528a69144a2ffc5868ff71aba296c0618d2b10de2bdc2c4824d24722d9ca16871b15462e8c562892707a6109c6b543f7841e043c0078adf07ee1bac4d38af7047a42d4aed43f7841e2dbc2c58b75021e2b7c3e883f71a56093412a825704a22c3406184d31686357456f8aa514d228944488b33251a2d9c7c98af70eaa08f485a90ed098631043238b810cae177c5cf8ac4988348246208d1b0bf6343a7c9cb6716862a945348a25134e1aec5e882bf18823d3e5c086572b4d31069048749124e16043dec9c7280d0fde384820f16862dbc2c58b7510d6043c56f8b3317fe2c343de8af7251a2d9ca1683f70bbe547c07c811b0eca2b123dec34f0e1248e422689a7285a1bbc5e886f10bbe3b8ca8f8ddb023603c49e28d4e8b17043c007820f15be56e42c586eb121a49c4599924d15ee06ec52d806f089e2c822c5c20f16862dbc08787bd001e56e456f8b3318822c8452d8af72472435c938890916ce1aec5e888a7147e162c5868f4f1be62b127a7c34707ba0e041bf80dd05aa5462620c20f021e003cadc8f4f15ee3e4c620834f266e079c23e92290a8221ec9a99513055a2f427c9c20f021e003cadc8f4f15ee31041a79337258211f423f88c91dd248a2620cadf16662dbc58688a918813d3e86b927112122f4445382ad0b162f0497047bd8e125794a1685df001e0f0cadc8adf16661ef4590816b21ae49c44848bd1114e162c4f18a3f161a422c09085030c891ef6af3844f055a358c4f18eeb06aa162c960841d0316491a087c20f0fa21a245be810f0b751a7635d8dd28b772dbc5ba886b154a28947c980c285a7309c57b410f841e16ec56f8af7047a043c5be800f166651d452d869d16420d3caff8f4f27aa3624169873d03ce062c79291b326a2117c0dd924c85a7246c2a0887b0b6a1ef440e82d328b14f561a785d92582440c9ea887b10fa48a40c591b329814f5624489e30f1e4f52960c47f08fa48a42a0887b2aae20727a7c5d90cc2422c39a8733245221f41598f4f08fa3a4c40e508baa3e048c9f595fa821f083c2dd800f16de422c0874f9f8bbe06341ab92a118d2107c778c73505660052244c79106aa3e7a087c20f16862b7c57b823d16fa) (ReplayFast.packedGroup 6 0x59a2b5ed6b910de191c34296bcad873fd41ef965ead83345c55956bf94022a0458a8b131646441458c56bdad762c3c5a9944921c22b1ab5dcc6b2d3a2c9ab5ccb452d6f31ac59256b594022a04b588b1490df2c6c4378b70ad6759a45008a81162a2c4cb58d105164559a6b4c9669161e2d4c3bb93e0acd359a4635969d940a2a148825699968a2b4455b8d7b164959fe56b8b6325be2c12b2fd65f16762bbc5a48dd11579597eb2f816b28d62b9468a8ab2acbf05ac589546991ee2d1208fc0c328d2047c2ec8ec70dd6237430b8cfb0c2a06bc0078bb12ba15936b268b1eac5f2b3457290b11639566e5758ad321622d32ac0c82515e554be5648ecf15cd457e0d881b71d0a1ad42c8876e9d3b0484956411f818651a408f915f1d39547e2118c069d3b030c74e811f0fde54260b58acd15f646447f595969d3b3a7408f80c328d21f44a84928322bf244c3728da10a22457c48355098bbe547c3368121264e18f42598599008a0d4477187912a114a0e865919182d62c6a865c89121964bdc0b58a0115022c54a358a45159a53a458c8b1110c61c5432483230c4a136c8c89283084224344119654a5070c8c1e3952f0da61b3c941552f86460f1c38a8eb124761314941cc27091e20dc9415191878e1c5435d8bd11d62345c91d82bf098a250c49c9600a03b1a1480e50cb912254ba74ec11f01861fbcacb411fab02432c061946926625a5c3e8919116362cf45838ad90676566c08f8b6b104a3a74596559b96c22a6452e8a191696511c2e28649118e3f846fa8db50ef61df40838925165a24dc19183bb241201240ac828eab03030ca34969723222db2865d191018651a4b4b8b6d165a0f7c56c90cb2ce62dac495944b904a3b3a998c9130dca368448390d70ada15ccac0962ea323030ca3496970fa25a648c8944b26625a742ef951f0cda4c9c31e84b30b3254262a3806b0dde566a998c9130cfe3684a8490d681730b8c99880b906fd4646b4c80c328d231d4865858d2321432e1a380c307be177c771965f2a3e4c9c11184bb2cf51636b4b892b07be1f442c6812f21963a043e887b3049a307c07c967f2d622b4456b8df515a55ac63e888251b6559fe59f8b4d1bea2d8a865c389164e2c945958b2f21961924b3f80f91b791636b588a9704621632b58cacd163a2c44b55c323104a549a2c6c58d2d562b6c4128c10ad575aac5b196af904a3a72b55c4671b66285c4128ac08b1b505c5938b25159e28145428b2f156a20942c65191818651a41a396992d2e1f445a08b73287e312c12684d3183e4c6c8c881e32d56177cb56c66d0c795aae07c8b4f024e37d48eb891316c95a6606194692d2e1f4408f931111be244cb4c96732d3b5a74b54cacd1fd62beab4ed69d2d4f2b5c7f58b04ad3b1f44b4d96a32d3a5a964318ecead47458c56596a18eee352ab4ed69d1fd62c02b4fc25707763502b4ec7d1106e20d451f877715fe27f453e8a4110c61c542e286490122189412884d9118e37d4057920917755a6e57e8acf217e378ab39d3112d2e0d1cb3088c90bce1794b398a0f10922ec448092a30702087407391fead332c7c5108a6515422d04a388add288a2d945988b4f0eee1924b189661118e23247f08df50c4a02bc904967309b2208c09d569792223c3c5e89390817302e40785469a8d22c6cb358b712d2b2db44198dbf16595a4e85b801528ed5a4611b8c16ad1f1ddcb055469acd651a4b46d59714a6538ab45c86316f5537604594dcad132c8c5b48ac7166a2be4af0d53321b152b62bc8858a8d351a4b3596890fa252b4af0943aa95b59ac2ec94ad001e133c265885905ca0b8c70a87391a0152b6b3580c30cf2176430c80e52d0a1ce46808f8306e652b2b44c0c328d259acb418851001e5a14b43c6792a595a162ec86e10cea1852b41c5d92cc1535e00b94d6ad0303e4956567f983e09345e355698082307aa34d4692cd62decab488630bbe030c336863d2cfb134c95d565f87be597ab3dd57314c551a6b359569023e1f44a3495e194a6512aa34d66b023e5784061411f8bbe030c336863d09c6139c772951f28d2598439c88cf264e047c13895731022205c2408315065e59e616d82dd070955a6ab4966b16f62b84b3c94a916ee3a7459a5679acd62dec43180c315c22cd4a1d966111923b3c4119672aad359aca4095691d0259d4061966b2bc31f44af0567791925982ab4c0c32cd652043bb95692ceb294cb185569acc22324b39882314a655a2b39c3472a2e307c8c881e32ce3524c242566f81f2093460f8b0eabc30f7c52995e116e559b6b3083df23ae179c2f28a9723fe08746805423a9b253c45298a211542508ab35c7ef018559a65a48ad3164e35ec55c513b81d60f8c33e913aaccf1a0c80e5665994a0f7cb3086830bce179454b91ff2cc708740215163a2c62b4ab30c3df0e720d1cae288cf255a1e3cab955e190d65782b2fd019152d597600e8124acb721ac59f53278d624c9c35c565997a21a8c4258f6cacaf42f45a85655963e2b346d98b10aca72bcc6938b2eaca32c945738def1569593e2ce8546ac9b45845b6564b96d62cbc5848a3f15b559265b181fb1581591e5b28b4116622bd43b28ac2ac8b2d2c42e8b4eac870b84b20c1b100dd5726ae48f92823f547cb20811f216d305e247849105d6071460b56418786))))) (q (q (q (ReplayFast.packedGroup 6 0x27c49593312b6f2c6ca1ecafb17fe2b32998cf99266250f473c84d32d594cc67408b6514422a845b68b4116622b0c5b98b0b0cae07ec19d83bd133227fc3a583911eb21c645f3409b92061bc435d891311a25b34b5c892b282e56dc04d9330ad9b0f7c1a391ff119e0e046ed80f081373e64b2f8b4b141a2a345288ce3169a2c9c5808ab9012239e44128fed06760ef412d839301fe03ec12e809b0b0e12745d2565facbe5b2e59596c99aae2c12b2fc5c50e2a37d46cb90090e9618944f085a92c7207ec6da8afcac732afc55887d32c720242998d41716762cdc5929331156d56de5b28b31158651146f8557b8cda18fcabd863ca98b0f84630547385f6326c489859123154cc638a8df0a2bf2cc423394729937164417d811f22be326cb5d8ff511ca4cc44838ec5121623342f385df05ca3adc22b81b12b2e3a14045808d090a049c1d7816b049a2c6c5668b1d0fb634aa998c6bb0cda597a8afc6e52662368448382e51d6e457c22b4c9b99360bec08f8ec511ce241c48582e50bca177c2c88ec910aa2fc42bb85731b56022c27a8eb707c64a7264dc591023e531464d918aa98b0bec5e886ef0d76164408f94c518b2505ca4b8e81125650d42e288c70bfe0cc4adb54c58b22047c62c94c48b230bec08f89112d2e16441e786bb0dca3634b638ff52cbd5b1e48896c70d0a2392b63c911079e5a5c3728d8d02d65ae22c8c2fb2d2e24442c886e51b42241c75b8c9f036e06c43b785b71d09164617d89111b1a0bec488811f2d8e3fd4b4b85910d76597ab63c2fb2d2e24446c696c59d0233fc0b58b13217a2c52b60d67f16c15af6b4b816a8b2324444838ec51216327c42685e50362134435a8e850b32164494e56b996262c6458a946b15662bec38a8dc09def3bdc59b525ba4b651f2ad9c16b2b1656ca491c5d112455ace57d8ab30e2a36d2b4acb07288e55daa1acb4b169e2b4c3ed9434aceb0f7c74d4e579cae3722748c6831d21520e1db83bd155d3896a9d8e25103d496e0b5958b2b69445e55a84631561355e6ac8abc983b416457f8b25156e0ef453bcb3b164a445c55b42fb85f6355c53b85df25d6134c3348b71023e307466fce7916f529de6ab8b4516a617145b8877716460bec08f8a77200219fc57c96b311d529de48b867f11da337c53b4d57a4b6520c92d96952cea177c17d86690c7e03e492d811f2d72294c5988b0b2d7a2b0c6ab8c7d15e9355e19d8d56ad7b0ef47285675a4b659d4a4156bb87be239ab3ad25b2cea5a526acc33b077a3562b3ac2fb0cfe496c08f96752d7323ac1ef968caceb1ddc92d9674acdf171467f88c6a8df134c2d38512a4b70bec48b811f24b619a4472525b85f6496c08f966f2d72337e48b85bf19be1da40ab91c90a3612aca3756b9823e29de48b85bf0ee21da40dc8205011629dab37c67f05f5496e17d8917023e496a1dbc3b3076e2ad236ec4310db935a658d8b3d165a2bc46828abe85f70bec6b48bbd2cde5a34b59c3df287559bea0694812d1a54661d883df2cd258aa6b4d51905f65a3417d8d69281b50345b4551985f654626b4d6b91ad22c8c5a28b5316f61ddc2e288c71ace32c419d966e9ad3508c17dcd69177a0bec58c816b16560f7c61ecb05147e2b5a17dcd6905f62cd4a3e8b2307be21be5878a3f15c10bee17d85df1ad221bcb598c3d2d6b1b44ada56b38bbe0f7c1f186b32d1f19b4711863eacd31b446358f9915fa40f45675533ac562c4a17dcd6910de22445de82fb16762c645a487770b8a54cc84588c6aa670f7c6a58b0485f70bec5918b4516a61ddc2e288c720020cec57c83df161d0beea9982fb0da205acb5a553387620f7c1f196b32b161b44b154d69ad7235a45b0877716322cec5a485c52a664004577553390de35a45b08777023e318459d8b490b8a2c646a58b0523fe59a26b4d6b91ad130f65898b2515d20cd423386b302ca30f26b4cbbd2a6635a45918b4516a65a3c57c42fb96262c9457483350852119c3bb88c70b860beab4cd699162554cea998bbd96e256f45de5533823e3134a995643937e0e041c18bb92c855ae608f8c4caa671a246b48b23145229b45548b4516a6512459a95330eee19242e288c71fc2359c312833b06820d0c90480f909b2136c5878c6d183e24b4494830f12de250c24290a9084a070c1fe8293129d35a608f8d692b161b4447596998d0a5a626b4c8911ad159a635989bf2b8947fe1a385e70bca47fcb318d949ad35ae4b5d8a011502441458a49bf816e06bc078486f8d7621bc4df936290df1aec43749bfad7a177c35d811f2d8218f447584d3137e5b141ef8acd15f61f5c6b449bf82d65af408f96c111d6177c31e850d2cd24ccc35d929f07be3b942718ce7239222bc45585710e0e06f4a9f8a23137e088c40d8b9115c21f5ca7e56c39ca22b2ab60c66d2d792f9619888c517ca0e02b5ad6b52d715af644896692d7a1aecb5c811f2d865acc47583df02d64bdcb608b14ad872244b3496bd0d765ae4b5a96c307c605aab61c11f11d55af635d96b911c21a14b5a86bb2d725af4b6396c29a0b0cd468256c3ad8644468888af8ad8f1434999834707020dfc0de80f100360912b62c16b2b6a2c8ab5cd6b916255b0eada96bf96a6345c5635669823e1aec44888e71b1a59a2b15d0592c5559a643796c32d7e21bc9b1816b07c6) (ReplayFast.packedGroup 6 0x5ac20a4c09b0dba2f4c8888d891d6635940a48aeb169e4acc431824d0f661f6c56941498136362475991111f1a57240b583df256631b4137801b0452089467e8f7f01ce052465288eb123a4cb42c655c995ea2d94a11ca8f18d935966b28b27264f2c0451f8ad2a62b2b3ca448afc9acb1b7404d8bd3222259bc98a8f8d1b1258c43e9969b2d464c9c6b283e32d4a208ca1188cb0f221e3c53180dd1f0d508eaa8963ea64f4c9cb578bff16114c56888942328754a0e4638dcd17c9444604d96bd1b123acc3849111250631b407c93151ace2da298acc6d07be57d42e280f90fde23ac3238628a5074a0c437c86f16694a0eafa85c51a962bf48bcd39f18d544465778af90da244425e9c09b0dba2ba45e996971b123acc5a08cb122f2093495951799682335e7068cb097a753c45a28b3b2d32546473746dd84362dbc3bb95c90437574410d8bd30dba1ddc58d46dd8dba1b9448981fd079e3a0236ec8c30e561cb43a086890dba1ddc50c8a991bfe2cb45b882e92b1231ac6df86d90db610c4a808947131e009209ac1351a812f4e94195d104361cac3968cd7262a0d6c8bc86e51226241c48582e508ae06dc41189130cfe3fec3b98b1f0b4e218c5e98894a2f32c8ca408b11164645c451d4cd78436335c0fe89130dca242c1ad890705ca115c0db8ffb8cfe45e266bc21b066a1d0434486dd2c162a345068a51164e2d4c635846708461b6436d88c70b9617242f9843107f20db44a18211125128ee48b87ef0b7e335a36ec335164a2a245048b45084631ac2338dbf0ac61b7210dd5d10e121a2451d88c111861ddc52e8b61167a28645a58b1b0c922cb42119589247637d431283fb07f2129487a90a904363feaad9cac723fa2c3a51dca3b25072d2c59e85c520022c6a8fdd4811645031635b80c523f5433e00a8019219d28ee51d80b1163e56cc591835b159a1f6c94150cf802e28aa813c3b31a220da411b902694775744ad9870906b602c45918b11122228ecb1c8ab294772c645898b15247619244888a81140251ac52280d50792345c0fd86bb079e242c58e84211d4a1244238846f159a28ec86756398fde4074b6396c4ac1b15cc2e055b391de0d6cad955f591de03bc6358b26aba3026c5b787772ba11db634082010ed9574604d95c99686583459055a781ae1b4c2ff50939fc25664493909301ae17faaccc837047e304209dc7d7027548161aa9204aae355c4a3c536580364d92822c913208947fe2ef91fe9d3b006c74e518586ae46129c2c6eb2709543639a950caafb1d04058534b83ce4d2a02ec35500b9497e425925eaa0713c4a8154d38f1e534a993c891264d500e48a8f0f1d5a4e42804c3930212041ca01404b8792012a215cde9085500c663b803092a740244a9413ba4f604ea902d4132409442604c91089e5f3cbc03743f7831a0fdaab7d2af2add04d601d81349da349ec76855718bbe55c29b2d3650329411633a90449d4b136c7524a37a4f628da74ec3531d394f7637595c885db1f4c17652278052489a8c2c8cb230904b61a4812ca70b4e147c951f1803247c29a5c08927b946b6036934a80bb0ad402e45ab8c9216aa3c1c349235909663c18258a3df00648f74ba9a99a2ea2abbc7d72be9353e0368d4eaa93184cae855038f165522989c1e72625534e46494d2a9ff1794acc514f86aa453a3b2c6570ec94c8600f9320a5b31af496c518f866a463a7d5c26b1f553b964668ee4a7cf0f74ad352fb80d24bea993c7af12550f0e2f283c2a6331774a7f4f3d866a3cf2980d50317bd36963c68da4a52b175c98052258c3e4f9a8c8c5d926313f161358fc49f531e447d44f938dd63e4a5c3c35b170d1eee46487baa197102cabe46398c7248927c4c4ad1f11219617292948e2f025404b84968b231c5c17dc1f30e95096643282590f65047e43282f90f65027e05382f48137047c17d85910bd2026c04f85df0cda18fc4759327253e4a6c22d851c813f047c17d85910bd2026c2ef85e90cda18fc47593272536116c83d939302960f9204dc11f2196027c865859111a2505c8c8809b2d66505c6b28b3d1696511c58385c52aed026e17d809b07be59ca6b2c863282e3e64b669639141a2a345288b2716922c0467196d106763bbc8568777084a109c6b288c6ac73218cb2f9639156a5a3eb478afcac735b242e2911b10c61c546fa85ab0da6402431289e109b61364b1c81fb13e603f43bb87d3118e0d0482f892906360bb44a182cf09254646a0b8b65163e28845328b6d168251c45a78b31158651143bb81fb118e3f84312834106861d3c38984d9124a3672865c2fb0b22565c8c887d32195457e8af8b1ea8e70cec74088c68137047c04d809f28e55a56489918aad1f35640818df51655326e4df86b28137026ca398c9b0bbe1acc4df95c50bbe5a3a64dd4730136326c1ef834723fe1acc35888cf137e12ec3c982230705326e17d8c9b1226505c740859112565ae4b669631276e1714b4a56b396322c54a3596b2ad2b5a543e991372d9d5b465938b4916022ae41de8d6aad9f39e401e87d3188e171426d84d9118e0cec1a0834315622c2449289f3104a0bb45d156cd966e2c9455b8d5915fd4cc65b29471169e2b0ca229075161531862b688548137047ca39809b013f0f8c630409ba8e6326c17d86bb1226164408f809b0bbe)) (q (ReplayFast.packedGroup 6 0x24dc5e18049067237ba018d2970516012c5b08ad90e2a48ec3248a9914ba2864018511b83e61d3a623c8370a4100c63f08323047a0f1c2e28fbb00620a3c31280cf01aa012449a893724424d1c24d87a880970a2c94b85c50fa6012c50a8a59152a2b5c1918c27106a20dc11e83c70eee231c8c9862d051e0ce42618bc31a36494caeb404b85164a5c46881490fa6311c0258a75078e4342025ccb1049a37d407c86490b8a1c5431284d909b6446ca3991eb00962b2c556834f07c20eaa8f5c3c7064608f42e287d30c92446c7dd803121260a3c06a91ea85174a5c2c588d102922b745b2944524762db43eb823d078e19243bb8aa114ca28842e287a91fc200c46fa8d810986033c06a80f928e64d1c5618b0b126e0f841a780490756093414552978b162cdc59e8a09151229345928b4115a24a5c178cc27106e20d419183c70fa61ddc3d482f11cf2360424d84c7135a26bc4a5805b08e210dc2475473866611b41d99008a81f376c83c52f58636225a971c90729622422867caf125ea2be2813c54300fd3ba62a188209a1f1434a56458b91a205242c586cf92224a2c37786f126ee327c484458b912254c42c58d0f166a2d145b48b53289248ec2e28b710eee19245548a6d145215f4046808b11a2052434490cf069e572435d86cf26024444a088b7718520cdc19c92e29a1f503c2c58d0f0b8a0234045889111a205248138b6116561ddc6f68b05069e341c35d93011dd244462a0887b1ee2300c04350278da251cc6838b2c9a1f162c4688149167a2c943bb9111204e150443d834f18063dc404392652599162e448953111a205242c58d890e7a07840f281e7224a343c5b88777219d485e1ab8f25236649140635125869e485c1d74d0fa81e22448928d0f0b8a1ddc77489db28e637b4ae88b04a24b2cf43bb912513b6409cae8c34f04de0eba813cb2508722cec5268a0915fe2f4c199846d1bda301c36b85cf0ba2409a2c5c8910b1654c653c89f915e22bac5748aef220a2be22c5c58b168a2da459a8b53289248ec5b8877711a2052486795c90d762f7c5a286cf069e1ddc5a986490b8a2aa45368a292326231c6b38625067203e426c8bc31a360afc9ba89ef293a0ea41d883e100c617eca9855c996d2508cb5f458b8b16503e0778d07164d162ea0788d10292162c687cb2d2b7a341a2c5c5c511221ddca398b2b087237b4582834f1aaa2d8c7b88d070d762f7c2c582b5293a107c244818b1a1d52e642d8488a8e743e4b4e540f91a2052459e8b250eee4444a39834f1ee2503c68388230d762f7c2c58da9056a11fcad74f718f1e3dc2a39caff17a60ccc35d940f17be344c46388230b16170c6d483551f01508e1f093278d0a39ba971c62509b224a44de89430a5e20bc3fe5125a2223ba6774843921f235545b15111964a2fec59f4ee9ad3a2caa107c541041e3ba2867cb53168a2c3c19990bc9ff747d400a8dff219e006400b9197277226ac4dd91049f0302240c586b30d7215ac7a1850d0e0e10740de83f719fa151c00f82b899fb150c15a808297a72c946838b448dbb52e458740c5818a2b94588809b16361cac36e96970dca244c4838b1f1046218c7678acc8dbb2c6c59194810fde245c33f85bf11da4a7c95c40c599fa2f4c59e8b4b165a171436e8b710dca244c062928928e62c1a36ecb3d01362d2c2e2872d0e5637fc54c8a1914ba31ac6df86bb0db21b6c4118833105620fc68d8b6d16d6245c6d486ad010a599405192210db92f4e67e8ffb17a65a5c3728913120e4a244118e81125603147c08a51164e2d3c5a68b010fa63b3c19d8c292a4e30447778321244d031648986e51216435c5f8928901361cb41ef966723fe03127c0c5c52c62231c19d8afd1d9e5a8a5e9cbd3164e2d4c6df94d91056245c5a69665264d2f4e3bb8ffb0b8a026c395872d0e823e0488888c706860d045e98a2914da2cd45bd968b19be1f4c26d84d9124a2b844e383231d9e226c41a85ac97a752541a383df23e210a46358dbf297a1aec4118bd30d5a0c3c1898c1f1ada59ea888d6311a96294c5874f819ff6026c395872d122e3e043f796ba9f0317146a58afd250a3e045874ffb964a3fecb4b86e51226241c5a0882310c63b3c5684ffb81361cb439590cf164a2d14a788f819b7e208c51d4cfd81361cb4395911515e233f457c86e51226241c6d088231d6e0b9403781b71f023fec854d52f15e93e0697183cf21fd33f65738dbf14a6208c51d8af48527294c882414982922c845b7877716a22ccca168b6f168617145c084670c4a2d9c6fa92090d1213645a185c514d22a945128fe1118e0d0c1a08bc31252346c4b6842521520ff41608293092607cc82f4bd3868e0ea46b9967b297e3e0236ecbd3163516364118c8c8293026c38486dd0292230467e8a5d16c22cf450c8a9916962c6c5968af10c9216345b68d891d6637d431285ab241203e42528c6d160e041c56c9367241e24a421289429acb1df491089291a3625b4212912499fb1ddc0a4c09b0dba05245b08b3d16962c6c57885c51b123acc6fa80f918da2f4e6a58b068b1b5a5c5de414981361b740a48b1515ca2c4c58c858d1b123acca11458d962a2c4c58c864915022804a35809b0e122bec2c68b1f10c637d431284db09b22fac56687db0f65163658a8b1316322a0450088912d2e) (q (ReplayFast.packedGroup 6 0x47ac3c78791203147ae1a780311c86406415a94571ce2206c1258541111a0b8478550198cda177c680957b2a1a11f47cf4ef1869e406408d83e120a21ccca4e92ac941b177c7d88a0d1c7b3ec42ef88cb13b2063471e8c69083a3bc474f49d98f221e3c4658f6b1e46010c4e889d9010e01040428083144e23841d583e69f63584c9714e3d92064ddc29d92cc941b233c3368a0c99c732ac1d54a8d8082010c1d54a0d8bbe0d541ab8f230a8628345d888ff2375283635692a11c9905268f59560822326fc087d5df083900c60878b49166e04445a6803125ce2d4a018c10f169604445a688d1029200c4b4b8b4f19c64edc412844d0efe0d241ef8e3d06fd04460878b2716922d2c59b8a51151a283401888d1029204440778b5329b21ddc5298fb116022b4c3eb8f6317fe4e3c43a887718e257e449387bca20b231c2fe84c3218d3ec646881491f1a0d24b3b94b082235a5c7d895210f1e04427d8d6970f2249ca088ca310bce3cba087c8d1029200c41a48111021e5a5c7d88b3d167e2d1456887d720ce0f7c6ef4fb18062043cb4b889102223ec4888910529422daa882d1112cfe1b44479882b143a2a748825111a82244427d8c031021e5a5c08885c51d0223440a4834907da0f7c7d88b6116e256f432492829f630f7c1c486891f622d8c5b48ad70fae377a7d8ce8106b619247d88c8d27d15286ade8dd2a7d31714514944914da2ddca088c291bea18943ff80af09b208641a24fb19f622d8c4158b689f631714740835b1f62171459a8a2928922aa45bb94111d4a30a4417882d1bea189490480af09b2250c68d8949137208646974fb18da24a0a73bcb2f2c9239da69ac33f1251043e088810f281a50a4a54892b191a2cd47ca8b7a821f3ec4468814900620d24226810f00361bc45e882432b75043e7d8803111a205242268d350222007c00d8e810692269c4118ec92b7608c4121821f021e318495a85770ae6522c243808d09ea1e9c3e885130d0a4a7269acfb1006223440a4844d0222221c1a483df1ef20dfc2e18243043e08745e8810f256a107460f89a70ada527435580f90ae651a42d293e91a693ec6088803111a205247d894a9281a2474a1494a1191a50eaa50c34907be4ab453191d71c8a375caef93fd86fa10727d8c11111a205240188349089a3ec46ed8793096e04ac0c581852b76577c12292b500da0b8c4d389090d7651a49f493fd090e02342e08dd5253e238446f851aa7fb0444468814900620d247d88ddb089a04ac0c295bb28d2091417189a70d762324ae280c927f951a65928b41167e5abc56853fd9b224fa63248b2b26bf2d947fdcb632d5e2b5a7d8c8d1029200c41a4946911a20524018844d02220d2409581852b76091417189a70d4a50526eacdd514c504ae1a4812d083a01b403495df1e5104464688149006204ac0888f8d86921e4415a8fb127fa21ec00b818b083a52849524111806204acb4b88d102920d249f48f8d295a362409588d1029200c41a4969727d22324b308f8d02224d7ca56818d090e005498091b308321654432832b0fde22e2088d4ad031a23241a481111e4a079c89a941708423a4c0648ffb259952b60c688c91d3e519435c546d88fe047463653e9806223440a4834927d251a62f388cea7d323440a4803102560d24b4b8f8ca2232dc45708bff161d3fee35d8d9128d1044606e8111018d3ec643e82b327f93e364488f71222202140418ffa825723440a4803106923e34464878f0f223cbca06891d1a0250a40c686492cda475ca1d8fa10da23ec40958e9f1c7e36247928486825706341a492a506f614ec063812b0d713ec66ea93e89f43577c12282e11ac53cbe1a4844d1e5e57fc78f8043010a020c0208fb09e5f2f444d388491e5d3e36468814900620d247d082b524e624747c6822f2cda09cc187831110a53e36468814900623e84939891d056a090cb36946d021e208ca56856d18063e3435a818b248e3bac21088f5287549ce15a801b0692113495a841d030a2ec4add955b28d93e86468814900620d24a5895212a6249cc1bf838507c626fc20e8e3f055a0acc2438fa10116020c989888d01c25006a00806ea4e74a94224853b1f4234042f3818d17e61ae493982b6aa6323440a48349048a577c17182e12ab6105aa32c53b25492fce42c94ad17e53e862a185e51c862164a5685771a263f647d0873c9c8717942a18e4328ca54ecaa89278aa430d24a58844d2a4249d41bf83e3137e233c7b88c7f0bce52fc0418486aa430d2412282e32ab63c7aa58d0791ee2010cab44509869214240c6812b025a0dec063534796822b4450b8ab6a52f341c5a951eb8d4e106a849d1b3057127e61a783a6926b1364a904239926a346c0248239051d162e0c2841e826b0ccc1d981351bd9136e56883c715fe38346bf403191a205242c5803115e22bac5748aef15ea171432490ff0e2a189426c84db0c9217143e989f914f237d465880f9049a2fac571834f07562b246519577205e27cca9c4031a52e162c0188b2d164e2cac5028a49150a2cc485f8acf15331f4c32487150b8a189426c84db2b323eec84995a71bea55dc817894317460a2e082892883ef1b4c025c1f70e9500c62c58031252e2d3c5a588630fa629445468a0d2b322b4c1e3823d06463eec817862d051e130caec89271a36) (ReplayFast.packedGroup 6 0x2c62a1cc1fb2c4121be4378b229cdf03dc72480310786026c39a873307be276431b8e6e9c9300c41e180f71c9237f4a3e816b25ee457c92dcacd246a2bea724c3c31c92496cb12947ca4b703dc6fe80309c9300c41e1809b0e6a1ccc07b925b1222210c1e7890917a21a7c16b92fb103e12146dc90b711960eba1e1c0f70fde00c433685df0d9e23ac72483c306924a7c1f188cf2a62139c2719341141a4b0488887930e6a005c111943908423b72a1cc3492b7606149f553418bbe0d244678ddb008a0634a56873526820054063837b27d50f0e72480f70d9e0f0c88896c120ce277636889dca7d74fac20e507b96e22be459a8ae11a1a2c3a1e1c0310cda03dc3f788eb1c920f9436783b10bbe376c1e187330e6a4984791907b2872515c368939f285f2c94568923515d149863c78543285e21f493043c38bbe49e431f83c32c3541ee5b88af9166a2b84587833307e53926018866d01ee1fbc47586cf0bbe0d3c72483df27265214a9892c109ce138c022949d045a105caa88f430c761ac493c85470ace41eaa42c34f006219b42ef8ddb1ee255eca6a94a11ef1519645f88b5060e0caa9fed46510393bc62ef83491de20f7c54b95c52bbe26fc9fe543996562c149f3cad7262348d4577513d90562bca76ec8f711ea20ac76e49dda5ce27726edc355227928362ef863d0c7e283427395d094970c24187841682572c3c6838ae281ef03dc52592f9006204ac04d87350e66177ca84964d17e6294c73c943b09a619b4320856f024a4c8c67a801b1dc6298c6ed88df262115be28d85190ade17025f9cb61165a5624a1c4a4b806219c407b812b2a120f8c475964d0fa20d6c2ef93e710c650f466b8e7919621ddc01e8a4b2c96209460093152d5e2fcc6088081052e489c6a54a4b8bbe1ce452553e7965a562456c8b0716360eec1918e51092a03e40f586410a0a0582525c5df1cf21ddc52553ad87c630ba74ec3931ca256122f7c5ef06d137de5928ab7077a2bfa6b4cb251a622ba2525c4d30c8204540208df7149503de095803101ee24743368ca528fa3a74b468d689d3b19b42ef811b07c24f9c320850511d903de09580310bbe03dca42918b068e0f7c54b8ee31d3a571411193acaae311c429054858cda177c08d83e1185e4f9c282864093b3276460f53e7a7ce046c1f08e9d28ed27666558c6c81ef521401885df0cda04ac04d96610e6a3de4aeb915f2b1e2764ab888df2bea208c007890707861bc45e8869f01ee3db4b048f2293b304ac01885df2cc227648afc16b16212766018866d11ca04ac04d87351ef2575c2ef87332cc2457c97c957110c657d441189d9003a59f48e949d98bbe2764aec8ee2a90b00c42ef866d0256026c39996610e6a3de4aeb8e9d11d623a44ec8ee306a23c8c2a182b71046457ca4295f52ae22d82afad2f702d6309c56655d78cda177c08d83e10c82575c74e84e304ca010aaecc2b706a2150c79155d787560eb4465835106a6121418583131dd20212a42d485165955c6ac48abf15e2436458d54858fa2177c43187771bee1ec42698a4b0c8254a41d19570825700c4336812a8b1b06f407b412b82561634a4294a9281a50a46469110aba3388c96dc6b925b61acaa42c58d02562474652940d285252a4646947996ee2be45bd90b115c104ae2c680310bbe4b04336858d0062177c0959479290a1cd409286412b93134cadec92b25762cb4ac0d56916d552162ef863f141a388c09286b90d66022c96d54798256163444380310bbe0d3c73094791ef211f4aa8863b29090dde1bb8b40a90b00c47bc873325f2177c73094852a62237c971960d0a2a15dc96755519d7608a41d755318a3212c48e9548588fa3a0447589f90fa2093418492b5290954865968d2b165d5216a428d2b15e254365b690b115b1521649587b316d551e62ef8e61069e51e425b8f23045208b4273949d290a105c16e832e9ef31ccc39a80172a1904ae2c6803102563bc4a4b412b8b1a00c42ef8ef12a423bc42ef9531185e1f449588349089a3de41bf812b048a1a8417189a6a563517471e953b256154c61d883e328ba54c4958c92b28ba54e4aa8956917fe4ac2ab4cb6d28962b62aa8c92b28ba3a04a9c89ff08da37a4a2688252a5e3b3c3d38f91066642e451c89faaa732dac5ff8adaaa4318f42718f232a7230bc3e895211ef311347bc5521aa42517471e953b87660eec564553987620f8ca90d45d2a4254c65968acf165e3efc750545d95c65174584552188da18fc07c8d312c520e5aa67d58115e934c61d98d30a9632c244128b0aa94306342ef8ef1024211f40638419037603da74fcadd1d422dca71ecb2d159e3a845974bf396122bf458594cf159528362ef863d0c7e12cc71186b88b1b00c42ef858d06921ce44678f711e5e34047cf818d295a31a439a93e9002a491c1598d63254a112429d8bf31039163601885df0b1a2cf45a0942910c62b4471e8bff1cc22bfa2c6c031141a23bca0686d10b1a1e3c3c88d0129423a7c7a18bdea9430634634873528af23dc00a84210566358a9f4c47d08fe47c2950c2e1049549ce15a95171ce2206c4fc8541062622328f5c2e30495163650688ef0062177c2c68bbf0bbe560c6804e4388fa11fc6dc83aa8b1b23bca06858d1c854066172845e941b00c45068b7115f250ec5708c271046)))) (q (q (ReplayFast.packedGroup 6 0x521468987ed25620114961c489110a005a958d3cf1e252fbe04d8bef0f161e343c492730dde548c2e08e4f255f0114026527381361e243c6878b11922f7c3589507008a4a6c0264bef81362fbc5e88149273a398446791850fda4816272932097db2f449ce8149097a1a9c5f691b19116495a722cb4110be2cfa5f7c09b17be2fbc3f68e45119a1794aa1917b11164dd43dd8417089e4ad4125517b8f92099c11295af26a945262e08e4f008a00fc28b41498dde4ddc5e886f117620ab40a44d1d9a3a3f5e5758f8b9a2a2ae279acb25164e2cac57e91dd15693ca659b8d1d16753c0e5a48aef160a3c0c55e4e45919e1ac43598e4523092fbe5f788cd266e212429d890d2baa1ad25f7c8cf2bce2fbc778c84b121939365d88e4c9c8b12cc0c5858b8f9646743e342d38bca007c689950684e716742cc87c684e31bbc5e89377273a39849614143a30a233a062c06d0dc64e6204dc031018a1ca404d85df25d6515c99c81430692233c25b8ef1294250ec138892b25a254e2138c349119e1ce4a568d0084373a9c40e414380620314394809b28ae177c334863f25d6433c271858b01f2177c6ed950f1a0252847cf8115076e0ccc2308392818b00c4468814304360312124d533158d050e018867f22f600c412481431c8a09c41698273294224aca4a95392ad233f65298bff15b90b4e48986e5089a242a138c0312aa209c416992a510b201a4aff8f2885a71b8c29d92af259a491c2438c03061634043c7882084e30d2413887910f1e34040c694ad0e561cb48f8924706164ff49f54271a926556c13882d3090e3bcc2f38cfd255d39160a1824900625744210844d254a50eca5e86e3287632fc29d92cd0eaa1ab468049eda4da2b6a264c77f0ffd09ce5b88b7b15c22c3ca448b7682870924018867f18ea3e2c264847d27d21cac2d989ed110e52a41398d9f07be0d24a5e88f308421aec1bf838126021dacb31900d0286307a6cfcb7b166a2b84b578b7693db00c439583df069259847b885411192179c8ff94cd1e6a0ad4aeb837f083a0e0410e86a5183e050c3b544c9806219fc1ef88eb18ea0d241d383a92ba24a9422486e30b7229fc72283830226050c7eb872b23e2536ca8484c90a6e2144af54271a926556c2438ef30e5a4e62124c031049227b4138858b12261b9448589071b3e113c9bb84070ada092c35b88c9293652fa138c03113da554413850a996e22cd45878af915c254ecaec4e37a7d6358c1aa808493db0924018847f08fa38dca8b91f10e56162c23f847d23e20d3c7b8950f0a8227b446485e7299a0e7479a82b523d608ba71bc031049211f423f966707c2244c8f8872b13da162ea54892b0b1527b6a87854111925334601927310b6208c2c5c58b11ea525421c90a88b172dc457c8c2715c109264f6824904e350eca8d883314a623d4596843915e10926124808d13da00c433f89130dca242c4838fb1089e4ddc4438c61065e16e42bb91b1062a09c400f84f50a261f44958949684e716cc270858f2abd09264f680311b3e50a4a508273287653642e282491d0252a4495951b118e0ccca974249865a162c8f8872b220638dc1aa8eeb056a1e44124822e9c6f1cac68082470f1e344ca8c86bb1de60ab471b82e69b3f244ca2b8fb10e561cb46ff8017002a40843eb958893db00c44f68089240a4be4a8b95091256367ca0781269b3f5424a548089011a00c433f834f29fe0ebc730824d1b3e54c43e89148aa130224046834f05663dc420f818d2a12376c04255178cfe244c372890b08a24ddc2dc919ea40b0d3cb338e9107c2244c3e883a7075235cc12681131a0252fc7b88e61295224ac8a4d149165a2db46d98ad893db19fc1a789ed2a2e3e2c8f8872b0b66440c0939125075e06140d6826f1dfe0874112845f0ed608a49ce9204aa2f244ca2b8fb10e561cb4a0e9553002e1e4c73049ed869e599c1f08913074e0ea47c5826f1dfe044c4f682290842061480c9517295223d4a3c55f58b661daa7c5c72d1f1547f65938afd23fa2ad22c5c72d290904de1ab8136849309242c580f4abb30ccc5ec51b1855e10348d886b6abaf4a9420388650ada1ad2ae8c3491c7e105c0c2818d2bbe56eaacecb2d159e2cbc7508afc9e530b8c794558f9056570aac4d021003237fc9428ea113bd56160818ab4a0ff4dd483f86b2a6eb2f7c15782a526ea0212aa9c63929fd55464898fb0a60f4c1c58054d9a9b22d2a543c333150d54ce55f8a53158554662a18d131de62194ab049ed869e107c1578225224a27b44fc5495a92a2cb2a87c34f1ee2376c680818d22061ae42a093e8aa132334a6d956507c2375aa50c6dd160d5216813818b2206276c04150278112022c8134f8b831602241a7847f224a107c8d991030832045c77993751f16020c67e82252aa64acc035845ea8af244c3728da125c611449bb857317e21dbc3b492af0d060812a1cc08b1f014266035806910b139beb2d8b3c928328745308a9d1281392602280410c89338e1258fae977b537cb4883f88787046c1f08ce320a103de242959c80630f0c04d870901ee00c472496971cde2ef261ec257159d2ef63f793ad0cda23ac5de83b12a6650e461e90992a32195c559543996d22b1c32b8c3d90de30f45888b2b15fa2ad456783c12cd130f64378c3d0da250e4a874c3d987a) (ReplayFast.packedGroup 6 0x1fb407a8355018a026c0958271284a02240c5888b083a08943e4427186aa087410f87c91c9a105a095c09b00fe03d4062867f11d6006ca2b812b254a112c1bc929f0dc616e4a12956f1cea1472095c42107620d5400d92a1284a0224445917b24de118409540f581361fb4062809b1dbe4e7407784e50089031604d87ed013601fca2b80c501ea0ad41aa8bd308fe062c20e842104e2575c3aa92a484e3118433f88eb076204aea8e8b7b15c2415459a40f5a90a4b0a062c09b0fda01fca2b809b1dbe031407a8bd322063bfc2a18019110a334a07ac09b1dbe409cac1808280ff026c07a86cf00fe23243c687891c9206345ef80ef0d721434046853504e103be0c68d1d17bd01fe04d80f50fd213bc678807f011641fa03fc0ef013603d43f484ef06aa1b3c03f846107da2f4ca4e818b1f02170c2ef812b09aa4a942a7842106b6083421544d586aa006c20e821f2b7601aca9f8e8488573b74a248b6916a628a45548a6d168a2c3c5708b351ace3ca490486250776123c0838319063a10ac68d84d5178504ae277807f293a03d4367835501361fa45e98f810bbe170c0c580ef0f76107411287cb09a61c1c0958d631e522774a174f299e6a2d126b1cf3713ba3ca23ddcf431d0a0fde0358f4081df13bc1aa80f50d9e026c3f48f8d10f2426c15a8fa91a1e134c40d8185104610741fb84210b86177c07787bb1ac623cc79acb690c922d4a6b1c8f31e6d03be07788f516d22d1432494490c491c1e5958b0515ae4c445b444ef813603d43f48edf0e0e21fc13987c70d7213bcaf2470781ea1b3c03f809b0fd22f4c23f818b1f021ae41ab808309664c82138c707057206fc6b140f581ea09c4464809b0f1a1e2c043818d0d72166494d8bef17bd343e2a08d0e9e070d54a09809a9c9f1de4a274d0f9106300a138c07f04e2026c07a808d0116121c1348d0e977f16742cc8da48a7b0aa420e427180fe03d4a668ba9119e14f404340f5813603d413888c90f122efc939818d1a3b58b4727427181361fb413843f786aa026ca0a8f81002e50948f5806484e301fc1fb835501ea026c5e9818b1f0209c472687c9044a1074a548ef51b3d09c604d8bd3031652741aa82b5083a09c4a458865103d09c648e809b11ca191c2ef85c3253614ec952845b009a134c3428f351e5209c478186d11a3904ae57e8b0f273e04aa7c0d4151f010fde1fb8ccf8fda026a1fbc0f500fe026c5e983f7273a333c76fc5e50bce3bfa667c18b01365054a1c86b9096646121fbc18b204e020c2f383f697a7162c6558bf90f910fde04d94150d661ae47a1856b0a861c1c77f81bd06ae4fac1fb40f581361fb404d80f50f121e343c592730dde339c8a440f581361fb403f809b01ea0d54a098bd31c9a1f24655818b199d3936189888a999f026c03f80f506aa3b8ca098bd30b8652741268225083a11349bb86ef0d6a147ca3492a9199e1de4a2e87fd21fa217c19990bd169d333e9318b08999b217c7f64bd386aa4ca4b2c82b5121a10740c28bb081eb2ea407a8bd3119a1794a5f80412a86010c0418fb1090e237c1d54bd39752233c73084110d661ae43788bd32a8612cc8d88313061e1f3a5e9c40f1c9a4cb404192469753179cac140f59dfe17944678edf08221bc435c8e4d09664e7203fc09b01ea1fa4367910317a6177c5d48ccd284201fa5e9c0f50d9e440c04d87e91c92333c5e9507f90fe337279bd4490c4a2d4a724c78b0f1a38744f38a2b25ce27ba5e9c6cf2206026c3f4807f06aa33c48bd801710f2062c8d98419083e087c1128bd300d606fc7424bd388be4acc5e983e31b2b04a410581e897a74c9c6ca407f8d9e440c04d87e917a63bfc2f28edf1c9212cc03f86b9110206143e48707060615e42b888b89dff010c02287ca9dbf1ac4359818b0b16371e259804497a7440ca428bd310f23a9c6e38edf030a52fc6284e498d9e143404d87e90f961f1c0218881233a179415c818b282a3d0c20d4d0f8fda3b025f6c4e900992e9e2778ba6977f41fc04d458f89ca4e72138d4492b662d4a07ac09b04e2177c724858f2206343c93c8ba901ea3cdc5df850d2a864f4c25e856b0e0e1f64a0c82b88b1f026c1388e490bbe163c27996ac8b1f1bbc2ef858f0f12393c5d4458f97a21bbc2ef81491cc23b8c7278355230a163c9e991d917d939262ef8bdf0d66163c5d4c78b0f1a39222c7c8cf1cc20d549e994fa84e3026c07a827111961e2c3c68087031a440c5ef91b317a109c607a808d0116026c3f684e919ba165c2c7827122062ea400f8bef99ce01325d4d4cd24f22ea2138c58f013603d404687ed04e23b022c7c0f50136023404587ed19ba165c4418ec1049a09cc2748bdf0b1e1ac48c280870b862fbc77f8421009a12fc2688577255e269ca5488f51b3d4abea2e92630ef2231c1998af522422b22931d26315e54aa6a6794b106664014931cb2f2b8648522c7c08d011617942c786b097df09a46d28ecb074e1674a1b40f581362fbc88180f520ff23243c5878d24f24aa495740f597de440c04d80f51a1e1fb45e9939d09ca4614aa188cf22f61a94931888a97a7440ca4280650032005c02292b08f772f4c57440f597de440c48e809b266e1fb4473939d09ca4614aa188cf22f6222c3dd907f26ea061420b837901e94e763e587c70622222a99bd1030136)) (q (ReplayFast.packedGroup 6 0x2caa995c4e326552e361df8b8ca5374a6c9f15337884a249a997c3232c0145e68bc8b0ea6534be4a985321ac622c7a60ecb13183a2d12663c5c5118e0e444a28775198d4c4658c864916294c366a58b0ca087410c58c530196c62bbc8588ad6a0ff242c83f8906a58b2cec6c88b48a5874d4434f92fa831300740c44d93a6b223520c4c1891b2516662cc86b8a1a329e48688a74a55f1f8c56e50e78c5a2b820c7c06f21ce063a954c865269149e665d8b70a4e72e1c5c48af68b33166425992daa4c72dec57a842f163d485e1a488b2a29b1bacb0b8907121645341728854a3fb49c486b9348a3b3157c2ac8748a36f1de45bb51b189ca12f28bfc7df15e945ee3f8929c940f01ac2678a06a2bb1e2c3c68084940f176430a8a07249945362ec84cf0ada4f7435b51498bb21acc88e924ca207248c46350e78dd6212cad250cb87ba0ea2849c9071216585c83fcec922b94056873890a8313062496d4fc9878a235a7d8c7df16f53e7e3c5878d01053e1e5c890149f03039479b4f4396ea20ac5be4f4183f2124279bc3491242112416a841c9e5312cc7bd4c8396f6320c5984f038f16233a77fc35128253bce59a8ae116463f2457c4edd8846123a742d1b70add39261a788b29b170f1c5564d678d3a45fa6b1c207036a06e430b4d578bb2355a5cbc67d0bb24af407583e32a6e19f41f18b97001e23aa6abd4ab0c2d34765a48d0f960a355c58c4c8395862c2c5b292c5163d2fbe33e83e49753571c58d4ba7a29a3e4a553c5d90dd6585c485914d2386186a523c34d119d1eee48988e48edf09cc259858a8eab4ebc5314753962a2c4ca358afb1b822aca367d1fd16490abe44288208087011402180851dfe1f343c4888a826f544c10340c58ae2170203fc09b00fe03143c5878d0f1204dc0c581e709dd04de3a98137055e1b3c04d87e9018a1e243c6878b119601fc3aa87330eb2005423e930c8eb31e343c593b113ce010c5158085143e27bc60f90f922291d5639e8d891f0e16542d1818d260210ac286832b2402219445c463584d61f3209bc753055e1b3c04d87e9018a1e243c6878b1196232403f8e49031a1aac04688811b124fac3aa86350f9a32ac09b46358c7618d4063837b11d51d561fb8f43296d052e46484eb0cda54c432088eb02964be23a9c09b02560aba383c26d0f990abe04d87ed055d1aae243842a8b6f2fc4966458f8f1a1e2c70e932f00425aac50f42af813601fc2c785b70b3e0aba2dbc09b018a1e243c6878b00fe16dc0468595010e2fbc98045b78b6e32ac72687cc8b6f16dc9aa87cd010a04de18481368b6f509c18681370109163e04d807f018a09c4077872b0f121e343c588cb0cfe239447589130b1e1f040229355031a4b349f590a30a8e147494f83f68b1f146c289803f08b64b32277c08901060d5c215430799e2005a157c4eb0e79031603f809b018a1fa43678149055e007c1aa8cf1002e1cb439a818b03ce3c9420f89db084208943e584d3060e170c76e8f291e6d0c1ea0a8f4307ee362a157c09b00fe03143f481490d9e3b7ca0a82af10f2426c07a93ff030a0c1c2db84e51dfd135659a846d161d0c1e5e984d526a90abe04d80c50fd23b7ca0a86cf00fe0abc044872d031616dc77f830709663f642868f4305723d32183c09b00fe0314157808926961fa413687ca855f1fa40a48bd3055e3bfc00a8143026d0abe3f48149003a0064277888105be245c13888bc8293167c2d187c6818b01fc04d80c502920d54a0986ab055e02240f389db11161fb48bd414981360c1c5d4807f029217942ef95432aa23e1a0a4c09b060e2ea4062807f0e0e062c0f3808302921fb42c741498292320a2c7c307018a1c1c04d8ba90b1e020a383c09b00fe2ea44678ccf1dfe13bc2c589130dca12cc6d090cb0d6d0c1e062807f01360c1c46686ab0e0e0abc04481e7083e276c112888b23ed0abe00b82af083e1fb45e94707860e026c3f68ede860f026ca10809b0fda0c1a277c73d27a6162a183c307018a01fc04d84ef0e0e1cf42c58bd31f3e4f4a383c4ef060e026ca0a807f0316079c2db8eff0a863f647a18419069e026c2729321013516de0f281e7242d13be18380c500fe026c9ce84ef011236240a18bd3026e4f4a277c09b018a01fca7b818b03ce13948c2842ba126107a183c09b018a01fc396858b17a610ac18384d5910a0acc41081370a860112215c72d283a005477f43078136031403f872d17a6162ca0a94f7028604dc02284ab09660b7c1238851295201fc6cf88f3297a1aec21086b705ce061403782710af50b7e18383030f9109c63ac875d11c9050e184830d0f9103be3a9875711c9031604d807f0b46167c553407f813601fc095807f013603143c4878d0f1623240a180ef010a020c44587ed26a9050e04d808717be339c13840c580fe026c06281430fd2245c43f85b704e622f445a82df1de61dbc3b486b50d0606b20a1c09b0fda050a0abd59b169d050e215814306aa007c04d807f018a02340458ec104d20894243841f0d4a19fc27485b311d6474c3b5815725f110ae781814284e316cc5f6414381360314a66807f04e2515c2158851001e2e9c0a1442b81360314a66808d1d82398413642719a1e15044418a47299a3bcc35840c580fe026c062812b922e1fa490940f5855a211c40d40c58136) (q (ReplayFast.packedGroup 6 0x2cac23694171e9134765828ad716d211b455e8b49020612fca4584f7099e023c3c4878d2912011442b80e529ca3472047cb05157a2d24081846d011e1f22a45c87916c620ac3bc8f910f5609e41cb548991961e343e0804511720394b3c8d1d048a2482525d1d30a36146426788ab0f8e1f3468e88cb0f1a09b49528a4aa8bb46cc9228418a8b71bd480a5457a54a133c8865455960a1c3c581544f8d7656d2a0ec1e50c794f869f586aaa7af2c7c73c8b1aa1d343a4582539fa7d6121a874cae315622bf48748afaa70b2bbc5958b0526df11b4698534f8d764a6229ec3550a7941761e4905ca61b040c328927c91f320d447c52e39216212c75642c78cea1eea13ac6190a3a23242eb85dd115649bc8e3404b8d86012a040cc11112e0204163827512f14b067888b5f16d21af45a252879226493e4848907089e3ab28e8c8c723260dbc19c91c3978610dc68d51a98f0e231a862c86526dd375626991a89a33375468c8b730e8243148e1891d203d470e3c883470c3e1a24545518588424902862cdd516f61b041a383e114c6032407590c51681375668c8b73068e0f8430f86890d0a322470f9661229a2d0472e86bd0c9237528a6d1d101d6240c86b9147899e187268ccadd0d0a0f8447587d10ef245343d38685068e0f8447587d11bbe2dec8a38779046208ec1bf8d190a9e435a8a3c6c30b9a1c2c8a3514d87be0d1c3f994a9105a20bc2e6870b0ef2346436191478c421a5458f8165089a1074899d5df06fd346659883df068e288455087f31a36250c70f870b14422994550892b287e2db4126825104aa0e9c1d58d81126a118407c894b125207cc0b881d284e709cc2a341f5891e124418c81f4801324cc4db85c51b7a189468c800909bd12f646588cd097943b64198efaa127138c270873c9f634c345904ed78af21c025e3cb7916de2f1c5ba4e4f8b8e17145a34da18b7214546c3cce70ed516c627485b10a2d35f66c3823721da1de46e98d552be60d8422088c7128634e42514d3d920e15cc3b9416381da0f8c33e934f02c50c161958301060a105a37cc9131212241c37c90d69a770d241c092a701da0b8c0374d0b99f222844864b89887241525c2c915250d264612687cc83932b5c32a8ad0838f07240e383928eb70a7c40045538aa61a245c2875b144a29a45528b75161a2de45998b6f10ba209462580912a4e393c12e83210b0e128460088950aa214bc4e189911266016c8d78167084e3b323adc553170a568c7d88b8517121ca43ad939f1736234c8a8893f077e2c023adcb89170a17643ad92c11a1612fc69e4d0b8bb23e4c92793d70cee585c8e18da097132e148a69147170a4e7c99e95fc946f1ccc275939c85ef068c44d858105ed24fe593864b164917d69248ad28aa7424c2a98b7916822cc458583bf211e49245b28729169d154e7d893af212617d43948741127e154c5a18b75161a2c845a8877927c1154ea518779104a217c842952711aa2e1c3d387fd0ffe225414082c70aa625f6108857f0b5a09044be89ca927f424c2fa8729127e28945348b4316ea2c345998b510ef2209484296af0b8a549c4ff88c709860c8451b493fa12617d439494a30ef2209446a83b117121e9c1a4844d1a1517d669d85f50fc224fa4d2c3bf211d24fe3d787df144a29a45a18b75161a22a45998b210ef2209442f833b1a96170c2e28b510ffe0a6c14e90e5130209846478399077a03e486a8ac48beb1c242fa835b1afa1a243bc8825134a28945528b6716862c345998b2110be4214a938d4b1c9e0c8444a84c5098617b42bf893e934b20943bc868910be4214a9388d50f4e234c3fe87ff112a0b1c14093750aa6127414e857f0482269429745f59afa46145998af71642421421185f49a77247c3d792e32266242c210844d270a34ec3ef8b749a771f843ef8779144a29a45a18b0d16662bdca2a83331a8227fc4cc8ed705f234ea9c2c91f1216108469e85f5a9a21de48c28b43161a2bdc1998b87118e17d41b4518597122e6a899c6a117a2219416c841d1e9a106c8c284872a063622849d1331f621d6e9c290930eb6247a849c6eb212544cea0e8fb10dc21764a279617202a242c7c9924f26ee19dc5f89132a89f1cb439586e10bb24f5c3ad90a327da456c96684cb099e46149bb8889121a0b641718417284a516a69ecd3d210a2dd499e8b2ea83b45347d8cb7d161e2cd47d8933ca29b247c8a64f5f95fa2ad419d941c908f211c7af88b6a5fb0064a6b523f8d7631aa4efc019002a005c4ef43d9959e0f6455a51098b5a225241cc839247d32868848dba946f28dc19e92fc85ef0c8c12982f7092926764638ca107210c96192899d139550e6210829d07f150de27f87cca7b34f64272804ca85f54fcadd541d97b62c9aa07d6cb169140a681480d8a7ff062c96d4d699ad22bfa9fed603156e195455e50c1823243029f4cb0526920e4a9f1c22504d94f3e156881c87730ee492451899286346c49493cf020e46228eac78d14c5431e91885c51fc2475426189311286256c863839317b6041c06c52ed83464bb29eec2d5057120a61908829112d432e1a3811721954f3e4a58bc3020e3aa2957d3af255e2de29d7c7e10fbe2b7a995c01d2655384e9cf865516c22c147098b2aa73f2cf45928e1315fd4dd6589865516314d2658c8b0508c6) (ReplayFast.packedGroup 6 0x12b41c3806e994f171c92088f30bfa0b3c0d385611a3624c44ad8ca701b20d8c91088c6994f02a4915449783f2067424b4a318e1e1d223ccc83323e5142633a915a804723bc04783df00ce04ac3a88e3500460f8c1ef87af0e123a3438787151cd235145a38c6b162a0d24a0a94130f121e2c5188dc708921422011ce35011e0f7c1f180670f32008c57e8ab11c022c02011c08f07be1e6471a88ef0ea20f8c1d8806702561fa447b8dd30842331c3c488790f92093401193a5209d008e33c8ca7011e4a7c1f183df076204ac3f48f330045331e6638b4d1ede2b02799c349003603942ee8dc70c32185c5118575051b01a43814023869238743e4935d09ca598c1c280c901da0a340114799811e0f7c47787510cf2329c94f83e302561fa42eb8b9d1cd213ac61a92810b6a22ac3e681e5263232ac39d92170f3138d604783df00ce04ac3f490c680472d3456086510045371e7d08e148f33019c3f488f31722208c84d878910f24adc8bc408f8f32023a6adc427266d023e6ad812b011e019c6e393630e2a04ac6ad808f2892019cb0e8dc7811e297c7da812b00fe19b47e64dc18e1e2d7a663d649165d023e09580671f6a023c32387991c3e2a523ccc66d1f69023e70f808e851b426c43c8fa91b8e3d1a047cd5b14be3ed432380670256023c3cc828d16562c146358b1902561fa403388f31ba6208c5b180650f1221e4799946d19b90a360338fb50c8e297c6638ab5051a2c92663c12b00ce356c7da864714be023c30f8dc1198e2ac26e0c7e90256019c6ad8fb50c8e297c3cc83470e9607ec55b8c6b156637043c68269238a27e26e0c34714c603246c14799958e2da46f88b34811f187c3cc8ac7011e2cd23ccc3890c3e37043678e3511e62adc69b85c50f324a0a6e0c61f157a2cec9838dc09f573eac5634d0f9a1e2caa7d5cb35011e2c3a31bc78d1f3e4574043935480cf019c1ef8a5f0c6d3dfe5a48b530d822d1a31bce1f0256019c1ef8d5b258201fc1a387e912ca3dfc78486370e6a3eac1d54f7f82561aec03383df068e356c960807f2c8647fc359475594c602d43aa4f09868e0f7c6c48eb3256631b4134967b003a3dfa047d4491c69019e35d83fb00ce3c247da83b107c6023c8ed8ac715c22cd4587904303f611b45a986510206125409f827d072d476e35d83fb1e12023c7da83e302561b048ed93e91f9a2c0c5a38abb1652503e3288e34a7d31aec1fd8f091f6a04ac2ec86170c2a03941b984cb22f2504c905535d8f8e4b9e455851aa4171764a7694d50106541ca704c798f1631e28edc6bb07f63c247da83e32085023e7da83e30fd2023c821ce9701ca4a02784c67907f5287e1a488cf28261e2c50f4e359e12349263cc4ab24150fee1fd87510cda472a3a8c7e907f64eb4095904323b64b048f687e90ea22c94275909b25ce2cba3a8c12b25821fa49d68751156e2aec38785c71df6208c415875315811d463f493ad1eea04ac96081fb0ea22bfca2a86570e951d463f482c916723bec4158b3f09d6426a164c46d03f6195c6328c7111e61d2c3a88c79092a1574164870f0e321c6c68d8a551c6a2b528f6cac7166a2d145af81fb0cae49fa8edc7e902560fec9d68a330bbe01fc8bc9625158e2cd45878b23077a39448ed903aa2f31fa484d87890e72291c02250438fd204ac1fd93ad22f201fc5828b1906762af459583bd2086476c9f451798fd204ac5b492c1218f4d744798dd310462d8c3c4887900ca1f249f1881a8ea71a4c3c48879224d0fee095875307f6387c55e43fb8ea60fec60ece1f15710fee1fd807f183a1d4c8bc90c71c3e2ac2863c12b258234741ad846d1c3e505c51a8a7113e22adc5638f751b5a431c2ff51799c3e2ad23a9c3fb00fe307409592c11f9a04bc3a986cf198f04bca0b8df0983b0d24488928b089a242464f953f021f06cc0874753825604bca0b83fb00fe34747e6917887f704ac3f483fb1c3e505c3a996971ab63f341d88c1d198e45e65a48e739b6a2c12663cc1d1f9a505c9d28cc7162a36d457d4cc7a82e3d7c7e68e731b6a331c57f4e7396020cec6a590a110f22672663c1fb1b6a39cc5814c1d9f9a505c9d28ab115662adc55c8abb067640b43bc8cc710f22b023a9c12b07f6387c60e91790ea62acc55a91ed158d45e60958e1f22c7503c58c4753ac3e307438a87530d9e37048bc43fba74a458c68e969707f64c1e5a485c516750feeaa38d1d0d1251ac98388c529362c9459b8429077617446df8c6b07f220ac41f86d726ce305c1fd549b8b8a587aa4bc71d1289522e3bc95c29c9f107420b81df248d347668e8e4f166d4e967cc93a4a9132c8c6aa8b1c9f673ecc587504f991e54f41cb4f4996be20ac5ac4ed3960611b45944d1d9c9e3b4a54acab9169237c45934a4b966a1b1c592455f83f649fa047c55f011e279e2728f7a8abf239448b91cb16d2259458288eb07c62af45a48103165611b456b8a9514b228541d8887916c64d9c5ed8d3f067e023ca458dd31aaa12640d5904e811f239448b91cb16d2259458288eb07c62af45a48103165611b456b8a9514b228541d8808f10b621e4a458b6310561de447987fd26ce2f6c0178d550356157c24e833f1775023e4728917239623ac5958965160a4a7c1f183b11e92023c464878d13ce039430c8d1d14953d2655e8b490206))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x841d689bb135600d485b8db91d4a18a43bb87b317d6284c60f9115215a464cacc88c7066202bc1d58bc320420ec41f08d1b047a37648e880d124310dd63368dd90032005400b8f23031e008485b88cd0b86144451583ad1b720dd45098c1f2aca0eac1e1911508c20ec490c902101aa1d6419188df091e499c2ff8421243e27ba3acc019002a005c79185df008a42dc321873b031e010c3dd8d0086eb005c00a8019031e008451390b71b72306c6ff8bff13a1063e00c8017002a063c2888758831f005c00c8015008a00fc1f391970fde37641ba928527721cf44f186790a32121c2678a8d138217646b18aab031e5412555c019002e005401f90b70c2643ec1eb9218831f176400a8cfb0c2e06bc064947f031e57b47ad91f4951b006400b801513c61fbc01f80450cf20f9c8cb851b0b4e4ee41ba9285075a4c345558d97243227bc35d913b12224a2caa749e386ea4a149dc801700320054022803f07ce465c51589e30d0a477490c49e3802e006400a8045007e1fbc8e94759802e006400a8045007e0f9c85b8db9183619b404d873b0c850f5e38a940e86eb005c00c8015008a00fc1f383d7243237648cb81fb002a005c00c87590a224ee485b8db9183e44541e483ad151a1c544f189ef06ea0ebc2428ef925151446331851093c70e244f14a8da32e37641eb921903f642dc6dc8c1f222a0f241c48019002e005448891f513c702c44e68f85075e11849e847599bb242dc6dc8c1f222a006400b801514561d64488891723ea43e48cb47598eb236349dc4759802e006400a8a2b07ae486485b8db9183e4454022803f13c61fa495883e71196465c3ac83af090a345c35d928a93c7005c00c80151456278c2e2801700320054022803f07ce34548cb49e381362a4c00b8019002a28ac022803f0d7a465c1f3c67f1d750f5e1f080f6875b42dc00c80171b7200541eb911124320f9c1f08a8d075a0d3c24243e7802a005c00c864707ae4a14888921907ce4bf4022803f1bb2278c1f1911520421fbc28c84bf246a0f9c97e83d70c8e006400b801513de37ac8e58dfe99df1bd41e749e39bb24a14888921907ce4bf41eb8cef13c6191c00c8017002a00fc85b8fb502c2057c7be81b513de081c48a86f5079e5622888c3e725fa005400b80190c8e0f5c67785112772011401f86511d76465a7beccef0c8e006400b8015007e42dc0af80eb01923d6e6f2911481ef006400b8015151a0d3c07b4de5876647a2288c5d71e450f9e44883d70c8e005c00c8015008a00fc7ad83e711be15bc3dd804323e10f9e44883d70c8e006400b80151bca34043238cef07ae2e9c6f28dff1eb6408400c8017002a239485b804518424ee439f88630a22465c3289219203a0f9a288c6f50a22559c30e815120893d6e6ec8019002e00541eb8cef216e36e48108f5b1426307c546911506ea1e663cc91f49eb70f5c6778a5f1bfe3fac8104cef87ae191c00b8019002a011401f90b7145633bc9dc86490c9a465c90c8ebb00423d6c0b0969303d627646ec928520420c8c1dd846d09293d6e00b8015003200fc022864707ae28ac67793b90c92465c75d80210c9a48644f183b107c20f8c6ec9285222a40841918f5b0fda37fc11e921a9eb7005c00c8015007e011432391d29d771fbc8dc4cef87ae33bc97e9339222133be00c8647002a005c79185df1efa1cec6ec92170032191c00a801707ae3c8c2ef8f7d144e224485b8ebb008a00fc6dc8c1b1bfe223494191f1204233bc9368823104a3d6a941c8df0eba146a90bc8910032191c00a801707ae3c8c2ef8a9311d2444448991f50d8e47bc47951118032191c00a80171e46177c88843d793c642dc6dc922907ae233446a83b10756529a8f6c6f50c2d0f5e91483d713c623521ebc647002e006400a8045007e42dc1d88dd907960f5c88a92190c82057c9dc80eb29f1444639d8f7c9eb720644ef49e3802e006400a89e31bfe1f5c4e849e38fa2191c00b8019002a011401f8db90f9a3d6c4f188e525ce1f4400c8015002e010a7adc0151b72005c85b8019008a191c3e891111eb61f7c01051119d761f2a7d5c019002e005446b8dd907aa27427adc01700320054022803f1eb616fc3f5851a90df01a4156932c87b7173c1ed475190de42a403f968901362da47d587511e6542a65b492c123d921be5b48fab0bae21bc7998fb52506485c30b4f33923a430a437cb0f166a11b48548b691f562dc433185d7222221bc1a48ddb1f063ccc4f780e5256f18642ba8e969e67198c2eb92a51bb63ccc4f7528396d23eac56386bb166a4be47348b9d0e12169c7ce528181f24dba915cfab16d1485e90b80e507c9485e0958b6925023eae3a08b53158e19447d551f38cce476e27586429ddb1bcc77650d389d6474ca98801f095e3dec3e584330622434a8d2cc9f01da399a8bcc63b03ca162a5e2c3c7064608f423683331a82123c12788c7086a10dc7dd836b0ef62f12863c0d30bfd410e04783df07f511d61a3834b19ea4f4ca0e413787c60d1c23a905103b204da7d0d31f0f953c7646592a51242222420e93eb101a3c7271ad0d521e604649df4e018aea0e14a9f86130e011dc695c808b1f8e1da43b881b90409371e2d0851a9a8b346c8d2846906660cf41cb825312f1331e9b5861690db14ac43687fc870f21940df878f0aea) (ReplayFast.packedGroup 6 0x14442c7891305ee26ac0688a0f0176006c4df812d0f5e59823ccc7af1f9a1cdca0b8d1d13821e64a3689d9185a1692096c349089a1074096806914250346068834905ee178c46789ab0036163c4898511089a02f450780c9137e038420e8a13025a2ec43c489a7157e2cf45b08b570d76195c6cd4a1380da0b6438089a6941f26ac17b801b0b1e244c1a4844d144601b4034870123f902f61d682f70bc626ac2c78913069211340728e150cc6120cae295df090e107404680bd25ad03464d582f70b1e2444489851101a22d3c5938b4b13823d943c489ef969a278eb578ad293832d1c5a48fcd1381277e1ef83809383505c59b81118d7a2a52068c58f122626ac17b89110a22113406883ad08c204424d5c2f7003a006c03f85d910622f7c96695591e5e428a1d6c2f700360d242268c7f016e353c51141119f9a028c1a483ed13560eb41ef8381201a093408843ad9a3a505c4ef8d1d075a2aec59c91dd160526ae00e801b069217740728e150702288c1ef88e100da0b8c16a8f370c2e393c0b281870d76121c0468545103a4d7c4e089e316b62b0c4d58b0a93c75abc56a85cd0d2927065608b59161226ae3288e3882230d24a0b8d1d02222af45b28db5160a0f7c1bf8ad704620c8c3f083d30511044668e834907da0eb455d8b3923ba2c0c1ef8110875b18949a392090d7a4b642c886950d2616040bb84a112da26d426f42f78a220d2422683ad05ee04461bf811107011e664e08fcd1a3a505c4ef87991355277e7398abc93572ce457f8ef718ad1e663cc8b030d7a36423ccd1dd15762b0c6588777205a0e3c62b42f78b1e0eb403f8799134e24442888349089a0f7c94f88df11c226ac1c295bb137e01ac0348ec9083a4fac78e8809056a09b446787c905ee178425791c693832afc5a58b3d160e47745b049ab8692113417195df048a4ad420e8e4f031e007c11181df00d63b242438821011a15121d6c9ab0f32269c2c78911069211344e08679075a01bc42a80ed056a288a1d6c58f0a2215dc2b98f9325f20eb446f851c93a303b45d849c18b1e26ac3cc89a71222244c1a4844d256a10740ef89c1070234ec91e8577139b19e47c949c1869210740ef83df253e237c4708e4f090e4fe4046960d137623242eb87c9257126ee30a86170aee22224d5c799134e163c48889130a220d24226806d00d2212c16c8d3b256a10740c792f907be237c470818b0bb2121c467808d22ba57242b747998b1e24444898511069211344188edb0f323ae437f86fd05aa0aa497c837f070a380417b83df11c2182c1ba88cf011612dc50d4799a85e087c16a875901e2288a2c7c44d12161e642c788318dd601fa3ccc44d1212242c2bc834900361d64790806f0f0602dc8d6475980d206f4511458f889a2424485857906923b6c16c8eb900de50bc0de821f144514461a4844d07c60e04073929300fe0374899818e86eb0d240c893eb090e38fa17bc087010a020c00a418f869211341ba40d19222244c1a4844d165628145248b3101a20f8c949837f070201fc592823101922ca435e870f0b8e387c59687770fa6231c3d485ff196239e410a91750d26130c324858709ba02cc7f440d19222244c595844d156a034417b8b290e1e063c35d89a71f7e0eb41ef88e115fa163c28885dd1819163e0768e970c2e2c9c2e190748a23244c595891106922ec471e858f119e4c342eb8b26875b0d24226837f0702299caef80ed06eb4df495a42f7889a244c5958911156a03447df86790dd6269c2ec844d12ba3e4c07280ed0aee287c69d8bb107be56720c7c44d12262cac55a80d106921c3c0c7869505ee0594593841d27d638fcaef848306fe0f7c24342f78ca21c3c1a4930d18ae1a5457e80f902ca0f7c60f8c6d083a297c1129236831f244c595844d12222ad406888c10b9a17542e992f9159e3efc5938b31149228141a48137165a42fc73c8cb1205e3724269824d124a2bf49c692b313663c9423e84dd0afa006209bc66309d61fb473480f79f8e15ba068c34900fe2c9459486bd0cae1c3c2e387490b4e17f42ff84bf01920e0494f806191be238428e4043a75a19c409b811b0a0a190a01fc6d9106223ca01ac6732371005e00b924e8033005491483ad1f55005e5e792e2802b005c00a8019031e008401f91971bb200d488a804313de4084b5789df141e1be2022c2571cad010e8108dd9002e005400c818f004247bc5138ece806b00fc8cb8035122647d46ec8017002a00640c78021216e36e481081fd06460f1c4e6923514263e141d7846124cd00d61ba93b91bb200fc8cb8017002a00640c790b71b72408401a8a1301ee0f8490c8a1307c20f1c010832322a627347c283af08c2499c24789ef0842242c82286bb1ba228aa01acdd920420f1c00b80150032063c010832306ea4ee401f9197075a26ec01a846d0666289c02192190d0623943e880451526173438e8d4118ae042417b8624808b005400b8019031e00fc8cb8dd92042008402192190d0601145d38798808b01fc0fe89cc80873764236837500c24ee201fc017002a00640c78021008637fc4318015002e00640c780431bfe00843e9803e80871fb4021403f8e821ebc06883752772063c00b8019002a011401f88c10b8a173451589c10cf215bcaed91f081a30dd49dc89350e2a005c00a8019031e)) (q (ReplayFast.packedGroup 6 0x1a1433c84ff208200c43e58f39044e233c76f8da307c9089e1cd822706b13ce61269079274a413c87441899222241c48481bf1192239497e806f21ae4ddc16e88bf116e3ce43b08679258e13fc8208031213634044408f9f226a062297ec91100da15c4a324da78cda1fb42758fbd0b46369a973d35911a54b8e4158adaa5af05ac56652cd94a62b62958c6bb1b99470e016806323860dba6b8c6f51ae13e867d087c6a527119c81a528590b62f2a941c66d09d64be407b4ed792163b5c48446f9a5120bdc43286f8a4df1c5457552298912178a07bc0f70ade18f4321808b2675487e6f88b30a083241c8208908869b0d2c1a68082a4371aec34a521981ce0f741c05217a6961cf28fec0f918ad47d62d1873ca3df0f8c9d14e37803e12e498b422b9c6e4fac115835786ae020a43ec59f03ca006243dc87b10fa00628e8c06306d600b41b78339086e479a86ec7d7128643748f34cc9878e08f43eb8777184e1ea4031836b0ac2130c46291d080870d1c1f090511546332402151d39226599a8dcc01b1b4649bc2d0888aa35b244c483519783b2075c1d74ea991ce23ac6a2c67f12392f6e1de88330c9a2f6c75489f318e220e401788c3067a0cfc49391e7174635143d5518395862c2c5a791378206193462b40e18116038288ac3490839438e4648fcb9036167440f4f3b91063cea742c3491d0a438c3c488cf0bae178c7ad82b5137e0e041ef89a29d0b0d2404682b327d6105c23e83131c4644541c2838122d2376c4679137048a3a143c7866300da3f2c03f8544a2d323242f085df2277206c410856d0a8944de04683491bb6233c32082451d0a1e3c9a0806d0a8a3f2a88ac34927d60acc20b847d1c46022405b81af137e0dd42eb86631f0630243948ddb29a9438e1a490e306fe0e04aef8417083a077c88a8018a1c70d241ef89a32bbe0ad41c285e3119e1e3c0419573016e106489b801903ce438a89bc08b090d445605b81af137e06442eb86630e66598499245e38bc617840415111919243ee952837b0c2e15d430c4cc188fa330285fc3230fc20a2264dc3df23fe02d4ae28f09193542de03f8fcca0eb1ddc26184c50056171c65888631cf2231caf4821522ea1a4c89b80b30b0e24a44c589bd0a622094a938c011a063012830c2150fa61ddc36286c90102250c8f389830f5225e41b0906081031f4cacc88370101418610a897906660d7408f825ea04337cc557500fa82e2abc5778df115cd3fa65108b3114ca3fa45ad49a3883a105c0ef84868b2345d434985ab0b221d240bb857f13453fa67ee923b26de130c0838ffc9f8f2bb45aa8d1515753ed659d870f16713eae376809a81c7038c0414f858dc233ea5efcd1317be020a7c0c34728be0e04531824308b93df61a383df255a02240f1826f256531462f28c509eb70ad4a0347818f024182797c4e50996144a791d41f16f93c4e5618653169d3aee00c82670562221418a4e898f1a099c7d787c89c7b1e2c278863d0e5e369e32091790c791bde0eb876a8c7303b437b861688eb191ca778e3d1db611d46d385e30bc223344648ebb0fa218e43218cd10e620064789919d06260ebca524639a9de11d42f085e3010618e4134821d07d2395a6d0c85f158118e623a86390c8e53bc71e8edb1b4e23242f085e31d761fac3e888cd0f9e3a2409293c125f236842cb88d5003239341d890369b4314546738da128353a26a7781232949369e2f08ebb1b4e47cc07c8ac50bc6178404188cd11922b7c74487cf1b4a08940928b0d27f60f047288b209d131fac56f92f916f21f446d391f30bc2216c7448b7d16660c8c6d085151e3b169c44d4da189a2339c2bb8da1121a075c9dd4e898bbe2d7473d8b429b4f178c2f08083119a232439787310032162c78987d10fd622147d78b7916ea08c46d344759db653bc71e86470c8218f40f2872f1d1200649d8812508ea37fc89487d10fd6216c4428e4d206e0ec446a8b7915be2ccca258b749db74ff4ab54ebba5f2474a744d4ef0c8e38f43208121069a006c1f487549d0b0b8c1224dff8292162a23ac4751bfd39ce55d8c571571395e46691689c7b13aca774d978f1215b49878d969c732d7c38e8b529c2b4f4c3e78db9195538063e48ec1111537fe466834b27a619026ecc5e70bca020a6e8cb030d7a2c126dcc1e71d11021e465834b069a550a042c85f16f1020e0418087010a00626cdc71d1c71365e40387c69a7721e43c488451172159c40c417f82fe1ada2dec8450b7a22d2680c88110fe0062654c4e91f4530b63c4918298372c6c5968b071ab22afa606c7e115592aae3f08ad695271f8456a4a8d8fc22b82533cb5b169e2b0c5b28b7b0ca21c2c6544a2ba956501435b4a2787ba414250fc0eb143719dc8f64a1384021daa507c575037e1c0a0d3c237000e00b41b381a7201d27060f390c08f33234c3f18ace8c17046461a458f96161f4c58343ad8cd21eea17bc90b0df63c82096cb2914b62b52068ceb90c164e0205ec5770c2902d622683490b1e244c48882f7003603443d783ad016a177407280bd0702288c1ef929f11be238403686191f02061c74280e1811a121a05ac3ad0b1e03444d582f70036244448985110692113450780c9137e02ec07080b5083a4fac0968a1300de2ec44d3856b0ae2233c40987991382121c79290e29383) (ReplayFast.packedGroup 6 0x26c03f8e1f2315062608e85b701361fb42ef8fbd029628da030c5b7023a026c0308273122613e400e80870a6a179c523801b00fe062432388dd11c2298ca5589bf0d661c2497c877502964a6c99084d328d215b43674189a5f216dc03f93a50eea047404d87ed029654c4475941709a60ec4a349321031215b69af83151a3e278a29ac01d003601fc1ef875509ff31b460f9313198913e613989130c6d09ce483890b05ca01842f38ec5023a16dc04d8c6110aa3f642bb857321862fb4009873c81e3244c00940618b6e01fc08e80612d2a41fa05cc78b0f1a020a030c11d00c201ac764927080c302e42db809b00fe3a0c03080830bca3c0a030c0b90b6e01fc74180f125f2026ca09938100de09cc485890d070215dc2b9806084e716dc078809b017201fc7419413270201bc3f6811d0b6e026c03f8e830f1a3b8c1398577235a505c64d93a528d2458c29a84f9011605246d544f9a73a222c26984f90f92347c475824d076213fa29ac0891b1236aa139c5b7013601fc741878d1dc609cc2b989012d76239447393a507620de474491c1045e093427f80130b6e01fc97c811d28d2458c3238d431a3d09ce08e85b7013601fc741878d1dc64be48d6857b282e326c9d2946922c609cc47583b106f23a248e0822f049a14d404585951b5514d69ce84d31a3e13fe5808c8f16290c565a68ac123ba2c22139c4ff0b624e7205cc11d0b6e026c2b682730a6a14dc041878d017246b4486807f1d6e021c77194130d5e1aa403584210a3e326c2408d950032050c133831510b64cc47f68b2f1eea39da2b6c5b7199d02e608e85b7013615b413988551d920b94485891311be02e431bc11d0b6e01fc8c5427390623ca431b8272935713c47bd48318b3a222cb27808922ba1dba22bc1bb05c20df422b45b78b6e2734aa490108b6f16dc597811d166226ac57390b1159d16de2db89130dd626ac2ec883115e63f7c33e861512ba4fb406480e90316081c5038adb078e08f45538c5516112a9e08d8aa6940f26ac41886eb0bb23f7c33e861512ba037c25f811d16e638747408b6b0fa61e944118a0726f1387637585d91fbe19f430a895d01be20c42db8913023a508470e80832a0e39842558d89284e495a7efc9ab1fbd20c64d588311fbf19e47ef4831906204744d58af50dd6176433e861512ba037c7fa8add201e020c25884ab1cc219049408b0aa01f19f430a84bf284244627fac67d12ba037c418811d13562bd437585d91fea50845b68a0726ee24344118c2715b93fd608e8831169e16dc48986eb0bb219f430a93ed0316257407480df097e26ac57a8aa11442020ca838499096249dc39e8e61104615f4585948d07660ccc7c890090fa205245b64fdf8dd61764b0348318cf21bac2ec811d0c2a12fc41888251ac25102553c3e111d6143c0b048318dd6176430a93ed0b6e244c0c694210996482a2dbc83100fe2e9c485867d26ee16dc5534e9f823a3a7a7eec11d16ca474c58540458f5e2b9c56490ff08da01127cfc46d091d3e2e7888d069ebf10e45744f39a92a2cd276fcaf31d2b2b9cb578af49b17390455a8d8b155d390672083cd07922b3a720cae707a62b226fecac716d234545a24ddd964a2cac197cd1515690c5618a822f05b60cba6a4c5e3056245a21dbd483076e2b9a67cc0f90ec933b655f8b5716c246f45784ce5962e2c4c559900715c9295e59a8b252d6a2caa4c8c52b26e504763f7811c927b0f1c4e389cb124e24f418e960092232d5c2e38b3c917f2b542e38ad0917b2c4c5688fdf15d1229667c86f51c8247b23acc6bd1fb90c0e57685c715d10476488811d25164e44485842111ce23941d8830322821a140b58ae516264b5474a8ab287371af468b4303922230c215dcb2908ce2c5a063c0c7010506267af8b10823b0624421884f17a237f475c811d10ca0c0c15d839b0eb23a0468e88c68eb30cc41828cfe85770aec181c1891086213c6768bd11bfa3ae468e811d114a327c0de81b30d76244480b91cb2086425c195830305be1f3446488cb0f1618dc26980c71bba03e4315875891474014560476189a626423accaeb166e3e2c5a4411d823a0e6c15d891111ca239c34283e485770624421839b122223944278eb917a233b435d88231fea19b47e6900f0576309c5698aad15ae345c56842bb967a2d8455f8d171695047648888e50cda1d6446283310312210c4278bd110ca327c0d9891111ce1d8445f8ff50736092c47281bd03723ae467686bb109a3f3439b88a31dbe139427f88bd19ca34043e287c1057604740f448a38c8e0e7452b88a3152a352431247598312210c4278865193e06cc48888e70ec222fc1cd88e5037a06e475c8bd119da21343368d1d04963f3439b87591dbe139427f84f9117a339468087c10f8a0aec0f493d9023b08bc020c11d00813b7e8fc8edf1f461f347bd88c90c6e0e840634edf9146340402681e9259e0e843e547598c8e0e7452b88a30eb23526269804d259e1f2a52bd437117922fe1a7841908fe1074900839d1a0208b43e4476187362444473908707c91d66463862521410e6e48888e50312213c75c8bd11086219464f90431d0219b468e8d492a7e1d641118a8a86b32d2c38e8b56844f2b8c52b8aca831306244888907121206fc47388e525fa0ec403790d726ee0b7445f87610cda))) (q (q (ReplayFast.packedGroup 6 0x421a0c1c1830105021e2ef808686af0d541ab4a918032220c66e4a8b8cce33420c7c1bd1d721bac07282d5031d291e3878694946f1a6c89c8530940f230447985f10f4927363a094449083232c1d58229255914162ed86fd1d72212c7b682ab21c615121bac16300dd0af6075945e84a30ccc3bb83b50fae41aa0b0cd0716610086010948d04a223bc56e816116da2c2c12b8b31077614145508a210fae2ffc43b923515ea0d241f18841057a2d6c08994d9127a53c4920842107020dfc8f780dd2bbe0dd404489a2927b0d24a2b91ce908328845508b3104a22b740108b0b291a23bc91a8af502c22db45ff88770fae095c1dd868511da24746178b4f02262d6ca7a809a82271ddc816833d067e0e5cb138cb88043141456e825102c20f841a7811300422bd44208e91047a2cc41e3816116da1f5c49e8b5b047a2cc41e3843902c22db43eb88ef2346208c7c789cd248253c24e6c34f07c205847c189cc927b2cc421c809b2d0a003c41191a29083008457a825111de0f84598816116ca18dc5ad84f9013518de3608d06828b1a54349819b093a2eea010c3e10a0a0944477868502c225942888b4f057a2d6c0108d1916c900860b0825111de14142888b4f07c21a144b282bd16b6173431b811701f22b745b687d7069e044c38e8ddf0c5e2dcc26996611082298c01080e7028a12bc0c88515198216cc8f84841869e377c5b98b6d108209341d294b90121210600f834f16da377c5b98f6b056a2734691822e8c6f0d3c1f083ab255a0874114945f01d6026c5454511869e0f84342811b144e4ab4a4e8cd11c5114160b0964d163e07f457a83e30d0a05844b2850516b60af615e809a8a0b09444778685163e07f457a896507c62cc463586bb0d8e2d040758f810c3a143c0b14251966205845bd8251169e2b7431b8af51c0e14444898b1f00862c2c19d83bb0a0918de1ad959716f618dc4898251169e2b7459883c706b61a140b0884106620ccc585811b07c2044c0af83ab28ee30bc12680470fa24512420cb7b0c6e244c0b08251169e2b7459883c70d0a2db428283e102be30bc5a087d10eee08f4846450596da2c2ca468bd882bf175c08d83e1069e2e7c0af8505185d18de5bd8add16621a140b08b6d203a239458587d12c9a3a7c1998fe51bd62dec11e83c70fe61f0c5a084c521722a845108841182109465bd8b3102c22db44f18af504a22b7480e92d31616095c6bf8af484a305844f18af504a2026c5ad861f28e22d0431b8b3116da2a845328a2112262d94a228ea5127a2c2ca4683330766395249ed23b0d7a1a140978aa114420f844758add0fa208f475884c5127a16bc96c49e38c3e1a140b08b6d0a22278c58f89130eee2d94503914d013658c468c8b5a940f05845038b6c8c6f1a140b08b6d0c6e2bd42888b1f13c6244c5b2864916824534503c34722c1278e0b085110d0a3294b2646378c3e05845b68251168251c43248b651fba244c8e9833318522dcc00b964c84a30d6c34281610bd618dc1f088eb15ba1f4411e9597069e044c4f1806104a217345ad49e3869e1f445b68f831a422732089c01b02264ab24e6c34f1ed6020c46782b521c6206c446949d1ae5094611e8b6d14ca28845b9892b287e30a41288339182218b449a856120e51f0e383844f179e3ae4483470792161bfc790463796622c2c1d9833302c22db43bb8685205a2d6c4ae8889019242ca0b0c637169e421c0b0888b16f6244c5b286491682297c3e183e10e0e2c2a445c7c306b61fb484388ef123a3a44a8d416182c21f0a418c4551eed1f0e70f8af482c31f0c38382331615057e1d4816102be58d407482068e0f18dc5a0883116f62cc456e83c7047a2d3c0978a6514420ccc3838421086e22245ad902d26de1dec3be810717862a441b548898cfa0184375895d01d256e2418cb3115ba0f1c11e908706b6565c4778439123a546c1f08e91069e1f448d188231f1e1e247c18e610bba020c13482b5074e438ca4e47c396620d6c2f5883116f645643e148318bd60d6c8438637169e244c3c28b65288a0f84acb80b1161601fc5ad86bd1fd11f0e5ad807f2b2d18ee1f0863a8e0f08f4688463b8d0a1fb447646378c6e04563f690d5017204549d846378bce1e141d883e316162bd419988c9268618863f684eb196d179e1f0811b0bce233466585e28bcf0f843389065173e13cc2f381e70c42232c1e145e79ec2179a310c671173e13cc83281e707862fe41a883531c29179e9e9863b1d9517960f38bd28b6f1fb4275814b1b46178c05c45b189d614622cbc9ad135e25fc4a58bc300b6301438885d50c4115b62ec93510c2a185c9f684cf111114d6075920689f319e471443b7975a3ce21a5cd010f9909ce1db8ab115c60f2457e418995d60f5c57740b99b4e32b2043c729086501862db809b0fda09cc97c85b700c22f4429a845309f21b9408e809b00fe062404388cf01720d2cae28f09263626fc3e1929b0d710d2e03086ef0b6e047404d8bd10a6a114c27c807f0dca062404388cf259e1dd4a098273282e4c84a34834b09a601342e08597011a1c1a1a5c56d16222ad4b478b26810f232c1a58087068e13947d0453580c21b9431b427380c21b9413944f9919a17942f3942f0486020a030c11d0b6e01fc03084f912261a0c644907e89f30184139c11d0b6e) (ReplayFast.packedGroup 6 0x17ac0258a011502291458c84f702562c7c3f68e1f0cfe1eec4b28ab316462bec9d28b110d8e2c5c3838b1528d654f45ed47458d06322227bc04b0fda2c64588867f0f762c8c27b8e9115662b94a748d5e8e0f13ac2ef87290c7913de92d8ae483e3341c59140d38e0e4314944404b809607c45668b1b15f6095c3eb8b1514022a04abb8b110e8a4d9c084810720be32e2025c0d30cf22b3402580d3193a245c08e84f713c62c5a27bc04b1636034c08e8b230bb213dcb35896489ef2c443eb8ae529d253241e391a11b5e0dba0f8c04b023a034c0f88b1709ee4ce44f1c9e3188f0f7c27c49e396462c6436095b489ef2c6c56687d700962c6c06984f715f51d1658d8afb04ae2c449d283bb072d07c6069804b163607c457d8acd0fae13de12b87ef0cc6175c47583b1274a32e4269864101f20e5a0f8c0d3009604745918b1b0eee2b343eb81f1163a20ac34e8de1253107c60698663009607c43c785431aae3eac9a88f4725f621ec7bc8123181107c606985d72cc22b9489f8b1b159a1f5c331804b023a2c8c781812118121cd47bc887b162246acaf7882325861fbc94c8e9709ee038c45c832900dd012e0698b1b0eee2c7ca4087d310c62c8c0258b170bb21bacadb81f1162a4a647fa84bf29d21ea20f8cb1b10c656dc06985d9162217ac5008a81148a2b347fa8ae529d20bc2025cb1b29022c8c02581f116321c3c3448b1f10c61f4c0698a011502291458893d7215a134c4f18acd287a595419195771c2220dc412889b162a16a43a285cd126a1a4c34a85311386016c0b4893293c72c643238b1f10c61f4c5598651162a175c9c68c21287a595497c8123104a1cec58e859505173d74781404b96365204591804b163207c658d8b1f10c6034c8228b1b23a650f2025c70f16362c440f8804b156507c658f8b1b0e1e218c0f886c316224f5c26987d3215a034c5008a81148a2b34a1e9655064655dc8178e11106e226c58a8521128649f449a828a83e32c4458d88630fa642b45008a81148a1d2c3a481f903e616a46098897159a20dcabb852081a72c4c04d8b1713c62acc0f880d316321af43878c4699031c3c35e85c70fa641d42fe40d381a62bec4f1809b16362c5c589867f1902047448b8b23194a1b1cada4c8195662c7ca408b23122631d46c594e92c5e2b9417b80d5190107c60698afb13c62acc5898b1b0c9a195c58a8b1903e231d499c91fa83e3278c5598b1315ca035458d8a01150229145888cc91599034e4f18ab301362c6c5898b1703e2034c3268b1526722b347f58b1e81a72c6c04d8b1713c62c4c2e3877714022a0452280d3023a2c8c58886c711e631c4017883d220a250a069cab31626171c3bb8a011502291458f87d310c62c447f588c713fe32c477790610bfe17f4069805923cd07c658c8b1b0eee280452286570e1e1af42e3910513fe25b48ba81f703e205da623cdf11621278e04d8b13162e171c58d877713c6311c6f68acd15ca3fac9d687ef163d311e4f18b1b15f60f846238b23264e5202623cb11023a474c021900f15c9278e58d809b16262c4458b8a01148a2c5438e868513c62bec1f088eb264e2b343e88b1f2902218c1918b2323a62c6498895772caa226c17d9209188d278e58d8b1301362c5c34285c70eee0e246f68ae507c6405c591811d2d52278a80bca011502520414987ef1632245c47650118cfa23aa807cb13025e2c6c58f87d30eee28045408a451cee2b3496a83c71f763fa43d490dd01ae47427efc2371fbe464a3aec64b1629146633692f921862e743f684eb12ca146407b90d30eba175c9754ff5acc20182025cb1f10c62b343f0832314022914abb96551136012c50b88372ae1329e398811923e507c638d81f084ff329c13f4fe98672033c1b54fdf918223148464fdd930a09827cfc7e1064634b40d192ed129623e46dd4f818fbe2c2a7bbc4cb0c293db63c5878d2ae53dae0f293c082f701040bd80c69ecb19ac8324d6581e6233a0fac0391ac90516013814481030f4c0fa405980b202027b0c33520b93ca647796249e130ecc7cf4f0381ca54a25c4c3c717113b8e1c4903a98f3007c63c4ec5869a59ea515c8cd145521b63bf886c9d3f0e24a454e998bc24caa744d097170113be0c384ee83ef195c0fb4e778fa6566272ac5e31d3138f66ec95068a0b0d4c2824e1d868e486270ac5e11c792e1637a8b849b57178cabd4cc18bb247fa513c34f198117761a38a2686a759646ec40f38bb60d4a072c35101e5020e072808283030604041417b82f6020a0c3c18701050486090808281bf037c04140dd81ba020a0c6c18d010502ee05d808286a7177404140b7816e020a079c3530105030606080828147028c041401d803a03ca0cac01d0329064600e819082530074094401b803606526d3c01b0321049600d8124824f006c0934d9594962ca26bfc4e70cde190a6a4d467090a0c4c6a442fb8d7a0bea6b9c02114cd348e57681fd162d34860108ac29a3f2b545ec8b5699db33b459e4d1983b20702668cb290b8e2c92667cb69166a07ec5634a6794ce2cc205fc0bf02510f067ba8ab5159e0f0457e4a77968a29dc5894ccb9eca3e0c0414cc595c22b446998ad4996f4fcc4794bf397e62db264dc323252531565a0918316b52fe6a0c82ae97db41e489f8082977705ac57d4aa7923a)) (q (ReplayFast.packedGroup 6 0x1a04100851b02a653244778f870d761dac39681e11e92031c92080f3148918eea888f4b15c91346477863b299205aca44434b81ca0d2c72183a886971fac6d180e506960ebc13584ef00310d2e1ce847f0695076e26881da8c773e3c34085bf0fd6208c43e847f0c7521f66809303003118ee10081e7289e1daa268c8ef1f1e13443138f43140241c49714627922e18ea268c9ab156623bc500823315ca23bc79f8f4283b7134c4d58ab311de280447e81db20d626ac5598ae50ca23e3c477900f227a55f402584d116363c547a485d92842063490b92da89a3400c52241dba5f223f47c7882311de16fc313887d1e8628ec33f89171a5200648e481db27de1342313cf8f25f223f44d58ab311de2804313906b9e563d0a43ec9ab156623bc3b4ca011e55189e2df867f122e34a43b4451793562acc4778a011f1e1fac411851709a613a4272906b11fa4be46eb8f2b1e86403c89e8627147619fc2df89171a5221f43b4d1c919ce1da2313c0f9156623bc57295fb0ca255f402590731e921c2c2e68626a0e701fc2ec92daa0d7045c183952a8c1f3cfc5724517935623bc5008f8f0fd6368c28b811700824be43c587cb074223bc47e80f915663e3c3f5860f07ce00d47a1905da4922912307c8ef1f1e2b943288c5711ae3d247a184f91fe9145e7c787eb1b46208c4778d011f461f347bd88cb1eda09ac1d0952b2b22475400c92f9227a16d428b851b11725444195806d259e00d43078ae523be410668386c11e9126ae7c787eb09d6368c8208123135541064778f8f0fd613ac6d185e3140230d43208a450cce19b4572908f1e8540ee39a87330031405e4158b6aa01f0f7c0474ff58136410c6d7c07f19df05ac02549ab9a0226ac0904ce5867a46a25edcd0111712dfe415883f12812c6e38a8ae4962f046c13485e321a92b964158b62956720ac5a64a4590562cfa500ca01076252a45598ae1148a2cd2559d2e314020ec4a54882b165e29161ea93271e85280650092e311fa0f4ca884a0195c22b1c1e98b3491fb20ac56041dd91fa07746d348fdab2207740c8479d8e921d2c2ae8b7e8bd3346c47c823f0f590d4e48a8cee83e347141d340678f3a48ba025c04b1646019c6ab94ae8097012c2f48afb04662acc0f88b1300ce03c458c88fd162e018458d878906a62f543838347162a345c57248fd963223f40f8804b0bd22bec119868907be339247ecb190d12012c2f48afb04662acc3f688eb0cda2c447e681f11626019c6f945e980961fb46d78b110bd22c8c5008d5700ce012c96588fd0a322b92500c1f1162636bc5598b152a7a0e24a358d570bd22c8c5888b1f14022a0452293a517b517a65888daf15663fd458a83d70bd22c627facdaf0712355c02583ad250536be0258daf1c3e2b926d7cdaf16220ecc199838903e2012c9d28ec7829618826d7cdaf16211a0e34187ba9b5f07c4a358d57163e2c4c5008a81148a2f145664d57823a2c8c033804b004656d2694c6751a512fb63c48bec83e3355c5888ec715ca019c0f84d579b5e2c44025811d163e1fb433c87bb1aad36be0258daf1dff0f8452f4daf9d8e2b940338b1103e2012c588900b159a04744898b1f16320c8c6d78afb08da2b3408e8b1f06463b1c57283b519fe28045408a451e1210d46a082531f3d3b1e0258e1f1dfe012c763812b163e2c4456686f512264a24b578b1c9dff012c763812b1dfe2c8a7a8d31d0c393bfe033963288d711ac0f784949d8f3bfc588929f1d8e2bec0258f51163e04740118b229ea32acc58c804b11220f5c09b8b149dff297c0254ec78c0e012a748c3df068e0e9c60f81e326112fee1ef834704d22fea708c3471dfe233c3c5808297f70e9c60f888983c6049a27bc6751a521462033c04b09ee2c4c0338675159a22245888913164634a458f874114022a042c249e38e72020a444c04b0026019e27b8b130cf2278c57d8b1911122c7c08e8b230d822c5c27b8b130bb2012c0338ae50d76185c0648de51621278e58c8889163e047459186c1162e012c03387e909ee2c4c35d89e30cc63a5c94c85e721223de41358c2d2a91278e0258889163e1fa427b8b1316222fec35d80671632047459186c1162e17644f18b23299252225fdc889163e0474591804b00ce2b943c48bfb163934b633e805e91132c647088d2d0d7e2c5c27b8b130daa2c8c7638e91120222246ab8b109d232c647088d2d0daa2c8c58885630a9e1aec486927108422b948418acc9c2313dc58986bb0096065c36b86c3034a06ac5918b170bb2018458887891762233c35680e5069a2bec9d28f5115c934b65888b1909ee2c4c6968d5796322acc0fd889100964be409b8b150ca21c541eb8afb1aae37862d3874e9aaf012c52f83df026e2c5458c87150cf21fb4472891d0a363cbc269918b0f124f7c2e186249a5b012c27b8b1314be0ec470f83e1159a2b9467f8afb274a0c8c6968d571b5f16a443387e11135355e566832314022a04522848f086a249c9358ba289ef1aec2f584f70e821af4ac58d57162d357e38d911a9aaf2c4402580610f12047458f85eb14022a04522870728d62c6c70f878515ca2b341f08bc515f52c6e02580610f121c1c58a87150e824c443f685eb2d722c6c6ec8da309a6251258dc78913c72fb42728d130a863dec89891f48e0f1fb42ef80b889ef) (q (ReplayFast.packedGroup 6 0xb4e1a4807f0a12176437096851f0a504c16980b694871fb465688c90229277e0a192f311711c2e1a389de86071b046c741899c320f945578ae315ce062418143e780fe012a0c4c7ed11d619b433f818886072bc41f28ae315920c0c575866d14850c0e522809b06062bb45748ae325f22abc081864d0c56134c022864d07ce2bbc38590e0948b2b245718af107ca19e4521c8eb0fde3fac57a404595e22b2457a87db0089044e3eb82572aee044a51dcb5b1a42401c57a49f780be2a6c72a49dd8bae19a466149ab8376106a022cae715e22b8ca9d804491fb1b344a148f1969a5914a1a48bd847a0d6c85888bd1bde2b0245ac8c729760ccc584488f862655520a8c1511a7921f64678a631cae02ec9d592aa8ee31b1c63547699576035459c465ba542453a329d5970096538c41995348c771e241a78e6100ca03cc73882b5177e527400c93fb1d950d2e3c58120860b2c243bc81db034a0c141a592f907ca008c3f786790abe1e9447984bf0d76471c30a455f8f4a23cc25f934e86971fbc6424305860a2b2c3eb8a5f160d0c160ed8304863306945d6430587ca2b2c3eb8023160d076e0d2812f28462bf40ed830507c62eb4651430595062c1c3eb8aca83b72bf4993812f07c62b2c8d58ca2834b23bc7c783191e86069447e81db28463eca0edd511060a23bc18c8f43034a23f43428f8f0fde31f20d2c34b11de0c647a1951103b63e3c2af8fb32b1e0ef43298a450c76245c57281fb0ca22acc97182570cb623dc167843d034a0e5c649862781f230ca0d2ccb5107a189c49389c703b606947c788912a7221dc43a89410b5e1c6c3a6465b91e21242329c8ef06960c647a18f8f0cae193457293391565157e1a586471f1e23bc18c8f430fde0694411855f148a195c57289170b7e28ec47688b52726223c2d083e68abf54447c788ef06323d0c3f7834b0c8e259489e812f0c76245c572816b0ca2012c5599041069e1fbc4b2856d0abe3de423e82a5083e39248a5455f8fde25943b4434b825e3e3c47783191e861fbca88855f148a19e431d891715ca07ec1a586530e121c3c7a4865b12ca44f43b4d2652121196e47783191e863e3c2af8a450c76245c572812f2a2207ec1a586530e1e3d2438486791419194e47783191e8619e47c787ef11d60ec457295110e961aec47886c11d2e4a647a486532b1e1242329c67912ca58121a5d51111de0c647a18f8f0abe291431d891715ca07ec559834b1bc223bc18c8f431f1e157c522863b122e2b94a888ab307ae3ecc3f7867912ca44f421c812f25f24b8c0d288230a364ae42d088b9062e290a31dc8ef06323d0c7c786791939157e0978f8f11de0c647a187ef034a208c31d866d0abe245c2df8a3b116a4be46e3888e8abf23bc18c8f432a2206942f5809b1e921b1c2af8ae48c77544447783191e8606942f5809b1e921b1c7c78ab30e3a18ec48b8df115c918ee559951111de0c647a181a50bd6026c0978f8f0fde18ec5728f8b23ba44f4b5d8fb28c771fbc2df867f25f21dc231ac5cd0e3e0404314427f8d8e09fa313c83d00e201cc03a8b7e8c1f1cbc94a460b8e62466228bc3dd239d1346007968486973e3c48b8b1a86530ccc46385c304a10c660d2935911de280446a41dba02e0696a8888ef03b63ecc0d28305a27a48d497141a591de3e3c0d280231e85075e0c680c6834b544447781db1f660efcac781d7087a23dc0d2849083af076cac784d115ca54444778fb3077e3e3c4118b95267a191c3e8830506323cac6f38ab3148a075c3978e68863301dc2688cb52a2223bc0ed8fb3077e37a441e8d75124e25cc0ff849506324b8a182cf8f0a2e070c6808cb52a22076cac788ef1f660efc6f4883d1aea249c4b9933d0fa2134457288230b7e22e418b846b092a3f0c2479619038e0d2c2108e8f066209349ab801906520c1228bccb52a22076cac788ef1f660efc6f4883d1aea249c4ca8973267a1f445ca864709a22b947c7889110462dfc2be81d71566194c0ff849520e20c9a0ebc5bf1c2a13ac79881d70e623404947801883af16fc28b91f31cd234040eb8d868a2f4d6c87944d1aa2223bc0ed8fb3172a3e3c32d864f0caa134447e8ab3148a182c68044d19f1e196c327865511fa2acc9488a44869720ac58e42db8e5e1cc400c41db9f1e208c47787eb140226ac55981db011a21fc65484e90b6a36947bd88c911720d2c7a184d12a220cac16d92491e56291447e80df057a31ec932913c89a323bc7a18a010c1d0d2e7c781db0b6a13a43f5900f09a208cc89e8ae52a224be487c851b0cf229120edc51713562acc7c787eb03b61e2c272858b0696403c2688ae5163605ac025834f08fe0ea41f088fd2a22277432881fb148a1d3c33c85a71e5d13461f3862725f10d2e47789ab156628047a1834b11fa3cfc57288ef1f1e1fac4d58ab3140216fc3408f2f20b90d2e47784d11e85076e7c787eb03b60d2c680863500310d2e1a592f911fa26ac55988ef1f1e1fac31d913d0ed221f47a186531aae27dc01a84bf18de29126abcf2d15c921f67c783e71aae55f457247699f1e1fac6d1847f09dd18ee4778f8f201e3d0c1a588fd09a326ac3b48ab286973e3c3f58da301ca0d2c06e83dd14c50d2e7c7851706961fac6d180e513562acc477913d09a20ea41d783e104d63d0c00c863b0b7e) (ReplayFast.packedGroup 6 0x23da6cdc0df0c2d31f6730834f1f0603cc15a8d0521c631f243ec3df068e2fec43e4d8383be369a6a2c34919960ad45e58f5a9a0b206c40f859d0a8932b637a91ac98fb0fdc5bb48bda2fa484c3f6804b2b2a0ec4ae6901d18fa22f423381fd20aa2b2263ecacf15ce08f419a9650917b108417b88bd084630fe76f8ac8917b2b3c5738335117930ce38e8b28974f3ebc4464b89882e393c4d1830f0f910ede1db90ce96ff2e9c04d4b77882e11fc23e801896c70234044873e94cf0e24578930b17b22b2250ecdbf0095279e7d686928ec7040407e8ba48ec3037406344ff96922c145aa8e1915dd0eb61f0901086e7232c3c6878b0106475218ac8c90bc61f1c3e484f327290b1e18a8d2106e62dec0308e43058e2c2c3b083ad1b362d3a1d6c3ad1256378442d814b19590eb618a837316f6378449583ad004213fa3b0c31506e62dec69080211256378432387bb1fb6195c3288e45169e13fe97c8136858f24ac6f0831506e62dec27f82c71fb6348401092f90ec219444f34761862a24ac3b0802125f237841b98b7b09fe0b1c7ed80611c861c3c69090ab03f61d3c2d3876313cf04dc5a74763862a008497c837316f601847218de11c5a3c5a3b0c67909ff378418a837316f601847218d211c8a13fcb5d89651226191c7ed86bd0e1e487a27fd0fd062a0dcc5bd80611c8639142e38d21125603c48de8fda86e70dcc72283151a4213fc87e90ab1a0a10e458f807f2482390a27fc3151a4213fc5858761169e040c1b98e450c9a1d8c03f8c571c851d8e5b9877926411d8618a80210a3224aa27fcde112ca19b41b988ef29521d846f089650c8e5aec1ef83471c8a0c54010892b10b62d3c5fd89e70f8e2324ae28755019234cc5ad8d8300fe2d943b184fe93cf0c541b98b4f1bc2259472284d325ca19fc5b247619bc224ac42d89e688d725946a296ba86e742ac4778315004224ac6f0846b21fa2874472891d06e613dc5a74373862a11ac87e8de1143a2594a468b0b125623ac1d88d2110b6040c1b98e430b9a1c741cb87610c5d0dce477892b1bc22874472891d11d611ac87e850906e6299c584ca9d1505299e18a8b731487012c2148d54943b11ac87e88ef062a34846f086630cea2d3c7ed891d07ae5aec585446b91de0c54010846b0cc619d45338b7f156511ae18a8de111de239448e843918650c566f08a1d11d6217c18a8b7708d628745218adb07c242acae18b889487378463e90fc943b1a14235c85f15b6378442f8a4316c630fcb3a885f21562c244348867062a2ddc6d08a1d1c8a570c1e9832308d6469c97f8839128130fe50e8e4510be368418a8b7721fa035461f86c716b201fc025918f079a2b6a61fc85f187d287642f8a1d187f0c5477e8b76943b3784495885f14862d8c33a88eb076242ac6d0831516ee219c4348a1d07be2c24ae18adb06464bfc24791a708d6250475586cb06922d645418509153b1e2c3c68082943b42ac50e90fc94c311c40f793d094873684855874110be0c544958de1123a287487e96bb16120f5c8618b4c943b217c18a8baf16ed0c566f0885f00c242ac18a892b058e3f6c50e8da114860e247218a9d14c2219c43487af15b64be419183d3026e19e45a689650ca243f43f0823d0b9a464c1448635187d290eae18a1715b528766f08315058e3f6c855886710d2217c80883e107c62b6c50e90fc862b0184721886710d2217c4958de11c8a0c543418fdb14862d341198e489cab134c78b4e498c921af438785c7153a2984584875918ae47644cf81091fa61a4a521c92b062a216c521431580c2390c72290ab10be368418a89131fb6592487543159b4201847218e4510be24ac6f088e71c920c540788b62862b2d3435e83151a2e0f7c87e4e49a18624aa0a8c675122623a437a945b2246411430e815126ed28761e38323153a28745308b092b863c2421a8f9e9c872d6c42f8b589c4334845ad8b65169e4c345854e198b9a37b2505c101141514d659486c11669058e1f1867d02c614d2708c1a11fe537863f6892a9b8f19d426888ea9b1f3844ae24d8787be1f5caee4d7f8bb244fc6bf834f1a7a2f547b886eb26a206345bd82ad083a2dfc22490ce9aff17646bf86bb0dd6361c5f69661004238826c3cb7b1f060d1c93188f69aff176489f80211afe3e0c3c78d130a863a0c7d28fd914564fd4284873c9aff17645f696612b2d34f61a78f711a7935d65c188d49aaf2cb491a8b069a7b1764730913f17be063451386b723be00649898e9299870d3c08d9051255a210415a949d1afe4f1c2cd8820802f244c00b4cb5a1622daa651c6690bc24bac32087312cb93276210870a990b21e440d4c7b89861ea25f0cbe127d61acc35b859b00312f860c58be098df233430a4c3398de30cc5bd4c6f80424112619cd5516e52dfe598843918662dfc56e4c3380fe176459884391a4230cc7308b0b291a301a619cb651662348401088cb18f630cc6374c7ba4ca0d6c010911d00fe176462e4c6f80fe17649328cfb23be1adc74b861b2bf61cf4a698e74986710e41ad88ef223a51742308f4496ff01fc69083c90a1203246e74b1ba23a5172559c1fd0095027e06d8007013d22ae61a84eb0a360e8445587cc950701fc2ec88ce85a72c9c38a8b2b2cea1c2438a8b2b05a62c4457e8e9b07620f8c522d2431569))))) (q (q (q (ReplayFast.packedGroup 6 0x3994542479b8f1221e44218301903622dc423830106551a363cd868d07aa2a123cdd0710d1b1fb455242d785ae3ab22c1c91305ed11de09193c08863132c30c442f8f1213c43e7863d1ed619021ffcb5f1e2e2d4a1e8d41124f10f363c4922c859b160c3a542c5855a10720e6c1cd0d9a1b2c4a341cd91ee23cc21e883d128d05e6037931d192102ae2a18356804b12fc30e40058162001411e8024800b04b456f842f11ee027c78c833519060094014842f11ee29cc2b1879b118e0b344a3898f0e820da42f984a301561a340028ba505e902ae0128a73059a10bc47b85630052320c52b88fc813f0d6c7e74025866a10bc1b688f70352009c65e812d004a17cc055809f039a036a04fc42f11ee29cc2b18c83066a255c4ad896912620b1421883ff08ee1a340bc4025866a10bc1b688f7035229cc2b18027197a04b464188c7004a0f440658a6924423d3a012c33514e606943f9842f06da10bc47b81a914e6158c0138c83066a46548c98931128e25bc4ad898f013e0bd43638024839b0f441e68ade804b2e4c21788f714e60cd42f980cf118e05e40e6950128f623b40124a57885e23dc539833514ae1e6c4634ba5885e3552537ca69144a2e9252bc68d1a72084479e45e58b3620720cfc1490bc904b60fe80b1033e04b448b8675159e29bc1e683b51fce2bf2476c07702f1067e0cf809b025a23bc1ad83ed14ae20ec59887e9122e19fc47683b114de2b3a0cfc12d11de3654718412d866a341c5d6882308ce54041488c15034a325c52d947b033e158c2188c8306b60fb4096868913ea128c3a092d687df23ac1f78616825b341c5d6882308ce54041488c15034a3214a3d833506b60fb40968c551751325e21785eb248204b404d8c858f12321260ac335085e30545d78b41192e348260acbad1a0e158c233947b033e0cd42188c83085e540464e80271286256468d80a701921aec2f58e9701b60f2460a82110f3620cc5329103169d32761b483c9175e3482641ca85012e02542178467092531563bb8c338d1a231a544c5e321b526a61a38aa3246e414249cc4cb00be186241ac18d08391d9e1ab841c8e1b376471e90a30d6d16a62d4870d0e911c464628694824b39a461a81e502491abeb0d80c68b13127429842fb8e220bea2bbc5870b121a4a291d611120d11164a38943135224e4997844482ff37640df81bb02fe150c0634511a06e56c41d4446b8dc2062c3968cfa87cf007c3c88d0485a737640c686b72b822f82164c77b02ea406c87785231745004e009891d05a64b041f3866d2186381c65287511e7250a4a0694a104920f0416443e780260b4c9608fcd07ce11ac3e887ed2852503479685771e7e1fcc0648c9d1ef10f9e169801325820f9c3f68f39281a53642bb943b29423cfc1eb963311ee0324124834908420f8c1c043e785a6004c7e692c10a22387c1f38c548a233ce4a14940d29b252841eb82490d0a3a4a1f3c2d30026387c85492c11c550b4e009891d013601fc3f68e1f218611ac1698c82802714443f68e1f08d614640098c5500fe099e755804a8027144470f851925f21fb423580131c9219fc1f3885b058e1e243e4883500fe3a3c24088cf017e099c9cb8a9108b61abc354851d0ece07a241ac3e710ce144470f85190fda11ac3a0883518663cac41a88331a6633145088a93194120d65928a8916890f9e2888e1f0a321fb423583e705a620d46194a89951228242c28ad098672c9c61986ce906b20cc7678cc485a70f9c03f804b23ca0b4a1f3cb45166a2b1c5878b530206193462b8b5f1ab20f9a288c74101363ce4a1485110aee337c65b8a2914da2aa45708b5f16e22a3493c83231b6655dc44d8835106e16042d689c5138e252c49386c902d245d266fd429196e42922bbd4291e72026c0108b5b16f61b1c635804b069215dc1638cdf1ef737347424cdfa852026c5ad8d210042536462a864d07be598462b8e5d2d0115de5bd8c6b00962db456e87d700422ffc47b8dd3294210845b9870b1d0a0244126900c8a2350a479c809b0a2229945108aa115ba2d6c5bd8b6d0fae3d8c3bb87230e421b1c9c79577129657dc68d45118e1250a404d8359196e19fc7728b7128760f7c6d58cdf0096144497c8a97013a577c11192b3293a367c2d984e7282a3a1428a90e30aee4a9266fc3df07da337c6cf84d30c7a190c08d81231a9302746a492b286b353641ac871d14a62d7a65bca53106632da7bcca2915c22dec5af8b71214a171c3bb88c720ea439c93c902f0c061a5434990ad047612842c380a925dd3d2ea068f1d0e1e37045298b569e7f50a4a6c940d0c924b0468e85ff258a2d148768b389e5b026ca549429281a5364960864911e62dec5af8c8116e13cae5638b5f16a644dc5874f1d96b61c3c5b24f1594762d9277ec0b909d6368c2f142d381360b4c3674eab95862cc45858d59169d13f65678afd207a2cb20adc4fd02b53a6e78e851a9d273ac432484bf0e9251bc4a24e8f9bb2233a13ac34f04ea147488e85b528ba289c23f8018974f0d3c747890d0c2a4a8422888c901e60ad45e590e3174d3a3e37f8eb9089e0d3c1568f8316ee36dc20e90e30f2202dc30c4e8386ae233a724c347240a0d32722c5d721f63a12721c5db0c2e18540748bb124ed38b63c493c89bc303243854da183f60f4c09f4c9d993a) (ReplayFast.packedGroup 6 0x22cc0bf8fd89ee717641ab808b27fe079c0c5841f09de08b44674085810a2dd20bfc18b083246cc29d89db02fe01ba15cc01f011217649a882b91fb2186c7a6853726ee49127b5c3ab049a02427a7cdd9031a1ada7a0c0e504860f74a9592ac9e7f3e3495282ad031a445279ec69b0d2e2fac361894297c317645f04f2d9252253a795cd1d118e008402287771b293c6631493850c922c942368d689dfb2d2c5938aeb1a1a2b4a747c92d12dd399621b8f409c932bac2e68aec9c7b04743bb8b6c9c6b1ddc5a54e31825a012a6f4d17d0025372e5cc8aa89b43252c5544d959a3a286459e8941965a2f1456c41cd96a637945754037806e2502027c04f039929be0278a6e888b013c22242c9806e013c164427f806e013c13f4763806e013c3b145e9809e17a23cec037009e1e72089c04f0225165e01b804f0b2d264602780371321051601b804f0289016602780589ab7013c6ad4d7d806e013c83048f9809e23e20d3c04f034d355e02780372385332601b804f199134e6027803723a1002601b804f001134d601b804f23cd020601b804f0101346e02780371af92f160278037178925e602789789a0700dc0279188898300dc02784c099bf00dc9764cd3809e4022491c037124507d602781f48473013c11c4cc5809e51ca178c04f006e0bc254cc037009e2a6265ec037220904d60278134982700dc0278c12996f013c01b960e8887013c2214ca1806e489a3dec037009e1ef24a9c03712a5327602780372bf1325e01b804f2035320e01b922098ab00dc02792548527013c1494447809e111a60ac037009e3ffa5f5c0371a71056601b804f02b127ee01b804f13f504ee027803702752f9e01b804f21bd2f0e027905e8b0b013c2c24ba9806e43925d2c03720f92e8e01b90ee8947013c2514521806e1482497c037125d003601b800c925b00dc4964925806e2492494c03712512e6601b8bc296ff00dc0278ba2929f00dc027894e9297013c01b894a926700dc027893280f700dc027807a9263013c4984947809e251a02dc04f00b5250e0278942924f013c4934aa9809e346a552c0371ff92a86027904c950b00dc0278d029503013c5f54a7d809e2f9a4e8d40d1e7229f4a6c495d8dd649c44e8895c94fb0f5c1244a7987ae2aba53acad914a62b72539c6bb149929c6aa58b2a94db012c7cc811d20722b8a534c6491901299638e869294bb168c39f4a5995d64a5c5934a5595e22b646ab8b70868b00dc1a24a518446087c53983e6949b06944794a499ce215ac1f34a418d024a72444c3ab11120e9a51ecc1f2566599c4444a39a1122c8251acb2116de5a845864a339042166c89d48d996422c549248b128ecb48a4a0a466f83ba190231bc66f1c6a13ac51986410f1a586a019c8d111b24ebc0198adc886323445cc413f95a61f945a7403b869a233433d803a807b0d34466803b81d610c201bca49147200dc8368a68807334049d44037949218dc528803d14ba00ec01c87651482293452c8037146a387c51e833307660e5201bc037007207ec1de8651027d29363b28a41007a297401d8037149a28f470f812b1eea299451c87e11b95293601d8a2e8ecb00f452e87ed0eca19fc3dd896514da28f48be8bad106629923b2ca55149a00f452e863714a200dc01c8a590c921d9451e8e1f146a368451c476594aa293401e8a5d00721d941198a3494ab00f452e87ed0c6e294401b80390cf20eb451c8965146a28f452a8a590ca2368252ac03d14ba45f40788a65175e29b231bc03d14ba430c31b8a49023a29d401e8a5d00721fb46268a550a3228f49b78a411dfa4e4c09b814a94ab292401e8a5d0072179c70f8a71148118de3368a6d14f22994524803d14ba008c51e863714aa177c3f484eb189a1c1c08a86410f161e3409083e48c6f29d431b8a5894f3224448e8a75807a297448b89130cd229945368a4914721f843f6803b006e2ebc51e93ad12ca3dcc6e54a71a6de28f252bc72f1ec900f601d803d19721f5c51c49bb813619d44898b7e92830cf469a48ed95fe192c580487d87be2334464887d108f1d549564717966e1af45a4468d9f8e2ce204bc86b189612843fe4095a4de2bba049c08901162ddc4d1407596b604745ae4073a61e334a027c04f14e901c616c89ba80a709043d4405181ca132c637404f91da0254554809300e201cc0288075009e014c7f9811d22da2a8204ac095154201c4039805100ea013c029809314a63fca04aca85012a0ec41e9932714e1025604b8a7901261c5c6f48421085211845408095069235e4959821d04de02341848b768443088412340998fd63922049c09914f2024c8378aa481271a340498aa88d1b026453c8a85012f10e41e387168127024c08e8097154102664238aa50126025c550811d00462aa204bc05100ea014c039804f00e2250444882c7012e02644128898812b11b453e409391da02540498aa9012e02640118aa10d1a20cc44e468d812a2aa404980230fc22a82049c0951552025c04c8093154220cc3f0889c812729e4346809311fb09346164093847a025c0498287078e2a1204ac68d14ae2a94542809507620f4c475868514e1025652b8aa5150a025c04a88fd016a2a04233849491fb23f455087e121a1295e52b8a8494e715ac40f4a5791fa4e0c55048fd823a23b655288478fc6)) (q (ReplayFast.packedGroup 6 0x239455d8275097e3d142308cdb16ae21e43c484891ac9336e21c83c7047a1f5c8d04c2f8cf20d3c7c185d7079a3c0c89f84e71b56048439d808908fe40ca5a3c8d1044201d41fd8b390e82311c1fd8b3911a2088403a8b5f16522d6c0118b5714222d643a08b030cf213e41f18e4520822aea508cad510d6361c5ff8b0284430fec59c8741112208845af8a5316ae1da648e900a8d1b219c5bf422187f62ce44688b2904422c0c3b4868d1cda2d1c5d38b570eee28425d3c34f016a1e2431d8d65109609a415a8cda968f224456a8b59151f0b1ca254a1195aa02d4576823d152622445ab8863184e512c4118b591dce2e9a3b4cad507a60f1c55d8aed0cfa3d3480f468d857608845818ad516520c8c5498a110d1a2d5c431957724da226c41b8cde8d1b0aec0258ad516520c8c3468edd15d91a361fd8607167108861c48ad516520eec68f846d2d5e2d643c4832311220fec59c868d1d72212c50b848f1576108470f8d2310de0ab40328e4f065a08847bc468d87122b5459483bb1a3e11b45948ad52d5e2d643c4832311220fec59c8a17091e2aec210867d121a56e442480e90c2e23340798e1f0fda3dd469143fb91a20fec03a868d16062b543b480b500962ca41dd8a8f1c3e406a3b4c8d107f601d43468b0315aa284457683b516523b4c68f96af16b21e245e28b0315aa2bb41da83330bd6188468e43fb8bd61d045af92c11c8e1d042f58b5f25820fec5768d0716510fee3b48b470bd62d7c3468a1107f60a4c5ab476996be17ac3a092c10d1a2c0c56a8a1116523b4c68383bb15da1da41fd8b570eee1f5c7b18bff271e21ac47b8b59084210a421e804b128627fc742895917b24d9c69a812f01b2231430147698bd6004a346c7410bd61a343b48b5f185e2aec32b92c1165240e46358aed00960f7c7bd808f209b19b4a964f7b87be2b545ab87d72bba3dec5ac4c2f8bce0f846178b5714a61fbc5ad47698d1a1d043b480b5008602d402588d100ea2ca4547cabb19362b523b4c68d0bd62b545088aed16522a3c3b48cc90b6e2d5a547cb29023a234403a8ad50bce0f845ab88631a46512c6618b588d1b2d1c508868d16ae2a3c1498b5e951f2d5c468807510c62b543eb8a1115322bb41a383df151e3daa54cc86315311a363a085eb1a3a2b5446882331576413c1d883df16522bb4346816b209a08f4960804b01f201d41a7905d08c2417c1d7505d942e2b52827c23315761fb43a085eb15aa2344473904d01f2413c03a8b2907a6417405a834f15da0eac11e905f849a42fa82ecb2915aa0aec50b504f9a3a4b0448e90430d1941366fa8b46a0830f5c5a3503981aa2ca41e484390bfe23141b44e479c562d6a68fcb5710c62b543ed8b031da6095c7238d1ea06f45f45aa503383c2449280dc33b08e6347a80bc4bd06ad403672e8738a01306f422a8380a007085410c82fe9307253c4c1825e9fff43cc7348c350fd621fc8bc4ffda34a35c2487c84d121d3f9e14d829713213f6e5b88b61157e2b646bd8b2c911319d448b8ca486a30d444444fd381ca04849564fc781063df49844fb386920ad46b2437587c64044267850f06e93ebe4dc8aa89f3f53742424f998cf2475c7a6c03b22990c867a6873a85db12842c38863112e0bb444a83210aa216b44e289c71362252c49384dd02d207bc238810103a5034606880f2976f175c5db428d80da0a327c7c3470a2d3e1e04186169b1f1e247c34bfb9b1e2fec0794f87910620827c2c8ff2afe2ec27bcc90d05ce3ae24f7c9ef164d27ae04688cf13d63b024f8c8232931094e921904f13e22ad4556824d04a6483c19187c9084a216c66f889a94f329e45734f7597120ad416c88549ee750cc9e24a7995c629e45754d09957a2d2458281032709314e37e884d099e5022535cc530fc229aa629cadd0fae2db245bcf9d0aa215fc459c9270f791d4647289170ea10e8607283a1018d204607481c08eff079467a470d8cf618722ccc77f10c61ec42c38f968aa706343864085858e021229bc34f11660062235c1df0362101c68442b9a54a4faa061c5d90112062c23580c3003e22dc15c83490856079c0f1847f19f653042cc86bb0dd61ba479b861101d6190c526922a857322dc061801f0316176440888ef0dd601847ec8cfb0e1a14dc9a5855305724ddc427890c902322dc061801f08d6062c04485d91022314c7b981e7269610ac1988f751ef21c3430a4f798d7629342658e5e9eeb19e44084f738112062c45b881118a611ac061801f0116176467d86b90d7639d425d8e611aca0cc45268e5f95f248ac59a8b0f076619f430c80c925ba0daa629c5d9207616649c64811916e030c0c580890bb2204481d8cfb0d72166435d84bb1cc2022481d8c531cbe04643238fc916fa27465998d0715ed22de06185d9204e150c3c78fd926a20ab4ab082e51e992046061801f03160224408834f116711fc215481188d6030c2ec95cb102240cc57c4811ab9649cc46b8a4d0c8e05fe35d8f76829b05340a386188187062c0bf8cfb0dd611ac1ab94c1236622cc48d8f73055a024c16e886508fe078c2ec86b91bb6233c06387891022184406f80c3116e18fc4e894a09167062c0bf8cfb0dd653041ab91b31ee60ab4049842108d611fc0f186bb0bb2376c063861101be23dc3a8417f9ee60d5c2ec81e703ca) (ReplayFast.packedGroup 6 0x2dc43e990a515c22ce4a718de3161e51e41a785d9133a2b1c6ed8d3d1cc24d443c782ad106a2cd4210904a96732b845bd8b710fa61ddc8528b39148637245874b398a122dec5b887d32d0e53f2284c50910a2371ca1d83df28f11426b4284cb097e14242ec89e328a526764ce901f16b22d6c1a78b3896b7538c48b947c96732d6496e8af916722cd44ce83e1075a19f42f58b5b0bae41945cf811b20a2167c1d581e719552d6e5b88ae116a628a43f782f116f52d664ce8b5787c219f41a380eb057a298c12184f906ea3d4259cceff13392a0e3299479069e18ec3c490992032359454182b51b6d267659c899d0fde50ea5aac0e122752ce63f6899d961e2b8480884d507620f8c57c899d16a6175caec811516e12676587901107c62be419983b109aa2b844ce8bd916e1267680883e30cfa2c3c47283b1133a2dec48b816b16462b8459a8af906662ce45af85d90c3e508472f936f18f203e41ab80df03ad2ce61f9902d1a822dc447e91b6933b2c3c57c833309aa2cd45708a2911220c8c779891d1b3e41ec7848437167201d42e68d41205a4dbc127877b020e26745cc885b11f23b3a59cc7892d0a1b842ec80c32af23a0c255858a95cb2b9459a4aed989e1d44331809b2151021e043809a95cb01fcaf0804a9577151440e498d924a2632538c30927c5273610e826e812b02547e6486b83620772308c0cf01ae372a04ac61100960254ac38a71139a23bc48e95e302d6008c55d40958c22012c4e688ef123a21aca73809502d6290eb41809a90d729c43088a42812b403c05880948c2301fc2ec886b1cc22734477891d0186184446e88df115a003c3f486191082508cb114611939a23bc48e8a7100fe2ce443595e30bb21c241d692f90c2223841ef80950ada01a449c8ae5284211640c692da95cb511c0d28c268c2301fc43583ad14e2176473088eb0c2208a41a846118bb21c245768cfb0d72530435d856b0c223cdc5724aed869e375c0c6878b255921ae4e688ef123a561c435944700462bb404a486b94e22734477891d00fe2ce4a7385d90e1221ac9684b398bb2030c384939b10f6376c0368c4117be3cfc35d8ae59a0e025255dca3f288d27367e689cd15762b9404a88e5004619e404d4ae595ca561c576ca71246a578a572cabb18622aecb5d8daf1f9928764978fdc939b2b944e68a1d14e12b9655d8fcd186201fa4e6c9cd10662d924e6c83313992aee55d87ef0e2a23bc3f694d895771fbc47787ed28192a5e59883bf161502ae2ec86eb2b7206148dd80ab17c12a4e73484eb0e6a37fa528c2d51d7128f601e8a3d122a217407588d1173650aa51ed123007921765cd8f128cd30324012407d91860cdc19c87a9001a01f2327c6fd1d721bac9bb93650a79165e37e8eb90dd60aac1f3403d91a200f47a98ff11f6d160e464861686fb134c65c403da6fe193c56b88d117023d540758647007a4dfc32785832336145ca2f837d14c610842ec85970c3a1aec43280d114a2549457288fa8b2f4dfc32788d117023d542c1837d0bb2191c3f185db119203aca2f95df046200f428b84bf099e435ca9287ad104634145724583971e41c222cc4e90b6a146a1bec647257a466c01e80eb239e517c5318619037e090c267806e857741bc569422190ba3e5c26490ad112e165c72c407584422d5466f8669157601d41be804b04422d5456a8b2905760f4cb578b590b061162334c89100ea0df41108b5515aa2ca4b578b590b062d7c5298d231c3e2d5a22ccfc116bd01d656a8b2900ea2c0c1dd837d057610841108b5520aa337a03ac42106fa01d422c8669152e4acc1708a7e80eb0df415d8b2904422d5456a88d100ea474c1919541157519a61be9467165210841108b5508b22ee41a383df152e577c22b82e114c629fc00f8c1f0a8a223c5498917194a19a451e4a9396be2b545ad8859152620cc40e82c71b652a5e1ef8b2906fa0aec1108b5515aa53ac54b8b5b20aa0f4c55d80eb19b52a5e1ef8917025622243a28a96942308f419983b506cd0df61108b5522fa2ce45af837d15da2d6c5d78b2886fb2ce41be8e4700250df61be822116aa28445948b3916be2b5433a8e4716b6347c5498833064644447d98d869c8f088481b4d1f86fa28441ef83b106922d6c68f87891f661fb45c4437d84422d545088b2906922ce45af8ad506fa19d447488eb122e1f445ad883314a60c8c5ab87891f66361c1c09115012648f26c3c44b250a225a1bec22116aa2844594834916722d7c56a8b4708960df453187910e720ad472e8bcb0cd2216c47488eb122e1f44adf8b5a86fb28441108b55168e112c59c8b5f06fa336c9558e571d061e245ab8a5319bf45f45ad4cdb84422d543a2891700252d1e1a4838106fe577c88a8093137e06bc6d3819101b928465948b4715da2d6459c8f4916be08845aa8ad514222d5c0958b5b058e3b3a5a3cb3916b22d7c1108b5515aa2d1c5ad95a915aa1f5c0958b56968f42c456a4b3984422d5456a88d100ea02d400b8aed21622d62110c7411672012c0b5822116b62d1c55d83e3264d2d1e468822100ea2d7c59c804b15aa35ec5944b3991a2088403a8b5f16522d1c576843919b62ce46aa8b5899b72ca456a923516052ce659488d1044201d45af8b4715da10e45ad83fb16721d0456a834f0cf213e43f783e12726))) (q (q (ReplayFast.packedGroup 6 0x2cac582846d07620e42176c7ef05162cac582846d189a0ec42f58333242a3b1c99f428b851617ac04d82ed157a505c2f58f1100ea2d245958f8b11ee315c577842102062c146f092c485db1fbca62932716562c141f193e685172cac17685eb20860a2c57742ed8bd601fc821804b025a2bba145c5eb1f1503c60da820a8197304c247408780fa244c08e80f1010e1d148e98021023a0114145811d03fa012c00b928707fe032a145c9bb023a2b2c56c83330eee218c0fe943d02a222fc463408780fa244c33f88e907621eec3e880f1137601d43a0811d010e31d465982ed058e0a2c56e8ac915b62b640fe804b02a222fc70183370672333441285990a5a149449289c722110a2e33f807d010e31d448988e901e204741458b6d15ea0d6445e8c27104632b21acc11d010e31d41458af501e20d645b643ff9046309a145c11d05da021c63a80f105162dac579959306b3309c411928685db19fc0438c75122623a400b904511790a2e63a811d21623a52095c8231b65032e56c8b6d196a2bc2043c0f1122619fc47483b10f761f444dd80750e8204741f280b50df2012c163808711e2032c384812b05162b645b696af16d50a2e09591611cf2592c26996af0c8603e4b61412b965e04ac59840cbac9a592c065812ba62a2cb2065d5692b7a333441296af24f60bb455640879d02173460d964d2c96209498a8db31a962b2a03ec087019604ac1458ac700fa0d645b480cb0e123704a2485df1f7901f6065807d0b860454aa3435985162b1c3428b69010e01f4065904315f21fbc5a2835916a602c4591807f25823a4a1acc28b158e021c03e80cb20862be41e685e706b10a2e5b4808700fa032c8218af9168a2b9403a92c11c2d032e043917d00fa2d140658f3516a6026c5b48dc12582021c3f7828a819701f404d8b4500ea171c5b88777118e0ffc03e809b25822d1403a85c701950ffe33680870fde2be44b293ad15d9032e04387ef00fa37f419994c5161d021e03e8b4516f6032c0438f3316e2026c7a587d300ea4b04570801325ba41d4316408780fa2d14065808700ea171c570801315f20ffc58783b506664094587807d0fda052c26a862087ff032c03e85b700fa004c57c92dd16f62b845a280cb010e01d42e38a2916e2464c8738e771f76130c3088cc91669032e03e80cb00fe004ca7143d180fe004c329428b80fa2d14749874b0d0a2f3456340cb80fa2d145148b3501960a2c5b88ae100264b7457c838d8c5a17e4664428b96a601f45a280cb0c9a0a2c5634359961e46dc6f6428b9c3e2be43f68b3500fa551c5bd8b4514522b84a3c94e325ba2f141e38789161e42fc1f0834f049a07c2065cb3516f60ffc06588670b022b845469048819701f45a28b5300ea0a2caa38e3902660ffc2698b3516f628a40658927106e0d645b887ed1f2a216c64c82c6819701f45a28b5300ea0a2caa38e3902660ffc5bd89b3019620dc1ac84df09861dec54687a486b32dec514968b00b232c2145c4c50d8a36b2099c6c90bfe066c34a40cb93662d4c03a8c5701f20ffc59a807d2a8e2dec5a28a29155204cc56380cb161e135408381091906304c6a588c71bda111c1c6848e82672aa44f980fd18262dfc641886908de231c8018d350c0204cc0988494819701f4aa38b7b168a0f840658b7109be387c261877b25ba2a343d440cb96f61ddcb4587d3118e0cc47b5407d80fa0a2c4ce86790fde1d4203ec28b00fa45f45b4407d851601f45b8899d158e1d0406586470ca22d4c57092f90fde1f5c4b2947d25ba075ca0890e71baa32ea142cea7055a063440e8a270a820062065c0cb16a601f45b886630e820a2c57087d7133a4be466787ef1b1a25945ad828503ae0f44780874e83af0d3c33187ef12ca363497c85d7185e09d47b88d3d227e184c09081d6850b01f45b88ae10fae175c384938d1b56134c89f83d0819719e44ce8741199e1c543a785a7133a4be4570807d16e20a2c3f791c912ca12fca28407d8516267456387e91a522da457092f90cf2116452f900b0ea22cd41ef88ab15f22d4c52d8651164601f42ec80f300ea52748fe8eca80fb267497c8ae100fa0a2c3f486790ea2402c5638d2916d22cd46678a5f076222ac1ef8af925ba512406580c916a6194477c8616819722445a9865102820a148958b530ca228a41b5836f00c640d4462843708de1c4c4a9407d85161fa44ce92f906b22c3c03e866320ee22ac62f407d94522674563828b1a522da497c8359161e2cd4667900f15f2390496e944916a6194433c85eb00fa1d3c8958fe506ce0dac2d384370196472455484bf19061ea203ec65111861ea43d38561133e01f2284c94b27ed0d661c4828b1a521fa44ce87510cc648aa145c35905162674138d2f9026f04dc7348b9d0fda09c21acc28b06b2181c541435995c22dec59a832306b20a2c6cf87ed0f1213544ce8ac715c22cd41e9867516a623ac1f2850906923ecc6248b888a132c3c59a899d158e356402543598ed20a2e5708b710a122cd4abb8b7b064601d43e98777214a26745638a29257640bc1458b5306b2226c7838d81126a15743b18c570ca216b44e2894b173205c40f78e868517175c33c899d15c22cd45bd832328764be45b887d3214a134c767889b2952169c1454b39834620d62d6805b139514262848b6916f6) (ReplayFast.packedGroup 6 0x26ec3bb804b20d20ab41988f73134502e6486859701e61e2405c49c18cfa1a0c1f18ae315fa2b2c08e89d716161f8419189c111361e240b585a7119e012c797835693af275c58548bd92020f8c33e8f851092232446685d701e627047ba8bba83b719f447285d90c2e2774587891d07c6076c45e8bba93bb19f42ec861707c601847c286ad01be376c53640b180fe02c457d49c1823a23bc0438b0511d60f8c57e8ae316022c1c5858acb13fa08f454c82f09377047458593ad22a62b8a4cfc11d161e052c57f867d1606404447283e3122e2c1436084d4844314b4110499d91de052c57f86791c520f8c26a49138a861e24689924d1f4a12ac5fc801891e30d1c5ea48938f1250521ecd55d07b111a612e84690721156e33384eb0fd6368c70a85e30242190217ec2fd023a2dc40778b610d8201d4ab68b3d0bb210e411e83c70d76427c1b742fd878e29ac17e855b11aa2dba2adcb6d14d60f1c35d80ef16c21d1c2ad882310662dc448684212a99156e3a3855b078e2864aa681ab086a016c4d7823d078e3b4485785fb1a710bf65b6832314d622744198b71064608f41e386bb113636ec2b1883710462434449842105fa55341b7886708e23842077c0ef010d22f606180e91d4e57bc6d4887b00de310406f48ab9f1a2f7a3a8c5250d8a1a4a29acb1b0c2e14d430c4707867205da194c0190e7618fc9918e230c2e186450793ea83af052c5928679292a1c1c59385e503ae0ca457e45358aea1c0c0d98be283af052c59288ef09f219e4595835b07c205ac02581d7149a175c35d85351d86581430b470782962c9447785e5292a13e41d88b2d1122281459587150e0e0f845678ab50ca21ddc3eb823d1ec64844abb8d811b86254a383c5e502962c9447784f907622bf41998acf19d62cb2142c34f018617646ed887b1a7a3e0c7d5828526a10ca65968acf02960ca459245e591de03bc8be8f3886531ddc19441fd856a3bac1fb83e681df22ac8be83190e0e19d447780ef03fa528496987510dc222f20fec31903fa012c383835b11de179446485d901e631f415a9099203236da2f2c707063207f402580ef0bca1c1c33a81fd00960c641a78f831bb63984478834f06b623bc51392650c2e037c071945d08fe006410295f48bcb39846ed834f1f0610e433a835b11de23c451392650c2e185469e80e328ba133c23f806f11ea006452e82ad10461792478c0b724ca160a077c1fd009619d41ad85d70c1e376c478834f0c1636ac7c1801907863c0c513911d1c5e277407748f191de528496992650ea122f647794d911a201d42e6936f13c204d2455cbaf22fa2db23ddc1ef0ec711c42484751887211b43a28a2120aa27d23a2cde5026a03242e186168e0f052c477917d28511be649489bc8cff1e343c580dd23a9194e5938b0115a610a491140a5814a0e4a0b0c91724b9052e0a5917d11de17ac00981610096194c57a91e515cd194e7188161829623bc2f5917d002601fc03a86c71cf6058457a44dfa672004a1ffc02b004e180a1fdc9bf1eb50f4677582b5065f360c20e42ed8bd6505c3a48a950b4e350c4a2428b955a4afc567427f9a4237cc598414b829623bc145832f07f601d417683df07a21c3c3688c6504fd0bb6145832f07f601d4176814b0fde1c3c36888f70872531481043fb85161b442f5807f18d6012a197c2ed051617ac1978ff507f50cbe2e3832f07da052c14588ef0da223dcada8421068e0ffa197c28b0b8e052c47786d100960d3c47b8421065e2b9c1ffc3df070203242ff83d18c8e38a2197c28b0da217ac2e382ed0296508c6ee42ed8bd60a2c36882ed11de0f447158d7285db17ac176814b11de0ffc197891d19150ffe4778f32865f0a2c47785eb013601d4867900704910a4e053819b02ed052e14586d102960cbc1ff8c6b164e2cb4502829287ff012c197828b02960ffc3f785eb013601d438788ef0da2490421084df0d0a3a4c52c856187c62d1a26fc5eb0296026c03a828b065e1c3ca0b86d10bd6308c367827f8e9607ec13f44d595c6341c57e43598a5a00da197c28b029613542f5809b00ea171c36888ef065e2afc68a8af11fb6137a197c28b029613542f5809b00ea171c3bb832f06b2352c26fc04b1df606948c28e8486b30a2c0a584d50bd6026c03a870f0da22ac46f98afc865f0a2c0a585eb013601d4368832f06b113561ff87ef0bd6026c03a85c711de1b449d68a552b6a1ddc38788f70842231c19888f3149a1a4c34a88230a3e0594738841927d6178c4e0848687ff17ac04d807511de004c86783ff1cf600821ffc8ef0b8e1b4468a824882971fb414585eb11de0ffc0a584eb1e661c1c84d8075034a3bea1ffc7ed051623bc2f586d107fe58cc03f8d7321da01d21ffc8ef0bd61b448218a592b6a192403f8075292e134c1bed09b14990cbe2e386d121f20cba1acc70f155e37cc57342ed91de004a145c2ed00ea0a2c73d8b6485db0a2c47785eb07a10a2e2f587ef051619b462682ed27260d6404d870709d654c21acc28b0fde0bb462683df15de2cac8ac807485db1fbc1458c4d0cda17ac1768aef20864a7c5b08ad7267e0d642f587d706fa54c21accb0506b20cec02587ef05160bb45778ad70bd6410c5b093ad2cfe3a145ff94150896216c7d485e286b317ac3f7828b05da2bbc8218c4d267e)) (q (ReplayFast.packedGroup 6 0x17aca0b8dad097e0bb24f6d30116c927765788b6b029601f408e950c8ec707cc3b148879d02283c25d834f016a176c4ee832f26ee089420283a711c20f844fe9146865f04741638061069e2434411832f05221ffc5978b7313da2daa197c32f082d176e00f85db1aca12c436ec6151a5a186a25dc06111de021c7e6811d141e1cdc4438075058e0d3c05a86bb12061bfc32780f31aca1e4c25b84bb142e10749f582910a6e15f42d285a70cf224e41d680210fa2226cacd93010b9a1d348568c010d2a325459781c50db9285e03a816503221a5404985cd05222d3c6008b4c941f01841a78a0f1d721bfc327844f1aca24243c982d9083a024c0c84a0f823a407c1a780b5120e40547648679201618744feca9b00be27763c98d6493af012c59045258a5a14946e549c19d72076a2cecf0b103e206c4d1859d16ed218643092f4835344ac3a58aa9035210de21b83688fbb0d1c1d5809d25591ee64938d9c8ba31e443ee44ef97860ce42e843a1869e39845ea878d0f1613bc09093b5075d055608d834f20ca191427887b920a20ebc76581550742061c7e240a5815202924ddc26914c6178c63180dc918303e417746058bfa181446085cb01b2256c49882cb059e1eaa246c2cd0092123414746f98df214ba4cfc7c311fe27a41568eb8933b0ce44944993a582341a4bac67b03b525762f182b521c5193e37f864e92272ec4480937a917b3bac4ed81e10362369a449c5a329ba1cea435c3470f12224c2f18269056a3cec5bb46f7855a3ab224bc4972c311b760cc8c1283eb1dec0fa46ada63a076e0798f7703b502e60798f7701711a0e11e90be8cd30d3c5bb886b083d17462e888c68b1f20f4493458b9cd230d47178731264501d603a8ad4892f24c44ba4075892e01d48388b5c89ab03cc63380b8892f01d45ae8ad507aa2ca2222c03d11a50c4620b841f08a20772186c34f061a0c44513841710d60eba0d0c423066a0f2c693836911aa0fe4a6f84912496123c14181a105d607140538992860b0d54aa242df8e6e07a2169c3a5238909ee40f881b29ba16748ce427790f222e2113c1e50ded076e07986150c2e133c071806e817303cc7c340ab8f861bac055835705a502c605c8b071596089c587811d1616021c58282772aee51540ed80b1156227f416f86bb1d720afc57e827b142e412c7ce80b508e2148421b8ae285bf02e41138b0f023a2c2c0438b05160e218c56587d701622ac457e8db31ade412a13bc0b9160e089c58781db159602c403086791f26133c4ae8ae307ca309c4758823001d089e05c8b0711de1b748be81db01722c1c47786dd060a2b2c0588ab1160a19e43f788eb15fa0f940fd8d7b009639141a48b012b0e3e0c7b786bb0d8201d42ec89e30c2d076e57f80b11562052c0438b050cae2c3c08e8b0b0172026c5818c81160d02e605c80b10fda31341f281db023a008c58741db81621fb405c8c4d0a320f9205cc0b9010e052c57f8d29044d02e605c81db161e09dc5808aff160a02c4558827b016a01fc5718dd11a2d09ee57e8acb016209ec558427783b62c3c05c8b05159602c45588277016a2bf413dd3a5142d09de058901283b702e444881da81732c1405c8b0b023a2c3c011814b15fe05ac02580c316062c2c08e8b0f0d82008c26a41839456244a05cc0b90306089e043874115fa2c2c56589fd0b09060e05c81db161e2bf405c87ed044e1e24548808d110a0b7c0a18bd30b1609ec75d932d1042206c2728d8900d2365c5e88dd903061aca113cb0b15961f8416394b11b65076e0a58aff11de1da205cc0b1023a2c3c0a58aff0046404a055c6eb0156240435640b181622b8c0ed8afc816302e40588e1f0fde3e64a5041db8172076c5878baf221502e6058867d017223aa0edc1db11be2b2c11e811d16160c8c96980b10cfa1e1458380478eee218c3f087a9051e39e444d84bf008e3b820edc0b10cfa32244728afd15962b8c3f78b0b13ae2ebc58787c3016219f46448acb15fa23943f78b0b064623a41d881da81632bfc0a58b0f023a2c2c0438b0513fa2bf40588b070136163c431877716063744a2a85c7159641d4191902f224235843d48603196239e434a8693215a226c41b80a704ee16042508497145902c60588784828b13142618cc91cee1842058caff01622c0c0a580871ba22bf4587811d16162b2c19183e315c60ec409789fd28aa08f43f081db07da051421a8437044e1314222422795fe052c587811d07c6089c3be8b0b15962b8c11e87e10f51089e1d883e315c62b2c57f814b161e047404380b128aa08f44fe8dd11606171c58587e115fa051421a8437044e0dac7f48d351f761ea43bd8610844f3fa419b83631a6a180a0a2cae315962bfc0a58b0f023a08f47f48b0b044e0dbc19b87e1047a171c8d091a31f7620dc0a241db95fa2b8c57d93a51db902c657f814b010e0f8c0588ae281732bf41f18ae30cfa239405c8b0f0d0619a40ed86bb133919a648b86688d0702e45878afd07c62b8c4cf8669975e2c2a05cc3e315c62b2c33e88e5023a275c5858683117a02e442d8863160e1e243e48a71103502e6341867d11ca04741f18ae31596275c45e8b0b0fc208f41d880b90842240c8d0866906dd02e633e83e315c62bf4565811d13ae2c2c3f0823d0762243475c8597048e03cc4e080b9160e) (q (ReplayFast.packedGroup 6 0xb1ca90943f1962560213ac07d023a29aa077c5d7069e3e0c6ed8120804b03bc01288ef00ea031413a8f4b1e72503448e86c1203e54cc0fd82ed1ede5362176c0c5069e00944778275123a407c1768f830bae198c7818ddb194a139c6d5853508fe1cea13ac025018a09d4176439b9d0206945b08ad7061b1f5c2af42ed834a23bc03a8c47061909d6062839b099e0bb44778025018a13e433c87ef07c24e4c13a88e48737031417688ef073631f4464834f004a1fbc27c8679075a4e4c29a847f08fa21ec00c85b50a3622e498793cf06550e6e176802500ea208c18642ed804a23bc62380c481df01d401282ed01de0c3677d825591ea2bbc21c8b2a84670d3c5ea40ef8c0e0312012c0c50466095401280ef1a52222c5fd8af5175a0bb606288230c760692077c8ef046603bc17682ffa2fa433a176c25511de0094062834f07be22240108b6d14d60bb46ef8b7285db29ac1ef80c5069e598446480f31f660d44126827b043a024484c928506fd0096529825504661d0401292cd14321612012c833018a19d41a782ed12ca2fec3e88517057a03ac22482310f5a4c7401242ed912223bc062834f11a209c4042863b17aa4264079901907a109c65d6952e84ab08cc062867511de0d3c2eb860b1cc21dd48be82ed0c1e09541e1827114d50bb606286750bae182c010860f25f2005409b847d01de433c95989d9061219a212ac8330abd08ce0628255122e2cc4a4a8fbf0466179c1384233818a19d4419834f0466232407982ed15ce2fec77a851685db09a456780c506b656a4597863b23d60c1212ac0c50cea3294573900b0bc908ce419834f1cc22f546b38b2e818b01fc062807d02960bfc1cd823307fe2ba2119c39b061a01fc11982ed04aa0d3c1ef884687ff01f42f289928737031403e82ff00fe08cc0a587890736008c43c80f50fd22ba497487c7065634ec987917110310e6e03e814b16820e6c1ef8baf15d10e6e3f68ea8861b0f843c283e1018a4c9c03e814b28510bfe062807d02962c92176c0c500fa052c59280c500fa052c17684df15d216dc07742ed818a01f40a5807f25820bb4062807d04660f7c826802305fe19c43ee86332cc10bfe06283df1c510bb67af88f6846701fc062823300fa052c1768de915d10bb603f80c500fa052c1198b3f15a245f48588b40846701f49608a4c818b23bc08e80b5010e03144f680c5023a02d41bb83ff018a08cc05a807f00ea0bb44ee8a692b350bc604580890a6d0bb6062807f13f908ce03f8d1d11de021c05a811d00ea2d046908af5237a2d92062c07f07fe23bc04380b5023a01d40628233298a3f341768b411a422bd45b2839b169d0bb697c941705da044450482f116790bb65958aef1676285456b8b6117d23322088c2ed022109be84a886314762d0212ace5d227d08ce03f83ff1a3a23bc04380b500ea08cca0b825501f2315c7398b49141e2cda12ac8ef010e03141a78bd50f1201fc1ff8e5d04aa1cdc119826f11064be408e83a9075e1f142b788e10a4604ac9bb85710aea0132137c34f25d21f1c66e84e5030e030420c81e908a2082a12ac789018a11fc23e8a90818b1fb4062412b9e4e3b5a062c07f07fe34744778087016a01d406287910f1e04ac46f884101f254aca0b8c5716922cdc38b8fd6825703143c78791119223bc04380b500fe0d3c80e85230d761634095959104de1064228825484df03e41ff88ef010e505c03f8d1d016a01d41cf88e918ae33a47eb8b3684ab148c477808700fe1c042b880c511921e443c780b5203a163409580f919ce4be41ff94170eea1f4468e82ff11c6145426988ef010e04746768e6b2c8d04ae291834f018e06cc5d88f210e02101c2068bf1075e2074186826e818b04743e8807f07fe34744778087016a01d41a788cf1cba031495683b107c2238c46f94170a4632cc35d825508fe11f400c8fcd19da1a5454a8f1709b204ac188cf15168109561a783af18e609bc5d882b30fb1031603f83ff1cba04744778087018212d4257825505fe0f84471939311be4c2428a85230116031217fc07f069e0c444fc82b304dd095603f807507fe23bc0438fcd1cba030424c80f9023a1f443f98d1d016a0d3c23f847d26120064010857d192a178443182f105fe04ac34a869b22721af43648531165636cc4dc88f882570bc417f88630afa11843f9816511260a4420282550d261aec35e890d02562caa449d0e3179e10722f0cb6127122cf212ac2f105fe09545938a6916550bfe56b8a6915a50956191902f1b66155c29889c3131200340b88b7f04aa0bfa178cb2515a22ba459b823d05e10ffe30f88ef010e02d408e807f00ea16dc2f082c71d0227b43878893041a0ddc35e89dd0b8e231c1ff91750d2602cc5358cbb0b0e12844c648938b6e178433688ef010e01fc2f18dab1cc24d2c3c990930e7612c45cf8595270d178633685b711de021c05a811d00fe17844498e611bb61e3c6d581211e06139c4ae808908fe061c892495d91de021c39d4893823a25742f185d1293a0c3444645e190962f3c1258a171192178c2f082b5060a3baca4e83a509ce190c4498a32942f2f3c5d8834f1cc2376c406c78f101a060420e49fd829601f405a808700ea17ac11987ed0b6e3f344fe4a0f95d61c5c68a49fd829601f408e808725f227b40ab82ed8d7a) (ReplayFast.packedGroup 6 0x5fe026806f1a9e232c3c48f1f05ce03161108702809b009402684110826077c7c180c5031a02dc6b28181248e0b9c0bf8bb10dfa038455d417f804a0384012804d082610447c180c501e6063405b818103be491c0cc807d1aca1e24203817f103a208c9a2806f05c60e141db41999d4e2074070817f8a8a3e242b5861a81f73f3434d40c5809a104c6ed85d908223e0c3c881df004a02ae9238b54809b02ac06280fb1bb61e4415a8f5b02c205fc1f38e710ba2524c87185690ace0fdc08e888d04961f14026417f81f63d6c5e78823084223d403e4161856a219452440fb818a02ac01280f302c23e0c3c7840f01f6198c2419247104212b4259853f25323d9c30c938d0c8227dc39d8757028e23a207dc1611f06103c20183310f1e03cc06280ab00ea118401280b102fe04740a887c31f9a03840eb80fb0d7623fca49881b103e223428f84b30d2617347248b270766350412687ed0f9503ee0a880251f060cc424c80b107da56e403481c1102203241398d0901f629e41b4836b0596066432389c08333066454a41d783b2358c33e820881f7065c0e08811019209cc6849463072629e435f8369005a0dac16589431252041c07d8ab882ff05847c1840f0f1e03cc06280ab00ea01f4142881f1046075c0bf88f2850b01f40b08f8301e6031405580750a7212b40eb8c6f1ed21aec115c51f00ea08ac5758e4914c908ae2f28d071a5238ac59841d7804a01f41f686470cea19f404a82731a121b0453c8a95060606620b0c0f3018a02ac1ab8e8302c2205c20e822b03ae10840798e830eea009405881510f864ddc4818569048e186c13984ff01923fbc53c422b86ae03cc7418161102e10740eb87c326ee240c2b4929882c305840798e8306ae009407081d724be3ae4115801903c6534c0718bb12b72101440e422b86164fac5e7881c83af009407080f31d061e243ba8357018a02ac03e82210456075c33184830651075e03a84ff0d8229e468381d684570d5c079802501be091c063828d03c606fc9cf422180fa179417f416181e63a0c3c4877506ae031405580251026491c20e848303c6534ca6e842101be047403e82210cea0582110c075188a13fa0fec663256d03160558075016a01f41a48f83004a031446485c301e6175c7d98f5b08424a942258d45278e0c4c923808b03b207f45248e710a3e15a42b38207012a1a4c36088f510662d9401184f50cf2545428942078cea1daa0feccbf00f903161a48f83004a376ca0a89e3018e078c062924703fa0ab42028a2283fb445440e93452549031640b9115254a15ac2b4861a81570094061848701560c2c88a92a50a764642055c5d91bb602ac03e80c3004a121c92381fd0d6e150c74182470f12031433a85e502c2433a062c5d91bb602ac01280c483fb17646ed80ab00fa1aec9a88c411b9a08aa062c3e509f100961a780c5004a17640fe8f831a7a2fb489f86eb0dc21ba49a88285031a01f4156891d292a50348d9841d203e118421092a504923d1486741fd804a018403e81fd018a0f7c1f086790ada01a41038a9b069e17644678a730b05081e0fe83df07c2031433c80250bb215b4034893927260d3c46780c30f2606343f691b308fa0e7c00a80c723be184c2c941fd804a0184062867911d61fbc42884d109f106fe0df845e82bf40640fe4025818a0d3c012807d016a08846b2815f174e1e2c103824705e2447417e890d083a106416c920085fb009403e80c504420bf422789c085fb19e406242f1818a0d3c6b282e78cf2160a123c0f30cfa366a103c02500fa031437f86bb010e0b9c7e6811d02be2e9c1a782211aca1e2c05a807502ae173434a816505e2081c12383e12a56037c33e815c848f009403e811d016a03140af8ba705ce055c04389ed1d720afc35d807507da091c6c5819885cf009403e80c5069e08846b2815f0f162e9c07980870cc60b9a123c02500fa047405a80c502be2e9c1638247010e27b41a782211aca1e2c07986470ca2055c173c121181219049a5912c848f2ad45568d2128962b020ccc70f0b9a1a4c34a8c5700021d2c3a481991ff215444b48aa882bf009403e8087044203141a78d6501e602d408e8679048e270403482e70f26176c49c815f09750b9e227884b055a0b9c7b9832c84430314012807d044250843c68ba705fa04743f691b91d8211f40a1866923c5088617e80c5069e009403e864f016a092c1108b2d07862b62125c30525423bc412543c380fa0474197cb6d058e512c5b5422185fa009403e80b5023a0cbc950830504420eb65678b3115ce08b68588b2e84430bf4012807d016a01d408e832f25420c141d68275041a021c06285eb045a2b2456e89f515ae218c73b8adb104a3fb42cc886104424212182c79106090cbe062834f0c9e02d4486832f10961e441258304875b0d3c228840703ba0eba116c2fd004a01f405a822d0f223d6c9508304845b009403e80b5023a021c1a789ed065e1084228822d083e118476f8f45078e4154690422d818a0d3c11688870bae233a197ce81018a0d3c327811d121a3b24197439d8f220ad440f83051096092a17ec02500fa02d408e808700ea03141a7824d04d208a411288cf0b863a3413a82ed04f62f3c7758f5b074a0e740b286950d36147c410885b1ed62cb457882fd15b10bb613a807d023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2334026807f004a02c45e780b5023a202407d8321029a0544a6e807309a60c44055912e82a323347de414d804a013403f811d016a02ec1ab84990662017c5e78bb1003a000427287ed1f4103ee19888cd0116168c2d0888300e6000205dcbcf004a02ec4048e4e8177017c5e78bb1003a233c2f180b5023a013403f8025002a023407080950302106200ec8cb1019005647f8bb1032e2f3c411805f009a00741598015038605f406283571d06106405d8d18818b02d408e807f004a02542f188cf066202f42789256817b02c418880ab14122cec5748b25167a0ecc23487d31cee09bc290889481570c4403a85c7118e58f43bb8a191281025624c807501620254000833315d22bac5778af114d22bd204ac4e524ad00067e68d1d01623caca0b827319da000477e817f0c523a94540401d809a01fc03a802511fe2ec45e7805f016a047489d83211042147c25c84b3119e007420d816529f6347407d401d866201fc01280b10822025404481d91b72070400e92571e55025619880b119561f3c0398f2b041200740e040738c7a19143388cf480bf013403f8025003e1e4415a805f179e2ec47758f5b02fa02aa02fc04d00fe376c72e8791016a01d401280b100be1c3c5778b2b066611b41d98621267e0e4202fc04d00fe01d415a8e710a3e376c87185d11cba170c3c8811d0d3605944ed9493278e223c446866d23b50136026805f0b86176403a80f31dd6276c0d8816500e602545d88e8d018a39c204ac073009a017c07989db0bb23bac0b2842100ea170c05e807d197e39c404a80c58a3e1a6a039c04d00be03cc4ed85d91dd606c46d381d502c222f433a81510ed601cc95285730ace39c2039c9db1dd606c40af405f80e601346ed80c500be0d5c7418181016e06343c48813082e05340cc8151263a353c11041998d7610840cc86fd05b106669bb8702829b376c062805f03ba3a0a02fc0c5009a3e0c3c78415029a207c256805f0fb2444a02fc0c51f0610543c7814d103e12b428f8ddb03ae0d240b2805f0dba01d405e86bb1f9a1a5a02fc0c51f0610543c7814d103e12b41a486750c3203240da805e829b01340628f83082a05343ec8bb1104636c403e414d9f060d2406284cb0c3618540d78d2c818b01cc026802503323e0c1a480c51012106c1728865179e0534266806f10b206ec450889f0c2e2fbc473414d8c3618540dd8d2c818b013403981991f0603140dc8285099a053403741b99bb60134039819903ae01d40628f8306920cc424c80bd004a032402f867d036a073403e80950372076c156881500de153c26690170c2a1aec26980b10b9a01f446888f311ee231c167862f0d2a1df44f08107033a372a0edc78f0836207c60784ad0c29075e0eb8bc08373013433e81b9039b1f0c72189031d720ab420d41b9817a00947c183490162073459341b59f0601cc42d8349004a02c40da953b036a021c1a48331004a02c48f48a67010e34a4445883304e106d61a48331004a02c45738acf076a3a2a0bfcd41072a561459340c58cf2013403981b9033102f6039804d0bae376c05e80c503020662062c5d70cc606e205ec1b50bae376c039804d018a01bc0fe817f017a06661ab8e091d0502f6062806f1f06133429c80bc82ff02dc7c1878f0a723362062c1b50bae376c331804d055a031430a8e97033205364658357095a5582062c04d0bae198c0da81db089e0ab40368025018a46cc46583572ac22f041c384b30e06190431e8ca3029a1d5c47440c5809a175c33181b503b6113c22482ad00da376c2058f8302fe38b406241db855a105c20d88cb06ae55845e084b30cdd06d62eb8ddb00e620144038d65017f3a0c26580bd89c6405a039c04d091203cc03982ad03b6232c1ab80bf0cc606d405e806f0373132c7b340bd8af202f20dac819174214e47b3806e817f01cc0ed841506ae232c026848903ae0acc15680f3004a08ac40c8ba10a7214fc03780151ece19d433e80bf0e6e07a40dc81b50c3508ae03981db082a10241ab88cb009a12240eb82b301e60094178801505ce12ac1158151133e2ec439b861b05fa06d405f81e88457076c1ab82e7095601cc15982f1002a1054465804d0912075c07980250456186c30a86750cfa02fc07882de8457076c1ab82e7095601cc15982f1002a1054465804d0912075c15680f3004a4c742bc822b00de19f40dc80bf05bd0bf633e8e4285cf01cc40781db05ce0d5a178c073101e076c1ab84e105cf132c25e422b8c2a3da42bc856b1031076e026848900e60ab4115867903b50b6647b807c8457013403982ad1d7201f411592b1083108ae039804d091203cc7c182ad030202dc037822b0aea0a1633c8618845701342448d651f06077605b82e683af0acc15680c327364d4400c859b23be3d3c20a8f7080e70134244807302fe232c774835682ff3e0c0c6841e80e70134244817f00e606667c180b7083d01ce039817f009a122407988cb06920d5c41084ad0c2a19f402f911d135501ce0bf804d0d761f640eb806f03320b945d88ea7082e106c03e870311960d240ee911d104201cc62d822a833312244f4881b254a4ddc465878f016e51720bfc19902fe075e2bc856b103905fe02681990fb205fa0ccc04d091203cc62e417f809a1224079806f02fe3a0c99680f51eae186c30c86750e05) (ReplayFast.packedGroup 6 0x5401280c5019601d406180bb00021fa42ec942101f6045462f873d023a01f4808805f18f236c48a44115804a005406280bb018617643f481150f1631e43b791b0822b009402f83e5002a030c00087e90bb2508407d80191a02063483992911b1103ee04689eb11961e2c0c686aa8197031408e807d11e602ec062811d00fa017c3608254818b0004062806100ea02f416380bb00be005401280b107da23447e690130042055ca9785cd015601cc05e8025017600040628061058e01d402f80b10d76055c00b85cd004254bc19988c70eea3a7c000805f002a00940588a5f0fda0ec41c8824d1d821f2c70084e50112050c1ab82470cb62e22062c0bb00be0054000807d0cf21fb406285d90ada2a9ca10806d00d2293497c915512721aec2a940c5817a02ec03e805f0002009403a8a4d1df63dfc7cd8aef0b9a1de445a40bd802a175c02f8025022a404a05dc7ed004a000400a8d29058e021c33a805f11d60f94010827115ce02ae1168ace80bf005400080b5069201f402f8675034a02ac03a8b0922b502ae00080b5002a017c69480250d12387c163867500fa0d6c1f684f70fda293447a86bb0d961b3421080b90f1a02ec0558b63033e0524700801914e2280a05dcacf140a2cc47df831f088502ae05a807d002a017c69480250162000470f84f7149a1b3436588f5058e10ec0558b7314422d3c69089431a4a0d645fe40ab816a01f4000801500be34a401280b11c3e0f0433a88f5087611b452686bb0172083416383ed01560c8c4fa8adb24b2013c4c78c048157226424a85a703d6081a02fc0b500fa00540118768809b2ab49868ad2802f009405882730002047416380611a1229e4199817f00ea005c2e6930d1145005e1998c39169a2d3c5938ab918023334236924b1cca3d641798990802b00540a5807d016a047400083ad002a052c03e811d004a02c400080b500fe01d42e383ed11a2005c35e870f00e630fa00bc07f002a052c03e811d016a021c188800126010056000801500fa047405a8376802b2c94000801520860c645744015964a00540008b3f058e2d044138db315a10056568801515d2008c3f08b40802b2c9401292350161004e821801280030004043814b009a01fc00b802500be2cf400a8b41164a2ebc0098ae8802b1e2443c89170fd216f43e380150f910256538882080bf0004043814b002e01348be94f0802b29c498788208003000403e814b009a2c9459d8a0900fe01d496087f3004a02c41f68fb51df623dc6838421087610f45748349002a34748068b370d2a1a4c98681650aae2adc20c93eb15520f8c243896913720e040e180dd02ee126408385310b0e18ba00ac00100fa052c026807f25822c946838ae911ee1084026807f0ac23a12000c04d00fe005401280b1012a017c2f18001016a047405580bd018a233c74183310196019405d40cb80fe047405a802501620fb44688045019633447018b2c819701d40398a2f0b8e383448840c580ea1dd43c480450666231c2e38cd109b6244205ec0ab009a025400080b5023a2424210807f004a02c41f688d1062202f45738a11159d02f603a846d2a76123c1918ac9117e01ca055c05f002a178c00080b5009a01fc03a802501621c3c5778b2b0156242456b8d0d16c21e240328e83017709b4278842f11ba3e82055c0250162013403f80750e1e2cac23680b515de0ecc1998a150e461c8408e8f1d1f6a10849bb854f2172032a04ac0150c3e000405a804d00fe01d401280b10d76243421093770a9e0074236809516762bbc50a9385150e1b2419983b32496125c248409588da1b0c35e8a0915d235a419983b32496301c1b48763124e258c75a4015800202d408e804d00fe01d401280b1002a1aec4868421003a11b4710953b091e0c8c56b86bd15a1007659286bd1655005600e8015009a01fc68e8075004a02c41f688d100e6013403f8075004a02c400e8333002a34741f68b25164e2cac32490cd0c9228144638eb12b4e127c552407386660ecc9b78ded1a82278410b86950d2602b40e584a7125225b4149843702ed007600a804d00fe347405a811d00ea1fcc01280b107da2ba45738aeb15de2bd43248f1718ae1d6409981070936164200ac04d216d000602f80b5023a013403f8025179e2ec400e80150a4606cc05d8073119e04ac20e93eb0bc6202403f80251c4201d405880e1012a02ac92b8045066636543c08000815747dc27a40739762005429181b3179e047401288cd0156202420d8313017a031404585a30b4201ca062c809009a01fc446832102a102f6026807f00ea02ac5d880150a46216c1ab849906621aec0cb8823016a047401283ed1a3a38847e680bd1d1254bc843869504e62a5461c90f5154902f603f80b5023a009400040ab86ae1264198804d016a047403f8025015600040558357004a017c5e7804d002a148c5d881b30176007405a811d00fe1f3c259882105660252055c357004a017c5e780150a462ec40d980bb003a4f3405540bb94e24f9420d40ab86ae138c08e8015009a408c1d8807f004a02c419888cd1762065c41180b50cda190405e80f908f60e4a00ac05f179e2ec400e8197104602d408e804d00fe009405880bb119a0cc41ab80fb002a023404a80c509da11ec92b866d0c8203e40558d6881f702ec1ab84990662)) (q (ReplayFast.packedGroup 6 0x19fa02fce1f009a410c02f80150c3e004c047807f2661023e660808e80270134009408f91e2018203fc61f009a0054a0b8689008a1c54000804b01625b343678c770b8a36f42d592091a96041c0fa405f802a011438a861f0002012c46883b107c60f7ca0b80b1274a0cec72889e11dee040c08485c5128a2ad46908aad2462352c2d59367241e12942128d02809b008c02680150bb2000470f805f0f124fc4467834d00fe1bac3b4407f8a8617647ec818280bf00540308768809b008c30380011c3e187c02593a51d5601d430380b1008a0004025930d009a1e2470f861f0fda0f046068252809b387c022804d0ca22ad45608aad0046017a026c607004602c403a85cd008a1c5430f8db52aea013455a805f9a4222445474045811e01141ef80150002017c0979163016a00545778ad7165601fc5b2800122a6012a05ac0010096023c1ef80b1067600549a48ad71656017c1e980b5243a0054595805f15ae0f4c058800100960cec9a48390816b4cfc6a0407f811e00545958ad70002012c03f8b6102d60f7c51f80b080ff00040258015023a01f403f8023823a008c03e408f802a023c05a8b64811f00545558b2b15ae00040258323011e2d24233805f07a604bc52d8d0f091e2bbc210870b1af208c4144824d183e3a441a89572816b047403e814b09f22cea047c00100960054595846700be2b5c1e98a15011e2d843eb957701562d9484a83231cf249b444d8495034623e42c081ef129502ae00a811d0cda38a2047c0150002012c595846700be2b5c1e9808f15de108c247832316ca04743f4807d18be052c59d408f80be04bc0478518810f0d1c5318fc7255901fe0028aee80bf00540128015157a387c00a807f1676026c03a85c70002012c02f811d1a422b5c5b087db157a0f8c5958323142a1ddcb53846710c65abcabb834700862d247e688c711363c1c73c8f6b126a40bc6c083430aba20dc07c8c9717ce2f0c51681ed03a501fe02f8015157a3e64022405f80fa005455e814b167619f459580010096001457783e311d61fbc8f28d20808b0054012c00119dd0056043814b002a00040258025025a2ba2012c015010e23bc6f44015a2fa005200bc001009602c419d91bf1ca215948c040158cea021c4778001002a005c1d88a5f1e72009496683bb07a602c41248347057a145c075933505c20dd430e40259a420f4c56e4017810e23bc00b8a5f1e720004025802515ba2db47b195770eee2884690842908ce19d447587d1002a45846aa94bd1b7e58cc2488d7f00ea158c35d81ef009e02e4040898f041a21d415087b107fa135c64b40258852119c82a92cc802f005c000804b002a0f7c05893a5253e0f8c0438d2114422b745988429004a04dc5b684911a7e02ac0f78dbf2c6621d42b18080804b00041334017800200541ef93a501620f8c0258087004a005c32940258002012c00a83df01624a7c04388ef026e3ce453d92cc802f291453d924315590056043800100965324acb801514be0ec45598ac918862b9a00ac08711de17948674001802e00545968025000202c456782570fae5482014c21f27b9005e014807f00ea005c68e8001002a3a0401280b120ce4edc38e902d029601f404382ed016a0e3c78c402980be047403e80bb0002069402280151d020094b3f88f31df623d433c86bb0daa1b5c03a84390876176430a84bf0996154c3d587a5041a00a43eb8978817745f402fc001002a3a0401280170162017ca548061016a01d40ab8e19299d02ae67e808680bf00545358001058e0094a26804500be294c03e405f8002011400b802501623b3c5698061016a01d473f8ac8808b000400a8b6b008a2db4b578ad8808b45f4000801516d6047403e882b002e2d2c01280b116c23bec47a83d700ea10e455f8b9715e1005e02f86630002011408e807d034a005401280b1015602ec5b58b2d14aa1efc43988710692005c3e88c4f275a0e6c55f8efb03f601d42b68a0d057e1124384903b11e64fac36b86d502ca3fcc07f81d2802f00040228015023a01f402f81a5002d02ee0008045002a02acae9805f023a01f40d28e81061902ae02f8001008a047403e81a5002a3a0405580bb061a2b3a05dc0ab008a047403e805f0cc600040d28015004a3a040588bff2a7223cc3fe89f50d76155494c8745097e23d401787ff0f5606ac10889788157011408e807d00be198c2eb8001034a00540128e81165a295456c87bf11e61aec94c92bd0abe12fc55f87ab26720a0c81a839a80bf0004022811d00fa052c00a80251d0202c47378b3d17ee2b42022c001058e005401280b1015609d40228b2d1bc62b3a022c001015601f405a801500be009405880452b7a189c9b740ab8002069402f80151d0229ac2af405f80020b1c055814b00be01f2055cb4100e72b445928f051d9d017e03f80750b8e005405a80011d0200940588ded0089005e740855e802b005405d882300be000401280b107da23440d2807d010e0474030890d299e01d435d89ed0e1e02f40ab80170b9a008403980aa802b1fb400080bb034a01f400a93770dfa0094058811d010e017ca6784210186005c010901101560ec4236848f0646209456d40c381620ccc2eb866307dd02ee01280c50fd202ec00a8001019601d42ec80c3284203ec08a8c5f0e7a04ac0c690728257) (ReplayFast.packedGroup 6 0x4512412b80022cca093c001123d04760008686822b00045ba411180022c3207dc00116f103de000891a819700045be40c580022d42061c001170102f60008b428177000457b40ab80022b12022c00116dd010e00087f0806300045b38b7d16861b44791800101762d0c5b38031079a2dbc76d864716fa1b4402180750b8e1c3c0228d0711ee1a5457b842102ca0d2471f8f5b1e4a4fac2f1873b090e167c5cf404580021c3c2e383ed0da2289468388f718e21a5457b84210876370c3bb8165069238fc7ad8aa9118e4fac2f18969016641940bb81c3090d010e0008b6716fa2d0c36889d10bbe0d247c6804324c2063406e86ae80873e341a48043115621ec28680bc806300045b38b7d006202aa021c5df018603145ef8045008614340df8c5106ae1062062c7910ba23ea415a835501ea061420e88652731010e5ef80450a1a06fc62883570085030e2ef834911563e3428680450d7214ecaf692a5008501160c280450319010e63493eb18a2010c00c403180022d9c38780750e1202ec5be8b430da228946838c6b11ee2bdc4eb843b069222ac7c6850d1b8632741748031003202f6a42818b204e010a055c00116861b440558a251122341c47988f71be61d2c3a4843b091615744938605126e271c3d1879f091a2b7a05dc00116ce2df45a186d111222e045a8942d0156478400086d1144a10ec9728d3723b21d242c087b881631a4c34c81cf25e102ae0fc874a813b173487a869481374d64a30408782161364496896680fb198430b40738a3e1a5a030c0011f61017e1938929132d012e19c8524808b1e3c6209400808737640f381e30d7216ec06340319bb240ec634820f0f1e0632012c001144a2c845ba817502da1492010c0010bae18641c083850962088cb0d812107d1005e22482a5222900562eb8e61069e0054063818d030e006423e83a9075e0c245bb895500021cec32f911107d500561a78229293a0eba009c77d0591003e64b802280030054012801707c64c9c00b80011f3202ea000c0170026003c7408021008a0054000804b013601d4018814b0b8e352c058804305da093460f80f91bea27ba018c017001e0b1c0398020802f003c00980450002012c00b8b2d157e00c405883bd15b20cbc08e911f00f900c600b83df00260054018807d029613e459e40318026003c5b58b2d023a0b1cab440178026003c74080450002012c0188075002e17ac0a586bd0b8e01f408e82c700be0f7c1a387dd04ea1d54106809d25660d440f18c4d090a0ba438788c706863afc64a91750d2605cc25085871e59017e007803100ea005c2e380131d0200040258d4b016100c60078013002a0004025803100c201f427c81a507620f7c05893a506760e446df8c3c802f1a2402f80170cf225943e887ef001e0b1c1ef868900263a0400a80010f661ec412684d3183e4acca3381e30e764e340938086802f003c59f8b2515a2005c08e82c728962d0202fc001009602c419d8013001e3a041e0805f159e27d456d8463018a0b1c56e8a6b104a0e4412d8e030ba6175400689af0f4a39647f6405f80024e941e08001009640f4058400f80260004025800f017a030c02f962b1679017e0618013015602f405880010096011402f8657157e445c81e8aac80bf004c007809b00ea030c05580bd00be171c02286bd0002012c058833b274a352c93f8e3d0bfe308c2fe8ee31ca2071c2d480a50262127c53e8abe818702ac05e83c080bf01f402f814b1bed02f6009800f015602f404d900d10fa598205ec0ab001e004c1ef834700021f74b3081231a921d5200bc0150002012c05e807c801f02ac00980010cf2003c00b83df12ca030c04387ef11920d4410e822504ca53ac6bc80ed17963e7c63694dd024d005e05583c1001e004c00093a5002d003e05580130bae030c00780c5823a00049d2801500fa012c058833b078201147ed8bd90515030e0099660801f02ac33c800f009b0d3477284e30efe3082007c6790bae1ce405c80151f06278c30c8a630186031414692a9001e0132062c0012666288a061c001009602c419d80ab07824be433c8013002a034c46f93a501ee2fcc27e84d307e639e456e40bb81d619f41f19011002a058c000803b0a1e473c1c193350c3902ae1f18013000202ac05d8a4301863e6405a9661201a2ec44648c731efa59c495940c3802a0004025807d16ae02f6960814b2d6d02ee1f180bb264e005448e91d68177000405880130156012c00a83e3008a04747cc8021013601d468e8fcd1a9602f471a86490d7a315c6c8874b01f203240f5868502b902ae000804b002a0f8c00980451c0e19c402180ab123a02c49d280211f320cec04d80750e1e02d45d880bd0d7a171c3498d4b0a3e1dd415b8819103e168c77280ba817b335c59e40bb8522577c6a383f8816b01a4073883080473cf435f86968027004c011811d1c3e1462047c7ff1fce1ff2009c01300462b4c60e8b27008a04745a780011936012a02fc07d02960054000804b20b229da026c015123a3162011ce1f009a008c28c404d80fa052c0098015166e402c011891c8027004c026811d00be01d40228715011e2d0435e827e811f013470f80450002012c0478ab7164a326c568408f9c3e4be402f80750c3e013400a8e1f282e01143f687150c3e0054088407f9196))) (q (q (ReplayFast.packedGroup 6 0x464c025c04b118d008e03b880305322fac0118707118d001e01281c7017a003c4eb813102560454417882d0ef204b441183fd0a56200c05f86bb0d8624344d38931128e108405d895b131e0a7c003833704220d9c1b683c901b502fe4eb81150a5615f438786930d2e200c2e185cd02ca0a44062828b26ee0fac20e88cb017d0ff605e800f13ae04c4387812b038e0454417882d104a04b441183fd008a11643ce81f30e9a1ee42d789c51392252c4d081690d2a173432e845f08e2074c07f811088bf1c3c09681f30e9a1ee42d789c5129605a434a85cd018a170c323834f08be11840e081d301f233520f9c1f903e6368222fc70f025a1d343dc85af138a26c44a5847102d2074c34b869501f214b42e684dd21ee324a22cc12b025a1aec361890d134e251c49384210176266c5bf847103e61d8c2498151064d0ff60e3800f13ae04c4387812b022a20bc416882510460ff422c81f908be11c449989cb026216bc3a6445f825604c40fc870f025a1e743a686470a1204c438781c302d2074c34a80f90b861734062863f08be190222cc82307fa1c3c095812d11650ff6095812d07f900960e380bd001e275c098870f02560454417882d025a208c43888730fea009434b83fd8d761b0c48689a7124e10841fa876316fd009608a87f510e6000443881c7017a003c4eb81310e1e04ac212882f105a20940968165004a118423881b518aa253c55486c30d260d3c09685c30b9a2fac73080c5041a08ac215402582ca04c438780bd104600944d386bb1d721a4c16c85cd153a3ffc06240258e1e04ac09680bb07ea399401289271e8a108448686bb0f790fd605d816f82a204da012c70f00063994493894316fe2fac3b1816f0d25003e095846707da04c438781c7022a20bc3bc8823001e1fec23a80250d761a3c486842107f9003e095846702621c3c0968115105a20bc23183ed038e10943bc8823100611a414d829d0d761b0c0078023121a249c24c817307ea2dfc22c857d21ae0f9c62944638e1e21c443987f70fea118c361892716fe05cc34d88c50801009634a8025118d11d64628691080111a64018693053a174c007446390e221cc3fa869702e605b46d044598256275c233882f105a1de409680bb066a116461994de88bf13cc202445988ce0cd41fc94df150a0a742e98c96804b275c1a080248887110c29686928887231c8ba8341192d033606682de88771aec4818be4886f2cc44128b2e885f19846634425822a209407d40c186a203041d5441f87ba01fa20ac1a51b7d104e2758da31511104657a8b9b0175103e2ac81f30e8e1d0c5bf86931312162212cc4dd136626dc49282591265103636385c71b090eee5c68111077604da187c7eb0bc6102a169c7eb068e07c41d583a705a61e2c76241f18f1a09a40f842ff912e157444d414595460c3c2ee40578cee08e417f402b8056051202ac05700a9004e0b9801280070cdc00140b1918a02c2033c8c300cd0136330804c861307bc184440ba1b618da169c39f05a51026344873e880f1a2438144058d121cea201c6890e010656344819480371a2400d43ff8d12369a0c8c68903210fce3448e5c87df1a242a543eb8d1215221f4c6890a890f9e344854c83271a240c943e58d121cda03ac6b700e90f8e358807487c31acc03a43dfa92201d20c6c18d00e90f4634f8074878f1ba403a43c38dda01d21dec6f100e90ede353807487671a8403a4185830a01d20c5c18b00e90eb6354807487531a9403a43a38d4601d21cdc6eb00e90e563778074871f1cd403a43878e5a01d21c1c72b00e90dde394807486eb1b9c03a436b8dca01d21acc6e300e90d5637080748677150403a432f8e6601d2196c54300e90ca629d80748643376403a431f8bbe01d211cc5d900e901663e9907480ab015402c41a7985608e2001c003034d0c6623c9268862300ac69c430d8d8231aa026c03b009904ce2e3813286172a4c82b43098e3e282a181c3c914c10bfe48a88a482f319cc0bc42fd8b8e1d42169c3a305a5009e013861082f703940bd42f187ba26a2176ca410a250b9e4648e3685bf00ac69a42d980da3cda167d65302290b269bf80c4858f1fac22c42c18f164f3215bc34f16ed0abe43f8ca8854b19cc77642a18f120aba146ca9701f50a2e37e9186850b0d54327413f827e031213fc8ed022109d628280f284e73e040884271a2fe02ea137c93f025509b69ba89d684cf4f6c0984255929a032a129d1511649092635a8074848f1ae403a422b91961e34135878b045502b667f822113ae04c405d812b0222108c9b78d4103060fe4732848f015a0b041098c16845b586c5e4422b82420eba114c0ed00f9088e21183f8800300048834221800249ca10fc001255d085e000942c841f0004a184209800228e2103c00114dd07f60008a3483eb000446c41ed8002429a0f5c0011e4507760008bd683b7000423a41d780023b6a0e8c001178d073e000917a839b0004a1541c780023d0a0e0c001288506fe000875e83730004b2b41b5800222a20d7c00128e906660008b86830f0004a5a4183800253ca0bfc001278505f600094ee82ef00040e84163800246320b0c00126e1057e000916a82af0004a054151800242d20a6c0011ea9052e0008cf6829300041f441438002246209bc00115bd04c60008b66825b) (ReplayFast.packedGroup 6 0x111a0fcc47b03f204aa23dc1b307fe090c166c39500dd07e608881b30d7617ac098812d048a01b420183b3031a126401b89c9128607e41668e9901850c3e08689d7038e208c4d386bb089a04542128003005a17ac198837f0702402423c8029137e11ec187806f072a06441ff80dc805344549f58028861f0444198838101920dfc2f588c5048604dc5f2860301861e7c18784839d42011223dc331201211341bf86bb0bd611ec1ca806f05aa090c88a832107662f943239065018511ee198837f0d7617ac201806d17ca030c53f8aa288f302240148092853f0cc44eb811508c206d423c829f017611341ee913325690a7e095847108de11842f588c5066204c40968337067211ec0619051026e0ec411e848310e20a7c36980d70622180a241c23d040e130c130862d008911ee238846f08f6252cad38aa888f721c4ad3829f928e2aa44c78b99053e14a45fa447988c217ac462833113ae04c405581d708c602ec06a83370672345436982df0c01118e22692b518fe26fcaef8384805b000c23185c90b9604543bc810d005a01140009157105e04b409b87d7205e024465d8929131626f48d78bf50b0e34ba239c001008a11cc0228257026d11ce04884698fae04da231d005022900b6001811522ca00b222fc4eb0fd6032420980ab01aa02ec22692752bbe4be46a882b6805b000c08a87790372071c08689d7104600b400bc31f134e0d249f888cf077a0e543c5806f031a0b6400b8f6d085a43c2016c4250006045405d831f053a20bc416812d03ee02ac09580d5079242e46f7802d15521e8c5d2860082ab0c7c0aa842d08fa220411592e88333066446385f3005a2e9214ec5eb03ae07de3f5840a833b04c40558cf921e104360018115084a071c417882d1046067408681f7017604c438c871b022a1de414e4237825a2dfc1038927046e416a14ec12b08ce108c46389990b960a741fc41f782621c6438d870f033a04543bc812d0256119c08c8001118e26642e581f7053b0a6c14e820683ef0fe469784271f5d04660958467042e04c4387831f0e1207dc088845f069a13c432280f90582340408c83c105dd0b0608882c1049a0eec647445f863e43c422cc31f119e1e2c9f8961b1eda083a0fbc34708b104364118115105a20bc0e38425000606743bc81f7021a093c05d81b902560fb40988823026e0ed405583d31be61aec9c5890c885b0e3c197801887fb09a42f1826b074a3acc87843b5868e0f741ccc5dd028a2a8c08d8eb3137509863f58412849f04ac52d813682cf08f409b410d8f5e20bc4168779025a044423983fd0176093c22f829b118e172c2e28ba9174a258c4c08aa9085a42ec7668a87076a059c130810d0731117e12780bb022211cc3bc812d133227fc5cc83f9085a2aa2111c11108e6088c095424f822211cc08881370442093c64743fd822220bc416877907fa04ac9b3813687fb17ac098812d118e170c2e28ba5018a2aa4095920927e20c3c0eb41f7822a01140fb811125be04da0fbc1c7022a20bc0018823105a0674022816b07da04c40968c290b86172c2e485c5018a04ac2348467015637cc0fb86bb15522434a1c8b98833b045422f833501760d041f682090686231408a8779026204b41fe819d0e12085c38d8719063e43242f581310156075c23184758da6431a231c045025a1304abb8136833b04ac02283ed0262118c18f819d08d317740a284851d664302231c5eb026204b406280c325ca482426c8dca830703e408d818288bf0cd405d83ed04120cc42f58779026204b41fe845908be0f7420f88cf063e0c8406280c304d256346de445f825606760558df30d762434210819c88b31c2410b831f119e4fc4221c78b024243c21fec8c50e1e1af422141839bea0312091c3352009001e0f081928007071c05e8425104604ac001823907362434210800713ae119c1fe861b0c2e048c03a81650306133c86b43fd8256275c210823907d60db430a81310cf602ac0cec19d1ad50fae1f1934d00e90db68518e752b9e0f820cec3d3026d048e851856926c20f84938850703623a8a003c39b121a108411c89a726ee001c01180aa817f1e343c580de809702ec08882211fdd008e33d8c90800f04ac0038461036a0d3c097839b04720a2c0118e610f1a1e2c0c68025885636241f04023822a1de40008c53099e147c30d8803223a3b62007ce6107421e34115878b065e063429b400781763d1409840038256071c05e8115105e20b44128131025a208c387800f13ae009400382e900f211bc05f80230032000c09781fb1f3a1d2c323814d0f72175c1459377121a0a140258123269618fa025c19d0255000e17480190e1e04ac23780bd13ae04543bc80ab00060fac4d3844d06921c1475c82d50125000e05589d7025602f408a812d0005008e098870f025611bc4eb80bd0ef204b41b680ab07fa000e22c80bb02de1de40018e651262250c4b78beb0096008a22cc34f089a145a1fec0ab017a03841f589a7089a0d243828a5125690fae088812b025a02ec1108ded000639945f5894286db01e40958131025a04bc0fd8f9d0e96169c323814d05161ee42739377121a0a1414c819d82220f042488495033a1c4478642998bae190409092f91eb902fe38789d7022a04b435d86c3134e24c44a180bb12de1b0c3bc80230d16)) (q (ReplayFast.packedGroup 6 0x2ac14584cf089a275c480845508a610841a38d6b02620d4c33981790172187446482e706f60304713826904f504f603e80d300be04ac09e86f506a619cc48695b901f602e431c88231092007c3c88239122604dc10f95df1b665a9442d804510422efc1f4413d80be3e3c055812b026207ec03e80d3024e210c48685970d760e6c37f82750e1e0fbc00ac3470cc23e0c4f18f030242139c00a80c7000e18fa03ec12b038e01f409e80fa80fb01f437a81310256017c75c84531f1e02ac0fd839b0d761c3c14c83ef829a1d2a14cc4ff00be0d1c03e86bb0dea0e6c75c845303da3e3c09b8131025602ac44882bf0532275c1f780211ffd0fbe233870f03f604540e3812d008a0004abb84910ffa109c45b429980be0d1c03e86bb0dea0e6c75c84531f1e04c409580ab03f61c3c33080d11cc20a14010879309c61d342d3829880fb04ac03e80fb0453146408a407da806017c03e80eb1f1e141c86b407d80fa07f607d81c7025604f604280999d9e04da03ec0ab026204ac27f807d084211346b589d680fb2244098812b015607ec08a805f068e04b4486884f193e21340cb80ed070a04dc12295df003e083403e80c5042e053409e89d72516342c4578098827b3fdc895874f15521ee4491871281330adc88a818507de0f945ee8f1680fb175c03e405f825613fc02f80fb01321bd40da813d01d619dc50f861d119a04dc10f84bf0646123c210890d13e21c1209ec22901321bd4088812b015619cc05c81fd089a114c22a820913ae05e4692813c83fb007c1a695b901da07ca04cc05f0452049c06940739f06278c1c2405f8452034c0958353108604c402f80eb0a2a1aec1cd8eb90dfe240c387813700e6275c0df878910f24cb416a809902c101ce1a482ad05b2393c0b2807326a5017e0da822906a604c44218891022204ac09684ff01560f5c0fd80c50a420e6c75c82bf092a0f34022818f041207f46a087811e1a5a7c2ea825b00bd063e421859701a6240c1a48161031e083a290c9a7121a4e2c4eb40218cc2008461a4229822a04ac11480fb0a335abc09b447383de074a114d403022204ac0f6813104521aec1cd8eb90e1e11cc06283d70b9a40b40558695041203ac0b282d888e708a475c845303da071c239910d097e1eac118803b0e0911ce088812b026208a41cd8eb908a61c3c35d80ab03f61d2c3238473186a3ffc0268021953a008228bcbff026d08a60958111026208a406283d7015603ac0e393910a2e213c4568901114200eca59867b12ea1c14464861d026e08c410e84bf0f5a1f243eb80448a2f04ac0888131045203141eb80ab0a2b03ac2839270845304ac27f8131022211b42eb8513015607ec2488421121a08a464f45138bae1992286c87b26a5141664f812689ff13fc1ec85050dfa14260758507899e1c32282c4ff09fa435c7c783d889ff04ac27e813707a602ac15e80eb1f1e19ec17090d71d72451a27ec3bb171e04aa1a8c26906a113e605280da89ef10dc3d244f590aa13ce0378eb90c2e06ec48644f1825a253c55089b509ba1eda188c311022113b6613813689c31b7c49889ce89bf241c48582e507c60f845f8964089b70cec1f144d1803e3ea4601806b07d11336646813089831dd40a5881a897b20043ff88710a5d12ee194881e896b06142598fa9031912ce196878f1031097643b825d012112c6465878f031a1072257c8690d19126e3c4888309350ac61588818895b206407a82b1865201ba150c01905620a82253c109020e081a252c00513ad127e21683e289370cec40c4499830a0f8224bc33b07060f8a249c32907c512365cc88f88917061403a44838cc23b0c88684eb1cd24be428a85710b2a170223dc09f11ad10960a688d6838f071c212440389b22e62200c929139106ce1b581b2875306341f042cd8b4616fc1d441c78006071c41182cd22ed0ece39886310ed50ea645d82dd06550d960b2841c859b0d9405e812b0006045409681c706d620b4417928d2806275c05d8467066a0b321b2c36500050dc61ac837500dd0d9637a81c686c7062c1c38419119a0f821afc36b134d0c466f680ba861f12cc84042cd8b8e266446387870ff2325c200429f826e06fc09541f9826237cc09541f382920e020d9c32107c505561268a2e821b04dc08881b504ae04320a9d4c301890436088812b07760e42085c4210872243406540d7877a0b32016c51f07c5009e4628a46800700b4462810d13ae000c08a8425038e20bc4168779026204b4095829f02a60ccc19b8339022206cc1b1836506be035c06a80270ec6123c2488931128e2aa416f80ab18aa259c4c791a1021630143e88df5100603142968529094205540f9804505f2324a0d9c12b0bd604c409681b30d7a1b4c16f860101860c7c14e8045199204da0d9c12b0c061e8c0b7831082a7208c08a882d105e071c2128003021a00b414f85eb118a275c412882b0176269c35d830f036649d4064815303ae17fa0a9d2750192208c4d386bb089a231419885eb07ba521c0a98111026e07e400f8ce70bd617fc30180c30f3e3a8402287eb0b6107e606485eb0bfe180c061879f0bc60a7424141b387621aec4eb80bb089a04ac2f58331026204b423c8029036611ec0fc83dd048a02ac0eb846300da07ec1cf840307660ea40c688cf096e191424880c506e2) (q (ReplayFast.packedGroup 6 0x1c00d8fcf01a20a2c9bb88d50fa2053c185878d01d21e24094414f800e026a094c30b186a39a43c5878d11960794b0d8e2327c103a61a58c3481c72cac06fd06d15ad01f6761807d0c2d034600d8007205501c621a8070804719ec011861726ee03a414c4025816e0e6c00380d126ee114426780230c36447454d802481a30e6c14c80c1830a106205bc39b0f86049c421890d00d24dda045ce610f1a39841d0878b08fa11fc09093bd0c8901c63a5912b09c100ee01d8b2a80d30ca403a8057896a062c43d40519cc21e343c5834f010a3db407180b70156327c0858f4508c20ebc135842a8037006c02b8e670dea01448bb80e9193d015e00d806900ae19dc48a86f5170a16fc3b982030402327c2048d71011a0b32034c01b00a3245437a86730251006e00d808b00a2046c37a865f0bae18545cf84ab01ca182c52b80191cce037c13283ab0762568423e800701a2057a028c08b1cce006c32f85d70c16001c37a8615019201c43078051099600640608fcf01a245cc09080691aea13ac3c68ce31b49034661a8d74818304ac05d80ab1ec2275a038c5d700e1022e04580f3000e03440af8007017603ec37a801b01a603040228cb1049a092a069c0fb022a42c409b40d1800e02fa060c00704d2092a05fc21f28c1022e00d800700e2057c003801b00e21bd43398615099647b402880c101d2037c0bc808b17aa56e45d887910556115c13d822e81171bd43398615099647b400d8051000e01c425f80c101be022c05f8a6b1d0223541e584f6817f02fc13495a128ce39346d284fb0f9103060038fcf10ba235a045caf3299e09c47c840718dea19cc30a84cb099e47b402893770116056c07480df010a034427a807104ea16cc1c183e30ed60c3c0a780430a35022e30a84cb099e030488e80d0810b02fc7304071921a01c415b401b8dea022c33b801b122a16fc3b98203193e241a00dc08b0dea001c04285d7176e0a2c76180e90996037c06981570036057a069c6f5176e3b0c26580df01d20a2c03785d70cee056c5d887910556207c40d8fcb07d20ddc73483e129ba51fa00dc08b0dea02145db8ec30996037c07480c90516175c33b8157009a006c069415780de0d5c9bb82a904ea105c1bb80e10a8e0f8a042c085000e055c05d8111066604ac11086f502fe03cc6a0824d0496057a0bfc007017604ac04586770dea286c0ad80c913ae108c0254085800e055c05d81110666031407d81b50256088404283911a62041c08a83db025a07b4b578c01118e0bcc10986231cf228720adc7c300463e149bc4157800e088409ec21f11a9022e37a867301162454094c5bf233e1dcc0db8e7c811719cc00386f5011604ac08881b5015602ec09480c51cce447409e80c12a3e275a09ec0071d86132c14585d704420344a8f817e825302ec1998d250155022e33980070dea022c73380c9223a034c06093a5294a09c41398a6b2286555a069c0071d86132c14585d70442055c0688cff02fe0da45cd963a81a34ddc1ab84f5236a2432060d11d018206ec2278a9b13810306adc8f5b00d22702045cfc9294a1f7c789407da23a0a8a010c2a30c35001e00390d70dfa1424010403b88ce2c62010c021000e435c145820a804300ec1a3800721ae1bf422a84530516133c33981790042135430e88c91f06500c424837b018209a402fc22504f500ee00390d700be13fc045803b000e113486b805f09fe0d4c1458b9b00f900ee00390d700be13fc01d808b85161092026c239032a185a01dc0070043435c37e845508a6133c33981790b72135411c919f003e24042bd83e70b36022c10282a4800f013401d802101d60e14aef867b1f1e034c02f84ff06da1bd41cd8eb90dfe1bf406888ff024e090c30c818f099632149ac81292c36031c00381930c8607540ad4129807a236a026c4ff00be0db4010804d068e03445ea8d92809b00841b68eb907d604f41a6804d02510fae010836d01a623fc2cb80830dea017c27f812702520f9446a87d507d62cb21b6c0212b7203b448688431046034c093867323da187448984bf0462087c3d64033977e363a010c05f09fe0084075867b007600cc382823106da3ae406882430c3212fc2658fb92c3630d49ac948e86db008401d870501d600cc33d805f09fe0db49128583017200f410e8d0b28b21f249ac88da80430084019842707363ae406883ef0cc21864265834d070a04f41218121184218fc06384e703c21012213c02100be0fbc30f842e87df0084019820a83e723340f9436d8066049c48542a380ea428c1f040338dea19cc05c86170c3a4e0426794031b31008601080330546184c1b6805f09fe0f946c943eb957e383c5b043e5953a3ffa1b6c05f09fe120c6ba42a3804203b414cc90b0a0a2432010c0ed00660a2c03786610bae017c27f86f51d8602e42658243069a0a64305860f00320994151822f0042364a14ccffd00be1bd42c58a6b294909d6154853d01260ffa019c0330417053402f84ff11ad00ce02f84ff147a500c019419584720fac1b686148323231434c418f86923c7c15682d9012603840c883e90a1904a637a839b07ca3ae437f80d3024e09d4105818f025212040ca81e884eb1e3c43d8f47265a14fc1538018827b0e14121820e80fb3aac58f405f89fe04ac02f807d027a435c06989030a12) (ReplayFast.packedGroup 6 0xa41ad8349089a01f438e809914d601143bb8cb1126a380c02a8215023e0ec41c5837f068a08c405780b30f52315c2fb8694823f32c4062871d0b8a380c10a87771b0224d465d835b025a1fcc477811f034e11c44f280ab036604441a28e1d0166486cadc41b3818a04b40898136823f11bc18d811f03460bfc22341a797862dfc0598989146d026607d812b0f1206cc41180988213001c02680fb0052218c0228157021202ec0b7821f017a03142e280bb232603ec431886902560734238925113ca04dc191823d1f76068c85f81a712c2098a0e6c0bb018a03ec4348867017a1714257819782ce0732084c029009a031442d80fb10c601140ab878910de3ab438e8007017a1714095812d07da1d0422681b32b72208c0cb821f03a204244f283b1016a02aa084c197089a1c742e2812d07da074423889e501563874073811124ea0424118839311861e9a0e8c86910ce12bc4a5896b0252131436291390526180a0e6c12d23263fa45d18c7b040d06ee44d82ff1671051e46a80e987aa2b42068c007016d01f6226836b06be01f4adc8809030a445203ec44d06920dac1af95b91096061407493eb1e4a0e0c00c4029800e00a403e81fc812f0c7c219407d817e087c3a0807d164a42ac5978b31086e2c446ae822f173633346008895112e15fc14d82970b5a0a04192407d8e8203440f2816306b6217c4128d5d045e41b46668c01112a20a44be404d800e087c46a95ad03a900a6014821f039a5184114812a805306ec3338007069211340148a6b009a208c0e38437134e0d7c927807d0eae025c99e94b0812f178c109404d800e06ec014892b14d63a04102861f07da01340958115008a1664625809709ba26cc0e887ff1052261c8d7404d9d0211341a48bb511aa08c4a4f4029889a0d241058ec9005249d41bf804d028e329c54590d5284a178a014c20b1d9211341a4802905c611e4630808507fe0912117c7791769084e730863d096e1e4a038c34900e1082e2268349134e0d7c927875700fa178c2194205966203ec0f2d06d15b906ee0fe800703760756598826f1bf106ee00381bb043e27bc8a8938315a104a64e281288377001c5a08b4f043e45420d9c349089a269c37b859c832b275c1b5849b01a649c4210845508a60ca498b82a1070e293c1248111259211ac765415b86d60c7c042819306ee0f8426d832d089e0ab40c58019031a0d5c20b83131ad9053e3c48349089a0654a0a814f0bc60ad472741578f120dac0ad8157070e0e0c437810b003211440c282b327d620841968356832b113443541939d5a0ddc18f808507c20ca40c2806e82af2214441817f02ad063e513801882ff0e1c00c4175906a226a0adc36b0f12055c43780e882af2214441801903160924194880726f1053ea0a87650bc6038415a9168825323e409441398b8e131481f41298b5a304c44e410b97620ac2074c36b01d20ca4196937700de00940c28f5a81d3300c0d940d386d62432068cb25016f41b4568408586ee0dac18f83e280fb243475686fb04e901c62ee846280a327cc055404da5c226fc3c1402586420ea2011c3371339007e26b85270951006e3bd8a1c800f007c003801b0046009401dc16b13ad008e0038023003e275c00d816a8047007c003801b22be001c00d801f01a2008c97b8fcf0bd600ec61d8e0f00a20cd423384231a4e537c91c836907f208440ba82eb05a2255c4bf8b9920c645ba01dcfcf21162c64577803b08460da446b88d5173612443ea8b6502722d840fb8abc80470344330839b0c2e001c00d801f22be001c7e788d501920e6c00f8661009a008c72d8051a0e22b32011c4110faa0f34578401f8046175c00d8e8d01e608e42e188c9000e009409580bb0262031400f87c3056a049c42180511ce23f2c088851f293a1a6c0b289da803f001c00d8023004a02ec0e3807d000e006c01180250b8602ec11c81ed1bda04440798285003e23241348071055e1fac1f387c918a64ddc685407181a602ea012c5d72055008e003801b01d20094145866126ee008c3e18127079a210c02284f3055a01c415b80ef195d01c633080bb0222094409b4023804a006c0748131000e02ec0e381ed004601c473093cb00fb13b40224071822a071c05d812b025a08840da81111cca0ccc9b78a2f1bda492c07c85d5186a0114000825b0a4a1ff2011c661000e0e6c011807c804b006c0748131000e02ec095812d018a085c01287c3016e049c2e6884323260144088834f046601143bb80710046042c055814d0c6a3d1478b846f09dd01c63e186bb1d72240c34a82ad06c9014642183d71bda02ac3ba814b0cf621bc2e889c0804b03a400d8217018a001c05d812b07da071c08a81ed004a17348c988c706720144237847100e214b4295820680e3305443887fc80a3001c05d8115018a00942e688c706720cc40958ded0222464c0e3812d07da17ac02880010ffe1ff429689291732262c4d68c051cb21eac1b0835d091d014600380bb018a00942e691930036085c098812b1cc21e2c3c68051029a008c042952b0d76386c06340519cc21e343c587af0b9a04540968f1718ae3eb407c86930d36333435d816501f6014406340258036085c0628131000e02ec095812d0bd623bc1cd8023015605341e483d703f604441a7802508c23d14732807081d3))))) (q (q (q (ReplayFast.packedGroup 6 0x10c5b2865511a6235c6f387d1051a104c5614043807a087c469402b8442235a00dc0430056275c015801b2806093c05d4079918e414c3d5402b803600aca01809a8057006c042802a80e33abc59e405f8bde231a028c33905be414c3d4402b8056014404d402b8056006c2ad801b00be4a34003805100fa017c94680d11f9e171c9248aeb2142400458a405f922a0dac03c928d2806001c02f8b25165e2b9c5888b27066a459a02fd28d00be500c7e7807120de17d2038caeb15921f8c8a8405fa80622440038b1315d2119c0d0402b803600ac0388111280602ec1998007017a021402287771816017a038c02b03da001c05e801b0086082404c80c5181601c204cc209217900ae00d802b280608846c9402b803600ac042c84310f21e2440d8915079e0b5c17b4079863e0ddc26f402b808600ac00d8071000e500c67f822100f201f65928b2f16222b9c2e3812280f3235405b85c7118e1de43cb82cf163901c648a940306d60c7c1bb808507c201e418780710c7901e675b890e80e319143358e228057006ca0182210056364a02fc91506d60f3a015c01b0056500c110891511aa1f443cd402b800e014401582210036010c9d28cff00be0b24924902d0ef22cfa02fc36b0b7e245444880071216241c64f81b70ee61a040c481a102ed014e0c5838707c10146a01801a809b4d64a654043a51a006a015cb25164e2bf41dc8ae680534da412983d52b55006e3a080070052006c30f8667043e0144096812b01f602f401580430712026402288630eee05bc05d810700be171c4eb88c71962093402a8aa300f20132021c02b00a201f2015c051000e02f407d812b025a00a400d821f0cce187c3a080530712026402288630eee00ac4eb8e791962134c12680550252171c80088c701762a8c026832300864be474d404d8686171c4318cb11cf235f408f402b813201143bb80bd01f6087c02685c700be02ec4638777066e04dc0158e0a80bf0d3c04c8667089a01c406981c11d7a1cbc545863d02360e7c2f183fb0701014e0288007017a03ec095801b0cce00a40da811100a6275c104805f008a1ddc46382ef1cf2171c07c84d306ee190a02fc20913ae04441c8824d1182055a029c0510222001c05e80fb025604b4014801b043e187c02685c700be02d402287771fd6097473c8cb11dde231c4ff8d7d00aa0ccc2bb80530e461a4c8ba8059094205a424687a480a71ddc4a5825912ee130c02940b580a200a400d804d01f6044400380bd0b8e04ac096814f026e2f1405d405f8256216c4318045029e04240aa80ba80a300a400d821f000e04f41d88051164a3f3c5c7809911a6196455a811b016a2a8c17888411762017a028c13d00a2006c3338029000e0f541df816d1f9e041c56885c701322b643bb821f0c3e1d0443180fd159a231c61b815a81fb0264333807101a63af423e82db0c860e9407e416d877604f20adce7919620d0c6be8055023f15dc08f872302e645d208fc3430682260c12c831b0942047c0b6819082530c7c1bb863c820f0c7c1bb80850c7e0cb489f812081330264094810682af47cc0848129910a0b6a084c4eb2201041e04c847723e502663c4809881fb199c03880d3154611f402192f9111a16cc28d40d380e2034c23e82da81a701c423f847d00322a2c2d984e70236169422d81ce813313ac6d291290bc60b6c219405183ca2cc2026c1931096056a00dc0290e82001c00d804d025a04ac07d80bd018a275c2e2805101320ec403e821f02be04dc19183d31b66226c17f80ab1046034c0228777126a40bc6c088c70b5a0d0c20040d3868e04dc3c488f1032a0fcc53180dd05ce12e42298e2506fd0266026812b003601440628007017a171407d89d708ce04b43a0821f026e0c8c6d9889b091e068c41188370842047c069890d0e4a15fc6124051809a03ec095801b00521d04003885b10c6219c43480450f1201441d8816f017601f4478813706460f4c05580b517624cb440c81952bbe12e41f980dd28bd01f61dd812a80a31e2409589d708ce031400380bd0b8a03ec096806d043e057c09b83470646125424781a3084201f402883dd016a0dfcaef932c80fb252c094897111f207fc44e864d246501b61048111118e3a743be806c80f30f4c055406d8ef6129a024d6190929011e5d8810b00da49c200dc0290e82001c026812d025603ec05e80c50b8a042403e80bb003629ac0228777196224d46c08cc507ea06cc0249193037203f419c8681124a260412f8323047a011a024c12b017603ec00380bd0fe61d040244051817a03142e2817d00a1012609680c5008a1ddc6c081b3126a33146588e770b8a464c04c81b908e20ce4492898104be0c8c0dd401b809a042403e80bb000e00a43a08157043e04ac05e80c50b8a464c0b780fd025e1ebc07d817500f2006c1c48137064608f485f828f04c6012449d898481fb031438e80bd02fa02ac62b813301aa2eac07e806305bd006e2e2812b025a06d40888d31242a2f146f68107003505d607d812b025a05d42388137064636cc0d1819682eb04b409580fb0366031405e85c502e906ce237831b0346225c0cbc837023d05d60cb8b7e823f0bfc0ba409996fe26244a787770b8a464c46384ef0046130c25487a50aae14ca03ec109000e013405e80c50b8a03ec095812d07da) (ReplayFast.packedGroup 6 0xef41ca85fd0bfe01bc15f80cc8047145c0884017826204b4062821702a636f475280af1fc2251426487fd09b2086437c400f800e007405e80090036003c061831f0539003e00e81ed0012006c00380bd0046170c2e280c5002e01540b589d701160cbc0e0800e80ab02ec05e85c5018a23142e1812b036a088402a924b00c607dc0554063826204ac09681fb03f206640d44055817a171406285c302561c240fb819d0179005e00e8007017a008c2e280c50b861ebc0f681150012006c0018891002e01544eb81b500c607dc08888c5026204ac09680ab078207ec0fc83911ad6125489585f30be2356c0a08f9113a609f43f340638b86001c05e85c5018a00240fb8709036a170c00380bd0b8a031409590f108b2388c1a682470582147c4824055863e0154042832f071e32ac68087eb09d61f32011c08f003a07b408a80090036001c00181310256008c18f809301760c4405e88c72326400403c81f72b4e0ce44eb84bf05be02ac22f83c900c5024e00e80090036001c001811503da023c011831f017a04c4095812d1122005c9f889d7118e3f8419882092412233c02a808503ee1e2c21683fd0156048417483ab076204dc6b58ff707e2254c43887fe80471ebc00380bd003600244488093017603140958131247637b409688c7232601e47f08339098627ec16f8023001a24bc5cc87a7137a27544c287e7097a054418e82951aae098c92982868127031400380bd0036002446389450662134c04987eb1b460c84467841f023a4ca2049c4d3003604c400380bd1bea02bc19887af025a00240888209067a11347d687eb10021ff4148885b256a024c9fc87cc811f007400d8217063e1c240f6808f01760c44045809a811f007400d82170012005c08c89d680b30514216401d8012224400d800700b2018404a8a05164a2cac597801d0b8e1954702877911ae0ec47e78133118e17f409c8be522ea1a4c3a4874b0f3e113429585af038a2c444e28c55011d02560b180070012016403080b71bce171c448877901a61af432a908f079604cc46385ff02721a4c03ec749015214ac2d780d912be272a036c5ff052645d2030c01b000e018408380610036001c036807d01c501b659e87d5028d0186030801b1656001c59286550f310186068806100da423c70283b11f9e1f441a381f10642233c20f83d8810b0c7c1a38055119e08ac216406da0da269456540618036037a02cc0590e1e034a02cc06d00c20c7c06987090036001c02c807da6b2381202ccb3f00b22cf2036c06101a61c24003806d164a19547e8831f00aa2bf45c588d680db018418f80d30e120024003807d1f9e423c7e7806c80fb0c7c02a84fd000e002418f8055211e2bfc1df806d9c1e235455b87d1081501860698715059101663ea8c4b09a607746bb4055a7e20d1c22188ce802f0c7c9f88017089a327c0c2878280274e4478780d68013021400980450012001c05e80fb003604c4096807d0fe629ac03680610d7a171c7018027016601646588e790c061a4c8568055042a15dc0cd84a114590186042801b00fa049c07c806080db01b40098a6b010a01140048007017a03ec00d8131025601f409387090e1e1c6438d80f9063e02ec04a89d7015a03041de849881834ddc03e801b024e3c82056c395092502563bb8467066a108c46385c90b9639dc65883f9215a0bcc11b406d810a004c0228007017a03ec00d8131025604b403e81270186031410b85c514d2189407c84d9017648ec73b8fe11286008c7014013812a021400980bb0f5e002400380bd01f6006c098812b025a01f43f980ad0d7a171c803869300da02ac28f816f043e04dc1918bc5047a296c088828913ae2a24126839c815b021400980618036018204dc24f13ad025600d808502621c3c009806180fa049c08f40138f5e00240428007017a03ec00d8131025604b403e87f3024e4a2407c86bb0b8e1c3c8ba869303f202ac036814f13ae04dc1da8ecf022208240308837002613f418c406d817a171c098870f0d2645d409680c3018a04cc09c82fb14623c5c3a585fd0b5243d46098fa7081e3eb4463846f200500260428007017a03ec00d8131025601f4093885b10c6219c43480450f1201b405d83f50246025423081b508ce11c423689d7069e12240608009200e055204ac01b00fa021402287890176001c05e80fb0262057c04d86bd0b8e401c34980ab0a3e04240ad80948137021405d807d0fe6006c0938157013602b20afc0450256031497284d322020934341813682ab178c0aa4009826202f435e80c3018a171468a8008818321bc08584510181056e2758da51511055e042801b026204ac03e812701360c7c4eb90d902ab436c055412382621c3c08fc09b02bd01b603e808501f6006c43180450f1221a4433885b000e02f40988127251203e435d85c70e1e1a4c0fc851f015620644108bb1109221940de8e1d2bbe29c44908109018a13f40364107964a2cac6e28b2c81fb5854ad3409b8a460ef41ca93771e410216069800701360214592409b81a6001c04d80b681f34a241de839521ae3c82069c01b01c501f60fe807d0036001c04cca6b11a6026405acb250caa2caa04cca6b11aa0f5456b8e0515a101f600d800728d2026403e8ffb0137087c702407da8d201f404ccb2b010b37ec598407da8d2)) (q (ReplayFast.packedGroup 6 0x2ba471d8aae80bf156c02ac00300aa04ac06580bb017a02ac21c83c901aa373c09b40598db60b7a02ac17d1fa100ee8388ad0804f00f497340238ce6147200ec145139a2a8a00dc31f085a136c1f0818b0031003e30085e9019e320a006c377012d00262e185c706ee10ca003c78f09a608b2001c00700360024001800d001e008c09580bd0176007406183cd008a04dc096823d0719007605e80bb026204b401d86bd0e1e0fb417d90cd0b8e17f426191931d1e0072007c00f0012000c421801b000e008c01381d701860f7408d8aa3049a0f3402282f1108204dc11284c110361f5c6a94027801a001c01180bd0b8e006c09886bd0e1e0d6c00187f30e9204cc2ff85fd1fc245d434981f90986029c2bf853101b2257c4e140238036001c01180b50f31008e00d800700460f540e4802307aa003400187f30012224400d800715a22b5c2e3870f0d7a1d243ac85590d2612742bf8531176616ba011c00f0012006c00388d703ae030c1308d92801f003400480031086006c00380590046003c09880bd02221c3c35e85c700be352a007c027001e01541df80b4801f009c00785c700c22cac57e875911a61e546a540618b8e0efc5828dc50e1e1af43a98b0680b3016409880bd022202ec38786bd0b8e37b402fc7750296449c34940598442009e03188d680470034001801b000e0d6c0118131017a06d408889d70e1e1af42e3844d06921a540fc8165015631fc7ad93eb190e121c0e181e300b217fc01380c907620e0202cc6470186190c2f184e30ec1009e2e381330bfe007405290288047006c003802309fa000c00d80070862053c70988d680472bec5888b13134a2c62006c0030012006c0038061025602f4011800d017605bc03e89d708460cd423381310fe6009c022877700be231c07e924b06ce172c5de4047863e4322013c07d0116275a006c0610012000c011807d13ae0e2409588431122006c0038347011e01143bb80270762011c036806b0a9e0e54194800d063e02b403a88cf085a4b24a859030801b011405e8131025a030c06281b90b8a4b9475283430682136400689cb0b5e357c3a781fb00f1011e1a38217063e233c39c878f1fa5009e03080090006008c04780450eee04ac03e89d70712006c0988843000e009c0368395121a10846b587630156011c02c8079808a02f4098812d018603140dc85c525ca18a41a18341010d01b603080090006008c047807d00360d1c00380bd0262210c86b92710d760ef40fc806f0156060c1ee884106fe3d041968e24804f023c022834700fa275c233813110861c2410b831f119e1ce43c781210c7e191467084d3026e0bc43eb80ab03f6140c65d885b11720c5c24a402380c2001c05e812b0012000c42187f3036a044401180bb04420ccc01389d70846088c14884c11a2242e49258ecd13fe5a42013c0090006210c04280030012210c02b93771eb60c84013806d190e0acc258949280db4ddc20d82ad00da2432013c84300ae4ddc03c8247055a0cb43b3402380c20024001802713ae008c14f404786520e544218047049221ec0ef90ca811f210c43c878911e220641d683a3008f49c403580ad1192011a045c84310f21e2440c816b065223c41d1927080fb210c02b807d010b0e5419480691ce20c8203eca27069e4ddc7ad8419083a0c8423f82ad003201bc19d83bd091501e605683e100db0ef4037406381860f34709405595fe195458240279086015c22689a7222a0ef41ca95f0804700240018843003621e43c4849b240612cc40d8329069a435c93883bd07a20edc08584ad05560b541538481070a006406e957301e207a200ec5c700d9005e1ec88d6802713f446b400f964a2e5457f40038036001c00e8003022a07b4007801303ae030c0048017026e098402287d70046309c05d4023a98e2a8a00bc01b0262001c05e86bd0b8e1c3c095812d001222440888d4b1bda275c05d89ff19ca113417e91750d260594296852b222a249414887bd10e61ffa009c01b003a04c400380bd001e04540f68009000604ac44880130d7a171c3878115025a01140008c29004e04cc0598fe10bfa21b426482fb0e92130c3dc8219052a081a009c007003604c405e80130d7a171c387812d00121ebc00b80bb1a2a02ac13080c5128a02748c989e6802f006c0988007017a1af42e3870f001222441ad8133118e3f842ff869303f201f2009c6bd0b8e1c3c095812d0222352c65e85ff12da45d417d8292801f007408a801b000e003c02280010026030c18f80230186075c3238b9f09a604dc3eb8c4a8027007400780450036000c00b801d000e045400780450026015405e88c502a6170c0318145085a4322031c01d022a006c003800303da003c0008045017a004c264835b0b961724098812b015607ec031920903f244ac09d85f10f5608441618ca080c7172c2e285c9000201140f687190e3604dcabb84f080ab23140864013803a003c022801b0006004c00bc4ed0175004e003801b003a02f40048003022a07b400780450002005c18f80130046231c3fe851f00aa02ac1ee81450876127a02ac01d022a002400d8007000607b40078001017a011400b87fd0a3e231c2648219052204c47f08023063e04ac096889103f611d402a83e30e120cbc3a7857f00c6275c14b87b880c7113415b40558d76) (q (ReplayFast.packedGroup 6 0x2e2031c0c300c601ac1ba8ea680c70c7c333860b0252018c43d84e709c635b409041098676169207dc005003a0af205dc35b000901461908018800b014400280fb025602ec5d780ca820f1f9405640db8d961b345548c9701b501467e7805081b725fc17a40c3863e0ddc7b2409b855a0dc200cc053092e0062002c00501360fd2050cdbf13ad026e7e78004812b1b0459d401188fe0042048c2af060e0c8203ec387142500b647987fd0d7600b203cc8d70097030c0eb831f03ed00261e1806e800b01f403c87d100a2012c05d80cb001204ac00289d701220424339878910f230b407a82690d590246065812b02220254084407d80a201f403cc0510176032c09580790121025647e8a2e80f301e402880cb017604ac02581372356208c03381c680f3014409580bb019604b4022877700f2031404a8111036a0ccc09a85cf1b02334a04ac051025a032c05d812b035e001404a8079018a01143bb89d7009600242f5809b0b9a04dc8d595771ec620f447b86cd013a250c4ac88c71b9e360419c80db06062dfa04fc78f07d1026e11c83550135025602880cb00961d0405d812d001217ac04a409b80a6015c24b818e80f3014402280cb017604ac448800513ae012c00485d700f204dc8d5809b038d01e609580cb025a04440da8079066609745178135241a096c11f809f17d6265c1939266813f197c1aa8744812b346c08a404b80a204ac05d80cb009602465d780fa8097012c0678051019606bc00480951122032c0d7812b026202ec09685eb008a1f5c8ca8dc31e3623d408389310f4226544ad836706de028419c8fe28097033c02880cb035e04ac09880bb025a012c0628091008a025604a88f481231ddc6c081070ec62dfc43b82f90121012e028813100a2032c09580bb0012027c0258109838e2eb2025c0cb035e04ac05d812d0bd646546e18f1b1a0e24c435d86c112b6006c02b8a27022206d40258f4509f1041e8ca8dc31e36249a07ec3cd038d000e00184068063000c01840f98006280207bc003266903c60018f3881cb000c0f540e38006292a06fc0032c6d0366001818681af000c5dc40d580064732069c00319e503460018142819f000c07b40cb8006032a066c003166903260018b7a8183000c22e40bf8006215a057c00310b102b60018ae0814f251c4c780a59a5646bc3ff409f800602ec25280ca813b20fc2c74069878e2114034409b8006197c1a7860b0c1e21ec00c8a2708fa0acc20b80ef1f060fdc0d8806307d2086a04bcaa90a4a25fc3ad405180a2364a02ac35504720152028c13d00120144042808b81163ee204ac823034a021e3c488790fd60c02028c051010a024c46a87e3010d024e41181a500cf1e2443c8066811f0cb4410408b8c3e0f347ff8661186a29347b686bb198d021e5d68ace80cf019c40d40858006095446a40238fd616fc01140378ffe1ff48d7852d006e3502033c5bf0fd6277a028d0711591003e0d587a72be60b2c25140098006002404381870012087c00780870442002407d80bd0176000c06588331a660142007c009043e003a028c003019620cc41d88f513ae1084042400f8006021c065800901f620cc05e80bb025a23cc00785f7215e04da007c839106623cc5c98a0700a2019c00740858006032c04281372b520452043c009017d021611983211dd60ad4019949c80571b445264009800600ac09580090262032c05d90f9017901c60e388f280db0f34526402b805601b4004802b013e3f52015c0090056235c03880030186075c5a28b3b0fd6102c1e6831f153e2cfa015c009221e235c32a909c8013002401583f480fb11a40224009810a00ac004807d008a1ddc05e80870bda231a043c0090056011405d8deb026d02160158009008a01f423480bb010a000c0228087017a17dc0658c1106c223ea043c003066e0ce405e85f9019620fc3d182df08820dba042c0bb008a1ddc0b387a880fb00240158045017a02ec03e8221010a380c2e185c50b8e0314333837720ca02ac1e4812a810b0114234808480b31eac02c85fe810b000c1ae8339066e1ddc05e80cb0f52021416f883f196d02160018b93019501f60158009008a02f4234804500fa000c05d80cb010a000c0658777271e02ec5c9812d1c06172c2e489431fbe24a2042c83f087e08fc8d1407d800601143bb80cb01762314028cfdf118e46545c9805080db027c5744057830a3a9c02b406b863e0ddc33385bf00ab1dac0d683e0805700249ac802b013e2352015c009260a5182004c00900be00ac05d806d00aa000c08880cb026e48d41374055800600ac05e80cb00aa01ac0d7924080db015401580c5017601b409b80798006044406592350255015601581c70176000c0658bad025500ae02a802b15d101b643c878900d639547d1406b90f21e243f58fa3185a139413480e506422f5202ac00900aa01ac02f864b057501ae23d805480c70ddc18f863e80ab002402a864b15d6017e65387eb03ee340418a40559a9a2b22004c0550012191c3f584eb0b7e4eca004c003001202f402a805f01950186183818c80bf1fac27586670b7e04a479885c70d8e394a004c061001200ae8378ad0801301541e68008804b0f8c19680248013018402f805500120694015864709d634cc094400980062c3c8db83330012231a030c05f0442) (ReplayFast.packedGroup 6 0x4f200ac0150026010c02680470132099c3f2813f16624e845a04099802a1114026cb1701d5010e01380150026050c0428043027603ac1348244807b022c11c88ce802b005401e80131706234a00ac0150026026200ac0fb0099001600a800480e701cc0024153876a00120a8c5130009053e6658004817302e4002414b953a00120a3d3f1000905161078004817702ec1a241439f1e00120a0c3730009020e041800482770af400241398c72001209ace570009049e0ed8004824b4454002411da552001208dc2d90009045ea59800481f3353c00240f7ab3e0012078c921000903b6886800481d72a8c00240e9a54a0012073d1cf00090376953800481af02ec4a440d381762542066c7390009030e71f8004818303b400240b581d6001204ac0bb048102361c0800481170d2400240858892001203fc379000901e6121800480cf0f74002401986e20062009c013009702b4042403b800a0d5411c959e8027012c009807900ce013401d809311e500ee5c786c70075019e03c804d000a03ac03c804b004e0d243f5807f263a4aa403381a5026901fe00280eb0d020d242848583254a2484aef8b8880f3012c0138039005200449ac807911a5004600283dd06922a8c828811b0022047203cc0cd1b2501b606988d48053001415e8f8f05c2112c09d4013805201b40094019800a0d2400c406d8052009c01c92e68053012c0368b8f004e01d4026805f11aa00a4325936c80531f8c568401980ae00a400c406d804e01d402580c3019a364c01cc0390009012e0258079171e01fc04a804d11ae01b401e407f80f22e3c026810d1f7101e6002802700f201fc01cc7eb083e00e203fc09526b2234c00283dd004e00f46618a4c80f300141ee8027069203ac15e893d14c600f410e82d325cd012e013807500962e3c03c804c8097001401383dd00961f449ac807f007300e423f90ca8097012c4694047808e2b4a025c00507ba009c03a8349007a012c82882f1011a527203ac00501d608e433d94b30c320f0c1e384cb00de2484121818d05b10066190807500320ca415c4029800a015c15a8f5b0f224a9442284ba804f00140458b8f07b202d406083b5011602d410f80270051034e0748b24818302b407883d514e9009e002808b07b22e3c07583470762298c002808b171e0f647c782bd05c203040db80f701d60d1c05680b501a20ec433d8e330c3a142c287877303e2009a05ac0b5171e022a05ac08b016a034c1ec80ad000a107c1a383b10fd616fc34082af007207c42888201022e079c0ae876b01ba1aec272909b01f223ca069c00501a600f404583b1016a02b49b483d9068e035c0758a6304d20b4a06bcd4d008d034e0028347016a022c1d8839907b102d60458b8f01160ec405a83d9003a022497380cda6d2192c074826e811300141a380eb1f1e0af433b8a6301ae0b8407b821d274e01bc11c82030b7e0e9c3b580891d6500760028347003a05142ee811b0cd6517c1bf82db090a0764b1a863f0c86039c06b850101a60eca05ac08b004e02b606683d50159011e5678ad727422b42013c027000a022c1ec80fb028a1774759804725ce02541368c6b0169048e1c1817e816f08e405b4121800a19cc3f585bf1e5e0d341f2805f024a083a086c5d703ed038e00282391ffe07dc093408b8116021206ace63000902fe36686cb1552043406d40958d8e025205bc8f10009022e045813c811b0cbc023408b800a364c05f8121011602fc6c9808d00be208c46b826f1b7e048a046c0051b2602fc0908d930116019c05f80e30b7e1fac02f8681016e069446b8db101a902260468089081102de05b8b9081ab364c137827f01aa1dac1008d0111720c5c7e181238eba2c4a06ac3871a0222e418b8fc303e902fe00280e3011616fc6c987eb0ce63cbc1a68123027203540a092f90292008c26793d5017d0506002813b05c60b94382413b800a4c74284806e827300146c9808b01c6048c0d285bf0fd619cc797834d026a4be40a4802306e6233c3068ef503e504d600285bf0fd619cc797834d026a22e468081391b62001408582431dea1c1209cc005040219cc98e85090ed601bc0f08ef5102104d600280eb0b7e1fac3398f2f069a59e498e832b19e2042a02ac0050b7e1fac3398f2f069a08e41aa86390216567c30a81790486052402a84cf02c24a8c1c382dd17b5048e0918067000a21e43c485bf0fd619cc79788451d4e18e461682af07d24e5a091c0050ce608e431c8ea700cd038e002808b1b2600d40918120816f038c36380b6808300143f58c2d04d21e2401c909b09ca01041a38321070e0f7c03383e1018e06f47534123800a364c1a3808b0b7e1fac20f868107ba00e40f880890402432c08b8eb302ba1dac06e86bb09ca0df201ac005068e16fc3f5867302464be40118035058e04cc98e86090c2659e495488cf0f8222e2099c0050ce60d1c2df87eb02161e341348307232e089c3b5819f1d9504a600285bf0fd619cc79783470f1230b401c8269021603cc041817b263a3a9cb3c8276824700141a387eb0245049e0a4837281173ee40458d93079a3ca2091c0eb07ba07c4531412183b6235a045c08b1b25047e9e58ffe823b2a2c655411988ca202a086c3431731037e002959f021616fc33981790f22411c8cf92b9114e037a085c0050ce6)))) (q (q (ReplayFast.packedGroup 6 0x21c0e3400580ea010a001c013042e04c4055814d1be100060098017004601143bb812b0006031400285cd0e3a000405e86c7004e1fcc09b87d71ec655dc9c780071a6631c48ba8693013a016c5bf89c3039614c426c862e8003004c00b80230006031400285cd003a0fb409580450eee17ac0048115038e00040138c290d9a1b2c017804f0ffe1ff402d897b131e086429689af014a131c3eb80950f5500260118013018a1c742e683ed02561ddc3f981370fae55dc004800f17fe0444463902f126a1ec46c080bb034e00a40b8810508e211cc055400f80260024062871d0b9a04ac42d8011001e1aec98e8085055a386c0924011811602d4008931d0de6021408e80f5055a03e40a1802c802303dc079848909a200a407040098026005c09581372aee031404581310d8200240a680111b9a039a008c01300460ec40338111036a044a007c017005e216c43a88770022003c4794011802e008c36686cb001e249c00980170156031438e85cd16fe11c40f7810113e623d40e98647084205947ad80b8801f208c2e8810a8013005c2e68ea50d821c7477d8017004620fc3ce40058026005c00e83ed025601143bb8005017a002408a81c7000204dc3eb8f63271e009c00b80230db6029a005c01700461b6436d89268013004c00c8030800b005c0098023003a000c06283ed025601143bb85eb00ea02ac09b801b0fae3d8cabb83d3022a071c0008009000a1eec0078026800b02944c78c1900f5000e0098017004600741f6812b008a1ddc00180ab002204dc3eb8f632aee0f4c00280bd0b8e1b1c9c78007001611b412b801f124e2dfc07f83968017008c00b87770fae171c3638007271e55dc7b1801f124e2aa44a18b7f12d226e439188c722ea02c405980d70016374c298400790ea15dc3d84005802e004c02281371ec61f5c008800700060074045865f0bae04e4002811117fe216c0008fa9002a0514041878f01e9001600983ed008a1ddc0028115038e0004013801700461b3436580a6800b175c002401fabee005a00ac65f0bae4c7409c86151d4e01bc2b48e7101710046009801f000f004c00b8023000602ac0958045112204c409b8f632aee001c360870f00220444b4f88f7118a10f445b86928023004c00b812b0262001c36080270062175c00e8003011603bc7c180cd01060052003c017002604ac09b80451ec61f5c098801d07da001c004c013002e00040e38115008a1ddc526801700461b5c36a80a6800f002401840038026005c00e812b008a000c09b87d71ec655dc02380bd00960044088825717fe216c0008875002e008c3bb938f000e1c8c5bf8c71124d001e00b86c711e6208c20685d10f6a2324003404b8026000c00fc01d008a1ddc00f4047802604dc0458045007602d42eb815101f64e9c3798111010a04740788bff2bbe216c00089e90b3a00b640e80e1013d007e009801706ee0c7c00c8115038e00040164003802e004c00e808b025604c400f86c1004e00c405a815101da15d40748003021e03c200fc017002604c400e812b003e00ae05e80310055007e0098137008a03ec004811100022ffa00ec013002e008c09580450eee275c09b87d71ec655dc00e80ab003e03140238dbf18d620f43668309124e36045bf40478026007c00e92f9026e010c09589d70066015c05e823906aa125c2df8673257204e4753919f1162037a00fc013026e04ac4eb81bf0026005c00e8045025604dc02189d7006610a400f80bd2482004c025401f802604ac05587f313ae197c2eb804701ca008c00b83d31ec6119c21487770d761b343658615128612fc3168119046a02045f5801f017d00760098017026e010c4eb812b00c6019c00e8089017a1dc402bc0130256275c0728013002e008c02287d70eee4e3c06295771ec61b6c49380570e4e1c945bf40578046005c00980450fae1ddc9c78f630db62aa44dc80c50b8a00cc3f980570bee06e43168d81068605642998e4a80c7004c14f401d80ce007202bc0170026008c06280450eee36fc635883f107a1b6c0dc8aa9128a0d0c1a084028097010c09589d700c600ca023c35500d5010e00980170256275c0198131006204dc0218d7b0155010e00b801313ae04c4186823918d61aec08b40338026005c0e38dbe804f004c03880168047004c09640178196004e02580430026005c023821f00264be402187d1004e022c019814902823ffc02b86730b7e008c79784cf01d2037404680c10c1a020c03c81788067004c01981a5008e087c97c8043023e015c33982c71b6204ca02bc01307b23ee2019c043002600cc00bc127002d00ce023821f00860f3400992f9004e00cc03483c500da3ee2026c0e90116030c20b81852be1006600c80850116015c16280188067009c045804d0f12004c0a782b504d20d44019830500fe0ada010c23901aa051c0a5878b031a0082036c78910f203d498e867302160b1c26840698036009a026c7890bae051c0a740478026558a021c01307b2364a00dc08b047201a402b80e9024a577c0394005a27e001200ac0c703020012004c5d7011601a402b80e927d6049400d82ad0011004e00980150192041c00a80ad11a9005600a8013043d0056a65801500864544036404380864da446a4015802a00a40134043808600540088026802b0054021cb8f0026) (ReplayFast.packedGroup 5 0xacc028400b802e004c001800b001b001400387890079002e05e88330999001e00180170026001a004c00321da005a003c12b23ca275a002c00100260362001c2050003004c00b80030002001400380bd012634ca003c0130046002406280070156002c0888103078204ac0018001024e02f42e289f3000a003492189d7003204540f688c7067e0cf40078c5517321ff4250862a801b005c00280930001002e009801702560004002800b0066275c2df87eb001a12fc17684e9038213940e388f5149a108435d80c306c60182006c013000604ac0008007024e002406280bd0b8a04dc005803303da071c08a8389001a003e00b8023005e31c401f8aa8801b004c05e88c70f561804054823501a5002e002804100010026000800d0009001e00b80130006001c09780050e8204ac00087eb0b7e1a0409b8093001213f4007811503da004400a80270d76002c464807d0121002e009801709fa044409b85bf00021fac00180bd018a17143a0812b0d761b6436d800b0bf6014c25f84c305da13a4272801b13fe33940178058803708c40ac9425014500560098017017a00542fb88f2802b004c00b81ed149a002e0098017036a044409580bd0db61e943d5827904760a0c005897300920e5a008c013002e10544eb400f8026005c0958019014100260098017000200e40504007800a017c0004005802e004c0988003005604aa001c023002e004c00280ab00021ebc0958007001204441e081b5001e083400180c50e3a173408187eb1a4a0e5c317833f049a134c7d687cd10b621e45fe8114801f004c01180090222001c0958005015600043d78003018a1c742e6810318ae191c05c8d250c5e1aec19f833d13cd000e004800f00050026009801700060014000867302524be416381150d3a04ca003c003000e000400880548007004c00b8005015600040988003022204ac1eb80c501fa3bec07140038026005c0988007000a0004095800900221b040014011847202dc01e81470042052c3c583c70786063408d806e8013047c00040078026001405589d7000e04ac0048111001e3564062400f82420002004c007006a0002003c013002e275c00280ab026204dc6bd812a800b004c00b8023025604dc002803b000e0fb4014811109fa00240629367005e013c4c7800f022a071c0f68a4d205a1b34365833f12862aa404b803700ee3152007c007000a00ec0008879002100260868000800f004c00b8023000a00ec09589d70852001c1048009018a40b46358dbf0ef21dec3be883f01b5002600b923f02a1001e002800100ce054c0444005802e004c0008131019e001436088f31046)) (q (ReplayFast.packedGroup 2 0xad40a4813506e20092000c005110a000200ac0110116268c04d801480030014000808b0f12019415993eb011e20840c6832900ba02ba00ac00101a2048c3b684868023004c002847d0382048c27488830b660422007c0010026000c00b81370646087c007885b1da9003e002804d06b2022c3c488530912) (q (ReplayFast.packedGroup 1 0x60b180230006005c0098001001204dc2c2812a8003004c0018007011604dc006812b0016003c230801109fa415421080010246268c00a95df055a) (ReplayFast.packedGroup 0 0x26000400185190255))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472232 : (runProg 6 (evenMask 217) (s2472232,get4 s2472232 0) p2472232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h50 h58 h59 h61 h63 h64 h84 h96 h100 h114 h122 h123 h125 h127 h191
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2472232 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2725 u61 61) u181 181),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z3911,Z772,Z772⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2839,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z962,Z3987,Z962,Z962⟩,(R (R Z1582 u96 96) u127 127),(R u100 Z2267 100)⟩,⟨⟨Z481,Z3199,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4067,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1832 100),Z2377⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,(R Z1318 u122 122),(R u7 Z1965 7),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2752 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z826 65),Z3931,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2179⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2887,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4007,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨Z1178,Z4087,Z1178,Z1178⟩,Z1853,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z644 6),Z3557,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R u71 Z2003 71),(R u50 Z2554 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2777,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3949,Z866,Z866⟩,Z1500,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z409 65),(R u57 Z2926 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z4027,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1698,Z2332⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1234 57),Z4119,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2435⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,Z1383,Z2061,Z2632⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2810,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z921,Z3969,Z921,Z921⟩,Z1534,(R u100 Z2251 100)⟩,⟨⟨Z453,Z3097,Z453,Z453⟩,⟨(R u70 Z1100 70),(R Z4046 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1773 100),Z2356⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨Z1274,Z4141,Z1274,Z1274⟩,(R u6 Z1924 6),Z2472⟩,⟨⟨(R u71 Z727 71),Z3895,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u121 Z2104 121),(R u50 Z2660 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z790 u96 96),Z3917,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1459,Z2148⟩,⟨⟨(R u71 Z311 71),(R Z2854 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z973 u148 148),Z3993,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1589,Z2276⟩,⟨⟨Z493,(R (R Z3206 u122 122) u125 125),Z493,Z493⟩,⟨(R u71 Z1148 71),Z4072,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1837 100),Z2382⟩,⟨⟨Z619,Z3519,Z619,Z619⟩,Z1322,(R u7 Z1976 7),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z834 65),Z3935,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1485,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),Z2892,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4011,Z1035,Z1035⟩,(R Z1661 u161 161),Z2313⟩,⟨⟨Z524,Z3321,Z524,Z524⟩,⟨Z1193,(R Z4093 u96 96),Z1193,Z1193⟩,Z1864,Z2409⟩,⟨⟨(R u6 Z651 6),Z3603,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1371 u123 123),Z2019,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2787,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z896 u114 114),(R Z3953 u96 96),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1512,Z2224⟩,⟨⟨Z421,(R u121 Z2942 121),Z421,Z421⟩,⟨(R u6 Z1073 6),(R Z4032 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1720 100),Z2336⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,⟨(R u121 Z1249 121),Z4124,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1902 u69 69),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3691,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,(R u57 Z2072 57),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u63 Z2815 63),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3973,Z939,Z939⟩,Z1539,Z2255⟩,⟨⟨Z460,(R (R Z3101 u122 122) u123 123),Z460,Z460⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,(R u100 Z1778 100),Z2360⟩,⟨⟨Z584,Z3441,Z584,Z584⟩,⟨(R (R Z1292 u58 58) u154 154),Z4145,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u70 Z1938 70),Z2482⟩,⟨⟨Z735,Z3899,Z735,Z735⟩,(R (R Z1426 u84 84) u96 96),Z2112,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),Z3921,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2156⟩,⟨⟨Z315,Z2859,Z315,Z315⟩,⟨Z1004,Z3997,Z1004,Z1004⟩,(R (R Z1610 u64 64) u160 160),Z2294⟩,⟨⟨Z501,Z3301,Z501,Z501⟩,⟨(R u71 Z1155 71),(R Z4077 u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1842 100),Z2386⟩,⟨⟨(R Z628 u69 69),Z3525,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1988 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2761,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z845,Z3941,Z845,Z845⟩,Z1490,Z2198⟩,⟨⟨(R u1 Z383 1),Z2903,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4017,Z1043,Z1043⟩,(R u65 Z1676 65),(R Z2323 u125 125)⟩,⟨⟨Z528,Z3327,Z528,Z528⟩,⟨Z1216,(R Z4098 u96 96),Z1216,Z1216⟩,(R Z1875 u5 5),Z2415⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u100 Z2038 100),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2800 u114 114),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3959,Z902,Z902⟩,Z1517,Z2230⟩,⟨⟨Z433,Z3052,Z433,Z433⟩,⟨(R Z1079 u150 150),(R Z4037 u84 84),(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R Z1744 u114 114),Z2341⟩,⟨⟨Z565,Z3386,Z565,Z565⟩,⟨(R u121 Z1257 121),Z4129,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u6 Z1909 6),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u57 Z2080 57),Z2647⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 Z2820 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z948 u84 84),Z3979,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u63 Z1544 63),Z2259⟩,⟨⟨Z469,Z3178,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2365⟩,⟨⟨Z593,Z3469,Z593,Z593⟩,⟨Z1296,Z4156,Z1296,Z1296⟩,(R u70 Z1946 70),Z2486⟩,⟨⟨Z746,Z3903,Z746,Z746⟩,Z1433,Z2122,(R (R Z2695 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2747 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z809 1),Z3927,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1477 u125 125),(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1017,Z4003,Z1017,Z1017⟩,Z1640,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z507,(R (R Z3312 u96 96) u127 127),Z507,Z507⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,(R u100 Z1849 100),(R u63 Z2390 63)⟩,⟨⟨(R u6 Z635 6),Z3548,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1997 71),(R u50 Z2547 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2767,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,(R Z3945 u84 84),Z856,Z856⟩,Z1494,Z2209⟩,⟨⟨(R u65 Z402 65),Z2908,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4022,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1684 65),(R Z2328 u125 125)⟩,⟨⟨Z540,Z3353,Z540,Z540⟩,⟨(R u57 Z1226 57),Z4114,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,(R u100 Z2048 100),Z2623⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2805 u114 114),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z911,Z3963,Z911,Z911⟩,(R Z1529 u96 96),Z2239⟩,⟨⟨Z442,(R (R (R Z3076 u58 58) u59 59) u188 188),Z442,Z442⟩,⟨(R u70 Z1093 70),(R Z4042 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2346⟩,⟨⟨Z574,Z3415,Z574,Z574⟩,⟨Z1263,Z4135,Z1263,Z1263⟩,(R u6 Z1918 6),Z2466⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R u121 Z2096 121),Z2652⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2833,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z955,Z3983,Z955,Z955⟩,(R u63 Z1552 63),(R u100 Z2263 100)⟩,⟨⟨Z474,(R (R (R Z3182 u61 61) u64 64) u190 190),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1827 100),Z2369⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4162,Z1306,Z1306⟩,(R u70 Z1951 70),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z755,Z3907,Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),Z2132,Z2707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2726 u61 61) u181 181),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z3912,Z778,Z778⟩,Z1455,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z964,Z3988,Z964,Z964⟩,(R (R Z1583 u96 96) u127 127),Z2268⟩,⟨⟨Z484,Z3200,Z484,Z484⟩,⟨(R u71 Z1142 71),Z4068,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1833 100),Z2379⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,(R Z1319 u122 122),(R u7 Z1967 7),(R u57 Z2503 57)⟩⟩,⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨(R u65 Z828 65),Z3932,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1482,Z2185⟩,⟨⟨Z368,Z2888,Z368,Z368⟩,⟨Z1031,Z4008,Z1031,Z1031⟩,(R u1 Z1655 1),Z2307⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,Z1854,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z647 6),Z3559,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1360,(R u71 Z2004 71),(R u50 Z2560 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2781,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z876,Z3950,Z876,Z876⟩,Z1502,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z411 65),(R u57 Z2927 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4028,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1701 50),Z2333⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,⟨(R u57 Z1235 57),Z4120,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1895,Z2444⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,Z1384,Z2064,Z2636⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u63 Z2811 63),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z924,Z3970,Z924,Z924⟩,Z1535,Z2252⟩,⟨⟨Z454,Z3098,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1774 100),Z2357⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨Z1275,Z4142,Z1275,Z1275⟩,(R u6 Z1925 6),Z2473⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R u121 Z2106 121),(R u50 Z2662 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z791 u96 96),Z3918,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1460,Z2150⟩,⟨⟨(R u71 Z312 71),(R Z2856 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z975 u148 148),Z3994,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1599,Z2281⟩,⟨⟨Z495,(R (R Z3207 u122 122) u125 125),Z495,Z495⟩,⟨(R u71 Z1150 71),Z4073,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1838 100),Z2383⟩,⟨⟨Z622,Z3521,Z622,Z622⟩,Z1324,(R u7 Z1977 7),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u50 Z2758 50),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z835 65),Z3936,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),Z2893,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z4012,Z1037,Z1037⟩,(R u65 Z1670 65),Z2315⟩,⟨⟨Z525,Z3322,Z525,Z525⟩,⟨(R (R Z1210 u84 84) u96 96),(R Z4094 u96 96),(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,Z1866,Z2410⟩,⟨⟨(R u6 Z653 6),Z3613,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1372 u123 123),Z2025,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2788,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z897 u84 84) u114 114),(R Z3954 u96 96),(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,Z1513,Z2226⟩,⟨⟨Z424,(R u121 Z2943 121),Z424,Z424⟩,⟨(R u6 Z1074 6),(R Z4033 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1721 100),Z2337⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R u121 Z1251 121),Z4126,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1903 u69 69),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u57 Z2074 57),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2817 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3974,Z942,Z942⟩,Z1540,Z2256⟩,⟨⟨Z463,(R (R Z3102 u122 122) u123 123),Z463,Z463⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1780 100),Z2361⟩,⟨⟨Z586,Z3443,Z586,Z586⟩,⟨(R (R Z1293 u58 58) u154 154),Z4153,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u70 Z1940 70),Z2483⟩,⟨⟨Z739,Z3900,Z739,Z739⟩,(R (R Z1427 u84 84) u96 96),Z2117,(R u100 Z2679 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2161⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2863,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1006,Z3998,Z1006,Z1006⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z503,Z3302,Z503,Z503⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1846 100),Z2387⟩,⟨⟨(R Z630 u69 69),Z3545,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1991 71),(R Z2537 u114 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u50 Z2764 50),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z847,Z3942,Z847,Z847⟩,Z1491,Z2200⟩,⟨⟨(R u1 Z385 1),Z2904,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,(R u65 Z1679 65),(R Z2325 u125 125)⟩,⟨⟨Z530,Z3328,Z530,Z530⟩,⟨(R u57 Z1220 57),(R Z4099 u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),Z2419⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1376,(R u100 Z2042 100),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2801 u114 114),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z903,Z3960,Z903,Z903⟩,Z1525,Z2233⟩,⟨⟨Z434,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z434,Z434⟩,⟨(R u70 Z1086 70),(R Z4038 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2342⟩,⟨⟨Z567,Z3388,Z567,Z567⟩,⟨(R u121 Z1258 121),Z4130,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1912 6),Z2462⟩,⟨⟨(R Z709 u143 143),Z3794,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1392,(R u57 Z2081 57),(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2821 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z949 u84 84),Z3980,(R Z949 u84 84),(R Z949 u84 84)⟩,(R u63 Z1547 63),(R u100 Z2260 100)⟩,⟨⟨Z471,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z471,Z471⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2366⟩,⟨⟨Z596,Z3470,Z596,Z596⟩,⟨Z1298,Z4158,Z1298,Z1298⟩,(R u70 Z1947 70),Z2487⟩,⟨⟨Z749,Z3904,Z749,Z749⟩,Z1434,Z2124,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2748 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z4004,Z1019,Z1019⟩,(R u1 Z1644 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z510,(R (R Z3313 u96 96) u127 127),Z510,Z510⟩,⟨Z1172,Z4084,Z1172,Z1172⟩,(R u100 Z1850 100),(R u63 Z2392 63)⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1350,(R u71 Z1999 71),(R u50 Z2548 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2768,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u50 Z858 50),(R Z3946 u84 84),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1496,Z2214⟩,⟨⟨(R u65 Z403 65),Z2909,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1685 65),Z2329⟩,⟨⟨(R Z550 u140 140),Z3357,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1229 57),Z4115,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u100 Z2049 100),Z2624⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z913,Z3964,Z913,Z913⟩,(R Z1530 u96 96),Z2242⟩,⟨⟨Z443,(R (R (R Z3078 u58 58) u64 64) u188 188),Z443,Z443⟩,⟨(R u70 Z1095 70),(R Z4043 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2348⟩,⟨⟨Z575,Z3417,Z575,Z575⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,(R u6 Z1920 6),Z2467⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,(R u121 Z2098 121),Z2654⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2835,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z956,Z3984,Z956,Z956⟩,(R u63 Z1553 63),(R u100 Z2264 100)⟩,⟨⟨Z477,(R (R (R Z3183 u58 58) u61 61) u190 190),Z477,Z477⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1828 100),Z2371⟩,⟨⟨Z607,Z3495,Z607,Z607⟩,⟨Z1307,Z4163,Z1307,Z1307⟩,Z1952,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z758,Z3908,Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),Z2135,Z2710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2727,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z786 u96 96),(R Z3913 u96 96),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1456,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z970,(R Z3989 u96 96),Z970,Z970⟩,(R (R Z1584 u96 96) u127 127),(R u100 Z2269 100)⟩,⟨⟨Z487,Z3204,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4069,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1835 100),Z2380⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,(R Z1320 u122 122),(R u7 Z1968 7),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u50 Z2754 50),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3933,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),Z2889,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4009,Z1032,Z1032⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨Z1184,(R Z4091 u96 96),Z1184,Z1184⟩,Z1860,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z648 6),Z3583,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1365,Z2005,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z894 u84 84) u114 114),Z3951,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,Z1505,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z412 65),(R u57 Z2928 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4029,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1710 50),Z2334⟩,⟨⟨Z555,Z3376,Z555,Z555⟩,⟨Z1237,Z4121,Z1237,Z1237⟩,(R Z1900 u69 69),Z2446⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R u57 Z2067 57),Z2639⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2813,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z935,Z3971,Z935,Z935⟩,Z1537,Z2253⟩,⟨⟨Z457,(R (R Z3099 u122 122) u123 123),Z457,Z457⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1775 100),Z2358⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨Z1277,Z4143,Z1277,Z1277⟩,(R Z1926 u166 166),Z2477⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1422 u84 84) u96 96),(R u121 Z2107 121),Z2665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z3919,Z792,Z792⟩,Z1462,Z2152⟩,⟨⟨(R u71 Z313 71),(R Z2857 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z976 u148 148),Z3995,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1601,Z2283⟩,⟨⟨Z496,(R (R Z3209 u122 122) u125 125),Z496,Z496⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1839 100),Z2384⟩,⟨⟨Z625,Z3522,Z625,Z625⟩,Z1325,(R u7 Z1978 7),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u50 Z2759 50),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z837 65),Z3939,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z2896,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,(R Z4015 u84 84),Z1039,Z1039⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨Z526,Z3323,Z526,Z526⟩,⟨(R (R Z1214 u84 84) u96 96),(R Z4096 u96 96),(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1869,Z2412⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),(R Z2033 u36 36),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2793,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1514,Z2227⟩,⟨⟨Z425,(R u121 Z2944 121),Z425,Z425⟩,⟨(R u6 Z1076 6),(R Z4034 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2339⟩,⟨⟨Z563,Z3384,Z563,Z563⟩,⟨(R u121 Z1252 121),Z4127,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1904 u69 69),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3727,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u57 Z2076 57),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2818,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z945 u84 84),Z3975,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u63 Z1541 63),(R u100 Z2257 100)⟩,⟨⟨Z466,(R Z3104 u122 122),Z466,Z466⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,Z2362⟩,⟨⟨Z590,Z3445,Z590,Z590⟩,⟨(R (R Z1294 u58 58) u154 154),Z4154,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u70 Z1941 70),Z2484⟩,⟨⟨Z742,Z3901,Z742,Z742⟩,Z1428,Z2119,(R u100 Z2681 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z806 1),Z3923,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2880 u64 64) u184 184),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1008,Z3999,Z1008,Z1008⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z504,Z3304,Z504,Z504⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,(R u100 Z1847 100),(R u63 Z2388 63)⟩,⟨⟨(R Z631 u69 69),Z3546,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1993 71),(R u50 Z2544 50)⟩⟩,⟨⟨⟨Z88,(R u50 Z2765 50),Z88,Z88⟩,⟨(R u50 Z849 50),Z3943,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1492,Z2201⟩,⟨⟨(R u65 Z396 65),Z2906,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,(R Z4019 u96 96),Z1048,Z1048⟩,(R u65 Z1681 65),(R Z2326 u125 125)⟩,⟨⟨Z534,Z3351,Z534,Z534⟩,⟨(R u57 Z1223 57),(R Z4100 u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2421⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,(R u100 Z2043 100),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2802 u114 114),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z905,Z3961,Z905,Z905⟩,Z1526,Z2235⟩,⟨⟨Z437,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z437,Z437⟩,⟨(R u70 Z1089 70),(R Z4039 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2343⟩,⟨⟨Z569,Z3390,Z569,Z569⟩,⟨(R u121 Z1260 121),Z4132,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1914 6),Z2463⟩,⟨⟨(R u71 Z714 71),Z3800,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R u57 Z2083 57),(R u50 Z2649 50)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2823 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z952,(R Z3981 u84 84),Z952,Z952⟩,(R u63 Z1549 63),Z2261⟩,⟨⟨Z472,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z472,Z472⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,Z2367⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,⟨Z1301,Z4159,Z1301,Z1301⟩,(R u70 Z1949 70),Z2488⟩,⟨⟨Z751,(R Z3905 u84 84),Z751,Z751⟩,Z1436,Z2126,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z821 65),Z3929,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2885 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z4005,Z1022,Z1022⟩,(R u1 Z1647 1),Z2303⟩,⟨⟨Z512,(R (R Z3314 u96 96) u127 127),Z512,Z512⟩,⟨Z1174,Z4085,Z1174,Z1174⟩,(R u100 Z1851 100),(R u63 Z2394 63)⟩,⟨⟨(R u6 Z641 6),Z3551,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1353,(R u71 Z2000 71),(R u50 Z2551 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u50 Z2770 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u50 Z860 50),Z3947,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1497,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z405 65),Z2910,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4024,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,Z2330⟩,⟨⟨(R Z551 u140 140),Z3359,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1231 57),Z4117,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3665,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,Z2051,Z2627⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2807,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z916,Z3967,Z916,Z916⟩,(R Z1531 u96 96),(R Z2247 u36 36)⟩,⟨⟨Z450,Z3095,Z450,Z450⟩,⟨(R u70 Z1097 70),(R Z4044 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u36 36),Z2351⟩,⟨⟨Z576,Z3418,Z576,Z576⟩,⟨Z1271,Z4137,Z1271,Z1271⟩,(R u6 Z1921 6),Z2469⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u121 Z2100 121),Z2656⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2836,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z957,Z3985,Z957,Z957⟩,Z1571,Z2265⟩,⟨⟨Z478,(R (R (R Z3184 u58 58) u64 64) u190 190),Z478,Z478⟩,⟨(R u7 Z1130 7),(R Z4064 u96 96),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1829 100),Z2372⟩,⟨⟨Z609,Z3496,Z609,Z609⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,Z1958,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z760,Z3909,Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2138 u58 58) u170 170),(R (R Z2721 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z789 u96 96),(R Z3914 u96 96),(R Z789 u96 96),(R Z789 u96 96)⟩,Z1457,Z2144⟩,⟨⟨(R u71 Z310 71),(R Z2853 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z972 u148 148),(R Z3990 u96 96),(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1585 u96 96) u127 127),Z2272⟩,⟨⟨Z490,(R (R Z3205 u122 122) u125 125),Z490,Z490⟩,⟨(R u71 Z1146 71),Z4071,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1836 100),Z2381⟩,⟨⟨Z618,Z3517,Z618,Z618⟩,(R Z1321 u122 122),(R u7 Z1971 7),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2755,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z832 65),Z3934,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1484,(R Z2192 u171 171)⟩,⟨⟨(R u1 Z373 1),Z2890,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4010,Z1034,Z1034⟩,(R u1 Z1659 1),Z2311⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨Z1186,(R Z4092 u96 96),Z1186,Z1186⟩,Z1863,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1370 u123 123),Z2011,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩⟩,⟨⟨⟨Z141,Z2783,Z141,Z141⟩,⟨(R (R Z895 u84 84) u114 114),Z3952,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,Z1506,Z2223⟩,⟨⟨Z417,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z417,Z417⟩,⟨(R u6 Z1069 6),Z4030,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u36 36),Z2335⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,⟨(R u121 Z1246 121),Z4123,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1901 u69 69),Z2450⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u57 Z2070 57),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u63 Z2814 63),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3972,Z937,Z937⟩,(R u63 Z1538 63),(R u100 Z2254 100)⟩,⟨⟨Z459,(R (R Z3100 u122 122) u123 123),Z459,Z459⟩,⟨Z1105,(R Z4050 u96 96),Z1105,Z1105⟩,(R u100 Z1777 100),Z2359⟩,⟨⟨Z583,Z3427,Z583,Z583⟩,⟨(R (R Z1291 u58 58) u154 154),Z4144,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u70 Z1935 70),Z2481⟩,⟨⟨(R u71 Z732 71),Z3898,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1423 u84 84) u96 96),(R u121 Z2109 121),(R Z2672 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),Z3920,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2154⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2858 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z977 u148 148),Z3996,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2285⟩,⟨⟨Z500,(R Z3210 u122 122),Z500,Z500⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1841 100),(R u63 Z2385 63)⟩,⟨⟨(R Z627 u69 69),Z3524,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,(R Z1979 u167 167),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u50 Z2760 50),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z840,Z3940,Z840,Z840⟩,Z1488,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),Z2899,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,(R u65 Z1675 65),Z2320⟩,⟨⟨Z527,Z3325,Z527,Z527⟩,⟨(R (R Z1215 u84 84) u96 96),(R Z4097 u96 96),(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R Z1874 u5 5),Z2413⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1374 u123 123),(R Z2034 u36 36),Z2594⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2794,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z900,Z3958,Z900,Z900⟩,Z1516,Z2229⟩,⟨⟨Z431,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z431,Z431⟩,⟨(R u6 Z1077 6),(R (R Z4035 u84 84) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1730 100),Z2340⟩,⟨⟨Z564,Z3385,Z564,Z564⟩,⟨(R u121 Z1255 121),Z4128,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1905,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R u57 Z2078 57),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2819,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z947 u84 84),Z3976,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u63 Z1543 63),(R u100 Z2258 100)⟩,⟨⟨Z468,Z3158,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4055,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2363⟩,⟨⟨Z592,Z3446,Z592,Z592⟩,⟨(R (R Z1295 u58 58) u154 154),Z4155,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u70 Z1944 70),Z2485⟩,⟨⟨Z745,Z3902,Z745,Z745⟩,Z1431,Z2121,(R u100 Z2690 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z808 1),Z3924,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2881 u64 64) u184 184),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1013,Z4000,Z1013,Z1013⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z506,Z3307,Z506,Z506⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,(R u100 Z1848 100),Z2389⟩,⟨⟨Z633,Z3547,Z633,Z633⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1994 71),(R u50 Z2545 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u50 Z2766 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u50 Z854 50),Z3944,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1493,Z2203⟩,⟨⟨(R u65 Z399 65),Z2907,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),(R Z2327 u125 125)⟩,⟨⟨Z537,Z3352,Z537,Z537⟩,⟨(R u57 Z1225 57),Z4113,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,Z2045,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2804 u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z907,Z3962,Z907,Z907⟩,(R Z1528 u96 96),Z2236⟩,⟨⟨Z440,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z440,Z440⟩,⟨(R u70 Z1091 70),(R Z4040 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1758,Z2345⟩,⟨⟨Z570,Z3412,Z570,Z570⟩,⟨(R u121 Z1261 121),Z4134,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1915 6),Z2464⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R u121 Z2093 121),(R u50 Z2651 50)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2824 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z953,(R Z3982 u84 84),Z953,Z953⟩,(R u63 Z1550 63),Z2262⟩,⟨⟨Z473,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z473,Z473⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1826 100),Z2368⟩,⟨⟨(R Z601 u5 5),Z3488,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,Z4160,Z1303,Z1303⟩,(R u70 Z1950 70),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z752,(R Z3906 u84 84),Z752,Z752⟩,Z1445,Z2128,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2751 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z824 65),Z3930,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4006,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2304⟩,⟨⟨Z513,(R (R Z3315 u96 96) u127 127),Z513,Z513⟩,⟨Z1176,Z4086,Z1176,Z1176⟩,Z1852,Z2395⟩,⟨⟨(R u6 Z642 6),Z3553,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,(R u71 Z2002 71),(R u50 Z2553 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u50 Z2771 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u50 Z863 50),Z3948,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1499,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z408 65),Z2911,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4026,Z1057,Z1057⟩,Z1693,Z2331⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1232 57),Z4118,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z679 70),Z3666,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1382,(R u100 Z2054 100),Z2630⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z2808 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z919,Z3968,Z919,Z919⟩,(R Z1533 u96 96),Z2250⟩,⟨⟨Z451,Z3096,Z451,Z451⟩,⟨(R u70 Z1099 70),(R Z4045 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u36 36),Z2354⟩,⟨⟨Z577,Z3420,Z577,Z577⟩,⟨Z1272,Z4138,Z1272,Z1272⟩,(R u6 Z1923 6),Z2471⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u121 Z2102 121),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2838,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z958,Z3986,Z958,Z958⟩,Z1572,(R u100 Z2266 100)⟩,⟨⟨Z480,Z3198,Z480,Z480⟩,⟨(R Z1132 u151 151),Z4066,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u100 Z1830 100),Z2374⟩,⟨⟨Z610,Z3498,Z610,Z610⟩,(R Z1317 u122 122),(R u7 Z1962 7),(R u57 Z2499 57)⟩,⟨⟨Z761,Z3910,Z761,Z761⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2140 u58 58) u170 170),(R (R Z2722 u61 61) u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472232 ok2472232)
