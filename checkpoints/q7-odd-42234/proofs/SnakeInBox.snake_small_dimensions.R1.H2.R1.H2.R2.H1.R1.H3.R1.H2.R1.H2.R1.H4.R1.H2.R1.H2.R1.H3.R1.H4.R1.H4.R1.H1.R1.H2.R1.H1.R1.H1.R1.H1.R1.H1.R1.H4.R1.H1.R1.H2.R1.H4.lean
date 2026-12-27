import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2446800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 12819308705) (lf 12839492374438240419868)) (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 13893181639) (lf 1603340847750594628)) (node (node (lf 7822230220957683957892) (lf 3506535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286629) (lf 15906480325) (lf 68726792429613)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 117112082825364) (lf 206716776947768))) (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 139648178307096) (lf 11745435815) (lf 11745435815)) (lf 6644342851) (lf 17114603743)) (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 138555109113976) (lf 7449485359) (lf 7449485359)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 10330428900450345582600) (lf 3424627) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 828761849185206420) (lf 13893198023) (lf 16980484269)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 15101272217) (lf 2072764))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 123157382692916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 6510223393)) (node (node (lf 1812127763) (lf 3293521) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 58829979639883) (lf 15638012073)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 123709085556937) (lf 17114718415)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 6376087579) (lf 140203706269886))) (node (node (node (lf 237573) (lf 3244337) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 876643)) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 1679437) (lf 130307900137643)) (node (node (lf 4093878299) (lf 1187845) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 1794259) (lf 130857723297968)) (node (node (lf 15235113123) (lf 12080783412) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 8389402715) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 12685025441) (lf 69825498701915)) (node (node (lf 647175) (lf 3309887) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 10268893331) (lf 3441003) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608782372) (lf 6376005711) (lf 16980484331)) (node (node (lf 4228112407) (lf 15301910628) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 14966907031) (lf 16712007896))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (lf 5570650179) (lf 14967070927)) (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (lf 4228243495) (lf 128107132035209) (lf 1612349146315407398)) (node (node (lf 101715631349909) (lf 3375481) (lf 101715631349909) (lf 101715631349909)) (lf 12416508055) (lf 16040714439) (lf 1957999)) (node (node (lf 10625473221738958618640) (lf 11275395112) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 123709622493385) (lf 2089087))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 10134659219) (lf 3227987) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 1515701) (lf 8265082710607389065360) (lf 1144045712696787118)) (node (node (lf 2886000675) (lf 15704580202) (lf 2886000675) (lf 2886000675)) (lf 12685058205) (lf 12765570287405265141786) (lf 70926889590881))) (node (node (node (lf 630813) (lf 3424565) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3490145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170915) (lf 7315497035) (lf 1071986469458690250)) (node (node (lf 237589) (lf 10201636888) (lf 237589) (lf 237589)) (lf 12416524441) (lf 14698569875) (lf 129757943038128)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 6107602973) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 109961363914776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 104466222612640) (lf 69825364451407)) (node (node (lf 9961593105864873607174) (lf 3391811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154308) (lf 130307766132933)) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608667668) (lf 6375989319) (lf 130307900350669)) (node (node (lf 10805829783) (lf 16644087928) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 122060287819926) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 3277089) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 128654135607336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 1187977) (lf 3195211) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 8560262138234951729288) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954128038) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 11658617006051033448476) (lf 119311307448473) (lf 1720445434923434046))) (node (node (node (lf 79791760605864921497911300) (lf 3522857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827026554915) (lf 119859250413626) (lf 58827026554915) (lf 58827026554915)) (lf 97926681115943859833552900) (lf 123709957996704)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 129206375243971) (lf 13355938164705535475786)) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (lf 1515689) (lf 5704933395) (lf 16040927441)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 122060489244874) (lf 3219847))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 15772442819)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 1466515) (lf 630853) (lf 1071985919098699946)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 46734814781461) (lf 203416228479026)) (node (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 8389402709) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 125354526933016) (lf 3154452519) (lf 3154452519)) (lf 1597507) (lf 123710025195727)) (node (node (lf 1302663) (lf 3293509) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 139653278580836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142137864) (lf 1062977070778040516)) (node (node (lf 31338296188951) (lf 3309935) (lf 31338296188951) (lf 31338296188951)) (lf 103915996881045) (lf 14027448523) (lf 16980484325)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 16711885013) (lf 8389500989))) (node (node (node (lf 73735) (lf 3522851) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (lf 8338874188302428700867) (lf 1843297)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 58829174317131) (lf 136904835899561)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 104465551376534) (lf 14027448525) (lf 13503584176538449985582)) (node (node (lf 15100813469) (lf 14228185172) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 136904298930329) (lf 17114710238))) (node (node (node (lf 7379454313395251101828) (lf 3260715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736874783114616866) (lf 136351925076026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 827491)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 129207314800843) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 1745107) (lf 15906709681)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 1432179320012783646) (lf 120410617757850) (lf 3293443))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 5302181955) (lf 59930162520133)) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579237) (lf 13758980293) (lf 59930565189677)) (node (node (lf 1302559) (lf 13422862408) (lf 1302559) (lf 1302559)) (lf 33539064422427) (lf 118761551708356) (lf 15168323762)) (node (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 8389304397) (lf 3293453))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 12819243169) (lf 12839492371139302883356)) (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 1603340847750594596)) (node (node (lf 7822230220957885309060) (lf 3539303) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339638464533) (lf 1062963875027697860) (lf 13429720636300764741676)) (node (node (lf 2080595991) (lf 15033171973) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 118761551593620) (lf 25233924152))) (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 98967321215016) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 15101321375)) (node (node (lf 1695919) (lf 3260743) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 7449894951)) (node (node (lf 88520954929301) (lf 3473779) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 14966972619) (lf 139104127590605)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 16711885001) (lf 16980476092))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 12987084341976450596896)) (node (node (lf 3422740499) (lf 3342673) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 14027432137) (lf 17114718383)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 6107586635) (lf 70927023841401))) (node (node (node (lf 368645) (lf 3309873) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 811075)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 5436448843) (lf 131407411962059)) (node (node (lf 237595) (lf 1089553) (lf 237595) (lf 237595)) (lf 101716973658265) (lf 1728707) (lf 1071986469257216176)) (node (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564847) (lf 6510305309) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3195157) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 12416589985) (lf 53332690034719)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 130307766132963)) (node (node (lf 10268893331) (lf 3457387) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608782356) (lf 7449747535) (lf 15906726093)) (node (node (lf 6375596055) (lf 15704342533) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 122060287918278) (lf 16712007864))) (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 119858042454056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97322144410151951708749891) (lf 17114587355)) (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (lf 7449468967) (lf 8560262142083443769540) (lf 196819158614054)) (node (node (lf 119309428007061) (lf 3408249) (lf 119309428007061) (lf 119309428007061)) (lf 12819259559) (lf 16040845519) (lf 8523735147)) (node (node (lf 10625756950164884652048) (lf 12080021511) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860061) (lf 136904298930389) (lf 70927023726655))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 123709958062288)) (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 12416622761) (lf 1728595) (lf 16040960233)) (node (node (lf 3422871587) (lf 16643981319) (lf 3422871587) (lf 3422871587)) (lf 16980091061) (lf 122610245066955) (lf 3162371))) (node (node (node (lf 630829) (lf 3473717) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 8412670170696942895236) (lf 15772459235)) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 499741) (lf 11274616837) (lf 499741) (lf 499741)) (lf 16711622825) (lf 1744981) (lf 811091)) (node (node (lf 55528894275619) (lf 14227767313) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 8389353549) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 104466222547104) (lf 69825364451359)) (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 128658162139236) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 130307766132901)) (node (node (lf 1237139) (lf 3309933) (lf 1237139) (lf 1237139)) (lf 103915996995733) (lf 7449731143) (lf 130307900350637)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 122059885166742) (lf 136904768684216))) (node (node (node (lf 1351813) (lf 3359011) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 136350717116456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624729795) (lf 17114587343)) (node (node (lf 1319057) (lf 3244363) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954128022) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 15100813471) (lf 13422362631) (lf 15100813471) (lf 15100813471)) (lf 11658900734477227884572) (lf 136903762026649) (lf 1720445434923302974))) (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 1013431976446263456)) (node (node (lf 12013756563) (lf 3473749) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 129207314784459) (lf 13355938164705535475754)) (node (node (lf 120407194820755) (lf 3506559) (lf 120407194820755) (lf 120407194820755)) (lf 1515673) (lf 6107586627) (lf 16040927409)) (node (node (lf 11476967587) (lf 17046683655) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 999919527894007962) (lf 3227907))) (node (node (node (lf 1679505) (lf 3211577) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435608825923) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 7315497029) (lf 1941613)) (node (node (lf 10805813397) (lf 12482723845) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 5704818709) (lf 1859795)) (node (node (lf 55528894341157) (lf 15033171985) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 6510256157) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 128653061865496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4765294659) (lf 140202833862875)) (node (node (lf 1433735) (lf 3342661) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 1062977070778040484)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 6936804533563976614036) (lf 14027448519) (lf 15906676941)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 14564368537) (lf 1711438235534458940))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 6510338129)) (node (node (lf 1543675923) (lf 3457359) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 58829040083011) (lf 128108474212521)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 123709085573321) (lf 17114718443)) (node (node (lf 15100813465) (lf 14630469639) (lf 15100813465) (lf 15100813465)) (lf 16980091067) (lf 9150593986187708924056) (lf 17114710206))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 138550948364346) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840311491) (lf 7181475939)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 129207314768067) (lf 131407546245347)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 14698586323) (lf 15906513073)) (node (node (lf 12013854883) (lf 11274616849) (lf 12013854883) (lf 12013854883)) (lf 1564859) (lf 999919527894007962) (lf 3326211))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 139652204838996) (lf 3020251173) (lf 3020251173)) (lf 12027628456416746422278) (lf 59930162520101)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 15906480331) (lf 68726792478797)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 34638576115755) (lf 972894631594852500) (lf 2039929)) (node (node (lf 99517145063587) (lf 15704342545) (lf 99517145063587) (lf 99517145063587)) (lf 12819341497) (lf 8389304349) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 12685090993) (lf 1826911)) (node (node (lf 647185) (lf 3162431) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 927851487757353094) (lf 1603336999258325028)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 1695823) (lf 13429788191944845393964)) (node (node (lf 4228112411) (lf 15033475168) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 14564352151) (lf 206716776947768))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 783718705347707014) (lf 102265856147496) (lf 783718705347707014) (lf 783718705347707014)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 196819964149830)) (node (node (lf 88520954929289) (lf 3506547) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 16040714443) (lf 139104127590573)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 14564270233) (lf 16980476092))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 5570224147) (lf 3162451) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 12175256455500821782594) (lf 1117020815994978472)) (node (node (lf 87421711769747) (lf 3506557) (lf 87421711769747) (lf 87421711769747)) (lf 1405154423310975000) (lf 15101206733) (lf 140203773485263)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 6107586587) (lf 70927023841377))) (node (node (node (lf 630789) (lf 3375413) (lf 630789) (lf 630789)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 811043)) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 5167996997) (lf 131407411765419)) (node (node (lf 270365) (lf 1187973) (lf 270365) (lf 270365)) (lf 136901614280873) (lf 1728659) (lf 130857723101360)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 1564831) (lf 6107603021) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 855787295642878112) (lf 69825498701903)) (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 136354475212896) (lf 15906218155) (lf 15906218155)) (lf 44535120453641) (lf 128108474425541)) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (lf 11363446580124630417428) (lf 5302214727) (lf 15906726061)) (node (node (lf 6375858207) (lf 15704563818) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 122060287918230) (lf 16711876792))) (node (node (node (lf 565253) (lf 3211553) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 123156577386536) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13356277955) (lf 14967070879)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (lf 7449600047) (lf 7969930299079227113608) (lf 196819963920422)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259543) (lf 8781650092566125297862) (lf 7449960527)) (node (node (lf 10805829789) (lf 12080701492) (lf 10805829789) (lf 10805829789)) (lf 68723570810925) (lf 123709622493337) (lf 69826438225983))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (lf 97926090784102505085681668) (lf 1013431976446263456)) (node (node (lf 12013707411) (lf 3342675) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 129206509478091) (lf 59930564976683)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 12416622745) (lf 6107603027) (lf 16040960209)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 16980091053) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3506485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 139651399532616) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 663629) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 5704933445) (lf 811059)) (node (node (lf 29140078370853) (lf 14228267092) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 8389353501) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 104465954111648) (lf 12913153249393756454942)) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 136354743648356) (lf 15906218149) (lf 15906218149)) (lf 1477220814650114056) (lf 128108474179749)) (node (node (lf 1302679) (lf 3342701) (lf 1302679) (lf 1302679)) (lf 103916265447589) (lf 7449862223) (lf 139104127639757)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 15101272277) (lf 2072701))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 17114587295)) (node (node (lf 1450129) (lf 3260747) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167016493206) (lf 12396576851988690042896) (lf 8523735119)) (node (node (lf 10805813401) (lf 13422878792) (lf 10805813401) (lf 10805813401)) (lf 12685107381) (lf 136904298930377) (lf 1720444884026638398))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831861283) (lf 125356808634426) (lf 58827831861283) (lf 58827831861283)) (lf 117111478853827) (lf 123709555343520)) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (lf 1450157) (lf 120410416439491) (lf 13355938164705535279146)) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (lf 2039993) (lf 6107586579) (lf 16040730801)) (node (node (lf 12013838499) (lf 17046757502) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 122060489244826) (lf 3252619))) (node (node (node (lf 1286277) (lf 3227961) (lf 1286277) (lf 1286277)) (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4899528771) (lf 1053967672365564066)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 893005) (lf 68726792478821)) (node (node (lf 12684894365) (lf 12483338298) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 88253503491431971867082756) (lf 15033573472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 8389402701) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 1695879) (lf 3162439) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 1044961022799544484)) (node (node (lf 10330428896601853558792) (lf 3359091) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163571364) (lf 14966989007) (lf 15906676909)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 15101272265) (lf 2072812))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 46734143692867) (lf 6510338081)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 58829979623499) (lf 16712016073)) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 14027448521) (lf 16040943823)) (node (node (lf 8264866511433774596240) (lf 14630838362) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 1794139) (lf 17114579134))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 139650460008506) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 6778806339)) (node (node (lf 46730922074131) (lf 3195229) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 1286173) (lf 1106053) (lf 1286173) (lf 1286173)) (lf 12416622761) (lf 14295916739) (lf 15638077617)) (node (node (lf 15235080355) (lf 11275477032) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 6510305365) (lf 3350935))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 123159932829786) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 6641530511650192507012) (lf 3424615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 14027432133) (lf 68726792478765)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 118761551708308) (lf 25233981561)) (node (node (lf 125905424130211) (lf 15704662122) (lf 125905424130211) (lf 125905424130211)) (lf 12819341489) (lf 12839366270349736509468) (lf 3162383))))) (node (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 12685090977) (lf 53332690034767)) (node (node (lf 253959) (lf 3277119) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 1252017190627065862) (lf 3391851) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 93089501971846011145191444) (lf 5436465223) (lf 15906726117)) (node (node (lf 6375596059) (lf 15301640197) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 14967054487) (lf 136904835801273))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 1187857) (lf 3408201) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 128107668971721) (lf 196819964149798)) (node (node (lf 119307817394327) (lf 3252619) (lf 119307817394327) (lf 119307817394327)) (lf 12819308723) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 53328528793625) (lf 11274616839) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 16711884953) (lf 16980476092))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 5570256915) (lf 3195219) (lf 5570256915) (lf 5570256915)) (lf 1369121227842879504) (lf 12175328519692063703115) (lf 1925227)) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (lf 1405189058262794264) (lf 15101206729) (lf 140203773485231)) (node (node (lf 6644080675) (lf 15704342535) (lf 6644080675) (lf 6644080675)) (lf 12685058221) (lf 52232909905947) (lf 70927023808609))) (node (node (node (lf 368669) (lf 3391797) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 128656283091016) (lf 129205167038635) (lf 129205167038635)) (lf 7822338331541218279556) (lf 7181459523)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 630859) (lf 129207851638955)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 14698569923) (lf 130857454665904)) (node (node (lf 29139809902627) (lf 13422362641) (lf 29139809902627) (lf 29139809902627)) (lf 2089151) (lf 8389353557) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 104466222612656) (lf 69825498701855)) (node (node (lf 647215) (lf 3359043) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 138553498501216) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 128108474425509)) (node (node (lf 1253527) (lf 3195245) (lf 1253527) (lf 1253527)) (lf 11363464594523139899412) (lf 6375989323) (lf 139104127639781)) (node (node (lf 10805829787) (lf 16643981317) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 118761350283414) (lf 136904768684216))) (node (node (node (lf 1122437) (lf 3244321) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 125355600674856) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (lf 11879702699) (lf 8560226109437932765320) (lf 1612349146315407398)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819161239) (lf 1712209) (lf 7449960495)) (node (node (lf 10805829785) (lf 12482723847) (lf 10805829785) (lf 10805829785)) (lf 68723570810909) (lf 136903762026697) (lf 1720445434923434078))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 97926681079912863791333380) (lf 123709958062240)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (lf 1450159) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (lf 16711622837) (lf 5704933443) (lf 16040960177)) (node (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 16980091037) (lf 120410684874907) (lf 3195139))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172896167501956) (lf 15369789603)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 1466531) (lf 7315529805) (lf 1062978719843958954)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 5704933397) (lf 679987)) (node (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 6510256205) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 123155503644696) (lf 2751782947) (lf 2751782947)) (lf 103366442483872) (lf 15101321435)) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154248) (lf 130307497435301)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 100949364644900102929465414) (lf 139104127639725)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 14564368585) (lf 8658067565))) (node (node (node (lf 1105927) (lf 3457315) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 14161633475) (lf 9371954918371161129118)) (node (node (lf 1712273) (lf 3293515) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 1663051) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954029718) (lf 12396644407632502292496) (lf 8523735087)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 12685107373) (lf 123709622395033) (lf 140203773386943))) (node (node (node (lf 7379382255801213173892) (lf 3244331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450153) (lf 129206509461699) (lf 13355929156955920744490)) (node (node (lf 120409073868947) (lf 57349) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 12470404363979179180050) (lf 15906709713)) (node (node (lf 15235063971) (lf 10200743953) (lf 15235063971) (lf 15235063971)) (lf 69823216705567) (lf 122060489179290) (lf 3260675))) (node (node (node (lf 1417349) (lf 3277113) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 136353669906516) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5302198343) (lf 1876069)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14027432139) (lf 59930565189709)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 119311307415701) (lf 1728691)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 8389402653) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 138548666662936) (lf 11342766243) (lf 11342766243)) (lf 5570601027) (lf 15101321423)) (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 114912455614601) (lf 1062975421309026468)) (node (node (lf 10330428900450345598984) (lf 3391859) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571348) (lf 16040730831) (lf 16980484301)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 16711950553) (lf 16980476092))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 70925010329681)) (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 50033081278531) (lf 16712016041)) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 15101206735) (lf 16040943791)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 6376087627) (lf 140203706269886))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 6778806307)) (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 1946378261) (lf 139269) (lf 1946378261) (lf 1946378261)) (lf 12416622745) (lf 14295916691) (lf 130857723298000)) (node (node (lf 12013887651) (lf 12080021521) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 6510305357) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3506491) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 13490512067) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3457383) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 15906513101) (lf 68726792429645)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 972894631594852500) (lf 206716776947768)) (node (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 12819341473) (lf 12839492374438240485404) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p2446800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd41e98003020a2f245c0896e979b1ec45e5c9490fd224a43be4bc9805600a4013812106222f0e5dc881896d31eec5b487bc9783263c03081830002255c08388130fa220940a1814100062f0c19d8bc10f192f1e15e80a4978b1f844734bc38052009c09088190fbe219c595896f17162f062cf8599130617744bd4bbf8c421ef25b3c96112b22d9a5dec7c70c1a2eee321850b8a161eba5dcc93f10cd2ede30b858c976b1afc3c54bb3927e23ba5d8c933175f23ac40f4bad8d7a1e22357c72b0d5d2eae22f857897531f844964823926e208a5d3c7b30a2a1ec25d2c09102861ffc5d1c93910492d9e3dd87bd0c6a18cc5b34ba18d7e25aa5cfcb4f0f6508d64ac83e307960b941a48417063a0cd40e8823504492e763ef8b9b92561e0a5ccc2ed06652e5e3588788972b0b941a7833297271f8c4274b6d90ca252c48e4b218c5213642ed445987760466176839880c711642bc400380c60f4c08c8183020a0184016802b0052009c00089570006041c1aa8b8110260ccc4b787d105b21ddc599830d104a219c43681430fbe1f9445388d5164225ec2cc858f08e211fc5b64b8d86d61e2a001c063131e0f4c0018119034a2dec4b5835116f92e2616b840c96ef24ac5b5c93f127908ae5a6886480c72ddc4c780030232060c08280610002255c0838811102620543e687d10faa20ac42e8825100205040a18b6b12d6045c031895f005600a40138b89132e2e344c18609172225bc16d830d10ca219c3f487df1292212c3da822b0e6e0b1a5c8c35512b200941728b0b17020af4112801d03a20c7419083c901fe2e3e2cc878c971b00ac01480270b3e2e2c4b782db061a219c3ef884b045d2e2e1a7878c971306944ac835507ce0ccc19b841505de0ac41124b6b80c2257c015802912ae2e244cb81ab0c122e2c4b782db061a21943f489490f6a1cd45b54b8b92c225644af802512ae2c2c5c08221043e0f9455780a50a0a024439b87b512921fa44678b2112f62bdc2cc85270b1d2c86016802916412e261ac81a507ce0cdc20a82390f152e1e2ac858e970b168c3c44b77800604640c1800112ae041c40888150f9a1f54415880116ed2e0e3e386090f652e06172834906652dfe2ac85950c4216325bbcb7716f625aa5bbc1a500c2257c0d5835116ee265c1f38b7d85ae10525bbc7c716ed2dee0158027115b22b41174b798c5a164a5bbc95f12ae1e0449487e912921ecc3d8851516d52dd616b841696e7156c2ea4b718fbe2dbe495878096db12544bb4b6b8e6e0242437c7e710dd2d161b58b4496d318d45b3c74301492d9638c876896c30f3403f4003800625ac10a811903060414030800112ae041c40987d1104a05045ae896f05b62d844c78b638d7e2cba5b0c02b00521e0c5afc92b127e219c1864b5d85ca0d2c19a4b5b8aea2d663f288d496af1a14469c57511e6246c4694b5591aa23ac43648d1927e23425a9c30d0d0a2d46568886a969f24a45a6c94b12912d2e3528b49960224a25a3cadf0f052d1616b8248968724c43c24b4188ee1a9259fc6590d092cf6455891b12612cee29f865096730f9419c4b378f622cd64a487e912521e02599c959004a2cc617882ef0045211e4938846965f0d543c54b2d965625ba586c6b10f152c1e1bf88798fd221e2001c003042a04640c1810500c200ac013800112ae041c40888130f9a1f444128141160e263c585896f1656219c3ef884b161a08ca595c2db164b00ac014830c96370d543c64b0d842a2c2c4b782db161a2c943f48b1b07a60d5419b4b0d858a06945864b1b858a069443c837f161b0e841aa8416960f00ac0138219160e08cc456cb1b109d0df6359846309690de63f288ac860f1c3c3cf4003961a060c151800306f20df410a8119020a00ac01480270466212c42787df0fc6219c498830696530d843c548a1924e2282586c18316192c9e3308770964b00ac014886512520c1e183896f16161e0c4c74b2386922c3a586c2a30002255c0838b0d10212c862a68574963f15642cb858e963b22ac58dc7e312621e0a58cc7190f4d2c5e3f489290f052c563c18add95ba219a589c0910ffa1f3442e82c6962315344bd4b0f8796105a586c7cd160d2c2e172834f06692c261e5879e960f2174031895f058d000e0318061000600040a082571052216648b8858960b0b6c1d3830896071f0c3bf4b01929623e257fc4490d092bf632c868295f70f1c03f4af98a9a1dc257bc5590b32163257ac69d0d36140438e807e95d714a45754af384de1bc2578c7c30f612bbe32d86f50da12bb649d890592962412575c2c101492ba632d86d895cf13ec3ce4ae587ea0fcc0524ae38cde1de2570c7410f712b7e4778add927e24aa56dca1701ca290256cc91b11fd2ae655c800e95af079434f4ad582ae1752569c4710a592b463f188f2959f18c431780a4957b003c0f98abc959b1bac378829709f601fa3a3c7090f491d163a3874501492b2e3ff8ac980da2b1e3e887f2958b1f2c0074ac38ce2136c3774ac18ce219cc0114abf801e2af603687cb126e1fc238bc72100fd1c5638b871500fd2aee17383b507312ae604887cf12721ffa55bc7ff01212ad63f08940956724744a58928956310c421786e8955f158c2b28022955b043c2c74aab81f215fa554c159002201fa553c031019605bc0ac809300fd) (q (ReplayFast.packedGroup 6 0x1fa63f48a0118120dac1b089dd03e22782604c1e50fd2280460489dd03e2278433b80b5016601cc0388417082a0f2c39380b7016a025c04a876507ce1d22604c0b501621afc1254ab5956a23c2601c34f188d1fa63f487df125623ec0f289fd1812300c4ee865b06a202d40588c2e98a31cac3534c03816a02cc0f889e10796300a627c349082d30266048a04989b111c3404c3f85ca0c82619c67713fa02dc05a80b300e601c45028727188a1f243e189f51412194420a87b70ec91fa63f489dd03e230fc6194c4b85ca0c8a624c6f30f4d311637a879a987f0d244f04c338fd227746198a0103e2278449e88ef03ca27f432d8c3f140a1bd4622859513ea1f243cd83a1188f0b9418e4c4593da30644f4859d188717c44fa4c418a9e154455f4c3f8fd227740f88c3d90a2278261dc2e905d6008a61cc65b0dee112c3404c3391de27f432d8c3918661a0261cc5a30b3227a422489ec8f9f24e43e74acb9596024261bc6d90da613a42624c3586ca092a3f4c9fd0fd230ce37986f518631e745024c2d87962782614c0b50166301a613c0e106151fa647781e513fa196c05a80b301621a0421d8c2713d211244f68c29140230c419d8241042a30b435388f911fa1fa43f08929129e1df461989e1068227642d6841513ea0f9c3e38a0898670cec05a80b305ca0c7420a83cb07a60f9c5028af1141130b661689fc986327f432d81e51852280405a80b10f0624a43f488f906a230be12082150d4e30b6394872b141230ae1f387ba985302d405886bf06b2092a613c0b7016a02c43608767048a12bc1258729042a11c419d86a911f21fa4494878306b22802612c2450e5208543534c238c0a17523f8c7f100d9308630287b4958b18143048ac4983f0f6c2064c1d86821e0260dc3e1082530662248680982f112460acbe50d01304e495877c958b17444f847cd8f9a2b12608c3d30742104a604c0b501661df43c187c306763022607c0b517e530364a08c0b8fc224b43c04c099412301e1f38414980b03941854c038f060cec20b4b218ac22c82600c0c702852ffe5a88682915f24dc4574bfd885e13e42364bcf8a8a2f3a5b0c3cf16c113fe27f84fd0d312fee1a8833097f31c8c3ce4bf78372193a5fac5a30b3e298a5f9c07100e602dc39387688e4b1e74391872517e51c863ce87210e3e2fce03f83cf0f412fc619e8bef809604825f6c59914f512762c6849d0b252fae1f387bc97d30da40dd8134970f16dc329486787960c7a3f2c7e510cd2d0e2cd8b86909f187c32547e3845e213c3f18b4297cf0b5c2074be595be1df25efc21f06692ede5d4877c9157246c4554b918c3e12042c84b7196e2219a5bdc98b0dea261a5b3c8d112550d9e1b3878c92931fa44a487b492af085419a488786761e2a40fc3e70665204639d87b88fcb24fc4254237960223b211acbd3130d018604883d91006245c44340038cd61de2000c001132e0f9c5b34001820a000c4c78235068201844af8029004e00044ab82370fbe206449581210f0205f43e38810846f00ac014886716560c344b982d90fa20f6c1a8833912d608545bd42358006263c082896f17020f9c4cb896112b20f941f180a505ca0d2419a83d3004a08d41a1896b043e2abc3f287c30f8e264c4c1853f05ae0f2c30f831d0b2608dc57587668fcb1df4494892b0fd21f7c4a488ef0f622f4c39589871316082435a866b0e0e1a6a11ac003131e04144b78b8107ce265c01480270fca1f0c5c889930242069411a47e58006263c082896f17020f9c4cb83d300c2257c01480270002255c3c0892912661fa43f28949103e1ecc090818b0c7a204608381ab102224dc415450b8a12142a5d0c35d16f92dd61ae8b749723207c3f289330f021f0c428899297130b9c1da831c91cb0d745c4480791ca1f7604887dd100d2cb61d3838091ab1dd4375468782ae176a1e6c561176d000e082800306761e2c1e6896f067a2e821e6c33b0f16045c35f8b908007000c0828b1b0b3e16644c1897b17be0f4c1e688d50fca21b41aa87d1172a2cb44b943cd92c200b40158029004a17c44c987a10f3a0e841e583cf079a1bcc4b7807f06221c8c2ba886b130e1dac3f188f30d0d2f8e3b7857497c30f6c2084bdf8b3e260c2cc897b005600a42f889930f420e841e583bb12de25cc18882db10d20e043f0887c97bb10b42424bdb8e6a1eba5ecc71b00fd21461e587a08fcf1f9c428484d925e21325ebcb4d11d92f56379879a97a700b40158b3e97a3118c34c4bcf8e361da25e6c81f0fca24cc3c14bc187b60e6238bc71f0e2d2e661f38b80904b2ad4434481d8cb21a923eac6590d551f461ed8b9880cb0bb41f883988007000c0c1810500c200044ab81071022204c40a87cd0fa21f5445e8825100205045e08bcf12c225644af802512ae019419d8343068225ac4b78b5d043e08841728b81155e0f9c1f28997014a14140488737179a1f0c3e3899313060f2c30f853f05ae0c742c982370a521d9a032c029004e048440c881d103e1f7c3f187e510ce22ac4998b2b12de2e041f389970f021f0c3e38993130625844ac806512be00b4013802505ca2e041a483cb066a0f8c1f2831d014a0744282861f155e14dc2c984710902124c4bb4bcf87a62f3c19d834106660b944b74bcf800201840c18957020e204c3e888250282) (ReplayFast.packedGroup 6 0x34d607083af061534ce0b4830a8ff301b447187f89a6317845374d2f8c921da2696c1950829347668e858a9a5706e42094d298cb229ca3e7c7cf001d22664718898958f01b4563885e91ff24c448d88ff125624fc48f86590d4a1dc4212847a91ab23541cb4897924e225a44ac9391129349e1dd879e9a4b074c10941db83b607641cb493d927e24f43cd4d23856e0e7a690c6c318dd347e13783969a3b18143d74d15831e05b40de4bb596921df23a2c3510e8a2ed453b4ac184721052557c4830b151d161a882ed066208843e889b913da045405287451a2a29ec31987bc8e8b1df4498891b11fe0d441768331042a1f4408a89b913da0884052874514f625f410f8aaf15821a9c32c866114e6000c53a4d1b89ae10e2560c9b906a20bb419887d1022625f410f8aaf0e562b0453a4745937227b431987449a33067c3de47458f821ca43a286a70cc229d268bc5470ecd34563e18a7905ae0eec2074bd988c21a62566c39f072e05c4566471d8e3a2f6244ec9371139344e2ad87a116e634462e8829702e22b9c03f4d0f8a521d8a686c77f16921aaa685c321063a05dc07f4d0987ca043419948f3806a1a721fcc8f307f2010c0228b0b13592da635f8c5a87f334046148b6907ee0fe2683c91f0ee10fe66148d0107f134160fe869a87f30fe40524d038e321e725e3c045178d23ce3d083bb11e50fce3a183f30f7534063198ae099f30b343a1876699d31d0c5b6c3f70f7523ce55488f30f412b3e01880350afd2aa62d18bac91e730a467c87410e862b3c3ce82970e321c7c3a5878b0f120cec2d388f30c5615843de85d5033205c45544af98ac21752567c2d905b62b3a479c77b19d21cec1d088f314fe286454980e50cc22be45b6830a99fb2f0c1854cf998521eec3dc86330c6a33e267dc5590b3215f2679c44919e62be267cc3e9079e02944ae8ae58e2e1e72567ccf9159e010c0228ce0959f02945728ace99f326c467c4acf8c6a1ef2479c79d0e961e2c19d87890de619641d08acf089231a434088f3123621ac18580e506b2282a567c79d0e3e1d0c3a0873b12f22fd44da871702e22b3c2ee8a6099d31d043a18cfb0f3a33ac6748cfc99e307c46788c7a99fb273405285590afa33f42c04cff939a029267ec0990b2e18d45ee87bd033a164a67dc7430e8226e467cc0a519ef18d41fc87bc959f2b3c21bc5d50bae10dc26f4cf582e217623fec9370ff933ce491891b11e61a02678cb51061133be21784de99db1a9411b868099d700c40bb871699d31d2c673c5990f11339601880350b01338e16d830899c30fc419c4cdf842a1aaa66ec2ed067130ee4b289a11875336e176877891e324bc478481b925e206a64ecc9d12a133666148a08915324bc4544cd3812a01c44b289a119a52b06560877899af11c4082859299ab1b9c1cf4cd383c22b041394cd1812601bc6664ccf86a2105a598c96513422cc2666c2f102b1332e1728778999308545fd4cc78de6331639486ea962f25944d08c3b0ef123e658b88f891d702d405988ea998702dc05a87290eca1c24660c72b13f932fe63587ae997b0f4c1984cbb8e0e1ba265cc6b317a132de38c8cb5816e02d43588768996718243e38cb197961eba657c931123623fc3528471195b15642c54cab8e322c22654c719016e02d43b24ca798522802587c0b501660d845874ca58d661da2651c3a10f3d2006400809096972d2c3be4b7796ee1df2650c3411879327e59a87ae993b246c47f86a491d70f4c64d48e991d623a2576caed0da5326e1aa8414993327f439d8764992f1cec33089fc992b0b9c1cc4c9387421032648c0f9026d323e3798764991b166458d4c8b87b62792644c0b30162043c1ad8134990f24b43be4c8585da0e5a641c3d30f751f7e23887de98fb036463e4c81823a04142c74c7f821e2d0a63ec43b0afd31ee0f88afc98f331a419d833d0f1a169c4ec43678b4e0d9a63bc72b0f5d31d62248c710ec931ce39487ae98e31bcc3404c6f8b461e3a636c0e5061931ae4a788fd925e23f2634c1f106122d4457f4c6787a61ed2632c0b30162318e087835302692c8e05a80b3164530a61aa8c2898c30d4c0964c5f803a007c33a4c078f062f1605a80b30676301a496cbc5125931760f8831097e707c459f4b9d88e212b2477c3430f051f8605b80b50e761c243b247df8e521a92095c3590669040e08189d90b4e040c4ec87e1140227f43f4810313b22e744f6812b0cb616944f48aff11de1f7c4958bf2973b2e74502812b0cb616cc2d68a0113ea2fcc49587df11de1a0c623c6f30f392fce3be87c7185228225cec65b0dea2e744f685b30b5a28044fa87c918a92e762f887e18b4227d2081c7e90cee040c3f08c47173a2fcc5004c5b86ca1e2a62cc5f113d9315e0d3864297e702d405984170f0e2fca5cec9fd0cb602d40598683082e23bc19d8b9c98ab2f943414c5395be1a0a623c1030f412ace3b88ab30f0530ce3f489fd17ff196c34147e182061bcc4fe86f50f3e2812081c9fd0fc21bd450283cb020628041d080d90fd227841a08b1506211f860818a01074203643f489fd0cb61f844f0834117fe0c423f0c3a113fa196c18b868311e21f844a083cb18650c4e60c844911a5040e08b806f12ca166408180ff0626007400f80cf0cee19d43bc4c2f8e921d9a604c72b0d49))) (q (ReplayFast.packedGroup 6 0x26244fc87af0e2a36f63958a929b771ecc3d787310dee1be41d28db987ae0f545654db78eea0cca6dac33f0f0136ce38a8a809b5b27744b68dac9b632644500871515352b1e56382c69b5f04fc55f4dad8e2a28c26d5c5b31b1d36a650d89d912d21c526d3c2db0bc6177c3f883a3061e338c05d833d01d1369616281a50829368e4cc8a090e2a2a7a6d0c0af0156190a6cfc7090f3936764f8801b002e006446e4d9b92fe26ec4f78a2b150607c419f87811b2224aa6ccc2db118d363e1b6878c8283363c0a0435b86b61e2a6cbc6f9127d1c563ce87a1079e1c526cac2ef0449364e0d487db1061364616d8bb9118e0c34671865d0cbe039c06f83a30f9a17bc3f8422b84561eca6c7cba3156d36365de85ef1595362e13086ec9b132a342f08a829b0f18cc31a801a9b0b147429384b29b0709bc5664d8181f60f2418f4d7f8686012c1194d7d952217845434d7b832a06f26bcc71d00fe119434f4d7784de34f43754d759a7a1ba26b9c0a30a461bc414682709ae3011c021858e98a319846284d6f951617845404d699ad235b654f86f5153135ae0cd81589ad32a7c6b08a989acf040c4fc4d658cb21bd43404d639246245c6b0c65b0d01357e2ac8d5d88ba15e2479c03311e5356e01980310641349633982e90ef1341e31b8485033e163a4eac55d0ce21de24e8c45f0959273605880589393156c335845d09b61604374828d0bb21c4455349c19512178453f494b9382252a4dac03508ba26d24e2c113066527063cd83a7137b29042f08a3e937323742f0892e9343007417589a0936b010c0228336936301ec0ac49ad8ef215f42bc82d9019a036422e830b05de24724d4c69f12b3074c4ac49a583e22c124d0c0f3133f0c8418f8293041d26560be87fc92cb156c26d84d308d215e24aec4db08710a36374828d0de12566144820c9297294c2f08a50927f07bc57e402392fa008a49bc995126d24be4c2892e924f2644493492593322492491c98d124524864bc8920923b25c448e491b92d2246a48bc989122d243e4b6890e91c725d447148dd9302237222cc3db08b102964b280a491af259446b48cd92c62332020c02f008100de4ad80369117009444549398066349202cc02f00b10156017805480af00bc02b404f8152013a026c0a9009901460548050809f00e4027404d80720132028c03900a102964ae80a48037006c05240198032029200bc0170149008e4dc8022926f2744011492f9382008a493c9cd004524964ea8022924727240114921936a008a48ec9ad0045246e4d28022922f2714011490f9352008a471c9b1004523764de802291af268401148cd933e008a04dc09b0045026604c8022808f011c0114045808a008a020c041004500de01b802291172564011409d813a008a021c043004501b6445806c801f222c007409191c602423ecc8e30fb1230647188c0916f238c45b47f7922e1fda3edc9170fb51f5e48b87d6916b245c45a48a3922e228a41ac92710691f4e49387d290eb249c43a483f924e20fa40ac92710292036493880c8fdf249c3f7488f9272223a465c939121d232649c88dc916324e445848559272215241ec9391079202e49c880a907324dc41c4885926e2212429c93710a5210e49b8842918b24bc46248c7927e341a215c93f0855201649f8804917724fc46b487b927e21ea446c94b117520ce4a588328ff7252c3fd4803911a200a440c88d1101208644688208a2f246c28b41cf9236073a3b8c9250ee123164908770917724743b8489192461dc22abc8cb0aad223e4638556907323142ab4837919a155a41ac8c90aad145e45d8516885722442154833911e10aa0e7c837039d201641a81ce900720e40e747fb9066073a048c80501211fde401809080db1fec03647f58fea01b23edc7f700d9003e3ed800e8fb31f6400747d78fae003a3e9c7d3001d2bce3398af299e7196c6794ced8cb233b26acc78115191f2e01587ca9a1b19646864d458cd63512357c6610d5d2e3635c8b8c9a130d4c68442c7815a0b1a0d4c0ab035106ae05581aa81d300a407440eb805203aa0fac02b03e907de01581f6820f00ec083421b807a086a23dc03f08f5113e016844e889b00b4226404f804e013a026c027009914de05785368a6b02bc29a4051804e0142637c6b718dd34961448d249913169c6444bdd808e2f72242c047090911ae01a846a80b3010402c4549816e152207ec03101f903fe01880fe820300c408040558082015202bc04100ad06f605981bc95d7011c5754467806a119a112c045044911b601a846c88d300d4234446f806a11ba109c0330425083e019820e842300cc108420d8066083268ac0b31a2933be27c8cee97fb00d45fe47cb8cb2198c332800f03ee1f2c49b883a8e8b0f6c3a24d5780a604d26aac4d90ba12c9e0dd8654923f24fc48f8b269aa706e420b4d518a5614743b34d4f8ec2147c3b44d4d89b214b2485c91b121524f649e87809a9730346224d4980a604da69cc207049521a64978868920f24fc48347ff82da10423f9c5f70e6202443ff89390fe634e437e86fb00d9351e22b84389a8b1c4437484f90d3124f649e892a9a87066c1cc4d418a8a194269fc0db023534f6385870d00fd1ff63fe80909a770a341394451892e126420d84509a731e6c1d783ad0bea01b269bc60f0f65) (q (ReplayFast.packedGroup 6 0x2e5a410c9bb12fe1f3c0f382db067a0394186882110da168c5d78a610096041c08e4dbb87aa1ec43998dd2904327bc4dd897f0f1216342c586b7020a11c4530804b1bde1aac08e8821120527c64f886091b7607c416d833d01ca0c346d9c86516a7196444649f18c120b6c3b581f10ade15b44f88a150b4e1e3419d8b5296a32d4418649f183e20cf45a949819ba226044f88c771b6537462ee87af13da25f439586078e2a29d22efc5df14ee177454145df929e177c3048a6f0c0e29fc358881b0f12169c2d18a1514c2039431e8bf08bbf177c537860714fe37446e9cddf150137464f789bb12fe253c43482db172e169c50a833d01ca0c3418581e703da0e942f787f11baa373e2a785510f99181e4f8898105b6181c32d8db29b7728546d8c5a71b1d181e0f8894f11e2253446386070b462bfc530460790d223c43c6833b0d0a15c418645df8c0e177c2ee8a731bbe29d22efcb1b0b4e168c2ef833b067a1e2c3588a188bbf17744a7886905b62c9452f8dd5136e254c4748da1129a21ec4a788fd0bbd181e303833b067a1e342d385dd1425181e0f8894f10d2338c1d08659129e23c43034dad821e04c26d4ca2b0bba28a22f1c0e51415073e2ac81cf0bc62a444df8a8f130627cc4c289f5145a29f45448a4103e20b6c6468a8d067e1dfc495893117662ee45c98ce3074a0e8c38a8a8b0cb6368c63e86830c22184c2cd85970dee285c53187f50fe235fc6fe829d0ff9178e2f18d079ba22922651cdf7118e2ef62aa87d28bc7341c0e78ca31b5a36c46e78dbb03e20cfc16d877f12562ee449988e9175e24a45a68931172615643d983d307ae0f546d48a850bc6374a595c685156e13cc56445e39406273c19f82db06120e84595856b0b36165c50f8a6b009635fc1628413034a2ef43218ab70ffa178a6e9cbb9061a03642be4da983e20cfc5dc830907420c342ac8e050b36165c6d08dd31b52012c6bf80db045e0b1401e8413034a2ef408f8801102a041a702cbb9061a03645d9857f087631243444e03976607c432c8c7b0d0a13cc6d08e018e0a01b448a4dcf952e27e44c48715152536ee304898113e236cc5424db19b7632346d84dad994636b451a4ca39a0e328c5158dcf1bff32345194dfd8cb60b6c4638df70aaa1f4c0f5880584aa2012651cd07039e328c5428a970c12264c50189cf1b4636ee6468aa09b4707c432d833f0efe24ac4948bb317722d343418dbb19c5328e16d85591b46328c302860914fe2a0c32d81f10b32162c3c68471067631f447d8c089947328c4a68c769b7f0b543b24ca39b4636fc651833b171e3722651c1f10cb62ecc34186f31772328c6714dbf94fe2a542cc8dbf0f12253c4a688fd10f637f435e8a649bfb27dc4e1898705b6177c6ea4dfb90721fc26fcc9f90e41368e19f877f12562ee45d98da3067e0b6c32d81f10d060c243798ca29b4727e44c487209a0f073c5258aa51a0e32345514c7d97662ee43428c7d0619341e16d8a99146e07c419f877f12562ecc5dc83091b460e8432d860798921a0a0e7cde31a0e181c5488a8f145a29f45208ddf0c22184c5458a8d067e27cc4c189bf039d32be2ac859b0c17043c2c646079a0e18146f186070c12183c3068a2b147e2a14541833f1bbe2a0430585970e561984657877e8c17377c540833f14c21e04495893112662b645d78bb905b627bc4dd897f0e56198462886a5118e086410b847108ea20043e980c5017e32b4186859b0452047450a46079a0e378c5518aa5150e292c6ef86070c162a7c51b833f140e274c4cb81cf8f0224ac0e789309bef199c6fac553118d073e56c82db0cc2231c2aa85531bde1a9c39788010fa609540f381ce9bdf086410b8ab89a0f341c6f5cdcd154937960d387fd1125341e6f18d07151e28b45468a411bbe0cfc5458dc38e56327a683cde31b8629244e78a03146a2a8419f877f125624c44948933177222ac5a68baf0f661ebc5ed83d707aa1cac3fe8ab7153a19ac3838cb91326280c54286770ab215ac5358de5143e166c087858f0b1a357c2938d069bcb224c19f804b1bc9370e6e88dc31bde37aa6f8c5591be9177e2a985550cc21cac16d8c510d4a086410b84770fa604f43e6880107ae0e041d283a30bbe1fc26f5c7af0e521cac38c8ca90ebe37c44798dea9b87370c6f7c95311d2253443d894f175223f416d85590efa28cc5418db10e5619846ea8c510d4a086410b8def1beb118c6f9c5970af137be2a9898f139615543e98da105b629a438c8477100204f41eb8ca30701370e3d987af17b60f5c1ea87290e561acc6e18dd30efa24ac4988933177222ac5d788e91bde377c5184def867e2cac6f74df18cd626343904def995215646f78acf0e4137be6d086770ad6166c6ef8da91502271c02588010ffa2adc44b8de59bca178e29985e29bdb1c643af4deb89fe37a65b087a69bcf043c1994da7874607b418445e39016178c3208ac9023e07b46d34de58bbe11426f1c599172d04f62aa8553027a2ae26f0c8af0fe1377e387879c9bbb1ac434d4ddb86da1e4a6ecc6b1165d375e1aa87929bab198439588c7129a1eba6e9ca6712f227a438a4dd192e227843904dcf8e5632ca6e6ca0913321c826e5c8530f9a199c12c4dc9940226443904dc7918e304a6e2c72b1501370e3d7872b1b6137063308a929b7f) (ReplayFast.packedGroup 6 0x381605480ad0465380e15082ab045937f61538aca9b9700ac0f881ed1b961e044948b4d1baa37e46d3cda713021eb41eb83d517b636426fcc95b133a1c944e149818f0224a45a687b30c1a183c3d881ed0056260439b8ab69bab258c053872513ed372e4c88a010e4a2a523d1c7a30baa0e8409c83809b4f1e044948b4d0f5e1ec4307860d07aa36464c08ab699132ee45d982db03e2177c6c84ae588761a7a475c98110590f3e21083cf067a23ac6d4872091d732244ec44898912190a1e7c421079e2b943ce88eb1b4e10826e2c4490d112b960f8879d11d732ec6618720879f10841e786051b8a372c3d888eb1b4e2cbc5728dd38d6226226d3c79d0de6369c4358ad118f5372e4a788691b4d37161e78605084207c46e287b111d61e7465d8ae49b8b10840f883cf0c0a0b6c4a6887b0f3a32ec39087a10ac20e842ea813911d60e02572c561154d0f3e21087af129e21a41e78ae51b4d36a66d8896895cb0f5c3d7808b010e02044a78869104223fc16d8b25129a21ec0f387a107420c2c1bf80df0bde15bc3f88dcb11890f3e21087af129e21a457288eb079e369e6718c2387421e821e7c1f10f3a1e841e78da695cb16f421087af129e253443d886911fe0b6c59287a10742338c185838103e2079c06f8143104e0f3c572899d13f21f4c3ce8c230e1e27f2572cae503ce07c40f2894f10d20b6c592803512b626243e9854f118a36a432b869e9b5307c46d3c71719771c644c44c238a9e199c4624ba58ce6099437548ff85b60e94073830a884325b45d2422b839e08ac6118421154913a600d8017008910862108a7911fe1834307860509d21ca453c855b0e562a74335877905de0bc449b84db19753446025823089d328d45508a79067e1e044958bb9112a24a45a6893115b221ec2de89931406273c16d87b107aa2adc6578a1f09d20c2418581e701b603846d987cf0cce231c21286a489d329e46578a1f1406273c3d883d5156e28d45508bb9112a241c19f855b13260b6c2de83a506e62b24688830d01b613a454e866b0ef20bbc178893708321f3c4478665118d13a627486671b4d34462ad81e51a222a74335877905de0bc449b845d0a653446483866109d31b4c27486d891ff18343078605146a2a8419f878112562ee444a8bb31326280c4e782db152e07c46cd83a5165624a45a689311726280c4e787b107aa1ff43ee885d114a32bc1638a1f1afe23fa210ca351542344454b8a79146a0cfc3c08929169a1ecc1ea83d70f5e24ac5dc8895126623a449888ab10f616f450189cf05b636a421083090616079c0b4872b1b6636ee5ed8ab69b672e8c42a8259070a02f40a144218f660f541eb83a5084136a6394855b03ca0c3406c872b153a19ac4ac86eb0d2e16026d1c215045910863d78bdb1326280c4e785bd156e1ff4564882b0e562a7433584210a671c1c34f442194f210ec231842114d606a42998d1380961262688caa1067e1e044958bb9112a24cc47489931406273c6cd8da3074a380a611cc230e452cae0f8865918f61cdc5954c238ab633946118d13067e3442689cc230f420e843ce8d131b361c642ad8ce51bf1366e0f88b7119c5344e2ad8ce51a2328043904cf583e21a22611c55b19ca2e964ee87208457073c1158c8d14f1180e6ec8a968843264c501864309da01b4470860284570dc41158a09084229ea115c22b0e452b9e1538ba4954f1e843ce8d110ba91c8e4be89ed0e4108ae16d83710ab61e843ce8297084201cc67d822b154e308a210c7a10f3a0a5c2ad8ce51a261084387872300fe05c40bb85d90b02113e2918cee88431e843ce82970ab63394689842102ee01fc57385d9019635aa210c2970ab633942be85810b5e1404234807f085e33d2115c297074233942cc8cfb0af21e3406c81770a020cec03f830b11d608aa0e7c1cf084228f452085dd147d10860e78421151e28b42278a8d067e2dc45388d9b14f9369e33487cf1b4e2ada6cdca2d112a27cc4c189bf152217942f48ac91b6a24a46cd8b4d0c22184c6cf8ab71516369e1ea87330f61366e4f989bf152224a45a687b30f5e367c1eb83d515161cc455b444f839e10845388a7d0a9a28b45478a9105b6181c2278d9b1512374450b80e51b4e21944468d9f0cc22a2a6d3c2db06160e9430986110bca17044f98983137e0b6c186830b03da0e845648307156e2a2c1ea82530e660e1c3d8888112a9366e51682db1b6607c430382db061a03944f8cdb1142d181e19d833d0f1a169c50b444f93ea2a3c4c282db1baa1c545454421839e108453d85dd150d10860e78da908420cfc22786090c1e1834537897f137627bc542860714fe1e04495892917722d346dd8ab7112a26062f985ef1591225619f882185b6369a227cda9067e113c3c08929169a1ebc2ee860714fe2a146ef8dc48c0f0cfc3c0892b17722ecc3bd82db03e2366c2efc30d0ae31dac2b88684889f36a419f8a790f0224a45a687af0bbe113c53945df9bbe1cac53a444f936e27ac4bd897d13da368c3034421884229e42ee8a848843177c4c086090c1e1834537897f137627bc54189f114fe36ec55b88010ffa225440a8dd1142a2084072833d05b618f42f985ef0fe20e8c0f6831110ca21b44468b59175e15d45f88421089d2086306860f0c1218142a5876b0a9e15444104dd18b4e)))) (q (q (ReplayFast.packedGroup 6 0x208459283d507ae17dc3cd85f51c321fc456487db10a620b440781a901d2001405f87fd118a1834454838510fe22044748955177522a63658258804f16f443e8941129e22a4435886510da2e4c5d788e7004e00ec01c89b7023a1a8e06c8cfa804f00042fa83a70f3617dc2de8d3f0d450006014802700020472351c7af0b7a2f6c1ea83d70fee2adc41486a29a7f0f541eb82db0c1a18f43fb8ab7179220a440b8ac904fa0e140a18dd51a7d239e47389b5936e36ac4d148e78b7a22a44358b9310ca25042fa83a70f3617dc4a7887d07aa0f5c6ac89b511ce1ebc70e86a31b56259a351c5f5074e1e6c2fb83d705b62b240f6827d04fe0e140a180c7111a1a8c1164e1d9b62284a4dac3d507ae0b6c1d386050c1a2adc4da8e1d1b62259a4dace13142522a64a083a705b62c941858b3301b233ec4db4473936a25044348ba9115211ca713c4630d41389608781329c471cc412c44738bee17d423949b58bee17d470f89b510d222a45d484728927156c2be44739c3e0b6c5928821074e0c2c06c8ac9134a0f541eb878114ee272c54a855b156e15f42c0843b08c629a42988e2101b6012c6ae84730925388653b859b1439387e16d83a713fe27ac6cd855b13ee36ee05480af0f0224ac4988bb911560c2c06c85810876118c4e4c49913cd26d616d89b5139200a40138001164a21b45d7811c939326d44a7887d0bea0e9c3cd85f707aa0f5c2de82db139200ec003803913961e04495893317722ebc4108e19023e1fe41c2863d10b61ebc3648258939316f4599886f126a253c43e83a70f361bcc2fa85f707aa0f5c1b8878114ee26442ad8e1f0f5e1ca43f98a9b1b7609e43808a950cd627243bc86eb05de0bc404d82709b77253c1ea83d7159236ea70fc3d507ae0b6c1d386050c1a2adc70ecac904fa0e1409c8b729667253c43e85f50bee0f541eb82db074e338c4108e1903ce2b243fc8385156e216c30682590fe61eba4dac5f50bee26d450e89a312ce0f541eb8b329c372dc45924e1588c615e26aecce310422fd60f38abe96671e044958bb910422b2455b860d11cd26d61e983a70ac22ccc5fa89cb136e366c1a9859b021e270c19982ef05e226d42bc4b33931e25ec6cd859b06a6043c4c383331aba2cca5fac5bd17ea385270cc2db10420c2c3ed80bd1c2f20a40a14e1587ae0f542fb8d590ac2253c43e83a70f361bcc2fa83d30b7a0b6c1b8810f1c2a1ebc47387290fe62b24410827d0e0221944378385111a24d40a186570f0202e453b899115362a542cd83530dd627246b881d9066d2fd62fa83a70f3617dc5fa4c01801600342ab4bf590fa0f541eb82db1ab238544738ac904fa30041c248e7929e239c4168bf5156d38561ea83d70c0a18346578ab714ee2b24705cb71112935664a788e71052208c3fb882b0c1a2fd628581a90c85181e0e7860711d717c45484607839e2fd42f88a2d11d6356430382db074e38543d98e0b129d385616d83a7030e0e0443e8e0b90d20c2c4d280e51512374450b4d5991d628b42de8d590c0e27cc4c182db074e1cdc70587b09ab323ac51689f3130626fc2de860705b60e9c6ac8ba71c17253c4a6886910f623fc41083810bf2382c41187f09ab30b6c1d387f70ffa20a46ac879b0bf217ec3f88b07904209f458388649ab30b6c4a0893b10d221e4705838091d728b416d83a7151a0cfc6cd8a891ab224ac4948b6b10f62d343cd837f0f621bcc364824d0e5223ac3758a8a9c2715842d3860a9c170b6c47f830b01be050a5fac1cf07ae382c2f88a2d0c0e2fd2708c65918d12fd651682db074e36c450b80e5061621bc4a3879b0bf217ec1d382db061621b45d7835513e6260c6ec8a890e022b2441681ab17e2298c5fa87918d7a1e42707c6ff157d382e7058e0d8be228b2705c3d507ae16f42f889bf130627cc546833f0f02382619f82db074e24ac4948b6b177221ec3cd889519c623fc18584f503ce037c2b787f10fea1f4c446882310a6199c0a182590709073e0e78d069c0f112424a4df98cb22bfa6c6c27d0709322632f865d0f9d073e0e7822b84562a3a475c66b0c071cac54543cf89e215d2115c9f5130a1c820e7c1cf04560f3c51a8aa511d6287c6448aa10c0636326d2c54f0aa21f3a6c6c0e505b60cf46448aa11b1a0c2c4368baf10ca2d344358b931b4a1ecc30285610c7a2fc408d8a6b020a168c2c64dd58182041a6d2c3d306aa0cf459786bd14d6012c5f88da5046537364368baf10d622ac072804b0892372e5f88641093136363018d8c9b4f19ac34d4d8d867a039416d830d10da2ebc4358b9307420cf41aa878d0b4629ac0258bf10466069416284169913039419e89931406273c16d8c1d125624a45dc8b4d1042369c186498183b209c2475ca3511d60cfc4c0460383e2180a475ca3511d626066d88aa091d7264c501878112562ee441089cf022e260470383d507ae24a45a6893311d223fc47549818f0224ac5dc882111fe24cc4748929169a36344c043cf8456073c6e6842119120f3c19f8dc899130f3c16d84211b9637243c0892b126224a44998bb917262d344748b2511fe208418680e5191237546fc8e071b1b0f5c1ea88eb91d606a46c64e0785b61e044958bb910422c944948b4d12622e4c3d887b30c1e18347018d9099130b6c5dc8b251c0a322401c803d045d) (q (ReplayFast.packedGroup 6 0x2c1c3d946cf8bc227bc4dd897f0bee05ec2b589a514fe374450a8bbb0f6625345b586ce8c0f05ec64685e10c0d25562ac857e8d470d4c6f34607950630344f789bb12fe2dc46058b32830717c4537417b8be234c2004c607001228dc53d817b067e0cf44aa8aa282f7181c0048a7b0ab628dc54885bd039e1a8c0bd40c1830603040a1417b82f62a8c1aa8bed0f1925566d58a2082f72dc41d382db061603644108a7b1b362a642fb8a07132e17d460585810fea21f4231880d07021e045368e19017a24cc0c1817b01d22ebc025811e8d47181c0048a91039e29ec51b855b12aa2a8c1d386a310d621b456888ab175e29ec6d58a2117da2f0a637c2a9053e08c25e4c18902fe047a5e1c57d0af22f0c06c843b14da012c6e54bc38af210ec70a8bf315311a8e16d86a306152bde0c28e1892ab30341d385f70f3617d45b883a714f6366c54c82db181621f450389d3132e338c410830b03ce1fd43fc80d9101a216c2c0843b08c61e04536892b126222ac47380e91aba012c24a8427084a231a473c0bd017e0e1446382a51151002630385bd039e00244738a2c92a721a443e48e794e2239c19f833d151a36ac50b48e794e227cc4c188e7151a0d54597878d1b5616bc50b8a63009625144a08869134a1ac4544494585b60e9c3cd84f50fca237c0b281691a6a2f0c09048df8bfa1f6c46f47e583da208413f87e50465239e60683a713e6260c16d879b0c76206e0b486b796e20c2a31dc4f50bfa23840368821004f21bc49a8b028013181c2de81cf004e0024514855b0c760cec35b87b3129e2ea43be881a90b3006448746b786761adc40dcb8f14651ade1a081a9141518ee4b589db05b60e9c2fb863b0f66253c4a6886916d621ec671830b07020dfc13d81c3017a17d43fa87f90fb620fc42d882903ee050c622808b04b118ee2fb89a713b60b6c1d3860f0c1a18ec4a0893b10d221e45a6830b07020dfc3d880bd15cd18ee306860f0c0a17dc4d3896b13b60b6c1d3879b0bea18ec35b87811466166467d8ce70af232b406c843b08e2126c1858a2710d622ac24846b785b624ac4948bb910f62d34671837f0f620a0c6fe40098d6e002419d833f067a323450e8a011322156c65784730c5a18a41f18cfe902b006449342a7991a06a450e40098d6e16f416d83a70bee00243678941127621a443c8b4d19c62084185838106fe1ec43d981e7017a0a9c30781431052216439582588d9f17dc16d83a70f3617d44aa88150f66253c4a68953103621a443d88e9164a0c2c1c080bd1b422b2436787f4902b18f430282db074e251440a80a9195e33ec57b89d701b2041467e811e902b18f43078605074e1e6c4aa85f50bee0b6c58387db000a00ec01c8829195e050c4d18381023e206c43e46cf9c3222fc4068bc8801316f416d83a711ce250449d881b10d221e45a68b2519c62084185838106fe1ec43d981e7017a0a9c3078143104e20a4406881510b203a408382590d9e231441a8009177602ac054811e91cf16f416d83a70f3617d44aa8e1f11ce1ecc4a7894d12a6206c434887b11d22c94185838115921f6c05e8e19117e203c5e4c08d030605ec0748643023e012c29a48e7874e181431e88e7128b2f24657896691cf12ec583878113951ade4a288e7136e27ac4bd85bd05b60e9c70e85f717761ecc4a7894d103621a443d89a507020d5453985f51c321e2c0c1817b023e1adc0258a5e9777183430782db074e2c1c4a0893b10d221e45a6830b07020dfc3d880db15cd2c1e306860f05b60e9c3cd85f512aa2b243fc8ab712262c1c3d8894f129a21a443d8e1907012c1e16d83a70e660a9c1bf870310fa21a44d2495585b62c1a4a2c9eb12f616f453b833f0f0212ee16d83a7125624a45dc887b169a17dc1c087b30bea183c70c40278c0e073c0138a291bfe16f425d833b06820f4c5148a0b0ab625b4239c59b08e512ee4d3896b13b60f541eb82db074e12ec3c0892b125224cc5b58bb910f62d345d785f70f36338c18585f50506036c69f87db0fe21fe43d7882910a6244c3f981430e060e140f582588977269c4b589db074e1e04495892912662dac5dc8b4d11d217dc3cd8ce30bea0a0c36640278c0e073c25d8c8d004e239e19e8e1c8d9b2b244738ab68d531c0428bcdd914e512ee0e78607004e0f4c19e833f1c420cfc53b855b067a28744c8833b08e7043c1998b43066e0bbc1788579085a01120d4c605195d009e2398027191a27aa013c3d30b7a009c40d884d035212ec01d8039007a047c1aa81a5082a0b1411844bb874e0b6c434830b01b634d467181e710422c941ea83d70a2e250c49d890b10f22d3425d87af0bea38643f8838510a6388c3fe44bb87aa0f5c16d83a70c1a1eb44008ab70fa62b246d984bb0df6199c3684517874e0b6c434830b01b634d44d2882119c62c941ea83d70f3617d470c87f10ff235743fe89130c1a145c1c2888112aa1ebc3f987028a2f21a45928d350bea1fc43fe860d10a61f6c40b81e711fa206c4548259118a1fcc36684250f5e041c4a885170c82047c11486a890ff0d5463741a98b7a26d42fb81a9128a23a449d8b4d10f221a441082db164a0f541eb887f11cf183428585f51b26190a43fc3a710d2338c0f382db061620843fb8ab7101e36cc07480bf0cc223120d4c3a710d2338c0f382db0616) (ReplayFast.packedGroup 6 0x39ac2d08a1e879f0f3c6e44b53867a30144328b530ed631a42ce8a6893932bfc53443cf87420b6c19f8db51b3624ac5dc830b079e039468185a11431232605780a913910f3e1d0833f1b36340c2ca8a7286eb025c04a8749195108a61e982db0f42273c50189931542386c19f8db5039e24ac498892911a22ee44558ad9169a2f0c2ca8a7901ca0c340f383cf1326280c4e78bdb0e6a1444356859d045229ac24b84950a1638f2182c009060a0dd41e982db06e20cfc46483a11cd637445028a1f00b306ec1a9841505220f440bb8655026e151c02c4dd185b60cfc1d08e6b1b36340c7218a191ba206ec738c5450ca937465b0802f006225a46c9c1bb06a604da464c33f07a60b6c4648d9b1cd6386c58c88d99c8e2862464c33f074a0e8c3d08db5125624a449988d117722d345d783d31c36039416d830d03ce23243d786050c96193c2a381a517e229aa464c9931406273c39a83cf9b7226b46d283ce8bff1c740dc85fe860b0c141bac99114021c84550430580120dd418287238e4629e2182c33f060a366c7378a970efe280c4e78605067e0f541eb82db0c7224ac4998bb9175e0c2c06c8493150a18443fb881710621564657857f143e118c5e18d9314d50c1619f83d507ae0f4c16d83a1074a0e8c46488d9060a07c43bf892b12622ee45c9830d1c0a1e8470d80db05b62ee418680d909262a1430889ad1912156463e43058742232419f86390f42280c5028a971c36045c02a837d14d6012c3bf8931125224cc5c988ab169a2ebc71b87f7012220c443181ab058e04841828d7e86eb0dd4392c963014e1c845014375867e00241ba8d9b1ba229e44f6897d0e4a29ca737ce451c861c8270dce47143d37466da833f05b624ac5dc8d7d86160364720437d8a8e0df21bac2db0742232446c8dd106e9236619f8e1a91931e844e745ff88261d6c32a43759b6a253c46c837306ea0e8c1d283d705b624a42ff88c9135a36e46be876b0aaa154c3e781e71bde1fea464c94f17b517fe3d783a50c721cd44d688c90bfd39b6409882d020e06ac08d4e6b81ca307456ecadd061539a60e1827b04b1399e5d8811a9ccb071c0fb4e6381ca0472730c8df0c2236e2364c87d129e0dfc36487b08c7724ac5b583a70f3613d45dc833f184e0f5c1ea8db90c22382431d4dad837636b272fc3d507ae36d42f38e089cbb17ac2f68db8910322044a34dad86a636b272dc57516b21dc2403c1bb0c9d1856403861496ab2d542ba4e59905a06aa72bc6230c3e13a272acad111212fde2ca855917ee39042c68e53822603f2728c039007a270c0f8822e9c9f03945f84e4d816602dc3284e4b9c0a07c44fb4e499426391e0dd83530821391601880350b0625f2721c0b3016e1952720c5590af9364e0d58d929c7f06ec2d08c629c7b13ac6dc4e3b846608bc14e82c69c7301b44614e378a16144424b4e3583920962698c2ef1a6138ce2fb85f50fe138c615082ab046138be59a8af09c5b0b1c13f83a90f3538ae37e879a9c5315842d2860a9c47199410b86a69c4310bc6f9c4f908d122a62ac8df2839b07344544af78ff2216c1d382db15ed387627c85d8980b0cf46024825904a0c2a57bcb0515ee387264ec73508ee32745ed4e1f805200ac1874e1d870a079c12c4e0b867a2f0c4108ac89a7f34fc2e84dff8e0e1a626fec2f10ef137562bc8e1508762fcc54a4dd1975236d26e5c2ef1b6719cc3bc4d9380962fc408f80db020d2b8e1778ae29afb139c2e44d598096125269fc19b0bb134ce27686429747012c5d14d3184460cc267ec16f019603f2613c2db184d2b9e16d830b07020dfc06f818715cd309e1d28d3297db079c1864bc385b60e9461349bd8ac2182a1c1c33f0f022b7447f41cf867e382a004c1cf00120e0c4de4bbb87521e6c13e837e935b0f5c1ea8ab6870700240e789ad07052e8e2858513092d26b65998c8d14790e0e0048383129e2ea44d64b7186861e024d6c77d148d0e0e0048a47039e292c5998a3d13be26ac4b78a4114462dc41a18781125624c45b58b9307061ecc3d785f707ae0f5439485f5135a2adc56483a90f361bcc38086fd04fe0a0c5218a451afe19ac3758a3b12b21acc34d49ad97b6292a1c1ca2306861e044988b93125621ec5dc8b6b0b7a277c4d5896f0c1e18342fa85f7135a1ec439b8ab717462b241d4879b04fa0dfc1c182e3028526b61a1855b13be26ac4b783d5156e2b241d4879b0e021bf413f8283148629146bf866b1476165c4d64b71941a2ccc51e855b12e206a43d983d306a611ca599c5f1148127c627b85489297278400b801b00322472303c5a30f2117060f7870115f900260e780091afa00240e785c109760cf419f860713e22a32303c009039e05ec64684bb067e073c0048d88897700240e784bb0b8328b42f08a2a8977002416d81cf074e12ec53e86071296219443c85c09297181c4a58b0714e226946f18a88960f179c53e494b94fa2a341d382db0f02239e495892910f617065a683810b821eca303ca7d0c0e0d542f38b8f14e1181e5468027151a181c4a08ba91605181e1d38ce303ce0b6c1858821151a366c53e89f3130626fc1b8894b09ea17b43fc885b12261b3c3038d5d1bee1c0a367c92b1605181e43d88e6897700240e786070bee17844bf89bb13de12ec3c08a830d9e21944378b4d128e))) (q (ReplayFast.packedGroup 6 0xb647164e618d62221a72fce091cc225f272ace5506761e32712c031005e389272ac887002a004c00885a71236392619e86bf12d9221e4438b851c1225f4724886b10da2b445ac8e551cbe25b41ac878f1cc3167c2f889849cbf1dd447989891c1225f44bc844903e21a1472ec76b0ae939567048e5512f93926704897d1c923956072835b12d139263ba88f313120b640178033061a07c44b6836b1c8f0b5c1254e4585da238a71ec2e512e138de35e89209c6b1d040524e2d802a004c00886bf0d7a243c70889789c3f112c2218abe9c37148c2ec4e19806200bc0d7810d025938263bb8599159d37a62ca8e4097ff07cc5ff47138e261c4403f4dd581f20c7a6e8c07b00f21c9a6ddc14f0bb10a8e15181c904ad3636104869a9afb23c44348ca98d0630363b6830892cb156c2498cfd12ca17625a9c4e508992bee72a868095ef08243898711063a0c840bb807e957b27d400c8017125d251e0f58abc928b0eb446cc7010f35230632f82dd118d22661a7833090bb00fc564863a8d270d7c5c4463b8a22063455b45ff81b60b7c18543839b022bea0e7c6930d2a140a02cc33d05b6151c02c85ff01ca0e0c0f881cf06190e0e1c18a948bff151c19e81cf0bfe0e8467181f11cde2a5a0e7c1cf10c917fe2a387a10bfd01662a38e430d6612d401a846100b217fe55083839b6a24a40e7cb4d0f660306302864a80b31c646f4402799520e9c004802700b203042d08e2c8183030454a83a705b62d4c6dd40c1874e386c4c389c313ee397c6dd81ce80b3016406085a114390df600c801b008503064ff898f074e0f5c16d8639067a0df40728c0510ca21b44378879175e251c3cd85e70bf217ec2ce8a6900962fc408e81ab105620b44118ac9018236321bec59514ed01661ea83d71b6a01641c181cf8b4216545094059874e36d44958b6b0f361bcc16d8bb91c3e24a45a681cf067e18e473588990a8e16a4359875f13d626dc394863b0f5d009e013800906e232a43ca85ff1c860e9c1e9837d00b238b21bec0271952002442e8dd4804f00241b88ca90f2a17fc72183d306fa009c02c8a1c804f32a457b833f06fa00241b88ca90f2a17fc1e988c1139a009c46c4137837604da46cca1306a606ec20a813705222512013c33f004e23624a2c17707a123661d3833f1af9230600483a705b6151c71a894110d20c2c06c87e5164e284a3f2c4630b050df60048ca91c860e9c16d8117067a01541be8e6b01ca3014436886f175e251c3f285e714d22a0c5f881a50c2e193a1bec0090bfe23041be46118c222f6a1bece43022e015453b837d11b123060048ca90c72230444c48d98ab215f42bc817701fa03242c6858f0c3e2f7244cc899039e25ec4a248c18012390c08b8055067a30343f2c3a700121e6c3798dd08bff32a400485ff11821f941e98e4707aa0f5c6da838391b216dc1c148d99256179c16d83a71772387c4d189d71c111f961d383d705b618e419e8e6b01ca301443789470f3616743f248c18bfe32a41d383d30012230446c885d874e0f5416d833d1cd630144c789cb13fe2a54432886f10ba2d344a385470f3617e42fd87010c9636e43028bda918317fc1e980091182391c6548af79c6e0e0e19f83a707aa0f5c16d8b03125624c40e7838316d62ee443d88ab0f36387c18585e70bf215bc2b988c71192386457b86cb070938de19f8ca9181a38d60048e430a8e0e9c3cd86f30caa06ec02a8dd0918317fc65483a707ae0b6c0048639022e0cf473580e5180a28044378055128e1e6c3798dd10fcb1f9453445ff9952002446085fe9c5b287450c8e1b867e366a6ddc3a7067a165471e48c187a623042ca8e48918318e42ca8a7712f6073c2ce894491330cf433b83a705b636d40e7892b126224a45b58bb911562d343cd8e1f178613d4716804b11321ebc71b8e1b05b60e9c6da892b17720c2c06c8b6b0f3613d470f89311156073c2c08dbb087636e401f84949133012c5d1872b0e06244c44c88c10a6e1142716c9e7136636e47308bda8bff002465483a707a617fc6ea88d991b239146cd8e469bab32a41d383d5067a38f46ea8e5d10bb0cf41d382db10d621944378b9310f2251c49a879b09ea2c0c4c789ff14d22a5402581f1188a1c0411782331c5a217442f88531592058c71a83849cbb0e9c19e8d7d1c7b29dc6cd8a729bab0cf471e886b10de2b4449a8b030ab2375271ec33d1c7935f616d8d7c8bff002465483d30bfe39247228e47160624ac5dc8e3c9c8f391c50e4e4586760cfc20881bb143938f616d83a71af917fe722833d0bfe21bc49a8e3d0f0229da71ec0091c86045c02a8ca90bfe21bc4a383a70f361bcc6e88935067a18e471e85590afa03641d3886f128e1e6c1eb87e590de24d46da89ff067a21b45d78001009613d45f88165035620b43f28ac8909f14fc4274e3d8f0229a26e8ce430a8e1acc25986550ed21d7c6e8852903660b3c16a8019041917fe0048e43022e015419e8ca9074e0b6c31c8b051c3e208418581e501b217fc4a2857d1c3715644a2c33d14ee27ac4db8a5f00961e044958931125218ec5b588ab169a1ebc4a28ba31cb917fe72183d30a8e1acc25985ff1ba31da43af869b059e14a43358748995300241828228879f16ac58d43058b3e2c6a114c2db00120c1411483a1079e2a8419f859514f2) (q (ReplayFast.packedGroup 6 0x3a8e394866b1d4326343958c2b13313a7e1d083bb19c625d274ec077006200cc1a483209a5b01dc19d833f1a593a6e0c680609d3306cc3264e9786a21ad47234ca3920e258c4ad80250fea1fc442988af05461b6426287d305be328a74ac1cb03820c22283c5070a6d39762248e5d183138d671a87be8a6700d401985329d2717343764e358c4a38d2748c3cd11b925562cd89549d1f09b41cf4bf58a221a920f6c1ed17e93a3601a80310b2a2552745c11b034a193a443c0e5110d3a2635e8e809cf716e473d4825904a1e6a743c6bf1c8d358e4c48015002600444c686f51ac53a1639887fc9d071bfc2788cf49d0300d401785470b3a12d273fc55b0b01220e0728963004a15d40b584f107670ecc3ed88829cfb1664567c559159d39ee1b681369cf32b9c46f4137806200bc09b4e778b7204da73ace4712d90fee19083fb064539ce20e84c49cdf0b3c2094e61806200bc1ff83fb0259397e4dc8ce58ab633921d8c7db11060ec2724c5930b2e121271ec7c90f01383e1f083bb072d34de03b803100660f2c1914d2d9ab625c265dc3b5072d1e361eb8d368cf30e9c49e432b84420f8c19b432784da1baa03bc0770656266419387430e8233dc0524327864e1eea195c0770676005400980110f1a249c16c87770eea00d40198ce512fa0cac49b87c30f0224ac49488d116d62ee4707869f131219e44b6835d06d2247448d8d350bf234b233cc989002a004c008878d124e1f0c19d8781125224ac5dc88d117660b6471e888d197617ec2fc865f0cba0cec16c896312b600943cc87010cf619e43f883090aea1f344b880dd06be25a271ec015002600443c689270f861e044958bb30ed6258c4ad80250bf217ec2b686810d0a1c040f48c409c1f005400980110f1a249c49b87c306761e044948b4d12622b6449582d90eea258c4ad8035004a00cc70789890d3a1c1c35a898d121e3144330872b0d4a086410b88c715e21ebc6d2863a9c1f005400980110f1a249c49b87c306761bcc49e878112562dac0b585f912522ee44688bb305b234b465d890e9a5b0cec4b1895b002a004c012801106ba0da448e891b128a03943f8830d03d6373c446867d0ae932ee16c8e3d19ea07c425dc57306190cae00a801300221e34493807710a21e7448e86f30e321c244c4898d06a239244874077802a004c0088777006a00c403b8581004506561f387bb0f7a1d0c3a08635014901de195899900ee0f9c3dd87bd0e861d043a78d2d014901de3ce81950eea00d4019869f13120cac4cc801300220054172891d0f1a249c03b8075126e12ec19f896d05ae0bb41f383d1081d12ee00a801300221e3449382d912c6256c017802500661e0c495893117662ee456c8309061607c40f581f301be039c4b682d71c8e1b041208979042a112432c86ab0d0211d47074195865626640098011002a0b9448e83a10f3e24dc1d388e307c20fcc3dd87bd08221d040ca80a48657005400980110f1a249c172891d05b21dd401a803309761f0c49b832b121e0cfc65d869f0f3e26241d081f11cab2c541844cbb802a004c008878d124e1bcc384898d1976392619f81f11c8b196c663cb470d050cae00a801300221e3449384bb0f8e26143e1893705ca24743ba8077005e00cc16b8e470d82090435a8979042a2624224865906561e0c495893117662b643408c510d4e1bcc49187290dd6349c15b82708657005400980110f1a249c1a08969065623ce0dd84148977005400980110f1a249c172891d0eea01dc01780331c9224ac4988bb315b212ec19f896d05ae391c36082ed04821ad44bc821504422624224865918a21a9c1388681198e248a25dc01300220054724893115b224ac5d9877500ee00bc01984bb11e61ad416b86c1131209044bc82150892196462886a70d02248c39486f30dd60adc176827091e7004c008801505ca2474724892b17722dac16c8775006a00cc48788f307420c240f889890d3e1bcc38c879b126d23ce0098011002a0b9448e8e49125612ec48788f312662ebc5dc82d9082e0694722891b01ca2fc4186892103e21acc4c44e458026004400a82e5123a392449584bb121e23cc20b87a91c8923ce5dc8b6b17660054009801105b21dd44b1895b006a009401987590d3e26240f88309061a0e8406f80e70ae21e7c49b8945118e230432e87cd0bf21fc225dc01300220054172891d1c9224ac5dc82d90eea00c401788f31312391c48781f106120c341d080e512d212ec0dd8411065a04b225dc015002600443d484bb123939160dd84bb89763912723c02f0066391a724c015002600443c6877d124d314e0f88c530efd38d631380a49c5b1d0c71a478d8f1a38f2704c59f1715374e6e7883b03e9373632e865f0f99221e0f88dcd06191e360088013002a1e3449b8e0912fa1dd46e988f30f121e2c4c485a30b4e0cec48d80e5110e38b41b5896c9c5b25e416c8b5583e22d526e9cdd31b5239247164e378aa2153c4a34e2d8d7a25e4704897d1b5203942248011002600543c68937110e1964623868096ab112457f830d0ed62d52611c0150026004435f8bf3121d221e16c88f710de308c185478d802a004c00888871c6e38244be8e611312112472f8e5505b2005400980110f1a38b46d4836b01ca243c0f8879916a21a22716ce0912fa39844c48e55110e) (ReplayFast.packedGroup 6 0x540098011126e34dc48e8589133208e43c589270f0224ac4948bb9169a04dc48d803512ea0b6c723890f001207c41148059061a16a4072897c806b0054009801104721e2c4938d190b1226643c08929169a04dc4998baf07b61f4422c83bb032e00d468a84108473122c11c86bd132108e62c489991a6e122c68c878512522d3409b853b17e608e41ed89750d82002211cc075037a162400a80110026246c69b891d00ee0cc461189750472008c567c597159d308e1dd841084730b6c0048e6b0472324a5f9c07707ca2b0608a83328b1301dc1f38beb17e6067c199453b9a321e144948b4d026e24cc5d785331312004c00880151a6e247403b803507ca06cc1988411082a0e841dd823912ea366c48740358916167400a80110026246c69b891d0916346403b8031006a14ec19981051c8225f40728e8a8a770f8c052853b0c9500d6302803507a61eca01ac077006a00bc19983310b12187c25680a50c8e0ac420a4137891604dc5604bf380ee0f9c5f583310f760afc7544ac180ee38646f3496999ca008a245c979158225f42458015002600445f9892700ee00c401989691c4a246c6b189991c6e3aac4c285331312112468c87851256234400a8013002203946118575020a15347484e378a6626242248d190f0a24ac4688bb312c6256c00a8013004a00442f889371a6e24740728e5d0aea13d42f9876b1c6e2bfa6b1c07700ea0f9c1998331022a2efc0de87bb082a08e47514bbf87ce2efa4b4c979158225f400a801300222fcc493807712d20ccc082810f123616ec31c8d63177e26626b1c077006200cc7558c238a6626242248d190f0a24cc5d78929169a24ac4688bb312c600940728e5d0aea046c27a876b0aa205fc0b28aff1cda07cc56449698a6626244bc897d0892346400a80130022249c3c28929169a24ac468807507a60f6c1f183e507ce056405289990f66181461189371a6e24744b48af911b925a62a686090aea261407285a112d1308e68c878512562ecc2998015002600446b18b210bce2372560cd1909160054009801117e6249c3c28929169a2b3c2ca898515820f4c1f389990f66182467288dc95832b3c2ca80150022004c75a8d5b00ee01d41998331022a161c0de87bd184624dc672815b08b225d456080089847005400980111cbd2fce24589791a320054009801116b22d5473e802296ab261429989890026004400a8d5b123a3a1c48781f116aa23dc43785f1126e3a7c3d04b598a6626240098011002a356c48e89791cf6246c1e7897d089203945f988f516b215d42a5854d11ba185c2cf858b0c96146c2424bf3802a00440098d5b123a0f3c4be8b558a6626242248c22931b07c45aa876d15fd122e245878b1321122e73a8077006200cc7558d190a6626243c28929169a24c45c9892b176607c45f98afd0a6626240f882f712f21bcc757898d0a66262403b848b042a0cc41e983e713323ade39587b09d5f14cc4c48979044e01dc7578331042a122e686848b045d3abe1ed83e307ca0f9c4ba80a500121cf47574eb58b3638925f9c53317e62622759c43f0cba1a124abc10512ad3abe29f875e9d5b11d424a4e618f0a346600a8013002234640118e61124e0cec6ad891d068225a42cd80150026004468c80231cc2249c19d8d5b123a0d0471289689cc30cec00a80130022356c48e8dab12360cf4743896c9c333ab44c24d198026004400a833b1ab6247403b8e6113320f9c1998e1912360cf44b68d191d5d386619d807707ce0cc470c8eaf1d631eec751c0131d453abe19d807707ce0cc411087bd0f763aa629580a49cc33aa4730899107b625d43d480130022005419d8d5b123a1e2c35f890f067a25a473d80089d53004c00880150676356c48e807706663abc754890e9d5f39844c886bf0676391a754c33d021e25a26adc0771ab539863be8ea9130a3abc4b48929169a398419d801300220054019807700620c6c48e833f12da2f9c756ce1900ea0054009801107a60f9c1ed83e31332056405287b30f62182446e8b210e562632730ceaf12d20cec00a801300223ab448e833f12da3ac4017803307fa398419782409d6301dc6f34ead802a004c0088eac9d5f00540098011068225c4756cd370be224da754c33b00ee00c400a8013002200cc754891b06823aae19089709d5300bc71f41378b6e04da753c5d10a561ba20bfc17f03021eca74bc3531a5b043c3e843cd821e16841e64533802a004c0088dd9124e14cc68189371d2e1f0c4cc83e71a593a9615e82248a6714cc6ec89909d470afc1124ea1842a0ce274ec2df118d34b603b80130f761ef47168743033e328e11283388a67005400980111d2e243c696803500663a7448e877f125624c4494893315b22d345d78ea11c4614cc32b87730cd61a94353898d19461a84359897908ea11dc75183d307ce1ec44cc4ea3842a004c00880151d3a247403b896312b600d4018802506620ce41a981051236012c08e811f01b603946f78023034e15fc2ca89849947241c00a801300221bcc38c8937127a0e9c36883ad075e14342118ca28a67005400980111d2e243c6968e9d123a1dfc4988ad91d42388c4958907006a00cc34f869d0a661bcc38c86b3131a24dc4bc8661127a0e9c35286a70da20eb41d7847508ee328e2738ca29d431ca475185331d41))))) (q (q (q (ReplayFast.packedGroup 6 0x1a04341843b0fd215e44f68c1913d21b0425a4cd99ae2282466c8a010f9227d43108e4c99b335c466c4d75882a0f841e84d718f861f1450089f51ac7167c7214c8b85b6322a6adc5d51b39356605980b1069a04d25f6c2dd17d934f621d86989a6f14d43214d1981f215f2685c6850eda0c32672c7c719c3390c4fa47118e22116c37485290871328e1ed8c9302de2aea649c349063d313616b876098472ac46f9403180620cd2606c26f0ddd2d9e190831d02ee2d9a5fbc2e7063a2fce1de83bf00fd2ef6174866f06420c7434d869d02ee14045b3c29700fd2d862ac85990af117262a98bbc828317240c2816302812d662a68ab296ab151c2d4864a95ef1bfc6264af5959e10440d6807e959f0b54207488587b222143f84acd8a8e1952344c02d00561a22381c06d122a1c0a553c67b181926e62ad8e1b16e526664ec80190036005c48d438382ee03f2067c321019e258a008c011070526460088e5686fb00441be471380221c4a4c6c01115ed26260088aa688e7004423944e9802213a24c2c0111af125f60088d7692f300446c1409b8022026a4bac0111ae90266008809880870044021409d80220272022c011008925c60088d70808f0044023471d80221c724b6c011159925a60088d3c92c70044685471780221c5a4adc01116c11c860088720928f004457a407f802201fa441c4f909b91e8e00888d70e411e460b881588e2b0a24138458980221c52299c44b0886251a0cac6590a66065429d8588832b2bf449f81948b1337bc55b822d04fe2b2229dc2191c061a9a299c1ef032b07a455f40a58022011402182d905b63384471407783d60b74186405987ce00ce1a8833680633a94199402f868203943c1802596ce15d200ac0e508b1004e2da87908023009400a8013002200bc4c28031126e1f243e2899113320d542c4403180220054009802f130a009401889270f8e06544cc40318026004400a8d37123a00bc73e835512fa2aa45978da91d0e25e45aa833d121d00be0128533131200bc00a8013002200cc71f891b006225b41a882d71d0e0164120892712f2088432c8bf3014a187c03b83d307b60f9c4ba89990f8624dc69b8bf7123a25f41a0878305b624ac4638bb310f6152c2a68c1911ba1bcc3d1407780260054008803112da0d445f9802f00660b5c12082211d0e249c0128077126e1f0c4cc8e2d1c6901de0098015002200c44b6835105ae10540d28077066604140178033048208845f980a50c3e3a1c4938e3f123634dc5fb891d12fa0d043c180e51ccd00c600a8011002600bc71f891b004a14cc4c4822712b6249c1a1853b13321f0c01889370f0616542ce8d37125625f44bc891d176603944c6453b8c420f9c29d8e2d0f7d00c600a8011002600bc71f891b068614cc4c4802500621f0c49b87831a6e3904495891d12fa2ecc4688bb903e2039418683110eda1dbc16d8683050a220a4adc59f1d120d545ac879291a71afc3c9479f8096344c28384948c0f1d3432844598892234c4c64239890a164a09bc4491ab101d62a384ac806b012c75640258a66262432c80351a3201d400a801300220d541a4835306a2249c48e891b121e1df4629892b12522ecc5dc8b4d026e009446e823911c60f6c29d815b08b224dc4dc85e71d1a008a29dc0770026027c08a8ca284732664308801500260044487891d004e08e418dc6130f65009600a8013002200d41aa8927069224741a9891b0a6626241a8890f03e2196468c8c530efa24ac4688bb906360094672897d01ca0c34188876f05b6220a012c011002a004c2b08d19006a0d2448e8351121e14cc4c48355124e1964629877d12562ee43798077134a1bd4471892307b60094136873f0a763a4c1cf4025802200540098035069224741a8890f0a6626241aa89270efa24ac5dc8d19134a238c1ed8077044a009408a83388a770f6c1a883550a6609b439f82cf05861d843b28329093a1b12012c011002a004c01a8349123a0d44487853313120d54493877d12562ee468c89a511c60f6c32c8c53176624c456c813713320d4c48d8933175e24a45a68077044a029419c8505020a00940bf811b023e03940258023159e248209bc3e70a66262400a8013002204dc49b86f51246122e39d87ba804b14cc4c48015002600444938659123a243c62981f112c6256c11c831b004a1a9c3d8821900c10c6e00a801300220a1418880e512d100964b1895b0e6e2adc465872b0a6626240f88b3f09e60094595870505430ebc070831084731ea400a80130022249c2998989121e24744b1895b004a009c5e1889516561ec209bc533131207c463d86f31d3e1e7a01ac077006a26641f383311d6201642454035891600d402cc6c11c8d00d600a80130022243c01a848b1a3214cc4c4807700b21af449387850cb224ac498892916d62ee45a68d5b123a269462988e30de60f6c1988215044a08e415f82b1130a151c3b2405980b224c42458e61026d016601a848b1a3201dc00a80130022016447183db0662085430389271cc224ac4948b6b169a0a8448e82391d022612150c077006200cc1da831a847314cc4c48b9315a2258c01281f11d0625142fb822d0ff2218c16382a1053e2bc202cc48b00b204de303899080b300d429989891a321e044958bb9134a356c4b84035891634642998989005e) (q (ReplayFast.packedGroup 6 0x2bc26b8c6f50cb6311434183a103ca0c726b1c1d1041d356e049806f1ab6007413781589ab7025403888d702ae09c2670c433090933663028c9e99a300740ac43f987f227b42ca8e4298671ca41e98af098630ccc6ca8336985b0f9c3df4c258cb2306260ac0e506212b562b48ad4969f040c2ea877905ce33421fcc3f9140a02dc05980950126025c32886171a391e260698cd105e6235a345c0ff064510d626d85d087f3390c6b18a0107f232842d089d887f3340c3d08c2d1ac628044fc87a107421e743798e430f0624ac5d98bb919521c243f44375969e1ec2085c4490dc5040e1ba868b13f20fe4500878919c21a2c4fc83f91402040c4f6810b140a0dd432b877d12562ecc21a89e917c7311c60c46df864203244b14675868239ac0728be2886b042c502879d0cae1a2c1fc8a0106ea040c3be893115b201cc67280b7016212b423886a50dbe10d408189ed012a024c04b86750ce627f43958a090c562d962ee8d9c8ceb1a2c0858a050e1219d236fc3f91402042c50283750ee6195c2c584710efa24c456c86a50dbe1c2439489fd0e561ee45044b49886a12124d0c0b911ad1e263be892b1766042c502879d0de61c246194103820610ec1fc8a010d1627e40858a0506ea195c3ce86f318291b8e3be8adf0d09040e34589f9021628143b985810af2367c081468b8216281434580b7016a2d92345c68b0dbf042c618464d82ae0e72085c3f914020dd45f28773021619344f685790dbe1e244fc843108761b8c32b86810dea27f433988d7019216323c4c7730af210c404b8e15090a32b2326c6df016602dc085864d18851b8e36f80b3016e042c32689f50ee615f462c46dd8dea1a0a36dcb490f01137e084812c8217024c04a80970ee61b7c039810b0cd619b426f85d11b3a179c4f685950db5042e36f83f914020dd404a8093012e1e24339867111ae1df44958bb913420cec36e894b0dc627b408589d901ca179c6ce8cd913ca0b6c1d3830a82171dcc2d2810b04711b8e04b809501261b744a580710f1219cc10986e30ce2235c36f87730b02032433887731c911b8e4fc837507f228043be893115b224ac5d98657016e02d40588073087632dc3408685094a1bcc0f889dd184a1d8a36ec7890ce219cc46b877300e6356c36e85810b2e32da36ec6df0ee602dc05a80950126025c4f685e71b3a174436e86e30ec933663b98ad4934327e41ba83f914021df44988ad912562ecc338867311ae1dd43b98657016e02d40588cd91342356c19081e518aa1a14379843b0b0227b457f89e90d8212bc3ef87629ab71b7c3b980950126025c06580f30baa27b468ec5e71b39268636f87750ee6025404980971342267c4f680cb0bce356a66cc9f906ea0fe4500877d12622b645c9892b17722ecc49a86710ce6235c05c86c70dbe1dd43b98657012a024c03880971296084c66c86ff0e0234744ee8225067e26940f886850a7610ec6b88803088627b42c080c90669200e4b080a70fea267440182170fa535c65dc83af02d20c42401c99d014e25843fa87f10fa6214c16e825b1005347646b8773016a02c404b824b0d821214089859299b30dd41fc8a010efa24c456c892b176619c433988d701721b7c3b98657133a02d405880a7012a024c4b0809718aa1a0463d81f303d610ec27889dd04820854355841b0f9a1fc42fd85ed13da3674617c581019617523c4c9f907f228041ba865713fa1fa437a8c548dbf0fe45008789141230bc4fc860506ea02dc05a877d125624a45d98b6b169a1ebc3d98bdb0e521cac4fe86df0ec933063ba835106651b7e1e983750eea195c4ce80a712c21bcc36f879b0d021a0c1d0816b050213c41cb8db913c930be1fc8a01141218141ba8cb10cd63302614ce390a692b1645f85348f13025404980970c5618846ce86db8bc227d21fcc3f913f21ac405b80b50ece0fe44fc866b012a025c614874887f30fe42cc878887f31e244f683f90b4627a21fcc7890cae1b6c3f48aff11da167c5a6890513ea0fe43ce8cd887f31e242cf89f513fa19dc1ba865700e201cc379872707f2282439587af0da212dc56246db8f1202dc05a86db0eca1c2461746db8db61e243a5879d185f28142cf8c428db71e2405b80b50b3e27d461786db0ec61c2466c46db816e02d436d8768985f1e242cf89f5016e02d404a80970be228141fc8c2e99cb10c42364ac58ee62b12669c1570bb11e263c486b113f2390c4fa87890ee601cc35e89e9196e15e44f6844919a633662f88a0499a7334c50483750ee6195c3ce8cc30de633b4340847111da2d3468e4cd39c8627d43c4877300e61ac435e8cb70af227b42f883f91409326605b80b50de61bd464c4cb7886211a260dc0b50166306a1baccd9140a1e743848cd9140a0dd45008cb707f2282265bccd9140a0dd450087a9196e27e43ce86f30f4202dc05a8095012e1d243b386bf13ba0e8404a8093012e2c3c1dd8db1129627944ec8c5f85b60cf4678437599b2281462f8cd30cd60dd2669cc5f14121f1c4fa8ce519b2281404a8093012e27e43d0879d10a20e841dd86f30e12252c4f287e919a623dc4378ce30b420d044ec4cd38cae1a0a62fccd9140a340c66c8a050f3a1bcc3d083a10fc2317c66989f90eea1dcc32b80b7016202540498097178a2144707894b13ca0b6c67889dd168e) (ReplayFast.packedGroup 6 0x209434c406f80e627e408186b10d6a28044ee882500de0cec19f834313c22764172810f16ca1a7c0e8803080df01bc4f689e096cb0b94087834d066927b603989f90206209434f8203110a040c665406f904a01cc4fc86b10d6a01ba058c10f06a630c2037c2f7180e27b41fc89f514021e0c4998baf13ba121c03989f902060254049807100de025c34f820d003a00840808485016215845b240b1816602c4607810f18c1303e4f683f9090e27642dd80e500963202603c07313f2040c038806f0ab21a7c2bc8581041a166c598c01d01f9209603989f90de61c644124b298e52325c35348d785ca258c36f801d00612096502808f87f227d40478c588f1f1ac459444df874e2092047c4df140233ec26f8a01011e235c03989f90d721e3a46bc097012a024c04784df1402301c4a5806f01fa007c59888d6980f01cc4fc86b9016a02c460348d7820601bc17b80fd0abe1de226fc3f913ea137c4ec8097012a024c61a894b0f9230744958b6b011e1e6c5f183a1183e279226fc08f06d201cc4fc8c0f011e31240fe88d701de02cc05884de9893023c1b4808f00e627e405a80b10d6a092a61ec0f906c60c8261ac07313f20fe44fa87c9011e08246078c3b0efa24ac5b5879b07422dda607c08f00e627e4081806f003e11742ae85790b02166c07e82090d6a1a72603c20918692f8e1d3879a96ef0d7418e478f8b660dbe1b7878e811f27740478a01181e040c3bc83f913ea1f2404a8093012e0bb417289e512960cfc33c408f80e637644fc407380e6023a591c1d3041d0f061e087a48fc309bc375408f94022f8c4ec83f913ea02d405987e1140a31243e4808f06be105c1d08b770f35023e0478a09012e0254049894b178a0fe44fa8a050f922f8c4ec8c0706d227745918b6e980f02d4059807100de35d420b4b2397722dac624808f14122694591879a8fc31f845004803843e0cc23f4cbb3177232a23f0c08f14121f844fe865b17c6276405b80b1180e24ac5d9880313d21e7437986810d0610ec3f484b50d82277463d89e1021e3562401c08f14121f84603892b176627f432d86770f3a1bcc3408c190876200c4f64c07811e301c5044be3811e28241fc89f517c62b444988c3d140a310c6534c49811e32645044c438f921df261ecbe315a224c40398a0119421e0a607c3f913ea025404980970be217846cd89ec97c7196461e8be3140a023c5048c990d052f8e61e8a05011e282404a8093012e32646078be3129607c44ee86bf14020d046214c47874217fa5f1c659187a28140478a0919321a0421d8be307f227d45b08a010f9230f4502808f1412326405a80b300e628043be892b16d61e6c1d08c4e98370ed460d4c4387f227d43e48679164624f261ecbe30cb2023c50486770fc21e7437986810876200e2ac880297c7023c5048c430cb21f8405b80b117c627a46238afd0d021fa421d84b50d82277463d8c3c97c727b4621865917c5310e6218a04981f023c5048677016e02d43b3873b181d310e70789ec964727941d08c1a926b00740e88962910b15942b188d6900715e46b38580834f197c0e08682819b0f9c5fd408f80e6280404b809501262c8c4a583f913ea1f1c3d4808f001227944ee8c8b12562ecc63d86f3019a349c50240cd9006322c4958bb3012e02540498b231296023c4ee8c7b03e201cc5008b3f09e6196406689d907f227d449988e912622b645b587c7133a029c4b085f7128a230446387f100da0b7c3e688c308363acc3528735165614d40d3860f0c85200e645892b1766025c04a80931646252c04789dd18f607c40398a01167e13cc4988b9315b203344ec83410cb214ec1fc89f50f8e1ea40048bb9126a1dbc20f8309061a0e8414280e101b6200c62486f51409023e6458929169a24ac04b809501262c8c4a5807314020fe44fa87c70cee023c1b882db0cb2231c2a58351016a02cc44287b307a61052442c3f913ea02d40588095012601c403780970c0a18246ce85d50ba2056400e8113042616342c9824b09423382424c60d17b5023e04b809501262c8c4a5807314020fe44fa8c8b12522d344958b6b0f8e029c4b089e5188628142fb8945109202340478ba70bea2212553c88907b121260398a01012e02540498b2312960fe44fa80cd13b20d04645892b16d61f1c6218a05128a17dc113893311d22ebc4948b4d12622b645dc899d014e258463286ff00da1fe456488c31092307c1d08aa719862adc0d3860f0c861ecc29a848f9792123c24686e30d5607ac10d4cc38e6e2bc41548da898cb0fe44fa87c7068224f41d08c1e98870eec60fc0b501660d4460f40cd988627b46458929169a2c8c0398a0107f227d43e380b3016201bc1a9810f025a0404066833307a617c43d88cc31409310e2cd8c649647310c4f68b23140a0fe44fa8103012a024c04b85e11b3a156c66548d987522362621c3f91646310c5024c8b80e628041fc89f50f8e1df2587c1e518a901ce5548b0f13da19dc037807319f616645b08db1171611a463cc01f01f92c3e04b80950126383c5028b0f1296196405a80b306aa105420b8c8b07421e2c5b186bd13ba31e44f44e0f87f2310a6f9cbb90621356e1fc89f5012a024c04b86050c1236742ea84db1ab536a632c86a69b37156c6ce4d9585ca22626c1c2ed1af315843bc4d779796))) (q (ReplayFast.packedGroup 6 0x17c45444ec9863a0c8c1b180fe9d8f196c3714ec58ba2156c236846b09fa126c2964ec380fe134c4ba4bff97e62ffa760c07b00fa0f4236dc6db1b5110d62b384349d7f0d043c14ebd8ee6163c2c6852716913aee0c5811e9d73086439786a69ceb006473a42cb85963ad61f184149d63156c4dc8cef0bb13abe2c080d90d6d3ab639e873f06f9386603f8def1c313aae0aa8b72970f151c5c34ea985c62232751c77506413a7e2ac859b1a3136be102832492ab03e44aa413b827636ba749c6350c660252440c3a717c622041c04e9185de0262746c10f06a60cda745c597178d3a2611083389d0f088419b4e8585960902740c4db0dd12ce608a8b389cfb0acc3b24e7b82e606f273ac01700362492736c1130aca164a735c3e5012e0b941a483e306fa0cd2733c59514f5398641f87f49cbf136c6234e5d879206f2283c4950a0e126272bc2e506962782726c07f08ca15e2724c96301fe01e41074e478686012c3c28bb1976204723f1c34300961f8a721c5ad0af938e610183209c6f273409a4ca7994e158c2c94c0d8c3a303271ac6ed0dd207841384e2d8e663a12712c7c70e29386e1f987bb0e820df270cc0f5063d383e2db82e516ca043c6f38d091722025a6f7c3c9078e01fa6f2c21516c936366c685d49b37156c5b98d8d8ba2053c6c3c4d300fd35d63b986f1051a02d25d6c5af17591a760fe869c997f1cac65f8c509ae71194101869e9acf0e9c16d88e69ab717b45654d5980aa12b26a1c26b003133fe1ee801899db181463b4ceb87720edc03f4ce1878a0f0c03f4aed8cb6311437a8aec996b0f6c1984ca98e7a1cfc00b4af595ea19c4339890e95eb1ba437782bb0e7a2162037c06f15e92fde0378bf6977b01bc5de401180de00424c8c06f13211c4e0378712931b01bc4c6498980de26224c2c06f130925f6037897c92f301bc4bc497580de25d200cc06f0031005e0378016803701bc00d4ca780de361a38ec06f0e3925b6037896c92d301bc4b44ca180de33aa38bc06f0e2d256e037895a8e4301bc390494780de251a02ac06f00a9015e037805695d701bc575407f80de01fa64cc1f315fa0a141844c978cb21a0236ec65b0db9322e149821299030d5c6f34c658cda19bc493481580de006c40a4c6180de18bc3188cfe98b31eec4d0833896cf01bc1048d8d0d3a14045b34bf380de2fca42cc06f00362162629c1a11a8511462288de50c8514c623b8531092d31262be85810b5211a2623c6ef0dd20aec1384c3b80de006400b801b11c5307e3748c1f0dd930d64058812983f19cc60dc2b904e1162603787c30b122922469c36b11a5303e01084d704e5303603784d300fe05242ea4c0982260ce24f4c19713d1301e224849097ff053c1ce4bc78902162a5e2c6c109652d4e3608d84969f1cac5224b298376194a58bc6c10ed12c1e10a8da8941301bc3af854512b61e9a4f8c51913e128160378647037225a43b24a0184422fea4fec44919d927e6463894d0f6927d63f8885304ad27b652a81f1144927a6068815886fb01bc00b837c82f705ec5838a7093cb2ff42e849e184420cc24eec359073e076411249d980de006400d8017126d2716029824a93430afc04a499d822a163204ac06f01292606022804306711b363e286cc84530bdc114402785ee009a443c33d110d25861a08e6a8e2b0bdc38a44c98ce21322442c6f917fd209617889c48f1301bc0b7807e84531ea41144027844e009a299c02b0a651c563d480088e2300f46f744c989921c4231dc33f18a511ce2ac847289d314ac6b943f98cc23022195c03f0c7509d63398c0c839b0d441954103883a2d4a05bc27d039902d615b89808167148467040a783a61c5204bc06f178d025600c84e880df01bc05b80b5104a1da2039c34907ce0cc2037c07313f201bc35989e8812700741018962811f0bcc3bc406f904a01bc0398cb513f101c62ac877880df02cc4f0807313f201bc04b845d18761e24502808f0de60fe44fa8a010f92024c081899d016e02d4053809500e225843b2876918361ca464b873b0d2a1ad413a89fd13ba1bec37e877d12622b642fb86a51652388c3f88475042a1f340f189a0812f0fe44fa878918b22812049c825016627845848a0914020fe44fa87c700de02540498097140a1df44948b4d110a27f4677872b0f5e18143048d9d0ac21742442ca0914020fe44fa87c70efa24a45a680b313c201bc04a8093012e22143d7872913b217846ce49d9820615845588b16910b0fe44fa80950126025c30286091b3a15845a740b3816628143c4c8250f3902ce50083f913ea01cc4fc899d016e02d405980a7012a258404787c90de61e245e287650ed21e143948c970e761ad4495893113fa27745dc8ad90dfa1bec71186a50bee11d43f887cd07ce02c42098c4713b11e261fc89f514021f24504877d12522d3417b8789001227944f682f7140228241fc89f50f9200244f2808f0de601bc0818c070e5627f4375826f110a336a603c08f0de60fe44fa87c90206025404980970f5e32cc3028d9d0ac217446778d5b0dd527b61fc89f50206025404980970e5232cc6c18d9c8f130fe44fa87c914121df44948b4d011e1bcc037807313f2040c05b80b5012a024c04b86b50ec61ca43d78cb30c0a36742b085d10baa10bc3c4877880df01bc03989f90206) (q (ReplayFast.packedGroup 6 0x1edc295801b1eaa3c7437783890f493d56302846b0d7a3bc47a24d558dd21bb43b983950bb1308e1608ab10135306e2e885d70ee60e543774011984635542328f011846355422e8cff1e42352c3468f1b0d2a119400884e907a6306c7a9c6b11e9f005c7a64c1b9aaa3c846a58c230d1a3c6c67f869508ba119400884e90f6e186c3758f3304e20a1c3b240118ab63c6c1e98b730ba2339409c815909b2238c03c817118361e9437589370e521cec492801112963be443d894d15e21ac44934d559a96308c3468f1b19fe3d3c0d084e90036355279dc5611e753d3e6a58c230d1a33fc21a8d558d6632da672c5691aaa005a65bcf471e9e119a611c3e319fe352c6728f210ab6362c65b801f002e26e42958f191e0e308a65bc3e319fe352c6728f210ab632dc2528f3a996f38842ec815900f601e465b8c469ea31af44934f2b80362af400b87c90dc61b0448781f1129603ec79f4c2398463d442344d8b8ab617442ea8e211e323c1a56ec2db15b933965fe8f151b1626c479585d109d214ac6728f5180fa307a4d8cbfd1362006c2ec846d0ee63d3e03e8c469b170b046c58c1e9e9b249430289271de23b427a5cc6b1d6d352e1ed8d4a9e8b249c76889249dd32b5479b85d09d9f005c2918cd38ad2334a6a5c79d1a961ac41f38d4b1dd233fc7a28ece80230b941a4801106393b3e67f8d4b1d9e11942ad85d11d6233bc29285191e6e053479f4ef19dee186473a801b002e3bc44ec4ecf9a961ac46a583e71d9e33fc7748f449e9314ac28e83fd0ec93d161f186170c5239d400d8017187620547358abd123a1ad47124ecf87ce3ba46a5869519fe3b3c3bb85670ad23d1449288e3124e008c49b8045008624741d382db0f860cd44b0835312353b3e6a5868d19fe3b3a7a3c4f9085e119a7a2ceff069213e461f8f190bad3bd627c842f1de93d0e52c8a4705b60e024b3cc6b07f1000600089669e831a346654ee9814233bc78a4ecf8ef217542e880d31e6d352e67f83d308763ba42ad8f211a963ac40ab838b0f4a3cdc2e883dd07c23b3a4a4c72b12913cfe6df807e9d9f181430b86291cea006c4ec892f1246245c3e28ece9e7b16644b84f3799de10bc04e4d4b8f3a352a797c9ed147139f62ca8f369a97352c73e8ee91e4233fc1e9843b07c60f3c79786050c3239d400d801713b2245c40a89230f863b3e32d86f51d9d3cbe7748d4b0ab62d5479c4eed8692267a6a5ce7d1dd23c8467f83d308763cbc77683e30c5216642cd801b002e30ec4ec8e6b12963bdc4cc8917102a248c1d383411a953bb63028b1b1dd93cee314801b002e25c279cce210ba13cde2c68cad1e6b0df40898483008d191632287649e633c647584ed38f863b4a796c72b153939f6774855b1d62066478c8f310c5e1edc30d8f331cfa006c00b815900f63cb2799c4a309fa1522798cee91e5f3ac40cc8f190ab6174427c842f1e5b3c1c2344ee987b63ba2778c7c3124d3bbe3be8adf1ac93ba667f83e30f3a3ba2433c2e510cd3ba65fe8f1507a610ec7788f2d1dde26c479585d10d7a3ba2796cbfd0ac21762778cbfd1e5a26c47784f2d8c5e1744795c5670ad20272778cef10bae006c00b89d90c36008c2f88abc9363006c00b89b108d93ba630286191dd13ca653b8aa11e4f17c45464f2583ca090278cc0cb1e213c366b48aa49ddf11ac237801f136133fe78c8eef1e1a3c8467f4f2383fe0a6278cceef1e1a3c8400c8f190d2a025c00c82b90cde0bbc0f14f21834206645b94f199e32027c786855b003a3c84252857d1e223ac2790c09f1e1a008400e846900f605647584f198ce63c6a786ceef00423c3478c866f0d2a3c8400c81550342175c67784d31de93c8617982bd1e3f09a40f14f199e1a3bbc5fe8f19034233fa78ec7730f4a0e2c2ec4f198bae055467f4f0d9dde3c343598f189e370b0415c86ea965b21ec5964f199dde3c342518bfd1e2a006478bc2b305821d92786c02108d6119c337869500f613e47868f15834206642eb4f0d803a006404b8159057217643bb81e29ddf0f6c7778f0d094a02842ad801d13723c442be4ee38e2a296c5128a551dc6295a789c2ef1dfe03ec0ff807e9e2305bc0ac4f0d9dde3c342ad8ae29e1f14943b24ef79daa2a8c77b8aa49e1b02841ed8eef00420074234807b02b226e2785ca410f8a292a784caa5197e2a72783c4a50af93be616d8b2c9ddf00847778ef909963bd2012c0250ef93c1633086a69e0715842c54f0192b61e9277fcdef1dfb0d2418e45d3804200742b085d302b201ec2338efb894a126c2c54ef981420f6c7778021003a1acc233807b02b218a42eb4ef78f922a4277ac6b308cd3bbe010846b0d7a3bba779cecb14e53bbe1ed80a1003a0084236807b02b23bba778c62f0bad3bbe236807d00f62ff41e9843b1d8a175c2ec86050c3214ac3b98ec30e423ba67748edc9ddb3b84774ced51dd13bae3428d65148a07c45184ee99da22f5a76acee91daa2a82774c7c30f8e2a3a773c35f1ba93b965518a37153e2a9454c8a4b1dc71bd431d4bd795362a545508eb717ae3592770caa3154a2a443e4877d15be35a276fc72b15353b765528edb91d629ea762c62f0e823b1276cc7c90dc53b5e0f886e29dab1f145464ed39536359454a4dc18cb23702768cbcb0f653b3e3d98bd70d013b3610f81e29d97) (ReplayFast.packedGroup 6 0x55c3c4826704c63cda069c0d3199a1edc35e8e210b32156c78d857c9bfb3cf40184cef8ab63c6c7588cef01423c626dac2e5069e30fc3bc81d7133d333606987b70d7a11aa3dbc6b101a519163bb85d91a7e3332069c72101a5174e2b086170ba1034e7b180d30d6a1acc6fe86450d2a00442e98f311dee3d0400487b7135e278c52c8a57144a294c52e8a39067e1cac3308db5193e24c40c6860d15b23ae40304f4181a615847a045d38ba6181430b8ef71f0600246308a5914ae289451c833f1b853e0e1a48f8185ca379c46b45d388ce01ec7a385610ba6175c4f48ccd0b260ce424280a304493dfe39583f918a21ebc01f8f7d855214440c686149ef7247c5cd4f79812a0df419b4f778a4e12127bacb3d1a253cc67988de89ee737bc5bb4f1d98a2295a068c0d1008537f632280d30d6602846778b37090a2de62b08b78996f296c52985f1149d2cde0cf8b36995324c451088ab1a252cde0cb85d68c8b034c3468cb70ab63a9c2328f630d6a1a540088f730c8a3bdc3d28009166e30ec7a78dfd013519162ad8ea70f4a2cdc3758f4f1eea2dcc3228dbf05160b5432384128c8b09c478e82cf0c8a15f259bc7290e7e32a400c8c3b1cea276442c894b124e0cfc3e18027166d3dd67b0898504c23bd27b9c0d30d1a32dc2ad8d8b0ef13cae30e8b731e66063c6a1c7510ca132de06986b30d1a00447a38cb70dd21bbc0ec873d1a86077c7958f730671390e07b8e429d4f136475342c984c20b2414c4033808601140194f73833e175a7b8c2e516ed3dbe26c86190ba13db62ea85d90c5e33ba7b5c18502853da61c28381054a09627b3c73b0f7d3d96592896e8fff05c43ff4f63802218ac3de4f6180f2053404d82709ebf03940124f5d9b4227ca7adc40f08260da468a4f599cc207d27abc16900493cf606480429e2b0d741904ee38dd20aec3774e9183f2078a6c5c2f11d21258e55a8be28f831f044b185d09363081418e49638a4a33ba069c72101a6004421d89b10ee61ddc2ad856908da11ac5fe807d0d821ba43778c470e761d4c39e81d31a86258c30e8f1492c7362c1a48415035e258a744cdef0692103a4d8ce8901a610ec4d88d3f09a62ff47108ecf094a3b8c3a986e51eaa362c79e857c9eab06cc5664f3d81f603cc6f7807f1e460262771c0d3136234fc71084a509a63b3c5fe8e8908763ccc5b9857d0c3a362c07d80f31dc5362e6c58f219dee00226c5ca5914aa28947978a5b1472297419f8f209363034c00889b11d9e1b0403d807d09f23ce42ec8d6b01a200746608c4693cb0e9c1c249b19d12034c0088f3d0e521cfc654873d13423ab400c8e7513b2249c4d887c31b1618144f24f5386760cda79ec0d30d8a128c24d84a51e7a15f478d84d91e9e3d462c780c912e13d3e3398d430dd53cf62368bfd00fa1ba437686730c6209c2790cf2116053cce0a481531dc73b8c03f4f2b832e054c19c81d901313c8656f8b3e9e3b01fc13880f101353c6e2e8838b0bb13b8e5d280989d13034c615c73b1855034e2b080d298170ccc198804304460df2069c72101a50e2e0cd8f1881a70e2c30b80d293cb1ebc19b894f0676302a183cb4d18e5034e1c583070022034c252849b0d8218144f28f1b1dee3a2452c834900113a266e08ef71dc63a2278dc6290c5a163c412837d1a6225c2744c33b0efe24a45a687af06922d3a4f2c43b1dc1034e710846900f617646b589e90336034c36286291d123bd21c5c38b13c93c5625284a30c953bfe0f88a488c630b3c3b243938c5e18c41c94ef5802e0562777c61b0c950e2e2e88d8b014233ba183c01108761ef4318861b0c5e30ac3a189a106fa0ce4390830705de0bc4493809b01320e2c49b44318ace10c466d4e2f85ce38ba1e1c6b107853bb615c82b305313b3e35a86c108d138be179821086470b9c1914e1d833a0df26a5c7791a4a0bac04c4cff946e292c6028a2098c3002452e4c2394ea3adc53d4add8f8629745108a4b14f603941a08add1d7d306e1a58c3e8f6f3bdc0048a5714b629645128a5d14721cac19f8e2e8f4b0b9477f45cb869a30fa1e2c2e51dd90f0e35e846887272764630838b8036006400b8abd1246245c1c4c7c91ddd0c1e17782f1013900461e98cff1a9600443d2868d0d2a3c6c18385cb08ba3c841c4838b1d9e02747a9438b9b362dcc133838b0dd60e463a982988713156c1c487b70dd60e443bc43898ab62dcc1c98002860f0c1c1e183c5071201fc27c86ee8b971e943598c1b034200446a587a50d1a3c6c2e58cff07a63d1c6aa852b00363d4a2e5c7a50d1a00446a58c1b0f6e355437585cb0722000a60dc0111a961e9477a8c1a86472fcc19147a58022308c2ad8f150f4a0f0c1e2838b1c3a01fa78acf2b18463c840088f151e3a3b3c6a58cff07a63ccc22a86bd1e993cce7908ecf0ab60f4c7108d550a56006c79e8f4e9e57308c79080111e2a3c74767855b1a9633fc21d87b70c5e186c5588d551e66134c71084a50f3a245c32c8f5113b2245c795857c9e3b0fb40084f1598463c842ad80111a9633fc21d843515aa366c5b985d10136245c04e807d04ce0e2c71087a5094a128c4ec8f151e3a1bac32b857d0d7a20545aa8f2a9e3b249404d809d13b20f4c39486bd102a1f0c6bb4f1587c20042611c0111a9633fc1e98bfd1e2a334c60d8c231aaa)))) (q (q (ReplayFast.packedGroup 6 0x6a4cac5d101662652346c68d0b2526562c9858b021e16ea4c0c7c314f228d45358a1f067e012c75f80e51761259656c8b4d0f833dfc75b47918b42201a373c5610d66174c0598ad50dce164a343c0b30d0e011a373c68d1b051a56149839a8d1b19b433780428c370fe454d45ab9bde0a6228ec567003605542ed44f98efa1cac1ba44a5808e010c2c8421199d6099c08c821103c30b540f044a3948e2a8452c83a71b85126e314862d0035122e5358a79146a2a5c5478887143d11b62368a8a889f0e5c157840e8723097c03f40658012296a008c065085e159c2e8801100ca0e44227446b85ae0d44206444f803e10bc2b385d91ad605b469f87910c5239bc00d4431947a07c451443c384420b0a1c9cdbd19610e462188064862f1474295876483c333ac14c40d38ace34fc7538ee3003501962b080650722034c2b08065062e1e741c980110916004406984a503c2019418b86b10d7a0f0c710846b09fa334c49b89250f8a24bc2d58b2712c9078603285610722078406983170ac201941c9c44f0bb2053c66986b10d7a11ac6d580fd19f50786032856103c20e462e884f90785078600880d3094a019435880d30d7a388466989170d7e243c21d8317123a07c459f88ed169a027404d8043008a158479c86051a7e0f0c03e807b0022126a032c06503c21584069801107220e4c00880d30ac207840328391094a128c66985d91a7e026c1c786ed0f3a1cec77844a389f233aa1c8c1190f4e0e4456a8927126e1f0c7b38924872304641c88cd31a7e249c49b809b0f923bc430d892e872304642e6839907360bd413686e501321eec778406580ca004406981e1072212942b084a2894b09d42e683888947128c3ba84a519a62602252c7750b9a3352032c3910c0a07842b080d3002204640328ecf00f601f427c8cd31a7e249c0228043013602744ca877f12522d3424dc1e30eea0ce20f1cccd1d8631cc73a411985e6347a032c065072207840698317002210ec08c86570eea0e5c1cc8c530dce055c57a8927123a3b5c48b411980ca1b1424d84a5072207842b080d3062e00442458605166e2ff47a8857c80cb1ad434a868d072207842b080d3062e00443e0806505e609bc0ed81e280cb01943028b370b9a046259bccd31a7e1ba457a8927123a2494394878680cb1cec37485cd00c91f06346839103c2158406980110947128c27c82ed094617341cf8267077201fa251c5d9071e1bba1c4c2f307110e462b085d109f23b3c25181e101a615846c6826700220edc1cb88d51c5e0e42251c0d303c215846c682670d1a1bac34a839103c2034c2b08393876e36320f0c79d094607841c9868b8c2e3bda1e0c21d058507861e0856101a6128c2278d3f166e0bcc00881e1072e09a4314801883c3078476784fd19b20e4c251860508760e8416b8dc30d161d943948cb08d172a6454f868b154907861c98cd9062e034c2b084a3089e34fc59b82f300221b1425287c1072e076c4ac81e10c521a4a3e0c44f0bb20e3c6e08ee5029e34fc17983b700fe117c302801d0ef207743e0862900320b3c16187291e52327c19d8c0a8f83186473884071815128e0698b3705e615840088bf687272cdc66c856101a600447b6815507261b047108ec500321d0c134821d059a0b0a1c9ccd90d8a129425187c10f3a3bbc21d83931db31d0c31847c18ac200443e04dc395362a843458a9499b31a346c180d297ef2fdc13183b7072d2fde2e885d509f2053c03f4b378ac2034c0088ee90c0a113c6698d3f124e026c49189950c5624943958c9f0f3a3bc24cac043008a3d4a3c3c33f193d14c63e18cd888d33bfc51a4467920e1b4a1e0cd2701a50e26137839e862f119c2ad80d305ce0c5c1c483c1094a15dc3c3846906421de403e81d70d7e083a1e0c4670ab615f407980d3062e0e2417380110d7a388479c8629166d0e2617383238d1a1de218bc0d30782119c21d8317094a15dc1918e2119a60e2429847b785ce0ed4773453185ce1b142988dc10f6e07940fd8927122e24dc76c892e8f6f3c54362453185ce09d44938917126e24bc3e486590dc6079478a438988ce165418b43238d2a1194191431781a6119c2ad843b00220f0468c857d01f603cc18b80d90a620e2427c85d91a2a117c36283b511c90e261738bf300fe0e5c1318267124e245c49b892f0712248a298c2e70d1a1a5423184650d6a26145fb8bf304f20cec1cb826304ce249c49080371116233449b892f1236243c49187c90f0a19840258e47126224cc4558ad9175e38cc2988eb9132a048218bc46701a60f04008855b0afa1edc0798d191b86388436280571e7234fc30c831701360d2c7bc431785ce07ec00c8269043a0b341cb83170481370e2ad857d01e603ec68c82e70946117c3608eef17e601fc1cb8c9504ce097c1318155124e248c774891b121e24943028ef10686370a3dbc0f301f6156c173869508ca2fdc5f9807f06760e5c64a826704be098c0aa892712463ba4302861b1de2370c492446d8be229d2233c46701a611ac00887b70d8211b2345cd65156a3112236ccd308da01f403d868b05ce083c0e98cba9e3f330c5654b37972a0d3c59b8c0a8d273c7c00c44678d2a034c00887b719a61acc233807b0d170b9c1da86930d15333639d8ec28f6f0b9c27c8bfd17e61a541cb8c950646) (q (ReplayFast.packedGroup 6 0xd242a2875d0a7e37bc735840e95af39ac1994ac38e56295a0eac72103a92aae0798e7e935312dc368498d9216254243ec7cb118d1a3e2d8868e90570824335898d0d3d1a4608480428d1f156c55544a18b2612842c644eb97722dac5f18b050de62b5a0f1c92b16d62ea41d38be30de613aa0eac1e30d221a3c335870703aa21f434f820b0406311c26d882b124921f655286b515461c1c3488a37149629741d382db0cd61a7c19f81e51ca920ae2b48cca83ab0754347866b0ac2332a3e0c55b01f616022c4c5611dee1f0c30b8937045305342ea41d58d1e1c1c35a869104521584335869f0ef225640ea82f11586249a284c7dd11861f02275c87d129e0dfc3d8824d198908a60f1868f0e0e19ac34686b30d6a1a441148ef70b121f1c3e18a5b146a0cfc3c1892b177220845358a03139e264c2b08617079a287c5e184eb0e521cd439b86e91056136c05981790b2639b46c144eb80960cfc3c18933175e24a45a6893115b222ac50189cf132616f427587b51352062c30a84770a12125a0c5c18b19fd26a614d821913b21ab408a847116f113ae19f878312622b64711892b17722f0c025882112662ebc45583d507ae20ac23b8495092e1a9427586631c161fd43e9882d01b606ac090482b80960cfc3c18933175e24c45c987dd01221ff446188631056336416381ab08ea08c45f880db0e21142e1d382db06fd08a62de850b139e280c52d8a3514d629240328229067e18e43bf83cd125224cc50f8b4d175e012c3d887b3174e1cdc30a817f1d75142e2b0866b0b7a26a479086390c2e0f346b5850b0e521ba426d80b31cda164c08a8d839e9e010a6b5ca2314160e9c16d83410d6e258406c8de91451142e6378b0312522d343d880270a1628ea637c33f06862832285c3d507ae009c4ef89ab141a0d0c0258785193e24c4494861511562d3428549a98cd626a451c8a25067e2c0c4948b4d126222ac5c98a4d13c626bc2b08c9f0f6218141e98d6b14a631bc507810f0b2602cc77180b098df18340c6833f160624c45c9804b18de01826b5c18d13c626bc2de8639079a283c0258c6f0c2a142e2858477092d26a639489a90dd533fe0c0811e99b30d0c0258783126222ac3e0c495092e13ac29b468f8f821ad41a482e50ac2332c336866f0d1e37f47514981916226b23e0c7c10d231a4400847c183c61ad435987c11dee26045518a3714960cfc5cd8a4b154a29741d382db1772185c2e983cd016633fc7338f02930333645508a5b153a28d452482db067e1e0c330892b1262231c56c854b07f211c430b83cd0b26162c08285951301336666c8d1f8ab62cda3e0c5bd0f82281c4cb8aa314ba31845528a9f146e292c16d83a70c720cfc35b877f12562dac5dc891f17c622542b78c2712cb13d446f47c18b7a1f045018aa1153a28d45248065067e18e44b2877e8f831f0454d8a33148e29640138f21074e3adc2b08617129a175443d81391e851f062de87c113be28e45228f210c721df44b2c93112ca24a23e0c77d0b7a24ac498892916d62ee443d8ad9169a347c7908be30c7213d46b589db0f8228c26b5c3a705b6009c44a833f1d6e2bc43d98ba7164a309c4fd89c71cf1347e4948b4d12622b64495897313c629345128a571e3a0cfc3958eb707f2327c238851108ea18140c687110ac20b7c2c9891f020a043c05f8e47141d33663e18a3314d2291c52c8a77074e0b6c66c881911f6186c23885610c2e0f342c98a1d020a012c67dc0e5067a047266ccbb9180a0f3450e46e1873a1b8466985d90eee159c1ce839904de0f4c7a24cd59b1a175c3bb86e10739333648386d083c7078c38d871d029e31966758bc185da2f02629ca6b15c3297c487c5f114c518be3178ae08f0f1d043b241e38e42078a326c2f50c991a5623f84388d0f17542e8814f099e01fa2e6c4b70ba111461268396862b1944253864e83c7004435a845103c619ac34683271cea3194335868d064e39d40aa83ef071217320f1c4510cd60c9c34686b500221a1c0f1881502aa06840cf8389044a1a5464a83150d3d1a560d085cd8d3e256434a820c83c71a1c228866b064e1ad400885cd05ce1a7c1058203044a078c0d0819f18a60c5618a833683c7181433583270d1a006c00b8ef11e9a0f4c3be8929169a078c0a783bf19290d7e1af8e188b9b19ac193868d13522b0c37586ef0e5217343c381a105da0e7a3c3c6050032005c4a58ef10f0e243a632c2e70d3e080c6324815802e2052343c6b30d0d31ce21a893698cb000c2b3856901310dd61e9872906e90c9e39f83269813168459446878ac21a1a5fec0b30b2508e600d837d04711a3626c873d0dd11146228868d0c5218b473a82ed1b060fb4336866f124a055c6918c0897ef0f747374b27875a38aa228c0110d6a1acc34686050c2e18a43168ef708a21584593445188a22a6c65f821505da360c6328c0907da005a228cbf70cee15ac2b0877d126224a449988ab169a2ebc47487af0f662f6c7ae82ad169e1cac4e3898b153a299c5188a8b0bea15e42c0859b01b2286c0258bf10c8211425fbcf290efa24a45a687af0e562ec62368a9c8dcf1cdc3fe468d8d661b9c2ad86879b0619b433786871cda1a3259bc5950af12c9e1a48ccb0d1e2e224cac5f115491fee0f382dd042e1fea373c5610dce1acc4ca4af589aa) (ReplayFast.packedGroup 6 0xf4c4958bb3090e2c8c314862d13b23a24524806518f633ac13686f311a93a26316862913b20b3c1e98e8884230754362877f0cb224ac5d98dc306f60844733c70b09a6150c281421183aa1b142438067094e1dfc494892b1766327c39a8b4d0f660f4c1bd8b230ac238a4524806518f61bcc1088d8c9c5315841e98def06920b942088de71a2a1752591c929169a1ecc1e9865912622b645da892b17662f4c66285c1164617c4520829f1c07294c6b5c5fb1b71129e03381d506f61b142a3806b094e0cec1a18d6b0c3a18645e585470f5e1ecc39483d31a6e06e456684150b6e0b3c4cc4d6b8a8e01ac3be8929169a399c3d744a78c2e129a69bc9691e7d1a3e39f82cf07ba281420944a783aa0dec362854700d6019c7338c9e853f2fcc17381ef87320e5c0a78e1880cf1c8403340c38186046a0cace0315e20a7c154822c80d71c2c0088de480cf1a3c0ea837b0d8a019c5148a351c1a1df42a3863913b6196430285bd125624a45d98b4d1b86379472a872908a22bc2033c77d1d4e1a3c32c860503aa0dec362892b1766370c0338343032a01ac7148a1e832b18147148a1280d718142f88e29142d019e4988ad91cf219645da892b17662f4c4998baf17262ee43638487094e280c53c8a8f0c1a183c6b587fd00ce01ac49f81ef04fe1fac3428233045a110c02782151a6e065452480dd05ca0d2419a863d1cdb041408d44a79d7624ac5d985c1198a24c456c8e790cb22ed45e984a714e22576306860f156e17dc56444a792562ecc2e0893115b239e432c8bb512522d3430284870b7a35ac2288af1174e1ca430a8b2302f229046a68f03094e25726a6c34905ca120423f8e6b104a302a4aec34905ca15846a68e6d1cd6302c338895c9ad724c456c8e790cb22ed44958bb317a618346b54ebb93d617c44f94ea783aa360c3624e9d8366313a73cc2190e6e36a2737c4f50d01399e3948e558a8e38bc3868dbe9c5f01fc0dc83149c33099c03f4de58e16134c2814cc597661bfc2788c96976b00fc01e86aa964719644958bb3089617045e9893115b207c42fd868515921fc43fa8443113e33146e78e9d0fa5114632c8929169a24c456c8cc30f5a06346d486a5007a1142347c1d50d8a1c8454b8d831de51146288861486f707543628dc108a20dec5498a31176a2c8c347872112522d3470c8a9c8d1f28c43bf833b0686286c172868f1bca375270cc7af0e6e2f6c4c589c713f6121c4958933176623a42e08dc31c322a2c2fb85f51c5701b456488c3156e14d40bf86429c33156c2d485789b8710ec638801096471c846e1428985122c8a6e1ca751b862a726f0c5b703762b325dac37b03aa2a4c6e086c50e421df44958929169a2a745188bb50c0a36462ad85971df615e25dac605176a0d0c7148a1a976b2ecc53a893115b2330c2e0898b138e27ec2de8bb5174e360c5458d6b8c1e36425dacbb30b822ed2662c00d042e11ec355444b88961bfc3404bb594ea262c4e389fb0f5a35aa210c50f1ce50dee22881d50d8a1cac5da837b084232c2286c7af129a241c5b5894f11e21b746b28c4515de13c4140816b0a1a378473944218842276c4b58a3507b21df2444c4230eee17321ecc92b126224a45d98b6b15b22d3436e8d65188a0fe46618eb7050213c40b5885c86f7370424383d90e420cec662837b1112280a662c72b19610dee6098dc1090e1df45d98bd3126224a456c8b4d18a20dec1fc488985ca304c211cbb316d635c21ecc72107b10dee75b872b06f50f663bf8929169a3adc4988ad907f224ac5d98bd316d61cac36d8c9f08460dee0c68511120e086401e80911002222445083d9198a0dec4634cc58a22109423d442394060b941a48d7086f70b8c1bd871108462ba25dac72103aa28bc39584511b821b142de8a97176a33141a18a1905ca3b9c3478de59bde14040084cc5960624c456c8cc4976b38641a18a19176a37946284b8783762e1a70cca73152e270c4fb872b1b822c0c64f893112522b645a683f91d723adc6fec511031a17c430a4d37867e1ff4486870500ce326416f81949657151c2ce864a88a31c842284aa787f21444628877f125624a45d98bb9169a221461c8eb7031a0aa442e809111fe2a9a449c2a30db111460ea8451139e280c54b8a9d146a3cb4524833f0efe327c36d89311252086456c8b4d1bfa0fe2228c1d51b821b142288893152629145958a309137226c2264b2b867e2c0c4988ad9126623a44948b4d12562ecc31d86ff0e02262c4e389fb090e331439a8d83151617dc595806d02fe183c4618d36998b327c66286a4912715ac6e084870b7a1cac70c8c1317662dac4838eeb0dba2f4c6228aef09e20a040b581031126226c457806d010a39ca662c4710c0a331270cc72b13ee270c5178a43067e2c0c64f893112522b645a683f91d7237f675b8511031a009c030445188a229d46e1c5f11516360e2a3859d0c2e192a6b5cb0312522d344988ad9193e1a945788511031a364430a4b2b8e6a2caa228cdc108a133fe37a8bb316d6241c77586dd188a10c41d086d30ada093446382d905fa0ddc51c83db072d1146609872b17662dac4838cff1e423bcc36e8c450dea3cbc1d086d305da0f6c2284cff8ac2167430b858b08e22ed41fc4cd983e21b72662c5971e05173648385cd15dd311e082811e96f3))) (q (ReplayFast.packedGroup 6 0x18342fb85f10bea26dc4f5897b147a330c3fe892f928a1fc20f1c92b0b7a27cc49782db08a2078a48dce0d002218143ac807f0452057431c86051d4e246c48ece9b02922be248dc92b11a21814011891d124211241d387910cea246a753c929169a24c456c892b16d616f451c8973135e278c4718945198a330c74d87f108a205e45d387fc9b23098411f860500ce36447538d878ad217542e8814d1b0d3a9e706860519fe158474d85d50ba206640c784d31bde239274dc6730d1a335666a8018925f2ecc531898314e227cc4df892f0cb2331422481bf18322bfc38081f51ba6210472fcf570ff1383601086711cbd08a62b482289b231814008875900fe15842ea817102da2dd266ac73f1e9d098611f86c70c0a0754033827904c2261c4fb8a9714aa3644544877d12562dac2fb8cd514862f8c2fa87029b2329544fb898704f21b1c6248a730efa24ac5b58d9114862f8c2fd85f90e05364662483248fbf19c426d84390fbe25d21c1cb73086a0b4c03c801102b23a6c0cc818f03f210541b483831cfd362e4b989af13c6364266ac20500fa37bc7b84c498ab601f45b984351e563c646244261847e18141304ba58ac217542e885ab93d22ff2130c0670efa24a421a807904c216ac74d85690baa27a40a981cd19c916ae3398265174a1a3439f80191b163832130c43500ce0b4c03e820519aa15a42ea815319ca09842d54cd5840a01f46f781f919a93a766e7890c9d37247404c88e305b6056432c888d0a9617520fcc1f904ca0a62192c20505a601e403e835d1bde379474882c9064a339407f4e9186d23a060dd84169bcb06cc5ba4cd58082011462fc35d048108fe30281d500ce1b0411f86f30e1a25a46cd814f0efa24ac5d98b6b17e6173c54b4bf38de61e6c1d08cd48b9f29ac6128a7886eb05d4328423f8c0a0754193823f06ea156c56a8b730ba2379448b437583aa08fc54b860500221df41ba8ef28a3b134c13a437592522d3454b83270eb2147403f8ad51b1a053c1ba89168a3b0c9c13385cf15aa17547b7891702aa2fca11fc1d500ce147411f8c5e9bcb055426c8bf298bf18146cd826718be3792706c21f1d2137963028d9b04ce09e41938de5076e19326f2c92f006e222c46689370c1a183c3be892b126224a46628ad9169a36462fb8f1e847f156c302832716e62b546c6814f0ab618c4169826700221d641db81e1047e105c0dd80fd189133fe01185f1125d173e3bb87730dd61bbc39485cf15e20f4c1cf49638086164a28ec0670d8218144b18cfe864f19c426d868d064e14726aacf2502152ffe1738bff00fd258e169843504ce01f432c8962960f2e947488729160d0dd63b9837499ff15846c6437584de0e241ba86ea98bf19cc0fc82f31d992fce33983270031258e6758745053219340f281f9021624823acc5451bc918c61de82d304ce081414c40678e42019c0ea8a950d8a16f4550863118d618146c889628c63019c5f98a591542075431887590de62a54362896918be2a3400485f11d8a29da62fca59146606e456685b7143a33fc52383a718bd33fe1e48c4e97e7019c55081d514662a542de8bf318d6258c2ad8cfe97e718c476789688dc30b9c5f986e08c631c84008806703aa2a5436285bd154218c463588a912c533fe2de8c6b0c0a2a6c395865906e217346aa4c6b95361cac4ff898f0a1a1ebc635861a92c7075454a8aa115361bd45198cff14b23834523896318f538363028a9b0e560d24444c2e5111223ec4a68c511d6e085465e4cff8c0a28cc54d872b0cb20dc46aa8cff069222226aaca9b13fe272c47d894d0c363ae475b85111d351a564bc89270ce23a02318c0670c62075400886c51d4e002452c8d551c1a158434a89271c5f055c17a8ad516420e7c316826d002d25e633982f312f1383613a811909a633aa318c1d500221b14454863098af01b456488c3156e14d462b463180ce07545508a770d8a18c47934d5586f6136439e8d548c63151c706861d0c32205439f86309c1b151c0358def1c5e395416a873d0e7e3a7440a437b87de0fb440a406783aa1b141bd80671d8628bc70686f30e1225a454b8ec514860cfc3bf892b16d62f8c7678a548d2b19c426d86949d870754362837b00ce38343ab89691d8607543628ec500121bcc32c8ecf147218ec5124ecf829e0ee45e04ec58ab61f0407d8f069d8716a432a817309253aee67583db03dd3a263e0807e9cf31c2c269854308be140a733c55b0af1383600881d50d8a22a403341ef85da07ba42ccb73086a2aac73f8f331e21129e5f982e707a607ba033c72100cd084600b885880cf019c0ea837b0d8a084454b84a71de5084603381d506f61b141088a29146a3834253c4a717960cec2a3806b0f5e1ecc39483d31a6e39540dc861d0c3210541678f78894f151c0358c9f0e52185c72a421180ce129c1088c871eb90846253806703aa1b142438211136e29e44bd8a710efa24ac498892912662ecc6628ad9169a23a42fb85c11cf22f6c7154e2997b636e43d94b238bee36e2108c77d0cb207541bd86c512562ecc6e18e6700ce24a45a687af0e522f6c0ea8211067e129c1bd86c51d1224a45a687b3164638a45244b2392522d345ed848716450846253865900ce07541bd86c50efe327c49587290e6a2ecc6e182111cce3a264948b4d0f66) (q (ReplayFast.packedGroup 6 0x14440c688ed0c2a2c041548c50845303f4550860500ce19342ad8451148e0b4c52c82db04522dcc21a85d10272134c26c807f0292053440a89270e7e0b3413583c11d360f4c37988808453075430282790e1a3124546860d148e296416d89ff1396263c30285f516e62c8c1148139165a2532169c6051b361c3416983270c611146326855b0c0a019c36081d508a2174479c84d31d11114607e80670c0a19344588a591542075454a86c104f21c341698c49040a0044546895500ae17d42fb860f0c1a27fc4e5898f04521fc44a787fd11fa1cdc2288da891630cac6cd464d81fa29dc55086050be22a3445880fd154229dc32685f1151a181448e81619c1a00440b0491d8c9a181403386c100f22e92326c0fd14ee2a8430285f1151a1934458c7570f5a25a2326c64d03251b9e6d482a90f61064e19380110eb201fc6c68ad5029e1dcc493838904de3a6c0c98d430dd51936193806705a618c61db81e286571c3431842298c1a183c2fb8b230fe21b9c3d841e384ce19340fc892682c31d6403f891d0452249a07ec1d500ce1b0411385bd02c2370407e89f7138636f453281e3152503f60b081d51b82019c36082270b7a03f44e78a03153a29ac79681e38efa24ac4988929120e2b645a68c5107f23adc1548511065611d40c688011162211c61b81c9043503f60f1816103aa019c3be8dc101f9257627d85d087b329141d38a5681fb24ac5d98dc30d8203f4495857b12562dac52b88d912522d344988ad9125627ec4e3898b198a330c68f83d888a3085462f40fd92522d344988ad912562dac2ad86050af627ec4e3898b198a330c07e8b7315aa1744343814f02aa248c03f84f709960064166821d08a229144a283d90c0a1654325445183f639fc07c805718bd03f6495857b08a203f22bdc55b0c0a1cac2e640fd84f224a45a6893115b224ac4fd89c71316331466180fd07b325741ec40fd85a601e42ad860515aa0edc74880fd08df16542bd445180fa08141738f7283c705840ea85bd03c627dc4e18a93152e29cc3be893112522b645a68c5107f23adc1548dfc847f2f942e741e383aa05846e080670d8216f40f1823f0efa24ac498892908a22ecc56c8b4d1326273c5018a9d14d629e452d85cf18a20fe475b810b089230e437c846e88a33704113892b1262385c5d988d116d622ac4d78e17154e0bdc4958b6b1766385c6e082270c72309436e8c4505021142612c63912562ecc70b8dc114ce042c60c82831d4d08fe0b081d51b82019c36082270efa24ac4988929047e2ecc56c8b4d1326273c5018a9d14d629e42e78c5107f23adc085844918721be46e9423f925624c45d988d116d622ac70b823f135f26bc2f88a67148a30644a28c24847f08fc70b4aa78be20f66545898313e60f6211fc2f712562ecc2fd823f135f1bd43448c1913ce0f6211fc92b1766112c3028ad513f6262c533810b18320a0c3fa883f03ea06fc49185610d0d078e6e0827903c608fc4c989cf14062a745358a7914b6042c224877d125624c44948bb315b22d3461c8c5107f23adc237c2a90382144442e8d91135908fe13c85bd08de1df4498892915b22d346c38a8b13e608fa237c2791b82089c2de86391d861df4495893108de2ecc4688b6b11562b6461286830d122f8c3cd830114ae293c4d789e3154d3b0e31c82790b7a1df4753c2f71b82089c2288e1794ea27ac4bd83d888a324ac5d984510d1230644f383d914cd11462fd892b1766112c4948b4d12622b6443d86f50f3227ec4c58a6714ae1fc43fa845119862bfc429883f1cd207d4170837e83c709e46e081e30efa24ac498892917662b645a68d871326273c5018a9d14d629e462883f91d6e30e457f84491ba70aa40e0885d065636466d28f569b0f17c42fb897b1b0d0ef656a807905ce0ef41028ec883c716f40f189cf14062a743be893112522b645a68c5107f23df475b41e384f2370411385bd03c61df44958931176623445b588ab08de30943cd86830d121a040b582fd09e2231c2b689eb11bd309637a86ff0f3227ec4c58a6714ea11242fd867515921fb445f804d0a0d11be4948b4d148a277c11fc4511d6d078e03c860505ce0ef41028ad51d91058630280670d8207540f1875712d205842378a9714e61eb4765416183c61c2c4b4870d0eae1bcc11f860503aa019c360822702c211be2ad8b730ba205bc7108e7e82c30574302846f0f5a1df44958bb316d605842e78be3196d05863be892b17661a244948b4d12622b645b58161196e1e6c1d48c531b0e30945384d878c1a183c2f885f5136e27ac78f47ad8ca205b457c42618b42193a0f1c1e3047e0984706860503aa15842ea85d109a601fc0a4814d1d36245a0f1c261002208fc363860500ce1b04113891b03c6264c4e78a6b14f2296c32c810b0efa24ac4948bb30b9e0a0c0b082db03d622346e784f5121a1c120b0ca7914d61964085877d12562ecc2e7828312622b6443d844914b6280c4e789930d8e16f46c38a8f0c1a183c0b085ef1eae38020b0c76f0aa2374c0e081c31b521eb439b838706fe1fdc0b08e169b0f29e4535865902160a0c50189930d8e1d6403f84f502ba380248dc55b16e6174426987891cfd078e3be823f04c2383430280670d82089c6c8891b196e361c4948b4d12622b644958b6b19fe19cc74d817903c6) (ReplayFast.packedGroup 6 0x39fc55580fb1e361f7c269807f12d2249c132867305d22c1a1bdc82905b63be428588c5018e050c2ab808b001a0962195ca8d0d8229a432c8c9d13fe272c4c7855b0f660f4c1a88825051a23ec2fa84a7128223c4156892709b617643ff8dc30fbd0ab61778802851b2ecc5b58af7094d07be0b0822903aa2a5432c81ef129e23f44788dc3053e0ab47178927071e0a32156c16104520ab439e873f102a068475542ad83aa058411481ef152a19644a788fd11e2370c14f832b124e055c590837a83df08fc0f7428d92f2156c34a892712d2136c6dd423f80ce1b040ea839502c108a60b080fd03aa019c3608229130e27dc4e18a97072a2a243be892b12522dac5dc8b4d0bee1ebc3d98bdb0bea1ca41e9828d14aa36e41d4879b0de60a0c008835114aa11cc1e08a1914860d045824229979608fc14680fd04520584033877d126623a47ae893115b224ac5dc8bb30f660f4c3d787290d8e19645e98bb517b6370c1e082ad1492296c16d835108e6287c1a08bc3193236e42238e6e855b2f6c32c893115b22ed44958bb317a624cc4748f5d175e2dac3d787b3055a0f4c1138cc50856129c51c89451c66362c421817f0c860d442398a0f0682123a215ca530c3629021e0c55b1d3e39fc07d8f1b12d2134c42c8def1af6239211fc0fd0f661ebc394806707a608fa1cac5d31c42347a146cbcb05190e3e1c4874b02aa3a6a195c67304de2bcc179897d0dd6136403c86f31b362bf431681e5012e1a4a14fc55b09b636ec3ef428d851a07be0b080fd00ce1ecc1e987af0e52156c16b81ef0e16134c2ec86ed071e3d6a146c16101fa07540338bcb0d82156c14f806b0f5e1ecc39483d3051a399a14fc0111c4236ec4b4422981fa019c3608a6b04520a7c5e58a3b149a279c4d989770d8e2f6c326429f8d8229344f389b312ee2edc4a0894f11b22f6c3d983d308a2298c2fa8b228453019c3608a6b02c203f41148a3b053e298c3be892b12522dac6628b4d128a17dc4bb89e714c626cc5ed87af0e6e1df44968e2a853f01ac75d428d85ae33ac2098649037234da114c6c105ce0cac114870b09a609d466989210ce235e2114c29f17fe01fc1ca87c10dc200420b0c6c701fa075403386c10b7a08a44c789cb13fe2a545348aa114ee196464e8161148e064c4a687af0f661ca41e98f27047f0d4416b86c100d6105420781b9036606ec03f8d3700ae0a4c29f8241044202520c9c4490cb22ecc5b58aff089625142fd81eb0fe21fd44578dcf098e231c16f87d308ea10aa0b0caa114ee064c0b0894d0f660f4c2288f2682c329dc32c86c114d211245d986810de63c9c30b832502c1064e5508193129a1ebc3d9872907a60a7c3858e2f0d29064e19586c114d219642248bb30d021bcc7938617032508a607e81d500ce1b04114828d047e2a5c5398a5514860e9c16d896114320f34779423f8d8e19641e08993139e29ac53c823f14b62924085828305b61df40f5892b09ea231c74e87048783196436383c1193a15ec4db89eb12f6293c51e864d8efa186e16d83a7125624a45b58bb910f633145a688d90f6626b46dc885502d2058c18781eb1ed115ee32c8c9d0892042c3be802b125624c44948bb311a233144558ad9169a30644648bb50f661c042bd8d6b14710f064bb89b313ce293452f877d125624a45b58cc5169a23642fd8e28851b0f0454b877d125624a45b58b4d0f5e1ecc39483d312f238bc48b867109b60a344ba86e90de2053c136849b17e50f0636386c10cb20f044c989cf140629ac53c823f1492112408581f303d613d4382890d1226373c72f43c18cb21b041e0877d125624c4494893317662b644748bd3176a3d746298745198a23445d986590892042c60c82830af62cca1e0c06b0efa24a45a683c10f6515ee2fd81eb0fe2373c44684a385fe15d21e0c3d303df33ac0f742298d8e03f40ea80670d8208a41e089cf14062a5c5358a79047e296c32c8c9d02161df41418929169a1ecc1e989ad08a2232c54785ef0e090f0607e81d500ce0f04539877d12522d343d983d31d961146035826a878308a407e865908a232741e0877d125624c4494893317662dac6628ad9169a23a45e98bb50f663d742518a71149e129e46c8b2289471ecc6628bb30cb2306438085f11c050f0607e83c100cd114607e80670d822b841e0c06b17961ecc1e9826b85ae0d746f7840e80d71514035422983aa019c360822914d629e454b823f0cb2042c1418a0313261b1c07e83c1151e17bc38289130be61fe2114c0fd03aa08a4539877d12522d343d983d3053e1c2c00887591d9508a6033822904d61d121e0c77d125624a45d98b4d1b861ecc3ac84a684d71964173810b03ca0ed45bb422980ce03f4360877d0cb224ac4948bb3169a370c3d983d3053e1d6462940fd83aa019c36085bd01fa272c4ff8a9514d22a8432c822915361bd4395826b14ee0f04523845114b2128c5f18447087e25044a1893b11fa242c5a6861b0da21ec428889810989114654d86310e56196453489ff1396263c1b8857b11f6253430d8c510f621444154818d01221ff442d84508c63221455a894488a31bd41518aed0da60ebc48487f111e22bda1e0c72b154218141ae8888864f31443d8821507a60b4e172833084d72a6c3958a9515421bd44ff89cb089217c44fe8bd71aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc1ce83950742078c49e81bb068228821ceca6d15322a9454f86311ada0dc432c8aa3132e281c5488ee1088e1df462a892b03d6241c2e685f70dae1cbc4fa439594da0b5c54c86310cb22a8c4cb8a070b7a18e47488a21183a0d04495893d17660ebc57b88de80f32b5403c843519d62494385851c864b2a9454c8aa31ada0c94772439386e2019c55281d5153219645518997140e0bdc17383b507261edc51080791ada0e543608b55146e2a441a18c43127a24ac62a8bb305023c3427885f707610e5654c865915461b141ae8b0f06390e4e1da82f706e2019c55281d5153219645518997140e29ec03c8d6d153e304c5d98b6b08961a0c62282810bf60ec21bac55b0ba2134c5b98435002221643a986e51cfe2aac3c48f2312490c963608c1714d90b2e12b86d30dae1cb4262407995aa10d4492826f05e604641ce8199029e25a474d406780f2372403341f987ae1ed2035c75706ea1c5a033c0671dee185c035415385b62232035c0791542019c77b81d51b0601ac54d872b152a1bd45348659072a29dc22485d31da612dc0a941e39a8233aa035c0671dee078c6c1856100d633ac2e985d5016605c40fc41e380ce3bdc30b81e285930b3c39f8a0483c7019c77b81e303aa0a2e5aa839483c7019c77b861700f2078c54d872b03aa2a545508a7700ce3bdc1458a6908923b4c476890515de12dc2e9428b80ce2cac77b423783ca312a0f1c07900ce3bdc0f186190c3a2054167873f140a0f8c20941e380ce3bdc03c8a771542075411b86c505ae3a4402b8a1d0ac2078c52c85d31ede175405981390516291c07282c9037207e2164c2db074e105c209833b07a60c2c4a98ef885170b5c035845116ea379404b81b9051a01fa0f1c4351b1a1c340f1423780d639543a9873d0e7e20540d983e5082501e603c82370f42367c3ce8717194205c47588e7e84d70b5c39f8a0504d30d4416542658b5a201a11bc0671dee075403c83950c2e2d5203cc72100f1078658a8ce280f30e4c03c41538da2241447640798e42075403387c31dee2a5c53c81e114b601e411b8a9d02a61b0413482651d821514328879103660ffc02b826b09f6174a135c35d0a8a0b5c00885030eca132c26789a1048207ec412893684cb280c4e789931bde2924135826484d30b5c54e8a5b14f2075454b8a03139e264c7488a1f04d206e403f8277149209ae1358ebf15be221213bc56105ae0d74207895d0a8a004428187651e2e132c3a4426985ae333a11bc07900ce1f0c0f081d51dee01ac21a826900fe1b143d687570ea208dc0b88af8846f0b5c77b81b90826307c2b08589181a3a6a03cc0670f86078452d81d5152e29e450189cf13263bdc13c807d00f22a740a986c1046e37bc524826b04cb1e4450f4237953a0b5413c8a5b14f2280c4e789931d22015c50f826b14920a3413282150de6314411b85ce84d7196416d80e51d7e0d04559892b17662ee461c88ff00ee3102132c2d500fa09ac102828d1dda0a6410f827682a7019c3e181d5152e196477b82650d8901e603e8a5b03aa2a5c53c870d086a09a4362832514920b6c0a9828b00f206cc32887510dd63ccc3b985d480f310d438680791d3624dc2b48f6f0baa12140fcc9e90b25054e38682d50cb23a440fc8a1f0ad23afc1a085d51256054c1c78ce503ca0b22134c3151caa06cc39e873f13b1078603387c314f23bdc56a848f0d820b5c0f083bd086e151432885610ba606cc34384fb099624dc3b289d905e609a416089a1072e1e441d083b5080e015c50f8a490482039475f834103ca37cc495443780fe053c3d684370a32175a1decad500d610d46c6807f19d624dc3bb814f04de0e720f0c0670f863bdc24786c114d60b5c56a81d5152e19641db8e9103f22a7479681e10de6173c47685d3120a26a20f0cad505ae0edc0fc8a9d143e01f453c8659077a292475f892b1766241c57f81e50ba6078425b824d0db107e603c896903f231ca247c06703aa3bdc215cb2b0d890f0600d8abc87271a2c033438f97662ee42ef88c684cb1674132437b8b3a194a195c01d01fd0a361ae8205048109962a386c1146a2ca402a8a1f06861e0c495893117662b646e18b9d07f108fe17f802480cf1c84033422986a207be15688250065064e52982db148105861a88be681fb1a14279870480cf07542de80fd02c2019c54a8c6b1541019e0b080fd03aa0e4c07e816103de16f40ea80670d8203f40b081931b8208fc64e877d125624c44948bb316d6331456c8b4d17a608a45da87af0f660b5c394872b158627ec30d84a71b72291454583ab0f362de4647423f92ee279c533872b0f5e14344b3419382c203f403386c103aa064c1c981d5072a07bc6e08bcb0f5e1ecc5ed87290e561cdc1e989fb138e262c545877d125624c44998b6b15b223a41148e330ffa05e40bf864305da0d44412852f17f60ab410a8221008a1f5404a8af509362b4a114c70118aa0a043cd41938726064c0f7cf2d1961064e5e58dc10b7a1ebc3d98bdb0e521cac1e989fb138e262c5338a750efa24ac5d981931762306452285d30de60b5c13584f70ec9058611481ef14b208fc54680670d8229a407e8aa103aa2a5432c8c9d13fe272c4c781610ab615ac36385bd0656253c4a688f111fa2dac43d828d1b862bdc46c85f70ff21f6c42d837b148e) (q (ReplayFast.packedGroup 6 0x3da2289c6990a261a6a2dcc7691a9e15222d5c30b02a621922d3ca710f8a29ea2a0c255186d14661018bbc86df16e41b745139e8e122e77180a70ddd0ad62dc8dda802b0cf400a419385ae092412581d11916084c20b82951a5d05be1aa81930f1503fe3b482b50e91032e065816f01fd0e76089803083271c840c9409385d2024a1b0c44914d90b2e00b82ca864f079406c8c3e83270e7435e8541073a1af428c839d0d620c9c408819315321af45368a7b14ba1afc51b8a9106c2292c16d88871c2628820c9c39d0d7a15041ce81930d7a14641ce86b10d7a296c35f836114920b6c24585a70a250d861ce86b1064e1afc1b04193873a1af40c985418b32144a0c9c39d0d7a14640c945338b72363a0c9c39d0d620c9c40886bf0d7a14cc32c85410f8a28b45318a7114a60d842898f0b0326169c1d38c69067a285a2c4c2e51cd6302a2a0c39d0d620c9c40886bf06c2002465b4533873a1ac419388110d7e295454487c500120e741b0c56106c234941728db50ef200c43388f3c864f0c9c646839c894316645c543278a662fac1ce86b11b821afc35e84a114b62a9454e8f2d151e28d454b8a6b14f22a941aa8db1143e0c9c2a08a4905b6122a2a0c44905ca235c0f28aff11da23d45a68b0106f2314468982150c7e319c44c432786aa002446b81e515fe23b45a68b01064d12861ce86b10a663bcc1ce86b10d7e2fac29986bd0942243c1ce86b10d7e2fac29984a10ac237042c48bb108921bd43958d6513fa23b447a803f08e211dc23a8b01120a0de42c58c5115de1b4c2f885a7039228b44c18a530a82285a2c4cbeb11d512865388a4f14ea29cc53d84a10f8a00241b088888af725043cd45419a26078c271c4e3117a14da299c39d0d7a146228ec3c7159d14662cf85138ac2162c05985d08a1b2d3c52544f794ce1cac53644c79b7a2a62250ca750e5629ea247c55b13110a66103829888a3082460d444789e239ba21bc65914850fde1fb87bc885719ac34643bd882a104416a83d082db19440c7816d1de90e765f58066872b252c1d38c3a83330664033438385da0e0a1c9c33f13490e0e1f88e1b18b10b2e00c801b122d066631581990ac20b2c250862f0f7a1d0c70e41998ac218ac165862f0f7a1d0c11c862b033a06642ed84a117f90dde0dc8650862b0da420a40d38ce2136c06942cb8c561ee214fcf1b1cfd0a4e32c8afd0a661a0213bca390682283a10ec8fd18a107561498291048105ce10e8e8482b301b44708600820705cc0ba831e80f3150432540678e4201e40ea8067153219645518997140e2a940ac86c104ee3bdc548877d125624c45d98b6b177221ec56c8dc30be229ec14f8a5d0bee040c52583a705b6251462288c71c66208c4298a4b0b7a18a43168e7505360b2c19d834107c611cc51042cb85b60e9c582830b03d639a405f8f691ed6142a081c2d715462a6432c835d12aa39fc314862d00ae03ec6bd81031ada31543cd81e50742090404b88e4820739fc07d896902050a7e5518a99154a3bdc548877d12562dac2f88a7b12622b645d9831514960dc45368a99154a19645518ef715221df44958bb315ee24c456c890716d6265c50385bd0c5218b473a829b07ba0a7c6b68a9f1dc2251462a843f1c6607ac42988af05950a7e14f873f1c5e25e449243158ab619641ae82e7171235c45558d8103f60c5454f4375817e03a2081c55b1cfe2aac31680fb02050c563ef892484ef185c03c415980ce2a9403c81d51532196455186c50c2e2a4476d8c4312562ecc6e188a882071f7c74d892480f31c840ea8067153219645518aa500f2297413b855b02b23bdc081877d125624a45d98b6b1b860c545258be30de635b448d8c2f07050c560ea80671532196455181591dee040c360877d12562ecc6e18b6b04ee156c03c8aa506ba39fc07d83151ae22a7c1ba83c712350c5632285ab0ba9040e0338159152209dc2ad856b00f2297455281d51532196455186c5146e3c8424383151442310c1a1892b1766370c2e08e7f01f6040c73c8def06e9040e5488aa51dee17dc4838aa3132e281c6b68a9f1dc224f42fa87f5112e040c22686d7083e0ddc463437592d20dd218ac5b11a31056613b806700f2297455281d515322a8c5aa86c502b2292c18a826514410c5616d83a70ab619641a0878312562ecc5dc8dc306160364237415996aa156c18a8def0792151432881b302b23ce4555431586ba0b5c6f28b75081e06e417283e313620c7c73a807f1e32132c2eb415982b22dca13bc067154a29ec475806700f22a9455182770f22297452582db074e29ec5108add12c109de0ea842b04ee37bc2a2865103660ffc2b082e50ba22fec72b84cb012909de1ae82d700ce37945ba840f03720f8c73a85611ede09dc145c07f040a1e9211bc2171c461f54289847a83c7373c75487cc80f307540f18ef70516019c55281d500f235b40f18ef7153219645518a7b046e292c1c986c105ae29b460c8ad112621e0c75f833b14420f6c479423780ce2a940ea80791ada2b540f18ef7076a08dc16b835d07b6103a11bc06703aa2a6432c8aa30d8a28dc18a81bb0372288407f83430f0624ac5d982370d050e4e54c8aa3146e31ec19f8b46864b11c43ea41e380ce2a940ea8a990cb22a8c1c98a4b00f235b454f8ee5064a1b0453d855b0ba2) (ReplayFast.packedGroup 6 0x36742f083c0894b0cec58743d1804618ac68e405991b613d43f885fd05063052020c8431aee2052019c0410782210c40a80591cea1f1c3be8929169a01041e08843102a016473a87c70036006400b803307a62372020c843102a089c00d8019002e010425285a1133225c44958ebf07a125c600d8041002e00643fd87770a9612942ca80230b42266459187331086205416b8bb311a22c5435a89170cb2112457f802f0aea07944d7894a80830b5c02082cb0d6a2c52020c6171b3a2c8c39982271086205400d8019002e01042d085951332008c224854d16590106591873310862054113801b0032005c020837d17d225c40db89990a96008c2248b2d805e0f42591c0190036005c02380410b3a151c5e2405986fa025402c4b2185ae1b0468b4b158036006400b8041012a2c4e1a88248961f0f9c19b48e58d7e2d12421c37d0036006404a80171616252c1aa8dd91086245c16c8b2f16c61af4108873303e21964472802315fe23f44768d9d0a9a2232472c37d012a0d5419b83e71cea005c00d80190fa22c2c1e787a3078223943e289d8836f15644b8412f81ee06dc0974b078de6325a46ec01b0032005c3d98b830c0a23742b087fa8d9b17d42fb8e330d9a2e8c3fe4995932a29ea57cc2e516cd2bd602a84b495db1dbc1a0830a896714a425944c189821cb43684adf8f062b7c36e499f8c5630ac540491b93de18ac503457b9afa15ea064c99f0192246a573cd6d15492b8653f8a850dea2a0256ec5e70aea2b4e5358449152d033611080cc936326c403f44b18ab215e2229c20b00fd0c9e23a84771571091e20d847a82e705ec5428a8f0bba29e2099c3270ae9048e1f28aea8213196462a40ed87fe2e02022c5a502120da40298133055e03b40d78123008a05cc2c8847f09490116084805306d204cc07686c106d2014c16b853d0492174c25981d108fa0112091c05316a6014c1b48109055e06bc0b98123048d05ce0fd81730031091e0298369021204cc093c0ed008a2d92091c1cd00350426360810d024e0da4029812315ba25dc1be847d0212091a091c12706d2014c07680f502462b4c79e8453096211f4465837c95a7008412344539e7a114c6f7807f05a22b82093c12706d2014c16b86c10ba62b846f781fb0212010c22980530d82150c56984ae95c30924197840c95bb0da40298d49096612c40da84fd15ab37bc6d7807e95a70da402982d704920b94684810904420df423e8247808607ec10f8246959f15544634acb86820b7c06d830c957b2ecc36e81eb110a2dac32d8c45088e0bf41d788c70fea172446f4ab583ca122c32b8684955715345434aa794a22f8c51f44df94b2137c52345df8bbe095c36b436194f60d8454c49a9935229da1e8c37d012a0f42502c1431ed127d637d86fd0fe9248e00d80170032248a18ac1af062927965a48bdd0d3127860a181c3070927763e687d30fe2209c12783a3138b050c1c249af81b23c521b1c20906c60c724d4ca6908922a524c6c7070cd634f24c5c947040e01fa1e8c94b16ba084214bc40f082a33ac6f7829702eb05d41e8498985aa1d824c0ca890f922a5a4bec11f13ad04a62098129081d25de1ab805311950f0e4ef8e4b13b50b3616683c292cf2cfc54b4963903a2a5a34ec6bb0d390abe1b48d56814f0abc053495d8de61bb24a9cf6b0709220e238848d110524b61688d388c5718ac5f542018cde080434d49278efa2b7c64b4925967a1262490ca97149218ec51a491d95362a5437a8aa0923739244cf4913931a1b62143c28704e51c36133870d0dd5243e368898d0f61243653d8a6d149628dc5108015153123f6182812a91e73ab44b486ec8f7b1984369436f9a561c720c9c6bf03260dbc02b449b852a084a1cec057049505be1f087bc82571c846d88b63025605bc316862906aa0e74408849b003233fc4ec48eb81ca0c3a408c2cf07c62042472c009187523864c589c713f62b2a412c987138627dc56547fb808e258a095c3db02560bb41aa8de70ff6158466d81dd044a0ac415b839f1a2a1052095c3550fa204541ed88250ff615840958881055a025401984d50ba1232e1668221049122c66fc8a96811f19bc04748998dea2912444c11506f91d5e1798db282570d64440875706b222040954887842a07941224883988e164a095c6290c5a161c04a812a8eaf18a431680190ead220617683ed13c1219e7a583f890b3043c5ef48438086011419a4811882a103c0ba81bc900f1c6c5ec48038d3e004434d47fb85da0cc21fac3f50f791fce3d08bf919c104ae176812a8fbf0bb419989dd06711f063d987af07a61ca44bc47ad8cd637fa3c4c2cf0e0e1cfc3b0475986ae3a1a0c9c36b0326234a2dac6bd0b6a375a399c01700360064490470f8e661c3a1cec01d07391d5e3168f3a8c7f18e471243bf877e18fa28ac51515cd1d2e6d08c56894f1f14253470f8f8a1fca013c7a9004d0e76178839c8b130d242c446e5815a2c4a227c3dd089d1b862ac8e7c8d2b198475c4693869a383a26fc2db09bd0a36168828c8d1b19943fd468b829e3d82343c2db13c919362ac8e8a8c9316846d64645867e2fb231fc2e519451396339897c88431394210462f8692219a30dc2e91c7118060518c0e8bbf1394739442f885e220a2e9c3691389173e3878da688571c1c21545cd817a))) (q (ReplayFast.packedGroup 6 0x29d437a8a729133299c37a8a6483af01bc51a81d71492162619f8db11239075e03781d707f515de1f185888a3b0b9456b43fb9cd600da0ebc3fb03ae01bc1b3851d0d262d9449b8ef7042a1814784451d821e01ba1fdc06f078f0f9c01b41d7939a01bc1b3891d153a00dc71f83d307ce3bdc27c8ae680df0fec5a9812d067a140c1a1891d06761bcc0eb851d00fa0f1c0378b668a3b0fec0968b530686247419e833b0a061bcc0eb8d951636358c2cc88d68a07226452141d787c60f9400b8b1b05ca075a1fdc33b0de628d450f833d0686292448e82e51716147473583e503af2d9c0eb8c0307f61e9446b83fd0a7215dc787850283af0b941078d6303ae22dc5854b6785ca01f41e382d50f4a313c0ff810300620f3c064451d943e28d419e8a490676147451a8a1f0686247419e8a49172a36545c5833b05ca358c2cc86de96a7286c37a8a18969337bc208840f03720b5403f4b478c4a1efa5a2cb45032e00725a2c0d1032e007a5a1ced90c491cd65ed873517e918464948b4d0c220e52597c4490ed61b8c60c81f303d6373c27a87f0965b05fc0d54b238b422ab258fc73516812c560dd8022897719f425d40159bb2005257ccaf908a21464587c66d0131005664688fd14a2005452985dd149d00566d888fd14a216d4527854d1c1228e40c98014871f07ac1c788c0955706ec1a984149323158c5b28859044226424ecc2d707ce2e644d88ba1032239724d8c3e7135f0d442074999998a3c7a1c7c76b0ede0e3a220cc890d061a040f58440830f061c0c68f42828b010c0a280d692e316b42be8d5f01dd21662d0860a8abf1dec01344c18cc213022aec2ef10b112962b18f5085e30bb4252403785ca00da0adc55d05e103ce177815a813303cc04c414b829602620a2c145013105460a880988227044c04c40ef81de02620abc1570131035606a809885e3157c04c415b85e2026205cc0b90131007e00f815a803b00740ad4965942628542f38a1e929728ac2f38a28926f12042d28590924707f412082430d76015a3f2c0f70fc9245e08a8c30829b053404c429f8ab6136c22e829e85eb0bcc17a48e38b3a2e4246ec76b0ada1a020eec775066a077401840f581ea18ba2e5c0f90b95180e4a687b28b73180c548449b8936084c03e85b8802b293c5078a4d144a005452a48db943e29e45358a49146a005454b48cf8c1231da3b8c2db0ee123360cf8e1a916f16143bc4805842e2012108c21114dd222e515854d1451205631a87648223028404f874881af035c04c40438222010a408caab14f5201e15f82b10ec11086287825710b622dc048861308411fee04f88108b6f1acc40341018676288c1a08a0b020228b42db87c7021e28dc5878beb19d23a4a2dbc10114460d0450585b7144a00241f38ce9016116de51183db06760d0450582ed1bcd04b651886f5145d043622e869e8203288c1a0833b141606ec36687fb002e0f940868411066e20542db85ad139a04b40bb8101003a089240ac1bb159a38da3fdc1bb0a7e168432a47a38e4228d2399cf490f4d1b361678eb48607223447688cf15fe0c0c2ba46c38c4a2faa35cc71716111a760dd85b70ca9189e33288c703961aaa175c6b918b50ba617482eb0131189631286268d1719ac3838ddc8c4f189c00b42f585ea0262075c11f024202ec07540a78ebe1d8429f842f014e1bb231ac73d0e7e005a2fecc0d1a7d11063e78441159116261f280168ad31dcc2b3c6eb0a4a1bba2b2c6eb0de213ec26e45638aca158c04c451586a21f42252c3ed1d1d0f4631a801687671b0c5c240f181e202620decceb0731040e08181bc872b24ac498892916d6331456c8b4d0f36330c3808d5a871b1cdc1ea87b086fb198c6fa42cb8abe157404c877308c61a72157c455095509c63118e9884171a6c34c820b08ca01fa07dc0fb0af908e614a820e819f1ddc06742118c1229c2052c689130d026e2b485670133026404d409d86ba36046f789b08137027404d8016812b15642c040678e1615143af404799d60f7c2094041837616dc1574037869a379a011c36916f9006e280857880330c341848167050a0eca00bc017003600640118721126d008e0528e751086205400d8019002e1f0c3be8047004601042c4803680830df404a81b6806f210c40a87c31256252c2fd803304220cfc4948b4d10f62ee400d8019002e233401b88e3072a009c6b380410a2a1eca023c01b002e0064023856b108620540198211014a39d43e1877d125621ec5dc88cd11160df404a858912960cfc033876d036e238c1ca863f004e359c77c88210cf21adc0af8964836f0f6c66e4067918e366416c88e307b60ce2023c843102a029473a87c3006608443be893112522d3411c89230a9624cc4748baf115624ac5d980190036005c02388cd111600dc1be81b7163e2d0c3fd85950e66266430283c10c6e012c1a187af0f66019c394873707a62f2436682790b820b2c6a2866b0e0e01fc37587790d361a2c138838d192a083211cc54b014a39d400c801b002e011c1be8c770c0a2c7c11c40a59086205400d8019002e18ac6ce83d10f0624ac052854d00461e8c2fe43d186fa025425240a58036006400b83d1122e196446380a512960df45cc43d18032006c00b83d11a0624da1e8c0190036005c1e887210bfb27641be8b7f0c56) (q (ReplayFast.packedGroup 6 0x22322dac0ef0afd0c1e37d83068a430d440e6833316ce15dc290859289530a7437f8701158d0db63908c8d1dba0f3c70488fd1022167c2da8b970a662432148c1b3008d05de15a836d037610542088ec1052201fc0bb86551cee12a44e648078dd61bbc29284dc8fc70e5c3efc3ef07da005a3dcc0e5062504ce5d988d102661a122ccc59f0b321e163ca812b825605ca3b8c7770af11d2608781d7195e073430f80168deb0d0c02588ac8b9b03a400585cc8c67391c4ab87e28c4319bc587461198f22cc4252460b8aba26422c4c5ed0fe913f603f864b09fa15e2281c7430c4912ce3dc8b6d0c4912c60d9801687b319642248b5b0ee10f4650a80e514dd0e562598748855f224c35742ab88fe0aba146c61f0c99075e311899c82cb1aac15586a480df1e54037891d02ca16643ca806f163624720b2c79500de059448e41af83361f7a008c79500de24740088165916e23f45d840118f2a01bc48e8011079e1622008c79500de24740b28ae70de618245708ce70b32004425841658f2a01bc421891c825f1d7c3b282d70d8901be6e081d70f2e1e54037858911321df44988ad9176a24cc4748929169a24ac3bd8b7b0de604bc37a81af02ca2b9c14687af0bee1ca456b817f0c8635bc2978394851b1e5c0eb879500de162444c877d12622b644948b4d025e059457386f5035e37045da892b16f6183c2fb8ad6835f37043ca8b1f15ce18ac6b7412f8f2e1e540378589035e04bc57341af95261bf44fb877d12522d344988ad916f62dfc146405386a21694029855d12ee318c2b181af0c16361400b41d78f2e1df40b2879515ce01bc2c487971b822dec5bf892b126224a44998ad9169a23a45da81d7152627dc37e828d98ee314475b83f9055217dc42e41d780de16243ca816515ce1e5c424848716f62dfc37a870113f6075c0bf828c83af21240eb860f051b17dc4cc41d78bee30a4321416580de16243ca812f8c56178457040798c660f42037c6f300f205942a38b430de605942a387970f2a04b4037877f12522d34097805500f218143bd8ae70f5e1ca43b2875f1b7e0b3c0cc8ae10bce22dc2d486551eaa06e400b807f0a4e27420b2c079113218840b282d700f218143cb88990f2a1df44948621169a2b9c3d983d30f5e1ca40b286f30eca191c5ce4079977e01e2096c2d707b101e63bd87971b821bcc3ca8ae7051a04b4037877f125624c44948ad9169a1cd40b288990a8e01e416a8dbf0ed21ca40cc8c9f15c218442f681d680f30a340b288990a8e1e5c3ca806f0efe24c456c8dc115ce24a45a68735125604b43bd86f316aa22dc03c81d70c22327c2f385028c231dec379818d0c261ec4281cae10e520e560cc875e860f1bf463b8eb710ba0fe20ebcdc1176a2dec5bf81d715ae1a54549407982ba01fc2ce807882cb1e5c3ca806f0efe24c456c8dc115ce24a45a68735176a22ac5c9892b025a04bc5a986390ef62dec5bf86f3090e012c3628165058a0b541678d7f0462070410c83070ebe1ca464f87b10d4a06340eb805b064e185403082e3159d0c1e141852f0a8a14fc689807f002e19fc0ae8179104905960978b530f2e1dfc4988ad91b821e545738929169a1cd44998baf16fe1bcc3b4876116161514394829b0582327c3d8818d03ae0594281834916910a3637982d7060e06cc0dc839507b20a3444c43d98a8e2c5a146c3d305ae1e54573812f0ef61e5c6e08b7b0de6121c02b877d126224a456c8b4d176a1ec43d98eb70e5236f44fd8c4d0eca06642a2853f15c201fc00b80970c260f7414683d90c210e5616b879515ce04bc5a9877b0f2e37045bf86f3072a0cec1a0840f0a0637bc1da8545170a1d943b4872903321b0457088990efa24c44948ad9169a2c7c1c687b10bda0f5c0eb4395860e06e40d982d70f2a2b9c09786390f2e37045bd8b7f16ee15142a3853f00fe015c00b82790f0a0a6c498892915b22d345da8735176e27ec54989af0f2e24c456c8dc10f2a2b9c4948b4d0e6a2ed43bd8b7b100e06645708395177a0c6a403c2d70de6201c5894bbd8f2a2b9c3cb8b7b072a0f5c5c2835111012ede37a8c771d6e0fe44fb818d10ba17b430a4b7785ae1e54573877b0de61d943b4872903322ddc32549af874226ba183c2d7060e2e725d2c53f0aed0c1e59d8576825f0c1c45b826503761dec379812f0c4a0b3c1f48023174904be37981bb0c0a0c1c45b85ad0ef61e5c3ca8ae7176e01bc64f87290caa16b42a285470a7e1b144e6876105aa0b3c03f8017033e04ba5dbc6f303760b5c01183170aed0c1e3c88bb70c0a1dec3cb86f30f2a18ac0cc861d0c322b9c00b82cf0efa1d841838928976f1e545d8c5e715c12e9676c87430a8e1b143b04b9d86a210523c3c53f0f0d210e6748d0119ee210a3aac1b30eaa15140234b958ec614f400b4b8594ae1bd452a416581c205945f84b7f8dfe1bec54945218a4e14842e84b7d8c3e2de6311801696ef1e545708cb30b1216542f388b696e70f9c01b89d896cf18b4314801696171d846a7874891c30b3c3b0425184a230da2c4cb0b1511075e0eb8a930e0223820ebc6fd0dea2092037c1d70b1201bc19d86f316ca00dc75281d107f6043c1728b6707fa0c725b3cd4f062e24dc3624b0b8dea2a2a56bc6f50e0227ec4cc45899b6201ba0ebc1d700de04b42c48502916f) (ReplayFast.packedGroup 6 0x15bc2a5867702d213d437980d900520cec3ed8703101e1b1c074811706820cf453b8a3305ae1ad42c08463073b015c4658b0a816f2ee416d83a7061e2dac0b48be309ea1bcc06c802919c605dc077887b00de1b1c05b856f017e0e740748341067a2a5453b8a33128a1fe442d80331ed200346fd85bd1bd23622019c7db105229dc09c85c502862a0c0bc80d313723a6c019811303990e765b583a717c613d401a80ef10f60b6c404880f10461f6c4a2827d17762a641c283d70b8a050a05bcbb905b60e9c1878b6b02d22f8c27a802919c605dc07788c7016e0d0406d89cb152a373449740b785b6231c5b58be300de1b1c5dc83a7061e05a427a8029006a03bc43d839d13862a64381827d17760e1405e86650cc61f5c3ec8829101e216c05b85e701d10e765b583a702d22f8c27a802901de21ec16d894511821f6c3fc8829101e216c2e68f690bce0e721e6c7730eee056c0fe83cd1d9910be31c88de873b2dac2fd8be310f60b6c2b780df118e050c0c2839c816f0f541eb80b713890e762858ef9073a02da1e0cb6b0bda2f8c27a80ef10f60b6c2d983c087ef39a428543c18b5e231a103c0ef16d62f8c2f6820713e90c565b58be30ad61bf41d38c4509ea18e40778bb905b62c94582830b184e237c06c89f51bee15f441f85ad040e001c01c89a3132207da103c4f501de21ec1d382db040e16cc46342078cd21bf42f141b5881e3b0414b417587ee1d042588606806b2efc01a41259396263c55c40358c5605dc43d8bb9074e0b6c2b886d7151a2a240ba8207006a2a2c335873b0cf61bac126837f07a610bc7b34035977205dc36b8a8d024a28b419f8b05104200d431581c7130626fc077887b05b617ac2f681b4840f1b5c0928a2d177205dc546833f160a20842b88a89130626fc3158035038e03bc43d82db0e0e1c746b7815d0bd606d63fa85b3123d04961f3879502ee0b5c2b886d715122ee45468175074e0b6c17b8125061606d438d8351052d06d616b86b5189a353c2a48743078229c418a8ada824b0b5c35a833b0682092c20a8a17024a06d4660894682eb0e9c3ca82f706e20794671833f0682040450b82d7040e0f9c4d8817500451b5e0bb862b006a17840e3442f8a4610bc34f45498d6a0b5c3508d4f0ed21194231854889d71ad416b842786a2092a0e3ca830f9229f201ac5710c5605dc0778bb916d60e9c3ca82db17c61bcc27a8173138236240e3897f14fa17dc21389f50dfa203441f87f109d62c14185891f0ad6152c75780bf0876118c0748a61183a24c44558839001a00d40fb44eb8c560bdc19f83410202285435a82d707ce31346a783150e863672213c99f038f18ac0bb8d890ae227043ca81730bc2071c19d8341142e0f9c23941c7874e2dac2f08983137e17b42b58be309ea03bc43d8bb905b62c1418582830ff21fd442d880d0b66231c32b85af038e13ac21d846314c61dfc49888ab0bc617347b4804b084e04ea2f1c87b1bee1b2c2f145b38b8a17240e18686884f109c24a45718c5619dc5b581770ae22a0c53e87c90b6515c62f085708cf71bb41268c8306fd15c65d985710cf607cc57e467b8ae217ac2f68983137e18ac077890705b61fd46158d6f0cb6231c2e185c904aa1b5a2b8c6770ae1178e09d83848b6715c45f14177991a05da2d7c2831cc226ba2b8cc2b00dd145e2f38a7a879b09340ec8cbd06fd0e76045814282ef23f40bb42b594260ad419e8a28856b0e9c16d830b160a0bdc4d285e3086105de5dc83a705b605dc1ce8a6f14fe05ec15a8a15180a2e3451542b58d620ad21cec1770bce145a0bbc3a705b61964463817714de0e74445859911a50e765dc8bb303e215c418741778a9a21ec5dc83a70f2a0b6c17b837102e617142cc838111a60f4c218894b02ee338c19e8a1281df0f344f580ef13fe2ee433d8b0503ca0e744ed81f113a10e7646986bf06d60b5c2d985af073919ee6d58b6313ae0cf44ed40ef97720e9c16d891b01b20c2c07787c30f92281c56789f281df2ee41d382db12360364185834113ae017c02d8083010a01740408803104a0c3c0f581e506760e4c4ed877b079a27ac4cd895f10f62dac5f18c450de601bc33d88c705ae03bc4f785c50b92215c7b440ef81a60664077821f0485246e48d89ef0bc227cc1e68ad79bd227aa48dc3cd13d616f42ad891b0afa39fc21d8ae115ad2c3e59e877c95af1f0c3c089311156165c46448038ef60f344f58bb916d60e9c16d837115ae27bc48d855b0f862f8c37981991006160421d8ae108c62c3c3c04ae18ab615f41a0859b13ad200e06c830f03ca200c350866b19dd2b5e1e689eb17722dac1d382db15c22f8c3e187c9140e27cc5678ad695c31bcc2f08ae113e52c3e49888ab11912b86570833f0682276c4eb86b505ae2aac6a7857695c30f344f58bb9074e0b6c56bc30b01b237a2567c33f0682276c4eb8ac785ae0f9c55549d19bb227da1e6c56b0bce27bc1e688fd13fd0f362f3891b13de17c44f983a705b61f0c4b083cd13ad26be33d8e64933b118c2d4858293230cf41d385ff1786089c17b8e0b1aba20b44c88783010e00ec19e8933175e06ac08f49918ef61e5431c8f210bc218ac4dd497785ca2d947528de692af0b94649436d96c60db2486c36d146e0cfc55148b785d21de244cc2e51df9224e32f881185c2)))) (q (q (ReplayFast.packedGroup 6 0x20a441f8c45053d034e04481770f2a3b54019871516d60e9c5f186f30086079446885bd0332034c33b86a1087609f413c8e27062b015c275427982ee1e5476a8715044e2dac5f183a709ea010c141802b01de21ec5dc82db14e2284c13c85f7068217fc60e89f50fb624a441f8829053f2d340fb878d13c1034e2de803316d60e9c0bb879501123b545f1804311a201bc36380d31de619fc13c827d8be219d450b427997720e9c50983410bfe03a2069c55b16d605dc3ca80891daa2f8c379806f01a61c540cc82d7008607941a880f30486087c089852081d32dac5f183a709ea010c141802b01de21ec5dc82db068234d43ed87f911be1c0c414885b183a07ac7b4892902862d343c6403396d605dc3ca80891daa2f8c1d384f500860a0c379802b03ca00d4077887b05b6362454681990be217dc53b87f910b603a451985af05ae231c1a8824b0486015c10f8e27152a24740f58c4501a63da405c803281d30bdc1138f20811305dc1d382db04fa022450e8bb9180a0cf418580d91bd229da044c17704fa0224074879505ee0dc4519835104f109f604480e90c722ee43ca83710f86029c13e8c27027109f617b833b04f2040209cc2db01de010c0158b6b074e2f8c27a85af118e152c14187f910b618e443d8bb9061615bc46f81b50b8a001c4db83151ed1029e0218b6b0f862f8c14183a709ea00ac077887b17720b6c1c9855f067e3be41858c270e06029c2b7827c811318e4021802b01de2ee45b583a705b604e43e18be309ea0a0c04483930abe0cfc6138b030e062ea436440898f8605dc04489a3036a066450a41b580862dac5f1828309ea00ac07783c10b1102260218b6b0f862f8c14183a709ea00ac0778bb905b60d044b08d35036a237c3fa8089078104e6021802b02ee03bc5d982db139628740cc8a83027228cc35a86c1152a29a40f981eb0cb2231c57b85c90b1104e60bb804303322a0c0778bb9074e0b6c19e8d350bfe17ac14f40e98c7205dc28280e9027211bc0cc8a8288df05dc4e58043005603bc43d83a705b617b42f583cd07021a1c13d8db8879b17ac2f681771396010c07782db0b8a04fc14f8a330d6a2a540f9887c853f272c015837d03d904e62828043005605dc0778b6b0f862f8c27a8283033204e42b581b51346285410385ed0e061fd40f883c0836b010c5b587c317c60a0c1d384f5005605dc0778bb905b60d0469a8b0311be24c44738ad9004e36e42d78bb48273010c5b587c317c60a0c1d384f5005603bc5dc879505b625941a089611a6a2c0c4db8a6f1b72239a074c53f014218e402181e516d60dc407487c317c61bcc6a7875f05ae0b5439e852b0a4a14a4037837702721a8403f845b036a175c2b08cd101a2164a0dac04316d61f0c5f18283074e13d401580ef17721e5416d896512960d044b08c1d0abe34d46b388de81d314fc02181e502ee2ee41d3879505b60bdc1b88a1d01d229dc0728c05061628cc19d82d70496090c3b48057036a0cbc47140e982ee010c0f280e9146607c454a861f027314fc1e68d4f0d420b54232837700fd03a616b835104960a3402b4043806a05dc5dc83a70f2a0b6c17b837119c60c3c19d80d900863bdc09c80e9053e287419e8a3305ae1ad413c8d4f1aa214fc1e6c3770e390a7e01a817705b60e9c5dc830f01b2010c3ca86491ded05a629f869c81d30b6c0bb8035074e2ee4671830f01b2010c09c8a950f2a3bdc0748a33067a192450e40b7837602da074c03502ee0b6c1d38bb919c60c3c06c804302721e5477b80e9143a03940b48a7684fb171446f427985ae15dc20a81b5036604b400b8057119505a65d98659118e1a142a5843b08dd03a60bb803500860b5c11382db074e2ee4671830f01b204e44e587951dee00a443d8bb3022e2c540dd834707a615dc43888731df202dc405815f017a1b040748dcd139104e63ca8ef706821f0c3248a20816f14fc6a787671aa2181a021c2db053e03bc5b583a717c613d45dc830f005202dc33b81690086247c38140a796d62f8c0bb887b05b6231c01386cb0a15010e5dc82db074e0c3c5b5816917c6338c01a817710f609f45dd8385030a02f402185e711d6050c4138875014e15c455140a797720b6c1d38b6b10f62f8c5dd804311d617c42b586fd04f202dc3798ce30f2a0bdc19f81010d6a029c50b8a1b12ca10ac2b087890bfa005a053c3d3162a17c42b583d30f2a05cc54580d301e63202021cbb905b60e9c187887b16d62f8c13e8385017a04e45dd818507a61bf414f80b702d21bcc06c8ce306761e5417b84b1067e0d04463810101d2195c4048823028616f42f0804314262c540b940438d6a0dc41e6869b0d3207f422e80f301ae1a440218a17143618d405344b197720b6c1d3830f10f62dac5f1827d070a02f45dd816919c600d40bb8aa314ee12c4074880b10e615c6013834689632dac5f186f3016e05dc37e8a9b0cd632e416d887b177600d455183d517720e9c187827d070a02f409c8185053e0364671833b01de045c19e8057146613ac35a83cd03fa1a64465845d118e199433180f3024a035c2828043002d0a7e05b8bb905b60e9c1878b6b02d22f8c671803502ee03bc43d83710a9615bc05f84b10dfa09f45dd8385030a17140a18827101a03a41a08a9b14ee2a0c335829f0a9303cc3bc44b1817e) (q (ReplayFast.packedGroup 6 0x81e10389d7015a02a40e189ff03ce03fc5018b0312622e4c118821512662ebc3e180ab0476278c04589df05ca311c19a423b85da32d2103c0ad0152070c4ff81e701fe280c5818931172608c410a87c306a62d9469689df0116278a0bbc1e7038627fc07f8a03160624a45a68af107a602b40548931172608c410a820713d63a344eb80ad0152070c4ff81e701fe280c5818931172608c410a8933175e02ac0bb811f01ca04144ef82e50671081e05680a9038627fc0f380ff14062c0c4988b9304621f0c64f860512522d3457883d3042a24cc5d787a9044e02ac657855913ae047c08283390b1a0bb417285951e42278a07fc0ff040d05a617283cb1df903fe11382f7047624c44998b9311562ebc70283c303ca079c0e189ff044e03fc4f9863f0fe6278a07fc1c313fe03fc4eb816901b2039456b40ff8e32079c3d485a1021e03fc4648ebd15c903fe38c85470d662e446f685cf01fd08ee0e1878313fd081e42889de83cf1c940e189ff03ce1f244f98bbf140d079e0e189ff0efa281c0e189ff03ce277c1038343078e275a103c1e713be24c45c98a07015a02a4118821500e507b6082897c80e70b9403941e792622e4c50381c313fe02b4054833f011608c44f1821507e20bb419c88cd02dd070e3928599163506d61738c031b2a074411280a3056e1f8a0cec33f05ca277a0c2c9ef0c12281a0bbc343179a05a605480ab068604820b1c33b07960c720a1c9f30efa24cc4748f5d0c0a17842f889ef13d6156c21a88b6827f1ffc5a24131867e2c0a074c4550afd034e05480af163a125a05ecaa51e5a258a053c58108762ad204bc79b15fa23741d583a911263d62045c007067e2dba043c0071825010e2ad84350ba20ba4269809c804f0dac16b86bf11ca2da412581d10935008e721871c800f0e9c3ca82db05ee2ee40bb803500462a8c0038a37121a3c841c9830b153203640138bc311fe288453d85ad133a27346c9402797720e9c16d80350046001c486830b01b205dc17b87951e42009c2f38de914f500ce7ba88ee804f2ee41d382db006a008c003890d061603640bb8aa3146e0e4c54c82f70f2a3c84543802709e217e42768a7b133a124c53685ad19521e0a013c04300562ee401a817700462a8c0038a37112a03bc3f882f70f2a3c8431c83a705b6243418581e713a6237c6e780df118e198c0f64007810e00cc113803502ee008c021802b01de21ec5b583a70f2a0b6c5488ef70bc22f8c14184f50fb616bc41488c7004e001c00581c312a5021e01a802305ae00cc0bb8aa3008603bc43d82db01160d045108b150aee0f4c05b850b1df206640e1827b150e04fc043408b806a008c02181e517722ecc1d382db061603a40458a99062a00d4011808b15321ad41d3804303ca2ee416d830b01b20b5c0dd8369162a02dc1218097033a1684098408b806a008c1d3804302ee2ee416d830b01a602f416b803301de07cc0f58087014e28840458b14814f0b6c0778177006a010c011803303d62ee41d3830b01a602f40f980871766079407482d7022e029a074c0d905ae04b436086f30ba628840728a7b133a16a407441398876325a069cbb9074e0b6c18580d9006600d40118177008603bc43d8bb307021a1c1e981c304f62c5451085ff01ca29ec04380d3025a26742d486f301d32a6464b843b0b05034e1e98b1505ae0794053c057084d021e11389d300562ecc0cc86b50d822a1c54c8a6d0f960df457b8abe806700d40118177154621ec5dc83a705b617dc0b18c2715220e041a083d3162a2882013c04310f6142c77c81c30b8a001a011c03502ee1e540198005004e3bdc0438022811702dc2bb402390f605dc0dd8a3300460f4c77c808b014e068413040a7837628cc01182d7012e02dc11d8e3e811705dc51983690086079416b824303320f34541408780660d4c04340898a7e2ca2043c177006a00cc3ca80271dee089c0dd86cd1c7e27345c3816916f1009e0bb8005139600cc021802b01de21ec5b58be3050613d404380270a16070c044822703e21c0c365804300562dac5f184f5050603bc3f8803502ee1e5416d82f7040e231c7908dcf085d02265b58be309ea010c141802b01de1fd40bb89cb05b616bc1e08007118d009e021802b16d62f8c1d384f5050603bc0198005010e1f6c43b880f02ee045c5dc82db004e16bc1a3830b118e15bc1ba408782ee21ec5dc83a70f2a0b6c17b837102ba17dc0b18c27151a0e0419d81bb07a60ef2002c03310f62ee41d382db05ee00142fb85fb02c6309c0538381067604041e982d7155611cc538400596d61f0c5f183a709ea010c141802b01de21ec16d87db0fea1fe4414883f10b6022438a82270b5e231c00281b5000e002c0e1837f070a0f5c0a1400780862dac5f18283074e13d4077802b0ff2216c3fa883f0fb620a443d82db03ee31147b480c70286022c0c283f6800b00140438007137e07dc2f08c4514090226021802b16d61f0c5f184f5050603bc3ed88290fe200cc43d82db05ee18e40dd80a70b5e04e4463810100460f4c2858ef90386031c2e288df0286021c6e7403382ee1e540448ed500661c5411380d301d217844df81b481d32dac1d381770f2a3b540b9856b0e2a089c5f184f500860a0c01580ef10f62ee416d8a1514fa0d0469a85ff183a1f6c3fa80e91252) (ReplayFast.packedGroup 6 0x270c498893311562b645d786af023a271c07286b50cd61c1c4db8cb9017626ca066c14b0efa00f401f893115b203bc066414b8f861f1c4e78207137d03be1048f7106ba1ad410482d7049614646f783c90e36251c350866d1d461184093805681a719b466540cd8faa270a05dc98d092902be4e186590d7a1afc4d989a71ca20cf40f88aff136902ae337866d0b6902a6137826702a2051c268807e804f064c01340438086070c4ff4089925624a45b58b4d0f36304457840858a7e005a041c6c10a8e33e43128b210e82005c0d9865081030b2c70a405f800e2dba02ec71f12b5016e0a5807e8087016c4f9808913b60d4405d89df008602a4055805d14061f2402f878113c624cc3e88d2d175e07b202fc0430f9203bc5b7405b8112276c1a880bb13be010c02e8a0300b6017c1768bbf13c6281c002c0050d9d017e04489db0176277c02180a901560ccc640810513ae047c5d789331d7d016e02d80bb13be02244ed83d307b60f9c2bb89e3140e00143e1894d1d6e1ad416b8d4f0e0e27ea02ecd0300b7010c066877701e61e0c02d89f3177e034c503819d065a15dc30f859280b70334079877700ba017c0408083010a016c41280d302c6275c17689e301e602ec4ef80430112276c05480ab0f0624ac4998007175e280c08f80af020a281c0e68ca682c7043c63f858f13d616940f389e681a7010c238847f01a6279a066c0430f06017402f80810106021402d8825019a281c0b189f31256067405d89df07b6278c0038a030112276c1a886591b32152c16b81a90e3e1c5c4ad8d52835315dc29f808913b60b5c1f2812d0eca0c5c4f38aeb03ce162c2ca89ea833b24ac04489db06a202ec4ef87211406010c04489db0f8600144f182d7081e10541d08ceb036624f42a281998de6205403740cd82c627cc04489db019a1b0a0c2c0071735058e0218783008602a40558933175e058c082811f021e275a0b1c163140602244ed8351015e207c50340af92661f1c05741778a4e15da057c8e9015602bc0bb89d70352190a0bbc8e9175e02ec4ef8043015202ac05781210c86039430289eb17d6123c0c241638112276c1a880bb13be010c05480ab0f92058c4eb8c1d125624cc0778baf13c6047c1ed81050665058e3e48043015602bc3c0893311d2066432140bb8112276c05480850106020402f805b015e01741a582e50176058c4f9804513ce067449888ab093210ec0ee882503ce27ac0bb80f90b01077604489db069602ec0b189f30412172c0b489eb0be2280a0cec0430f021f240ee40bb8112276c02180a90156275c0ce89f3017627dc22880d902422ebc4998e3d1956280a05dc9d705ee010c05480810156016c13d89e703ce1e0c4998baf0242047c07580bb186a041a13dc9d7008602a405584870f0624ac498893317662b645d78121023e02ec040805d010a02244ed810505ee266c4af810716ba204c40b8215107a322445187d508f6003420d81f50d09081624086df0b1607ec2b141e7808602a40578449124a1e0a0cec08913b60d2c0ce40ff86961aec57c40b78d6a2be2021c0b713e6010c3e38a0701eb2fac6748078808702dc4f9804313be0d044eb80f5140606a405580af01fd06a604280830102017c02d80af00ba18145f58a070f8e18240d489ef13d6043c2b089bd1a06164c2d2882508e2279c5878c0681eb010c4ef834113ae02dc4f980f5033306a42f889ea81eb02dc4f987c9015602bc32180b713e61f246434043808602dc0448b7313b5010e503808913b60cec05b80f503ce280c17289f30f8e1dec04280830102017c055805b015e01742f085f113de27ac0cc8af9104a310c4958933084623a44fd86430c0a010a0f3c2d70c5e0f2c5f3841707ca39ea07aca07016e27cc04489db05ae0cec172827b140605a41e580f517ce081438b857706be14e40f3427b8112276c02287c70efa24c445588c9087617c44aa89ea83cf1dec3b287690e52066465989ee816f0cec05b89d70682277c0cec19d0112276c5df8207140e280c3e181e70efa004616b892b12522dac5a687b10f5e0f4c5d08b49081e06cc1d086350f36004413cc6b5179d079e04489db177e281c1038a030f860b5c0ce877d125624a45b58b4d0f620f4c5a4840f0a8a0e845ea8764833b02244ed872903ce2c844f382e5033a281c04280830102017c02d805d0efa24c445588c908761cac4fd882b104a11244f58559166d081e16b83cb189e06e435c41e78112276c172819d140e1f0c0eec851140506761f380cd168d02de0ce833b02c6277c3bd808913b60214041808100be016c02e82d7162a3a0456783d307b615dc1d08a0713c602dc16d86b503321df441289ef125624a432c887b169a36641c085c70f65067619d816313be06ec04489db05ae2c547408acf0aee281c29f87c31406256c38f87330ca105de61e81fb02b5058e044860b13b5050e07984550ee103fe6438642815b0ed45f04089838627fc056834313ae0cfc4ef819d0676079c1138b65021e00dc1fd8977042a07741e981d102c6280c3e1877d126224a456c8b4d18a21ecc4fd86050286168404440ad83ce05dc39589fb0e5202b405481c313fe03fc5018b0312622e4c11882150f86089c103834913be0f0c04587070cd6278c17683db12f225b43748b390672044c13684d7002d))) (q (ReplayFast.packedGroup 6 0xb3c3a78b4689d321bc58240818d66118c2d4854701022bd2258c1a90ac512a61a485450a7e15dc5a444a783e2331a24fc2d71d210dbe35a82d706de313224dcc77146111be182846e892f29140728a1a8927081c459448f8892358209fc35507b604fc199833107722d141c482f10449067e33587070a2505be0cf816e88df15ac3c244618756092a127c72100250546482888d0da21b4c17084c3097a093c1d840139552004a013c1510731004e6d88c8d14f2210c22980130a9a376402b8461004e236a230c453191a38240b94453991a23f2228c6130f6911060e88224819334c4064443590aa079a073c0df01ce0ec2217c4831a350fc63b682dd05be1a14007889a8157118c65c877301550f7619f81f116be1dfa1c9c2c702c6218a1c1cde10467273471f41b5812e1df454140979086004e04b8a7d046606d400a8721150a0e9c16d8b631456376453f838314de025c53e835500262984708833d0a6628521c1c097079e29f20dac13f077233ac04b8a7d036a2d8c1c18393080a0f7427282cf044a08ea1eec7530b3e1e4a1c9c70b0a8a1d9431a81b319350e0e675870b07be0f741fe863505231d9429f85450522005a09fc3550fa20f6c09f8bc0836b025c53e81b50467382451f41b59502376453f8721150a2d8c5158cd911da2c041b68c51042a0d5411d40978c720db45b18721150a1f1404b801500120e0c2508a6e812f2d8c04b8a3f076a0f6c0da4097870629bc5d68a6116c628ac6d58a150096376453f8721150a25fc0f8833d012e23c44268869045e08cc150839318f5025e1b6838314de36ac50a8b6314560cf46ec8a7f03e22eb4530804b0e422a143e2897f128225142fb85f5026a217c71d884b17663acc04b868508762d8204bc33d0eda197c04b43838c7215ac0d7c72102e5067e1f887bb0a5633a41c1819f035d10ae1738cba884f0774423821a884303cc0898030882f22bc07443f78ab2332a1e6c0990af904ee12a813a8793114c3d240b7869602da1e3c595151d0f0e14083c182d608f21decaa30db62a621d9c6fd0df603a21d8c1ed01d1025e0f88bb317723a0c186814b01b6081a021c043012d04960218124807300e40218b2e860f010c1834393808612a21c2c04300721102030c039008601821bec043007226621b5c03900861082193c03900860c9a1b4c0390086387a02cc04300b10d9e021803915790066021801886cb010c01c89dc86bf010c7ac435b808638020f1c03903c50d660218039094d056602181588527010c01c8292869f010c1d8434780721b92196c0390e950c7e02180390c290c5e02180390a1104ee01c804302750c5601c8dcc85df00e40218e2c828300e4021814085d700e42e442cb8086217215bc0391b490a7e01c8dce84fb010c705427b8072010c4d6424b808600e46dc423d8086237a007c039001d08c601c87d6841300e43e7413d8072010c09e420780721f4a0f6c0390f99079e01c8043156d077601c80431001070e02180390ff906c601c80430fb9067601c80430fed024601c80430121064e02187da82c7010c3fc406d808601b20a5c0430fe904d60218ac881d3010c3f840cd80861c4205dc04300721c3a057c6c10955010637885230ac900fe1748127063d00f62d88ee705d21ddc07c80e880771f1c5e58b828073010401e803f0072195c3308659138e270c383803b0d5a1ca4358868b0ec21e2c11e878f10fe339c34c869b1e8e2564376403980822ed447d890317661f9c01d80bb0072269c0578e51067a0d6c4d14039976a00ec4e1890106f2010401c803f06b22e3c69089b71c0e26ca05dcbb50076270c4808379008200e401f89ab01760ecc1b289b3171e381c4db40bb808226ac5da803b138623ec5d9834f171603345c785a303ca26dc57f89b28077240c3f38041007a00e401d89ab05d6269c05d822f03ca03361b3834f171e235a05dc04106762c3201dc901175e02ec4db8041007200ec6d88b8d134633ec4d340bb9bc601064e5804101ea274a020c0bb021e010409a87770ac606a44d389cd019a064c19d80a318620f4c71f819d137d04d605d8135036226fc0ce83d302960bbc0d48de7134e0cec066414b826a02ec0d889bf033a0f4c051814b134e0d5c6f382ed02c506c630f8858833b00f401f87c70efa219c4988929138e2b645a687d51706270c21589ba82c7043c01e877501e6120c5918593137e181427487c702c5052e05d8227019a089419f8b65135504d609a89a7019a064c19f82e5135504d602089b3007a00e401f8135137e1f1c3be893111562b6424b86af0faa1ab429789c713861ca438386b50ebd04d605d85a103ae052a020c0bb021e16940ce8135019a01044d3419d8176043c4df87c7033a1ddc2b181a9134e03340c9833b066a24dc2b1803d0c0a32fc291852b138e2bcc6ba41a986ae15720cec0bb0b4a2ab423f848101e6064c4d385771901064e05d80cd067615dc6f34163997e271a09ac33b021e238c0a581b10c4604d4329849f0b21052e00b85771d1a0ac455540bb934602ec4d38343019b00f401c803f0f0624c45c988ab15b208c435787d50d5a0b144e389c30e521c1c3b087650d6626cc29784968177268c06689ab017600f401f87c3139e3afc4988ad90d5e1f544e38ddf138502ee1a0803d007200ec01f8d0d183a) (q (ReplayFast.packedGroup 6 0x18143c18949125100d604583e107d60fa43128a51002e00d429f87870ece01ac3d04035812e2a0c0088a3f150a00d45cd408b856602d404583eb0109022e05a8a870566004451f809715060b5c29f875d0eb628ac00b8a0907be2a1452887c3011502d61fe82b307a6004451f809715060b5c51580b50c0a189454383db14a2048c53f8b19150a1f0c00386028247025c5418011147e07c40918a850f4e1bcc3848e451501048e3e18b9f026102d620186508023025c5418103031e00440bd4095812e2a0c01e877f12562ecc53f8af716d625fc540806f188a048c36e4011820600f404b8a8309522c0c495892916d62d3404a82d700221d940e881d316ea0f4c0dc8eb712d22a0204ac10300860d24031809514fe024c5378a151456025c541803d160624cc5d78929169a0b9431c897f016a108453088d70062106402581e5020a22b42fd8633023e085c06e817f046206aa04ac103012e2a0c01e8b03126222ac49588d1176618e405a8a61008629bc0318a151456025c541897f089202542fc85751eae1e7c06e88bd117e0c5409a8c1905061b8a0e9c2d706ba103a008c35d002107461d08def0f36151464741918dfe04d2091cc19078504860dc8968822f032c5e0410390a22a1205ac0b505ca1a4c2ce83e30aee2df41468481019e162a05ac4a906920b9404b8a830d26285401e8331170203e45a48215022a294403e80b502062a0439581170db624a453f8b710159045e31c8b4d16020e3475b8c770d5e0f5c288831e820701ec31a870b11e61d9426682b1002d033e2b1803d012e2a0c1a480cf012624d40f281d314fe0cc456f8577150215a4379810881f32e041df8b451575025604b8a8301f202541f38a86812b0f4c0258097150600f43c08933175e24a45a68931172624ac43d8b6b012a062c3d940f9970204142b78e46812b012c04b8a830aa2153c3b7803d12fe0f4c1ed8ba715e229447188bbb03ba0d1c1038d7f038213c2031c04314de018c4e685f11c7e29f2031c0430f2a37840b9404380863a7c50a4043812e010c0e38a7d06920b946c08a2b01f2298408181e5012a37bc1e4807f12ae29fc144829503fe03640318098812b025c541803d008629f40e38a2b01f22984025810303ca22b42fb878112622e4c6bf8349022e1194172809501b218ca08bc4e1053a079404b8a83007a1e044958bb312fe29fc57e827f0725040e0258097150600f43c08933175e24a45a68931115624ac5b5834905ca25fc18e8b89187e1e941d08a5101b213843cd8e4702421bcc08286410c7a2e646898a8708761ecc3d783d3174636dc1ac869f14fd03e607c81030f4903e607c89571bde040e22f88a881f3025c541803d0086071c3c08929169a0d2417280f903a201cc543833107a615dc3d986050c9903e618c834905ca360404c80f90c4216dc1e440f988aa056c0f28043012e2a0c08b803d14fe083c56f828f150219c4022847d1a3501161a482e50aee10340818191013e110419b404386920b946c08a2b008637544ab831d142a015406c81e5008a3c4c1e4807f013208e453f8289051e03e40318a6108aa12a43b2807502462d22031c09715060d2401e804b0dea23bc56f821512662a045d7867100c503e604b8a83069200f42d4878315be29844998a8100961bd45d78671042a018e08e8105066e15dc26b86ee808b16540f28a1506920b9404b8a8300c607440398a870f8618cc2ac8bab14c1010e1a48a2b1bde010c50a8de901b216542ac857908be29842ca803d012e2a0c477804b12662ebc09081a51ce1010e6f781bb01f216b4648858308be273201ec521008a0d140218a6f0676025c5418bbf150e00f450a834314560b9425482d7016e027453f877d1256004421187650e162a02031c15b00c60f3201ec1bb0b5a39c46488def16ea00f44e64345808a025c541818f8f8605ee5df8a868087148404b8a83008629fc0bd8343015b03bc5154043808a148404b8a8302f60d0c2548bbf150e28ac16b8045015a294429082f70676025c541897f0efa24ac4948bb316d600443b286f30bf2010a008c729002105ee0228a150706285402285210676182a056c521008a02b419d83b507b62f9a056c097150628ac1a180ad142901160c78521008a025c5418a2b068605ec50a80f90b960f140e88b64831f025c541804514560d0c50a8a7d0a420cec0c78def0be229bc07c84650c36056c2c0418f8a42025c541804514560b941a18a1506760c74101897681ff267c543404582f603fc29080b714fe01145308097038e2a0c53e877d12562ecc19d82e50cb22bdc5b5822705ee25fc08b8dd5068a0e8443b85f70f361c040c940ff8676148405b8a7f05ca2764543855d14a20ed41ed846b1576063c08140458a42011417280ff14fe2764543855d14a20ed41ed83990abf3454235455d812e071c53e8a8312fe1df4495893112522dac56c8b4d0bee236429cc78d0a53196439a837c8a43148451f43018d060c043cd45238b5a15643a44521812e2a0c1a08a15067e28ac19d8d2d0352043c5288563039a001c495852116fa2162290c0971506071c3be43f387e62a1a118c2311061144e04b878115050f360ad83cc87eb19643ea8165084d02ae2d880aa87e734041f9801700f20fd2284cb1105d513c61a18d10815b06ec1a680ac89db) (ReplayFast.packedGroup 6 0x2a1c04b8a83002229f43e3809f07a606d44948b4d006a3adc5404035812e2a0c0398a87002229f43e3809f07a60d2411d8b65036a24a45a687b30c0a29443c6893115b222ac2bb82e5066a00d40a38a85008229fc056866b05ca0d240088097044e010c067858b012616ec0898457085d051e1e58746806b141450a8471090612040898a61037e00d4537809314fe04dc1fa409f86920b4a045c56304de15a201ac08b07ce00d2045c03507a6027c339801114fa025c541897f150e022c1378721150a0464495893112522dac56c8b4d15e21f045d387290c1e1394375815d0de61c1c3cd8a7f06fa0a040844119807a144a045c09f006a0f4c5438a51028e29fc0ba8041812e2a0c0088a7d12fe1e5401e808b0efe183c306892b126224a456c8b4d0bee01c201ac09f002229f404b8a8312fe00d453f8721150a00f43bf892b126224a45b58ad9169a01045438849023228fc0b88a5111b21e342fb837c82e309bc2154119812e2a0c01e877f12522d340088a7d109224c456c892b16d625fc4a280070bee29441be860f0f8101060208f66813f004404b81c71b3e2a1201ac011012e00d40e38ddf150900d63398021028e29441798119071205c400e8713006a027c03e898503fa110459c4147828e05d63908a84828f025c541803d16de19cc0038a3f04061c1c34f84650f4901c65b588d906f901060a3801114fa025c541804100e21f1c39d8a86828f04641c4819b02e20072038c04114a21ca43028673004218d439d8a870f5e15644a68721150a001c6a58a3e808319cc010804103be01c2098c4b110b102563088de88117025c5418a85173e2c0a01ace19100d004601a80971506004451f863912fe022c379874d02622a1401e809502ea0ddc54389690e3a1f0c3bf8a8114fe370449e8c5512563314318892707820bf42b68dc6812b00d430280950a062a1a04ac035011604c4542803d0e52025c04a8a8282631d343a7871f0e2e256c0dc84130ca20b040d0852b002d02563e18c9e8117025c5418011147e022c530812d14560cfc3c18721150a004451f892b000e29443908a85012e2a0c0088a3f011629840968a2b067e151c01a87290b3a0fcc298864a8117004451f808b14fe051c51581f1012e0254542813115061e9c1d083bb03c229420a3c08b012a2a1409880971506004451f87a707420eec528814705b62c5450a8ebf12562ee418580d91bd20f420a3c08b012a2a1401a85770a561e9c1ff81208263004451f809715060cfc1a08a2b142a2c540dd85770e6604866a08f00812b025c5418a7f006a1ca431c803d012a2a1c3e18b03193e24c44948ad9169a2bc40c687c30cb2330c39a831e812b00d439d80948117022c6818a8481530b5c13c408b81160256540803d012e2a0c3c18661007a00d439480971506004451f8639125624c4494800715b22d345288f050d4a11dc1f987c3193e1ec40c682a9063d022e01a8729012e2a0c0088a3f1bbe1cec31a8a85150e06cc01e87c30efe327c4958605000e29443aa8650806b004451f803501162a14054809506de048454087070cd602d4495800714a2046446a86e912b2016c1cc82f515621a7a090c08b150a048405a412f8a8e1acc3af4121824200d4054809506de28ac0458a85002228fc04b8a83125624c4494800715b22d345288123150e1efc5a38ed90c8e2fda091c6950cc21f0c39a8eb718ee0634030405d8f620a9402e4121812e2a0c0458a85006a02a404a871d0372104c2768a870f861d6c01e8b0312522d346768650812b022c54280350c72025c5418a7f024229840918a810cb602543e187bb150d048e0088a3f01162a1401a8a7f024202d4495800714a202a409188d5025e09b4133853f0a8a005c03f8147178104be04b812e8247004451f803501162a140908a61016a24ac5b58097150602a40038a5102622a1c3e18945176618e44bf86f312d21e6c0dc841305ae28ac0f88e831b8a0f02090c0a901162a1401e8035012e2a0c0088a3f0c7225fc2a38b21145607c4091892b12622ecc5b58bb9000e2e4c66c8a51150204640988a870f863a0c4a2812102f6104c162822d031e1bcc3f4868319ea1db425d83c0831f085408c88d505da2f0402d86e90ce2034419c417b9642151c01a81b9036625a400b87651b7e102c03f8225099a25d43ba833082430b3c5fb81210ec904c63df868f168d048e04580b5150902a60458a85002228fc054854519d62944003892b016b00f404b8783150502a61d080a90de6022c542803d012e2a0c49e87c309662a1a054c76508120b3c5be86508117022c6818a7e8117022c01a80971506004451f87a70de61c2438b8a810372196c208841306760b5c2538a2a8117025c5418011147e0e841dd895b14a2151438f876505ae28ac19f81f103c101ae035895b0a8a1c7c32884090ec901ae035808b0e2e1d6c695408b8a8a3c02035c7a706ee1c5a02dc26d04ce02a400b84cd0c02016a02ec6d30daa199c273850f082e131201ac0971506004451f80350a420cfc1a08a85145628542bb82d70a7e1d9402e849e806b004451f8097150600d4543806b150a1f0c045853f0fbe017c528408b812e2a0c01a8a8700d62a143e1808b00221d943798b0312562dac1ed8aa680d700d4543808b07a6025c5418ba50eca1c2438b8a8106ee))))) (q (q (q (ReplayFast.packedGroup 6 0x253c4a682a511890abe1aa87af0c0a0ef2152c6610df61bf448385f70766064c42985570852109415742518cde341209fc6fd0ad6077c47d891f0bee04fc1d9800b001a20e2007c3550cc2094456c88910ad6077c09f800b001a003a128cc51042a0f6c176836319b504fe1aa866106e223ec56c890712a21ebc75b88490c0a183c09f83eb0db104fe152813e801f19842ab800f111e22d410b8e23197e23ec307860d120e09440f3440d838e0f3e2f081e0870319b422e869886c7095c19c40b781fe0b6c05b818e807f0dfc0bd83810822103401f816886a707842f881c682d3071c0cd85f103c100fe07f82db031e0d4c16c83cb02d20d8c10183cf007d10461c0840d01fe0b6c74f818e881b3a5c1c0c37f02f60e041a482d90de610343b984111b02056c6b983c88823024c2b1440d85b20d2407783ed07e7024c069c0d308410fb61a48d81079211942c0862107ed0e061c081c70eda0b641bf817b03c207440c782db01fe03d41ed80f9044617842f8819b06aa023c008839f077a12dc12686050026244c63b408f86aa33f42c0845d011e055a1f5c4b705390e063798d27070203fa143c3db072e08ec227840f03b60a1a1c2c38506ca005a1f4c5f301d10e0616d8b09031d0dfe33b8721045904ee3da89f9129a154c43d838102760dfa1c5c29d0716004215ac2eb0295037606e8310815719843968b408103020415a871d01550f8617b834104ee001c50f43df85b616aa102c59d16fa081400b42bd96ca0af401b43d196fa04c21e7c02106290f362a68adc80cb088c032405b815a016a1e1c5bd0c6d00762de801c803f16f400f43bf8b7a1372008c5d900210ef62ea801082af055c008414d829a00421d8c4d5002105260a48010829f053c008415582aa00421c9c4cf00210e16316801087071874008436f8c3200421b6c61700210da626c801086cb18a4008435f899600421aec4db00210d6626980108137026c00843578ac200421aac55b0021040e16d836480b3040c02c4237801a08da044c7c301110d1e344838482e716f40b943458752118219bc921038d0cd61118c6086631ad44c5431986862fba073c02901cd05160798144862b0d344bb40538d82014a188c02d06d10c16015835e85e71df40e342d396fa1b82166c3e314010b16338842e8557165c15542b98692147215ac5b10fc90ace1ae8ad4856326040bd427784ee03fa080c10103f90a762e88010851f175c008428d8bb60042137c10f0352158c42c8b2316fa08843ac826f05720b043ba80f308661bc213cc5930a361274242426f821e0d5c19a42578cda19bc089424f86620d241a880088027004c76f423980260ef2092c0130249061e00981868463004c26f422f802626a2116c0131239088e0098ef68423004c7a1420f80263c820ffc0131da907f60098a3283c3004c54641df8026263a0e8c0131535071e0098aa0836b004c53441af802616ea0cdc01314ed063e0098a468307004c50e417b80262a520bac0130d8904e65d981390af104ae0e683e31702002208fca490bc22902086cdc10efe24ac48386d314622a4c31d8a44804f0bd4013405b8dd6016c374401584da0fb416640138026128418287210255004e22980130c7232340d74013821a004c6468a708027167c1e78533021a284c0098015049e28f4003884b074e0b6c0088175172e234c6948a7314520ad4218804b067a21941178cf1111a085c3548509023d05d66468aa9021a297a0b8c62b002105be3068c9c828f088c5be413f886a095a08fc8611c75004e64680128233156417689d50eae044a009c8fd00260464176813e802705bc3908013023e0db42378a7511fa0c141aa823b0422085465f411f88de0c142d341198e42004c2378744821b11bc1274103805200ac18840ff802a296207cc36d1545033e26184bd076100c61728335126a00c205ac135158902b633987e0812f086c0e4800d186d00963b5867d0049003e007883680e719b4086406389261312020c2df040d00f6495892916d62d3405d87ae806b19644958bb315fe07c45dc8449006a01341a08f5f178600e201ac65912562ecc57f81eb03e6306449888ab11a2112424c849509de11d407385f3007215d2008c175006a28fc0088097038e00f452880071256046201ec0970022071c01e8a83006a28fc53e897f01ea2a1c05a892b126224a44998b6b15b22d345d788e90bee21240208a7f0bea25141be81350c1e05fc45f87b307a6062417686430a6a3a5c50a811f091a012c6868cc91455010607a8a87012e00440e38a7d008229bc05a8929169a21244988ad906e21564031860f05da000c5408eb718a20186154806080e31ba44f8876280c701045378559012e00440e380f5016a24a45a68a8718ee2a04021c66b19b5010600885f114f900d603980ff006a0d240678a85015a01c41e983db07c629440208a7f01de010c031844111ad01c60678a85015a04644948b4d002229f4424893115b224ac04b8a8312fe03e452885f70f1a01c453f80ef0086060a067c073028e2a02056c0970022071c08140798dfa0ea449e4073806a004453e8097150601cc3e381c7150e2a145b98ce9088205a2039c035042a0d240088073036a24c456c8c511e0a2a1c3948c2d0ff601e2039c0971506043c01b8b9907a613e4543403580e6) (q (ReplayFast.packedGroup 6 0x164a015cc39067d00a601680290056342c4b741518a9a198467984490d020b8c2f4815111d90e5600e80e8870730e444288ff053e03a21a6c2df0622128c34240cf8e5615343c1892b12622ecc48388c7071e2b6444285e9069a0b7c62880cf10a60a8c574434d8bd2179419fc88501d10ca653a865b14e50c760aa8383077901860c68060860b0d5c1b6858a8397072c10d43019766234446384a315fd0b460f88da285870e0c00b42bb829a0ef200fc09b003d025e04b8c5080830b7402040b5816a190a14cc67109a21ba2008c3590022055e0ab81550c6907160e2830484eb1f0c3c18a490682287a139c1bb0b5a39c2133c1f115bd098e3048c9e82ef32bc239817718fd097e1b4829c8043008405184c904e5094e12082430d82015a0abc14f045a13940ab422d86ba19c437441f98e0207cc34141cf8a1e094c18f41a385a20edc133829882930da413a812e828f1ba4386835900fd04ee5d98b6b060104c61af829c825f026c090c36906de0a7207bce4d01ee37a2088c3b707723932070c3590539034617b833f020102c62c783390b22051c2b1408188e211dc2c5859d036901ae30f80810b2a37a42bc8d5f17ba2b8c252401f82ae0ef200ec81103c5003e379879d001e00740cd801f16aa08b42ca8cad0c96357c29f8484803b007c00786f300d61e9c0e3801d0ca2151429f857708260b54167807f002e04542f381490345007603586f3001e1e9c116801f037206ec0c1801d01fe02c41f383e30aee100c2008b0b0a7e1d9435a86b30a4a03840c782e5063a073c1e440b18ad602c40c781d3024102c60dd8183037206943d381c7000e206405881fd1c9e03440da40e183fa0cf407281b50096071c00383a7103204ea068c6b30a8e1da4167812d170e01540978bbf0b3a0e52058c13106a21ad409680a900ae24b403f406b84be007c00786f3177e02c4035813106a20b5c096839c81630f8c1fe8b0a80d7097c00786f300d61d7c3b0853f059e101448b801680d71bcc007856b00d6048417b81fd177e03e4009825f0742044405882cf057e2aac3b48bcf01aa060c2a38f0101fe039419e81c705b60c2c003886501a2253443c818703f102c6035801f001e1bcc00b80b1003a038212fc06b074215ac00f800f0de61ad435981fd139a06d471f8183003a012c07f80e10aee048416d80e5067a30144368baf0277393c08e817d01a307f416d8c0510d6242c56c81d10cc206d4068854d0aa2153c07a80ab0d2a03e400981248243063c1a484a91f02027c0cb844081c303fc0c181d10cc207f41d080a30a7e0ddc328864b07fe101c2048c310eca27a412b85850a4a0a3c2a680d11996063a068c0e5067a0f7a035c01f001e1bcc116817b07760f2c4ad812101fe063c2a281b303760ffc20384090c96060c03587690b3a03940da817500ae0ab41ec8c8b0ac6153412081db1341007e379801f0f3a08b200fcd03001e2efc00781c7003e1acc068836d01f20f8c1678aab036a1814379813b032e12a4070413b838e007c35980d1001e0db407c81b507c60b3c5558605013e03860c7801303a2198437d86fd001e077c00e80ff074e001c16d85e711f604ec0cd83f9015616542ac8471049637a42c7815d1ca503465be800e803f003c0e886f3003e15dc06887290e561d8407c82cf168d0346379800f003e15dc0e881c70cc21bec37e860503be188c00b82cf15561da43b081830a8e12a43238743036a063c00e82690d9a104c07c80ff03fa0cec1d0800711f6253478283f901561ed423a83d704960db406680e10aaa0f7a00fc53f0a561d7a00ec00f0de60bb41ed801d003e0d345e08397029e034403f82d504be098c1488017013614ac0edc525053903461ed82ed003e0e5c1a6807d0a8a0344139801703b60dbc1af83390c96161414e401f87b60bb46758545003e0e7c0aa836d06ae035414e819706be005a00ec6f3001e007467585451a4e071c06a819716fa0eca0cbc2cf057e1d9206acceb0a8a0f6c176823b0672101c73885870ca1007e6758545003e034616782bb0ec9007e1db827316fa076432884070475007600786f307b60bb45e08397003a0b54167827303b60a1c19c840b032e005c5be8b3a803b0f6c20981b90366007400f80d507b6103c20981b303720fdc06887650a8a01fc12f839b0586007c194864704f1034605182ed13420aec19c839b003e03421fbcd27038e0a4400b851f0a560ece325859506ff179c0cd43638a7e0dbc328434d82aa0e0c1cc877707790cce2a38ca4808f1ad416b81b3179e011a174c1b90826193c1e98c20801f003c07a80f8855f31fc7bb8cae854b0d3428c831484171ad412841698d6a1da4585876105820aec1cd8397029e1dd427f8330827f0bb41ed835106662204156811502260e1400b83b1053904960d881251172150201fc2570ef1003e379879d02d21ea41bf817b03a21bcc39081c70dfa1bec00780ff027e00fc35a83f7041d04fe0ff81c7027e03bc0c78007129a3adc1e98257198104fe3d4820f0eea1dcc1f6403f87021ea40ff81c703c21a64232803f041e0ba410583491b0100fe0ef80ef0662063c0ae8007026a253475b884904f5003e39081ff06fe05ec01f81e103a2004c20681c70dfa04fc00781fc827f19841b8856b03be1bcc35a8381027e094405c8157055e) (ReplayFast.packedGroup 6 0x372c31a81590e1604bc2bb829682b30db43b2822d022609e20abc721038e179c0b840df8e4219640e381df0c7203e406f85510a9e055c0ac81eb040e17ec0f985f9029505665a88afe82af1c8431c81df038e03e406f854d06da152c07288590305037e32c83010bf6223457d8e5b114e23ec2fc88ed0e02037c58f8aff03d6033a084c659033604243b782f905f62d5a084c65903361dbc16d80ff021211641898b5703fa1bcc00781e507b62c540424109833603640728649030503060198721033603040e340dd8e6e1b9a041cbb311a22dac1c788c7128a17ec1a64033806628f45398d290106037453d8c2b02121c8453c806f14e61e0c253892b1452001c1f24109947a0344563839681cf1d1406840dd8e4218e44bd8a3d14f2297c3e1877d1256001c527836714ea24c456c8929169a330c39a8b6b128a22ac66280dd02c6216c12d81090a96336c3ab86710172033c34680e682131df449888ab1256371c46082df019d03760ae85ed12d20db41ab81570779033e03680e9118607b429b843f08ea1242041c03314e634a451e80cf01ba29ec3908a79185601bc53984a7010628a206ec72114f21f0c3be863912f624ac1b3818b14e9033e6f08396809b0ebc40d403381ea1c84019804d152e2a64067810901ba2862084c721152e1f0c532877d1256001c52a893115b22ee446885fb130e18e407283cd06da0d5c2fc810900b237040a7c3bd0217053c4b4815682131c840728341152e261c3b78aed18da0eb4074829f037e070462883d9152501661a0877d12562ee42fd85f91ebe371c21e82dd05be01040f6814b075a016449e40cf809a1c8454b80c18bce01a61b68b2a809b00cc060804d0cb201a43e18a6d019e24ac17f8782819f2ecc3cb8c1880d300cc060804d0efa19644958bb3046a01242fd8bb300160e3c460829301a20d0401c806f04de2842026c7210c72264c5528a6b15a61964034804d0f0609d419d80d103761b341e8404d8e4219644c98639125624c45d98bb9060222ac4588c190a9a15442a781f103d607cc1b681ed0fd6033c50f804d181214bc24c40cf8e4215344c980e515da13d40ac40698efa042c495893103e207ac5d9830111561dbc01c829f00d21fac45e850702d6258402640c19bc200cc390859d0a8e03045528a21068203943c18933175e179c1b683e70ca604140d2811a8183167406787c30a8e0424080812d16421bcc39486590276253406087ae82131f0c581892b176608d408440cf8e42167450f8341019e062e2ce8547165619541648b7c819f1c843c1893115b219644c980bd153a11c41c180cf060904de39083410f0624c456c892b071e2ee44688bb30cb203944c98ab3088e15d416f8443008208244888845113e091c3ea81650396129c62e82850e0904263be892b071e1964024c77d12562dac4a28bb30bf6112c074829f1b8e0b7c188823f0dc500ce3908a491496012401980dd8bce0fda019c721147610dc52487c30efa24c456c8b1f1486042c06e8721147629243e18449124e1bcc0f28033010a0402019c72114921f0c51d877d12522d344988ad91986112449386ff0de60794019808585ae0d441db82530c6a0884042876480671c845068a490f8628ec3be8933175e24a45a689311156112431c8a23026e00cc3cf85e7117a0db41ab81c302fe220a061c12d05ae2c8437989690e5218d40d68088809337842ce8a4b01ba01242a5854d060a0f9c23f83fe80931c845258a0d01ba16742a384371486292406182270d82012419d82d716420edc31a40498f86371c3be893115b224a45a68735198624cc5d7892b198a2ecc2fd8109087612d4255804908e21f54313842703162f2476841098dc6325c14181c481bb1c845218a490f861df44948b4d12622b64661892b198a2dac21b896f00de2d3c084879b0f621ebc5a585fb05020b2a061c721141a10dc52487c31b8e1df44988ad912522d3439a8933175e290c4958cc517661674243896f0202288c2fd85c101d20df444e817902fe07a41fe863508020374061831088031df44958bb3192e1bcc2f3822d06ae0f9c1ffcdcb02250ff6390843714921f0c3be893115b224a45a6873512562ecc521806f169e1a041238b4a87ef0db41ab885887cf0db41ab858c86531c8453c806f14e60ca431d8a290cf20f963a28a4e87b30a741ae801e87670ee41d942678e422a9454c8a3704ce2a7a1c1c65b0f0624ac5d98bb9071e0e0c6cc402b8be600aa1e5c7c70c1a1cc464f43bb8776292a13dc6611ef61e0c2aa8553126224a456c8b4d1c461a9434a80ab04120c9c13d8450877728e43e38008806b00d415b87ec80c737040ef817b031e06d40cd822f001e07440c180131ac21ee44fe88ed0aa2153c23b8b01120a314436986d10392139c03143b783660f9420a43b38fbe104a1cfc3411cc50e7615e844116c90e5e5098341147905561ab838504be0ef40aa8016867f02cc14e410198de040213ec17d04fa396209bca0d144604dc51d42ff921a0d045108269837609a41e8415982d60562073c745145100960738025061908de32c878112522d344958849071e371c15b81e683d308dc0f4810a80572ecc015888511a2196c1c782fe805b0d5c01682bd07090bfe14f88c705be0c442ba82ff1d8d0c9663b8a8a805b2d940878215064a))) (q (ReplayFast.packedGroup 6 0x18d43d983d3031206fc04181c38eca0a442a2826d19d623520dfc595162a283c08d835102b203640f7842d0afd06b6380879b05021a0a0d3cb03032b24a45a6893115b224ac2f6816796d61f0c46c86590e6a33141be824b0635020e2ca896903720ee4041864e82af0bac0f58c7c810b07940424077804a156403b813986da04bc5aa833e80ef009400680770f862a7c525806f1b8200cc09c892b1d7e148c51041398b2a265c31c8bb3000e2bf452e81e5026e288409c80c114d904e65d98afd03d6241c260888515ee3afc09c893105be22ac2f680ce82732ee448f8d35056902ee2ca82ed059a02ea09bc49f04e633aa03bc00d00de00942ac85950efe04e4495400d8e4200cc0128a49154a01dc0068ad9126204da006c025031603ac32c800d02ce0592075c55906da0cfc097400d8e4200945248157001a253c5d48136801b1c840c58a6b0cb22c7c3638a49032a089c6d4821501d600320cacbb3004a1ca40b387d5042a05c6012818b05ae0d44291815904a602cc0f2893912ba2bf2006c1dd01fa211c006821a82cf11c40acc595195a09ac5be40fd8e422ee45d98659132606c40ee89150082231c64c82eb03d603f457e407791f21c8454e8aa51e5a29240198025017a11c4097815900ee253c5d4878282b3165414d80ba80ef01dc0abc92b0e4204de75f8523143d04be2ca830480ef1c844838da9042a03ac03b84c101561bcc0968a6a81d71c8430987b507a60f5c52d82ed17f501de3908bb3110a2ee432c8993036207740f388a501d629ac23a8041118e0bac03b81a71d2a1bdc0b3813481d7121c096824718e10256385829680bb16a45908f550c6900ce04a803300ba2e6c3e18a3717661e5c63d405d812a00cc07580250efe24ac5b58945176608d431c856b0cb23314086818b02ea00e4379896915fa1e6c0ae823d03d60bf402e814a821b1654033c1b30c46193a01cc6350ebe1d8429f80388067025452587c31606288c4958bb30b82331407580250b2a15640eb8635144625bc31c856b031605d44e68a3b00ce38fc506803302ba25a44c4807e81d7025431c80250ad603ac08687c304cd04360378dc10efe18ec495896b06ce28c2075c06f149629145118b4f0f862c0c36d8c9f021a24ac4948219042e2ecc5b58907169a325c49f879b15de1ec41b9836a812b1c840128a4908d202540758b9b0e4216542ac8a5b146a2ecc63d86f303ae18d4056818b05a605d447040eb8e421b1c51a8b9b0e42264c5d98bb918f62cfc44a8ce309e60e941ad40958e422a942348a49004a3cb40758a5b0b2a04bc47d894d017a36a42388e97042a32b45be82cf01aa0ba404a412f8e4203ac52d8a9d146a264c2b58bb3177231ec37b80191d2e287c043893111dd021e3908a9d18f61bdc59f899317262b6405e841b010e0fc2075c721153a28d44c98b9b05b619645d98bb91b3231ec59f8d9719c60c3420f86f7074a02fc0a58805040d039e3908a5b1326021c27a801881772df4656405d85d6231a01ec721152e1dfc4958b6b0f360eb44948b4d120e17dc2fa8987079600f405d805d1049021e39089930082218474b8a1f009635fc13f8e3a804f009c00b40838d1e2df2027c1b9076500ce0258032809309b40aa4039859e005a019c933175e24a45a68135029620b44068b2d01d500a6014819a804b00940cd8033005100d62af8bc080531c841a940258e4200cc0128a71147a29e43e4877d1256001c52780e7004a29cc0198a71009e297c3908a790f9228f43be892b16d625142fb897b0bea052c0038a4f17722ecc3a28a2908623acc02083090f3231ea012c721006600940148a970562290c1a08a190efa24ac0038e9714a900a60198025025e00a407a87210682088c3be892b000e17c4015ca171d2e294a014c721004a00cc027812f151e00a42ee817080531c8432c8a6b0682287c5478ad31326088c3be892b176622c474b81eb05f2296c01a8302804b1c84019813701ea1c84019812f04461e044958bb3177200ac2248029004a2a3c32c83010be600e2012c78112562ee45b58945004a2ecc0148048804b1db4012404f8e4200cc027808314e228f453c87c901a21d140438a4e810700cc027812f01a20d04041804f006604bc06883410be2014c50b40838e42014c50f404f8e42020c53c803314e21f245398a3d090e0ca46158a7b0e4229e451e87c90f0224ac5b585f70bea25ec4a2813510be052c3f78007149e24cc4748929169a24c456c8b930e8a28a421881951c76013c424837d0c1e0cb2041c7210066020c09bcef3152d020e019812f090e00ae07a872104461e044958b6b177200ac4a280831eca0094024c78112560e3c02440838f0224ac3b6876f010500ae39082230f0224cc4748929169a24c456c892b17722ecc4c98aa5151e19641c780dd005608dc4638c990c1e05fc14f8d3307d100ae3908aa504462a3c3c08929169a21243b782db0056296c3638e97026e287a012c65f0cba17e4012402b8e421dbc3b6878112562ee45d9802901062a3c0158a9c825f1c845998a4882131c842f88a4881bf06ec71f86cd07a22732060c2d716420d441db825300c7088410f89a116fa158c5e340338e4200cc0bd86590336063c06081b5045e04240ab80f901be0cec181854b0a9a0db442c8183067a07f403182d7076e) (q (ReplayFast.packedGroup 6 0x17dc09a405d818a001c4a6805d0f6507161768515059a2222026c00d02f6013401241bd8e420f8208fc721023d05ce390817283231c841e340bd8e4202f20c4c7211db905fe39083cc82bf1c8456941578e4226520aac72111610196390806482971c8479641418e420bca09bc721044504be3908cb682371c8419a41198e4207fa07ec7211ba103ae390899281cf1c8454e40c58e42071a05fc721143d02e63908a6a816b1c8439340ad8e422a5a04bc72114b501363908559044603e40f0818f038e077c026800f03a2004c04b85e10c6219642fa85f702c604d442d80ad0c0a1834307829d03ce12dc4878aef0552087448440ad98ee32fc4a682a308cd025e32c82db000e0e9c67888fb129a15ec39a8c5101ba1e340f58426809b1c8407c822303c2071c2b586c7009a178400840958e4217840e3408d8e421032008c559002101363908659031e071c0ef80ff05b6001c1d388fb129a1cd406e878d03ba02440f3880d10b60234026879b046215ec4a0893b1cd2231443c868702be0dd2026c5f70099023639081c7031e03fc1d381df0bee01343cd82310af6250406d81f311e20d1a026c701032100562f08a88801b03d4390804d001a2a5c54c8015098e3704549806f003101761e9822880331f0c5818c9f125616fc66640158e4200640068a971532290c0128b031256001c52a80830b2a15640eb8635015a062c04185950ab2075c1698039002a05d2026c019007b0094019c595025e0db4327864b04ca2d540dc853f17ba121463c8582803300345448721001a2a5c2f08721001a2a6454b8b03148624ac0038a55004a15640088721152e2a643e184c7152601bc64f860f0079003607a8721001a088c0128019012e01340198a908023042c0088c64806717d43bf892b16d617dc0038a5d0cb22ecc0d6823512622b645c9855900ba023404a8a3707b60bb40198bfb153e085439786da812b19640f8853a811b1c8432c877f1256231c5d98b6b035a17dc2fa806d1172058c42d814b112e03a4003893115b2241c2b5808d15ce2a7c6b486830bc2107c22681eb0156177a046c6590efe24ac4638559101a29744948bb9176615ac363825b017228dc019c3db0a2a045431a803280bb0f6c16c877f12562ecc11a893115b22e4c32c814b02c604d40208919083208a451b826703e214ec20c877f12622b6402e81e708f2343440e82150e520ce44bc811280bb1b1c0bc808d0c6a1ce44bc823902263a82026c77f1256001c32c8bb316d606b411a893311d224a45a6893115b22ee400680250ad6331439a8cc3009a17dc294814b02c6064c074860f02fe203442388a110b6327c3d98c7704b61ca41e980b5017202542f08c0100ba086c0378d0d192e1094244847a80bb15643bf8929169a1ecc1e9856b1802042c008821b19d634341cc84250eea017441c409594ae025451240b98ede0f7405f8374812b0d440f785e10e420b5c04a822c816b0094006877f12562ecc11a865916d606b40038cc512522d344988ad90e6a330c02685f70a52183c0bf814b108e24cc47488c70082178405c82270396343423a80b481730b6401285590f660f4c11a80b9018a042c0de80118e160042062c06f0c76126a05cc14b00820b644f686a31d660cb4507404d8efe24c456c8929169a330c4958cc5000e19645d98b6b035a2ee42b5836714a62a2c2ac80b9009a231c294816301d205e442d863504b600ac1ed80bf145a00ce1a8801503de00cc00b40bf83e21a3459f8acb083e07b205cc77f1256001c529865917662dac0d68929169a24c456c8b93017217b404340b9800e294c1ed82d919863314294814b02c605e402088630c6a106416389790226145419c82d11459025e3908019001a088c3bf892b176608d452085f70e422904525865904461dfc4958bb316d606b44948b4d12622b64294860f0f1a327c51c850d0e42047c043c15502160bc2042c605051a0d64632405d993e1f0439480b906ba1bc4146826d07090066390800d044600945248aa500320174390835104761f4410a86db02323cb202ec72114b61c843bf8929169a19644988ad90e6a0374547878d0122216c0ce892b17662ee42ac805d0ede32641138933175e241c43d856b00ee1b1c0428c0107ea0964238842518fe155c50f80bf018e03142ff811b070e0e840d283d308d502162a980fc80ef1c8439a81dd108e06c445c8a9d1e5a233c04b405d8e421dfc4958bb30cb2366452d835107b607bc440823b0fa2085408a86db002e1ca47968033858a10ec5838ab080331c84552800d04461dfc4988ad912522d3406e86590e6a2e4c49588bb17722ecc5478a49132600942b58a3508d20cdc107806512ce1bcc27980190ab2021c019810b00223192019c721132613cc00c82df0ede18245c18141083a039c1f8400d81ea00cc0128077001a0174075400d8312292c03b8033001a00945cd89970cb22ecc5dc800714ba04dc51085590b2a062c0418a6d1d7e2bdc4988929115602140fc8156810b288404282a082af196431c814b02ae230446382df0082033c21f8475097e20ca0abc76f02ad062603b8033001a0094581892b01862ecc11a818901d506fe1a8857703aa103a0c4c6590f862c0c4958bb316d606b44948b4d12622b6439a8933175e0b5c0d385ed06fa15640bc817f0c26) (ReplayFast.packedGroup 6 0xc014806080e71ad416b83b700110186062818f01fe001c4a683a705b6066c31c806103a2003c009866100e61ed41fb818301ca0c2c4358865121621e436986d1030e073a039c35706da03141d382db03be0f541eb88590306039418583df10d621942a78551121621e409286d30da212e412a85fb0205018600680690e0e0192014c0030c72018403480291a0e28e451d8b4f148a1f0c3308b4b0efa11dc4948b4d00e500a6006800300d20184019802901d61c8c05c80970296039c33082db0f0624ac498892912662ee46cc8ad9169a2ebc2a785510d4e2c7c10a8079139a1e8c0668e3f07ae02fc3da81811c9d01e6034836d0d6a0b5c3c88057017e09140f28c6c80e7327c3d8838d07ae0c7a014c00300d201843e180290f0201c649589311252001c56c8b4d144a019e0918a5680531f0c001800d05ae019c379871d037200a43c0406785ae003435a8003189a2c2c16082bf162a015c589406586ae0db4090829d01660d742c9811519aa044a030c033001a000c034819f0d6a1c1c335835706da048414e83bd1e8e1a7c4ac86eb0e7e1d440b6405f8046082c4b840338066000a021ca4b0073061452e402b85ae02a467581690e3a06e41b183b2805319e4561808880170d8c2bb841480131c1c01c4003800600a40018189026e002c0048003001a00ac021822b14a61dfc498892915b22d3403085e70041010e09b800300160024015800d0f0224c44948ad9169a017c032884900e6010c3c0405f826e000c00580090be200aa01ac929169a24c456c80e5092e048c505402b801a1c8c5388a4f14521dfc498892915b22d340918a7512522d342f080208017000c014800300160622010c66b0e0e00d2005c137166a04dc00580030e8a017c0108a8b0b72260c1158a41064a2bc40c68781125624cc5b58baf0bf617e45938193106206ac1b88e970a2a00ac56d8e6c80430084006402782160e2437586e9028e08b413683690772009a010c707034619ac1ed81c5003e08a40458567004233aa02fc00d0f0224a45a685f10086039c4678eb707a601261ab8515038a007c114825719d60ec4241845b0871010e4948b4d0cd61c1c2ee803586ae042c04287af0e520124375401f87b63a5c01a400b826e002c520822b00be294a005c0030016010c00f405184963ada021c227026e04bc02f80e70cc203543c0400b800604dc005801f821228f2005c00d0e0e19ac16b86b50cee04bc02f87230f0224ac49489330bba2ee45a68baf06ae21243c6838d012206740ee8841102e1fbc00580710e7a1cfc31a8385022a27942c9400b844e121c02882db044e014c05f8961073e31b41d18107001607da001c043026e00340c78003001203fc0f0801f0189000e07c81370006078407f80c5000e25343c68849074e02dc2b5805d03a2003c3308c77119e3adc5f183d307aa250415381b110d2231411485ff083220da02ec5590d6a19ac38387ad04a20e04232805d0662181430482ba80c32a2c0918a2c80870184021811b1522007c6f54043826e0184004804300ca08ac3c0893112522b645a6884900ce01ce02680e680cf01cc0084043801a019c0218079151628b43bf808f926224a456c8b4d024501e60068067003f00342f08e9707b60bb42ac8cdb15c619b412b801f011e06dc6918384808700342ac804280e7003459a86090e0e19ac5c187af0f820f4c394870d00b60834039898505ea0ee41cc406794a628943bf893115b224a45a6812314ae1c1c335855900ce01e434f807301e60c8a03cc5e10ef2122c1ae80f280cf1c1c335855900f101860308a4b026e15645208d0712de003435a800314721df44948b4d0bee21243c6838d03ce019c078ca450cd61c1c03cc3810a91019e03c85f5026901860308deb001a04dc2ac822b05ae1ad41a88003012e019c22e846304520abc02b83d30aee13ac124803b06ca1a5c197859304f2343a033c6b5044e1eb403380e7017e198460e80d5925624c4494890715b22d343c6838d00ed019e2ac859b0af10186006806100070bb41ed83510d6a156474b81ef11020ab400183811a761c741dc846b1a2a0e6a030c2d70d6a04dc3bf892b126224a40038ad9169a294c52e8849009a295c33587070f5a09441c0846517a2056c19880f1028a18d4038404d9d6e31dc0308c50801b00345df804c801b003407c804d031e05ec062802500ce003c0e88013037e07f40f88cd911da23dc580890510de31441fc87bd160a0854238824d01fe0f6c2ac8b2301aa07a20dfc00d01f2019c0e8804d004a06fc07f80bb81760f6c0e28483045107a61cd8cfd1bd106fe012804d01060034062818f000e23ec1fc847118a2085402680a3804a165416b852306a2015c656825316fa187c1f18d31037e084a041cb2b0a8e2c843608b7d05560b041144067801a01340c78025014616540f480ff0106062c0ba8067007107a62ca855903fa05ec06282db074e33c437981d70072062c0ba40a385ae0134012859503d2020c05187df038618d43aa82708147028c39e829083d3003407f800d018a063c00388fb004a01342ca855905ae05ec32c852302b20d440eb84710c6a1aac10a825302e2079427488f683ab0f6c64241cb8ad6063c0ef8639018a07441b3894d11f616541fc8c7708e21814656404d81ea01320e3c9450bea)))) (q (q (ReplayFast.packedGroup 6 0x2540c7800103060cf40fe85590ad607840ef80c5002206d4014813f01fd00a632c816f05b6001c1d388fb129a03743c681e7033a21540e38941127621a4462887918020fd4213832718a2036c063830f03e63da2008c0270b2e32b41c281430599003619d8caf18fe149c00683c3034211ca006ccaf070a002608781371d2e04ac07f40038012047c0048001001a000a004c00106760044006810105ae00d435a813706ae00a4525802f0012015c0d788cb070a162c2c681151e690026000810100560d5c19d82d7006a009c0048257022a044c00283b10ff6005a01ac21f124500261ab8009070a164a017c3570002040416b86b5067637c402b82490efa08544988ad918a203c2014c00100220034080802b026e00a2015c3db009100a600c8000804f11fc240857704510036000810f1d2e00240068d0714820eec2f0801e801b000474b810f001200340688173003d008e2f38a70803f014c0d48563021e0e1419f85928023004408f8011000200940068003820204dc19d83411442285c304802305da000c1ed81c5047608a410a8cbf143619c431a84d712ea0ee400f4023826e00660de8c128023009409b801912de292c5218d07086e2904621892b126224a45d98b6b15b22d340d68849004228e40268011148900862fb8538803300940068001026e0d0450c80bf0cb21df4495813b037a0044037400d80020cec0bb4009826e073409580d11471001623f8d46800303d4000400387de2b02000c009018a00041bf800d000600142ca8559022204346f4884f0af2005c3ef8465059e04a4027839103d100260048deb0002000c00c810d0a2d0066004800d0006000400280291bd6008428b4009800a00040048d070006008c683800d000600a401a8038801300ac0028001000618e40068677001205e40238623021a006401380bf01d602e43d187231d7e03942a6892b126600bc5dc8baf0bd210f432280411c9d009e006804703660dc42f380270cd61c1c32885450eaa016c63240198c4606cc13040098056001400080030c72003433b801901d602e401087230a9a1e0c495893112662ee456c8baf0bd23a5c02b80bf01ca00bc21e80090f46393c0258645073e05f4020c1ab00be010441740098d6a0b5c00480e718a208545894019805600140008003006a003400c866b0c6a010c38386e900b6133463240438c6a005c3ef82cf009e1c740e140198bce006201ac003001a00862ac85950222213c6af8e41002e1f7c17a8485059e04a40278e53016100661b88745004d001600280190002000c0868034800b008400c8001000600146838023821a00e2002c019000606cc0bc80010c72003433b802305b6010c00280eb0e46153401980b916b2199431185e900be098405f405f8f0624cc5d7892b177203940178c6d06161114140813502c620b442081ab1c9e07da019c1b30a8e00ca021c639000a06442ac81d68047025c08680228067188c1bd4019803203fc00080c500660dfa01ac19b0bce0312019c003001a00040c780f90b2a156406283a705b637a42bc8d5f109e036423283bf061600cc435886503a2003c009890b0cc2054c2e186d0803300ac0008003001a006468380350073179c51e40358ab216542bc884f17ba01ac6564019803200e46f54019805600040018639001a0064075809701720b6c01a87230a9a1e0c5ac892b126619845dc8baf01ce17a400486b5139a1e8c71f80bf01ca00bc0258319088a09f41cf403581720b6c07585590b2a37a42bc8d5f109e036423283bf002e00cc167814b01ce00d402b80bf1d7e24ac498827b17722b643d1830d18a21ad444340358b2a357c15740198006000400c80050047179c52740198f8600342ac85951bd215e46af884f01b2119400b83bf0536008c019801905b60e9c35b4019941e3afc498892915b22d342f680188067005c33587071dc500664b987c31586295c33083070031008e2ca8559004606ec07b805f12e21954100825d0ea21bb40388b028057000c00680298b3a151c566864b03722df438e82cf066500860218dea800300cc00080f9031e00a4001800d0042004c01581fd0042003c0e8819b06da0d5c03483f7036a060c072804b006a206447d811d18a2041410a81b6806b198401a40598cc200d447d894d163e013201ac90707d61b42000c0290066000c0068001149600840158a3700422a7c4cb8a7b0c7201a41fb8a6d14421e0c072804b125624c44998bb911562b645d786450d2a02ac727811d02fa0c5c0f381dd08ea0adc020891e800300a4001800d0002341c3e18781126224a456c8b4d1a0e0dc40108a450056048c51140278e4628a453a808f160500863358707021605243ef8027071218d404d831c800300a41b88033000618e4006836d06ae01a4010806107ee00ac00080e7017e1e8c05c8ebf009624c44998ad9175e0fe466b839e80031f0c3c0892b126224a44998bb915b22d345d785fb000200d402c830b075a01e43e1812314ce286c2fc8e4f026a20b459640799462198439a804c80b31f0c3c08933175e00044948b4d12622b641ab829d0166164c08280590246299c7238a1a80b31dbc3b68a2700b2282a030c35706da053a010c3710e461d143e18a29160624c44948ad9169a048c0108a74805300a45258a5d01f206146f540298066) (q (ReplayFast.packedGroup 6 0x41aa83590716029c190400d87a615dc3d9860504bd000e00080030042003404b80ad0e460d2400484a90f0624ac5d98043192e2bf421d815f03ca167401980c11a9a3562021c00112622b64455892b11a22ecc4948349001202fc05686591bd603ac31c80430a9a179444988c705c6011c05c817f02aa2c7c0718283019d011e000892b0a9a1bcc1a48009095219642ce8033025a353402a84ad087604ca021c001003e1bcc1a48009017e02b432c8deb01d618e403480b902be0554141801d029602f40738da908ea1bdc0e081e3107622f43cf81f4803b01a4032400d8042000c0068a9914aa29cc000801d145e1f0c5818933175e24c4455892b16d6261c1a48639001212a450c80430bce1e6c2fc85fb06da01a41d4865100da29940d288c3063215cc3cf401d80020b941668b0312522d344958b6b0f86261c1a482d7076e00bc00b85e70f3614142fc8357068a048475b8a92801b000c010800d0f8629ec3c1892b1766179c034803d06c2325a006c0210c72000c3bf892b176608d40068a7b14ba0074021c5e7007900be00084a906920edc0cc401d8cb21dfc4958bb30896179c00e400d8efe24ac5d98235004218e40018cc5001a00bc0d3801d007b01bc0c5803c805f000432c8349149e002401888d700aa04540f28aff167e293421d859d1a9a01d2006c77f125633145d98235004218e4001802f034e003401e801d8efe24ac5d9865916d606b4494879b192e0eac1e0844301d2237400e403d8de60194037402f800224a45a6865912622b6439a892b17660d24527804d09520b5c52b83b7018618d463a8a4c8043000c01080971bd604dc056822b0e461df44948b4d071a21243c681dd1142079c4988ad912562ecc2ee80eb007a1ca40a5802d0f46011c3798969127e05742f78134805b00041a480ad005a0d5c32c872305ca0b3416b8385005e010c2c586f3035e1a0c64b8c190d8207941238cdf048500be11380ad0cb211c401386ab07ea02e40e081548043000c7798003031200bc09b877f12562ecc11a892912622b64001812f026e2dac46c8b4d1766331432c803d0042069c39485b914e2011c3798969192e23740ae84430729011e0008349026e0b9411684210ce61ba4375836903b215dc127402f800600bc0c4404380020d5c01683850b16164c0d781150d8218d45ca402f80063bcc001812f026e1dfc4958bb3046a000409b877f12562dac46c82d712522d344988ad905ca0b3401e81a700421ca42dc8357005a0e14538802f0b16164c0d78115002e14f4020c3690a5900be0008659069611c401386ab00ae298c10a8d548007000c00dc5950036213c2bb401b800212a41a485590b2a03ec04f8b4900fa006c27e819716f9000e09b85590006025c6f580ad045619643bf893112522b645a680dd005e37ac056803d0046052a01ec001026e1dfc4948b4d05ca1b6c3d88039842a0f4c127402f9bd6025c3bf8929169a1e344988ad91256241c113807700020d2c3bf8929169a37ac172809d1b020b34017826317061ca41e98969053208a2017c385000d000e00181370efe24ac4948b4d12622b642ac802b005d00d6000839d0b9500ae0008bb3046a2dac17281370692008c0378dc100561e6c54c8a8915260eac1d487350bea0142011c00105ca008a017c00105ca2974512812314ae008e6e589d501320f12001c1370efe24ac4948b4d12622b6401280230005009609b802500022ecc11a8b6b06960b9409b809d059a13841c2800700de3704015879b15322a4c1d583a90e6a0142015c00116d62ecc09b8423153e2a2c0d68020804b00041a582e514aa02741668423070a001c52b4023826e1dfc4958931125217842f68ad9169a260c54881671511007e17b800080331784011400d8b3a009c182400786ae0382001c5e114a5000607a8003003203e40c78001067600240c1833d03fa0b5c1db802b031e000419d800903060cf40fe80c5004a02ec0178277000e23ec00681d107f231442388215014500360068001067600240c78183067a07f4012802f036a05ec32c80c5017609dc00388fb163e0e9c16d803d05ae0edc0ef863502b211c40b2881d0faa1eac10a817111da21e444682110a16072409e400d82f6000419d8009031e060c19e81fd004a03140e580010676002401280bb04ee001c47d802f00ae003200cc00300020cec004810105ae00645258d070f8600d435a80730152007c2868057119624b4585807f0efa1bcc0dc8088806b292c68387c312de000419d80090202009401e8a43017609dc0ca877c805f16542a3818b025a009c06080af0a020a5405a401980020cec001800902020b5c1db801900571ad4054801f00ae232c4968b7d002e01fc29f8376803f151c2ce812d004e030434b80ae8033000400182ff067600241a080bf0f86040401280bb0031003616b83b70c6a056423880b30faa08540b8824115a224e44a186ed0de62f8a004cde101bd000e00180f903c204dc0068009012a00040c78183067a07f40f080c5005609dc00f80298be2066a00fc0c5000e25343c68849074e0b6c0c1856b00ba37c40e8800f00ae198475b879b09d60f4c1ea894103ca08a40ee8869118a0c3c20c80db10690026001818f011a03e409b8e97001203fc00f8714801b000c0f080f9026e0004012817b001a) (ReplayFast.packedGroup 5 0xc19d87c30efa24ac4948b6b169a1e6c1d08651004a0b3c16a8403003e01fc04f835f00920892012c7671866103a00cc3570271003600280030676006c0068a7b0bce002e00082e5059a007c5be803f0036000402782d7001600641af828f019627a4076895680330a2c000400d8002001400d80ef0f86003400ac77d125624c44948bb315b22d3411a85e70bda293c0b38a72801b00043e182e5059a007c00d80ef05ae00bc03483570efa24ac4948bb316d62d343cd83a10242074c6e083d315e2308c2638c1909ed001e1ab836504bd00160018007000a00040068035006e179c1e98a7b007629c2006c5e1004900160008007001a04dc001833b002a009400c80430066024c0028421035e1df44988ad9005615dc04f821503123144236402b86ae0d94557401980020d5c17281370efa24ac498892916d62b645a6802b00320d5c282836504be00c2012ca2d0686285a00cc2b90aee032400f40158002001c1ce804b0f49001e000800d026e03bc3be892b126224a45d98ad9169a08d400380150bda17840b38a908023133471a4007800204dc077800300221df44948b4d12622b6449582e5059a007c16b833b06ae0e140128007035e162c2c6848303de044c19781fb04a5001e00082e5059a0e141ab801f16ca043c0d482150b2611c4241812701ae053415980071b821aaa008c00105ca009c00880170031007e00088890571005e0008597013a150c22f80ae8023000402980270d8203bc17282cd06ae00441c28593022a005c29e81db0002007c16b87630a5a03f427d83b105660cac79e403180de04dc2fb879b02ae17c423685f507521e344bd8030803f1cf4020400d826e29740008a53001a03bc512877d126224a42f08ad9169a00cc033400d80020b94529800306761df449589290bc22ecc5b58b4d06ae007c3bc8d250ce2108400681ee806303a412582ef0f61007e03780a50f3605ac52b8a550cb6111c00f402386aa008a001c0f50005007e00f8a55035a0d3a001c031008a000c02380090e461774115403386ae19ac019404981420dbc024404f80020d2403d81b916920d8c2bb403f80021a4c13482328063011402380030032002600080ef05ca0d2400480930062158c01f404d800203bc1b6834907ee12a4018809308420ddc1e489e907260a3a022c047000600041ab834901de01141f9804b800201ec17282bd07f60c54684838506be0126668828e808b00041a483570f4a080c069400580020d2407783570d660a9428c805511ae00c4210825708ae11fc00285b70d3212bc1d88def0eb60112023c003008700042ac82e507d900ce66580008043))) (q (q (ReplayFast.packedGroup 4 0x3a5c001c0f500060cec0028007017e0d0c3d1800d002200040778deb0172006c39182d7076e12a431c80ad0cb20b9405f809701d60b345be801f0a0a002c2a6801501ce052c0a886f90dee005c40e8c5108ea085412981e502aa23b42f48394802f153432c88fb12022344463837902fe0b8c17080e3019d005631a876506ee25a2008c001000a003405c8003000e02fc1a187a301de02b432c8deb012e04dc115877d02de24ac49889291766241c56c8b4d01ba1e340d88077114a00440b9802c802300040028003000e02fc1a187a3045604dc3be893115b224ac4838929169a03bc05686591bd6037404b878d00ee2ecc172833b013a01f43858021059a32cc00f8729002100360028003000e02fc1a187a305ae0cec00683b71642020c00082e50b3a018c166820516b9003600080050006001c05f83430f4603bc05686591bd6025c09b822b0efa24ac49889291766241c56c8b4d01ba21243c681b100ee229400687230bba00b2006c001000a000c00380bf06861e8c1728027002d001e01f8001000a37ac09b822b028224c45b2803707f62b6410a83d318a200ec00380e68013000425481bb0d9a19441b782c2800b00340028003003600fc01587c3004a002400a402b946e0d0c51040258002006c026803d00d205d41b6804f0952) (ReplayFast.packedGroup 3 0xd5c034836d036a08bc4fe848f010211d447688f5160224141bc8e2315de344c0f184e2801700540054019809e25a400e401780320046000800303c200a40088017000e0f6c5e0855f004d0046001800103c200a400080ff003e0004001817b002a004409b80f900460744009802111f625346d480391d6d007e1aa8011004a0b341c28131003d001600081de80070314000c001008600aa000c003000e001408b80008057000c0158027800e075414480268057000c00383db02c100064ab8000804f22640004025813a0002010c4230001005e3db8000802b0d24000401185ca0002006c2e70001001e1da8000800b)) (q (ReplayFast.packedGroup 2 0x7440078013001607841b6806900b206d2002c00100120014005804d03c1002e0008029000500260218005800a0024001800106fd002600d800100060f3c002c011000a001e0308007001a00541434005800203fc00b801101f20054004801903a2003c009800b03fa0004001800502f6060c0cd86390cb2) (ReplayFast.packedGroup 1 0x1ea000c000800500120dfa002c00101f2002c08c80070009002e000800906ae03e40028371010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446800 : (runProg 6 (evenMask 217) (s2446800,get4 s2446800 0) p2446800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h51 h52 h58 h59 h61 h91 h96 h107 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u110 := (R u46 Z2329 46)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z4010,Z878,Z878⟩,(R u96 Z1619 96),(R u46 Z2353 46)⟩,⟨⟨(R u7 Z285 7),Z3596,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u107 Z1777 107),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z472,Z3791,Z472,Z472⟩,Z1280,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R (R Z2168 u110 110) u122 122),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z929 91),Z4031,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1650 1),(R u107 Z2414 107)⟩,⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4165,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1833,(R Z2593 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3837,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R u107 Z2256 107),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4055,Z998,Z998⟩,Z1699,(R u46 Z2450 46)⟩,⟨⟨(R u1 Z379 1),Z3694,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z1866,(R u120 Z2692 120)⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2048,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,(R u46 Z2280 46),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3547,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,Z1731,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z433,Z3749,Z433,Z433⟩,(R u57 Z1234 57),Z1905,Z2736⟩,⟨⟨(R u6 Z641 6),Z3900,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1414 96),(R u121 (R u107 Z2102 107) 121),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z837 65),Z3984,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1564 96),(R u46 Z2332 46),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z886,Z4014,Z886,Z886⟩,(R u96 Z1627 96),Z2385⟩,⟨⟨(R u7 Z294 7),Z3611,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4140,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u91 Z503 91),Z3805,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1291 u58 58),(R u7 Z1967 7),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z703 7),Z3926,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R u107 Z2214 107),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4037,Z954,Z954⟩,(R u1 Z1658 1),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),Z1844,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,(R u91 Z1356 91),(R u71 Z2003 71),Z2806⟩,⟨⟨(R Z760 u32 32),Z3946,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1490,Z2260,Z3211⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,Z1707,Z2479⟩,⟨⟨(R u65 Z396 65),Z3701,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1191 96),Z1879,Z2704⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,(R u96 (R u91 Z1402 91) 96),Z2059,(R Z2858 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3970,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1519 96),(R Z2302 u61 61),Z3276⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3566,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1742,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3762,Z443,Z443⟩,(R u121 Z1251 121),(R u6 Z1915 6),(R Z2747 u125 125)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3904,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u96 Z1418 96),(R u121 Z2109 121),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,(R u96 Z1569 96),(R u46 Z2336 46),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4020,Z895,Z895⟩,(R (R u96 Z1636 96) u128 128),Z2396⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3623,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u44 44) u52 52),Z2579⟩,⟨⟨(R u91 Z512 91),Z3813,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1295 u58 58),(R u7 Z1976 7),Z2785⟩,⟨⟨(R u71 Z717 71),Z3934,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,(R (R u107 Z2221 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3472,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z4043,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3663,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),Z1849,(R u120 Z2684 120)⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,(R (R u91 Z1370 91) u123 123),Z2016,Z2820⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,(R Z1502 u32 32),Z2264,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3515,Z164,Z164⟩,⟨Z1017,Z4081,Z1017,Z1017⟩,Z1718,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1200 96),Z1884,(R Z2721 u61 61)⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2074 57),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R (R Z2323 u110 110) u125 125),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,(R u121 Z2531 121)⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u121 (R u91 Z1258 91) 121),(R u46 (R u6 Z1923 6) 46),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z860,Z3998,Z860,Z860⟩,(R u91 Z1573 91),(R u46 Z2341 46),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z905 51),Z4025,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1640,Z2410⟩,⟨⟨(R u71 Z308 71),Z3639,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4152,Z1105,Z1105⟩,(R (R Z1825 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z533,Z3824,Z533,Z533⟩,Z1312,(R u71 Z1988 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R u107 Z2252 107),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,Z4049,Z984,Z984⟩,Z1687,Z2435⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,(R u71 Z1150 71),Z1855,Z2688⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,(R (R u91 Z1374 91) u123 123),(R u120 Z2040 120),(R Z2830 u56 56)⟩,⟨⟨(R u96 Z781 96),Z3958,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),Z2268,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z190,Z3522,Z190,Z190⟩,⟨(R Z1027 u5 5),Z4087,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,Z1216,Z1892,(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1410 91),(R u121 (R u107 Z2093 107) 121),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1555 u27 27) u32 32),(R (R Z2327 u110 110) u125 125),Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,(R u51 Z1758 51),Z2547⟩,⟨⟨Z463,Z3784,Z463,Z463⟩,Z1271,(R u70 Z1938 70),Z2760⟩,⟨⟨Z686,Z3916,Z686,Z686⟩,Z1436,(R (R Z2164 u110 110) u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z872,Z4002,Z872,Z872⟩,(R u91 Z1579 91),(R u46 Z2346 46),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z4011,Z880,Z880⟩,(R u96 Z1621 96),(R u46 Z2354 46)⟩,⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1783 107),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z473,Z3792,Z473,Z473⟩,Z1283,(R Z1952 u110 110),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z697 7),Z3923,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),(R (R Z2169 u110 110) u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z935 91),Z4032,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),(R u107 Z2415 107)⟩,⟨⟨(R u71 Z313 71),Z3647,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4166,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,(R u51 Z2607 51)⟩,⟨⟨Z554,Z3839,Z554,Z554⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2796⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,Z1486,(R u107 Z2257 107),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4056,Z999,Z999⟩,Z1701,(R Z2460 u44 44)⟩,⟨⟨(R u1 Z382 1),Z3696,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,Z1869,Z2693⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R u46 Z2281 46),Z3265⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3550,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1733,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z434,Z3756,Z434,Z434⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2738⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3901,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1415,(R u121 (R u107 Z2104 107) 121),(R u120 Z2908 120)⟩,⟨⟨Z840,Z3987,Z840,Z840⟩,(R u96 (R u91 Z1565 91) 96),(R u46 Z2333 46),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z4015,Z889,Z889⟩,(R u96 Z1630 96),Z2386⟩,⟨⟨(R u7 Z295 7),Z3613,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2568⟩,⟨⟨(R u107 Z504 107),Z3806,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1292 u58 58),(R u7 Z1968 7),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z704 7),Z3929,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R (R u107 Z2217 107) u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3469,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4039,Z972,Z972⟩,Z1661,(R u107 Z2420 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),Z1846,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z569,Z3859,Z569,Z569⟩,(R u91 Z1359 91),(R u71 Z2004 71),(R u51 Z2817 51)⟩,⟨⟨(R Z763 u32 32),Z3947,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1491,Z2261,Z3220⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1710,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u65 Z399 65),Z3703,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1194 96),Z1880,Z2707⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R u91 Z1403 91),Z2064,(R u120 Z2886 120)⟩,⟨⟨(R u1 Z806 1),Z3973,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1520 96),Z2313,Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3568,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,Z1743,(R u121 Z2519 121)⟩,⟨⟨Z446,Z3763,Z446,Z446⟩,(R u121 Z1252 121),(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3905,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u96 Z1419 96),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z854,Z3993,Z854,Z854⟩,(R u96 Z1570 96),(R u46 Z2337 46),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4021,Z896,Z896⟩,(R (R u96 Z1637 96) u128 128),Z2398⟩,⟨⟨(R u71 Z301 71),Z3632,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4148,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1821 u44 44),Z2580⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3816,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1301,(R u7 Z1977 7),Z2786⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R (R u107 Z2222 107) u123 123),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3477,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z4045,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1679 65),(R u107 Z2425 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3665,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),Z1850,(R u120 Z2685 120)⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,(R (R u91 Z1371 91) u123 123),Z2022,Z2821⟩,⟨⟨(R u96 Z775 96),Z3955,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1505 u32 32),Z2265,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨Z187,Z3517,Z187,Z187⟩,⟨Z1019,Z4082,Z1019,Z1019⟩,Z1720,(R Z2486 u128 128)⟩,⟨⟨(R u65 Z411 65),Z3712,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1202 120),Z1886,(R Z2722 u61 61)⟩,⟨⟨Z619,Z3885,Z619,Z619⟩,(R u96 (R u91 Z1407 91) 96),(R u57 Z2081 57),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z824 65),Z3977,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R Z2324 u110 110),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3582,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1747,(R u121 Z2532 121)⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,(R u121 Z1260 121),(R u6 Z1924 6),Z2753⟩,⟨⟨(R u70 Z670 70),Z3911,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R u46 Z2135 46),(R u121 Z2942 121)⟩,⟨⟨Z863,Z3999,Z863,Z863⟩,Z1575,(R u46 Z2342 46),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z919 u27 27),Z4027,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1644 1),Z2411⟩,⟨⟨(R u71 Z309 71),Z3641,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4159,Z1110,Z1110⟩,Z1828,(R Z2589 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3830,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1316,(R u71 Z1991 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R u107 Z2253 107),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4051,Z987,Z987⟩,Z1693,(R u46 Z2437 46)⟩,⟨⟨(R u1 Z370 1),Z3684,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1858,Z2689⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,Z1375,Z2042,(R u120 Z2834 120)⟩,⟨⟨(R u96 Z784 96),Z3961,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1511 96),Z2275,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z4088,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1725,(R u57 Z2493 57)⟩,⟨⟨Z424,Z3742,Z424,Z424⟩,(R u57 Z1223 57),Z1895,Z2727⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1411 91),(R u121 Z2096 121),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z832 65),Z3981,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 (R u91 Z1561 91) 96),(R Z2328 u125 125),Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4122,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u43 43),Z2548⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,Z1272,(R u70 Z1941 70),Z2761⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1439,(R Z2165 u110 110),Z3052⟩,⟨⟨Z873,Z4005,Z873,Z873⟩,(R u96 Z1614 96),(R u46 Z2348 46),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z4012,Z882,Z882⟩,(R u96 Z1624 96),Z2382⟩,⟨⟨(R u7 Z287 7),Z3606,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1795 u115 115),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,Z1286,Z1958,(R Z2777 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3924,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R u107 Z2200 107),(R (R (R Z3078 u44 44) u52 52) u58 58)⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨(R Z947 u115 115),Z4034,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3651,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4167,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z558,Z3840,Z558,Z558⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2797⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1487,(R u107 Z2258 107),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,Z1704,Z2466⟩,⟨⟨(R u1 Z383 1),Z3697,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,(R Z1874 u5 5),(R Z2697 u115 115)⟩,⟨⟨Z607,Z3878,Z607,Z607⟩,(R (R Z1396 u27 27) u32 32),(R u120 Z2051 120),Z2846⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,(R u46 Z2283 46),Z3267⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3563,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1736,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z437,Z3757,Z437,Z437⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1912 6),Z2742⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3902,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1416,(R u121 (R u107 Z2106 107) 121),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,(R u96 (R u91 Z1566 91) 96),(R u46 Z2334 46),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4016,Z892,Z892⟩,(R u96 Z1634 96),Z2390⟩,⟨⟨(R u7 Z296 7),Z3620,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4144,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1806,Z2570⟩,⟨⟨(R u91 Z506 91),Z3810,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1293 u58 58),(R u7 Z1971 7),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z706 7),Z3930,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,(R (R u107 Z2219 107) u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3470,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z4040,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1670 65),(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),Z1847,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,(R u91 Z1360 91),Z2005,(R u51 Z2818 51)⟩,⟨⟨(R u96 Z768 96),Z3948,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1499,Z2262,Z3231⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨Z1004,Z4078,Z1004,Z1004⟩,Z1715,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z402 65),Z3706,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 Z1196 120),Z1881,Z2710⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,(R u91 Z1404 91),(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1522 96),Z2317,Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3569,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4112,Z1045,Z1045⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,(R u121 (R u91 Z1255 91) 121),(R u46 (R u6 Z1920 6) 46),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1420 96),(R u46 Z2122 46),(R u57 Z2927 57)⟩,⟨⟨Z856,Z3994,Z856,Z856⟩,(R u91 Z1571 91),(R u46 Z2339 46),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4023,Z898,Z898⟩,(R (R u96 Z1638 96) u128 128),(R Z2404 u43 43)⟩,⟨⟨(R u71 Z302 71),Z3633,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4150,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1823 u44 44) u52 52),Z2583⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3817,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1306,(R u7 Z1978 7),Z2787⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R u107 Z2250 107),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4046,Z978,Z978⟩,(R u65 Z1682 65),(R u107 Z2427 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3666,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),Z1851,(R u120 Z2686 120)⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,(R (R u91 Z1372 91) u123 123),(R Z2034 u56 56),(R u51 Z2823 51)⟩,⟨⟨(R u96 Z777 96),Z3956,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1508 96),Z2266,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,⟨Z1022,Z4083,Z1022,Z1022⟩,Z1721,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R u65 Z412 65),Z3713,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 (R u96 Z1204 96) 120),Z1889,(R Z2724 u61 61)⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,(R u96 (R u91 Z1408 91) 96),(R u57 Z2083 57),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z826 65),Z3978,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1549,(R (R Z2325 u110 110) u125 125),Z3322⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3583,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1054 u69 69),Z4118,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u51 Z1749 51),(R Z2537 u115 115)⟩,⟨⟨Z459,Z3782,Z459,Z459⟩,(R u121 Z1261 121),(R u46 (R u6 Z1925 6) 46),Z2758⟩,⟨⟨(R u70 Z673 70),Z3912,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z866,Z4000,Z866,Z866⟩,Z1576,(R u46 Z2343 46),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4029,Z925,Z925⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨(R u71 Z310 71),Z3642,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,(R Z2591 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3833,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R u107 Z2254 107),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z4052,Z988,Z988⟩,Z1695,(R u46 Z2439 46)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1860,(R u120 Z2690 120)⟩,⟨⟨Z596,Z3874,Z596,Z596⟩,Z1389,(R u120 Z2043 120),(R u120 Z2835 120)⟩,⟨⟨Z787,Z3962,Z787,Z787⟩,Z1512,Z2276,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z4089,Z1031,Z1031⟩,Z1727,(R u57 Z2496 57)⟩,⟨⟨Z425,Z3743,Z425,Z425⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2732⟩,⟨⟨Z633,Z3898,Z633,Z633⟩,(R u96 Z1412 96),(R u121 Z2098 121),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z834 65),Z3982,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1562 96),(R u46 Z2330 46),Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4132,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,Z2551⟩,⟨⟨Z468,Z3787,Z468,Z468⟩,Z1274,(R u70 Z1944 70),Z2762⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,(R (R Z2166 u110 110) u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z875,Z4006,Z875,Z875⟩,(R u96 Z1615 96),(R u46 Z2351 46),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4013,Z884,Z884⟩,(R u96 Z1625 96),Z2384⟩,⟨⟨(R u7 Z292 7),Z3610,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3803,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1290,(R u7 Z1965 7),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z701 7),Z3925,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R u107 Z2203 107),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4036,Z951,Z951⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨Z315,Z3653,Z315,Z315⟩,(R u7 Z1126 7),Z1842,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,(R u91 Z1349 91),(R u71 Z2002 71),Z2804⟩,⟨⟨Z746,Z3945,Z746,Z746⟩,Z1488,(R u107 Z2259 107),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,Z1705,Z2470⟩,⟨⟨(R u1 Z386 1),Z3699,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1187 u32 32) u56 56),(R Z1876 u5 5),Z2700⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,(R (R Z1400 u27 27) u32 32),(R u120 Z2054 120),Z2847⟩,⟨⟨(R u1 Z802 1),Z3969,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1518 96),Z2289,Z3270⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3564,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4108,Z1039,Z1039⟩,Z1741,(R u57 Z2505 57)⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,(R u121 Z1249 121),(R u46 (R u6 Z1914 6) 46),Z2745⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u121 Z2107 121),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z847,Z3991,Z847,Z847⟩,(R u96 (R u91 Z1567 91) 96),(R u46 Z2335 46),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4018,Z894,Z894⟩,(R (R u96 Z1635 96) u128 128),Z2392⟩,⟨⟨(R u7 Z297 7),Z3621,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4145,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2571⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3811,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R Z1294 u58 58),(R u7 Z1973 7),Z2784⟩,⟨⟨(R u71 Z714 71),Z3933,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R (R u107 Z2220 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3471,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z4041,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),Z1848,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,(R u91 Z1365 91),Z2011,(R u51 Z2819 51)⟩,⟨⟨(R u96 Z771 96),Z3951,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1500,Z2263,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,Z1716,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨(R u65 Z403 65),Z3707,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 (R u96 Z1198 96) 120),Z1883,Z2713⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,(R u91 Z1405 91),(R u57 Z2072 57),(R u120 Z2889 120)⟩,⟨⟨Z814,Z3975,Z814,Z814⟩,(R u96 Z1523 96),Z2320,Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1745,(R u121 Z2523 121)⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1921 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u46 Z2124 46),(R u57 Z2928 57)⟩,⟨⟨Z858,Z3997,Z858,Z858⟩,(R u91 Z1572 91),(R u46 Z2340 46),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z902 51),Z4024,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R u96 Z1639 96) u128 128),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z303 71),Z3635,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4151,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1824 u44 44) u52 52),Z2586⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,Z1307,Z1979,Z2788⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R u107 Z2251 107),(R u46 Z3172 46)⟩⟩,⟨⟨⟨Z88,Z3483,Z88,Z88⟩,⟨Z981,Z4047,Z981,Z981⟩,(R u65 Z1684 65),Z2432⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3668,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),Z1852,Z2687⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,(R (R u91 Z1373 91) u123 123),(R Z2035 u56 56),(R u51 Z2824 51)⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,(R u96 Z1509 96),Z2267,Z3257⟩⟩,⟨⟨⟨Z189,Z3521,Z189,Z189⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,Z2488⟩,⟨⟨Z417,Z3735,Z417,Z417⟩,(R u120 (R u96 Z1207 96) 120),Z1890,(R Z2725 u61 61)⟩,⟨⟨Z625,Z3895,Z625,Z625⟩,(R u91 Z1409 91),(R Z2086 u43 43),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z828 65),Z3979,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1550,(R (R Z2326 u110 110) u125 125),Z3323⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3585,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4120,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u51 Z1752 51),Z2541⟩,⟨⟨Z460,Z3783,Z460,Z460⟩,Z1269,(R u70 Z1935 70),Z2759⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,Z2158,(R u121 Z2944 121)⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,(R u91 Z1578 91),(R u46 Z2345 46),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z926 91),Z4030,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1649 1),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1832,(R Z2592 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3835,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R u107 Z2255 107),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4054,Z992,Z992⟩,Z1696,Z2443⟩,⟨⟨(R u1 Z377 1),Z3690,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),Z1863,(R u120 Z2691 120)⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,Z1390,(R u120 Z2045 120),(R u120 Z2836 120)⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,Z1513,(R u46 Z2278 46),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4102,Z1032,Z1032⟩,Z1730,(R u57 Z2497 57)⟩,⟨⟨Z431,Z3746,Z431,Z431⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2733⟩,⟨⟨(R u6 Z638 6),Z3899,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1413 96),(R u121 Z2100 121),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u65 Z835 65),Z3983,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1563 96),(R u46 Z2331 46),Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3595,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1774 107),Z2560⟩,⟨⟨Z469,Z3789,Z469,Z469⟩,Z1277,(R u70 Z1947 70),Z2770⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R Z2167 u122 122),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨⟨Z876,Z4009,Z876,Z876⟩,(R u96 Z1616 96),(R u46 Z2352 46),Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446800 ok2446800)
