import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419117745) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 3359079) (lf 31338833174565) (lf 31338833174565)) (lf 5570617411) (lf 16980336797)) (node (node (lf 117108257235091) (lf 141304358756543) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 128106595147973) (lf 15101321425)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 117661971955796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 136905372803241)) (node (node (lf 123705863938201) (lf 3391811) (lf 123705863938201) (lf 123705863938201)) (lf 4094124085) (lf 52232641372183) (lf 139104396091597))) (node (node (node (lf 13423149193) (lf 16712130775) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160357) (lf 3375473) (lf 128105521160357) (lf 128105521160357)) (lf 55531042021443) (lf 53332690034767)) (node (node (lf 1252047977422446610) (lf 141304224751857) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 2214830101) (lf 3309861) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 139652339056726) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 11476967587) (lf 3539273) (lf 11476967587) (lf 11476967587)) (lf 95509714816837451367415836) (lf 1108007568553853078) (lf 7584210991))) (node (node (node (lf 13825851550) (lf 141303956185273) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 3424633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 105785658228184424664121374)) (node (node (lf 10330428896601853558792) (lf 3326211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7583703087) (lf 1638472) (lf 7583703087) (lf 7583703087)) (lf 129206375243971) (lf 1603340847750594628)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (node (lf 101716906541208) (lf 136354743648356) (lf 101716906541208) (lf 101716906541208)) (lf 123709085556937) (lf 62129722712165)) (node (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 136903762026649) (lf 140203773485263))) (node (node (node (lf 12013756563) (lf 17249050813) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 119309428007049) (lf 3326221) (lf 119309428007049) (lf 119309428007049)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (lf 12249124497688531386436) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 6107586579) (lf 110016382146554406048989228)) (node (node (lf 1026915284316102818) (lf 3277151) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4228325425) (lf 1558297154224275482) (lf 1657386792661942320)))) (node (node (node (node (lf 1335443) (lf 9445818464107209818288) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 3506535) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13356277955) (lf 16980385997)) (node (node (lf 117108525703317) (lf 140203773386943) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 141302345490593)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 128657088397396) (lf 103916265447603) (lf 103916265447603)) (lf 7449731143) (lf 1117024664621449384)) (node (node (lf 123156108116120) (lf 3227973) (lf 123156108116120) (lf 123156108116120)) (lf 33539064504365) (lf 1540282755446259734) (lf 9298240007368016167116))) (node (node (node (lf 147339658756124) (lf 3080313) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289417) (lf 3482023) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 69825498701911)) (node (node (lf 118208171532435) (lf 1157564759124410608) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 811043)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (lf 62128917192783) (lf 130307900334283)) (node (node (lf 12013854883) (lf 3260747) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 119311441764505) (lf 7449960527))) (node (node (node (lf 3422724115) (lf 1153058410315186360) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 3539321) (lf 129204361732267) (lf 129204361732267)) (lf 1026937276964864197) (lf 140202833862875)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (node (lf 7583703081) (lf 1835104) (lf 7583703081) (lf 7583703081)) (lf 129207314800843) (lf 130307766132963)) (node (node (lf 4228112411) (lf 3178801) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 136355146301546) (lf 1531963) (lf 1531963)) (lf 1008921229322191048) (lf 68726792478821)) (node (node (lf 10773348927599370608674) (lf 3359063) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823216705567) (lf 136903761928345) (lf 1080995317913600174))) (node (node (node (lf 46730922074131) (lf 69826438225983) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 3539327) (lf 3288703013) (lf 3288703013)) (lf 117661167575234) (lf 9371954918371161194654)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11289668610479358230546) (lf 138550948364346) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15906480331) (lf 196819964149830)) (node (node (lf 8191210140627843104918) (lf 3391803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 186922681647172) (lf 132507057873125)) (node (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (lf 3825606689) (lf 14967070875) (lf 132507192107217)))) (node (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3457387) (lf 128104447402149) (lf 128104447402149)) (lf 15235342531) (lf 1135030266031145164)) (node (node (lf 954848893111279762) (lf 1153061708313116862) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719399) (lf 116559507521576) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 17248821457)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 139652204838996) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 1925227)) (node (node (lf 3422855203) (lf 3211591) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 122609976533143) (lf 9298226494919463764140))) (node (node (node (lf 13691617436) (lf 25233924152) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 3391859) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 117658348609682) (lf 1157563659344281824) (lf 117658348609682) (lf 117658348609682)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 58829979639883) (lf 15369789635)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 125359358771296) (lf 3825541145) (lf 3825541145)) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 3178833) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 851282596235411612) (lf 136903762043081) (lf 8523735119))) (node (node (node (lf 5570224147) (lf 2072701) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 3391869) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173398221003) (lf 125909316706469)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 138554572243056) (lf 33539064487963) (lf 33539064487963)) (lf 5839167571) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (lf 105015844126878) (lf 9150562459341049888920) (lf 62129856946257))) (node (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 1843297)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 1679557) (lf 196819963920422)) (node (node (lf 6509830175) (lf 3277119) (lf 6509830175) (lf 6509830175)) (lf 105015911211163) (lf 186922681532436) (lf 139104127639781)) (node (node (lf 3154436131) (lf 3514795) (lf 3154436131) (lf 3154436131)) (lf 1441185969377509408) (lf 15101288661) (lf 132507192074417)))) (node (node (node (node (lf 145140367032329) (lf 2023603) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716705222821) (lf 3309933) (lf 101716705222821) (lf 101716705222821)) (lf 46734143692867) (lf 1135026967093543068)) (node (node (lf 47830433718291) (lf 141304359002337) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 125355600674856) (lf 4228243499) (lf 4228243499)) (lf 119311039013001) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3293473) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 128657222615126) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 61030076801067)) (node (node (lf 3422904355) (lf 3408201) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 999917878962077846) (lf 69826572574827))) (node (node (node (lf 148439304618014) (lf 136905775456473) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 69825364451359)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (lf 12175328519692063703115) (lf 1053967672365564066)) (node (node (lf 1286293) (lf 3162411) (lf 1286293) (lf 1286293)) (node (lf 101716973658265) (lf 138553498501216) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595533) (lf 1071986469458493610)) (node (node (lf 29140078338083) (lf 3277139) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022027194524) (lf 136904298930389) (lf 132507192090831))) (node (node (node (lf 10403094675) (lf 208915598770236) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 3506557) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839052867) (lf 140202699612375)) (node (node (lf 101715094446217) (lf 3195149) (lf 101715094446217) (lf 101715094446217)) (node (lf 131953275027624) (lf 116560715481146) (lf 131953275027624) (lf 131953275027624)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3309875) (lf 12819112095) (lf 12819112095)) (node (lf 11584834534455804051498) (lf 139654889193596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107619411) (lf 68727060930637)) (node (node (lf 125905692598437) (lf 3440987) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 52232909905995) (lf 1657386792662171728))) (node (node (node (lf 10182981046451145187346) (lf 141304358953183) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11611234469) (lf 119856968712216) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 1585320401457250336)) (node (node (lf 10404224882845128286226) (lf 3293461) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 6509830169) (lf 3440961) (lf 6509830169) (lf 6509830169)) (lf 855787295844155546) (lf 14295802005) (lf 139104127639725)) (node (node (lf 11678318759) (lf 3424613) (lf 11678318759) (lf 11678318759)) (lf 5033730115) (lf 14698586317) (lf 141303419347153))))) (node (node (node (node (node (lf 548883) (lf 9445818464107210014928) (lf 548883) (lf 548883)) (node (lf 31339370061863) (lf 3408231) (lf 31339370061863) (lf 31339370061863)) (lf 6644359235) (lf 15101239501)) (node (node (lf 99516339626131) (lf 140204310388959) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 110514274869385) (lf 17248821471)) (node (node (lf 102814874558611) (lf 3408153) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 132506789159081)) (node (node (lf 88521290514584) (lf 3490115) (lf 88521290514584) (lf 88521290514584)) (lf 4094124077) (lf 1540282755446358086) (lf 139104396091565))) (node (node (node (lf 368669) (lf 17114783959) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 3408241) (lf 128104447385737) (lf 128104447385737)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 87421443301523) (lf 141304224751841) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 4093911069) (lf 3326245) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 3162443) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 123709622509781) (lf 69826572574799))) (node (node (node (lf 1204243) (lf 141303956054201) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 3449251) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 954875284611965122) (lf 105785658223678075989245982)) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3288703017) (lf 1736788) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 1603340847750594596)) (node (node (lf 4228128799) (lf 3326251) (lf 4228128799) (lf 4228128799)) (node (lf 136351858458792) (lf 138553766936676) (lf 136351858458792) (lf 136351858458792)) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 136904298930377) (lf 140203773485231))) (node (node (node (lf 801725406134829203) (lf 16980484285) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703019) (lf 3441023) (lf 3288703019) (lf 3288703019)) (lf 118211393167559) (lf 140202699579551)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 102157552558725185994768402) (lf 110016824881924623630434348)) (node (node (lf 1026919682362613922) (lf 3318163) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 4228325409) (lf 1558297154224209946) (lf 1657386792527724592)))) (node (node (node (node (lf 1597587) (lf 9445818464106941382832) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 3359083) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13624713411) (lf 16980385949)) (node (node (lf 117110136316053) (lf 1153061708850118878) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 1376296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 15101272273)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 131955623329876) (lf 101716973740197) (lf 101716973740197)) (lf 7449862223) (lf 1080992018976014504)) (node (node (lf 1335331) (lf 3293509) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 12617996332616565440534) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 25233924152) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 3506545) (lf 128105521160329) (lf 128105521160329)) (lf 11953868503918762827842) (lf 53332690001951)) (node (node (lf 86871620378770) (lf 1157564759124410592) (lf 86871620378770) (lf 86871620378770)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 7181459523)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 136354072559706) (lf 31339638497305) (lf 31339638497305)) (lf 53331750395977) (lf 130307900137643)) (node (node (lf 15235080355) (lf 3293515) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 123709622509769) (lf 7449960495))) (node (node (node (lf 5570207763) (lf 1153058410315055288) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124826914795126824) (lf 1867876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 6375596059) (lf 3211569) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399027) (lf 138554169589866) (lf 34638710399027) (lf 34638710399027)) (lf 1080978823360118984) (lf 59930565189709)) (node (node (lf 95119098552483) (lf 3408215) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 9150593986187843240136) (lf 1144046262788145326))) (node (node (node (lf 46731190509587) (lf 210015244632158) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 117661570236615) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 139650460008506) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 196819964149798)) (node (node (lf 1318945) (lf 3440955) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 186922681647124) (lf 139104396091627)) (node (node (lf 25841275035683) (lf 3440993) (lf 25841275035683) (lf 25841275035683)) (lf 1441185969646010416) (lf 14698504347) (lf 132507192107185)))) (node (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 3178861) (lf 101716168335497) (lf 101716168335497)) (lf 15235375299) (lf 1008926177527169180)) (node (node (lf 954862087519248530) (lf 1148553160883421374) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228259887) (lf 117659019165736) (lf 4228259887) (lf 4228259887)) (lf 114912455598217) (lf 15101206689)) (node (node (lf 981871590655615122) (lf 3490077) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 119861129461846) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 4094074925) (lf 135804653068439) (lf 9298240007367613317292))) (node (node (node (lf 385055) (lf 141303956300009) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 3424627) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 15369789603)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 8120639529) (lf 128657893703776) (lf 8120639529) (lf 8120639529)) (lf 12396644407632502292552) (lf 129207851638955)) (node (node (lf 1351717) (lf 3211601) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 119311441666201) (lf 8523735087))) (node (node (node (lf 3422773267) (lf 25502392428) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 3416479) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 140202833862863)) (node (node (lf 119309428007063) (lf 3211529) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030833321) (lf 2064508) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 130307766132933)) (node (node (lf 86441664369572614550798358) (lf 3162419) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576115739) (lf 139654083887216) (lf 34638576115739) (lf 34638576115739)) (lf 6107603027) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (lf 139650796044462) (lf 9150593986187843141784) (lf 62129856946225))) (node (node (node (lf 46732801155093) (lf 1720444884026638398) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 109961363914776) (lf 7315365933) (lf 7315365933)) (lf 44535120453641) (lf 53332689952801)) (node (node (lf 32437673615379) (lf 3195157) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 2214830105) (lf 3350935) (lf 2214830105) (lf 2214830105)) (lf 102816351084699) (lf 14564368581) (lf 130307900350669)) (node (node (lf 1324083581899038754) (lf 3539297) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1441184869865881632) (lf 15101288653) (lf 141303419363537)))) (node (node (node (node (lf 110512261243017) (lf 1859763) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (lf 55530236715075) (lf 1135030265628426396)) (node (node (lf 47830836387863) (lf 141304358969585) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 128654135607336) (lf 7449468971) (lf 7449468971)) (lf 128107132035209) (lf 1859683)) (node (node (lf 2214830107) (lf 3457315) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 131955757547606) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 13355938164705535475786)) (node (node (lf 6644129827) (lf 3424585) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 1108007568621101206) (lf 62129856929871))) (node (node (node (lf 1433759) (lf 136905775456441) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (lf 117111747322053) (lf 69825364418639)) (node (node (lf 18143619751945) (lf 3227907) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189365801) (lf 138550545711156) (lf 26941189365801) (lf 26941189365801)) (lf 113813212455107) (lf 1876069)) (node (node (lf 1548445) (lf 3195179) (lf 1548445) (lf 1548445)) (node (lf 136901614280873) (lf 139653010145376) (lf 136901614280873) (lf 136901614280873)) (lf 123709085573321) (lf 1062978719843958954)) (node (node (lf 55528894275619) (lf 3342675) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 123709622493337) (lf 132507192090799))) (node (node (node (lf 12013707411) (lf 208915598770236) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 3539325) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839118407) (lf 122610245099679)) (node (node (lf 119307280490633) (lf 3244301) (lf 119307280490633) (lf 119307280490633)) (node (lf 131953275011240) (lf 117660227125306) (lf 131953275011240) (lf 131953275011240)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 5839151171) (lf 68727060930605)) (node (node (lf 125906229469349) (lf 3490139) (lf 125906229469349) (lf 125906229469349)) (lf 4228358201) (lf 52232909905947) (lf 1657386792662171696))) (node (node (node (lf 10182981059645553156114) (lf 141304358953151) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992683) (lf 123155503644696) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3326229) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 10625756950164884652056) (lf 3473729) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 846779546229620890) (lf 118761551593620) (lf 139104396091621)) (node (node (lf 11678310562) (lf 3457381) (lf 11678310562) (lf 11678310562)) (lf 5570601027) (lf 16980336853) (lf 141303419314385))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014896) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 3424615) (lf 26940786663433) (lf 26940786663433)) (lf 6644392003) (lf 16980386005)) (node (node (lf 117110136283283) (lf 140204310388927) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 119311039013063) (lf 15101321377)) (node (node (lf 120407060603027) (lf 3424537) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 123159530176596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 123156108132508) (lf 3178821) (lf 123156108132508) (lf 123156108132508)) (lf 4094124061) (lf 1540282755446358038) (lf 139104127590605))) (node (node (node (lf 630813) (lf 139654621749462) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 3441009) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 53332690034719)) (node (node (lf 118207768879251) (lf 141304224686305) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 1474612) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 876643)) (node (node (lf 4093878293) (lf 3162407) (lf 4093878293) (lf 4093878293)) (node (lf 3825639465) (lf 125358956118106) (lf 3825639465) (lf 3825639465)) (lf 53331750412361) (lf 13355938164155175485482)) (node (node (lf 15235063971) (lf 3195211) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 119311441764553) (lf 69826572574767))) (node (node (node (lf 1543675923) (lf 136904835801273) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 3473785) (lf 96218878664867) (lf 96218878664867)) (lf 1026932878649893058) (lf 123710025195735)) (node (node (lf 10330428900450345582600) (lf 3416479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695672361) (lf 1753174) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 1603336999258325028)) (node (node (lf 6375612447) (lf 3457325) (lf 6375612447) (lf 6375612447)) (node (lf 136351858458776) (lf 139653278580836) (lf 136351858458776) (lf 136351858458776)) (lf 132506252353741) (lf 62129722712141)) (node (node (lf 10773132750418941878306) (lf 3490133) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 8523341855) (lf 123709622395033) (lf 1144046262788374734))) (node (node (node (lf 1220629) (lf 140754468831420) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 3473791) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 7449894983)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 1744981) (lf 110016824868412175078228012)) (node (node (lf 1026919682631049378) (lf 3342687) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 4228259873) (lf 1558295504352788506) (lf 132507192107241)))) (node (node (node (node (lf 1597603) (lf 9445818463007429755056) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145800) (lf 3391851) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 15235326147) (lf 16980287693)) (node (node (lf 117110136348821) (lf 1153061708850118846) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 128106595147913) (lf 17248821465)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 136353669906516) (lf 101716973740181) (lf 101716973740181)) (lf 14027448523) (lf 1117020815994978472)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 122610110881991) (lf 8855504637150434525356))) (node (node (node (lf 1679517) (lf 25233924152) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3539313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953940561512800755778) (lf 69825498701903)) (node (node (lf 117657945956498) (lf 1157564759124345056) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (lf 43435877294147) (lf 7181459491)) (node (node (lf 12684861595) (lf 3375401) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 138553095848026) (lf 66524279119913) (lf 66524279119913)) (lf 62127843418185) (lf 131407411962059)) (node (node (lf 12013887651) (lf 3342667) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 136904298930391) (lf 69826438324303))) (node (node (node (lf 1812127763) (lf 1121531562716496056) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318524526761) (lf 1917034) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 128108474425509)) (node (node (lf 4228112407) (lf 3244337) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 139653681234026) (lf 34638710399019) (lf 34638710399019)) (lf 1080987069898670284) (lf 59930565189677)) (node (node (lf 99517145063587) (lf 3424599) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 8265118743802991411352) (lf 1144045712696787118))) (node (node (node (lf 46732801122323) (lf 210015244632126) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 117661570228418) (lf 9371954918370892693662)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 116561655005256) (lf 12148170915) (lf 12148170915)) (lf 1712333) (lf 1612349146315407398)) (node (node (lf 2214846489) (lf 3522875) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 1531270608053633044) (lf 132507057873101)) (node (node (lf 2751782947) (lf 3473761) (lf 2751782947) (lf 2751782947)) (lf 1441185969646010400) (lf 122610245001371) (lf 141303419363561)))) (node (node (node (node (lf 145138219417609) (lf 203416228479026) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160359) (lf 3195245) (lf 128105521160359) (lf 128105521160359)) (lf 1017924579749298371) (lf 1135030266031145116)) (node (node (lf 954862087519273109) (lf 141304359002361) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 128107668906181) (lf 17248821409)) (node (node (lf 981886983952629915) (lf 3522847) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 135804116066455) (lf 1957999))) (node (node (node (lf 647199) (lf 141303956299993) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 3473779) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040583343) (lf 128654940913716) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 15772442819)) (node (node (lf 1319069) (lf 3506473) (lf 1319069) (lf 1319069)) (node (lf 8120639513) (lf 131956428636256) (lf 8120639513) (lf 8120639513)) (lf 12396716465226540220488) (lf 1071986469458690250)) (node (node (lf 29139809902627) (lf 3244369) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 136903762043033) (lf 110621361578709332567638062))) (node (node (node (lf 82814444134824463330082835) (lf 208915598770236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 3441021) (lf 129205167055019) (lf 129205167055019)) (lf 5839069255) (lf 140202833862815)) (node (node (lf 101715631349909) (lf 3227913) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318457409704) (lf 2080894) (lf 97318457409704) (lf 97318457409704)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3195187) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 138555109113976) (lf 34638576050203) (lf 34638576050203)) (lf 5704933443) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 3359067) (lf 125906229436579) (lf 125906229436579)) (lf 139650796044446) (lf 9150593986187708924056) (lf 62129856716849))) (node (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 116558433779736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142154308) (lf 193520556818512)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 837768498751226002) (lf 125357748158536) (lf 837768498751226002) (lf 837768498751226002)) (lf 1941709) (lf 132506789388489)) (node (node (lf 53328528777241) (lf 3375425) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 14564368533) (lf 130307900350637)) (node (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 16980386011) (lf 141303419347177)))) (node (node (node (node (lf 11275534473) (lf 16510632114) (lf 11275534473) (lf 11275534473)) (node (lf 128104984289445) (lf 3162479) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 1826911)) (node (node (lf 47830836371475) (lf 141304358969569) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 131952670539816) (lf 4228243495) (lf 4228243495)) (lf 128107668906121) (lf 827491)) (node (node (lf 1946378261) (lf 3178789) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 136353804124246) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714439) (lf 13355938164705535475754)) (node (node (lf 87650737709102135901454371) (lf 3457353) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 1108004270018969750) (lf 8523751535))) (node (node (node (lf 1695903) (lf 136905775325369) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 3375481) (lf 58827831894059) (lf 58827831894059)) (lf 125907840344261) (lf 69825364418591)) (node (node (lf 84626873552489231146975240) (lf 3260675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3288719401) (lf 139650057355316) (lf 3288719401) (lf 3288719401)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 128658162139236) (lf 136901614280857) (lf 136901614280857)) (lf 132505178595529) (lf 1071985919098699946)) (node (node (lf 29140078370853) (lf 3375445) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 136903762026697) (lf 140203907735759))) (node (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 3359103) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027664488512367419458) (lf 140202699612367)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 5839151123) (lf 68726792429645)) (node (node (lf 125906229502117) (lf 3162463) (lf 125906229502117) (lf 125906229502117)) (lf 4228358193) (lf 50033349713947) (lf 13577312605488510795824))) (node (node (node (lf 86321931657363) (lf 141304358887647) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 125354526933016) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 193520556703776)) (node (node (lf 10404369013426501156891) (lf 3211543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661720085) (lf 138551887888456) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 123705863954589) (lf 3522881) (lf 123705863954589) (lf 123705863954589)) (lf 855786745484361882) (lf 1761367) (lf 132507057823949)) (node (node (lf 1384489) (lf 3506533) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 14698586269) (lf 141303419314353))))) (node (node (node (node (node (lf 141841429446674) (lf 8892402629997261095088) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786647049) (lf 3457383) (lf 26940786647049) (lf 26940786647049)) (lf 97322144410151951708749891) (lf 15101239453)) (node (node (lf 99516339658901) (lf 140204310257855) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 123710025179345)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 1117024664621449416)) (node (node (lf 123156108132504) (lf 3195205) (lf 123156108132504) (lf 123156108132504)) (lf 8389107771) (lf 1540278906820018198) (lf 139104127590573))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 3457393) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 141303956250849) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 811075)) (node (node (lf 10478020867438799962132) (lf 3211559) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3825639449) (lf 128657491050586) (lf 3825639449) (lf 3825639449)) (lf 62127843434569) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3244363) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 136903762043093) (lf 8523735147))) (node (node (node (lf 1812111379) (lf 1153058410315186392) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 3506553) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964839618) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 7583703085) (lf 1785946) (lf 7583703085) (lf 7583703085)) (lf 129206509461699) (lf 1603340847750348836)) (node (node (lf 2080595991) (lf 3522861) (lf 2080595991) (lf 2080595991)) (node (lf 136351858360472) (lf 131957099724906) (lf 136351858360472) (lf 136351858360472)) (lf 132506252353737) (lf 62129722712109)) (node (node (lf 10773348923201055662114) (lf 3539285) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 136904298930329) (lf 1144046262788374702))) (node (node (node (lf 29138736029715) (lf 2089087) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 3506559) (lf 7315234859) (lf 7315234859)) (lf 113263121064130) (lf 8265145767599913156766)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 136351925076026) (lf 3959840787) (lf 3959840787)) (lf 1679563) (lf 7449665575)) (node (node (lf 14966841503) (lf 3359035) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 46734814781461) (lf 110016824881924623227781164)) (node (node (lf 1026919682631073957) (lf 3375457) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4094107681) (lf 14967070923) (lf 141303419363565)))) (node (node (node (node (lf 13020446866) (lf 811091) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218129416) (lf 3441003) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624729795) (lf 16980287645)) (node (node (lf 810733705035423890) (lf 1153061708849987774) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719403) (lf 109962437656616) (lf 3288719403) (lf 3288719403)) (lf 119311039013061) (lf 15101272225)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 138552693194836) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 1117024664621220008)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 135804250415303) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 25233924152) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3359091) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953940565911115702338) (lf 69825498701855)) (node (node (lf 117658348617879) (lf 1157564758855909600) (lf 117658348617879) (lf 117658348617879)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 1286299) (lf 3408169) (lf 1286299) (lf 1286299)) (node (lf 66524279119897) (lf 139652607492186) (lf 66524279119897) (lf 66524279119897)) (lf 62128917192781) (lf 131407411962027)) (node (node (lf 15235113123) (lf 3391821) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 123709622509721) (lf 69826438324271))) (node (node (node (lf 3422740499) (lf 1153058409375531192) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (lf 4899528771) (lf 140202833862871)) (node (node (lf 101715631349911) (lf 3383707) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 1966192) (lf 132503030849709) (lf 132503030849709)) (lf 1053955576194228418) (lf 130307497681093)) (node (node (lf 6375596055) (lf 3260721) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 136355548954736) (lf 34638710399003) (lf 34638710399003)) (lf 1080987069898653896) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 3473751) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 9150593986187843240088) (lf 1974385))) (node (node (node (lf 29139004497941) (lf 210015244501054) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 1245208) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 1269787) (lf 3522835) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 117661166649416) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 196819158614054)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 1531270608053633044) (lf 132507057873069)) (node (node (lf 3154452519) (lf 3490145) (lf 3154452519) (lf 3154452519)) (lf 1441185969645944864) (lf 122060489179290) (lf 132507192074449)))) (node (node (node (node (lf 145140366901257) (lf 2023651) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402121) (lf 3244397) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 1135030266031079580)) (node (node (lf 1237015) (lf 141304359002353) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 981886983818403986) (lf 3277089) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 59930565173323)) (node (node (lf 3422871587) (lf 3375433) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 1108007568621101254) (lf 7584211051))) (node (node (node (lf 647215) (lf 141303956299961) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 3506547) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 69825364451407)) (node (node (lf 13745439023113) (lf 3195139) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 66524279021593) (lf 136354475212896) (lf 66524279021593) (lf 66524279021593)) (lf 12396716473473078771788) (lf 1071986469458690218)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429847708) (lf 123709622493385) (lf 140203907735787))) (node (node (node (lf 10134659219) (lf 25502392380) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3473789) (lf 129205167022243) (lf 129205167022243)) (lf 5302181955) (lf 122610245099727)) (node (node (lf 119307817394325) (lf 3178765) (lf 119307817394325) (lf 119307817394325)) (node (lf 131953275027628) (lf 109963645616186) (lf 131953275027628) (lf 131953275027628)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3227955) (lf 10805829783) (lf 10805829783)) (node (lf 32439015923739) (lf 139654620758136) (lf 32439015923739) (lf 32439015923739)) (lf 5704933395) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 3391835) (lf 99517413531813) (lf 99517413531813)) (lf 139650795946142) (lf 1794139) (lf 62129722499121))) (node (node (node (lf 10182836931263069331474) (lf 141304358953199) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686315) (lf 117657945423896) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 193520556818464)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 128656283091016) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 132506789388457)) (node (node (lf 6509830173) (lf 3408193) (lf 6509830173) (lf 6509830173)) (lf 855787295844221082) (lf 119311307415701) (lf 139104127639757)) (node (node (lf 11275657378) (lf 3391845) (lf 11275657378) (lf 11275657378)) (lf 4765294659) (lf 15101288605) (lf 132507057856721)))) (node (node (node (node (lf 13423018121) (lf 17114800375) (lf 13423018121) (lf 13423018121)) (node (lf 101716168319113) (lf 3285391) (lf 101716168319113) (lf 101716168319113)) (lf 55530505150531) (lf 53332690034775)) (node (node (lf 1252017190694215698) (lf 141304358904033) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 4093878299) (lf 3227941) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 138552827412566) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040845519) (lf 109411845445267746617638954)) (node (node (lf 11208532131) (lf 3490121) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 9076798002144061472918) (lf 7584211023))) (node (node (node (lf 1695919) (lf 141303956185305) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3408249) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 105784551419033653416149022)) (node (node (lf 10330428900450345598996) (lf 3293443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62125695688745) (lf 1523770) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 1941613)) (node (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 119311307448473) (lf 140203907735727))) (node (node (node (lf 12013723795) (lf 17249050861) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 3383707) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 6107586627) (lf 68726792429613)) (node (node (lf 810742502202319010) (lf 3211615) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228358177) (lf 1558297154224275530) (lf 13577312605488510795824))) (node (node (node (lf 99516071190675) (lf 141304358887615) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 119310502125765) (lf 15101321433)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 123705863954585) (lf 3547567) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 52232641470535) (lf 132507057823917)) (node (node (lf 26940786663461) (lf 3539301) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 16980336845) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ce45a88b29b0f11542c14d858e92214a6c1c82900e636065238c510ad535fe03983009afb1a7c3a48d7b884e35e63608d7796de27e26bac7431ae7214c6a3cd4714a135c621386c1189a15a26b7c23b047e17842ef80f101ee35b625984af171521c61e088709347292c4d143b58816139422343b3876a00ac1d94d6b90ca35a63078cb499c715146714d6780be02aa6b2c4ef09d61b6a6b1c4e70999358627a80310c161e426afc4f10885357627884469ab717bc2d0805d0c0204425cfc601173d35662e286989aaf28fc6aac3291059354e5e288289aa320346a7c2a91005353646289e90ced352e2b68d49937e351e4628d45947e20a26a1ccab10512676514899c9a831cfc36d4d3f8c3e19da69ecc45147d34ee14280309a730cf44254d37867a212260ccc190dd134d662285709a6727d43ce88cf14ba21d2698c8cf1392160a697c8531a5b30cc5274d2b8b6a2132630c79d18c134a63db8bd49a4f29544294d25919e297466a4d23872e215a690c62919aa347e60885829a3b290c4e64d1b9762160a68cca5f1391345e164820e9a2b2fec4fa497191d2287c4b84d138ed2205c688c1db0dee1b72682c3af075a3412687c6a51a1b11543744d0b8d5e2072684c1db0dee1abc3b486dc998313f46604d078af20c7a682c7810061277652589dc9a072794476c039118623b2680ca0114be265a67fc5590c3e178267ec81b0e6d33ee3148c9299f3043c2f74cc9999215c267bc9bf14a627a267ac40908cd33ce087837c99e31df40184937919a24da498ca43126133be61989f499db1ec44354ceb99c2215a674ca5d119e27d43624ce7989e2fda672c43f0db5338e3be880c996b1e0465a4ce196da257a60ccc191411337e5b689c099bb1e7466dc69d0dd1336634e86ee99af1a743ce86ea99ab18a44374cd390da33465c18a5c999f21ac666cc3313cd31764468c5d111d332e15880409993270433e8cc7918e27aa465c9c510ae232c52c4ba397462972662ccbf12ed330e4658a471059330627f886a997f294c4ae4cbd98aa21aa65dc6450b3532e64cc8cb794a627da65ac783006132ce523890793e2241a658c82117dd32be607886c995b1bfc4234cab918e2902485ca4b121532a65208a4312f1329e3ce886c994b25e4651c8c7148220aa650c7051885327e0b383d6993b0bac1bb4c9b807203ec472890d949a243264cc75317e9325e646895a992b233c52e8c938f3a21aa648c82d186a21ba647c5830a1221aa646c8cf14ba21ba645c3a706ed322652e88cf14421f6a643c7bd190b14fc4044c83888200c2640c5510ad924ce1c38856919323244994c7f92b6297c5174c7d8cae31ee26485ee98f31e1c0184c679046319a63bc82f18eb215c639ca3f18e3294c5284c6f8b4e2132636c5a710952f3e5e78a5c98cb20842d68c6498d723145014c698c4621ba633c5a318cb193c2cd4c1b9836082a631c65b0b4131864678a5d10d9317e26585ee92cb23344b24c5d8cc6316e3df804098b326fc4628c57947e20b262acc351059314e4178a3f14a625741814c5191962712627c56d189b27ec51489c298972714624c9f112c5311e4cc8c4594a626fa621c33b109931065d98960987f1ec44364c3d83b608ba61dc79d187320c461bc86d186b28f4619ca5f14b930c64188c2f8dd230b65fd8a3c985729045218a249853206c18c4c278cb21682612c4530dd1308e34e86c4984326745148a44925328ec4944967919e259a60fc8cf183b28f44174c1b92662324522882e983311dc4cfc8cb133d305e3b88864982b16f44234c1388b6160c28586e898232734607ca4314c5264e51d8992981b1a9440a4c0b8ab218c4604c45b0b05301e22586e8980b16942ce4c03905e2f0e5e1895c9803229c4234bff922224fe50f893e97fb0b7c1c682fe97f7297c5004bf989e200c25fbc4270d892fd634e86c297e7207c44e85c710952fc62a9881497df169c2cd4bed851e09025f5c3f909ae12d42168be99346292c4c24be78dbe1b74279877f00612f9636f86dd09e6110a5f1c51d17ad2f8612b873c97bf1a7c3a0871c97bb1a7c3a4871a97b71a7c3a48b790e362f665278a0b94be282a5ebc2b500812f5640f889b11152f4e34f872497a313a413e8030979f297c4964bcd848e0de25e5c3cf17930f340204bc78f7a225c4454bc593ee2f0e5298a3e978329ec0398ab0977f28a45034bbd80ca15aa5ddc2ff03661b825dcc823079e198c4494bb782760dda5dac6c1176723244fd4bb1974627225d7c86510ee20725d6c377103222325d5c65f175319740204ba7902e1cd25d2c8c5137e15aa5d1c8cf13792e8637086db0df6077a5bec8cf16f92e2600381c317112e7e2ff8030973b1cdc39e8289173713a40184b99903e22544474b9791ca2e5601488b9917223625c9c7970dd522ce459800697231ad4265873a971f01b45c6c0751717001c5c4c02911662e1e52588d696ff2dfc4714b8593922e0e4678a3d10512e064d18b7f949626c25beca010dd11dde3bc877700612dee3a98b79872e21525bbc45f16eb131420a4b73800e00e445b8a4d11c92dc6472803896df214c5b6c8c714a92dae40a882b145e297c51e4b69881a102c39a4b67811615ea5b2c1db0dbd2d8e5ae8b5f03b62d861998a8a96bf0c8c18c8b5d86522a925adc12b0061) (ReplayFast.packedGroup 6 0x2b74702c5531c093ce6570838105be3ce2656c8210b6232b27a3cf3d0f7e1ef43db889b10423d1c32c85ff111e01040af81630bde16847a4c40f099d3d1e09d889b1e7a1ef43df8f47005e20840208663111e058c6328bef0c253d1e09d82f707613d162138f189e871bcc3714f41825a00c263fcc7f06013cf644d88211d5a223432786610cc63cf442385b107a20a9c79fc80510161e042a44f3d913620844468ead0cc2198c32786ff1e620f44153886310113cee16f8abe9e732b2c79bcf331e6b0c946204f338d3a2a3c54a8a91176b109c5da8bf09e6313b42a44f2f80822f2c331888e9e5b01cc5374c41838231047234f2b82c61682794c81f10462c7276ecedd0b413c9e22a881518d61ba2471ca4b11c52ed65da8a349e4b2b5c16f88149883310417f4f238816133a790c6e91a2a1b026a6c8151a9a160a78fc8b1111528765258a1c9e3b00e404f88e9143e24024fbca5313ed3c6e16f82fe9e3315a462686c49e2f109c23a8c470ad13c560d98bf49e271d5c3614f11912a3c0a787c81f1136211a786c73f10a53c2e0f486ee9e130b243f14f07919e1ba2782c6e91402297c5108ec49e07207c4454f018ea6109c77fc8531dfb337c2b449c1948627024fcca4313f1241652189049df73a6c5324ef98e6617ba77bc1a50d71266e521899a9deb048c33b4ef3905230be34e8c2e9de3002c02e8de09ddf27ac74a4eed8e660df2775c06102213ba63cb86e89dcf0e5c1804ee58d3a1d4c6c64ee38f2a1cda770c05d06ed3b7e5df89ce983f307c5004edd88ce002c00684111db70bd440e4ed99d7e25ea607c81510d6303c5194ed78c46324a769c86f1da6298a76ac7531ae53b4e5218a0519b93b4663989329d9f1e544364ecd85d6342a765c3c112663b266308a4e9d8f105c69e4ec585921f82761c2c914ca3b063f08ebf9452289a75ec4551d7714c423a4d3d905234f42b44eb98ab2187c7134eb79046165a75ac2ef10393ace37a8ce49d63188c7214c49938a31241804eaf878221b2756c823111523961dd8c3a91b300e44728a4d058e23640144eab88aa336a754c7411bc53a9e3ce84551d4b347c43548e791ce00e2751cc2f10513a864f589cd948627346c34e9f88aa3a762c189cf1d3728a450386e89d331dec6ee4e978a623a560bc867c9483290452189eb0c463842749c67719aa0f8e1f188309d23333433b4a41948220a2663ccc710613a3e33e89ef93e227ba746c74310a53a2e005810f1bc12f665ec871c9d1331cc6914e8788621c1a742c4cb17220dcc2f74e838ea61b02740c8230b3539fe19283009cfb06cc3614e7b871a215a73cca3f118b23145288d229cef34644f348cf9402233c52788529ceb1cfc7304e73918a29444294c6d904231b2738c82b0ea62dba737cbfb149d39b63ec8a5d94ba39ae52f8a209cd3022c0764e679a5a215a732c8531cc734b44354e6196de20aa72fc67710ae397663889e893ef27dc5fa4e5b8f2e396635286e89c6f38dc7184be18d6e2f8272bc37f0e7e21926fec3bb111925762258dfc918f27a44f588c5118e25744cd830308f639560328e4a9ca70eec3ed879511193946042831e9c9f0f7c33b4e4d8686022c1a34e4b882e15ea724ce231039391e0e08bf48e5f1cbc1be4e458b6a34e2721ccd110d5390650288c714c621aa71fce31192a279a71ec7cb0e6938ee39f86c09c732fec4de4e37998e20a271ac5b1109938ce03983029c6314c433a4c6b98d628c2717ca631c5b290c5024e2b83820bfc6208bf69b0336044174e2987020d6a713c455139314c42c189c9119e279c33a4e2581ba034c0314a2f919e28bc40a4e238012002c35c4d4d9396294c51849bf9a9a26fa5d8c55108aa109c2c18bb10ad1388619a8e1f82f220b433b8cc7998e290270ec37f10ad346e68d8dee9c3707046114e198592083270bc9c9119e38564f386769c2701cc6f789bf118a27a4708c1790ced383e19e80ec9c1b0cdc4174e0b9a3228f2704cc591bdd330e66189d09c0f0b243ed4e05884e15a2701c5510ad138062988dff8c3e19d26fec7950dd137ee3cc886a9bf31e544454df782f203126facd5317ed37ce3148de49be30cec4244def8aa215aa6f6cd530d8537ae4188bc50d8537a62a88b6a9bcf20b451e88cf14ba37963d3886a9bc71a7c3614de1899e17ba6efc3c118d1377644b8864984f208c6134ddb98060c1a6ecc335105d375e6c68427189d375635c881c92fb29a41f688cd919a25f26e9c7a70dd137463cc8dcf8c5221aa6e6c5510ad6337c42d4dcb9b662db65b689f89b9314c43ec4dc78a621f8a6e2c4550ddd370e3d386ea9b8310943604dbf8836113423b4dbd8ab622ca6ddc5550aae2e2a6dcc69f0e9610a43604db780ca0c726dac4550b0d36ce3a488549b631a7c6d7c7410d8136b60b9806f017d36ae0038927116f293445b4da982f20fca5cbc177170f2e5c01c494380522e1c49248c3928612d446189ac9b4f340423a4b7d88aa14c43ec8b7d14413696392871d09b212d26d1c74916f136860378300990301cc6404b83970628026cfc575063d36760bc80c29b370ca46ccc2df07020bfa46bc8d70051365e1cb832918ed36561bf8d939a8e215a639cc7310592dbe5b78a409b2315446c7c0730ad5363621386c09b170cbc4164d8985c622ca45acc4f0d81)) (q (ReplayFast.packedGroup 6 0xa8c7fa402992e600a2003c973000d248e4b9892291f725cc47d403993c600e245fc9e3117d26a64f189aa9233278c48c48f993c623e246eca1f11b9230650f88c0917b287c45e49a5943e26a24a7ca1f129d23ae51d88ea917728ec45d491f9476247a47fca3b11fd23d651d88f491ab28ec46a42e9949a0ba24c1ca4d1429260652689a49277293449d48f3949a23ca477ca4b11dd24e65258938924b292c4924945948625124bfca531e91138652984e0880f294c203496d94a6275a4b4ca5312d1256652f89d484eb25fc13a415392fe054a02ac97f00a9255e4bf896c921325fc484491393e2244a093c9f1024d25564f889da92a727c44e848e1945223820ceca290339205651c8814928f28dc40a49459466205248dca351029158e4dc8562922b26ec2b144e1935e1382203c981080d244e4c1840685d3255417448ef92a60ba2475c95705d123a64ac82e884eb251c13a48e1928a09d20cec91b0339054e48a8152824f244c093405591de015201cc8eb0071237647480388053238401448db91b600a2460c8dd0051001e4608006917f22fc00348bd917a001a45dc8bb000d3c8634e8f209c9301847244c7f8d3a31fa7edc6af1fb536b61938dac9f5b1e5c6874fa5867e3eb27d0c33f1f41322e1758c8a9f131be47c44bed84f23e921eac82107a9098e1318bec9e4713947914ff78df621327fac27705ad3fce0bc832707d93fc609d861b1fdf00bc1dc4fed89921cea7f5c3bb19a5303652e886c9463294c5188c0c9fd3132439a4fe78a3e14444054fe5900a144c4064fe389921482508ca2914212946528882c9fc3006c076495f9486257a506ca5314193f7e40f888c9fbb091c15b4fdb8ee61cd427286da94a3294451f4fd982c20dda7ebc55916013f563b6876f00613f4e3bb88649fa3093c1ba48e391c600e27e7c27d04b53da622a8f689f9b13c43704fcb9046193c4474fc99a1e2c227e3c39f10ad3f16317886e9f173e2c37148df8052278c46f4fc3901e1b027e0c73f0dc13efe3a188549f7b2014277880a944f289c51489ec9ecb3d943ec4fbb9bf63ee66968e8c9f6f1e745854fb58d3a2c1a4b8c97100713ece46988b7916e001a4c5c9e3131522e601488b9129533f667e8374931328ec4c44fb184aa0dd27d7c9b3130f29344c34fad8e0a17244274fab8e0a21227d4c74116113e9e02c812b01253e960d081e49f4706a40d383749f43006c2e480ea940f07a44148a451452281c66b4f9f9a5a2152528ca5314a221527cec5c910993e6e13c83749f3318a47214f9786f20bc412d4f958c4637927c9c53516ff2dfc01c4f9184ae0dd27c7c4610b393e3617583749f1706cc17f4f89904238d27c3c82110993e1621986da9dc30bcc7704f8388c2165a7c0c65911253dfe15c8f7d83d208b27b9c8211ee53dee2258f789ed33da43744f798a4612827bbc6fb10913dd63a98f669cd71f64500ce6b14013dce3828e349ee31c144264f6f898e10527b6c6a516113dae2ac8b029ed3203c2c34f678fb63d9642a8f6398e2288a7b0c43d0db53d7e1be8375025a2e72678c03911c623423c5c77f19e11e263c4802f0f15263e525898e9ebb1b0c36386a108553d6e016802b0f192fbe273803087ab058c0b38bee87a70f5401d83d29c1711544148e0b0b113d6652a89eb1dea215a7abc63d10dd32be4088efb10d928166578a049eab2a5c59a8b3b15be0b241e083ea9ea70abc12d4f518c1e18340184f4f8c12182c0184f4b8442087c2544f3f8c4e19ec27d85829e6300b401783b09ae314c43cb87430fb131fe4158c2d0ddd317618e8319026e02425dac38715c527ee2778548938b1a746b848638e0237c2184c82118fe226c62e889b195a208463f89c513f60c243df82a71d5a193c79f8f3d1e62202434e873f154a2b045638cb5075e35ac5618553176a0b744314f49946220527a3c4710ce90c264108c7f0612010279ec6f315953cce0e786dc9dbb2124635c33b1549218e34e88630f02184c09c831f0366306678c8bf1884e2b02184c89b1042198c445879502c62fbc63f8bcb13f632b476e859b0b4216d42258cf508ce104440e82dd1e66377418783091e8621243808acb0d3a306454a8a910dd231ac5f84c1994de2b04561842700263062799c73f0ef61f94424833b15961a747998ac3158229bc21380130d8232e665c847693f7208463f889b0cb2223c4458d290f7e01040af81630bde16842ff8f48938b208463f889b195a0bdc4e28659111e222c5e587bf0082058c76e49c5904231fc44d8c5d1e7a27ec4108c7f17963d2c7a385a70b6a37743bd8b25167a2b845838a7d0aa61a9416f8073138a15aa79ec82118fe226c3b587b71bba22345e58f3c93f7208463f889b13f6169c79b8f4a93f7208463f889b13f61cfc6ee8f371e8d27164e28bf113e228da4fdc82118fe226c4fd8f379e5e3c963df83cd111927ee410889b195a3d2c79b85b50e02212419189fa98ff19845e349fb95861a7479d89fb084e2b5c5788a730aa60e040398c7f1e4927ee36089fb1452270c2b485710aa601cc53c4f379e96169c44d8cad1e8e37743bd873f1e6d3d36331866100813d2e44d8cad1e8e37743bd873f1042211c38087e51d5a19646b58f369e73154c7a24f379e763ce434e8f331e6e070436189fb1452270c1c08ad915ae) (ReplayFast.packedGroup 6 0x148c05a8417093e172454349c992d627646b7835891f7414c47d8b0116262ab458a855305be27248768c0f1631272637986f9163638fc57748fb8d76414c4e490ed21e22ad45558ab1155e15448148a6314c2299c4e08d1d12da27bc2b585690b0616142ef85e10cea19dc02283f7095e03c423880b5085a01dc47d898ca1e343b482990f105be2c0c5938551181d43c616f90ed20a61564877cc0f159943b6357877110ca1b6c27890df8276184a692c8030a4611d24e4c6f30df234945558ab121be2adc55485511391349637c86f31a4a2c0c5788b2921d715447534d258df21bcc2ac8d25166a420e7538af29a4b156416f86f90de61aec84185830ab211545768af90f3a21ac5318a67138225144f790a088074204692840315a5439e4668a688807414c2018b3b15462c845978abd05be15648708381064a439c5a686a51a9a28bc22a895b15fe0c042de90e9887e01942bd50e78d5e1dc436e8865050a3d42872c17913d619da871c525170d438637986f916a6389c57f440388062a9286fc6f908aa2aa286ec6a51d3d100e829834905be100c54b8b23162a15641e08381064a21bc5318a6912be25144668f1b0d363d540d9877b21b71bcc36e50d985920c941f54403a0a62b1416f856508062a541e083250702335486bca6314c229a44af8969119a4356180835b1fe60fb408d8047027e434e07d8079218723d4487440385be15641e0838119aa298c5308a691a3a25144b488cd0b0616141ac835b1fe6100c0cd80f501ee42b2607c6a50f4e303a83fca6110d5349684090531a4a2cb455d8b55163e2a845ac855905be0cb44168a3f147a25fc61990c29a4b41fc55e8ab115722ab482a8d24a1a32ad4867c7a71d6141fe82982df20fe2d5c5518b21165e0cb42ac882d147e28f465f897f1a321a6c2c18d9b03661a945a6877108aa1b8421f8afea0ff414c83f8b1d20b62a4a866c7a7163141fe829907f153e42fe6689028a0ff414c85f902914c632ac865907f216a2caa865d0b5166d41fe53488cd20fe25a465f82df0aca0f0419283811fe60c041ad83591e360fac07880f7031e06f415e807911e224e445986ab048543263a388d6a18f10e420a50c58e8e2e52861c32d10d6203c4168a3d1a321b942c150bf85be42fc54f8a950ab243064bf8d44a17f0b7c83f897f0ab2416c59550bd8a1e1522840d081159542ee3528b3ca1731e9c59e505ba0b642d285bc3c9078e2e1a85ac32d1055423e50f8bc31aa9349641583c11a4a28f2840d05321022c845498c9715594206840908f165d42ce45e88f691c306fc1c182c304762382858c8bb127a090a840d081154942be07b8b8aa103156416f9099210142b645b88fd013d42ae4b690890bc142a62e4884aa14f2cc458b861f1649429619682df0aa220b451f8a3d148e31144bf8d19214727bc2c190a1a13619d2839ca9516560704196882d20e628fa84fca2f147a355284ec42d000e263284dc4030ad615a4036847109b6421284cc5591029425e34e8a2ea12b256c50f481585be1a7440a509385be25fa848d07914c5423e54a8c97155d423640f888ea117417c07c50898b0a1a740a3897f01f20b8445d890ea10f0504026811b01f123863a688e0a10b10b44c286a91165420e4a98a6720514206551906320ff2984814507d92fe298283dc4e709e2105283cc69d128941de16f8815902a259450f5075800e2652839c2df188a32fc4bf83031e361a84351807500da0e2445988d720e310a42b4506d85be41b2837c8bb134d41b64169063147d41ae30f8adaa0d32abc30f8aaca0cf28fc82b5065960a2c0c30f8b00a0c71a744bf50619382276264bc3c1192e287a82fc90d16e141762ac8584a0b728f482ccc332051415e415905595160cb45524a1f8702287a829d05320aa2c8c3198b14a0ab188c3148b12a0a72cec590861f165d41461248738a09f15ec204859ca09b144428d84a6a097095c7af50498a5e14a45c35047891e1254403504595160cdc5375043959a1d24565504182c2044a81fc78b00621104370503d855e0acc0d8503b84ae3f5439b50399faa1cd281bc03f0a2e40d639e89d504b140ce5408d7114e540c60b280aea05f05e433c502d8a3611b26e1c6a51b8540ae55f9029878221ba810d021204f2d343a48b44a04b2b3c6fd8acca0471e5c38d5021969a40745a2501f8d3a1d24360501d8d3e1b027ffcfff168e1d2459f501b8a62004c23c50198a3e19ac80bc03b0f95405628f87cb202700ec33650118d6e19a6176881c8ccb19a401e8664a01f1fb43fa8734a01b1ad440e500b88621282804c1650161401e3cb8b32a00b0bb440e81a50631400e18d832105da0782800ca8b066229ba7ffc7430ea62cf27fecacb146a2a927fdc00d035a133439e4ff98d6a1adc0074ff58c2e3d2609c857a946717e45194a5f84ee1cda529c08b01cd28ee2058435147528a600482ef1451293673d88530ea62aca525c38d0ea628d4521cce110a928ee39a89d50f2528e639b8a378dc226ee0d089ba946b07045fe4a338bce17f44ea803094530214513c31d06360a140f04a1f85be0c9450ac1c105fd27c6357843913c7132c20a49db8b7a275e37c884c93ab1cd413e873c93a305e419883f2937709e40ef49b996d21abc22084cd0e6926be0df8bf4935719e451387e292e7))) (q (q (ReplayFast.packedGroup 6 0x2d4286aca69119a29844b48a6312be0b7c1e0838121a942f685e90d78bf62c4285ec2df0bae17ec54890d30c3a18bc3168629160217fc5cf911521ae2c1c3c383c10702446485e886d12f225dc4af896906020d6c1ac8047023a446e14d8c9aa2330e0416f8a6314c229a44af8969119a445e180835b07d63fcc1f6804702360af403c88f511cd445641083230656212c2da8a74a1af434c30e862916022e7c30085ff21ae25e45128a63217a1cfc3bb8cb516122c2c3cc8e06a17b2084432837f05020f041f58ff310da0b2453a8795161616d46568809217a165a86bc1c113f2257c78d837f10ca1cfc30087771bc62c22869c2df0bae0f041c0832521ae21ba839c04721a502d605a8aa4a0db18e431b90fd0d5a22dc5b883c720b71ebc4364405865a154c83640b5816a2b2215dc6a5145d06764ab8a6883271e7459a40b595aa0b7c0ce80b515160aec196905b0c4618bc3168b03165a41cc592882d147e28f46228cbf18661014473911512fe15a42b583fd00da22ec0c98d9aa1470b7c8515115960615542ab88bb036a366a839c32d105a28fc65f8cb7104e0b7c0e0907322230c0c40785670d89416e82d8a8a85770aec5878b2d16aa188c81488210c46154c5318a69138223346c78a850b6a325c5a1884710961bcc19183c107020fac1648b5085770aec87ad10120512c9e41085b5108e1bcc59488fb8f3a3aba202c3c710da1e543d788fb164d0aee530896d14c60b7c1a490f5161a2cac2a98623128a17842ef869b01e203dc07a84ab192e2d0413a8b4911f61dc4432873b027609ec157861304b213c40d086e084eb1014530896d14d235bc35684af09621c5c45b88b311ae2dc41c481bd057609d2887c4f9096d43d65328ebf14c643d43118b03221e2c9488886f30df22ca4578879d222714c476251119042257c4e082df108e21242da85b1064629e4578807306060c040da81bd0716363c2b891050846235a887ca6312be287a87ad0f5158d44162aa8557116543d687a8a69119a29844b6896914c6257c16f83c107020c947f9835b1e360c041ac83eb01e203dc0da81bd057a090c4a0893d11f201e42a985df128a101445d50f594d223345318e2d12be0f041c0832521e9067605a819d220a2ce454b8b2316622ac4887908f166d443e16f8a9716760d242d3882110960c8c8878b330782287c1c08c9712b632fc4b38c3312ee0d6c1ac886d1eaa176c11c87950ed628bc34d8736a21f0c8c2d382df152e070434f820514c22cec886c3c122171e9c4365105a20a2a92884c561117532461e083331921441656a819d220a2a2a883c7630052286a882cacb2202325a881c243127e23da87fc5a71042211a72ac0131b39379e3cb8e06840b32dc65f86c51caa0c0a0cec2051bce43fc59d8b39152e2c8c59b8ab1118e0cb431b8639033a2cca87fcde721fe44063118ac6a1ff379c1028b5715462d645978abd118e0cb43108625169a06764158a3f033a291287ec6ab047f157c4bf419d977e0b7c352897f0ac2157c87286eb0f56239c45d823f036a0672872c1ef03da2dca6f3c2051bce2d5c59d8aa316b22cbc55e88c7065a0b7c5a686a5105628fc4bf85610abe439287dc381060143e62918674a1cb2d5c551832d1056291c4f78a3f197e32ac16f832d0aca0e046cd90e5060206d445988f100f243de0bb8676a1a305bc47189849bcf08148688b39152e2cdc55888c7065a379c59950d1840a434455d8aa120b62d52868d0f715722abc46390d0a1ef40a45318a6912be38b465588cd1aaa0e041e08a9f118e0c945a490f587d63c6c0ff8dc2a1e714ac33a50f18dbe1b6c14381dea1db1dec40150e185920faa851c389210306f417f4205816a08145694f0585922742102c5a71042211c37c86f3040a18742cb844b21022cec5518b5315fe231c2988b4d0d4a1e5c7825081a146188c59a88c70f3a420459950a396521e744638b2721031a94761c6e9177e299475748c7a1463d42102c5a71042211c37c86f3040a2af45448ab1156e2aa4814879d0a623b0a102c2df0b4e20844258323108e1be4379908116762a8c5a98aff0a623d4433a90a313d627b45a68e2d1d7e1a943cb86eb0fc207fc10288c6a103169c41088470df21bcc425902914c629845338a6912da27bc4668f5104c2428c870867521022ca42988af0a1c30c8c1a483811ea9420619182df12be38b437c86f30aca19d433b90810ac2157c8528dc3070205e40bb83011e3601e40c690b2a14b2d1c2988af6a1471e1c3578865050a09ec37087370e7610e428c8d62a10325142ef85e1181e1a9c26a84f901e2100e25b89a311ad02d682990810d76100c05a8b0f16722aec58f8b5905be40a4850c55114c6299c4e08d1d2146251205ac6bb20a602d48508b5716762a8c5908b11214a2af2850c0b520a6428458e8a9320b62ab2850d053016a4282867ccf70ad134c66988a3ca14342845588ab9155e433c7588ab50f2a23ea850c2df21da156485090e1166d43b65818b2b0aa243864148a3f147a25fc68c8c330b061b9443550a185be1aec814855914c6299c4e08d1d195625144f785831052428458648fb8d5e1dc439a886509ce437a05ad05311f62cec5908b11157a154416f90e121da2d343528d4d12fe28bc2258455139627a44de8aff0b0a19d433b856b0ad2) (ReplayFast.packedGroup 6 0x2a928d8c4e30a9146be1c3817907d946b60df875f17e9466e51f8c6d98e224ca05ac0b515a928d67088a86816b31b405a8a352335416682c8a4e946b0c9463680b5146a466e54b8a95078246a251acac918da02d41e091a9233220ac5958a35164f259452d8e7a946b46a48968a35164a2c9c53c919b23452c9e8d48e7b149e30cc66a8b27162546ae09a80eca353188c8d151a79a5a21ba8d2c4d50ce9051e0a3804d01f5467e6398e7a98db31b456a519d8a4a114423c517f82a2189c5b84c6d8bae02d46368a9707820c9464dc2df071a39ec52a8a4f12be259c619830106b621b44378c3f023a011c3d9814b1935300e601830098db45fc2eb80b507824674548919f23460c8c3148a9320aa31b454f519fa33e468e43791a1a32e29828cfd12d05be0e34317862d1cf62954527895f12ce30cc180835b06b221b4023911aa33b0c948ce912d85be0e34896519d8bae0b7c1c68e7b14aa293c4af896718660c041ad886f008e18bc07d890f11ea466c03c512d9f8e2954527895f12ce44b28cdc62d0c5e0b7c1c68e7b14aa293c4af896718660c041ad835910da019c88d5199947e465e6388e7aa32b29644f78676a32716242c18051013d4646022855d0b09463e35786e0a31b1a944a2518b887e1b8a8c4cf1b2146461e0da8b8aa30b15740268584a307244407d517fa2fe2b528c0c1430ced45fe05a83c122fe2b2238cc2df14aa293c4af894512ce0d6c1ac819b0e32090c01181bd01f601b4182517f9cf6293c619886f0c5a18bc436838d05be259c1ac829b06b629544af89c10bae45e446e8b71122203ec03a83050ad6063c8af517d80ea0c128bdc2df21ae0c0403680faa2f3155c036856aa2ef2efc48d4c8f8c76323a8bac5090b05347e31d8d1f19d944ce3169132816b02d4552517380e203128b8c79d156d45be8a38864a2db238c5b8915f1b0215a4214842111ae01ac45b441d91c62dc420e915f1b011076038806911ae107445b516b93022dc28b4c6a30d4222da8b3c629226102d605a8ac8a2cb1e9c5995163966a1e6459940b5816a2b4a8b0cd8f22bf15542ab88b6a2a3258c6288961176645428a6c4170dbd42f635786dc871345346cd40b5a17a02d41c48ad4a2bb0e0489a51418b9245028adc5511641455e6248dee9b3303ec1ad43899b320e248ab9055153d4566668886ea2af0c941c451558aa241e28a9c69d17ed45462138569101e2fda8a7c295053e082289cc82d147e311489c514d905a28f4619886f0c5a18bc4368a3f197e435c4b48c45036a0b7c82f914d0aaa15a41fe897ea29b22f445d891111ce03ec14d8360a277238c46b84290ae144e647188e711ae107445d905f8aae01b46c0441d8aaa10742b443898bae36641c491390c5e18b41e0905f10da44ec4b28a49228b20b4568513b85be0f041c085d721ae0c040368ad1105a28fc4b4835b22360d6289cc5d720be40a2899ccc10ce9417e531895f2146435c16f8a69119a29844b483c1070213841f5835b06b23c6c18082bd031e44e21c4c2df0bae2a7c1e08381071220b4436886f147e18bc3168cbf12d2435c180835b06b201b488d4d9995160c94545905f2276366430e862910d244cc8a2873f22970b7c1c08c40a2670d243ca82df10ca0dfc79886011e360ec44ad8cbf0502259c4bb835b01de452c3ca8ff307d60b24899514b900a202437f85490a1a17ba6ccca8b227636645319028a277253c0e090290c5e44ec8a2d145228f1e1c5cf51458c0232d48a2513b86922194798860107622194140860106fe21a4314861d03821e541a4914b197e25dc7f983eb22760b248a39132a2972194140860106fe06f40da81c10f2a0b7c2eb834921ae0c0403680732276451c89982c90f321e941f5897712d20d6c1ac914981f62ffc1215133950244cc58d51478de6201289dcb17226629f24a7d13b0792253a8a2c777167e1e6459e513b8bae44ea8a1c4270ae1450637c88469b33257c6cc505f9d5e4504316862f14c6257c86b85d720bd45064358a69119a45041e484e0a283175c545886b2277298c530896914d2233489d513f8b6212a289ec7db0fb20afc824513b92be435c16f83c107020fac78d830106b60d6415e82c3036a44e603680fb127f243c488893f048622ec2aa86ab128944de1938a6aa26b01cc7f98cc5060144ce41085b50b36165c05380a5022217bc28a840f099e003c3bb84ad8d6e093439b438994d22334530896914c6257c1c083c10bae3c6c2708389095944c62a88584929f29a446684e1870205c41f6438987120b7c13283c106b112b6531895f21ae29a44668a6112d20b7c1e0838120be0fac1ad83591e360c0401b8047031e03ec4878911123e22ec4a788c1038e108416584ad0eaa14bc270512f8aa2251286bc2df0716434e03a8300a0bf29a44668a6112d2298c4af82df07820e041ad835906020fac02380fb051e417a85ec0b5217a435c8698b58a25b0c0408e835aa2571c7426c8724a1a72d548698aa0a253243449d824306be011c07d51278d5e1dd43705121802611ea86bd0d70bf6448458651258eaa14bc3ec51238d3e1d2c38e51219522434e19690d30c5e18b4415911f947e292465f8969119a445e16f83c10702445a88ec1c118063c6a363c1c10d8d328e82a8ca2a17b02d485e8ad2a23323ec5a851158f3a)) (q (ReplayFast.packedGroup 6 0x90a4e6c9cd14a911463d184511d4948369068a56994f298465350b59cf6295465590b4a45b242c0a3522b949e25642ef4d3190561544698495792ae296a914c0f701e201e2913c975151548966288946a3fb0b041f54d7f864e35fa84bc551152125d6567832512e931862a9909692eb0f048fe8c6112e9488e2408409088948864b08bb31d51487e681863ea43b41f443651ff864a47fa90dce2d1a3a47e2754c1c11d514866625856ca42f26c429952159b62484e6778dfaa4230d34436520f9766246a906cebf0fb1482e3d2886c98f31e1463c5209884e36c2903c79910d948162999203805226da363c4290eaa1b1a4f0c8dd16e2278431f8553172a48062118568a3ff0f048fe90e710dd47f61c090e0a3f7287c59251f988aa47de374880f0b0547d619891b2a3e747ac8f788d723e31d6442951ef8722215a8f6c9eb1eb243cc46b51eb871e1d6c42a51e99cba214a8f3c75110a947960f7820ca3c70cc40bc83f0a3c31d5c3ed51c58d5207b43754c95992a28f28d4c40b09ca111238cc7191549468e1e08cd4a34316f48ee517d88aa11d28bdc8d511b544f62a88d86a23f05e403c50a38b0645ec23a42bb85be0aea7e6c675028a19f278dc6af1f9a3c6a839c52f09be1f6278dc6af0dc21b743f686f516d2110a64dc5530ad11c6605a8ad4889b11348ed429ba242105c38786da84eb1e5c89e40b585be02d413a8719152e0a6c59c838d07820c9464d8b05234221bc61f886d0f663c6c73d8a55149e296c4af8967119a435c1ad83ed02963d5688f817a99370c941e0838d05be3d5430e8c9b0bae414c41085a70b2e112c73d8a5514b6257c4cd88cd143e0c045fe83eb16620194103857b082e10fc23b8af29eab0f048d14f1b871a0b7c59390d4927f17244eb429b952e0b7c1a488a1166a0f041c083251eaa25e44bb897512be25a461990a31e360d6c1ac886f187e21b40da814b05362dc43cc91c48e332a2c49f838d05be41cc1e091a9158639ec527896718660d6c4378c3f10da052c16f8a4f12ce0d6414d835b14aa257c01c88dd16e2250448887190aae457c07d81b522f944b636e86e10df2110a86ac32b1afd33866708300a0e724fc1c682df0aca4354311862f07824784192912d1cf62954527895f12ce0c04839835aa3c339ec1958a5b119a46ba8efc7b108a63bec67650d58aca0f048d490d510dd477621f857aa3b7156c2c151cd858a1d6c3ed51bd9cf6397433a517b9a32265a836c327237924fe5458275016a41b449f8ad2a29316d47c351298aa2160a49fc2df114224fc8a483c107020c9416483eb12f225dc4ba895f12d230cc1808f1b21460d6c437886d187e04740da814b0c461e943cc912916e1452616f8b0b16524734311855307820e045308c9712fe25a44b68b3f0d360d646b785df04722d1c25587710e7524fe2eb914914c629845348969119a475c4af82df16160f041c0832509c20fac1808f1b06b60d6485182bd008e06d449f917aa293175c16f8acf192618bc1e08381064a0b2443683eb0f4a1e644bc897712be25a485183011e360d6c1ac8047023a06d48a451d98a621f828e7c85f0e6941b616f8565222e41b4596862307820e04192886f14c62984534895f12d2233478d830121460d641ad91d307d606d407880f7057a473a8eac95913cd43d622a8b1ea0db159413a80b5114241b487a8a6314c229a44af88cd23aa475e1e090d9870243628eac96905be2ca41e08381064a0fb41f583011e360d6c1ac90a302ee0af402381b5239f01e44788939116643f412151cd9bbe2ca2836c0b504ea475419588a107820b7c437886d187e188c3178b290702474c83687a512f223744af891107160c0403380faa22f17ec5694275816a09d442888aaa1971da436d440584f61cda13ac40514c632ac13a90cb152d09d62028cd1153e0c9413a51038dc2253e4dd873a871301d46f74275a20602d42028cd1161a2d5454f8a6112da298c4af82df21ae253c1c48b2b0aa625fc2ef85e10d3612ac07b80f504ea325c5a48b410ee21cec39a89bb0dba1fb4457494f880a440c6688a9f129e2c32881c405239a473c54f8b2b23aa0c942b28a69119a29844b48a631c5a257c16f90a307820e04270911706b60d641f58f1b060200dc07880f7036a07fc03c8dc32205475653488cd23a70f048e8c3811fe5473e6688404a39b101466885650bae2a7c86ac32521a910162028ac88a5b14b43a287d8a3971adc40e51c981e21782202c4052051471e3d38b4aa383004c23b51b782c2018a88fc8dd122d446e0958059011d10162028ad0a0db0b7c1c08ff306b625a44bb4405880a2a2c19690b50c5a18bc2b2911e880b470459c8b3720522c1454b911b164610145988553152e0cb416f90b520be28fc6228cbf12da25fc2b4869b20da105c59987710dc206cc4dd8f1b0e761cdc25587950bca0d3c436511b952e0cb458285d7236e42d451f8cbf12d20f044368c3f07020b7c180835b06b201b40a5911aa383470481483898c462a5458183891655471649d8242a387103c28a8466a3832a2c56185d715a20e261e0832d216a28fc65f8388a37f0cbc6c58073147e32fc87d4da18ee21b821c5c2df071636828dec2df22b946ee48289eaa37308e439b51b7865a20b45e190d6a36b0f241e38b70a3670f048d740b5816a) (q (ReplayFast.packedGroup 6 0x33dc6f749a5896e269448853b78a5e4e4a9dac79715694ece24a8d5ea3b70fdc8ed516180e605e49c280c522c2234c00c53b1827604bc1bc52aba55637ba5c1cb831f593ba627984449b4f1a9422a8da71dd14ebe319886aa75b1a7c86053ab947e32dc99d53a98b7e03929d3c4e509994e9614082d6a5a30cd496853a38c4645629d0c3ad1ea14e7e13c8258a73b109c69e539b8f0621929ccc12f02254e5e18d831f067607829cac63d078a21ca9c9c6290ce92e2621484211711244e60984590972244a9c7c69d271a4e2c8a7938ea723161c2838584a7172fd44d7938aa71f43945b8820904da2e528a7c1ef229e1baa9c6c1bf271706dc5c553898aa215b40e0938508420c0c183881105c64bac36188bb04e6236a9c3c63319254e160dd82e106054e0637f9380989f01cc62753838e023002593cb2717f9486644b888c989f109c6279218a703170c423537f8726070c183537d88aa4dee2ac861f0b0525c632d859a879725c41e5537981364de20a9c0f5077e054a9bcc63522614dde22a842723814dd675f8e06873f0e7c0378306a6db15649b65219838248644088bf6a6e7148c15c8806a6e3106c35086c4a6df112c63f536d8c6616129b5c179017d4da67168cd6a6cf0e4c1609048a6cb4c544098d8ea6c719dc72e8d22a6c316e444e884aa6bf1a74375535d878a2e1a9adc63310dd4d661cb8ff31a8625e29abc897111d4d562ac861f0b094d4e28f8734a6a31f0432e8892a69f050c0a2886ea69b0a9c16b534b91261fb444753498f2e4d1e16483971ecd4d166388976a6870b8c4bf53419a86289299ec29d26794cfe0cb818d05fd250e4a181f2a67b0a441f54da18d5e368299dc69d0d814ce61348bf4a66f19f427e8534a66b10645c547d78fae0fca999c3a7063d42061c99080a6630e4c17f932f84d20faa02ac06d00a94cb63db88b0a65716a42bd5329a2f60052993c5070dd14c964628976a647095439e5321856a0f5a98fc255079a0df298ec7b310e94c6e1cb83eaa30f06f48c350d3872a434a654c82d19520fb298cc15701614c5e21088baa62b0e5c989c07326194c463808340989301cc6248d90a61f212c42386fb06814c36180930b92be4c2652a8d22a2a301cc8a85307902e211a982d15f16e11eb63d688e2a6071d744295301808e03e297fc62310de17841dd80ef06ed25be460896ea5fb0fe425a52fb9c3a0dda97cc69f16d5312e2a98c4aa30318ac8c04c4b80e6312a97bc61d112513861df84e09f8b0f247e24bc3865e2f0a97ac5530ad54bce1f8812307d54bc644c888aa5df136c70152eda5d60fb40908deea5d704946f752e98b66166a973ca4713de291475f87e107ca19f2972c7a30c5a21aa31dc1bb22bd114631d8450a5c7192444752e1870e215296fc06d06014b760e1839305fd4b6e12a8736a5b315645b546bd98e2214c622897f0d7a15a296bc1c11bd54b560b3816106f14b4e62a902aa5a305e41f6897919563762967d105123a0712966c0ed01d2029c0c252cb8d421a8c459515183824544181521983824862964cebf0fb548662138bf70606203c90c52c7989215c2962c5b525870cfc42552c18592082295fcd67257b00f42334a4394860c0295dc1c1059249844bc83eaa5030c9c1c09280a57303b407481570309389e2a88e26a56f00fc1e852b582f20e5c33e8e5d10b94ace52c89ef1c2147a68f48e30a5631bbc957c09b21c94ab60af85eea55745e40e181bb255301d4953c42908422e2a952cdf90de14a8e5178a4ea543057c1e8529f82b6061294ec62920554a6e3af839910b9378e0e18de2a5331dd43b98030a52f0cf494ac08b06354a4e016802b0f214a461bf831e9dbf3b7c377528f9a0211e2946c6ff09514a2e22c845b16e54a261d683af00612fe643283ad075e2fe2943c8650dba04ec69d52858aa6363a096c37d06ea0a14096528394aa2152940c55100e631242b6527f8a8e129a93ec40908d949ee52a89f90d8149e616583f2a4ef1e54402412d825a0ee293ac81906ee0df413d83b8a4e70ddc13d837ca4e31f64615882a852f0a5c0ca8240a4df32741bd82ad1f9d49b60ed86dca4d70e5c19281c124c149a634f87990d82499e7039265996e288a907c69f241e3aa2931c39b02e60fca930c9f912be497e361925d90220bfa438c87114ba381a92dc4d70855496690786c0a4af1dd43b98319063a04dc01852558d460b844a24b8983762e221cec39d24a31d7c42a524f8d460b844bf43dd8ea61a743ce925710da493c3748a031c5a31c4512885507ba1f6a927c75324aa1e7492b886b0a0e4944436924f02a21a743a987d911c623b44d889951af2141c1fb84db08ba18a429952578ea634ba928d2510ea649567398a22a4a72e5492452518f3a1a743a987d908e235e2927c79d0ea60a741498cd7249b28043ed4c4b871a0c04625856aa497057405552498a0e05445b8406780ce0b8c1805247872e0c9c4af89f9060e0bfc037806710220b8436186c50eba1d7c20d8b8aa48b15ec09d8c82a487006c2524b938d4a2e4a81ac81b2069490631b8ceca477156491d511d865a447291fc55b116d48f62ce851b19e948ee3198d86a47318ec67652378c662c5a91aca3118ad48ce2a985e0a463015c047522f9d4a0d62651cca314a92f0e0398d8b17860c02752c18f04ca) (ReplayFast.packedGroup 6 0x3ff67fe8a8aaa730c94545553782c60f42a9ac5ef025e0442a99c02b0c3554c6572875315c154be03994e0aa5b0174088550b911e542c445552b8ea654a66918ab29d77109c75d5527956e2aac7728aa8aa4b1a746bc53b5a76a2adaa91c99b08e92e362aa81bb1719548627185ef025e13b430d44e38a1a138c2a6551f876a17bc09784f10c3554760b58fa0a2ef45dc72d49bf82f226fc6c7536b80e60c9c9b54187830a061c098801b01d1546e09b83b8aa331984a8bc7c11115428e2a88455084e14c48515515856a1f22a89c4a5094e13ac2235511a0da2a12a87d427167954361538234aa17058c5f15509913a222aa83c1b31931541620b84a49e6b2c5c58d8a93072e1d4c79a5503803608d2a05c2b3008149a698a8a6ea2a34c5453b509b901e426a70fc32b22a1378e3a09268816b0bdc05a47c78666387a25dc6b509751f163a68de28c2b1f1401f87c68c2318440168614a113461484450ab8ab242aa95dc32525753c6e3b48f1a816b219c05a44bb8976502a625c2df18954b5e19692d69477103451d4ffb90363feaa02c69f2809452e192914aa62b0c9c98a5081864a420281bc51f206d374e3528dd2a7f71adc9fd5361903e4d8292dc3f924b5506640f8ad4a18f1ac486346cf8d9e50629cfc1a1273d492e02e924a94970c94525550183be1b82a7fca3d18663742a7ec0650635507ea0f8a66a9f718a422a847523ee265aa7cc2f110392e5e0b88b96a9ef47bc85b54f590ae19dc139934f278d53ce6228e02a9e314c493854ef8ea253b63a78b86a6834d043ec54eb9a6e1732a74c9bb06e9539e29887971cd63eb2a72d4711b9d538e411881ca9c30e3452154df918a272aa6ec08b29b70ce418e54d98c3e177aa6bc38d10a953566388b789af71a746bd54d3872e290a780c5511e0153462a889c4a99f172438554cd835207ea4b7c1a103c10e864b783a0a997301c250445788ae1ba2678ccf1002953260328320a98f095c39b54c581160c7aa61c39724d64a0a7e1cc45196e3f0aa60c009012552fe19c85bf01163f8297bd2f70ced52f61f683f305260b2a7e1cfc30ad152ee4b685dea973109c6bc54b78d4606343614dab9b5607caa5ac7410fb552ce34f87411bd952c63168ceca95f1ecca56c86d053a4d7a928c38f24a127de41489f7147d4eae9d588289e1738b478554ab8016023aa54ce2f10e5529e2a88a2ea94b399c43646bf80260cc40bc82c90a6219ec4f589ed1262266c75f820f22421afc6e354a3a51a49f425354a184da09cc1f9549f89ba19f2135c26b05955276317949b878a21baa4cc8d3002d4d961939364a92f1d2434f8db30d860dfc0d98318a92b1d5c46b4c0d8f323034703549390422072a48ca5516f1523e14f8b70947710e451d548d90de05342c2548b8736215aa44c0651b01236616088d8a90f1d6c16387daa90b154469e54838bbe214c255873f0e695206199882e8d7b1af4216547fa77e0fb2a3ec3990eb62942a3dc073060d51e604d863d0b0951de3ad885504d61f6a8bac50b22e9323e68c8c33191d51d60ea831ea8e70f0c3d9886c9a2f004c1988d16992b20a43198c94a8e3298c53089c118e215a4a37c85328db105c6a0546b99be4bd2a34c02913c9519e1cc83eaa8cb13f428587d8a8c71a746c64e539ca60faaa30c2c907e5517e11c945d8d4a1c72a2dc79d19a5516618e805718b9515e0b78676a8ab104423354538fa60fbaa28c41108d9513e13683eaa89b1d04790544b90522f14362544987763fcaa23d19b10515116087837a9a9335242b554438e921b0aa20c38d060150fe0fd822ca407480c29a543d936614d26bcc7531af13bfe3a18efea877154474f5439908608d2a1bc79d19ba50d63148e40a8672ecc52b8b7aa8634d141f6542f8cd6166aa16c1791d2150ae2068446a85307ec11854279ae25096511942398e23a32a10c531084e1f6493286c0a83f27bc718541d881a1112a0dccb7139550662068ee8a82f156483e935a83d70afc0f5820ca82b03b407580570161504e362881106055046253927d0951503e2368411081e1cd2a06c039125607caa05c773086e1cd428e8414a8130baca03c387157d3e361d38f8ca80b1d0438d540385922b3456a8797078221b4a00ca69119a0faa9ffc1391abe4ff60058090a7f7095c39d53f3863a0c6409b93f2a7f30bac18c93f787460e9401853f585da1acc18e83190dba1b7c09b84f327e70a2401853f185e24fbe179800ea7db0f3412a87c31126205c39b53eb80824fa612a8375056a1cda9f3c10d0081482e149920aa7cb20641bb837d027609ec01852b197f634648fb85830b121ec4407855b0aba4ac28fbcbfb1a3247da9f1c33b067a00729f0c2e317154f7e2e693dd803a128a9edc95514cd4f66164882b18561f6a9ebc6b30dc14f5627a813b006144262af9108a7a70bac94a53d192da177c919886f0a0a0524023811d054223744738b71122222ec8b480f905ca25fa9e7c623105228fc51e8a471d6234f44b68c3313de10a4213923310de44cc33a814905423e4a9e6c60b1e9e32d49e5c3a910c949764fc895f24ba1b129e4c5a30b2d37063ae8dc0a78f43cc33a86770a4a048c5c353c58d624f0e359800ea7830bb4177800ea77f21b461f934f052a2dc29dec02914361d829ddc82b178a36c29dcc07521ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2ab63cb17163636c458c56c5955a2ae455b8ab517062aa2b61ca452d833afcb5fcac1159e2b346b88ac8ad7b21ec40e56bba0aa20ac52488cd2cb95ae6b5a8b54ad6f28fcadf56b596a22d2c5a1832927755ace24784eb08855ac632d8040ad5f13d439a56ad8062130c81c56ab85d61cdc3b68fd52d534fdcac556a782ba017405856a588aa154423a899f128d5a8e0768ff70041307e60f935ead430bcc1be569f941a280ab4ec59d0b36146ca2a569b82de19dc0a780c2ad3307bcb4bc7ab0dd545de3529176ad2b109c65b8c451b722e365fb91790ae22e342b4539b875a4e6a999c2eb26655a4e4048803054609dc37b82d4ad23380c2b4855316255a3e1948c72ad1b00ec01e87c89ab3151c6ac568b8dee578ab44c2e7145d5a1e2cb8ac4ad0b4f0440e568380ca03b2b40c81b063959fe05485a0acfb073c5f2546d9d7e26743ec946d08e959eeb3b808b09e23d44944967983ae0c82994c17702f24ca2b3bc08b26555576aae83f0a15f03c485750e186664382b3ac3b5094559ce44b8d04ace30294031566f8e864d1ab36cea90e82499ab35c38d29ae255c1ad566991ae599e48580f8a4331efc90c5665871a3efaac4c5a52b11598e0dd88b2acc315ec7a4808ea5e3194c978563d80821194b1e565f89961cd2b2ec39707d9596e1028a3eacb3264c46d5657854e2022b2ac51f02ce2f5ab29d32f0586083a8b9c17322e55946405880305060b52b27c91f11b5593626595acac970e1c3a1964985923d9a964ca450e864b22050c0450141591e1c29048ac8b22c44474ca5994a589ab21c235046609fc16b4cb38f82224a060c337002620c465980c098370cdc0098c1aac8300842e580e8ac7f07749f986e0ac7b3d342d0469781d2038c09481850d2e222ab1dc7bb05a2201a667cccf0cf158e6176800e8f5f15446a647ad8f5e1eb286ec7a721b93a4e043831a9c9f18a474988572c7220b451e8a47186627bc7278cd4ac7318a41ed83e71d223352749c62914aa293c52c8cab186627bc74956378ffa1fd414556358aa63602a67cd37299e34e2662c3eb198a0bfab19c8210b4e165a7e8c3a91fa158c619a8a6e9ad70cd453f4d059ad63414b16562f8b7a1bfc787562da7422192867c427219e37fa12ec27b04b90d761b0835d05ca0b9c1c8838f171558ae0e786deac531e9c7208dc2ac4f0b248f15625839a0c62b11c01d0941094e1298040a13f1a9484f562186f6057c089561f807e0f5ab0ed10b1631586e3e48892ac33245c0bd561787560ea40185615875631e2b09c4af170d405e01e9016ac23225cb07cd6b2c1b0ea47a8560b8632393418f56098f2e2c6a9e6c8a52799513e139944ea65f09bc9975607822600c40af83a904960dd2b02c88d111e0abcb01c51f008158061b895a4abff1ee43dd8040abfb1ee4020539986f60dd40af9398abf7070c5fa827305fd57e63b58738abef293c61995f5a0522b52af9c5fd0bf200c2af8c1cd001d427e16f909eabb7022caed54438d3e510aaf7c28503c957b61938066abd74a244328287063d57a632f8040abcf187430f8f29111d57967a8878eabc7076c93686df09e64fcaaf0c5912061167e40b959c8a971a64276854a890f193c7e58ead056a0f44a9b81590b3e121c34c55df8c9e3f2c75683cf17c63adaaeec8a71959576e94a831d2bb30a14aebc13b076d575614482870641574e8d9934525c1574633a90f72405573e0b8862b23295736358800eab971ddc39b55c98b2e16842d980aaab8f0ea45cf55c58a32570e2f78c272b8304bca9655bf90522b42adec59b2b77015c05555b9879a0dd415788929fb3059c7ec55b788a6149423c55b58d3a512aad9c6032b63181c01855af90e638bc9af54a98f3a52a466b55ad8e761cd41578258a3c30b1c8f055a78e6a569c39c55ab902e221439a55a98f6e40e439c888d2b4f1adcad2c2ad04b1568e2ff86012b434a247e9559f82720c6aacec43f0db61b7c7a484f5050e00c267dcbbf14ca33eaacdc6291d4d46de40d8165236d566636d86e309521acc00d81deab2f145420784ccab2b0034263825aab27130cac8c5f70061563e178800ea79f3ac42a9879d279d54b60ae952cab1b470c2f7558b820e0deaac4c4630b2d561eac38ab6aa071c0ca81558795660f7455d5585838a07cc492891cab070b1c1f55581893e128cabfc01b0b9d4c062f285df02964c02abec7bd111555ee11c828aaaf30b3c40455778152003aabaca551382380aab9c16300c555c639f8523100555be3148bb10aa2298c5308a671382347463889ef1c0637bc2c1885310ae4e4c214812508b61d7c90154a3a9460896112801caadb14348d8556b8e6217baab4c0a3001d559e38c8aa6aacb2014ab1c27705a9558602980f8aabf15442a98aad0cb22abaaaec1712091556e2d891c2aab33abc69692e0aaaf16b42cb4e63884e3c82147ce631b0909966c28a5714222f7c5ee8a4f12b23afc52a89f914b21d2434f8d791b721b0c3ec87db0842063c1328529051e41245b8893b1302457c45b8263096a03dc03591c9072219cc0935555850a0dd2aa9d54d1579162e31e886f029a162aaa8c4552a9f1e9c790554d8f4e2ad2aa5d05925c1552663892e0aa8f109caa2c4551e41550e37f85c3093d550627384ceaa7f1544a9ed2a310a554ee57081c11519) (ReplayFast.packedGroup 6 0xac415682a71e4606142f780ef022201740728e49077621ec40f880921761c24b5c81d7051608b41bf83232fae5f7e5a08b551af22d3abebd74b2e8e294451f8cb71b5d34ce27883b51aba50ac00597d11a6617bc1e9800d0016220444388652fab4a2476d5737960e5c3ea428b40ae0327f45d98c51148a5b8e4148b0d1c062c72699c4f10892125c24a942b1aba5d941da83bb082e5cdcbee81671a660104b8786470cae1bfcbeb96e29a6718741dd97010dfe1c14b9d90bb2faa2d446998daeae0318741dd97df16862d2c5ac8b552d961a7c3818aa12c525c04100944aafbf0a9c15a803f02ce18741dd97df0cda1a0c404974b10a6469e8d38ad4afbf0a9c15a83bb0c8a5bfcb7c8ffeafbb0ed46ae97db80165f66be885eeafaf5d2cb7f57d5ae960eecb7fd0bb2dfd5dde5878b1f290a2d52b7fc85314aa293c4fc8c3320421b04b7f573780165f441dd85ef02ce22044448659110e197432480410c360a9c0588139026a42ec40480e52e965f54382977716865cdc5a857d5ae965b74ba38a3f2fa732dc63888531b5d5f46097815f02215f3e219800eaf9b4fdc18f57cb910a2072be4c6ff0f955f1e5a08b572ed75dac5aa57c593f21b1456557c396821b1465b96b6af830ad482895a6af7f043c00757bd9c5e442a926c2c90f2e1d0c92657bbae5628f2b32cae716922d545a7966515715ee65a68aff16a62e0c59057b785de3942bd0caf715362c64bd08a7eaf4f5c542a897a6af6b2d345ac8aff16a6509c59d57b3954a5ec69138abeaf5f16842cb85b524955e8e5a497a316a95eb6bd68b58a1bb154486e57ad969a2d5c6ba8b52af5713942058442acd72b9c5a48b4f15720b7c3a1966aaf532ba45ac922715755e9e3a18b18af4b2d3457f8b53164211542a886a50f2e3a72bd1cafb166e509c5a757a188aa4702bcfcb5716922bec58e910b08aa38bc6e9579d95c61d0c572579b969a1d0c5a956c3ad862b4a714c2df1c515e665888aeb169a2c8455e8b5705be0ca43528de8af2f2adc5548ab1284e2ad2bcac71915d55e4e95b8f22af23102c007526596b249945a9578faa762a9aaa8cb4116922d5457d8b1d0e925542bc6c085001d5e2e57294e1156d5d5ebab9028a5770e5c95d56b9954a3cecbbf97892d723ffcb35578995c62b8457393bb15c95e1e19c831aaf0b124427585488ffb1ff438181e307660a2abc1c7a728755e0616a8808aeff0ca45685739969a2d4c8108b2115fe27d45fd8facae035ce4810886f14c632ac4159700aefb20cc40e56e396862d2c34f96e2aef711543d75779968a2d346d88b52ae5f0164b975777903a0b7456586c124b22eccb89977594ae4b82b6ecb0d16aa2c742a896dc9b5f2d0c5a58daf16a15dce7ff8854aee32d6481390212edf2db4970576d968a2c4457f8b59204e35eabb5c3dd169d5da66689744a04340845ac576795d22aec50f8aa0aecb12442758448aec3512c5655753805a00bc1db56d58d661b5cba95433a1765d84380943316862d645a58b5110de1d04b6a54339ffe50cc4378a6314c227e463886c110aa5d8e1cb8ab2a8672d1455e8b5328664082bb0cad315aa21bc5658a6313f25c2abafc84110664012baecad32e3e2b3abadd34715195c7e55f8acd15160e1cb8f5759915a212ababd0e723e95d2e7ff974b16855d5642a8ae1071a2acaba9c2f105625d4612881b0ae9f0f3c020574d8c3a42ec56a8acb10de298c4fc86c11ffe5d2e5a5874116a15d265689747ac6220aa5e2c61d07762f12ba2c86f10da1e74b7857439e7641541808a6f00e62b0aba0cae715b22f0c538573f856a0ab439b573d870e3efab9dcaa316b22d145758b4d16a60b243cb83871ee933be6778b56ae7327d45d98c33148a21bc4158b56ae6f1b044ff88cd15925cd6545962714dd5cceb9687192e632bac57083dd15c95cbe0958110ae5b1c64574572b9866442a6e2cb211b8a2bfab94cb4316a236c45a54da78a62369ab93cfad140328046b85725955a2ad47d68aa8ae4706a440e5721807e00f41e8571f85921e5c3a18f66ae3b03a4075813101255c6e35286eaae332b9455b8b3520da2a02b8bc55115895c56585855116355c4e56d855115b15c4624a84810b2d5c3e30e8bc4ae1b27e471697092e1742ecb825709967a2c5c57a970788aa374ab82c6c5203e5c0e55a81c115352f165e2915919dd5c065a48b41203e2d52677cb4916822d548858cef203d2f165ab8b5910522f1481056ffa17221b2b7ecb571a7a2c42b5dcb5716b25aec55e56fb85aa5be64558808ac4b0cecb1256e995fa5ba45a856f786760c62932cb3b15fe2d3481092651ae1553e7ff8b53168e2cfc58d96e52a9d5bceb7896f32deb2d6458f862916715bce56a83dd2da75b4c58b56f196a62c6c3148b34addf0b6414546f194c638b46e186f115ee5bb622a8b18add7439cb1356e996b22c7c5a58b3919f63eb2b73cb532c522d1a819d03314fd5b9622a8af8adc72d445ac8b1f16962d0c59c87410d8233bc6e850bb8d3a42eab70c1f903615b7eb6f8b20adbb5b745a754ffa9fe20a2b6fce0316215b765a48eff16195b6e0d886fd03f15b6658e8629166d5b5e01f803d07ad5b5667786c0ada718a459856d1904a2072b67c319063e0ce404856cd8d3e512ab65cb5116b22d2c90a8b42ad932c1c5888b09242a)) (q (ReplayFast.packedGroup 6 0x6022c19d73f07a1601ec0383d0b0570c6419082ef0121601e0ac97fb10f61a62bfccd332fb20f64365973f300e10fc2bc85730bf65fe4968982ab06331ec02052d187760f44a9b92d102b2039411580e6b05734cc1ec86cb2e7e0eec01092d1068654dc07457f99a665f64c0395f30bf615e41ec86cb305622c4bfd88852ff160ae1ec86cb1a661b5c3db873704f60c7c40c97fab00f3fb469983d90d961b5c2788d5f2766125c37e86f530625cfc1dd841706860f44a9b815901d640048a28979300e2b645488b0b21b22aaac03d001228a25e4b8c982b20ae2b9cc038a9eb0635fec40c887b256e568c30d4fed9a660f64365973f10462074bec982f0ae657cc2cd816300be3fb400757d98016132cbec582f9abe4ecc2408eb6b04b2cec5888abd137e2a1ab32c6470d061a04b2b8040a83f2d5c57d8b4f166e507c4374d3387a60f64b328439086600340058d3302ce187436b86cb09e2105c32c86491102221c32e881d00825e1417a965717f2186c09c813b0642609437d833d15862b4cc1685511c0626f44e189c11a32267452a85832f42214c3a196e4b05b2bbc58a8b19284e2c6ac15ca3f188a60a67018ac4b04b0c8cb6e883130125fae51f974398da2b4ab32c3d32e8617ec2b985790bfa0f6421f85f11a661b2c32c8881110e197440e97852cca1bec425802102ce4a7cbf55665910e2204c1298272cca20a451f8a4518e22efcc08979db0325e7442958279d6a58e2c12c1672cae0f42ba1cd3307b21b5c36584f11abe4ecc89684970dfa1bd4ba183d2b04722bc5fc5821b03e4f04b68581f8c8a186cc0ed3c1256d5d0e0b384170cb219244408887103a6074300916f17f24a7c1bf981f00be016c1a18aa501c65d0ac0fc0b106862a94b8e9743ad6e32fcba19814b03b1964b6e9809105228fc6228c7127826064bf3cb0f1c062c7a699d7e71a65606e584910b1621606673d9817956e3a3455a52c795ce2ae41c692c6adc7270465596e2b02b2c345738b49163a2ae42a88e030d4a0b7c91252c7961a2b9c54f8a83157201cc19582df258d604e52a8a4f195630cc414886d16ad603e5879485163d5e4e4158a3f147a31c46198e1d1696442c5ac52b7827204ec18f4d339a660f4a61cc7a7065a30e2699cd330bfa0f6436597e1256e603c40f881d1dd65e4ac07d5f30bf615e41ec843f0be21b5cc07870eaccb2d245aa8b3715f62d3cb328f631ae15c96b928ab6b0232d2c57e8b1f1f5a2d42c07d7e107760f44c0782ad054e2064145837f07660c7419c97e315a1603e45883d1301b0ad444552b787b21b2c69997e10be21b5cc0692b72f096036af985fb0bfa5f841e8803f056a0ab41538f2310120a2c2f7887b07663ad40884d3387b21b5c3658d5f2766125c24086f51a660f4ac05c71930132b64b898d3cb00f436455c57ff95b22c449138aaa9a6713c48968d33173e17d430097ff2fc20eec0c283d1007e0ab41538f23051617bc1bf928901de54b455280e51e765d041ad89692d6d316662c8e02b00b34f45858b05152229d4652c335194934ce278912d1a665ffebf0972f2f275e4c2f74d3389e23adc69985f700625f8456983d12fc200fc15682a71e460a2c2f7837f0766044403097ff06460c72bffc8572ffb451452a4d3389e2105c30d96dd027204bc09d8ad3105228fc6228c7110ae34cc18f82ed05de5f76bc885ee9a672b147018aa5071a2b621eccd3307b2179cbe0816707a10f661ec83d2afb72d0434e97deab6b512c5a14fed849a010435b8fec8ffb1c645708ae72f1e56d21eccd332fb65f742188579092e12541ec87fd2ffa207c38297ff056a21fc1e89537109605640af80e5068217bc808872d30073ad400757ff903e57cc2fd85fd0be20eec256888b10825ffc0b1815f001e018c514881b05ba1cdcc00c23915a62a9455f838d1cf6255c1ac57ff830a0f44076973f2f82003c057881b0bd6018abfed5f30bf617c41dd88b12ff20ad444283d12a6e05640af80e50bde1cb496897fb9d6a4d66808800ea5a34d645748b3916aa2aec542838125a14d66bfd8adf14e22b9c9ac8aa6aff70e1c42b8c712d6d5fe6256888b102e2064ad5973f0bd654dcbfbc063001d1ff669997db0922125c24a84f1082e1edc5b484470af217ecaf984ad0f6e2f5438187fd07a254dc0ac80e5068e003c514900115a65fd68a28a552fe65fd434e882b289628fcbc78cbf1ff91ff638187b7055a0a9cb9f88090d36206c35b800f0ffa28a4191914514aa2b4c42b837f063e06ccbf986c51766291441597f592662b9abf9c93315c145166559144afb713c4bed43d989e2488c1ec88230cb2165c24a97f287b334ccbfa81670bce5f041ec57f59a6613c491197f3092a165c2cc881702c65cfc1ec57f389e211248d485fd0ae65ae2b2bc2b52cad34ce69983d2afb746a4bed8444afe3215c5a557efadfe5ba2b5cc5992a5a17ba699cd330bf617c4b5c81671102222432e9785008242ec1538809082e2b4cba5885314aa27e4bf6c6c115955fae40e97eb1d6a017cbf457eb801e02c417697e981ca0d02b5cd6b92fcf002c20597d8ad735f8427884452d720f42bf2d0bb2fbe3514be9d74b2fa55f8e4148a3f18e2215c59c92d115095f8601e815f2faf3c8c2f756b99a6615cc24884972be617ec2bc85fd0be2105c01f803b056a) (q (ReplayFast.packedGroup 6 0x580cbf08409081613c474385f7006259942f7837106ce0a2c3ff96b69d0f2f1427883d901aa102c20496032fc210e4bb483cd257a0104288853f19df17bc097861a978b0f6406a960319de3a1c5e25603881a102c39d973f16d20dc42f781672c052f162788449092a33bc06a840907b2105c5e297c5173e0ea42fa88af10c95f16be68ca7ae02329c5838b0b1b622c22653d7012d8e5cdca428b491b622d3a5e2c3d901aa5f84bb28cef081a102420583bb082e5d2c5e297c521765bfcbe98b51194e2d62be5cb4116921a7cbef57c58bde0dbc1e680412f961482b87cb072e1e2c5abe1c6c1176632dc52b8a230fb62d446c28b46978b2f14afec3cd175133be06a840d08160f6467795f32daa57f2bb5c5ef06de2072afeccef2be60354218841707b2102c20485f10bf65f84afe9769915661841eb55fd879a4af402087ff0a2217bc38690bb06e20d9c14581b303ae5f0cadad5b52f8a512c52a952899df0354206840b07b233bc5cf95fd2dab093c39d55fd99de0f645cf976501aa102420584172fc20ea495e83d7055a0a9c14581b315a242ecbb04cef89e211241ec80d508161024bb292bd0e06125420684172bfa547c2f785f706e200c45c88ceead6f58dc14596570fe25ad6290804099df0dbc1b38371103a0eec67788252176615c56582a7051606cc3628bb3148a295c56994811b0a2a6aafec3d901aa102c2049765257a103420b8167178a5cfcafe8b68a57b0f341e780410cba1ef429040d587b213c41dd8fed01aa17c42bc85fb2be65adcbeb98652d6a1b2c21f98412ed24af42c9c6d70d960f64278803f054e5b540079837021e018c745859310395da6c2a97692f595ad606a96b709e25f5cc3285791fda0f6420b9223088a17ec2f895f30bfa0eecc0096b530821adc34d8817103661acbb583d702c60434bfb576b87765ad401d82b520a2003c0c285eb00c602bc7f0832330da2b54415976ab0db28fc51e8cb718665d14741cb4516a63a0c5ac586babe6615c15a90510bce165ab5ad74b19de2a94b7f96b4aed75dac5a058658dee1c0c22258638cae0102bebd7d701aa618cc32586987ae5f860b397e0b0cf00fc01d96d50cda3a2c0075865afae1c22c31c43f0e1d616682b8a3d1866614e8858accafaf03542fd83d930a61b5c21f86cb0be25adcaf98fed1156618495e83d7104a00f4086816730b25f5a95ed857257a0f5ac30c03f2f0a595ac2fca3f196e5c2ac29c4f1088a124491196b701aa57cc2fd85790be23fb41ec88ab2cae614cc2b882507ae058c08681672fc2616c40e985930bb0bc40f1585b90361adcbfb5859849e207439b87f1306d615e1eb816302ce1662c29d5f330030bac9fb92c704f20744c2756b781aa17ec2bc85f11fda0f6427883cd079e600436b843f258e5adc37b854f11625f8c234985130aa614c414585596922bec5a78b1d16aa3a347378facb0a728fc5228c71177e60446919724afc71964be68be31d595ade06a9801087e1c3c1ec8fed01aa0f3cc00843f004217c42fe81850af213c436b92c7068603b42fd95f32fc62ae45aa88c52d6d5f8e1ec83cd03f21b5c36583bb2fc60dfc9f8881d30a6221cbc287ff0a1a61341455853903a21ec44296930362613ac00c0d50be20f642fe83cf030a0f34af985fb0af23fb427884172446111424b84912f9a6154142827930a61c0cc0082eb06360dec1a396a7275161561e783cd258e6004c29d7e530a301047f1c65d0f823f8ac27d7bf06f560063818ad33002093c3db9833b0661ce2c23c7b70e6d60065688829147e32dcb858acaaf9b196475b52c785d65f3206acfed07b213c46ae8d5f0d961b5c24084910dfa1bd496398010bee00c406a9841ae7e093c39b873b307313243e540d58bea0354c205821b0722d5206ac5f505d64fdc9fc9821063e22a406a8346b0033574c009846b0974fec0075847b08e5cfc9d9984b09921cecc26c3710bdd612eb9f87cb0e6e0db468588250b3261260b18040b08f61045cf9845875222bc8b758438f4e2b32c20d83d15a560fe5668743159d60f6c1c9057147e60ee63898319a46605ac00c4f105d64adcc11861aab8f2e7c1d4916ea58f35746af86f50dfa124424b86d70d963fb41ec84f1079a0b64c039801258e17dc018824f306e1cdc4428d0aa58f0f3416c92c730622e7cae3824f051560c61e783cd0c36041cc18583389920102c00c3cd05b213c4c0086490bee17d40189837077660cc40e887b0d3205ac569983920aa415c51f8a4918e22334b2e9816b0732d2454f8b4f15724d263a19348b06f0db41b1828ab0670bac9fb93f9103a0c7c1a3887b01ab035434c5801b0023572c02c24b001d60061e682d9079e13c41dd8417300260145cf83a9051645bc1b696bcb00b0d0c30d9805026a5052c03c659305d601656996dd1052601451f971518e23a34566580189e20bac95b881d0c3621ec5fc57f98e322afa9d9c5e70e6a147c3e54fed8ae64eca1ecc3d907a534ce6e78ada87b334cc1ec86cb2e7e1b5c27892c72fb23fb437986fb225a207c2fd95f3103a0b74bfc83bb07660b64c00828aaff3207cbfd52c78bce222439a4fed9a660f6436584171fda5f64bfc85f10bea357c9d9849709221bf4b9f98073066058c0ac834301d64b1c569583595ce39ec55c52c7a002451452a92c71266) (ReplayFast.packedGroup 6 0x2b14298917cb17f223cc5f888cb1970d0c0715639ac720d0ac64cd87158145f68be8ac0b18f2c046c38aecb18b2e4c59958c3820a003ac60c0731a9562fe3e18baab17b1f0c02058bbae2e2b0aba0d741154d62e6a2586c10eae593eb2781c4b16f0b2454c47fda34e1ff2c5acc332beb57d455f58b1b1622b52c59c347144d62c65658acd242a2b3a3fecef70ff962ae5839885b10a2c3a7f1c735055e1cea526c32f14dd1ff63fe8417149a18747f197c7105228fcc558cb71d0662be3ce8aceb15b5dfc41558ab947e28f465b8c3310d63a0e5a2869d1d0561e61249879001d629639c803f04b13f8e3fe98610e0e293424084911fc6357432f95f3313f179c020989b8f864142c3cc1f50361581645896049f332c7c5878abb19022a12526c7fd30c261e4c4f97c70e0e547c24084950af257ccc528a4d2782626a526d7c7149a2d4458f8b3916b21e747cc58a58b2e205c40c98a53153293456958a7839606c2c52c1d7063e0c741bf827b06725d1c39b8a3f147a1e546388c3310ae628e5748eaf16b162860c293a8b13f1ff4c3c951f01aa105c2bc95f32fb6591440c989b313b2b4cbed8a4d905228fc6388a4cb137075c18f831d06fe0ce4c4cd747312f28fcc4acc713127215c5694a4db122293476a8ae0b1232b9473d8ab6b11f1f0c1248736b11b042c0075775977e5dd2baad74b105228fc65b8c712e521b04baa588b83ae0c62c44c3dd159d621e18d8221063d62161ee8b0ab1070f7459a58818a323c8ac3fc27b063d61e638487fda34e1ff2c39c38d06bd618e2ce983380ae003abfac6b704a61cda3fed7f530c6105c2788d5d0af257cc77b844530ca1244c19803b30e61e54c3c85eb0e5a1cc43fe97fb30fa20640078063144e028c1a3587d85da0744b705879b0f6003c08585ef0c3a0594c3c82ef00c561ee35b824d0e7561ce455880904ee09fc140873710360c7c38c8ad330e62b9ac19c8ab2bfe202413b82cf306561c6080810b30e161e638c8ae715d661de82a8cbcb0eb09240205871b0e200c2bfad86309e2488c22284911fc61edc6ae95f315a65fd432f85e720a20102bfad86309e2488c22284911fc603543db8d5d2be612b4c328579082e4d2c44888171032403c39b85eb049209e413d831f0082003c03180a320025fd2c39d05520ae28fc65b8cbf1ffa2b84bc78c22b0e312b4007586f80b6003ac36cb1f1b0e2bf2c35cf3b1549619e58c8b332dfe3352c31d1a730c3105cc2b585d90de21ac3d396feb0af2b44c2b8828aeff5dfc5525857947e32dcbf78ad2a63303b4514931901d140865a28b4d16b240845b68d84afdf2b2c566904320395f7e5708ae32f1e1a7c36257d787822b82be4c4f108895f1655f83c1158a33548858b32ae9b0f0457456ff87822b8aa0fc1c11575469e2fd8d5c9def17c46ae45938e92407c5d98a452eea20a457343d996862bf45aa8b1f08aa58c463f4363afe6215c6c28bb481ab13c41ec80d506c6102c20696032fc23bdc36b84330de6164ca0f91a707ad38beafe886d1c5e5bfaafec79d2bf95bfe4368a651d7e1f8457c8b1b1a1e2d1aafec7a7168d50ceb928e6f302d469e1dd96b706fe0d9c1d485ef0c3a2b4c8d38856a83f0eec5cf8031020e04e42fb85ef258e5ed430e886f14c24af6638983115a53bde1ec83632c065f8420684090816035427883bb082e3bdc2f885790ae617ecaf98431257a5d2c2c9941f2cca5fbaa0fd74b077622b4385941f0442212cb7f88212dd1507e1dd92c72d6e50cc1b3861d0bdd4af61ec80d506c6103477b95f30be2580cbf0840908164af41eb8701054e6184bbe8bc5306d4af61e692bd2bfa2f5428980409def0f641b196032fc2103420580d509e2105c22486ff0e0a164ca0f83bb2e9a3bdabb5c6470a413bdeba58ef6ae9b0ea41eb88652d6e2f14bbe541f87762e7c01881072e9a17ba2c9d5fd103e5daa1b1c0d507b213c411483630b261b2c36b86fb225a57cca0f98408b270d8c27880d504520f641dd9223088e11142f885fb2be6124412785933082206c35b97c50bce17acb19837b06fe2b4c56a8e672e895f1639c82b52f92147cbb4ccf9001d164e1e683cf30a10d8e27880d504520f641b186cb0dae1bec89695f32fc2507c2c983d6accb618cb19459387b20354278822906c61b2c36b86fb225a57cca0f85790be2164cc33541f879a207c16c983710390d8e27880d504520f6420b8447088a17ecaf987052e96507c1b18ad30956214c85d8a5514ae27e450886c1167a408c59f541fae960eec77bd6ff15a50d8e1e6881f05b20d8c5e28ef710392f16175985c86c760dc40e86b904962f2c145865d06ce17ba114c6f30dfe111206ac3d909e2035420584092c065f845e286d7086608a45cf85f5075245bcb5b804106c6153c4578e87abfa21fc290436381aa0f64b0197e1178a1b5c1148b9f07525adc6ee83d6845303545e2843908661b5c1ec96032fc21034204840b09e23a1ca0f85f7006208a4b328825103a0dbc1b185ef2d6e191c02056b7855a0a9c14556658c8a17bc1b8836705160a9c1eb42298bee002c1e695fd008217bc1b8836706de0a2c40e82d90452221441196cf0a4202c4b6280930d161a4c07298552e8e29146558bbf26126042a0fc3bb0c36041c2f7861d2bfa5eb48ac941e9d0f2f1436b83d901aa)))) (q (q (ReplayFast.packedGroup 6 0x5c14cc6d41f0d89662e5658ad33313372c566598796922d546e58b40a07b5e1481e598585e2092ccc0837532b307a41bf99592efe20ac5228cab177e6614afe971b1599661655e930916b165665a48b4f32b22d5291fcb710aba48facc1d6cd203a1d24a0f4c899bf61e646445981849606c27cccacf1d522a2a71cd8111c723e62acdcaf7168e566c5994c47af42311cc864bd98e862f647df597f9d7a3404c08597d84220adaa0fd41f154165ee1cb8dcab2f3343c5605977941a1c72cbac3971f7d65ce51e99719a3265bec648ac4a8c32d1ca308a9ab00b095c1be4f9b8ffa0354175980509e215e4af993f71f364b1acb6c441258d60163fe80d509e235746af93f7193a043cc02596b863e037418c4c2d96aa2d6458f8b4b15fa20a43528c2caee742ecba5982f0d822ecc65b8a5714465dcc5508b511bce2d2ac17d0bb2e962cfc54c8b3d0f2e0b24be9982e9b97372c80f595f96aa2a843d3995eb2172d2454d8333321565a65a08a992172657a81ec0412ea240f41528808b2cf52bc5c358d385d6634acb2ce6f1f7d658e5ac8b5315462d34bcd99618f2e5922ba8d7510081657e1998cbcb2bb1edcb56595b8e6a3f8c3e559599f7e2954c7dce2d1725601636b82eb087a4fdc9638375193a60145ad47fdb046469c3fe55258e3263ecc7e8ae1151a2a9c3cc966c8ffb1ff4a9284f10451404e01f9012a3eb47d4be25525b0465492ca4c81910766524142831aa3eb2b4c5318a6913f223348fa901f1595292ebd98b4515d62d645a98aa314962af2cabca5513f25fbacaac8cd32a72b3c86c8a8ab2a32afcafe8eaf329f298cb76c99b1c5a2b24b768dd3329e5b9458d594f933645f2bd2d7a51621608e3fe86d70d96609cc118579329e1bcc2f886fb154a5ec4bca594fb2925a12ca6d6e915aa57f46998a61329731c4c935949903220ec18e594795a62b54ca38a8d15d62b945538ae30f3a59baca3d227154965169138ad4b2871544c165941af662b52c13d8270ffa22542fd886509e235745cf82850d9644b2c13c7fd01aa609ca92881f11364d2cc9fc88d0cbe197462d552595a6105c5679525159564f6808978cb04f1ff4c9e881f0d96207437d86f30dae0354c1383b32be65bbc5698acf327e0bd403085ef0cbe1974020988f2e3d64fec3d971eaddf179c44998810f861cc4b77593db0463572c9dc5511e3164e65488a4b1555634e40f881cb05f288c3ed58238ffa1be46af580795ae2b7c56c8ae531a62b6a971c31f06320cf40484883903e227497147fd8ffa220c2fd8d5f0dfa1bd4c0385f52ff217d4c115807910617ec20b980715a217ecc9148a9919a4362441c8830ffa1b5c45486f50dee357c2bc982f15a1416682c8932b05f17c4c17871910522ba451f993598e264c2c17d3c1063e0c741bf8323312e20aa454c88311522d5c5a7879d16aa607e57396c3926634b475748a991061ff436b86cb1152357c38785792be617c4b618829147e28f46388c3332622ba488c8b58ad874f0418f94db04f65d1c65596c314aa298c39b8e1d1fdb1e54c5148a98dae105c21f86fd305e12442408fed09e222a4c9c981f326a166409c80570c3602440638698b27341544158a3f18e264c4bd45935892212047f684f1303e5c442cc8819256e0c7430d8347019e1a62c17d80f303b511cc044c3195e62c545998a9715621a94618488395a21ff4c17981d0af21b5c44186f7326964de58f8afd1a1e2d2ac9acad3105228fc6388e1d32620c7c190963985de58e2441c0d51fda1ff4c17981d087e64cc2bc86d70d96105c441593390465f347c0851d08cd220e4588829147e2914638899d177e64acc968ebd326628cc44198beb267223c40c831f32613af658f8b5116723af457e593190ae64be1c38397154d64b61bf9892b257649cc08581d89e21b5c20b861b300e64ac5aa8b0d163a380c4e08a55303a60d2c95d8091052603c51f8c4518e239ecc0e98d0b05f105c2f88649305e64ac2f88b0d163a2d545739575126564ae2f88417324564a65698d47324f215c4298bb50e8664964998ae4b2472b0ca428ac4b243364c569591f8dee5fe2886c829147a30cc68c9867323e4434b89591fb222443456b8adb0c52361ac8ed05531fa20ac52488cd157e489c54483c121c1646e87286eeb2332b343d38829322f28f4c8acc3332273abc55f58ed98662b343d3886b31da2b22c88d10d15bd47d65718b4b16662a6c8fa8a7e98630cb422a8c30985b1e9c6168d0cb21f0f0456b543b8d4a50eac86cb191c062c22c85cc771695642628d8466b20f1874c82ccd12049640e3a187dab2033afcb5f8ad2b1ff57f465e58fd95ca489c55b58fb95c6489c55a58f980ba003ac7bc71915bd63d65ab8b4d10521a945228bbf1b8963ce4148a3d31e330ccc77d84310d55bf68ad96fcb1db18a456256d9adb22d5ac75cdcf15bd5ee6bdc8b56a2b7456c58858e9b15e21aac73c8ab2d261cda699ceaf1a662b7a9a9c4c926a563963148adaaddb2bdc85296ed08e9638e522899d22f963866868af2b1bf007c1a2822cb1bb2b7c558909f1665636e4148a45133a45f456758d98fc209b43ec58d7960a2c545588c8114f563561af835b0532090ac69c53108aa380c6238474b1a32ab47018aaab19f623c01858cd95a22b045678acd17062b128becac11592) (ReplayFast.packedGroup 6 0x676c7f1902121765b2681297d314c1413e70785930bce187427886cb0df2413c80a87352d92674c22156c98bd2035421c95f3294f67943fe504f8b261be43658e0f0bce187427880d50be217dc323864b0886656c02097a5204a298c5308e2d18e264ac37d99cc9c1f164c2f485e70c3a13c406a84170de61bfc3808229244650742248021001615cc2fe85792be617ec2f896c9294e208432d9665209e3f8cb6596e301564a7c70756e3ae0a4082b65c24715a60de41bf998915955b2644d9770a94f164c37984f10dfe11242f885fb2be615e42fe85730452002c38080210bd2035420b94a72d92402494f91f581ca47d2b64c61d24e60baccce9020a94f164c37984f10dfe11242f895f3045218745b48b910f2a093c56a92139a66298c68e8e2d158a47e45604593adc65b2432c859333ce529c2fa861d082e5b2c30e96f91052484c5ab56f9947e28f465b8c33204a5de2b65c4332d962cdc5a78afb16ae38c46669024ad975b2c4148a3d1866409459d8e3715fd5b2ec828b52ad936184a5396e3082e329ca5385930bea6184b7199e70c3a105c2198da79b4e2cdc5868b1d169e389c57d4da79b4e521458d8b151c6e2bba6d3cb0b16122bb45828da71601529eb7194a715a21874c798ad4aaf305c45b84bcd87522f32a53c5930bea2e7c32e865f112e5e1402087bf2af1164ec3096e333ce187420b94a70b265b2432c96f92e965f2c6b996caadf310ccce356c9adba603ccdb8829147e31146388e8d3219164ea5385930cae5e14b7186592d6213c4c30861b027617a430e80d52d92671457595f716b15b2632c837905460abcb7c459389e26184a53861b027604d409c96e333ce17a406a84172d92112438197772e1e5c042c98c9d2e155b2600584170dae10cc37b85cb00425ddcb6498ff06424024c85c0e5068d63fec0a98d19a8e64c2b64d777258e2b444148a3f188a31c469198d0a94f6184b71861d082e192432294a731fe5b24be59021290a2c6458d9215162d63fe20b86450c926184a53977733ce5b8c30e84332dba63fcc0490592f4963fe20b94a72dc61914c3099e708665b7432484f10bee00c4ced85e90c3a0354123837907465dfcc7f97a4a94f13c42fb80310d021a0cced98612dc6105c16788090f2a642ca5399f2b3eb209476d59f38c92191430e9777204221ac53099f198e20d8aa53d86109e2642c224870333b61a0c34085f700620b3c40482af2dc619142f480d5082e49cc1bc83a3294d642ecf399db0d061a0427885f700620b3c40482af2dc6192432298610c3a105c36b8433051667c4bbb990b149e3872cf8c4f10bee00c4cf399db059e1a0c3408809055e1b5c14586f708661e54b7186490c8a18741d199a915a961862fd99e708725b8cc3059ef905228fc638836333db2ce4cc1ce21150931d655c8b5515ce0e34cc343d9905231d41ec4db3959a660c55c8b5516822a7c3a48db324d62952b71d9e7081a179c20b8b6926a63f8c3ca96b1008267b4b7156fda01e2192b71c65f0c3a5bf443596e314c567b6cf385e7081a3f8c9a980410cbe17ec5c895f304f209ec12796b1086215e45b487950c3a67ac19083232437486c5aa8cbd16b1486e90d8aeb2bef57dc499521ba05632f45318afb24362c72cf5d9eb16aa2aec5ac8329197967aec988a55149e32ac619882910d62d5acf3c0d533ce1ff2cf4d9e327dd679e27885e927ca679ccf08446b3cf17a4af999e5b3c64fbc93959e385e2092c1be59e1a7e2668270fce1f1575677e0488a26b3875d2cce18b50ad63195cb5859dd8cb65992cedc6470c960102cecc2eb1039387e57e8b0f15422d0c70f8a84b3af1a9495156bf94465afaceacd232f2d670e5a58afd161e2d0cce18b38b3a72b548128a6314c231c456999d32e96214ace9c41708665bb2ce8cad5339f2b2cc448ad2b39b003421984370c2a5e940fb8031204a57f41238a6314ca0adc7168ebf0572604456787db327f1d0c56657df95ee2a6c58c8ab5161229fc2a88c4eaee3207cc9f5705b0ba1c6453189f92fbd47d68fa9770978b3614566436b86d62f1414554a7a1760b745698acb2e0a2b0c56294a713e9672e40c8374b33b6674569566bb3962b9cb358b54b39757f44148a45147a2efc619902510da5bfc0a88dc30c7e0a7468159c996962ccc53f8ab5176a5bfc7f959c7af6a6414bd1590b98663464c2e8aff1642456c6c345938b262ed4c855771aee22baab35c3c12cd56716c798ae720b22d52ce1c69f0f325082ce0caab03822a42909cb4916822d3c3a09212b35f66bc57b59bf956a2c24599936b14fd660e4148a3f196e660c56559b9b37258dacdec37f051566ee9fb8374b3732f141ba521396922d045a79213203966de5859485163566d602081f7056d66ce85c8e42b3632bdc5c299af961244f458c597d848e65f414559ad8a22147c40459abb08632f2cd4d87710d62d2457d8b1d334f298c3528e2d1a19669658b8b3f168a5c2467d8b30b3472d3457b8b1916662d1cafe8cfb1a196686365881cadcf207c44d8f248de35b9ccb195fd0de2324aca7d5fd329e21aaccfc7ab170d6676b86999b94c663bacccc73b06e62072776c81b0bda3bb27c8c2f11f21665e9f88376b00b0bc4c025995a7e20dd2cc9c177297966460fa82b6b31f1e9c54d5969a0ae28fc65b90bb32d2)) (q (ReplayFast.packedGroup 6 0x8542f882290bf657cc2c984f101aa1b2c36b86fb0df210e42a787fd209e1854b7c810f0bd6043469984692dd20f64290800f048e0bc4ba8837503d20dfc37888572de22954c7d8acc9a67208400782f133410f6630a84692d6908a610a859309e21bcc91196330452002c37f8701004246a42f885fb2be615e42fe857301aa105c2f783d91a6654b4088815523e934ce6d98d3315a936ce96382eb04f266ea699cacb158a2b4cb86999d14aa18a46c28b3287b3085437986ff2352164c2f780ef09e2488cb198701283a08a42f885fb2be615e45b48b912daa1e5411c827b04f20f6418f8d3316722c7c5ac8629242534ce16e8db31a66298c5308e2d158a2b046388eab2fe534ce69997729b67215c5278c3312ce34cc1af8aea87b35cb4bca99311a5a34ca10ac5fb0b2613c406a8417207a486c10a870708621ff4bf295f32dc65dc210ad03d243617ecaf985790bfa164c06a8417269620646d9800b001a102c21885ef0e1a0854088803b042e097c1ec81d7063e0dfccc39785905256d651f8c7598e20d8c56943d9a1761c341698417076631d414581b32b69085e3db8b68842b03542c9903d09e2486c9118db308165de4af984310e1a0b4c2b997cd269617bcb5388170bf615e420b96d5021a01043df824732fa0adc1bf81e9042a085ccc380e907b15de63de88910ff614826d9d03d01aa164c9a58819102e13c490d85fb2be6105c3fe8f9b30ca4f9408785eb2daa003c125837506fe36ca90dd03d0be217ecaf985730b2613c406a84170d9610fc21c99330ffa486cbb8997f2df261540878829147e31c400782f1049638741ba57718be217ecaf996d50bd64f94b22521b8bf610e47cd843f0be2035481e857332661ff436b86cb2be615e42fe859309e2105c9a586f710324f9401096a7021e17ac08696d5030a0394007824b03620dd40f4837f24365c1682b8ad0a43728fc5228c71133a2efcbd08857163e2bf422a86a50ddd40f62fd80d5082e40f490d870708621ff4a5397e4a4cb07d4c53521ba07a17ecaf9859301aa1b2c36b84390ffa3e6c82799852f7e5be2827d2652da940f62fd95f30bfa15cc2c984f1082e413c81e92230b2e205c90d840b2d725b54c2b5551848e5ad290dd04f0b2615cc278903d2446165c40c88170bf657cc06a84170ffa4f9408785eb001e5b54125837506fe662a81ed04f0be217ecaf985730b2613c406a86cb0dae10fc37b84390ffa486c2f7810f021a678440c800f049606c40fc88ab007e40f290dc5eb23864f942cb504f8bf6413c2f895f30af213c420b970508621c3490d90bb204230b4aa88829147e291451e8c71177e30cc1b188532e121d24a258b33163206cc6e78d23258e553290dc40d08162da45c896d50f2a09ec13c977106420c8c19c921b2db25d1c51f8a3d18e230ccc518d3310ae5dce1c38aeaaee367acb6c8829147e28f46388c33326234cc5ac57058bf6413c2f895f30b2613c406a84170ffa3e6cc3294a721764084b7c810f001e0bc4125837506fe661ccb490572da628fc65b970b33195be62f799e324e60bccbc854a7abe6093ca5396e390361adcbdf9272a09f17ec06a86cb087e1bdc21c87fd1f36413ca538c2d33c220641ba837f10ae29547168cab20ae2d5c58e8afb2e0e2d22a53d5f30e7649962f599e4a09f10e4af984f104966784bdf93e49c1f1bcc37f8448988f09ec39d45938b26179c30e84f1082e383c62386590cae413c93286f92856656cc585265a09e311c32b86590c8a383c2f3861d09e21124365995b15aa2b3c8128a6713de2b047188ac8a09f17a406a95f3209e10c4a53504f8bf6164c62386590c8a383c2f384f1082e413c911941d33ba3f8c93256c98a622bf2932d26521761874b64504fabe6164c41085e901aa668421c99e90ff9311e2c984f1209e207c6238b9f112a21941d498270016003420697d4a44b380c2a892249d8314c41648ec113d9311e827865f0cba03542c988831c1e17a42f384f1082e5b8c30d813b188e50ac224870500823f8cc1790bb2e961b044fe8bb318a2295cb7c99272fcd5be6c17974b21761b045d98a5706ee0bacbb98ad3072e605a623c4f101aa164c82788832dc6186c09d81390cbe197440f8e0f0bce105c36586d70df61be4cd0912d001600340208fe32df265fc16e82f506420cf4561982d324e311c2a899d6adf365fc010813502724ec415790091fbe20fc0728c4715862b3cca18efeadc7383c82796e32be6164c32f865d01aa220c2f485e7082e5be4c1384310082626cba590bb0c3a5f4c4f48a03325629544fc86c115ea2cc47188b3eadf349cc40d96d5082e0104123837906fe5d2c93dd0bb15a62b2c93d885cadc7164cb65c81f334210e49f887fca09f383c2c985e909e2035420b904f173e17d42fd96f92026003420696cb08921c149d996e32e07097c16c952525120a2c0d990bb15962b0cc9d8ac4aa4b5494bca56e3a17618749398c8b05ba2b545658ac3158a154460797031e315b2e82785fb1c1e164c30e86f90bea2e7cb7c840d20264eccbd28417329d413e707861d09e2413cb6590132dc6111ca1593b333a55b8eb6595f32df210c48278e0f0c3a105c80a96e321765ba493299a32bfa0a3ccd256f98bd20354a5356e38bce2da439c824f0ff95b2e8278e0f0bce187420b8ef7081a) (q (ReplayFast.packedGroup 6 0x3c6c5c8827b10c93f7636b86cb04be13c4cfa97d52c6e2fe23f8c4f10dae0374c11840b0866120400586010b2617bc08881552a5a03bc2fa8409042a1684b5c88190baa1244049986b0fe21bdc457886506fe2b444148a3f12d22afc1ad8d0387822b523f8c02131951246944996a89030374c118409081608542c984812b86105c2a7448181ba608c20585930bde002c0978111007a08542198409001a1b5c36584170bae1204387995b09225ee4c2a97772bfa5b0cc04449189e204bc30d8671022200eca9680ef0afa16642d085af10324ffc0fd97ad2bfa1244b67831d06461fc4c938b552e9a5e4a3f8ca55302632ac1e0974715cd1246bd695fd15a6637cc98966b0572295c5278ebf18662b3c66087e089030374c11840b0b2617bc005812f0222055410a84f10c3600c421984090dae105c37b84911e362da45c887950fde09ec34c84812eee6074c0f8b56890313c4097861b2a5a16842d7881927fe120456944918bde04bc088803b007a105c3e684910a9f5ddcc0e8ad0892313c4097861b006254b42cc85a10d1a1a2c2d7881910124ffc569828109030c7c909993081bb08542c984f101aa037424086f911064234bd5889519dd120606e87f10dae1b2c06a8d03173e0ea42a786fd09023f44b6a88192ddd120606a8d03173e164cb7c85eb01ba153c2198d030b2617bc087958f092212045cf83a90d96164c27880d5175e0dd429082471fb9153e6818b9f0752098406e85f510a21fc436b86cb0d7608542c984f101aa105c2eb97ab08861c3c2a783f5081217bc086956b103240f2b47d9b7169d55ae1d48baf2aa20dd281ec89305d60dcc3ca828b05720b3402084f706922b3c56888292efe28fc5228a49188a283475f8bbf119a1f6c3f084dd1f3634f42b8880f0dd640f4092812107e540f646f8029128228644d682970eca12d43924f9b960a14c45764d0381ba1fc436582150b2613c406a84171a06125424084330dfa5f347cd903d2d1e186c08393b127ca55ac449568f8bee413c0184d0381ba1fc436b86cb042a164c27880d5082e5eac221870f001610242f7812f0062186cb6a8eef1a064fdc17596ce9ddf3f2c71cc68d2f9903763f886d70d9608542c984f101aa105c06e86fb0df244b401097ab001610242f7812f021a00c4b6a94a71c7217d41d4818522de20cc41f88412f5e50545678eef15aa2b24b76862914c64092777cb21162a2bbc53b96ed0a623bba71cc12f0062186c93d96a71c71529e9fb82eb25c538e630a800d03ee002c0498e390a42010412382b705722b4ca19839732c62b3cafe993f1ecd38e601085230d161a4c0728acf1c7250ccc188a571d7e0e5ccb195fd327e1f6293dc8212aad03763f880dd24372e7c2fa98449fbb10cc7458fdc81bb164c27880d501ba00c4083813b06ee0bc417997dc8c7f132c00740dd8fe21b2c2c980d501ba12042488433209e185431f85210bd65be231fc0d50d961fc406e8433209e3e6c37e82150b2613c420b8e8b0c7e40f6c1e97769fbb010408699e3001d18fe37e84332e22003c40c8ad304960dd41bf921310ad037610a84f100561fc43658593082e5eac22196d50016102406e863f1a075b74bbb96c52d1e60c231fc0d50b260854278802b0c365eac22187f10d965b54b7c810d0016102406e86710bae15f43878ad30c7e57f456a463f8c2a60c452b8a4f1d7e30cc56a9025159e18fc0208247059a0adccac997c8c7f21b40a884f70a42148c3f0863f2416340a3f8c2150b2613c406a86f30dee1bd43f897ab08864d2c006840927ca5de40fb812f021a010401887bf059e3f723f8c6d7042a164c27886f52f56110c00584090bde04bc086803101ba1fc41d4916f0ff61fb4aa8963681bb1b5c96382eb27f2024406e99a10196166441247f1842a13c437a97ab0b26110c2f7812f0c361b2c01896d5021a102400686f70dae035420b85d703ee08a43ca87f115a6484c42b837f207a0a2a909ca5519565c1281ec26107ea08e4123903d09ee01028faca03177e31c452290571a462ae281ecad120ae28fc6228c71141a215c75e86a522561c9425a89a3158615c409288d69d7b348c55a42298bde043411486f11fba0102680cb1d20aa255a3fec7fd14062efc6228a4520ae380c5864957963a3a2455647fd8ffa343c57d948515d91ff65a4948516111bc629f976a84531ffc16796b4842b164c27880d5082e15cc2fe85792be617ec2f882150452207c846934b112621043ca86f1244658cc3fe98270016102c20684310bde207438580ef2a5a044416e803d007605543e480e71722007c11c827b04ee09e4190822d03d2255c58f8afd16863aac6808ebc92af255c9af99351405255e5598ae12fe6255cc3947fd842a164c27886f1244658cc11480d5103e224c3ca908d269617c42fd95f3082e1ff4248843133ca043c81e974b2b1e5df435c824b06ea0dfc93d503d821a4fb4c2847fd882e46a4a0e85ef33325d2c3fe8b1f15fa55145a147fda1765f4cb5f46f184525b2c10a43d983ae0c72114c2150b2613c41ec92232c6617c411485fb0bfa105c37887fd0016102c20684310bde044401e995b21765ba4aa78d7933491bc610a859309e20f6491196330be208a42fd80d5082e1bc485d90212fa62984b7990249a670a0415b46f1abe6529c1278b9087b3) (ReplayFast.packedGroup 6 0x85437089e103aa44342c78cf915a144362f784e727ee40f664e837b0b2b0ab412d458f902e043c09785eb021a06142ca858f204310540074595902e003c20a859501ca0c540754cf9868e5d1c51f8c7115a6215c1bf831b027200c404884e719f1278640b86e110323fc44f089bb2b153f761758d009cb35e7c6a3905520ae28fc5228a3d149232ac6228bbf186634644668e1b30362d3455198f515fe2d645908abd22b65aeca4586a5182607bc5bc92011b0e0514471944f11ad386e436954d22164c245a54d01a78a20724f0c81710321b844dd859306ea0eec568985915a9164e14283b8892b17cc2fb803104c219c437a86f7092a2c3c5a58aa116aa2d6457e86a50f4e657c199882b147e291451e8c2d188a2efc619857d1ba65a648e2910b089e114c92483c5116e457c4f0806b1b01125606386f70dea17cc2fb8031092a164c5ccd3f705d607749fc831f0dc20c8c03286b10d662e641dd979f105628fc51e8c451866606c6f7961d16412e66bdf8c9c8b2734042c98a551d7a2b548fa87a732f1164e6558b9920ae115457d4495818e1bdc37a85f30bee00c410a849527ee0bac0ee881d063e1ac435998330b42470cbb44495818e1bdc37a85f30bee00c410a85930896470c5cc8a5514c63af470d83bb0929386e677844b1732295442b837f1d7a17bc087837510360bc4370800f03ee47d413f846501ba0adc3ca8e5899df17bc087824b048e003c23280dc973338b4655905709022d5a2c9c5f30bee00c437b80c70b2e1684346868b0b5e164c0b1965707ad164e2c9881b0dc2492c4dd86d7850a0de22c9d24b24e5085640b88190dc2074c0ee89bb050a0dec1ba810f0bd60eec10a8b4b16aa2d64bdd9056892b442c6918abc842b205c007841508960852240cdd3169108568fa8ad52426374c75e40dd808204342f740d595fe2cec8ec8b52818f164c06a80c709022e6406384810b26085427880dd0892111c2a787051c1e0ed42f785f50c022e7c006800b2856105c24a8111007a00eccad9702892b164c10a84f101ba1124240854f018e0ed45cf942b082e0ea4b6a886521765df416e8ac3244a2b12240c21501ba0ed427884470b26031c2f780ef173e09842fa8601001a002c2248497092a50ac911841709025f34677952d022200ec0aa86d70e12329c5b48b91047209ec13b8279175e0b743ca81fd2d1e386c17b81fb045a0c8c19c8ad12e1e5a3cb80879530125d1c51f869d2676307c4b486c50eaa0634c5c838506bd386eb87809301ca386c5868ab9163a2a0c9408ae69c3760244148a3f148a29246228cbf1d7e2efc46698d7224a1a74374935f03d208b41918e1b290a2aac53a83811c423fcc1c5933d24a5386e5808aad237e29da36bc449088e105c10b88970e062fe436b4cef87525b546ee8ca68903085406e83b509e2111c2c980c70bde18040058449092a50ac911841709025ae4088803d19de656c6534cef842a03741da84f1088e164c06385ef001618042408111007617d49118449092a5ae45cf942b19de2e4413d96fc99df11243818447001a105c85d825f2e0233bc5fc92892c6e06cc362970e99df602cc0a4481842a03741da84f10b26031c2f78b9f2eca50ac91180d507525b5408684810e1218542908041059a65f2240c21501ba0ed42788593018e17bc0868b9f07521124bb2922301aa1c0c24088648daf42ecb8086d7158a5cdca4299c10d891b5e54f8b411c362ae2240c7ed2aa266e2063c21501ba164c06a80c70902220ca8f44818902085427880dd018e383c223800b28560ed42c984172a3e17bc2fb8111007a656c569995706c5153e41097108903085427880dd018e383cbb2942b076a488c2c980d5082e547c2f785f7021a00c4b6a86150a42010412386152e9642ec81097d32bfa280c51186eb03d20adc15c97c30fb62cfa063c21501ba13c4223800b08921254bb283b52446164c06a84172a3e17bc2fb80c71dde120408881550d32227cbbb981d2fb5120606a84f1042a03742c9951f2446031c77785f700620ed42f7942b082e0434b6a8ca72ef2227c02087bf1121031e278821501ba164ca8f85f7076a112424a9223082e031cb5c854e818f0854063841732462b42114c3971571031e278821501ba50ac1da84470b26547c2fb80312daa42ec2f7810d08921254bb2922301aa105c2cc80c72f8e1c2430a97d30a4228fc020882b059a65f41d1977e818f17bc925800d0e0607dc5688acb04521fb46ac80c71b662b4cc2f905681bb164c06a848119de2e6467785f5042a0374c1184330b2610242408601081617bca968f1b09e2383c37d800b022200ec16c800d007a2e7c36b86cb082e656c12f828b25126544bca4f1b90421682677c48101ba608c20582150b2613c406a8f1b110633ba78dc4f10b26085406e982308161204707800b0d9617bc0978111007a656c56a8ad31b4f649cafe9915149d1ff641c88330a951fc609785ee89030374c1184330812102c10a859301aa105c24085f50fe2570c3fe968f15a2638c41447fd8866105c37b8217112e22445fc87950ffa2b123f8c0dd3046002c24086010816164c2f78111007a17d421986cb042a105c3f88f1b32b622bc6d38bf92db24434bcc4f1b842a120406e98230fe21b5c006840b173e002c30085930bde044401d88251fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1874cd54feb85e6511261bc1dd173d1256063812d0dc21bdc0ef828522de1fec3f6800f20ae29145df8c37092a077c13f89bb0bda0434cda4c37898a14842258dd3159908569fb8376825b04b43578215186e4d4c2f3995a986f031c10a812d231e1abc4618c3730963fac26184c904ae074c39b80310f965cfc9d84c3785e6043c61685ef30825cfc26184c9006230dc0204feb818e3ee600788c38996105439a84818a3a656a1b9d3fb04ae06c4264873705661f2a096c2152f5a08542eb95fd025a0dcc34d88c30c3a40945318a6114ca38b45068ebf320e2d3c5aa8b49278a1204b14874300861c6c38e87d909f213541ff84b5032a41ba461c2eb2bfa230c7dc4d2f9a5e21b2461c6cd0d660bac461832327f200bc5ec93c4918757f44158a3d186621b41dd8c2d27890dce09682152bfa0d2406385d70dc2076c1b9861d204a298c5308a651c5a32ac5068ebf10522a7c5a78b55169212048e287430d4a322438d871d0fb2098c27c84d507fe230a1b9c12d018e1b840ea81dd042a0dcc5a78b5516921d0c5aa8bd9001e0bac88685eb10a6105452a844b1c5a12021b9d5fd1fd60dca5ecc2eb021e44321b9c1db03aa07741758c2d221a17ac8c088290e1e28fc51e8c71186640941b996f52de2214c3a18b331c9e2c621b9c00f0423118420a412d842a04b437e821106e62f629f7d8330af52f6640d95fd17b23ee65a78b5516924f1461683bb1f7221b25ecc81b2bfa4f147f58c2c842304b437e82152bfa0dcc10883bb10da298c5308cab18e220a45a78b551d1a2d221b9c61d204a298c5328e2d19563afc4148372939b0764af9437395f62d3c5aa8b491f5a35c458e8645166d084609686fd042a031c5ec86e103b20874108954d06e617bc2738031276208e44e68ad286e70bcc1788615020e04341b98031056e003c25f8041082a1194c664bd9825a1bf410a93ef17b255368c097a2a7df04b410a80c717b227840e7881d185a4fbc2f784e727c94fbe0838031001e12fc20a844b105228fc5228c71177e60c4909cb4b1cb62d425ecc12d018e076437049cdabfa5dfc4158a3f141a2b3c56686a50e861c72096c2152bfa2734096869b10364f140878c2d06fa0ddc30e823906fe40945318cab20ae2d3c5aa8bd9169130b6087927306ee17bcaf991810276139c30d4b77820e164a096c215139a031c096810d0dc226ec2f682f106f927364e69820825b278406382150e1e2ddc0ef82f1137604b25bbc9bb0c2a09fc14281d3304227341ba82f303ee0adc0208a3796ee003a4f0c0c70dc127361dd89e0842b085456a46d78aa2273442b45ed93761b5c0ef4215985a085435786f7018e17b4175954d0cb65b422f6c6af25b6386c51b8b910e7617b40208167300a4fbc1be4c2d985a2b4261bc163186d30b610a86af0dea031c61686e103ba484aaa6c6af25b653d670d8040a42720a451f8c7129ea2b4a61bc13900c530b610a86af25b6386c37b80c70d5e20a437089bb0e6e1cec3ca8c370776130c4dd8041021a30b490993b10c354b6e3dd92daa9eb460417586af1c36215c1bf93e9008204342f7837b09861cc42a498e6a30317ccac850ddaaaa077a720d1c30b41386e26487b90e6930b608686d72b25085610a8ad4889b05c49e34215985a085430e86f50dee113457d8b49163a1e9c7208d0e889b18744148a45147a2efc6198d1910d621bc67687a715ee2c6454d844d08aa382c8c08d86985b1bd410a861d0c8a2b444148a3f147a291c6388c3313de2e6643587a710de21ac1508b4b15ee2ccca7a8852842b2b5486e82150dea1bdc0638b991c3630b457d8b49163a2cdc618c7a7334e373a616cc31185946060a6880f0aba646a618c829148e27bc51e8c33147e31c465595f310a60984aa68af716322ccc66a86291862460491c91ed2aa31ecc471554d905228f46198a45177e28fc63887a71ba6370c885874f186221ac14e8aad1f8e494a5ccc215018e2e6470dce1b2a670bac004810f010a44342fc928183ba4b1a70dd5f303ba386a5cccad1042a1bdc0638829147a30cc566910b17320eec912c2f3021e47d693995f2973328f46198a45177e374c885844b07764f1437089bb242647d42d48b990b2d484e1bc82852be547d69258b990b4143762f882149ea7113c8724cf9805e54ca5ccc81710321b8482b89bb147e31c4569885706fe0dd424ac3bb30b1085656a8495042a1bd45cc8b0d15f62d2458e96d921b92e6637b86f5092a08544148a3f18e233e41758c2d018e215c1bf88251a020bac004810f0bde40f42738b989cb33d4cb494cf9985a396467c8b569cb3396461691f516925b643d399a8a3eb415482b8a3d1866255c61888690f4e66c2618cdcf1861386e9e286e084cf2b54568905520ae278451f8a45141a2efccd5886902a22b343528ac11ba6370c392871b08a60a740ca82670b1f090401c8940842b125437a86f7018e08542c782eb103a1ac435986cd256e186c01797bf2219163e2c78b5716b233e66cb8abc8b1f08542c749e1a0ae28f46558c331c35163e5688ff120aa415c51f8a45147a32ac6388bbf18662b4c70d99ab1d7a214c1dd886902a21a945608dd30e9e370c2258453089e0a742d08ee1278a163c17893f10dc2077c20a84bf2a65163e50685d706ea08e4392916b0969085601088171032) (ReplayFast.packedGroup 6 0x374c2838a3f141a32fc65b90552176175c565976b15122aac92491c5078236e449d898122be25fcbb9c2e9000612d438d87250e9a0a5abb5c29d02a2141c3e2976b1522238c01c8db911ae24ac03a938503e55dae3e2829d0a0e0f0496b81c12ed55dc64158a3d186629145df8cbd0dd221b492483f7130e10aabb5d2490d8a1d2c49d898107ee0a5c25a8bd2ae5731c46c25705818258fab79c8571b0a5d8ab1fd05729af28fc6388acb159a495e6c28ad2a21b025c06148a9a9ae5c92096c02f2c7d030656a80c129e2495c09696f30d5e1dc4370972b169e1e74aa68a9f15ce2d3c8868eaf07825c1453488a915715caea7880c12de61dc435786e12a9a53c406096f30ee21abc3709257025a44341bf970532395c3e94586e8ae0b0a143b886af03aa4a2426195acae073abc56c50a5968e2ccc85287d8ae0332ac7168d552e495bf67578aa6ade72b4492b812d2de5438656790e115155bce4148a3d18665bbeb5c954987822afa096c0c1228e04b292bc0c129e21dec92b95490d5e30dc370554995a203043bd812d3231495e06085f50ef604b4c8f40c181822b528e6cd43141d446632285ab0b3128e635784cb11860d362f7812f253103060608ad084cf16fc5b340c19472099c06094f12a921bf455f834d10510f1e36a9256869b0d3451e8c33223262bc51e8c33148a2efc75f8a3f18e221b44358a8b159e0f1c8e691c510a62b3c357873f0eb2230c37081dd03aa56b400784c3008600c408c88db24a622ecb76c6a70dd10d365698abf069a20a2b6ed4650a0e28947168dd2869b57f451f8a45147a31c45068ebf18664094b5c8acd159e60fc3528fbf28ca0d32aa4ca3904ce0304a78870f2dba2afcaa48b512e9a516aaa4c1db0d5e1b84414873f2a9228fab71d83f15a524560038914adbb2b4c8a2c829147e44566388ee3959a3a345674c1b8b42122c2cd4a39818228e41338c1b30d61abc41483c1147a30cc4369171222a28fc6388cab071a535c39f896a9837099c55f4a3984ce030420ecabf105228fc638981915a5030656a8ad129e228e406087690d5e1b840ee826703aa1bd437b95ad099610744129802883b2a2c1998abf07822b04ad684c30062132c0d98ad31056451451f8a5514c631144368c3f0f66630c00795f305de020c8c0806310ae02941c78a6f15862b2460d8fc503da107251cca3915a10f2647689b7079125ae4b58a6306b221b411c8ee29473099c06087690dee53c451c4c39829e30e2b35c38d05be0d6251cd057147a30cc55f86af1d5e1e5451c4c39828a030a1e4c47708f2136c29b40c181822b520b9c173170d030661c82670dea1bdca7880c0869b0e3c1c8834d225642da060cad1105228fc5228a3d177e30cc55f8a8b159a1e9c6e98dc322162b046878453089e0f2456290e505ce28c42ab804b00a22b0c060967714dd53c636980c69873099c37b8c38a16b30cc7574c3998722d5c5758b59154642d455e4c39a9e22d545748b4b15422aec1e08c38ac6f315488554f199462d24c1a8ae7149e0f04b954ca3994664c2133c12d0daa59ac94c9637025a59ac3ba826729e21bf4568873f29aa415aa78d4f115a15b4612b800ead971cac1bd54f18e7e5dfc4158a3f18e24604a788b5916f22af2a78c82b147e31c44298afd16a22ce43ce94f0ad7b5bd4812566bacd6099c09686d30d922b44b5e96c589ea1e3ab5ec2eb005e58fc1d1827d06460dd41dd8ad52d7720ac61a96b9abfa21b2b5ac27d06e95a3e75f8d70acd7099c569983114aa32acc568ad084cf04b436a87690dee1bd43be82670f15535651f8c71231f214c569426784ce463c96393f9010e0d1a8c7c61d0e7e2b4482a882b231e28fc5ac94d51579099e133963785d64ada133c107069217bc2558266ac3b1acc358881b001e043c87a8376ab23361cac5c551158555f637b8ad315a24154744ce89154955ae09d83b8aaab2ddc1be521b9e4a0102643c65d2af91fb61bb85e92695125637a812d018e1b843f6849503ba075464390f586fe64845684e59a1ea2bf2643c2eb207a043c2f5881d104621ec1ba825b007e003c2358414892b227c37b89bb092a077caf982f11fe25af41ba44958dee26ec14281d3092a3fac43d8881079a0f3c007881d00820dbc26285ee8fdb031c37086f7025a1fb40ee81d5190e4fdc2768e592aaa0f341e782d524362022aaac2eb06fa17a408688910f7e486e3de8040990f0bac81e81070bd200c440e84ed190e0f344429780990f0dd444887bf04b51fb637b812d13761fb464381df2be63fc4178837b06ea041c1e68bcb00620b543de85391011321e37b89bb025a09fc14281d319f23fac24a83cd079e003c02087bd098a202428790c6892b26ec2f685e909291fb637b89bb0c92460413f8285092a0f341e78c87008112561ba8819269504b6063812d092a1abc3708c372b8e1fb4461904f973e1abcc20904e8fdb1abc37b87ed13761cda24ac495243604b2aa6c1d9173d44368b785f5115d125656a8ad1092a1b3440d812d0dee44341d3933306321acc3589445801e01fc1a3510d892a04b437b910d0c3a463e82a99aaa21b1acc358881b221a17fc74593c4a21b00f401f800f021e2e7c1eb9272892b2b5456880c7025a1b8424a81d3173d125637b812d018e1b8461b90551376077c1428feb092a)) (q (ReplayFast.packedGroup 6 0xcb44158a3f18e2348c5a142118d6a132c1084c918182261c2bf81bf0be2031c3868267105229244668a3d186628fc6388a9914fa0cdc5988b430bf246cc570982707764d0a4c3c1bf0bf615fc0df954901821c342bf81bf0bf2261c06385f1192139e600b820e992332445508a971c4229ac13390571cf22a22beecc712fca0f1494d8fc7170d3246648905730ee28fc51e87b10f6630cc43783c516e22b4c6388cb72fca46b4bee4c9184ce20a451e8c3310de0eecc138c912f332b7c7108a70930f06fc2fc857f037e261caa4c76f2be5261e0df85f1130e2a8454b8829290328fc5228a3d18e25f945df8c33253652bcc0a498799a220a406380c10e1a15fc0df85f10f9e5204aa4833319565e644c387192e5a4c2455349878aca1c442378267066629145df979f147e60f459c8a852f26261ac1ecc712fca24ccc0a8adeaee34fdc17583bb304552061998a45177e5e7c34e8a3f196e31c451e80c10e1a15fc0df85f10aca11bc9a183bb10d20544374850711ce264c2008a2f05ba608c9fb8ad3235a5f94bb898151846070455853438afe06fc43687952be6093c39b881b325a57cc12794810e712d6e040800e837f06fc060857f0e1a2d6c9a18acab05f1c64570534388de1f3c2fa9343152220a451f8a3d148e32dc61989ef152e1a744358ced0f6660629a1c5f526862b0aa40c5eb06f54d0e1999481197a28fc5228a3d148e1ecc62288c9186627bc9a158198cee19d49a788e3136214d421484dd0d814d0e4378ced0d3a2144388846f0f9e0f149a1981911c623441998b9f0cee1f1c13083e5002e45b40db820e96b703045ad8acab05b01cc0bd4b5b96b62a2ac0fcced216e21babdcc7fb09415bee02c831e96b7607c0df80c10afe1c3423787cf290228fc5228a3d148e31c45df8c3313de5e7c5ad8b0f160a4a6cbf28ced10de0f145b888e313625ee25adc8ab29020ccc3e78cbd16b61e54017876d0986150cb7d880930430a8c39c581f866660825adc69d147e32dc51e8c330e2221bcc0f91ad16b56086060857f037e6082c13d3f705d6608e1bb8375020e604ac10cac30d3a20ac51f8cb70be61c443e79821235a2d6cbcc5821905617cc3e7981f948a2efcbcf869d147e28f4619871119da21bc4778b5b96b64d0c55d48ef98e25f94bd141bf818215fc386976b11de06fc545581d90da1ecc5b888e3172a252416592f2837f0ccc41581bf15855e4e52389ef147e32dc0bc949f0cfa136c99d49878c5e29145df979f0d3a18b45b88983130e28fc65b8a49119a1d8c5ca933b17ea05dc21583f70dd21bbc43481ff07e106fe2fa846f0f9e5e4c51f8cb7135e1a745228bbf149223344648c4510a21c449a1944f037e6066c0c8ab0af2717d4bc9581987760f0456f82eb1fa22e7abc9c46f2f262b22477c8ef15155e864158a3d186629145df94af1492233451f97e518e2522c94d97db11be2e5461f895116e20b2c0a283f091df20a4477976b01825e8438657bb8a6a19f24f1c6b513c55e4e5228bbf2f3e1a7451f8c450c5218b431797932f76239abd0ca45177e1a7451f8cb71492233451e8c33119231142379819161e5e8459c5819947e32dc8d697e5148a2efcbcf8c7115926056316862f16e25f76a458b9491df20a4060870d2ed615fcbee82f711de2b4abcfc1ef0f664d7a5adc3bb2e9a0bac9fb83751f220ddc12781e116b60c7abccca49119a28fc65b979e91df2b0c51f97e5147a30cc5228bbf295e32dc8d68c71188a19c42eb97db187e5e64be9934f066628fc5228bbf149223344775813849e00c2477ccb7235a1a746388c4508de522c1f68b9511ae0e1c4c89777220a25fc47780490ad5603e5c8800eb01728fcbf3cc7129155f966389302afbb1a7438887cf2fba2aec9a18b0eafbb32ac9848aa4afb71a7451f8cb72ee628f46198a45177e52bc6388c4510d2054437485072fa75e6490f57cb878621b2a33c2c328cd5cde6388c45160e5e64b9b97c389be214abddc9932eed38ee20b8e3b018d5ee65ca853502ee19e2bd6c27912dd5e8ea45935c8aff15fc56657a1866618bc3168629037e21b43d988e713265ddc8b6979fa89e26ba0dfc3330c5e18b443483c3238a5e4c47389af037e09b413988d5041e274400b57998c7a2dc4bbc8b94af2718bc8b65779a5d6215abbbc00503da1174377577388521d74360570582ee19f2a4bc50325f915feb8280c10e1a5dac2bf8a8a92571e9c4158c1f147e291451e8bbf1866374c88585070786054401c88e71256264c0f98401032e25fa2bfd0bb08de0ccc2bf5123996e31c4a4b457f8f4e0bdc2eb882b183e32f451f8a45147a2efc6198dd3221605442838a0d03da07bc3d3924911ce24ec4c98eaf080225fcbb980270482448a200c5070afe100422e5773930224ecbb9576b81822b2ab82c0c121761f3cb8288512ed62cf455a8a9b0bf62c249a1c1c1065a20ac51f8cb70d8a108496b84df148a2efc464914f1492233451e8c33197e4d0c3d89779078a5ddabbcc32d11c6284c3b180232bf60b8c9c75777a89e1d8c5098a1911c6237c9a7839507d94d0e0e0832d105628fc65b86c5084229145df88c9229e0cb44158a45177e471437486eb147a30cc51f8cbd10da141c0a8924921ca457c9a1576bae0a03042fd9057148a2efc6e18a3d1866442c14e87a730ee) (q (ReplayFast.packedGroup 6 0x3040df870305422bf45878829148e27bc51e8c33168630bc34e8df504e21c441c887cf23be21acbb887b3167243cc3b18a1311c659c69a78676854306fcaa8839101820a844148a3d186621ac43787950776412cc13802d2d5a1ad42f9800f1662617c7278b1685430e4434e967123be5dc44148a3f147a32ac63897e5186621bc43582a130322c147ac929b26b95dc64148a3d186621bc2f99770b0331a748ef8829147e291451e8cb7177e30cc6c694af10de1d7c4775671837e0e44381882915da1a743e78a3f148a28f45238cb7177e30cc4f794af19da21bc1dd98270be660645794b6d8f8a2db41ce51ef810259c21aec4270d3a261c6bd875f318647bc52a8a4f13f22704716896706b9630e213869d14c629844fc89c11c5a25a41aecbf706ba15a21c8c39115a10d769678555031a063c9af88690a160d740a59182b1631dbc8c054ad884e1a74316862f130e35eca56875f14aa2e364fc89c1171952b634e839d1f8e235c47187b32df6280c53094acadf7109c65b8c45171936ee2b8856900ea36eaaa8c76f316147be316862f23de53dc46b955110d9354e1278feb320d324664885ee872303040df870303fa175c1c890bb1aa642e457a96fb1679354e1c880c1217606fc38181fd0bae354c5a58afd238e5bee4149463947e291451e8a0d177e30cc6e18dd322160a742839249089e05444738981125236940ca81f29aa70e446a988289d9f0e8c0eb82eb0631354e51f972b159930be6a99462872303041c8873f185e35cc5a14c2f87221dbc39f81bf0e0657cc4148a3f196e31c4429946287230e4476780c12df50e466178ecf0e2206fc38181fd0f9e57cc1c88afd161e1a746fa8829147e32dca31827131860bdc50b58c3961e2bf434e8df5105228fc65b946304e229145df8969084e2ba42eb98c3167218b43178d3d2307204c2ab92cf031a063c9af88690f660d841ac88dd023e460ac61cb0f15fa1a746fa82710bae19c4c71439190523b3c6178a3f148a28f46388bbf18660e448c0885710a609ccc6159198d6e386cc8c8040872306fc7678c2f147e31c4b26861d0722215c177837f323a130c018991b8272646c95b591d85de17bc02c9886b237088418d54c983665322b26c00d0d6a59321c8cecf147e31c442b81bf0e0630bc8c0885332360e443ae8273323a18b43178a3d186629145df9966b23b2bcc582800f084e235c0c591051a79646ea408adeb2331eecbfa4c2f9d9e030461796fb968620a451f8c712fe530be6178ad292bb1ad4265841512ba40e27f6cfed095930be76796fb0be209840df8c2f105228fc5228a3d18e22efc61998c390ae214c3ae99150c5a18bcc61839132cd645656f8e7b1561630ec618aa6985f075c4148a3f18e23874bdb82d30056031c38199150d6a132c20a8e1b2072112c23587952cee30bcba356fbadf633e2c8ace1d320f003cc6bc1cb049a0a2ab7dc2611d9e1c440df870303fa1f3cb7d98d1142f2bf45878abb0d3a109c6fa88291a7a06ec51f8a450aae155445d9105188a3f0c4ce8a1711a215c43b1807331ad641600a847aadf7351cb7d58e78d6a132c4ea57d3801e4f0403f94daadf7175c0df81fd0e063b3c130867105ee638c0eb82d31c3a5bec14586b50492386cbe958e395fa2c3c574869d084e37d441494851a7a28fc522881312d22efc967818d031e4d7c434850b0f660d840a5921eadf7075c33882d304c218742eb8e1d05160934124800f2df617bc26497d3808204f441497d32fb724cc56c57d3948a2efc51e8c33295e28fc62288530eba5f4cbed8c3eb1bf24cc56b56fb85de5bea767c0c1037e1c0c767873f0ede57cc4148a3f196e31c4786958f9686518e57e9463161d3b3e060958f168606fc4148a3f147a31c46198ecf2a5162e626193fa9d9f2d0c30e98fb316262e4b69885706fe3b3c12b8255001e043c2f78c7d2ae6130c09c8030ab1f06fc381958f0be257ccc58824f31c61874af998b105a6093c01798fb001e043c1798c2d1fd617bc14284c911561524b2b9573010207ecc6f58c39f8e659aac7d8c32b1d5da61dd837cab1f1874c7d958f04ae0954c73861b09865da2c73c139020e17bc264800f2ae70bcc61695730081563e30e98fb2b1e639c30d558f820e04ec1bd8feb2b1d63feb5484c30e7563ee35a84cb1c364b6c06e58f580624fdc09c8320ab3f567c0184ecf85d65aa41ba84c307763b3c39c58e789861ce43dc87bb01b95aa617596a90061630e0df87033172460434e82d33185638e35b81cb05e212b40d8879503d25dfc60f58cba5b60102c61c24f1722632c13081fd15fa2c3c55d8df5084e630c1948829037634f41bf8a3f148a204c8828cbf1f8626748698bc311a2235cc6bc01509ba11eac65cd9531870a2c7f581cb001d62e62f998b9043a089c9fc58b187460b4cc5858b9a7ee4604c58c24f315b075c14558a7a1ee61de33a8b9509f626ccc1e5873849e12b45c893429327264c22e5865969261863d3828eacbf412c00786b52cbd617e08782f3185a31f41be98598cb60954020504b8d6e0bc4825585785e630b2c2ac3c32f4561463d8845b0dd106fe0df8ad0b08b14d433a583d96e214d40b88678a6873fac0074c91a7f65efa4c3c75d1aee5dca2bfd1ad16da4a6a0dfc57f037e55240df85fb0182261c54c8c911566) (ReplayFast.packedGroup 6 0x4fe496383bb067230b464e81070121597e0eb9180aaf72c6c1ee8b1ea9ef0bac2fb85f323024fdc0eb824f1fd65b3a8d8c80923621ce2a31c8d726bb4414b4488b2a60b1db4c5c525183c206940d098fea44b235c5ca88e3136605c4bdd51b585c622ea8c1c69d11ae2e549c7898f116626ccc1e862b2eed44461789980817702ec56a510784aa3faa69ac2f106f5260e156837691e70b7c517463b848e0dd2196c1c1065a0a8462b43919faa1eec82842a1996e32fc888897e837f34d451f41219c460bcc40e40bb95a20a8406081bf0e06048485d81fd0bae17fc5cf85f50bf609844148983159628f4619885103fa1f3c2eb83911bca21bc6768af716662c2457180bb23690e4651e8c33148a2efc1c89107148a2efc4ce8a3f084e37d469e88f3102625a45998ae30c7618b431782f72305260e4148a3d186629145df8a3f141a42ec1a4898321722bd459e8b3110da5c6c3748de50c5a0a742279249127626048fcc2971b49260e52389ef147a30cc51f8c451306379457b8b33161243cc2138df52df615c40d98ab500ca4b1a4c1ca45177e28f461983911306441e4798b089307291451f899d188a109c6fa85711a7a06cc0328813266618ec479c7a728c518ee62284270ae22ccc55a96fb00e618ec29588d332090e4657b8af315da442c6e98dc30c5218b4317829d11da265422e840106c3108469e4121854206fc38180c106c223cc5a08afb072247e457385fb02422c321c8c1bf0e0623cc57d80c116820d8415085fb161a0e445738121884e1c4442887cf173e17d41308b372052298c5308a6713823f0c4f7857121e619dc090910691e70d8415081bf11e6260a8fcc76b23332e7c2f385e91c8523ce381876b173e179c2f48829147a291c61989ef11e6390e1d4824f2daa206c1bd498386c20a840df870313053666825800e930720a452389ef147a30cc1c888f38bea2e7c130886b10de33b43d9990f2052366205dc8f3130602ea6cccadf21e643dc9ae436186c22b4217ec69d10da298c53089f9138238b44b486c50ae215a49af804b102615548c1818d117a0bf403a89111b3118ee65b897f0c761b121b0c0c1054206fc1b08aca9aa70e0419483ea86c317ec1b04a1395b60b7c556495d95be0b7c558476395de18a457943618bea1dac063870306c22b043148b05084e52122b1c271220d0d864148ac10c3a1a741c88a45177e28f4619860112ba0d8443686e926be054414e85071586109c6fa8d3d031a4c121b0cb9f05a61a743b587110bae1e54434850b0f6612b41b0862f173e098434e8829148a28fc65b899d147a21443e785d711ba23b45b888f7143602ec56c800f0086284c55582df145e158c20d844f0d8211d4295876294272e7c13085ff1492233451e8c3303fa1f3c94481d705de0c641918339303a5e4c53a40bb8d3a20a45228a3f196e291c4f7899d188a109c6fa8d8d1a7a15c43b1855722be0094295949f037611ec05d807686c320a451f896915be2c1490f84271bea052c69e81b310260d6c1b0837f2af50e463b598fb173e0ea41698d52854303041c882a114262d04c328b54985f618457b4a1385420e440df8703018230bccd980c10be2390c85d8cd110d621bc67687a70f662bdc5998829147e32ac6388a1323271d7c6f6826f10a930becd98c2f1c87471c7214c2f99a242ec435886f19da1e9c3d98af7185e2c2285bc4552be6098485b8a6314c2299c68e8e2d18e227bc8fc858910ae19dc3d98141278d42de22a869d23be21ac4378fc50f66466446e89cb13d224048798677232605d485b5199996e31c46e0977085432b440608acb19a20a841c8902aa17f40a455342a199a20a841c8869d105228fc5228cb7177e38ec85f886b10de1e541dd904b244a003a85fc5fd12b9284e8f683c511c50e76806800e85431c441c880c1037e1c0c2eb82a116822bec5aa8b0d0d3a477c5098ab9073a272c530886b10de1e5485f902915cd42fe1dd8b0d16aa2bec6bd913d0e7e2c74c2f965e873b109c34e8cb718e22fdcbb9839d1f8e06ec46b88db1346441425c897f05c622ec227840694272d545868a1320b22b9a509cb550e062bec50989cb14c221ac43787950776609c3b6965f227a617c58e4a13aaa21c0c57d869d23be109c65b8c4518e22fdcbb986c1036609c45098a6713de460459b88570cee15c41bf8065064205e419c8a82942721ac43787b32f450a861c880c1037e1c0c0fe87cf0542284c85f87110d3a630c92894f715b22aac8cc8828a9ef1a748ef84271bea20a451f8a3d196e311463897e518663634437875f303253dc553525195ae2aa44148a3f147a31c4bf28c3324a23f1cc0f4a138e06284c57a8b43160e20a451f8a3d18e230cc68c886b10de1e541dd904b227a2c5cc2f800f0d6a132c786873494271c4438181fd0f9e1a7450998c395fa2c3c55d8df50386285a509c703105228fc5228a3d18e22efc61994af19da21bc50998c31a462aaac61ccb70d3a37d46c6827111dd60667e381bb11ae441451797dd85f615b2509d7dd15510a861c882a1142620a451e8c332e9a21ba509c2a10722030450990bfa17e2b82bb8d25129ed284e50982a10722334434e91df10d621bc3d9977120522b62bb8c69d185f20a451f8cb71b1a1d7c41488ef147d284e1508391037e1c0c85f8ad68543)))) (q (q (ReplayFast.packedGroup 6 0x31143db995d0c36205c40d86b70986569c9a58f810bd2003c55f903100c601946f78933163d5d0617597410276646aba0ccf90f6e657430d88170d6e130c39c82552e820f3cb008c8700815d06cae88172e8158e667c83392c725934bc08139027604d419081cd044603b407185cb30330294007578199f25934cae83b710361adcbd09786ac730bacb1c813902765e1ab1cc2eb067233e43db995d0c36205c35b86b5098613b439c96392f42536ab1cc21d04462024b00934b1f02197c94f85cb28291fee85a8cf901761edc38196392f021fec09c813b30321cdc4b7834706411fee67c80bb32ba186c3fd95a9902e130cad457818e0633e405d92512f021fec016834731e91fee3fd8703003a33e406380bb0f6e657430d88170d6e1ad426187392c024d2c7c0902d2ed7173c25056398e0642d405d976b2c715e8e4998adeac7333e4b2687b72f4604e409d900330321cdc4b79639063d606640d86b72fa7078495b57a399f25934cae83b710361adc0f0831f2f4301fc007576b817642d43818cf924a25dacbc0c2eb256e33e43db995d0c36205c2a18f252f015dae38190b519f2494417580bb0f6e4adccae861b102e1adc261873904aa5804ba0d3512bd24d2ab00c8812c0217baa2cc659001e029460d50b5817662c444f87b70c92222c40c88171d5a224439b90b5158547bec38837107a142d611c83bb0bea460413d824f04f20c6418f832300ca20a451f8d8112d2204c2a8971306b20e1c58f507f977e3afc3d0935f05221f6a489c91311653f363d087d11f9a2dc283ac24f28fe603a492c9251309360e0368b8881772b5405d976a940f41d422e40bb81762b424bec97d221524ae40990d2865f1a7419748ef8c021dda197cbf517121b02060c55120fd02ee06080bb0e121c1c23788ef28b2281c19790b4924b24940f9432f8e7e175c2fd8b9f0bea1de485d81fd065e57f455b8ab1156a2aac4148a3f148a28f465b8a0d1f863afc5df8c331b7250143ed8cdd204a442c97292fd24162604924432f925620a451f8cbf148a28f45df8c3319ba5d041978d8323de2c226c1c32f00e6360c9c2915f19262644200574194fe0ca48f7562989c615342898734a8ff093c7f550b58176516447785fb0bea22bca65947f0f3a281c432974730d60dfc51e90b52e8153deb188c1ea99717fcb0b88649e2b1d0481296291912298c0f482b913f23c5411641a78556069c0fd539394c621ca83fd09320fd281e56880bb299653dc06087090e0e516450390bb11de07f400d95fd08de24acbd08d55147a30cc75785ff2726585c3a08ae2af432ad43a097d2a997030405d87070b8a53dc38481fd08de516450390bb125657f400d88ef2f461d0455a8d55147e291451e8cb7177e30cca658eaf0a82585c57154f781760304384870711de516450390bb29ee22bc432873f03fa11bc49595fd00364e4e5cf82612fa611bc6aa8329147a291cbd08c3313de16cc9c957d395622ad44148a3d2f4230cc2d98dd115594e4e8f78b33163218a49c9939521ee21cc1e19048925757f455b8b47065224aa503ca0715a15f1e1428281045951fe55b947f07022b92bd1c0c101761c1c2e28709003620a4bd0c79d147e291465b8ebf177e1f6429194caae6f30ccc7454cb8d3a1e7471d94ca940f516447780c101761c1c38485fb173e5cdcbd0837f07520a045038323105628f461997a33225281e00d8a0704594da69b48a62940f281ca3f57a38f3a51fe55b8b0b15ca1a74194882907820b7c51f8a3d14920a844bf8c33119a06ec8af947f1aa55e8605d88ef0bea22bc3008fd2aeef1de44b982cd2b961cec28c87caae6f02ec47785f5115e2e7c30082851fa55166a2c8ad0ad9f075cc15545991de030405d870929ee22bcad195fd28b20ce4b6756ef9d5e6394c8856cf8bfe2e7c0eb882927f2645aa7bc5f511dd520603295eaa8b3568cafe85ff173e4a24432827d2e8e28f461996b932260eec7c6492b925632f28f7c92b1bc9464e4ea95f29fdb043c17991ee91df23bc56a4db7abaa57ca616c257036123be06080bb2f8e30b44778b3f16862cc43ce8829147e291451e8c711d7e30cc429948710da21ac3ac83c3302923be56983dd166a20a451f8a3d290230cc67688ee985b17c405d80c12f8e30b430e86451b6e2cfc5a18b170f3a53da6dbc69d2af620a451f8a45147a2efc619985111df31c434e886b10de1e743d98b51232623ba616c0c1159630b405d9885018202ec33897c70e1207f42eb977f105628f461998e928b22b4a616c0bb018230b46db8b3f16863b2c5704db78176621434e8c2d0ce20304be387090bae3fb4abd8551105228fcb678c4512fe0b746db5119826204cc18d4db7a30237bc0eb8db69fdb02ec06097c7105229145df8a3f18e2175c05d80c10e125f1c3388c2d310a5b3c38385ab1f061a748c08fed03ae02cc88c4f8390323e0c9e056cf947a30cc0fe8323205651645a8879d314551661ee97a0a233516418c91191c3a112c66e8b5091f729c447d8a809fdb460406080bb0e0e17cc3848a3f147a32dc6388c331c765a24b77833903ae08449e097d306324fcc70e8fecad1329c44998a84a9ef2c1c2a88829147e291451e8ebf1866323ca43886b10da0f0cb9b4c2d818202ecbe38709105228f461982eb29ee597c2f996b927ee) (ReplayFast.packedGroup 6 0x41cac9440584aa1efc1e692db080a1ce2968c2f323e91fc626487f124ad464e2649192a16b225c3db876b216a222a92bcfd51c3546e634e885714aa27e4bb98a4f12ce27042138bf71af615a42b8875f102615541ad8359023a063ca31470d90463e02196c38718e225a497083590e7e46e2129cad104a6495c196870d18734e6c5cf470d987220a2129c25315990cb6196825325a21c0c82b8a3f31ea1c34ac758f5b1ca02ea968c0bb065a4b44c72cb9f0f060ea46ee52d1b1ca20a451f825325a1368e5668da31051632ec658828b1cb17ec4148253159a368ec728b4315760ca46d158e59596632eb958a3eb013632c57a51f58bd247d2b65c82925a228fa61ccc3915955a5631590f6aa5333e45ec4a1788c60484ae4470da0ae28fc6388a170e19368e4158a3f18e2368c56952d1a17654a4968958f9696231455a55299686231455952d198e232dc6c28b0f15fa563c55d874d2d29495e05d889704a6460ea6b8828987328fc50bcc7124ad1c36a948b42865b4b442fa80bb18724b44129870d08de1c0c50b861d0cb220a451f8cbf0bf642ec3e78b9f04c24e6c82a9183154a0b7c1968b071bd22c5a196d05505be0cb46f498e4865b0b7c580832d1525460e82a8829148e27bc51e8d19148a2efc4648a3f188a32dc85d8ae115c62b7c56d980915b25c4c5468aa721ee10a4210917918265a648c14a178e1a1c0c05d8c3925a217ec4148a3f197e094c85d8b9f2736415450b986b158a5b2c6f48b071556639650f8a90ad9761ac5708ad9151a0cb45534a17904661cc60d8c8726961efcc24470d817630e4968870d2d96197432f8c5b142d638e6f48ac2b1972c1c89e8b16b1872bb45778aa931731544479581f95b62b5cb898d86942f2e7c3c18a16ad9702ec61c91ef0e1a4b442fd8829148a2efc12990bb173e09843c1939b2efe61acad58a170f2a5b2cbedcaf51a1a2c5ab65c829147e29145df96391bd22c64556969515dd58e65808eab15d956ae01e803f0f7a0f4444855a9801600342098edaa5a34b44569523f997e0b7c194838109c225fc99f923ea5a3094c41499f1147d47be32c882330e6321c9a587bf008218fe32c816302be18fc2f74e418e924b8261cc2530176225cbc247ed9872004c165463f9046306c72042538c7e1dbc8c080bb0c7e1fd43f68fd5020e564c3db876b04a647bc5d592d0ab274c7c40c8f24a5a3222c2f788191fe25b2a8f7d5490c7d36661e68d9892af2de455347ed8c7e3f543b5873f04a617f44ab8829147e31c465b99312b1d18fe31f87ed04a617ecbbf8ef9b03a20aa4abc703303d18fe3f6863f2be51fb63f6870301761edcc5c89570bea42d46438a17973e17fc16985491011255e05d87b731723be43f6870304a6255c50b865d0cbe0104168880923621524124802d2b51285e3db98730e06172c4458891102e5cfcb1c813925a1255e3f6870304a602ec3db98b930e620a451f8ef903fa1c443e786490be6222c4488817103256ac39b973f2efe132c8f795372b260984256800f00c601944ab8a171685255e6388c4512ae37bcbed58b981763be444b9780b13f2ff45525781905253d651f8c7115a624cc55f4ef981761edc77c889729ea466444854f5912e0f34bc090b5a16a2e7a77cc25301761edc77c94f5111a224440b865d0cbe632aa7ac3cd079e5e0440b94f49df3227c77c87b71fe233f412a8bab0f6e412cc7d9897b0ae003a77cc89f079e21ec440991931f63fc400782f3103a3bb60878ef91fd51fb67768b9f0fd9619635b8737035a20723f6c25320ae28fc63887ed2e81607e82b981d947e31c4ba0d93115a51fb67768b9f04a63bb43f656018e6e206c1be47ed81761edc8c08ff12e82607c05d97410f6e607401684c33172657439c881b2c021fb2c0ec0bb2e8200c4083981d1102179cc11881b201d607605d934b18f62f2aba0c7b7102e206470d87351796139cc114eed81761edc31f8eed112e42d4643888b111a197c2f397c1008142d601587b7102e572c13d8ddc9ddb02ec3868cf90f6e192444f85471116202440b8a5e8c7f02ec3db824f0e6e1ce42648bcb080b205c776934a84a7094caa48253080a20a431f8a29805657ca31fc703017617e401882d32aa21edc85a863f06fe625a31fc1d7095a0a2c12481fb14525d0418f82ef0c7e40d2ba0c08b010a007c007822d061a4032514c81710321cd418f84cb2f19101612995f30176094c2fc87b72e821014514888b190e6192202c817080a6072514c0bb0f6e12b40638a2926a24d2cc32c65f313d28a6386826701762204bec800f068e28a2c0ec81710321cdc13c960a8ff7206418d425381761fec7ea98653186094aad2c6b5001d094e3b78fd50fea1edcc0e98e3111a222c643865f0bce1cf412995a4b1c704ec40c991ab1870bac1d2991ab0cb02ec3fd876f1faa1cfcc3258a38cee5e8ac32d0b5027204ecc329002b0e7196475658658646535441555a9b2ba56a40185861963e24cc56d5741a7ee61ca3fdc0bb216a1feab1cccf932ba56a430d50b5912e568a3fdd0b5017658e458787fb0e1a20a451f8c7112665d0456c581f9e4a2234bc0cc872e9d58e685a8cf901761fec38696392e825934bc0813b303e0bb4c8d582bb1be2bf2c0fc13b001e0bbcc8d581d8276206cc8d578199f259344148a3f18e2)) (q (ReplayFast.packedGroup 6 0x1f04129870710ee61acbbf8eef1056291c4838a3f197e311423781fd183601040538aa515922b2c561916114dd503e108800e9e1b2b0c5528d8f14dd328e34e8ab28e5302ec25f85fb04a61c1c39480bb097e094c3838829147e32fc65b85fb30d65dfc6518eef95862b2c562869d1bd1328ec358ca3157d1ca639495a301762e7c2ff885f10c2075c06384ad1dde00f42a6940f13c6003c177831f063201fc115976a9ddf075c71c8893102e623ccaf80409c735adc1e84729ab46208cb88821118363e048089537001e0bbc02e881d0bde1ca45cf886103ae5ada651c8232e22084460d8f810c7e54dc1dd803f15922b2c5618aa520da434c1c08a6f1806516403697f50e7e0cba25fc2531e1a19c465184bf0e1e11bc71c8b5115d22a845a587970d4a0ccc164882b148a292475f8bbf119a3b143ed8e5b2d3213743a384fb0a6626c44d988e3172a0efc9794e3984a612fc6518eef1c714b26ba984ce9ddf20a451f8acf18e25cf45664e3995ca2a34571879710520b2496448a998e25e7225fd6af0dfa328c12980bb336a02ecb578f0d04a6328c25f86fd11522d4457e8b4b170620a458f8a452b8a2efca8a8e5b08963bba454d6af04a6328c37e98cd0176094c65184bf2d1a22a440e96af1e1a1bf4ae295152b1a3f2a454c25319465abc37e80bb097e4f1471c99a90d623c3456688a9323e1464cdb591f8d9a206cc8f85ef14aa5cbc65594db2e8d22a64148a3f148a31c45678bbf0e8622a271cd5c532f251542d044bfad5e1bf46518f0d04a602ec25f8b5115fa2d2c71c8823331138e65a88b4b0f2e1a9457e888b170620a458f8a45177e1ba42258e38897f5abc37e8ca304a602ec25f99b590466332364c289063d12feb5786fd0176222c4499721337212fc01d80bb2d5e53c478686fd1946094c40e863f33524604cda81d905da1b8412f82830d9112feb5786fd1e1a02ecb9099b929e2328c129881d07a20ab4153958d08d666a4cda81db05da0bbc370800f082a12fc364878eab1b17dc3468eeb2b1a5f32cdcd6af19464f14a2a99790b42094cc6659b78be6133acdad701070e295442b59a995ca2b5c56d8b8315c5328e5698f0d2d5e1abccd494f13366460437081dd194566ce2fb9298b11b17bcc3d988c9fd31f047f459b18e7e66ae4148a3f18e24b8455f59a99e1a5abca7899a7b3164602ae2c51d2b89663623095c8b2f30174c8d8ef0a7db208c9f64f0d84a63c34c94591f90361b342f7972f10ae0dfc18f979c8d9307644148a3f18e265e442b86c93379588e3589455099e570a8a2c5cf2c453c3656996af331a1bf48a280bb0f861f0435794f1323e20644148a3f18e2010478686e1273e2e4439d84c3326a07540ee800f0062042c04180630276028c1a387fab23f647cb57998d0dfa451405d87c30d5e53c44148a3f18e23c34370939f1722667640e97fb034633e40ef434d99f20d32c8fcad32d5e53c43578829147e31c4786991f0dc1023e41182110b4a306ca71857b1e924f0402080a700be023acc6d6af15a653c4129870f105228fc63886af1e1a1b840ed9930869b132c1a6964cb3170764893598997062c7acb5c6a70d5222dc945917f0b054516569825332d64512cc2c4632f996606802881d05de28dacbfc81b0d9a0c62cbcc8530e7e1b840ed979cb2d75abca7880bb04a665aaac9c6af2b2565ae4148a3f18e222c44488f0d31e965a64588eaca0471a948114275951609d456659638bfa57cc94c912704f21cdacafc4c913a9641e89386e1320e0a2acacc82332b2223acaec3811805656615a863f17c6571402056afad5e2b4acabd3910c81654666d8acab2672e7413d83b6ad5f094cb578828b25b05640b180eab2432b3c3a992e0ad5f28fc638961d90a6215c1c39530aafb130cb5753ed8bf217f42d28de198365f34a9684611bc14ab6ba58d72a43731c45068855176a1c6c3cb92e115c92f265a88b4329662d2a5d6c8232b111256b90889284a7094c568440590460f447c0425384a602ec95699331792197432f840527da486c24a878b0fca041c02083cd175a0dfcc904405880a010290dc0bb102e486a9f6c0bb32661fd4440961d09292f2612992ad01764fb4abe8bc9325a12543f28bcb112164b65e480bb102e1ac43598f2532a12f2605d87f5092a1ac4359961d329e2f22abec0bb04a64ab49f6957d190e205c24a88290e7e5352abed92d01761fd444f84950d621accabe9529001d4fb635787b70ed24fb4c7d87372b22095cca8c041329f0f3cc4b592d817664b4c99c8972b8d64b605d9943325a64cc24a59438efe57cac99c0bb325a1ac4359957d2a66003ac96c6af0f6e1da439b992b849e57caac8c6af1c354ab612986f501764ab432e865f0c9256443bd88971bba2e7c2ff82810a92316e62d8808ab2302ec95682530dea196430e94f12b222b4c32c8829147e31c432e846b31a228a4c8e85e70f161b8442b90c710361acc1bf8e519ca2003aac8c829147e28f46388d1930565644c3052ad84a61bd4a7880bb2f021dec2fa8897216a3774ad58b9f0bfe0a0414285490dc2202440b86b10f7e4d2c02084cf2559648e0aa8040b23f64c4c8ec1dd2be5511ea238abeb237139c2f759178f6e1da4c7a59078d66097ac7ac6af2e7e564e39b939f0dc1563e5cf87832795101620287f51faa) (q (ReplayFast.packedGroup 6 0x27bc4669319aee62b14985c69d13f21b042108551128a0b9c1728a8b15924e2c45b82c921ee05dc8bf83eea007400c57a8b3f212b2c1c59896d31c4e2c5a801c8672af662141ee8af92de22ec24d0d889203d233e05d88cf1a522b5456988cf017634a437f89a10be22ed438086f30dfe2afc01087191e8a2b145458a6f159218a4bab4f4581160cf42e09318934302ec79e80bb0dfe400cce386f30e021a744d0909515b25c4c56b978f1e89425634e87010dfe4c2c54798c3212a2aa2985c70126160e1c34e8e2b0aa24ddec35894514aa64c2715ca93155a0c9416f8e2aa6172a4455590b7a616287a4d0cabf01761c0446790030dfe671c5608ac507821a744538ac32b1666ec3ca94c90b172a2c22a83c10d3a29bc9bb8999132e268465b8c4518662fec68c88cd200215fc6e092ed0b1642daa64c33d0b8e532469c88170bee64caa64d58b0d3a2b0c673c42719ce0b7451789f5137a2fdca64856c99cf109c18d831900ca06cc673501fada64162801c0bb0dfe407c801924733820f0456483873352562cc7559c18ec64162cd4c38707823484c75d1b91601348622a8d20a48f2b6c56c8ad7339a2b7a84bd097152542de34e979f216e114c5c3500381761bcc4678d290e021bfc410976d108a16d41db871915ae2a9cbc78a713262491c52a43b79042404480191c30bde04bc67c8fd5076e078461495acaedb67142cd500390424044a8f8f1b13c65704c1984c319f2186c09d9002a16f1ba43d88b86a03f3cf405d48cf95a666a44678ad49e433434b958a02976b32c4ce09632919f02ec37f86f31e422ed456588cf185e407c5718b19166618a485b501f81761bfc79086f3176a2b2c85d88cf185e1d243d39559203d30be3b18c2ea03f2b6c6868bbf14ca63aa467d63308962b343a488cf1ba535de2138d76976b2b4c05d86f333521bfcbb697ef06c6293c6198acb176a2bdcc87910a976b35f45718bb52dfe46e26bbcd77203d67363148bb09e4317c479057ef961e2b645848b07162266d4ce64f2181761bcccd486ff2fde2084aab844b15862b4c5658f2115ee2bfc56b99b7339b1d24aac4f2195962b3421387491e421e9c56a57efafde2b12b85c4272e1566f600580aaafdf42eccde8ad530862b04ba68d0d140632dcbf78ac3084e2b2ace3c8210b5a32ecce2c5973383470cae059bda1762b54c218ac13377281468659b98a2a5702866d0cd164166de57b87a715fd42e685c8b44b36b2c243d38b10b35302ec37986ff1136207c8f7888b0f2a662656290bb15a6638c52a8362b1c738b4c715981958a647e5618ad315962b048219546b20f246c5df98e39a1a2b02b80c8231d5a223cae29514ab8357042f756af808a15441c3885714aa270452782df1b2228bcb11c6a9215945162b58f8180ea360a491c92303893dd641197211f0102ee05d8ad09c7344bc58e4ca785821e847ba47298f0e074c37044bf973e217c0ee86e0893b2b94571879709390aeeb8a8b4705762ada24ecae51c0e2a3205dc2531c721c3c05d84bf0e52329ca78849d2d1a17ec5cf85ff0c021e1c8a296af03ba0eb4370881b2c455abe82a986b158a2b3435298e2ac471ac418f8edb2e5e17baac6cd9b1569511654d86a515222a4cc5c8a88a28b5a34c8f4e398176094c25f8729194e1bf4a78849d173e17fc3c381d90dc238e4c664edb8a32133a71cd5c52c453786599817914fd127612984bf0e5202ec6538de129e22e7c3c38e39093a0eb40ee86e110361ac4359997f288a0c7a24ec0bb04a612fc39485f5194e53c46f08e39173e1e1c2fd86010bfe415c55f849d102e1b840d996ae893b0d0c38794f10176224cb90854d093a5f442f784cf0d2f00343588eda893b02ec449800b32f2133c23685ef228a3e9c0af8697030a12740734e39973e1e1ca7886fd03b21b8440b888b112621841dd96b7320e0ae4113997f10525c0452299a912f22efc6a997249bc302eccc488231f0217fc3008e390e1e5c846f04e399d5a21845cf81d91c7152262a88b169ddf04a40c24ca784a61ca4777968d0e121c1c25f80bb0bf62e7c2ff8601323e329c20b958d075a075ca4483232c620c6400d881b103266043e4940b055208b2c8fd5c51bc15c4699e923e9de32cd45858ab726d62a02777ceef04a61c2425f8b9f075a075c2fd8729217602ec71c8829147e2834a44832306320b7440c82ef11265f442f784ab159a2b3c4bf8ef10aa25c4458b4ef1ae222c1a71ccb9f10463ab47c0998910be38e2777c4bf0c0217fc2fd82530e521c1c05d991f007e00ecbbf8eef1bc3208c60d8de10b663bc4055591f897e02ecc8f80412efe66242fd8eeeb313208c31f8f80b23f12fc2fd80bb007a5dfc1e8870d1ddd5dae01e800b098a04442f754b595664ed4a5a8ab6ae7b0cd453657118f2e50127a0c2851e811ca625f82530e521c24357877129e21b840d98c3720ae2afcb57ca3f197e366c5524729897e1ca4a78998b173d1ca625f85f50e513bbec358eeea8b361ec007472981761ca43e187c104a61c1c25f85fb173e1de406394592b460eb40eb8877202207eca079489064658c418c801b103608b44b98b913005522677782dd10260c7ca448ac2a81f306ca0780a90081516625f85fb01761ca4a2c99592b1b61acbbf8eee97ff2ffc07d5459897e17ec05d87290f86) (ReplayFast.packedGroup 6 0x7ea778cef12d3e6784b5fcb510f3a2d62b4fcb3f0f3a2d12a1fcbed049225cca1f4ef19de25cc4c988a4f18662b2c757975716a5575634e97572e2a54f2790c5ef13aa018480b81109de32d0c5878afd2a9e2c7a617c0bb0e0a04144678cf9185e3124410976d108a16d4790900323863c6c04b8ef12a4f2ba45878b5924372ce45428abb2e9a41b2778d731326229544828ef12eae2b2a801c6b72b823c6ca2a851d31493c86410976d0b6a007c624964d103a3c8400795ad00be3ee68e18f1a9e4306b40d1986503521cec28c822d05521f2a780d5271565312627a8792985f10d45a199d3161d10d68018b5316222d1457f8f0116410f6608288cf149504b65888b2118922a1a082c10507b253c409680bb119e57cc0ee9127086a21049f94435825a57cc1ec94f10176077489386f9020a2ed440f86691452233c21a8085001e1ac4bb586e108d61cfc86384ab159e2b3435290230f2e283c5ebd8e31589041605d812d07b217c451486f9119e2ed4082994c8cd31acc334443583ba5a04aea86e0820b53c494c810529910f66467812d1f7230bc05d8705067610d4790974b07b228a49b08bd7103e57cc9f9883f16ce007ca07800f2ed611acb74881b082a12ac90d8b5116966044b4f9022a43742ec90d96beadd3503c40e988b08265f1c2f781fb00760442a07c2ed200a20740d597c6a7e7207cc9f4f218176207c808833b17ae1c1451483d9281e003a617c0bb1f721c1409688cf27e617c45da90bb334a668cb7497592bfa30bc790957aaeb32d4c57f8b2125923c829f9c0bb06761c1446793f3086b5f2406384350f2615e4aea53f381761c145da833b119e28a4a0783d9001e1adc17681cd2c4a17e4af993f330f261ecc1c993287b30bbc04283d92be5503e4f1976b08d53ee609685650176233c2eb870b08de16f47dc881f17ae503c3c480c7145217c4133857b003a17e4042975906fe5f44007975f327f679c84657d1aed615342509451081e20742f797d11dd65a344495759ae9642ec569885914aa295c7168ebf14222b245668acf159635e472d90230f2e44941fc850124b62fa425a540f903e4044a0780c7087610c43c98289050e5ceebdb800ea81f207c80885bd0af6021400797d913c6224c225879515a62b2c66d8e6f2c393ee609688cf1f72673cb9d52c9abfa1e5c5a64fb9919e1c2c05d8fb9018e10ec218879305120a1cbdb800f05da404441d93f29f73233c16d80bb0e1616f42f882670af600742fc95f3010a4b2440b881910763ee418c93f304f658a4461873b094213242364fb9850e07447dc52c98af602142f89011001e40341869758825b2b4c09680bb103e4b24467940f33d202ec37c88cf2e4f652cb5f4fbf96123efc576540f825a02ec40f92c90df253c4357940f338e227444587c108d6278cbfd540fa5921abc09680bb103e4a3e1a697fa9f7f2c14b938b00825b2b4c7df812d01764b2437d86f9119e127656a88212bfa4a3caab844b159e2b343a18e5b177e38b45328a251d5e1272947cac12bfa2b3c947942715914a3eb618ae2a4234a3c3744fbf95a604b405d92c90df2233c56a8ac1157e57f4567993f158a2b343528fad14062efc6388a0d14ca3efc908871c9473668c58c880f2b3504b605d92c929e2233c1e3812d15a50f1e357882114725a12096c8cf25922b5408294f129922b3c39f9593157d041605d86af0df61be401094f1103220ec41c8a39025a0f1c37081d52b5a1324261940f006200ec007911901060414a0a99f1815e018aac9c79d2ab1532635786e111860754c01540f8f96564a964cad329922f5c4679731281e2cfc5a2879d17ae5b0c5a24bd78176208446792c90e0a18febb6883f211a5c04756863f2a322f5a964c0bb1042233c38585b118363adc7c195c108c61184a85881d108267ac35b92c92ebd67aec198a26b3cb5ed41ee98851af62be2a07c0bb33ca503ac44c42715fd503ea6488cf31120b6e38580bb104216c42cb846108c63e0c60d854f20222074ae0940f03ee60cc396873307a60adc16d99dd84fe0a0418f54c9a9922b4aaa7c4271d5653cc50154c9a992233ccee974b33d65cc4aa78b4521725562cf5c0bb103e67a6441889d33cf222cb9cd7212a29553ecee88cf0176679c382973907ba621457c84272a9d5ce65888aff084e5ce2cf3c8cf33ba6226c44973ab3bb2b2ca6480bb119e677438299e7103e22744458795159e1d4cbba99bb15b6551c56b57758ea62b64bba9638b3cf02eccee99e58e0a233ccf0d731159e5d5e3a983dd16225d5c57f59dda992233c05d870b0b86677440f8883113a222c3ca87c307a2056434c8523159e1d4c906d20d10a5677646799d7b1122b52ce9cb39163e15445a88afd1e2f11542988f16a993532456959c59af62b02a64c8cf0176532438299c515b22b5c5708427300d671619d99c515ea2cfc5838b31162e11542a885312fe6295452c89c1133634744f7856b08f2161c33e80650022025c05b816b01c629f2ce2c33b31d63dfcaba99bb8ea64b8452a89f91dca2b02c75cb1b15de2c04bb7c7531af55d5ebb78ee4aaeb2be421395752c393dfe5828b0b15da14c43a9845525c2295452b89f9133638b475f8c9908f233646e381b300223dfaa64cabf1596233c34e8ac3159e1d4c1c392e1194e295452c8a5b13f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec45487050e0261ac84a924796162cfc34e93ec915322a492354fb95c22acc5a28b07166229f41e0906c91f723ec8a1cabd15fe2c4459d8a8721ab109c298807302f2332247dc79d158623ec56f8af3156229ec0398eaf1746450a47dc01f11f62b5c554990f19f741b453948fb8f3a1a743e7842728421cfc43297c703d2335c5018bbf188a29942b896fd00e623ea060c69d0f3a24b4ab390d519f603043ab8755084e14c4a7d8adb1d5e55d6b7d8a60a1ab2ab486a8aa899f733ec496556795e6553c58a4cfb8d3a030421394212a8a2c52060cad715de1d8c060492d96022c1467d963891ff1a74aba95670e325e5456d8a8d2f1e2b7c3ce82c9064a18a45cf993b1c264ee4130842911b6235447f8017041e24bc4968c45186634648bc9395013e459aabac7cf2ffd4fb658d96f12dca1eba923c2db0176491c37f8ae5167e2adc54e97151029491e04785f505b660bcbca8719248d0b6e04780bb0bea4fb416d87052aea56be1ec917d2b5d4fb605d93ed011d56be60d99a4a2fb4fb4ad188a3212b306c57a90951689306e56a879d22fa2b6c56b8c1b15bd45f63ce8eaf14c638b4b1c8ac11336109c8be557581760cec382808f10425db42ff8601173e16d494496cea7db0f6456750d58c52428a60dccfb1d550b6e05d808f07b21c2c16d8acf0bea22a44108c1b0b6257042cb840f0a2a17fc2674f7d96122c648b38b329cff2b6c5758ae1151a2b7c571862905921d046444c0d8e82303216dc0bb011e0f6416d95a311462b3c454cabf15922a2c4548ad5158a21c63ce862910e122a65658ac50eae1d5434e8ad515861e741e08eaf0c521544ad78e9d14c6299c0f684591a3a25144f79167009e43dc5c543d9914230e2082c6fb244d023e56981050176023ca788f7d0be2233c37c83d90c7e1bec73f8a01159e2b3445487430f2e5d6a500cab715622aa4b928a01156939fe46780bb011e0f6408294f11efa207c37d86af103a2a9486a883f211a39fc55f50d58af657cc02d912703a60bd273fc3bb1cf63386caa8a5a915318fc05d90d5071a33844548a8f15262a6ccb28fac91530e3416f80bb103e22a41dd888f107e15ec032993114aa257c73f48a9915225dc86c4ce1871a0b7c58d8a9d15f22d1c19293ed107e15ec0328ce132614fb640f888b0f2a22a45018d0ea1ab2adc9da90d49efb2b4c46780bb011e0f640828f7d113a4fcc05d94f1157e1bec441881f113a222c3e08aa50d5e0ad437c83d133660564370854b0366171c5458b27212f0cac537454fa12e2a3c549854f153543565538a892c962ad27becad3119e02ec04786f907b20414c3586fb159e2a9455f838d0c7e02ec5648ac31cf6295452c8a5b1382257c4f788cd158214c433e816b1516435453780211efa210441f80ed216301946f78ac49efb42341dd995287b302ec04786fb020a233cbd481050176023c37d88cf15aa5ec41ec454f8d4a3c9a1eccaa7157a45c4b61408f820a233c05d83d91efa20842d38cb12c6642c431f986b0e0a153cac484610af64fb4c198aa52be6019435b8ad3011e2afcc47873f2a725382858c0bb07b2041446790b10e0a17c4b9950b181760f645da8f7d95a62b2c467810501763df438283d90b7a1a74bac875330d62afc55292e1070e29544fc8e3b0af60194a9c8a429efb2b4c565968f01760f64aba88cf0e1604147be8ac4922b06ec48a4f7d957e61ac3a9869d0be24b8452a8a571c5a251483f855b0aba3df47558ac09efb29544fc8c99149e259c40f87950f2e222c449884107763df4b3581bb038642c27beca5513f232640d98a571d7e38b44cd87530d3a2ac455485311b8e115423c82b90dde00447be568f919e2b3aabac3d9119e55d45a88b4315fa2d6458f845519ba33ec2f88b38aaeb233ca84d9d715953cd61ee8ad487b3041446780bb07b23cd431f870515a64aee5658aa5157e5d6483bc75325c229544fc8f679c8e2a2a31fc0bb103e18fa79ac10507b2233c7b38ad3159602ec3828abf103e41dc56192bb211a222c1dd87951e694aee44e96949ecf0f6405d881f119e3d9c5a18b0f15fa2c7cce9889d1bf2553a7b3cacb07b202ec40f8105119e4aec3a9950915b62b6456b8427300e3d9caa25509ad1e2b0a95dcb1b2aea2c2a7b3c7952a113cd6b5790770ea63cd454692bb154d3cd679a8551070e1d4c34e92e11ece29544fc8e2d128a326437582df03fe2a2283bc69d15ca5c5454e9077156d5d7e86c84e1077a65aab4ac7530d3a1c149708a5514ae29644fc89ef19321b04bb984211e6a41fcb4a4f35955a0b7c79a56959c5a1a7468e8551128a257417382df05ca2a2445b8c13271a5a545b8575995ca2a7485b8ab6ad5f2c2cc9c8ad89eff3dfc59f8b0715c22bd45598b31162e5fcc2a8845505be389c52a862b138234744a28def0b0e1a9cb574f7fb1d63dfcaba87532d1e35ec56b568f8ea61a749708a55149e27e477298c29eff3dfc56c4ef1b1fa2d4a1ecc3d91de1575658d8b0b167e534457c548988c6118426795c09de33bc4467974b2176041405d99470e0a671cbf795d52e6250cc16f9488abab2d0c57e8b1f2d7e553aa44d7312a7a5754a444ef1820a233c05d8c2f0e0a5cca617d74b2f6a670c42999e514ae2cfc57a8b312d1e2cf21ecc105119e02ec1ec8705185e671c77856e98562) (ReplayFast.packedGroup 6 0x15ac032831d03663264567491593422b0cb0e8a550d3a159eb8b89448ab726842ad8ac3122a3a942b38ac2922b26842ad833f2575159e1918aa530d6159c98a8a708acf61ac34e83871cf62b3c52a8753128a290c2b38d788ab7156c05d881f011e2684695976d0b6a245471a8ea595c22accbff8a7c9c6b38d452a98912ede637a71ac9f913823c049b28a811dca29ca695c81f1c6924562ad857d1342175c56c8b0715562c2c1c387530d3a2dec16f8d2b14aa29d44fc895f128a0c9c0338c990d820fec48a455b9342156c5988b05166a257458a8ab10d3a15449518b7a8ab7268405d881f011e156cc988a5514b6270468e88cd1d4a203c408869d19462cfc5708b17262a29f48bc8f7f15320c94baf4f7f9f3a3dfa752c9a1011e02ec40f855b326229644f78a551c5a34744e089f91d4a204c7dc8ae515c22a9c64c82fb0ad53ee6409838705be0b941738ab715663c04556884d0b92380c6538c1314da10840bc88b70cee18ac5b8455b95b22c1c5808aab16165abc1c3869d16f60b7c6538f7f14aa296452d8f9d13f2257c4a289ef119a29d464c855b0aba0c9c7f9838b02f2070c0dd88b709c241248bf867a9d4b64c452a89450aa22c5c55698eb1f3a45424d0cad30176226c846881f011e212419183bb1a52268419e8ac906c6296c4668abf17bb46bc53749a18176226c846881f190e2f543df808f1e1e292c3ca8d29217626841b14a4b8b6201040af81631f7217ba4d0d86b07a226840af84ab0bdd268652a8a57128a28444d08551162e2f7458c49a1960e2f7458440bb8176268456993132e62400c525833f30d62b3ca7d83dd1d49400e191833d200526864d08ad2a25f44bc53149a1817622b4047884910422682989cb391662620c59d4d2b9042023c69549a181765cc44d08ad4a37341b419f8a84a0072b544998a5b119a46cc5374fc5864e4c4a7a0c5510d3a24ccb61905914aa1ec43d9863d13822514473856905ca0b9c98b4ea5962254ec55e4bff8aa225be814909314c10fbe1ae831b063a5d4c7a043b78aa21a7448d8bb3084e3aacb5286c10f2a55c21aec0590256024205dc0bb159109b619f884c81772afcbd48821011e09b442683230bae0d7438c80bb1d4a0cfc55e8ca317fd0d76bd48821011e09b4426859719f23f14aeb833b27c65db47c184611aba4a343fc87f309da186c09c92b7272e06cc4b781a50e6e2b4c1b18a5513f22b34a218aca84db5ea467c8fc52bae210c2d885b504da2b645748ae115ae35f46bd8ae30e7e0d74a568aa686bb59344109011001e0bbc18d881d30663ee4801426daf5216d42d885d704da53eca5697d10e322aa455e8abb03fa0d7482c426d95aa2b2c5698fc519f2575cbd488430b620f041368821070e24ccb618a55149e27044b382cb06b603bc1db90110bde470c2658f1b3066003c1779396876f46e4cdb42cb85ba204c5de831a84db5ea42da85b11f8a210c3e78b0f160e2c44bf78a75070e24cc82c83c12d860edc0bc8a5514b6142c31787b303fa27e446688e307de2524165826d2671601e9458582af531f3cbd48abeaf8f5f1c5ac8a87157a5ffe16f9314af8f5fa416f97c6afd32ab4b258abaa03f6704cd4901eaa774c545434ea58646175c05d8ea515d264c41cb8a551382257c9b28a71067e61aca9d82fe9d4b02ec1918719067e53ec34e8ea481772b6405d833f2fa152b6a568ad915d229c4c988cdf99be4d92a56d7d1295a54465ac974d2a2152b616f931514e62a1ca569058af8f454458f96f52eb3384c5425151b26229544a2855122a1435e5d88afc9f8b5d6465697c7157d3a9656a8bff87822ffc542906d15752ffe1e0986b32620e1c52a8a4f12be251461989670aae442c7e2886d06b20d6c552989f0f663a9486b8bfeafa32c3c5888a75155664c49a291d2af8f2b0c56a8ad315960f041c391b915815ea656a975b15a6407c562956f25395d6e5878b112c962c02baccac9157e2b4c56a8ac52c9718a482c556795aa2b0456299cd15950b6e27a82da8c7f3f5430d82db89da203205dc71915b1023e04785fb017618fc37982db011e22548b794f1173e0a1489393f2aa9f2b6c5808b1520da29da31fc08f0bea023c05d82db1e221e54b2587050e0218fcaa78acb1586559cb8b8ac52e673c5c560554f96362be4585954f167d5c662a88f16ad1f2aac5598aad29a22aa2b25d64b011e02ec16d8895211a0eecb47870b30d64fcc56786011fa60dfcb8c8aa50b922afc80096fb15222a5c8368a6aae3302ec04782db112a207c42583232c965a3c84693f3077618047e9837f154a2b3cc358a8b2df70b2456581c119895bbe559874115695b3e724966aad2b5c64585568fac96023c05d82db1e22225484682b5103e1bfc18490b5004217fc30083d12a6e05640af966b01265a3c42297e8ad1f212c07185ccacd7002c76d85eeac97023c05d82db112a0f64b1cd5a327e553262ff8b9f25120a1c43242db811e17d404780bb05b61bec37c88fb10425db441f88a92ff123ee37d88fb2ff14fb68fb8a210fc123ee37c86f329e222a441988fb15aa4256afe8a390d4a2f5c53196ef204923ee3b894c8897f22a425f886132fd22a68b785ff25110b6e04785f505b6023c05d88a91042425438287012eda2e7c422883f0b6a2b3c47d94faa12b0b6cbfc48a985b6)) (q (ReplayFast.packedGroup 6 0x7ea93bd00124ee592c56688110f4e2f5a93bc3c1070e25e452a8a6307d64b8443682b90e7e49dab52c5c7067a213a98cc81f1106227444582b526320c2c1e8514d80e627044af8c81229a0c1a48ac9152d4a2afcba9cad52e633b2c56756a59a5602ec48a9318aaaf29b45408a7f2cde29aa98cc08f113a207c42385c31106222c15a93f30d5e66cc36d86dd2f56436248acd2b122a02ea4a7c6af0ed21b6c36e97ab129d245604793191d4a2452a51c33f109d2456a51881729723e9cb538915114e171c427833f004203940c0817f0f16044436d800b1abd52e640b85ef23025eac3bf86daa947229c42385c7122b61ac55f8387158624545524ea5914e170c2a38847109e1a6440b8ea5030246045f3878b04fe203298cc8a7103e220c6948bd5190e1efcb525157938242b48a68e029dcb0e0416f8073064e455a695cad31dca34aca51931915b22b7c56d8aeb15ae2b943148e26a6332b2405d8ee51a56528c98c94b92e61528ea518d2b1dca02ec04794eb2aae2b7c56d8aeb0c525f14608981eaaaf023c05d8d2b2aad5c9e86696c2aaaf4a7498c54eb8d5e1da436d86dd2f5607740ea95aca53b4a74a5cc6af2aad528e69594a31dca5d4c05d808f0bae4c64b9394b901662b241c3993114aa295c5278a591382266c68e89ef158a1abca7554a39dca34ac05d808f29455d4e56f8adb15d664c43148a551a3a607aa51cabf0e32528cb60c6af0ed21b6c36e97ab03b2073cad650ad88aa15444af8d1d128a0c1489e85870d4e1aa4036814f215953ae3888ebf0d76154470184170db61cfc94c811929d65b044b38aa931860b7c8bc86a70d5222f400388bf122226344a0842d004e136cc6a91bd029603eaa75c5511c062adc57c96e505be45e489e84190b0e54fc31596229a5734ac55f5427903e3c3c44d94ea9a572b0c77280bb1a562b24b9886af284d5cc60478ac50aa224cc52a8a5714b227044cd8ebf13de380c20b86db0e7e2b0456796c188aa14c490084791e121f8c33e82c72651509e5678ac9159a509c56056afad82295ab52c3d102be1a5ab25c9452baf1a94566557183aa2f92a9dd7ab28db3f8c86cd39f0e75005622a9931237a295452b8a5b0c4e18ac4cd946d119a11e43ca87a11126238c1dd88d121b2005299cc33f10913b967728abea53b24cc52a953b13821da499c86da9dcb3b945648933149e30cc562929d15a9555e499953b949e30ccbe28ad4a9734c5cc358fc532625f1c52a880f1382363c55254ad986640aaa51d86b3262463652a8a4f18665f148ad918d16994c66bad8b049dfb439c98b8efd12ba3f1277ed3192f8e1abc3b4880f0db6105c77e4fc5870e3f145585319b2625f1c52786a51866619c5a6531794f629dcb258a86a1cf2c145808b11155629d41e091d321ce33528d7c33d127d3b9655f8d2b103e02ec0478ac31dca275ca90931527c646bc19f9316a29b06cc8a64efd9dfa64c298bd317070e4c6299cc41730514c661a686af011e667436e86df0e7e105c42a8a55138260a298bd86b159e2b3456286a50e8654fa98ac4a7095249f428e84949dcb02ec40f8d2b15863b942e48843235e0fbe33483ef0d5e0d34c0143ef8cd2023c95d931507de04bc77553158bde33e4273861b2bae1e3c09c831b10360bbcbc886daa57700f4b46889302be5f842f78cf909ce1e3c267928f8d621b6a8d7ca6f30d64c54552517fa6a262f2801c1a30db93cd619f893e9dcb34ac40f80bb011e2124846888b27e60ad41e8815f1dca1abc9474ee586461abc2f7872732621b7452a81b312be627a695c89b211a207c05d8bd50f7a1efc69483d102be1a5c185c89b211a207c047884917aa1ef4694815f2fc217bc27384cf0d62207418586de8d2f17bc27384cf2cd61a5a05dc0bb15a50ede45385c3109e3b9475240bb817634ac8a883b71042555c2d6859b20063cd45a2969f2d8545464108f418b5a166c7a09556a0075cc47a0c89d2a153cd605d83b71e8234ac41080bb0b5a3ee2695cacb1a560edc05d808f1e6a54c4b988adb103e227444587952a8e2b5c2e18f7f2e613cd679a8d2b076e66ec5674fb9811e211a7bfc81f113a211a79ac0bb0b860edc79a8f41913a675a79ac3b7011e211c567881f1e693c063a98ace9a570edc05d808f15b22c1c58598850d3a1d4c5888387103e227444588550f2a295452b977513f238b475f85c30d821ba43ec84171343112c291849e876f02ec453808f076e20842c5c5ad108d0ede55f8acb017626846958ac50d3a2b0c453808f0aa2162c19e986b12fe280c1db8ee5914e151c6ac80df251a129c2048ef68b171544453808f1e1e162c752c8a70a8e1a6409a9181030600f401d94a31c6b2034405876f0f9934ae05d89a11586023c56288a70b86171c2a88d2b0b172b54627986b0676162c5604d2b9a522f543ca991e989f154434e897f14060ede1db8ac09343268455f432b8656313a4d0cacb0176023c56188a7109e16b4424881f15aa3d0456249159f8a29ba05dc0bb15a5156e2da85c933a502ee565869d1342156c05d833b15864f8c04789152a3e548489f8e34922b2afc34e8ac32c3a2b3c1c38a5514ae296452d875313f227bc466907f263102ee565869d1586268405d808f122a34ac71acacf29722b0248ac9a11586587452a89c113f2156c48a82dd1026) (q (ReplayFast.packedGroup 6 0x12665679717160a2c045848b070c523c521e3c0bb0922018442f8b9f11460d34047869709320f1c0ec97f8878f208436e86e30d62357c2d8859b0b2e118c1e34499957e1c640ec86dd0d36126234bc0610bfe124445180bb069a42ec24c88210d2e166c2cb94892ed91a5e05d834d00c2124445190bb093253ec34b8ace892301842fa80bb069a018404785ff0c022e7c248916f115231e414292870dc61a6c40b86b1108e357c2d885c90931124603085ff069a02ec0478fc31e2e0cf469b94c9109e20642484f17b0d642eca92833f1f4a21244109247125a3c5cafe91431d5e298c4a28c1b8aa2306c58b5143b0d6491c60d8ae09e2f2d145908b3b22b63c5c57f492d962266d44968b069f8701845cf85ff069a02ec047914329924a248ae928910ca1cfc85d8ac3234e208442385b115962b3c56a95fd1f8621b4757990f28422b7a7e1ca6117e23f0a8d3d1a71cff39fc57251a7958642ec56792c9158a154456a8eaf14c627044a2856b05ba52028aec33b2dee20644245143a17602ec1a6808f159e53ec24c8821108e1a5e2d891432bfa1a5c56c8adf15c62b5c4b5c74128411a5e1a695fd10422b3c7578a6314c224147168a0d19ba112cbd78f1b0bde025c2559405337d1266c358abf21ce340c48a855112fe28bc53089bd2e8a15ac543807315790d3605d8061011e228434b812d0d5e0fba096c76b114221945cf827b172217d46d38cad05023f9423688050f760a148d3812d1f4a17240fc8847109e129440b881901a2036439d81b10bd65fda096c8a10ed621945cf83d930d617d46d38cad050220143dd880d050a0dfc55f8d0322ba1c6440b88050f2a203424c832315862a94096896b069a27044078f0c8933213c24c8236a2bb21244238341093208c40fd86b72e451a5e03085f50d2d2f96450916f0ef60fbc3588b9f050a0a047a196b310191a5e03083d9114202ec04786971b4e2f9455f4da78bfe18045cf8cb510ca0a045254be59f4a1c6234bc06107b222840478697104232b442483410bfe18045cf82d3196a292e4068fe50a911a5e03083d930d602ec450808f157e340c34b916f0ef60fbc40b8b9f108e0a0414285cd101a123c7a1469787b2228438c90e7217618045cf8cb505a621944028fe506fe0a143ca87cd056608bc1918aa5069b04b44368a6312be2514180855100e629da05dc061112a02ecb1c8061011e207c44a88470176292c42483231e22423415a83bb0d2e0f442ff8601173e17d4bec8fd30eee0dfcc46872d250e0d3419f85c9159e2a94561986b17ca5bec5494be58aa25bec54c9733152d2456aa78aac8d2f018444a93f3017701841ec881f112a3c4484682b507a2057c05d43ef8bfe1dec943434db0d62afc0d4cac3154a2b248ae8a6e8177321c85a85ef0d2e17fc30096cf099e32d400684132faa3772030c08f0176245441080610b5a211c42688a703520cecbae86af338e3e0c40e41a9922a208403085ad0b3602ec0478847114e21348a881a90d5e207402f82f5034666cc36e41a9864606a419f994683532b4cc358da716222af45758a872f3654ba030c3ef122a208405d808f00c24f8c0d488430b36165c1a695212eda570489f8f8308c6342c791434d95a6023c05d891510420fbc0d48843069a226c030833d06462f921a6c34d2fa12f9655f8ad515925f1c24ec933268a46ca1e3d6c12b8106a65698061122a023c41088470b6206a452583c707de0cec24e43c7922a0f1c05d4a4b90423ab4b80908d2a321f0c52541a995a6023c05d8061122a208442385b129d64d3455f97c515a901861f78915104206a4569806110865db2030d1b9122a02ec0478821108e16d40d483ef06465bf4357834d103a2f9403097a8a373245405d8821237206a4ba99700a37306a41f780bb011e253c90d889b2371486e04780bb0352253c1f78323122a208442385b5269a5dbcb7e8ae924362c3ab7ed76f2dfa2b645828a7516120e1c1e0817912f94d364108ead211a321c3df8a4a8353245441080bb011e16c4423859b0b2e118c230972d115a5704b6086af103a017c00781a303521b7c36e84830e7e1dd4393889307764d341188ad3154a338655f8ce125c15b06cbc8f23099e4f14b60572d922a20842d8859708c202ec047884707de226cbe891b9aeea2ba45878b3915762d64b96974d23715f462cd86af0ed2207436e805f2f53068c007577587de5dd419f97f8aeeb5bf4561576faeea2c421e3c34d1abe0f1a1f7cad3157e023c05d89151f122084424976f07de22b4a7597a92f8b5f1456657c794fe5f163d396c2af532b541f7d76f122a02ec0478f870b6a2084424889b07dd0186030805f18fa119c78d576f922a208405d808f10923e1c2da8f8915865dbc456894f2eea5bf490d8ae8adfb5dd4c988a55149e296c4e08c33119a67243d396fd2d864d945385775957a2d6457597ff150d5dbe5698915104202ec047884911363e24ba9975fad5e64c2ba9c08f0d5e0d3440e8be503460bd4030805f18fa119c61356c189d21b6a165ce1d059536f62ae8dbca7eb07549fa53198dbe10cc9e0527794f629fc3148c0e922b2454569494fad82253a695c5c72945245655f80bb1a56245498c97532632023c4538ea529d65a9455f801f2eb62b545628ac30aa249dabadc1db06764fd411b823305a2) (ReplayFast.packedGroup 6 0x24a7e53d986664f62721c7791c85556e35a985aaa9f0ce4b3d554d8aa6179202ac2e300a94b263e792c8aa33208ca8c48c78bf6231aaa1c8a527363d3a8b0c32722c154ee19296faaa5f585cbea44878b56121aa92c10f2ae53a1e1e78e86aa43205cc3e50cf8aa2433a89ac327226953f6b0381169a3f116c68f4da78bea369a81ec2eb207953ae49f96a2a9c300bcaf5526f85d649ba0f8c6a903e1525e35799628fe319743f85489912e56aa6d9c02f1b6552062b297a6a87f2084bd7543d85e25d429ffc6a52d314f5632c95c2a74f0b7ca7040558aae01521c8c02b072136663e18d98a63b0bb4b1252fd904658f2967c8172d394a8e27a95e4a48f151caa1503b8d6e40ea8a8c64522a11ca63598728a437135ca4b5211807e56528dcc4d725f946ce2bc93fea34f102c9d3517d85124f528b6cb9511ae2dc40f888b2a2bb0b7c9518e7aa28741cc216511d8eae00044148a49119a291c4f78a3d1a32291475f8a3f188a46443158fcd22da0ef416087e10ce60fc286ac3bf02e232a222bc829147e32fc6cd81b30652292446684e1148e27bc5228bbf196e0b7c1c08c0300ea01b451e8d8308ae2c5c85e8b1911e6396c5c98555267e22dc4c88b71080214a433a4457abf60cbc0dd87552272235c3cf8457116542f63b890bca163355452488cd148a2efc51f832907022c247b68e5b1726116cb88509582e219ccc034f218c5639fe0b8867683e31e840f886ea9b071e8499e86ea98371e7c5b8491380c22b4247fc06d0aa241c4afd81bb1b0600a446b89ad12250f1e1e1931c869b15746aa8a3f197e366c52488cd196e0e0416f8329223a57ec0dd8dbd11e22524cc9807885fb1da4ac8420794aa02eec35894480c3023c03080bb069a0f1c2fa88ff1042306cad18f1b20224254bb685b51086218442f8f2121622b241038ad914e22b5c570800f02f2109c29882ef05f9081e03080bb078e023c1a685f518363c6c47f8821212a5db45cf90b1159239fc2da8d0321aa2084bb685b5040d0bf6a7e8cc8840f023c3ce8eaf14c6299c5348e2d13de2334103915d14f9081e3ce8eaf14ce27bc5328ebf14c638b44cd89f904c2175c34e914319ba109c2988bf71c62114c23d87e10c5e081c17e50d5960a29d47cd879d02f219f46668eaea1630d345675095904216c42cd884d2b824f8c27183b50951306e0478061069a0f1c2fa88ff104202ec60d976d190216d4a7d8e7f2162425456c8adf14e22a9c86a8ad6a2ab01cc2138cc8a1d70f043ce853110da43ac5338a6d225f27bc74a4f218d6a132cb26881d0c023c82875c79d0d3a50843aa87572aea21b267dd90f15e633ec5545095869a01841e3808f0bea02ec47f882118365db42da8e7f21623204a7d8719173e07f4130986b0f3a1a747578a6314d227e44e08e2d128a233466b8ac3212a109c5fb86c1031a1d546dd92cea12b2bcc55491d314e5306e41085f50b62166c2cb884d108e570423084e30986306c1da913f01a20d041128f4b173e218442f98d70516003c399805f1039306e41086af0ee244b440e805f03460bd247fc34d00c20f1c05d8e7f11fe023c640917d18363f0e78a80c1160e5b4c8758af49837306c55b4c818d5e1dc436d953b0db923fe1e38061011e23fcad19095011e01841e388ff1e3611bc73f80bb069a320455f8f3f958a1e747e14c81966a2b94585971516362a04b788b3f0d3a05e48148a6314ce270468e894513de41c42c182e505ce19ec79f8459116e50f247fce7f017601841e3834d011e23fc48a8c292ff124568588c810f3a2452640cad915be2b6cb898a71154e18a44df49158ee21abc36d841721ce3abc6818a63122a27045528c8114dd23fe23780bb00c20f1c1a6808f225e30a4c1788ff1de144be73f80bb069a53ecc358abf1a06439cba2891522aa298a858c69715c9425619e85c9109a2e7c430885f10320c6c18c807f04f20744c074f1b8d5e1dc461b86dc9cff02ec56a4c29867e1724426881718521dc4aa686dc98530cfc2e4884d102e006c7d285ff0c022e7c430885f2eee635cb14943f09520ed439d419d87823abc0ce8e2881ab2c845a68b3b16a62bfc3cb86a508aa3eb429897a5242238b4313862b144a035416482c119e11246410859b2ab63c6a1e3c0610922228c1a680bb011e2e7c430885f078e44bc19e91491cfe077461486dc9cff0cf456a909515be2b6cb898ae31cfe18a460781d705ba0c6284ac33d15aa57f47578a631586270484a85c9109a42c43fd512f878e1244030885f10c22e7c2ff88a3069a023c89781dd0dba1b8c40d86b12dee0c6418f8443003a210c1ae85ef09c63c8c28a84a6a25f0f1c248806111460d3405d808f225e2afc56a95fd1a062b3c5618eaf14c638b44fc91a71d5e29a44668a6713de298c716915d14dd469e5988b332412450a8aec82102f2589c33e853122862a6457a85b11885450e4108cdd0896165c2d88ac0a25f228c56a8abf2bfa2b147e1ceaf14ce27bc56486291e2f19dc0bc8a6e9e2b030458b4c1b95ca0b7c923492d85be0f04757912f12291a5e1e0969489332c845438ee515790f1e0308b9f0922217c2ff88a3069a02ec04783c709325fe419f81d90dba1b8c40b86b1127e110a24cd525067e452456a8abf2bfa549419f90bb30d63abc5318945159e126400d8c1b1259)))) (q (q (ReplayFast.packedGroup 6 0x289451589f9128a27bc6dc86c305ce43dc9c64bdd8676212438295e52bd50e36030881f017618741c642cb988a31c4165897e92df15444998a5514b2270468e894513de380c6f791db05ce0b9487b8677116605e44788076871b2b4c1c6896f162a2bbc58d98611cba38c24b7cac9129f2b3c7138ac0871b253c5528ac515922b3c1c6833d127e2b2c3a9961d070e35e452a8a5914b6329c21489ef119a4c2a4a7cac50aa24ddc65085c915920e3653792b3126502ee030861d071a244c1ec8abd155a42fc2a880ba92271874afb8ad28dcb2af4bf48ab0871b0e341ec8aa4871b018432f865d071a244c3728f3d284d1b96030889b103e457437f884906462b4c32e865f1136207c37280d500811b961dd965507a20a9c372873f1009244e44d881f12262b4c4a787b7111a0f4415382ad23621cfcce2494f959a35f456049139136207c8ae86ff10920c8c48987b7111a0eec1e882a7100a1cfc56986e5a5c2296c46686e492272b4c35d881f06c6296c02088cd01aa0eec372cbdd15910e36aaf93771575081ea028db9096903ee56880c192261874060864b0c8e192410380fb00821a743528ae115c617d45748aeb15b20bdc1c68ae50f3a1a0e43588c514c10e364b7868281f717d407d412d968a1dc45a640fb8bae18743388649025a203c34d864705ee1a74352838d0d0603ec814922718b6298c37d8d1d0dca2c7c89e8afc8dcb40a45308c7125c21cfc36d97ab32b62d1c58c8ea715ed03ee0968b2116a62d6457f913d01f65f9c4e546838d06316c379894f2dfe2c643728af698b75f5c58b8af50dcb21bc608913c8d072d145a686f3129d0e3634e861d0c9204b4408869b0c8e192c62d8ad52052489c531868312be1c142e1884f1f4a0c8c3728ac515a60e346fed14d14dd1b965a1838d0dc9316e352869d18b60fa46a8873f0ed2552c5a54d51925a010262dc041168a2d344b7c76912591ebe38094a2840f244c06086490c8e192c30e896f15b65c4c0208aeb15b2175c2fa828d040e2b5c22a913d0f5e347c4e58d1d05c20b8c6228a63240221bc6f283c511da2dc44d688b709721064203420785ee081c572879d10d602ee05d8a62840f2ba417b892d0e7e081c5bc496f818217d44b74bffa832211a51cc341109d25be48980c10c921874096896f13f72c8482c8b1e92df15444b78ad4925b229c37f85471aa11b966bf8a7c8c830b44320412d9622416458740c1922604b406044998f3a2a02096cabf125a404c352869d0d36187417b812d202a1c6424c86e5162e2c6458f86fb0d2f1dc485e939f0e6d126649682f7025a1c6440789fb0d4a1a7440886970932056c51c86fb1902566c5a64a39968a3f0c59f449985ee1c6424c94fb0df6245477292768d2f0bdc38c880f13f61a7430e8a3902b6340c34b8b3521062cea34bc69d101e1a5c5ac8d2115f928e640882f7290e4c5c34b8fc4825b24b4352869d1022203c17b8a3917ca42ecc178701025928e617b89fb0e321c0451c815b17fe253c8c68e7b16952ffe5a18b45203e2cc251cc2f729f63bf46fe49fb95b22c045828b110e32439c1e0815b1a422bb2496c65f0cba24b444a881f0d4a1a6c02083e9159a277e3b887c32e7e2232496cac30c3a2afc5628ad30d3a2b2434bc80f05ee64c48de8a551382347484d85828acf202c4fd880487d31a745654305903e316c06ac89b0f7e2232060cabf1226159c56182df13be187417b951117fe1c6434b815b01aa2bbc58d8b21162a14c43ce8f15205225bc0608381078223ec5318a6514ce1554640895f1c5a3afc4f78a391c5e1bac29698d921ee19ec1f4933f0609035634b80b30aa225bc59d8b5315fe03548518b4511f632020adc5c900361c14826866d02ca056c7d0469785ee126434b879d1259544648985671586277c30e865d0cbe5444a9d8ac492d71e5c4b5553baa76154440f8ad3112a45045678ac108aa3a743ca8797111a2b343b883d10d5e5cfaaf5cb3f17622be2a9dc81f15a6225456795eb05be01045658a8b2a76452c1dd8741111a1f0c56655eb9f4a2b24af2cacb21462b02a88cac32a222b12ac9c32714dd54467728a6ea90f2c7c7728a84a60f0cfc7bb45678ace2afa89ac6af18b71da4b9f456792262b0c30e8c5b0acd2ffe58f8bff16b1159e16f8ad52056159c5314dfdaa222ce262dc91313be2b0c6fe915d18b538ae57783811c55316e30e89df05be2b0c32e865f226a226c2ff8601173e152465a8ddd0502316a89acb1f2ef62bf26fec89b0cbe197440f8dfd103e0b7c1c09307162a010453b9219077644d2983c55107020b7c479895b1afe29ba6fec2df16722a140208381226a1efc6fe4be591421bcc5f2930707dd4ce645087012671457637f85c91e1d277e55f8ac3158a15448ae47df89de1532372d05916411906380880481f71aa435386a50aa203ec3ad82c723d6295452b8a4f1a3a3afc4b386e50b0e160c3ef95930c811f7e28584fd0fbd19060a7864113be279448688ed028e0ef471446e58dca521a07dc38105be15446918a55149e270468e896722f222ec487893d31aa051c07d814b0b090c1646b88db1166247c0368301060a0c940e355c3877e38a2acad0712aea2e54ac8c0750ad555d63ab81c317e94f462a993d0aa770e04a9d44879046121a743c4c51d0d55ce00d98a0a9fb) (ReplayFast.packedGroup 6 0x5644741501593f21c1423781fd0d3a2d3413a8741150e1b0400d85c92a093ffe73d8ace98531c1461448b58f3a1a0c3ab875505920c9434e89f9126238b4362914f19ba61448e283f7085626144c688e3116600a41e282e3072a3312341d2671c8d09965658aa5006e209c05d8895299623bc39f8e7b0bae2b241328ac484eb2704482895f22c1099656183490d0625e44f58a0f144a2b3c44a8265103e3c84a9c88b507260e5413a4daf9e121f643cb8a9a916b394c16382c1059222d454d4265912a0992696c7971a2b0b043ed4265903e5c6479082651f4a345457b42659e4234b44e18bb320fe55d46d7817904ca19f26d7ca7f116b1e5c45a87d89a5b364453f8d158f2e1f6c3ec82c7058222d2341d0bb13f227042a895910d821b0c8bc8b8884cb05e47908677209218741ca9449111d00de73d8827017600dc5568aab15622acc55d8ab707ba2af440f9145156e2ad4c0b93b52b9e099201bce7b006e4c4c3418b1f161e5afc80a8b428e3f348c6968dce806f39ec41380bb0692175c40f8037163e2ce45878b4316a2154434e99d3228a2d2cba58daf0f2e283c512912500031f6c3ec82c7058214a445a862b27723a7446f802908b225044d684b50e3e090414b80010dd6345419748b58a521e5c34e855116e2412449d898100ea4ee4ac888b5243626f438f8bfb052e2e4a7e1c0411d530f3c85f4daf9c5a257c48289c113f211bc5a18b510d3a2ce45a58daf1d52396c20b8aa122c2112c3828a850ab6490a01bc81f1cf6209c05d85d715863f0c58b8b31167e15441cb91451ffe2cf45bc8eff14aa00dc6e65145a12a41f201bcb3f167a65d452b8a591d7e28444f78f21006d41f65e590bf1b3301045f5cd9905e6043c98f40379a3a42ec5f58945006e189c170907c9f8739ec561881f159e1d4c7e19490a1cf00ec32f909b329d3f0e3a989f91c8e27049b28fc331d62a4c53b90cb8b9209b6382826c9f8727044fc85512b2245e47e150bf8076197c0869857300a003c84dc4cb01b936663e182551b321ad4265873ca12b19749a884c90f8217bc67c8c4921070dc439c49258d3a1bac492901ea0fb160c8c8928aa03f1a7468686e9224a1164215501596a2154434e8b592dea4ee474e84591d053f1634e85511d3a116c4f58a2514c64edc1e393951e2b238c8f088d69d071a744358a6313f2270492a89452aea41c49f04683a6263a0cc558f152da65a7c3414f159e2a55ea741cb1122b62d145a983970ea6217452a89f913823a0c8a28c9897d72cfc59e8fff1ae22fac8114fc38ea60cba7d5ccf9189139ee41380bb1cf63e76450958e9e7f13243dc900d17c2003a73dcaa515a62b145618e7b15aa154479f8b312da626fc6918a7d14aa29644e08d1d13de380cc0485830cea105c37f85c913413cfe78a8ac89e7b21bc43583bb0f2a412a78ac6290aa2348c52a8a4f14b2270468e9255186627bc8bc83c70cea425433b4efd8dfe3e7273dc827017638be40f8c39adce226c64395e9187134865178c0f149e3af2653c03b021a17bc2738ff119f2186c1bd81392a4a329c267800d04b5329e26596d09873226cb73974f21192f762e186f9109d27eeabd8b1691f762ac58847fb957e2a943fd88fb114622a248acc6d14c123ee030861d122a23ea4efc6fb24d92456814974314c1244e45385c30a8e213c9f1941091f701843248ad490e3170c4eb47fb8bea2b14030864933a22b0c03086490c8e192c30e8d0315aa21bc531804115a63474aa5913d0e7e24b456046e5988a31c4a378e02871b076c9fa8232854b1dc461b89e11e3508ce11b8233054a07ea196c5e7173e217cc4d43058e821e5c5d98a1120fe45ac10342d7912e30e205dc0bb15a1056e35790ca81f713ecae840bb957e02ec352869d1022203c030861d01f60b5c182815b065a2b2c47d8f1b169a6174b258a62865b018480a861d158627ec35288110d36340c1c68b3b16662ce4814832d14c1056e0308abd0dca1c646518ab511f632040ad8914860b018430e865d0cbe0c143fd88952b4622a485d47fb80c218745628ac315920e3656986a90d4e1a741c3885714aa29644e08d1d13de380c6f7913d226219d402292ef21390c1640f86a50d362ab45558ab119462ad4020828d060a2aec44a89de860b1aa4407838710ae295452c89c11a3a27bc6f791310b063c84022928a85af018430e82d7060a0f64561869d071a1bcc94e8ad2871b2d0c82c8b44860b1b945f28ca285af018432e865f0d4a0fa434d8041060a2b3205dcabf158a2b2416b80fb00c22b0c05d838d17ba15444898d030c3a21c447d8acf15aa63a46908a6314d234744668ac122ce025cb9a833d0b9246bc9fa88170ff601fc0438ca7001d1fee3fd80e7075e4a7a653cc791f0921c616b80fb00c22b0c05d838d17ba340c8098acb159e2a2c7178ca7067a21c439f93b310361adc35a8e5daf42289a438c87115a938be56a8c0d15990b5e07d8061158602ec1c68bdd122638bc19d8061202623ec0ed93f503f608bc9d282d706320a0c40d926c9c5f03ec0308ac301760e345ee8913159e56bc0ad8ca79e7e2b525eec5510c3a2af4c35907d217d244e1c6891300c10e3605d80610c3a207c1c68895158a2f745644c5b86763eaa5eecaa52b4622a45ee8acf159a2b2c54587410f2e154474e8e0708b2)) (q (ReplayFast.packedGroup 6 0x18a498f53778596298298fcacd2f062b0298bc4f10db54c2e9fc92b38efa10f47a15277a13a209c05d8001115249dc56a529d8592322293bcac90c52499e8128a6118e23b8c569509d904e02ec00088a905d61abc84e86f305fa3ffc3b492db0dba07540ee84f1304e4fdc018960307ae3f6400780832a494276000882701761abc454909ca3c30cf48b04c918d5e1dcc2618fe332b64ecc25d8c90a31b1bec19d95e2a2c30bac9fb93f9063607740438030a13b2b4c5618ac915aa2b3c2a886291d4e63a456086f928e1413e35782eb03aa095c1b987751f431dccb5448a985d622a41d38f631f42217c2ff8601173e30dc97193f9021e3fac4208c8b048e406ec3486e29f431abc1524f698dc2031c36e4e8f973e093cb6a9841025b17ac1bc400180022b1204fc2e12139000656488270176000404f812d0f2a2b0c7478ad31ed23e8432e865f00825b9c5674fa197aa2b3a7b4caa50f2e154498489c11c064d948bc84171ed21abc5664f69a61234744e0879f0f42207c7b485850b0e18ac22a928b1e1a2b040c586f91e6a43c27b4c3971e3a05c4790814d13d227cc63888cd28a62de2747cac3013e3a3c56a87b10f662a943148d231c26295452c89c11a3a27bc8bc91671e423c72747c8270176000404f8ad3025b1e545f28f63025a2d4cafe86af0ee23a3a096cf6317ca1e5435d87970f3a4b2409686af1d1f3a3c39a87372f56093c12b8ba09d1f1dc43578f630df21b6c219904e813f027c5644d21a4e6096a61cc341109124061cb8f048e3f566436d86e3050a09e439486b12685027e5528001013e298c52a882701761c7c61c48e98a6223643f0471f9ec6061e6918ad2813f2a945648ac30e3e23a468e8001030e3a3c614809e87fb1164b76409f9c5a2a2c8e282c9064a154468e89c112621aec2b4917907fa348445988bd02e223444808017013e08349c890e4985327046c84187958623a468e8e8f00022b0c38f87cf11d23da480d833f0df638b468e8ac115aa30a400d85c922ce2b3404b8dc31f42061c0f4803b2c85406e4568fa515813da64e08d9114dd3a3e89e8e838c522b52474c8e91549389622a901a9a4322cc4c2909d228614bc7478a2a91d3209c05d80011ec62b4c38f800115862b244e091791c064d947168d211d060ff4712846f11d1389635d909d238a2a2a1fec45907fa1ba2690c9c122f2207c2a887f91e6a23a62a88d1d1c5a6324560862b1a1a3da420c96228ff32704786471f9c5a34744e08ac30aa2000441380bb06921c7c3fc8e2515622adc55e8a890de62f943149167238a2aec2c18e031b9e11646f7841728e201147ff869b117e23a46904e2595921fe40008e25231a2b4a7ffc6f302b538961cb8857149e30cc61ccdcf15a91fe641380bb103e30e441380bb00021c7c56187f91382380c20b8acf103e1bcc787889b190e21247ff881b0d621acc007810f1c493ffe36f86db21e226ec3c58bcb05e2041c1be47f9904e02ec000871f15863d8c569881f1c5a27049b28e0322f22a0453584170de65b9c44d91c502b6321c53f80410d4a4ffc09e970e8e3f34744e08ac30aa200047ff871f15622adc55e8be50c52361c7018dcf1552105c53387f913de29b67088a6c8e3f3ffc0008ac30e3e2b248b0918d97ca2b3a8b0cad30df638b44e085511c06105c3fc91610d5e056ca728b52a2c3348c5278c331b9e2bfc6878b4c8ff31bec79a85c91f4a006c40b88ad09521fe436d471f95863ffc0008acf17ca2b244e08ad326ca1c7c5434fff9586000441380bb103e3d8c7ff8c3998722ada8abc04120eb197c80ac3cf111d3ffe40f86fb1c5a3ffc0598f35260e226c5a896e515f20e5c374869b1022455a7ffc9c10aa23c320cfc19f03f53b663ed8ed907e53d8e44a95c69d071d6429787d91b8b3d8c5bc4001954a00045654d8991be235c50c88b30eca0b8c60742758c521a742a88e9d08b2116c4fc89c11a3a38b4aba86c72b2a56448b3979f238a236c5b8809d117505d60ba867684cb27ac51287e1006e18bc316970511b100de5318a2513d600dc33d400180022b1201bc87307ca1f82000cac91ffe2b0c1328037104e02ec13a80010c521e749dc90a31b123f12000cdc508de00026c4ca8b064a0b2474140018692175c551832505923a0c4bc89eb144a00046c486270c5640543d08b7120ea1d543ab87d1229b5c145ca507585920c9434e85511c8e3c244fa89fd0ce628bc62883f305f237ba80ac2c9064a1a0c3f0873f0ce60fcc1f8837f07763e4483a8b9e9b130c941648e8313d607042a893b91b121e843cf90151c8e1b1caba87d1172a55e433d501593ea27fc68c89370b061b9c1044d89a7720c941648e83144a070434e85510d0644943f08e9d0eae14a422c8b9511ae234c6c4892f1396280c8a7820f22622dc404d80169b1325fc9278d889d0707042a889f9138224c44af86c7271256541078073293109d65618fff04ca09d480a8e831b8b1a742a88aff214639ec313862b1332265c65b8c4517f656546e2948f1d5540564cd8ac11cf7115475d427595863ffc73d8265006e09d456a8e838c521e747414001a59200043148e83a7723f12000ca2525924494507869d0aa22d343a0800084eb11bc7418c2903fa09d45374e839c5a1a7496486e9089640543148e2d0d3a1ba422c85511382) (q (ReplayFast.packedGroup 6 0x5bd45a591c71a3e21ac607874d0e96298c5308a671a3a28344f791670b0643dc027845911b6235c47589a303323692288c55121762cc45a28b4321724ddc6e7430595860c5c2778827017600042888e830bae2b245678acb2e962b4c2a88acd0f2e3a3477f920d14ae29642108529060a4f7e4f78f20a60b3784a3051b795322d0ccb08b3ca027404c59f509d8f2e2b32809cb311686543c57a4e8385d60e9c44a88651eb62e7ca64827d1fd64b8a288c31709de3a0c28888270176000417583a7001218045cf81d125c5144618b84ef0a223a0eba5931315a6214c5278c3315aa18a4c744511862e13bc41380bb00020bac1d385111c461ae42088e830c7e043408392e32f5a07847c6802f050e0eec432901307ae2b2401f854d213a289c0328def137a30cc56a862911954276564901327c6210c42084a72acd404e5838b0b16222c246068a909d07209c05d83730001144641380bb00020e9c18b82eb0a22043c7f5881d207a49bc13c8865106e0c62288c827017600041d3831709de0bac2888ac30c7e041c97181b32f5a07847c682870776219400785eb15920bac40e8837144e01947418def1a3626f44e1844b18662ecc20a84171196308c5a248cbabfa21ca31fc2eb207a0dec017802b2f5a529a288c82701760dce1d382eb213a5bda18bc827017600041b984351c5e0c5a21ac2eb0d6e095c8a296ab0f720104086837b260a4fda18bc001104e02ec1758435102e0e742ad901306e6209c05d800105d613bc1ec8435102e0c5c1ce91b72bfe156c30e810f07ae010493983770a2245f416a837f1012201c56186ff108218fc5138065119637ba8dbc55b05d63f64a4791b6a1af115468d455b821e3bb4a1385ee862f10d440b800106e6209c05d82eb2aa20e740878317202609542f784c32d510c5e41380bb00020bac277837307b210d440b839d021e0cec38086b50ab657fc1eb8041304e615c1bb8d5d22fa14e430e902d06fe201c56183172d020194a3743178d360c5c10d80630946025c2a8913113960b2c31fd0d71685156e41380bb00020bac1b983d9086a205c1ce810f067655449fa443580020dcc1ec84ef104e02ec1759145292210d408794530ab6207401e80a327be020ca438837289220eca3f82d50c7d521e175914528a600f408780a327be0194a4383189a37154468d5491904e02ec0008373228a0bac1ec833b2aa210d4087945327eb00f405193f527be5bdca47c065290f0dfc561946f9bde270452a9892a8a7043c1eb804106ee45f470d53f5821e0bac01e80a327be0c5c7f58fd927e94f7e087806320625492051c07f0146018a21ac827017600041b99145001e562c21a51458f760954b554435899600041b983d9104e02ec1758435007a037430e8fd906fe4fdc27889e30896160cc4a89ca886b01041eb9257005a609a1b9c373103e000441380bb09de451444a95a286e713bc41380bb00020bac1b988170d6a1adc93b88ad001e23ec0878435299e156c9ef94491dda32748098fd907ad512608782eb27ee0c4c2618063206217ba9efd68127f201942618def0bde26f430e8c3318b763a456a455baf5a07841428fea886b23ec19d8c5b1096173421a855aa4ef0e9c5cf9251a8fe003a1b9c4ef104e02ec00082eb24ee095c928837303624f7c0fc82b105663d7a9efc82701760bac8be96f68ab7156c5a15251904e02ec00084ef24ee4f7c0e681d1189249429efc25700120bac1d38f8d263a0dec083877725c661049285277904e02ec00082eb24ee5124a298319063e0cf41ae837b193a093c12a83d727be00f400787cb010655f40185453a7ee0e8c26193df001e043c62485ef26a6656aa24c82701760baca2481e12f5a0a1c142984106e9512641380bb05d60cec0eb93df001e3124c7f93f526a619b4cad8fd9284f130c9fb53f5821e0bacc2b85ef06ca130cacf53df98924ece26588c31fc64ecca8f527785d60e9cad1927706324c7e41b881ca4ef0bac84e81e1050e61047e8509d83ae2e7a277c8270176427471784ee9f7f197cca74dcd8efa3d82277d09d104e02ec00088a924ee4c7c35993f509de1be437d8fbf278a4f7c1759681063201941bf96e31b994fd6a138ac289df1acc41380bb000222a440f93c5289213bc9efc33d27e913be35986b1104e02ec175968106324fe4426807f074617345ec843d205a1b8c27793dea893043c40f82eb2dee0cec7bb83a317b2197432f888100820df415182ab045d509e98f86b3104e02ec000909d24ee22a49e281dd103e209c05d82eb021e2f6481e861d0cbe0dfc18b8063012e02bc89891af1396273c6388bbf10ae604298fc82701760004c69909ca61700b49854dcd9b9a2cd48038b392c922a5a6e6cdcd262f2d4457e94e716954c2e015878e9f7f2c2c7df8b0ea4ef207c7664c2d8d5e0bac0ea8c2ca13b209c05d80011152427493b86f3263e4c2c98b86b3278a4fd667c93e185d62f640879031207a0c4c031531785d64c5c0ea92b717cd4c5e9c8931727114e4601581dd17cd4e269fb8031020e40f2985d31f0002427493b86f3104e02ec9fa9389005e4c5c40b86b1109a1734985843d0a86076c9ef902d17b2003a9c4c2eb27ee4fe418d81dd06ba40f298bc77d262d4c7e5618ad524ee209c05d800123c21df4379909d262e1a6c40b91af1592) (ReplayFast.packedGroup 6 0x1c6456b91131519088e00088210b22088c38f85b50b625ed461785951eee0bac334881d278a45bca944f77958657f4569979733aa337caab45958b22088c000871f0b62165430e8f76a20f2cd459c8b3332ea2ac27bbd2672f69165611188ad000220842c8871f0b6230bc7bb833b0b6a33e47f891070012615c2ca8feaa20f1bec4108f97092217bc083803109ea13c437186db039e57327cbd24b278a02ac40e803b02c63e5a741c25b06f11c7e11188ad0b22000438f974b185e46645698e831042165c2cd846308c2441c94ed24b24ef55042f7510795962084a679106a3331644111871f185e22b4000882118111c7e2c88223115a000441088470df25ed438f916f8c3a4094c808a648e3f0004410884729e21be42cb859b238633e42f78107021e492c01893c51a7213d440e82f11741088e2c8800110421c7c09082230b62275a886d10d0b41275e1b98ac28447164438f80011042088c4eb861d0cb602ac2ce844b15962b548b3d5fd204a298c8a3ce2d19b5275e2cd8ca7249602ac2f7803d2a811036252840d2a251afe5998b4715ee29fc35f8a9a8c7f5ef46e942239586164438f800104462b2c1b9914715aa20848b789d7074e459c2f4863ea2df0cf44ebc9d71595451e410859708c2003c8a3910722cf0e9c8025147867a441e4eb8abd16a62a8c5a692c92cd9275eafe883f954a2b34567966d15150dce85d89d71599088e1b985910e3e000419f91490e0a208496186150446206c41f84110b2e5ac45cf85e910c2091c1bd483f90361ae40d281af107e195c32d8041173e17a4430885f2d6e49ca4ebcacb15922b3c4b58ac091532b2c5668741159d20fe2cb859b08ce029c430803f07ae0dd2111c001067e452441092c3103a20fc32d96b110be0cfc3008b9f0bd2024c0c28bcd059a60dc11180ec907f0bc400785970b36103c23280a7008217fc5cf952f10be17bc166836f32f91c7e38f88a915851c7e38f86b30d6200042d8800f0bfe18045cf8d5f2c2e31e48b78feb107e09e437148cb83b21b8a454c71f0d661ac4454859100022084007810f119618748b391470682275c88392cea28f208435886b3001e043c46586570cb6010405292cf228e450209bc1370129459e00088210b221c7c35886b3001e043c46586570cb6010437d8847228f2e7c43082471fd5441e04b8ad5204a298c4828e33954a2b249b58a6e9197165c2cd99790a2a17ba38fcac30002208440e82f305e20b744548591220e1c7c2da8e332d62451c30e95c7107e2e7c2f486dd179a06cc1dd88ca9c6716c441085ff2a5e45bc41f90f12f22110c2f78409287d1c7e88380011042207417982f105ba22a42c891670c3a5ac43008b9f0bd231e45e6871f07760a9cc1b81b311972b544658a6312be2a9453795391c651c7e00091071152208440e82f105e6459c32b860118f217fc2a6800f23321be4219871ea4d32b34567929d1515466688380011042207417982f11152459cb58861d0b2217fc5cf952f0bd2091c1bc83bb159246644658ad4a333299c4f78acf1c622b028b3c821001e165c2cd8ca70812103c05390f10bde17fc300952f1f4e06148b7884129d5441e37d90b98c022e7c63c8e8f83b21b72653c5970b36103c5d1d24b0bdd164600088210b220bac8088d0b103a403493b800f30be043c2ad8c7d0cb6010499082551fd64fdc1d184c318921ce22c8c001174621442c886b50d6e003c56a8ca71fe23bb2653c10f18fa187432d902700820dfc88345918b222e8c42880011042329c7478faba9f2003a653c2f3194d3a3e2c88ba310a23eac9d94e8395aa18747414ca7b0be043c63e8e8f021e31f46538ff11f564faa813ce6731d13fe6154823487730a241dc4e8f8cb6010412a973f1fd60a246244e8590424b12741c8532e6e293a73ec4f308912e8e0008ad3174623bc40d8ff9021e218463e837b30b23bb25d1cba311dd33262d88c098e0a211a477c8ef29952e8e4108ba310392e36213853128421d543ab8b8d04c92e8e17882f3001e217c8cc8e848b232b0c6048ba3115a00044108d0b05ba39f466488211a160bcc17886af228216d40108847001e53c4265841511864a6409a8107027217bc2c880e49cfb30245d188ad0002208468582dd260e33269348aa498132e8c45680010d5e208468582f305e232440078b3916b22d4426596bf0c36041c2f78c7d0c3a3024cad98e9260e1cfc53293751541302655d8821261e2a142d8807302f22bf42988cc9082e163420a4ba399221abc3b896171d1d04b609696d491d75eb41ba4511974637ba277c5ef062f041c30d4305a1ce0102147c1db2ded00065628001158506668918a6080030c1441380bb1c5e0a3c2778001060a0f643e78317104e02ec17583490bae2b4c2a890bb1592066419e8acb0a2254fc4298a55149e27e44e08c331c0641c46f78421009223ac5518a8700e24e2a475cdf3159914463a48acc851f13bc000830507b20c5c3a58511160a2c1c58899b516122c3c314828e8e97207c44d88628a23000418283d9062e0cec27787cf104e02ec17583490bae066685d851103322b4c4298a5513f227046f780651cfa0c7225ac4b5243630220ccc51103322ccc3a48b38833314442a890bb05ee0664813875d0ebe18a41658bb12ade272c4f483c7314e160a0ccc55116b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3976179810f0082289e7f8898393060dea2cac59b0b2e029423093c51f551646000832b0b6220840d486ff109a088c1a08f9d144e3ddc2c8861d0cae196c2ca800f15aa3e3c56945958d6a132cb5887bb26451646a8f859b04226062195cad503523e742ca85910002088c195882105d620747cb8e5d0002208409082eb103a3e744828cf923321ae40d281af18ba5aa4421884509ea13b48e3c80d10060aa416a5199882610449344f97994e397630e98ef14ce387e4f78f171591329e359952927891656000832b10420bac0d48f9d0b2a3ddc80691cb0cae196c5698ac315822b2c00780411af657fc12a873f1fd61fd6a1387388b230004111832b104206a47ce85b5067a2134379859115a64664561459185d63ddc8068e5c86572b540d48f9d06562b4c66f8ac286572b0c0d48f9d06561fd430e98ef14c231c42c847f5844606a47ce800115a616d401088210b2e166c67c91c3014a029c2f781071f4e061401880ed09ea13c41918f970de64f1436d44918c0232d2195c22303521fd456180010b2a124419590011f2d0cae5878a851c3e2aec5a18aa115fa204c19547f583521244000859510423ddc1118ad3194e195c32d87f506463e5c56147f58b6a20847bb884d109601043fa825525b62e44a2a800f014a16727cbcacb15822a2c5528591084e07041cb925d14a9329e00085b51042165c2cd8cf92386029405395ff001e17bc35a81072d59124645088ee84472b546538001104206a438082230b62310c2c68cad11421242653c001104206a438082230b62310c2c68f77195a22845698ca70c3a195c32d8f1b1f1f617c179810f00820eec156837b10de0dfc7334f1b801e02ac7c74ca79fe2166c653800f0152617c1798eed28a60ab47f5422395aa06a43808f1b044600044108f9705d60cec2c6881d238e048462e81d7039a4e2435c802d08261044048831b06fe2b4c934861d253b215cc788a4ea4d350fc2f751c7803e0bac40e9011201a471a933c8530cea1cfc291963b0081472e175900d202220742ad800ea38f003cc2f810f0ab631f432d8ccb00820b4411a4f979f2e06a28cccacb1582410c6bd50eb98e22f927cbcac300021c042c68f1b19be2b4a7bbc2f12395337e5378aa519be348a78dc8a11b4d2f964298d231d7a1d24559422395aa00040d487010b1a2f9441082230b62328451384919732187424898ee9733165c2cd8ca708c64a72513c8211ffe342c21993f0844700040d487010b1a2f9400f975b044612462488a62844706a40008595044524162cb859b23862e8a2cac8210d5e3ffc3b497ab25b66664b5885ee844706a45f28223092327045698ac314de4d94552422383522f9452a82230c3a06a45f28001104233e47f885950776615c9e28f97103a168424882f1001e17bc20481070f161b6a2cac86d22163af48e3459195a612fe6918aa4844729544f58b9883532b540d48591159212fc00e80010446018432d86570c3a2084c7497f914c6299453389f913363afc4f78acf0f3a2b0c55f83c115960f74a548ed315a6112c2ca8ac10b62167427580ab2b76359c004881d144e388c42095a28b2b449434e853123b2109c5fb98d908f619ec0ff93288b232b540d484bf003a000411180610cb6195c30e882131d229945338a691d7e27bc4668591159e24142d88f890df20c8c42388ad1e3616541e08acd09d6112c31f44eb894e1294275854c8b2b1e740208adf051a165271dc7d90a622b22482c4bf044606a4030861d31d2299475f8ac114ce27bc3ce890494d70b245454905959214c433d911302f229aa2c8cef131ee0d047c4879d0b2112fe56a80010b6a06a411180610c3a208425f97f9067a213456798e914c638b44fc8acb120a2b343a09268920b40445658cdd0d3a3dda2b1c33d229112fe00085b51042158c69c833d115a3e1ca7884be8ac7088cbfc81a98446018430e80011042158c2d88ca10e3e2b3c56a98e914c6241471681a91c7653ea0d4c2230002158c2d8882119421c7c56a8f89064606a271dcac319ba112c2ce80971c6533ee56f8b0514f62ac41c08d7e985f24740e341a9b0d62afc1e081a88e3f1c142c6c33f2291158e11180610c3a00042b1871f003e466487585630002208411180610c3a1c7c00f9199185e23ec98988ad31d2298c53089f9138231c4c158acb19f6404419d884b10921634213869d17ee38ec0d989e3001e0bbc18e80650ae1466675d976f15a663a48b7d93514c11c7e45681fd104216d49838d3926261c7c875caeb16a62d64bab8b449d771bec19d838c8ac72b24111856300c2187456a8a6f02f22afc748902899f753ec5678abf21d633ea2b1c22300c2187400088210b6a0cfc8a48ff70ac6275a5c6cb31166a2bcc9048b328ac721440fe8b8d2022158c5888b3b16a62bfc5a2869d1c6227ac4fc899b1c763aec225859d13c660622b1cac915861c448b78ae5167e2be4814869d084e298c53389f913de2fdc36090f321ee158a8b7cabf20520f0453189f915961a747698f7788961674052800f1c76278a5c6cad515921c7e5618acf0f3a2e348148a6314ca299c4cd8ebf13de1c7c5548ab3084e14c4879847b31b24ca433d471f8f3a2b2c38f8ac0971b1e7456b8aa715c21c7e34e8b8c8b2b2a3453882c91c0e589c0bc81750fc252841e290488b23) (ReplayFast.packedGroup 6 0x3eae153880a9f4f1fec00086930c96191c0b586f3114e171cb52884700823bfc99082a70d02202a77fc819102e4f3477f810717ce164ca744eff8bee49d23fdc16b00021a4c32586471f551a4e0b586f300024f3445387fb1dfe00fc1eb98571f4e1a4c2f985f723021e2c7888fe5068209dc14099cb10913e9e37988a70bee46043c582d31fc93bfe000816b0ff63bfc8098fa70be617dc8c08e8b1e213e9e34986f3279a229c1a080411472212440b88192972041c3c58be70b2626ec1ba868b2cad1a4e01086f3279a229c2e396a5108e205c40c94b9020e5a9c7d38be701ca164c4dd837526420f5c15386931015404e0008fab8de6229c695801f00820b4467185f705a21bcc3c580310c820764a0582309dff3ffc3b498fb1abd1fee3798001114e00f401d810d2972211c3fd87cd0bee1a2c3c588028ff73ffc7378d5e82d70004413816b018303043fd416b800217d4ce880010bea46040b585f70bce3bfc7cec6af049e4a6439d4f978b8e4b0c38588469bfb228c4774b9b852a2e6c36d444395020f7453e416b800217d4ce880010bea05ac2218817103237f477f4f1183ba529a77fcad3159e2b347888e8c9bfb00046fe83d733665cfa6fecc910002615cc1198270a9e003cc0281072532164c896454f899646048be96d4888700042fa99d1000217cc221816b1bfa0f5c01f8e8b230217d47c7800f0d62207416e82eb06de153c2f786fb2f560a526fec0012302110c2fa98571f1e003c358881d05ba0bac2a786fb03b20a5436e84170e7e37f4588915b16a62d3477f8b589bfb57f45678acd0d4a37f44298f1194aa38b45628fad158137f658f8b0f15fa369e2a88f268a9f2b54afe8ad328662b3c566966f0a9d32be3a18ebc86572b3c566832b1d191ff622a8cae888700042fa86af0bee460494c96d530823e3c265989682d700042fa803d021a05ac40b85ef0be646049f297ab02b21ff4ce882958dbe0a1c36d416b800217d4ce880010bea00f46d3816b052a110c1dd8ad52bfa3c42221c10d30ae02b43478168852b00042fa8da7007a00ec3e5810d027a19c46488e6f0886669c0fc8f6307760a5436ac00f05e6342a14ad00115aa1abc2eb82f104ae413c39b837b03621cfc1bf86d515a6215452a8a4f14b630cc46698e910da30fc1f59171052a487c6fe8ac29ec739bc0869857300a003a737c03b007a426a0b5c0010bea369c01e816b15aa57f473783bb1e2321b45318a611c5a31c4c0885f30bee460469188571d160244b92837f05d6077418f4e6f8bea0434c2b93c5015a05a440e869505d64c3a6d3c03d0002171c0bf816b060a00846d3992d02c60cf40728139012617cc7454da78002171c01e817f0a9604342fa9857278a171c18280210bde20747c785f72f560bac04990f1108203b2182c33f1fed05ae01e803b0f96043435785f723024a6412798412c010006000882101a21964030816b0b625f342cd844b08c61184a858895113631d402083cd17d61c34c2b8795001e0bc47c795b92e960dfc055871f0352336c5018c7110ba2b4a0d4d74b236e2cfa0b5c0011042034432c816b113647bc9a6884682d706a400080d10cb20184182882102d642544eb416b8002034432c8061060a31d40d4882100820f345f5870d2e9642ec8098795055e4ec430d84e724d2112ca2a86e9103a280c71682eb18e2289488390a52e5605ac5874c75807a2ee41e790bf2d190c1632c8821112a3c44477888f20ea54545f1851924d106a600080d10cb201844108f631f1e33e463a8da70352397418241a98002034432c80611ec633e46d396c504b606a49e28ca71fe23faa72ecd0b26a20dbc63e4da79ec619641e68beb30ae5b149e281a898eb0004068865900c220847c78f630df61634482801f18ea369c01f81fb2c86210cc3985190a3a49a26d3c65900820f34386908d28160aa4a1c4c759f1e00f487392ba9743561c55e43d99406374a195ce6f1ba506a64108f8f103a0bac0ef86dd29e22e820b5cb4316a22bf434e942081a30344030861d0352000419583d918ea05ac3798e5c82d7397437f802115aa2b046d385b5067a40ac53389ef14c231c453189c115a62b0cbf998a3084e05acb4185709cbb158c56a8da7a056299c4f78a6118e22b4c5648cadad1205e4c514c7583520cac1ec800101a2018432d86570c3a20843808c43081a0cec2d8801f071a2b548158cad18ea2982656cac3003e0e348158a6118e260ac53189f9202208cc0d98cad159240ac53389ef14c231c49334cada2a62d0a195c00101a2018430e81a9065622846568da70e025fe2195c32b2ff21036380858c86575dbca938223a2de40aa068c1a906561bfc00085b110423e7442680d105d64f8c19e881d0446103423184610b222e640908ad30d72187432d8041034a39741bf93f70a8644fc20b929d169a372c5a24e5d85d64b8c08389828b230bac40e8f77001e043c2ad865b2bc2010403183118626260a111c33d05d616c441086af0cd21ac45cc800f0cae196c087804113064fdc18892b281a30cac0d480010b62208437f884d1f3a088c1a085911cba2b4c56a80d10c3a63bc8758a6081a316c441086ff109a3e74a8f859b0b2e03442318461227e150c26784ee9cbb3e7437f85b11042165432b865b1cba3e3c00786b1086643c27c7c6b329f1)) (q (ReplayFast.packedGroup 6 0x4fdcb5482612d6e06cc5698ad521762b2c5608ac317ee27d44fe8bb31866314452b886f158a30fc2a8863d291648045c346f182d600049e6809503ce1a4c0f288a708d20ab421a965725260ab4175917d1fd63e9c9714435a28a10d42f986b527ee4d0a274cfbd100a4fdcb548feb005620e2234c00108924fdc2a286f088930bac64e8375020e043cbd692e283cf02540b58001279a1a4c0f387950f7666020f3c09503ca05ac00093cd0d26229c234861d09d20eec15882ad15a62b544378a6314c227e463881e70ff6595a0f3c03f08d61cfc42a837f2ec63fac0f38ac12e162b0a0f3c5f30892079a3c8cf9f10dd13a623480010d0213a2320c819102e09547af44e988d2187404a803f08d607940b58001279a1a4c45384e90c822b4c56a8ac1158663bc4758a628c8309542f987e51c1e5804087864089d3202c40182a3059e1f949498791077213a427983751fd6206c17890208fcb1db47ea8449020e5a843204469812a07940b58001279a1a4c453846915a61fec56a83bb2cae1cfcc588ac1158623ac3f2446988d2025401f846b03ca05ac00093cd0d26615c37897650c822b4c56a8ac1158623ac52a8be491d727e4716970b2e111bc64539181048e0b3c40482b722fa1bc2234c09502d600049e686930ff611a23f2ca6314aa2de4aa9886c83cf00ec01f89e30ede003c0f386b728791bc67d181f68c83412c4f1800e88d3229c40582cf230102560f2869302d600049e699db0c82025417584690de20f5cc2b85f30bee4fdc47594a68de31f94063803d08d61f3421a85f313c64fdc007947f230111a6000816b0d26079404a99db0c8211a42a2853f00824fdc175810d06f617dc8c097ad049e3a2c971446985d64f3445384690de20f5cc2b8b77101217cc2fb918110730a1ca5346f185d6229c01e86f102b21a642f985f72302171c4228e8b294e0744cef46f1821a0bac347d273230111a621a85f331624fdc40498fb24a20b5204ac00102d64f34ced8641114e11a434787ef07ae00f40ac87cd0d3239bc2fb85c7107202547bb9525001d1a3e234800102d64f3434981e533b6229c56983d7021a056437886990d1e46042e38283050209dc1bd900110361cdc5608ac3159635f4bef46f18d2605ac00093cd0ff51a3e00088a710121cfc5608ac31af62b2a234c00102d64f3434981e533b611a43478ad300821ee45608ac31596109cb8589fd18a260a2234c00102d64f3434981e515a62b545ed846905aa0a0c140827719fa0de45608ac30de22b2c21387492e1a295475e4469800211a429f804088d3000445388090e7e62c45608ac325260ee423483790de317ac02086f108962b343d38e63159511a67e78bd1001a010423486f097b71a4c0b5800133b62b545608ac300024f347b1810d230249cc2f782dd095642ec56687a71b4e2f6a320c1e502d600044538641189e0f5c01e810d1a9e1f347378435001e17cc8c093f728fd353e17596510a8a4fdc1bd956504fa4602627c00102d6229c32096a505d6079434993cd30ae2ddc627868f00823f943dc9293230202446d94c4f85d63ef440293f7304e1e44949828725c519060f2816b00024f344538c4f14720d0442488190c820f5c01e810d0bde460434596511c6a1f34398828106f5317658f8b0f1686551c57e4c4f83ca00840b58001279a229c2e3884715a619041dd83d7007a05fc0b180e50be617dc8c080931d1651fc7ea837f050220143ca94a52831190640c864116ef0b5413b828106e9190640c86410d1e01047f2918122fa5ad2347c03d1ec61f32320d6511f7a14fc9f393e483cb05ac00088a70e0234ac00f868f0c8e192c02082d103ca0cec42782350d0e0acc40541e582d600049e688a70e0234ac34786470c960104168801f0d26353c168864b0c8e1c049e688a70c82211c343880b101a502c5bb823105e20a1c0f2464185a21c0440c8b770c823ef4627881924ea0df412a92928d1f00040b588a70e0234ac00f868f05a2317419d965f046d31760b5868f05a200ec00088a70e021a4c9e68c5d1a9f4c8440587fb8a461fea62ec16b0d1e0b4401d803f0002229c3808d2b003e4f3462e88471a9e3bfca0582311f4f0a1c8c04eff8d16202a6a7c2d11a9e00025edcb19155a2c5c5ed8b1e9a9f1c04453868b10193176168870110322ddc3208fbd27ca313e0838031077218ea5bbc03b007e0abca05837d06ea2ddc118468f800205ac45387011a564f3434782eb0676213c62783d730ae597c62e4c4f807a460434582d31c691a3e000816b114e1c04695801f279a1a3c1eb80410bee46041698fe504fa0a1c1dc8231299a0dd2347c16b0e020004453803d0d1e1f34627868b19c7200c40582832301313e0868701279a229c42385f72302206416988050ffb09f41dc837a8d1f00040b598b10d1d1fee5628ad315862b045658aa52612115421395228d1f00040b5868f000205ac38086930ff60b4c8c047fb80020eec45388050f2a2b544538ac515862b0456587fd189d1a3e08688a70e0234ac9e69857015a05a40be92750d1e211a349c00102d6229c37986930c8e192c3fd8fa700823bfc6a79321054e0ab467188050efe5aa26a7d013020e0d743c58db3006215146a78ce2a0270bac64e837d27ee0a8c6714eff8c961bcc4538341147221243438eff2642) (ReplayFast.packedGroup 6 0x5adcaf94cf38d3633ca680c5fb103e340440e8eb500b631ec2de8d509a031a6c7118c1519e733cc5f9d09d159d079e40f8795056a0abc44786591a4217ec2e08c7b0102212c06c8065064634e442392c31a0220745f991412e961e240f380c70bf217a42a684a1089640b400682f506f20dfc0d4817d82fa21725f9c46b0e1653c42f390c7001e0bc40d18aa50dc22fcc569873f274d3406a2893c50f121c2c06395f3094200bc2a64c7b908e17ec2bd8d0118f5348615782b50f2a207c69085fb1a9e20746be85bd182a211c4258789018e5984186857a9afb1e5415a881f0bf6223c32c8d2a9af70e5c17f4d4f8f2a0ad41578d210bf6207c44786591a9e30243ca82b5055e34842fd881f111e206c8fa93c52e9635c655f8ad32d5e4b826a7d451003a4f143c48d4f0b7a13ac06388830941353e34d8cf29a43207c44786590d2617ec6908eb51a9e3544604c5bd18113546baf8ad29a9f17ec1a0884b0b7a34aeaeb8cf29a43207c7118c150d3617ec447865919e5340642394f10af533ce5698acf19df2b345648bd7144a32466b88ac0982b1be460a4c7b8f12031a62ec65d18f5313e451884697e72b945468ae315d259bc5534be5899654d25edc5ef025e5daa5e8c10d079e00ec3f282eb1fe233e474148eba2320612441c4ed0a9921c68be880690732e7c7f847ff87ae1f923fdce6710d51fdebd6837a8feb2b14c5d85828fcb34841be46f181be007236cc42715de364453946d5878a00e2347c24f0ede1cda2adc10f0ab51a260168fee8c8f092c1bd455bb2363a2a274c9832a4911260c4816883cb458c59d416ba0020792096c5ff2c2e2e7c3008777049e04b2060c16b2c2a1b6a030c0c1000219240308883079e207c44e888b17c617d422485c3108e212c37c86ff179614ec3e086990f1217dc063818301be1282224c001018219240308e2f0002030432480610bea112440f889d11161e5444191511f2e13a45e587c121765d2c62e85f30bee4604aea96cf294e06cc0eb855b13f21b0c565455b944a29547038e8d153513a6324888b0f2a2f2c3e085192e961e2462e91812d1e0e5c5bc8a5514b6257c4669593158617bc1dd837106ce0fac15c828b03663cb41834469867a2fca224c001018219240308883103e22744458bcb0a320ede2f7810f06de34021b5c50f0d310cae45387011a55073e28a849e8183000404a864500c2030441086450b5a166c93d88a72bba211c42591c30de61c048c085ef19de241406786990a7e1fdc3ff945506d62072060c001012a191403085f533a2191493d85ad10423e3c060859508c21b545cc40c18c8a17d493d844b238617dc8c08f9d15a60cac56a40958002209c04a80c0826f110c5424095800202542e18137114e1bfc2a381cf076e192c21ac1590d31073e00080950b8604dc37f88a7108e073c37f8ea50c8e192c6a8877f23010ede9908fab07ad073e1db85f30bd24f9209bc001039e04dc2248435012a00042fa8469261613a49fb878f1e2209f47f544e98be60002234c6f905d61bc440b86b3278a46bc438810f27c20e8c0ee8983203510d60008dfd08d210d42f993f70f2600aca3f8838886b0bac21a86b70d6a003c087855b0c8e192c0209321055a1fd44c1444989d204dc3448449074e6742344c4e9026e000404a85c30df217d4344868f102e1bc43f28541087a12a436c801c8fcb0bac9fb96b50f1d1bc636e86db03aa077421e93888db300042f991e08d1f0bac00091af10e23f74004810f24e64f82344cc91304d13a609b82eb000202542e1870519420cec40b884f231a228cce84137826e073c00044698d5e11a209bc0010bea04dc1dd8ad309d22b54b5c983b14c113a63578001026e11a6cd98435b08246020f3cb4316a22aec3418aa0826f000409b81cf8bea67420bed14714a904de00080950b861be40f38137003a28e40be803f0d2250420bec13703ce00042fa80950df2073c0fc817d0082191cc2b84e8839f00042fa8434826f079c00080950df211a401d80af039e0bcc0878063026e260a0e7d3c5007600fc344800f03ea073ca1e468988660a548c0454f96f22a92234c0950002079c2fa86f9086a05f4020864730ae4f14234854f039e4c2c1dc86df1f4610f488880308a9f3ccc23443b9a6160ee2234d7cf146d05f62fa86f90b86192c0869857015a05a40be92750d2a211a21ac4350d12010221ac64b1ec5079e00085f5012a1be40f3843508d20bcc087868e88d34f142a782f104a20dd41be8469020e0ee436e469385e633ca2a7d7cf21e110d637c85f5086a07e434980412282191c40b881930ae13a42fa8c910082608c32384c90a9e45f4c2b984a8d2707e437c88a3086a0104323985709d21a2626485f71f3a4602274d3c50d121a4c0b58433087a1b64274800e82d71b7c87889bb02d51a4e36d86dd086626eccca46898d121b7c36d930b0b251a26219843d27e2003c23486dd09d344443c744699376555221ac64b021a615c9e291812df20a520f3c6f90002170c00d8d2b067e228c0f3803b282a1a24c2b80b12e39079eb2181fb039e3e8c9d28236812b0004413809501810796bef8b3c82d70bc41ba4095800202540f382eb02d60abc15a83750be64fda0b5c00102d6229c34981e503ce025414693cd08d20eec15382ad09d210d437885450fee))) (q (q (ReplayFast.packedGroup 6 0x369c23581e7157e1c9e565869d175111ae2de874b011e035444d8895113a207c00e975d262a17e42a6972126a106ae06a889d1592007c3a5808f01aa226c40f81ab08d627c45be8893139a5a34357881d020217bcaf987271d1d27363a5881f01aa023c00f81ab13e22df4449846b113622748bf801f011e28041cb9593139a00fc28c95352be6002469181d903f6295c52d82311d7e233415c8da920652736047940b0f920aa44e64b7dae422df4af981d917fa1abc3ba86dc97fb057cbf092770d620a525bed72107a2332c15389cd939a08c24f8c46b01aa227444d874b011e207c4bd83410d5e2134af9857305290406357810102164a6480182f488d7035444e889b103e19a44bd86af13e24d442358c8693e31abc75a86692e4211ac4f8800e92f72b3c56686a50f2e33ba0d5c0d5113a226c567801f0e96023c40f8da712f635f444987951c1e36dc01d968d1bfa5f240d58adb15ae2df457041abb0d60e1c9708a5512be2a94ac98a4317fa01940d9857b1086590c11981ab2e4537f6005800d05ea40326dbc0d511361d2c00f8e0f103e224c0478db7064637f440f88930d9e502c00f8d07036608c415480409c1f207c449808f067636dc01d968d2c8640440fd4db79126023c6db8dfda6a214642f78e492a6936de020940b1ff135f66d383bb1afa1b3c52d88cd154a0e5c7f98a6e9afb023c19d8d210076590caf9940f03f53486b9083d1199654323a5c0d51136225444e881f0cb2197443e874b15a62d9c2e08ac91a4209b45528d7b0df234026bdcacf157e41dc5654d71810215ea5b3c08b067a36dc2e0833d16ce031c4264d21959e2b045628d711a422b0430e8acb0ea647a26b8cacf307e539c566474b81aa227444d88950c3a21f43a58d2115a6369c55f8ac914de05e48ca92e097af1d4c565497b959e2b2c3a98abf25c22b2452b8ac11d7e14c47848a8a8e97197432c80d51136225444e874b12f61bec6808bd715a534062de843f2b3a17e4a28854d093d2f5e06a889d11362254c1f8d708e97207c06a889d112a226c32c865d0e965d2cbae8d710b7a1c1442683232e962b4c85d8abf17534b8452a8d4f13f201942bd84172fd91d2e3a5897b03ce007c75d497b803a34042de86f9282217e42a6474bae965d746b881e78b7a328206ac1e7103e2ea406a430b9cee19ea0f3c81f17ae30240f380d50bf61d2c185908d1116023c1dd87c3108e21241e885b90646057c2f795f315a61c9c398872d0bfa15cc5cd83b312f60ae414581b31a0e34aebf998910ea61b3a683d86b14aa257c6bd8aa492f7341c4bb897b18e23afcbf99891305664543a98dc69a0f4c6c552430b903e035432e865f1a0e207c5eb8c7b01aa22241858d218d5e28ca185c81f17ae302406a88890cbe0f446909031103e0ab4695874b1afa0c2a6d3cf01159535f62f48a330aea206c35a97f6861717ec42585e706461ce439f830b0af601945698d518d9e353ec358a5512be3b9c5524d2b8d6e28ca3a5cbd701aa207c19d8df11096023c32e865f0e96341ec5e888c96fb1a745be4ce188aa14c49f64bd7903e03545eb8ba997d641d45d4935100812ea65f5907519c22ea44454ce18f822f2a5ebc81f17ae16e43248fb897af035440f98bf103e2f5c695808f03ce17ec5528ad301aa0eec4448d07182a2b3c565875319c134ae42388490b820d02683cd2b0b82341c4234d2b86822124683c70b29e2525a5ebcd2101aa207cc5f8d0717ae4f8c854801c9a4343fc32c99591d59341e06a881f03ce5c845eb85bd108e023c32f888907a20ab4af985f90bce28cc2a68739103651442508cf3a2fa0a1c6834bd7ae42035440f901108d62f5c3578c8793e2600a5ebc1e701aa207c38588470e96222cbec87c307a254dcbfd815f0aea556a3a5c65f11120f44156874a92af46a418587388e9757cc2f38a330aea1ce440d86c9850e1b220f3ce2f01aa34a4324962f103e1edc4468c8703ce0ab4153954923611b3e9708956861746a4367873c81ab207c06a803d007e1974643908d111617ec5f187950a261464b3285ef2be617c418583b706de0d9c1b8974b103a1d2c4678bd718f717049614bd7a23631ec2de8bd716724c5c58f4bd794025abc5bc48cf86763b3a3a5c5fb0f120b6414581a503c61ae4a67801d0e9616f4805474bae962b4c85d8ac5158234343a58a0316625cac599474b96fa2d1ca738ace8617035432e881f190e4fca06ac81f01aa0c2c3e495e911150c2e06a881f22ae1d2c18585c11e1e17ec06a95e9119d1d2e8f790fe8617035440f915701aa207c0f3830b0e962f5c186c3d11112057c2f795a924ed0c2e06a81e7103e0c34379884906820c2c5ebd5e9111d0c2e1e8888906150c3606a81e70f2a17ecb17998883cf207c5ea888d0cbe0f4206ac5f103ce58bc40f8f250f7e61cc06a82a70ace1bcc5ea861d0bf62b4c14685f90a92595c39f90bb06c6295452c89f91a3a38b44f78ac515960c3456086c1083611545648acd19b2361c3d494b70aba162433b88bb0282239a186cbd714a9079e40f81e7111a61cc1e685fb061a17044258d3918f60c8cc358aa500ca2b4c1cb930c861b207c679881d1a4216f4423884b18f61c1418683409a4317ec680cbf31a5533ce1e68d010bf6207c9e2878919e616f4423884b18f61c141a08313062a) (ReplayFast.packedGroup 6 0x1f0c3f68beb0bf622c44458891102e5cfc39f99ab222d2e8e39f8829147e32dc99d8aca8fdb01bc32e86490fda1edc00a82530bfa57cc2fc85e71faa152442cc73904ee201a3f6c01515a2192430e85fb0fda2b046958829147e31c4bd18e3732491fb632f865d1b3201ba2c9cbeb175514ae0eb823080df17c40378385802a2b42037c593104621645d1976d0b52023c03795f304c217ec00a8c750f9e3c444118b3915fa2d2c5748a850d4a0cd441881791c4229145238a49177e241c4f788cd0cfa13f42958ee70dd21e543d5870d07760fb41f88385172a252c3f68b709dcf112c239910c98eb22c4b804ba38b2601bc17594e30bf24fdc41185fb2be6216400a8ba304a631d4a0e9677120a15d4963831b03ae0d1a752c5310f2e38dc29691d91cb62e4c33e8b950522114c0a28b7080df17ec2c988230afa57cc130885910ce175c752976d0b52634459c8afd15762ba4542838105be0ca46c581791c42300c5238a4900de27bc466867d09c213f429594690c853a9600a85fb0b26208c2fc95f310b22e8c12991171dce31d6ca18f8f1d9e003c358843905292e8e411801511623c7c63a888f2a2a2f8cbf185190b4216a45d145939d4a21642c9808f002a633488b8f119a8e3c2eaf9836310ae4e440ee86b30d620dfcb9d4ea58bf6164c6dbd8d116722c7c57e8b4b15762ba43528d5508aa28fc5228a49177e233468786ef0f563a922c9c5f92be617f400a85930ae615e46db82eb27ee36cc4f892c706360f3cb5381d7030a0084c854db78b2600542fd85f92be621646db82531b46650c21c8e771dff003c767c10f0ab659ac2f7850d100e09dc1408fea8b2700542fd85f92be617f46db82531d9e0f341e7859327ee3bfcca1991d0dc53bfe77f882d2e8e0c8c9e94eff84c228fc5228a4718e22efc4f78ad3159a215c6c2885307362c5c57a8b3100821d3c7908d0f09ee667a2c9c01504a6368cca182950dc61ac42c982791fd64f0a767c01504a62164c2b8ecf05d64fdc6d983750116091c13c82770496007ca14960a9d9f2d744168ecf102e0a546d14ee796ba20b48758a3e9d9f224c3ca8ecf052a3e3cae64ecf948a2efc51f8c71326e5bcc58c8af71d562cf273bc6b303a61b726dbc01531992ed60b888d890b3192432e85f90a9257cc73b85fb002a196432f82531b6e010457d8b1d16922d543df82cf176a11543528567100e2b9c1c388810e7e09f442c82b71e1629526dbce77002a094c324865d0bf21524af982610bfa17ec32c861d17560a343df82cf176a201c3c58db710512ed6324865d0f7e0f345da4ea58f5248fa6d5cb4117fa11545a486a516aa2ae41148b79330e295420d89f91a3a38b493594431b0e1bbc0c6855d1b553a3e4c18baa84a30bc402082511d172f2c1ba4e838672578a73bc0151ccf1964c664e63905228fc5248c71119a5a24c988b3915d2474455d4e4996862aec96b8aa09c5f042c93b4e0fa0aa300a6dbca3f148e31c44f7982b06c62ce458f86770cea3c840bb8da98a56438a6beccbf18e20d8c6bdd7671685353e9708ae1151a530c5534d2b96a22ce471b8afc9a031d049a04cef810a27c25e2cad3178a5d8a64cc3cd25a2003a648cab1156e371c5544c878bf622c262ec549100d2ff65a48b410e922d525dad5f30bf217a412382cf0a9221c41bc4ba9a442287a5b3d5c1099e49dc016952c940305dc1f649f185d64b1c1d1827906f525ee0bc8a7c8e97002c179810f329e02bc235c57500c506a64f8941482fb49f427540d58af628cc04095a4802b035444a8ad3002a035444d8895103e1d2c32c85a72c6631d4225897b08d62e645d6859508c22d9c1368fed00825d2c00781a9079a0944178870d06ea1e541bf817c88d700543a5865901aa225444d8c7512f6169c44e881f120a2d9c7f6846b1f1e0c149e2800f103a10e416e932b00ca2a941cb9539261925ee40f8beb1eee2802235d74b159e2b245608aa5159a14c41cb846a8e97005406a889b113a1d2c4bd85bd0df210fcace8d010cba4f1408785ef09c6073a500c9cd008120fe2e083048e9725ec00a80d51136225440f874b0b7a28045b3826d107d06a6bb181a8907f2b3c565909d107d280609085bd1402598420b8aa5159665ec5664a01ae96079c5008ace96fb27e464c4a0195962a2c56687972e56288c70349cd8cba1f0426491930bde1ad4bdf497b81aa225400a881f113a226c4bd874b9eee27345f5874b00821ad43e0919293e304d40c249cd807a439a3a5cbeb1f7e003c020810f18b911ae3cb8f64835706ec6de401581aa226c44a881f0e96023c0d585c116ce213419f8aa515a600546588bb501964cac21f8d7a802b2afc0d5874b011e207c2e0884d067e035444e889b112a2d9c5528ad3159202cc6bd89cd159e11ac3578ac10a620054562446b959a65d452b8ebf192106ae3a5808f01aa226c44a889d103e06ac2d38cb1176a57045cc872708d62b4a393c6af2b3911ae40f85a7109a0c8c23581e71a5629546a789f900ca15ec20b87272a624cec5704727959e2f5c393446b89c6207c426801d068244fc7c18417103a1a6c5678d79159506ae06a889515a606ac23589cd8b7a1d2c04780d51136227440f843f1a0256742fc857b007a5c8435793c52e5e59ac449446b81aa226c3a5808f103e06ac2de884d0646)) (q (ReplayFast.packedGroup 6 0x197c32e98bd086210fc20b8ad1001e2e8cbfa40d5870a01bc00a80d52be617e42fd828304ce084400582ef010a15ec2d28a33011e3cb43648d9f1f3e1f045ed4f9f8a9a11b47cf4d9f83ae43d4bdb4a3397d62734a92421185060e140378a33104608449ac4a3380de0a0c133838501aa17ec2fc95f3002a28cc0478e8f1e5a15346cf87951f86127c2ba8fb89f87112c6a88b4f16822d54783c7530d3a3c1a7dccf2d13c6128c7cf800f03ae1adc176824d063a084c0d84d9fabe617f4c73800f08da1adc17681d1049a127c5ce8d9e946717ec1c28beb14653a6e2df8d7085070e1406a95f30506023c79680150bf60a0cc548ad085070e1406a82831a553a3e01e84c92a6935464148a45177e6542519c38508d727347e14283870a17ec2fc95f300de005401f803b17d61f0c2a6808f292e28cc141800b1e3e205c40c882313aa02bc23685eb08d6127a141c385007e00ec5f58a33011e1f0c037801517ca598400785a52fea11b414382831f3e07d41a2822e9467023c03785bf0af6127c254808101922f94740846c89172b2ca7b8ad081ab197432f848b0bf2153406a804100de099c1c285e71aa257cc32e86590f86626c519917d050e1ad4a2897b71d1d3546af985fd0d5e525c94c91270f86436206ac0d5002a17ec2f385e92be6122c32c838517561f0cc4d8a330e7e206c35a86b7001e40c4031806515a65dfc6a840d5870a01bc2df8bab0f8628cc35b80d49d1f0e1403780151f3e2eac00782490d6e0bb49324e8b8dfa58aa2c9ccbf0b2528de526973c8b2761ac5ae8aa5157e5104569448b8b260e162f8801515a20e142fd992887f714542079276870b0fec24583852a660bacaf983a3091a1d2c51b804090bb07549eb4385870a17ec8c1474b879a18ea245c01515a20fec245806f087e57cc3a5857b10ba28dc08780810bde138c28a849f09421bf400e485da22e60fc42e4b6f8dc206cc629485d8e96122c03791172be62dbc40c859f091a1bf482b8bcb147e31c442e837f06ea091c0204b6f87f6156c245806f087e445caf98f8f001e1ac414a86fd16de415a3a5c3fb091601bc21f85fb2be600543a58a371d363a3c39f88171032339437086fd13760a14745474b80de16942df80090e9528de01f806f087e4f1451b829503a6092c17896da9d3735cc88b4e8f9e3e5454b22448b89160e12246c3cf021a49ca245c5fb15a617ec956441d9a4e32ac7de43fb870a01bc1fd843f0c3a17ec20e8267091620a451f8c71324e5a247108b38891717a4af982eb07463a3a20ec48b0bf61072245d5f300de0fec21f865f0cba123402083cd048e1a4cb3085e72be601bc21f83cd278a3efc14a848b218d12361fd865f0cba0104037843f0b7e15ec04085e70cbe196400a83cd278a3efcace90c70dfa123472681a887f70e1432f865d008217ec1fd84171fba351262bd3f704a10fee1fd8c57051a01bc2fd974b0f2a196430e856504ce20a451f8a45148e31c475f8bbf13de214c7ee8fb916a22ce458f8b43150a407c33b845b21a10fee62b82af00de17ec44487950cb211bc2b28e9b08620fec7dfc5e92be6678c64c4e9ba17617ec237856507f6179c2f495f30d2647d4cf1881b16ba003c4158415148a112c74d4fbd96ba20aa643c5012371315e32f865d00823ef42fd85e90cb201bc6438fbf05de0214031903104ce576c20b832318ae3f76ba58fdc9f7f17ec7de974b2be601bc7df8417086215e400782ed03a20c74191882b147e3f7665b8c7110a65ca27dfc5fb1f7a5d2c30e806f04ce20a451f8c7110a667b27dec65f0cba01042fd865900de321c237856507f75d2c4148a3f18e2214c5748abb05be0fea7dcca3f148a31c45df88532425321e2f485f9002a0f3464393e5111906ae34f81ab11e53eae51f8cb72fd93e9e0d98ded159506be0d7881c98bb136c33a4bc98cea2ce21fdd0bb105228fc4bf8b4b16a22ce458f8c5d0aba14bc4149755147e31c44bf83fb08562614bce8bc91686598c55d4d4f98e2353a7cfc70927b931d63cb8b3e98bb2d445a187971a011fb65648df714dd01be00a8ad10be201bc00a8c750f6e094c7d387ed007a17f4af985f91faa12b42a4880704ee0a0413f8b912e751fb67d38c751f3e01bc3db87ed0bfa57cc7ea8c5d17b712b401f84c917b6003c39c9035010a4e7cc3f4fa79f4e31d47cf98d098bb31d400a825300de17f4af98fd5008201bc3db87ed18ba224c40b988e98bb0a9c2fe85f91faa31727d3c06f0fda31d485a8ad29f3f01bc3f687b72be6273434788171796224a788c1dd224d3be65f58d2b939a17ec7e14c758fda01bc00a8c751e22023c69588232eda17ec4148a4713de3e9c7cf95f30ae665a43ca8f2d1df22be476a8af49df320a451f8c71007a291475f89331df13e9e3f688230bf65db42d48a8516722bf474b8b509f3f01bc2fd8015008222c4a8c4d2b9a5601bc3f68f11011e445c7cf86af31b6105cc8e86de9f47042c2f74f9f959e3b545654f2d8d5e0a52788cd2b18ea01bcaf983a3005e0bacc1183cf008227363e084c917c2273277ccadf15ca14c43ec873f2a621abc41186db0dba538c67a8439034659fc0074e37a8aa33d436d4d2b9a5617ec6cccb5d1df134ae03785fb1a561f0483e4d2b802a01bc3f685fb11623c7c448881723262f2a63ac01500de) (q (ReplayFast.packedGroup 6 0x17e403780dd086215e4c0080150146094c088853d2e42224c40c86c933ba201a088c0e701aa57cc2fc806f01ba10c42bc9801002a028c1299277022200ecbf0810b02aa003c44994bf05da0744a90825d063d04462188b6724ee15e4af985fd030a3bac02093a90d920b3c249880681bb57cc2fe80d5002a028c12980dd0f160e1206ec0150bf6037403780d504ce0bd206ec06f01aa099c2fc95f3002a028c12985fb05d64fdc246874b00821ef417593f70e96010429e80dd258e1b2413f880681bb15d4254801d05a6201c39f94d52e91035606e806f022210fc0e781110ae617f406e857900de10c421f80e7002a028c12985fb01aa006c0d8803d0a7a084ccdc84a6836349dc5b3821302aa4ea206ec11101ce028c0d898810f7e1ef406e41b180de044421d80150146039c12985fd2be615e415b81b104260054037843f068906c605185fb00de06c41e68041175a5a9c05882f30ffa3b3a0d8d8570e1a02c2088c11101ce005403780a304a617f4af981b10f1639dc14a86e30d6209fc00781d30f7a14f440341d39c5e01020d8c1b103a6073a108cb3715722b9c5aa8a83306a4d148e841cf8bf6005417a41b1abe617f400a806f0146094c0d8878b1cee0a5474d95cc836301bc2df81d30222039c00a80a304a617ec0e787bd01aa06c400d84a90fe60844186888e8423028caf980150bf6074c06a82d30222094c4118210839f01bc0e9811101ce005405182530bf6073c01e80d50362006c11a815f07f70fec2f74235814657cc00a85fb03a60354169811104a61c34108c46d001a07ec11a8ad106462b4c6398362839f01bc2df80a30082073c74d953483a7039c1088015014601bc12999430dc63394af985f903a61ac477f43458bf62b44ba38a3f18e22f14c4c4211802a17ec10842b7821a0f3c9f288928423368c56841cf8a7a073a088c015014617ec073806f04a600fc01d85fd2be60844088800b32f249dcb97821305ea1e2c37181b303b240045698d073261084e0c285bf0425044610885f90bfa00ec01f80e7002a028c1299535099e104c5cd801500de028c129803b01ce0844a9a85fd02220fec2fd80d505ea06c62df924281ab03540d84211814657cc16780e70f7e005403782530bf60f341238893056e205c40c81e9052a1d2c1bf917d100e148c1089899166e2ae45aa8bfd256a2a0a108c5bf15a22d74b1f801b094a4dbc56541b197fa122a073c1b101ce02141778015014601bc108843f0cba197c02087bf04a657cc16786c9100a21e47118eb481cf005403781b10cba197c02082110012002c64c843f0c3a17ec1a285fd253e028c2fd81b10012197432f804100163264af982cf042215e42b9806f087e105c3df8659002a094c85d86b901ce017c40e887910162014249873f282a0c8c4e68ad081cf10ec01882cf087e4ea40739573092e124c191880721761cfc2458e4908d620aa245cab915ce2d048a58a9e88d7353c51f42118362028c03782110dea11ac17780852be61b241c2446b802a01bc0d8821101461bd432e865f00821efc00580090c3a17ec2fe95f319321e2c16786e3100e0764291846b20ae28fc5238c7113de64c45e4446b966e2ae457391bd16a9084632e865f03620104004800b193218742fd806f002a3a6c1a241b18cbe1974020806f042210ec218843f0362197c32e86590c3a028c2fd80150f7e003c1768c570af217f4af982cf0d92031c403929f2012124c9d48344870b077437142119452028c0378211278a1e2c7594345b3de2b42108c1b100de099c00a85fb04210bd65658ad12e8e28fc6388acd15a6390455f421195a2535cba341b18cbe1974020806f036210c421f8015014617ec32c800f0bfa57cc2f4857905064a7c108834505ea35f451f974885eb0b3c38181f5039608ba141c3cd33c508462df900901ce4ea400d834283632eac051806f03621bd49e282952be506c603780a3002a094c32c95f30bfa17ec32e929f04222b4416787bf036256d4ba34213aae60d0c07341b196ba61ac2df857b00ca06c406a801b094a112c816945118fe00340f482f5046220745f68887056d06c65a197630361084605195f3059e179c2f487bf0cb217ec0378015079a091c8fa8fbf20120de415b881b05ba10541bf917d03d2094c2258807090a1224b30857b01d6019419181b118fe2ae45aa8bfd148506c6559930d168503566be9066814717c41c2806f002a035421f843b1f7208440d882ef010a17ec235808f04260a0c245803d021657cc05180630ae602a40be8d9f0039122e02087c117b657ca141c06f01aa10fc21d8fb903620e1410885fb042600543e18fab1f3d084e7ee87928363005403780d5087e08447dc8431070a3f0c1098795001e57cc35b82ed049a07440d896e103d25374245421381aa3ee41088fc3070a01bc21885fb050600540208ea9001e57cccb4808f0d6e0bb4015824d03a22e7418c831f03625b842bb821302f93f0e1c2806f086210ec2fd8283087e00ec3e1800f2fea0bb4679879284233ee41c2865d0cbe0844177808500821f0c7e14fdd85120a1cbdb4fc3abe6179c36490509f7317ec00a80d5082e01bc21f838508d662727d5c8171e3d3e7ec4795f288d72fac2354ba395421d4c54e4a338ea62b4a4e6cfab10550a0e4e68e8e84230054037838501aa) (ReplayFast.packedGroup 6 0x361cc1540fb960a2c045848ad915da2c3c1c38e0b08aa20a451f8a3d195631c44b48d1923ee3d6442a98c70e2a1d44409835f245a47b2037c0e702620b5c32c828d0c3a06c40378b37163a2bec5aa913d1396347463889eb10ae3c841cc93c680df039c09882d70cb20a3430e806f162a2bbc58f8829147e291c63889ef10ae19dc1cc844c80df06c409882eb079a005407382d70cb2094c3e7865f0c3a1544099806f105a0c8c07d85e906f903ee1e682ab05465d1c61e812880df154451f8a3d148e31146388d1913de66bc037912930da380c429867518ba3d1c3a880fa826720a451f8a3d18e23464cd7986d1b0a6022098c659002a04cc05d8db70266039c12987bf0cba225c2b382d1054e486440b83ef026104ce32c861d002a2b0c0518133163a2bec5aa82290dad04ce051865902662ab415b8d5682673ef40738211026600540518ac304a628fc51e8d19046904ce40b813327890ade55688c5163d08d632c861d0aa21b94c36421181461964146861d04222c746d58afa84230054b6580a3879a028a0c2ca3f147a31c468c912930c105ae3df83cd021e1a4c64e82a327ee150c4384133802a0f3408782f32432289a098c015026204cc32c986b068606140b5821116822acc8df8a7c8423400434f82111bd22b42108ce2b155906160108659002a172c32f81a882672b9c5718ae115ae5e3c34f8df482632c3456c8b071556423c54841298042172ca0a8185025204c4099964104220dda073c01500c2039a0e9cacb154a2ea454540e795a219645628acd159e1a9432c81b10aa218744148a3d1a32161452389ef225228fc63881d30d76039c17b828d319a11bc56490f704ce2afc1e6823510f2571c13fce8d15a5099e22c87970aa220a451f8a451d7e25fc17382e511664a2c4788985013601dc8a18d4a846b197c175881d278a043c3498c8b2c09074e32c80150c3a42ec4148a3f148a291c65b8ebf177e27bc0e98b01162a2c6458d9609162e5b1c4b590f71cb634048928741084214a43ed845d058e59620e9cacd159e2b2c00a8829147a346407382f7046a28fc2a88cb72176175c6dc87411b6210840e9825d941a2afc4bf82e705ca001c4d684b52045074e1e6972b03a508d64148a45177e3afc51f8cb7160a2c245858b070e8252cc6d887971726407c70387db296e26341638922842720a452389ef147a34645228bbf1d7e28fc65b8063301266bc040912921ee36e4b7287410f2e2e4c70387db296e0b1c4a1421180be4022073cad1159e175c00a861d0cb2399c23780e70422084c11a8b1516322b6c55688290d4a0ca41c0909f147e28f4523919f0aae155465f89ef163e43dc22b86750dfa14bc8c49444846b084400a865904261544c6e861d105228f468c9129154a187468c9131051a08d457183290702116c16f8ee521aa300c0368f1c846b154435288f3157d084e5828b01155642c456c4211954a2b344148a3f18e20f34cba81d381462b4a0e7c745219106c600a8ac281cf0a344148a3d01aa039c15d8ae481cf20a452389ef148a2efc75f8a3f196e28f485d80e715562ad455893b52dde2a9c5598aad296a1bac89283fd21ee0b1ca5b946281cf20a45238a3d1a3229145df8a3f197e311465b90bb01ce2c2458c8b3d15c656341c4832907020b7c47f8c0281cf20a451e8a45177e3afc51f8cb72176039c0d88b1731722b820d8c829147e32fc6228cb7296636c49558adb1f020b7c19490fa81ab0a34567809d9052291c4f78a3d1a3229145df8ebf147e32dc85d80d515562ad455893b52dde2acc55694b50dd644941fe91f721ee116c89882c711b252dc46b809d116503564148a3d1a3228fc6228cb701aa2c2458c8b3d0712154489491312aea116c838845911ae2e1c04e924f116503564148a45177e3afc51f8cb701ce2b2c4148a4713de29145df8a3f196e36c43e28db90842035458a96091cb6340487b852911ae263c22e40d5a96606ec4148a3f196e1d046dc87c51b620d2451e8d19141a311489491311f020e245c488d7013a24e44d1913b04821e6c06a41118aa236c42108db9200e304c1038d01170214ca073cb0516022c1c19487411c8e52cc9dd87970376249206ac721190e4072051cb9f0bd22f32040cb0116163eb4576406f960a2bcc89e8b1480c72e3458240158be257cc05180d50f6e17f47ea84ad31ce020408885f90bf60054073806f001e61c4177808500c6058c449881732661cdc9cf97b681cf03540408d2a802b035400a85fb1df23664568406f81aa005403780a304a602043db95f30bfa3f54020853d09922162040c111002a01bc051825301aa17e43db85fb00762fac2fe95f31faa061407398e70722092416799190d36205c40d86af0bd6201c0078893077606c4040808500c602bc13395db082e2b4c1918ad1105628fc65b8c712fe61b140d98e1d2f6d02061d9828b036602040f141b18b4a3adc2cd847d27dd02060d885bf01023f84191981d10562ae45738b2716a906c610880af2e8e018c51f80650b2504465d580d5014657cc2f3839081cf3f54c6740dd85461cda06ac0d52be617e403780dd086215e4c0080150bf610fc17a80e701aa57cc2fc806f01ba10c42bc9801002a028c2fd857304a60444c4087bf0f7a17bcae0992314a60c8c56997fd1e15044607380d52be6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0215dca9b153a3a9454742b7879a1c343ca803f00de2fac2ad8823007642ec374844b2b920dca12ecac500ab2b4412e80552f01097600a8055007e01bc5f583cd036209743df82531126205c15b82bb0db63c8c27884ee85771e2c3be810727c90ade5f590bb0f9e15442be828d002a20a451f8a45147a291c6228c71177e34644f78c13056e2cccc868b4b167a109c2148f21253623b45c389b702ee5eea15bc551105228f468c8beb217628fc6388a45177e304c52389ef051a2b4c15b948b057618ac42b8853073253b215dd72b1661099e4148a3f188a4bac46b827304de37b212ec05504272fac4148a3f18e201bc1e688b1111e224440c82af06ea0dfcbf88829147e31c4051885716a1028e41480a3147d06ae5f381d900610156037805501fb1efc12981aa80ab03f41088055159d08463578771311e2e7a02ac0150afa06c402a80bb01fa2b2435d828d157e2b340dac551105228f468c8a4713de29145df8ebf0d4a1e5c5c1909f1cb6304c1fe83430b0a43dc13340fd959e0a3400a857d03620154037808f017603f43e18ac901f615444148a3f188a29244668a45133a00ec01f81b50c56189c55f8acb20e239ec56080e1077605ac19183332c622a2c00d8d2081c30054449827f1032138c1da84cb098611b49448235093e173c06d80e1063506d614680150afa06c405d806f159215444148a3d1a3228fc6228a4713de291475f8cb7011e160c87b844b08b62b2cc64869d20e23c845b888d9172a1d5c36089af0fc6105c54585232b0105ae0b58b7081f720a451f8a49119a28f468c8cbf159203ec31382f481f715442c180fb157d03f65678acd036200542be80550176175c4148a45177e396c22c90bb147e28f468c8cb70aa222a456586c11b72097202ac05515a1035617583a70421015606a83cd00de084c1578693278a3e343ca81b117d60d2414685d7105228fc5228a49188a2efc15d83fd065a2cd45a38ab70c56189c352971b1a1e0e2446e86e915f224442c081b501fa01548728a9c865b0f3434993c51f1a2fac5668829148a3afc5df83fd0aa228f468c8a3f0d760a343528d0f18260cb41a1c62b11da26348a19484865b343c35283fd156263844bf81b505c20b8c54b80071c0e3b144db87450a650c3629688e885772fac5668acf0afa20a452389ef17d60f345228ac921ee01bc06a82130f2a0abc34993c51d7e0a34c6681b51516381c76287471e424122109d5c7079a084a06ac1b1079a2fac2a88015051a175c85d8829147e291451e8cb7188a2efc68c82bb0f2a0abc7c680d5182604442a88b33168e2cf455a862b2b2a2dc2088d0bb105229145df8551147a34646868c1302222b3c17ac62b0aa220a451f8c45196e2dc45659595154904464148a3d1a3229145df8a3f141a32dc85d8b3502222cc215dc3cd00de2244109c8931032218410840d58afa0a34109846f01a906ae44b81ab054e1244402427f9122224c40b91ce846b138cb3a42118e962e7a0dac6fd217106ae3df8897112106162a88a3f14923114466907102d74bb4099c8d9172a0e0c1f540e7859239e2037cbab002a19640378beb0176039cbc040fb88b603ea098c77113c242f2073c1b101ce196456280150c3a1964146806f17d602ec4148a3d1a322afc52488cd147e32fc564845b01f60cb4ad140fba26261ac5ae8aa507022f0c18084e123223c72073c0150c3a19640378beb017620a451e8d190fe9028e638827e80df00540308659158a196400a80a3017618740378ac3105228fc523818513de116c6228c71051a039c11a8ad281cf5e8c59c406f8cb2005405180bb01ce0b5c5ae882d159a005430e80e70f7e196412980a30176225c16b80fb0aa201bc23787cf147e28f452389ef0d4a04cc0988d192252116c2a88cb7051a2a9487b86a511e606d45704133956223cc56f40fb8f9e2c145848f6d15b22aac6aa82df147e291c4bf89ef01f62c1c098d0f921d903ee16f83290702355451f8cbf0602366c52488cd196e28f450f87c503560d344a480fa814701bc237865901ce094c00a87cf051a1874051813116922cdc58e8b0d16aa1a942a8816b157204cc5a08d8514aa29644e08d1d13de41c489486751e42116c7c9416b963a348c52a8a591a3a38e44f78211225104c607380a300de094c32c813116322c7c6cb8aad0266632c58b4131802a039c051806f08de094c3e7861d026204cc414816b21760a3451f8a3d148e32dc6388d1913de44a4569845b056e2ccc59e90f72ee64a6cc3b42b798e23114b958b31046b522c70188571e4231741cc8b8682d72c2458798cb160d04ce0b5865f0cba4f146e6939118ae4e22098cfbd002a187407387cf014604c4037846f051a28fc51e8a47188a34644f79129226204cc70186750cee317427d853502822dfa108c2e305c23c8494541b59b721f140148b95136e60f2099cc710aa22ccc5588b3908b22de45188fc70ea21d3c17182e1171504c65828b091eda2aac5878397065235545288a3f147a292465587510e9e32fc68c88cd1eb2230446f88d711ee25440988a2f0b060b8c1708459116504c6409855d1b7a0bfc18081b500f203ee0bc94bc80df005432c80e702620b5c03780bb01f604a66a3986081f7175c00a861d0cb2039c09882d700de02ec07d8551105228fc51e8c711a32) (ReplayFast.packedGroup 6 0x1f243f987e70176023c051801502164f5463185973102025c0538b670baa58c4ba38413094628fc5238011003a31c44839689018606149369740830b0d8c0bc8b38821701bc01980551046010407d80a3111e1c343e480bb0fce023c3ca844b030a07a42308b6724ee166c08585b3001e5d1c334981c83d3112c71b8185a1763a8a031d74b00c62d445a38b3f1aee2be2031d74b105228fc5228cb718e23afc03190a50fb23a34b6440fb82c6057c1fd8c268177015403780152e9e028c020810d17a2003493b40a38066208c02a806f053a1c32019c015014600cc05d40e18992205ccaf873d1d1e002412c40338066028cbc0403380de00cc05180e10f821324b90827e81c32b14019806f0146005404780e10d5e1dc415286db16ba105c4168a3f188a380c56140e1806601bc85a80e100aa028c0d88829147a34645228bbf011e1e545648acf157e0104565814d1d564d7c09e869d158207a4374844b01f60ef483f81ef1516061419182112c61061652488cd0eae154451f8c4520e21a745228bbf07fa28f468c814d030a4bb48b6911d1bdd03ee03780330aa203ec5648829147e31145659071027a2b3c52488cd16e2239c471892904ce0adc1998234856f005454581f3056e062c197cfa3001d08d616493d907e61d5c0b5c177172903ee76389e281c3028c019805500de0384bec81b1011e11b407d86af0d2d03ee051806f011e1544019805507a24a842f7813d077642d400a8829147e291451e8a49188a23244ce8d19119a2b245678abf1596053473d907115820adc11a8b61151600440b582c923c90386019806f216a028c00a8055112609fc0478817099611b4561869710522914524899d119a2b245678abf159639ec56080e1056e03ec55283bd32a5028e019806f065e028c40b888506861324c26873c8147028c019806f06861f042648f1f0fe217bc40d810f1e7d0d0e5e5832f80660cbc40b881906861f047f4917d2afa608a1a1c0a300de00cc7b1805500810cbe051806f00660cb6449932d111d04b619687c1025a222a196c81911de2e7c43d8fd08147028c019412d89922e7c42f824f0e71028e02a806f01461f04094cbcb008239bc086980511de003c4308eed0259028e02a806f065a028c02088170992473c47740a380de015419688931116010426485ef10be420a019cad1002a00cc0518acf04a60cbc566812915865e141a18ad2869b076c37143438d4a154455f893318da365c52a8a3f154a27044a2882d2e8e37bc16e832316c23a0c03281db2d010cbe562803301462b3c129806f0362460c5698d97154a0bac19786e5147e20b4ba38e8316c10cbe00a8ca685af2b34c658aca814700cc0518acc853b4d5c3e4425da5e65572108c01b2c85081e13c825a806700cc56841b583b60ce418c4033959a2b1401981b1036a2b3c35282d716ba61ac6f441b580666394567403380662b320a6c45b04b900ce00a85d700662b145618551105228fc5228a3d196e28345df8d1915921e5c35283fd18262afc4bf82e705ca22ec4d382071b4a08f40da403380662b1204ec2c70e8e1f6a019c09d053a0e9c1758b63002a20c451f8a45177e28f468c8ac31592154452488cd1d7e311435d82f70692214443387970d4a343c1fe8c13029a4bb419780331b060844088432f906228fc6228a49119a4bb45228ebf148e27bc1a1867702e20d3214ec09d0f9e42ec1d382eb053a2d7c4548fa6853b20a451f8a45177e3afc65b87cf21760bdc3cb8b9311522b2c6f5907f1c0e1f6ca5b82c72b0902765ae806f105a29145df8a3d013a06c45648d190d763afc1a4805510ce0cbc27b8797029a2a944168a3f188a292446692ed148a3afc27b8bbf0d4a0ff414e81110e8a1d1c82f916c853b20b49ef8a46829b2e0c1fe8b93053a0d0c898814d07950d365b881110e8a4312088c7db0fb24bbc46c409d802a2b0c00a85d70f2e2b2c5ae882d148a3afc51f8cb70f9e1d0490487db0582044404e432f8f9e1f24020832d821a0f3c44985ff27c904ce979813285771d1c16287da84bb189c894421382f229ca108c7450e8e0e8207ec065266503565868b091f3634045834055802a018402a40c18016663202acad110520154a7a806f01fa2b3c15d806f007e015407e80c10f86084412e870d07760a9c0d882ad1d5a208c00a832d01aa084c42f97c109c6130c1da832f068b01bc0478ac9068a2d741a68b60868b20a4523890710460d142d98a6f194a41b45458aa5069b4a24c568b9e868b166c2548097014a00446ce8a6e865f208c00a94552eda17540528c26865b1f0c38682ad1046084401d803f0d6e5fd4ae5873f0232207480882dd16ba20ac51f8cbf196e2a94565838125be0cba15dc055157d0ade1da84e3046a55fc24f42138f86224c445885f2e7d035601d8be5001d03065678acd1052015412e8a45177e28fc506806f007e023c411803b0182396c2258d5b184e12ac7919979278a350481140c1948a2efc51f8a0d00de208c01d87971cb6112c6ad84ab280a2b2a02ac055079a03043df870d1589030610981b100de035407e83cd17d600ec01f8b5d159220b451f8a45148e311475f8bbf13de0974411870d0ab61e5415782a9056e4f147c7800f331a2e7c13083a90f0e0a2c0ec870f0182105c2b88aa500ea0aec56782f5a226)) (q (ReplayFast.packedGroup 6 0x21f443f816882e33adc2ce86610cc6017c00780410f863fea099c7c108cd04b635792990dc207740ea8bef2b5903862fd860515ba188c56f40d580361bf41c640cd84821c8a047c01515a900ce58898891689005600a806115a203340198649025a023c01f87c102660384445408f819a04b406a80330c9205c40478acf0f6e222c40b80f3230106165fa8aca81e71dbc52f880481ab033409680d501e504060ee86dc81ab00cc32488231f960354020816302be0612079c10102e200cc324808f002a175c07941859976309c2f785ab238505c6080907c825b033409681330066192401f803d0f8203841e89350826713243e080330c922f848c085ef31ce5efa096c033113e03345678033113e226483e8649011e00542eb80f3025a57042658ad3157e0e1c0b880410f861c341dd8ccb054e31b44bb8a3f21c204cc4154171814e051e8cd974682670c8c5ae9631045e0294af8412d904600cc3468cba81e71c44338886715a62b1455f98bb070e20a451f8a45147a31c45df8d1925c247ac8f991f129161cfc3a989a315961abc079881105ce0b9460988b30972116436d8417080d03ce4ee8939121625a44bf86a70d5222ccc6a8147230a03cccab4121827e046c7aa40cd819a2b42085c1d917cd03360909447159a0334090812d1aea042c0208acf0066094c29f87bd19c504b65668033113e2b3c6ba812082531e5c938410b80660f3c08690750be64f92066c0cd15a103567e582b51d5903360198649019a048406a808f10a264a43df8891054e66c440240d595a2033409080330c920f3444882af111e20641ba837f0f7e21444148a3f18e2215439f974b01aa042a090cad3020317d401940d39cb6508c50140cd95a200cc44c889f3252033443b8033113219241e69857113e460c9e299d916ba20b495e8a3e819b034c16b80cc81a70f3401986491126206406982ab06ea04048be810b902e3da2080c03301ab4604142874a81a70f340198649112620648c0874b048e34ca066c03311322b4a05dc6f50a9100ce00a80610065028e95b92e280df430c03b403380662b42031c77f100d01565df9212806701bc01980a3021603540518033104601bc02a80630f820bf478f4063806601bc411805501aa028c031870d111e1ef44584063904601bc1db8f8f098a040202ac0d5014600cc411801500aa1f042648c7d26a242545f08107021e0dc40078fd517210156019806f1046015406a80a3007a005409095c9019a1e543de806301750336019806f104601542cb8c27014600f409080ab019a034c06a870d1e3e3ab409482f1103a069418e8da28253005400784c51d0e17bc29c831680ab005406a80a309ee00cc411805500de112c28e851508ca143c3868f1f0bde0eec1298cf9020e0dbc1b381010c3613d440382b905aa07f40c590bb103a06945af882d148a29245df88cd1d461bbc1f8829f159205c4a06410180aa01bc00a800f19f2096c5ec88391fd5035606a80a30066208c037810b1cba0402085d5c51ee9040606a80a30066208c037803d002a3e3c0858c270b2e025c08080c10b6660cc9258b9f0bfe27c40f44101806601bc41180a301aa042c6138f8f178e005408080a5278a003ccec8b9f16ea2d741308417105a28fc6228ac9158615c45678b5d105a291c4f78a45177e3afc5528075159a3a94560410b9046147428a83b70e1903560518033104601bc02a80d518fa4d4409692a081ab028c019806f007a015406a95c508090356051803d0066208c03780d5142e040641180150baa241206ac0a3006603542d9998481ab01bc051803310462f1c00a89d681772c24585879701a9028e05180bb0d5e01bc02a8033104601040808ea9065a0eecbec8163184e119cb4280fb1cc502ee051806f00aa00cc411804102023aa419697d902c6309c225846701f65d1c5228bbf01761e54ca840bb802a0404019806f00aa208c02080a3065a057c2f784c30c36046475497d902c6309c23380fb2c625d1c237844b32d21f3c094810b017504a6019882300de015402080a302020cb40b18ea92fb2309c23380fb2fd65d1a085ca47147e31c4b4489ef15be2b845748cad2f2631fc94d850b053e4892080c0a300de01540198823008204a404781012fb2058c613859b173e119c23f8f2d00660154020810102c6309c225810b0f2a3542085c033104601bc02a80410202058c05181292fb2309c23380fb002a5d1c5228bbf216a2e7c130844b077604f42be88670bae042cbfd869b0dd201bc05190b5159e00cc411806f00aa010408081630b36028c09497d9184e119c07d80152e8e04f485a9631173e1de4256800f0362057c2eb88670afa0eec225826102165fec55f869b148a2efc3778ac9053e17bc3998a49119a11fc24285ff0f3e0d145b882b9159629bcbc98132821758c4ba38a47149223344f78a3f197e61acb4a8d5119f61e7c3d088ed13ca190c33a87d504b9040603780550066028c094808f1046010400a888f10be042c35790bd054a320436d881d01f610cc0d1800f0202180405484488217028c037801500661c344118055025201040c293d518c6132c04b80a7021607a6ba38a47120e38cc561418580661c343ca844b1aa1042ebfd90110e5a0cba07dc0a725d102ee7798ae0814700cc03780551046010407d870d111e) (q (ReplayFast.packedGroup 6 0xac12795ca835306a4425423788aa50da0d4c84d0e0222b20cfc7050b82006c7d2833f035200f401d94111002540c0cf82368ec304ec30c472d8ab6326c5964721a7a221aa38bc8211c891c562d3833d054e022c966470d89e20c7c95b85790c25085640c82148dcf504401e904d0daf1a6435ec13503051ab641085c30df2151c453891317ba00fc9f196510a3a129a355c4b10f521c6a1d9d17d02761ad437084f10816311c0184391887245f4370400398e231142a9885710a615a4139812509be235c460802911ee263450d86ab000601dc17c8391076625fa001c00300921af2355cc450aa615a426f896d084e10643b0839100ee0124023897f0e2e55321c8cc450ad2137c8bc839111651a5e00180472a9a48cc349c503096d1a36314861f15aa19b600a8ac68cd305dc08f83f28ccf016c561465f9dae2b5222dc45b1c4919761648531002605e433e89eb13da24c44cd8ebf1c3211e437391d88cb31e743238629101e3a9a324c6330ab23a9a323d4351a19190e93092828c37018456345e98056185a17ecac70aa605e42b982fd0c4619dc4f585e7938215a45f88aca85fb2a8c5758aff0066004c2b489c3138e3114464899d121223344f4912122e60bf4b29969b1b51175617588a1074e219465a92b7025e1fda2e7c17915aa3a448d145cb962a15445824593a2b600541a1458ba80e2b4a2c0c37b06ea057c990451387760dd42b943438a260d0c58045739a062afa2b8d04315a5156e57e8427168514e62a291c68a270d0c7b5450b94ee384458a44e395922b545698a6f093a2afa270c8a70b1513163808c42892349cca8d8376815302a4c98448da2022b22054c4e314b502962ce859702ca124202dc5a710420294621858d098a228c44a848d00b6138421f84390972492c7a8886110be076473b86dd217a003c40d80a90a16260c3ff450b95aa13beafe855b3225138605284c51ea2217c465405b8b4e20840528c430b1a131444a848d09de15ec2fd96610c1a3d44032911b0012002c02b805b30c632c440e844b2b2e187435c8e4309c113be052858d1042169c621825f098a2254451848d086210ec2858c051962112c231861d0bf619ac1ea81610a2642ec2b384ef082e2d4c5a28b4d25925132289c25f1042301423188951962228c2fd866b00761f2c0b083d50876565c218851300ca14e42b3d617332d14e6658861d04be2084602844b09c1144eaad91ce89c32b54c748a631c5a144c68184e115663b4c55b451395ca337457044e18a7263a4531895f30d61382285c5fb014a163441085a718861314246860f04be10ec2b396332b2e112c4109589249610c444a80310a2602a402f80410a1621844c183d28a27492c44a800f10c2217cc3d855d0a25142eb19844b1042562444a80090152017c020885f24e6207456a869b0d7241443ca850a8acf2254451861d02ca02ac335803f10c20f5c7708ad531d2156e53484e3919a12d65648aa514de474c55f425f8b4e12d424540a5898a123437d870504be553c7a888951146169c410855b0b3a165c05280a70c3a138c2b395fd204a299475f8ac1159e2b244548dc88acf2d4c59d8b450ace2bfa271c5fb00561ddc820866b0a2e390c27145678d3a14c45a692c90e821f645128a2b13f238b44f7901d1e8e1ba22adc02f112a228c22591c3244612142fd885f0ab6159c85d83e516a62cec5a28aff169a14c496486e90e8239aa2b3d87b2daa104400743e5a17657f477d886d159e2b345638ac111522b24311853119120f94667455d85e2191a2adc85f2386112c44a882115aa138cafe90bb0a1514b6208977c89c737f4a2c425f898a210438286fb1146225424685a71042007c271848b0bf63d44430885f119e503c0eb988b103614b4658859d0c3a146c80c844b238619ac39a803b2176097c14582b90a7213bc5a98b3b168a2bfc5a681790a621d044d544efabfa13ba29cca8714fa2a045388d031da514b62718f510b4e1c1424584c510822184c45881b03ae208400f940f119e3d2437d8895091a359c01d816503f658cc116844b2eee144e85d8ad52bfa142e2778ec301c113be77d902a89c71c1437d84b5896a12e2270c32721f512e62d38821097113162d38821181243fc4258c7b0df60cec24584b5097348f465844b58922125e01e816519ea58ca248c0ab00161834222448d8e02228487f448b904215ecb308057001632c4c84859c890b17046b8447f8eaa525223ec7791e9d11ae45690fe88b7265c68c937c88af16e4627444f83ba00c2226c1c10ea64982224c44f08a62dca203c4a50952143c441426987ee11720ffcbf50fb652dc13481ff2c9d101659a8c9316750fbe45183b790ca0ea47a743b5997e25fc927830705c622cc1ca88d687674b2c35587608723493c17087610d5a25fa1c6d17d2c590e264309296870b381c52e8eae86e30fac1f682bd02e50dbe0188c791ec10d9e1a28b0c86c7206c20a435f8cce005433643458ad60d0e2a9855116250cbe4fd8b20862f002c05842fd857a0ef48f142b78a26147c34c42ab8df216f42cf42a7811a0cf42e091aa854b0b5415182a706e90a764e18c45133a27a423d827fa65219f2133c8a304b32194129c609251108d68e18734845f159403042119032193c7a041e998ca542c93d41b1872e0b2499283ea8347) (ReplayFast.packedGroup 6 0x3a8470040bf80c2184402b88270c3a02fc5558b051606188431186250c3e2c447948b011116223c5e58ae11d0a0c24a8c879507762bb453a8b0b16123a5c4f689f31d7e233418683951fe502fe30e80610c22015c574881f1116223c15a83bb079e01045e387c116e62b241a19069017e29bc7d2930706e502fe0598b670e0a212419180731b1e271c6228179121223344f48acf017e053c7f9867d07e20e549b34b7395c23a1435f8b679e1a31144f48acf169729bc5648e9715812ba656a806109192b864108cc895bb188c7324ad98bfa018255cd46b10a52a9e2a992f50ad24804038806926692a5e12b8d3494bf48ac429423f8d4e08fa529c43f1d15290e218849e94531b7436d81dd1905289e0b188928d03357434084a094370a1c0f04a17968a2cc43118b2493f7059c79549e58eda151440149e38686219c8298acb1e7642448154901963e29dc5568a931a464d1448049e196522c6c55b8a81166a2d4430f817926c527769ad8c1126d9275e278813b0c2d27364ac8a4e81ab0ce406a49b79032212a4d7c6fd19c926ae298920c93371564793496b8082194ca8b4943a1262a92492c3b71247182c63c4913902a2a9247fcad5275e2b12477d6a501166524ad946918df21e6c21f82ab182a4f8c34884a8918b1abc3b888378db613c4943452d8fa60fca16cc2d91146104c1bf847d1e7635fc4b18c510a5a256a419c5ad189d14b62b28f3b00c214b421380730ada1afe2a98ac68a5b318457842d99146104c1bf847d1e7635fc4ad80b305ee170c29682d90ed61bfc2a38f4f14720b4c40642d99146170c35f8705108e1a7416c46bf81660bdc1a0884b103e6512296c56500c23cec6308adc8827182c7e943e5a3f62a5216cc8a308fa205c40f88210ae61814030834305b2506479d860b1e9e3f4c3bb827b0e6e1e5490e42d980c2228c23e881f0ae620843058f4f1fa60eb4a0c986b155e505c55640a382ae028a147c739173a2024209853f099906be1f4894482fb1cdc39c86090d6a133203fd29700ae01fc40f889503ce219400e84f51ea253842bc881d01221534a2884a081235c84446851f111d01fe0be807f1ea200bc04292970a9a06bc00780910632622c143801d10ca5044296900a812301fc042808d1ea200bc2a681af001e4f8c0489411082220ec40e41afa52e003498e846d003a15e4250417d80fe3d440429297007e05f4007931d003a074418c82d90bf615e4829828f10ca0a2c41b81ae851f1cfc3bc8acb15aa459c7bd98e92bfa299475f87d9159d05f602b807f011a4a5c218845f0bf6414c7a880910632622c143801d10ca129480588330a4640345678acb15924b2456a9913199e29946f08ebf0e8236ba048c43100ae4f8c252900b1082148c4328fd30e7e2b3c9648ad51cda644a03fd29700ae0c6c18f85fb0af64f8c7a8860f086253840e88841001e05f402ec03d022a67c202bc3a705d62314451889511420244004800b00ba1afc02b808511fe0c6c9cb93e31082210c017857b19de1114084961f02f9015e02e86bf077623144798091112a228c03f82eb074e248c032835d00ae260c1f2881d051e0f5c01e8fd92cfe221e2cd85b128a920d62138a7287cb2084147c3e511dd017647980910016002446288a1112a228c03f82eb074e0a3c443801d00ba24944c18c9d12261dc43578d0b2efa20d41eb86db007a05f46af492591e6221c02e8343118a228c03f889520a60e9c175828f003a0244450810300b20c6c4208843106e184c27684f10952342c56a902514c63474cb7405d80fe0e9c175828f003a221c4798091001223144518821103a342c489810300ba016418d93331082210c368861309da12a49674913874e244c81e492391e6024400488c511460bac1d39397122700bc015861291ff1afc048882111e6231444a88a305d60e9cbdb85a700b60f54bd683d706f600fc02e942e91df2c84829850b191a279a443c091074e5edc0ee8f508d7f024400482eb074e322c02c8db3272d14462ac85e087cb2b545618ac70a224d6a051c8210b35024646288a1112a228c03f82eb074e217c479939901223d4430788cf0c1a093c13c824b003a0c64386800f1082210c41b88870dc6207401e8fd908221534b1984a11596414c35f8ac901462d4c5908aff0e82539a051c3e5158a115456040918146068413c800f012204e4465831b0d624c7a048c00f012200c418d939709e2210494748c591de2314479c5fb00c123be1d3886509ea21e4175800911963f4c018926f00b25382465c02b02724e5a462c3a710ca13d443c82eb273209f47a88031014604e40d0939680ff0bac1d3833d27a60c6418d8061010e01fc43f82790062231427a8864918b0bac1d3833d0636021c9e9806100fe21fc18c81a104f22254443803b04b61ddc00786b5006200f445084c11c79221e175811313060f5c64e487f85d60e9cb108f8c89d74134275487985d60e9c4328c1718f21e1c09792b703aa40f2438cacd24122b2a42cc75310a520e657a874115ed202e7d48b0690031d3c42947fd80260f223fbc81105c20b8c45d90e511ce1ecc3754259913209623fac7710d5e440a3f9ccc31b6911f623e83b68fe3179426c88528fcf395c17f47d58df61dc41f78c808f971d5414e47938b861e4a3cdc2ab13b51e4e37f927e8edf)))) (q (q (ReplayFast.packedGroup 6 0x6bc4a38a6312a621d43d38f7c8003000440f88190d162284432813b01a200bc27382db0c1218342768803055212d402b91c70676213c56a805d11d6062401e80d70f9a51b418e405d903e208440c8057114217fc30490530ae61e5443a8a63158a34744e0833b00ae18342ff83430c12414c2738865027616142c18097089641ec02e80651bde2b0a02ec2a9063a51b40e6821b0f9a003c071805c896b228409d91c700660ec2068c0011042207c450886502760dfc10c80312512585c140857330d62034402879501a218142fa8547068650640d78a6310ea12d434e897f1406292e5608eab158912d691b8b24835f61ac0d740d1914220143ca881f0ae6208410c8a4b01a2184c82985bd109e0c8ca0c887514c629a44af88cd142a067c25a4a15b0d620de5528acb142a2a2a068c81f0bf60342000c8a110ca04ec000468b9142219409d88170003211c41b8031050220343458a4b0b7a00045b94837914204ec01786090c1a13b48e3803310c60ec210cc8a10de61dec5f08837102e2124432813b050200c427884ed1e8608648e348378ef61bcc450883697c31dec37988a1101a2f843bd86f31142203440b884710ca1a2c16d813b149600c424782851e852f866b2928697bb0b243e78c90935359b455245038a0609044a089a9007218e490d4bdb826a152a5ecc6f51b9920d6354897f032e1bba386c83514e90e0e1de83bf0706591a098c6af1b4204c43864bd19d823802484c3af12112f26209917d04cd2abe55690690c52005455e47f58fea2aba5e2c61f1c4d2f0e04391aa89d713ac2cb4bab801a1accab84ba9886e1b825cdd3db0bbd0dbe37c91af102e20645b3836f075e2cba5c6c8a304ce248c5c4c3af18f12dfe37d8df096e7437c43241df8d66077a43cc2531132248a096c8790ee2305c5fc813b0259248e49188648107020c0074b678f0e0402536c65314d9147e44a908d111a5a3428f835e96a72084cec4b2f867a3a4a574c6af0ed2436a557c6af0ee2305c09d8031050a0ecc89647f589ce13c43fa436f8df20dba536c6550081285e2dc88a717fd1c9e2de8726940f1abc36d86dd28da26ec4d3d1a70a321cda179c6af1eee342c87882f30872003a4a7c84d10961bfc456407b81860314022807a910f4dfc1819385060e0b8c1ca92a6876b0c940e0869d196e32fc72386c526fe0c0c26f842110260ed220fc8b7083e2e52421c76b10862b4a441c2eb06f5210e42187b715a9210e3ca873f077634ba3e5c7370a321cea2c8c7cb10420bac01f825513060dd415a924b10860c7c18d8f77103a16440f08a1b0d6a169c017905100c213322c8c03f05d63ddc40e859d03c2286c35a8591005e1334828484385d6260c4108059201a3ddc00747cb85d6210c18c831b2f5a0dd41bd815f0f960102421c82105d6220cbd68257063e207435a800f306601641bb88430082059c44389fa9087208401e884307ad220e410837506f62e040af924b0082210e33095191086166a3e5c82100b204ac1ae81130b4e195cade4755872e51ea38fc5830c3e2b1a189d3f7062613c42bd44998b820cf404580e8880b1a7421084291c5a154c66b879d19ba2514435819714c225b450692330bbe014c28088bb127a269c25b874119122f7c6b7826283ff55d43ab81fe86e7094c209429d95f22bf41ee8af480670184308805700662a92132ce311552432c536418d9ee6007a019c033159102fe4fc89c1128a5f745fb403380c2184402b80bf158600cc44a8ad5091a2dca019cac306e620840308611017e225445081fd067e1c7c2da8ff7080a285c019862316522bc43ce8531084e1a74a1087570eaa099414e89f9031900ce5978b5315fe00cc2a98e050a621a7478c89c503861f2a202c06115aa10145948af1164a1e7429884270d3a508401b87570eaa27e44e0818d9c5a36ec5fb818d19ad10162be98e914c627042028af91c0a2cfa202c55314c225b42ef8a6713de298c7168e3115ea1a7466e924f128a14041ff82e3140d0dce0308611017e2254450805720a60d0c4419825154a2b0c829837309322c5453d8d91137a30cc202449996fe0d2424c8a6314c2299c4e08d1d12da27bc6c891792b22380c2c192331502476c62e8f472112269404f8c0e89334ebc4df8498910701841a18611017e225482988a100ae220c55b8ab1155e2ab455e894f22e24eba4a7ca6314ce34744f785851c6219dc04b951d1551220e5b380610c2202fc430889511422b0c564894f21962064441494fa0a6253c5744b8186f60dd40af83d691070cfc382801b0b92220c01e803f07ae505477783769107220ca084ae98e22414c58a8b2115de40946668ae896cf2b0c0308611017e22541a1905311420d245648acf158e2b1456a865f134b4ee45318a6114ce270468e896d13de380c8bc91db2466177c9db84f99e4219d407c84f9134902fe5648ac300c2184402b80bf16ce2dca5bfc9bf14ed2d9e56180610c22015c05f8b6716ea0d0c3808fa52672207c56a9567158a63244628d1d33352dd65ba8ac296cf02fc030861100ae2b0c5b38b759d0a2b245b9cac7154a29bc2a989be96cf2b2456180bf00c2184402b8b671f4a29bc5528e1315892d9e56180bf15822b147138ace95d338c458d49099eb621921b9caaf164626fc53c430d95da2c0c5828b010686) (ReplayFast.packedGroup 6 0x11542a989cb140644f460585871a1a1bbc31a804f053e3c720abc7951fbd02c6045833d0b8200841538e690932055c242869501623d141778441252a34ec18e46958d2a1c5a242c499067a17047348157090a59dc05844efa35228ec77487348903185c27384f50e6a12042774c8780762e02641d2a9060d31f62f085df023a0fe45c54c73ac1a1c563078fd28d2b0cf42da87150d2a39a2631cceb05fd315e02d846a930b26144c6893911c622cc01482630c4a15848e44c4781164ae261ec5f100c130e68b28b3a984f20842d384c497ff37945ff8dd2983322b44274bff8c3a112cb194bfd95921a3456249718b6a029c4b84bf98b364a7c0724bf1a40e619a5f6c23715892fae8658f9697cf0dec4c1825a97cb3d443c393ca97c3228c4924bd5856207e25d2c001159d2e7e451889d33a12dd63278eac889b0c945bd8397089a295210fc6fb043d2ca65948a81156e312c5724b73914e244a0c1c1830d7b1af415b4b2583062b860ac854a957b25dc8eb4137826e2a1a4f1d173174a240a0c1c54b17b6060a4e2c4670a1e00f436b4913908e4c4442548a18cc21ef4756468b950a363c58745cd8b9a348a333c7c13179175607f837c8b9b1fe452a450b96622ccc3a08b3489df165c2ce8165203219ac28b8734896b003400588210b6211842cb859d02ca3c6a10fc6b32cf900ce41086fb10662b24019805b0002018437d858d031a199c10f8acf158e29bc5528ac1250a0c2667b8e96843f063402d800100c2208437d858d10663dcc2d883090d5e1dc485e86db043e51b421e959709d50c2600084ef04bd063637d858d1d760cec0c6403380b6208437d88330065097e570889515a9086e2589612834b115476f8d86800300044508d05034a2b0a000c1a50002142c5614001938a097c00087011516244c55f4219a0c2177a0d2c25f043222840d2881f0612278c10d80910d16550c55e421b84360694184881f0aca000437f8701043222849e685d50b9a0d04425421b834a0c2440f80010e02086459293cd0baa12d430e934b178e0f3c10d4b2593c60694592868a965f21947988b728d170c2412f80010e02086425a986b0c3a2f54694879521763c9c3454b2593c60694184881f04be0864450846901222af610d81cd0f2a2b2c2138569158a26f45fd8eaa93c7000437f8ac0834b000437f8ac1034a1afe4798ac6834b1afcaa186bf00ae23cc2b289e300021bfc3808219200206924f1c6bf138a015c47980010dfe228438b954320a62b544f18bb11629278e2b28e05137a30cc68c8ddf303d271610c8aca8d7f086425a8acb0002097c479870115162a9456a848d279a205455f425f91e61afc12f8ac291d729d42a98a7884bf23cc12f883d0b82000410c88a110421c5c42584b50c3a32c42cb80cb0af61834911425f9142000437f821911e61e0c5628d0504bd02962cb859d014a0594add857a907b2b143c1c559158d12d610c84b515950a3e13d8281051d12d63c18309154a000438086ff158220f425a8abe907b00043808a8b038223cc563869d0a163ce4561478384322b2c56287830a1600044798701154a2a2c55f9099158d1e0e56180010dfe2b0410c8acb00021bfc4798343084e5a44cb889bc8f032af45a28aeb102a2a8a345cb1715b62ab440a8a928a172284b0744b5954a2a2c64b8ad485fb27bc28541a594de0bf456440d7807a00ec3e640d195362a3cb838a9280bb564c552400180021e0c7a88b9f04321dac6b088a100ba03440d2803301ae12d45ba848d15a912d655289e315a9035e000876b0f063d4410c8d61034a00cc02e80d130d64ce443383090b2642ec06b41cd911a059c44541a580ba03444508849034a07348ae8340843701041af87bf17a907360d2830900021e0c7a882190e7e2b2c5618ac529a22b020d2c0010ed6086402e80d11142211c3c18f511ac2069461c85b51586559c56441a59142211c42485c90681038e57582df15790346450884710920c8c00087831ea22e7c10c876b1ac245f465a878100ae218c69b80e310ce0c24048859301a2134417682ef001e42ec16e894718a2254c5648ac515865a4438f841708960d8a071d0bb01c616c40e681a505ba4adc0d990bb1586306456541cd9586154c59182fd14f1069656a848d21760732071d0530686034416e81cc81a34adc46581a5103901760008cb502721e0c7a88b9f043245f43c0873f103220841a1805d01c6232c597831b01a212d4006801d107a111c94640e380021e0c7a88b9f104208643b58d61103e206465a8139025e45f439f821b0686414c10c90bb114200cc071986b05b7251c4a9996e80bb00043c18f51173e20841a182190ed632d43c0873f1142017416d84b59586123e56589c515810b6e00087831ea22e7c410834304321dac6b090bb103232d409c812f22fa1cfc450853d01c6086c4658b2f0636003400e883d08da129210dc8210686207c829881904360ddc1bd83bb04722b5485d881f05b6298c53089f9141a2b2c7b38ab52aa61c7216dc81f1042414cc218874843742ecc3581cd928a298cafa40e380663e94068986b01af251c6288f0c81a30cec18d405d90420d0c6b0881f20a6206409c8135025e45f473e8d5d091e124c005800d109e232ca0c805d0066278c552405da1760d0407280970162058c9f2986b0ae6)) (q (ReplayFast.packedGroup 6 0x230c1e38b86898b169c410840d098a1c0427080a8965318746584b238c46154c9c38a63138210142b44b13903e22747cb4af18b82213256ccad726fa2b6a53cc62331d10a860dd82a1249d05f620980151e9e182c13d817d2b96205c978428f802a1dac3db860b1e9e182414784128a6b10b47d78534806b154c2f085df0d2e03e401a84b693c707647a74967a1762daa400c82d147e31c4be18c588f5b522c40088d730aa1eb44364919afca659a475c7570726070c92f48c3878a3d5a3d2c7a52f951d5631796708d5718bca2b4003988a000c97a469585c601b418142a1901e204c150441fa2d21b0c36081bb083d1a2e94c8a288cbb1694ace462b8f2e5172313c8951fbd069634e81a486e30cc41b841ff804e07fa2e6c07113c505c600a81708b1b0f74ab7451f8002147a0cfc32b033d0c9e17b8e0e861b005446141b1864a06c2153d3c133d5087e006821e82130c9c3aa41038d4a1aaa04ac0150129003e081800e81270424007407d80fa003a02fc05f001d016602c800e8087010c007400b8016024a08bc00b022d044e0058112815b002c05640098012044a055c0090155090e19892c084230cc432e419b8aa6108c69e417b821e1dc43b4873f029e163409f8ad3159e2a9456a879d16f2293c61988ff158d04fe357873f0ed21dc494c8119021e053c07689010e221634108867106861bec7bf86d312d6170c2e3805d077661ac569992f10aa29545278a5b1382257c4a28967119a2afc561835b06b20fb41f58b29033604fc16082c70486250448c88df02f648046bf8aa884232b3c34a881f04222c3c5818b051602214c30f8a59061a27bc79a8e1114e908465678695103e0d0c37d821104ca214c52a8a5718e2270475f85cd01663cd42b484170dbe06cc475862716462ac45798397054e42b2313c62b0c3e189c3458af091d72c4c58a8aef0c4a1884345d20111b2371a2e6c3430ad62f045578d8f14ee2abc6c7861f14f109965968b390c3e2c7a108cacf0d2a207c13288531576084459c8b1f1e6a5d62132cacf0d2a207c1a18a551382099455d82111e6a1a2a132cac9159e29644f78695103e38c45608f350b9a099234acad310a6293c61986948b1b1dc4569810f120203b437d858d029e1cfc56c8aa50b9b214c52a89c126ca23ac2e64ad992022b0a4f0d3f11a15240607686fb029e043c94c87730ed21abc3938901104216342d3848b087212e44f0860718ad2786a7192bf02e1240607686fb0eea1dc43b48901107e170419f881f2b663062480d2990c0e03b4393814f021e1dc43b4873f15a62a944f08b7914b227bc5a5487f9d2e29ba3c1d8e914c63474c6447278df61c9a38fc06525e903b63b480ed0ee2053c367c73f02232b3c5698aa515aa1e749a38a8a81db04443b8810f01da184207dc0fb008113a67a68596883b207c79742efa02a0102108cb2d16722c7c5e28afc81db03b437c872681db207c08792990ee61abc07694e30b4e3d2425c843900be003c0b881ad2b2e04cc39e40ed8222053c3b887690e7e2b3c0768b1f162a2ab45498aef0a62371478440ed8ed21dc494c810f029e207c0888211083a170404480210e7e13a417780ed012e2104179871f14aa1b3c569471f9a3a2b249aa8ac689d304d494c441d8e7e107458d8901162910765698bfd159e1e0cc6489cb139e31c475f8b7917ba2a22108c111103e4a643b887690e7e30542748211211a223430e879515a62b3c20e8b1513562bba20ecac108aa47dc5108e3a85df02242e080e48423207c60a929909d204440a7810f0ee21cfc5698211325e2b1442a87830e3d084640f86af17961f0444585170e7a0db440e4111a532181c4b586d3113a207c08792990ee61da43578091022206042e3914100422f6c3278a6d0caa222409c82ad0e7a039418b84cc8223053c4b5889d103e4a6408c87710ed21cfc98785ad0221053e94c87710ed21cfc20e8a3b05d60bbc1088607103e227404888670232164c0888f7f0df22f6c30e8ac115b221fc52a411190ce164c40f889d0b862b6452a8a571382347475f8ac5159e2b0456184551b0e161c30e9465029e222c3ca811095b32b4c2c5885490ff34746c38ac483471f0c3e081a300810bbe51d82ed05de003c08792990ee21cfc56c808d087215ec2de85a715a62b143c1887e95b3043c3b886109477107440f8d0a92d7207c44e86d3079e0f344b5487f90a61c7e52a8d1d15922b0456284550e3d1b4e44e881f211a22343e18a6c873b3ad41ce441d8d5e1074175918d021e1dc43b4873f16a62b5456386d30e2f18cc56246d3959e1e74c748a6114ca31c475f8e0710a62a8234ad05318b513a62d390ff0da63d2220ec7710ed21cfc2b98ad5159e2b4c3ce8d2e821f4a6456c810f15a21cfc6b9410f802a1dc43b4810f16b22d54ba68b592d7e334a087c775021e57cc030410f8ed2043c30e873f09d210745a78853149e30cc00a8c9316ad107634a84e90e7e1072274c77115a5043e94c8107021e04ec54b410fa532041c62f93f10eea1dc4087800f22fa04e42744695a532041c3ba87170e5617bc94c81070ee64fdc17589831fb21a5402047178d5e3e84c7f46958d5e00549a987732dae609a087c4c90bde04bc08780310976003a24cc551191d12163119024810b04e47a885fb010a09e443f42a79022) (q (ReplayFast.packedGroup 6 0x5c8459243e5959605f444e881f016e212c1918f7f07b20af4385834107ca005440f889d057a2b1c05b884b0aa61564562864f18ca3adcad580cb19ea15ec56143e58d3a1c2c0008ad3157e28bc4ad8ffc82fb227440f83d9057a2afc00a8867019a140c313888b07761874327817d217618142c98a2f128a256c55283e5159a0e044e4417d913a207c05b884b019a140c19183d91596104c0be837f0e7e2a2c6208aa48a07033405b8f7f0dfe227440f83d915960054445864f159e2a942ad8a9515262e8c34e85590a05156e40f889d057a2afc519914a8a9f193c4454503945e27d452786c316f6507a20fc81515390f6640f889d30d60af6446888b079a29b2149c057113a207c0488267000229b44458f4f0ef21f220b9c01515822b3c213887113fa3144b4840b78b5a2b140b98abf10ce16b42dc85930b86171c44e80b7057a26644e58a03319218741ec98c90c3a207c00a8ac315822b1c53784550c6a18c42c3809905262a2c009847708324394952429383fa2dfc37d805d05250f660b983d90b8616e444e881f0002222c048841f2a290af605b85ad02e62afc43385b90b26170c2e3889d18e22b0c5608a6f057a2b344998ad3083f1f541c542bd802a2b1c51882bd30d60e3e43c8ad2871704b43fa40b7959616b42dc85c3002a02dc1c58c4515822b0c2139690871700044338593002a272cc64861d1a522b345608ac307162b4a05bc0150b5a171c2e185b910ce164c567838f0d3a2b0c5608a6f084e11542c3841f1332280c23a84771d5602dc3e88dd6883f109c6229690871f1a742dc85c31396273c65b899d177e2b0c560842708aa3aac23a87d10d8105ce4b58503083e0f641e783cd0082227440f8a6d11161ef43ca85b90b8605cc565854f07de1cfc1c78ac28a9f2c3c57e974b0ab65512281c41f17c22b4a20fc3d9079e0f34020889d103e29b444587bd12d6107c88a8a02883f0f641e783cd0082227440f8a6d11161ef456785ad083e2b12040c0811611107e4b5841f1f5a2b3220fc5c31581107684b8aa487b3227433f908c871f551c560438b884e1d24b488c4d20390af66228c7114620b94553838f23cd0a4e5698a6f158e2b0c5458c4b1db9083644e96e714da42320b9c5ad158903362e187051efd02f6703808f94ba4eba022cacb159a067c5379043008a0c8c0478a8b017a2b240bc8173158258bc56a8e73019905ce56480131ce6240c4f480c3012e033456a8015158e162433b8b29158903365308a0317fe37cc56240bd951600742dc88a7064629bc42880cd0dfe2b040098293041a39cc4818a0314c22ffc56a8015083a319c3278ac7157e56ac2c580972c66330c97084671b9615ec52b99bd084a019450888e1027a02f40818172841b07bc15e820d1ce624ba149c0130ce21f3c562829315aa00545638e7314062f02149c4550c7e0f0c65d40cd8b72229c34f90ff1e1e2b1456a87a70afe55640668a03177e32dc5068a6528861b0438d945d1bca442c0db82990a0503363d38dd31a1e112c3c98ac0811f0114191819f14de2b3456587cf208607f4380833b154a023c56488a7187a16e450b90ff158e3c3c3d3972b14c223fa047c3970d3e05e45b68b7914aa295c52d89f912be498450888cd0d8257b40dd8ff3297a0fcc4a4894b052624e4459841f07f20e2c066404595962b3434f819f14de410c022870103322b241ec85a70b7a023c56243d9909a3c3c40c882115aa2b146f98a6118e2448c2a74199914e16e4427404594de40045458acd03322b0400994c3154a0f6456288210b4e212c44d88a715aa2b24ae98179157e0bac89189031332280c53080c3018a56dc6e18dd3293a01147a943d995822b3434f8455011e2b2445385b926c226dc56a912307b1023e5608acd02f216245638ccf011d066637f962f0b7a2b54426884f2986206441088a70f4e2a945628ac90332373a0cfd04315962b3467586ff2c5e2b543d788a71592338c77e91491032067c5628a8b29862a948918a611be5338e19f8ce28f5f17043d7884f19c72a2c19e8ce299d72b045658acd0d3e410c676889b114e2b5456487a70c8e2b142068cea99db2b2c2e090430f5e33ae0588a8b19c7530c5524ccf8f4e191a112c6ff0a8e170c406884f044a1b9a2c2c5590c6a026c2c240fb90463d345d680fa988f0ce46234ccd873631da521c4611485332e278941c853f1bbc14f86e8999350c442b441d91365b9c450841c998758cc20489c4997711546e9863f14122efc1e28cad933e299491c87fc994f257c68e82ff1026361a0a0c61f147e28f45238c711a3227bc42b827312da15642c28ef50cee25fc2f08141009e235c1a89666994b1d446f2910b24a6374a64cc89f1e4a29b44454c938ab2537c2c14c919822373a646c63d2919317e536889082bb317c0ae800898bf63e40ae81128f3f1e7c3e8914d1f99012e025911e98af33b43d8932698331ec46124c158c72526a372c6e513d130060d98c6297bb171c6274bdb8b8e34e253cc6231d2229e25e2c0ed140d2f069ff83c88fbf1bcc60041df887e1f7c2a68ce50dc600bc0ef4b6b855630525abc5a71f0d2d4e358978c8e2b542cb1945898c3e385c9be438d871a1c521e4c4550ab226644e585871816026c1e440519a3a38b42c1858919b201449574b4b8c5229545318fc72472) (ReplayFast.packedGroup 6 0xe3e3cc940486fb446c248436b8b4e1be42454305855e0774922857b063610e49e042af863a0abc19042f5a6d24e1a0efc43f0df216f425484a50a1e077a177c7a30c6e32f215ec37f18ed0abe40d8391278108367a883ad04190aa63598b52841b183c7a88c7903ba083418f881b2782088621c86e0841b3d440ee860f18f215e4370872916a507a617a8a8a830700bc3c2950082fb208c756888d079a3d320acca6d05dd033e9fb85908017002c2d688211a72228c56780b7019e056455f8ad50f3a2b4c48a991282b320842d683051a72228c567813f02222b4a09fc2eb1042342a088ca8b159a60fca128de6819f002c2d68821173e34e2005c8210016033c4518f96819f002c066c0b733a1002e41085ad060a2b3c05b800b11461b3c06680b7154a20845699941072e54e45459349159a1abc4f08d0b08720b7460086e0819b02dc569882102226504b7189e11a160fd416e8aa50eb22a2c56183972a724c34631807500da461a005c8210b5a0c1401080cd0b361674967861d0c9a470c2338685159e02dc072813900161814ad999410d9e5b545698ad5204a29840888c71195d033641085ad1096033c066861d0a961a64287927a819b2a9405b88210b5a0c140668be115a62b541cb9026819b650405bc81f113a02dc06687df1efe212c37c817d027e31940678182827f033444e817d016e207c3ef8acf17b63dfc37c86fb158a04fc0f4986b002a219c3cb86a5041a181456982211552056454442218d4a1e5c9a48a8f13362a52106c593320d07a60668be1027e2b1405b881f0fbe05f4567889d17b63dfc37d86f903d22aa45448159157507a606680b71efe1bec545813f016e207c06687df17c22b3c9a48ad2827f2b34066889d103e02dc7bf86f90fbe25ac369813f0d5e0244b9f81e88307193c75b836b0a9505f606680b71efe1be444e881f0fbe05f44b586d3027e1abcb90973f14da2c920bec0cd016e3dfc37c889d103e1f7c0be864f041a140cb468182841b02dc44e95de82fb033405b8f7f0df62a2c56280cd016e3dfc37c8ac1159a033405b881f0fbe05f41c7889d016e033440f930e82fb2b3c0acd24d1f59054e3d08c1a819b05f444e881f016e212c19d8f7f019a054c565870b00021efc3de87b70fde29b402090bb0d3205641068abf15a6410c022838710b629544fc86c11582109c56141e994da010401e8ae082fb054c05b889d1efe05f484682b503d21ef43f78435008107a644e80b7019a054c5898b25007a1af20bec0cd02a629b43df8b1302fa195444e881f016e212c7bf870b04421f0c15782a911121e5456581e92e961e2456982bd2b660a2c1bf885b14aa38b452542bda1762b0caea968f16f635e452a89c10db107a60a987c3055e1efc066817d1596005442886050c163d3c1f281e9157e0ea45e6837502264fc20f4cac321760d24c358acf12362ecc56092091599033615e8aa506fa227440f80b710960c8c066815303d229b43e190bb0f7e194c0be8acb002a11a49f183d907ca2b4c302826712121cfc7a7860909a2126c9fe86c910360b7492c8417159e2b3420a844b22ed0df644e881f016e212c0a981e914da0abc44486530caa05f400a841f090e4f8c175837506fa0e94089849b88da1a02243c2bd1549107e15e815303d229b41578889154a0bac1ba83a32b650af60be8015107a00545638487019a054c0f48a6d0f861efc56582bd157e107c16f920f15990af624382bd141e0bdc44e881f016e212c19180cd02a607a453687c321761efc237879515960d040598acf09361cfc1db974a893707043618acd13fe0b249079405126e083c17182e109663ecc00b4487819a2a2a15ecacb019a054c0f48a6d0f861efc149c9f91f322b320f4c153057a0ad40f4817d016e227440f88671efe212c9c080cd0646121c14984a12e72104c1e8834106fe056434c860b0c0a126c2c980e500165304c37881d0d3661ac517895b1429128615e8153056a121c14980b7019a227440f9381109605f4565886712d60f3c1f786052a2a42ec1a08be30e7e164c29d82b701be1824250942b082e207416e9258890f02dc44e881f2702212c15e81531596121c4b58bcb079e42ec29d82b70a3a1b5c06f8acf094214de20b8d7915a5121e44e881f016e212c19180cd27022b2c1ec8ad2857b227484641e982a6227440f81e9111e0ad4c2441e982a602dc44e881f007a14ec15b86d7019e212a0bec89d103e193c0f44153913a207c2a7815282e766f423341539596227405b817d02e62b4c00a8ac508d229bc0a98ac1103e212c19d8a8b002620f47bf82bd157e19c4385888b0f9e1a7422a861d1a9a160c74e82e705ca272c4e78cb7133a37046df8479116e13fc4d9853682e722740be8153159600043028bc902e62b0a1f2c0150686181458f85591659054e44e881f057a02dc0be8f7f10960cec9c0846907ca2b2c19183d91e0629b4146861d27c62afc00a8ac7159e2a2c5378ac515a620f434e82c904ce2f2439f8acd0f2e3a74225848705ce0b94945816d0b0a026c0a989d2890f251492c8a25082e3de43ee43e5903e227415e848687b32afc1ec83bb159e1b4cb8f43d9b2420b6e1c38a5b119a2b3c53583ea82fb2b2c0be889d103e02dc7bf83d9057a00541f2870117d6140c30e864f107a1a7416d45039122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c4a55857a821757cc2fe810a8ec34fc41bd41bfa5120c6418f832300ca06fc41647498a52188433a4729905230ac3f146f1853e2dc2373c6251cfd1b6635186cf85ca28ba365c81b05ba2eea073c8db11aa039a091c123024a0312356ceaf179e345a348cb5b0af51a0600686b701bd19be3a78ca48c2b18544354655af3e1ecc1e18a048a836744219c4330a8219521b7c17b0d5e0dba219c4330cab0aec5698111159d185638b8ac688671abc07686f90dba1b6c0ee81d50caa10f401884332dae18549fb800f1939185615d86148cab01848d3995a8c2b2afc56a973115a518269cf803f234d173e24180e48a831abc37c80ed00c20dbe36e86db137610f421980de85771be41b78061011e14ec5528a8b159e2b0c15d8acc8a771abc85e877113761b6c4d3873a89d7380c20b8675134244a204fca6713de298c68e89c11c064edc8ed9179013e4282047c6f91146023a1b7c8f300ae0dbc37c851d0a761a6c40b8b8d15aa57f455f801d3226298c7168ac90a8216c460384ea8a83414c56285cf14dd14ee2a08b8d0df2015c28e836f003a182429d8ad48c1320842d8846109d5150602b86f90a3a0dbc9e08ad500ae2e34a49853b8ae62b3c5f88ac914ce27bc8298f168a3b1abc85e877128da1b6c8d3843d086600fc9cf80de87930f2442c44f383820c941cb8d232986318c52a875f05c60b844af8c8324b911b69f8881c86270c4c2c8444786fe16421e4cb7d14a9019e3ae875f11b60e5c033933f11750ede045830485b705e419880c2856f11544b08cbf177e0a7c1e442939972308a0afc15f0011099e17586b7062639420d7c2eb073a095c5ce8a9681bf1cdc39d85190999023e0c085c3035e211c04783b704ce1ab2047c181016e023c15b8060811f02dc56a8181159e1e7456385c3108e208406f852305262a8458f82c9011d0a4e2e1884710420a4c55282db06862b140c080b7102e4ebcce8947115850b6e0c080b70b861a44ce842938b86211c4108292856f2dacce8429587ba2a62149cac5072e18cc3fd408f811e1f820d7c181035e170cb5280df0a8202dc4239419052a674440c80b72f660f94b0b878d154a09f428996b915960a4c5314295816e06040768681154a2f84bd841afa2fa007406f853b0a82170c42783230302211c51c8817103220840d784a508da103c15b829501da248cb6242b7801a45f439f80b71196286c018831f04fa4ff428986050f1227542c08abf15a60b6c97041af903245f42a080b7056e06bc30a8a3b0826111c6798c48856f45f400684330862232c50d93fd063d06be0d78605171a35720d7c53b0a8206bc5b580ed00c24c2c30c41af902e1e246248ef7099a275206fc5c301be007427986d7007a06ba06fc181056e02dc06f851d02f6674228ec6810f11037e05b85c3109e5a945ee88190caa060456782b722fa3d3c2fa860b1fa6248c13e851d170200fc01d81af0cde037c34c451d83a62afa15bc5c3109e060430482b70d321bc425484a70812211c0d788170a2a147456786cb0c0a4a1c6ae46cb8d962b4a15bc5c3109e13cc00e93e301be060415b8bdd076e1ab6bd99418856f060456785c315a61ab428b82b7108e1b2e40b873502211ab6569861d108e205c40c941931d22984638993110ae04441bf93e91fb20102279c5c309e518262e1884f030202dc27884a9003a4f8c06f86990c1218745698ad5204e146e1cb8aa489e741340d7c5c3108e2084a0841818dfe229c2a3851b030200bc27991c68303146c36585c30dfe229c35696a50a8e000405b95dd2702018440b88190ec218640158181238e1a640d787690da6594415b87cc835f00ac8e38447252606bc0069037007e3f9cb6b8b76835f18741a1866f00763f64b2887810f2a06ba35ec02f09ea471a28dd247114e151c2e186ff109e1ab494680df0d32146c30e86cb2d4a02dcaee938100c240b4a28881928320d0c337800d0076059c0b090f12ca21e543e681af0d7a1db49f241af8ae606bc9c946cb8d5a170c37f88a7109e151c365857b01b24a32365c8a72702205c37f90ff0d5a170c4278547016e10c421d86cb0f26037c2f895b30d321b3c369c03f007619ba367d651056e133471a87cd0fd609dc39d46cba4fa00fc28e96508d5b151c45386ff0b8600743c984a9081213c4356844721fe1b9a356c8a70dfe170c3ef86ad14711af62a388a7125a2ddc40646818d02159435e861a8d032b4c365868115862b343cd833f0b921a445678a8b26922a92340c68116091b2e56a8acf17e619c43408061161e2c0c584874315b91af65678bf3159a2b4c7468a4f18661af441088fe8d7b2b3c2e4826d02210aee4798ac715922b5435d885117e6188c2a9902514c22994534896d1d7e23342f085df146212bc2598e0705c20b2419282bb0cd23622342c33b1fed1a064568b6a8cff1be421f8b5701b24caa32ac821106518fe5638ac31e1a380c6ff85c90036105c29184a88c6b44a4a7989ca8c4f27bc74b4587af1a0c6a2adcaf716663a5c53f454f8b4e332c2bd454b80e6375a281c895108d12864618c1128f1126e1e2816d2cb9121e162875b1b8d074e0e98acc88fb31d459e44698702331221ac79715ed107e15486cb0af50f96451847c87b32b3c72d8acc875316b4410927b0b3a1944cde43a597d212da1c8c0832fed) (ReplayFast.packedGroup 6 0x210c2ea95fe82ff019c40f8ad510422ff482c40a9812a08641658acf008a207c56a8067159221444108ac5102e05fc05487951b9e298463881990e7657cc42b824f0b15066610c82cb159e025402280a90e622084562879500ce2b2440f8ad51b9e29846388851103217ac42b837f06f6162a054c17f012a08641658acf008a207c56a806710422ff440c88170e6e1cd426184cb033200c4256827904f6093c054831f044502a656a978d16b602a20ccc5fd043105fe04a821905962b3caa4804481d708641658acf012a011440b80eb0bfa495a075c21905962b3c04a80450f7213dc565869d103e2b540338ac910422ff45628817158e20f407590390e6a046439f88532a7a293c619895919aa0f1c2f0835300a6052484540eb80ce2b245638821107a08641658acf012a01143dc84f71596207c56a8bfd158a206440b84ab098e12f42ef8a5f12da25543ae8a6114b2335442b83bb2ee20dfc55f868f1342227204ac82100ce2ff41658acf0432207c56a8ac5102e0aac5608095159a05ec0758e1b0f722b1c41e8735247612aca5d89ca81d70254566817b05962b3c7ff821905562b040338ac910422b1440f8ad5102e05fc07585fd092105fe56389b924761e5464840eb84320b2c5678095159a3ffc21c817b15d21bcc40f80671032205c08595f30e3226ec73b8285309e2afa04ac06715922084562821905562b0440f8c3115a9019e1658acf0432019c3bf806705962b3c10c80450c0e3f52033c2cb159e229c410806706560892033c06703322a941658acf114e08644108ac5103e2b5440b8ac108aa03ac36d86dd0fa2105c22084391376025456687a71a1e280c5049197133e2afc69288170dba56cc40f8819050a160204ac821102e025406f40eb9582019c1658acf114e086440b80450c0e03ac4f280f3006103ae565821910422b1422a881f15aa1e5466d8bbf14ca05fa033c199154a0b2c567867104322084562881f15aa1c0437986ff0be22a2c565804515822b1c41e863300ce325c55f829301d657fa149c8170d1e56ca033c63308aa1a7454581c1083a29bc00982b7052606946a692b1073e109420d82e313ea019c9c5419985962b3c10c881f15aa208456288170c0e124456580450d3a066437f85f115822b1c41e863324763a7c4e5879512da40e425585de83330b2c56782190c0e205c24880451faa2b2c45388ef14de19c440f8ad510422b140cc833b044a180c5458ac10062195422a80f30f2a57fc66d813d14122efc65644918de61e2c51442cb8432207c56a8821158a21443e799cf05562b0432c8ac90596025456342cb8432207c56a8821158a21443e799cf055619245604219903e2b544288821158a206440b8061158e18cc2488ac10432673c56784330f3a463428d87fa8433208440f8ad500c212445608ac5158e2b0c1a182cb154a086456586351592192e2c686148c6b2b0c0308ac7114e0cac537807315721cfc112432b8656060210cc49115821bfc410806115860d0c40b947110422b1440f8ad5158e18cc40b93af1bca1e545668fff02f6105c39a8e0309560862165c49115821bfc410881f15aa01845628ac70c662b0c40c881720b22afc1658acb17b246348f0818114de2b243728e1085971a74410881f15aa01842488ac115862b1c1a18ac50c2a29842c682cb15920cec0c046159a3e18cc4378de5078e305447689ad0c2a346c89486351396108439046158d3a18cc22c8987096e297c2ef875f12aa2964c2a449190422b1440f8ad500c22b1c3198ac3068611545d8913d21ae18d44e58d1d084631c44b68a630bc20474319864910ae214c6f2899a82ff2b1430a8dcf02cf17c456440eb8b8e00844538821000202dc3ca8817007a035c0bf8a0501d620ec0b386990fd202542488ae90db626ec8d3873a812b17c404a4491816e2b545658821158a2b043ca8eab177e299430a4167904a171c010817f15aa206430e864b02ce05940b080e5092215cc43a8a631c5a2b145608bc51d562b2a075c17f114e171c07589d5109d28160bf88a70b8e0cf4b5280eb13ab1fbc0b2869893a727e461149c996c23b420aec15d0b3926ce4d987ea901b4f042df880c936f4f04406c08b1019269e4468ead2e7e3d324d0c7b92095266e13993bc81071b7c371881b0d661ac43c58083063d23861bf88e09333462c0ec8f5092d7229c357817b1ffe200c29f91a70e69255e42988570bbe178413984d9023e4ef218bc7772b3903a604594bf10e2006c19c817f27820c5c07447778d661ac434840ff879e0dd41bb80ff1f22024c35a89390eee2ebc39a494b955e2ac249cc257049e024c07f84c1006124b6a9588529237018430a49158ea62cc200cd17b0031240e2d2843f1e91056644f8c991e4a1ef40ac48e18dfa076c18c881b2631232e15486de8b3f1bf42cf489d86ee2226007803090e353740eb95b290b742f461b8b670ee21b6ca36851d1ea25eaa419c8a31791205613d8f4e901b10c42bd41018d5e04023fad1c503da3364284845c8fd74cdc33b47dd849e0dea3eac8a310911f4636d86dd08820764ad8477f8efe56ca3e6cb0b0ea62c1a3e4c69d162d1ebe3579846883b0bdc20e91368f4700bc01586188f374c042b74793905228fc62291791a7a5644953478992ae1a423c2d5f323ea49cc9258cb08f03)) (q (ReplayFast.packedGroup 6 0x2dc5f98795002a00b42d384ad18922084419c4f109ce122c2bd873520221ad4bc64821816e2fcc3ca801509df08cca0e84ee903f00541e6825527621ce427386168a9f207c2a786b50d6e2d6a40fc81f09de125c333481f816e0054119802f09ce312439a8fe30f823d3402080a719611fa65b0882a8f731ac43c7c82333b1102e358840b0db50bb617694748ce719cc1f94095812a2bba3c6c7431a4d1dfe0168df888cb11947b7477d8c1a3d442fd961729fa15723b2c43f0eee3aca340c6c5082e1a42126c60d1ea217ec12686808e7b4eec59a47218e06150c2544715811204d47f046e980360ce45e18c468dcb2c7c58b885916351a2eb2d882a894f14f4253467f8f2e408ca2e91250fb6261492d464187325284528463f988a2ef231dc64118bd099e0a98ec4835f49844bc8a251ca5057e175900d0aca0dfc1cc839b11b626247ae81b306320c7c133808d2f1a06bc0af8f908c6b1a74673412b85d60c6c18c97ad1106321c1ae812b0012044cbd04481872e18a46538b4a86d72fccb36409f9382347404f42758f3a4ee413a8fc4861700b419f8af08467169c7fa421f881e0c2a0a7c6af005a67644f08439090204e4995836a81b700b437d821f0676076c3428233003e036ca6d968106424f044ef86df051210dc0a7878e8bd700b417943a593764372119c1db0df60cec119433182f2397a185c46532b50b6e1858d86818b0d8c9f840a182f20cc416d80a10189080e1fc84d7074a080a287c43f094a12a428794512b39125e24b84b8876f170419e83b684bb513c12e451fa2d612da212c8df14321d921c4c02d03ce0004a67880d07110fee96a866a811f023c2d3802d09161094cd084b9092e359a047c05b0002023c0ef83fb00390d7e01680b70a3e2254000835f2a2a07322f4c1e9159d175601687151961147637e860f0a39160637e89030a3b31e44cc44118b4a1044521822b2015146e0458f5110c210ba275c661175912b601785e889231abc345442f867259e2212c05b068231ba20ed5692fed106eb5b863a86bf00b41af8041301a42321fdc67f03bd0abe045833903b60aba131c44104c50e7e01685b90fbd0d4e5378ac11caa2a2a1a5c43f09ea13b47a5918a8657076c37e918a85eb1abca3686e08597238c90b42b78dea462a0b2c1651acd0aae6638e3085232cc47088a7c8407135c21740a981521a943ce96dd10d6298c5308e2d141a1ba42809022815333446fd91cd0152516c0a888e712521e74a2e885314aa295c7168cab1d7e370c41587db032a080c0f940a98d4a1e741488a65240e482c14c80a932050a463ce8ebf177e1f6c1488dc285271ac435997a084c71df437142259a5e2b34a2f851284475ac41fd9632843330d46aa4199a086214a0bfc7a11a2903ae59b8b1d2db2187c00a8b2a815365dc511409f93de13aa04ace9714ed01fe1ca8a0080cf4fa45c0402d80ce2b4c4798821158a207c56a8ac70c66019c5698001159e1e74c748a631a3a38b403f8ac9114600b456084551d5644f41ec8acb118e2b0a016c07f15922084562881f15aa2b1c319883d005a019c5698095171a1be4c35851d21dd02560338ad300022084562881f15aa2b1c319802d157e63a4530883d15961a744a1806715a600045678821158a207c56a8ac7159601fc564863331d2298c4198605159a2b0c202921480ff019c569800110422b1440f8ad5158e18cc0168abf31d229844b68a631a3a20f4567867126fa47245608095159603ac552807f16462b0a03fc06715a600044108819274216f403f4095958e2084562806715a6000440f8ad50c6663a45318d1d26fa2b0453389ef138220f440c881705561be4219918d0c7d00b60338ad300022b3c4108ac5103e2b5404a802d005602a456488f3158e4e1c5318d1d013e207c56a8821158a019c5698001159e02544798ac7270e299c4f78a631382015c5528119005a00ac0548ac9107a03ac15586f90c7e10ca075cacf15961a743ce938714c629944fc8e2d128a495475f957507fa0b8c8928b8a815300041f783e517c21e3204fd37d158102560338ad300ae2a941a48001159e2084562881f15aa23cc563883d012a18cc9c38a6314c238b450680a9159a3eb460784b315820b8c17088bb116e24f449380eb07de2b240bf86bb0556027c561417f959a2b3c9c38a650f3a2b2c45482f5135241fc0f940eb959e1e7439f945d04c63222054c82100ce2b4c05488f3107a2b1440f8ad5158e18cc0008acf270e29844b685e101de015c55283490e220f947218ac9006226943068ac28153019c5698001159e207c56a8821095623cc04acac5158e20f43198b9b270d019e4108ac5103e2b5440b821905962b3c0338ac917fa025456580450d3a03ac0548ac7107a05fc25591a70bbe27644b689551a3a25145308a5926fa33546e7885715820d2c3ca85bd157e1a3c7a48bee82ff019c56480a9158e208441e80eb012a2b2c34e821905962b3c022881f15aa2ff4562881702fe2afc0cc824f04aa010409e8223207200c43ca84d31b9e1fec5318a61128a31c44b688530bc21d7c029811f2cd1088e10c82cb159e0254022817f157e066412b824f1032088c42b837f072e2a9404693968447019c56480a9158e208441e881f15aa20645278c3312b204ec97f41999032205c39d873d1faa) (q (ReplayFast.packedGroup 6 0x2afc0d98b27154907e67468ebc83d70334084809f005a16b43ef800b016e2b54bd9811b03d6295477141eb813e033408485ad005a02dc56a87df00165ecc08d81eb0c3a49ec2258e2d07b107ae812911514c1046e01685ad0fbe02dc357817b08da087c1d44109845e2b1c2a980cd013e02dc56a8ac50c6663244e58d1d18e225b4531811a819b159430d8851013e170c05b80cd005a1f7c2b2823d08662b3c86581eb096a0424c988e8d13c23af2084c09f016e00b42e180cd0fbe159421990cb15aa214411e81eb096a2b3c37c8aa514aa257c764857327e2295c50889c10aa629bc03981090ade06cc20b86df0dc61abc39f8bf3077208920f5caa514de348c52a8c29158903364288565013e02dc2e180cd03f208f401681eb159e24b452a89c1053a09b414a429d813e02dc4288ba0852b027c05b8851065e027c05b8ad51b22110a0f5c09f016e2b54428856503f2170c11e8061158e11bc0f5423d805a32842a041f9805a21d2066c09f2bba2144066809e83ef07dc0fc8bd50566412a0f5c67117422b3c6918a4f1866295c75f829505920f740d8969f078a0f0c703924111c61f843ac9216833b42cc03b416d84222b0204fc851013e00542b286108293154c52a8a4f14b227044ac89ef0ad6178470890f7008e01da090c7b11075027e2b2861b15922b540908a6118e2214c311855312da177c26c885704e6178408f8a6713de298c716809f0d7605241fc8029131a10b47188f471ba6255a0a4c12114c6270464d412195922b543118553013e04842b4841718b63ffcc77412b808e047407c412195aa188c2a989bd1382256452a811b90a6215c13985e1023e177c26c886f10d60f1c0a48505170d04165608e051595027e04f8ac90aca186c0828ad50c462b2c5608e05188a27044f48a550cee215c1ef886e820b08bc5638ad514c231c40cc871110ae214c1398a6713de25b42a986230bbe178426c811f023641640828abe82372bd471893bc820b21442b28ad514c231c431185d710ae0dfc53389ef14c62704702829d072e38442c68aa914e62bbc206812a81db2984638885714c60d241a890792fe5027e5648ad50aca0184563862320b2027c564812102da1f3c56a856500c22b1c311855308de2afc0768a55149e2964619895913de21ac43783c71596177c2f0850502921a745b88945121a014c07c802502360c3433c40ed824205b442b810501d904ae19e812a820b00b41cb8aa5067a3bf2076c56500c22b1c5648ad510ae0dfc04f8199024205b43e78623020a08f4552886f1e7a0bac1dd851306ee093c1ae9396813f0674564812102da1bfc3e78ad50aca0184563862303d60414552809f047a40ac435886f31de0bac3ca83bb1ffe03b435781011ebe411c12a82d4847b298453389ef0cee05e4001409f8aca1bfc56a8061158e188c11e8a67013e0bf211ec02d20563b34c7741eb82da1bfc56a856500c22b1c311802d0b9246bc562809f05b10676564812102da1bfc56a856500c22b1c311819d03d6158c11e82d986de63ba11eca6118e212fa0f5c19d1f120c8c4288ac915aa15940308ac70c460484016834114de138c70882eb13ce30cc68598ee833b04840ce8cdf159204840ce900115aa15940308ac70c46214453784e302f2384472f89e906fe31c42c88198833b05b437f856315962a942798a8a82db159442885408243048401690cb020904862b28061154a2b2456a8ac7005a04843828c430b62154c565864b158904865648ad50aca00b479a810500c22b1c3118a6f154a05e419d88e11cbd041617b8cde80672b4c34183e500660fbc3028ac1154a02dc4518bc911e62b1c0008bf315aa00b4082884b0b5a0d0c48d8a631a3a2b1431998c8820b02dc4518bc911e62b1c0008bf315aa2afc1e085c706460cec5668ac314de2a2c2a982c9181a004c2e68eaf070a299453487470e8a3afc46688df172a1f841f889210d5a2324293816d039207ac5b8403387ca2b4c341800105b22b3c05b8ad511e62afc1c082df0782171c3388001005a04140198343110e32043ea8bf306463abc0ce8a6314c229a44af8969119a2b0c6bf835907da29cc53f8a77047a11440904033816e2b5455f80010066489a082c0b715aa0004016810508ad0b661f28ad30d060fbc3028acb157e02dc56a800105b22fcc4798ac721760b7c757819d14c629844a28a0d0aa617741c78b0885b32b0c2e382d914dd0fbe5d28ad287cb2b4c34185c700ae0f941f788f317c2181439f8ac7159a2a945658a6f15822b0c34f854a8477282c517871b0e3a0b9425984af04762e2a443c10515a9152e2a9854a8b8f221c451802d0b8e02dc00092c317b62b5449297b2910f228c01680011f2d1a0e56988a3000200b42e18c4f0df21c144438bdb159e2b2c5528a8b016e2b540009227157e0f941f78bf30e7e1a0a443cad3016e228c01685c31096313c38286f915aa00041a0805717922b3c2b98acb159a30345454875914e4e0204fca63013e299a427c09306ed210e2148e02907730541e38b70861b33047c9414f805a16f47b8410f805a20749f884390b4e053c087830c906701cc78c89c712ca221a277c5a7016e0054016873f2e9613bc3e087c300823d3424b96330916470ca2a84ad20226764ad644efae961cfc05b801509de169c01688329043) (ReplayFast.packedGroup 6 0xdf406d857a81bb4c3417180f881472b54041885105ee002c0168ac301ba03b430e8bfd0b2e122c20484f1088a123437d80a308d503b604180ec81bb020c06e8bfd01db348c70f8a5881bb2144041802d0e0a211c4568ad5072e0bdc26280ed15aa21440168705108e22b426284b527e203741dd96d707aa0424af98b990c3a1e4439f9043021707648c54109808219ac2cd95bb249615ec4eb898281db12d49f8802d0e0a211c45687271eee0374b7496d707aa0104aff82d104aa03b4382802d2bde45f411888070912124cc31857a81db613c4c183fb31f2166a06ec37d0af61e1406dc4f10c2e04bc5db40d7940629845ff40cf805a1bcc17940a388721c04185801f15aa00b426284b927e2278408595f324961e1436882d304460ac411840838106033c2f88ac701ae028c0c080b715aa024e1cb8acb15162b040e080931a45035e04185b9019a033e05b80a32a11033601693828147020c05180cd0df6240435787d0819b020c1cf8acf016e2b541cb8083073e028c016883f159a1a9417b805d0e8665d452a8a57149e296c537895f142230cc46695ed093617c481190250f4a2b1c25984b10bb22dc4a9e82e1116d02ae8cb8abc8147020c2f880b715aa020c1cf9227157e0e5c2dc802d158e180c30395b3204e18743198ac50b2e565c5678f9d0221027e60a924111c5024e192869d14aa293c4fc895f1c5a30cc9b882ff18ae30543fb408380162b0a039cab500e629fa007c6330d3a2fec68c895925625e7cc2894790bbe116428f400b813e02dc0079509013e02dc56a80cd001e15940308ac701062b3c04f80b70aca214400580cd001e036c56a8111027e3b2c55f40838aa62b143198782801f159404f80b715aa00b40308ac70aa6028c3ef86f30b5a003ca38891b0f2a25acc7786332199003e005809f114e028c379802d109215940668bab0fbe2f6c43180b710361abc35880ab019e020c049800f06225fda007c35d001e1e2c0cc844f258d024e02083d70ffe2ddc007878b1fc9020e01d80d72ca21514b5993f71702024c04182792079033e04f80b7005a028c3ef85ad0aca018456381eb15a902ae05186af1036027c05b800b005a1f7c2d688a70de615940668bab00c22b1c5ed8ad5012e5a9c057803b02c61f9455f857313ba5c9a051c02d013e002c4538bdb019a033c06e85ad01da028c055803d0ca2515493d40ed8b3a166c32694548147002c04f80b7114e03742d680cf103615940168bdb019a214456a924b0212028c01f803b28aa56eccde8597063e1ae430e837f10ae293c61998b510de0954bb440a38b5a229c051853f01d90426453802d10c601843d181e081db515402083a92aed0376066802d013e002c4538bdb0aca0184563886310a2046c39f80dd108e05ec10f852301da20243d182d481bb027c066800b114e00b44318bdb0aca0184563811b0e7e033c2a981090d6a05cc0fc803f0f76066440284cd3041033e06e80cf02e7027c05b800b0b5a15940308ac70aa600b44538bdb10c6033456a810902361cfc0fc819902e607ae55f871720b10666017853882e70bac01688630aca2b549fb8b812f5a093c96382d500ca201497a8795137a30cc48d40cf819a002c04f88a7005a218c5ed81730a4615140bd819913f207ac11280cf21762b2c6c68ac0844b027c2b2800b00c22b1c45381730a8a00b4291817b033227e40f58853149e27045ed8863019a2afc5608553159629bc54586d9235a2a9a0f5c00b013e00b44538bdb10c6410c0679043033200b404f800b114e2f6c1128a4f03d508964e0856500c22b1c2a980cd157e2b0456586d90ebe2a9c53741eb8016027c01688a717b6218c428885706fe16442c541998016027c01688a717b6218c52a885703320dfc2c8940682f7002c04f80b70aca0184563802d114e2f6c43180cd15aa046c0bd81eb14c61ecc48d417381ba03b4005809f114e00b42b28061158e154c5ed8863019a042408d873f017d03b6005809f016e229c01688470aca01845ed8ad50f2a1fbc051891b02f6298a051c0ed0ca2028c34c40ed8082193436b40dd8016027c453802d0aca01845638bdb016e2b5401d80dd0f2a57fc0cc8a4f186621ac9d7861d158a16b427087ef0dad037601d803f0016027c01688a717b6033406e85ad01da187493d81730b3503b604f80b700162b5401680ed33b240aa076c56500c22b1c2a9800b005a29844b685e133b203b455f40dd81ba087e066802d013e002c4538bdb0aca018405b86d3051a00ec5638863023607ac0fc85230dad07ae04f80b7019a15940308ac715aa05ec52a8a6310ae246c1398acb0eba07ac21396911386267423a948b182a14245c341f9813e02dc00580cd0aca01845638ad5108a05ec52a8a6310ae0dfc56585530c6a07ae2a9861515dd05ee5638553019a179a06ec5650016027c0308ac70aa600b44538bdb10c60334084811b0e7e0374402411b8aa615944298ab914aa27e44e0856915961c342108429084e01a4038938b151d0426821848e817f1cdcab1880880172a9400580cd0aca01845658ac70d3a154c1cb88571582295421380be81a700b45b9400b813e02dc56a802d021216b43ef8acf001607e45278c3331de1874566927b0896034a005c0cd0212027c01685ad0fbe002c0f5805d0df61abc0bd811b0dba)))) (q (q (ReplayFast.packedGroup 6 0x23341648de326761b1466b8cdd0bc2177c89287e10eae080427d83ff0cd2100a06cc0cf1586002c569802d127e2b0406c889501cf2b54561800b15a6000456780331592018406ec48d1c7d036601680cf127e2b04561800b15a60004019884b260e0e2c2da8acd17e62ff4a1d8ac4819f2b0c0058ad300022b3c0198ac9005a0c8c19e833f154a2a2c1648061158e154c067889501b22b2c8a0838b15822fcc2f48a251456270449889ef22f215a4ac886e70e92108c20c918721ca082206ccac300162b4c067889500c20004567833f15160b24019833d154a0c8c01681c101b22afc1c081af0e7e2cba06cc6bb1586002c56980cf112a0cfc00080d915821c2c13a40d99586002c5698001159e0cfc545833d154a0704067889500c22b1c2a9803305920c8c56480b308de1a7406c80dd0d8a64ec4fe89ff196e2b146288937144605f42b7820f0f2a01d400b87db224a234c3ab8b9481bb07041648421085203744978977041e005c46888d511661a54036896112c62eccaba88db0cd205dc1ca812681bb10a42108cb7076a55d45c740d98d3a070417081ed258224bc65b8cbf0fce1b0a067cac300c22b1c005803315a60004567833f15160b2419e8aa506462b240598ad5091a0c2c56082bb1596070406780d906921a5406e8393072a078c21488d701ce242c497893512da27bc91986e701f1078e561800b15a6000419f8033067a018456a848d06162b0415d8acb03c61a8c5458aa50382081436241e386460cf45528ad5067e2a2c561800b15a600040198061091a0c2c56082bb1596070406c8ac70aa62b3c06e8393072a078c1818695254e081436386c50d422e3a102cac71586002c0198ad300022b3c56489f51866197a0f1c69505c20be4953856f189a504a06ecaa515162b0c0058ad300020aec56581c10d2a2b3c0198ac9106e0c1c170865f0382154c5318a6113f24974930896d0d8e1d5c63e40d99586002c019806115a6256c61982b2819f2a9455f857330d611a205ec02d0b82211c05e8ad301b200542f888ad019e2b2c13682d0819f0cf4552839710ae293c6198c71002a2b5419f8719157e033c56698ef01ae2ff206cc33d154a05ec19f8a8b067a2a9405e8ad301ba2b3c2268acb072e2b2442b8a571d7e078c0ef80d92341078e5458acf05922b040f48dc717e61cfc2f58a06817b00b45ee85fb05fa00b42e0884710be218401685c10a062b545ee848d158e0cf4552833f15160004565830d159e070456483231ea209340f180bd0cbe0b6434e8a61157e081412782dd08362e0205ec02d0b82140c56a8bdd091a02f2186cacf06d62b3217ec0dd05fa1dc43c392a285fb00b42e0850301ba0cfc17e802d0b82140c56a848d01ba2b3c564833f067a14ec5f981e931e22882185cad508de0004567885100662b2471889ed1d7e1e742f44275867e2a2c0008acf10a200cc5648531005a211c2e085b515862b140308ac7219e2f4456588c517e502f6000885100662b24016884d0a060cf419f8aa50d7e2b145678a8b05922b543ce8ce11582197c05e8a630e7e0bf456581c104ea22d217ec43319ca10fc3bb42d980022b3c01685b50ac6140c55291ff15a90ace0008acf158e3b5c56440dd80022b4c0058ac305662a2c2e08ac7005a2bc44238f0f06460cf44538ad5154a123425f8a55149e257c619895901ba0b640e08aca85b306cc57498ee81bb0e5c6318b27060e204c17085e10bbe1fec08e850501b90b460008ad300162b0c2e0802d15e20cf45528397108e229c7878ad506460acc54581c10c861d7c3ae82d1158e123425f8c6314aa293c40982e105c6257c92e895918fa0c1a168c00115a6002c56185c11e1e2b540168af106460cf45528397108e2b041598a8b0382190c3ae875f0e7e1aec02288a71592120438c8ac5157e25c47bb95ff32562e443c442b38e020c2a158c6bb1582002c56188510f9e1d4cce88015158e21644d58a5514b22fcc68e89ef26fa3a5c562854f14dd017600a8ac7016e2b24565800b158658bc567885914b6233452c89ef149e256452b8a111d7e295471689f90ea616f42378a6f02f200b40bf83c90d3a4cec20b815f1516079c3828aa500ba0e5c0e1965d03760eec0818acd05621e543e187c11eca01042918529027a127ca06844b0dd9040e8118103096619fa158c02d14de02dc564817925ed057e00a80b71592002c561962f159e216452d88cd14ae3afc52a89f90ea616f4237802d10a211347038f051e122a943ca8bf30b1614bc0af426d80162b0c2de802d159609b454582b12c5e2b3c2268859154a295419e808b101a27e4a83831c856321440058ac3005a16f41368a8b1596253c191833d154a12fc1cb81c114aa27e44af830700ca07047258c22853b203c34d8c7112da520a14ac5bf0ec908f625785de845f66b4a444225879e0f3402087bd0ed608bc5e38517044a1ce2117c76b102e1cdc112c36510c9088e486812a843f208c4508f36839b00543b587b7039a269c02086b51ac65f020fcc85310ae522c13984df277907ae4ec8a550fe106663e9815302870fac0a183f283030a4cb40417b810600ca0b9c7c31e9904fe4f190bc8237291c4f78a3d18661d52088d44f265e27da084c1771cbd03766918a4f12b221bc1e283c7072e20ec473890d2212178409580dc81b7) (ReplayFast.packedGroup 6 0x16c005808f01462b5453795b32be62b24246817906a646ec33b40ab805a31bc2d3848b0af60c5446540a3803a00b437c89db0b7a10fc28784a506821184b4282a923b9023e005809300b6007405b808f15821be42de843f2c5e101a047c06115a602dc5648015158e1aec005856500b62a2c0498a6f0026020c379889b21fe2b1441e8bfd08aa4df44e589cf12da26742ef919d2382080c22a937d139631c43528e9d0e26214a041c05b151602dc564809314de084456740618016024c02d801d151629bc428800100662b3c56480831582018400a8ac708b62b14106808e810721440198001041a077a030cac110a200cc5648001159e2b5400585fb01b9002e0518ac3012629bc005803315922b4c0008acf00c22b1c2a9805b151600b41088ac10df20aec28185b10105028e561800b00662b4c0008acf00c22b1c2a980a301072ff404140a381462b2c2d8869d00b62a2c561800b15a60004567809314de00cc5648061158e154c016882702f202ac02b8a7915aa020c44a861d0c4a1884af3888b0efe0eec15a95372c4e16644bc844b138238b42b4856b0dda108403490e48157016c04990010d3a2a2c5618a6f00c22b1c2a98aa51e1a070441940a39586002c5698001159e00cc564805b1516024c0b68a6e81072b1c564805b1516024c53789bf1c222a944f489f300ae25b44668abf0bc2589c1a78f0480bb2b5402d8a8b012629bc55f85732dd640a202dc02d0162016c5648033016e16e4066885133a21a140418aa480b719c4058809300b62b4c05e85a700ba2b040638aa50156028a063c67100b602f402e8ad3016206346138acb05622b3a02ec0b10b4e2b4c049802d029e1c140f38aa50146005402e843f069608ca05ec09314de05e405e805b15a619c4058802d17fa2b1433b89eb13d2347463898c903ce12fa05ec05b15a619c40588093005a02f45fe85a7018e028c63581a8818f016c56980b10ce202f45fe85a7018e2b0430e96330896024c055818d184e2b2c56788211e0d02ae02d8ad3012629bc55284bf0156296478789ef019f3a5c56740c7902602c4049802d019d02f605e80c71589033e0a781e706462a94051839700ba43a498640c78162169c0498a6f02f2016c5698671005a397c33b839713d22a94638833b03ce0634613885309de06a205ec09314de05e402d8ad3016215f441e8e5f0b160e5c55288cf2be5016e33880b1012629bc000805b17fa02f441e801515aa50b4c7440bd812629bc058805b158a19c45fe8001159e00b40bc867713d6279c68e8c333192302444a810e8163024c5378ac300c2002c5638ad30066154c56480bd158202c455289bf0c46097c5fe40b195860184563800b006602c4564809314de05e45698001005a37c444a8a7915a902f65618061158e002c01980b115a600045678ac90aa6024c537802d01ce3a5c44a89eb1be21fe2058c00b15a6000456780331592024c53786fb0e0a2b04184810481571c145608701159e1bec565809314de05ec56482b102f214c456980ab002a02c402d9155158502c65648bfd158a20f416d40ab8e0a2b043808acf0df62b2c56a80e7046e016c56240938156024c55240ab815602f442080cf0b82022c1db8acb018e02c437f89b707122b3c18e8ad303660f22063c0cf076e2b2c04580ab017a17043808acf0d3a15ec28d8536812702ac05e8841019e024c37d8701029e2b2c5678ac102f62b241588ad3112a016c5f68ad4812702ac05e8841019e00b404989db0de62b3c0bd8ac9018e225456a879d03d22884619810e818f2b3c5608ac90a6254e45458ad3072e348c52b8a5b1d7e23342f484871e1214b40cc875902d5024e54582f7017a02ac06785c1005a2b2c0638ad32986113439f8571159e226c45386ff01262b5205ec0cf0b8200b405e884c818f000438580ab15162b2c0e08001159e0b2444a8ad511462b24a9c80cf0b82031c087c65f01b317ec56340c78d3a1e745318a6513f224c47168ebf0d8a083c66e87e1082e00447bd40ab819e17040168c7b1a72211c5458aa501562b0437f9141159e2b2c186844d15a631cc06785c101562b04016914115961a7469c8aa518f62a2c0e088470dfe2b3c55f81d32296287c6fe873f12c22ecc12686808157036456480cf005a170469c8aa518f6212c191884701562b4c2fd8ac71516000456782c908de1c2c4638acd17e61a940f48a25144628845168d1d12da283461988cd26fa197c5628be50baa2afc30e995307020ef41df83f302ee3d44130821b0e4a0d542f140ab88de036456480cf0b8200b469c8aa518f62a2c4238851018e1bcc5679349159a1abc09388670cb202ac562810f157d049e3798acf15162b5469181b114ae0eec75f81570bd1031e23780cf0b8200b44238d39154a31ec5458acb0e16067c0638ad5002a42dc6948ac7157e187410f8ac508aa324a063cacb019e170401688471a722a9463d8a8b29861cfc237870b033e036443380938e322afc7bb8093158e031cc958b910d21036606785c1005a34e40bd8aa4819f00b4561800b15a600cc0008ac9159e033c06c8acb024e212c2e485b515822ff48518ac4824f03645658ac300162b4c0008acf00662b24016889515aa0184073879d0d3a2b1c2468ac10aa6197c8658a6314c229945348a8b13f238b4202896d1d7e)) (q (ReplayFast.packedGroup 6 0x3d3433b867523da0a340b7852511c5024e3db882300022b4444983bb066a12fc0bc8e95327a621c9b983f0808b00045688829148e27bc02280ce80bf538c41188930e6e0db439b873531ea06b48e1843900be1682048c335106244bc523408f80022b445648829147e291c63889ef019e208c0008ad1008a2b4c6c984bf33b2162a019c0610b4a00ca041c0011c422b42019c015158a2b245378ac70066291c4f781791a7d0186030860515a501862d18ac50b6e2b0422a8a6f00022b440168335002a20f456397470fe628fc5228a3d1492026c638899d177e346446688353192302c30e8053159612fc357800115a20cd42db8ac1005a2a2c0ed8061159e020ca0493c110aa10e47e0408383b61abc041926d0dc2105c2bb847508ee621c05c837f0fae2152041c73f25322944046929080c31edc44f8d131115014e34e8cd9053e5032016c00115a200b456586af00a61edc3b487371d662b040308823158a11540418a6f0ba6004c44f8e0d148a267423c85232d25020e0308823158a00b456580530d5e1da47598ac1002a2b1c2dd8ac9011e4df2030c02d1596014c3db86af0ed21cdc7598ac1002a0184562883d01062ff46c3808f92a6291c0194083913e222c343969280c300045688053005a2b2c357804529c62b4c6c994091b2e2a92029c02d1596000456880530e7e1dc402ecd7315a5014e00a8ac7005a2b2c56780531582000456886af03fa01742dd85a314de4114562882d148a267438784550db6105c8e0405d802a2b1c0168acb159e014c560800115a21abc0fe8ac90a62016c2d48a6f208a20bc522899d0535016e0008ad100af2ff45c2800a80a7000456886af03fa16fc21f85b70b4a29bc8228ac9158a2ff44188a3f148a28f45238c71119234644f7858526aa4dec0ba809900a61b840d98c0b08b24394104820b057e0b1405c90490cf5014e39f8771231d00b60008ad1005a16fc2db85a514de01465648bfd1c4100b60008ad1005a2b3c0fe805116c220ac51e8d19148e00545638ac10c0a2b249be8ac50c4e16a45374051805a2b3c0008ad11daa2b4a016c00115a207f4016857d0b5216942d18a6f208a2b0456480131c1a28fc5238c71120e27bc0228ad310a6215cb4d875f0eba048c5ca88fd0141011641187b7112e31cca8c81cd111900b60fe8015158e00045688ac5005a16fc2db9045105e28fc65f80452ce6225c6398aa5143e2afa022ca3f18e22b2456988530eba1a740a0402d802a20f40168a6f0b762ff4cb98033800256fa016cac1158a1f3c0008ad1002a2b1c0598e0d0ba6291451e8671133a2efc68c8585001618c434e8455053e1ff2005c015107a65ba000c09314de016c545800b00c22b2c34e803315aa005405b8ac715920004569802d0b4e16f45628bfd107a2b0422a937d034a004c0418d4d1396273c0f68045196e25b44ce87111b82177c2f08dbf233a12dc029906e805b00cc56a8015158e02dc564800115a6018402d8a8b1596002c0498a6f005a057c158817915822b3c44d80450b12244c4258d29158a0c4c30e858b1cbd00060198ad5016e2b2402d8a8b00c2002c0498a6f005a000444a8acf00a216f4425832300ba175430e8341059205e402b838d157e2fcc4548e071db228ac51689ef119a40bc1c1962680bb00cc56a8895005a002c02885bd1096016c0498895005a0d0402b838d01220d7a028c001159e00cc56a8895016e2b2400a8ac700c2002c02d8a8b012629bc560870b08b643fc562403380b62a2c0308acb00a22b4c0008acf00662b24433808f158e197c5318e2d2f3e29a44668a6713de1234005809314de3d44130805d2c4e3c148178057078a41241ca8aa4811f01444798ad280a300b4028806110a2673c45393811582002c2dc884b06460114565886700b62a2c34e809314de034c2bf808f0d6a676455f857320b25b0c2c5893319921ec452a8a5b028a27e44668dc106e1023e028806110a2673c049800b0b7200b44539381187a2b1c047861d0c662714b43408f80b62a2c0308acb0caa014442899cf0126002c2dc80d3005a229c9c08ac1109619c402283dd0d3a29bc8ef9059157e0c4c562883d08aa128495889970ff90146030800b10a2673c0228acb00b62a2c0498a6f005a2b240288ac10b7a1bfc4269001068215fc32a8179093a2afc1898ac517fa1a7433b8e5f13d627a44f3839b1c5a31c461998512606230c5c34051959201840058851339e0114565805b1516024c537802d08de014456285a72002127455f808f0c3a2414246408f812629bc0bc805b00c203b472f844715490146009869d08aa1a3432392b123be1ecc4fa89e7132e46b46df805123da1aac47140618126016c005808f01462b045378061158a11545458ad501562b3c1cf8ac917fa05e49588e148157024c02d800b011e028c5608061158a2b54324865902ce2b1a030c08f15aa0184005805b1516024c01685a701561bcc567879d0162107ccec90013226162c2b982c9280102c60308ad301561bcc567800b0126016c04780a30b4e2b54016848b2f6610e44f08acd2846035a055c00b0126016c0168c6f0682002c049805b011e028c05584970972359c04b91b3088200b4637832315aa2a2c53780b103ba1b2418f92c702020dfc55f8573159a500c4be8acf02f2138456440b18126) (q (ReplayFast.packedGroup 6 0x2b0a01fc03f00a70004b188ad0807f000401f8ac515962b442c58abf14de2b04047869d195211545228a3d32e64b643f98145017231fc4ce8bbf0db218c417380531b7e439201fc0010ab22c7458f814715b500f63db889f0ca656ac44588170d1e20649e6853f007a2dd403e95b3016e04e409a812f02761a6454b803f0e6a148439f80af1ab2117c0d440af800204ec09c85d1015e5e1cbe940af800202c4bbf968f105e28fc6388186807f000429f8653113e56ac9e687b71116205c34795b3016e04bc40c813b06f62a5c09c8b75007e00f403e8015158e1f3c263872b2fee202440180bf015e1c0c10e94db01662b44000977f105e28fc6228ac300061cb205bc7b7002a037c30c40b180022c7457d8b0d29a22d0203ec07d113e1abc3db87690e6a086c00a96930a7e469c058913500820f3cc8b40b1800201f444f87b70ed2086cb49853f0d5e1cd400a8545099a2dd405b82011122317c30e86870492099c0d786f715a2219c2c98b6132e620ba03ec25f043609543db87690d5e1cd403e83cf0082131c286969310f611b203ec25f04361edc3b4816f0d5e1cd4058807d02b61b8437b85ed193a139c9fb407d84be036c073821b0f6e1da40b786af0e6a02c41128221002a2b1c10b91a709ca4fc405e8517196608541bb807d06fe5fdc5ae882d012e28fc51e8c711a32215c0fcc2031671036e12f80e7044a088435787b70ed21cd425586bb002a2b1c43387110f9e036c2c99747147e3114638896d0bbe099483281f90ad1036e00082711032086c3db876904be05bc35787350162039c11080151d6605d42e9887b035a0ddc06d84e527ed09c600087b70ed2097c357868f044209c475985d3035e2782138c7b704be086c138889306da342a138c01510ce08842c982250d5e1edc3b4873509562b1c30e85df1a862762136cac115924df456242678ed21abc133425f8d5e1edc3b487350436005412f86f504cf1b74304815a84bf1edc35787690e6a0884ab682250956086cb49889704be00545638829147e31c44b685df0ab2618212fc015158e09944148a3f18e208eebd1893320d5088611286af0f6e1da439a84ab0436005441189a7112e08ec110825f007e0ab48d388930c3a099c2d481ac84cf00545638829147e31c44b68abf0bbe154c4998b0e84bf1edc3b4821b0d5e1cd41108823002a3d34449825f234e645a12fc8230f6e224c3b4821b0d5e1cd4b90822190462ee40b7825500823d34110423b8f6e1abc411821b0476224c12f836d29c5097e41187b70476224c89a87690d5e1cd410d939f0dba1b8437a805f2f5508ee3b487b70d5e208c4d38897044a086c30e8f4d04aa20a451f8c712d122b4c71097a2846f07e4b484233800200545638b1d0ab203ac2ef422580022b42110c4c70a2a60642d0421b8ed21eba109c015158e20b451e8d1920ba365c5564211802a2b1c9198b0e84174fc442742078e6e02c439a420580fa5fda101d355163d080644f863b02b107a6b3b84f102465374aa793f72bb1079e2df850e811301940448c790af21ddc5b741e390722be20b2d3c11f0611840b28c0483bf05dc5da41a18342081a0e9c941052d073633a86770a62084a0e0c3f909ae13e20d8d3f10e5e11b20aec24f06ea0de440d93f12daa2e44207815c835f1cd45b484c11e9200c20d6cff509ea139c39a41a9815e5fda0cfc667264106665498aef22262c6a090c12110d5063619492dc82f70b4c14541438592360c1f9814302ee4124133409b9d32026c37b837f1f1505d63b486af0e6e3acc39a956d2d2505be35b94c682db1a7419495fb0222070c1718869289622dc1fb8cda82d719dcc0a8167a93e214a0afc2a90da265b20abc5a523b9053e40d93c1061e2ea2093d2a71a79048e0459786821f1ac4110410b98e6217c082ccfd049e3d42076c88d09ce2e9a073c7b7112e1dac6ee8225111a585c1d5881701bf139c81c40dd8c1e1df206bc329105628fc65f90d300ea204c6c040d3849e3d3a067c1d71e9d0336214933a818f1bf408540bdb026037a05bc5470dea200a058c255049e24e402084bd24222222055c75d1729028e34e8c57123102862df86e881371dec6ee84f12c2d02663f087db04e213745ca4093905a28f46478801170d0246af9905281071acc5294045808a16fc2db85a500c32ff4564808314dd011600a8ac7005a2b340008ad1158200cc33885bb0b4629bc562883d008a1f3c03080911a32161435287ab1a3245d45fd84550dde28bc0cb940d1c1a30843fe40618066168c56285bb158200b45668061012328f4047c0012e9101865fd8d0e80af25fc173823a808b00cc2d1802d00026332019cac100022b44564803314de011456785310121011600080330ba62b040168ac914de011402b8ad280b75a6ca774057802a2b1c0008ad1104629bc56683352e8e05e47108d97147e29145238a490c3a18843128aa518e22efc48389ef119a24cc42988571d2a190455f874f07363b9ccec8b950d361bc2022c82300022b4444b9673043e2a9455f8d8b149223348e883bb111e48647a640338b52016a016c00115a200b42dd85bf0b52015a016c02d151600045688a6f00c22b240198ac10ba6023c40d86af0d6a2b2c4148a3f148e29246558c7113de23340228ad310b2214c42b8acf0e7e1d7c1bf80930c3a) (ReplayFast.packedGroup 6 0x2aec194808e82836064102400180025dfa075c00101d504d600098b281f3000419640ed80025e22072c0012c15037e0008e4c81b700041a340bf80022cda05ec001115d02de0008b48816300045a740af800222aa047c00116a901f600088b080f7000457d405d8002174a026c001163900fe0008824807b0004387402d80021c1a00ac0010e11003600087110f9e219c00a8ac70f6e01f401e80b700ba02fc0168593001a013459b8b5516822c740758b0d00f62ec40848147082e00fc701404d90ce164c00a8ac70f9e2b4c0269065160a2c047da808f160d01360578b31162a20a434e8d93290a430451f8a45147a0e1c1cd8399084210a44b68bbf1a32235c609890b134612dc02640af815e429c310939d1052364c69e8a3f148e0e6c1cc8429000627bc9018e94815f365c710800313d228fc33b8675105a0f9c42b8a55149e05244e0895911e25a442ef89a318ba0fe4887407b8002219c2c98015158e1f3c59b8b5516822c740758b0d028e04245d88afb0e0600fcb48842100f627ac4f48d1d18e225b4605929b080608ca03dc0010cea38442918a830006006c4e584a308964dea01fc9bd188a270468c89e914aa302c33a929b2405003600088670b2600545638711007e2cdc5aa8b41163a03ac0068b0d153e051c34e8109176213cc2bf88d711b625bc48589a311ea2afc0b7804300f626f46228bfb1a3227a460980b080f7000458680eb166e0d9cb488077084238448ea8034807f00545638867105228fc5228a3d148e32dc622896d11922efc68c89ef007e2ce45a18b1f04ca2c3c1088aa10dce4dec605884321ee46141998459271d00fe4148a3f18e23114388803f046e2c1a01fcd9307320e6c1bf8829147e02bc638893310a6365c4b68c450b261d7434e88d72182242c16e804d09561cd439c86b70d6a5eb418f80652f420d1401f404d8bbe17940a59560805b1edc01e80b700ba013435a8217002a00b40d6400d80021ad439a84c70956003400a8ac716aa2d0458e823301b61a742ac89d912aa081c5e5894514b20b7497d404d800202fc02e80b7007a01f43db804d00f62b4400a8ac70e2220a451f8a47196e25b406f89ef069205bc02180af16722d0c58f8265283e19dc34e85590bbe17843628177038102be51f8c7110a6215c6919763155a2ac465180ae80f7013400a8ac700fa00f405b80bf0aca01743db88670f9e01ec05e8829147e31c45698d23007d02f60008b3716aa03ac1148331150501ee1128829147a34640268015158e00f405b80bf00ba1edc03d801b0b7e039439a86b716b602f2072c70301ca139439040e5899a565c25340bd8b7e006c00a8ac70af610ec30b8715026a0c8c072809703f2365c4a5821280f702f46cb8aad15624df4554404d802a2b1c03e803d016e02fc02e87b70f9e4f04026822500f60284091837f1b2602f672c80bc80f7005456387b7007a02dc03e805d017e1f3c11282f70aca219c01fc03f16720994cc1403f8e2201ec5988b1514f61a744148559066a364c51f8a45147a3b44730839b073225b45df8d1915be1d7446b8c130b0a05bc48589a3143a010c07c803f096e179203dc0ed162e1f2453b8829066a05e47108d93148a291cbc986250c420e6c1cc8bbf120e27bc46d88d70cfa23d4471920300f611cc14f40ed8ab2187c7108a7d0d3a023e4148147147e0504739404d800200545638565009a2cdc5aa8b41163a03ac54f80010ab21a740768043009e05bc4e5808f15cd03b62ac81470afe042446b890b01da11649bd89cb1a3a31c44b689eb1266178479080f881db236c4c48559271a22ec0f681a5085603b4611941b181504261cd8108828f1d747398a5f13d24692076d38d11b6480c4c486750856274c4f5404fa0ba15640279185128e25542f0403f88b200fc1fe404d905228fc65b8a4713de28f468c8a45177e23244b68015158e03b459c8b43163e099455086770d3a15649bd8c1326aa3c8433a833302ee177c2f08459009a13549c740ed80024f0400a8ac71b260dfc0a380ed02de5e34c5940ed905228fc63897a3047603b20a3d3c1298a5eb439b86b7095a078205fc0bf007a005405b8610817f02fc03e87b700ba051c1758823201a64f401e80b702b600b40c341a9966225ec33e4187af9215ea0adcbb909d6207c02041478002089405b977f1d122b4a05fc0bf016e08944148a3f18e2162c42b414588c616cc75b40ed9c4241145428ed114e1039e4118f4d112627ec1e840df997e64d46bd40db80022d545738233139a24ca05fc0b715a50176112873f016e017205ecb39163e2e149bd40b99e9a22047d840b78ed6377444b80b70ed6039c3db801502760ec4140827b045e572c35a8d632bf102de3b5889701ce1edc9cd8865251203b427395a68163480c33a40af8eba0502047c96d0bc231c414e885706a225fa01fc29f0f6900f601f8ad3044a35143db803d040231b455f403f913e0a3a01ec00115a200f45e58abf0f9e1edc03e889f077600f45e5828f007e2dd42a38ad30b1631dc4e480530e06006c2e29410807f2dd400a8ac7011e000401f80b315962b442c5883d157e2b04562869d105e32a422a92d9149265cc3f98c7f028a0b9c4668631267a3c72047c001002a2b1c01f80b32efe2b4c5658ad1107a1a745b08829218228fc16e800310e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9165628633204908b6634935b162908ae4168a3d18662b542b98c691872644a102d6770b5246a42228409313606920fac76b049a0e344308f5105d6554407280850269072e740950b1d6d0656275874b17963d34b0d40edabfe57e206fc3070225002e112805305621814aa7832301be03b400540e9875a10ba005c0530562553c3028bfd01d220a451e8ad51a32002a076c8670ae62ff48ac40df874e4f4a039c6231979006e00d90bb0cda20c451f8a45196e283475f8bbf019201cc59f8b3d08fa29f45c98e5b013a5f6c22588230c9e037c3ec90230e3a11cc0ca80ed27922c1a076c831147e154c1028d4b146201246b640df8cda1cfcba5860504b22c1c5528553318101ce33686c10e7e5d2c302825905b22a942a98d4b31820bf4039401b8cda00ac4188a3f196e032400d8ace81932bd40f1933a80572ccc39e8b30803720c4522899d148e27bc75f81df0f2e156a00ac02b0c9e13ac306854d1046006c00a80df035a032419e886100022a94032866309d60944112833f157d0326bc692892009006e30685a51046006c122928903ae05940d68461201608ac18c402b8c1a226427588970a9a1694411859b0056006c05095bd2d1a289a015c225112e1694411859b0b2e1184c19860d113213ac2a6802b1f064a240e880e4805700542d288230b36165c2309833005601943368aa5000248c419f80a7019203ec00484a90506105c076401b8056208c1a082450b3648c4c19801b01f6032c0e581f5059a08b21a0c4610f02006c805433f85be6572122cf4d10460b3419f824506790cfe4118f4d110221f4cc8833db0de375219dcc6901b10cae37b834c8513206c35b86b50b0d079e10a873a828f041c081903b04e9040e10b86b50e6903ae10a995a818f206c35a827506f502de12a87c30e6d024639a868f042a00c2047c82929664eac51f8a450376070c4b68a0d1d7e41fc08140838aa6352202ac51d0dfa0cf4ace80550656051c047833d23ba0194041881b0d6201640f380912b66031c13e82890e7e0dec19d80b701d62d6219dc32b16a22adc79d978a81d7024411080550656051c04780b7192a2c7a048c0550656051c047833b105a031c04840b780aa0cac0a3808f2b6639d4063408f816e02c40478ad5009a03ac7dd86330441079e02a832b03ce28da19ec32b028e01542db8ad501d60cec063882901232b5451e8c330122409219dcad501d61cfc19d8fbc81d702dc058808f01d63eea19dcad5147e28f46388c3310a65af2195c6fd087e0cac5b2881b05521b24b624147844a051c5698317b07e39820a3c1471549079e37e801b03cd051e37e843f044a011418b8a4c80ab16942cf808302ae1bf432e86b13066166c30e858105520154afe886b14c231c4c18808f028e32f202ac5810b4a167c04181570dfa1974358983330c6112c02c843f0eee0aa440d806512060cec02a8c6715a9015637e8ad50cda2a9414f802f09ea1a240298be70dc661ac0d9830329a601544b0433b8b02020c0ab86fd0cba1ac415480591036019421f873f044a031c371956b036600045528be730d6314a19ad2f5045d0cc6077837a865b0f0c90f42d38d9e4d72167c229046600c2123c11300b106ae13b82cf17010506b3b8439278259dc278829f256e04bc0ea814082f70c6c18f81db01b5018e4338325017a018c10d826504be218401881d9048e05ea031c6f7062a018c08382750d621b6c27881aa80c71bdc0a4826504be102c2678edb006214341698062864b219412f9616862b1acc79942998532163a189c6b108721b6a186c4d3061a44aa0afc6f703b634440af86e28623022ca71815f26550c3e00080d505610c3611c961706e90c2e087978c8343220c4c181a08613527461f8b70860f00ec0d08c8684772dc44c0869f17a636941ff8dd2843708ec10d804082c3058408a42fd8e822a02178cb1b16321d0c58f42db96321d0458b42d990162c2a168ca0d12da204c408872306ae1792035c82b148e27bc5228bbf2c6a34f421086e708ba0b144ca898f00d623b423f907e858b11744c88995116e07c447642bf89d618345e5961702150aee298867c856b1a9499e969685671a943d48c2480af28fc02b8a3c84ff1b6c37086fd1375077e2988ec50fc20b0413f84530566189447388d50cfa077c0bc9073320909fe29898d91d8a11e423a907304fd0ace298867b21e6077a158cb610449084e3ed84dd0fc107fe31482128047008c0ff414b82964c120b8c82302e105962d2816481531d0c05440e981d20282156c02b1f390a7e2eb8616853b175c30941178bae045a004c5d70011044e2eb81128537175c26842978bae133208ac5d702290a3e2eb866484eb5efc56342718bf22b1a133c5fd158d09963008ac6820f041c563410d821a2b1a12fc5ff158d08ee32d8ac6846f191456342338bee2b1a117c5f5158d08a62f98ac6844317c4563421d89922b1a10dc657158d085e2658ac6842b130c56342138f3a3f12108c0050fe9081e2d98594840b154c2e6420380a61fb20b2c80d02c9080619488ea83571bdc0d541f989b614d2074c5c501d107b627686bc83c300bc4f841458cc205120e0c6b508c906be357885a835b169452141a5904613a20c3c6b31d15056e1e186d481bb0bc406e41018eea04020a5cd6b016d05262f78ac6828f) (ReplayFast.packedGroup 6 0x2b34454808e80f718140058001105a28f468c801b0cda042c5528ac9148e27bc51f810d2c222cfc33685590b060d2434e845921820b8c855404d803658443368605022e01ec05f804d1d7202c208bc00b00360456000810b158a20ac51e8d190cda1564cb7410d82ee34fa085c60517f90416437886b07761e5408240fb98e63d4443085e1049e0cc2076c6051591006e56a82250016181407680d900024b4c000862312ba2cc456f8ab100360e044158a3f147a29244b48c33119a0d6c6a983ed01ee176c9df9169212503b656a822501da181406c800b0002037c639882b197a28f43ca8c3310de0eec430810a81db0894005800118aa03a6c77860501b2037e3118ac881bb446ca5585668193051c08695fe815b002c55240a7a352507439d40a580025aea010c29917bd002e9d0800a80372cec1e08ade802b20c451e8d1904da19b2008cacf18762b52005c2250016006c00a838d0022022c2df880d063e008433686051ea2183442f81d10af610c4052814501f60a5cc4d40a58cda20c451f8a3d12da34645648ac5012b4d5404b97f701de33fa010c0110036203409180150116083418f97ad0b7e0e34112800b010a181406c8f510c1e183405e81d10af603b4218816930325fdc0b081150b3205542e74011802a08347a8801b002204d440c93c102ca10c406480450af5004600a838d10be0934302860f031218347a880d90036089400580650aea5e3435a80212ce658a403081170022208c0b294e280231ad40568831148e241c0d18735081e402c008820280c30bac07f86670edd008600a838d10be0934bc685750af2019410680d90c0a006c112800b017a03240fa846100420044bdc84a4804315cc4158a3d148e30cc4838ac918d237dc5434015803608941068015011616fc40694c5036642ec2bd84172ec1005600a80210c0a0834b39866d003608940058f510c1a0b6409a8819278210c404a8363089605944188a45147a2efc68c8ac900c22b3a04ac0950cd901869bd8e5b163100560108605041a59cc336801b08de089400582f70aca3d44306857504c2018485d84eb104600542a68165103a072cb16861d0e7e0a1c0728319105607f42088a3f148e5e3465b896d13de062c14886c30d820714490898b24b6177c2b0855f117d025614d85170a321252030c60500c1008600d8021011616fc40686050246531410697ad036603642bd8417010a2b2456a90bb18d233a4565408587763e342b94021803600841068f51010a16942bd8431278204d2042c0210c0a0364112800b05b20a3a02ed3af10d6188c58a40218036181401080d900ba0894005822b1ad215e406c808d0c1a00c42d282eb01ba021420d80e52f1a1c0c23081ad0a7a0a6c02084151fb2205c2cb405d844a002c56a95fd00e62b22019c25132222cca010c2252e8e181451e8a47186627bc06c8021159215cc166822d146900863028a3d186603640198d691ea2019400d82eb01ba02140d5841b01ca1c0c0fd823100220082019c24515a900b619d8ad48043291c4838202803f5d1c51e8c332d722b5200dc2250016083401096730c0a006c7a887790c1a007c1028831148e27bc06c8ac1159e2b147008ac88057204c2f2401f8056002c3028225041a0084b398831148e27bc522899d1d7e183c0c4801f00363d443bc824d071a036416c813510364f0408b805d159200b404a803b03f600cc29580db159e0c8413c87370f2a077c560403384ee1cec8d48032812b206c6b3866725fa0924ae5405d80ba02b42bd81a316d100ae112800b041a0084b3986051062291c4f78a45177e006c7a88779049a15d4bc686b5012a208c052844b081e1cd43ca8acf15822b242988cdb035100867a8801b0ef20e34106860d0c1e03643028225001602f406f808b01d20084076828f2cee16a4a0e91a9088a51b401594c5014e20645fc428f8ae605a64188a3d18660cfa076c2eb1fa2093c0f08c872dae044c14b80ec81bf006c302838d017a083406c8225001607d42b9882d147a291c61989ef15920bf46348a348193181406c828f1ea2183c1c680bd0056062410681f5015a0f4c08b816880571ad4aff90392b96131cc3a401b841a183430282250016037cb39801b067a59dc2d48417088a10240158eb70c3a20ac51f8a47196e27bc0648e31159d0cf610680df2ce6006c30280d9044a002c4188a3f148e32dc4f7833d159e2b147008ac0867b2ccc58a8b310a161a7c2ac86c325f206cc16e94c480370cf430280df2ce60834112800b0036105c019c0330af504a62858128867b037c19e88230aea0894005820d2ce618144188a4713de29145df80a508962b3c72d855a867b037c04ac225001659cc3028831148e27bc06c8acf1592073430f8094860f0f3c08940df841a18343078f5101b21814112800b060e022c19e9677088a037c564882b0ae628f46198c6915a9037e17592c701be078219ec831147e28f44b68c33067a15cc19fc22d15a90cf60f08db301de0eec1168b3b16420b342884135863e074409a42d9841a18347a880dd05b10c1e00582250c0a03644168a3d18662b2417e98ef1c422a1a17ec62315a904d609a831e85b30bac963813583ae04d2166c61f0c462c82141caf526fa2c5a094c02b16662bcc59a8e5b08e204a2128c62330b9079656f81e51d5d)) (q (ReplayFast.packedGroup 6 0x1ee02f8acf315e01ec0108829148a28f45df8c330afa0f0c1e2867115962b04213809710d6487c34e8c1880f720a45228bbf0f3a01ec005808f1581025e2a98d3c811f2b2cc5d939c80f7002c5768b071d562c0202fd8af19a5013e90287e0809711fc025404d8aa641c2025c53311b21f8a022c2b3243d00ce2998ec4805b202c5838aab0d3e0ca44158deb147e291451e81c30376283475f8c33003100860058ac280373d3c19a81dd01f900666fd92070f3251940a8802080170894005802d154a219c302800100360064022843f009600cc3b886af1b4226bc13f81b30e6e20ac3ca8667147e2914524813d197e3afc46488cd1b362b7c5728a8d0592381c76282090a5207bc1e5825c8067006c0058605000200b43368aa5003201140258033009e015421f86bb105a28fc5228a49197e3afc5df88cd157e0b7c1c08d9b060201942bd85bf029643f43cb8b930d4a48d404e933f0ac20132019c055168e2b9416f838110560c9c51f80651462055c019404f80aa00044ae8adf16660e04193923500ca15640ab8b1480973a643bd8f51050a0ada022c019001600b45528001003601ec3b886af01da012c4158a3f147a32fc68c8097009e538c02f83810d9610e4220804502e204cc11a405f8d5e20ac52389ef148a267475f87710cda2b5c0ef879500be1874155404f905628fc65f8a49119a28f468c8969001a19b456c83811b36029c0478c03036642f46d0803d082e07f4056804f15dd02b64158a4713de29144ce853108f611d42298e9719e1025e552866d05ba0b7ca718ad726fa284a044c00d159d01ee005802d0cda18140008ac900962b044158a4713de29144ce8ebf017d013e30f855926f646444bf86a92515012e302802d0036012c0278acf1046225c74c88a11ea2183414282810a92043c40484670f7e3d3402089fb26ad013e00d877b159d012e005811500590066005802d0002006c00c804f087e36840d98aa510562f940258877147e32fc68582dd0606019402291dc809f03b400d802d2c22006402a846f17ca002c33680010d7621447a8860f0c1a2184130807b158a20b452389ef147a34645228ebf147e25b430f8559021a3c846058675011214bc0278a9b170e10943d08e06809f20b452389ef0c3e19d42978a3d1a324dec22c8c0b1e4204345228bbf0d4a013c8b64089968e08f4901407bac222a9441181570b4a13ac0ca8bcb05ba022406e40338ab22c6a00cc01b001600b4019801880971abc3b78f508033002c000802d01da5844552866d00962be457b8d55086a1a945228a3d148e3afc5df8d19120e27bc04e80ad15de208c72d844b0cda006403d81cd051a16a40d240199cb6112c30e86250b2e16842d4809714e605e46d680c30cfa14bc82493ff003102b630f810d18160ff47908675009e14bc8b6404b8016000401680ed105a291475f8a4713de267433680bf2c222b3a019c6af17ca58447a880330ede00f443b82f280671abc3b8866d1ea2183412782ad33161f2c21c8296805b006c302800b005a1dec0588033052a1474bca871901c25e62019c0b1015a006c016877b0f9e002c30280010aca03640198b3b15fe2bacbca80e3070207f437b83151052300c1898043147e29145248cbf12d208fc5df88cd1b36029c0d990bd169a28c415a82b311ce00e447a88bb12a2012c0dc92788067002c0008c1d0016181400d80330c4652b2019c00112ba2b7c1c080b510561bdc51f8a3d197e30cc17f8033036642f2058cad50016006c000802d01b203b44158a3d18661dec311886f10d603a41dd87950d5e041479e87370d1e585c1d58369016103167ca8acc816340fc7ed86f7074901e617091b4805b002c302800100361aec2b28ad5017a231c5f280b10782031416f838112ea03ec0168a6314c229a44af8cab12d223346cd830126623764714835900fe063c0e38047124223e403c40fb98aa0792062c00b0c0a00045588c55005902c656f8ae315ca1e6403980d8814f03d4ae1401b80360892047c3bd23f9006e00d8aca809b22dc4598143185d006e026800b30d61814000801b154a19b42b2808f0e2220ac51f8cbf12d20634564869d12fe15842af80a7157d023e026800b30d61814000801b154a42ec5648967105628fc65f818d0cda157c2b08565148e29244f788cd157e0e046cd8a1f060206ec8848007117a24f44a6898d11ee012ca5e8045159a0aec047404b82ee012a053c3811b36300c0dd9109116624f447898d50bb63884914408f9056291475f8a3f141a1a2c0dd81c30aca4eec3a0841724b634b42bd872300ca6574120404d844a006c0268823011e18342d284eb2c2e2f2c0538c73057e3ddc43e86671d6e118410540a78c1a585c27588232c2219b47a8829b032a4fc421884610189023e565800b0c0a0004026801b2c222a9433680b1014e20ac5228bbf0252159407d808e814f16a44118c731eee217c7a8860f0c1a2184127815d014e2f2c0e0869081f720ac52389ef148a2efc4ce8ebf02522b3c05fd09d03bd02c600d9611001618140008ac11056291c4f78acf10fe2b22047caf915ee078c047404d844a0134562407b8cee19d43a4852f172d0136565801b0c0a002c000882d147e01ec026810b159211bc058866d0ab225b4831866d05ba03ea058c01b0cda002c55296110aca) (q (ReplayFast.packedGroup 6 0x74c11d4023805a18bc316984319a62b341e18085159620a411c8a3f148a28345df823a803f36e400f4019844a001405e80190046009c3ca812d000220ac51e8c3315aa2b240398032804f1dc460b813b0d5e1cdc39a827b17dd008e0028ad50016013c000802b00fe02745618023156632f4415862f0c5a28fc6228cbf00f629244668a3d1866291475f886d28e600dc013407b9256564201bc52f25cd009e5c388d931b20e4c339402390a2002c0028ad5009e0004015807f013a2b0c4158a4713de28f46198a451d7e32ac892807b0afa00dc4158a3f147a30cc052862f0c5a20ac5228ebf224a28f46198eaf147e32dc52488cd148e27bc5df8ca3183e337401180bf11da023c4ca8531004d02764158a3f1492233451e8c33148a2efc5858b3f156e32f404bc69d1d4632fc6228cb7054221b4a39924922be05b4ac8907124a501fe56a879d009e001456a917100163edc00c8001005620ac51f8a49119a28f461980bd167e4f3c03a902915ca099412f96171fa501d63d987b10c5e21a4150807f022244e2015c82b147e32dc51e8c33148a2efc5828b3503262cc455887a505421a7460f8c3b18ae21ac05a9575078a487c061802b00ea0ed2027c019000a02f456a800b009e00b404b8fb71d61025e4148a3d148e30cc4f79133012d00de439803721ee0f141e185291e2901ee00c8005017a2b544148eb11956013c000809d1052291475f9125148e27bc03d887321ee0f141e18f1480f720a403d8a3e813b18b42948036812f20a451f896d009e52746ef8623010648cc111883a811f2e5c33e407b814a2aba027c26504be568200cc225105228f46198019000a2b54afe80bd005a1214019c04f322500b60028ac8803320a451e8c3315aa57f47578acf0032029c5714019800a2b54afe8acf006615f400c8a3d18663abc0168acd147a30cc5228bbf10da37eca4e87a525ca23b44ca92e70a62396c013c401004d00b656a95fd00162c24583880b3036025c0164019abfa28f46198eaf148a2efc75f8a3f141a32dc5998b310a16631404e80188067002c0028ad5159e291c4f78a3d1866291475f8cab2bfa00cc03d80cf10da3744066808f07c21f6a067cb19167a18a487b81fe819b57f451e8c331d5e29145df8ebf147e283465b90bb197a02746e896d3011e1bac00cd4b7003101ee51e8c331d5e291475f8a3f141a2ccc59885cb0a16027403d40a5996e32fc1008c450f4a527497282a116e244e48af9590805b00b4585405f874e2192027c32504ca31e2019c00515aa002c5848b05161653fc580402585be0e049178d9a803f1f1446b401b8aa65642008caab336a0864b814005844a0014008822f004a550c3b588a5279a1abc60b801b1e62007c7a74025800a08bcaa1800b279a61ac0128acb18c22b0a012c0011839006e45288150825004656a8005002215cc00d96371599007e14287cb0e760ecc14b401baa860002008d3cd000b089400285730022006c7788ad5000230ea00dc01b004a033c00f401180360094002801f0ae606bc37e82b10021007e00285730066007c0528ad4806715cc56a82b12d75007e00d8025000a15cc06a801e800b00cc012801b000a1dc4357805f019a405c0cf80cf045e1dc42d5804f1e9e182c7e8881902b9013e3579617075610f40c180093009001600d80330b560094002800101a60ac2002cad5000a006c2378671159e57f44158a45147a3afc5df8c33204a2b3454583d927fe481c76282c90a0e0f1410982ca800b2b5456781fd01ae00cc2be867100162b0c4158a45147a2efc6199025159a0f645c992070a0e1e941e2921f281a154c002804e81af006c019857d08de0e9c11782eb15aa57f4567882b187628fc52282ef159a144c1e283c3141a2efc3528e5b0472239c39283ff1325034e17583a700161bf406a81db02f60d74645888313065b5c64f8973034e010411881630b32120c0c3926f0dc5033e37e813e819b1abc3b78f4e809f20ac51e8c330f4a2b3455288e700f248d2015cc1524821e94a064025844a0094199803315960c8c567801b0afa11bc338800b15aa00041588ac3045e1e7434e8553019a644c55f8a6314c229944fc8e2d128a25b475f8cdd19ae008c027802b0c7203d4919404f8c6e14042ef402b85ce0b94a0682c505820ffc02780f10055033617583a7019e0c62013c2691a79009656a822f00362b3c23786711596002c4158a3d186628fc65b87a505de305447189b111ce24a45228bbf1d7e1e74561869d19ae154c013802512fd02c61f8826b07d902b627d84fd1a61009e47180c3004e012a019c0ad15a9009605880250065013e109804e81872dc44718b9508fe0332056c0ad044902fe1e182c11b064bcc10983a0816b20b45228bbf07fa28f46199395147e31142a884990f4a2dc4473807921821aa48bc88b68163065c0f940adb15e334447f822e814f1e64c8940998e523c2416381c4812f0e9c17583bb1f1a08e4a2e8a0f13f232ac5fa882b03662d7a047c2db163501eea5993ad03220062016c02d1611012e4d8804a80bf0bac1d380d300cd006e1128ad500be15cc03d805f159e08bc3ce83c3078a19c40058ac3158220a451f8a3d188a30cc435863711ba2dc44718917003620a452488cd148a3afc0cd8001154a035c46b88d901320e4c1f9982d1bb5) (ReplayFast.packedGroup 6 0x2b342a98c450ad21b9c5678abf0f2e1d2472d8a3103be0fdc17382c4804f001401188230cda00842a9801110f20bdc1a483a705d61ee474c8b631b02019499982ed0366076c021881d15921a6c4168a4713de29145df88c90aa628fc3738acd159e2a2c3cb87491462453c8e282e916e100961768b8910b9008e0128019000a19b40108553002221e435d8829147e28f45238c451a3227bc2b4841700461f3c3bd832b05622b1430f937b1bfe3d1c8ed80ad03f1008e2a98a3f188a15a452389ef147a34645228ebf159a2b3c55f8bfd158a1a94518802321ee476c16981ce804b00640108011000a19b41d382eb16c658d44168065147e4ccc4b681a101de33fc5624019800a004443c8ac880232b2c012801100320bdc0058ac3000a00343368553273a2b244148a3f148a28f45238c45177e34644f785690ad61b9c2108acf157e1d2436c80270afa1a744bf82e7116e0b140a98cda804f2ff45628e2121ee46440ce4025959600840088005003200343368553273a0e9c17580ff0cce00942be882302fa02e4adc889300820eec4148d3d09ee28fc5238a49085231144f788cd0ad60194999831b03660c8c5648acf00d61a744fb81110f3e3a8a012c0210022001400c800d0cda154c0128829147e291451e8a47196e31145df8d1913de01342b4856b0dce1084032933303662b3c5fe8ac50e9243dc8c8869d1e2645b2012c0111591008e3a482e705a20b94259802280332b2c0028019112e00945668011004200143368553273a1a7c44b87cf157e20a451f8a3d148e31144bf80270db227bc026856905ce1d342108ac9024e22dc0bb89b2804f19b42a98c450d3e25fc173856908420b9445d89b505a212c4564804d273a291c01389ef0c3a2ff43f58ead02ee1e5402b4025874e0bac02f8cb5256e04bc0d0401995960044002866d159e20a452389ef147a291475f80210aa6006436c8ac9159a154c69e84210e921d049d682e7004722ec0114019959a006455f40239a5a1b9c4734019800a19b456780210aa64eb416e94b303660e9c9998b5f00ca58d2008c00511320dcc56580050cda00842a99543113224240088abf04b21cfc338801900462b3c56682b100a652cc9d6882903660b7451f863f29b5008e2a9939d105a360451f8a45147a31144b68acf1d7e1b642b4804d2466108408e80f701ea42bc45982c700961ca427f87da8033001433680210aa6550c44c890900222afc12c873f0ce20bdc00c8acf159a52cc9d681b305ba094c5af40198aa64e744168a3f148a28f46228ebf0ad201342108acf28ca2b3436c869f29660b4c48e89b10a660262008c2590cda0e9c1758f4f04fa1b247c68883079e00241234005844a2b540088023000a002c000882d147a30cc5618ac91bbe00aa008c22515aa004401180051a0600ca008c0190022009468482b100460014005882d147a30cc561802b159100961128ad5004600140058ac315964f3c5644023801600640088023009e00940028abf0e321bdc85e81d9006d0096357812d035e1bd480782152f563c44012402380460892027c25f002200643b580c92c2e2a5c0278063193e0954063973e80c7585c1bc824f0049013e3b580c92c2e00dc0a4824f042e1d8201bc25f004b0994018402395aa00443888005006e008c2b98001159220b451e8c33147e25a465f9913293a30fc3d98b71157e24ec0128aa48047004400c800b000a00dc000882d147a30cc51f8cbf188a2b24a4e8ac3009e0f0c55294b111ce2dc4565807b0d3a0a848af913912fe070c0118078809f1dac436879502de099412f80310122585c12780c6806f00640088037105228fc51e8c332056001400580190f9e004401b8ac30ae62b2455f991307d21dac31494730612013c3ca8103278218b431788ed132a238c4a4897f04be4a241328031159620a48af8a4514922efc46680731516075c5af806280e708440db8df480c709840fe81d7016206fc2148b96809f204c17382e515960d8445b40378ed603241d3888304ca097cc0940118022089200bc96d0aa6177c00b84b300f2243a015c62318d2048460a890d002e27a451f83e30ced005e2a98c450055004600b800500222b542b98033a7462b22008cad5002e00440198a3d186600140628ac8806700643bd882d2e8e0c8c00082b122c213c41954017959a1a9456a800b000a2b2401b8001105a28f461998ef0c5e18b452488cd148a2efc4648a3f197e31140088021006600643bd8aa500f61e9ca39991311ce018c46a8a8b1ba6471489c8393210206f416182e3041e27442248016806f20a451e8c3331de20a40028ac90c5a004400c86bb0f9e214451f8a0d0f4e442cc8983bb02b60214175830d143208e4132825f0e3a00c4130876680672ff4c778a631a3a32ac4169747061e2b14c5d98c880230044112401f996e007c3e28c450d3e0a84882897f05c64a9c2b682fb2d9900b62ab8555148a2efc51f8cb711ae4e344c7910517ee0842008c01115a900ae4b6856b025648ca013ca4713de28fc6228e053089008e210944a802363cc00280df005a18bc316800b004600040088acb105a29244668a3d186629145df8a3f004e025c5524027905a29244668a3f00ea554a008c00116122c1ccda80111556307c1a4882b147e29146698cb7141a2efc1e187c50072)))) (q (q (ReplayFast.packedGroup 6 0x405a82eb002e011c5b0882b1492233451e8c33147e31c4025806f187e21b43ca80791872663ca4e94670f5a2b3203cc7690d5e008a037cb611056291c4f78a3d186628fc63883c3078a522c5648e61226631dc471827307be059c46b404780020ce40ed81810131009e56a8001002e03545b08079013e1aec3e78ac300fe20ac51e8c33147e25b46388c45195602cc05a83490aa6214c42b8273182a522c0138c3f0f5a4ef40f584df09b215bc980804700dd009e4158a3f18e2522c51e8c33182a214c42b82730aa631144b680b506920f0c920802680f32b5400080b5002e021c04885470ce203545b086f5013e02cc175882b147e28f45248c7118662334561948b011e01e4436408f87860f14562801b8932023c00d40798f2a08cc3c58807057201e41f5837f0549024600086f5046e08cc103881717b24e440184087802e027c05a80b70002012c06a82eb010e1da435780bd004202b401197a1083a57fa043c00100961bd406a80870d621acc149827503c240f40f693f6810f000437a8bd927224fdc0188107010e0bb481e4017803e005c0488ad516c220ac51f8a45147a39845df8c3315962d8463b8273014730540514091802e024456a40a38736028a048cb61012203068218e608177000404585bf0af6099c138843100624b1c0e8827503c1005e00f80170182000405a82eb10e202de3e780978166025a001c0031585005e00080c106721f3c05980b505d602dc6c9801706fe4a5458840b78176030406187cf0166005c05b40c380020ce405a82eb1b2a4a5205dc0c10f9e02cc00b80ba8183007c56a80bf85ae024605a8091017b000401080bc812300044148a3d186602d401082eb1b2a220c4c18c9d0776327c1eb886d0292058c3ca8090816f20a451f8a3d186629145df8c71160e2bb45828fb525364c0c60c949d295e2464c0a810881231ccc10b872b016e024205ec257152e1adc9fb876d03cd02ee00080a1158502e618580008023004441440b78722000205ad447003d008e39a87370046085410e80bb2d2502c60f48000815f2a8c19b8a86815b1bd47c240ab982a01ca00dc5510035029e5678e71159502960018b0a813f000404585bf23b9027600b8b0a8137245459a4011947a346451f8c710022026c5648a3d1a3228fc638937d00d5026e42c8af881335a2c000401385664ffc0094097802e2b0a047c8dd2c321902042c02f2b65020e3ce947680ff0bdc000407d8086017a01ac693006901ee9728b7123e22e52039c2ef004a2e1a019c66f1ce50006000803280b71bd42d28157087e04e4254854300e5004e009805a803300645614027804e2dc426f84d9121a1e6a03cc2810355002e02581750f2a21ac436861d0c460eec138802127ca002c0d8405b80b6214a03ac79502e9017e411951902fa2f2c0b9805e806700cc1124005800a0502039c005053d01b600282f080d700143724063800a04da030c005065d017e00280f880af0014ce8404f800a23ea026c0052625012e00280ae8087001403e40418ebe02aa01bd3551a7e421c67f4033954a20ac51f8c711a46007a015c82b147a30cc5228bbf295e28fcbf2869d196e31c40158a49119a00cc9a783c5301622e40584033999a028a015c75f10aa09bc3614027905628f4619809f199a235a012c7591cc1008e39b80f3100a0a8c16a4021820e3f54064401f800a2b4a00bc0171051006e4168a3d1a3230cc6468092803320b400bc003147d00461418b308017085c0a440078aa63f5a002c225000e006c0028e9902760dfc3bd800d00222a94194866d10ce002c0118671053a20b42698f31147e28f452383490032311465f8d1913de164c561807b0dce417c00b8a3105fe026c58c8a9b26f611648c34017959a2ff400b4007800a0044552801f0652008c00d866d00421aec4168a3f188a154c2b4963500da291c4f786e7197e01ec5228ebf159e1d24003897e803f00440028aa50652008c4168a49119a291c4f78a45177e28fc65f8c450cda219c40882df05c2008403d963505f21b9c56787491b06007a011cac900420014336855300362264491837f124a0044c358aa5065220b451f8c45197e25fc17f81b30d4a2b346d084170ad1007e89c83cb2b05006e00d8224800f1a9c35488b7000e054c4c6907311d210b200dc011000a002c00d800d00022a943368acb1586154c4168a3f197e32dc9278acf04021e4a00dc0050cda00445528021000220b451f8c45003620b451f8acb003e2b3200cc897043d0046112800500221aec3368023001a1dc435780210aa60094411878f035e20a451f8a4512da3afc00c80831a7a105c17a8da10956076c6858acf007a0b749e0846f07ea103c2ef85e512fe187402380c10076039c3ca907321090096002866d0042154c00880230ee221e40128829147e25b45648d3d082e0bd425594d915890096002866d0042154c00880230ee221e435782f706920e9c17580b700c203fc5b181310cce010441681d51b021cd426384bd147e010c03284ab006225b40bd8119016601dc478890b2601008e4148027000a008c411857d0cda00842a9801110f228fc5228a47188a3afc4ce8bbf13de15a42b5841700ca0094564802b112e3a643bd88a106560ebc944814f03da207437a86cd0d62119c18e80db30325fdc0b085a08057) (ReplayFast.packedGroup 6 0x1ad435b8c6701b6035a011c023000b001416b4007a08a0302002c711000e0014013801b009d00160018007016a00444148a3f147a291c5248c71186627bc46690450052001473040298006018c0268ad5001f05e4320947302d5001e38880110006009c014802b000e00b4414801b147e28f453a8b0715222c04bf2800e805b000c0088b1115462d1454380af16423164704882f0d3a10a4210807100d228fc5228a3d271a32dc4648bbf1a321b0c8a79379181601045b8402b816a00840158011000641144158a3f196e291c4f78a3d1a3229145df88c918e231140138029017e2c445518b45150e2cec59096df1c12522c34e814d1e425e4c6f4842100924e3a014c0270e2200440019045105628fc5228a3d177e30cc0148e6118ee09cc00d8b1101462c1a014c0b5004200a4015c2cf015a093c06f40298022000c822882b147e291c4f78c710afa009c3e780bf16222a8c5a28a87167615fc34e87c702f25e4ca45802d0cfa4e7427e9202804f004400180db208a02d405b8e6118ee1cfc1bf810127d22e04bd680cc8037154c05a83491052364c69e8a3f07360e646228c7112da4bd442984df005223044d6891126020fe401a40119ae62f5c821808900210066006807c8023000c0298010802b000c029401183fa2b540158aca8007007c6b98015004e00445b087e9147e25b40018007012e1d0c3ac875b18ee017c0088ac28007004401387e916c219b4021875b15aa005451f8c45147a30cc638800331d22b0c56297790c7a154400c4011804e006c0088003013e00f40218743159a03b4ad9404380062b3a013c01b0e7e005400180b5016e021c07b808f01aa03c407c80d30dc2019420b84372f5620a40708a3f148a4fec6228bbf010252042b6401b8006369a00cc7a50125005600a80430035005605980b50006004400a873f0032009c04e87590e86010c5b0882b147e25b463b82731586154c02f4047905628f461980aa808702d40258014803316bc05b866d046e08a416780c901e2026420d80cf1702032c07a824b0b321b8420480e0802b35cc00a8019000602cc5eb809c800b19b405b873f11520b3c12780ad000a019a008c0030166010c0088047000e015c5b087e91cc228fc638896d014a215c3ac87430eb62b0c02fc0b31b02049401488db135a23d434b807680af015c0238043000620a46b98a3f147a291c04d8c7112da34644f7805e808f19b456a80730cda011c021803f016a021c04780f901b9011e0018ad50086013472780608023010c00180b500222d844168a3d008e01ac5648003013e00f44168a3d1a3228fc4b68c71011602d405b885310ae1cfc1bf831301e60254001882d147e31c4429885704e6291c4f78a451d7e2c6c0cc80250f3d01ae05a8003008600445b0882d147a011c52389ef1a3228fc4b68c7100be026c429405f800602d41a4806b10a633fc01b88570c3e156408f891104e6177c26c88c0808f30cc33680bb15aa00fcc7698e900de2b3c3b1804d0cb20182008c08b0086000c05a80b701ee034405080c9002209c2021c003008602d40238b6100ea2b5402f831680eb011c039cb61105628f46198a3f18e2000c5648acf023651f43d2948b00f5011e0238057816a012e05b8d9501f5011e0018043016a005400c804700be0b5a023c00301662b54026862310524564084809d1b26046c6b983c307b61d6c0394019800619b402b4015800602d405b80b116c2029a002c6b7018d000e00f8005016a000c03a80b70096011c5b0866d0f9e02cc00c4003816a001405b804b008e2d8433687cf016620b451f80030096027c05a80b7008e00145b08079002900060d08000820b2174000410382be0002080c289000103fe0bd800081fb342400040fb836a000207cc1810001035606a800081ef0abc00040f585260002079c2ed00010286050800081e3458400040ed82020002074c2a90001039e182800081cb124400040e3af1a0002070d7a10001037e441800081bb676400040d9985a000206bc2a70001034ea6d800081a35e1c00040cfa58e0002066c0e5000103269fb8000818b4fe400040c3a4de000205ecc9d0001023604680008117022c000407f80fe072205bc2eb000101de03f8076815b0e8c000409983ba0002048c1d50001023e0ed8000810f0ce400040798002001433680b500960bac18880b680eb00040ac889f05d6022cad986c91b6667745e588851909012e00f80050047003416b401b96c23982002c01f000a2b5200bc00100960bac357802125b6008c033821b0e620522002c001003602d41758017008e1f3c0028b61105628f46198097004e00fc037871731dd01be00082eb0d5e07dc616839c804f000404596772b66110494040058002006c05a82eb002e011c3e7804b16c220ac51e8c33012e0014c76807500b9006e0008027016a0bac00b8047016601e40378671044220a451e8c33007e0114566801b221501167668000803720a45228bbf01a20ccc1e283c3105228fc52488cd148a2efc6388a3d010e522c00d8aef219a2c640228cbc810f2bb458099b51f9101e600080b5004e0bac00b804716c220ac51e8c3300de01e4436879530a61abc34782ce80f319c45b0882b147a30cc5228bbf0afa02d41dd8079159a63bc56082b302a20cb203cc00105d6008493982ce80df)) (q (ReplayFast.packedGroup 5 0x2b3c0f5863128fa2e545b8828d003244440188441020a1cfc0bf40199f9e02e200bcb1b163201b4315400f800629fc5408a77170629ca005c007001a000c00a9747148e27bc51e8d19147e25b4655801300a619b45678ccd28fa009456288c11222002c007861f0f1a2cca00ac0b5000a006c6ca8001816a0014003800301b600ac33680b701fe03340468091002a00041838058802b19b405b837506ee096c02c803b0225004e0018053016a001c00280b729c603a415e80fe801b001400180b5016e003400880ff011a0214072929900620264127802b0516089c0134011810a0322006c007001a02d405b80050d5e538c3368003105228fc51e8a4712da34644f78053159e51f40128ccd11822444028800a801f3884564400b800602d41a48a77006e29ea003c01f002a001c005800f0016001cbcd8e60801f2b340548ace80172b540058007105628f46198a451d7e28fc6388acf199a1e9404180468017001c4158a3d1866001405a98e90c3a2b3c00788e50015003e35782150ee603ac9fd8149097609d2005c0c9016e02f41ba81073025001e0078007000a02d401f8044800f002c4158005000e003e56a882b147a30cc51f8c7129162b340088a3d186629145df8033147d001e51f8c71188a000c05a80b7000e215c1bf871f01fd001e3b486af25b603f40108007002e086c0a484e70191002e56180130016001400180b50036036c0158ad52b6620ac51e8c33001e000c02e8019148230e2007c82b147a30cc00e8a47016a292446689ef148a2efc51f8a0d18e20d24a39800f162a2ccc61c88c324721a946e183fd1ce600e44768751128226b48fc401d800629fc53b8df314f5004e005882b148e27bc4838a45177e28fc6388005000602d4561801b0052007406d802b2b66016c0118012805700bc04c80c48053088456a80239592000c4158a47149223344f78a3d186628fc638800f14dd006e04786f70206098c3c5808d019d004e5438aa3169a2cec57f8ccd0025006653f8f9514f5002e00280b501fa006456180050ed203f44158a3d1866000c05a80db03ee036400d800b15a9006e2d1801b01cd002e05a800b1591006e05c80992b65006601f806e80230f0c82d4007859e02b405b80210fba0b3a002c01f0022000c0038023000a19b400880030e2200648228e6100361f3200cc0b5002220a451f8cb718e2006442a837f004e06cc0c24027816e033200cc011000641144148a49119a28f468c8a45177e232401180050cda00640138a7d15322cfc58b98b728fa00942c28c0b24c62e1c46d81f103de247c03f8242804f008c7804019816a000c05b94e30032) (q (ReplayFast.packedGroup 2 0x3fa000c00b016a001c00680030cda001405b801101fe0004046808f001e0f3c00980090aba56ca009c08d0172038c08980c2801f003400a80b5000e004c00280032e8e28fc005801100020154007866d00a62914666808f016e03fc0468a3d1a323afc5068cab06ea0ddc11c81a701de005c2ac98c90b0a) (ReplayFast.packedGroup 1 0x225003e000405a80070cda001400180b72e8e28fc6228d9501fe019497a8ac28003001400180b5016e002c00080e90022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h105 h110 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2905,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,Z3784,Z953,Z953⟩,(R u1 Z1655 1),(R u110 Z2365 110)⟩,⟨⟨Z451,Z3247,Z451,Z451⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1828,(R u110 Z2463 110)⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4113,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),Z2691⟩,⟨⟨Z778,Z3623,Z778,Z778⟩,(R u32 Z1482 32),Z2188,Z2793⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 Z3028 121),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z992,Z3826,Z992,Z992⟩,Z1701,Z2384⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3301,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u7 Z1130 7),Z4046,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3495,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4131,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3660,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1506,(R Z2222 u105 105),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3096,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z3860,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,Z2406⟩,⟨⟨(R Z551 u44 44),Z3327,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u32 Z1172 32),(R (R Z4065 u27 27) u91 91),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1884,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4150,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,Z2048,Z2754⟩,⟨⟨Z860,Z3710,Z860,Z860⟩,(R u32 Z1538 32),Z2265,Z2846⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u110 Z3200 110),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3882,Z1057,Z1057⟩,Z1774,Z2425⟩,⟨⟨Z573,Z3380,Z573,Z573⟩,⟨(R u57 Z1225 57),Z4083,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1926 u46 46),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),(R u57 Z2083 57),Z2776⟩,⟨⟨(R Z894 u66 66),Z3754,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u32 Z1592 32),(R (R Z2299 u46 46) u61 61),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z973 u52 52),Z3791,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1670 65),(R u110 Z2369 110)⟩,⟨⟨Z460,Z3257,Z460,Z460⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,Z2471⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨Z1296,Z4118,Z1296,Z1296⟩,(R u7 Z1977 7),(R Z2695 u115 115)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3635,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1486,(R (R Z2195 u44 44) u59 59),Z2800⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z996,Z3830,Z996,Z996⟩,Z1710,Z2388⟩,⟨⟨Z513,(R Z3312 u96 96),Z513,Z513⟩,⟨(R u71 Z1146 71),Z4051,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1388 32),Z4136,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2019,Z2732⟩,⟨⟨(R u65 Z832 65),Z3666,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2253,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3100 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z3864,Z1034,Z1034⟩,(R Z1745 u66 66),Z2411⟩,⟨⟨Z555,Z3335,Z555,Z555⟩,⟨(R u32 Z1181 32),(R (R Z4069 u27 27) u91 91),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1892,Z2568⟩,⟨⟨(R u7 Z700 7),Z3545,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1428,Z4159,Z1428,Z1428⟩,(R Z2059 u72 72),Z2758⟩,⟨⟨(R Z870 u2 2),Z3716,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1550,Z2269,(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z425,Z3231,Z425,Z425⟩,⟨(R u6 Z1069 6),Z3886,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1796 u67 67) u115 115),Z2431⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨(R Z1237 u27 27),Z4088,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1941 70),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z735,Z3591,Z735,Z735⟩,Z1459,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2780⟩,⟨⟨Z898,Z3759,Z898,Z898⟩,(R u32 Z1604 32),(R u110 Z2306 110),Z2888⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z981,Z3806,Z981,Z981⟩,(R u65 Z1682 65),(R u110 Z2376 110)⟩,⟨⟨(R Z469 u66 66),(R Z3261 u125 125),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1116 7),Z4037,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,(R u110 Z2475 110)⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4122,Z1306,Z1306⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u1 Z800 1),Z3644,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2214,Z2804⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z3835,Z1000,Z1000⟩,Z1721,Z2393⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R Z3316 u96 96),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1866,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u32 Z1392 32),Z4140,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2028,Z2742⟩,⟨⟨Z840,Z3689,Z840,Z840⟩,(R Z1528 u96 96),Z2257,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3158,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z3874,Z1041,Z1041⟩,Z1751,Z2415⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨Z1196,(R (R Z4074 u27 27) u91 91),Z1196,Z1196⟩,(R Z1902 u69 69),Z2577⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1434,Z4163,Z1434,Z1434⟩,(R u57 Z2067 57),Z2762⟩,⟨⟨Z876,Z3722,Z876,Z876⟩,(R (R Z1581 u91 91) u96 96),Z2273,Z2862⟩⟩,⟨⟨⟨Z434,(R (R Z3235 u61 61) u64 64),Z434,Z434⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2435⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u110 (R u70 Z1949 70) 110),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u32 Z749 32),Z3610,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1468,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2784⟩,⟨⟨(R u51 Z911 51),Z3763,(R u51 Z911 51),(R u51 Z911 51)⟩,(R (R u32 Z1612 32) u64 64),(R u110 Z2356 110),Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u121 Z2938 121),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z988,Z3816,Z988,Z988⟩,Z1695,(R u110 Z2380 110)⟩,⟨⟨Z478,Z3293,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4041,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1843,Z2486⟩,⟨⟨Z633,Z3473,Z633,Z633⟩,⟨(R Z1317 u122 122),Z4127,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),Z2713⟩,⟨⟨(R u1 Z809 1),Z3653,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),(R Z2218 u105 105),Z2808⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3086,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,Z1727,Z2398⟩,⟨⟨Z532,Z3320,Z532,Z532⟩,⟨Z1163,Z4060,Z1163,Z1163⟩,(R Z1876 u5 5),(R Z2537 u115 115)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3517,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1415,Z4145,Z1415,Z1415⟩,Z2040,(R Z2750 u125 125)⟩,⟨⟨Z850,Z3703,Z850,Z850⟩,(R Z1533 u96 96),Z2261,Z2835⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3878,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1760 51),Z2420⟩,⟨⟨Z567,Z3373,Z567,Z567⟩,⟨(R (R Z1214 u72 72) u96 96),Z4079,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨(R u71 Z720 71),Z3560,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1450 u61 61),Z4167,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2076 57),Z2767⟩,⟨⟨Z884,Z3737,Z884,Z884⟩,(R Z1586 u91 91),Z2287,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3243,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1089 70),Z4023,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3418,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4109,Z1275,Z1275⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨(R u32 Z758 32),Z3616,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1478 u125 125),(R u110 Z2161 110),Z2788⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z3778,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,(R u1 Z1647 1),(R u110 Z2360 110),Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z3786,Z956,Z956⟩,(R u1 Z1656 1),(R u110 Z2366 110)⟩,⟨⟨Z453,Z3254,Z453,Z453⟩,⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1829,(R u110 Z2464 110)⟩,⟨⟨Z612,Z3433,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4114,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),Z2692⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3629,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1483 32),(R (R Z2191 u44 44) u59 59),Z2794⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3037 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,Z3827,Z993,Z993⟩,Z1704,Z2385⟩,⟨⟨Z501,Z3302,Z501,Z501⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3496,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,Z2011,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3661,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2250,Z2814⟩⟩,⟨⟨⟨Z368,Z3097,Z368,Z368⟩,⟨(R Z1027 u5 5),Z3861,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1741 u66 66),Z2408⟩,⟨⟨(R Z552 u44 44),Z3328,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u32 Z1174 32),(R (R Z4066 u27 27) u91 91),(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1886,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3525,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4151,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,Z2049,Z2755⟩,⟨⟨Z863,Z3712,Z863,Z863⟩,(R u32 Z1543 32),Z2266,Z2847⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u110 Z3204 110),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1060 6),Z3883,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1777,Z2427⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4085,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,Z2086,Z2777⟩,⟨⟨(R Z895 u66 66),Z3756,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u32 Z1593 32),(R (R Z2300 u46 46) u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u52 52),Z3801,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1673 65),(R u110 Z2371 110)⟩,⟨⟨Z463,(R Z3258 u125 125),Z463,Z463⟩,⟨Z1105,(R (R Z4033 u27 27) u91 91),Z1105,Z1105⟩,Z1833,(R u110 Z2472 110)⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨Z1297,Z4119,Z1297,Z1297⟩,(R u7 Z1978 7),(R Z2696 u115 115)⟩,⟨⟨Z792,Z3639,Z792,Z792⟩,Z1487,(R Z2196 u59 59),Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z3831,Z997,Z997⟩,(R Z1715 u2 2),Z2389⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R Z3313 u96 96),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4137,Z1389,Z1389⟩,Z2022,Z2736⟩,⟨⟨(R u65 Z834 65),Z3668,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2254,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3101 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3866,Z1035,Z1035⟩,Z1746,Z2412⟩,⟨⟨Z556,Z3337,Z556,Z556⟩,⟨(R Z1186 u8 8),(R (R Z4070 u27 27) u91 91),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1895,Z2570⟩,⟨⟨(R u7 Z701 7),Z3546,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1429,Z4160,Z1429,Z1429⟩,(R Z2060 u72 72),Z2759⟩,⟨⟨Z872,Z3718,Z872,Z872⟩,(R Z1560 u27 27),Z2270,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z428,(R (R (R Z3232 u59 59) u61 61) u64 64),Z428,Z428⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1797 u67 67) u115 115),Z2432⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨(R u121 Z1249 121),Z4089,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z739,Z3593,Z739,Z739⟩,Z1460,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2781⟩,⟨⟨Z899,Z3760,Z899,Z899⟩,(R (R u32 Z1609 32) u64 64),(R u110 Z2311 110),Z2889⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z985,Z3810,Z985,Z985⟩,(R u65 Z1685 65),(R u110 Z2377 110)⟩,⟨⟨(R Z472 u66 66),(R Z3263 u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1118 7),Z4038,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1838,(R u110 Z2476 110)⟩,⟨⟨(R Z628 u69 69),Z3456,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4123,Z1307,Z1307⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1492 32),Z2215,Z2805⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3083,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3837,Z1001,Z1001⟩,Z1722,Z2394⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1393 32),Z4142,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2033 u8 8),Z2745⟩,⟨⟨Z845,Z3690,Z845,Z845⟩,(R Z1529 u96 96),Z2258,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3875,Z1043,Z1043⟩,(R u51 Z1752 51),Z2416⟩,⟨⟨Z563,Z3352,Z563,Z563⟩,⟨Z1202,(R (R Z4075 u27 27) u91 91),Z1202,Z1202⟩,Z1905,Z2579⟩,⟨⟨Z709,Z3553,Z709,Z709⟩,⟨Z1440,Z4164,Z1440,Z1440⟩,(R u57 Z2070 57),Z2764⟩,⟨⟨Z878,Z3724,Z878,Z878⟩,(R (R Z1582 u91 91) u96 96),Z2274,Z2863⟩⟩,⟨⟨⟨Z437,(R (R Z3236 u59 59) u64 64),Z437,Z437⟩,⟨(R u6 Z1077 6),Z4020,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1806,Z2444⟩,⟨⟨Z592,Z3413,Z592,Z592⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u32 Z751 32),Z3613,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1471,(R u110 Z2154 110),Z2785⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3764,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R u32 Z1613 32) u64 64),(R u110 Z2357 110),Z2893⟩⟩⟩,⟨⟨⟨⟨Z187,(R u121 Z2943 121),Z187,Z187⟩,⟨Z989,Z3817,Z989,Z989⟩,Z1696,(R u110 Z2381 110)⟩,⟨⟨Z481,Z3295,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4043,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1844,Z2488⟩,⟨⟨(R u6 Z635 6),Z3483,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),Z4128,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3654,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),(R Z2219 u105 105),Z2809⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3087,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,Z1730,Z2399⟩,⟨⟨Z538,Z3321,Z538,Z538⟩,⟨Z1164,Z4061,Z1164,Z1164⟩,Z1879,Z2541⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3519,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1416,Z4146,Z1416,Z1416⟩,Z2042,(R Z2751 u125 125)⟩,⟨⟨Z854,Z3706,Z854,Z854⟩,Z1534,Z2262,Z2836⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3879,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1763 51),Z2421⟩,⟨⟨Z568,Z3375,Z568,Z568⟩,⟨(R (R Z1215 u72 72) u96 96),Z4080,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R u57 Z2078 57),Z2768⟩,⟨⟨Z886,Z3739,Z886,Z886⟩,(R u32 Z1588 32),Z2289,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3244,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1091 70),Z4024,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3420,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4110,Z1277,Z1277⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R Z761 u8 8),Z3617,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1479 u125 125),(R (R Z2167 u105 105) u122 122),Z2790⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z3780,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R u1 Z1649 1),(R u110 Z2361 110),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2907,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z957,Z3787,Z957,Z957⟩,(R u1 Z1659 1),(R u110 Z2367 110)⟩,⟨⟨Z457,Z3255,Z457,Z457⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1830,(R u110 Z2465 110)⟩,⟨⟨Z613,Z3434,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4115,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3632,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u32 Z1484 32),(R (R Z2193 u44 44) u59 59),Z2796⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3050 u91 91) u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z3828,Z994,Z994⟩,Z1705,Z2386⟩,⟨⟨Z504,Z3304,Z504,Z504⟩,⟨(R u71 Z1142 71),(R (R Z4048 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3498,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1386 32),Z4133,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2016,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3663,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2251,Z2815⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3098,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z3862,Z1031,Z1031⟩,(R Z1742 u66 66),Z2409⟩,⟨⟨(R Z553 u44 44),Z3331,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1176,(R (R Z4067 u27 27) u91 91),Z1176,Z1176⟩,Z1889,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3531,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4152,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2051,Z2756⟩,⟨⟨(R Z866 u2 2),Z3713,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1544 32),Z2267,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z421,(R (R Z3206 u122 122) u125 125),Z421,Z421⟩,⟨(R u6 Z1063 6),Z3884,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2429⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4086,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),(R u51 Z2606 51)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2117,Z2778⟩,⟨⟨(R Z896 u66 66),Z3757,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u32 Z1595 32),(R (R Z2301 u46 46) u61 61),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2911,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u52 52),Z3803,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1676 65),(R u110 Z2372 110)⟩,⟨⟨Z466,(R Z3259 u125 125),Z466,Z466⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1835,(R u110 Z2473 110)⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨Z1298,Z4120,Z1298,Z1298⟩,(R u71 Z1988 71),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2201,Z2802⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3832,Z998,Z998⟩,(R Z1716 u2 2),Z2390⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R Z3314 u96 96),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1150 71),Z4053,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1853,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z667 70),Z3508,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4138,Z1390,Z1390⟩,Z2023,Z2738⟩,⟨⟨(R u65 Z835 65),Z3670,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,Z2255,Z2820⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3102 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3868,Z1037,Z1037⟩,Z1748,Z2413⟩,⟨⟨Z557,Z3339,Z557,Z557⟩,⟨Z1190,(R (R Z4072 u27 27) u91 91),Z1190,Z1190⟩,(R Z1900 u69 69),Z2571⟩,⟨⟨(R u7 Z703 7),Z3547,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,Z4161,Z1430,Z1430⟩,(R Z2061 u72 72),Z2760⟩,⟨⟨Z873,Z3719,Z873,Z873⟩,Z1575,Z2271,(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z431,(R (R (R Z3233 u59 59) u61 61) u64 64),Z431,Z431⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1798 u67 67) u115 115),Z2433⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨(R u121 Z1251 121),Z4102,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u110 (R u70 Z1946 70) 110),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u32 Z745 32),Z3596,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1465,(R (R Z2141 u44 44) u58 58),Z2782⟩,⟨⟨(R u51 Z902 51),Z3761,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R u32 Z1610 32) u64 64),Z2317,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3811,Z986,Z986⟩,(R Z1687 u105 105),(R u110 Z2378 110)⟩,⟨⟨(R Z473 u66 66),Z3291,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1839,(R u110 Z2477 110)⟩,⟨⟨(R Z630 u69 69),Z3467,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4124,Z1309,Z1309⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),Z2216,Z2806⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3084,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3839,Z1002,Z1002⟩,Z1724,Z2395⟩,⟨⟨Z528,Z3318,Z528,Z528⟩,⟨(R u71 Z1156 71),Z4058,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3514,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R u32 Z1394 32),Z4143,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2034 u8 8),(R Z2747 u125 125)⟩,⟨⟨Z847,Z3691,Z847,Z847⟩,(R Z1530 u96 96),Z2259,Z2830⟩⟩,⟨⟨⟨Z391,(R (R (R Z3180 u58 58) u61 61) u64 64),Z391,Z391⟩,⟨Z1045,Z3876,Z1045,Z1045⟩,(R u51 Z1754 51),Z2418⟩,⟨⟨Z565,Z3353,Z565,Z565⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z4076 u27 27) u91 91),(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨(R u71 Z714 71),Z3555,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1442,Z4165,Z1442,Z1442⟩,(R u57 Z2072 57),Z2765⟩,⟨⟨Z880,Z3733,Z880,Z880⟩,(R (R Z1583 u91 91) u96 96),Z2275,Z2869⟩⟩,⟨⟨⟨Z440,(R (R Z3237 u59 59) u61 61),Z440,Z440⟩,⟨Z1079,Z4021,Z1079,Z1079⟩,(R (R Z1820 u44 44) u52 52),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨(R Z1263 u91 91),Z4106,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u110 (R u70 Z1951 70) 110),Z2685⟩,⟨⟨Z752,Z3614,Z752,Z752⟩,(R Z1476 u125 125),(R u110 Z2156 110),Z2786⟩,⟨⟨Z925,Z3775,Z925,Z925⟩,Z1640,(R u110 Z2358 110),Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3818,Z990,Z990⟩,Z1698,Z2382⟩,⟨⟨Z487,Z3296,Z487,Z487⟩,⟨(R u7 Z1127 7),Z4044,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1845,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3488,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z4129,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2003 71),(R Z2722 u61 61)⟩,⟨⟨Z814,Z3656,Z814,Z814⟩,Z1499,(R Z2220 u105 105),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3088,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3858,Z1019,Z1019⟩,Z1731,Z2401⟩,⟨⟨Z548,Z3323,Z548,Z548⟩,⟨(R u32 Z1168 32),Z4062,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1881,Z2547⟩,⟨⟨Z686,Z3521,Z686,Z686⟩,⟨Z1417,Z4148,Z1417,Z1417⟩,Z2043,(R Z2752 u125 125)⟩,⟨⟨Z856,Z3707,Z856,Z856⟩,(R u32 Z1536 32),Z2263,Z2840⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3880,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1768 u3 3),Z2422⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,⟨Z1216,Z4081,Z1216,Z1216⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),(R u57 Z2080 57),Z2770⟩,⟨⟨Z889,Z3750,Z889,Z889⟩,(R u32 Z1589 32),Z2294,(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z448,Z3245,Z448,Z448⟩,⟨(R u70 Z1093 70),Z4025,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z604 u5 5),Z3424,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1286,Z4111,Z1286,Z1286⟩,(R u7 Z1967 7),Z2689⟩,⟨⟨Z769,Z3619,Z769,Z769⟩,(R Z1480 u125 125),Z2170,Z2791⟩,⟨⟨Z951,Z3782,Z951,Z951⟩,(R u1 Z1650 1),(R u110 Z2362 110),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2908,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z963,Z3789,Z963,Z963⟩,Z1661,(R u110 Z2368 110)⟩,⟨⟨Z459,Z3256,Z459,Z459⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,Z2466⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),(R Z2694 u115 115)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3633,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 Z1485 32),(R (R Z2194 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3829,Z995,Z995⟩,Z1707,Z2387⟩,⟨⟨Z507,Z3307,Z507,Z507⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z656 u46 46),Z3500,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R u32 Z1387 32),Z4135,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2017,Z2729⟩,⟨⟨(R u65 Z830 65),Z3665,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2252,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3099 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z3863,Z1032,Z1032⟩,(R Z1744 u66 66),Z2410⟩,⟨⟨Z554,Z3333,Z554,Z554⟩,⟨(R u32 Z1178 32),(R (R Z4068 u27 27) u91 91),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1890,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3534,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4158,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,Z2054,Z2757⟩,⟨⟨(R Z868 u2 2),Z3715,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2268,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z424,Z3211,Z424,Z424⟩,⟨(R u6 Z1067 6),Z3885,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1795 u67 67) u115 115),Z2430⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4087,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u110 (R u70 Z1940 70) 110),(R u51 Z2613 51)⟩,⟨⟨(R u71 Z732 71),Z3589,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2126,Z2779⟩,⟨⟨(R Z897 u66 66),Z3758,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u32 Z1599 32),(R u110 Z2304 110),Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z977 u52 52),Z3805,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1679 65),(R u110 Z2374 110)⟩,⟨⟨(R Z468 u66 66),(R Z3260 u125 125),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1113 7),Z4036,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1836,(R u110 Z2474 110)⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨Z1300,Z4121,Z1300,Z1300⟩,(R u71 Z1991 71),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2204,Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3833,Z999,Z999⟩,(R Z1718 u2 2),Z2392⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R Z3315 u96 96),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3509,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1391,Z4139,Z1391,Z1391⟩,Z2025,Z2739⟩,⟨⟨(R u65 Z837 65),Z3672,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2256,Z2821⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z3104 u122 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z3873,Z1039,Z1039⟩,(R u51 Z1749 51),Z2414⟩,⟨⟨Z559,Z3341,Z559,Z559⟩,⟨Z1193,(R (R Z4073 u27 27) u91 91),Z1193,Z1193⟩,(R Z1901 u69 69),Z2573⟩,⟨⟨(R u7 Z704 7),Z3548,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,Z4162,Z1431,Z1431⟩,(R Z2063 u72 72),Z2761⟩,⟨⟨Z875,Z3721,Z875,Z875⟩,Z1576,Z2272,Z2859⟩⟩,⟨⟨⟨Z433,(R (R (R Z3234 u59 59) u61 61) u64 64),Z433,Z433⟩,⟨(R u6 Z1074 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2434⟩,⟨⟨Z580,Z3410,Z580,Z580⟩,⟨(R u121 Z1252 121),Z4103,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,Z1466,(R (R Z2142 u46 46) u58 58),Z2783⟩,⟨⟨(R u51 Z905 51),Z3762,(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2328 u105 105) u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u121 Z2936 121),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z987,Z3813,Z987,Z987⟩,Z1693,(R u110 Z2379 110)⟩,⟨⟨Z474,Z3292,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,Z2480⟩,⟨⟨(R Z631 u69 69),Z3472,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,(R u71 Z1999 71),Z2706⟩,⟨⟨(R u1 Z806 1),Z3652,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R Z2217 u105 105),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3085,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3840,Z1003,Z1003⟩,Z1725,Z2396⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨Z1158,Z4059,Z1158,Z1158⟩,(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1395,Z4144,Z1395,Z1395⟩,(R Z2035 u8 8),(R Z2748 u125 125)⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,(R Z1531 u96 96),Z2260,Z2834⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3877,Z1048,Z1048⟩,(R u51 Z1758 51),Z2419⟩,⟨⟨Z566,Z3372,Z566,Z566⟩,⟨(R (R Z1213 u72 72) u96 96),Z4078,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R u71 Z717 71),Z3557,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1445,Z4166,Z1445,Z1445⟩,(R u57 Z2074 57),Z2766⟩,⟨⟨Z882,Z3735,Z882,Z882⟩,(R (R Z1585 u91 91) u96 96),Z2276,Z2875⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3242,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1086 70),Z4022,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨Z1269,Z4108,Z1269,Z1269⟩,Z1958,Z2686⟩,⟨⟨(R u32 Z755 32),Z3615,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1477 u125 125),Z2158,Z2787⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z3776,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,(R u1 Z1644 1),(R u110 Z2359 110),Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z3026 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3823,Z991,Z991⟩,Z1699,Z2383⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3298,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u7 Z1129 7),Z4045,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3491,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4130,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2004 71),Z2723⟩,⟨⟨(R u65 Z821 65),Z3658,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2221,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3095,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3859,Z1022,Z1022⟩,Z1733,Z2404⟩,⟨⟨(R Z550 u44 44),Z3325,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1170,(R (R Z4063 u27 27) u91 91),Z1170,Z1170⟩,Z1883,Z2560⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,Z2045,Z2753⟩,⟨⟨Z858,Z3708,Z858,Z858⟩,(R u32 Z1537 32),Z2264,Z2841⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u110 Z3198 110),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3881,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,Z2424⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,⟨(R u57 Z1223 57),Z4082,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R u57 Z2081 57),Z2771⟩,⟨⟨(R Z892 u66 66),Z3752,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u32 Z1590 32),(R (R Z2297 u46 46) u61 61),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z450,Z3246,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1827,(R u110 Z2462 110)⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2690⟩,⟨⟨Z772,Z3620,Z772,Z772⟩,Z1481,Z2181,Z2792⟩,⟨⟨Z952,Z3783,Z952,Z952⟩,(R u1 Z1653 1),(R u110 Z2363 110),Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
