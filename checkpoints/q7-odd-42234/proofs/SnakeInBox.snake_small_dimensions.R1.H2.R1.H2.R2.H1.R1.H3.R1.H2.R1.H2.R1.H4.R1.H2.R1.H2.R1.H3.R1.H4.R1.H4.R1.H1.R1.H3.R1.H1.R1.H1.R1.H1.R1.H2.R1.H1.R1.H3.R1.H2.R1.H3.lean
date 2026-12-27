import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (lf 1053944579064430763) (lf 13758980293) (lf 136904835899593)) (node (node (lf 1187857) (lf 14362001425) (lf 1187857) (lf 1187857)) (lf 12819308723) (lf 188022327394326) (lf 140203773452463)) (node (node (lf 7969822190145161576596) (lf 128657088397396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021021) (lf 123709890977949) (lf 141304358887647)) (node (lf 55528088969251) (lf 125908377182403) (lf 141302345474209) (lf 3408169))) (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 16040730831) (lf 129207851638955)) (node (node (lf 12013756563) (lf 17046683665) (lf 12013756563) (lf 12013756563)) (lf 1515701) (lf 136904298930391) (lf 1153052362330144976)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 2089151) (lf 9298167940976408625308) (lf 17249067233)) (node (lf 6641602578041397330052) (lf 56630687883331) (lf 15772442787) (lf 3260741))) (node (node (node (lf 7379382255801213173892) (lf 1187975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702697) (lf 14027432137) (lf 130307900350669)) (node (node (lf 99516339658901) (lf 136350717116456) (lf 99516339658901) (lf 99516339658901)) (lf 12416524441) (lf 8265118743802991411352) (lf 141303956185305)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (lf 17248542881) (lf 140202833862863) (lf 3219847)) (node (lf 15503515811) (lf 1477224663142154308) (lf 1044961022799544484) (lf 3359063))) (node (node (node (lf 1679533) (lf 16644104312) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 186923151433748) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 990912328639266970) (lf 876635)) (node (lf 10805813401) (lf 13624729795) (lf 53332689952801) (lf 3162383)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 1044962122311188646) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 14832771277) (lf 16712016041)) (node (node (lf 663569) (lf 15033171985) (lf 663569) (lf 663569)) (lf 12819259543) (lf 122610110881943) (lf 16040960209)) (node (node (lf 87421711769747) (lf 119861129461846) (lf 87421711769747) (lf 87421711769747)) (lf 16980091053) (lf 139103053766861) (lf 140754603065566)) (node (lf 55528894341157) (lf 125908377247941) (lf 9445746397716005191840) (lf 3522857))) (node (node (node (lf 1613957) (lf 15301640197) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 1515689) (lf 136903762043033) (lf 1153052362061512880)) (node (node (lf 6241624093) (lf 126458870415456) (lf 6241624093) (lf 6241624093)) (lf 12819325087) (lf 69825498701911) (lf 141304224751841)) (node (lf 8412526040113757855876) (lf 113812943986883) (lf 195720318328868) (lf 3375433))) (node (node (node (lf 630801) (lf 12483354682) (lf 630801) (lf 630801)) (lf 11879686313) (lf 14430150867) (lf 16980484325)) (node (node (lf 7822122132367603810436) (lf 119858847760436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 9150593986187708924056) (lf 140754200363224)) (node (node (lf 14966595743) (lf 138555109113976) (lf 14966595743) (lf 14966595743)) (lf 17248526513) (lf 122610245099679) (lf 3482023)) (node (lf 89462576903014139050622984) (lf 114912455614661) (lf 196819964190790) (lf 3318163))) (node (node (node (lf 647185) (lf 10200743953) (lf 647185) (lf 647185)) (lf 11363464596172608667668) (lf 121510599237829) (lf 16040943791)) (node (node (lf 10330428900450345598984) (lf 117661166649416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810925) (lf 68725987057755) (lf 8389501021)) (node (lf 1306066984232058915) (lf 15235375299) (lf 1585320401457348640) (lf 3195157)) (node (lf 10994736881380318609451) (lf 129207314784459) (lf 136904835916005) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 1187845) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 15906611405) (lf 131407546245347)) (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 101167016493206) (lf 972895731106496662) (lf 16040730801)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 9298010295745849426076) (lf 123709890928797) (lf 140203706269886)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 15504023779) (lf 3391797))) (node (node (node (lf 581639) (lf 15704342533) (lf 581639) (lf 581639)) (lf 12819226795) (lf 1712209) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 16711622825) (lf 136903762026697) (lf 1728691)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 17114325167) (lf 69825364418591) (lf 17249050849)) (node (lf 10846892702916925472774) (lf 127008023060679) (lf 130307766132963) (lf 3539273))) (node (node (node (lf 1286289) (lf 14630838362) (lf 1286289) (lf 1286289)) (lf 12550840499) (lf 14698602707) (lf 16980484269)) (node (node (lf 10256777031044682629126) (lf 109963645616186) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916399583387) (lf 122610379350171) (lf 1153058409375531192)) (node (lf 12819095703) (lf 1153025970829394080) (lf 140202699579551) (lf 3178761)) (node (lf 10920724719606218145800) (lf 128107132035269) (lf 131407277777123) (lf 3375461))) (node (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 103916265447573) (lf 990910679573217476) (lf 17114718415)) (node (node (lf 101715094462613) (lf 128656283091016) (lf 101715094462613) (lf 101715094462613)) (lf 12685107381) (lf 68725987057749) (lf 139104127525053)) (node (lf 15235063971) (lf 55531042021443) (lf 141302345490653) (lf 3408153)) (node (lf 129204227498147) (lf 129207314768067) (lf 15638257865) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 11275378728) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 7449862223) (lf 130307900334251)) (node (node (lf 10403094675) (lf 16643981329) (lf 10403094675) (lf 10403094675)) (lf 31339638497305) (lf 119311441764553) (lf 15906513073)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 139103053717661) (lf 17249067261)) (node (lf 99517413531813) (lf 56629748359235) (lf 15772475619) (lf 3277117))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14027448525) (lf 16980484331)) (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 16711622837) (lf 123709622395033) (lf 25233924152)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 17248542909) (lf 123710025195679) (lf 2105569)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 128108474179749) (lf 3391829))) (node (node (node (lf 1417349) (lf 15435874311) (lf 1417349) (lf 1417349)) (lf 1466531) (lf 14698569875) (lf 1957999)) (node (node (lf 10671546515) (lf 123157785346106) (lf 10671546515) (lf 10671546515)) (lf 102816351084699) (lf 122610245001371) (lf 1024059)) (node (lf 53328528793625) (lf 13356277955) (lf 9371950412022486253726) (lf 3244301)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 131407277777063) (lf 3539301))) (node (node (node (lf 1433759) (lf 13422362641) (lf 1433759) (lf 1433759)) (lf 846777897163571348) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 119307280490633) (lf 119860995244116) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665325) (lf 68725718556701) (lf 139104060407996)) (node (lf 12013887651) (lf 97926090784102505085681668) (lf 123709890961617) (lf 3244321)) (node (lf 129205167055019) (lf 6241755205) (lf 128108608430249) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944578930204834) (lf 14832738507) (lf 136904835899561)) (node (node (lf 139273) (lf 14362484822) (lf 139273) (lf 139273)) (lf 12416606375) (lf 1540282755446259734) (lf 9372022478413690945710)) (node (node (lf 7969822186296669536392) (lf 136353669906516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058221) (lf 121510733455565) (lf 141304358887615)) (node (lf 55528894275619) (lf 117111747322053) (lf 123709622460577) (lf 3424553))) (node (node (node (lf 1122437) (lf 14362386518) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 14161240211) (lf 17046839422) (lf 14161240211) (lf 14161240211)) (lf 12416622761) (lf 123709622509721) (lf 1153052362330144944)) (node (node (lf 2214830101) (lf 138553095848026) (lf 2214830101) (lf 2214830101)) (lf 17114325167) (lf 1826911) (lf 2105599)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 7379454313395251101828) (lf 10201653272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702697) (lf 15101206733) (lf 130307900350637)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 9150593986187843240088) (lf 141303956185273)) (node (node (lf 10805829787) (lf 136355146301546) (lf 10805829787) (lf 10805829787)) (lf 12685090993) (lf 140202833862815) (lf 3227907)) (node (lf 15503581351) (lf 1477220814650114056) (lf 1062975421309026468) (lf 3408215))) (node (node (node (lf 918828892453732484) (lf 16912539772) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674337476644) (lf 186922681532436) (lf 16040943847)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (lf 855786745484361882) (lf 999919527894007962) (lf 876603)) (node (lf 15100813469) (lf 14161600707) (lf 53332555735073) (lf 3211535)) (node (lf 8560118005452542083208) (lf 120410416455883) (lf 1071984270166769830) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 15906513101) (lf 15638012073)) (node (node (lf 1187977) (lf 15033573472) (lf 1187977) (lf 1187977)) (lf 12819161239) (lf 122609976533143) (lf 16040960177)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 16980091037) (lf 139103053766813) (lf 140754603065534)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 3162411))) (node (node (node (lf 73735) (lf 15301910628) (lf 73735) (lf 73735)) (lf 11879702695) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 46730922074131) (lf 119856968712216) (lf 46730922074131) (lf 46730922074131)) (lf 1515673) (lf 123709622493385) (lf 1153051262549885104)) (node (node (lf 10805813403) (lf 128657893703776) (lf 10805813403) (lf 10805813403)) (lf 17114325179) (lf 69825498701903) (lf 17249050873)) (node (lf 1368103) (lf 118210990497987) (lf 195719848296484) (lf 3408201))) (node (node (node (lf 368669) (lf 13422878792) (lf 368669) (lf 368669)) (lf 1450157) (lf 14698586323) (lf 15906676941)) (node (node (lf 7822230220957683957892) (lf 128654940913716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105016045559979) (lf 1794139) (lf 140754200363192)) (node (node (lf 10671579287) (lf 139654620758136) (lf 10671579287) (lf 10671579287)) (lf 855787295642878112) (lf 140202699612367) (lf 3514795)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 196819964190758) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996995749) (lf 121510599237781) (lf 17114718439)) (node (node (lf 10330428900450345582600) (lf 119860189937736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810909) (lf 68725718605909) (lf 8389500989)) (node (lf 11208532131) (lf 8338874188302428700867) (lf 1585320401457250336) (lf 3277077)) (node (lf 102816082665643) (lf 120410416439491) (lf 128108608659657) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 1089553) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 1204243) (lf 15436226662) (lf 1204243) (lf 1204243)) (lf 104465954029718) (lf 999917878962077846) (lf 17248919785)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 139103322218701) (lf 141304359002361)) (node (lf 99517413499043) (lf 8412670172896167501956) (lf 15772459235) (lf 3473717))) (node (node (node (lf 1122439) (lf 15704563818) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 16711622809) (lf 119311307448473) (lf 15168323762)) (node (node (lf 10805813397) (lf 128658162139236) (lf 10805813397) (lf 10805813397)) (lf 17114325151) (lf 123710025195735) (lf 17249018081)) (node (lf 96218610196643) (lf 127007486173379) (lf 128108474425541) (lf 3211601))) (node (node (node (lf 1417361) (lf 15033491552) (lf 1417361) (lf 1417361)) (lf 12148170915) (lf 14430134467) (lf 139104127590605)) (node (node (lf 10268893331) (lf 116560715481146) (lf 10268893331) (lf 10268893331)) (lf 105015911276715) (lf 121510733439179) (lf 1040509)) (node (lf 14966579351) (lf 1153025970560958624) (lf 8265145767599913156766) (lf 3227913)) (node (lf 10920724719606218129416) (lf 128107668906181) (lf 128108608643271) (lf 3391845))) (node (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 103915996881045) (lf 990910679573217428) (lf 17114718383)) (node (node (lf 119307817394327) (lf 138551887888456) (lf 119307817394327) (lf 119307817394327)) (lf 12685107373) (lf 53332555767837) (lf 140754468831452)) (node (lf 11476983971) (lf 55530505183301) (lf 141302345490649) (lf 3424537)) (node (lf 129205167038635) (lf 981897982156300482) (lf 15638257833) (lf 3408249)))) (node (node (node (node (lf 73733) (lf 12080685108) (lf 73733) (lf 73733)) (lf 12684992677) (lf 14027448523) (lf 131407411962059)) (node (node (lf 14161191059) (lf 16644186232) (lf 14161191059) (lf 14161191059)) (lf 66524279119913) (lf 136903762043093) (lf 17248886993)) (node (node (lf 120409073868947) (lf 125358956118106) (lf 120409073868947) (lf 120409073868947)) (lf 17114325179) (lf 8265136760400524181660) (lf 17249067257)) (node (lf 125905692598437) (lf 47834058006599) (lf 15504007363) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 17046683653) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 123709085573321) (lf 15906726093)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 101716973658265) (lf 136904298930329) (lf 25233924152)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 12819308721) (lf 123710025162959) (lf 3162371)) (node (lf 15503532199) (lf 8486466157489704943750) (lf 130307497435301) (lf 3473749))) (node (node (node (lf 1679493) (lf 15436144742) (lf 1679493) (lf 1679493)) (lf 1466515) (lf 8043744303020015894674) (lf 69826438324327)) (node (node (lf 14429642899) (lf 125356808634426) (lf 14429642899) (lf 14429642899)) (lf 855787295844221098) (lf 999920078253867210) (lf 1040491)) (node (lf 10625473221738958618640) (lf 13624713411) (lf 1843297) (lf 3260685)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 131407143526599) (lf 3359079))) (node (node (node (lf 1695903) (lf 13422960712) (lf 1695903) (lf 1695903)) (lf 828761849185206420) (lf 1761367) (lf 140203773485263)) (node (node (lf 119309428007061) (lf 123159530176596) (lf 119309428007061) (lf 119309428007061)) (lf 103916399665309) (lf 123709890978005) (lf 1153060608667254972)) (node (lf 15235113123) (lf 112713432342723) (lf 141302345474265) (lf 3522851)) (node (lf 129205167022243) (lf 7315497029) (lf 16712016101) (lf 3506553))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 15906480331) (lf 128108474212521)) (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 12416606359) (lf 119311441748167) (lf 16040960233)) (node (node (lf 7969822190145161576584) (lf 138552693194836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058205) (lf 139103053766869) (lf 141304358756543)) (node (lf 55528357437477) (lf 125907840344261) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622745) (lf 136903762043081) (lf 1071986469257216176)) (node (node (lf 4093878293) (lf 139652607492186) (lf 4093878293) (lf 4093878293)) (lf 17114325151) (lf 53332690034775) (lf 17249067233)) (node (lf 8412526037914533249156) (lf 98530627489893313900199942) (lf 1876069) (lf 3227975))) (node (node (node (lf 237585) (lf 11275395112) (lf 237585) (lf 237585)) (lf 1450159) (lf 15101206729) (lf 139104127639757)) (node (node (lf 117110136348821) (lf 139649252048936) (lf 117110136348821) (lf 117110136348821)) (lf 16711622809) (lf 9150562459341049888920) (lf 141303956054201)) (node (node (lf 10805829783) (lf 138554169589866) (lf 10805829783) (lf 10805829783)) (lf 17248526521) (lf 122610245099727) (lf 3416479)) (node (lf 8486285992611741450374) (lf 1477224663142154248) (lf 1062977070777794724) (lf 3473751))) (node (node (node (lf 253969) (lf 17046683655) (lf 253969) (lf 253969)) (lf 1387141674337476628) (lf 1531274456545656852) (lf 17114718443)) (node (node (lf 10330428900450345598996) (lf 139650460008506) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1548349) (lf 1810525) (lf 745531)) (node (lf 15100813465) (lf 15235342531) (lf 1585320401457348688) (lf 3244303)) (node (lf 8560118009301034123400) (lf 129206509478091) (lf 1071983720075411622) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 14832738501) (lf 9150634525732254580904)) (node (node (lf 1319057) (lf 15301640209) (lf 1319057) (lf 1319057)) (lf 104465954128038) (lf 999917878962176198) (lf 17248936169)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 123709890928845) (lf 140754602934462)) (node (lf 95119098552483) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 188423) (lf 15435874309) (lf 188423) (lf 188423)) (lf 12819243183) (lf 16040845519) (lf 1941613)) (node (node (lf 46731190509587) (lf 126454038577176) (lf 46731190509587) (lf 46731190509587)) (lf 2039993) (lf 136904298930389) (lf 1859795)) (node (node (lf 10537361557) (lf 136354475212896) (lf 10537361557) (lf 10537361557)) (lf 140200551866543) (lf 69825498701855) (lf 17249050849)) (node (lf 56627600613411) (lf 127007083520195) (lf 1603340847750348836) (lf 3457353))) (node (node (node (lf 630829) (lf 14228185172) (lf 630829) (lf 630829)) (lf 1450153) (lf 14295916739) (lf 15906676909)) (node (node (lf 7822230220957885309060) (lf 138550545711156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105016045559963) (lf 122610379350227) (lf 140754200232120)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 1153025970829459632) (lf 140202699612319) (lf 3547567)) (node (lf 10920688686960707141640) (lf 128107668906183) (lf 196819494158374) (lf 3490145))) (node (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 103915996995733) (lf 119311307415701) (lf 16040911055)) (node (node (lf 88520954929301) (lf 123158724870216) (lf 88520954929301) (lf 88520954929301)) (lf 11658617006051033448476) (lf 68725718605853) (lf 1711436585126035516)) (node (lf 11476967587) (lf 1613893) (lf 1585320401323032608) (lf 3211543)) (node (lf 129204361732267) (lf 129206509461699) (lf 128108608659625) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 1187973) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 1695823) (lf 131407546245291)) (node (node (lf 1543675923) (lf 15704342545) (lf 1543675923) (lf 1543675923)) (lf 104465551376534) (lf 999917328870719638) (lf 15906709713)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 1564859) (lf 139103322218653) (lf 17249067261)) (node (lf 125905692565667) (lf 1630279) (lf 15369789635) (lf 3506485))) (node (node (node (lf 1237127) (lf 16644087928) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 12396576851988690042896) (lf 13429788191944845393964)) (node (node (lf 46732801187861) (lf 102265856147496) (lf 46732801187861) (lf 46732801187861)) (lf 12416622761) (lf 136903762026649) (lf 2039929)) (node (node (lf 12684894365) (lf 136354743648356) (lf 12684894365) (lf 12684894365)) (lf 12819341489) (lf 123710025195727) (lf 2105593)) (node (lf 11342766243) (lf 127008023044291) (lf 130307497681093) (lf 3342673))) (node (node (node (lf 1679505) (lf 15301640199) (lf 1679505) (lf 1679505)) (lf 12148170899) (lf 14430134419) (lf 139104127590573)) (node (node (lf 10671562903) (lf 117660227125306) (lf 10671562903) (lf 10671562903)) (lf 105015911276699) (lf 121510733373595) (lf 1024107)) (node (lf 14966841503) (lf 1153024871049330848) (lf 9371954918371161129118) (lf 3178765)) (node (lf 97318121824421) (lf 128107668971721) (lf 128108608643239) (lf 3457381))) (node (node (node (lf 1433735) (lf 12482723857) (lf 1433735) (lf 1433735)) (lf 6936804533563976614036) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 119309428007063) (lf 139651399532616) (lf 119309428007063) (lf 119309428007063)) (lf 12685107357) (lf 68725987057693) (lf 140754468831420)) (node (lf 12013854883) (lf 55531042054213) (lf 123710025179297) (lf 3490073)) (node (lf 102816082649251) (lf 1053955576194228418) (lf 136904835915977) (lf 3424633)))) (node (node (node (node (lf 172037) (lf 12483338298) (lf 172037) (lf 172037)) (lf 15906218149) (lf 14027448519) (lf 131407411962027)) (node (node (lf 10403111059) (lf 16912449553) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 119311441764505) (lf 17248886961)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564847) (lf 9298167940976811278492) (lf 141304358969569)) (node (lf 125906229469349) (lf 56630151028807) (lf 15504007331) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 17046741118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 14027448521) (lf 15906726061)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 136901614280873) (lf 136903761928345) (lf 25233924152)) (node (node (lf 14832607389) (lf 136354877866086) (lf 14832607389) (lf 14832607389)) (lf 12819243169) (lf 140202833862871) (lf 3187075)) (node (lf 11745419427) (lf 1646665) (lf 1062977070778040516) (lf 3490133))) (node (node (node (lf 1417373) (lf 15704342535) (lf 1417373) (lf 1417373)) (lf 12550824099) (lf 1744981) (lf 69826438291535)) (node (node (lf 14429708439) (lf 126456320278586) (lf 14429708439) (lf 14429708439)) (lf 855787295844221082) (lf 999920078253867162) (lf 1040475)) (node (lf 10805829785) (lf 14161584323) (lf 53332690051153) (lf 3293453)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 1071984270166999238) (lf 3408231))) (node (node (node (lf 1695919) (lf 14227767313) (lf 1695919) (lf 1695919)) (lf 846776247694688404) (lf 188022797295686) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 125358553464916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 123709890977997) (lf 2089087)) (node (lf 8338730055520019054755) (lf 117111478853827) (lf 123709890961569) (lf 3195173)) (node (lf 837765199746654370) (lf 7315628109) (lf 15638241481) (lf 3539321))))) (node (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 14027432133) (lf 16712016073)) (node (node (lf 401425) (lf 14630920282) (lf 401425) (lf 401425)) (lf 12819308711) (lf 122610110881991) (lf 17248936173)) (node (node (lf 7969822190145161560200) (lf 139652204838996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091061) (lf 121510733455517) (lf 140203773386943)) (node (lf 55528894308389) (lf 125908377215173) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 119311441666201) (lf 1153052362329948336)) (node (node (lf 6241361941) (lf 125359358771296) (lf 6241361941) (lf 6241361941)) (lf 12819325103) (lf 69825498701915) (lf 17249050873)) (node (lf 8412526040113556504708) (lf 98531217785703672605851654) (lf 195720318328900) (lf 3260743))) (node (node (node (lf 368657) (lf 12080701492) (lf 368657) (lf 368657)) (lf 11879686313) (lf 8265082710607389065360) (lf 139104127639725)) (node (node (lf 6641530511650192507012) (lf 102266661453876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 9150593986187843141784) (lf 136904835801273)) (node (node (lf 12819112095) (lf 139653681234026) (lf 12819112095) (lf 12819112095)) (lf 12685025441) (lf 140202699612375) (lf 3449251)) (node (lf 1384489) (lf 1477224663142137864) (lf 1892455) (lf 3490135))) (node (node (node (lf 385041) (lf 17046757502) (lf 385041) (lf 385041)) (lf 1387139475112755220) (lf 117112149942421) (lf 16040943823)) (node (node (lf 10330428896601853558792) (lf 116561655005256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860085) (lf 53332555817045) (lf 2072701)) (node (lf 8264866511433774596240) (lf 14161633475) (lf 12986944728738600452128) (lf 3178773)) (node (lf 8560118009301034107016) (lf 129206375243971) (lf 15638257893) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 15906480325) (lf 1925227)) (node (node (lf 1450129) (lf 15302008932) (lf 1450129) (lf 1450129)) (lf 104465954128022) (lf 999917878962176150) (lf 16040927409)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 139103322218709) (lf 1153061708313116862)) (node (lf 99517145063587) (lf 8412670170696942895236) (lf 9445746396616225063072) (lf 3375413))) (node (node (node (lf 319495) (lf 15436128358) (lf 319495) (lf 319495)) (lf 11745452199) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 12416524441) (lf 123709622493337) (lf 1859763)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 140200551866527) (lf 69825364451415) (lf 2105597)) (node (lf 56628003282983) (lf 127007486189767) (lf 1603340847750348836) (lf 3490121))) (node (node (node (lf 9887797121271134814212) (lf 14362402902) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482931) (lf 14295916691) (lf 16980484301)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 122610379350219) (lf 136904768684216)) (node (lf 14966579355) (lf 1153025970829459616) (lf 140202699579599) (lf 3383707)) (node (lf 10920724715757726105608) (lf 119311039013061) (lf 1612349146650951718) (lf 3514795))) (node (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 103916265447589) (lf 121510330671253) (lf 16040911023)) (node (node (lf 84122774184073) (lf 126457259802696) (lf 84122774184073) (lf 84122774184073)) (lf 11658900734477227884572) (lf 53332555767885) (lf 141304224653533)) (node (lf 12013838499) (lf 55530236715075) (lf 123710025212121) (lf 3277079)) (node (lf 102815948431523) (lf 129207314800843) (lf 16712016103) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 5436465223) (lf 130307900334283)) (node (node (lf 10134659219) (lf 15704662122) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 123709622509781) (lf 15906709681)) (node (node (lf 120407194820755) (lf 139652339056726) (lf 120407194820755) (lf 120407194820755)) (lf 12819325103) (lf 139103053717709) (lf 141304359002337)) (node (lf 125906229436579) (lf 47833655337027) (lf 15369789603) (lf 3522869))) (node (node (node (lf 1368199) (lf 16912449541) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 114912858317001) (lf 15906726117)) (node (node (lf 83418980840616371454885892) (lf 117659019165736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416622745) (lf 136904298930377) (lf 3080313)) (node (node (lf 14832378013) (lf 138553766936676) (lf 14832378013) (lf 14832378013)) (lf 12819341473) (lf 140202833862875) (lf 17249018081)) (node (lf 11745435815) (lf 7896134315035445444742) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 1286277) (lf 15301927012) (lf 1286277) (lf 1286277)) (lf 1532083) (lf 14698569923) (lf 9298226494919463764140)) (node (node (lf 14429659287) (lf 119859250413626) (lf 14429659287) (lf 14429659287)) (lf 105015911211163) (lf 122610245066907) (lf 1024091)) (node (lf 1318945) (lf 4765294659) (lf 9371954918370892693662) (lf 3195149)) (node (lf 92919941079177) (lf 8560262142083443769540) (lf 131407277777095) (lf 3506533))) (node (node (node (lf 1695879) (lf 12483436602) (lf 1695879) (lf 1695879)) (lf 846777897163571364) (lf 990909030104334484) (lf 131407411994831)) (node (node (lf 119307817394325) (lf 117661971955796) (lf 119307817394325) (lf 119307817394325)) (lf 16980091067) (lf 68725718556749) (lf 140754468700348)) (node (lf 15235080355) (lf 55531042086981) (lf 123710025113761) (lf 3522841)) (node (lf 129204361715875) (lf 6241787981) (lf 136904835915945) (lf 3449251)))) (node (node (node (node (lf 303109) (lf 13422862408) (lf 303109) (lf 303109)) (lf 15906349229) (lf 14966989007) (lf 131407411765419)) (node (node (lf 14161207443) (lf 16912621692) (lf 14161207443) (lf 14161207443)) (lf 66524279021593) (lf 123709622509769) (lf 15638077617)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564831) (lf 9298154428528259072156) (lf 17249067257)) (node (lf 125906229502117) (lf 56630687899719) (lf 15772442819) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 1187847) (lf 110512261243017) (lf 110512261243017)) (lf 1369121227842879504) (lf 15101206735) (lf 139104127639781)) (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280857) (lf 9150593986187843240136) (lf 25233924152)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 17248542897) (lf 123710025162911) (lf 3195139)) (node (lf 127005338427555) (lf 40136939708425) (lf 1062977070778040484) (lf 3539285))) (node (node (node (lf 1679517) (lf 15704580202) (lf 1679517) (lf 1679517)) (lf 12550824083) (lf 186923151433796) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 128655343566906) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844155546) (lf 999920078253801626) (lf 1040443)) (node (lf 15100813471) (lf 15235326147) (lf 53332690051105) (lf 3326221)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 1071984270166999206) (lf 3457383))) (node (node (node (lf 927837191354318982) (lf 14228267092) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163456660) (lf 188022797295638) (lf 140203773452495)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021037) (lf 139103322218715) (lf 1720444884026638398)) (node (lf 1351717) (lf 125907571876035) (lf 123709890896033) (lf 3162407)) (node (lf 1053937981860438178) (lf 14027432139) (lf 15638241449) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26de2f789b58e661b224d9c2e704c526c640587da935f0dd42d549a38806268a4d6c4490936123a4d5c5c10b7e103c3268062935317042df840f071526562158994934f07ec315499d8cc618aa4cac23900fd1c0e38d87088c8f167400b410b821624ac36a86db125e24c44ca8647133a1c0c4ca810b12561b6c49886d5125e1b8448c888b10a6209c18082ff00c6269c26f83e3133e1c424d3c10b12561b54497899d0e061b6c49882cd0e2a1c3a4d2c1f505c52676085892b0daa24bc36d893111161b8448c870310a6262c19689908e07042c49586db12621c0c429888b0dc22464339898a8e072654085892b0db624c436a892f0dc224644458853133a1c0c4cf842709be0b3437b49a3880a1bca4d0c6b1059e13724cec10b12561b6c49886d5133624ba4cac10b12561b6c49886d5125e1b8448c888b10a6209c284850b00c60bfc4ca899f1342267438649a1931613440f582de933f0cbc196807e933b042c49586d5125e1b6c38a8930932b265412f8853104e097400b86b1021624ac37089190daa24bc36d89310a960fac27182d513371c543864995821624ac36a892f0dc22464284888b104e142c03182ff0db624c44ca82db042625c24ccc45f072a0db41b54995821624ac370891911161b6c4988853065e0cb403f898b1329265e2cb86b2932b1b5449786db1262264e38a898d8ce21c224b9c7d312b720143f943e78fda1f7a087c95b0005042e08589931261042e4c6892f07ce042c0fc81fb03e6222c42988270dba25cc48c83f107de0fa4087801700fe018c08d825f0a16263a4c9c98d125e042c1f3861f03f2222c4298993065e01fc21287150e11264e08583e7131a24bc30f89918e2a1c2a4c6c3e7021607e40fd81f31116214c41386d30dae24c448c83f107de0fa4087801700fe018c4c6811b04be0cbc09e82dc931f0b740aa84dc931b0f9c08581f903f6222c42988270da61b5c498891907e2262c00b89898236137230ac31905b90f9e08581fb10a6209c1f386ad021e246436b892f0c2a1c024c2c7490fa925fe1ba845e92df11fc230861992fe1f0230ac82710a6042c0fd83e7021e18521f3c10b03f207cc4458853104e0f9c30c89310da61b7449789190232046c089807f12d2191403186230a1210b426d461987ce042c0fc81f31116214c4138619125e1b5c48c81190236044c4c5896f12d2018c26d89798822188a30cc3e702160b5c4c243e787ce138c48c86d7125e18e44bc83e709c6246436e89310dae25c4497461592321b74332893087cf25e408581f903f607cc1f389190dba1b5c498892f0c321854380c6390c45185630a87010de9186635786190dea1c1416e43e79116214c41384e1131624c4369892f07ce142c0314979821607e40fd888b10a6209c16889791262262449786d71232043c271898b8a9a152c03f498992f224c408582cb1309261e2cc86b2930b1c544c1c6650e15260622f897f8e9e1eda4b2c003031225924bcc10b05a207ec0f9888b10a6209c36986dd125e2464180806307cf1424270810f88b2115c00b410b9116209c085810f0d5a1abc17083e712f224c436986dd125e246418082ff09c225f6284806292f30f9c085810f0d5e0b8417186ad1116214c413832f065a25bc03f862712fa24bc36b89190a96138a1f3c10b021e1abc17082e31116214c413897312620cbc196807f07ca0fbc4bc410f8216222c4298827021e24c44bf896f0c560f9c17082df04ba097c4c0801687cf214c445810f126225fc4b7862b0c4a042c413897d07ce24bc36b891907de01fc196897505c525fe08789310216222c4298827065e0b7c17186b104ba097c00b83e70c5225f449786d712321534271497d860219121f3c88b104e0fc41f3897992321b5c497830105fe018a087c10b1116214c41386d30dba24bc48c810f07e225cc170897584ba097c00b49738da624bc1808974821f18a432283010a160b8435884e08217222c4298827021604bc0878119023625a44b6896f12621b4c4ba892f0c8a25ca4b6c6250c56087c2028062821f042c097888b104e24644bc86d712d9042e44588270216046c08789190dba1b5c498892f0c8a25c638a86f48217222c429882712d2042c08c811312e2005c12e82db12fa1894315864507de24bc03f86d312fd042e085811f0262246436b892f12f718e437c410b92321b5c49786dd1262209c42989691116042c322897a92e3222c42988270232044c4b583f10c8a18ac49786d312e12606445885307e20fb448c807f0dba25fe196893092fb05344458853104e08e403f867b084e24c44b986d30dba24bc48c81130c8925e648c86d7125e25cc4458827025e0bfc031840312f125ee332862492f3246436b892f0dba24c44bbc7150de525d644588270da61b74497891905fe0fa403149739116214c41386290c4e167c2d080170236045448c86dd12e324c44b7c67d0cf601fa3b1c7630eaf013c3a0c7410ead25b6322892e8e771cec001496b8b3e0fc431449698b3e168400b496780062596027873b0ffe1d52323c7150ded1916323864500c5258e1f7854b09b5258612882f105b9257e357895292bb0fac1b5495b80d61cfc400876292b31d8c035495786be0d6c311495588a6115400b4953837617824a8c11d000a018a4a7c025013204b408e806d00c5) (q (ReplayFast.packedGroup 6 0x2ca42d686f700aa014459345ad83c203841368b0d0e5e2ca4053807100da015402888150dee1394235887f0192004c04d809907ea138c2ab8b2511362b9c2d68b2d93de1192594cb29110e2cae27f86f696530244046807100da132c594846b092e15642c54b298996029c048808d00e201b443f8b1910f6127c2ac858b09ca11843dd87490faa16a2593c46b0a352c9654b8b0d164707842d44b0d912e18bc44f872f16192c6e1fa84e2961b09b431688970c5e1bd444f426d84da226c17280a703c22c34439829d137a09a258cc73d06ea27c2136c0e1014e078402888151636220c24d8ae710fe0334064826d0022004c04d8b190b4a225c048808f0c5a18bc44f87270d5617bc5914b1b81c21694048808f00a220545828b1b0c5a1c9c3558af30bde11ac06680c904da0044009809b1647168c3594b1b960a1c9c58d4b218d061aa258dc1e1112e2c6c2d487d10e9e1f043ed860710f62c842f7889296430e7c2e486590cb6228c384852308f92c6e0f085a90faa1d243c98b1b0d952c7e1cf8b1d8cb6172258dc2e5014e0a5c138826910e52c664f885ac962f0d4417b8876962b0a841aa4b13852e1aea1b9c3730b4d2c461b7839707852c3e1838872961b0c1c582cb03112d2bf639686f283c307844378187160a2bf2585c72d0df52c26127827c960f1cbc37d4b05854221ca57ec89715fa2c0e36a889e960313c44454afd83c221bc0c3887302fe0c1c57e4aff814e2a4257ec24f04ed2bee1298255002d2be639386ca959b02440478acc95ef0fd41b486b295eb17bc4df4af38e4e1bca578c2510dc621da573c4a5093621ec1ba887e8e7f200439f47638ec601aa0f0c17f15ce224c047808b03c126fe048808f00aa014c33589bf0cae1a920f0c5f303760782573c89715ce1c8c577c6db11452bb639188a295d302cc2314ae782fe023c0458ae311362ba414b81dd03562b9c575c5cb148a1f6a573cae7112d2ba644b817f15c6226c047808b0d7a1fc43a787db055207740d585cb15cf196432d88a315cb0c843854ae3811e022c30482b103cd2b860f086590356172a4dfc091011e1c544df47558eaa013a56fc187135d2b7633585c911252b6e047808d052e2b6618a834a95af0a7435d4ad586360d42569c0b308c12b462fc829f10dd1cf61ba85a68e771cf439d4acf873e11f2565cacb0ff52b3631686aa959727cc2304ac986420d4a563c0b304c92ae61ba85a713de117a513c451144d134e35983671572134c3794ac586b610041c84ac38896137250ec72f158227e43278a1c95831bdc37a851914a12afe0dd81e493f30c2c4fc440b8816101c2de41bf8cde06fc2ef4abd85520a3255dc5130ca61bca55cc9a307e523b6206838a91d32ae447684a111d12ae625284b712152ade2068390956b02340488883111612842c64ab3806a00e424a884e9563014c02a80910cae1aaa555caa70ca619545554aaf8b221702556caa70ca2193c555c97d00c62aa618586f6954f1bcc37a830912f92a9614c803b01d52a8e22884e309b6125404e850b023925f6285897c95430c843864a9f858205940824a9d860e09e254dc5f10bbd28de09b8411146d2a66126834c952f25cc35b4a95836a0a42549c7b90e8a1fcc35b47ad8fda1eb2548c24f04f52a3e3d687490ff21ada546c9e70fe52a2e4fe87b89513086c0314a8785661b3215fc2bf0d992a164f3846495071d3c540c7c108f929fe3a787db0b9929f6332870294f7186423e4a7990161f0253bc9b10fa129d6328830d0de929ce1cf85c894e3112c3594a6f8b261aca536c2b51435282e15a8a0a94d70944178827694d30ad4126834a94cf1abc3124a658236138a531c315069d298639a89d094bf0d641dc4a5d85fa1be252dc64b00c51e2618386f68e9b1d343c447838fee1e0a52cc9f1135d295e010801f0b5529561c385bc94a70c5416e4a518c9e28da527c321141d29361cf85cc945b0c545164a4b8376177a524ca390f01291e4048a458e9e1fc435b4a4381d61dd63ba874b8e961fec35d4a3b8e6a28ea4ffc70b13fe1c32520c23500fd1d1e3a387ca947f0ae43664a3d900a1e4251dc6090d9528e640287d2946f19440314a358f9e1dd2519c6070d9128c627282e50ded28be12882dc945b095c1474a2b8a82264a514c24f054e0a3a3c2c7490f09289e2a283ef09c5289617b825705b9288e32a806294430b0c3654a1f8cd61c2a50ec5170de5286e126835294331fcc401c8051005285e1538a158e661b32509c5ef0d91284615c86ca941f093c150828e93b327643c24a0d833a09da505c24d06a928264de8262940f0fc42714a058e9a1e5a501c24d03c92806335870893ff1544339807e93fb1d144fdc7f30d7527e6184806293ef1af43f988050f22099a4fac24f05460a424f9c74b0f7927c623189ef8faa1fb43dd49ed84ce27ae3de89e98f9e1e524f3c8050f7127964c2879293c71cb44f0c6490de9277e2e489dd93621fc24edc7ad13b31fb43fc49d784b6096400b49d58e56274e15686ca93a30ab436649c193821e124e7c38707c127362f486c88f5f1d2c3d744198c7e1bd21d1c3a308fa10642e449cb8572272639a86ca938f1fbc3d249c5854226ea4e1c449093212424e0c7490ff21af24dfc66b0d5126f635e895b92b61e424ddc30706a926e612782a70521) (ReplayFast.packedGroup 6 0x61c13189e5135d296631c8682938b035c15581048e8b02cc4f545d18b32188a07ac08f011a271204fc09b00aa014429085330a3d026e038806d0136027c2ab409b80aa014404d85210a6e147a04dc06d00e2027c2a984cf10fe220c568809b0a4603d42e8825911361abc29184e51082205412d80170e8a1aec4ccc29714b11d163f887f30e9e1d143e087b9133211f22e8c87f055a096438986cb0d5e220c2728841102a17ec44786c50ba219d4449861910f60f341e9836b04b6005a2e8c6af00de014c385862b05a607f2269c053102a05bc0d040f581361acc0368071013e154c2688ad1011e023442088150e32174426985950b2e005c58684c3159203ec07a80a4961b0ab452cc719011e023456444d391261c6443f8883013e2b4429184e5011e0234447861910f62964586889b0d8a1b1c2694b0d813e1c6456886b509861f6c58644d386a60d54383831b0de2134a586c88f0e320234045826d161a2c4e15580fc961b023c04680f51591261e00880130b45174638c86b3130e16444df85d115c918661cf837508fa186422f4a598122022c4b7836506be0f6a4b7c091011601c44208055102a0eec1c883da8c8f210440a859b0c8d027e2b7809e8ae3093c2c886b2813f15c443f896f1136027c2728a5910d61adc578c08f011a1fcc3a287b908c202cc43982a106a60d5418a830710ee1b6444f4ad18ae221fc4b7889b013e1394038806d0aae29644358a7b0d7a1fcc3a287b9159b11840598a4f10e529ee047808d052e2b2252cc08d0116041407f8297014e27ae54584608ae301c4036805500a215c42ab87190a411d1e3a387f492df01c4036805500a227442b885570e2614823a5ca7b08c10a1e0c385aa813f21fc29184e500e201b402a8051013e155c290828711361c4c4e842879106033c046808b12de11fc05387c1050e1d3c43987f1016627ac435409f819e21fc441852309ca02340458571013e21cc3a5889b08fe25bc3e080a701661d3c43587f113d72c4c083474b90fe13942918571013e21cc06788830e9621ac059896e8e9702340458051102a034c15980cb020d027e04f8287147e226a143c0cf110611fc3e0874f0f6e1fc422f836d050e095400980d310d62c4c3a5887b06ea223c13d819d10de0a7c35e474b8122022c038884107c20f641dd8ad10d790a1e046808b00da210458680de813f033c3a58882813721fc441852309ca0234045807100da015402884cd0a3e156428d8a590e2e15bc4f58287019e027c04d82a5020e1d2e053896e81370234045809b0e96041a4feca790fe10a1e43f8acd052e0234045828710d603fc053809b08c20afc3dc89fd11350a1e43f86b1159a1bd41438461014e02cc439827d00a62054151864903450a1e5668287011e02341a842878f6e1d3c3e085230e0e1ab4048808b00aa205423e8395050e1794449839f10f60f641ef85b706ba0e42566c08f011a0d524f5c4cd00aa014428d856f0a3e01b403885590e2e2964358887f0a4613943788af1159a21ac04f828f0e160b94037884113d621cc14a82a30cd607124f5c0b308c227ac14b8264813f01b4420809f01bd2b3643f8883011a022c566809b01fe041c067874b852e0acc44d847f0e961f1a566c883011a022c5668b0d854a041a566c08d0116029c5664af18122023c38386a6959b118413887b7020a1d3c0678acc8137014440a809b01952b763a78acd8f8211fa52cc0150022133402a80510a3614f422d44d38de601c4037805314b207f40bc817b09a6188a52cc07100aa189c31284cf06d20fca3edc091011e199431c86a68e93225c0f086c5165e16a43e8874f0fb62cdc3a485a50122023c0458055102a1c6c4df86a9112619642e48395073e21ec25884bd07b621fc435839106ba02cc1af887315e21aca362c1e1112e1b14451860715ba21ec2d48a7716191b160f08a590c0e21ec4d786c494b31f443a786070bde21ec57a88928e9329643038b370e921c4c5824749966e2964258887f03c21694048808f01162b342d487d10faa1d3c3a487db0f76118c1b683db072a26fc3548893167319642e44b3791462cd636d889694b321ec0f08a590d8b21fc44b86c515dd2b7644b8091011e01c4037862d165e1b042f786830d4d1b16256888b0d8a078444b8091011e1c6c36585ef11260e7c57a874f0fa216a4316862f0d4e227c32c897715ba14143ef88870e9214943e2847c95eb0e7c38d87c10fb611f42e485230cb21c22362c5a503c2225c048808f0d8a1b1c56686a90b5219643e8874f0fb61b6c45189bf15e92cc61588290965f18bc59b889e84db078444b80a704da21ac598887f165e12f459a4b378e4e2b3259ac87b14b30dd452c4b33952e26ba597c89b112e0784136886b1662029c36a889f10fe1adc3f987450f721f4c23085a909ca2cba598c6d5113e12d4235889b0d6e1fcc3a287d30b522cbe3168b2992ee2bba593c72f0d4d2c9613482e50df109b61368b04963f1cd43554af594e6224a55fc08f01160a5c55f45ad952e16a2136c5ad0e2a09b2264c9730b5109b62d280e104da16b457a8051102a1bdc23580cd01920044009809b04aa1acc2d189bf0cd617c4384856f09912bd602888150e261bdc23580cd01920044009809b04aa1acc57a85a2961b17bc58f88928b5b0784586872f04da))) (q (q (ReplayFast.packedGroup 6 0x14a435b847f0fe6033c40287b908c2029c5894791911e226c4cc86bd0fe620143e987910e321f6c0f085a90c5a25c4172830704c621ca4f7c45f13de16aa4c0c88f10fe260454088a2956b033c2404a818b8e11ec048808b00da014442080710d6e2dbc3fc87f106da0dd43f6880b15ce21ec3ef87c107b2173424083bb0356033c009845706c2138c55a811d14b30cac14a49818a521adc5b787f106da202c5738a808ba71c4c38442d995f60da45af8727111e0b643ed87490ba50b663a78afb0a0a21fc5af888f0e4e0da427f888b05b2224c27288a314b214a4303861910f5174e3a78afb0a0a21fc5af888f06d20b6444984e50ba6181c43d837513022bd257dc09b113e1b4c4518b4b0e052b9e048808b072a0e7c5ab4aa3849e09e24ebc6371011156e12b829485b3156c16c85ef167d25a640a884115f50b664b4855b0b321d3c04d805100aa148422586b313ae16641f884e317120b644ce496981360244046896910f612dc5bc496986d2026c2ad874f0bde11ec0378053108201c41de86630b3217741db801508ae0fc431584e303fa0b64359455b8bde156c39a86c88d8b21dc2edc2570d65174e39386c88ab72c141b489d50bd21b1444743698e9e156c282887f1106176c44d8b3d095221ac22883690d66210404d85d300da093c43980b3102a2e0c2728aa3111e07844b44aa38ab6176c5af889a92d32b9c59685aa86d3220c04d85db11361d3c22885d3092a2cf4254886b0ab6141443f806d00a22054038805509ca1abc4b48b1b170e03242ca8369111e2d6c551496981361d3c44184510ba6125440a884101b625a25c3c451092a1abc254886b10fe01b4028881500e2015458d83f501922a8c5c9888f16b72b9c0f085ab0faa1fb43dd8465016621cc15382fd04f1174e44185db11362cf4252855b108201c45ad83650ba52d6e3a7888308a2026c55a86b28ba7174c1dc4b3d8bb6226c4e885db11361c9c2ad47738fee1dca55acb8713ae0d842714a3f8e6a284a4bac735147d156e2ed889b013625d42ad8733156925d644185db1136014402a8b450a41176e44185db12e92bde369889e93bf1ce41aa4975913e2bdc5a345d38e9e114404d806f00a62054420807100aa0ed42e986b312ea2e2427183f50c72198c312817903f9176e3a7888308a2026c4ef8495091e2d6c1da89d70d66174e2e985db16792d6e57b874f08a2026c42080710e5e29641e683b906ca0d843598b8709c5277e4418af701b6035c4358b95072a2e5c397889311462d6c07a89df0d752e5e3a784510c8e0ed44eb86b2972b220c57b8b370e9e114404d80db00da2054420896917061aca5c8c9690d652bde3a78451013601b4038805517221c543ed8a010e1a1c2444986590d6e1fe43f687df0b920e5424a832b05122bdc5514b91913e2d2c5c84b93902a210400b89d7132d2c6e009809d16352e4604d8b8f8e461c225c6c62105c12e2e31082e2971301b40288b8493af205442089d6970f01b40288257170b096c08e4b8388a2125406d825704b22a8c1f88016970320544208afb0d652dfe160834a94031c545004b7d87ce1f125bdc0910116210403883df07c20df41dd474f910e1b743a788a296b7024404786590cb61a9c31c88968e9f2d6c3a74a598122023c0378071167a29643554b7581fe21aa3a7c09b0e9e014402a8b7496f31ccc2c64b778bd2177a5bac091011a14745b9c7390b19273e048808b139d2dc6083886a96df1adc5b5ca8d08bd2d860388055002a05b41f9862896bf1924048808f0e4e2c3e2fd86aa93d31124246474f8136014402a84e516c2156c2bd874f11062ad424b849f0946226c43f851f10f621ac07a8b5f161e223a3dec7bd13d20992587c0f50c921bd43a28b0e96bf0dd4578ca8b08bd1d3e4438b5f0e9e155444d49bb811e023415c89ba88b7004400a845a8e9f221c5b0857b00a20154578852f11462dac3a7851e8ecb1d940354b6b910e2d842878b6a9433286435b4af1910e2bc45af4b6d8bce16f207ac29d01ea21ca578cb610af629ec5784b69819e03f2578cb610af6026c27286bb16da143c57884b916d221ea578c87f15e221aa5b6c88716d71b5c44f4b61910e014402a8b610a392da638486590cd6224c5b3c39f16cb11f43e287ed0fbe17225b1c64912e12d865ad8b5f8dba228a5aec24f0d652d6e04d8b58957f0a7c55f886e96b31c6455047cd8f9e1f325abc3d910f52d5650c86ec969b1ac41f8896b05b2138a2aac71f011e023419082ad06a5026e2aa872301362d342aa4b5386561c2a5a8c60b10dd2d3e44b86650d4d2d3644f83210e162d2e33288098daa225a04dc809013601c403685050a1e154a404c8090aab15545a4c89f168f1b4c4514b45893629825a1c7350d99155604d807100da1414287855496831d1c35b4b39872a2ce23c1c7830f95261e4c386b2962f061c2d448098a8e221c02880550a7a147438a874f8fb6027e370889681370154028809b013e14f42a3851a813f027c43f852311462cdc59f86390122023c39786a70cb22c5c404874f0fa21fc435b889b0c0e18242fd86f510f621bc447830706ea0a1c4394b17811e023437f83130dbe2c5a15fc4a9057d2cfe31c8091011e2c3259ec091011e1aa437786a49677024404787270bde1aa2586c72f0d552b4631685a69593) (ReplayFast.packedGroup 6 0xc41d2402180420de200dc01b007910d60448434956f1cac58949bb8e5626ea3edc7150fb523b601488ec877700a455b43b980720eea1dbc039076d0e3e01c83b8808700a41c740338066010a223c091088d031e01280c68193009406440cb804a032a020c0330081059e0468166932b00e44ca40df806a037a1c5c0290715033601280cc8353009c0d441c5806e07121c8c02907210e36014838c872700a41c941a7804e069a0d1c0270345069601381a48343009c0d0480b811a202a582c025160926062008980958b00a45624b9b8c061b3a5ccc4a10d992e5e12b8a5e8f830c543e04b95807e04125c9c3ef09b52e461f78628971f162c2c2816509892e2631c86f488431a8c21086aa970f00fc1ef4b8387de10ba5bcc03f020d04ae095834e96b7053c16e4b578886162a51bc6f5146e1bda3b0c63b0c7a018a035c76100d52cfe20685c28f9302c417582648ebb013c3e4875c967b14bc23e4b2d89d223e22c1c5830d552c6e0a483528f1b058c1a8473f8e7e000a3a0c04f0e821e32533ca6705b51e7e02783790eb21fbc3cf4b1385ee1bd2582c099025a032a57ac03f01f905d60ba817305b52bae10782da92ab07ec16d48f78a8e1c42473c4510d65202e0a1812b02cd1fb621883d88f830aa43e08a3b12051f7e30186ca8f831f0447b86b70ff21fb43ef82a904ae0a340d581bb11fe28b406e884d10fe06dc03f880b120e172c42682a904ae0a3451680db104206d44aa81bb11fe196c5c889009017153c57547c191ce241c1548257051a06ec47f81ab145a033c35b87f90fe21fb440587df0f822bd257dc7230e192bd65408aeb8e2219642e54a818a4611fa473c2a904ae0a340dd88ff03561adc3fc87ed0fbe2a0452688e695030aa45168a810cb20934067860b15ea2bac47d4af58e7211143544aeb8fe2202c3e08ac98a5211fa540c2a904ae0a340dd8a8111fd2ace56e87f0941b0aa412b82f114192a0612b828d03562baa1c2c3850b7929de17182db025e25b252dc2f10695261e3268a5a8147028c4c34a5f83760a32522c1c10529290622585050dee2b0c510c4db043e04bc4d1806294030e7c35b89fd090510761db841d08561a9228cc5190a2e018a4ffc5130a2a018a4eec6b9135327742e6498b84f609dc09c80c8927b0c7c06a828e91df26a43c8c0290b8108061008791006a00dc4dc88468f2324f42aa871b13fe0cc42aa893d0f21080649e871b0aaa11ec100854708a21c343848ab30ce61e46199807e84031e4410047b9806e29023c8c6390cca1ee44b84201927a1c6c2aa82010f220cb6339832d0e151e464778790927b153c4c942018e36201410089710c7215544f2898b0e1a264c199893c93cb19cc4cfc3310e15262e2a8854f127b01fc477c8510dc2217a474c025005211d2402c4a51465080618482010de2139440287b90ce619c4130855516b2154403f800d101e212c42281a113f22874206884d1152215c0c388ad86ea27ba454c5fb0b89080638d85550f7211ec4bb821f0c92193c34286c9095208042a384510e1a13740a6812f12a1201638d83678c122882100c6b50dce0804332836712361b8449947b98e36155438587090a9e15443dc47d58892126c23947b986460c24185833500fe203c52880630de61e5e20486a68f2301fc4cf85510e190d9e38a89770d0a1b2c14b86c90c5a0b941b383751592169c3ea87ed0f26099405982b111490d9e4bb864f05ca19cc3388665103e23a442588a914a202cc097826506ce1e5c475879d09ce1efc23042018cd619c4339879104021ee440289770fea22b434286c909361b2c14b862d05ca23bc15888b691df061c4f28b16915b2184489807f089211cc4568476917b218403f48ad80e612642a88a5f0e1a054424a48058ce619c447b884d00fe1fde2a883330e19080633287b904022404410897714a20c0437188d286cf262c26e84df06ce0fd2100c6650ce208044bb87f50c9e112c23b8029130229443d2c12f09c1080632c866b0cca25dc3fa8685043e18b43c886730fee11dc23c86ad0d62113422787a5127a216c41786cb096a12c400b8a51052e22b4477830104020ac44178261035222f40be8187007606ac2d48a49039d1e9653b84b1095a201440f88270f4a2092402c4ad096229441808805123e1b8c46b4805948a0e7c5b285250dc224aa3fbc6590cd619944bb86850c5a0b943c8836d14021fdc40286c914ef250c37089208ec31ffc3b04805900a291425886e11285291637088f094030db449e86cb052e0ac445e81870b4e27964f282628fef0e7c3fb498186b60fd2402c921096223aa3fbc5c914ee169a3fac025027229423dcc665105624cc4bb8a5106021b8c46d47a5873e14945b247918e2a1c6c4a44779804a00a423b441791260e9c451809b0cd62e3a1d3caf7027f223c3c882d911361d3c27f889306d2141443f847b0122022c2728b6f027e0db41ba84c310f6056e2f883e0827f224c1b4874f0a0a21fc16c84ff1116226c27286b716de1fcc3fa87f106ea0dc440287f710161ee43e587c108c204fc2948981114504fe070883f010211f423f85650ad2105c09f8123074e1e943f7877902b5260604d8a008f230b6444d87910fa729143e047918e9e141416c836908f613fc272809b1136222c4c084c310fe023404587911146)) (q (ReplayFast.packedGroup 6 0x290229fc53f0a76304a63ec36d014e118a63dc0b3154931e6046809106d2162a511c653144531de6128187111931d60b282ab069d31c6638808d0122026c2c74c738a1e112423949c582ca128c4e24a4197aa290418489fe98e30234048858c8f6b013c3da4c2f88a230ba637c1ad0b9531b61ad8c6b88020e32634cc4f08ed10ce2f58432989b1b646264b3f8b262cfc2c985c30b7e1a342fe89570715313636f8c4d12991266224849908e1319e225850508e5319620084e098c716fc2e1860107151b3e30386ce958f0a645634c618892112c48545f5897a17d262fcba709c1314662884da98bb18dc2de4c5b8b86212c3144c5988b2315e12d86b297d3179c2c88be898ab09642d086b2932f09644cb4c5380760f0a628c14f09c1313e0968099018d30066008880989b1cbc1644c4b8c7e1be2624c395078a21e2623c45117fd31163978838988718cc4244c4187fe111a61fc8730016003c00687ee987b181c4e94b2d89e22cb2219c59114a90e6e219839b078930ee00687a6987300344124c37812a11fa61ac6bb113130ce06b810298630f1c43c4c1f870e11c2164cc1f05922e6239fc0af08c11956318896689df1bdc37a865512f902b6035895909de27ac22f837706e21d54056873e985f129c5ff4c1f983e30b636f894c8ac71e5451a89f30f261eb4059803b06ea25fc5528563078d30ae0b981fc983f2f5c36f86e3128e228c41e8c1e8ea702d405787550eb21cec3a981ad0036073a60fcc1f0c8a2a9a614c7bd08c1309e451883d12793096041808703a5089e44d883512790896112822703952f6e40b8bdb103d308e2fd882a983b1bd43798c1d061213943ca897d13e60014003800910460ab436684a9094a205c3ff80b318430dd42324c1f8a162aa260ec6f50de60b9418482d904ca25f40598c1b9046301440b4c198c9220aa60bc5a103e2189260ac14906a1304e007800b006d30362c886371819304631b85c2981f1644606c5e70b7d302e0c38a0894431bdc3798a2109b9290632286f48f4b141437b86f3043e112c3bc8a410f4a18fc3298063025e04e42708477181310944c047a58a0a1bdc379821f08961de452087a50272018c4d184e101322e9a3d2c21f089614143bc847308ee12c4207838d00c60d6c3d24c078cc61772277c4f309de1d5a4f6c0b313da2b4a602c4a9150d1f9e31a804f0fcd216644888590ec5300e12586a69803112424e8bff81ae123a087c1af035a043a5fec6550de92fee2e085bd043a06825fcc0d7051d2fde54187f097eb04f428d4bf38d960acc2604bf18bf616fa5f7c2c50da12fb62fd89d297d710ac1db4be98c9216fa5f3c6af051d1d0614d86ba81a31d040684be5819e0a3a5f1c4b5150d2f862f786ca97bf0224042856a97bb18e43794887910e003c005800d0f392f6e25e8a8697b30acc3654bd78dbe1b944924bd58de61bdc185864497a709640e24bd189de0ddc22f4bcf8dbe1b7446b490b979e2f4448c852f12152f46293852912112f3e49889170a4a24920f6c1ed0c4d2f3623a835909212f2e20f842907bd2f260fd8a76978f03145e2c30504f12f0e0a481669783261c03183890b852efe119823702f92ef60fd87610c492eee3b08622977317f42de4bb780fa1094315884d03f92ed62f885dc97671b6436a88de976310a4212836a975f00e401a8490975b10a41dc4bab8dae1b5448f4ba9928e18bc49c4ba7829e0472136c26d111d2e9631785a68f23009c3c84ba3804e009413d4ba18b42094c3594b9f80ee01cc2ab4b9d8d1a1a4c3114b998db21b4c4724b61889a167c3594af382a6037a558c27904fe094c0d14033811600ca556c475027611c242dc09b0a06216a522c0db051d28de36b8a258db2235a42bc01104aa215a433c035006e0a4a431c05f023921862e1884b82da212a42fc1871365216e2678507109a018a42bc0bf10a709ec13c821b0345214625885f58bea1b3a427c3f106d5213631182130c55212e10781a0909306142d448478e3a2e62422c2d915e5005e41180169087208442448399072211a420c8271089209641a8842901f20f44204801906620023ffc81f0ffd1fbe40d87ee8fd7205c3f547cf905e1f3a3e3c82b0f8d1e9e40c87a68f4320743d0479d904a1e723cdc315144901fe40a807e808320543cd4033804600ca015c0230081006e041802b003501fe407807e801f003c03f400d801a01fa005c00b00fd005e42780169093213400b484790c6005a422c853002d210e43080169083219c00b480190be005a3ffc84b002d1fbe42380168fd7210c00b47cf90b6005a3e3c857002d1e9e42280168f43212400b479d90a2005a3cdc841002d01d603a801680e701cc00b40398072005a01bc037002d01de03b8016806b00d400b404f8f36013a3a1c7eb0e851e2e3f587a68eff1fac3d040038fde000a3a9c7ef0ea51df6400877c8ed320043b4477b8ffe1e2a3bbc7ff0efd05a63ce81688ebf1e743bb475b8f9e1f1a0b4c77b02d1013e3af804e8eb31d6402747438eb6013a001c7430005269e2d089a6933b023451b441d80721072051c0a101451d1614e8744927b1cbc55643a582e22d821bcc08f156108fe12c8a44837f0aac49e418b8b3a06fa068c087047d02de2cc899c803b007405b401f803e062a016c02d01a106c601781b0807b) (ReplayFast.packedGroup 6 0x1c385870d0ce619c4332807f10660ace2a686e10f3902be3de883d015e0c84385870d0ce619c43458b1b00fd02be3de883d08ba0acc05745d38642287a159c05700b61bcc394832116b21c2c2e986730a36153403f40af915a1abc01480270b8620ac3de883d000e0014004824f0fde0acc412805900ae20e4057829b1032093412b832106220d32057c009000e00141598825102620340118019004e1af43f987f9147228f41f3826304ca061c0c18189015e02d440c824d0ade182c2f981dd103e1f3c0d583750b9a169c1cc8654915b1ef441e8007000a002412787ef05ca1bd441c82e70f420c6c196870b0e1a0d3c338814900fd205636988388f7b002400380050dfa0b2465f456f8046009c2b744c9830e132435c479182aa053c16f472980ae016c4c98a2b0a96146a2e9c70b0e1a19cc338854300fd158e23f882285670acc6624465830e158c13342b38012001c002871310721c9c002800700121c4c41c82b31952208435787290f221b24365882b094a12a414b881f0fd60dd405984650ba60ac440c472998460acc23d8c1b0e521ef23efc52316b220f23dec607103e0acc654882108f6306c0598375000a001c00487131072205402b805b08ca26bc0c3881905861b3425085a70c5a1bcc60e851a8f27002400380050c121e3e14387a688cb1f5c3ec89f3140a099451884648ef300940118c328e530a6430488188e27095c381c6d91039174e56f881e8adf09340f342b38012001c00288230566174c3898821049e1fbc38187eb016615bc41587330e521b2436584b7103e0dd423187bf140a0b0c66382668e5302cc0048007000a17bc30386090f9e207c3d381870e52099a2b7c007000a002412787ef05661c4c41087030fd6208c2b788390d5e00a401385c10c0217a4301881f0f9e1e9c3948ac705ce32fa394c39f007602cc3c9878f0f2a1eb453c89f3146a0f145678461154a10c429184e502ae162c36085868e070b1438182b28e271ac425688e88ba7331414b82b30ba6205c381c4bb1429174e159829910321cdc1b3456f85661ac40048007000a1ca42b787790de61bdc410862d05ca0ab436586cd097612dc3f5881f049e1fbc05985d3053220643ef8b191055174e3de8375184515be15987290012001c002856f17aa1ffa2b7c2b30a1e20844118729000a002400384ff0f3a174c65b882b09ca0dd422f87b714f21c0c364856f12a214bc41e82810e191c0e41182b30a1e208465b882b09ca1c0c2918cba8e07174c36384e510460acc28788210e520014004800709fe1e7465b882b0e06284c417470386ea117c3db89b1073e18642e4852f0cb21c2441e45d390460acc2878821000a002400384ff0f3a139439486af00b6009c36684b70ade207c2e9882b18c618fc37088328ba71b2c65d852f154220f2159c2b31046209c002800700121c0c41c88ad09ca1c4c41085d30d5e1c9c3658b670c0e20ac65d881e8e271c4c41e8005000e0024381883913da22b2159c8230e2620f4002800700121c0c41c88ad056627b628286dd0f392546567847d105e0e5466142b38e4e208414b84e50d5e0024003800505661fac4a886c70f2220ac12787ef13da0ac4663c1870f4d3316127881a92a3209c41085d30d5e002400380050d922d9c41589511977186465d4b678012016c01385a51832318a4a8c6070ffd1c4e4568005000e0024381883912a21c4c358805700b60c84385842d16ce1a0403f854d02a6146c47484b1076e330c36585d90525330e35782830d8e17825b3c005000e002438188390e260c843858659104622b44a888270ba61ac402b805b0f9e330c2a6851b11d212c45b3881e9987002400280070e0620e44a8871306421c2c216867300fd254612b881d0012001c00289510dca1e722e9c6b10012001c00285230a52149441e879d0e26174c386823912a20cbc16a8cc100fd25462e987130e1a08e4358881500b2015c02d833300fe2544660c42709c51c0e456805700b61b9c28e86b10a4223a43818cb8997f095c3d047038d821c0c655c6d310791c0e381854b0a9a279403f47038d62002402d870314fa1c34339867107ea01fc0a684e2915b209c3588009000e00143bc8821195620e44568bed105532f6291870c915b001c0028009049e1fbc2788cb90c121e9c0c38607115a207a65dc5ef105d32e615689c8996f1abc01480270bf6170265ac37719670dc44b34cab995620f412b8cb18dbe2072657c42509c132b6012802302ba035407e4cab8e261bcc19089d30d0a1c2a654c6b1093623a2653c0c304f12df62408b7d0b990c36186830f00c52a2637a86f30b7e04f454447a58f4a141437b86f305fe0c042078062994b044c27047bd81661ef42314ca386b20ee2650c2dd04220b8a46cc19d0b7d190e19582da8c830674321864104ee09ec09c80628217042c46c4c9f91160034005884092cb060c4b24c078b32301a64ec2a7051930a617384eb1851326e15b8a6a993302a41324bed8e6a2fb264bc00d001e00d264ac165020d324e14d8c0a9923198c2ef4479804a00a423c4c8f895a2742646c36d08e130c604480831861322e04b80c698eb1ce463a495b81662b5c4ad8264991302bc0014c8787960d641c64c85889613ec2394c8385ca098a640c73713a131fe39b8bd5896e2742520cbd50a2a)))) (q (q (ReplayFast.packedGroup 6 0x2a435f87f3147a0b2411e80df15e60a2c0a58145050e1e6c41c8afb19550a1e00380050012206c3f78157003220ac02c8057103a1b7c41e8b5910720c4442f834b03b6206211ec0af0839016e054881f02ae02bc0048007000a0a1c11e88431632016c60e82c9077e1076516849d051d0efe003800501be01e42f781c4859302bc002828d05220c7c06f423d904e00644158007000a002440d87ef06ea30743d38187047a1f5c3ec89f3140a117c27284f110721cac64186f6850f00644158007000a002440d87ef103e28c439b87eb191e20841ba80b313e20024002800710361fbc39b8c8f104208f600c882b06ea1e4a054c0a9139220d2054c0a90ade2062054c0af004a009c6088157003220ac35f87f90f0a1fcc51c8187050e16a400c882b030e207c0578009000e0014316841d106618bc41c872f015220bc164828f051a06ac0e181cb047a10841a9814500fd0b2618a832105922072054c0af077e06ac054828c883b00140048007003220ac40f8375108602bc20e87cf196e0a340d583bf93ba0efc0e7449d8642285220ec81f0012198c2cc8c070bbe06ac0e581cf047a00ec20e8817093a1de2143c019050e20aa33fc52f08fd19ee3748b6e8b031be434986f688f3149423f41578012001c002867b10861604412829710361fbc14e8817053620640118027108e1f3c35b87f907ce09340ee81ab0b9a055c259849d103e0e7c41141578012001c002867b1086160441288470f9e1adc3fc83e7052e206c3f7829b1032008c013829d102e09340ee81ab0b9a0e543fd87cd0cfe209c0148025020e1de423c8157104613941cf856d0fda1ffa423c2970012001c002867b10861604412881b0fde0a6c4e2467f895e30622c0c2970012001c002881b0fde211c02dc02500462f8c25a810708f21604395805a8cf70a5c0048007000a19ec41a881b0fde19fc423c7eb0532307440c467f908e20f433f87c30cf620d465e8297015e0a3c06780d710462b245188826908f19fc3e182970cf620d405783210e3e0a3c067884701ae2e8c4114847852e02bc190828d051e1c7c00380050012206c3f780570fd60a6440c8cbb03b60d4c0a280df108e059a33fc007000a002414b867b106a206c3f780af162620f4190871f051e19fc3f58299103233140a9870c8cff0a5c0578321051a1c7c6568cc50e160e66003867f0731331614b80af06420a3438f81b70e1a1c2c661c42d00fd32fe278845e96272c4c65ec31519612f6e36c88389627001c0028009052e19ec41a881b0fde02bc1478cbd0f4e0a6440b8a3101ae209c41186df0f4232fc41c872b05ee2c4c5ed4cbf9462209c4f3801910561b3c278897f103d32f633d88350c120a5c2b74cbb852e325638d86ca974732f423f481b815e2e8a33dc6b71036205c3f88a79052e02bc0128009000e00140138c9504ea1fbc14d88190cf632de1908ca9862a2856658883c8cf732b40578009000e001454c88390daa1b5c36c86d310021e743d0883d05b619ec50a4c959036205c14b8009000e001432a883918670bdc40e80af0dbe20f45ac8321051e148c2b146559866016402b86e706220c54369883d0e461952619c009000e00144568c3290370a5c05780250012001c0028027053a206c4568275186720e41788702982309ec40d49c5903217cc2b744c58046271450f84b909892da625c8a1e955f136c409c42d0c4519ee33d854b0e212036388868d0e191ca6155865b81ae28b21cec2350389006600c8bed10690e6611b81c4803300a40138aaf0012001c0028c330f4e1ca401480270d721fe43fd83e7146a196c60886ad0b2617242e58833192a17142fe881f073e0e641ce8017003202a619086db107900660d58007000a00245b487ef015e204c4068029004a006414682950556033c3f5803b01ce03a405480b3021e210c0ac8475092e209a64ac009000e00143248c629823002400380050052009c2e18c110c9220cc631c6d51071196e01480270cb2318c2e185c118221a4c419865b15ca20f2631c6590b2620cc32d883d188b1c8c5724b69815e009401382a104f51ca6057829705361ca2262c81f004a008c41184c5097e0e7c0b28b69090130ce15485ff0add30460148027182130a617e827c984713ac230468183f20b8a33fc67f0d0127f64fe8ace8a3b03940ab858888cb02cc232405b80ae00a4012805b08ea11e4225851c946312ec51846cf858a12f43674c1d8c1215ba557c82f0bce2aba60dc72f0de930661608a1e97ab1aec5b3c9fd09012c6e41084e50e891e6601480250a0a1d0e2258476825302cc40980190e8a118c09483f905df0bbc3a1879895331cbc54c4b19893623a622488e896271bdc37a84e50d9614a465d8c1894630b1450fc0250046325250ac1f900fd0bb63a1879905d927b62a684da932702cc614495185ee0b6a456c0af004a009c3dec30704f91ca65d1881a8ac7033c06b85628e27139423046818d0201fa159c1b7063a0a4a057c009000e0014057871318890a060fc8624815f02bc0048007000a1ca441e82810ce619c4332807f10660c94159870c85030a0438547298012001c00286db0da61b7c40088390f4218e458940af8012001c00280af10721b6465f40af800e002400280af10861ca441e8029004a1ac44f684768e530c8432ac0050012) (q (ReplayFast.packedGroup 6 0x11f41ca85fd07bd0e9e53c8ace85fb0e9c17e44678a52222c036806f00e214bc443808d0a4602442c3841d89fe2bda17ec94f111614a4447894f11161adc3f88a790fe6279c51c847b0dfa01c4036855705fa21ac4f885c7011a022c3d28acf08fe2b9c43d80cf08ce10722e3cc8d0b5626742e3847b030e21bc541839f10f6182c5bd494f8e7231c217ec88f0d6e1fc453c87f313ce1bf423d806d00e2222c2ab89f1138a277464680e10d6e1fcc51c806f00da01c42d3862d0dba221c57b805300aa1be4561894f05fa313a4f8c06f00da01c402a887f08fa2b9c1b68391158a117c1ae84e709b6221a4eec473138b01bc0368071089626ae36e8886933b21cc4c5c0c308e5261e1ef8ca307c1260e1b68ae692fb023c0468a5a92db0c544b6812d12c125b6150827892cf0934351496592ae31aa4acc291073a0a3a49ec1fb0c510bee13d8277027224f217cc2f905f6018a49ec21f00c523a622c8549022e1372456c411027a018a433c8670a2a1d8432a82ff0de9219e37b86f30602195242dc445095616121b9c63106e5211e22287390b1d20f62258caf15851fae435800d001e002c3f548358272031a419c3d311d902a60c480a8905f0d5c23e47a580de01b4038844b08fa14944434005800a1e92186c005061914fe002853e9057001464b4827800a288a320c0050c81208e0028a889043001451044ef800a13ba40fc005154d20760028c12903700145e04819800a2ef240bc005179101d600280748fdb00145cf47df800a2eea3cec00510b501ce0028072806b001401a4799800a219a03bc00500ed00de00280368f2700145d74039800a00e23c7c0051339146600285188ef300144c34761800a27fa389c00514ed1c0e00287608dd300144c5467f800a2b0232ac00514a119160028a1c8adf00145554563800a27e229dc00512791476002897c898b00144d54063800a018a24ec00512d9122e0028644887704f409882de883b12cc07f43bf825e04721ccc13306a10ba60028041127a1e7439783070dea18e43708800859304dc0b34275800a09d2143c37706e225920c0c2690302089414341818b5221240c04287821e25640e582050ead08960d782250b9509d63988a4084d306140c0c18112cd076e0c1826682af0aa41494129951a118a014c0b3005102c630486d0815f1cdc64740a985d2282203fc14b01bd016e0c389f680530dd44f88ade804b0e7c011c52508f900661c7849480130e7c1ba8c52800f1fcc51c89ae800b0064415802302ae00240038005055a0a8415582a9104a1fbc3f587a70d6e061c26487f31472279c51e8025005220f2012c321003220ac0048007000a009441c862f100201663918982804b1c6401240578e461c2a014c1570012001c00286d30dbe1b7450488390f3a082c0948058804f0bac0588268804b00644158187162e18b464186f4804702bc011883d06420a3c14680250e461c2c386815307310096013860b0add008e3698009000e001441c8029142a00240038005004a2be44128157005220f435d87f114f202a43fd8a350fe60c54516879b05ee052c011880b00fd009601380250c0e20d2012c029107a055c35f87f114f202a4012882700b632a402b81670052285417b807f8e5e0d3a02dc029107a02bc18f828f019e037402d4029815e0c845ac827502a60a3a012c73102ae1afc3f88a7901521fec51a87f3003220ac0038005001222b43f780af00460c7c0af828d069e0d4c17281db18161e9a011c00513ce009c011849f01be28b465840238e62002400280070fd622b43f7802702ae02bc012802300520a3c06780df18e6208405987130a3900a63988007000a002445687ef063a01fc21d85850a1e2c6a011ccbd015e00a40118005051e0a3406f848b0a760f6403f857704560d4a054c027195a09d45b480a884eb02bc1908b590e320a343858237198502a641380af107a32a414780cf01ae016e564882280b31e64421402782ae00644158025004600240038005103e016c41286bf0fe61fc44f38a79015220841ba82871046117c0138827097e09d427888171072040c067856315921f7a013c0a910420024003800500b620940ab86bf050e208c3f88a79004a008c01384c502ca20bc07e80cf0ac6148c02c883916b220f433f879d18661cc45954059800e0014004881f104a206c02c8703062a31d202cc6e7003220ac0ab86bf0fe60dd4003800500121fbc51c805900ae0c4418a8b970f1d009e0548821003220ac40f83750012001c002805b104a055c35f87f313ce118c0578025004e1fac0598c1084eb0064415837502ae1afc3f989e70012001c0028275107222b457487ee84eb279c00c882b015e00940048007000a009c2788655184209d405987ee850f207c05488210012001c002805b104a02bc65b828f01ae1fac0578025004e304400c882b06ea055c35f87f313ce2ba2054c0a9196e23a40048005000e02bc02b828f01ba122457d8cab10721e6408f879b142908f61a7869d069502a605780a9019e1072054c0a90592209c6568009000e001402d88251046055c35f87f114f202bc11e883d06420a3423c82870f390b262578a1e850f0c840048007000a209440f8afb0a46152c500807f038620ba11ec005000e002433f879d0f322052054c009000e001402d882502ae) (ReplayFast.packedGroup 6 0x21fc053809918460bf2001c88f0012226c2cc88930d6e1fe41f387850fe628f451c87fd0b3e168402080930c1e02ec35786ad00de01b40298071187e069c27686310c6616d443781c50536217c0c385ab044a0db40f4800306e221fc23b80970521000e40880810eb220fc0b481ad000507a61758a0882d320fc04088110eb21d54001877b03d205a22dac89300821ab4047808b00e2079c0ee860b035621ec1c785cd073e220c06d849489db002444d859911261adc3fc83e70fe6200c51c859f0b42010404980bb0d5a20fc047808b010201bc036881100e20e9c2d685a7162e06240c1836d07f221bc0ee81ab0b9a0d5c39d875509f213b443f888708ee026426e453d911e002429e889a817702ec5a3453d912e078427ac62f0b59121e35782a9051d0ee6048808f00aa12dc2d985b50d4909a635b889a8177002444d86e700a601543d9862d0f6a224c05d887b090e195c2d0859f0c2e010427a8269077214f450c83a687731ab4048808b00da01c402a83b90aa60f6427089cf013211ca27ac7b30dce015402987b5112602ec43d84870cae167c2d080410012226c447862d0a461adc3f987f11472200c53c85a7074e0db429e8555110621fc41784ab09ea222a243c091011616542fe85b507b60f842438bac8f6b014c02a85990b22195a05dc7230a46002444d84c701760fdc4fe86b6898f164c40440bb8012226c44586b70fe6200c1de87b30c5a1b9c356805300aa223c32b84b70f4a16842cf83a710fe010429e847108ee02ec26347b38e46024404786c196961a9a21ac6d7110d048e09187b5086918463d984348aab01bc036807109e213ac4458537110d14f6037806d00e2151c29e888709d2222a27ac3f9077a002444d86ad010201bc036881100e213c427a887f004211dc25980bf0f4621ac61f804f053a02a21d3c59f0b42010435786ad00de01b403886ed0dae1b64172888710ee046c5c684e0801300244478593112e2d7c58140238aaa228a004c3a705b21abc02a85a5137e00244ee826d0b42167c020809700461844363860912b1008e038806f00da002402a82d9074e16944ee826d0b42167c02080bf187e02644df8893096221ec24d8883073e12b444586ad0c2e27c427087d1110e29e401146118122023c35286ab0cca1c9c5a44009937e16941d380910116015443f89cf001221ec252860712dd00261d38009112e1d2444184a111161844422889f0c5e1e92308c8970b4a014c02a865704022bba004c6110c1221bc1d386c106ea26fc4498091011e27dc353862d0c72169c44f87d70f4a1ebc44584a10976220c004886a93ef18441d386c105b2199434288a30de62bda308c9bf11260e9c048808f13ee220c3a4839f13f21964332861116ca228c35585290e66222a4fcc091011e1a94354862d0c721ccc55c8b01113d27de1d38091011e128444589f713f21a9431686390f4a227a4fcc091011e184458f49f7874e128444589bf0122023c0378071112e2cbc3d2889f0e4e080459049bf8b4a16642f78897137e2bba4b7c96f06ca0f6a4f8c5a100a609842d281a70c5a2c5c571886e93bb1ab425884b708ed0e9e39a83a6939f0d7c1c849c5823613821d3c3a711462bdc1d388a3129f0b64379863916690e9e638888b0d920b643568055142617ec3038893111e21ec25b847110fe0dd44a7889f0de6080431686851106169c38487d10a460e9a4a7c5c70f4b13c455c45c78122023c316862f169d12de1af838c88cf023c0468ad4883b12b425b83f710fe21ec1cf837508fa169c51c87c2882f19ac59d43f7910614f463c439786a60c6c18842fd89ba221a134c72118e1038e17e889301c6179c17e888f0d6e105c2e387f314720e5c43d841d13ce09a4067837508c627140538873049e1b4c36f89af113e21dc0bf8c28872f0bf41cb889281c70bf444980e3072f166459a40e38b8e21ec17e8893083a033c23386bb0fe229e43fc87ad0f0a1fcc4f38a390f4a223c20b894f01c609a643f888f00de01b403880550dba1b4c36f86db110e227c43b8897089611c41b6838d0b4e0d6c31684e10c520b4437c40e3819e20fc046808b010220441ba847d08be118c1ca8397014e049c61b80ff10d6038c1e383f70bc206ac0dd886f04d2073a3d2c7a515ed26ae1b685bc8f4b19242e382fd1126107406784670d761fe43c287f3147a279c037806d00e216f42df836d02fe1e9461f89c510fe26ac053846f164926ae037806d00e2319c4d549c5811a022c23180a701662dd23d2c5bf02fe16f41b680cf08ce21ec046808b00aa23640cb886f0f4a21fc1c5846306b2029c07f886b0076073c0d585e08f4b0e04020844f017e11cc633874e88cf02340458466883b1adc037806d00e22acc2978529129e221c20e888a8b8f0bf444985f105fa171c20b894f11260244045805507be0f841ca835907221e944cecbf70d75253e048808d0a4614a42c3888a8f4b023c046808b00de01b40388297157e21ac0828107012e030c02081c1187e079414d886e8b8f0bf44498091011a022c2f589cf07be0f8443f839506da171c3e1875b13ce1fec23186bb014e0a5c55f8b708b8f0bf44498091011a022c23e84810a4614a4067888b0b0e139422f89e70fe61aec233c297020a2afc43542fd8122022c23386b70fe229e417e83a710f6))) (q (q (ReplayFast.packedGroup 6 0x228c2e385a881030ee444f8269114620fc040806f00da204403887230b8e0de42d387dd187e061c0c4818310de1824305889b10f61adc14e837306de1fcc51e87c90db21d5443b873b08ce0b9464c47dd8772227c13488a30e461ed617582f108cd1ece332872316a50ee62d283b88ef71bcc3168b2286f309a445185a50122023c354866506f1008e13480228e9f00443a747538e321e223a7c16b0dd119ee22a84530081195e1348aec8c8f1bcc44f461d86422af230bc66b153509a6038806f00da185c61f86fd0c3a313443b886f04d21fcc51c85a5162e18b4369889f027e18be17b8b068c3b1b7c43b8af705ee023c04682a915b10fde15083f68c2f187457b42698c2e09a230ec5a5027e0d9230bc6d3113e1cac4a745d380061aca2dac37716dd16c615282768b5f112c4434587849e32722acc16b0345155612b88e6882f116422b804086d30d841c740a98e721554054889f012202342c583690a6e2d1a1b4c36910fe31c424b888300da01c4048808d0aaa162c2ac84ad113612ac43d85230d6e1fc453c84168aab0da443f84fb0e9d105e56785d311250fde18a897c86d3105c3908368874f0a3c5e9829286d315541b48c710976226c25c887b074e0fdc44985e7111e0dd45b743f78aaa0da463884b910f602a444f83f70b0d1556054889f0122023427285550b15161e04780910d4e18b455c89d7111d0fde1b48c71097221ec1fb839f0976226c048808d011619645b285c90a461f743f083e70b16279c3ad87f909ca120435e8461019e0a5c05380fc874f0fdc1b48c710976226c25c887b0122023c35486590cd6224c1cf85c907ce1fe42d74369874e228c39c83690b0e226c2d7ca7b0d75161e1d380228a7b17a436543698e720e9c45183690a462a821b4c7f114f21fcc4f383a711461ce41b4886b0122023423f80cf0a7a162c2728acc8a7b279c1d388a310d602a444f8555159913de22b86b289db0aa452f443588b2262220bc8a3074f02a457b436986d2220c054889f01220234037806d00e21ce42c58533086909b6064827c81531cb405441e187e2136a054c0a9012202340458c710b16148c276862d082e226c1d3829701ea21ac25184b9095e220c43d887f0c9218e444781e104da0dd407e85af019e2b743e843a789ee105c44d888f09da18b435e87f314720e9a27bc64909d910762f68952882f13b43168091011a02a42c5852318e213dc20b889316be107444744f986ba1aca27bc4ed0c722cda276c6f3015313fc3a74009830e30fa001c0a9111e002444d86b70fe628e4001889f077304fc39783b8898f09ec04b86e887b30a744ad43b98de618b41d3c63916450d963978788868b02e407e42fd8de60ce437c41db8d6e25cc2d541698c722bf20adc5050e9d02a62c885930006227c0548091011e01bc03886490d4a1aac38a86828153002444d85911126164c44b8003113e024404785b10d6e1fe41f385fd10f602a41b4839f0b922c7432c88a30e2a1a9a054c593112e000c594889e8007000c263888e8007002444d80030e9e026c27286af0da61adc45187f31006076c05486ed0db21b541728877112e1c8c2cf87090082187405dc11b05c102a639185c68007002444d8a9700aa1ab4001816910fe11c405d80a9096e223c1af836d02b601bc03680710b56169c31788970b3216840208097017e123c61f8b7b030e2d42054c6ad08e20d7c004889b00e2164460f838f13d21adc44187f907ce02a20b4c0bb011a02440018587111613c40ad80a70012226c549846082b7002444d86af02d221ac0ad8297053a21cc13c82f105d71b6443b42878c5e16a20adc16910d602ec04680910006161c44586ad08e621fc278800911361aec4f587f30166279c439845f03b6131c001887f050e0db4048808b111e0dd4175887b02b6168a143c36d0122022c2ca8365111e0f641ba887a82d302ec04680910006161c44586ad08e621fc278808b020e03fc14b80cf01a6191c4498169110612341b2804103b7168440441698012226c35d87f313ce2f544c1845e81531644449838710f60e7c2e486590771000e2638009113601bc036805300e2223c29e85990b42167c44980410d6e024c3f9880300060a5c17e8c3f034e0d14276887f050e002444d86b70fe602a451e89e703b602cc0b4428789ee18c41d341698012226c35b87f313ce28f405481db016a1fe43c2883f0102204427c837506e20a1c0b4875310dd13e651c8009113619ec2d341db907e020440881db08c2118c27c84f7196513b6038806f00da0bf461f80530a7a16840d383450b3e010405d86ad08ee02645618434868b223c004889b0a7a166444986b70ff20f9c3f98a390122023c045805506da12dc2d385ab07a618b40c3886f15c21a9217ec53d05d7167c2d080410012226c35b87f313ce0bac00180bb0d5e1ab4048808f00de01b40298071056a068c13e86d7110e136c30b861b068a1a9a0b4c00911361adc3fc83e70fe628e4048808f011616b44d7862d05f9000e44780091136166444986b70ff20f9c3f989e71472167c2d080410d5e1ab4048808f0116000c0b482eb04f605fc2d685ab0c5a0db423b887f135e0bf643d860b07b62ce435242eb81761ab4037806d00e2029c04c80bf09ba21fc611888682d302ec35786ad00de01b4038885710a6) (ReplayFast.packedGroup 6 0x14460aa8b5a8a1b000c286851100c5204628184e09013200c22c8457100f20e4369880e90071ff44a686d712491ff636986dd12451f863148623046607f23eec003001a002c00787a08fb7188c3ed86268ed31da43b647db8b4208c40fe47cf80060e1c60f85bd0b822ab4208821d00c502c616187350161108e211836107e51f2606d8294832306445df47bf8026037a360c14b0d811ee62f385de87830dd41e044658c1611923dac60b0d551e9612583548ef7000c35186a10496110c3b085630df51d7e0a880a48eab106c6204753800615dc0b187030d4d1d260db8abc8e77100c1fa46ed91b6061c45a46c580ba1482360c09d02391afe001800b105519ee59688fb09d6246232bcac509c6136c098840d0a41191e0db828c8c870ac4302c2e302e60712300c3310cfa1c2a2d7c003001a003c00588388b4b0f741ef84070721121601f81e688cb00fc0f243b9846e014e001805286d300dc01a8294868b0a6423242d984b62912159c003025a018a0adc637167d043e017810e81eb0a6c26440e3889a2f32054c82d10b1027e2168bb68137168449e409185520aca047c49718e502361178c2a8117108c1b4407f80060034005800f0f9d01c604e807e80df000c3dc4053801a2072028c1a10b8501063af87be80470bdc37b40038046223c0018bed1135000e011888f00a621ec001886f0c0a0104028889e80db05fc504404181ea18b4011888f00a621ec3028091011e1aac3918b468007195c045889f0152222c07a862d011a21fc2788023111e000c2de836d16d601c4037806d00821d0461f408d80a621ec011888f00062952045c65700a3024404782d916190106011888f0082065c32b80e280830144029887b0046223c020837f0d7d014604d889b00a2027c437829f10d60a5c046808b01a60d12071c0230b5e223a04fc051052e014c43d8023111e023c045819d0c0a079a04dc023111e014c04d887a80a3008c447805310f6014404dc9bb0c020ae444f86cb0e3e2d1a028c023111e014c43d85fd00a1015615083210519014644d805310f6008c44780a9090a220c02888a301c6027c1c3837f10fe0ee4261896900820adc35d8197151a191a028c89b0046223c001809b00a21d4c44f8a8b0c850146011888f00a621ec1c3836d0152014402a815b0a410ee644d88830152222c046808b01c61aec26187f1056e02e453c83b901f91216011888f00a621ec001848506fe25a43598023111e000c33d81970b491216029887b0006024404583e107b612141d58b808c8703d4316805310f6008c44780030b7a190c1c3887e8d7f0b64011888f00a621ec0018bb88caf008c44780530bfa21ea323c023111e000c2e08c7d04f5190e011888f0152222c00180f509e218b44d5845e8ba70a9c13c45c784ba1aca029c2d900a61cd40298023111e02440478b0e8b5f000c2d2c2d90b7d134e2788b6e874b0c1c60d405391360e9444f805305b2227c011888f0122023c03780710e5e1a9c35585e7189a1a0c43b82f70831014e029836d1332056c16c897682b713940ad86bd16d621fa1fbc9e708bd0e96048808f01ea18b45a387230d81014e029809f8046223c001809b85b216f2029c023111e014c2fd889a80a7008c44785e705b2008c44785ff00a6220c449800300de01b4038809f07ee228c1d28c3f0d7a1fcc51e85c302fe134c42585a5113e1c544bb809b154116964d988770c86105e1728a08874b014c44188930152222c011888f0bfe0b6404f800300de01b403885c3032e105c44385250749105e001841716b90fde054888b0a520e964fe86be813f21bc011888f000601bc14b829b10e6093c1fb85c310ee065c0e2828d06421b7c451405380a6027c439436f849e035c1528290813f008c447800305b2170c0cb867b06dd014e16c8023111e17fc1308023111e000c037806d00a601c42e184d30342174c2288887074a027a263c011018d0b66011888f0c5a192416c42eb849e1ba4263801112b10b6644f80f585d603d416c43b9819e2b2216cc89b143202a444582d910fe13c436c83b90dd90bae17580f511350bae17580a91116169416c887f09e2008c447806f00da01c436986d50dae1aec4518897110e1fcc40186ed05ca0c6c16d81fb082e29ba2d2c6d904ae21da233c0c3057609ea1dcc2e515b621da1bcc2b504ed0b66011888f00de01b403886d50dae1b6444b888710ee112c134c25714dd03d60118bed111d020638f8be2804709a445180810e36020416c83790c0e21ec44f80f50152222c01187a510fd008e040802317c621aa16cc08104d2228c10088830fb6008c4358749150d03d604082d90c5a195c07a8646872f05b40d140818cae226c13488a30102227c3da8269114601c4037806d187e29ec44f802310d60e5c160886f077227ea1cbc08f011a014c028839706a90ee651c80f5162d0206040889a86e706d4146413f8022032a040c26911461f6c2d2813f0d6e1fcc51c877a8047008c040436f80062d72011c2e506e6008c44f826911461b64233887681030dcc011889f01ea02044c2880700061bb41b786d90d8903d613485c71145008e1b98081130a1fe4011889b01ea1af21b9c081130a1fe413488a30d6e1c6c44d436f8152222c037806d00e213c427485af10fd020613488a307720204391889f04d2)) (q (ReplayFast.packedGroup 6 0x2596007800b03b6182c3d38187187e031460180628fb725943ed838c963f112c26d84dd18da2ae45464863958a2af40f6886315da136c04f842d139e1f6e03087da90c72b14431800f09c20e443568b1d80c21f820f6c23903da1f6a463c315118d2c6e21a8afd09b52c66005842513892c4e12b84f6938b11644e24b0f93121b7c3ee4b0d88020d6c1c54b0798ae01d2581c45708b2210641c88431082134c4124b01989a239257ec98106b601da463c2fd15cd1bb637688c695f70a844294af98a8a003c0058792876f0d641db4af787a2101c2234aab91e22aac49d4af38f261fb24b9c6b712e62e92577c24f15392bb622b845900ed218e007800b10c60e421dfc3bf0df12ba657486df0db6237a574c8e50dc6251a55cc09915712b9e5d988e30dc62512549c3d1080e0e4a1f1c3cb06b2010a11aca9307c608d4570888295c7064c1104ad58c0e1a9c203838c95270f8c11a8ae1001a08c40378a930b2e16e456a4ae182aa05345614adf82c6018a564c4ad0aad2a4e54985a115b12a4e03c82350896005400889fb023a2ae402f8a8d071908d61f1801515262b242cb85b9046a003408c815509be26041f48aa6846b097411a817d83ea05f2564ca9307c62b14564815511052b7635686f9059a1382564c4df0232220a55fca4515912a4e00a801115261ab42d98391158a017c62f84da95270f8c54985fd157d2b6e5cc86df11c52b6611c82310c492b5612c817c957f0f8c54983d1002a0e445628abd00be0044006811d0472137c3118abf09c211442ab8afd159b2e64564ca8912992b0639c86a6957f004408e84df001a08b411c87050d4d2a4e00a80430716165c2dc805f08022a4c55ec155029a137a549c011001a01bc08e823109c21ac40be43e3862a0f8c54983d300f6112c008883d08e62ae6096811c95270f8c549844b132d2a4e03d831507c60054008838d00be047441e4a4d922e250452688f4951b0f4c23943e3802a2a4c54683e3154d04a609486b6891b11442464a8d952617ec5464ab38ac61be2556c89b15370a8413b4a8d80f60c5454d8a930b2e0054008836d0bfa14ec1c5805f00c2047426f8535085a07845464aab959e244254dca93062a01ec00a80111536047402f8aa78bfa0e2a549c0150086181c18a807b002200541c8805f023a2a4a54dc54b09bd2a4e1c8806100be2b141b68a1909be138429a842d0d5a078429d8a8d951229da545c5ab174a232c0c388be95131b4c36d894495070adc6534a7b8e42161253bc94b129a241c269893094b7296c4a64a198a9619c450c4a5f830e076a52dc94b118a24e45d48a5581ea233a528c27704fa0a940644927929a2454294892e921b249c4864a458da6290636a8946946324c465f89069447244c294892c944316743594a1f836a05f2493c529124d0aee13b827d0576032250ec59d0b8d286626d844b0722010c20383cb085d28561e78a13880e0e2a0f0c06307d21f7a0acc45703c105060ac8569028203a24c4c00d131127fe18e835293fb1474184850b09fe1e6c18a8119069a0d44155816693f7112c41e898109c122f6031889b117927e6206889a93ef1abc13d49f1833209fa4f4c5910bda177a3e7c5910bd61f3a4eec25900e50c2e4bb86f70616209a4c8c6731321275e1988333001d26fe23a8aad018d257e2fc83ad12bd26ee12081dc81ff0abc01980fe932b260c4ca441d8b2210724d7c0dd063e0a524d5c22d0d4d26660998166932b055421682391313002c007880e930710b40aa8239001919e606d8455092919de33c86770d7d25f612782a314bd005e007800b001a005a451c24f0546228a4b7c30502cd20ae3398671105525a612782a30c8d256e37480c900ba068a4a9c4af0a1a11ca4a7c19704f50866019810484270954129880e826f1044395821906a20d3409b82c500c6084c16f82db1016050c12f84ff023d0866208821900c604c421d82dd0452097431c81fe927b189c311817b03f924661558a2c91f72d9c35b48d9865a1c2c33886be915b1bc445648bd818209e2456c27901821952451c1bb0521227e34e86930441226e182830300c5224e44984dc912f112c561889389b6044c1f48062900b1cd4402488f8dc61b8446b488b8bbe2fac2f041f783ee0032441c327001921fe17a82f300c521ee18082ff00c521de38a802290cf1cb44334003800622b2433c00310cd09d60018274800b000c002453f800614fa415c0031055209e00188268c83000c32048238006208a410c003104113be00184ee903f000c40f481b8006206a40cc0031031205e00188168fbf000c3ef400d80060032005c0030015003e001800e8a33000c28c477980061de23b0c0030ec11c4e00187128e07000c38147f580061fd233fc0030cfd195600186548c8b000c322456f800615ba2b1c0030ac514ee001853a8a3b000c28e44c580061312015c00300551d66001899480c7000c031449d80061272245c0030915082e13182670b5604941fd8758831306242d4820b04c5178e2f8866d075e178a439c6390c4d21be00185070a06018a435c21b034d21662ce859b10492116001800f18711706001854b0a9a22f2207c70b07720a5217dc003033a23642e0840f05f50be600182f8907f030415b8ab0905b000c2458624903b000c0078c3a861b000c18686490709) (ReplayFast.packedGroup 6 0x95457d4adf881a226c1dd886f04962c3c1018009013e2b7c3468351069a0adc1644adf881a0eec437846f182e2b7c31286af15f52b7e1078288890f2cdc004836d090e31441f48ac518da2c3c1e98adf0d1e187c3768473018a02fc44d806315c601ca56fc009090e314463683d307d22c3c5628b3706da11cc37680c5017e2cea243c009013e2b7c587860b00be01842008b2509c22e9c04e8011090e1f8256fcb3700122b7c334866715b6262259fc29705252b7e00485d107a20f2c1e98b37167e0e0c58f8473165a0fbc5a387930aae1ce44238c0315bd1e4e24880970f252d1e2d081f70c492cfe1c88ac500be018426d84e10c46189c5d3809d0b4207f4248807d048a2b042ab41f18b4207c43144b3b9676018a08bc14b022e0a540b98072965b136c59684e08ba331b430686630ba12cee60b8072966f002459ac66518892cbe48a893f159e23ca0dec28f051a00d40de86be965b053c55c4b2b8baa183415189c303b20a4a2eac6b30baa0a52004c00915d12ca615089f2964b31b41c6840d09b5002604f836d0012112c40683bb12ee1a74591c67300ad27b60c388cc8fb714141dd4721848a1a9a34ec54b0a9a1f6a180c00b02390b3629b87210b0a080e27d83ba8013027c101880d0a9a152c34e83010c160db416689910b820034029800b103a1afc3e3829503b6093c004469d8b4605ec00681770ce61c2c34e823a859b0db435982cd04b2096c412807500e60f8c41c4301813e080c636838d0086017c206881113da0c02101c5f10cd631b41c680430e161c4402f806110221a742a6854b023a2e14008800b040608ec2ea86b291fb112c2ed448d84a21232463c5fb118d0b5e16b88fc964307cc3144b1386be2c4a217c42f001d2c3e2ff860b071925962d986b2813f0c5404f448d84ba06921bfc54709190b2e1288964846b1b041dd41ed82a21afa04fc23503da16cc1bf8ad9161e0054165809f02aa003a419c46910652c3e19081ed046a1b042828ae1989a2e644714abd89f61b024d5c6d911c10b2e22b801307e20b2a476c72b0add0dfe1bf8ae88e0b1404031437f91da0dfc0aa85370e0a152c0078af713552ace03a8b2886ff08d4476801308ae0dfa556c90516de25224ebcb6f1209270e1518a9091db08d455981ed046a1b062fe88ec85a72dbc4694289849e2ab20f6c23505120b4c0aa84cf03da1b044ab842d001d1b06144823505a6133c0f68155138621bc23784fb0d8210341b6838d07a2055456e86070c16275c2ab82cd15f61bb662688db11c21bb40ed49d78e0a1c1c60149c3881a0eec4e78015013e003a169c289046a103464389c307a20b4c237837d13ae2af256ec1f1001a16845c84abd90de112c55e86690cce0c7c5874abd9706305c55e831d161d2af60a8814d00e6096c05249d7846a0a244e183d1081a19944ab839110de1c8c60149c3881a275c1c946c1851208d42068c870d820554267854503da003c35f839113860e32360c235081a321c36083d309191b06228840d072631b428384690d810a2611a82891567141457349ab847226aa4ebc44b18da275c1c649f3989a237c46d88e311c21bb427a49d780260b2a49ac73518051b0624986c109c5231e303838c8fb716bc2e083e3801e0034005880112e61f1a1bfc35b05950c06051811c859b096412d807685970b2c2714289846a103456283e315260eec4e783930026115c1e982cb15ce138c16681550a3a115c144800f085a0bf61258b26851313fc0aa807d0aae239c144849085af2dbc49a42d58fae26144f987f90d6e117c48142d3958a0eec00982cb08ae138a166c54b13ad0b2e098814d023908d611a88c705fa0b342d98ad905960b5c1c08ae105a60b5458c880685a7112c16a87070c4a0b4c35942d588962b0c16a8a6e8597312c17f83010596018c200862885af231c16685b315b20bf411a8add0fb6055458c82d706fe201a16bc7db02aa0bf446382cd0b662b6456e8b0d05ad1f6e46382cd05fa1f6c559496585f209f2166c2fd157a112c4b286f905fe0c041668c6500c525964b28abd15c20bf45918b251632231c11a8b2106fa201a590cae118da0b5e16b842d163a26524b2cabd15c20bf45918b251632112c463823506da1c14383854b0a6e255c16b8af707d231b41e98b210f8e25942394b25864e0bf2591cabd15c20bf4463823502b210d456182cd0df22b74407807500ee2c7636985ae95bb0cac17e4abd85fa231c11a8ac5157a27145598b1d05ae1c1c4ca842d001e205456e862905961be216bc6230c4e1ab416b84e0963b08e44ab80749567136c26f86ad05ae18a217ec2fd16460e2455982fd16460e0411a8ae1118e16cc56c8b1d013e002c5ed87dc963b2b645618b1d023a1e8409786f917b52c8e46382fd0b662b6411a8b2502aa027c0078b2295f3114457c4b298016211400788430a6e134c64f4b25918e0bf42d9823502b22c8e2fe8862963b11645c9800a92c70534039845909b9218e5868b1d07151f6e2fe8b0c85fb0bf418e8235118e218c570844b163e258c009800b107a10b455c8a8d0fb5258e11a88c710c62b844b1844b16460df45cc8838964731b4270811d00be017425b87e092c708d4463886315c20c742258963001e002c3e3836d163e1c1c382853715ee1f6c1e9838308e62594590c6071049))))) (q (q (q (ReplayFast.packedGroup 6 0x2afa078c17701e107d617c82cd037a002404f898102320c043058c6d1432003433981f50366090c11d4301859a08d430683d1060225dc1b6869d06ff19cc3918720860306f404f848685f306f40048b1b1812271440082f9001206f41668b1b1812271403a836d12ee1a72166c1bd001216cc2e381bd00122c6c60489c510020b3417cc6db101d0b3643b8c62859700d401b8b3e84db17c42f985d0846b06f411a80090be231b405185f3138a28741b681da846b00240de82038b66176a0dec44b037a0dfc2fd81bd801218bc0de41db904a1fbc3e38a5f0f4d06f622581bd158a002404f81db0406026c4044203813e00240de81db157d07764f688c283b7112c02183d30722018402f8a9308b21ac4356836d059a20340f0884109ae269434e41bd88b21ac404f8369001216e40ed83d3089628545868451097e06f435886ad04da1ce45c741db8b721164358809f0bfa076c1b4800908962c340de838b080e114435886ad0e722e3c29a855883b705c422c844b06da210422581710bfa2c34004809b157e05c422585fd161a1ac418041718c5e002208bc1fb05c5028e004809f04a2028c08b840d08de21bc17c8aeb0595045e051844b001209440ed81dd022e0f4c23686c7071a09ec359806102e218240d141178146112c23980bf0012076c0ee8251013e181c6368b250406151408b420383b60024051844b03ba262c04f84730c0e31b405f820314510776128896483b70024051844b04a2027c1b681dd07a611b411a8c6d138a076c1f1803516550f8e225825114410ace12882f11505076e30682b302fe063c41281db0f8d0ace4e1860c846b16e41c482ca83bb002452e80a30896027c1b68473018a02fc0ee8571056631b462885f30ba2176c2ce885900ea08d2159c25106da0e0c17c806305b628bc0f781f303d604644128235907201dc1f141dd8012028c225836d013e29744c58473018a02fc0ee823505661004408880b070618341788a688567094417c806305b607bc0f9882509a61f1a11ac2510b6616e41c4881b05f208d20eec0a3089611cc05f898b00122974128809f0ae607742f88c6d15c6080c2ea41dd889611cc2b980bf13160acc636860d00562c94628853503ba01d4151886283bb09440c7800d03ea06cc12182db04e20772159c44b08e6031412883d107060acc17c806305b607cc55f4573817e0314128838905f2018c11ac2db03e607bc41c86d51001028e11a80a2871f09f407d827684db14d42b9855882db13c448040a3871e0024021809f0146182c4e2839100c2017c0b6826c8ab300340be8bbf04561a9a0b6c251034615640b682db04de0a32269c80112e620e20dec1190a72137a08bca29054e045c0de417d82fa00321c7c5b90012027c05189c50bfa0e2c02f826c860317f41c5840705660c02136c25105e2326c1364301956616cc00489c5013e0db43598b03101a152c26b89a509a50ace29b8a7a83c319940f040a384a2100456282f90b720b6c51782cb02360acc0f981ef15f9002600485ef0145080e08b80de8147080c004838f08960b4c1808607118e31b402f8061081a234424d84db09c231445d385570022028c03e866703fa189a468c44b165a11ca101c009071e12b464282d30406112c3038c6d16590c06004809f071e0b4c2258607118e1c6c4068c6d00be2044385854d0a9619cc18046c1849e0a9c54886b302e2214a1c7c00905a60dfe303804285a717ec004405791fe24a449f40098012015c16985050d810b4e00485e715c2027c02b800905a6112c2d9837f101a1acc2e0825915f50dfe04f80571066002455e82d3070e0dfc43785070b661adc3fc83e711aa19641c788d111bb24fc48a8a7311e50e3e125872306a20e3c1a648d58e46300c387841f15ed0e3e1558bc315410dfe1bf88f708560e3a468c21111a219643128bb291a31b6446888dd14e62352169c36d05a626ac4a442d389ca0b4c36c89d6957b015c55e800880af14ec02b4ae388a214cc26d40f1851a03c414a405780ae2b9a511c945125632fc480486380a61afc149442988520e3a04ec09d0069045e0a9811683ef288c4a541178296137a02bc0090b66045c2258aaf00ae07dc62688630fba2d1c58348638cd21f7436c85ae83ef00242d9811708962b8a08bc0090bfa16cc04f8b0d10c6188c31481730cce07dc0bc811716460a52557c3ef155d2c8e0a984de90270fbc4094379849e0de202bc97700ad260626e84e10a96260257dc25b00e9015e559805695c71c443594ab38a9a1e6604f880c81430aa43cc40578142199404f8056825704bc09540a180122acc22589fb0b661acc050825915c52ace04f8ab315f5134e422800d193e16bc269884295671164406836d0a962acc591800c873304e41cc4afb801216cc57d86b2966f2f7c4444afb84b2096c571c8390db21e82559c54b156620e2094c34d06a20b0440541278252049c5b74adf812e00d2494c4f1125108ce31182330c5127760db823a8e23096c4ee44878e22121c26d46ed833209da243c4271301002629d8009013e0db424386ad0d62112c22c839100862b14030860b0c4618a45ce87e10cca1a3c333816d03ee1bb4150835302ba1ba2243c009013e0db459b8487081a0eec237886f161e092c376889b15be2b8c34682a106992b8e3768c1700e6) (q (ReplayFast.packedGroup 6 0x6562c981ef037a218431484d9163a055412b82e2823b2afc2c981ef037a17fc002811d05a20654140c2510b86065c14041958b2606f40f782d10b860464425896b032a06841948116832b086c0ca82e104be2092168c00b1089047655f8593000a04742e1819704a209b4140ca6f08ae1164039426d8b2607bc0de8b1c823b2afc2fe85ff000a04742c986b70b86212c101c6250cb21fe41f386d311b907be334828083b713f4382411d8bfa114408e408b8116125200cc00f0d7e00620dec3ef0cce188a0a1c317037904762aa85950b2e047433c814282f73284437415b80c21b120a1c09f092904760458a650071038e10d82de813f16542cb8034800b028c2f780e3013e2034002400988ae003c08c84e2800b028c00280090a0a10340ad81da8013028c0718005013e056c0f7800904da103422b835b09c604c4009811d0286076c1be85f313e6226c0bd41ef83de112c0518005081a056c2f884b70bb507be0ad8005081a028c0edc5f10725056e2f380a381c6027c40680a302b62b14002840d0722076c0f7851d139e2ba44b5821105a1076e0518005081a0be40ed41ef800a1034051815b0722115c4e785da83b7001420680a302b60e4422b80e30cae140456284e300260e4c1e98a9303b604740a18b7283b7001420680a302b6273c562839108ae038c32b850100c62c841c984e5013e0db4305887f04961ce41a682a1155a0b5454582d682b7038c3cc81db05a60d6c22b80e309c6004c0028131023a050c051840d00c616e404f8ae902b6255c4b5868f04220d420f5c57f06a1076e071809f101a16e405180e3000a10342fe8b0d0716115c1ac84e30262046403181eb05fe13bc34d868d03b6227a0f5c0a30b6617f45868005081a038c1c5845709c604c40318b21157d03c64a18b6f1201028e071809f101a028c0718005081a17ec46380130c0e12dc63684fb10de141c22584e301e2176c08e807b00f22bdc341893481e3028c2fd860718da112c07184e3000a103425b88c710de027c4ab896b0466199c3478211001e050c07840a3813e028c071880c83b707ac2174129807200d424940a3800a141410184fb10de112c071809f01460d6c1af837d09c6183455f824b12d62e7410881288147080c002886f081a027c1b6800901462c3c43f825705ba0b6c08d81ef03b5080e225838104060022180c24b10fe088217cc5fb0c0e0e4a167c2110c510a1643f82de82931cac40f40f186a21b0c1a540e382920014266840d013e17ec30388c7096e0e4c234846f01e20b3c07186b3050a2d0a078c71b01e10b3e00281490bf6103430383930a0a12dc26682cf0bb62b32167c005029217ec2068607072613ec43784b7118e133c04f895712d6204c5ce868f042230542ab42cd849e239a0a4c53b029107d61278a5082930b3c0a482cd157e152c2a68af703e90b3e0a48537157d08f6268886f04ae32820a4c2cd06be005400284cf081a0db44b58813046608f40078149059e1f8402e82110a420b465ce86f4859f153427281f30a3a29dc3698aac82930b3400284cf06be08cc409800f12d621bc10682110292027c5ce8350859b001426884cd09ca027c1b68009059a0b3c3ed851d0a0a2594168825f10862dbc41242cf881a0b3c5538390859f134441984cd10de13ec1688ca104be0db410182ce85a309740f782e2859f01d434e8af2859b001404f800904ae134426682e312ca07cc43783ba847b14d429c800e82db05b4495422985b608a41a641bd848a0d42078c54b0a9a1c2c339800e800b00141ad845709b600141ad8457002603c40de84e118a20efa11dc17f051106f60de85370a962bdc002845706b631440fac37f001d078612189dc837b00141ad835f00862afa0bdc23d02f617cc594417b8c1a0934154834a82e31fc453c8b2e81e32c4c0024059883e10b4353404388ae31445578233001d00160de80090146027c002817b008610d426d8b1b1342080c5928ac507a611cc2ed80f11069010e00481bd000a3024628805902e2010c2a5800d018f1c6c1964043800a027c00480a3037a01640bd817118121384167811318a227142fd860700861cd4063842d15aa0d0c2ed81770519031e39a8be3018e11cc3ea8ac882f7001402c81bd0012027c0b8825d05b605ec2ed41718bde17ec2d185da800b01640de800509b610044634005813e002416681e100b206f400485fb0c0e31b402184e105a2189c346800502e1078604f8009046a1be40b8c0590bf600243038c6d138a20e403b8075006a00dc0de8c51118e018402f809f03c1016602c809f001205c40fa82cd037a08ea166c09b09b2045a11dc23b0d5e09a44e2836884d31abc26c8b8a847708ec200823b09b2095c17181f305ea018a02cc171037a002404f823500b22c3c02f80610802271462886f9006e00d403a883900ee07860f086af052907860f086d3131108d612e895480b308d4134860d07960f4c0fa8171037a002404f86f900b20b3420084d9158a0b7416f847304be07cc3c987ed00c6058c42342cd938a201a134c171037a09a4004423b89c20b44314411784ba045a0fac1bd09b6100458781f502e200240de889303e6027c17982db14ce123411d41f5801205c40de889303e616cc31285b903ea08ee347822083eb05c400481bd134229ba0b8c17103ea) (ReplayFast.packedGroup 6 0x23a41938b18823b16840fd89a704ba206431283ef00ba18b408e85a90a9205fc037817c841324bc272886f0aca18f412481f3182e10c441c86a7067202ea0b8c44b07e2082c089850709c1028e093815b00da006c305844b09f6028c10486d302e21ada104c4fb08960e320eec089010622041cf83c48147028c6368ca50e05039643f80e4824f05a4307806d0036182c3698837113a24dc479890503ba0dd459986b704121fcc4f3897f024e0ff43f3415b82b605a2131c37507ed056e0ad8abe847706641bc41dd952e0772110c5a1037a00343348b4682b7056c56d420b8b3e0fc41b58b390fbd0816160816506a9080e2cf83f11099056e291806d0036182c0ad862d0c7a047435b87f314721b4c49b81dd91e61cf448241af826a162a0adc06d02b60f8a0cac3e9013506261f4813b00c5056e00d815b0a4604740f981af0a4604740f981cb102a0bcc05d415b8036182c291818902b606541028892832b148c0e581dd03f607e410281950a420fa4101420588a21b4c49341958276044c27183ef102a097c0ca875f0015077629181cb03ba14841f4809b0c521ab4101c4e3023620520eec113027a09ba0e5c59f07e206f40f780088347044c271415b82b609240ac81f300c2068a0c4c0050a46006c305818903b6224c35684510d6e20240fd8202831306240f9824912d6068a0d7c5a1031a097450f41a390fe1f0411080bb02fe063459987fe8313110c1c941818a3a092c4fe401b8a76006c0b4c6d312910496228811b04be065451382e30a9207e4005410b8b42097440b404b84be065200dc10b00da18341df801b00d60494282804b08010496036810b07c5047643788968217006c322810a818b21bc225826d018a2a32085c3bf003601b4306806b15b61b7c3698837113a230c21c88cd03ba0a6c07a86b90fe628e451e85ab0312099c13183fb024a0bba026c87f062a0132035c63b07d211041c185030825013612b80e48037006c29d804c803714ec00d404b90f625ea017c00b1039006e03683e30062006c017804b16822cda025c10b005e01b41df860d15b61b4c03586b70fe628e44f3839717a2012c14b829b119a10e418a82f100c208d40d18a6a80971fcc51e8a390c1e012c178843900c218ec1f484410826026c27281a313d6029c584404b906e23340ee8b1703120f42017c06d077e1834222804b005e0a6c08e86d3088a012c23988cc805f0efc036860d088a012c017811d8a7214d456d86d30b5e1ce443f8669048a0c5c3a98350815b1b4c44e402f80da1ae43fc8785077e1834056802f02171b4c482402f8d721fe41f3802f0fe628e452b844500961b4c239811d119a196410540e585ba0b6c089842e815b1114025823b05fd006e29d801a80d71b7c085401b80360136369893e809718ec00283928037006c018c6d31185006e35b803102d2148c03683bf0c1a006c14f86d3124e30bc457401b8ff20f9c0d7802f0fe628e452b87fb146a1e1451e89e70c1e0ef4369889d120a24bc295852d015a01ac025804d1092061410287510b56074c0e58371003606ac1e58181119a02ac12782a108c20a442af80cf01c906b62cf884e815b1fe41f381af005e1fcc51c8a5713ce14a4295852d015a06b43b240318d6e01b4306844502d2148c1df87f314720e5c01883930da611ce39c889b023a1a3c33386690b5e057c58a41af835e197c2e5446d87fa169a11dc23b184904762228739023a18f4601411d80c6058c08e44399136093c18a896d05b610be0f98062872718ec1f484fd082500c63fc83e7005e1fcc51c8a570f0a28f4291860f05fe1b4c466890503ba0a6c10580f5044a16ac32c865d07f60e4c1e58531122900be018802f0b990bfe438829b18ed05a6291806d077e0f8c0b4890d08a20bfc200cc4d11b50bfe31c840103e60bfc4b580bb0f8e168412e8235037a07bc170814d0019100628e889282d313fc0b443e38da624da0d6c9c703590e4e39c8445093e0e4c2c2863d03b50e5e1b68ad10145083e1078396815b14b405641ad800206b401e85cc87ab0ddc31885a687a30a6c31a87e50eba02d4133420b830e0a6c35c87f3147216ac1b887f907ce28f407a8c6f0312082a1e5c29b00d61f8c0c486348417082c6448266877f14ec55f43bb89f6216a1c9c739088a127c2998c0303b616121c8c187050d0e3624b847086fb02fc3a14369833e147437c406d8a7601b2173c19d0b2619042e142cd81a600d2109c495079a123a071c2f910de31a2036c0e306fa17f41b485930c6e0e344a0894b11ea01b42e1819f032e1f841f483f100c6084c4078459022202f405280cf059a245c1cf88fa80db253447285ff0c6e164c1be88cf05ce170c4a588c5119e0a6c036426d88960314136438d81c62b6a1bfc29b053e229a1bec5b701450da657380e381c6192c3bc811310fe0d7e12b8a5285f321bc56142df8a96263216bc8f3073e245216ac6710d4d0b4e21c86a685030ca444140e38a76038a05dc25f017509be12b82e084db21bc23b4195823610d465082dd09c621bc0ed813d0806148208ec1db0b160f542c440e3800a17fc55f811d0b2606f40f789890502164c0de81ef1312046419481170b86212c07181a0823b047455f859303de17fc002819504a2170c0cb81c504da05540a9851104de0a4a168c2b71179))) (q (q (ReplayFast.packedGroup 6 0x11442528019029a054404584e2825b0ab41be89c88133026409680c88707104420486aa82931b3407e84c081b7036c4ac40a38a3a142c28482b10292158c12380a306aa0c7c0b3437d8a760bfa1bccadf10a50dce1ba88f48427002c10943718e3e2a8219cc17f15fd0bfe00b8ae714fa0bfc5cc894c865b12ec543430182d600da17fc01715ce29f456d42ef85722e8412786c10d6625642cf8ade84df112c2828820844b194c28486f283db06744e141e981ba1afa0e5c3f908d906ce08684de835b0fbc426417185de1c3203fc2b5031e09fa027c3e912f1005e00b817080971164025401b8b2606f200bc01b002e013c2fe85470a9a152c35b87f907ce0c0462240178036203400d804f035a06342fe86b70ff20f9c199833105be1c2400b800b00fe0034007865905fd06b6391801a809f013c0b8c01b02e2203407a85c082e30c8400d416d8e0606f2078c6730e15013e0d6804f126614ec0b8404f80361c8c0d9853b0036013c391818d035a03c4091854b0a9a1b5407a85ae82471c8c55040f18d6e1fec3e687f114f21fe41f387ad0fe6279c51c872312762254418890112222514495816d144603c41ea846106ea182c1d188bf18862a842918569024615920b8c6d5126d042e12b826e81eb19cc62240c58cb23112027c01b018a013c391812f0daa2a842a5854d03d903160d6801b0e4604bc573404f80361c8c225818d035a24ec488804f0a6e13ec1dd84db11e231b435b87f907ce29cc32c81710e1e0c6c0e5404f835a006c391812f128a0634488893308ba1bf435b87f314720e5c196860d077a0ce418d804f05e20acc4b0880b06a21a5c347869f04961c3c08580c509b2104a027c93b0d6e1fcc51c88bf18861fc453c87f907ce1e14418889511962a2c14d818701ea07a411286310eae013c3f487a300420d5c1d186610b910ce645f8a3d0e4604bc4a2893311be0ce44658aa1149e0a84622854d10ae20aa19cc29b10bd0cb600d8723025e06b40c689110d6e1fe41f3893b0c1623c4539865916a62b9a189c89103ba21e2137c32b11b2103a109c00d001e1f1a078c933127624ac48088f112222aac1cf837507821574078418d8a8e063413741ed865a16ba0bdc4d102f505b60b68944831b11440c6821305be203433981ec86031964339807f001a002c007801705ff29cc3ff426f88a2151c0c682df101a19cc137801885df19cc19985ae84df151c0a8814d09c6084c045426d82c6162a131c2c106a5088636c87dc84172c7c0e5c44b09ba2ae423b41b38a6e2a82021c59f07e2010a062c0c500c506b659a801a831b151c3844171864a1534387412588ae06b2085c31b0e1e13444b040bb83e602ec4b5880e817707cc05d40a38a3a1bbc123834c80db06cc4dd406b826604d413c401b8a760634036801b1272252c4a6806b0c16028c35b87f314720e5c5cc894b127225044a688f512621adc3f989e70396241c3fc83e70a46042c48b8a4d140206ac06782a9062a0a4a085c94d12961adc3fc83e70a8a15244c48317148a05c433481250216203a0e5c4f112fd028e00d894d173201ac00d818d0a6a14e44c482430c16252c29985230e720c5c05186bd052e0d4c1a6816505e222c414e88ce81470c5c47a8941122e0e7c3fc87f107ce29e452680a3090501ae00d894d173201b430683bd003623144a6818d0a4624e44a0894b107622840e589310416117411088cf14b6061c14d80f500d61ae431686310c6621fc3f987f90fe2001451c83e714f216ac0b88263122e20bc0f4879e84c715142a4826c844324e44a0825105e2144435b82ff0fe61fe451c83e7072e0df424c8557084a10b45228171134e203a105c18d00da006c49c89411296241c27886b70fe628e41cb86d5128e082c467829b04c5082e35b87f907ce0944178851103e2135c089811b0e06082c110880e83e30bc41af41cb803601b4306894d031a252c29a85390e7211144c481f1118a24e40e58a5483e309143168ba90cd22b020e5c5350a72262418b825105e20a84114418d8a76006c4a6818d1731056e1ba815a831b006c4a6818d148a10d4137815910fe203c31d8194831b006c4a6806d05de241c4378503148a0bcc31e81f3039602ec18081f1101e063424682e085df139400d82ef119e2534036893912961adc13187f30536279c462860b12fe23d2131c93912961adc3f988cf04c623d430588c501ea061c3758a0885ff2504283886f0d6e1fcc3fc8a3907ce0e5c36a894702e21c0c0f981f105c10bbe178801b129a0bbc1378a4085df006c4a686d5128e0bc418a843906be08d4208811b0396203a0f8c4d5023607c4407426f886a056440781fb04ba08d4170814d02261c0c110426d8442262440781f90175099e12e82e0835f1a540d78654846308c416e412f8a0a19fc5ee86f30caa1fd409789fb0e85082632883090df505f60078c9e82d321fc18b835082b72b5c0598a850fe5006e29d801a824f0224042856c80372afc00d8168823b09641b9401b80da0f8c00d8ada8147033c0d581568037291c093815b0036182c369893f0d6e1fcc3fc87f114720f9c53c839702e22cbc05181251072042c08b868502320882051c0a30da6056c35b87f114f2006c3058127127e1fcc51c83970ff20f9c0b88b2f0ff61f3418986ff0cb2082408e8839086a) (ReplayFast.packedGroup 6 0x283a060c057014e03b41608af5066e283a036c0ed05822bd413f83470725015e01c84a7096612e425e80ed058201b41ca824d08ca06ac527805712260304487405780ae240c4a4892d03ee13c43a5405780ae23fc060c9a90d6d015e35b87f30ff2279c1f384610b9a015a045c1d5011501b606080b901220b0401f860b049a07941c9816b00d9030607682c115ea283c127833704f1024607682c10182058457a408b863e0bba036c2c1007e079c03182c1007e0934220846507b60dec01b403981da0b0401f81030516092405c815d069610e403681290072024401c843901da09240ae803f0582040c06185f9011606e400785a48123182c4c383dd080e079c031403981da092401f82c1020602e421c815d00da024401c412989260eac094443981da00fc16081030172182c160803f049a10f40f2839307be05ac1d48036869700fc1a5860b17950d2e01f82c101da09240ae806d153e0aec048834a80db063c036800c869700fc16080ed020602e401b836e8577154c07a85568123024400742af8822146a145c2c1018205845bc40ed8c1603b2121c7d308f1078e0c78253060e0aea076c0d506960b0401f80ed09120abc35f83a901a6078a076c34b058200fc05c80c101da10e456f828b07ba0ea412186be887300540f1428b95be0dec44d8063048e0a2a0dcc1b90482079221bc43707b50d2e07982c1007e093430583930516226c0c780d3006a0dec01f860b088210e41ed428b83ca0a2c1a5448f80fa01e412081e500de0d2a244c2c1007e2de41ef83dd02c2101c236c89b13e2018a21cc2c1007e09340f2824f037e034c0db86bf0752078e01a81b5831e06d40f1442f82fe16aa200c2b9178d022e2c885ed01150dce48383731271098e0ae826287d7046424441238c9a1a9207ac0f502450f8e0dd89e8844316443dc40f58a9a152c07a853b0b5e125c11043b98be2005a157c2af007e090a1d9c87118ee21b2124c2c11729079e124819903cd0e2e4ed83c6800b16dc0024345880a1be204cc59b0132003a177c15d16fd0b6638d8be081c7112c07142c786420ab41d342c38e3e274a128c8ef17f60684030838a8457256c429421380f201cc12f81ee8317062c006420d841a07fa0f7c48f05c5063601581078bde32e2058c0370072178204cc3b312b900a648388f5119e231445880291271022e2f083b90bb9012e2ef842b0bc100ae00c802b09423202015c01918fe1ad420080190e6600ac12882f1057209e418a82f112c20d3c0b2809880570c5400c8867005601f403c80b1055a041c516804b01bd00ae00c873317da00ac12b82ad065a28b414680710c0900ae399860901160b1c015417d802a2fea099c6370b2607ba096c13306a9041e39b8c81062a0ab42ba8353091a08ac431402f80120464025811700e5002603c807b00110066083802f0a8e1c6c0c680190d910286195870c805f02845748107100a041c050812d0a92151422882ad17da1cd409b8c0505de00bc09ac245063a04d2017c43902fa10bc01787eb187e0d1410942b19062217444a8762845f20a442a888d0ec504de1618a3a81430c540508257055a041c5fc848d08a2176c0bb81c5045608bc171880b0e6a0d4a06ec72b014704dc01140a1820e0ab451680dd062a0b64246825717f2114415884bf023a014c05083eb09c6136c08980a30a4210242088735049a18243554243848606dc0f2423184620b82158c2b1097e0f8c15884bf08d91226271873b09b911b62a285490912014c23643e38a8a152400683e2897f095c193864685bf142c28e8827033616fa0cac0d7152904d61a9834d026a059a083c7350d6a041c16f853b032a2afa25bc31517c90d9e39a8c3c832b1ad40838257062a039431d8195055a0a3c246873506ce274c4e88369038a181c03a80d3098111ce1f78aed09c10b7e07882df08e6125a252c04f00c50e163258384893f271440744998b8600142df449780a61afc12b8a58891f32840ff448d84ae0a32243c36d078512162fd822688e71534197870c844b13bc112887a88db095c598400987e20022223c59f02d90e6612b828f0c860a521b4c59f09ed068e1f781a302d90b1632485bf061a0da2113c59318b9041e2008226820b1b6461640b18e6e05340b282c509761b3c3048033020e041406986bf0196091418e839881170b0c04580b08803100429d844711c62e642a5854d01e21f72223cc4d0a96153407882ad0642218a078c32301e110be005800f085d03c638d80f08873002c007800d0ffd10be0068842881f12e42228b86880304b4113c22711c102d605a84f308c1089e36c82271291028e27f80a281b7004406d41af8d2606ba1f1c54915f104de09b8ab6861b17f41864305860a0f8a1fec25b0f910fee3968a750ec21e221fcc73113c62aec2b1408b8e72022a051c72b0145036e12d80da835f000c0d74229862e08a209bc6f1026d0f8e02e883e820305544b140ff81fe04021eac7390ef50bf632882fc8323165c0c843d1889620421e5c5a1103108263978208877f0a8457743bb84a6253a1d1c6fd15b50e5e38389948007087c00143938582121200dc63700350e363558421088d0066384870d05be19cc00c42c789760b1c36841a7832e23ba0a6c73709762fba045c24d03ca079c0b5886b034e0d5410e85828033)) (q (ReplayFast.packedGroup 6 0x34e04f8958813303540698098825f0d541a681470591026604c807281e703cc07a8033157d03ce01980a281db0cbc00540a39756028c4a240dd81da251c370892481b7153c4c640a38dc2248a019c645014600cc09788f90dca234a051c727062a028a064c57d060100ce15689d50e4e037437a86f30066144c2b14033846a2754303872700663014100860908ba0ab42f780db019200a409780dd156e2f3a06ec64f0d2e158c3c78354806704bc22e812d055a1c9c4e889d50c0e130411b803301e6037411f864f0d2e158c1aa40dd8e4e0ab421c89d5025e03741a783530ac61a5c4d1893d051500ce11b82ad08ba04bc4ea85ef0c121c9c01986f3086a08fc20483a7048a2c9a019c72713a22754303845d098219540b089d50d2e0ab422e86070c1200cc39381490fea0d5211fc45d025e1c9c37a86f3086a0cd43cb42378e4e27444ea860708ba130409785ef055a18243428ab7046e08fc333828a846f08e411b843901e60a4a11fc00b01aa0c7c1d3420193aa17bc3048727040203c41b88c4500b20b1c33880568413054c46c412d80c2017428d820881930efc127812d01921ba2097c9d50bde1c9c097802a82f328ac0bc89e5047d0296052807282f32644211899a81b304c421d82dd02f207fa01ac0d900690a2e44788df0dca247a11ac7270bf6192411a86cb06861bd2121c28b0de508d632485fb0e4e1aac36486f30dea15e41c1813d071a018c1e7821b115106060b289de826b01e409a41678bfa0e1202cc9e5086d00c601888b900b21b9445a405980b222ec18a829711660a74452825717f222dc01888b91232033c121403191660a74452829701ea313445a8257062a059c07a8c4d116a0c540c0803106be044c1658235117e03d436d88c48597195438188c30daa22fa018c0f5118a313445a82f700610aee35283490d41060607a88c5189a22d4018872f030108d611a80430595086638c8b59037e085e15d870a80b322cc14e82970e7222940b28439042e0864257850d04960d541a98003063e002c21f80590b1908664528165042e0c04461831100c2017428f80f504310c4618088c303b61b5c45c430188921d8210cc6d31189085e0b284390602114c005831f01aa0d3c1a98217043212e401980fd02722464188421982ca211c10c445382ca10fc2c585350a82200a180c16508720c04005843f0b1614d42a088b90dba2312224c3090f4910f637d833500b10c060b2831f0602144c32786f2887309144ff443788462a8215bc1650e5e0adc1838a0b06aa0c1412586550ec209ca157c1650972163a139c307161508ee37b82af0de9069e00a8597034d032613980c8813f034c04f823b00e504b618386550ca21a5c0968ab0886b1bcc5fa86f484ab16445b6425384a6095403940bd817a01ca1e4c3c91425108e2a08422857710b415d44298b2618dc5f842cf9346103416744238a86002a12fc25f00e5101e14e81371295007607480eb012a00720bec04b0bc2222c1db817c880b199c334800a87fb0ff417b88e511da2f5a1fec72b13c10f7e2f48bf313990f4e18f800a879b11542298072876b0aa451643ab864e1a021d4c55100150e4e283802a871f056421a807282cf034c147406b80d6059a1bdc457140d099e0fd826684db1ce413642b58b321014211837a840b0c6400540c180c6146c123820480eb116422b807380e601d203bc2b5178e226c060407580ee01d4005437b8c2617721adc3731461043608684e0869721fc18c8350868b06ec2f982fa867317bc5ec43378cde19b400543018e62158c1a742fb8b323242177c5990fbd0ba61528bf881630f8c05881bb083a1d640a88291076a1c42160c2c114350a2e2068822847f0ccc005423b89f216f2029c7f7047d003617b822a8017003c005800d0476014c3d0423b851608ea029c6bf00a60c542ad428b801e003400580f5110e1b9414542cf8c7e164c62d428b892e1e82124c4450c160f7a120c5ef180d022e258808a847f1afc007800d00a6002c1568a2d05261e84190823b8dbe2622115c72f171107de48384f1129907a612782fa8323093c15c8587141e070404b40b1883a0ed40dd85ed0b22012c1f183fd0162096411f819103d107d65aa86b683cf000c09e859f081a0d6c167806283cb010c24f41e381ea2cd448f41d9910a03d4450415d8382177a04bc853012e08aa064c0c902761bea094c5ef139503de0db861c81db1b6c36e891e81831bb40314091889211d44df8097002626b42148490804b0094492408b8e6a28ca03fc67b124624bc273890480db0ce4231405782a60aea01cc5911496107418f8758806f03b44518091007212cc0768037060e015c1e983cd00da08ec031406d860e0b040368a9d00fe0954174806f08060d12036c0b9060e01b2037c6af0d620daa036c1f503b227d202bc037060e024401c84b301da0b0401f8057048e0904031806d0172078c174806f049e0e3c0ea831f052501b618380ed058200fc54e8af500fe09540ae806f05d1015e01b83bf01220e4c0cc8063058200fc0f28037060e00e405c80f70602123c045806e806f0b0402b80a7006e09540608278806f182c1608057014e00fc036818f006e280a037c37b03ce003a01bc0ed0582015c0538af502ba0244236803f006e0dec094806f03cf0ea421b412981da) (ReplayFast.packedGroup 6 0x27c4a58b9b005612d420388b0813f165c2ca85910d5e1ab407a8019119e0a5c35a829d002e22c404f80a5051e0a4408880d1000a1712068c0f50032233c04b8297033607540eb806301fa0d041c14097804a231414d894a80330a5c07a80190776038c0ce8025118a252c14f809701a2037c458800304d610342de859101a5038e4fb827f0006126200cc29701ea038c4a580250c061b2c15e857b08d604a400c40e3827603d435a80e3032e067c0ce8063118a1044206829f012e22c403585bc81c704ec14b80e304ee1abc3bc849881c71ad400184990b22005c4fc85c481bf226c068c297154500162068005052e03d414e829b116223140688907070e21bc1c0846f08d2141c27d819b048e02fc0ef864d098a05dc1c682cd051e0d0407f40d186da13945b740af81ea309a04bc5e7002d024e08c8614811717cc00b406d862e08cc1f480e480d7165405c406180ea04f409c810d07e2029201dc6d911c900a60a58190804b009404584250dce0e3a013c74f012d00960738237004e233c15c8bed025200943d489b1149a06ac4dc858706220c7c06f8212804b009c46788c511ea02bc073823717da22c40948941049e24c415c80250802245c1cf803b078a0f0c218836d0e6a29841e680f302960c7c381866705a601ac030806308d60f942094025927223d448b890706e6009403687c2804f08dc45880af01ce09840138029120e245c47a893107fa25340b087b714f20cbc012402781e6109401388c511ea08dc458803b01ce245c04987af0482121c24240938f2a009c2c988c5046e22c414c82610c6e10a4242817f10960e041c489b304b223f41f94027918a08dc458829911ea00ec450883b1272061c019894d01261f5c3c3879503a6073c0138b17044618c431980d0812723d40738917118a02bc11b88b1006609044a6829904c200ec4988a350f5e1d6c1e283c306da024c316810f0a46318448585610db203ac07480e304b2029c06781f3050225ac62a834a821f041c47a80e7122e2b3c4a040938eb623d40738917015e0904049890b08f9024e47a88c5046e22c401d80e7122e02bc49889390f5e2c441cd87cd146a090414c88a11076112c1538941162e2c043e8810118aa176c4d884e50b3e17340a08093021d0a9e2cc86b304ae2c02120c395073e09044a0428383ca2c84437423781ce02bc1d48735122e23d4498803317da25341ad87b714f20ce4012c94100560092073c0e70e6a3012073c033168a039c5f6837281cf2d1405781f7129a241c46288f5116200ec1fb877101ce08dc46740e7855a0a6405980e7019e28b436c8258846f0ab45a280af03ee241c22f8bed0e6a2f843dd893905d626142174091893628fc04840af815e0a0c11b873318fe0bbc19680288507285c11bc907006625343998c7f11ea231425084bb122e22c411b8941005624942758283119e284415385fb05d624e41b9817f13dd0a0e019894d073e109a11bcc7f0976128439985ef025200a42c8853d02fa070414182370d65109e27582ad0532264c56982590f6e28b453c8ab4884b00cc4a643f38c4a18a421383f2881f0ca4193800a871f063440142bd857a2e6a134c2b9192901b651c89e700da16aa080c25706d2112c2ed8c55071e046c12f84e1107a002c080826887c3128424d818d0cf50f7e331862487a70f4c11884dd09c2109400543d38232263a199ca710319018612785d280a301843298050836f094c3594195832a06da198c709133e108a11ac23506620ccc00584230e3a26321b8c8ab016623e211ac23501e50b1e2fb8a4a826b17bc39a82ad026a0b1c1b88c45085a015a1e7c31509190f3648b89410b0e28a40d580cf16f903b633880ed0e190eae01f81b5088a12e420783e106b202e4166810287531cd45f143a7893625d21ccc14f073102464ba8090870b153c1d443798e72093422287b485ab10fc0a540db887e0b52029c0f101b6014a1a5c11b0149057e0af87390d22110c1a542d58e460b521a9c32104b605121a4c5490a8a002a19ac6e703250c0e12686a485a7226c19a82d285130db45d84193957e03d4051414b863a0f4a035c7350252093c030830304960a2458a819300d625640578096823f1c8c3358b52813b02740a58010813b02740a5811e868717b400b418185560602160c1650e720b02197c73507bd08062cc820086230a9c127828d137205443df4301895a26da177c5fb13690966019825885d30594155835285971c5c0bc428b85960a2a12cc8e315c203d451b41cb839616d20dbc3cd06de09640db853e828b09343918321149e0ba4536814512dd0ba619082a9069900e601c84ec859703d4574425989462ffa11bc0cb046d079607a81e4817703d405d409980ea02620fac4f103e9084e1298378832b09640ca4115822a084a164c66305dd0a065a680d484bf095c1d5425b849e0ba2128c95f017d032e2268250817f09640654073817e01ca084c10900e5045608a8072817302e4039411b823601ca128c44f00e5032e12d80728127024c03940138026032a08fc013023d0046008811e81bf004406f42458e4a180421b423f924624bc2928914846f09441ae8bfa846b1c74386870b0cfa108a0fbc1f71261080662c8c5500e505862788ad2822304440394149822e260c4d3414787de0a0206ac25d04bd)))) (q (q (ReplayFast.packedGroup 6 0x13421987790b220e1c1d88881075a0e542f5806d038e02ec450861702d62fec05e80cb08ee03340988bd5019e029205dc0bb095612cc44488690a522f7c14f87470d7502ee3e7844b0dba2212026c017075a0ebc2c8806d02ce0fd41d88881072a17ac0e3887d0176227432485bd06da0f2405f887105360344031821504361aac4b8872d114201344ce40d1876222041d7839500ba06840c5816b0c2e22844ce8af10a4614bc27281b3110902fe3248167033e065c18682c500c602f44b88885019a2284297899c81770ec4440859100da059c1d6839502fe021c04180bb10e2067c0cb8063017a033435d87f90fe21e1453c81c9090206ac06780be819b0a5c5e240bf875a16441108617066e228408486dd014a01d444240bb8b2201b40bf808701060a6c3a087f90f0a07240d586170125027e14d818707222924612406d802e01b404f889c80db01b44388107113202de14d804700d20124033804500ca2fa41178187009d02d6019889c815f17bc0418085029a0c04434887d016603ac3b889e718460634442406d80da04a444c406d808e0124032806700d2011400b80af00da2272057c0b1015e029c04180850d6e1fec51a80eb10d20c1c2d840b1852e0c1c13b40af815e1ef444e40af802e027e02380690092019c022806500db1b54158404d8a52222200bc04d113a005c0368129113216640418089015e027c45086b70ff21fc43d68a79180e0e541e28879049e0ec44408b3d110a1acc03a866302b902be44486b70ff61f3459b81270a46139427484f1110a21f42258159036d023644488a1166e049c29483e11101013e02786b880db01b40468c0d111902360468871009a227400b82fb0356025c36c887504ae1e143fc8599062a0d7c3a0889906660ab439a8a2d013704ac04e408d8136084400b82fb011a02bc3d988a0815f0134056409b8cc6013444e8599015e026c36c887505ea1272057c017009a227460380b706c2035436c88748137005c331804d113a166436c887505c202dc312870302260ad204bc187010e020c0e6406d8b32071c425806d035208741ef406d838e212c00b82270b76025a027c9d91849013600b872f0b32198c31c86230d420ffc2b1822a802f01b404d804f052e179c2cc81c7053e0a6c4348871060e0efc182824f04ee122c0df820f002e01342eb882c8137013c2f3809b00da0a7c14d886910e2093c0df889d11121adc3fd87cd166e049c29184e509d213c4442887d0566082a04dc89d013e024e36988a0809f013c036c5ef1131013e04380830d7a1fe43c287ad03a206ac2cc80830112198c2f88c490bc901362cc85e50cee0a4200bc5990bb207040e180b900160fb431140058dce2e645228803000a013c049801701aa01b404d80b1009a076a049c6e7173229140028703009f200c280811305ea099c40480ae809b0bcc05d40178b3e0fc40218b2103b5001605a89070dce04144018a451732004c4a5893103ee005c02680050d6e2dbc3f987f906da0dcc4f383e7077211840538257100601b404d82c9016220244a085210882013c32c84050b920c6408c802f02a60e5409280a4809f013c35286a10576167c19f811b05b901b61f480bf10fe018c036809315ba02ea002c005003604cc02180b1131203541f4831901c901363738a451732200c02f804c802f004c4a5883b10ca228431686370e0624e409085ad16de07d41bb820705da060c00b40b58dce200c5228b99089602d4381850702260bd405740b5816a167c2d0811b017e02c41e8886f10fe02ea05fc59f0b42046c357862107d221fc17040b5816a01b405f83e907de21fc049800a817f026c14140b581aa09741f882828163026c0f240778896056426d825307d201da057c4e107a60fc406a409f8e4a19d41984099852e1cd429e40978b320f7a01dc9db062500e63fc87ad1861009614d829d10da21a4126832105d10066127836f073a2fe200bc6b70fe6279c39f8b6f016a32d2002cbed0009004e09b8024800b02bc07a894b129a001427280130d761fcc4f38b99148a095c2c98133003626241948119005e045c29184cd099e08f41a48057120e245c51889eb133a0db4053839506d60292009c01701ea02bc009894c802f179c07a801701a20092009c0f503b613f439c824b0c9a1a8c35584210afe00ec0af81690015001600c8005027603d44678097052e027c009841d085606ec20e80b10bda052c01c811d02ae094464580ef076e06e404c4013813e0064002813b01be0a5c05f813f160a004c1cb8cc10295027e002813b01ea00644678097052e0f8c05f813f0026052c00c80f5119e025c1f180bf052e001409d813f0026037c069809e817f03d400c88cf012e0344002813b10de11bc0cd87790b89004e0668013059a02fc14740df889604fc03a40d381ea0064467809701a2001409d841f0ef20c0a068c603002d027e002807b062a2ae407a8019119e025c1f1813b09c60df4201841b00c6091c091400581ea00644678097052e001404f894b0ef20e4c2c8853d0d0e0b1a04fc00501ea0064467829d1162027c35686af0b2a165c16680a51232044447288270db2253204fc0f50032233c04b86b5068618dc16f8abe800b03d400c88cf012e027c24c819b10de06344a58343000a16f204fc0f50032233c04b82970b22) (q (ReplayFast.packedGroup 6 0x2a435e80010fe61fe43fd888114720f9c51a80eb01d2025400f4021802e21b40dd897d114605442f180268003098400c80170106019c0248085008a1af43f987f90ff628e41f38a3501d6007405387670ed609ec3bb877f02fe16ac0108001074206c42e64025804a222443480190106021402787f30ff21fec51c83e7146a1f3407580e90156007c4408bdf0a4a14a40ec401f80ca019c0238069008a012400b886d019e228c054826108f600b44fa876d0ede06ac3be878b0b9a00f40008357003e16aa027c0190d7500fe00c808301120dd41c586bc807722340f680a7148500ae4348019002e21b404180850076228c067877501d1009e00b886d0016052c4b44019803222240138871053a21a401f889d0e5e00ac026c06900ce019402480450112011c2918b59114214a429380391102221443e80d708a2311c2b78495094e08bc1ca8879151e0f0201fc029012500ae0428089005500e62918529180100a637e86d703b1009e01386fd03b20064444801710da0d4c12781450642086444e84e90051009e00b886d052e00640138039113a222404280890052139427484f1110a21f435b87fb0daa1f3444a856b0a4601da014c0190052222201cc24d077e0c1c3978a9906aa0c7c4cc40279142009c02040299682049a013c01710da00dc43c806900ce01940248045008e2834159822f004e21f200cc01910d20a7443880258e72005c4368059114202b439c824d009e0c1c0cc8b150ec2058c32a827280330a5c00c8871002e21b439c82c1004a0c5402088a08033005c4368195049e0064356804d007200a425c860b007e06d405c835d06c60f72014c01710da00a4446805503d10136233818f0195006600b886d032a093c00c8039009a00a44468055034e01ac0f44055802e21b42f6803b80761ada026c01710da182c00b83ab10d900e600b886d032a2204034806700ca0124022804703da08bc01484b9007e040c067801710da23ec1ca8248805321f443c80278d6e0dd401c40198186119c0cc8952802f005c4408027113200a4042808900322224294802b968215aa00cc027113200ac14f886902ca0a6c43882970e7200641788a62803301040144017804e2264015829f10d20a6c438804d052e00a437e8017038e0dbc00c865b02d621d40588104805700a40568027113227040158871060e020c0138899049e30940bf808504ee09f415280a7148621a2027c24f060e2a6a015c1c704c200ac3fc87fb0f0a1f341d9872f0052013c44486df10ea08944428527166d013e014886700831b7c43a402b804e30d2014c8a10052227438a8027113200ac14b804d05360a7c43888690f120c1c45686f4805700a444e88a10c8a21f40ec802b1112139c0138899010a022435e87fb0f9a159c2918b58805700a444e82cb114100a601388990d6e228401388990fe229e4014887100560a7c4348a4f0e46035c55080cf15022202015c02910e21fe43c288a1010e020c0e881ab049e0152014c7f90f0a22840138899010e020c14d86d903a221d40d5832b04ae0a5439182090141009e05a8735002e0214013887106ce21e40148c3106260db4602809110d221f401580b3110a2a940208c2280530194033804700d20114024802710e21ec436c874d10ea0ab45f68315091a08bc0d58096804f1cd4373806500ce011c03480450092005c05489d30c0e21e4013831506422284027888103ba00a41cf87a9035629e44dc8b3d019e2214241852305fd013e1d3802b0dae2212013c06500ce011c03480450092005c0548bed0e6a274c3038879049e0ae40e38587145206ac014825b074e009a014c88103ba0e7c53f87a8802f01b44388029008e01a40248067008a019400b82b1038e041c44c804f045e027c44e80b702de0692027c0290d621abc0278649113a1b642ed8874809f041c44c804f017e303a036c24f0051013e014804d11321cd4014804d11320a5c5f0404d8536093c4384029809a00a444c804f10e20a6c4e08c76809f023444e804d00522264036817f009e0a7c43483bf0a760adc05380c3110a222443e86b709ce2b2a046c047009201940338069008a01341178029113201b40bf801709ea0ac2014c017008e0124032806700d20114026822f00da05fc014804700d20124033804500ca0ac40468c24805317bc023804900ca019c0348045009a08bc036817f002e0ac4014808d811a1e02025c8850a4e2282014c297009a01b40bf81c7010e020c0e681ab005216742cd81a5042626e2014c297008e0124032806700d20114026822f00da05fc00b82b1038e020c04485e100960e5404c83c510f221442fa8869053200a443840998f56023651c82870169013605e8899006604a444e8871013202bc05e8899013201b40bf80bb009a033405d812910e200cc44e85e910f216440e38087010602140e481ab02fa28fc046849b09521f2c43e88690ee631ea066c033113a1e1c3e6808d147d02ee019889d0b22021c041808501121bf411a866b05b207644448b77052e13a40d580bb0ad902f605e806d017f05fc02740bd8bce01b42c8829705360a7c4388869033e065c0df82d1066e102c32585dd057616f413c83590171013600b804d0b22011c034804900ce011403282b1176a19ac36d88a081771e0c0e4404d802e01340798898809b) (ReplayFast.packedGroup 6 0xcc1a2893f04ae252403c83290012046401782dd022e3284291853902a60d2403a802d00c22454628870300c610342048025133a11f414b87c505262f9c1f381ab0c4619642e74025806601d4045839505ae049401283db014a03e4261404983f20c9c0f040338066096435a86e50dbe001c07a8012808f112c207847307de140c43784e310fe07cc01e82e10d5e06b2019c2570066011c22580f316c208040254047820e095c09b80f30e6a0122019c18d000e00cc36b804c8047096447040138026252a000c0010c21001e02d831500b2248c023805b000e04b439782f70476008c115878f0286036202dcbcf124a223c0f140298e3200a402a404780b2011a02ac719061500863918020809f0c1c11540478c8a248a003c047000e013c344868b0e72193c32a85630a2a058c1a8858b007b08e400bc155085a002a003c04f002e248402f88c9000e23ac1bc88b90536111439c803d0df60abc17288ab0c8a23e44de8ac6807b1394287876111f20c24125805f1192005c4908745030222aa003c05f1192005c490806512360154491803d00b622e40c380670a1e001c47c406780be2324032891b00b622e40c3801700aa248c01e89210e72105c37d405b80ca0154491803d1236019c48e801712421ce4023865900be232402d86fb05ca01a416088ab15ae1fcc3fc8a3d07ce099453980a706e2023c484405b80be232400b892109ca143c02d88f902b622aa034c05512461ce40bc8315179e249201ec73900be232400b892105360a7445c88ab0582059402d814b087a00f2033c0470cc619ac06e403d8e722d5c01e406580aa0fe44914047808e013e02a8922808f011c1fc891a808f011c032873900d2013c03385770d320d42027c0690e72011c00b892100be232402786fb0c5a19540b1834f06a20a5c12684c9117101a639c80171242017c46482e50ac6110c32786a7049a324c45c40658e7201942b185130886193c2c583470d4d019639c806500ce195434c878c80cf110c39c83d5007a1a7c0f540658e72013c37d826d0ca9016e398850f0a2a1d8428983090181011e02d8065008e0b54560863901b90196023831b064a0c8c21188d700160194392843f01b61aa402781af0b01019636c8922808f011c116843f0d3e1a6400583d5063228944914047845a01942118315008d019619e833b067e16342c580c900b7016c491405f80aa0fec4914007800e1ae202dc3151449016637380a30dce183c0f1880280ab1b9c5d582451005014e10b8aa0809f0bf43b04049855a0c54024828f051a0bd404e811704be0712026c04d071e01344a6810701e60e8c3fe804b84ae0404004844b06d20e4c437840518aa1c0c0f9804a809b0b0c3038cb9046a013448a80f5047e17bc49f82d7018a2d92026c71b009a19c4339838502e1013638d8ae48097189c08d83ef04be002a023cbd7179e2392022c29b00b5005e00b81e30096232409b88b9009a22ac14c8bed1236061c0198923002e1c6c1c887d9140a26cc12c8047023e0112026cbed12361b3c4758017010223e41ba8235006601fc09b88b9009623240c389ee809700cc49180170e3608d45f6891b02522474134860711d6012c4558081057e23e403f89090c320cd42918a7c8097005c1348235026e038409a80170e36014a024c2ad145a0c5404d835e802f1ad400b8802808f096406380ed0e110116195870b085a03c408581530731010603780d4807f04ec1878278807b158c585403b8caa1bec28c824b025d00de2d08628801300ec01b844b00120fc42cf8c5110de07cc590821f0f2100ee01b8015023201e412b832903dd00e60f98284806f046401b82f901aa0ca46504037806e0354225815502a605ec0168c50806f112c06a807b07d605540bd8c5107ea017c08c82e3022a05cc288844b023227ec23b815302aa00dc1388292806f112c08c89fb08e211dc0a98155098e03ec149402d82320b7465083e9022e0184031402b80ea046c27040298a2e14642b18bfc800300043ab4027880a1f7a012c60b07ad0086550801f93ca0e1200ec6390e5e1bd401982f711c214ec37280168033182c4b3401780662482000c01710da000409b8898800301a4033806500920114023800104ae21d436c889d0032222413a86e305610066000825710ea006435e86d90041000600c86bd003e228400e888900020c5402040018ff628d4056800110e2006400b886d01060214160886901d602cc322887c803f0074444801710da1c9407b842301422d6400f401d80321aec00e8021913a1fec3e6808501121cbc0108869009a15aa010c7cd146a000443880190106021404480eb0ad602cc291887d16b209bc025401d802e21b4154800110e200640418085003a21a456b87fb0db228d443a84b701d1007600c8085011200a435d88a10ff61f342b58127007213c443e4001802e21b4034806700ca012402280470546093c000803710f20074117803f10fa329c1598307003f21d436c889c803b020c00b886d0546000401b8879009e1fe43d68089078e0db41278a0d05ce0a2a000c01710da0064041808510d200ec43482610032020c0328085008a000443c802b007e11ec35e87fb146a03ac074801d012a1da4016400190d2093c00b886d05460064041806900ce01940248085008a011c1de80250042))) (q (q (ReplayFast.packedGroup 5 0x6e265845a800f142c00340178a12001a00ac79b0001003e1908052801704f406c4009863a1d22002c03100662302001c033128500060c98001100619940008c451005000607a8ae10002000c06a811b03f61684002862b028e1c4a002c0f515c2000408c8404800703d457080010232044c1f884570006136c202859f04061292001c0f515c2000408984d10e06010a000c0f515c2095c00280f500020054369845707e213841bd85230b3e2b8417182dd03f2079c001834906d6188c48b83950cb2198c5b28940800b03d400080150da6004c22b83f109c213941bd859f15c200f40aa862b0f3a07e4483800f05122dba000c0f515c20354005800905ba0b8413381f300ea0f4c00b80050001005e03a815502a2138c0c480a4801303d4002800b01ea2b8443f83e9134e0022005c0f515c2035400583ef0c36187c30982e315b20812005c0f515c2002c27184df00ea07ec01b800304cd002e07a8ae101aa002c216814900ea00ac27281db10de00f417181f90692015c052802f000b1b4c002400b83e632841708239043e18a4356801709c5000607a8ae1002a035400083cb02360022000cae1027a04c411882670002002a00ac0f515c2167c1f8801b002a002200dc1130232009a004c0f515c2002401280390035009603a847309c2103c1f483f101aa039200dc90501ea2b8400d80250002103a012c03301ea2b8406a894912c20b7446682e507b20b34457401b81ea2b842cf83f106f601140a9840f0036003a004c0f515c200b401c8025001100e643780470a0600e2012c4e50081002603a80f515c2009407a8ae104ae002200dc1f904661044142400981ea2b84022840f06f6002417181f906910026019802d00ea245407a8ae1129202942cf83f106f6148c022840f05ba25840f3801b06d61d6c1ca87fb00122672022c0f50001010607a802f806624144a480a708c2279c3f98ae113d607c4004c033129223343a08009006100b603a80f515c213841f483f101aa21fc1e9402581aa029200dc0750a46133c23e8395024a010405240018066200c03a8ae1129a2a244a4883700fa1054333801b07de0094239802d126e138c48a84e51186148c29a892f0d6e1fcc3f887fb1472279c53c87cd08fe1594067802f02da06f43ce81210c5a24142d6873d03960614000402f80662524357859f014a029c2308045120a01cc466402d929a2a24004c80315c20024202804900160fbc4d38075005a00bc29a84e2805f00cc570880300121014024800b07de269c01289151292249c35b87f114f211fc06783b515c100b608984470235009603a8349144e068c2cf811a8013) (ReplayFast.packedGroup 4 0x24002832100aa2d8c00b8563081a014400d8996801b000c00f800b000a001a005c72f001210645ee82cf0ac5001636e801480071cbc00480030026007c006800f05ee0c543cd8257006e1ca4003880b000a050c1a8824b03fe05d44d78011001618bc31686bd0fe628e400c86dd119d006636e8939162e231200ac6e1128d0036006800f8026007c007800680271cbc009801505ee0c543cd8257006e00ac155807110160a540a1835102e6083200ac28b00272cd4003800d001f1b7401640038e5e007400180270026007c5ac800f0dc6053c00a80228013002413a80390515002600c800700720a2c126872f003a19140278b350012241c4678931080a139c18f82630061006601c80210515002613a86390072093439786a700321d5438088730d5e16841158009061207f201cc2a905ee0c5454c4027803a009a016c6e511c900863978639004100ae17b802c800f1cbc01586510caa001c5544037862a2542002c37f000900d63c48a75000d00ce2f3859104860952018c745116100be165894680431b7401540178e461abc2ca85970042003c4f281c5006a0a52003c007002d00b618a82db079e08a41a681750419005e00b806280571bd437980170ac5009e36d8002803f1c5400f8b588017017400540258996146a008c4cb0021)) (q (ReplayFast.packedGroup 1 0xc12782a1000a1cbc01a8365074a00fc2088024800b0c1c3978a83178e00ea001c0030016001c004802900090026001800d0e5e1924019800b000e) (ReplayFast.packedGroup 0 0x2000c13a80070dba000c370802e8007))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1054 u69 69),(R u70 Z1938 70),Z2687⟩,⟨⟨Z315,Z3995,Z315,Z315⟩,(R u91 Z1349 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2850⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,Z1517,Z2359,Z3245⟩,⟨Z849,Z1727,Z2477,Z3509⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3918,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u71 Z1994 71),Z2745⟩,⟨⟨(R u65 Z411 65),Z4013,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 (R u91 Z1402 91) 96),Z2255,(R u120 Z2906 120)⟩,⟨⟨Z633,Z4137,Z633,Z633⟩,(R u96 (R u91 Z1567 91) 96),Z2381,(R u120 Z3298 120)⟩,⟨Z892,Z1760,(R u121 Z2532 121),Z3637⟩⟩,⟨⟨⟨Z189,Z3942,Z189,Z189⟩,(R u96 Z1194 96),(R u120 Z2049 120),Z2785⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u96 Z1418 96),Z2271,Z3095⟩,⟨⟨(R u7 Z704 7),Z4157,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1623 96),Z2416,Z3320⟩,⟨(R u91 Z939 91),(R (R Z1820 u44 44) u52 52),(R Z2591 u122 122),Z3716⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3974,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,(R Z1479 u125 125),(R Z2327 u125 125),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u96 Z777 96),(R u65 Z1679 65),Z2444,Z3382⟩,⟨Z1000,Z1851,(R Z2644 u123 123),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),(R u70 Z1946 70),(R u120 Z2691 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3999,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1360 91),Z2203,(R u120 Z2888 120)⟩,⟨⟨Z607,Z4123,Z607,Z607⟩,(R u96 Z1522 96),Z2363,(R (R Z3258 u123 123) u125 125)⟩,⟨Z863,Z1736,Z2484,Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3925,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z424,Z4020,Z424,Z424⟩,(R u96 (R u91 Z1406 91) 96),Z2259,(R u120 Z2910 120)⟩,⟨⟨(R u6 Z653 6),Z4141,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1572 91),Z2388,Z3302⟩,⟨Z897,Z1773,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3952,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u120 Z1202 120),(R u121 Z2093 121),(R u120 Z2790 120)⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,Z1428,Z2275,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4165,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1628 96),Z2421,Z3335⟩,⟨Z972,Z1826,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3979,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1295 u58 58),Z2154,(R u120 Z2836 120)⟩,⟨⟨(R Z552 u44 44),Z4103,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1499,Z2332,(R u61 Z3166 61)⟩,⟨(R (R Z814 u25 25) u49 49),(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64),Z3413⟩,⟨(R Z1028 u5 5),Z1886,Z2675,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R u70 Z1951 70),Z2727⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u91 Z1372 91) u123 123),(R Z2220 u123 123),(R u120 Z2895 120)⟩,⟨⟨Z613,Z4127,Z613,Z613⟩,Z1532,Z2368,(R (R Z3263 u123 123) u125 125)⟩,⟨Z875,Z1744,(R u121 Z2516 121),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),Z2011,Z2770⟩,⟨⟨Z433,Z4031,Z433,Z433⟩,(R u91 Z1410 91),Z2263,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1578 91),Z2401,(R u96 Z3306 96)⟩,⟨(R Z919 u27 27),Z1780,Z2568,Z3660⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3962,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1249 121),(R u121 Z2102 121),(R u120 Z2794 120)⟩,⟨⟨(R Z500 u27 27),Z4078,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1462,Z2306,(R Z3104 u122 122)⟩,⟨(R u71 Z729 71),(R u96 Z1637 96),Z2427,Z3351⟩,⟨(R Z976 u52 52),Z1837,Z2621,Z3775⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1307,(R Z2164 u122 122),(R u120 Z2840 120)⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,(R u96 Z1508 96),Z2341,Z3204⟩,⟨(R u65 Z828 65),Z1701,Z2464,Z3433⟩,⟨Z1037,Z1895,(R u120 Z2679 120),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u70 Z1099 70),(R u7 Z1978 7),Z2733⟩,⟨⟨(R u65 Z399 65),Z4009,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1389,Z2251,(R u120 Z2901 120)⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,(R u96 Z1563 96),Z2374,(R u96 Z3294 96)⟩,⟨Z882,Z1749,(R u121 Z2525 121),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R u120 Z2040 120),(R u120 Z2781 120)⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,(R u96 Z1414 96),Z2267,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1617 96),Z2412,(R u120 (R u96 Z3310 96) 120)⟩,⟨Z931,Z1795,Z2583,Z3708⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3967,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 (R u91 Z1257 91) 121),(R u121 Z2109 121),Z2806⟩,⟨⟨(R u91 Z512 91),Z4082,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1471,Z2317,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z746,(R u65 Z1670 65),Z2434,Z3375⟩,⟨Z981,Z1847,Z2627,Z3783⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3991,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1318 u122 122),(R Z2169 u122 122),Z2845⟩,⟨⟨Z568,Z4114,Z568,Z568⟩,Z1512,Z2348,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z835 65),Z1715,Z2472,Z3471⟩,⟨Z1045,(R u6 Z1923 6),Z2683,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1055 u69 69),(R u70 Z1940 70),Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3996,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1350 91),(R (R Z2195 u44 44) u59 59),Z2858⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,(R u96 Z1518 96),Z2360,Z3246⟩,⟨Z854,Z1730,Z2479,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3920,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z412 65),Z4014,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1403 91),Z2256,(R u120 Z2907 120)⟩,⟨⟨(R u6 Z644 6),Z4138,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1569 96),Z2382,(R u120 (R u96 Z3299 96) 120)⟩,⟨Z894,Z1763,Z2537,Z3641⟩⟩,⟨⟨⟨Z190,Z3944,Z190,Z190⟩,(R u120 Z1196 120),(R u120 Z2051 120),Z2786⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,(R u96 Z1419 96),Z2272,Z3096⟩,⟨⟨(R u71 Z714 71),Z4159,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1624 96),Z2418,Z3321⟩,⟨(R u91 Z942 91),(R (R Z1823 u44 44) u52 52),(R Z2592 u122 122),Z3718⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3976,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1291 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,(R Z1480 u125 125),(R Z2328 u125 125),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u96 Z781 96),(R u65 Z1681 65),Z2450,Z3384⟩,⟨Z1001,Z1880,(R Z2645 u123 123),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),(R u70 Z1947 70),(R u120 Z2692 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4000,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1365 91),Z2214,(R u120 Z2889 120)⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,(R u96 Z1523 96),Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨Z866,Z1741,Z2485,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z425,Z4023,Z425,Z425⟩,(R u96 (R u91 Z1407 91) 96),Z2260,(R u120 Z2911 120)⟩,⟨⟨(R u70 Z661 70),Z4142,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1573 91),Z2390,(R u96 Z3303 96)⟩,⟨Z898,Z1774,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3956,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u120 (R u96 Z1204 96) 120),(R u121 Z2096 121),(R u120 Z2791 120)⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,Z1456,Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4166,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1634 96),Z2422,Z3337⟩,⟨(R Z973 u52 52),Z1828,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3760⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1300,Z2156,(R u120 Z2837 120)⟩,⟨⟨(R Z553 u44 44),Z4104,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1500,Z2335,(R u61 Z3167 61)⟩,⟨(R u65 Z821 65),Z1687,(R (R Z2460 u44 44) u64 64),Z3417⟩,⟨Z1032,Z1889,Z2676,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1952,Z2729⟩,⟨⟨Z368,Z4004,Z368,Z368⟩,(R (R u91 Z1373 91) u123 123),(R Z2221 u123 123),(R u120 Z2896 120)⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,Z1534,Z2369,Z3291⟩,⟨Z876,Z1745,(R u121 Z2519 121),Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),Z2016,Z2771⟩,⟨⟨Z437,Z4032,Z437,Z437⟩,(R u91 Z1411 91),Z2264,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4148,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1579 91),Z2409,(R u120 Z3307 120)⟩,⟨Z925,Z1784,Z2570,Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3964,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1251 121),(R u121 Z2104 121),Z2796⟩,⟨⟨(R u91 Z503 91),Z4079,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1465,Z2307,(R u61 (R u57 Z3106 57) 61)⟩,⟨(R u71 Z730 71),(R u96 Z1638 96),Z2430,Z3353⟩,⟨(R Z977 u52 52),Z1839,Z2623,Z3776⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1312,(R Z2166 u122 122),(R u120 Z2841 120)⟩,⟨⟨Z560,Z4111,Z560,Z560⟩,(R u96 Z1509 96),Z2342,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1705,Z2467,Z3434⟩,⟨Z1039,(R Z1900 u69 69),(R u120 Z2680 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u65 Z403 65),Z4010,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1390,Z2252,(R u120 Z2902 120)⟩,⟨⟨Z625,Z4133,Z625,Z625⟩,(R u96 Z1564 96),Z2377,(R u120 Z3295 120)⟩,⟨Z884,Z1751,(R u121 Z2528 121),Z3613⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,Z1158,Z2042,(R u120 Z2782 120)⟩,⟨⟨Z451,Z4040,Z451,Z451⟩,Z1415,Z2268,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1618 96),Z2413,Z3317⟩,⟨(R u91 Z933 91),Z1798,Z2586,Z3712⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3968,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 (R u91 Z1258 91) 121),Z2112,Z2817⟩,⟨⟨(R u91 Z516 91),Z4083,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1476 u125 125),(R Z2323 u125 125),(R u61 (R u57 Z3116 57) 61)⟩,⟨(R Z760 u32 32),(R u65 Z1673 65),Z2435,Z3376⟩,⟨Z984,Z1848,Z2632,Z3784⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3992,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1319 u122 122),Z2170,Z2846⟩,⟨⟨Z569,Z4115,Z569,Z569⟩,Z1513,Z2356,(R Z3210 u122 122)⟩,⟨(R u65 Z837 65),Z1720,Z2473,Z3486⟩,⟨Z1048,(R u6 Z1924 6),(R u120 Z2684 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),(R u70 Z1941 70),Z2689⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1351 91),Z2198,(R u120 Z2886 120)⟩,⟨⟨Z578,Z4121,Z578,Z578⟩,(R u96 Z1519 96),Z2361,Z3247⟩,⟨Z858,Z1731,Z2482,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z417,Z4015,Z417,Z417⟩,(R u91 Z1404 91),Z2257,(R u120 Z2908 120)⟩,⟨⟨(R u6 Z650 6),Z4139,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1570 96),Z2383,(R u96 Z3300 96)⟩,⟨Z895,Z1768,Z2541,Z3645⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3946,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u120 (R u96 Z1198 96) 120),(R u120 Z2054 120),Z2787⟩,⟨⟨Z466,Z4047,Z466,Z466⟩,(R u96 Z1420 96),Z2273,Z3097⟩,⟨⟨(R u71 Z717 71),Z4160,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1626 96),Z2419,Z3331⟩,⟨Z947,(R (R Z1824 u44 44) u52 52),(R Z2593 u122 122),Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3977,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R Z550 u44 44),Z4089,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1481,Z2329,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u96 Z784 96),(R u65 Z1682 65),(R (R Z2456 u44 44) u64 64),Z3385⟩,⟨Z1002,Z1881,(R Z2646 u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R u70 Z1949 70),Z2697⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4001,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u91 Z1370 91) u123 123),(R Z2217 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z610,Z4125,Z610,Z610⟩,Z1525,Z2366,(R (R Z3260 u123 123) u125 125)⟩,⟨Z872,Z1742,Z2486,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2753⟩,⟨⟨Z428,Z4026,Z428,Z428⟩,(R u96 (R u91 Z1408 91) 96),Z2261,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z664 70),Z4144,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1575,Z2392,(R u120 Z3304 120)⟩,⟨Z902,Z1775,(R (R Z2566 u49 49) u58 58),Z3656⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3958,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u120 (R u96 Z1207 96) 120),(R u121 Z2098 121),(R u120 Z2792 120)⟩,⟨⟨Z473,Z4061,Z473,Z473⟩,Z1457,Z2303,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4167,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1635 96),Z2424,Z3339⟩,⟨(R Z974 u52 52),Z1833,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1301,Z2158,(R u120 Z2838 120)⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,(R Z1502 u32 32),Z2339,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z824 65),Z1693,(R (R Z2461 u44 44) u64 64),Z3424⟩,⟨Z1034,Z1890,Z2677,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1958,Z2730⟩,⟨⟨(R u1 Z370 1),Z4005,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u91 Z1374 91) u123 123),(R Z2222 u123 123),(R u120 Z2897 120)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R u96 (R u91 Z1561 91) 96),Z2371,(R u120 Z3292 120)⟩,⟨Z878,Z1746,(R u121 Z2522 121),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3934,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),(R Z2034 u56 56),(R Z2777 u56 56)⟩,⟨⟨Z440,Z4034,Z440,Z440⟩,(R u96 Z1412 96),Z2265,Z3052⟩,⟨⟨(R u70 Z673 70),Z4150,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1615 96),Z2410,(R u120 (R u96 Z3308 96) 120)⟩,⟨(R u91 Z926 91),Z1786,Z2573,Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3965,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1252 121),(R u121 Z2106 121),Z2797⟩,⟨⟨(R u91 Z506 91),Z4080,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1466,Z2311,(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u71 Z732 71),(R u96 Z1639 96),Z2432,Z3372⟩,⟨Z978,Z1842,Z2624,Z3780⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3987,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1316,(R Z2167 u122 122),Z2843⟩,⟨⟨Z563,Z4112,Z563,Z563⟩,(R u96 Z1510 96),Z2345,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z832 65),Z1707,Z2468,Z3437⟩,⟨Z1041,(R Z1901 u69 69),Z2681,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3912,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u71 Z1991 71),Z2739⟩,⟨⟨(R u65 Z405 65),Z4011,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1391,Z2253,(R u120 Z2903 120)⟩,⟨⟨(R Z627 u69 69),Z4134,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 (R u91 Z1565 91) 96),Z2379,Z3296⟩,⟨Z886,Z1752,(R u121 Z2529 121),Z3620⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,Z1163,(R u120 Z2043 120),(R u120 Z2783 120)⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,Z1416,Z2269,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z679 70),Z4155,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1621 96),Z2414,Z3318⟩,⟨(R u91 Z935 91),Z1799,(R Z2588 u122 122),Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3969,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1260 121),Z2117,Z2823⟩,⟨⟨(R u91 Z519 91),Z4084,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1477 u125 125),(R Z2325 u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u96 Z771 96),(R u65 Z1675 65),Z2437,Z3378⟩,⟨Z998,Z1849,(R Z2641 u123 123),Z3786⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3993,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1320 u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2847⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,Z1514,Z2357,Z3211⟩,⟨Z840,Z1721,Z2474,Z3489⟩,⟨(R Z1051 u69 69),(R u6 Z1925 6),(R u120 Z2685 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R u120 Z2690 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3998,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1353 91),Z2201,(R u120 Z2887 120)⟩,⟨⟨Z579,Z4122,Z579,Z579⟩,(R u96 Z1520 96),Z2362,Z3257⟩,⟨Z860,Z1733,Z2483,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z421,Z4016,Z421,Z421⟩,(R u91 Z1405 91),Z2258,(R u120 Z2909 120)⟩,⟨⟨(R u6 Z651 6),Z4140,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1571 91),Z2385,(R u120 Z3301 120)⟩,⟨Z896,Z1769,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3647⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3948,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1200 96),Z2059,Z2788⟩,⟨⟨Z468,Z4049,Z468,Z468⟩,Z1421,Z2274,Z3098⟩,⟨⟨(R u71 Z720 71),Z4161,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1627 96),Z2420,Z3333⟩,⟨Z951,(R (R Z1825 u44 44) u52 52),Z2594,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3978,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u25 25) u58 58),Z2152,(R u120 Z2835 120)⟩,⟨⟨(R Z551 u44 44),Z4102,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1488,Z2330,Z3158⟩,⟨Z787,(R u65 Z1684 65),(R Z2457 u44 44),Z3412⟩,⟨Z1003,Z1884,(R u120 Z2674 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u70 Z1950 70),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4002,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u91 Z1371 91) u123 123),(R Z2219 u123 123),(R u120 Z2892 120)⟩,⟨⟨Z612,Z4126,Z612,Z612⟩,Z1526,Z2367,(R Z3261 u125 125)⟩,⟨Z873,Z1743,Z2487,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),Z2005,Z2758⟩,⟨⟨Z431,Z4030,Z431,Z431⟩,(R u91 Z1409 91),Z2262,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z667 70),Z4145,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1576,Z2394,(R u120 (R u96 Z3305 96) 120)⟩,⟨Z905,Z1778,(R (R Z2567 u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3960,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 (R u91 Z1246 91) 121),(R u121 Z2100 121),(R u120 Z2793 120)⟩,⟨⟨Z474,Z4062,Z474,Z474⟩,Z1460,Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u71 Z727 71),(R u96 Z1636 96),Z2425,Z3341⟩,⟨(R Z975 u52 52),Z1836,(R (R Z2620 u49 49) u59 59),Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1306,Z2161,(R u120 Z2839 120)⟩,⟨⟨Z555,Z4107,Z555,Z555⟩,(R Z1505 u32 32),Z2340,Z3198⟩,⟨(R u65 Z826 65),Z1696,Z2462,Z3427⟩,⟨Z1035,Z1892,(R u120 Z2678 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u7 Z1965 7),Z2732⟩,⟨⟨(R u65 Z396 65),Z4006,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,Z2250,(R u120 Z2898 120)⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,(R u96 Z1562 96),Z2372,Z3293⟩,⟨Z880,Z1748,(R u121 Z2523 121),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z2038,(R u120 Z2780 120)⟩,⟨⟨Z446,Z4038,Z446,Z446⟩,(R u96 Z1413 96),Z2266,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4151,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1616 96),Z2411,(R u96 Z3309 96)⟩,⟨(R u91 Z929 91),Z1794,Z2579,Z3707⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3966,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2107 121),Z2804⟩,⟨⟨(R u91 Z510 91),Z4081,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1468,Z2315,(R u61 (R u57 Z3111 57) 61)⟩,⟨Z739,(R u1 Z1644 1),Z2433,Z3373⟩,⟨Z980,Z1846,Z2626,Z3782⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3988,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1317 u122 122),(R Z2168 u122 122),Z2844⟩,⟨⟨Z566,Z4113,Z566,Z566⟩,(R u96 Z1511 96),Z2346,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z834 65),Z1710,Z2470,Z3439⟩,⟨Z1043,(R u6 Z1920 6),Z2682,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3916,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u65 Z409 65),Z4012,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1395,Z2254,(R u120 Z2904 120)⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 (R u91 Z1566 91) 96),Z2380,(R u96 Z3297 96)⟩,⟨Z889,Z1754,(R u121 Z2531 121),Z3635⟩⟩,⟨⟨⟨Z187,Z3940,Z187,Z187⟩,(R (R Z1187 u32 32) u56 56),(R u120 Z2045 120),Z2784⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,Z1417,Z2270,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4156,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1622 96),Z2415,Z3319⟩,⟨Z937,Z1803,(R Z2589 u122 122),Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3970,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1261 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2824⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u96 Z775 96),(R u65 Z1676 65),Z2439,Z3380⟩,⟨Z999,Z1850,(R Z2642 u123 123),Z3789⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3994,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1321 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2849⟩,⟨⟨Z575,Z4117,Z575,Z575⟩,Z1516,Z2358,(R (R Z3236 u59 59) u64 64)⟩,⟨Z845,Z1722,Z2476,Z3498⟩,⟨(R Z1053 u69 69),(R u70 Z1935 70),(R u120 Z2686 120),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
