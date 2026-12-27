import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2454031 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 105565330604086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 1585318752055590944)) (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 136354743648356) (lf 7315234853) (lf 7315234853)) (lf 963883583311200390) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 1089608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 14966972615) (lf 16040943791)) (node (node (lf 14966579355) (lf 12886089792) (lf 14966579355) (lf 14966579355)) (lf 12685107371) (lf 12765570287955625000986) (lf 3293443))) (node (node (node (lf 73733) (lf 3211583) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (lf 11806208975238779568160) (lf 13134568226422340206660)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 102814874558611) (lf 16912523388) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 6107586627) (lf 1941713)) (node (node (lf 864779649611399312) (lf 16644186232) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738221977629) (lf 8389369947) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 14227767368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 13208364209916567371846)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605737) (lf 7315529805) (lf 68726792429613)) (node (node (lf 6241394717) (lf 12886007872) (lf 6241394717) (lf 6241394717)) (lf 66524816023593) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 128653061865496) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 139103053717661) (lf 3522847))) (node (node (node (lf 918828892453732484) (lf 3424599) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878448541828) (lf 66527500754985)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 1482899) (lf 1695823) (lf 139104127590605)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 5839069209) (lf 17114833145)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 140202699612375) (lf 3424553)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 119858981978166) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 6778806307)) (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 5436416071) (lf 61030211084331)) (node (node (lf 828750302635278472) (lf 14362386518) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396149973103861798) (lf 5436465229) (lf 17114718415)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 122610379350219) (lf 3482023))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 138550948364346) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575613) (lf 13134568226422339960868)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 120407194820755) (lf 1187847) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 6241820755) (lf 1071986469257216176)) (node (node (lf 2886000675) (lf 17046839422) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 68725718605853) (lf 3326223))) (node (node (node (lf 237585) (lf 3342667) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 15435874376) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 13208364209366475784230)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 100344827939109294114947140) (lf 15906726117)) (node (node (lf 10805813403) (lf 14228185172) (lf 10805813403) (lf 10805813403)) (lf 94300641436780481642561560) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 6376087639) (lf 3391779))) (node (node (node (lf 253959) (lf 3440987) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 57731139051561)) (node (node (lf 118209782145171) (lf 10200743941) (lf 118209782145171) (lf 118209782145171)) (lf 1532067) (lf 6375989323) (lf 69826438324327)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 8120868937) (lf 2089153)) (node (node (lf 6641602578041397330052) (lf 105565196386356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 140202699579599) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 136351656640566) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751548590) (lf 7181459523)) (node (node (lf 1187977) (lf 3228009) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 138554169589866) (lf 15906349229) (lf 15906349229)) (lf 7047094345) (lf 61030076801099)) (node (node (lf 50029859676187) (lf 15301910628) (lf 50029859676187) (lf 50029859676187)) (lf 1396149973036613654) (lf 114912791199888) (lf 140203773485263)) (node (node (lf 2214830105) (lf 14630920282) (lf 2214830105) (lf 2214830105)) (lf 35738222026805) (lf 999920078253801626) (lf 3293449))) (node (node (node (lf 73735) (lf 3522881) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 117660629778496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 129757943210180)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (lf 12819226795) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 981871590655615122) (lf 11275395112) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 6241820693) (lf 206716307046456)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 68725718556749) (lf 3277077))) (node (node (node (lf 630813) (lf 3178833) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 17046683720) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 127558852591782)) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 15906480331) (lf 139104127639781)) (node (node (lf 10805813397) (lf 14630838362) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 14430027926) (lf 210015244501054)) (node (node (lf 88255274378863047984037892) (lf 11274879016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 8523604055) (lf 3227941))) (node (node (node (lf 9961593105864873607174) (lf 3408225) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 136904835916005)) (node (node (lf 7896026205551422750854) (lf 12080685108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538930286629) (lf 7449862223) (lf 69826438324271)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 598041) (lf 2040001)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 1144036915530023070) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 12482838586) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 59930430972003)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 10404224882845128286226) (lf 15704563818) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 5704933395) (lf 1958125)) (node (node (lf 88521357631641) (lf 15436226662) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 122060489179290) (lf 3260685))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 128655746220096) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 1679437) (lf 59930565189677)) (node (node (lf 4093878299) (lf 12214919222) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 14765695124) (lf 208915598770268)) (node (node (lf 1368227) (lf 117657945423896) (lf 1368227) (lf 1368227)) (lf 139100906021021) (lf 121510733455517) (lf 3162395))) (node (node (node (lf 1679505) (lf 3195219) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 66527500755045)) (node (node (lf 30238650343447) (lf 3441023) (lf 30238650343447) (lf 30238650343447)) (lf 7084346957107568115856) (lf 14832738501) (lf 15906676941)) (node (node (lf 14832607389) (lf 15436144742) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 5839167561) (lf 17114718399)) (node (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956087) (lf 69825364451407) (lf 3227943))) (node (node (node (lf 1302663) (lf 3342691) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 136904835915945)) (node (node (lf 3825410071) (lf 12483338298) (lf 3825410071) (lf 3825410071)) (lf 1387141674136010772) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 12819112095) (lf 12215001142) (lf 12819112095) (lf 12819112095)) (lf 1414163272302936090) (lf 1794139) (lf 3195139)) (node (node (lf 56628540153895) (lf 136351522422836) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 778321) (lf 3309873))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 12214403126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 6913040483)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 138553766936676) (lf 7315365933) (lf 7315365933)) (lf 1035941177349128326) (lf 1117020816129425576)) (node (node (lf 720660063086346376) (lf 14227767301) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 16040714439) (lf 17114718439)) (node (node (lf 12819095703) (lf 589841) (lf 12819095703) (lf 12819095703)) (lf 12685107355) (lf 12765570287955624935450) (lf 3326211))) (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 126456320278586) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779502624) (lf 13134568226422340206628)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 120407060603027) (lf 17046683653) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 6107586579) (lf 1941681)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 6241869853) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 3195211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 14362001480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 13208364209916567371814)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 4093878293) (lf 589831) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 5839151175) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 3211553))) (node (node (node (lf 253969) (lf 3178841) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 119861129461846) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276495052932) (lf 57731273269289)) (node (node (lf 100615985504407) (lf 139269) (lf 100615985504407) (lf 100615985504407)) (lf 1532087) (lf 6376005711) (lf 139104127590573)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 696393) (lf 2089213)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 122610245099679) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 125356540198966) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 7181492323)) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 7047028807) (lf 59930565173323)) (node (node (lf 828750302635262088) (lf 14630469637) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149973103861782) (lf 5436465225) (lf 140203773485287)) (node (node (lf 1318945) (lf 14362001425) (lf 1318945) (lf 1318945)) (lf 12550758555) (lf 122610379350171) (lf 3547567))) (node (node (node (lf 1220741) (lf 3408193) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 139650460008506) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12953575609) (lf 130307766132933)) (node (node (lf 1220755) (lf 3391859) (lf 1220755) (lf 1220755)) (lf 12819243183) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 120409073901723) (lf 1187975) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 51132995625029) (lf 811091)) (node (node (lf 6644097059) (lf 92369177608216) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 8389369941) (lf 3178773))) (node (node (node (lf 368657) (lf 3457357) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 15704342600) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 14027432139) (lf 16980484331)) (node (node (lf 10537361557) (lf 14362001415) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 122609976533143) (lf 2089087)) (node (node (lf 55528894308389) (lf 100066832859176) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 6376087631) (lf 3424547))) (node (node (node (lf 385055) (lf 3490139) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435608825923) (lf 66527500509225)) (node (node (lf 118209782210711) (lf 11274616837) (lf 118209782210711) (lf 118209782210711)) (lf 1532051) (lf 7449731147) (lf 61030076833871)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 5704851481) (lf 2072825)) (node (node (lf 8412490009117514285188) (lf 12080185396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 140202699579551) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 138550679928886) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 7181459491)) (node (node (lf 1319057) (lf 3359083) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 139653681234026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7047028745) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 15435874309) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 5839167571) (lf 140203773485231)) (node (node (lf 4362346525) (lf 15301640209) (lf 4362346525) (lf 4362346525)) (lf 68723839311931) (lf 122060556427418) (lf 3178765))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 119859653066816) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 129757943210148)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1286173) (lf 12080021511) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 121510330671253) (lf 16712007864)) (node (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 68725718556701) (lf 3293461))) (node (node (node (lf 9887797121271134814212) (lf 3211601) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 117661971955796) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 1071984270166769830)) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 14027432133) (lf 139104127639757)) (node (node (lf 14832378013) (lf 15301640199) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 122060220711062) (lf 1720444884026638398)) (node (node (lf 88255274414894044026257412) (lf 116559507521576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956091) (lf 8523604047) (lf 3309861))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 128108608659625)) (node (node (lf 1253401) (lf 12214255621) (lf 1253401) (lf 1253401)) (lf 1387141674337476644) (lf 100949364644900102929465414) (lf 69826438291535)) (node (node (lf 86441664369572614550798358) (lf 12080021521) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064422427) (lf 991257) (lf 139654890193088)) (node (node (lf 30239321546787) (lf 125356405981236) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 1144036915261587614) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3178813) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 116560715481146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 57731139264549)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 58829979607107) (lf 13355938164705535279146)) (node (node (lf 10404368998033204142098) (lf 16643981317) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 6107619411) (lf 1958121)) (node (node (lf 106113677910169) (lf 15704342545) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1810525) (lf 3293453))) (node (node (node (lf 1237127) (lf 3342661) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 136352327729216) (lf 128104447385737) (lf 128104447385737)) (lf 5570650179) (lf 1892455)) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 5167996997) (lf 68726792478797)) (node (node (lf 6241361947) (lf 12482723847) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 14295793812) (lf 208915598770236)) (node (node (lf 1400995) (lf 119856968712216) (lf 1400995) (lf 1400995)) (lf 106115557138605) (lf 139103053766861) (lf 3195163))) (node (node (node (lf 1417373) (lf 3227987) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 57731273498697)) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (lf 1499317) (lf 15906480325) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 15704342535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 712777) (lf 17114587327)) (node (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956079) (lf 69825364451359) (lf 3309863))) (node (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 139652607492186) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 16712016101)) (node (node (lf 3825410069) (lf 12885426181) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608667668) (lf 13893198023) (lf 16040943847)) (node (node (lf 14966595743) (lf 12482723857) (lf 14966595743) (lf 14966595743)) (lf 1414164371814563866) (lf 51133398278171) (lf 3219847)) (node (node (lf 56628003266595) (lf 138550545711156) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372703) (lf 778273) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 4899528773) (lf 1925227)) (node (node (lf 828750302635278484) (lf 14228168788) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 16040845519) (lf 16040911055)) (node (node (lf 14966579351) (lf 1187912) (lf 14966579351) (lf 14966579351)) (lf 12819325099) (lf 12765561280206010400794) (lf 3350935))) (node (node (node (lf 303109) (lf 3309887) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 128655343566906) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238511067168) (lf 13134550210374361710628)) (node (node (lf 5570256915) (lf 3342703) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 17046741118) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 102157552558725185994768402) (lf 1908945)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 68725718605909) (lf 3260687))) (node (node (node (lf 684626317392527492) (lf 3260747) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123400) (lf 14630469704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 13208337187768711561254)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 7315497029) (lf 13429788191944845393964)) (node (node (lf 6241361941) (lf 1105992) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 52232641470487) (lf 16980484317)) (node (node (lf 55528894275619) (lf 138548666662936) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697964) (lf 1135028616360984732) (lf 3277089))) (node (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 66527500738633)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 1499299) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 991317) (lf 2089209)) (node (node (lf 125906229469349) (lf 100067638165556) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 140202699612367) (lf 3522857)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 126456051843126) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 6913024067)) (node (node (lf 401425) (lf 3539303) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 139653412798566) (lf 12684992677) (lf 12684992677)) (lf 5436416069) (lf 59930565173291)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 5436448841) (lf 131407411994831)) (node (node (lf 4362346527) (lf 14362484822) (lf 4362346527) (lf 4362346527)) (lf 855787295844155546) (lf 121510733373595) (lf 3383707))) (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 12885491776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12953575585) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 120409073868947) (lf 10200743943) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 51132995624981) (lf 24831082578)) (node (node (lf 6644129827) (lf 98966247473176) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 8389369933) (lf 3195157))) (node (node (node (lf 630801) (lf 3490125) (lf 630801) (lf 630801)) (node (lf 58827026554915) (lf 16643981384) (lf 58827026554915) (lf 58827026554915)) (lf 55530505150531) (lf 130857454854342)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 13758980293) (lf 15906726093)) (node (node (lf 12684861595) (lf 14362402902) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 14899929286) (lf 210015244632158)) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 8523604059) (lf 3178789))) (node (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 138552827412566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56629748359235) (lf 13282196222757233557544)) (node (node (lf 6715326495144419672198) (lf 11275378728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598329962642) (lf 6375989319) (lf 61030076833839)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 8120868889) (lf 16980582593)) (node (node (lf 8412526037914533249156) (lf 116560312827956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96111964126363120197550110) (lf 1144036915530088654) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 106993846205060452603936802)) (node (node (lf 1450129) (lf 3391851) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 58830516477995)) (node (node (lf 50031738740763) (lf 15436128358) (lf 50031738740763) (lf 50031738740763)) (lf 12416639127) (lf 6107603027) (lf 140203773452495)) (node (node (lf 4362346521) (lf 15302008932) (lf 4362346521) (lf 4362346521)) (lf 33539064504365) (lf 999920078253801626) (lf 3195149))) (node (node (node (lf 319495) (lf 3424579) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 125357211287616) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 127558718357668)) (node (node (lf 29138736029715) (lf 3408249) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 2214830107) (lf 12080701492) (lf 2214830107) (lf 2214830107)) (lf 35737953542169) (lf 14765695172) (lf 2072701)) (node (node (lf 1351843) (lf 10201137176) (lf 1351843) (lf 1351843)) (lf 139100906021045) (lf 121510733455565) (lf 3211543))) (node (node (node (lf 1286289) (lf 3342673) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 119860995244116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115941660810297348) (lf 130857387475110)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460909) (lf 14832771277) (lf 139104127639725)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 122060220711062) (lf 1720444884026638398)) (node (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 8523603999) (lf 3162407))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 128657491050586) (lf 4094009387) (lf 4094009387)) (lf 98530627489893313900199942) (lf 16712016103)) (node (node (lf 18143619768341) (lf 12214902838) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674337476628) (lf 14027448523) (lf 69826438291503)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 1414164371881812010) (lf 8120770585) (lf 3162371)) (node (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 778333) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3277117) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 117660227125306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260913) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 12175256455500821782594) (lf 13355929156955920744490)) (node (node (lf 102815008792731) (lf 16644087928) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 5839151171) (lf 1958065)) (node (node (lf 106113677893785) (lf 15704662122) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 6241869909) (lf 3326221))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 61029942616103)) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 6241755211) (lf 68726792478765)) (node (node (lf 2214830101) (lf 12483354682) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 120960574849172) (lf 208915598639164)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 139103053766813) (lf 3244315))) (node (node (node (lf 1679517) (lf 3277139) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 3506559) (lf 47832446984211) (lf 47832446984211)) (lf 1532085) (lf 15906611405) (lf 16980484301)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 991319) (lf 140203773386943)) (node (node (lf 125905692565667) (lf 128654135607336) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956063) (lf 69825364418591) (lf 3326247))) (node (node (node (lf 1695879) (lf 3391845) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 126459138850916) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 15638241449)) (node (node (lf 101715094462613) (lf 12885991488) (lf 101715094462613) (lf 101715094462613)) (lf 12685058213) (lf 14966972619) (lf 17114718443)) (node (node (lf 10671579287) (lf 12483436602) (lf 10671579287) (lf 10671579287)) (lf 12819341499) (lf 50033349713947) (lf 3227907)) (node (node (lf 56628540137507) (lf 139650057355316) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 761937) (lf 3391797))))) (node (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 96218610196643) (lf 117659958689846) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 6778806339)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 61030211084363)) (node (node (lf 828746454143238280) (lf 14362001413) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930791) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 12819325083) (lf 12765570287405265141786) (lf 3449251))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 57727649128485) (lf 136351925076026) (lf 57727649128485) (lf 57727649128485)) (lf 11806208974138999439392) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 139271) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 1744981) (lf 1908913)) (node (node (lf 6644080675) (lf 17046683665) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 68725718605901) (lf 3293455))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034107016) (lf 15301640264) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 13208364209916567142438)) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 7315628109) (lf 13429788191944442740780)) (node (node (lf 6241624093) (lf 14227767303) (lf 6241624093) (lf 6241624093)) (lf 94300641436780481776779288) (lf 47834326425623) (lf 16980353213)) (node (node (lf 29140078370853) (lf 139648178307096) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 1826911) (lf 3359011))) (node (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276964839556) (lf 66527500738601)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 1499283) (lf 5302214727) (lf 1957999)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 696345) (lf 17114800321)) (node (node (lf 125906229502117) (lf 102266661453876) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 140202699612319) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 128655075131446) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 6913024035)) (node (node (lf 663569) (lf 3211625) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 136355146301546) (lf 15906218149) (lf 15906218149)) (lf 7047028805) (lf 59930564976683)) (node (node (lf 32437673631771) (lf 15301640197) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 35736342732825) (lf 14630469649) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 122060556427466) (lf 3227913))) (node (node (node (lf 1613957) (lf 3473729) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 116561118134336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 130307497435301)) (node (node (lf 1237139) (lf 3473779) (lf 1237139) (lf 1237139)) (lf 11745452199) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 837756402579759250) (lf 11274616839) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 6241820741) (lf 2039929)) (node (node (lf 10699552938607316860963) (lf 100065759117336) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 95509714830349899919622172) (lf 8389369885) (lf 3227925))) (node (node (node (lf 368669) (lf 3490127) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 16912449608) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 130857454854310)) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 14832738507) (lf 15906726061)) (node (node (lf 14832345243) (lf 14630469639) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 14899929238) (lf 210015244632126)) (node (node (lf 88253503491431971867082756) (lf 105564391079976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 6376087583) (lf 3195173))) (node (node (node (lf 647215) (lf 3375457) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 139652339056726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 15638257893)) (node (node (lf 7896026202252887867526) (lf 12080021509) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 7449731143) (lf 69826438324303)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 991305) (lf 2072769)) (node (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96114251527134608856825886) (lf 1144036915530088606) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 1876069)) (node (node (lf 1712273) (lf 3441003) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 13355938164705535475786)) (node (node (lf 50031738707987) (lf 15704342533) (lf 50031738707987) (lf 50031738707987)) (lf 12819292311) (lf 5704933443) (lf 140203773452463)) (node (node (lf 87045020344130017658339344) (lf 15435874321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504349) (lf 120960977551514) (lf 3244301))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 126456722931776) (lf 101716705222823) (lf 101716705222823)) (lf 6644342851) (lf 129757741613220)) (node (node (lf 29139004465171) (lf 3424633) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 1946378261) (lf 12214255623) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 120960574849172) (lf 68726792364093)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 139103053766869) (lf 3227927))) (node (node (node (lf 1417361) (lf 3162451) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 125358553464916) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111747289283) (lf 1908841)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 15906513101) (lf 16980484325)) (node (node (lf 14832345237) (lf 15435874311) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 712789) (lf 17114718431)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211743) (lf 69825364451415) (lf 3211559))) (node (node (node (lf 1695889) (lf 3309923) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 98531217821732469624815622) (lf 15638257833)) (node (node (lf 1677910037) (lf 12482723845) (lf 1677910037) (lf 1677910037)) (lf 1387139475112755220) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 10805829783) (lf 12214255633) (lf 10805829783) (lf 10805829783)) (lf 1414164371881811994) (lf 12691900401952093700120) (lf 3187075)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 6376103969) (lf 3260721)))) (node (node (node (node (lf 1089541) (lf 3309885) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 119859250413626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779568176) (lf 59930162274341)) (node (node (lf 5570207763) (lf 3211631) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 12175328513094859710530) (lf 13355938164155175485482)) (node (node (lf 120407194837147) (lf 16912449541) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 5839151123) (lf 1941737)) (node (node (lf 864779649745649808) (lf 16643981329) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977645) (lf 6241869901) (lf 3162383))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 139650862661696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97322144410151951708749891) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 7315497035) (lf 68726792429645)) (node (node (lf 4093911069) (lf 12885426183) (lf 4093911069) (lf 4093911069)) (lf 35737953443865) (lf 120960574849172) (lf 1711436585126035516)) (node (node (lf 24741763391523) (lf 126454038577176) (lf 24741763391523) (lf 24741763391523)) (lf 139100905971885) (lf 139103053717709) (lf 3277083))) (node (node (node (lf 1679533) (lf 3342675) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 66527500755017)) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482915) (lf 8707854109071898132676) (lf 16980484269)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 712729) (lf 140203706269886)) (node (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 122610245099727) (lf 3408169))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 128658162139236) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 589829) (lf 88520954912905) (lf 88520954912905)) (lf 12148056213) (lf 16040714443) (lf 16040943823)) (node (node (lf 12819095707) (lf 12885426193) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 12765570287955625001034) (lf 3260675)) (node (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 761889) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2454031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3c39e4bf587321cf25d4c60317512f4e039892b01fa029c07648d391a22ca4179478d97a62fd45fb85c70b362fc44d089a50ee225e44d4898116fa234c3c688c50e7a0e8c1c9897518170b744be4c09879a0e3c2174c078126024418e8325066225d44b68c05819e042a601cb4b0e7930065a5874c97a730044d08bf517ee1dcc5e98bec8eef1ddc3984c0197f62ffe4b68bfd8ae226125fdc09301222fe6073835702112fde5f3807700e616dc2f84bf580aa01642f085c30ec22fce4d08bf18ade26125f7c60b0c812fb62b9896c961f035c5874bc988d22f2256fc0b315bd2fae0e58b0697cf2f9c4c44be98d6618825f3c56313092f9605e82f697c707e43214be187b22df45efc30917bb23645edc8b910112f6646c8bd7917222225eac1cb05e62c8c5844bd3812602445e8c0e706a204225e7c09301220c7419e896d01ce04225e6c05900aa17125e5c36302152f263738640978f0e3c3a44af595ea188a5e2c2150ca92f0e332898497830f4c5984bbf812a024432b8667048e25c25dec8df106310843c5c78b10612eee3748640977317443a64ab7956e21fa5dbc6e90c852ed62278620976714743ba4bb181b62ebe1e7830a975b1acc3a44bab8d6a1cea5d4c1f90c892e9e16f82e100391de64618778974b064c56ccad900e12e8e13f8279084d2e8634f8699097e12725cfc6e911d12e760c683d708492e6e05d82f495730e4421048b7866e0e4417947938f26014a3bbcab9116d1dd63bb877497330e8c39e4b97817a0bd25cac0710dee1e9c43688a29083230442043c78886133423243c5878e016c1e24b938c06181454486fb151d2e4639e88c50f1a234c5624b8f815e03b25c6c34f1717084412244d789ae134c31842138e0e084c3274b7b88fe2dea5c4c4d908bd2e1e23e8b850c9a1554383870501d602125c2c01b08fa1934328870704312e0e5c08a490cd2276a5c0c65b0cba27425b7c5cd14ed16ee2de85ba9007200c5b7873085a30b441234b7b8e0a19325bbc3e316ad2d1e48b86b5121d23a61ec874e8f131e2448d8b4716ca2ddc19988e896e72d2c39c4b65863a1cca5a5cb1f11892d1e48d8b7712361e2418e88ef0e662dcc19388e98d0223aa3c4cb7b0f1122062e88b7c8f13241c48d88e9168e23bc399891b162220043c4888116c923a65a588e9168e23bc06b802500460d5c1b488f311f60bdc3fd87ff0f1a1e1c46988cb0a9e171c5be89230ec2178448f890b16ff0e8c58d4b7d87b21d42430c8b910c12dee2ad88fe96f30d8c3994b778ee223ea5bac88510f52d1e5a38b7385b623ca5b2c6570cea19ec58bcb1712252d1e5a588e906c61ccc34088eb0cae00940108b470cea19ec116891316ca243a58bcb17121d208e03883ed0f4a22844114b7188e21902272c1e50cfa1b2431944e389c613925b7c78b117d1ea61ac82d7085d1e1603887850f512db61cc837696d711042414b698de61d325b3c34d0e652d965aa8b1696c71b6403047e58f161f923f0c8b90fc12d8658f887a969f2d7c39e4b17804e009458b46dd8dba2d3a5afcab70ffd2d76301864096b7180c3224b598422193a5abc5d10ea12d5643e87de90df1d3458f886e96a70ad40424b518ffa20aa272c4e50e99206e40d83ae8ffb23243fe487d919221f25a7c6df00c12d363748648900b201446a8828969715c447f4b498f0e22da3dcc8c10f712d1e33a8681122607e44754b458ea213c43a74b4380e2046c3d087bb91861eea5a0c74d054e0fb259fc3930e791f8e3c487e2967b1cb43fd88d511512cee371806096731cf459bc8b5118f23244634b35963e1fea599cacf0ff52cc62e6875091c323843f14b2f8bc61552596c6e70c9d2cae258859896531e2c4014b27916a23243fe82f6964b0d843994b2395d22002590c8b3163f23544694b1d910a22ca58dc5a10e792c662378640962f180c31248e1914e22ea00fc8e1003e2c5617382e500391f6645887d896270dd4409c78d10252c46012802305ed2c3e2348550907f22c441f4af395e61ff23f6c8a10fd92c361cc82f296170c840fc82f70c8a1fec442c8d511092c262288624960f180c3114b0582b2170c26784dd0d5d03d646988d90f1a1e1c3fd882910120bd421080f506152c0e31a863309b61b6c0304b018c6a18cc26d845e95ef140c57b4aff84ce1ac257ec6fb0d612bee30286b50d2d2be6462889391aa224a57bc2b901092bd643e8af3919222d2578c80b1117229c4454aef881217ac3af4aed81660bda575c12d0b252ba63c4888095cf036c1854ae583f20c22571c6370c6219fc0f445bb8b760182570c2e905d6007256fc4490a752b76059853a95b712a40304ad98f422b5e029877b8ef61e523bac775001d2b5625886ae95a7003c029877511821e4a568c30911662b3e46a880495972b2c3cf4acd90822b2e46088508dab110c29a46d38daa1b4c0304ac9895e2b1e2f2858e958b0f8c3a74ac387461cea560c4ab088d2afe0fe81ff157b003c038877911861e8255dc7a100e12ae639c8ab78f0e232a55ac4430d512ace10586509563039c2a84aaf84221942556c0c90a752aae067853a95530cdc5004aa794022a961a089ca954715742b78a4295432a7c500833713c92a7e192832b13d12a7654e85650aba294a54eca5d0aae29aa54dc02b0152052c097807300c1) (ReplayFast.packedGroup 6 0x250400e48a792720072450c965003922464b0801c90f325a400e487792ba007243ac945003921b649a801c90d7256400e486792aa0072432c9310039217e49e801c90bb254400e48279256007203dc07b003901e603c801c807f00fc00e403d807a007201cc039003901f603e801c807700ec00e4053904e014a007c827001d1f7641387dc80e321b4038478190da1e02423c86d108d1e4643687908f6721b43d9479991421e623c1c8a10f051dfe450877e908b228442247f791421fda3e0c8b10f811df6458877c90b722c444847d191621f423dbc8b10f6d1ebe45887ae8f1f22c43c747cb91861f2a421c8c310851fa646187e88f9f230c3e747ad91861eb23e4c8c10f911f9e46087e68fab23043ea472d91721cb221fc8b9087d1e9645c87a490b3232445541af919206ba42bc8c910cd20564648814909b2354426479d91aa1e72419c8d510c905ce4198172903320cc40c44f390ea13ca3d3c8750f4d213e43a886a8993229c264472d915a1cb2426c8a90e59212e457872c8c2b21e430a483590ee1852292c85d0a491f2e42c85248f93215c29247c790be14923e0c85b0a4913ce42784f28993212c26447a7909a132221fc835087d06be3e481ae8f4b1f2c0d7479d8f8e06ba0b9c7c102e501c63d380708f331e9403840538f3a014a3cbc79700a51e0e3cc8052801f1e0c00747818f02003a3bfc77f001d1df63be800e81eb0c8c07a4b898cd22f525bac60316e92e1e00a8b86970b00545c24abf806a2afa5a6c03f18b5143e3018c5488ef182c5a640df8066037a162c08d05890b0e04682c2832f022c0cb40c1804603020e9c02503a5073e01281ce83a300940e84203806a080a100c0350401081601a820488eb00dc23a4455806e11da229c02708a5010e013845480430084021408f811e143a5b5c03f16d52bde0178b888a2300ec5c74481807e1202241c03f0905118e0178462808f00e402340d3812e1442015c02b01a5035601580d485b3025416c41a181260682022c0390089119e01f8af681db00ec07640ef807603ba10cc03d043103c601d80f088bf00bc22f419f8126067a10ec03d0439087e01e821e843700f410d4465805e1192230c02f08c107be0178466805b00b40f741eb805a07aa0f6c02d03d907a601681e898ef00ac63b4c43899a310a1e3c02f078d329e0ca8335084132960ac85c500be0f2a651c4af0b1d328625786ae993f11fc32a4c958cf21cca44cc8a71131225617987ff91721ffa3d0c8c911291e5664c86ef00e21e844618795192a1af435d8052993b195c3994c9b8d9a1b3c030479f8f3e01c25f7c47117dd32662d78c9787561cf264ac73b0e720eac1d485ad00a5324e15382a5061132461f58c8f8baa1d42646c0bb07560bd23cdc05310da1e6a645cb490e6132263b88c8794ba32162b78a409907168452a4c8181ae0c3263fc67f0e651de63bc800e8ef7014c3bd87f298fb014c2298797107322c441c4c7b85320a5c1844c7981660bd241bc8c3106d31de054814b01a931d62d0873898e707f4307864298e31ba43a64acb8a1e2b2c0384c6f833a042a636c5e10ebd31ae2ad8a4098d315cc4db4c67895a111a5b1c6db16c5319631186290c0e114a444c8b91112190a631c3e306ed3186562874f18bf0f4c50044138306061c2a74411882601fc20845dd87d617743a84c5d911222e446c874e98b7120427b85030e5131662e085bf00c1315e02e805f0785315632c8731163a1912629ca25072628e2580cb01005e18d2628c327079e0c22455c8ab0e5907660ec863296a700f45a94c49805600bc29d46398cf618e25f5c1cb18922faa627c9610109313600c801b05d9312e3018605150d1e7e460879e98932c8c1794c43888612d25bac64116ea188261dc02b005e14f2603c6b50e712f4e0f88644979b26142ad8808962b202460385b70aae2622570cab70c4521fe45c887e9013301c40485b717cd2b7661d88da90132c544bc89a5131a2fc44d0878d00ae01542cd854f01ae2f34621897515ba25f41e4880913522f4c1e78ae097a730f4570c767130120264be8bf5119622e44048979012a024c03a80730e960f8c20c8c3d0616260418e842e95bb166c60389790f1a26342a780d70a9a025404988e712562b8422284410b3214ec1c1838717a62b7421789a91302311e1ec8c3c988b0db43994c43979a2fc44d0878d131a153c58a8073125630145c74c3d97320c7c61e4b15931a2fc44d0878d00aa01642e2854f0a9a03a458a4c418cf61cca58acbfb00aa239c4958077188211f458a4c4196d614ec16d80d2987f182c3748be2987b232c5ed830a901b20cc4064c3b9116190261cc07300aa30de058812e962b239c4958b14974f239c4958ba6986b0d942174c33917222243208c3188d21532617cb210e99305e60b854e985b2f643a64c258416193a603c05500b230942e14b37967e2cdc3984bcf980e2f3c4bc4c2b8ce2193a614c76b184f15bc4d04c258ed62fca611c1e50ce618d2610c3d30e9d307e30286228f471e8c0384c1d8cde18c2439c87510e52b763b28bf28f0f1e1c3ff8add05e9306e37e875e95f32be434c4c198ad2261260bc0d7061530562588ad507161662609c45b182318c432584468f1b1e344c68c0f8ab62612602c09301220d8c6024c0d92da033c1ad810a97ef)) (q (ReplayFast.packedGroup 6 0xbe2ae80218ab6293200fcbf50b360f4c1f183cd07320dc400f802112be24fc4a389371a860d444a982e505ce00bc29a401f9236240c4798d43121e007c0d5c45b0a69008646c881717ea16b41cc873b19320f941f38579092617d43a6879500420de413b879b0fde226c12a86c3035a2cf448440218e9a0f4c1f283e307ce0e646c388010ff61f8c4268619038e1b0413e81ab02360024005863f16d220d430a87910fba0814010463f80e21e8c41a878f0c7e00820d5c7bd0f7e1e3c3ec879916d200840d582048c332b5c3cd87830fae1fcc55d889b0f7e2da408d82c50d8600240e58619040a08aa6c3cd0d05ea1e0c04e87bf0235124e46c881717ea16b41cc873b19320f941f385f50e9a1e54249837904ee1e6c3c187ef04aa3616004800d0a49124e1f283e307ce029408d87bd0f7e1e3c3ec87c10f321e0c0068b69038e343413e820510021f8c010c22b0452124c0104d83919623143ff872d10260ddc1ba81ad0d26095402781c7023602e417c4b139a1a09dc58987fa9acb1a4c12a40bf817e0be26aac5d30baa171c6aa856513bd35562d58bf511961ffc293857907322a742b2856712be267c4e18abb0f7635541908d649aab355417a80b9023536063018b889aff15946b64d7d8c0a27da6bdc6090c0e1de228bc5170a321de25efcbdf0e9d35e60db82689aef1fec3fe8b1f16ae1d4453685c70a9e35d40738a129aeb201c46b830b1a5e1d426afc3911abd144e2898a6e9ae728fc1e78a149ae30b9417388749adf35bc10a85550bbe354a6b7c21508fe354a6b6c563149935ae044808d046135a608685929acf0a6c152822a886f10dc42c4ced8616324c67680de9acb34645084bfb92f225b45fd898c9ac718145344d618a2e18443964d5f817a329c6aecb5105e9356e12f86aa9ab30e440c684209aaf036c4d54d55872e02fc17a4d53802a004401e4d5185ea04dc1bb4d4f808208ba6a6c699097e1a7a6a5c7bb0fd209541bc809d023535263648d478cde18ca6a2c7310cd6293a09ac3d3072204d26a1c1cb0cce200e40182f29a83072c3144d3f8ffe0bd469ec0b30a71057e46f878b11ae205446c87ff07a60e440af4b4385422d0a09ac2f506ee107c6538421013a04d415f80c10f5e1e8a680c09d1a0134ee27e8c429a731bec3264d379032237a69ac4410aa934ce398866b1481086e2a8854f08fa11e42f8807f043534c62b18a2c9a5f171c696c0d70a9d34ae291877c9a531b14029889c9a4f088c1844d2584aa1fb43d84d23932e255c56c4d218396346a68fc66b148d347645888c3138e0d5c50a4d1b90fa1ff43128adf05ed3466073854e9a2f15bc5284d158c22344e29088589a230e4417a4c2f985e1cc2687c6350c620a3c0f444d789ae034a686c395038e0bca685c5230a42045455e4d0990821e4a635c55718d5341e3c588de9a0b07e45ef4d038cf618ca0afc2f506ee329c2108135013a057c680c11b01821ebc3de4cff87c60c2a67ec60b0dd2216446b874c99f7140c2404cf98ce2193267bc45b088d33d627b80d299e70f9c1f28ad899e303043bf87b099df045c56949918f5e1e5a042c991002a0044009808499db1edc3d14ceb85ca086a674cbeb19cf216446b4ce5832e1e0c3e24ce38c062162670c9f10b9227ba66fc7c3032d33761e988d5166b2cd43a84cdb99b60d0419b89c899b7273c19d89e899b33364197833b13c933664e48325139523561c888d499af335c2e685d114c5335e53785c914f5335612d86ac99a714ec220855099a3168453b4ccf8bd217ac00a4ccd879e0e4c20f4345999a272c1a289ae999b0cc419789aa9997283c35a8a0a999315bc4e84cc7868a01041184cc58b4229ea661ca850cce278a660c26719361aaa65fcc9b0d5132f604184fd19771ac445c8268997300fc01d8550976f182c5db4ca998be32a265bc3d307c6280262fc75117d6317a658ccb1196b2a4c35a8a84996706040974cb19526316c5424caf989632b635a862099572a4c5428a3f07262eaa654ca1716fa27fa62dc6050c4131564d7857114052fae1f1875097ab28642b889b09753271c5c7c57114a125a654289e3151a2ea450a45ef80fe17ca2f6c5ef010217b24b2c07d00f217ca4b0c71b0e3e1aa24acc95912bb15bc2b989b492b3270c2b88a4c92ab0614078495186060b7c0f540478122011a4a6c047021525264a489cb065226aa4a4c33f064e26ba4a2c573137925062d08a70927b1684531493991f2170c29a402f805e116c49548f98a76055c29a478d8f1a16d447c49358aba0072498cb5f0e7524ae176803b007a0c6a48cc05d025d245601f803d0ca9244631b88af837622ba484c1cb161923e62c485b911720182473c4b109521624230853491ab0ccc464c1cb05e5230e1e78327083d230650182e505ce21aa45cc6a905121ac2458c195067e109a457c28703d122b655a845d09661aa2455c1c9160d22a632e8bea803b242400e48a7920a22aa450c8fd1151224647a88a690f324844504877923a224243ac92510f121b648c887690d7240443a486791e221b2432c91510d5217e488886690bb23b4432482791f2217a042c90d10b900e64738826805300a401c40478052011a022c0290089008604480310041005600a80848027004c04240118022021200ec94d003922ae4a4801c9153) (ReplayFast.packedGroup 6 0x34343b78a3b07a60e446ac813506ee0dd420f82f305ea01bc08981170382089c11180c1176e34926e2c469156133764ef88d90ffe1dbc51d8391066633741798a81037a370e33786d70c6537065478605150136fe1e98dbd8722329a6a2cd451b7715bc5274d459a8a33226cec5010be11ece3d987f89a8b1f1446c8b4906761cc42b786670cae1ffc52386d70c6606f445b8d9c975b1f1446c8b49175a278454a833b1a892eb62bc85270f8a2eb44ef8db31b6b0ccc0af4bad999215e4293833b02be36d254dcdaf0a7124ae1c78bac8f8b2a6c3a883d30f8a36cc54a4921843600823e2ca9b17d62cbc3e28773142615cc4e28351124234642ae8a6c924327145f58a1312421d441e683711b7627145f58a13134a24843a686e70ea20f341b8855d14da18fc49585b90b122a2c65f86e9152136ee10d85ec9b7306042cb4db7830a15423e2ca9b1b6d065e0cb87990f8936de3a883d31b6b15bc6ce4daf829602a40154a9b965e0dc42e385cd1536277c54a8a770b6e164c0868d9f1b5a36bc6d9c76f147536c60a5853c9b5f0e446538377102a20aa6d6c5cd14ee174453585c70c320c846d587fd1ae9367e2e385cd14ee16dc2c985d114d60f8c30c8a1101e6153c6cf8538953715cc54d4d9f81d2052c0154a9b965e15bc54d8a4e98770f8c568c66103f22b443984a9b8ade17442e68cc90b8e0cec6cf8a4506e216dc6d58c3b0b26163c29a85390ff60434266814b10260ddc54d838f00ae1b743a44d9f87a6367a6d5c5b7187614d429c85930b1e02cc0a580a9025e110c26682f5010201cc1c784b50da61d226cfcd9f0ede28c468c8cb69b5328044d98d191461369e36887489b4b131c56b4da383820bda5cdc397173535be2b289d2965f35fc643492b81ce0c6c17282e7042e24ac6b7847d165d368612486aa9b3f27143b789b29b3b1dbc5164d9b87361cec13b83749b330f9c1f28aba91571b044554d9787a6363a6cac9f91b2715bc4f54d918996034a6c7c393032a10826c6cd191aea27926c5c9750022005400988669b1315745374d87918e2fd210dc0e706360b94173821b1255320e2d58c829aa32d0c5fa490d8ade2912460c5390a7613642e1804702a6042a22ac56f148e14ec22d88c080170f941f183e70a4e0e644a7898f14ee350c48688cb118a233c3ff8b1f10e60bcc17a81bd0016014409985af027a1152486c3d314660f8c504890d079a2fd42cd855d0ae6298c4dd83510c7d352e2d085cd17ea34fe5a5875096df16ac5fa88c5163e15945b78750887b321c1f283e7073216ac5fa85651196231453b891b12be267c3ff8833163e173428a82f305ea1d342bf872d038202e4275843d1579337e0b380a102352d0e2cd85389627180c32e86249597004c42e495d942228ec4e180211342247468c863f0bc6177c1fc8c4e91eb004c43b4619942218644e147ed87322fd42cd895d0ea234fc46c4043873223d2003c5790732010c003857907322fd439d85ad1626124c4ae875111b2235c3ff8bdb102a2c4417a83770f2e02746c387af02ce030418585731421010e2bc83990086001e46588c50ffe204c58f8b1105e6343417a837706ea2d5c3a787510382027415085d502361ef43df87af0fda030412a86930e5a1f04003883b132315cc4cf4043860a15e41cc8bf50e7616b4589849312ba1d4446c88d702be1ffc40a8b1105ea0ddc3c180b3013a1ec40608573008525762fa8bf491eb326446588c50ffe204c6a84835930e240c2bc8399106a1d4446c88d70ffe2f6c463881506162fd41bb81670b5a361a41ac947130e240c2bc85d1106a294c44dc8c71ae920f664c8b5f191920ee2e985d5073220d446588c50ffe204c58f82f506ee0dd43a780b5168520d62e985d507322fd439d85ad16262b5c3cd8abb113620d43a788d911ae1ffc40a8d8706ed20d61cc86f105420dd436188170ffe24223eec99101811f0e2e385d11a3227523c8ca11123a18fc010c02114d51e3e69e82f88d2b1b9c48e8d1901ce154418d82e505ce1e3401e8a8f08fa1a2e3748a888c7f039c2a8831b05ca0b9c29a8441007918662e385d11a3229aa2fec68d04a917e650289b71a32294a00fc4930732007c46587ff05ea02cc17981bd1212233c43988c5163e0f4c1f283e307ce15e4021856f0016014409985af027a250c22ac56f08aa18042718aca88ab2d2439886570b8e11545518d1912b911564bc88f51606282a021ca111476011c52689590ab60d4453580e7020d002e2b789430732232c3ff82f30382242417a8d0d1622233c43988c5163e204c46683e507ce002c2d685f51b0e2b5c3c9874d06f22aec3f386ef04a9002e2b983d307ca0f9c0058ad70f862aec0cb85d309c61802005c57307a60f941f3839900161d3402185090dde18046a58cde80871e6455d87b11a96030404f809d0e5a1a4c1bc400b8ade15cc1f283e70732174c2fc87990f0a2aec3d8883b1a96030435d800b013e0274021872d06f21a54264401f87ca0f9c1cc8bf519321cec2cd85ad0926007c3ff8b4916220bcc68682f51212070456b879b0f0602cc41e87b10bea17f430a85730182002c04f872d0006115455d46158a72297222ac7310aba15bc3308455106a1e54345874d09e62372249c99f038f15bc4c1401f803e00be0798958803f00bc00f895d1385))) (q (q (ReplayFast.packedGroup 6 0xe7439e4c87845e08b413c82c4978f062c4fd876b03592d0e2cd8bc695db19c43194adf867e0654212494d8c1e07d43214925888624862668460835b36540c5c007031606b2476c55b14dd062e4f18d17152e062c1998771147d062e4f18d17152e0e640c58a85039624244008b290ee22ba44688bf50e7632ac3598ba90b5629842cd8925168614d4062844916262a3437d8ab50d5606ec48a418b9a2e2a5c1cc89a9124a062c59488d117ea1cec2cd85ab0d66298452885390ae214d44e3845b08ba0314066887500c20774681418b9186278c68b8a97161a0e6417a80b314a223b451f867b0ae22d0c4e38bf50e66232c468835717b61e2c50a818b079e349a476cd170ee22a5a0d6c00715321dac0d648c394c222c62b18a508317278c4d488b1084e34744e3818b129920f60ca80c0906b29bc2ad8a508fdb159453047c3821a0de22fec0b30a7917de04d80de835b001c0d68a96857f34b418642a1837a2bb20d6c0071a2d057e0668538817f06b42fe40438ffe0bd2003c043000e2482037c5671355001e021806f07321cd40038371017e352c4eb8771078a273c0af875116ae171c4ea854f01ae0a844d587c313960c7c1858c3d159e17dc4148420854303cc19a8d8f0d2a20ac2cd8d8682bf1dc44e789d70a4e23b44b8839911b2235c0af87ff118e205418e833517ea1cec1bb83751356166c359810d049214e429a87330166033439382f9037a0a4c03084cd0b2d04d64638806817f001c02183d30ee2273a021c06f0732001c09a82bf1a961dc43f680430b562fd446588c511a22f6c4098b1f0f160ddc3a88b57168a1d3c0b585c7054202fc046897f11863552021c7ed1a9628bc52a833302be010c3a88b57106a171c2fc47ed873220f419c8d4b145e1fb40af8750854300cc01a892d12960c4468c8936817f2314409837505420ddc46587ff1abe01c43cc8abb0fde1efc6c185190a2e046c0e080be9537117c31b483d8b562a6c41dcb5f17e91fb619c87ed107a352c481894710750afe1e98771057d2a6e19c8b9691fb2d7c17a47ed8ace261a09ac06f0732001c2938a9b026a171c2e685d50ba223f456f8c8700861fb446588c50ffe204c17a8d0106ed321e19983211b512b7e19c87ed067220f42e68399119623443ff878b1abe363c4bf893f107523f61e98cb711fa26045198a311a3226cc34a83390b3616e45fa88cb0ffe24245868a35037a19ec58141358a4e0e6409a8adf1a961d4446c88d71b6a1ffc4638bf50b361fb429c831d01660be40e587330cf628d256fc39907ce0f941e98cb711f625fc49f89b306ae1ccc32b867b0cea28d451b8a2d0396180c56e879f190e232c43f87ff0c4a2b7c17c4add8de611bc56e8b68826b0ce409a875111ae231c3f64d5f8046009417c4d5592d625dc68c898a9a8b15c44a14d338b422fd2692c55b129534363958624990f0e645fa8c990e7616b4360879297c302cc5a1421b8ce21cca037c06f0436248649089d2975b0cd46af49218ac6274248ec151033d086e03789e106e2086c2e385cd0ba2275c4ea85b70a9e164c29c817d015a36bc066812e8437149c037800713c21db44e783d3125e23b447583710ea2236446b88df0ffe1e2c6df89ab123a275c49089cb06ae27442ad89d51a32086c073855108263672490c39107a620541bb811702260dd418f8be105e60bd414e81a904e6248248ec8df0f1636fc4d5839107a6235c40a8377021a149c2bc85b702be165c29c8535063e110c06289cb05ca2172037c00700de1dac48e8a5e96df0d5c399491d8ac6293a15fcd31145d01be293806f123a258c48f8a790b9a2a6c51e83d307220ccc3a888d911ae237c3ff88150f160bcc17a8d0d06ea0ddc6df841f0382044c08b82bf12412a6e3b8800692bb156c518492181821eac3f387751a2a09523c8ca310ab628b222ac3d30ea104d61e988c080df001c293857900de247409a8db508a904d64d189630a4e1d445ab8b450b8e1754536854f01ae1e444e28d1914260c841858d751aee2b3c40a8829026a115248ec76b000d23062b88a2c80df01bc00347c594da156c527406f87a601ba3c8c571149d1a5629c8daf0b2511563b88a3c80df1dc43b58a3c803f2a6c2cb400b9b72163a003c00b19ba002c4ef806f0e6a1dcc003832114220ce44e1831d123a0dc400f8a771a960f34490402f8d9218c200fc00b13be01bc39a8773000e0c8419c831d0836007c46b88c717ea166c4ae401f8016277c03787350ee6001c19083390c3228444e1831d0ea21d341e687910d2a0082003c9df0732001c00f8a5d16de16ac5fa88c510262c7c1bb83750e9e11543a8400793be0e6439a800714ee33446a58bf507c6232c50887ff05ea02cc01789c306a2230222ac2a11aa9002e005843d86763322005ccc90aca321c037800b11ae231c5fa85a108a9002e66485650016321a00fc43d1afe007a005c06f0016173422ac90d000f149c00f80430a4e007c003400b8a4e0e646a18beb0ea2007c00585a117ea232c3ff82f501661152037c7c500de2eb466ecd6d14b92eb646c8b491ade0cec2b28d3280df1f1446c87ff06e201bc2e385cd1a8a277c54a8a771b3e36b419c8daa80df1f145d68d4513be2a5453b802f19ba2a2403783331b6501be4cf895f152a149c46f878b11ae205446c8bd70ffe) (ReplayFast.packedGroup 6 0x7e444440558e322e9c5e68055003212c42c786b10b2e0e2c659403992f2185c04b8095012201d402b805911d21b9c01c89a10d021ca43b586b30dca2694150897506c209140438e51043d17ee2d08b731d150a861ec82a111962b0a043c0950122091c0d88244807315744bc88e90dce0cac5e188b3163e2b3c45a887d07b224a404388e510122f944cc86030cb21bcc37a86e9133a261401c89a5176a32445be879f0bf60e941d38792807301cc03a807712f23a2c04286cb0d521aac25880390b26171c5be403980e6015401c801704ce04ba01cc07500ae00e409682689d1717345be4e89888a120a5f2c6770c9e07c46f048e992f22f944d0832b11d223645a48bc397861cc2474c8e912f12f964bc83d90e9e1a044bc83d911b20a84592897485432f6c3ff8bcd012a024418f8e4d17ca07c44c48241054214e2743c68116493a162b1898897cb2f6c3ff809501220c7c72681f1048209140de836b17ca25b2741c14108413a0605982f5019e25d273fc3a71cfb16cc39e4e7b9c122df2675cceb063530e62c982dd187139e60588c3905d200e273bc3930e752b9e1ec8ae69ceb12c42c74aaf8ce62aba739c27d083d39c635a86229cdf0e8c17a4e6d90a6023a735ce19084139a609685969ccf033c29c4e65888a1aa2490cab51241398e4ff8a2b187e2892730c2670d5d397e20387130ebd397633c8b24909f213c46e4e5b89ba05640304d2b8a4234aa72cc6771caf083c3274bb58d7e2ed272ac9790026004400a88908bf717ec2fa873c8bf723443c585fb0841394e16f82e119710a6e3a78b4502ca0a6c55d4e5185c20b7c48a82db05ba32ec222864d0caa393e33b8218804f009c01286288d87014c44e86c29ba337442c94e4d863e0c22725c90106120c2c0fc80db137d24065728a66878324041e04d879202361a2ffc9010bfd18fe480863e9aa724046a94cc19202330203dc90100f525964808964997f240465f478d92021e3203cc90100f100ee480803a80fb240403e403d920200f201fc901007d2456480891498b3240462c4b6392022d8a64dc90119351b7648086dc8b7724042dd4b0392022c0a571c90115c5018648080608da724043694e4982b2053c1c64c7d918e216439c8c99086a16b42d58c7c9c8f136c2304e459972391400e4cb9920232e2722c55b10d5390e26684b29c8305340974e3f850e09a271ec3251005229e00e8557114d2b4e4808cb912691d0e1d18742839307dc6b38642838707240e18ad29c77071417b4e39869e0c6a41dc83b161938de3878de29c6b19dc5ac4e338bc6153a718c4830aa90b0616081c9045538be1c888a89c5b176c3a84e2b8e4e10ba714c6e90e9d389e22586070c49389637386aa9c47175c3a84d9f8cf2367a710c58f0a0a1aa20b2c16302ca1d4270fc3190aa9387638d875e9c371cec70cc8c710550a5e15182969c2f068c1794297852e107a28cc51910b138562d2873c873f0e7c1798279083d384e2d58bf49c2319dc3274e0f8fa20742706c4ed0c81382e15c84169c130e8c1ec831f11b2237c3ff8bdb0f160bcc1848e07844638161d1841e95730c7c1e78ab882ef05dc0784e0391fa1cea700c2190ca937fe377879e82df0fac185816f0ea137f635f8d411bf7130c39c4df9813a04626fbc3af0f0620726fac433093937ce406830c875b1e0c40e83ac9ab3213445943d187a235626f8c3e7191d37be37387529bdb083c16582ba9bd708341fc831a9bd307341794de7839a0e7c1794de587d2324c3a74de384ca1aaa6f0c3d906112bd633381cb15ea1cc26efc18703020e326eec64d1bb719443838218989303940cf49058c0e18243ba4901920231242b189049bb32254416841e9baf042c0838177033d375636586a89ba721344624dd189fa165a6e7c17b033d307e0e68c1e9b9b017402d86e487830efc1e080609b9704942cb429d853a06a41294dc983ca18ca6e3c3a3066636e60e5889491e323c43104db587521b0439d4db38c1221626d6c59b0a6936ae0be80ec9b530c2c151830c9b3f08441aa82429b3b02d417a4d9587460cd444a4d8d8cce1cc26c3c013002a00ea6c1c5d916d1350e19d8d429aef1bec3274d6f8cd61cc26b6c5510a022daa60ec45d1839357e2ec874c9aab175c5324af395e60bd2696c1a504e609520d3c1a703a1205e40b88d906ea1a243a74bc7918a20cc2bf48199032234208bc117022603025cbc335172d2cee220846095b7111427d848091e32ba442546e1839608b22ffc6e1167516466b581cb132508c6118822d052e0b12112c60b10b106b619d83331475062e1b8818b13fa27245e381ad0ee227a41e982250b8e17342e889f113de164459f88d1118e1e2c68e89ad1a3217fa2c8c59b0b5627b429c854f0a6a1534053869501ca033407e812f1a4e164427d8b6a8bff363419389e4844b1dc44f483d3072627243a888d911ae237c43f8bd7118e1e2c59f873b0b3616ac2d086b313da27c44f58d1d135a14d429c8449018a033456d88f10bfe349c4fa87330cf608944f948f192ea23c432b866913e618cc22d845d10ce07740304adb935a166c29c80cd018a14d41e9897511e21b9c2ff8d2713ea1ba44fb8ab510ce1aac354825f15b5349e33a87328bff0c742ff84209a3b0cfc6cb42258c062c4c3218223044a107a680c5af1957)) (q (ReplayFast.packedGroup 6 0x199c4ed4e5b9506199c4f040398072396a1e0c039078117fe01c85fe998300e46604cbf807232fa009c0390025004601c8010802b00e400a4ccf8072333a62cc03918b12d8e01c8b62993700e464d4b8780722e1a36ec0390db916ee01c85ba960700e4581404580720112233c03908cd018601c80608da700e436943ad85060eb2758c659039a2c1c14182f29d5f00e403a8011002a004c01f86529d5b180c32c86209d5700e42dc85b500c13aa60678ea782a614e2087c797021e1e8a738c6051ce13a9619a8d9c91eb00e400a88f4989f00e42f285e7189d2ca601c8b290bd617a40084b29807217ac2f48013199e21da565cacf06192546148828f06052216065835b12a1220e2d58c06903700e400a8aca883b053c606427b814e03b20e4c32103f2197430181cb0c4a21ec4418885159e1f9459488090c8a0c2418681c904560bcc17b84ef02da09ec20e81430f3e206a751cbd910113a862da859684d31abc35482b304d13a7e01c8013002200544134e9d8f5a1ed274dc2b104d13a660fc86630c893a5e27d844509653a5600d84ad04d53a4e33c864e9d231c5c3af4c0d82fa3032747c66f0c9d3a363028bab0d6a301c3788623176a051c13f8ad70baa2aea744c1830a9d3a1637489f69d030cc44f24e798faa1f326fcc1f903fa073a6c8c5850afe05ac6fc44f589ea364272cc8d7158938fe1f183109803300439c4e2f8316279a6f5c73916962df26d5c55713d9361e6108b4b1ced35e62b189ea9aa7085c327475590b2235c3aa4d239802301a663ce77197b2d2c22a4caf8dd20152656cb1f10661d443a6857f054e13ac5ca4c398c0a32b2614c4cf09692ebe18f8bae984f374c39c4c1f9442072c4e64c1d863e0ccc4e54c198b32163c0a7812e981f016c2e24c0d815a04ba605c9e913ca26b44f38c0986520f3c6c74c05807200446c34bff8ace27125fec03900260054008887897f70adc03a4bf381d6153a03ac03900e92f961108be4800f0bbc0034ae786522b9a5f8c685195d2fb635c8c1e97cf00e40a5806097cb1d2c0c541c3804a070a5e9c2ef0315001e3a5800695eb0cec57a41978116065a5e8c9131a452eee1998e2e96cb1b6460e4b538a0a32f24d2c66b198d26863058bba9157197445549958e0e39624c2c70b0ca926061a78dea817f09dc05f497d855e35e24bcc4fb1d1106ce0d98e3e92eb02b46d5496d8072004c008801510c9228601c80130022005445049158072004400a8013122902564ef8211151101de01c8b5280eb004c6a9403980722612039c3e3061100e601c89950ade268433d807312f201d45b3897480eb15bc4d08039132a19ec5b2809517a2260461489a5074615bc4d0896d0072265433d8633037a225446c40738ade26844b68039132a19ec31981bd185226945e8898100ea01cc03b809511b21ffc4be8d8b13530e8c04b497d9d0a15bc4d08c0517fd025e18f82f2812b15bc4d0896d0eca26a404a80970072265433d87290dce2f444c08c210e9e25f41ec82e312f12e960c68ba497a31dc46134bcf816a0bda4b6c039132a1acc36b896d13492f361cc8e02933b02f419182f492db2f9c5f889a1130a25b44ce8039132a2f0e33f8988977f0f6407a8b7c974f174c5b44b158746234a559c481156526361cc873a93130dac399497187b239324b6cbf312e226144ce8bcd00ea01cc03b8c051b161dc44c08ac307460ccc46587ff1d0214e2498c93105e500e65f980390eca26a20f5c1b303d50ed61da874891d3099c35541a395d222ec39840938ffa0bca048c421084e0a6416140878c12068c311403991d2268401c8bec80af1bd43a782a3101100e602b88b3159e22d43fe807700ea01cc58a8d8b11d2268401c8981012602442b2855d179a26244c68bd1179e25e4043836512e2072c69e82f6810f025404980910212042c06b8e8118120c2a02bc07700ea01cc58a8d8b11d226842b9896d00ae1594398855d13122f3c4c64057962a23a44d080391302185c02b86570cce25c41b28087177d2c5647489a10072260458a8989012602442b98c0c962b23a460c89a0933b15c44b6499997ae2f4a495c019005524a65ec875291d300e43b8898091cb16ac39c403980722fcc607830517fa2fea444c27b0585021e043802c9013180c32142a1869a349a042c5a1180d01661a08d8c80ab0f64301865d03f23174321403980aa25e401c8971064e016446c8b491b1a1dac4d0405980aa2c544bc807500e601dc745808500b218145be899d0b8e163c2c984b11cf1016602a876b134225e401c8971064e199c02a8b1500ea01cc03b80591b16072c57a892b1c790166039807500ee3a2c404808480ab25e401c8971064e0f6420d874b012e025403a807300ee269402a80590d6a267415087290ee62f3433a899903f2222446c8e8b11022df4042898d0b8e163c744854c91132f6c6f0405980aa269401c897112f20f6420d888912ea01644ce88e50e9e235c463873b0726302a472c74b012e025437386e90e52266433a877280b301cc03a807712f226942fd8085007225c4444897500aa0f6415086a909622e9a02ac9a50c2e015c02c86e512f200e44b886b3111201544ba4889864e072c1d188d315850156039807500ee1acc2fd8055010920265be85c718710a8637386fb0e9e266446c86030cba) (q (ReplayFast.packedGroup 6 0x3ee47a74a9d923219ec54e4f1f9522284c5458c3f13c12a764538a9d12323c941e68f1f1f6e171c32b867d0cde3d927dbc8a71f562a7420c808318863e8c48c862d085210ac181814b0b2d3ebe68b8a969f2b15347a74e639446398c4e64a9d923219ec7d18fab1e4a3e547cf8a9c9f2b2a747d58fa31e4a0fe47d78f951f6d1336266844308bd3e562a78f950a993ee668c89589f6f30145b585549f5f3eac64f854c914f3e8c48c8f25114e11747828fab02963e8c1fe89190c5a3c9405882ed077610ac18148a787fe229a480ca0712022752453cfab1e3e17942f080150022229a7d1cfab1f46104420a808318863ebc3a48597029a0b9c0974fb599b61cc27d9c377144d3ebe48c867b1f5d3ec650e800713dd3ebe7d187729f5b2f644d04fa38eb63e8a7d5c08118863d727d4c39106ed3e9e0c58a2a9f4b020c2074fa39e4a3c7e2c9858f01623e8248cc91910db0e1c782485f8b8e177c76d801517fa21b478f885e9f43310c221807c983f307c4f34f9f87f23e62742ce8513e93e7650a832513f93c7e30286b51e3d3e6e2b78a469f33177c00a801119713e5e2a7854d180a3e560748479007d3e4e5108a35150a27644de8f719ee211527c8cf870b293e3e22084809f1b2a447c5c6e915153e265238a650ac226f248cc9191e0a05fc7c3c14b0a71259665c8964923324641e383870b2d2aa65548a11063e28ea554ca9f15513e165308f798aca2a5a79ccf5f1ef61d4446c8b490e623ce248cc3c71eba3de2232c597002a004448c84649f0739043a44f79878e3de42cb414b8152052a7c0c18b1436159c4d84f7f8aca297a7beca4b0ad2296a7bdccb115313de623181ef00322462792c2e91e493dde43f86209eeb28d41d189f29ee72a144fe8a1513c62a3451f8cb506420e8c4544f5b95022a5c547875116c239c2792cf251ed63d6c0094f6b830e05fc2c94f5b9ece3d6c03f80171ed53dc66838d1c9edf293c7b6c57113893dae29c814b1e093d6e1748f5a9ed3276453e8a7f141638a45ec8c3e9ecf0ae415886aa9ecb3d8c3a888d916923cec4ef8be5144d3d8e4f18a9713fa0cec4f18a8d152e2b4450a4f61902a2db279bcf37152d3d7e43d8ae9163e22ec3a88731152d3d6e00d845f00ba13347ad8f5d830e05fc2ca4f5b802e04bc2cb414b829604ba7acc67f1eaf062c7aaca190ab628727a9c9ef0ab627aa7a8c18b14513d3e55180209e9b156c5354f458316289a792cf2505d2020400b8dd1025e052c29c4f2580363c943168f4509422a6a06ac1070212054406a46438c16190a7a5ca23146e27d46de89be9e8b0ba404180811e8a0b9420c4f459e4a18b417480810036005c7a2812f00ba2a6a7a4c57313893d1e2d58a569e8b17942ca4f4393c62a4c54c8a8514de2a3450a89c717e207e406d832d159621ea7a0c87f17ae3cfc6258f3c9e7f29fc5328a7d148e11c44d04f3d8c4a2fc44fb81cb13b93cee66c87309e732a3c5408c3915293cde5478a8115122a547148b6117e13cd6799874e8d171a2c5474f3394fe1ba453e4f3183f230b20e4ca8312c6268c54589e1142607244fd4f2f953217445364f2d8ba22992795c5d114cd3c9e7938a6e9e53293c536856113893c9e5288561138d3c9600d84629897312c53f860b14f93c8e2e88a6a9e43362454b4f1f8ea22d843104f1d8ace26f278dcac31e331ce42d58a2e9e2f134c22f4f1580c212a465f4f1382fa02b407843c980ba017c1e44f11821631fc023422d83960ccc1164b1d8cb2202458e87309e1f0f7c1f08aba9e1b07941ac83029e1707dc784c6ed0c853b6e0098eda9e0f0b5c33b82449e0b374462185969e071bfc3808c049e031c2c3af4dad889236b277fc2df05c200fa77ecaab019e14e426c8c5907823bee0f083029df315342a7847f01ca301277bcaab14093bd6339864e99df044c6774ec9856a086218cc2e705ca3912075c0eb042b17ac2f48757122a0b9c10b82e51d961952075c2e7042a1d7c07582e51d96155210ac40b081a1d6410a8c9f122a01f476483190ca93bce1cc898d1de320641bb4eef81ce0d4418d4eed832a0e8c0484eeb8a7623e40154ee9841a0c6a764c01508f23b22773c0e3063538463818e109dcb12c43544ecb88fa00fa075c0eb1d953b8e76e803a8adb15b42b489b49dc30e8c2104edf86a6011c0814edd88fa195276dc011002a21d276cc0e90aa93b5e387870d18093b56382870718093b4e3e88796993f11f423f8011007d085610a80130e2a327a00ec0150022004c00e4d69967e0ddc2cd8d689d7f0e4c6c78ebf10553b4622e85349d9f291c5278bab14953b364638c749d971c5438b8c049d93333c2aa4ec7880a1d7a762c701059a1ca2437c86f0c013b0e17082df10e937fe3788dfe9cf31c9c38f829287770ef41dd80609c0b14e429a815509b601826d2c5930b1e0494254806084470e8c14b841f05e60e7c11182031cf2074213ec3a3105a232c46c8e0508422b0c5cc827d053605046d24b5196a20bca1a1c34313660cac4d7434386860cc45004ec196462422616c6e9185a2eda6d0cda106e93afe4638b1a9d7b098c0094ebb916a1cc275cc3b3076201821dcc3b91d6f0edc0304eb5892e2b6257cc60517561ad457c4cfb8c9e33ec3284b958e9e2d145ca4e73850639ca759ceb313b2198453e4eb38cb2) (ReplayFast.packedGroup 6 0xaae158867b062e0ac43408419078e328c755831705623284171885f16a61d94155841705aa0cc2155c681055610641984ca185620f1c26c83f089f31534650855088330b7420c43f18cf61182158cd63062e217c5a983f10c5a0f1c27c85bb076e0ac400a84431ae23c42158c2b105560a4a788c59907120dfc73c44f987e20f1c26c83171ac6110c220885f16a6116c27c85c5024a16643b983f31dab00546b8c5df1e9d13e62038d71002a13e42cc814f0b89217e22186af1ece2ad41c48599030e3f021f8cd6308860c5c1e38ca31d563a6c6b18ca3078e3aac22084430036006418b84490cae2d4c7888ed50d060b4c7ab8f4f1d560ec41f883f3079a16dc79b8c4b05ba217c2cc8389052606f468b8f5f11b21d3c7998e850c4a2ba445d8731064a3d962b78a029ebf21fc5a486250e623d66505832513e53d5e1e38ca31ac60c5c22184410b6e3c443b94ed5878e328c2db83171ac6110c2208b531e22006c26c867705c61dcc1f982191daa3d3a788c7251ae13a6e13086ae9ae3101c20480150bca1c242834d63862e2c847a74ca18bbe30125a9c1871d352c8617582e919711d766b18a6488330ba40f6437d8bc21532198c38506fa0a4a18bc3c709b20cc431683171ece1d745a98f110cfe2a6c7558ca10832104c5908f56994319fc7b38fbf05b632846b88f3505ce209c0038d8a96a7006c2ac8b53030e0052788c3c70eba0c5c7b38f5f1d563c440c3878d194214147cc85f29e231d7418b83311ece0f1c57b85331d563c4420c818302f219f4023810312b13c467b38fbf19423ee248ccbb914391d7618b8331078e1d7433d89189b573eec7de8bf48ebb16243ae86a89b13289c5fa89f8923324647a74d6f865e2b42590c2df05c201e248cc3171ece0f1c2ac8af71d56153c0c180af194200ea2acc0190962246218bc3310cf60c5a232c571136d10b62b18a18885729842b389c6862f3d3c198831708ca061c1e3862d0bbe005415882ab085616ec3a38292885736242168331079a10ac33e8b2088570f1c198831708b613642e2815902ae3624316830308561dca216cd8906620c5c22d844108ca19cc2168559030e0b6c45385f2885b061c2ef8077002a0ae432a431788ca061c1e383311ebe14cc6c48d6f0ce20c5c2f98f5905b6229a18bc1870bbe120c2a883170a2210441b4842d1e2135be7a78d891b560f1c7af85b7066235bc2324f25956225626b7c187079a19f43b98b211ade0b8416f807b083136ae33783309b131d6c2324d6f9f3e0fe42ef801288cb0f1c7b284648ab33d146c485591f62001c6d54559943628642ac8a1c914f02047d144659e4a0f1c19883cd0cfa19bc33d8b2105c2119416f88a69643062c5128a23144e273451589e714321ba419d874f164235ba792c3c706623d7c792862d1d5616dc2dc87691d36103c04182b10556310c1498599078a0b840974f2588163c927afcaf7078d3c9679a8f24914f3e842cc4331878e0cc47b581870b12229c7af8ab51f83141400a4fbf85ca3efa650c25f1942004a7dfc2e700f13ef640c83749f770e641c989e89f57284c5458a9515a227827cbca21167e28d2214cbdb16921cc44ef8a8915ca284220acb3b0a990cc67cb8f6b030e0cc421485f301061dc420a4429878e136459d83310aa23e5c3b8831708210cc67a7865708920f347cb83c7194616dc7b585c709b2061c2ef80771daa3ce418e8f3718961dcc755853308c21a0c00d80151f3e0ac4214842d1cf206f40f0823b02160cc276acb3b0aa23b5432a486d831628945108a290d6a21b27d1c08308313e5e3ad8f6a9f0f313c49ac0150026004449a4f6b878e3d7c7b2c019088624627afc3c71ebb13642304f3585ca0b9c03e4f259d36310c00889189d3702040bf8c430b31328e1e384d903dd2466232859890db312c39c88cb118a21fc58f8f7b0c423cd2232c14f02fe04ba1e3cf2510da0f1c6518f6708ca116c7b58e9b123201f47ae4e9b870e164a232ce9b030e0f1c4368ca31ece246479284cd08ca141400a8f5d90d619ec70b4e9b90da328c3168e750b1e12a454d4ca3878e21b4492859707121aba43cc32b0e61119635683890b2d0f1e1e3846508b63c947b5886d1ece21e45a9801110d63a7c651841910ea0b6c6c58e170cfe001a70bc0111c2d328e2328f6b10da0f1c792845b0eb621e67b383cd0b26163c651810d025e12bc413805b029a3a6c3a486ab10f21b9c3ac841910ea0b6c6c58b6d102a39a646b874e88cb21b47b38f251cd2061c5a9801508c939a64368f251cea1192651cca3002111962668e6908bd0f1e2328f2510da0f1c7b58f5d00223e1c6e84f5d9e4a21b47b589250b2e04bc02d826892433e1c2c9446590da0ae449088a686630cc446c875108c90cc643f8b490c4a1cc45058331137911965428f9d1ebe18921e3c3c71eba229c2328b530b1d11961e384649cd3017c13448a785721aa2436c86d114d385e2b78876953b2bac7d0858e9233004427e8e688447385c11148a79f463eac48c8f25114e2a7422d8f650ce23e5c20c808300f6310c2418f910be614e405385509f2f0fe416d8f591f323e5a7dccf971e9d3d9648c8a9d08b6229c7d58f25079a195c33e866f1f72106403d8fbb0b8e0b847b24fbb9f5610640418c431f213ee67d18fab1e4a3edc7cf8f4e9f6f))))) (q (q (q (ReplayFast.packedGroup 6 0xe0e5ff8a5e859316ac50242c79d720b1c0304149a026110c16481490cf60e0c32581ee92530c4c0c588d910fe358a42fc34b1f460b6c11a4383a026110c71082c910bd08d61a582351e8223641894331944a400c51042c982921dac0a4867b0592404c22187651c4219d434085c70892230c19882e306e2195c7b48fe905ba195c7b48c4b03923cf443d8ae90b562c7c4668c0720450cc63b881488593404c2218597024a115c030814905c6002c3b28e210cea1a0433d84410892195c164877106622a647a18e671ee50b2627c82c904b20e0c20c829286630dc433a86810cf6171c32b82dd059f3da40e48f4111b21d3481190291f1508d65488a4f151629b465086e912522fba0a4d0130292110c2c74149a026110c00c82350292165c0058f828293105c0a4426d866228820a4c4490556404c11a8443001638842cb80191c8232cc0a4826d059e1dca1a5ca2b153240641c98a3e859f171c715831d0cae0b3c33b8faf1ae2289c54a8a8f1502277c5b086b50696316c76089f89ae33ebc18e8c3906963dea167c6570d060b5c217831d069e3ebc61c8b6084db116c00d80190886165c659805b04da05240058e410b8e35c400a82cf1f0a32145138a9514ba28ec2d58cbc86273f8c3a642cf8cfa19bc167842f0e360aec189821c846b404c2218597046a0e0c3a44eb793da072c4e94b898e92115c75b4235882e08d2163c259058d08d680984431c42002c2cb82350886408211ac2350cee19bc39381250cae0b745c44ed594220f6451d4d7f946a2df45054b898b8e11246bf84b908ae3e141718ed51236257c4cf89f9152a2a3c5408a4d14ba277c50881cb0c0a0c847388f5b171221ec1f583a907562c7c3c98dff0e993b5679d88b510fa3b547be860518b6403c3124ed5948e158c52b4d7f803607b4030829304b23b5211ac125046a1dcc6bf8eb8a057083415d44599d721dca11ac7270e360aac22c8d71002a08d40308d7f88ae35fc3b950299d0a1ba454583a3146d3e2e8018f8a9aff35fc644502793e627ec80189f6846b096411a829288b31a0c31684591ae2018400a82591cf12a9e553902586560cbc4e7502394722df45074e21801638847e38014a0430e0c2cb501f87161aba80ece3d112140163cf8c990f2521d617582e3070221dc43a8cd9200a1aaa103c2070575406e4ed86e913b940665428a9320062a6280bca8f152a400c5405015941e0f6451c501388c60ba423182eb1c89404619d8c2ea01f1ad45a9500d8a02141432a4235846a0aea5a9cb5313c1402e51b83d9141940263d086989ed3282c51a83d91ed1401e51a86b5147140163738c2ea0072fc455b8baaa003015c56c4caf94ce27545188a69195e281a7f4ca5913a628bc52d8caf140917be04185ee9f473fa448c8fa319521ba47954fe99eae236446f887f17ae1e2c7318fe917e2282c1f18f689f733ee47828c430a0702040a5446388c6140c492846109b23efa09ac135167d140e33d85029ffb28dc1e78a0c88c7118c57b84cd0c5a2a6c325c05d0c9531ae6358a430ac6294a7cbc5ab1515192e2cb800b186d140e7cb85030ce6192c800864b1f2e140c3398ffb05c20b7c569464b8a060aac7a7837d0c9631b2281c5031f2e19f47fe9001944e062c1708fff85be21da65eccbd167d3ff67a78e531ff7062c7b54ff9916a231c7f94ff7967e2d2c61045038556140c7a74ff58ed228ea628c1f918a13fce39e8fbb13ce2e6450b450386fa31b428184829fe33eec7e689e69eaf3c7c5ec8f569fdf289c54789df151228443748fed987e2f645624c858aca32127f5ca2513ba30ec5074fe9944a2a4451c89dd1a3a27027f3ca1907a628b27f2c56514b13f8e3a88c539fc6314a03ac075180a0c6a7f1c6e91fb53f862a78fdf8a02120a056c0ad007535ce6b98a2a9fbb28a42d58a1a9fb7288c1e98a369fb30f6450b4f239e462a5a289c51314c1385e2f18f4e9773004470b886a92332ee461089189faf1c6c7d84fd5829230da710c4af1c410b1e163829298770cbc61d4e39807600f471c4fd393fa0cdc51f4fd182d2046a7e7c37906ee0a7c12a4fcd8746285a7e5cb1111dd04061b78100920328745038a31079e24027e4ced3039d2bce57987309f8f1aa415986ae9f8b0c9419e89ae9f87288c5f58a0c9f8304a403c485f90be3c1479c853898c3285c1ec89fe8853318465b842911b13efe7dc85389f7b0e641bc4ebd9d7a1aaa7d8c11f02523ec40304bb9947e2ee45184fb98b1e3ce42cb4fb19ab601e27d5c3cf14253e8e5348c5316ad3e7e1f18a049e7306040a54b61944e2a045478a9514221ad45f58b6118b530e679c87311e2222d443e8c389f2f328c492846108c6017475080b1816232ca7c3c9c30ace297254fca9f155227927bdc18b144e3dae2b78a189e2328a41f18a1298733c441f18c3882ef042c1708177020d3d7e5428a9315323dec55b8c069eaf28a45458a9114263cde3748ac4987330e45104f119e22282a61ccc3914493c465078ccb18b5358e5108a25183e18143124ca3924a118426c858e994328a41e98a3c98a728941e98a3896a7072c4fd45e78bca179c7c3492194522a544f08a13147a0cbc1e78faa90bf163c49080811885105e2f08f4e878f31b47a74331879e28d218bcf970e7a301c62942b1945228f44fd8dbd1389) (ReplayFast.packedGroup 6 0xc9450143e193da0c9450241bf90ce18ac0df86c907c2200c31b81e703be09a42588ec290072a64515867d0d9218ac4fe83990c6e2a5c4f189fd0676195c0de880287c306fc36488670c560f8431b81e703be09a4258881710bb0b8443b48178c560f840df86c90c6e079c43381df0cfa0b6c13484b1102e21d44328c3b05c22172432c2e110c921d617088909087034465b481785c2209a1f0c8670cfa0f847a247b7849238921f0c8670cfa3fea1efc39906e9074e2b48a1a837f21d4433867d0cae074c51582db151a2a4c3058a5113c62a5c4b38923134e3c8450a8541065e07e4568873107c20f7c1e788b5117622cc11287e311162b3c3218e99061a1bac23680a31e1e01c43d187790ff21edc128879d037e037c1628d4e83a721d4433867d0cae074c16d8f5683a721d4433867d0c56185c32b82db03a517be4218d9883a73fbc0e98731068a16c41978cc88b63280c2b48ef683a70bbc45a88bb11662d24463881511162c7c5678e63123225b44cb895714922a1c506832f07c605bc56283091b3637fc0f987cd03a616c440b873a8b632a1c4598b1f141a2b144ab899712320cbc567816f1bfe1fc437888b5102a231c1f18d9b122622ec3f18393073a0b1447a8793134a17bc2d889bf0b36399c52c496d95363faa315c62b03dd24664ed89dd1e6e272a47ac99712ae244c5438a0d0d7605bc5628dff0f2521d632b88670cfa3e9c7a28e2f10ea10f43984875831622ec4458a1914462734512833b0dd226846178bef08d2171c2a68a1c90cf1c7c24145ef916a22ec463888b0e723c7a2c5ced5152d0876755859283bb0b740a486370b1619f46b8867d115e06f424186570516077417582e3043a206c2f785e71c3a06043ab8769057621d41b788a11b162ff462783a310cd17be1e68407081217ba40dc919158d17be72a896d11ea35bc40d458b8906052431b82dd0cfa35c433e81dd0b160bac17183cd0eb6101c20485ef002a0e1c255c4ab0b31162e2f3858b1c39385e33e871b115e1aaa433c07d00f201ec4338075203936e60fc8c3f15e2378243ac1e9051622bc2f382e3025621d25b9cb730e9d32de755853c9773166c24a858e96773aac29a4875843a0aec00a4483829219f459d848305ba30e46578edb025621d417485e70c6d21d61e684031ec5120e59d8caf1872120c43a8a4d1222178c7a645e7915e179c0f4487589062cec33e865705ba385c61c8caf10ea099c00a8bb890eb171c56a86ab0dce32dc6ef82e910e932de2e380130022362c808885c89072cec33e814909060b7431b88af15aa32dc6b8c2e903d132de0ee82eb10ed244600888f489070b7459d8aa30cfa05244888c3915aa120c2a64caf8e02378a629c015180a38c261cc4af0dfe1aa2607c2db14212ffe1d4873c96773ebc59d8f4e97971bd43cf4b3b965e052459d8b719556256259dc2e30a8219f432b8b3b12be267c54489df149a2a3c4fc8a110c160c840fc8c3f185a221c44685d30baa2164406830d0612028c1f487a30f6e15c406f4b3b8cfa195c59d8b618ade292259dc2e31e7622ec4458cc906622a6e2b78c3f140525563cf87f1058924a60e081f50f392466255807c90db12ac00a485f80be303a316c77d0fd517be448886510ee35bc42e45e7851a0e32137ca8913422a3a0a4c1ef0cea052211ac015025616620a4c23502921364137834b96763e52137c66f03df09bc0a484d9069607ba2c4ca3b074627e2231ccb71ae50fc65128a2b1446285c5cf89fe8203011c080434b8c5a09bc11a814909b22a6c220854d18d50b3e4e981f914090aae4fb8b99147109be11a82ab1c3a09bc11a814909b219ec59d854d07e200643408047124a16dc29985b90b36112432b85990b120b3c606812f02ea040c3b8834b1f460b6c4368c5308c50b3e023837105c604ac7898771033e040c16e8f431ed232bc2e882ce8b1309bc33d892512c113e63018b7088c73d447d38ff31696246222ccfab1451106637e8ab484df09bc15582351c391056305864484df052411a84d91e9e09bc20a43318ade292a176c6b5146909be7a781490b6e3aac11a84d90c5a116c23182c70b3204b416a825d04de1dca16ac03f0076154a163c9790a9909be16a8eb90525096675c838c846b0bb40a4858b0b12171c26c859b0556112432b867b0d0219d41f88b3b03de011c00c85b90a663aac2db8765046a178c27c8cd31f8e096413782db0ee203b46e78bca84df3d7c3b8892884b30dc4171825905ba10640e4838d058e3dcc1c78f690e7a400c81388cb13ba283c1908db8846b0524176867b09b207bc2db8eab0a6616e41f8801b00321a0402386750b8e112432b85ef17fe1164137823505b625543b88dcf0206217a11ac23503da062c16a82931ea20e3c19844598b8e166c1b882e305ba3d7c3b882ce86fb28644e88a491406314451642ed965e11640a485b71d5614cc2f3845b17fe110400d80190b8e13642248f4f06fa0bb416d86571f5e2d8461c831d1ae219dc6e3ccc9065e3d926b8c68303c20c0c1c783bb0626235c463856f1d9d0bb679282ec9ac727e454a8a270732405a22cc2ab0292162c75584d90b6e179c2208f4f06fa192c12c8459071932ce6e388ca97ff05242c489608bcf118c17482eb197201ec2f389648293404c22181490b1d192e2ef85e30029)) (q (ReplayFast.packedGroup 6 0x231c40a8207050e2ed47308d010f361e0c3f785ef13f214f41f880d1025e3ffa2f7c7bf16da0f7c39680a502361494035800d04a90d2e5f58a1105ce0b944b08876840f21f44638bb5040d00a651386570b363aac2dc86cf05a605241a588d911ae2f5c463812f1b120b84014434b8d9e1d345f586e71422356c1738877096232fa137c657165e01d454481bf1502180c1a588d917ae21fc143826f05d60ba443b434b80ea2cbc054874d0dce0bac1748e2b10ee1b3c64d84b11d56372a03ac1bf00ea3e6a137c4b1025e04942dc859680eb15bc59780a91b16195c527834b143217bc4f5807511b2235c5a488c70e622fdc4c68f4f12b20cdc40185e30d66039c5168ad313023e6203ac9eb143229244c1894311fe1a145b4875117d609bc1e68fe714062fdc1a78f4f12b2177c2f18075041a3bba2f7ca191492180c2f788d917d60b6c50145ef90fe0a1c5b8434b949e2924054865705ba27ac2f788b51166231c5638b1f1b6a32641a545ef8e620b8c401434b91fe260c3c9894316d21d343a886f50f3e0fac1718a0284df0e6445a88b3118e1ff440a8ac7163e2fd473087511b3233cc3f4814502760be4131c1c51f9d081e7308c68815306fc32b85790152257c4cf8a891502293454a8603040e2a3c35a86e904c627e41a58a271ac62634227844b119623344628bd711322c7c13786970e9e13b42f7849c86972a3c3728a890dd2180c526899f12be246c1b88e7d110e235c1378bb70e9e13b4151817100e21e7c3f7834a8dcb2fb455b8db486971ad414e8af90d320eac44b879310fe2ed2131ca890dd22a542e382dd144e16c446b8ac5181d081e0548a950b8e362c4328d4f13f20d2c51386e51d56087473a858f021a12a42578061023e048c48888770e020b34131820715a60f343598ef28dcb289c4fc8a8904e21b3c37285f5118a204c1cc8a4d0ae218641f18b910f6e0f7a372c5d313f2289c4cf895f1236171c6c4859b0b5a164c63486e5021a3d8446b434b93f22a544cf895f1236171c6b886cf05a605241718c1506960e3c1d88a3b0b162aa43c3827c9a9f21942e381bf1bf63aac73a858f194612a46a74dfb90ca1b3c03d4bcb8b5a1afc39c4553981a25e42a9486581523372372c5d30baa3404634879317961d3a1a5c2eb04be21da0f7cdfb0b3102a60df8f9b1b76321405485c7037e21941a58e5503de136c372434b837e171c02f834b0b8e395632b8b7117ed219662588b510fa0a1c32b8865116a195c73e88b5118e289472a8e618d820e6c39d4e558cae22cc58f88bb111622d4463899b12b6245c5438a25158e015c2e985d51a022b62432c8b3163e22ec44588b5118e39f44cd895b122e2a1c56380571cc23aac43289f71b6a3952432c53d019e2192730c8b51cfa0b747304e7d918e21f42e386b50b62009c37486ef132e255c7468a489cc309c44598b1f1176222c45a88c71336256c48b8a8713ee2b1c02b8e558ba617548024865949615d44e0407d80fa12d2054c71f015205242e38c851d5608742c784a910c938966da879295a730e456980129793158c50d4ad38e023af2054c1bf1f3602a46dd412f8962111c5e48cbe8153171c5698c85029238942c9812f015214f2097c5931cea016c02f8fd7025d38962e38ad3190a09c432b859b00f62fdc45a88bb1166231c4458b1f0e7a1ce435f85d30baa38945fa839d13ea25cc47789332001389647b89e7127625ec7128a2297ef1cc47db881680f705245b8402983c22fdc12f807b0051097e0ea825f0525390625888b892c312c44b048a194462cfc51b482794322cfc5164029904e01e403e8029007a2cfc11e835911412b4e38f82e90b8e30541758ad29c4b3264800416382c61802429c8531c4938c65448a8f0dd2267c48d84e70e9a2f641374e2b85d23b9443b44738de611cc3204e259576023c0c686009bf7398409688769b4b22ac55b8bfc9b1706fc3414d719d5636926b7c0d10a71359e2b989be9a9f210c0304d098ae626c265bc08b011a10921e0c3c10e9131a66808cf290a321440474c3b9ace1d3c14c82a304552ff636083a50e752fa620d87729013174c2ea8abb15ae16bc1d3873c83ef07dc37a88089773131c3104ad1917e1e2c45a88c7074e3a0c39e4ac7918e21f435f8dfb1d59137e25484de95370eac73e42878cae11245f481ee83d70a1c0f5496d89d237d2273c74d11ae1e8446388d910fe348c7388bf117562bec261827f028e139c6848df49233052429a48f5839639c22d8c7a1118e301c5dc8afa8adb1c7c0f745698ada31a2241ca230dd22892214ca2f0ad228b21f8c0c90a7906fe0df8fae82cf3ea45d7816701422afa1a2c89911b506fe0df862b0dae120c47a83450c6e079c0ef85bb04d2369c25483c0868b0d1447a81bf0dae120c3b7867d1512289c4ef8a3b151e0f4c71488d917b631446074345837e1b5c24188f50ede19f4315865705b60fc45b08feb0dd210a41a290250b610fc67318bd907e123d60df86d709061dbc33e862b0cae23d40c588f7127625ec5138a2313ce273450c8a2519b63ed4374860b116a22ec4598c2f0ffa222c2ea85d3134225347858abb08da1de431b81bd109a027c17b48f58dae385c31b489181960c0a0e9c1d3143121d600787c690cf14d4642414f829e1662432cbe70a79205e2b7880393d6) (ReplayFast.packedGroup 6 0x1d9446180a980521d94340867b015228a452784c314da11c4541860313c2062c16d862d142502a601487650d02011c33d86ed09861c9c0548a211e5a062c7c982db02ed02a63408f55008e062c16d81770ac20f1c4e88a2d01523dc44da456193aa28c450389b91a3a201462843c7878e157c4d543c788e2180c2b083c682ef033c1b181768e4f1dc4014472597ba0c3a1e3c9b3078e26ba376c4c318d518b65bb8bd91d31130e261854e89f3006407644df9f3e286a261c54d12f21012255ce8513f9128652586e914a110767998a84881f0c844fc44058b1e10742cc4389872639dc1e78ef085771fac69641dd81023e920edc14d00c1060e2618bb882f327cc30189f482cf12bc45c407b82f2060c084402980f6059c014876303b9059e014841702cd043e0878a8882cf076c66e80290ec6076c0148167080a2844544807b0c560aec547860b144e293433e89df0ed20e2451d8a6b08e20f1a202c4051c3a10344884405881638721c4c1db144e2a54014876914760e4c38d8167151201ec31582bb151e182c33e89df0cae31b41e681d51232166c488840b14223144403880b118e2054445873f06ea1a245f1416780521c24041808103b62a2403d862b05762a3c3058a27149a19f44ef87691476059c5358471071228441e3cc5115e23a621c4c0811c3a07542dc8f35186e12aa0b3c16718d90aee36486370576385a0edc0290ec601ec0ed81dd8e3e07720edc02903b61784551437f94b23e5c45041db80521d8c01481db1c390aee0f38b3a83df0b3c1848a04829f1bf4364814e83b732146dd807b0c5607542cd8b7100521da47fc8bf683ab164c0a5c53d02fe052a0b3cfb7081d05866378592829f3d9c35581b30c6d01ee01487630052105c0148769005201ec70e412f895e04bc0a78ac8810f12bc3c3407b8e3e00a403d8087080e102448883cd080a2a545408a8902ce2a3c0f78a6b080e1024488871f02ce2a3c35a84e1079a10140b08aeb0b26163c40d812506fe0e2425080611cf2076c0ea89f90b12277c55488a882c31ad4301859b180e309c46588d10a3a1ffc5ed878b02c107be2708a890cae2934163859b180e232c468887f0ffe2f6c3c58bf10896058616e8a3b1422267c48d89f90b122aa461e8e4d08420bd404d8161157d059e2578c1503dd021e014876300521da4043412f993630e2043c07b010e3372087cc511421021e014871b078e04bc32b807b152a2a045138a3b07262eac465887f11a21e2c462881317ae2f6c3ff88c72006112454483cd0576021c4ef88d513f22aac4e1833f1b1d021e5358657152a39c422486b5149a11c45f7844f08962d6c37686eb010e14d41e68a27152a0e4c4cf895f12363aac13884df1422059c1bb8df90fa2043a26fc221079a289c4cf895f12360c1410087d9021e3eca15dc0290eb60f3451d8a95144e2a7c4fc8aab1386363c1948c0e825f00a403d8a8f0dfa2a245408935110e04bc2f0875b189e29ac3938657149a11c45ad81f10576096c7558826825f00a403d8a8f183601ec54a8a3b151e1c7c0148a81126a04bc44381490e4a1bf454484df151e15647558d5b10ee29ac0a486030cae293423884f916b60a945568a2713f20f34547895f1236166c75585591b1236ac1388d5b10ee232c0d480990e5a095428e862c825f221c0a480290dfa01ec5138a891502180c32b8c6d079a24645698a9f13f2210c097885c953f20ac4038dbd138634642a78a1101ae2eba49aca27152a28ec4638b3f0b36209a03dc0290ed201ea433c33b121110162028e1c80f700a420b871f029201ec43342c7858e163a03dcc850e3600a43b1807b126a3d3c755859b00522bbc6368ec7079a101c16e8c5309c209c432b8a9f0e6222d445988bf10fa231c567878b17222e946038a35173227ca5d2cc1714252e466258a7f150e2a444fb899b12b6245c51c8a4b141e3b845da8e4d03fe2e9248cc5e11d1101ee014841700f5209e38f891880f73214413871f00f5209e01487630e3e052449a8bf7116a231c41385351efe0c5c7ee8f4717221ad44fb8e1314b5209e463859b104d2fde32b8bf6926b1c7c49a4b919f761cea49ac0290ed200a420b89350e4a32140a480290dfa2e4426fce750b26137c66a4b918cae00a45c88763126a166c5fb88b5118e209e2b7882699ab3ec4637c14b0a7924d60148c85082e1bf46b88e5f04c21ab460d84af0812314c49a4c69896238825c8c71f00f63212421c05b1085209e4138a4e965f29b450e8d8f14612c8e070803a95f32ef471449618a7214d46d78f0492a3279c19e89b090cb0abc0db821e90072f5c5db47b7819631ba3c3c8b91ae117be4a88eaa8adb0c941854537936226cc59f89c4805300a47d744e7813e030212ec59b0a6d076e12e81db1cf10fc63128b23012d0d2e64d870119a900a60148b2f0b6e15b429a426f8fce0a72103c2e505ce38e20dfc391066e107a054c5d1148501d631284c50d8900a60df86570af202a40148075150238c454a4075837e3e6c6dd8b610af2195c0548029040e01d446c887f17ae0cc45f88485134105060a08090840f23fc4c18a4b0dd21d342738fac80eb1d34374833080533d3c03a826f144e195c6c58a4d01522a5454481bf1502180c56e899f12be246c59785270d0a15e42a080290696236446b887f17ae))) (q (q (ReplayFast.packedGroup 6 0x19445c186e703e2165c24a8d3b18ee144c3a688d911ae2f6c46387a1059233c40e1884299e327ec4b88a3c855b19d45fd8675196e00641564cb78a02141432645f38bc631aa156c5f31d962b2a01fc70f04ca1ac417584b1007d0aa615682a90c9d0ace15782b30c9d32be13086cf0d55144e5498a850c0a144a63bc6750e3218c25e2c4ff09f62f12164ca0114260b247214467959601dc233864e97f70bac01e43458d2e0d143a7403d807a00fc3284b838ed6217c1bf86750ca219343838bfb04d604ac16e8ca50719245e174837f122e31aa560c47b15812e0623f854c959719445fd864c922f0bac765854c910713fc27d864c903724d467844a189422922393c60b0d311bb65c18a470e4e29f2325c75116961cea176cccb202a0f641764561808a091a147c635051e18c226fc31f1be50e0e17582e900f108d603f808104690dfe3b2877100dd02f605e82f8856f0adc358437d922e256c4cd8ad8841b243c4a9899315b107261b38c7e81b70b34106824480df01bc37685c70ed6036c74181c883df2f7465441c9918632a446c88d717b6231c1be81c906fe2a2a0e4cca911b22f6c2b184df145e274c502832703dd036e16d806f0dda171c0e4876b01b60afc7a88fa7031638bc70e89cd13fe382465442bf8d02262206dc42b01b632a446b88df118e1e2c7f985ab1c61072673e806f18d6011c7108f80838716ac441406f85ba230c232806f1d0631ac17181c90386296452d89d3140a29044f686631879072651b8a01145a273c51c89e90dd2182c331832103f22f8c6fd888d0b8e203415f41c39d061dac03782e3038616ac0e485c71cd2236446b8bd7118e0aac5cc8e4313ea27244f58663187d0726741876b00de31ac17181c30b56011c163854d0a9e217c4bc80d701ca16640928c77033e018408584dd09b20c740e48c4b1cf23b0c68388c513ea2b2c4e441c98cf618c20e1ca8b147a278452786631c3101be7418c6b0c961dac0e1838305c601bc4818987128e28bc52b89b7140a27b475b8e2b07b2365413e406f98d6192c3b582e30706206c4a48f1d1af2159c1d1806f137e36044da41c38ed631ac3258e83008e0dc417181c91d82171c2ef85e30ac20c740e18a2f13a6281473d89ec8ac31ccc2b0871f195d146665c80e10aa1070e69885ab1d860f645be8deb11b2235c46f887f17ae231c3c58b991cfe32dc49989f5139227cc0bc89eb17021afc28c8e99161211b40e14ec38b56282c4e589e51c86072c58a4ec198d60b1c2a6854f10be25e40728f030b32049478a41c994be2a0c527845103913af635a89f69d2b0f6418f889a9a0f0e8c1ec831f1aea231c3fe88591a0e1cf2441c2ab11063a3673c8a349d071a044c484649cfb0d546dc4e798e722e6415586b513e539a672f900b0ea1362e1d180f488cb11945208567136911962b184648c97362c36484cd195e407c2cc85970c962bda72fcc71204539565b186309c87284c5cc89e49c730c2c67f8fd89c63137c51789b713da36f450d4e2b945e26dc1948a04848719fc1b082429c430b6c073835701ab0b9c06a4e1d8316285a70cca9113f62a2c4f08c3d142530a62cc8c290b2531be2ef85e3002631ba70bca8700aa2772702c31f061537ee51b89cf1e6228e26fcc563140516f62de85bb0bfe37d60f186329be723f439e4dcb895e165a418c3d919222df455d880915ae23440c983a7106136e634087329b57016c0f38b029b4718dc0a486329b2f0d5463f4d8b8cf600ba6c4c55b0cd908d625882349ac712c4358478787b20c7c3c3451394c2144c54c8cb50b56309a121c1e505be091c12182a9043d353e1b08c7e9a6f30244dc4d1d86a63ba2683c52d05e921ae0088015002621aa678c335135d335618f809705ea07146784c7d804a31f23cac6f10f2931be2f18f98910b0ef44424c6586be3bf2607c039181d314e19a8eec8537023414d4c4f804e31924aac08d12a930f61998db8959707e4565488580b622125f2c65900ad17961778be4825f179409741f78cba07da61cc5331f7130de3058f0a98373b7c0824c17803637720afc5b902bd0d2e02d834a9253183c49445598ab239d2607c2911c09301619d8da288c70dc42314935883624d24b6c4bb12d92aa61778aa897ef020c74a4bef897637d25ecc1751fa92ee62218e4280730a4401c4bb3811602342134bb18da218ca5d7c5d118e12e96161842297231b2461c4b71813a3f3a59dcdd31fe52bc61e98c211a6e3ea2575c55714dd2b4e59f8e191b2d2b262a786c90c6602bc0da82d485970b7c0f2824704860b2c10f435d86ba1cca556c51f17652a7e26c863093571ba41128e6892eb07e41938308926b21d419489ac92333f1c0d986ae922307743af487793660f3c4d74805900a0ca45d84875863e0c8c4d9485d91a21e2c60443c7886a0f1a421ca5715f6296a413c9750a9d206e2b389b28f0f1cb413e4043808609f23adc31f1ae91c9e33189d88c5b341c6df4561980a004406a43c7838a21d215ac2b5043d036e5148a5f1532271451e89fb19422eb2054c0290d02011c3b280a91446276c54686ed09863cac0c582db141a05dc7e183e3137e23641968bdb1c9502a601487650d02011c33d8657015229441e384c314de11c47d38a6f13c60b6c50a817712d207e44e3888d065a036c6f943c78052) (ReplayFast.packedGroup 6 0x31844b28a9d187135fe531855f137535ce33a8b851ca535762208ddc9a2319d45bc846498c319d477f8d3888c735cc2318c609997332c5094cb5996a2a62629ca7114f21ad453a4bcd94120f645194b4b85be19d45b38bcd169611f46888c6a969719d47188b4b18a534465e686751b562d9422d8ca191f20182629cddb1c612f3633a82e100791cfe1c9873e96971c646e44b339eba14ea421cd6d16d6020413d43ad979a3f3470142b18e721cf425f8139075903b65be83d910862362053c0a70b8e153c06b80ed1fe6166c29c869501660ac471c877b8b9a2822158cedb16663b82076c8cb1aba2342053c2b1016614e42cd8b4a805700ac29c853b09b2118400c844119a603b40c2854c80571dec2e3854d0a9e029c775802b08820174230477b8e660d9c18e876b19421dec54c89c5142627ec51e819507b23444210477b9dca1ffc46587fb163e1dac399831d06ce32845d4873306ce08846c08d7f1dc636d45be8ac3173223cc4bb89af0d7e16bc3bd8c529dcb1ccc1b38ee513661ccc1b388c09dcb1dac399831d0166360468882f4994302cc41688290ffe2c7c6508ee513d22df44f24ee5816620b43ff82f51a223b8e46089b29a230e8c7b74ca1947e27f47378a9885630ac44168e390ffe27945008d1113fd0ac665488d90ffe3b8465082b09dc3302c17a83a30732285a71cc829163e20b45ed8ca91a5e38e26aecbdb0f163b6a55cc3911aba2ae276fc18504f53b6e71c89e5135e28046df89fe9adb35b42a74ed98a763bac05380190a9e3f7c2a84e1985d63862237c46d08de2af2746c5731d1916766418a790b3a297a021c3a300850ade4be82b69dab17a42a64ecf87763bec03040f1803203c25e7c33d179d3b0e06883631d52042a760c0e11dc53abe2158c9506fd10ae1b5842a8c57298429a8733043618aa5a5cca916963fca703c3a307b22e6413e88d10ffe2f6c3c582f31c0e3782573c33507b22b9c753cbdb04f91d665138bcd13f11d5e3ab875903112fbe5f78e9184a61a72746ce67138d31b66368a5c9d070ca44e14e8183ce18ca73fc11b1f9d39ee3398dc89cf3078c5814e578d761af43cb4e43888a120236dc6db0e5138c6337864c9c57082c7084e2185ca0b9c7654e1d836e0862700c11b06f109b61368a0a98db29342288a8080ef1d9403b440b8b32102c2a6407780ee31b466e4dfb94b228bc5028a571ad3196443c4d1d872635a2636c077190930a658181e300c12a961958aa4964f19e43874ac98b563fca559c66514f92a861c88d42922f067c08149159d661cc2488c40b0b3116464b9859112dd21b6166902a8bc32a0c58989e089bf2a0c5ae8a8a89872aa455089f8881b3f1474089ac815702ac722440b89f6111461443c7964e1cc216aca910c0a2a0a043c8d513bd01de04380771bf5052e73a858f0b2612a408f8c9b1f61021e0a580870dfa32bc6b84077810e01dc26142c79fa20de20a5c7691bf6021c03b84c31bf615043b2814b081601dc5448a8f149a021c293857900520b1c2cd8eab05c60b545408d950cb60b745088a3b152a2a24305895f123627e42c48b9911962aa443f87ff09be0bcc6138bf1013e0f1a163c077058d102e04380770eca16dc1638f4e8297021c03b8dfb09860b743b48dfb010e01dc2618765029637ec755859b010e01dc01482e308162a8416a8331081a232c2accb4908cf1cc420bc40516c10b5617482eb05aa116c147440d980e3a32205c14b0b6e36ea0f0c2d303c2091a202c6590cbe291a0eac5ff00c21d241468632829701dc04382c71bf504be0678302810f1d9420b407d8816347203bcdfb0bc201dc780807d0ab2021c3378ac8810f37ec03b812f0bc23c0403e85590e16328c04385b919363d9c7448914810f0754780407d8e16178448b808715de245203bcdfb0bc201dc381866f18da2dec488846680ef37ec2f0870318da01dc03f89110cee103203bcdfb15661c0c0a585b50ed201dc2f0808308fe21b476c807c80ef31b403b85e1080a19520a5cab31bf61c0c63685e10b1e164c492814a956737ec38185e1122e2bbc5594b81950627ec57a89e0825304a4614440588fa10142a74ab397022452488c081122101e65598078881b02040bf840d1852166400d84451c012b0656080149c330ba47224bfb88b60ba45fd4dfb8eca3d3a61ac19b186936565478a810d6a2a5260cc6650cce2742606c20f1de921de43b89b0896b3c1429a4405880a12d4614805d18192f160c9842092231d7c0bf8c290b321114326486d8e2a244203ecc1910da2f1403e4d81935a15c44f54d79816637ca47ec3a309bd1d0e1d18743063e23f2435c55b10d534c62af89b4833f067c0a88ea69a0f26d42af8a428bdf399c06783630bde0d8c55581490e6533c62af89b0900b20146044ca5924a1ac263bc45b1dd52c061d182f28e1f1c3c72b445f9602343c0f4805f08bd300e441844515952e0e38786b0807f1d9401f4917880e3a4242fc71508f61932421cbdb1c0900fe3b8803e8be7084c009451398061d32164c2e30431070e23e8b20807f0ba41bf89170cea32dc0e186fb1a7217cc01f42ad947a0f64509403f807e3aba0e1c37f0cea0b743b58917055a01fc175803d03861114005885f194a09ac6ef41c386fe245c156812b030e178c171876b0cea0b7465b85c70c9a)) (q (ReplayFast.packedGroup 6 0x2a5a55cc31f1571357600d8d5c9db7182c76d4e458df632fa037c07700dd305660a8e1882631c2c35440c981923912090c1211c89049e0938e4481d303a472240c381863912062c0c51c8904b60968e44815f02bc72240998132391200cc019026103be00c80ee802f005c098423d808a08f2698cd31148615c44dc4f19948a3bbe2b889ba935f15c44d74eeb85c63d42156c2ad15313a9e11b89e4999f333c2a64e93947a06544e249ad8abe26b2742c0af01dd34c62ad8d309c8f03340814949929226cc4e7832d1401175e2eb8a0707b228c2710cfdd1cee3c62063ce45018e14e2091c1231c89367e2cb84b11c310356073835701a932066b68bdb190105de0238c4902ed35f60738d6c99f3168478f4c618c060c8432e8d20802b19740fc87df100e221c46b822b02de07dc00a89548dc307e4190865d0dc131363fa809094cf0c9c5334c319d4e393258ac32716292d3e035806d0ded2c560e5827c94cf072c25a4875969e0bca13ec27d07462252382cb7b164211f42a5464f97322f847704545803611f467c44b5962a2e62250ce211561120603b8079083a1dac7c686b50dd21a043b88a370902299c74387331d0a0c741aa8ac3141a402c44d448180f201dc2ad84a0875b0afc7438ed885d731c44d085c718610aae43a89af13ca0cd4500423793d20f644fe418198c2281a03cc2370dce367c33c8c9506aa0d9c72e8f250ed63dbc3828f0105d601e432883ad19f501e603b80790b8e060424082ab0b3612d2240c8c5163e1d3479342ab8e721cf41558cb51a463dd203cc20b00f204a609485991f423baa03cc12b00f110462088188846f367c1758237041e3a4a175cc9506aa3974792867900ee00aa11bcd9f0cf232541aa83670ed639747928f6f063a193c326820b046e0bac0408481075b3e3c77742eb80ee004465b888308f639145a682eb0d66391c7c8853b0b3602cc7f983ad118a27f46be854513dd01e60408129189a01e2719c0e51c65367e2328f2506fd00b633c835505ca01146cf8b8b051600b2094c019010204a240dcac30746206c46942e185be0b82757c0771d5d035616d804701a90f0e23e864c8603055414683010785381e1998e06926b0f8c6a547118e221c4c0084875926a21d44f44ecb8b9a31c2170c2db05c23b2c6ee4ac9947a2b245174eb589323ad27adc18b1399038e00880e307f633aa7abc5cd14a93d36538851514ad3d1e537851b14f53d16405888b0fc6201c43e860303f23a640e5822d090e2c4a6becd7d13e506ee72481bb04d529d65078a391d1629d26aacd5514e125b617189e4908f13a412987ef108e01c42ed896c93bb277435a89d89e870b7c7a1489186be2242670c9ef19c2174403b89fc85b30b643944e8185be0b8472246e38dc63a027a1c2dd05c209a42218e449a071b246814f418772369a773c3531dcd31de1778a851e7a0bbc5428bc305d20bac63b8e449e7b0ba468782eb08b6391279dcbfb1a1d3cde37f870100213cd63bc844d15ad13fe35584ff0d5d134635586b109a212ca673cce716f93cce06681590a7133161b487328c57166c3158cc49e63158c5224f2586d63252790c5671375101e204840700213c7e2e68c009e3b16e41bf4f138dea0f943a74bc78b422f1c63a4d138c1a344a785ca95152e28ec7fb8a268a9715442a5854c9ca3004410c900c959732dc56545698ad23e1a350c4d11d2e1a826e6c5cd17d5308e33c83590e65136e1fa801085ff19dc16b823e85a3136c785403d86b20b7c1708677007a39443b78c2308b6136c6e68ecf019e0bfc1684c238cee0d6416b8c2309ba14f406782ff0ac1308e3b786771ca2308c6e683591d9e018406781e1808a0782785c4dd0a691a86350864c85a3136c030804505a1394633b870f0df63942265c6fb00ba1b3439484cb197d3c0e10886771aed3c06383870500213bf64f289c919b207e4287454593ca279c2a2884c9def2a542898a969de30d5464a4545963e2b3c5f5854519fd3bbe00c8eea9ddb15bc5164ee98a2a309a3eec1c5001238ec17981430fb93b9651f8077146517ae2f585e900213b8e0198035061a24da153c74d054e1d426fbc4610a752f9e29a853909b62f9a65cc66711e921ae35e83a90e75191e35d873889db0bdc1798143050637da00ec32f03f201ca00acb690de613b4323401385b6062a008c0110026005465c886b00393b861ec831f0085376e2a685510bc61442070c53b09b214e201dc0e501c217cc01d454b8a9606145654db7996e36dc5654c4986c63b0c0678b8f020e042c3b68c4899f3376c67c42e7955e11f433982e705ca00f276dc4990dd61a5a59ccb390e61394e22d853d007218da6c7c98f00ee269a630c5d10b92285403b8a08971f3b0c2f78aab1cce13642e14317862e31843b28b8e98c3349c1b183170eca271a18bc2dd062d2cbe2b88a44869b26f42b88a46862f349c1a68363063a1dc418b8b2f17a90c5e4b28b4b0cea1dc439c83170d6634e437d8e6518c12cbe3a58463118a23444638b1f0f162d5c59789b91aea26ba597c74b08c61cd46c78b2f1aea28026c0c24f06e935fe54c85cd14f1259633a8b6712c92c966628a98927b24f453649658cea2c943b2876b1a4e0d8c4b28f6e9ae72c7c74549658b3634442d08d731a4e0d8c33a8d7f0a7214d416f80c91aba) (q (ReplayFast.packedGroup 6 0x1124228861f186626a41d6853b1002277405987e31616121c3704b47815a401c1d1836d01ea1e1c32d87351012332c62583f103960afc4ee4b3d8ac630ca404c55b187203d45e9855b187202b440482bf123b34641ab80e7008e0424083817b1239202616d855b187203d400c8ed90ad715ac61943158ab630e407a807706fe0c5440482db01ea0eb464a48318e662d9c1ab8ed8901303d41bf83150a6a3aac1388bc9015a401c39a8077196a0db45a38f0705da2cf472f8e290e9e232c4ad899b0dea202218ac6b30ab630e439a8077196a02b4803836d17922e9c5a38f0702921ccc18e831519960bb459e8e290e9e20b44ad899b0dea39cc418431581ea1acc0a48733062a35b25e4c8d9167a156c61c80f517922f4e6be8d54979302b407a837f11b22cf446b88c7200e14d42cd8b9917912cf607a837f00ee156c61c802b015a1cd403b8cb505da332c5eb8bdb06da156c61c80f5189627745ea81f91d322c3c187402b8d023a1c15f802a815b1cd45e980ac950f072c6308014933b16a464b436d81ea2a1a150cb3d133903d639a8bd31b2a3af439a82a119960db43818cb50dce2f4c6ca83d90e9e3d544de83a31c1203d44ee8f2500313d5639a8bd3062e36521b6c73517a636541508ccb1eaa32d43b8900706da314c2d08e8b11ae231c5cc831713790db639a8bd31b2a19d43b882a11eba1ccc03c831706d93d7639a8bd31b2a3d5465a82a10ee20bb48038ccb0cea3c9439989dd06c626f40c58e09042e220474587511872314c2e383c30a9a0ba409689109eab1cd45e987651b293d3616184249e0f1afc35d8a7e9d8715bc6ca42a18e6a0a846ca8bd38ade292a150c2a1137a2f4c63f4e9f808a3c1a559c40515652f4e3b28bd2950f29f435a8a8697a73a7c5e94ebd8ee2401a74fca4b057e35562b8801899e31d940c54c9d8ee228d23c3c72f1326243c4a98735189635546658c9d0ee21a041b58a3519e21d941bf8f4d196a1e1c5bc89bc9aab1cd41ab8cf118660dfc62985a50eca1dc46aa82db1ee9355639a8cb5083a144c2e38d191aa932764ee87351b2a29f46658c9d03f20da41b189bd1a4628d439a8ccb1326243c4a982ed186138367b48d22993b1cd46ca8c9d1a471d9465a4c9d8e6a36543b887351b2a32747b44cf19a4e1cd439987650ee2195c3408cb51ed2011c5ba8c95831631fe1718216983f062c10b41d783ae0bfa565c5510a9a0394565403b88fa11fc01d424d849a2e825f9c6bd0d6a08325eacbf313ba2f546ca832f19960b6c60f4c3994d21ad45324bd58ee22f5260fcbf313ba2f5460f89bc9867296c35a8a569497292c35a8a4697e72f544f08bf313f6307e19d80ac97e727845ea82db19960cbc05643f987f20fec0084bd597aa278451e83270666332c16d89fa97ab27745f98bd514692fce4ee86b514722f56193833319962f2616d89bc96eb033c7618dd6937b3af44f940ad8ee2365200cc9c10d6a26f200bc01902fa005a00cc0ad02fa006241ec09f10792da65b486f31c1928963398028943f07143124a1b864a05ba4d8c6f31631259633b82d711cf13d439446958bb60f743a8442d874638521a5c1bd10e9085e10b834b11ee25ec49d876b14521dc450b88e71696279c3b2842d145626c434a8bc31c0e2732473c76b14520d2c473831713cd239e3b8834b085a26c434a8a21142e1dac514821714ce3c944e64695869619d45b789fe885b10b42b38a1a86cf0d9c64a442d97aa0d2c21684a11ea910b63b8834b1e4a273421689e713fe085c47b897b1276285c3b58a291c0e1d94515442d86960b6c5ea8f2502ed085e10b89ff0ed628a42d08a1f00ee28ac2168a1b069625944f3859b11ee25ec49d85390ee202cc7708a16842f1dac51485a1143e0d2c4b28675085a286c2cd88e70a7214d4250869518de085c6bb8c3891cf0d2c33a8a1d0e660d5c6784483836207a21a5ca1917920d2c33d84830e660d5c5ea40e981d235b2241c76511ce289424189e6944b1dac5148a2311ce27344ff81f90ee228ac4ff88f712f624ec50b84631861239e473836b17a9239e63f834b8eca0d2a241c17717a90d2e7aa876b0696287c241877111ce39f44e648e785b6088451485a1142e279c60f8ff1066621d2241ca210ed628a45158f5d1446029c4e6865d0905029e3b580a689070d2c50f8a2b0b9a288c4ff81f91456288424180d70aa211a45ad888b11b61dc465444838ee2288c4ff81f91456285c2318ca9064e1c921a5cf5d14421dac5158a23090627fc5ba89cd0cba07e45f980a90b8e177c2f18e9f185a28944738fbf06963aaa5f9c733063a1dc42318bf316b611a42a685510b8e035c3928ca897e72234445880d11b60c3c6978ca896eb1dac5148a2b014f0afc74387710556029a241ce7d1eba28843b58a29144628ac30189cd0cba2fcc51284830d6a30cc29a84490c422dd443d8b1f08d215342e38c7098671ad4301859b0e72348c46585c718652fce7ae831909623efc78e8eab197e0d2c79b8c6f17e53d765e48a189e8b14d447c85c309ba133c3544cb399662b0a56ccac717ca2b6279ac3db0e9d35ee6bd86230c42071479a4f27931a206640c83de9b9300f46e44d818efa1de43d18f0f1b013b5e0c28ed69c730c1471c4c31863e30c240dc2ef1035388639a8e209e3f19a47a24e8d9d1a) (ReplayFast.packedGroup 6 0x166c2dd896f0a7202cc55c8e7d12ed16ee1e9806700ca018c026808b0092012c1cc88d50666264c58681bd1a06351c1be8af917a1104610482998ee2267a104c7fd0732104405982f5067a25ac19b897f064a25dc026804900ca019c02580630532083417c81c5037a0c74433896f0e5e069c4c3892711c62054463898d0e7a2eac35980190c3a166c42c82d70412263c2bd8d2b0fd63f3a104cc6917a60314104823e8b1b322c41644378af6216220cc41908c110460d38987118e354214cc1a7130e1ff446383990532263c4c6873d0d66166c29c80b305f206f46d14299918e34ca0d3c8c71c25068630e81a682b310d421b40af8b522ce201ccca5171100ae03b83f11d5e01dc1f8868102b200e475585b9005601e437d87711e4a1b3c6ad88b902ce1e3472081a10e1e32bc2c68011015e1042015c07700722a145468a510cb600aa0f0c6810bde0782015c07702b20fc401c802b14de3aac3b58a99142a08842bc8d8f0ee228fc17e831d06d60d844e389fd100a28ac14c86cf04c22b5470c429995322a144918967152632d414c42fd80ee36e41f8415980ee39f41f8403980720bf4014c077005205641f842fd80ee00e42dd8a9705fa16f44fe42fd80ee00e42dd82fd152d16ee03b83f10b760dfa17ec2ef00ee159453085bb16ea3e9a01cc0770072166c17e8a3f11862a5c3378bf915321fb44fe8565074629842dc834b1605230e03b83f10cfe16ec75742fd80ee0bf43f683f10cfe372446147ed80ee2a5c33785bd9b5616f217ec2fd00ee0fc45ea8a971f4e1fb45baceab051e2bde22d8e1885fb19cc17e85bb9d5616e473c42fd80ee230a0acc67f005100e603b803913fa0bf42dd8159152e2d8c78e87710e3228fc1d6831f1429056603b81590b7b3aac3f6415980ee00e44fe82fd0e5e28942de8159051d16ee03b803913fa0bf42cd8da303c616ec7558a9915ee2a5c51281590c612bde03b8a611b4606f44fe837f007e085c1cc8b7511961ffc05e8f25138d0bf61f889e306762a5a01cc31d00ee2ffc01c81e507e22a5c17e8af6807300e41814bff80ee2ffc54b8d4f07e12ffe0ab872f17fe079c03084dd09b22f543184bff82ae2d8c6d140398072368a57bc31d06060b6c0f28a15065e278a0acc31d00ee0bbc19e833b1fa63e744e389e302b22984575c45b0631056629384d900ee171416b815902a610bc1fc8aeb01ce177c69a8af697f301dc2db8a610b7a0fc47bc4a9d953a34ec2cb4bd58cde00a25e9c67700512ea6108823e97372c9439e8a989713031429d4b7596ea28aa476c28d02aa0182458c7010d56096c78a45d78e9a175c3a741f783ee1bd41ed8c5c8baf175c5e647878a7214d406686d317111b862218e1887e329441f888ec890f033c3c343f1808e2ea44588a6107e212846be8bf91a3223e43b88dce87e30fc43b58a9887e3011c5d488b114c231247d3848707e118ae059817b0205121e33a84f887e3011c5d488b114c231244fe89e3142a294454686630c562a140e5860318c21dc43ef8887147e1b844b483a3090e0fc2315c047175222c45308c4913c62a340fc89fd06421dc451f8b9b0b3618ac29a8539179303f46b64b9b91fa2e6405988cb190214ea5bacbf513f909ee2a68551030a09ea5b8c74b060a27d44f789f11d4e27246828e22968f03546354b3d88d2376a593c5eb0a992c2e3738a4b87863862316c62d1781277651985a1147926ce2b889b2937b0d8c5ba4997946e255c4cb8913141a402c58a45458ce21512478c6710c61052e33c8b270df62dec637814b002114be37d86aa8a5314bc29488f0922f1a543cf8dff1abd1e1e3c3853a9013202418148438b9217447724819818200245b841b19a1e18d431881b10e3230aa404ce531d01200629e878788b63a02392c5c118b217fc0f38e810d23116c31b46458b422ffa055c0ab122d13e65c28e1884f709ec27c8df68bb70f6444d8ac285130a241c644518b521e5a219c4411a1d0eb633c8b58862b20645fa42ed919623646488794854b168428d8bc70d22309a150c87d118e18846d6873885330e8c30281950dca2b0c46588cd11a221fc3ff889511321e2c3108ea5038a329c04884270fe21fcc14c87e70eea35ec2198b9b1d21063e62a818f141600643b88a01057e05dc4e58cb313c9063e1ab87711a4e1ccc3b28681008e2dd4150818f147e001c63f42a185c638ba0c7c3570e66195c00c8ac311962f5c0c78a7f14fa2a1479f8dc51341063e65982e31eb5006600c8a4a81eb0f7464740d9874e16bc59c40198e6a006476140ad8c8a0a943204019815a401c39a855b18720c54629880919960eb400c832901b226f41d180f50a2a30cc2ed818e81eb1cd466589bd015a401c1d1801901ea312c150872d1866232c2ed8b9881b33a1c06c418f9a461cd466580ad05da226c39e40d98ab630e439a8809075a11442ed8ccb015a401c00c832901b20e9c0c78765196a0bb430fce6b0e79176e07a859b0ad714e429a88431ada3b7c2a640d98e6a2024665836d13ba07e40569007075a0064194831518a63c1c2b58a7f0d821d9465a805505da1bd4379837d0bb603643928b7c8ad703d43768735101202b435a8e0c88a30eb42b58018875b20241d689bd1d0e05dc59e43ad86da03d43c3865b0ab630e439a8809199602b48038c4b168e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc43b88a3f0ed62a6434082211246259c05c8a7b164a069c4e380bf023606544fe80b5066a39f41d18b990c3e285446288d108c60f543c58875084e2e8c1618c770fe21fd40e289051a5621320d3c2bf07e10686059811b8ed62c941f88771147e2a6405f89fd1cfa23f450a40bf9d0e0fc205cc3f10ee228fc0158539016602e45158fbf095212c405f89c7032a068408d89fc83430fc473e8ab91429046e1b082fc817f1dc43b585ef02be03141e28c9b00c20b4c12f40b987e202e415f89c6817300ac29c83f101e600ac7438daf1b3d01ae5fd88f10c6a1acc0de881a80d30c64222871908823042002c2ef034e062c0358221017200941048815118e0e6458d898d0e7a0a04263878303421efc42c8069000a00240d282c680d7231c6804069918e0e6439e80b9102a0f7c5b681a50af60012001c8c707321cf42d788c7131a0e6439e84c701720a040128209102a1e0c3cb879b0f7e1f443f780070442068442c8003017e001400481a506ea0de41f3811a800b02e4463898d05020e6439e84c7041200943cd87ef0f2e1f443c187bf102a07445d58fcf014a046c03581690f85000e0018069000a074458d8bab1cfd09de1a78ba8817f02e4463898d05020e6439e84c7004a0824143845081731ff41cc82f900460bcc1048815118e263439e84c7028a02e430b80bf04ee1e0c36187bf0f6214b419e88590d1a0dd41bc8169013a10dc08d452d8412231c1cc873d131a131c3fe82f9004602e430b814504ee1b0c05f81a70052205454b8531142221641f1852c8a6300a405f8209118e0e6439e898d098e1ff417c80230172185c0a282770d8618e431d82f3063a183451d853113860ce44ef80951d3d18360d38029152e257c10488c707321cf44c684c70ffa0be401180b90c2e051413b86c30f2602fc179881507a60ccc1ef8b6d1356277c128809d1512025433e877505ce10c467d453181e60c140d38029152e231c1cc873d131a131c3fe82f900460514104827715ae204430682f28a5b1a341ef42778ffa0e6417c88c70e7a14c43fe839905f22054463898d04ee0de404e8d9b02d21cf40a282f30a5a0cf406087ab0f722c6c08d452d8ffa0e6417c8815118e263413b8379013a366c39e814505e6069c0148a9714ba0f8c1e9852d01821eb4408860d8bca0d1a296c8c7131a1acc05c8029102a366c0d38a9707c628443fe839905e60ce44ef80fb8cfa2bac31840bf8ffa0e6417c88c70e7a05142cd898d01660bcc0148209102a14b404f80fb04ee366c1bc81690af6046c3de87af017d03ee04f852d028a166c26380b300461e0c3d880bf81820cf430a40b98ffa0e6417c88c70e7a051401182f3017214b404f80bf01f6030205fc8c707321cf44c684c7034e082440a87ab0f621ee43c18db504ee366c542837907ce15ec08d40b98ffa0e6417c88c70e7a05144c684c700460bcc014820910b202e419e80b512be2a044828e2481732164463898d00321a143fe839905f21cf40a284c700460bcc0d380290412205417780b91502254c54286c306763d6413b8d9b19923c0c1bc8a7d013a183c306877f0f021efc3d887ef017e10de70a80c08173231c1cc873d028a26342638023041220546da8db30f061e6c3df87b10fde20647e785a5118e2a6c1cc873d131a205429680b910b2046c0b48436817f0f941f380bf1c0110de1ef8b6d086e02fa143c8c707321cf42d4898d098e082440a82870f1d1f0e69683de8f1f068442c478d92be246c55e470f8dfa1aaa31cc22515110ff633e82d7069e091a143c57b1a5606947de41a7918e0e6458d873500ee231c1cc873d0b3a00a4668859b034e0c741928337067a28244ee89bb07fa18fc2ae893c834f01dc46383990e7a1ff431c82f480531d9401441a185023b4c0d040298052069c46383990e6a2e6a014c1a700ee0fc475781a700ee0fc4014867900561ff41cc8410805300a40d38077150a00ac3fe887d07322a341bf86030a6a0a1c20840298052231c1cc81a71b2e0fc439e859b0e6a01dc2ce863383560c62014c7fd118e00a4399831d131a2c3435985bb837a18ca014c5bb034e1ff446383990e6a19fc33880290e7a1c3c17a8c1d13b91c3e39e86398e6a2f842ce45bb834e07243b383f0834f04ec1048815118e0e6439a8c99131a1cf435984c70b3616ec30b81a7037a009414086391a061e6c3e9800704421dc40e889dd034a1f0c78241a7918e0e6439e859b034e1ff43c745bb827632744638399163604ec2dd861d8ee228ca2ddc8c7131a00641cc873d0b36069c3fe878f118e263435983990e7a166c6348db50d0a131c64c8b1b0276082440a8025038a18743cd87830fde1efc7e7810d0b26171c2dd85bd05ca026408d806b07ce09541ef45bb87c633a41ef80a50b7516f63b88a008b7734b421bc06b0235069e3b8813b118e1cd41778371159104ee40a88c715860f4c5cc86b307be2db4124813b0c2e00640d3852f0b7629641bf8603086e29522ddc13b0ffa23543a582ef06e23d6c4638b990b361ff41cc868108231ccc29c831d18f104ee4638ac3102a0f4c6cd8b99098e08245b6813b0ffa1044588879b161a0f7c3e981a50bca0742208c31d0666104462089d888230c746dc4209918e08246998d8e841310444bf81a7130e08244cf808b0ffa231c5618b990d66) (ReplayFast.packedGroup 6 0x1dc418b8967127e24cc093894f006224bc7788079126e052c2cd8c46806303a44a980ff0eca259c3b8893f01d2254c01b8957062e24cc33a8035006208b465987df06da04ec37d8a4b042d049e0748953006e255c01a8031006616842e68b9901da232c49b87e11de224bc11680ff8cd2250a074c0e9006e255c250812681d303a44b180ff129e24dc01987610eda259c49f81c90b9a03b449940e981fe253c074831d039224cc7718807118e1ff40da893f06d2049a0dacb99085a39bc2cd8d3d128d03fe074803712ae19c407f836105c103fe01b89570ce21dac4b1807712ce03a418e89331dc6201c0148217007e386417481c7041103a601b821b12ad02f60f2835905ae19f416f8247047e02a478682db056a011407f87a8815319f40f283bd160500de01b895f0ade250a01bc0a90eca02f44a98771127e259c01a8031006e03a45ad888d0fca20341168971125e39f449b40a98eca02f44a98035006e24cc3b8893f01522d6c074c65b128502a63b589670c7600d4019888d1116203446d82dd127611545e08e3f0b8e253c49b80a916cd02f605e876512cd02f60e481b50ed61dc43a58035006e19ec0c58217017a11dc4ad86c9005e340c45786e10d5d02f605e894b0cf624bc499893f0666258c31d8887111a231c4068b991dc6166c2d58947106206ac17480e88393049c0da80bd1296250c0238c490ac6251a0e3c76b12c619fc01987331b2e072418e89371dc624fc62388070746166c3fe8410836b19fc4c481279a8a24b2065c0490b4231d439e857f0b020a0c25f81390d8502f62ad8942811b099c1308127023a129c030408b8ed629da044cac503021d32026cbf50732232c3ff80bc809717ac77c4049838e267c026804912de071c4cf808906c225cc1b5896b063a032c4bf83a3009620b441587ff118e0bd45cb80b3130e14e42cd873c8113071c4cf80491b7225ba033c72510010196090806080c714041fc40598cc21cc2024c493009201363b589a280970e8c5d9404987ae022c4b98049064e0bf2024c08b12e601245d9839305ba25ea024c08b12e6018c032804b00ce0124026805917a20234044882d10521f8458f81b50cae19744c98765134e07b45b381bd12ee07e411441ed80c6019402580670092013402c8bd11a060df45b38b9f12ed06d63f0897300c6019402580670092013402c8bd1011a022411781f905f9022e03180650096019c024804d00b22f4411082ef06660e8c5d9882d0fc2022c106865d0b21022e045899b07460ccc5d9882d0fc2018c032804b00ce0124026805917a2340c0de8d6b0cc6260a045c3a306662ecc41687e100c6019402580670092013402c8bd1067a1acc5f9867b1306198c2dd8d6a80b3019c0328063009a0124025805906fa0cbc0458973019625fc0da899f0ed6268c1d1833d17660a1c41681bd112906d60458973019625fc19781b503da0d3c6a389a30d660e8c14c41ed811625cc065897f065e06f40f689a307462d445d941ed811608840da866f0ec6062c2ae897b13160b8c27c41b5811625cc0258067009a0194024806300b20df4110820d06ba268c0da834e81971dc4249408b8856022c4cf83631a4d022e16d897705ba25ec197808d01160b1c065897f079e163421240cb88560d6c065876f1345032e163842b00b20cbc0258067009a0194024806306fa0f1439881bd116a21f446380cb1a8e08345f981ed0c0a18845d58859071e14ac12f830281971cc445a88c700ce0194031804d0092012c35987770e760e3c18180cf0196261c5b1820d0c0a14a2215c42b13461dac4ac442b862e26444b5432f865e267c18e8d2687af1dc44bf435d8676072c3338cb916aa35aa1a7c33b0096019c02680650092018c6e1820d0396199c1e2433d87460ccc14cce1b17650a1e033806500c6013402486b315da2fca0f6c04b00ce0134032804900c6083400c86670eed016614381ed00b20d74249405992fe0a644cf834100b2264c3648d47037a0f14163c66b13050166046897f0532267c1a080890cce0a1c19e805885330d3c0f682211306011c16341ed83da0a646a48992853325cc1a789a3050e35dc0f883d7053225fc1d1843285330a1c6bb81f107ae1f8c45d842b053110ce3f1882f06662eca215c33b1b190f5e0e5808d011208a4199833b053225fa0f6c22107ae06d60da81ec87e31b2429743d792e6088445783d7050e06d468743d78c5e08841f88077017e2b5470c83d687e31aac357870d17710f5e003897a878b1cc44708d6a869f0d3c4c982870da218c41e286e31e850f161108287069e264c3688bb1115e14ba1a7c76b133e199c3b7897f06820a1c04680890e620cf645d87e3045e07c46bb432f865e0cec4bb82db12e50a1e0e3828685fb0b6c4bb42c78ac615c44c38b8f12d50a1e33a899e850311f432a854d1dae154212fc0cf130d08262198c16834f2a647c684de8343001419d8eba8237032429c40bf80563eba05cc0b90b52169c3cd40b98e7a1ce41d386bf0f3500ae01583f10d0210ac399402b87e20afc05f80b913fa046c015896082370fc44e38e7d142a1dac54c8771147e0e8c19a819501722a4c110892312ce269c53d8b250342046c5cd861f10ea02ec46788d107aa0f5c3c58427174614ec1618eb508921fc43f9879f15ae142435d87a68173)) (q (ReplayFast.packedGroup 6 0x16c47958675062e3384011898900d601e2011cce10cea00ac11485d100462fec0d84023863e0e8c1ec8f2d003216a40118e028b6301dc015822903020f6401f87090b92171c3748e2911ae16c4796867b05ba06041148ce10cce3824399836b0ba11c262e38d710d9e3052333c18104520f641e38ce11b1626e22e8c3c713a9172653483c78ba21724015807703ed04be1ad812e867f11e4633433b8b821b720bec33b02f9087e10f88650e021aaa194c2870ff105f633381cb078d05d60ba817d021107de3b2808a802b072c19082f311521ff4360801481171e043c2821703163cc452a878101161c244dd408b80560ca4538872f011629e418b8a730f0a085c3c089d712161dc45198f711b4a07dc19f8ad30ba617542d685af0cfd1e163b8802b0e5e022c53c878513e20b8c519832914e21e044eb890b14122f342d44785948a1e047988a550e123bba3c0cb2f057e26ea30ecea30e9d164637a874e865318741948765005514be6cb891c8653106c485878114f20ca44eb8f190cf616442978b4b13e21e0c5b78a088f0738242d3874f03e21b9c747452f8cf63c6419489d70f0229e45398b7916de14bc4f8459196de2f32297c41b121628245e681f90b4d0ca65e183291e422952194cd97178601143c08a79065227c472e8242865326ec504832908362f34485852f14c6226c2c847818e5e022a3bfc4471c311df619787d904011c761968ae48e131dc402389bc8dbf210412f46db819e31643a3835e8a2307e41c142d981061c2416c435f86be3bea252ccfb0e32304a205c9ad13dd0f2e23e8cf6875b033c1af81e510110e0e7458bdd1bc10c0638e83ac8517016c36d828b16050a265b58630846b0c0431b412996f63c046a9801081fb03340ad4081830a1442005c2dd0252386400d812b010216dc0058593153a12941e583b90dbe1d22040c12901fa386400d8289025601fc03b8235081602042e3817b030a0b8c1c188d7118e1dfc081c59b0bce3ca43bc8533020604141b58046870701dc01590231cd21d3424082190cea2cb2040c07f025604a411a840b00ee03f41448e19003602042c985991222166c62182e30ef201dc2f388c5163e00ac29d80b3070601dc0158e6900f219d46ee477980563cbc4fd8f29055a28f45098a830ea20c7c46c853b0ffe02cc17b82bf16a5102e637840a846b01dc07e87728253386411a84b100163aac1308e9b0522377a07ece19003604ac16e87790efa03f40cd812887632a3c4fb8325141d03f61fa82dd02561df42c985b504b2087414287790102166462183b11c32006c0c4842f025203f429d477f953a14d23bec5e30ee23d3a3bcc3f51c3204ac258800b1d423aac13082588bcf006439c4403952e2a1458e8a8c87070604114888101710a261c182890d920a3e56a8c6904c23aaa144c45b0036179c201812b05ba0a241e5821c85130a3c51282888797006c03f8eab04d6002c29e8ddf094a0ee40aa8eb90795179e095807f05d2179c755821d00162bdc29e8383094a12c4030826b02aa377a2f3caf70ef10a262f3863705220a223bcc67b051d100e201877595ee14ea201c12b08060fd40c38593043a0b74299828f0eea2894023836f00f51dd609585930b7224ac70c407d81ce01f4594470d8d7a1aec12f46e394d63c8c2e4807714ed161e2c385830856168c13a440f99b2277c2078a108dc3318440341eb83d61aaa361c3a117890ac643488cb11b216042bf8beb05611a361a7825e8cff0bf412f41c9839229f205cc90714da15744f74049809202e2335c0490f19193e02486c28c73012467240318062012448b462f80622a1a176c03100920bb230fc0310092360230ac049006235ea00ac0310029183e018804910451836024803115b116a602480311629169e0188049186109f6024803104f9164601880490c9d16360188049108d15ee02487dc88df00c4024846e8abb00c40248ee0808700c402480428a6300c40248e068563012415844ed809213b2297c04900622b9a296c0491f9114ae0248e568a5300c4556451780623352284c0491a5113f60248c7c89f300c44aa44df8062012442944d1809200c45ca4493809200c4787445180620124677443780622412219c031009237fa216c031009232b2215c0311a550a6e018829a882300c428b43d7806201246cc43c5809200c467941978062065a1dec031009233b2007c031001d0df6018877886db00c40248d0a86bb00c43be434f80621dd219ec03100922aea197c03100921e8a17ec04900621e7a163c03100921e1215ac03100921e62038c031009201c214cc0490f050a1e024879a80a70124029427580921e5a133c04915ad097e0248792848f01240188794845b012455f4229908628c210dc0490062241c4f789d5146229b47038a068413012401889eb149e23fc4e88a2d1c0e280a0f6c049006227cc505890f146a27647038a82839327d44ed89971515071e7108738836b306468f89d882972a9459b413b9f862a32093ca97144e2a245408a110c0633a207fc6b109fa1342074c19b01ca041200bc0170aa100de5918104806b01240188815158a2fac1f18cff1bca05bc2788ced00e2028c05087ef10b2318c1bd82751ac900ce1ba837b0272337a018c943006215bc4af4031928634943b580e912c600dc4ab80330eca) (ReplayFast.packedGroup 6 0x59e34084db1b9612bc75585990572059a340c00b00ee0b8c7058d9f1d56390470c402d9e4a00b2338c7b904bd0bae32e82ea8ccf3b3446b42eb85420baa323c7650c25141e2f6850681ab0354232462f831a0f74210462b81820be230fc217144d184e0158a968937126c24b868c85a70cdc6f3429385a60a4a308c7491da20ee22fac2671cd9095605183bc835308040d4800d174100d65a2803500120ef2019c2550065174600787c68b7b1d142de45c98e9216f6355826118b116c62ae85d30679169e2ea8b4f0e9915a60e58c3a8abb22d445988c7163e091c3a6413d827a0bd2274c8e70d51128e2fa873884470e8c11185a685730ae40c38505002105c63308c370c162da461f8e2918e205c4307408d8e9e0a7c274406584ca0984046801109462fdc03244e98d321a6c30884bd09d21b7c24e44db87e6136a10ec121043912d635f82668903180c5b4860c85e3188c178873a83ef07dc4868a76859729c403b8a848567184c1be421d843a0e32135c883096d0876159826a83ab0d6416541c18df61ca20c0cc691c3102b63018b5b015a1df20a4c44b0c4100e650189af007227940a485bc807306040bb86810071052601c8681007219ec4e582ef083600e40c08a0b0ed6284c65986b319961d9450a8149140500e60c080390e6505262ad818b140e085c17481c103ee05242b48ad5171107062d08480830337e45024039830200e41b1807706d6062c2ae8216831f14e429a80cd08ba075201cc039141506063b58a13057e272c50487710e661d94500831d06c628544f2877b0b4208744628b1f096a06040e58a0a830307040de876b142628044798d03141e39a46a386b30746331c28986ef030100e63b58a130ee22804399836313ca0e8c18e82bf1396072c01c8a090b4221d201cc76b1426090c50287650e660c743b88a0106c627941d18a03057e272c0e589310d66185c0c7855b0316281c10b8e3305d23cdc2b48ad5007115a6132826118de35c21efc91b13f20e643a088cb118a1cb440985210a460ddc1ef811504a2187a1eac1ff07aa0c22165c1e505b618d4740845b008a0b2c61185688a8b1c4c2f542e58e4610ba0c0cb99118a20cc3a883dd054e0e8c0c0832f0f7610ac2c082e51be51186015854b07460bbc1218db91cfa0c742d885c90b8e02242a68ed90ad6110426c854508c11726121854b074600ac2d885c911b2235c3ff88c71732166c29c80b31cdd17262a5802b16fa31522d8c37f136e28147ab8bbe8b5316b4323454b8eca152c0158007042e0054190c2e314010bae44388d705d5005651b802b000e085c4e78243145e0bbc2ae8a35002a0ea4190455d8cf63cf2190c3210c5d152e5168681131226ca2a2c45b00563864053448187460bbc39a8b9903da231c1b089cb03961202250cd3d0ab9120619988d288bf220c721430b81360c2a1e3c66918b50d861ec875a86af1ed42e585cf067a037c6d442438eca090c29385630ace39f45a389b486ab173458f88330ea20a9c5d3858102d2183a172c09d026e0462121c7710056149c2d5824306aa3cc401f82e508c6231c5ab8563007e118c1bf802b140628b45218d75063e34444f54355848600ac2b1830194063a2c51642438b56235c46382e5048607da172c5270e7a0dfc01f8d111fe1090e2d5802b0b9a158c5168cbd042e16ac46b88c70e7a158c51683a305ba27aa114c0ab0c0108764f28b991401060634a82a7067901be527806f030102ae27182fd10a101be0378f6e8117114c312406f857e01bc04582e30eca3d42045c2db00df1dc40458177147a27845098a8b03f21d9454c806f150627ec4b88f1f149d022e33a8a1313c21d946628733055a0c741b189fb011629b40378a8301562a2c3b28a991aea28f40378a830ffa23543828a288117284c399836313f601bc18e8765198a0ab44f08a8301162a2c055c6e115c9022e39983630eca01bc662818b145215043bc8d5d1c3101a65ac8069155d01be3e28f6f00de2d2c4fd821d008e19ec3b28a9909421ccc3b88a13063a28f4055808b1afe3a2c1c180ed11b207c406b87ff1d1e3c0438c8d47037a0bdc315854e815712842a287710cf62dec5a580471c66152c2f9803b0156117a037c21d13c219ec527876515322a2c3318f6f16f21ccc3b889fb063a0d5c51e8a13187a14445488a790d922e44037815f1c6622c4008421d949e0afc7b641e1855e38720d8cedd164106062b18a5e82c31b6454f40db85d219c479d40898ee2008a035c7e9067900a6215872c8047008c3b28cd6804708a403b802b0046085c035818101b61a040b0831719c200a440388d712e202240f886e71aee3bd424085c882c3036c340806b0302008c10b822913120584670802910560f1c69b416181b61a041bf898900d6008c10b82290b8e0d840f080451d56090c0d882df1cea08746518fc102c106c603b802b0b9200642408d8681b7008c10b806b030201dc114802b0ba2062c18b8f2b18a2201c463881507a6171c68e406b8046085c0358077002501ae1aa80770d0208a40158023042e0f4c4c4804501b601ac172821700ee00ac2e3831905b62cac2588ce1021a32ec3738af080d71a044c4804500ee00ac2e481b11e5638a446b800500d506c61aa868106022e2a035c2db19c1008e171822900ee00ac01f87090302))) (q (q (ReplayFast.packedGroup 6 0x5400d801900160b8c3b2802b003e312c51b81c913b6402c5b9874f0b36236446b88df0a6a399c43f82a10f1611244df8627044e2b7a00fc0ef0016006c03c80150ed601bc00c8c4b05c600e43b882bf1d0e1d9415589f7095600ac11b805d16e60d140fb859b092a007a077c76b00de002c3b882bf0eca118203cc0ef007f3224517803f03ee006c00a82e300721dac3b2806f005600642fd401b80f2006c23240798ed601bc5e1824305c6006c0058a59059e274c520800b04862964331801514b600fc3b2802b1eae30b200dce190036116c03c8487178619ec68740799c32116c29d88f905ba24aa02ec00b05c600ac00a803900ba176c2a5405d895633e2005c00b0d6601e402e8af711e101e6005801500f103c629a80db88ae2c8203cc0190825002e005805d05ba01e406d400b81ee07dc171805d00f20b743b8800b00721d94015876b00de19d400a819f1c322e146ae80f1011214d42cd810303da37ac10488cb139e28e44f4866910fe23d207bc77105c60b7407b867500f2311207bc01505ba1dac03780f70e72231458f88cb10fe15e433a807905c600e46628765005629d40f68e8b139e27a447a8669041103de3b585a100dd01e672e836700f219e438240798cf2017400a80f7001601e45fd89951582386207bcf2502a2102c17180391e4a1dac037801503ee006463a810903e2232c43080230cf2055c28d865108d203dc2a44157802a0b8c01c876b00de07dc00c893d14621d7461385fb0eca3d1a084c01505c600e403781f7003231d446582ab08162f6c18680f7803207dc2d08f89021228c44dc80f70e8505460fb805d1e4a0b8c01c8679002a2d943b2826b005605440f882ab1a0e0e0c4ae4151894a3a3a084c51b0abe1cb430289c080bb0174077c24308250176209805d13a629042b88f25136d017602e831713d901761108771145e005452d82e300720bbc02e86b51d6e26a43ff88cb1e3501763b88a2f05c600e4481872f14ae191c1ec8782802b1dac0378243002a322402e40e184ca38dc3508b8280bb1d9402e40b99d3a037a02ec76b00de090c00a8a2f007e1674171803900563d5c5be88d7118e2e6416e89ec802f0784764838c802b386402e8167071606143578443002a39246d8401580ba0e2c0c286af0886129c24a828f021a14d40fb8017002a1b9c2cd85c30ec200ac66b8583109e1d3202ec0150e32386402e80b90a76115c0cc806081bb14e429d84570b8502e61748167002a386414781f700ba0b74218801705c602cc49580ef00de022405c810904c21a9c03084b908ae1dfc29a8ae30b361bf423486e701c200ac01c851b00de1cbc3a688d911ae300428988610e5a215c1418f750a921604304878901ba04e43464109871a1abc58286d48173005c16e89ef02ce03bc037801505c600e449e80b90e161d9c34d40ef8f0e1d1c62c8261071902e6015801705c60b7400a8039017228c4070c71b198901760b38015002e0b8c02e8157019a05440c08e8501c101760b380151c32017422186a71c9214f202ec167002a3864357838700b6005c29c859b18b2054c02e80e181c217b40c48f3681c31d5c388405d85ba005c00a82e301de1bf402e871b0e650176015836906d608242ad821a802f00541718185002e386447c805d08b6110c220827b1f8e15442a6815f199e039428285f0802f38641748185002e018407080150dce0b8c22b84a705ba14d43bf833f15c63f1c495859b18b211a423e801101ca153c2e3854502f600ac3a682bf11b2011c3768bd702120da40f68b5d0391005e0c280170a6a066670c84431d35005e0b38185002e0edc130805f1c322b542e1401784c20e3470c8e9b15aa111400b4185802a059c3518c0f071a326c02d8e4917cd005617182e9070a0984132838703ee0b7470c801502161acc168806111f2116c22085510a9a333c13d81850056033429c87710b363164224806f057e31d472881c9119607b437686031eed00561c28e1904c20054085c6a9156a129c6504015870a0e2c70c8167070e099417183f700220054220810b0ec216f436985ed0a7a1e1c0a88e850311042e70c801508820e141c38f44802b0e1413283f700221a94359877107160e0470c82dd02ce0ba41c3826105c6111c22b8061081201bc0cc859b02ae054c04480151d0a06243b285ec802b00e415f8219008e1954723810b030a0c743af802b1bd600545b8419988f6066407e447b9d0a14e43b281510bda0622204ce19070a1a94130844708ae018413283f700220e2c0b3838705c61d842de85ed0f0e3a140c481510a710fde1fb86b30ee2386416e838504c2059c171803908121104280847b0a7a1d7c2cd8c59005601bc0448deb0dbd10261c286a5070e1022209c76b00dd0fde1c286a51c320e1c65f815707ee10263b287210a0d0fde2208534870f0994130800b1d5600441c58dd0870b0e146b18e18870b0e1470c86d50d610e160b38e49070a1aac36985c2870b137426786ac82cf0e1c0b382e307ee38641c2840908261a043588445095a153420385f088131dac1c283f702ce07dc171806f0dc21ac435786e70d021acc204802b0cce175a370ce1902ce129c22189388dbf152c4f4469b91fa152a1fbce1907ee00ac3b6806f09b6059c0fb84ad070a1ac435786e70d6633e2340c7111c15) (ReplayFast.packedGroup 6 0x36ec0a788b5118e3a040b3cff11635053e0058fb512b22aac64240a780ee1b3c053814f0e3e1a846bb897d15f9053e03b81f700721d8c359814f1546002c54a8a8115123344535860302a7146c613414f8016029c64d81330d661d8c04480390dfa01dc0fb806f029e2a545408a271512334463a83930c06232c46288d10ffe204c3c58153142221341e7851501ba0dd452e815f9556092465241538016029c03c8a26829f053c0738551190a346406685e918362dac0a9853e829f106c0a7815f116a231c0e38f7e82bf106c2b28dfa829f04cc03b81f71b7631d446588c51692053c4ff8a211ad2288a0a7c00b10262d243ff887f08360e4c0a7815f09862134398840502f229f430d82f282bf399c555859b184e3294124837504da180c7fe414f8726106c0a78aab08923294124837504da3ab47fe414f801601dc0fb85210a460e4c29380f30836130c7e58731080a29f4506851713e903fe0668cd281ab002c20d807703ee035443b84591d9a15cc4158a271812284206ac41b010603544a28f4918ea232c5a487310cb2359a06ac00b152a289c75f89c2814f1bf403b80d5029e2bbc38f80e1014e002c2f4854d0a9e25644bc847915fe2c8a053c6fd15de1d8c03b840700221d7c13280ff0d62110c05341578656196439888b510fa3ab43018623117e1e2c4598acf10ae2bd40e281cd10b2344c1ea852308560df43de87f504ea0b0c2cf857309762e741ab81518232160a0a7caa301ab0084005803915021bf43b1808919362a5403b8cd103ee1acc63a88cb0ffe23443c5814f01aa180c5448aef0e3e03860708b7b0021053e099807703ee0b8c16e80dd8016284429085230a2a246c20d858913f2130c53389a90a2e07140e681950856313206ac00b0ec62a5403b86b319a2309a044c00b1fea1da4776408380160d0c5088e83147500e601c8aa300721bf436486a900ee1d8c037808901062ee4053cf451909022637e86c901121aa405380770bd61d7c06a8bb9029d035637e875f0d92022435480a70ed213ec55881dc814f2bbc4748265002217ac053403980161bf436486a900ee29343b180210ac629747a28039115900860058020814f12b427d8b230aa90226364870e80f3002c3b48a3b1e9e039c2a88d190bd6085403e8a8912f20b6c4ef8fc713f21acc3648bbb150101be005895880d7002c03b88c719a21cf2034c01918e9019632c8b6080bb002c7a740558d560194354403989f63b52016c2c7114900ae132840110d9002e3b8800a8047114407b400b8eca002c10b8055031600ac3b5806f0486002c10b8055005a27b4517800507a620ac46b8dbf08aa2d5c2e3802306c217e2016c0390cea015402e80690059017601c8f250056002c3b5806f014e01aa01cc00b0ed601bc02a87650056017415f8e7d00720aac0358e3908c2302a035c0550016085c044840b00f2317a02ec76500ba015606a806b0ed601bc06e82431482156c52982bf00a903760358363137a1ccc06785ef008e08ec63283031d023ccc06e406b9d0e01aa084c07703ed01ae3b2876b00de035402a82db011200ac0058463129207bc03540d58ed60352081c1e11dba3a0207bc5870b3e160a040c54d0102154206ac31700dd01e600288d680bb002c60f4055808e002c10b876b00de090c03c867b00ba28dc52c89db12261ccc3b2831d00563f6c06a803900aa166c71c8531181227d45c789be81ab002c10b852f16ce27d47a58005105501763b5806f00ba090c0058217145e274c1bf8c83167e232c5ed8c5101aa00e203cc76b00de090c005821700ba28bc4e9837f14b2295c6418b3f11961ffc5ed88d518a227b416d803880bb01e416d805c81df174c56e405d8eca017401c4079801633c410b406b8016085c01c8e4b19fe355c480405d860a002c10b805d00d6252202ec00b042e00ac182805d00d705dc0c5405d8ed6002c10b83e31aea231c182856b0b3614dc460876b00de002c59f821680ab14e429a8bc90ad5006e0208c8680171dc4005801b0f2100fe00c8ecc803f146c6e98c74802b01ac129400b8e5e191c20982e30072106c02a88d911ae1ffc5ed88c7003e00fc16e800b17320c7c588859b0941002e00a800b003100fe121803e803f106c00f805480170b8c01c83d90036002c4fa897508162f0c4e4405580160b8c00d8015011239a200fc8d7118e1cec1d28739028e2b0c3d088d917ae0b8c01c83d905ba1d2c005801b002a0dc425589f513ee27bc477860b0e4e0d144f584bd08e2097c13784768037002c00a82e30072006c625801f0ed61d94037802b00321dc402a8a35083a3da44ec8a7d07b20c9c32b81f916e61d3c2ed873311b227cc1b1894117ae2cf432440558036007c00586ed003e00543b2802b0016015480d82e300721dc402e8a37064e402c3b5801b00de01e400c8c4b054235d202ec01f002a1d94015800b00aa406c3b8807900361dac037801905c6312c01c86e903f2197451c901505420c9c40388d7061e34bc81140558ee201e400a801b0ed601bc00c87650056007c0058c4b00ba015451c82eb139d015602e876b00de01e400a801b0032002c17187650056007c625803907b2015470b8b730e9e0d14475859b11b2235c25e8535094221fc46387a108921cec5fe86990c4e051c0d2852c80bb1dac037877100f2)) (q (ReplayFast.packedGroup 6 0x99c19e811506f511462be837a80471a7c2bf82510a42008a225c6ef0de21a1c2c18115022619fa1bbc81502260dda21fc6b70d7209d4133860506ea0ddc347824f04a20454228842b067a112c235843e888b11fc200444391ae2f0220ec6170ec6077216cc7151c6213dc3b48e7b0cde36ac16c441985b61022209c56f08a50a5e30582971e11103e30586eb1631102e0f18292881327ac2b78088880f14546e98e14864f2a9408d8327030906ee02d81ba80ab23a402a44038af2170a200c5790be10fde2bc84b687c315e425941f78b2e07da1efc58f03ed0ede2c981f6825b04b40fb4123824607da1d8c5b503ed0e962dc81f6823f047c0fb4125824a07da095c12b03ed0e2e2db81f6870f178c0fb4385895e07da1bfc5df03ed0dbe25881f686d712a40fb4001800215ea192c3251bc90da6013861486a30c9c28840e386a2038a1b3cefd01110d8e5c080e086c30b244b443578cfa30a2012c0250a590c7e18f8e6e86a70d64767428f86a60a3a1a1c7031d1d0cfe4a8861e866f3d64035433187c2025a18bc331029d0c3e7ce861285d73dac30f42cf9cb60382164ccc30c250afe2208f16857733240c242b99e0238d2147c0e7051d0abe6c983371dd90aae189874d0dce3752150c59503ed0a3e108831b063211f476e82b90aa90a162cc81f6850727ec07083371479000e5f5800311ad002e005868a84f7002c1ef426d80160ec2135c00b0985090e005840e8483002c201423b80161b8a03ec00b00f908de005866a824f002c09342278016370210dc00b1e15085e0058ef68413002c74641ef80161d620f6c00b18d907760058d94821f002c0874101801604020e9c00b0b1507260058588838f002c5544095801602520d6c00b035906de00586188333002c5c941858016277a0bcc00b1235057e0058a3a829f002c547414b80160dba08dc00b14210466005877281c3002c54a40dd80162932064c00b14d5025e0058a5c8113002c4fc40878016270a03bc00b151101ae0058a8080cb09041b2804480272604009404980162fa4015c02b00b900e606480388057019416e802a80732ccc08d402b80160194015837100d6021c110854101c21d8c044841b007201dc0fb86850986025c02488b50e6210140708b6100d50126005841b098601dc0fb88c701aa01245bf89f481ab2dfc4f2404980ee07dc4638c751636231c20d807703ee1d2c34283a31eea0e9c1d288ef02f21afc02482751146196439888b3159e22ec445885907aa10ac053c1fd18e6143c27786f8812f002c20d84c3123e2a0c5458a1313f619643018731116a22cc45f887d0ffa215c42c8d13159e1e2c758852307aa01e41d081570a1215cc25f84c50c4a0714215837d0f7a1fd41ab82c301ee2e7408c40798a46145471e81c508561fd40488193032a145a032c00b00d6021c07087630112106c01c807703ee1a140328097098601e448f8a2915062a2c509845913f60e4432c86030e6238f445a88b3038a205442c8acf08560dd41ea82ba80f301dc0fb85a10ade2924005841b09863fc403c4097829e00e43b1808908360384043806b00ca01dc0fb809701ba22d443e88c70296196458b8603117e1e2c4598acf0442284c22c832b061221641ea81fd0a2a10ac52f87f5014e03547498e731e99053e01c876301120384043806b00ca01dc0fb809701ba22d446385a1167e074c01c876301120384043806b00ca01dc0fb809701ba22d446385a1167e3424053c0a70072399c55584d90831052e54585a1114103765b0865910f23d9204bca83144229f4505894107260cac03c40658d0a0b6c110807703ee019448f8a2915062a2c4fd83910cb2180c19b8af30e6222d445f887d0ffa205442c8d130f163ac445b85150a460714215834f0fd61fd43d58fcf0122065408b4065883601dc0fb8ff10b42019453e89f3066e01e62028b3880cb15bc4f5833700ca2ce2035c00b010e088407087630112106c01c807703ee2a545408cd102961624035882b012e00ac513807900dd025e005841b0b121cf446587ff13f22a24301891b1422130c04b872d038a073406e842b03263132015c0870dfa3b1c01585ea8297002c03b8763152a334401c80890dfa0b745138b3f0726231446888130f1629342b18a5d05b628441e78c0906ea057c4e1413180163372043c0a70dfa04c46f1807703ee00e43b1808901c2052c0a782db0016106c04389f913f6279c7598cdb166d021e005841b02ee3fcc46587ff169206145408087144d06167598fb482ef002c54a8a2915062a844f0414f801601dc0fb80390ec60224070814b05b6168454a8a291506278455089fa8297002c20d89210b42052c09ac00b144e277c09a810e82973acc0a58f6a82631bf42f5875f164e04c474480108263002c07080a70112106c01c86fd09f613dc34186ad0e520a1416c40e1814e1bf403b814f11d238dc0988aef0bd6327c0708ec71c9e2612098c0a70dfa053c4748e37026205dc56d8677059226120c0c671023105de22f864c829f002c05381310dfa1aac03b814f12fa0abc0db805f1d2e34e433b821902ee3d3a0b3c8c700ee059c0fb41778bd6387c3af414f8016029c0988763011200e403b89851c2235dc49284450cae053c54a8a81144e33444ef8b3f11961ffc46a8e8113f1053e20d807703ee) (q (ReplayFast.packedGroup 6 0xcb41174135852a094a07dc3e905f90286191808680fb01f468c4023804602843b48612804700840508613004604c410c86b3021201ac3b180e10b42057c07d8423046604d433e83db03b22c8c7f085188467386416e869101120724135834a81f70424035876305c603ec07085a102be187c1c98185046602240d68875037a1a4406e83b505532ac47ef8d188467121c0374219804601ac05086130d6608643378d4706861c0c718823309ee135a119c28b0e5208cc2414219804601ac05086130d660bbc0efc4191cf619bc6a383430e06077c10c82d90552135c39440a1814204c214fcb85170e0e1c094406585ae019417f424d8ce61c1c10782cd0ca61ca415f8630843703842d5821a82e706143a5811b03a607e40b941f58ede03820b9c11b02be0c9c5ef40a18e96008c035814f0d6602840b980e10d7a1aec0fa861f049a01dc005829f0cae19f40c2818b1fda0b6c08d429f87b61d2c070863108ba0a7c740818a853f01dc0bc80bd06ae0224099800504ce235c7148ba707ad093630f80e10cde0f6c1268e8105ae022400288d7053e03245a68b77155e046a14fc66f16f6135c39483190dce2b1408d424d9a8e187c3a5824d03be062a126c61f0e9619bc1ed83190cde0f6c6ee8eff031507d6011806b0d6610740fa41fb8cde052c1ab81d9043907d60b980e1004601ac0a780770016111412680c904760b745d788d70f42231c46c8bd702f2022464c8cfd0e1a14ac3ea88410a52216c0fa8d890c162edc639847303f606a20facbaf11b22f5c0fa854308ed093603b80e10d761af4221818501ba150430580e10cc6112c445884b0a4e05e414f8009001a093214fc88b11b61d342ea8ba71c52221c3d0860b06e20a7c00a843b0d3d112e305844a853f182c1b88179110e222c46387a111b61d347148ba70baa00545d0884900a60b7464c8088802b0a7c00a424d8c1614942e887cb108a07d44a68c2d110e17542e987a1049a0cf2222c0770c163b2c46c8bd7088a061406e866308972f8c0ee444580d6110e359867d087f0f6c70c4423810e15c406e43db88b618c21dac571010d0776171811a82e71dbc050414b8ce637d2050c023029e0ed40b9814b00ee002c0af83db11be1e2c46e88d70f42205446c8bdb010e02840ee837a8817156c06441dd81c2057c03586b307a607743928c5901120e44003837503c609243a3829283bb18cc03540a182be01ac3a581790236074c205861f18a206141d6808904d62bc47268e050d860e441ea8e7307a202840fe841f06ea1a3c0ee82c301ba13043f8846f05fa174c279440b8e96074c08d860b01c2057c03581790d660b74044826b0d8639cc57281dd030a12e46a683b904921d242058c58829705cc04383b501c2008c03586b3029610763378bfb0c61052e20e86b3084616fc2e0866f06ae18c4023845b0a66375c18c814a88471074359874918ae370c4768538883b033c03343b58e960ed21edce2918e20f640db43b58e6a04620eec053113a1b1a08ac65b01b903c61c3837f0021008e011856301b9008e30b81dd0ede185c0ee8097083a1acc011838b01e214e41b981150a690dce1ef8f3903ed045669d8c430a060eda078c38b0e920e3c1da83b901e208ec29c861301660b8c0e98b350223022413582f481e30e2c0784023829e107435c86b70046045408881730c2617340af83db0ea6237c3c588d90ffe187c0a7860506e60dee171861e86e70b740c6c11b0b9a057c0bc808904d6339c00086c3030310ac13a417381e601ba088c1150c2e0774011861f083a184c2e6815f029e1ae435b860502f21acc08884990e9a236446b87ff0f421a7c0b9859b0b461d241da8299050e0e3c04487b10fde094c00481a505e60be419a80c082e7053c2e6874d11ae215c24c806d02f215fc2c181730a46064c0c041738b9a21bc28580dc82230454011861f083a184c2e6815f0c2e07740a786b90d6e1acc088807718e2237c3c581730b9a31c40bc818d10de23645eb837301b906360c9818d0cfd0dce32d848916b905ce0af81790b36168c3a483b5050e099c1c780890ff20cf41ee818d0c5e108c0d682c28223185c0ee80230c3e1074309814f0d721adc30286b306f610fc1b9815f0326184c2e6875311b2235c46e88df10fe215c439878b0c02044403882c70ff22154047848d0922189416e80890742072c5d241118c2617340ae811102e6160406b851b0192153c2228550887f1acc1bd85cd02be05e414382670ff20cf40ae83dd031a3c043a988d911ba237c43f88730f16137c300848d0922189416e815f0112071c0e58f4c86f717340af81790b36168c3a483b504ce0e3c19e815d07ba06347808753038e2ef208ac14f0d0e107430986f100161bbc373861703ba008c30f86b90d6e04541b9c2e303a5045630985cd0d661d4446c88d711ba237c3ff885710e61e2c16e85cd02be05e404481c70d8604541338ca7071e1d242b8859b09bd071e04481c7035a38d40c241158b9a0004361826704ea0cf4215862f168615fa011c41d0c26057c221841d0c26057c1e985cd029e1ae435b860502f2205408a80230d1e11443aa4023883a184c0af83d30b9a05e40a786b70d7204543a988d90f42215c40a86050d3e008c12885a301ee0dcc21f80dc822b215c40a85cd0dde1bc4344844b0b46) (ReplayFast.packedGroup 6 0x46c6b987fa862b0dac0fb80c3818604ac79b430f824a0c1c29a415582aa0534183853c8347068c314430783ee34ec1db40838dba1d22033c763046a1c9462c838b00ce020c03780cf05b60c1c0da82dd0e62118c4598b1f1662345a11ace6700dd019e16d806681a308d429e406781a2019c08d815f0ec61b2c309806f1cce0e2c36d8e8b030a23645ed82dd0c3e043c37d86a9124a2aaa068c0d10ec6184a068c0d10716046c0af8e8b11b221fc0338023029e01ac0378aab18ca11240c28c5b032b19a406e40d180ba06540af80831cce046c1ec80d11d16209c1db41958236057c1ec85c70ea2020c068c8df0f16399c043819508420e3c3a48d6f0db9019e392806705ba03442ff83c10e92117411a408385b6020a136c1f1012a196c6164083810631941364307877e0d7a150c32b1ec90a56776815e84db0c9c553815e84d732d45618a9884871734617423f86160302116c5cf067907d60308c590a7205543a440639a3218fc0318ab0835f0e141ef41899b6e1532096c1990d5503f634e86990dde1272077c637099a0dca058c1f701620f7a072c5a51dd1030e09281ed198204b205bc9650d51028602e826b0ed2205c18e826b0486028406180fd02b601dc3b780e10d0a0c3c06e82d7011205e414a80e50312195c33e83370c0603bc0d78181016e07040fa8c91067a099c6da86c1039a2b820fac0c303da205c135876f01c2022446b80051c32187a0f6c36f0d5107465ae8c7308d211b41a7809906de2ad422341c187d21bd40ff861c816f32644628b1f016e0fa42c840b79932231458f8c910c06232c39687ff10fe16bc1d5813301de150419e82b50382389c17c8b09016e14920e0c7e90d0a34b40f6861f07c60c520c0c60301de03840bc85a10b9a24d40c0804f0756267410b88cb118a1bd43968b1f0a4614846488237067a08b40e2879d0fd2095a0c0c5cd0c0606bc0778181119623643228c91054e19fa0c0c603035e21fc0c086c1039a188a0c0c6030e5a24d4143827503021fbc21586f504ae07140fe87a4835f2f2c55b8bb4833707f40d741818b9a33e43a6818111b1062616b84e883032f5c301865b0d7e1cb46398180806f19f401b40e58ede03843738f370dfe0cec0cd80e50c3e136c217838f0382062409585a10b9a085a0e0c0e10b8e0e1c2d0821682b70b5c33b81359a72132c67a81c081fb0c3c40b80a1048609ac01180fd026a1dbc070815b03a21b9c780870719f203941fa80f1064507461358243018603f440b867701ba0b5c39481f501a61354269853503a107d623f864c82b719dc0cd8f01149504d61358243018603f440b8023061e0a5430f83e30cee0b5c044876f01c20cec1cc8ef3126a192c373810d0b8e1ca44b2864d0542135467a40fd861e205c14a8089001603f430f833b04d6205c0fa40fd902e09ac0fa830f102e002c03b802304da037404480c3052a090c0ad806b0cfa056c03583710c1615040bc8cf9047e236446b872d118e1e844358c990b521ce4472869905320a1c07e8d850fde04d4078423f99f21d3c63883070b8e03f439c88c7110e190c245847681fb166c2d580fd012d056e305865b02b6221c46b823f0c850cee0028e5886630e1426d432382560622166c6a905230dbc70c403787b607640628036847f0c1c3a741ed8d5232bc1b5806081fb0f6c0ec822e8187205c14880dd03a209ac12180a10ede0c3c0708089063a03f416b86b3052a07b43668c9b033a0334166823f0c961d441c7839911ae187c76683a5018508fe2e385cd074a0f7c492853e83db09ac12180a10ede0c3c0f680e1063a03f416b80dd011205e419b86b3052a09b4113805d047e21ec574887f163e233417684a30e9908fe62d86270cae196c0de8077047e2b2c105820f08fa327c178c0c501d1054e0a980c885b32b2c01d854e83db028422480fd063a090c13582d703da0b6407086b3052a0bc401586cd19360c3c0ce80cd059a14fc2cd83a505ff1ce42e68d3e85e3112407e826b01ba07b402e848f090a1da405082d901c203f4113826d01120cdc359824304d60c74187815b110e235c4d080770cee2b2c5bd899508fa00ec008854f01d2171c062874d04162cb216cc33b0a69028614a840d014202220e8c563066105ae0e2858c82b721f446382f081870494174815b01860dbc0fb40fd902e03f430b8295048609ac18e80890646021c148830f05ae1b5c5b186d90d9203840ce82cd04da04cc04381790d66088416c84db0c3e00141cc898d1de63c9c46b864b119605ac1258251049e1d3c5a287ff05fa0cf434987ab0f9a1cb40e88411014a18aa16cc19d05ae1acc217838f07661c6439d864b0c3e23142e3823b1e4e2c7c0ed82490e9e00446f6800a85231da413541db833630d4072829103b6062215fc7171819065e0cb860081fb1acc13586d716c61b643648769061e09b4121867d04d60b5c14a8817063a02240708323010e067415f82cd01fa0dfc5bd8077001638a43058b7311ae0d142cd8005092a0a84092861e859b0f341f1842f1d72187a07ec23b01921d4432588d7071e0e6446385570c3e1ce404b81250b3603f215fc5cd19f2002c1528b7b01910a5640b811a82eb0dac1ef407b81ca066c03d8175070e0622119c12503ed06ae03781ab055108be09683b6825319bc09442198082))))) (q (q (q (ReplayFast.packedGroup 6 0x22d445d88b3117a22fc1b8887d0ffa215c3f18b1f10e61e2c34a809d02aa00c40c981450b9a06ba0aac067147a39cc0aa82ac813b014426284c7097e189417b872b0c12181c6c885850f7a02741ae415580ce28f44f082cf0d661ae41608a9103e21bec32a8e65063100c60338695123e142412f84331e6a00c2045cd930c760664293841b036a1cc404588b5117622cc45e88c70ffa1f8c58f8acf10e63f2c0d986c10d7e26740aa8267037e272c50d833d09c617642d086010ae618e20dfc6c10e6222d4463899d0d7e0a1c3fc82c504ea20e43ed82670d6a22cc5678b1f11761f8c3fe887d039600341158e3d143607cc39b833d0856176421641b380ce1cc445a887d0ffa3f2c4598acf163e106c31d8b531426286c0c584ed0b9a1adc26284c71a1a10b2045c3050836364c31d8731116a22cc46387fd163e3f2c0d9899d0d6a1b0435f8005050e209445185cd1662169c5a0400d839630ec162822b040a00340008609134a022a0d9c0671dd505160a2814705f506be153856f045106961d481cd112906666428130829b0534022821105720fec773418f8df60b320c6c2f516be1d020b9c3ab1672051457940c3824a326c0614155864a15a44e5414d85ae19dc5c6414b8ba61bbc61740db8a42148c1be836d0936036c07b40678ede019a09ec12504b104b61ad87b6821f0574307410d81e206bc1db812b0021020623e808081db147c1be40db8b9608b2047cacd011d02e61ec88b51166216430180b8817f0fc412681b280cf019c05f813081a3022430983d303162eb407640bf80ce321202cc34100b102e658f8acf0d2a37942684083884a2224210402d805a1bda033c7630106184c033808902be02e406d86d1017e187c1c883d301a22f0446b881506ea092435786ab09fe1c6c1ed863108ba0f82068c067010602240af80bf0c3e0e4405c80db0da2184c1c5812d1b4e315c068845b00ba043418c818500ee057c1e9810f02e6201c37388151b410436368867d06ae2ec40ec812312320edc27a8ec501e102fe05c80db0da2020c309815f033201dc05f82e302360d440c2867d176218c40f1845d18b23d0206dc0830c26019c044815f0046053c06d861f07a604f403b800b1842182c578834511b21cb408684950afa0e2c0fb413d8106036c30f861300ce02240af80b900ba04f40a580a106660b9c0c2414b8b9a022436b8b651b8619bc0de8b7b01a60f4c1c882f31bb21fec15e8b1f1bde1ca209ec12d0171036e0418613029e0374033808902be02e436b8199081604f433e80db07b6028419a82a9010d04f6041807700ce02240af81850cc630f40ee40db8106184c05c81990016008c0a780770c16037436b80db1d96235c3d086970816019c044867d07b6076404c813d055201ba09ec6131d96237c3c588d917b61ffc0af817903a6046c72686c303fa0e7c24d40db829602e2063c3970279020e3b18eed0106063406380db1a2e02e436b8067055e05343fd88b30e620bac32b85bb116d05362e68b1f178232a450c855b055628744bc8ab11a11036e041818d01721b5c0638067055e185c1c58749071e315c0a688b5117622fc06d87fd102a222c3c58a5114563e9c546865f116e0f44110867d0a6a06f45d88155060e2a4c030810d052e103c1388379065e0694707414d87161cc40378657031d036e03380c701060e2c05c86d70e922a8c62b88b3163e036c2e3838701e20c4c79b86ab04b607d206dc3b707be05342a940839a2e019c05c82af0106070c4598b1f0dae17343a681bf0dce036c1c086aa83871b5c398806f0cae0f6c17480c50ee906fe0df80831d960c5a0dfc0c716c1052e1c58610818f019c05c86d716ca19bc1ed819905d6062c0a581d906ae31640634199817219bc36b843e831b019c204412d8dae370c5b2838b0e920a340fa40b98ec602e208bc56f08e904460c9883c81b71d3437385c8817f0e2c3658749062a0ee205cc0bf01b60174033812d022e057c06e808900d6187c05c831d01420ccc19a8185010e0a3c55880e71a3201dc234850108022f0432d8603030e23644cc831a8173019c044861f02be0e442a08527017201bc55880e71a321404200817b183602cc17a87fb163e2f02076c28f010d02e62e6815f0c3e0f4c04483911952046c088862d11b2235c46f80ed17b60ddc3c5809b047e0f4405c4117852a149c03380db025a045c157805d0ade27ac50c80070c5a2f044da88d9051e156208bc2af0b9a118c65488d911ae237c3ff8bdb169220543c582950ae61cc4175856f036a27ac5238a0304420b4c1c88fa9037e0bd408b8c7b0f660b0a096c0db071614e429a892506e5036e05f82e300ba019c04181c301b601ac03780f3011203740af86cb0142046c0e98e8b0706235c0f8818d09720ee40fa8261025a386414081990cb601da0cccd211a3606140de8292831b02840af808902363a2c46f878b0d8623643ff839f02f2149c0c6825f033210dc65788e9021602620a4cab30291070e04180670a4e036c06e806b0046053c113806f01e60b8c044815f0142046c0e98e8b11b2236c46f87ff0f160e7c0c6844f092e14342cf84c881b7017403382af00de036c46c8b490e6215bc32b84051492070c56540db85c6020c2b78300810701741c5806f0a7214d4066808301b60ee2088c15f0222) (ReplayFast.packedGroup 6 0x2f2c64c829910ae0014133889f04be1ee40638d850fae09d43d7808b04061cc44598acf163e20843da85b109a20fb418680a30ae6037a063c73111662c7c2e68243010a148c2d082a70dee13ac5a78150811704f40be4069800227d4551841712261cc445a88b3118e001458f8acf179632646da8a2304ce097c44f806910b2312c30284370186169c04585d317a2027619282e31419022e61782e90dce02641b786b1050a09940784069963e173404285a10b4e10b2028c067083600040cc852713f62a2c54c86590c061cc445a88bb116621f43fe87a111162c7c5678b6900ae02745518541018e3ac4075837100d20b8c509816f056a0b1c0388d8510921fbc129808b0d0a030c0288ead086a149404f80a315e615b41c783cd05d20e3404c826506de03c414240518cb21cc44598b1f0c0622ec4458b6900ae2b3c0b782c7113a0ad440e87b1116a21f43fe8eb10d8a01441d782f5027b15cc273408b80ce2a645488f8d034e10e45d0406980ce196439888b51176222c4598b1f00ae180c5b48ecb00d2324404540eb80ce2a2c32c8731116a21f43fe8eb11176222c4598b1f00ae180c5b48acf102a28a46f882b500e21efc3f780eb14263c440398cff1c522cc40fe803281d7019c54586590e6222cc58f86031176222c5b480571be20ad445a80c70a8208843d08527060a03ac34280691b0a02b42348ab11edd03ae0338a8b16d20cbc3ec82c710922a447c68ecb03522eda063c067151602be32c873119c622d204ec06700022a2c32c87310c0622d43fe887d13f6247c20d8b5306c6062c2f084c509d9020e32c873111662c7c45d888b00ae22d4563860310fa231c03c88bf0f1602740b283dd15a20ca4041409d8cb2180c5b48057090201c41d387f902822ce203cc6c10e7609fc31140758cb21cc44598b1f1176222c45a8075073a02ba03ac8c71cc219643018b69158e18341e28e2c80d3019c3fe887d0c06196448f82c7065e227442c8eb10856071403a8b06806310ac3fa400d83e20192000cf9b00020034551806f132a012a000c1b50002003439888b5118e042401580688003019c0068409033200ac16a813d0062019c000822100562a4448f81090e6222d445988bf10fa1ff43c586210c462fb40e280c714521da41718a3d1426345442c842b00f20e8404e8274818f019c110891f0212213421587f50ed2293c51e844f072209d406380908003019c293803100ce1da451e802b15221ae435b8221123e042439888b5117e1ff43c580eb14520b8c5098d1510b201e41d08275085615cc00040eb80ce1cc445f878b116a1ff44598769147a00ac54886b90442247c084884d0722345428d807914da03ac509413d80ce003420489e116a60b3c09e814314521da41718a3d14260e8471e4143872e350a09ec067059e102401582d516a627846c688b510fa18943fe88b315220d8c35c86b7123e04240cc8527053209d43d8883905ee345442684e70aea114a006c00d1a2d04660f8810d81460c32046c3d90445009e0338118801b019c08c8027001a19dc551806f05b226540784027801a364c013818b144206d40338a83027a1cc43bb88b30b362c7c5678aa3021a29fc0a1806715061cc445a88c70e760ea44598b1f0f421ddc2d785ad121e052c2ae8247011a08320a1ca1b05c6282a09ec6b3031e0062013c18b033200346c98143028a06d42938731116a21f446380271b6a1cec5e583ab057609d40e5856f1072313a086c18f021a1b3464d83f304ca04f20a2c6b30032063c175414380ce062c0cc800d1b260b3c4f08b5314521cc445a887d02860d8c6a082d5089205f40c780b319360e9429e414380ce1cc445a87fd1452247c20d86b3031e2a4435b84ec826b071430d80b98a522162006cf9b1a2e00346c9802d01721cc43328135154628b403785a1051e2e6474a8a02826b02e43988657005a00340cc8aa305ae01040378cf906ca0b6456586e70a0211f461282f1080102e60338119005a003416b8677116a231c63a80418d6604d400c40318cca293a016c0671b7500366c9800d150a00b40da806701262a0a016c1b500ce2a0c00c86b30df627640d08a210d5212543558731116a231c4ce88b3163e215c342890f0c7616842e682430c8a2cc42c180cb054e193c0b4851b005a12e41718a6509c20f840f08280801b019c6c98199001a2a644f182c9039600c43bb81a30b3611242fe817c8063019c54c89e31b1a22d43fe81cb00622c0451f403180ce2a644f18d8d116a21f447a8a930df61acc3548495118e37f46da8923133a0a1c3fc88bb0fc6072c293841b046229446c688b510fa231c6fe8db5133a0a643df827510ae1ff40d081cb008200040be82f308561cdc6c8400d801a00c40da80938b421dda018c067001a364c16789e116a60d8c39881a30e56181445a844902fa024c0a18031147a05dc05c808b85c6284a018c0670166278420d808b0061050e033809d889e293a045c067059e1cc44598acf163e18ec0cc8395145217341718a1314360974216403180ce050c48f8287103e17941d7400d9b260664293808b006206d431d8731116a231c3fe8fcb16fe1b0435f8731116a231c4ce827510720a1c3fc87db11662b3c58f88bb0fc61ff443e89cf001a0c940df403180ce022c6c9891f059e2d4c51e873102ee)) (q (ReplayFast.packedGroup 6 0x69443f80dd00ee1bec34280df02f21d4402a872b0c4600a40e58133030a391464d896480ab20cc21681690b0100a643f8bb50c4609d40e28028802f037c2d086fb00d61acc02088e900aa06140e58017071e21d200bc2e3002e06c20a0c001033201ac02b80770c26022406f861f000a201c0c58677029a35dc08d81f100e5010616b86770081019e033821a827b019c201413780ce0a0a024c0670091045e033821681fb019c78840f780ce0f22075c067152103860338a1281bf019c07040d980ce28f2061c06714bd03060338a8a8177019c54c40af80ce1712056c067150502ae03389e080db019c514405780ce184c04480e102f218ec301806d0046053c00586e50116028c46588cd118a21fc5eb8899163e2fc43118afb0e4e015c0b5874c814733e437286031796301c64c859b050e099c3f7809d0b8e174c2ea83df067a12541a28afb0546200c44b409d98e230b446b829d2011022e301800507320cec454888711ae24c45b48bb700ae37c40e2877c80db019c30986030a82106c04480e10a4e1a14027837100d217340368ecd18ea33e443888d71196231437986f50ea221fc0d286230c420714051809d0115028e03380e118ea23144198179097611345e380f70a4605a411b408b80ce03840bc827504ce10ac19e8c9101bd01b603386130b9a0dc434286030a82106c07081790d7e01b446588c5119e2f5c58f887316d2015c3a8808b013b027417e860f10c6060403385cd01c216840558601032215da04ecc9103b9022e2e68b1f0ea220cc35f86c10b42014c0288849067a32440b480fd06a901b603380e10d7e1b042d086850c2605e464c805100da06040ee406d84ea1734301806d10e2221c46b8b6900ae1d442fa8163067901b641c860310fa344c42c8453143e10aa034c0310186136c1bf809c809f019c301808901c205e430f80050732221c46b8b6900ae37c41978071067a1ebc3f7804f00d21cec0f7893111962314696872d10263ef409b84e680d30e643608051193216bc4628df310ea204c09b8262809f019c07080890c3e0e640bc804f00a21cec0f78931119602d40e6887f06d1014636084b4809f0e642d780bb1be500060008f9a807f030c018833103ed00c607580c304b2098470c806106de0e940fb400180ce0004027810900622a2c2d0802b0032105c3bb403180ce013c01586030cb2102408480010e6222d445d88bf10fa1ff4445878b162e00fc5488d5917da014451e80690742064c14b82f3084e072c0e28031058501a603381090cb21cc4301802b1ab2146c45a887d15222fb445f878b1176222c3d088570ffa22cc0348a2905c6284c0ab86b704ea10ac0e281fd18e61a243ce40698cb20e4445b8297038a036c2158edb0d6e09d2028c769009f00045b0806700a200040cc86590e6222d443e88c7162e013c54c89fd147e00145cc826b1456166c2d080c3052207da027c0670cb21cc44598b1f1176222c45a88c710fa180c02789fb13d201e407a80d90901013e0338069147a013c0368aa2809f196439888b3163e22ec44580570c062da407a82fd0fe222fc3c588b50ffa013c1d0819311920242036c6590e6222cc58f88bb1116015c3018b6901ea0cf43d688b50ffa149c2b9806d0012030471d406d80ce27142a086590e6222cc58f88bb1116015c3018b69067a1eb456788b50a4e2164273817d00da0f643a782550ad901b60338a131b8a02b2034c0690cb205ca034c6590e6222d4463860310fa01e44598acf163e22ec44584811436001407a8321142d0146000819900a201a404580af106a196439888b5000a28ac43e8b1711662b3c036809905c6285204ccc9303fe0902036c0670c06196439888b510b221f446380791932031c0298849050e228c41287ef04ea20e412f80051176222c3d0852700da32d45498cb10c4631d421a8453038a103c5f7406d8c06196439888b510b2150451588b3159e22ec44582e3142a196420d806d07de0c242b681fd01460d742188e1880db1a1441f860302ba01b479b86f905d21904639843908ea10ac1a781d10132326c1b783a50465031e35f85ad0eed02be32c8731116a0014301887d118e01e40008b1711662c7c45d888b10ae1ff40cc8527158e2da45f28c99090209d414380530532097c2ea8c910f5e1f6441f87ef10921d44638825702d22a8c2a080af018e03f46c282010a1e10e408b40fd8a42168424f8582818f05f406384e681d70ec4366831481bf16841aa40c7839624a45898bcf086a0d3a045c05100d219643018731116a21f4463807900022c5c45e887311662b3c58f88bb1116215c0cc852713fa2b1c5b48be5018e3d4c2a0808b1a0216bc4f38c070e7a04e409f808f05c627940b7833d056a037c3e788371b0a08840e78625086a104a06fc9e513920d9c0fc830d0872028c292408f8b5e173429085830c02127c2b7808e818f02bc034409d870a0a12045c9fd0cb2180c39888b510fa231c03c88b3163e22ec44584811be2279c32c8481192225b2034c05100022a3403488b508cd01a603481990a4e00044fa8aa3082e0014511854108361cc44598b1f159e02744638db512262f2c64c829910ae0014133889f04be1ee40638d850e6222cc58f88410fce1e8443e872b04a6022c2d386b517e239c407e814909f9022e4638db51226) (q (ReplayFast.packedGroup 6 0x2240bc80df01ba198c029814f0046002c305801511b2235c5eb88c70f42190c435803f04de1a6200ac61f01be150404481790a4e00540ee4053830a000406e8663083602240bc80df0c2e1a1403482e30b9a168408d805511b2235c46e857117b62f5c46388571d9a21cc5728c990c8a032c1f583e90c9e1cac26089b1032d00be0178026803f037c00283d311ae2d5c00f402f844201dc309817901be185c017837100a6032411d8043029e008c0058baf0c16236446b8bd7118e1e8464c85a910d600fc34c82670fce223c14e809d08ee11c43364053805e0dc403b817901be149c2a082e30236010c0a780230016182c67c801511b2235c5ed872d118e1e8464c85a910d600fc34c869700a61f9c21d829d021a1f1a00accf90c162e9c6488e29028a0fa415a803f119623343ff872d1132361434c801504e60ea4179403f993216a401f402f80ba187c06f800511ae37c403b8ba70732149c2a08017029e008c005860b18e23b2c714898d06760f341f288cb023606dc16387ff0e5a081c6ce84310f8d005e33e86c9005e07641ed845d002e0d5c2e385cd074a048c1db400f804e2a8c68b800f0316106c1758065011622cc58f88bb11160c5c2b782bb02e22922032c0690002019446c8b4901171cc42b782bb0cc22922032c5cd00ab1b243a682e90dce32bc0f486911c31003e0078026808301bc55882a90882013a007cd93001e00b201bc6c909d1003e5518001001e010402a845d1d7200dc0374057824a0e94183403786ca0d5c066819d00ae14e401b8a8d14a2166c359865f0eed015e1b280cd033a14e401b82e50b360e9435983cd05fd0156000867d009f23e472a40438cfa1b2421f40419ed6001445a87310ade29445248057140500fe435825e801f0004171803f0062003a01fc399154601bc0d580e70552166c6bc8cd28063288c32f8a18801f1cc445a800505d5000600080df001e04242d0808900d605e40cc85270056008c11385e7184e234429185210f161da40af81c91c0621d40e581cd038a10ac1a787f50f560444048400f801e009a00fc0f501be05e40028c2107a61154403882b09e236f402181b706160ef2007c01f0002003c064823b0c26022403580df02f20664293803f0c7600a430f804f0062089c02088d911ae1ffc4638db51796326414c825f0f6204d442c806505ed0106000819901be184c007823b0192022400f803f0c7600a430f804f0062089c0a7806b02f2149c153874d0dde015446587ff0082046c2ee872d028a0cbc28e851f0f560d740e28e3b05e60eac032c55f09cd0106035814d00810156309823b0e9a066406f80c90c7600a430f8089009e00c40a78179048e17740ee403f80d6045403b401f8002003c064823b0c26022403580df02f2066400f863b0052187c0278031029e089c01f88cb118a21fc58f8e7111ea0a9c3a681c5030a1bbc0a6811b0bba213419e851d01d900fe035808901be0664064863b009e00c40a786e5044e05e45e58c9904be00fc46c88d710fe39c40e280b8807f037c0358bcb01120664064863b009e00c40a786e502f2326412f80fb03b900c6342803f118a2c7c3a883cd0062168428d8054809f1acc01186fb195e042c70c40298c26022406f80030316053408d401f8112037c0bc852700ee180c0148371009e007c0a7800b175e235c46380a2803f00fc4628b1f0ea20f3400f8030807f1ce463a859b007d013e3018023009e231458f8751079a00c428d884c809f037c35f86c10d6a0dc430181791932097c3f382e30236070412b804f11b2235c3968529038a066a027cba70bba0bf2014c08901be187c02786b50dd2022a007c00100d6003c0148041832a0612014c001033201ac007811500ee184c32b80410282187c0a18227029e022406f814d0236037401485a118ea33e46138ecd11961bc437785230a42201c46b887f02de08dc0e2848f0c4d00a606e80df02f200a446588c5119e21fc3ff8bdb0e5a2c7c0b7811900ca027c1d48de880cb037c1d585af191a063443a8087016606f41b2806501d22b2c107820b193d027e04f825f0ba6051208cc5ad089e143431387a7037a071421d8118828b10cc17e83e90e9d027e585874c8053150406f81790a4e36d45e58c071932166c12f802901f6236446b887f0ffe1cb431382f7013e05643e440fb9922091c3a6874f0ba603ea0a1c6570df6292a0a0c001011201ac06f8005100e263446587ff161a24240de8185029a003608d800d00e5010603580df032a01040c24057800a201c19d863d00e5005e06f800511ae1d4400183cd040e046a007c5410002184c035819900ae01dc00b8023029e089c0078001011201ac06f81790332050446588c510fe2f6c58f88f51ce2316c0c281bd038a053408d816f109a10d408c85cd19f2148c15386ef046d046633b85410a4e174408c806482830004035808901be1b940bc8bcb180e326463a80530b3621240148e7110f621fc58f889305c6046c176884d0e9a2bec2e9843b093900a60de81cb030a19dc032820f041603c41db83df045e04ac601400f8002184c044806b01be05e40cc85270c3e07bc1cc898d1262232c0e2887f0e5a062c62d809f086a053400787c7126a046a00bc001033201ac02b80770c26022406f814100d216842e6801718ea3b3446588c511ae) (ReplayFast.packedGroup 6 0x22cc5678b1f116a231c7308021073a00a409d8a0d018e37c42e98de517a100a639888b5118e39844598b1f1176222c00640218e6222d44638e6111662b3c58f88bb11162ce439d84c71a020034143813b141a228c2e98de50dee2b1200fc001019e399c1d283b106a5005e0018a17144623dc4ff8a2b1442180c32c8731018e22d445d88b3117a2d2443e88c710ae222c58f887300f22da4648860d026616bc59c85e7180e0e3c09f81391936004c2e68015811e0ac2009c00106b20b5c16f8e81043e0dbc48c812f047900461d880f102e9003e2d08b38800f0b6c0004005944623dc51580831441000e1778001800618ec00080a1000a0abc09b815f0392071c0448333066a1bec3818f01030a025404380230c263b9c14783cd0476192a002c769000a184c00080030142053415d808906720c140db802906f5001600180010142053421e84088007000405080030812001415781ad02be061419a808701ba156c03e80c8800b1da4001c05d0002028417180030c2601dc00a8007000a173406f85a101120004043833502be0ce40c2833f0732045c0058567002e025a002c001063a028404480870672061419a815f05ae19f406f82e3067e001404b85ab009a06f42b0400581be001446b8df1174e0e6404385410a4e005c0a78023008a182c714873b07fa0f341f288cb037a081c19787ff0e5a0be421880b50f81001e00a800300ee184c04480010142003c01380f301be0c1420d82e30c3e001c6a5800504420f941f388d7068e2e9c17e880e801f184c0098097001e057c024800b05c6019a007c61305c6004430f800f000d0056001800101420664035806f0c260c1418e80f301ce346455881b70a02004c200807f02f6061c082863f063633ac06682e30372088406e8979027a09b402f82d104d2053a009cd1915621404182861301e606dc06f80f10022057c1718b6b0a6a187c2cd8cbc8023039c17180130c3d003e07380f10aaa003c1fc84790631003e07380f10aaa25e416b867d040e11e41ef8011051205840ed400d918e34046f88480800706640378001055e028418e80e71a320b8c0318ab10a020fe418c80ff000603c40718011027a0b5c07b8c3480070abc0508981002610f44f3400180ba01bc0798001002a000c2a0834303e2003406f801f0392057c0158023029e10240bc81091586380c4658bdb001e046c0108e4d061a025c0b6809b0bee03946b082b30f69005600680df003e0724001802b0046053c08480770c160054064851b109a231439d401580de000c015800d029e01dc30580df003e07240118409021200042038e030b42025c059853b08b60aa470c8014801b2a8c037800d003e000c0078c850043000400187031c6219bc01d83c3009601fc15f8213033e0314080400f842a3462006caa300de000c00f802b004200bc00680d901c203ac06080ab0cc207e402c88bb1166222c567800f08290036017801f000610240158109001a3df421483a31fca182c20389d30b42198459c400d805e0084079801f0006102401581090a4e0c5c5b0800d1f6a22d446387fd18ea26740188b110a5608943d7842b09ce0c7c60289ce80630354500402f805a2d8464280010cfa088401080f30006007c204802b0a4e013c22e845b06ae04cc06685390b360c5c3058e191fe2059c59d8b391be621d4403882b0062197c2738a2d14061ec466683d50fee09e416140218006007c204802b02120b8c0738021006e036407580c100da02ac1c8860b0cc201646ac8af30a2a02cc01780c2806f008400182e302ce22d4045402180420002017ccd30551008633e80411909007e3b48002802b037c3a088c51026233444c861f023605e403b860b1db6213413d85230a42124c1be825106f215f434e400f961e0c32006c6610cbe2742001c015026200540018001001e009c5b286130b9a037c20d800d0316014c30f814f00463ae467c8ecd0dce1bbc37888d70ea201741e68b650cde2dec1e18e8f01a60a2c030801f03c20e34090811d0be5007e182810f025100362e6808901be0b5c0a6811b126a187c01f80c90042053c01182a519f1000e00a8613011205e406f800f0c76000430b8003012e16ac006815f1732232c46887ff0f16023408d8c6b01a20dea006c0150006184c000800f0cde00340c5861f00aa31aa006c0df012e16ac000866f005e008c47288cb17b6003401b8c6a801b0b5c04480df000219bc30f883b037a09dc0064003802a184c044817901be0004007866f0006057c00f861f05c6074c13e81bd1a9218d402b8b028007000400a8613001e000c0c5805300ca187a001c00116ca022406f82d706ae053401083a50236010c11d8003061e187a021c00116ca0d5c1d2866f16f626540788011023e0eda00ac015004d00fe5b28eb90cde2dec02183f709b60f2c01f871903f500fe5b2835700b619bc1e18043184a087201bc99501e200da00acc85002a062c000803f001d019620e8b63074a0c3a02ac29f1c31014e1f888af1a9100fe33782eb17f6013a00ac015190900de5bd84db002204ac14283b70376133c057402f8df61b2416680bf1a910056000800f0cde2d9400a8356804319bc37d8036802b2a8c037818906ca0674066803b0209003e0078131190a003e013800f00020224017818b0c26008430f818500ee)))) (q (q (ReplayFast.packedGroup 6 0x184c03b861f0012053c011800b000a0194031860b012e16ac4728b73119a231444c8b1f0d322e9c12883d70822309a004c00500c6019430f8011012e000402a81850c2e184c03b86850d92001c08d81f907c600745628bdf11ae0c7446388150012366c472864f0972005402d80250086005a00ec0010dce0072008c005000200340088086803700140008055030a0cb403b81f90836184c1f1830917be202c5ed86f30dea1f8c46c8df100e203743fc866300350046003802100c600140008055030a046c196807703f2106c309861f07c60c245ef880710162f6c37986f5118e20543f188d91b3637c427c80dd0cc60862000c021000a00040af861f0092000e00280630c26008c0058d86800300840cc80050c3e184c001807700620614003811b0022021c02680010096136409e403180c60194002861f00d6000c30985cd083601dc11080070236049c1f18beb0a46148446c88d717b6231c7668bcb1a023984028825f10220d3c0fe8309062203e401e40038042066400280070236187c035861300ee000c0c2865d03f20044043802d019208ec5bb812711b22f6c5eb8e3f0a8e2d6a016c00500c600fc019861f0062011c08388cb01ae2f6c71f4011800a018c032806b0cba07040fc83e3065a1c745ef880717b61bcc43e88c711b222ac5e58d011be219fa001c00700ba001403180650442149c309861f02360f8c03b806b0c06150406e865b0022053c011800b1c522dcc00188d68023007c0228039004a010c1b7802d1e6e1c041c38011050a013c5ec817f00810196002817880c7001406f4003918e1cec0a3887d0c4601e40c180030532361442c40019cce000202fc4e5000101661d6800080af04bc0004055817a0002029c2e10001009674080008007000c012404f87760002026caab0001012e442800080870b7c00040418f52000201fc0cf000100f6001834880730d64000403386b60002002c00105ba0012010c2dd000100160038005006600840038dc700090086642806f154600040678021000a0c747338aab09b23a041dd8353088204bc0ce812d199e08e41ff842e806f00041e18038806b000410581d680670a8414a4021804e008455140318002011c0068e671556221403d859b0762249403085e71e6e22e2016c0011d020dbc16b8cbb0d5222e415b871f0489008600280071b8e00046428005063a01bc00f8e67019e2aac07484d907763a0409e84411d5215343d488a708010016002802c801f000c00086b303bd0016642800f00090066010804700310086000866f1cf607540f280a911222d8a00cc001025a01ba002c0190062042400281b5004100166428001000a006471586770e0600e41e1885f0c9a34c47c78aaa8033321455180010062006401981b5006900ce01b80310032001401e8033007e39dc4628b1f0cee01bc2b782d9051e29442e38ca8807f28b43328a34806b00d43bb4037990a00dc0da803d806200643bb8007154600042cd800505be399c0408038806f2a8c002803700de000433b8359019e0b640748cb7080100ee00080cf110a14f449280b0806f00dc4658b490e6206d400f806e806f000401885e7006b166c11a4033943219945104031806200ac01340319546321400080050062326c01e888500dd00c6002815b0df6000416d81030d55004e0098000805f000437d803d016d00a66d58000800b00b403780050002121c6424005800a00ac0028109082e008600c8092803b00043648012800b0014642401786de09a200ac0010776018405781e7000203bc1814005800a003e037800d890e0002004c5b3195500165518c85000615040038009000a245475988b5117622cc45e8b4910fa231c42b888b163e21cc58b800d001e288c4ff8a2b139a28846c18ac7187e22ac6488b1b1d1616842e6860d027e04e400a400d9d66245445a887d162e22cc56788bb1116231c00b800d151a285416589e306c2180c0638d0111562f8c572826709de124a006ceb3122a22d443e8b1711662b3c58f88bb1116003453e89d9003a282a006c8c71cc20034506813b018e34046f88de50ba619fa006c8c71cc2003200bc0011d66245445a887d162e22cc58f88bb1116288c4ff8a2b139a288473181f9115632445d38b1d0c1a1b9c0998c9b002707b47404009818201b405d80ad01c203f432c8731116a22cc58f8acf0e9e37c42b98034800b08840048005082e00041c980070836118c3988b37116a22cc45f8ad10b3621f44638b1f0f162c5c73b841f084239cc263826705360822004c007002e004c0048417001f1cc44598b1f001e2a146e68a0a801f1cc445a887d162e22cc5678b1f1176222c463800f07360e740108a8d142a180c06380850132216413a82870856228c053402180ea173409d4013946e28d451f88fb0cb200a2004c417003e088400385410e6222d4459801310fa2c5c46380191896179c1a68003118e1cec1cd839d10fa149c310862303060564012825f109a00243e4401380061cc445a887d162e205446388b30442149c3428021151a0b2c30180c71a0201e4426829904ea0a1c12f8d850fa21fbc0e78b070c4a1acc0ac80130f920e3c0528fce80431a1439888b510fa2c5c4598acf163e2054463802114fa282c7898ba71be201cc67f83e3067a07f46cd87bb0fd200ca010c6850e62) (ReplayFast.packedGroup 3 0x46c010861f0c26002c00680c916ee235c46387390b3600ea006c03f000200cc01080e9005a011c08380431e0207c4760400b800a000435980230df6004a004c00500c6000430980330cee00d40178023044e007c2d08cf902a61b9c01b400380c6217439f4001800a0004084802b029e008c001815f000e0084002806300ca046c03b85a10e72233444c8edb118a20cc409860b0c3e21341c983cf07120dd4089824b04a2093c06d40038ed2000601080050262001430f800b02be000c002815f00120004309805f030a018c002800d0b9a3dc4043400b800a187c0008007001a046c00d80868013009c01080050022)) (q (ReplayFast.packedGroup 2 0x1bc0318005001200ac011814f021201ac63a88cb10fe002c0c2804d01ba11241e3400b800a018c00481090b4200ac113802300021c0c33b8e2b006e054a004c0270ed2001403180070236008430f80010c26002400585a10b9a2fac46b88c71d9a1cf42f386b3071e1bec0f58056801700140318009000e) (q (ReplayFast.packedGroup 1 0xc029805c8007018c00280010012002c0af800d0212003c003811b0b42016401080870006187a006c027001700040048b650cde00a400c80608013) (ReplayFast.packedGroup 0 0xa04c400080090cde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454031 : (runProg 6 (evenMask 217) (s2454031,get4 s2454031 0) p2454031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h100 h105 h112 h113 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2454031 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z4064,Z919,Z919⟩,Z1571,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3780,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4150,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1794 u100 100),(R u120 Z2691 120)⟩,⟨⟨Z574,(R Z3916 u100 100),Z574,Z574⟩,Z1312,(R u71 Z2002 71),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z727 71),Z3990,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u89 Z1459 89),(R Z2299 u61 61),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3608,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4083,Z951,Z951⟩,(R Z1610 u64 64),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),Z1880,Z2729⟩,⟨⟨Z612,Z3936,Z612,Z612⟩,Z1377,(R u57 Z2081 57),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z791 u112 112),Z4010,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1493,(R u48 Z2332 48),Z3384⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨Z1000,(R Z4102 u100 100),Z1000,Z1000⟩,(R u65 Z1670 65),(R Z2615 u59 59)⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,Z1174,(R u6 Z1921 6),Z2771⟩,⟨⟨(R u6 Z648 6),Z3954,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1393,Z2170,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z847,Z4027,Z847,Z847⟩,Z1526,Z2374,Z3467⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3719,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4122,Z1039,Z1039⟩,(R Z1742 u100 100),Z2656⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R u121 (R u89 Z1252 89) 121),Z1958,Z2796⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R u44 Z2232 44),(R u128 Z3291 128)⟩,⟨⟨Z882,Z4046,Z882,Z882⟩,Z1546,Z2420,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4068,Z926,Z926⟩,Z1576,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3787,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1804 44),Z2704⟩,⟨⟨(R Z578 u108 108),Z3920,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2013 48),(R u120 Z2840 120)⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1468,Z2304,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3614,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z4088,Z972,Z972⟩,(R u128 Z1617 128),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z619,Z3940,Z619,Z619⟩,Z1381,(R u44 Z2118 44),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z804 1),Z4014,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2339,Z3390⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3670,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,(R Z4107 u100 100),Z1004,Z1004⟩,Z1693,(R Z2620 u59 59)⟩,⟨⟨Z457,Z3875,Z457,Z457⟩,(R u120 Z1193 120),Z1926,(R u120 Z2780 120)⟩,⟨⟨(R u70 Z661 70),Z3958,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1401,(R Z2196 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z858,Z4032,Z858,Z858⟩,Z1532,(R u48 Z2383 48),Z3479⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3737,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2663⟩,⟨⟨Z516,Z3903,Z516,Z516⟩,(R u121 (R u89 Z1260 89) 121),(R u7 Z1973 7),Z2817⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u44 Z2237 44),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z892,Z4050,Z892,Z892⟩,Z1552,Z2425,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4074,Z933,Z933⟩,Z1582,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3795,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4160,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1816 44),Z2712⟩,⟨⟨Z584,Z3926,Z584,Z584⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2059 u100 100) u112 112),Z2846⟩,⟨⟨(R u48 Z752 48),Z3998,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1482,(R Z2324 u105 105),Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3619,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z4092,Z977,Z977⟩,Z1640,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3854,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u71 Z1150 71),Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3946,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u44 Z2130 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2346,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3689,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,(R Z4112 u100 100),Z1022,Z1022⟩,Z1707,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z466,Z3879,Z466,Z466⟩,Z1200,(R u70 Z1941 70),Z2784⟩,⟨⟨(R u70 Z670 70),Z3962,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z868,(R Z4036 u100 100),Z868,Z868⟩,Z1537,(R u48 Z2388 48),Z3491⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3759,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4133,Z1057,Z1057⟩,Z1754,Z2675⟩,⟨⟨Z526,Z3908,Z526,Z526⟩,Z1280,(R u7 Z1978 7),Z2821⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u48 (R u44 Z2241 44) 48),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,Z1561,(R Z2432 u112 112),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,(R Z4078 u100 100),Z945,Z945⟩,Z1586,Z2542⟩,⟨⟨Z368,Z3806,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4167,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R Z2722 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3930,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u57 Z2074 57),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z766,Z4004,Z766,Z766⟩,Z1488,(R (R Z2328 u105 105) u125 125),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z4097,Z989,Z989⟩,(R u1 Z1655 1),(R Z2593 u122 122)⟩,⟨⟨Z431,Z3861,Z431,Z431⟩,(R u71 Z1156 71),Z1905,Z2760⟩,⟨⟨(R u6 Z641 6),Z3950,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4022,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1517,Z2362,Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3699,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4117,Z1032,Z1032⟩,Z1725,Z2649⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,Z1210,(R u70 Z1949 70),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z679 70),Z3968,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u44 Z2225 44),(R u128 Z3246 128)⟩,⟨⟨Z875,Z4041,Z875,Z875⟩,Z1541,Z2396,Z3501⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3774,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,Z2682⟩,⟨⟨(R u44 Z537 44),Z3912,(R u44 Z537 44),(R u44 Z537 44)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1993 71),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3986,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1453 u25 25) u61 61),Z2276,Z3319⟩,⟨⟨Z907,Z4060,Z907,Z907⟩,Z1565,(R u48 (R u44 Z2440 44) 48),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,(R Z4065 u100 100),Z921,Z921⟩,Z1572,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4151,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1795 u100 100),(R Z2697 u100 100)⟩,⟨⟨(R Z575 u108 108),Z3917,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1321 u122 122),(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z729 71),(R Z3991 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u89 Z1460 89),(R Z2300 u61 61),Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4084,Z952,Z952⟩,(R Z1611 u64 64),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3824,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1881,Z2730⟩,⟨⟨Z613,Z3937,Z613,Z613⟩,Z1378,(R u57 Z2083 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R u48 Z2333 48),Z3385⟩⟩,⟨⟨⟨Z163,Z3663,Z163,Z163⟩,⟨Z1001,(R Z4103 u100 100),Z1001,Z1001⟩,(R u65 Z1673 65),(R Z2616 u59 59)⟩,⟨⟨Z448,Z3868,Z448,Z448⟩,(R Z1186 u56 56),(R u6 Z1923 6),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z650 6),(R Z3955 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,(R u44 Z2172 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1528,(R Z2379 u112 112),Z3470⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3725,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4123,Z1043,Z1043⟩,(R Z1743 u100 100),Z2657⟩,⟨⟨Z506,Z3899,Z506,Z506⟩,(R u121 (R u89 Z1255 89) 121),(R u7 Z1967 7),Z2797⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u48 (R u44 Z2234 44) 48),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z884,Z4047,Z884,Z884⟩,Z1547,Z2421,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4070,Z928,Z928⟩,Z1578,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3789,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4156,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u44 Z1807 44),Z2706⟩,⟨⟨(R Z579 u108 108),Z3921,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1345 u25 25) u59 59),(R u48 Z2016 48),Z2843⟩,⟨⟨Z739,Z3995,Z739,Z739⟩,(R u89 Z1471 89),Z2306,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z4089,Z973,Z973⟩,(R u128 Z1620 128),Z2579⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3835,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u71 Z1144 71),Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z622,Z3942,Z622,Z622⟩,Z1382,Z2122,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z808 1),Z4015,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R u48 Z2341 48),Z3412⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3675,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,(R Z4108 u100 100),Z1013,Z1013⟩,Z1696,Z2626⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,Z1194,(R u70 Z1935 70),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z664 70),Z3959,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,Z2214,Z3211⟩,⟨⟨Z860,Z4033,Z860,Z860⟩,Z1533,(R u48 Z2384 48),Z3481⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3739,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1747,Z2667⟩,⟨⟨Z519,Z3905,Z519,Z519⟩,(R u121 (R u89 Z1261 89) 121),(R u7 Z1974 7),Z2818⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u44 Z2238 44),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z894,(R Z4051 u100 100),Z894,Z894⟩,Z1553,Z2427,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z4075,Z937,Z937⟩,Z1583,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3801,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4161,Z1105,Z1105⟩,(R u44 Z1819 44),Z2713⟩,⟨⟨Z590,Z3927,Z590,Z590⟩,(R u89 Z1350 89),(R u57 Z2067 57),Z2847⟩,⟨⟨(R u48 Z755 48),Z4001,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1485,(R (R Z2325 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4093,Z978,Z978⟩,(R u1 Z1647 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z421,Z3858,Z421,Z421⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2753⟩,⟨⟨Z633,Z3947,Z633,Z633⟩,Z1386,Z2161,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2348,Z3418⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3690,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4113,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,(R Z2645 u123 123)⟩,⟨⟨Z468,Z3880,Z468,Z468⟩,(R u120 Z1202 120),(R u70 Z1944 70),Z2787⟩,⟨⟨(R u70 Z674 70),Z3965,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R (R Z2221 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z870,Z4037,Z870,Z870⟩,Z1538,(R u48 Z2390 48),Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2677⟩,⟨⟨Z527,Z3909,Z527,Z527⟩,(R (R Z1291 u25 25) u58 58),Z1979,Z2823⟩,⟨⟨Z709,Z3983,Z709,Z709⟩,Z1436,(R u48 (R u44 Z2242 44) 48),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨Z900,Z4056,Z900,Z900⟩,Z1562,(R Z2433 u112 112),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3598,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4079,Z947,Z947⟩,Z1587,Z2545⟩,⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1869,(R Z2724 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3933,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z771,Z4005,Z771,Z771⟩,Z1490,Z2329,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3641,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,Z4099,Z993,Z993⟩,(R u1 Z1658 1),Z2594⟩,⟨⟨Z433,Z3862,Z433,Z433⟩,Z1158,(R u6 Z1912 6),Z2761⟩,⟨⟨(R u6 Z642 6),Z3951,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4023,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1518,Z2363,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3701,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4118,Z1034,Z1034⟩,Z1727,Z2650⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,(R u121 (R u89 Z1246 89) 121),(R u70 Z1950 70),(R u120 Z2792 120)⟩,⟨⟨Z682,Z3969,Z682,Z682⟩,Z1413,(R u48 (R u44 Z2228 44) 48),(R u128 Z3247 128)⟩,⟨⟨Z876,Z4042,Z876,Z876⟩,Z1543,Z2398,Z3505⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3775,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4139,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R u120 Z2684 120)⟩,⟨⟨(R u44 Z543 44),Z3913,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z721 71),Z3987,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1454 u25 25) u61 61),Z2283,Z3320⟩,⟨⟨Z911,Z4061,Z911,Z911⟩,Z1566,(R u48 (R u44 Z2442 44) 48),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z4066,Z924,Z924⟩,Z1573,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1801 44),Z2700⟩,⟨⟨(R Z576 u108 108),Z3918,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u71 Z2004 71),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z730 71),(R Z3992 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u89 Z1465 89),(R Z2301 u61 61),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3611,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z4085,Z953,Z953⟩,(R Z1612 u64 64),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3825,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1883,Z2736⟩,⟨⟨Z616,Z3938,Z616,Z616⟩,Z1379,Z2086,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2335,Z3386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3666,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1002,(R Z4104 u100 100),Z1002,Z1002⟩,(R u65 Z1679 65),(R Z2618 u59 59)⟩,⟨⟨Z451,Z3873,Z451,Z451⟩,(R Z1187 u56 56),(R u6 Z1924 6),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z651 6),(R Z3956 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2183,(R u128 Z3198 128)⟩,⟨⟨Z854,Z4030,Z854,Z854⟩,Z1529,(R Z2381 u112 112),Z3472⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3733,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,Z1744,Z2661⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,(R u121 (R u89 Z1257 89) 121),(R u7 Z1968 7),Z2804⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u48 (R u44 Z2235 44) 48),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z886,Z4048,Z886,Z886⟩,Z1549,Z2422,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4071,Z929,Z929⟩,Z1579,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3792,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4157,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1810 44),Z2707⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2022 48),Z2844⟩,⟨⟨(R u48 Z749 48),Z3996,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1478 u125 125),Z2311,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3616,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z975,(R Z4090 u100 100),Z975,Z975⟩,(R u128 Z1623 128),Z2583⟩,⟨⟨(R u65 Z405 65),Z3837,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1890,(R Z2750 u125 125)⟩,⟨⟨Z625,Z3943,Z625,Z625⟩,Z1383,Z2124,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),Z4016,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R u48 Z2343 48),Z3413⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3677,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1017,(R Z4110 u100 100),Z1017,Z1017⟩,Z1699,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,(R u120 Z1196 120),(R u70 Z1938 70),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z667 70),Z3960,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z863,Z4034,Z863,Z863⟩,Z1534,(R u48 Z2385 48),Z3488⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3756,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4130,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1749,(R Z2673 u56 56)⟩,⟨⟨Z521,Z3906,Z521,Z521⟩,(R u89 Z1263 89),(R u7 Z1976 7),Z2819⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,(R u44 Z2239 44),(R u128 Z3303 128)⟩,⟨⟨Z895,Z4052,Z895,Z895⟩,Z1555,(R Z2429 u112 112),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z4076,Z939,Z939⟩,Z1584,Z2511⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3803,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1852,Z2719⟩,⟨⟨Z596,Z3928,Z596,Z596⟩,(R u89 Z1351 89),(R u57 Z2070 57),Z2849⟩,⟨⟨(R u48 Z758 48),Z4002,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1486,(R Z2326 u125 125),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3625,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4095,Z981,Z981⟩,(R u1 Z1649 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z424,Z3859,Z424,Z424⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2758⟩,⟨⟨(R u6 Z635 6),Z3948,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1387,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨(R u89 (R u65 Z826 65) 89),(R Z4020 u100 100),(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1514,Z2360,Z3424⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3696,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4114,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1717,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,(R u120 Z1204 120),(R u70 Z1946 70),Z2788⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R (R Z2222 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z872,Z4038,Z872,Z872⟩,Z1539,(R u48 Z2392 48),Z3498⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4135,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1768,(R u120 Z2678 120)⟩,⟨⟨Z528,Z3910,Z528,Z528⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1988 71),Z2824⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u25 25) u61 61),(R u44 Z2243 44),Z3317⟩,⟨⟨Z902,Z4057,Z902,Z902⟩,Z1563,(R u48 (R u44 Z2436 44) 48),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3602,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,Z4080,Z948,Z948⟩,Z1589,Z2548⟩,⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R Z1874 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z609,Z3934,Z609,Z609⟩,Z1375,(R u57 Z2078 57),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z777,Z4006,Z777,Z777⟩,Z1491,(R u48 Z2330 48),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4100,Z998,Z998⟩,(R u1 Z1659 1),Z2601⟩,⟨⟨Z437,Z3863,Z437,Z437⟩,Z1163,(R u6 Z1914 6),Z2762⟩,⟨⟨(R u6 Z644 6),Z3952,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1519,Z2365,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3703,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4120,Z1035,Z1035⟩,Z1736,Z2651⟩,⟨⟨Z490,Z3885,Z490,Z490⟩,(R u121 (R u89 Z1249 89) 121),(R u70 Z1951 70),(R u120 Z2793 120)⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,Z1414,(R u48 (R u44 Z2229 44) 48),Z3257⟩,⟨⟨Z878,Z4043,Z878,Z878⟩,Z1544,Z2401,Z3506⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3776,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4147,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,(R u120 Z2686 120)⟩,⟨⟨Z556,Z3914,Z556,Z556⟩,(R u89 Z1300 89),(R u71 Z1999 71),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z3988,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u89 Z1455 89),Z2294,Z3321⟩,⟨⟨Z913,Z4062,Z913,Z913⟩,Z1567,(R u48 (R u44 Z2446 44) 48),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,Z4067,Z925,Z925⟩,Z1575,(R u57 Z2496 57)⟩,⟨⟨Z315,Z3786,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,Z2703⟩,⟨⟨(R Z577 u108 108),Z3919,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1327,Z2005,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u89 Z1466 89),(R Z2302 u61 61),Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z964,Z4087,Z964,Z964⟩,(R Z1613 u64 64),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1884,Z2742⟩,⟨⟨Z618,Z3939,Z618,Z618⟩,Z1380,Z2117,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u1 Z802 1),Z4013,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,Z2337,Z3388⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,(R Z4106 u100 100),Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),(R Z2619 u59 59)⟩,⟨⟨Z454,Z3874,Z454,Z454⟩,Z1191,(R u6 Z1925 6),(R Z2779 u56 56)⟩,⟨⟨(R u6 Z653 6),Z3957,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1400,Z2185,(R u128 Z3200 128)⟩,⟨⟨Z856,Z4031,Z856,Z856⟩,Z1530,Z2382,Z3477⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3735,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,(R Z1745 u100 100),Z2662⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R u121 (R u89 Z1258 89) 121),(R u7 Z1971 7),Z2806⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u48 (R u44 Z2236 44) 48),(R u128 Z3297 128)⟩,⟨⟨Z889,Z4049,Z889,Z889⟩,Z1550,Z2424,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3581,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4072,Z931,Z931⟩,Z1581,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3794,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4159,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1813 44),Z2710⟩,⟨⟨Z583,Z3925,Z583,Z583⟩,(R Z1347 u59 59),(R Z2034 u56 56),Z2845⟩,⟨⟨Z751,Z3997,Z751,Z751⟩,Z1481,(R (R Z2323 u105 105) u125 125),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3617,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z976,Z4091,Z976,Z976⟩,Z1634,Z2586⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3839,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u71 Z1148 71),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3945,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u44 Z2128 44),Z3052⟩,⟨⟨(R Z814 u25 25),Z4017,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1505,(R u48 Z2345 48),Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3686,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,(R Z4111 u100 100),Z1019,Z1019⟩,Z1705,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z463,Z3878,Z463,Z463⟩,(R u120 Z1198 120),(R u70 Z1940 70),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z668 70),Z3961,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z4035,Z866,Z866⟩,Z1535,(R u48 Z2386 48),Z3489⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3758,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4131,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,(R u120 Z2674 120)⟩,⟨⟨Z524,Z3907,Z524,Z524⟩,Z1269,(R u7 Z1977 7),Z2820⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,(R u48 (R u44 Z2240 44) 48),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z896,Z4053,Z896,Z896⟩,Z1558,(R Z2431 u112 112),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4077,Z942,Z942⟩,Z1585,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3805,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4166,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,(R Z2721 u61 61)⟩,⟨⟨Z599,Z3929,Z599,Z599⟩,(R u89 Z1360 89),(R u57 Z2072 57),Z2850⟩,⟨⟨Z760,Z4003,Z760,Z760⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4096,Z982,Z982⟩,(R u1 Z1650 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z427,Z3860,Z427,Z427⟩,(R u71 Z1155 71),(R Z1902 u69 69),Z2759⟩,⟨⟨(R u6 Z638 6),Z3949,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,(R (R Z2165 u105 105) u108 108),Z3178⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2361,Z3425⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3697,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4116,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1724,Z2647⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,(R u120 Z1207 120),(R u70 Z1947 70),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z677 70),Z3967,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R u48 (R u44 Z2224 44) 48),(R u128 Z3245 128)⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,Z1540,Z2394,Z3500⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3773,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1770,(R u120 Z2680 120)⟩,⟨⟨(R u44 Z531 44),Z3911,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1991 71),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3985,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u25 25) u61 61),(R u44 Z2247 44),Z3318⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,Z1564,(R u48 Z2439 48),Z3548⟩⟩⟩,⟨⟨⟨⟨Z35,Z3603,Z35,Z35⟩,⟨Z950,Z4081,Z950,Z950⟩,(R Z1609 u64 64),Z2560⟩,⟨⟨(R u1 Z377 1),Z3820,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R Z1875 u5 5),(R Z2726 u61 61)⟩,⟨⟨Z610,Z3935,Z610,Z610⟩,Z1376,(R u57 Z2080 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z789 u112 112),Z4009,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1492,(R u48 Z2331 48),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4101,Z999,Z999⟩,Z1661,Z2607⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,Z1168,(R u6 Z1915 6),Z2770⟩,⟨⟨(R u6 Z647 6),Z3953,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1392,(R (R Z2169 u108 108) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z846,Z4026,Z846,Z846⟩,Z1525,Z2372,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3706,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4121,Z1037,Z1037⟩,(R Z1741 u100 100),Z2655⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,(R u121 (R u89 Z1251 89) 121),Z1952,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,(R u48 (R u44 Z2230 44) 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z880,Z4045,Z880,Z880⟩,Z1545,Z2419,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3778,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4148,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,Z2688⟩,⟨⟨Z564,(R Z3915 u100 100),Z564,Z564⟩,(R u89 Z1303 89),(R u71 Z2000 71),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z3989,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2297 u61 61),Z3323⟩,⟨⟨Z916,Z4063,Z916,Z916⟩,Z1569,(R u48 (R u44 Z2448 44) 48),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454031 ok2454031)
