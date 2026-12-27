import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2471386 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2089087) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 589831) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 1826911)) (node (node (lf 1695879) (lf 3162391) (lf 1695879) (lf 1695879)) (node (lf 12550791339) (lf 98967321215016) (lf 12550791339) (lf 12550791339)) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 47830836371475) (lf 3391829) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 12396576851988690042896) (lf 15973843146)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 11511308763640348606488) (lf 972895731106496662) (lf 13577312605488510992432))) (node (node (node (lf 172037) (lf 140754602934462) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 14967038111)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 14698520779) (lf 128108608413863)) (node (node (lf 7896026202252887867526) (lf 3277149) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (lf 14430150867) (lf 16980517101)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 51133398278171) (lf 141303419347121))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 14967054497)) (node (node (lf 14161240211) (lf 3359035) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 972861642219094152) (lf 3424615) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638307680279) (lf 1531274456545656852) (lf 1957999)) (node (node (lf 14966841503) (lf 1089608) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 999920078253867210) (lf 1720498))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 17046683665) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703081) (lf 14630469704) (lf 7583703081) (lf 7583703081)) (lf 7449731143) (lf 132506789404841)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 450601) (lf 52232641470535) (lf 132507192058031)) (node (node (lf 6644097059) (lf 16912523388) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 14832853197) (lf 68727731888189)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 14362001415) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196298414) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3162395) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 99135754491495030974873608) (lf 57731273482311)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (lf 16174948557) (lf 15973564586)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 141304359002353) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 10200743953) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 14698504387) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464594523139899412) (lf 139653412798566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14698602707) (lf 15906676941)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 104576584816600607743361050) (lf 8892402629997261095088))) (node (node (node (lf 756683911430455428) (lf 3293443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 14630469649) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 97926681079912863791333380) (lf 17248788697)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 12482838586) (lf 11745452199) (lf 11745452199)) (lf 15906513101) (lf 62129454227497)) (node (node (lf 32437539397651) (lf 3244397) (lf 32437539397651) (lf 32437539397651)) (lf 105015642841239) (lf 121510330785941) (lf 69826572574799)) (node (node (lf 88521357631641) (lf 14362386518) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021045) (lf 999919527894007962) (lf 140754200363224))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 1876069)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 16643981384) (lf 132503030833321) (lf 132503030833321)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 8120623145) (lf 1540282755446358038) (lf 16040911055)) (node (node (lf 11476967587) (lf 1105937) (lf 11476967587) (lf 11476967587)) (lf 8523341879) (lf 139103053766869) (lf 1711436586065559612)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 15301640199) (lf 99517413531813) (lf 99517413531813)) (lf 516157) (lf 12913148743045081579550)) (node (node (lf 401425) (lf 3293467) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 56631493189671)) (node (node (lf 118208171548823) (lf 3473751) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 131956025983066) (lf 12282388627) (lf 12282388627)) (lf 6107603027) (lf 62129722662957)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 105016045559979) (lf 136903762043033) (lf 141303419363561))) (node (node (node (lf 73735) (lf 17249067249) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 12080021521) (lf 96218610196643) (lf 96218610196643)) (lf 14161600707) (lf 140202699579599)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 62129454243941)) (node (node (lf 2214797333) (lf 3375461) (lf 2214797333) (lf 2214797333)) (node (lf 103366241173668) (lf 138555109113976) (lf 103366241173668) (lf 103366241173668)) (lf 14698569875) (lf 139104396091621)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 122610379350171) (lf 1007715))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 15435874321) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 1153043565163249872)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 8707854109071898132676) (lf 66528037642313)) (node (node (lf 50031738707987) (lf 3211631) (lf 50031738707987) (lf 50031738707987)) (lf 104465887019158) (lf 121510330671253) (lf 13503521126143398363182)) (node (node (lf 725166411895472272) (lf 15301910628) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 51133398294557) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 117657945423896) (lf 96218878664867) (lf 96218878664867)) (lf 98531217821735768159698950) (lf 13134568226422340206628)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 119860995244116) (lf 1466419) (lf 1466419)) (lf 16040714443) (lf 1080992019110461608)) (node (node (lf 981886983818403986) (lf 3252619) (lf 981886983818403986) (lf 981886983818403986)) (lf 991285) (lf 119311441748167) (lf 140203773452495)) (node (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 69823216705583) (lf 14832804045) (lf 141304224653501)))) (node (node (node (node (lf 1597603) (lf 141304358756543) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 17114587355)) (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 139649252048936) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 13208364209916567142438)) (node (node (lf 118209782145171) (lf 3440987) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 16711884953) (lf 141303419347177))) (node (node (node (lf 1122439) (lf 17249018097) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692867) (lf 14967087313)) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 119307280490633) (lf 3506533) (lf 119307280490633) (lf 119307280490633)) (lf 103366241058964) (lf 1531274456545771588) (lf 139104396091565)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 122610245066955) (lf 811059))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 16643981329) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172895966150788) (lf 1153043564894748832)) (node (node (lf 86321931657363) (lf 3457347) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (lf 7449747535) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (lf 450613) (lf 972894631594852500) (lf 16175194319)) (node (node (lf 3422855203) (lf 16107217008) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 68725718556701) (lf 8523833435))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 11611234467) (lf 131951596797976) (lf 11611234467) (lf 11611234467)) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 16040960203)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (lf 335897) (lf 122609976631447) (lf 62129856946257)) (node (node (lf 55528894275619) (lf 12214255623) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309487) (lf 16980353181) (lf 140754468831420))))) (node (node (node (node (node (lf 548883) (lf 69827243663455) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1105992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 52232909938767)) (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 12550758563) (lf 100066832859176) (lf 12550758563) (lf 12550758563)) (lf 57729259987013) (lf 127558718357668)) (node (node (lf 47832446984211) (lf 3424597) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 12396716465226540220432) (lf 15973843114)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 999917878962077846) (lf 13577312605488510795824))) (node (node (node (lf 303109) (lf 1153061708313116862) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 16912539772) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 17114587343)) (node (node (lf 3422724115) (lf 3211559) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 7896026205551489900678) (lf 3342685) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 131956831289446) (lf 29140480991253) (lf 29140480991253)) (lf 14698586323) (lf 16175177933)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 52232909905947) (lf 141303419314385))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 17248805073)) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 972865490711134344) (lf 3457383) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638307581975) (lf 121510599237843) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 14227767301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 999920078253867162) (lf 2039929))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 1044928033423917192) (lf 17046839422) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318524526761) (lf 15301640264) (lf 97318524526761) (lf 97318524526761)) (lf 7449862223) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 450585) (lf 47834326425623) (lf 140203907735759)) (node (node (lf 3422904355) (lf 17046683653) (lf 3422904355) (lf 3422904355)) (lf 4228341791) (lf 16980353243) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 1720444884832075870) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 14362402902) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196298398) (lf 69825364451359)) (node (node (lf 1187857) (lf 3195163) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 12101532526851584983048) (lf 61029942616135)) (node (node (lf 100615582834835) (lf 3359063) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (lf 1080978823360118928) (lf 1941613)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550600218) (lf 119311441764505) (lf 141303419363565))) (node (node (node (lf 1351813) (lf 17249067261) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 10201735192) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 127558852591782)) (node (node (lf 13745439023113) (lf 3342687) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996995749) (lf 136355548954736) (lf 103915996995749) (lf 103915996995749)) (lf 14430134467) (lf 15906676909)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 104576584825607806998102042) (lf 9445818464107209818288))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 14630920282) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111747289283) (lf 17248788641)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 14832738501) (lf 66527500738633)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 117112149942421) (lf 69826572574767)) (node (node (lf 10805829789) (lf 14630469637) (lf 10805829789) (lf 10805829789)) (lf 139100906021037) (lf 1810525) (lf 17181909224))) (node (node (node (lf 253969) (lf 3162383) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 102264782405656) (lf 32438747504683) (lf 32438747504683)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 797232803100295312) (lf 16912449608) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040730831) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120623129) (lf 1540278906820018198) (lf 16040911023)) (node (node (lf 12013838499) (lf 1187975) (lf 12013838499) (lf 12013838499)) (lf 8523341871) (lf 121510733455517) (lf 14020088513050138345532)))) (node (node (node (node (lf 1597575) (lf 14093884496544365527102) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 4228358193) (lf 12913288357382577569822)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 131952670539816) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 13208364209916567371846)) (node (node (lf 118209782161559) (lf 3490135) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (lf 5704933443) (lf 68727060930637)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 16711885013) (lf 132507192074449))) (node (node (node (lf 188423) (lf 141304224751857) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 12080783412) (lf 100616656707747) (lf 100616656707747)) (lf 14161633475) (lf 140202699579551)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 88520954929301) (lf 3391845) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366241173652) (lf 139654620758136) (lf 103366241173652) (lf 103366241173652)) (lf 8043744303020015894674) (lf 132507057823949)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 121510733439179) (lf 1007699))) (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (node (lf 2751782949) (lf 15436226662) (lf 2751782949) (lf 2751782949)) (lf 954875284410613892) (lf 999920078052524192)) (node (node (lf 46732801187861) (lf 3359043) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 66528037642281)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 100617260679318) (lf 990910679573217476) (lf 13503584176538181550126)) (node (node (lf 1335331) (lf 15435874309) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 68725718605901) (lf 8523849851))) (node (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 13134550210374361710628)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 14966972615) (lf 1117020816129425576)) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (lf 3557105689) (lf 119311441748119) (lf 140203773452463)) (node (node (lf 801734203301724323) (lf 11275395112) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823216705567) (lf 16980353237) (lf 141304224522429)))) (node (node (node (node (lf 873787397950718084) (lf 140203773386943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 14967070879)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (lf 13893214411) (lf 13208364209366475784230)) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187621) (lf 131956697071716) (lf 3557187621) (lf 3557187621)) (lf 5839151123) (lf 13429734148748914294828)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 1117012018962530456) (lf 132507057856721))) (node (node (node (lf 1237127) (lf 1157564759124410608) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 12483436602) (lf 127005875314855) (lf 127005875314855)) (lf 55530236715075) (lf 17248805085)) (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 720660063086346376) (lf 3539301) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499191) (lf 1531274456545771540) (lf 139104127590605)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 8389107765) (lf 122610245066907) (lf 679987))) (node (node (node (lf 1679505) (lf 3211529) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 16644186232) (lf 128104447385737) (lf 128104447385737)) (lf 1026937276964839556) (lf 1153042465383121056)) (node (node (lf 99516071190675) (lf 3195205) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 139650460008506) (lf 7583703087) (lf 7583703087)) (lf 6375989323) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (lf 3691421737) (lf 990909030104334484) (lf 16175194287)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 1135011022027194524) (lf 12839352759550854397980) (lf 8523833403))) (node (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 12550774955) (lf 136349643374616) (lf 12550774955) (lf 12550774955)) (lf 963883583311200390) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (lf 62127843434573) (lf 16040960171)) (node (node (lf 6241361947) (lf 3473785) (lf 6241361947) (lf 6241361947)) (lf 991273) (lf 122609976533143) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 12214919222) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 139103053717709) (lf 140754468700348))))) (node (node (node (node (node (lf 548899) (lf 69827243663423) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 14227767303) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833759) (lf 69825364451415)) (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077023300) (lf 129757741613220)) (node (node (lf 47832447049751) (lf 3473749) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (lf 14027448525) (lf 130857723052202)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 94902964506261946789871642) (lf 999917328870719638) (lf 13577312605488242360368))) (node (node (node (lf 565253) (lf 140203706269886) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 6644359235) (lf 17114587295)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 119858847760436) (lf 15906250925) (lf 15906250925)) (lf 13893198019) (lf 130857454854342)) (node (node (lf 7896026205551422750854) (lf 3162463) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074917) (lf 136354877866086) (lf 4094074917) (lf 4094074917)) (lf 14295916739) (lf 16175177901)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 104576584825608357357961290) (lf 9445818464107210014928))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 14362001425) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042086981) (lf 17248805025)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 972865490711117960) (lf 3506535) (lf 972865490711117960) (lf 972865490711117960)) (lf 11437260579116744491030) (lf 119311307530437) (lf 62129856897103)) (node (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 999920078253801626) (lf 25233924200))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 1044931881915957384) (lf 92369177608216) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 15435874376) (lf 132503030849709) (lf 132503030849709)) (lf 14027448523) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 991287) (lf 52232641372183) (lf 140203907735727)) (node (node (lf 6644129827) (lf 17046741118) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 14832853149) (lf 1711436586065690716)))) (node (node (node (node (lf 1597573) (lf 1720444884832075838) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 14630469639) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 69825364418639)) (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 119858042454056) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023240) (lf 61029808365639)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (lf 1728595) (lf 68727060930661)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 94905178115550791936065562) (lf 16711885015) (lf 132507192107217))) (node (node (node (lf 1613957) (lf 141304358969585) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 11274616849) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14161584323) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679437) (lf 130857387475110)) (node (node (lf 1677910037) (lf 3514795) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995733) (lf 138554572243056) (lf 103915996995733) (lf 103915996995733)) (lf 14430134419) (lf 16980484301)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 122610379350227) (lf 9445818464106941382832))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 15301640209) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311491) (lf 17248755921)) (node (node (lf 46732801122323) (lf 3440961) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 15906480325) (lf 66527500738601)) (node (node (lf 32437673615379) (lf 3342701) (lf 32437673615379) (lf 32437673615379)) (lf 855784546461073558) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 10805829785) (lf 14630821978) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 51133398294605) (lf 17181909208))) (node (node (node (lf 385041) (lf 3211535) (lf 385041) (lf 385041)) (node (lf 32438747488291) (lf 10201137176) (lf 32438747488291) (lf 32438747488291)) (lf 98530627489893313900199942) (lf 59930162520101)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961229026328720) (lf 17046683720) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13893198023) (lf 1117024664621465828)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 434217) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 139103053766861) (lf 1711436585126035516)))) (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 15435874311) (lf 125906229469349) (lf 125906229469349)) (lf 516145) (lf 14967070935)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (lf 1486237360290627659) (lf 13208364209916567371814)) (node (node (lf 100615985488019) (lf 3359067) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (lf 5704933395) (lf 68727060930605)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 14564368537) (lf 132507192074417))) (node (node (node (lf 319495) (lf 17249050873) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 12214255633) (lf 127004935774371) (lf 127004935774371)) (lf 945866985711370435) (lf 9371950412022486253726)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 12214403126) (lf 3154468903) (lf 3154468903)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (node (lf 99517749035156) (lf 139654889193596) (lf 99517749035156) (lf 99517749035156)) (lf 1744981) (lf 132507057823917)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 121510733439131) (lf 1007667))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 16107044881) (lf 128104447402149) (lf 128104447402149)) (lf 1026932878448541828) (lf 1153043565163249824)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 62129453998121)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 8117540287063797563540) (lf 16175194343)) (node (node (lf 2617548835) (lf 15436128358) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 68725718605853) (lf 8389615707))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11745468587) (lf 125354526933016) (lf 11745468587) (lf 11745468587)) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 16040714439) (lf 1117024664621465768)) (node (node (lf 2214830107) (lf 3408249) (lf 2214830107) (lf 2214830107)) (lf 8120606761) (lf 122610110881991) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 12080021511) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 14832803997) (lf 139104127525053)))) (node (node (node (node (lf 1089541) (lf 140754603065566) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 14967038159)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 131407277777095)) (node (node (lf 6715326495144419672198) (lf 3178845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187605) (lf 136354743648356) (lf 3557187605) (lf 3557187605)) (lf 6107586627) (lf 13429788193594314162220)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 1794139) (lf 132507057856689))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 589841) (lf 100617059360931) (lf 100617059360931)) (lf 55531042021443) (lf 14967054545)) (node (node (lf 14161207443) (lf 3178809) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691307031) (lf 1531270608053633044) (lf 139104127590573)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 122610245001371) (lf 1666398938913718322))) (node (node (node (lf 1286277) (lf 3227913) (lf 1286277) (lf 1286277)) (node (lf 792726454291169416) (lf 16912449553) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 6913040483)) (node (node (lf 117108257235091) (lf 3227973) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 14227767368) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 128108608659625)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (lf 3691421721) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 12839492372788972978204) (lf 8255135803))) (node (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 138548666662936) (lf 102816082649251) (lf 102816082649251)) (lf 1035941177349128326) (lf 130307497435301)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 139652204838996) (lf 3691405347) (lf 3691405347)) (lf 62127843434569) (lf 15906463915)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 991257) (lf 999917878962176198) (lf 62129856716849)) (node (node (lf 55528894308389) (lf 12482723847) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 139103053717661) (lf 139104060407996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69827243532351) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 14228185172) (lf 99517145063587) (lf 99517145063587)) (lf 860289795624386718) (lf 52232909938719)) (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 11274879016) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 3490133) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (lf 16174948559) (lf 15839346858)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665770) (lf 14564384981) (lf 13577312604388730732592))) (node (node (node (lf 1122437) (lf 141304359002361) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 17046757502) (lf 56628540153895) (lf 56628540153895)) (lf 97322144410151951708749891) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 14698537163) (lf 130857454854310)) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (node (lf 3557072917) (lf 138553901154406) (lf 3557072917) (lf 3557072917)) (lf 14295916691) (lf 16980484325)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 104576584825608357357961242) (lf 9445818464107210014896))) (node (node (node (lf 684626317392527492) (lf 3260675) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 14362484822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926090784102505085681668) (lf 14832836817)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 121510330785989) (lf 62129856897071)) (node (node (lf 10625473221738958618640) (lf 14362001413) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665309) (lf 990912328639266970) (lf 141303956185305))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 1044931881915941000) (lf 98966247473176) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 56630687899719) (lf 13060754226330580041762)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 16107044936) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 3691323417) (lf 1540282755446358086) (lf 17114718439)) (node (node (lf 11208532131) (lf 1187847) (lf 11208532131) (lf 11208532131)) (lf 4228309039) (lf 121510733455565) (lf 1711436586065690684)))) (node (node (node (node (lf 1204359) (lf 1720444884831944766) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 14630838362) (lf 125906229436579) (lf 125906229436579)) (lf 1144019320927797406) (lf 69825364418591)) (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077006856) (lf 61029808365607)) (node (node (lf 100615985504407) (lf 3424599) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (lf 5839167571) (lf 62129722662989)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 94905178124557991190806554) (lf 14564384921) (lf 132507192107185))) (node (node (node (lf 1105927) (lf 17249067257) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 11275477032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 82814444134824463330082835) (lf 3309867) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 5167996997) (lf 1908841)) (node (node (lf 1677910025) (lf 3228003) (lf 1677910025) (lf 1677910025)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 14698569923) (lf 16980484269)) (node (node (lf 10805829787) (lf 11274616837) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 122610379350219) (lf 9445818463007429755056))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 15302008932) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 17248755873)) (node (node (lf 46731190542357) (lf 3522881) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 104465887019174) (lf 119311307415701) (lf 69826438291503)) (node (node (lf 10805813401) (lf 15301640197) (lf 10805813401) (lf 10805813401)) (lf 139100905971885) (lf 68725718605909) (lf 16712007896))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 116558433779736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 98531217785703672605851654) (lf 13134568226422340206660)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080961228892078224) (lf 117661971955796) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14966972619) (lf 9150666052579048063144)) (node (node (lf 981886983952629915) (lf 3539315) (lf 981886983952629915) (lf 981886983952629915)) (lf 434201) (lf 12617996332616565440534) (lf 17114718383)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 69823216705591) (lf 139103053766813) (lf 141304224653533)))) (node (node (node (node (lf 1597587) (lf 141304358887615) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 15436144742) (lf 125906229502117) (lf 125906229502117)) (lf 499761) (lf 14967070927)) (node (node (lf 1319057) (lf 3244321) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 138549740404776) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 13208337187768711561254)) (node (node (lf 118208171532435) (lf 3391835) (lf 118208171532435) (lf 118208171532435)) (node (lf 6863008549520194945170) (lf 139652607492186) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 136903762026649) (lf 141303419363537))) (node (node (node (lf 581639) (lf 17249050865) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 12215001142) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 14967087321)) (node (node (lf 14161191059) (lf 3522869) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (lf 846776247694688404) (lf 51132995624981) (lf 139104396091597)) (node (node (lf 10671579287) (lf 12214255621) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 121510733373595) (lf 811091))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 16107315312) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276495052932) (lf 1153043565163184288)) (node (node (lf 83418980732527781374738436) (lf 3424579) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 136351925076026) (lf 3288719401) (lf 3288719401)) (lf 6376005711) (lf 66527500509225)) (node (node (lf 87421711769747) (lf 3342703) (lf 87421711769747) (lf 87421711769747)) (lf 855784546461073558) (lf 990910679573217428) (lf 17114734831)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 68725718556749) (lf 8389615675))) (node (node (node (lf 1302673) (lf 3522835) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 126454038577176) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 3342667) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 131955623329876) (lf 3557187619) (lf 3557187619)) (lf 16040845519) (lf 1117024664621449384)) (node (node (lf 1946378261) (lf 3424633) (lf 1946378261) (lf 1946378261)) (lf 8120606745) (lf 122609976631495) (lf 1974385)) (node (node (lf 55528088969251) (lf 12080701492) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 16980353229) (lf 140754468831452)))) (node (node (node (node (lf 73733) (lf 140754603065534) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 16644104312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 17114587351)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 12080185396) (lf 15906218155) (lf 15906218155)) (lf 13758980291) (lf 131407277777063)) (node (node (lf 7895918115861830975622) (lf 3195229) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 6107586579) (lf 16175177957)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 52233044189211) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 1187912) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 17248805081)) (node (node (lf 12013756563) (lf 3227961) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 972865490711134356) (lf 3408231) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638307680295) (lf 12544200348022960848916) (lf 9298240007367613317292)) (node (node (lf 14966579351) (lf 589829) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 120410684874907) (lf 1728691))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 1044931881915957412) (lf 16912621692) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 47833655337027) (lf 6778806339)) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703085) (lf 14362001480) (lf 7583703085) (lf 7583703085)) (lf 6375989319) (lf 136905372803303)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 8120623157) (lf 1761367) (lf 132507192058063)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 14832853205) (lf 2072701))) (node (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 11745452195) (lf 139648178307096) (lf 11745452195) (lf 11745452195)) (lf 1035945575865442438) (lf 129757943210180)) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 119861129461846) (lf 3691405331) (lf 3691405331)) (lf 62127843418185) (lf 16040681643)) (node (node (lf 4093878293) (lf 3539321) (lf 4093878293) (lf 4093878293)) (lf 8120508441) (lf 999917878962176150) (lf 13577312605488510992464)) (node (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 9298154428528259072156) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2471386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7242fc85f00a92d865b0897699ff099411d8a3699fb143c67dc0d10a7533e61bf8a2e99ef1b2c67ac4430cdd33ce17c883e96fb3024337483f907e2df2678c4670acd33be4c78c0f0a7533b61dd87e899d7110c3378c070a7130de2948c3692ab01d43a8887312522552478c98111e10f5e21584bf08b10f561eb806307a933a629185c299cf1fec3fc85fd18b1339605d811c99c708ec1324ce18ec208fc3534cdf976a12aa66ec4cb08a5336e2c68b0099b3132c22c4cd399a6336454386c915c5336636a86c7151d335e04b809b148e163432c4cd596021ac45814cd396362b9c3678a9299a3334457286cf1521334635a86b7150d2e162f78b849843162c6104ccf8eaa1a92666c6011945332e5d787c499931f646514cc792ea1f12662c23104c5330e119835299831efc1a84cbf933232f642787c491db25844764cbb92f61f1265cc70b0cfd32de2918c62996b09041a94cb38c8a050a658cc0512e932be1f4880c995b08841a94cab8fca32a65ff8984994f16443e74ca58e86304a5dcc7571771328e1f4880e99432f942b34c9f92f2243a64ecb970acd326e4ca890a99332f4c4984c978d5e1b7c3728c7b992e274a5c4cb8918f5325e5fa89ce992b0854373868099271c843fb4c8f88ce1a4a638c2690e05318e18387c098bb08543738c238e3e1a025f8c4d718b924964c0892490eb24ac426c075109a21d25c4c0f5191e03fc4db8bf1191e03fc4db80f5171231c25f5c3b507112e266318beb18762f6c1ee8379135e08ec4e9882f0b26278c4e18c2317123112648c5230f812fae63187cf17b62fac1bc89ae97d71abc012801f0dc626fc5f589d2991f03d44e38363136e268400e836f06f226cc4d78bdb060a08cc5ac87c0991b05a42e44c5b8a52316a645c42908f9322624885a8990f0f243fe4c8582d20eaa641c73300d1320638f87a898ff1d344054c6d9326215c498867297e30dbc63889b3187631b44f183fd104e2fc2636c7d318d931f66048bce98f70df44ed4bf5804a008c5fa4c598e6e316263cc30d074931c6012801f06de0de44d989af17b608ec3e589d30d5e26fc5f5cc7108ce2fac4a24c7796be240a63ac74318e719743494c718d5e088411d86e913a626fc4e7846718df197434b4c6d906a277a635c65d0e861ac434a4c6984761a9a633c30d07fa0e92632c23b17b5318e1b789b298c30b3c0444c5f8b1a1f325c4cb891325317626c880a916726244594c5b8c2a15fa499c9891265316639c806898af1d0c406484f909e25da444c981111131560e0840e98a7203c271880c98a30c1c1d2488b9306222a627c70d0d622f32626c56709c2202a625c749101531261e483a4988f0c341a84c45804a008461e4c438c4631063b6881c987f11440344c3d8a1e14f261dc30506a130e61d887e8986f189c25385c8986b112c2a94c338e7a01a2618c601101530be23b8584985b1fa4615c975185326244c34c278b121f3a612c5890f992f7e012802117bd308e41c880d0e86275a610c5210b01307e29085870c3e15fa60ec2150661305e2918c1698371d5c40e4c19895217221a6c3050699305e2ef85c2916f215445b4c158b1a2f5a609c85713262032608c53d181f214c4834c0d906a1f32605c673181314f4603c93712c22412602c9891201300e4068c0192e62ffe4ca899297fb1a4c5fdcbd312e52fe6314858497ef11943494bf58cba19ca5f9c8ed12c225ea5f8c9bb0fae277a5f7c311061e006a452c97111492fb63aa86a69183215c4604beb891623be42988ee97d31c9c3fc4be788d6159c271869297cb243c4bc899891c725c44714be388ce122a5f0c5170c0611ac2b34bdf8a2214f25eec75d0f592f6e182835297b31b7c5ebc8390f912f5633185190f792f4e4ca893c97a3132c0344bcf888619ca5e6c65d0ce12f2e4178bc98b321f325dac4c117692f1e29085890afd2f163418681099a1cd40344bc38d061a042668452977713d45dd4bc18ee613d40444bbf85061c225dec2350dc61aaa5ddc2d301112ee6416881c976f130c2e34bb589861fda5d9c7bf072e170a5d8c763105220725d7c933131225d25d6c10502062d9a5d5c96112852ea605d87c0974f10043198824974b149c3e04ba3874a07042e14ba182d2170a428c851126d2e7e3d98b9d888614e25cdc0d1173315a429d8b979712242a5cac4cf0e012e4e1d087c097230e6c3e04b8f8eae207a5c6c841000d2e2e066853a9713215c47f4b878d0a19fc3748218970b17b40344b83879a2dca5c0c7030e120aac261806896ff0b3c0f9486d90da218602a884310c12df641e800696f712a43834b7981a62dde0038055107a260442f48b9932a22e25bac86b130223e25b9c72f0e5a01a25b8c4a70c5a17025b7c3ef10192db63868b6b87761f9a5b4c4a308692d9e114822b16cb001c03a8841130621b25b1c86d00e92d863f28b5f909e262a5aec42b0e012d6e0a18a2a96b314ac296801a96af08d43554b55822616025a9c23b0d552d460718558969f081c19a4b4d81d215625a5c36515812d2635c87c4968f03a419a4b45842a1a0a5a1caa90d722aaa59ecb3b167a0d9410a8b4186f62a0a59fc363146d2cf61988b3b86ca0dc454d4b3996722c7459286b116552ce659c8b190d722c6a59cc6b30d8a2c8a59bc0290166061c0b5807700d1) (q (ReplayFast.packedGroup 6 0x1dc02b83e907ca28dc51d830d074a05b469e80b90afd379e07b81231bcb026c04b86589b9b35246e64de393361e144afc96112bd375641a86589b9b01e402c89a900f6016c39387030e0212ac00c842b08660a146318b869a9303dc03c807b1b9a375452d8d490eea1b6c6edc8350f9137563938dcd14ae292c2e58dd514a617cc52185111bb610dc6f0ca3f1bbf1b446eec7c5196214e26edc67f1bb31b746ebc37b145d351e1b88d47146537566e680f70246026c04b807900f61a1c3ba8dd3905619626e8cd87148d373e18587c09b9b03dc091809b012e20dc32c4dc98f8a35e635f8a3e99af14842be40f78246192407b8a4719ae296c6a8c58f1a85342610a86dd0d05120e1f2880c81ef1924525812300b2015c4d4805b0b96145c07b8a5b0b26166452185ff145628fc2418a4f088614e447f8905132a25844858915127a264c49b8d5114c61f6430285671a7616945cb845d146e12445298d791af6295c36386a50d5a1b8c1208a2f04361c0438587f50cea07f46848a329aa320743a0876714a6119c6a88c729b6b1d0c2338d539942202a241c64901ee296c2cc848314552f761e48be88a67005400c853289071f2c3748d5281ef292c28b805700b6172c241860514c603dc52185ff06ca28dc1b8837b146628bc1828a3f17ba1f144ba89891202347c29c80c5088636d419a4d8f8dba19fa437c3430d31150e437807481ef292c241860514c6180c28b86490246172c2a185950be628ac52f87d50136026407b87570f5a1eac357870b1ab32d843e240f781ee20725eac4670ad503de51f8a570da21f144ba8989130e25cc4ca890b12f625844a189670e821d9c3e08a5305e2119c5ea86990ad6363c07b8a3697fb2ff43e249198db219fa241cdc914c6292c2e58dcd0be6290c51f87d90a2e120c4bc89191332169c407814707ba0dc41b28a331ab228da241c903121e25dc29c856709061f126e6c05700b637326e4ca4b0a2e015c02d8dc91b9b17fc6e5c5951a85372604b80950b9617cc521837d145628fc5ee87c512ea25cc4c489951202242c68f85691b8f03146e2c0f50275370e3b3881c9b831abc3e54dbf9052306a6dec6e7145d36ee21084929a370dfc68d8a2e97bb1abc35f86d114a62f7452b4db98d7e294a6dbc283075536d610a8a4e9b6734f43e041238c76048a31bc097012a165c6cc4123824618dc6c48a5a9b6314343e04daf8f6615a26c4c5930f992e6e07a85688c6f2e6c6c481230c6e351e1b2837d1a9a28dc515810b01d2351a6d6c5250f8130e63eb8c389b571f5c6764da7813602646d34da98d5e1f126d3c7570f5936966b586989b472f4c4c24da18efe367e4c98d9d932a25626b8ca5700f601e4385870d1ae2293a6cdc7750e01215e51b8a630fa601e403b840f1946264c42b89850fd20eb41dd83b11466314451d4d9981d205126c4c1231b12365e6c38a5a9b2b32a43f44d938fca32a44054d918d9628fa6c7cced1b1b1f041828a329b171d0c35c8cbf1015362609185891a95357604b80951ab9349e22e8d269b0f025c04a836506fa28dc51581130b16050a698c8291a6136160fe8bcc9b0735cc51b4d818b221f326bfc85712e61f1263cca3b18f228da6bec09b01321eb43f787a89af7026c04c88330dbe1eb26bcc741101535de12887809aeb1c2c3804d73861a1f026b8c7011adf1b6c3ba4d6d8e1619ba69ac2270d29048e31b863b024634d245dc979117535ae4cc8d6992f225026b3c7d91acb24544c98d638b4a202c24887410e01048e09186371abf357c6ab4d6190ae264c6514d5f812e02541be8a2b1abb044c0a14d5b80ae26a4089811901dd3566182880f07ca312451d4d5786ca28da6aac90d1312259a6a9c379145d2e5e28784670886159c5cb85389aa3209c3588d3114ad048e31b81229a9f0c143e041239a96296c0918d4d812e02541be8b5a9a9718ec3e64907875a1fa2429c853120e347a64ecc9d1a3d352641387cc97370dc451941239486172c300863b024628cc07a8a470a1e35245cd8a2a9a93025c04a80571352352408580f10289352604b809500ee27ac09280b1028933e642989130ad12e663b3881e82472e6469a80f5148e143c04b809500ee27ac2b4890b10ae23fc29c8cf9028a048a67ccd470616042c5158a3f0886293c19a821519f1351e04b809500ee27ac0a2811e973303d452380c50a1e2e626a2cc9b12e5350e1be8a2a9a8303140688333146534fe1be8a5a9a7b01dc02b80c1818205b269dc0ff0ad134e603b89eb017a047a69bc057135202dc0784d358f9a296a699c857121615a2698c09b01321d5c39087aa9a5f0b843c04d2d81ea30ec51b4d2b8c32195a694c50f0a71349e3a086929a4b026404a8ce29a4714c40b54d218e82207268fc50f0a75347666586709a37026404a836b19fd346612086ac919f178c3fd485590aa233a5afcb5f1269345e18283309a2b1acc3e24d1388ce1a5a688c099012a08ec12e4d0f888219ba686c8370fed342e184830b0035342602b89a906620ce418580ee9a0f20cc3e54d05818a0cd2681c9e7134a022c06480cf16ed2e363a086a49147001c451884193062102421c843087a2e32436c86d00e930f622e856a96cf03fc2b540fb81a230f207bc9e7134a022c07b80fb16cd34060fa870b17992f7604d80991052) (ReplayFast.packedGroup 6 0xaac0c48bb500d1102e0de81c1178d102620580830811388e35f84670f8a35142b64e2187ee387e307880e9c3b1ed43dc8d8d1019030618687c107460ea41fd80c09c3711ec27384f50f5138661fd8bba9c2f17f42fd80689c2b17dc2fc80689c27019403383d29c2307042064e0f866a0cc40c980ee97872f0c706c02d0d0533ae32e8cea9c171bac3e5496792ce1ef2704c44315c1381e104868098c300f46304e058eca0ffc40f4e038a222e72700c405104137fe29485c29bfb187c40e4dfb85ea0bcc5594df98a4216242ab4df7837a16126fac1890b8d21ae4c0886a9be71a4c64c866e9aab1ef46aa85669be300a4016855a9b471d9c41283fd1aad36461a18a5b149e2fbc07b85cb0bbe290c2878d911b45253e4c0894e9bdf01d4083887112a6221a6bfcd7f1215301e29c8c070ce5368e6d18ddc9bdb0ff41ab4de98a72368e2218a3e9ae324042b3434381ee178c1a149938fa61f921a1c0f70bbe0d0a4a1c2e10f0d24de2e58c389203119c51f48538d6219ba3d7c30506650d0e52f8bef1bd2294c091809b012e172c521850f068619642cc8a2b147e119c49b8a4f0f5e295c35d894313261a6434982210f62198c3328901131224342b58d7114c6208407a80ff146e0ff45ed8a3b146630e40688853131d35c611089930a1e026c04b86590b3228ac51f8467126e293c3e586e9145e089c51b8901131224344cb856b101a03d44c3c3dd06a9240648089870a7214ec3f2843f0e2a340a4c9c7410e86207453149438a1e01e44f5893f128626244b08901122214ec2b580c501a203d407f8a33146e2f6c18287cb066a1ba410782468f5f294c2878467126e293c04d80990dca1c7c3d749378136026432e84430d6a14e447f8901120a26544c48961127a23a449b8693091633d43a0804314ae28bc37587ac868720bc41c8a3f1bd2294c5318a570e861f4c5f7850f01ee172c23386bb1b46293c1a1899511fe261429c87e519da30e421b870b146628ec33f8d71060e16cc3e04343921624f44c9856b0d32203407a822106860f741f28a3714760c341ab4c81813602643aa8c809bd337a43e586490f9d37ae38684430fca31dc29c490392f2240a6f4c0f717de172c35786db0dbe293c52b8a3f1ba6297c38685df1486143c2218539120624144bc8961131624dc3378de78f621f926e9c5e301ed24d64bc893497df03dc2f18bee9b1b374c4cd4bef9b1a2fbc52d858d148d36360918a4717de296c07b85290afa363451b8a5f0136025c2e58659107220bc53187d307d20d645198de7101a265c4c489871872318c51d4de794ae14a43a18a5308ee215a6c6ca4717de296c07b85290b1a3574515836f1b19375637287ce9b471f4c3868c751b461f92475c97911d5356e2948d4e97df355c07b8a470a52048c6ea858517de03dc294812313d601ec6ad847c9bab291c0898d429ba72eac3494dcd9062306a6d9c2150d09365e05f816a9ab710bc2e48d5b0f812fbe23b87c1135227ac5f74d5b80ee015c186831102d5353629487c099eb19743868cf49a171d043814cff8886150242bc9a913d6342c3e045ff8886293a07bc1230136025c04a805700b6172c52580f710ae17fc32c88371ba637543f78a5714c6296c67f8a4706fa28ac1b28d4d028a356c51b48578be6215a6b2c4670ace1a4c6accbab1221352600b8019062e1f0269ec3c9080d25066b5880a90af215c52780f71496048c04d80970b96297c3ea86591a7a295c38687e5131625e44a08d5914b620bc6a48d6514c6291c290857d0f9e117463a8a530dc628bc1bc836d145618dc5194d878e1a1f944c5897912ee1b143e24d5990ae293c07b81230136025c32c8d3d14ae1b1452f85cb14961f543868d589b0732f44c54d3d907234f452d4d65949e20e452b86c7147d352628b8a5f0faa293c02c805b107220bc52b873f14c61c3430287e5130a26546b24b59846a1a9a42bc0f70246026c04b805700b62d642ff865910ae3524531882f1b2d352607b8b5900ae016c2ff8a4b14be215c09185cb1a92365a6bec3ad18593526290809b012e196441c8a570faa35f451d8d4919da318c5194d4994ae1f544c289951326360c1f48d489afb0f9461c8985132a264c6a4c80d0e86294c6a3c6db0f9d215e091809b01ee025c02b805b16b219642ff885714c620bc6a38a5a90af292c02b805b16b217fc2e58d49075a291c30288010a2e297c3ea805900ae1fa44c5898512f226544878977122a264c2d3880f1016051c1ee8741147e35f452d83d907b6215c1868637187634e43e04d7d8f8a159c35786bf08ba1a945294d49948e292c30288010a2e015c02d8b590bfe297c3ea85cb1a92265c4c48987122e169c0a38857187228ec1868ced14660ccc2a487c098f30f741f483e518f135265258a5f0faa203c65183dd07ca28dc51d830d1b660e925accd491b9a296c5ac8a571afa1b9c6eb4b5996b228fa6b3c4371bb933fe04c80951ace1f1435786b90da60d945298cff145d359e302851712e626546b34b5981ee048c04d80971ba62d6269ecd871a8d2d666e68a5b0da2379c3f787f31a9203dc52581230b96298c3ec85f3148614443e28ddf12ee25cc21b8979132a26646b38605148e2d6440683dd1a792d664d489eb00f6016c3a18a530e061a1438081e909562d6423b857c9a7b))) (q (q (ReplayFast.packedGroup 6 0x2ccc54c837515613ade32f84929d6b222c5b14eb386f63ac61b88a809d5f3abc1b4837515353abe540835f15053ab63ed87d9159d3aae13a87049d5318c431980129d4f0a0c641436b86d62a0c1bf8a6886d70dac1b48a649d4b2c843668a989d471cd40348ea188a21a1274fc2cd05a207ca74ec23f0d593a6e1418e690e053a6673487009d2f021c74ac4ef1d271c2414f82849d2313cc27784349d0f00fc01d85809c1b3834727c3e5101d38a60dd816a9c1b328c5594c75805638325d2c3ef101d289e01580290669288e3c887990e01287e3eb87d315b5286e0df811e942f0c243e04a1386660ce4184821a809302540244a0f94162a0c1b18a6494170de41b08a68940f15640ca855294070c2c5d249bd8246179c4de49ff82320d424fdc7d50fae2b3a4fbc2990e0527ce215844b13c126a600a830b135127be18b803b007a0d524f5c02b00520ce24f4c03f007a1ab24f0c701053e1cfa4eac7030d0a26860f489a0939b1c0c34081f1134127163588a90937b16bc2f5829f00d126a607189a7866a0ccc153821a934712a421a429f8e020a7c38449a1853608624cac1fb1799260e3588c748037276400d49819392260a4bcc9c5130125c64dc897892df27844b8496d93ba25ba4b5c9e512d925a64e0896a92cf26d44b44965935a259a4b0c9d512c9254e4e88960925f26c44a9492d937a24ba494c9cd1259247e4d489289193269c48f4039804e00e2017c9a3005d007600e88c8931300ac727408985823a1a024c0270091011e0138046803f0234018801e8027004c044401180220222007c00f0111006e50d801a9307282c00d4981940e006a4bcc9fb003525c6511801a92df287c00d496d944e006a4b5ca03003525a64fb801a92cf27bc00d4965942e006a4b0ca130035254e4f9801a925f27fc00d492d941e006a494c9eb0035247e4f4801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a464c9a100350206040801a807700ec00d405591920152003c8c9000d01d64948074909324a442448f5925223d2448c929112121964a988649097254c425484792a6211a333c9710ccd21164b88844917f25c445f489f92e2227a442c971110921f64b8887c90bb25c442e491b9306247a479c98311e522ae4c188aa913b260c44e487b930621ea454c981115122064c0888091ab25e446a487192f221c248bc98912cd21ce4c48872922b262448b48c39312230a469c99511a521a64ca886891a3265448a40af91a202ba463c8d1118d244e496891a91b324b4489442792c2109a3dec96f0f79235e4b687bc91ab25a43de48d392ca1ef243bc96b0f79199e4978666884f2364213487391aa109a438c8d7084d21a64698426815f21dc057407590e601d2432c87100e90156434805490c7218c02a484b90ca0152003c84b000d21264248006908f211c0034845908a001a6f9c65d1be533ae35a8cea975b00cc5d64e1b807e386a67ac6bb19e920f6011883c9c3300fc70c4d85861e38a2624c30718912f0635b8d8496df00fc5e041c7811e071a06bc02101ad14063ed8b6e8403008c10042038046080a083c033020d08be01a822e845b00d4116446d806e11b2238c03708e111be01b846e889300942244447804a111a022c0930a01007e00f80448a07024c28140d580420352747c7d316d53a363e9880c9c9f0a6c7274e8781323a1a6aec5911ab9320636c8c80991700fc6454cdd805a3372745c6e31a4933660168cd899cb00ec672447b807e11ea23fc03f08fd11f601f847c88af00b422b404980720122285c09b0a1503b601480ec81df00a407740f1805203c2175c09905d50bbe04c82ee83a3025c0e840478072011a5ddc03f1775047601d811c823f00ec08f412180760482125c03d0495091601e8244824b00ec0924453805a114a079c02901e50bb604c82ec843f00ac10f4249807a0922126c03d0499091e01e824688b300b422c4455805a115222dc02d08b50876015821c843700ac10d421980560862728c0291ca10f5e01683d69d131ba43e7483d8cba198c3328007040620f44c0889a9d0f0a641764e85861a38ba741c7290d013a0603383da9cff129c2e04e7d88f21ab273dcd9f101939e625387009cef12043bf4e75894e1da43804977933225e44bb8d149ce714a42be48b592f222d2738c60515e139be3948701097e19fa736c1bb074939ae28b8aee9cd31c8c39280689ccf2dcc3fc4e6584f60e8a435c86b00e9398e24d87009cc3119c6d74e5f8c3e2082411c6011045219e02a892910cd397630285170acd396e3db866e9cb332f44ae4e578f7e0e9272ac7d30fcd2106420800691bb25c446e4e5385020e8a46dc98311b5243e4bc890f0ad138f60fa8e3c9ca302cc0c380f09c9f07a410e4e4d83de07b41d14e4b9b3e1e02724c0ff14dd391e3b388249c8b08a433286949c87316c2bf852d02d92dd65ba80749c830a0c1d14e3f8c52209271ec22104b938ee5fd87c49b5f36bc3494e398dd21f2a71bc7d30e1a1f9a6cec70d1c6524f66ce893c9c6b145c5784daf8f6e15aa485c973132a242c4bb8979133236bc4054e338f021f9c718cc2912b5320e1d583a303122e0239ac735190538be11d834e9c5b1b246974e2b85f60fbc1c44e2984820d5a713c5230bd21fec6748e258b82) (ReplayFast.packedGroup 6 0x27363ed88c513320e248038c53034e2d8a212c9f1135e28b41da87db05ea2a2481b8a95084a40b44cb9007101a314c3a08743152227344c58985116a23041c38389034e219403a887f115e3ddc19480a102ee40a61b780d6939b27c44d78a2d076a1f6c3f390290e161c345468a8f0a461b6c4e64425951227c44d78a2d076a1f6c17a880f1332265c45a8c9f1852230c6d587e71fe20e1c1c485cb02f61c4c38685db1096219c43185a102a221fc45088d503ca080c4228329084a031479e8df9025a15b4545503793e226bc51687db206e203c8168975206540de1da82f51332265c45a8c29118636ac3f38ff1070e0e24389870d02f6212c43385db10fe22842d088d503ca080c19483771e79354e3a484631aa540d60ed8202a0672a1c818c6d10f8940be6098984a05b0ed43ed82f51852230c6d587e71fe240a41c487130ccf05ec2ed426d8a1e0ed43ed82f51b561f9c7f885d90bae1c34425886310c2223c5b190071332265c64f88d511860e1c1c4826d02aa068c001856b08ce199a815c37314f540a63058609076a1f6c17a8dab1fe2167c2e985d5071221844638b63133e401a813c70d0efd409625d8fcd90ce3f327f5c50f019a3faa811c98511a21692810c8c713213cf60a8814b01ad3bae775836d1e7a2a5a80fc53d203b303c46b4f3d981a166479e501b906a17cc2ae865b0caa13a4262850aa033171432b84e50a15405e21484549e97148c2ef855690eb03447a5461190ea184280acf5911a5404e21784ed08f540466b48c9f1fe9403e310861d1e6940364288876a017024c0488784a013025c04d8bef0cad401e3ed83f1200b1d2c4064c338e7630ca801c18d0cb5379621f84848247379404b809b0246196a800c5210aad3ffe015802d1e413ff601b80330ad53fee0228f6780aa23f21d9c2f507663d9a7fcc4a10a153fde068853c9feb119c7f9c6930f6e159a7d4c30f1f513fc61db8fef8e2a1f9a6bbcc6b0e1a35dc5e64fed92ae1d427f5c1070ad1088e33282230d293fa62a98fe788563f9625f84549fc7170c7f0cfa50ab53f2e7e584849fbf144429c4fd388be3f4a7eec58b0aad3f6e29185e90aad3ebe7d781c69fb3223c4578b7b0e0e12847ea81f50652033429b815511aa01c47ebc1e504dd3f5622986849b1b1d342328d8d18fd3f4e28c856685bb0b7438a87809fa31abc3e74fcf993e15ba7e6c94b0e353f2e64d88e69f9303d479c4fc78a1e159a7e2c1130b22050a7e1c45d08693f06050838e9f633ec42e04fbf8e3e19fa7dec6851f7726843834fb993421a027dbc0d31a3d3ed629883110f813ece021848a9f6306ec2e34faf90ca22627d6c30f0f813eae12186ac9f5308f41a74fa78d4a2c627d2c187016603b27d1c1870ab53e8600184709983044c6608f129f3f1c9c3fe4f9d875e0e227cdc35b15853e661bb8a949f2f25ec5d586989c9f1f6c7274f95876e1f9c14683869ddf1d2c7774f9387e60fc45b14f918e3226527c7c37f14cd3e3607081989f170d8454d4f899466003c009801112cd27364e687c09f0f25d46148c389f0b14842ac4f839952203a7c0caf50e862bda0d1c1a3014e05527bfc65d0d6e19ca7bec2b704dd176e2ed884b12413dee008892e9ef300444b64f7783ae0a2c1374f718b163dc2054c56d0ace02a40834f7596be1f9a7b9c09f0a3615a27b8c11306a230841aa830f0622154c214803c9edf146c05385689edb113c2a94f6b911e05527b4c0cd06513d9e0698328971714545c54f65975621da626c60d18993d8e27085669ec318346508c7e9ebf2aac3a18aa89ebb1fec3fc873d17093d6e221848a9eb3198432f88409eaf0dcc53e4f5583da0a126b3c5cb1acd3d4e39386809ea3143c5854f4f861e0c444b54f4d848211e479a4f4b888614f27a4c4430d9e14e43db8bce9e8f033429e4f459e72291a7a1c4430ce93d0639387f69e7f1b943e54f3d86de299279dc2790e053ce628785689e6f143c46a4f358026003c01e4f338e561a12798c043091d3cbe36c86809e5b1c9c5904f2b8e4e293a713c1fd0ce938965968743164d37d63fd87f71c4a170a6f8c5e90fee1c9c2f487fb0fee0aac2918df11c4e37d40c98069176a171c0598e289beb0aac29185e91be2156c266845500d210ac6fa4f29854e0862793c66516c93c962e68ec09e47231c4cf4f218e4e1a1278fc37314fd3c762898515107d147e28f88449e3717f45b94f198e3a01544a64f1794a228544364f158dae2b8a789c1130afd3c46112822316c93c3e341867f05520862786c11306a13c2e3938f0b1c2e1fda785c73d0ff20a9c14e86850e061c1c22784f119bd3c26122801903ce2f0a783cbe510153c161b78a7c9e070db45454f01922e3bfe4cb880a9dfb13d423d4efb9d662ab277cc37515313bde073855c9deb149422784349de72a3c778c36d154d3bbe16c87849ddb0fcc1f8886c9dd70db47598a949dd32a2c1b68aa29dcf1b7c3e54ee585f63b12771caaf06da2a5a770c0f506a13b7e0a88b769dbb165c3e64edb87be2b1a76cc3611575292e5258013001e00444944ed785ea245a76aca891da70db45504ed1951a3b3e1b68aa49d9b0db454c4eb59d6a054a765c7db0fba2c5a764c36d15113b1e5d28ec5922e265a761c36d15193b0622285389d7f19745874ebd952a3aee1b68aac9d73)) (q (ReplayFast.packedGroup 6 0x20943c8882093b3044c2c78c5a805b3ffc016405d859e091a016c00b0012003486f89dd219a259c4b7805d13ca436c016801b18ea417c35786e90db624bc4b080618e86438a02ed0df13ba01744ec882d1e7d017602e90df13ba1ddc03050e385c20eec719406198ea1b6c87289b5135a1f041a7800d00160184123808705a20b2441290e30e110176004800b001a1ddc86f89dd136a26b402f805d005200ac1fe83d9066e259c1b689b121cb1ba483c50e38b7212aa870c2850e11436e006800b00121f4c86d4dc59b8a15aa86fc00b0012003486ed0cd210d436e7ff896ea1b30bfc28a8916a1af135428150d588722dda840c44320da33da016c02d00564202869c5e31925434607f8f38a19f0f2419b505b887a14e24dad05b136a43364d68a26a197173c3ea87e8a19314442e7853a9f0b162c7c250c7913e080a862c4df0d25430e1648702a183229411750bf85a6103a85ec28107fe0eaa7c1c7d30b9e18147c19088a177183423185669a8b351467850b98362049285bc6e30f9d42d64078c530c2142ce14083aaa1631c343f650af848a1ab27f7c0a102a50f061e08feea15b13fc43650ab9a8a15aa854c5e9214f148c2ad50a58bae1f92851c2b510d5428631785c0a13f144429d509d8e921834408509b9056207284cc4b1096634a20c1c18302fe347a84bc3950509354e3068d52a12b1864410509387621f9a848cd830fcd417e016802b20bd423e1408702a11b0b2c38444838fb6120a845cc290fca301448b866b0a7142263e98ceca10f0dc44b35085838206ec1d349b98c462ec24d6c00b001200344dc8967135a420e1b8896ca1031c7c34249b9801a002c00489ad12da0c141b289b8a0ff1634606507d9e3a226c100507b8cbe198441f507980be009c015907784c6099c16182eca0eb0db4497507385c241c63e987431c6541be1b78964a0db1edc29e506b8cbe19845bb41c5838a41a632b87c70ca5419e35286ab0ed6091282ac65d08ce27ae46b88d916cd26b682a805f00ba26b44f589b4935b0024005800d20aa25bc1b789ad179616644f287cd0f9e20e400d836d13621ba437189d1067e2582664c60519914156004800d001620d43e6859912ca0034005800920aa0c141b78966868f0d1c35650658d2e03f478850638e1a006a4f5c30707b227aa830c445087a2dda82fc70b0e1a1a144e8505d91a6261282dc359137141660dc8406a0af1dbc40f505586c626e2800c5872001414e395872900d141460748332a09f15ac826cd590d2d412e234846b16c941261e783d100d12f463fc87f7079e0f445e8504587960f3470b8069099a1fda6f8cdf10bd21fec3fb83cb079a1334034504182c2171a80dc51711a940360fe8a989ff70e9414e83aa9cef08543404d7785c21b4c3c2493d8fce1f941df83bd09663fea470c5f30fee1fec15588e100d213240dac6510cb606d40e848e1831e064c80d48db87fa0e8a2b0c4430a2211b6806866e888f0854395872906620cd40c980688883198417b88d4883b0f0438c87e68827198417b8916867f1f4c386865d0d621d0c6bb880d067e1a4c49f8d69185225743f384130f010cfe3a187d31aee203449e83dd10161ac432e870d006e110426f8e7712ba256c49a8d6918522f343378bf518d61f943f3841d044212dc0c182932082111c470846d0ac20cfa223c4b7044207541ee88db1082111c28a833f91aa0bc419f834f1469410601b90409cef1f4c3a18d771016137c2208037101a24f40d686b10cba1c34805877f10d623e473b866f10a226343f284b3008939de26f84b1008935de3a186b10cba1f4c3868999132e266c49a8d691852257c5e6866f17ea31ac6bb87e50fce402c14981d5096e060c43388a11d1e0802220c7430d6219743e9870d0882202c4cc899b126a257c73b866e8883119c3a187d320921d0c35887d30e1a11043c0904517ea24c44288bff131a203420987e6888300dc3a186b10cba1f4c386895d12b6256449a8c2917fe2f343378bf50fca1f9c40682930882060c49e904190c24102824c6b10cba1c348058a4512ba256c49a8c290cde33d43f284371482172c29090478b0e154a822c0370e861ac432e87d30e1a1dfc3c084ff090219bc498885117fe263440687e50fce24f482081830522218249ec7430d621c3415d82b318d624f43c05043836e0472820c4df207f06b45b1503d8476098a61fc5570ab2065c61f503b8022004c01d50398c1231fa81bc029005a1572819c58109e6322a7ecc45112313e66049808d091e28f2775c6051601273628885a6884b02c4076426d8fb60bd477583b506da28b44d789f115260f942128f99139a40cc54a8fd90b321634407900718a629945458a870c1e1814068807504da22bc4c58985116a23041948fb99eee0e1a4e6c3b50fb60bd44ba8973109e30a45ff8dab1fe2203c2eb85d910c227327ccca890b2a164c7cc8a64884b27c44d78a2d076a1f6c17a84251d662a547ec880f200e203462987410e862a447dc898b130a22d446083870712069c432807516c6223c4578f7706520ecc06681550a2223547ac8d47151d3ee61da87db0fce1c2c3868a8f0e061b6c7dc4fd98a6a26bc51683b505ea26644cb88b51852230c6d587e71fe20e1c1c485cf0bae1764385870d04d22a3442588671fb22a3a816c6051515) (ReplayFast.packedGroup 6 0x3ba8a0c2830e0d44e619a8331032644e289fc307066244f61e283c700d144ee184833506621a043418193099a44e61558068a26f1abc340871f226b2c8c3688ae492af21344ab4b7f8df20aa45bf8c8285670c4c18a897082fb0acc8024131883205f409881c6a2671f943f487130772217a832cbd319363fcc2b3856d0e9a1edc28c851b20c93fce5e98c9b1fe544c6336871aa25f244c4ce512d8a4216242a9512b8a6214bc4b8451f899e065c034451d8a3a147a894c18502d9449e48a87d90b4a273440784dd034a02840bb82bf10ca150c5b1888f108a3d640a98301122d449689285f91a562f041e587f89d6b16ac2d281a502f63ad2892c7fb0fee0f345e0512396e60f443fd512184721a9a687c7171a1d447e51b8011001e004c4b8511d837e047284bc3d1066a0c1484b87f116e601dc03c8a631a7a2e6284bc30b06120f3c1e490970ece1dac531896b050a3dc424f8706a12f0c2c18487010e0627a424f909700f23dc288dc025004619d288cc0e301d605b250dc0bd1435259651580110026003c4b251138f7e0d3c1a981bd023d44267c58a80a1ff016402b83fd07a5414e2218b7ca0930cd4822c0b718b140ee41587a097a30b7c436400980122f426f8c0091be1403e00490449ee300248244f5d8012403a7a6c009207530ce0048c329e6b00248294e678012399a223c009088d30fe0048c3e91c300244704df5801237d278dc0091eb93c2e0048f709d4f00247a64ea380123cd274dc0091d453a660048f0a9d0f002474d4e6980123a9a03fc00900fd385e0048e98937b00244de407d801201f201dc009007527be00489ee81030024040403d801200f270ac0091d0d00fe004803e93d300244f44e0f8012385a39ac0090e6934ae0048e14990700246414ce7801239a262cc0091c1d2f160048ce69783002462c4b8580122e125c3c00917892e0e0048b8680d300240344b8180122e025b9c00916e524a60048b828f43026c04b8d2a865b065c0c583a684c3444c130859312d909860048f1b12521fec3df910921fe445c2ad803d007e0cb4355896112a625a435a870b00fe00e468a897512662f340fa911900c603ac4b38bc1125e09843d082eca2330024884891f16e524a600487bf1e36442487f91170ab6247c88c432da22643fc78d91090f7e24a42cb87c7222e0cb43fd511983262dca494cf1b12521fec88990ff22121efc2ca9117065b156c0c9832ca22f133422a511588aa156a494c96d222643fc4a991090f32006c31f8928a22744243df8f1b0aa6133422a90ff8e4e4422494c0090cd21efc78d9109123e2dcc39684550ab6002487f803b0f7e00fc2c289810f8a25cc5ff8f1b0326061c3fd85c3105624a44b58e93221b1f64302880a865b0cb40764f1b8012442448f8f1aa21317cc884510b80121efc88551098fee20d4004807f0ffa425c88487bf010225b4886855b0e0e444625f84aaa12f0a7484b510f85460bb287fc009007a00fc35786b921fd442600487f70ffa01f488488350c7e25b47a5910d865a421a885c5891d0d44263df85c31766441e0c4816aa20b0a743835103909e2d22880c29b05093a4e0048e92a1ff1aac4b050558886377281fc4d7207d337e0ca83329427002448f8b7307a2284c4b68cdf06fa0ccc072896499bf284c66f896c9d271d043a189e912c1337e182836512e1284e004891f16e60f44390801b0e4e254c397870b00fe020450988270ff617f45c2819512f224a466f833305e20c1c749892d0ece1f744b0865d0d6215844b44a138012247c5b983d114260ccc0ca88350ff5284e004896b060e24b43ed82f10f7e00ec01e8bdb12e21c84397807f05da247c5b983d10e4e43fc3f78a1301ca0d8c4b24a13801200ec01e8bdb12e2254c01c8a1304ca1f1c3718e870aae05044b08969130225e44b2850f20a943fe00483d11c2a1fea87ec60f07da204287dc82b0fed26562b584df0ad107de5e6899503ee2dda87cccb10a7943de08d8350a1eb1bac3e850f38dd62f5a878c76b211d43b63f387b10ce1437e0db811e8f1b1e3432b50dd8dc231a2866c47d0b0941e607a8356a0eb172c67650378d6e119c2218fb2995b19242e14a2782360d5a4eec60d18fd274619f801a9393173c6ee49b18a2e26c24dac0f5195926c63028568935b2fc4281482999ee1ec43f3405f90b2007a006c0f5001900b62c9802b905e1f32014c3ed10d9009e3ec8605101d00361ee8350801720a44104009801a002c004802b12f2009c86e896c804f00340058009219a259c8378029004e3b742cb81450c9640da015c00d00160024866896720de00b448690df13ba017c0058009001a43344b389b50052009c1b689b1144e00aa02fc00b001200348668967136a26b41a880f5022627241b689b121da27444b0402b80be009c015825d04c61bac7ff4a27869616640a0402d8016002400690cd12ce41d486f89dd005a270483c49d18a1e003400580090ad6119c4b449c190721f2a016c02d13a20034004800b21da258432e8c05126626b435786eb0036270467a8443179e25bc337870b144e259c19385410b9643be41a87f6a1db26d4013802b207b1b8c81e50eb8d9a1f12874c50f0ad5439e3318665108943962e090db89ee1c02861c76d0c5a209282fc7670d593ffe16282ec98eb091c16890c293cb)))) (q (q (q (ReplayFast.packedGroup 6 0x26c3008653149e1b143e2897f10aa25ec4768975180a279c04583ad1a86049c2c78595148e28fc521860f0886143c435837b0a7a2164449801f02621df424751599aae374c7cf872714c601e403b805900ae456451d83d3081a0f943ed915b101a266442787c506f61abc73b8a2ea2b70c1403c80590e821c0c7aa834ea2ab026c04b91550ca545666e9807900ee01ec7cf9157879234461b88f889217298c4858a4f0132025403c805900f60d941bd8371146e28bc51982151a220c14198825d0eea1fc41e48f550e05455630a80f7148d242e6ab8a570d8a454c3e2897319362ffc4ba8c0513ce022c19d9155148e455c1f583ed1216049c2ca8a3f1486146c2878f390886150c29e88851ee6041a485c3e514760f7452386c50f8a25ec5d587c3147e166c4858a5308ce260a485c30d0f82242c69c8d84a2af295c40788110f661d043a1856714a61174356823b1bad45566a8915381ee357c52351518d96110c788501586be3e22804c335016231623bdc77b08313c463e28baf0ce53bbe3908d0c9d8b05a41d44d459a8a1f126f4c07900ee01ec2e78619149537262888ddc99731c3465c866e9b7b143c6b24d9186de3e226bdc835105e297c19f8a629af305a42e34d719ad6203268dc44319d619bc3d98cb990a226343f24ba98b260dfc5218a3f0a1e119c22185670cde2d6e499890c92fb1d746bd45638b1a048a1bfca470c3e40221a6c5171d8a009a1a0c0bd175103de1a68a5301ee03d41bf83410dba158c517490b861a36b43e08527123d158e04b809516b5146e64d8bff21761d243d9880a86830dfc35780f7147e293c6c88d790f8a25d44b98933180a2ffc4be8a431216328c07b83410ac60d34529837f0d5e293c3e2897317fe36446bc8975126628fc6028c9b12fa290c485880f10160afc0d4807900ee01ec51b8cb91f12346c3a48a570dc2146a68dc9e70116150c442837701510d061a68a5306fe1abc52787c512e62ffc6c88d7912ea24cc51f80f7180a326c4be8a431216203c40582bf0e8206a44f3808b00f201dc03d90bb0ace2d8c22e8341146e32e43568f890476146a1a0c9e7134a040c1a0901499730dfc3578a4f0f8a25cc5ff8d911af225d44998a3f01ee30144be8a431216203c1ee80f5187525f607a8097012a143c221853d018a04f40968a2a86ff0d3452980f701ea0dfa485ca4f00f201dc03d805b0f621f643e987db1496297c51d85230aa610dc22a866f08561c2c2e3870707321ff2401c5251ed9146623d86a486ff025c04a851881ef28fc1a68a530abe026404b809500ee0dfc07b87c50dae346c5178a2b04ca05140a1823b197103de40180f71486143c1bf807900ee01ec4ba890b180a30a43028d791496172c6c885e30a72297c21b87d312f9200e07b8a4306fe28fc1a68a530abe025c04a80770e82200c3e286d71a3628bc5158c691a6705140a18cb981620492401c50f00f201dc03d897512e630146148c9b0ad226c46bc88031496172c6c885e30a72297c5c6c43712fb32e43f240f781ee0dfc1a68a531af225f42b6845d1a662e344854d33947e0d34529855f0132025c04a80770f8a1b5c68d8d71145e09945158017047604940a1497d947e0d3452988d912fa1f1436586d1149e320452b437f8d5e0dfc6998a4301ee154c6bc850d1b9134ce1a68a531b7a1b6452b86dd145e1abc51f89e7011601e403b89a500f6143c3e2897512f625cc6028c2912be326c2b489b10ad626543078d791496172c2f18ddd14be10fc24087d30fd21f9414b818310c23bbc5b1437f8d5e10dc1bf8de9148637743e285cb12e635e46994de986fe1abc07b8d791b9335fc2b440f78bbe03da1bfc07900ee01ec28785171486292c1bf85df1af10dfe1a68a530d5e1f146de850f1486113c03b807900f6145c52586770db21b7448587410e063d2c5178dc906fe28aa6e4c07900ee01ec07480dd1f1209b448f8283147536f6357805b149e36446bc87c5121625d44b987411266326c2b48f390a1a1edc5218553086e11546b68b5c96b70dfc5ad4d798136025c30086529ae3026404b809500f201dc03d8d1b1456050c0a280b1024a03a448f82411f12099428dc375145d14660a18d1b14550d366bc8d711b9225ec4b98bab069a28fc64d8bff13ce026c04c808b134a119c678856d1fe61ecc3db851b0a321d043a1874d101e1a5c52b81a90e3e3c446de87a89ae335e43e2897317a62ffc03b807900f6181452580970c02026c32985df1486143c2f18a5f0fa6172c306860f13ce022c4d287c51bba25d46028c29120214ec4c987e902fe12e414b886116c61d3c34c82bb1d190d36527834d024533362878d7098f303a42ab434d8d661f1404d809712e62ffc8a88a5f0fa631e43298ccd069931e64ba8c050b9603dc2ef8a430a1e37a21a6ca3712e62ffc359915114be1f4c63c8a3312f62eac32e809b012e194c300880f07ba28fc2338e230d2e03d4110834ca2a325ec5d5915098f325ec5d5855f18f2297c8a8c83714ae24044c14c79863225cc5ff89751852200404d809700ee016402b807b0fbe1f4c747908907b61c2c2e586530c0218d4405880f0e8231e42de8700a29f01d4453822ca29b1ca4226870109ea10d28a5c307060a45261d88ab2a28f0f2418383a29fcb2d747f2514586a601741a85143802e) (ReplayFast.packedGroup 6 0x296c4188a5706fe37a451f86d10f8a25fc42a8973193625ec476895f0b9e175c2ec850f1002049c04589a500b6217c431884b124a217444c85650ace117423185ff020a06a40cf8a370f420b84517823b20bd1e863c087e3083117fe0988a5f13ce022c0e3886b05b61d9c3c088250fc60f7420c45658da206ac2b2861309fa12346bb801e80b71c5416f878080b302640988a5f0ac624044178a5b1062295c1bf8a3f0da21f144b98c9b12f62eac4768975180a173c287880113ce26942338cf10ad606ac02d869300b21994331853d090a027c26b80072075016623386d10f8a25cc64d850f0ad603d44ba893319ea293c61480591aad016e4f3808b1e561d1c8494059886e01dc03c807b0b9e292c6f485cb1bae025c04a813b00b20ff462340598a6a016402d8a3b166e1f5c1d885c30fce34dc3858db286ff02642b189010a1e20bc52d883114ae34b41bf85ff14a61ae43d045ff86ca28dc1bd8a2f1a4a1b742ff8a3e9a7f15ac22e86ac86ff158c48080990a1e20bc52d883114ae04c452f863f147e1b443e28975185230e41bf8a3b1b46294a480ca470b1e2402696c099105e296c4188a570a1e37821bfc099105e296c4188a570d72158c1bf89010f431e843e249018136025c5238bef0c3e194a3d0c973193625d46028097012a240468f856b018a03d409e437f813220bc52d883114ae1ae42b18097012a163c3e28a47147e25d44b98467180a326c2b58dc70a7502662b18097012a048c1bf85990a1e296c51f87a10132295c36887c512ea25cc6028c29122a326c29d80c51a5a294c2338dc49a5b04c452f807900ee01ec3b3881d0c02186452587d51a0716943f284911ae902663d0837f0ac6048c2cc8a5b147e143c6d386af0132294c36c9055149d02663d08a3f06fe1d5c04c47a18262297c04d80970b9637a432b40998132026c3d5870b0a1e33ac38f8a4e8ac728ac69f8d2d14c6350c2b1850f145604c452f809b012e01e403b807b0686195c3d08a3f0c0237a452587d51a0624346788d3b0ad2294c51b80f51a82262c4818539088641126a0cced187228cc51d83fd1875340e3ea850f180a30a429d853921961f9421b8443087e10e41d6870b052e293c681867f0db6294c6a084670cca0bc46aa4d39a1161122696ca2b1a7e04c452f85631a86026c04b83430cae28ac28787d300f601dc29a80791b221804400855f145601e403b8d39147610341f2880f1332327c69d8d2d0ad134e603d80770c6a015c18387c10a6214bc69c85bb01de247c8ad8334a2bf103c0f683aaa2b70c1c03c807703d2079c1d5915997b6103a6a1ca2b1a862cfa8abc52f0f81350e6a18a5b1072295c4178a630262297c51590ff813202541bc836f145e28cc7458a53067e293c10a86e904cd425e3a583f51d19424e426903b9256184a7b1c0fd0c1e15a2795c4e31ec5313664d8bff18992e862988ba09ba7279c04583eb07da2d8a6bdc20f066d35464f3808b13ba2d8c1f5874f1d192ea65278d7b14a5158e515813114be026c04b807900ee01ec5238bef1a86296c2c685630ca620bc41c86010c2a298c52b8a4b0b9e14445d48a4f0a22173c3e987cf0d5e1b6c3748a3f14a628bc3a1880b1332266c4818d6912be432429c822305ba10fc21c8d02971b26644cb890318522e3429c4d3d98ee43225d4c13114be158c4178a630fa620e452b8deb147d25f63e9880a92171f5c84948578f7e14b407783368efb135c271877e826325f441b883514b620ac04b8dd30136242c3008653026235445234131812e374c04d897d106a296c4158837121618043298a6300f201dc03d805b0c0a292c8ac81311486165467485230b8212a422a855b10ae3e92098c97d106a296c4158837121601dc03c807b14c645645278a570d8a1f144b98bff17521df4098848322ae28ea5d4c97d106a296c415883722b2293c52b870b0fe2296c36287c512ea24cc6028a3f08862ea48404d31895217025d4c6c50f8a25d4499867503ea031403c807700f60ce4688497d9ba6026c04b81230cae18048ad897d14b60df4515858f0b2a291c51f8a431a6240c45d44d318e16025c04a897512e624cc6028c9b1e7203d409d80c521023caa5d4c72114ad2df636e8b5292fb456c385809b012e374c32b8601024616342c98599147e28ac8af903b0ff634c44be8a530e4e293c35a8ba892fb28fc4be8a5716fa34f4822ce27149d34f64be8a571486291c287870b00f201dc33484430d8e19bc5cc89391a7a303c74583050a7a1f040628533134d2df65218a470a1e28fc385807900ee01ec7c480d11c4e293c22186c716f9389e36d87ca9a6328fc523870b1e562004521850f145619a4221865d14a634c45cc876714ae1b1c71389311272326c60787cb0ace34ec29e86e308ba28dc06286ad21fe0c1412089a69c4f28ac03c80770cea07d48b08a2f1c4e28cc69e8305212e41143e0516180f201dc03d8e8b146e34f41ae8f88a2bf048c2c98a430b1a291c2cc8a2b147e456c385809b012e374c32b86010132025403b807b0c6a233c3938a4f08861c8452b86c722be19bc33a865d06f207d45298a2f0dc6099a8afc50f00f201dc49889391936303c2b48d3b0a7a03d451b80d114660f242068c3aa2bb0dcc7c4515b9ba61fda3becdd30ff904c66e987fd0e96202427180971ba6)) (q (ReplayFast.packedGroup 6 0x461e0b083a8a30b1acc5545183897a13243805181880a100c7c44fef8b5216940d38feea2ff188c8bec7631039045e08b807ca2f7262c4818d28a2f306f406151778e1613e43d248438606210a8bac9970a010d161f782fb068945ce2878deaa2e3042403e516f8a1619426c9c7d31b2528fe3e98a3f132545b619f8aaaa2d70a6417540ab8156054a8b4c4431971459e24191659952242a8b1c23504c545862c6857ca2b7090c3535155813a20fa8a9c1e304dd4536307880f035215ba5bfc057095212840b0816900d22dfc03f5101921643fe6548e4e92ab30a448544dd97fe2344407880b0b4a0afc26e8954a1bf110c848c4670d6a37ca83cc50f19d5415e54e82fb1535412e82e87e4a08b0d641b68a82a08706f4203503f95aa1c34568503b817205aa81cc05710423a8c40e4ff195363fae1b18a669fb31ad43588ae69faf2aac5508aa919ea2a7a7cac057001e3d32429c65d10a52de628981f916f13e4611b834e9eab064c1ed4f458806415a795c63118813c5e02b80110026003c4b74f0b858a0992751c1bd17753a5e417881c9d170b446964e7b823615fa72dc36f14d138b61b78a709a5b015c6964e2b86da2a426f4c36f14ed346e35a8d1a90af148442b49ff862227fa6f0c057030e01a26ecc0d11fd5346e32e8d1a9baf00dc825426d863209b26e9c7d71f29374624b914c9b97274c78b4dc78e663f626e2c7d71fe136e62908f0a9b6713dc74b4a3b8fae28ea6d3c6b71f21368e049903e9b231f6481c4ba58fb62e926bec7db1c55236e18688da9aef0a347eb4d6185923d5203bc4ed00ed357e0f491009abb02e48214d5780ae0044007801312c135466f58ab49a8702e486f4d4180ae003c009801113d134de54a823b1649318602b8c609a5b00447514d2584321a12666c34f07ba2032640c0c506652fe683c856a97df00541078c5897a3213c8184ba986261f0259fc5210f812cde6028d2894c70c341fe834e94bf0c1452dc11306a5295e00a80ec94a70c1462c9009002a4512527c9a10e05291e430903e94871ba451b4a3f9ac2261251dc3b50fcd28de2cb87ce94670c543e04a2f8a4635ca515c7d716d927ce0f4821a93cf031419c49a581d2156a4abc2830e05247e1d69090920314a45fc48cd980a24cc46648f984660d3a466ce5b0a71228e33081d50ce120a64ab87528f43228c116477b8e9e3a3415d81228c6f35f43e245ff802e03b22b1cd95101904c62228ddc8247197434a40f7860a0d3a04bc1e7043502561868d4c80f71c4442f40799cf638b203bc42f08f9015e091807714c620bc52d80571486025c04a837d06e228ac51985951b3101de0918057148604c452f807900ee01ec07b8a5b0b2620e452b85ff145618dc7c487cf06b20db42b18a368bff43fc59f4563945e3a2c3748ba881ef015c5218dd100ae290c6e580f688c7145c3028cf086ff113c4f943438eea1c0a0cfc01502d5048e02b8a430246164c6e58a5a8137203c0d4856880b3143c6ee40578262297c02c8a630fa6158c04d858f148e28fc287819f12ea30a404c8c050342015a04cc3bf011717643f44057833e158c04d858f148e143c02c8a630262297c02b8a5b0fa625cc6268bff0132279c04589a506860dfc430886b1ba635447468a530e96295c1bd8365145e28dc3708d24833f28fc02b8a5b033e36e43e2437f877a1f4c4f3808b12ea25cc6148bff189a1f9c43587190e2a0fac5278a571d1a32043a78a528687158c04d8a3f0b1e291c02c8a6300ae296c04c813114be049c04589a510b223e442f83bd06e20dec1b28a33145e007c51b83050686294c0cf8e2f1a4a213c1ee86e114ae0b7c466877a86871f4c35f84670f8a25d44bd8973185223b45ff87e7091a1c544d641a18bae10fc29c409b80b2298c02b915314b5015e02c8a630ac614d404d8097012a01dc03d83430b32194c02b814501b60dfc1ee83e907ca28dc51d8d5d060a0d3c31a87c10b7614bc1d581ed123d026602c8a6307da04c452f87d30ac60dfc52d8099101e266464f884f03410dfe04b85630b3202540988a5f00b2298c1a1809b0ca618040a180f50fa6203c4cc8997193e3d1448a8c2906fd015e04b809500ae05140a180b101e10dfe04b83430136158c2cc86530c020164531813114be1f4c03c807700f6357430a840f1496173c8658ced187227341d68a331476051c62841a1833e294c6668a470b1e357a0cfc7c506ca0dec3578a371a4a28ba04cc05914c6158c03c807700f6183c3058a4717de292c2c7915480b3158c093813114be0264418882f14ae296c480850f06fe17642e785d71bd228fc36887c512e625fc64d885500b2294c0cf8f390ad6265422e8463035a06842ff82e1145e417c11d8d568bff1d9c20c88291049118e40085ff0c261d9c492882507ba1dea0cfc05914a602640988a5f0ac624044178a5b1062295c1bf8de9147e1b443e2897f10aa25cc64d8975185224cc2e785d70bb2143c40081270116269423187411e5620941ee819f0bfe1dec49286130ace117435287a1109622640e3841910530ec41b28a3b07fa28da3d0c3bd0e2a20a46ec8a4e8ef704c452f808b134a224c42f81c7077a10622ffc9e7011626942b2c2db17a1067e1ee8105033e28dc1fe8a3b0fae0ec43bd87e688c7016452980990262297c2b18901105e) (ReplayFast.packedGroup 6 0x3c009896aa4d313dc0e082d30021499e1a986ad24cb1dac3b48f949d53227c43146a38c66046c20280831b0a1a8c75485850a5a01f2931c4a9237549861828e2ea4bf0b84719525d88ee11e4007803ea4b7004c00780111301496620d8492a4af1b4c54850d78916435c247525584ca098c15082eca4a70c147c8525180d211442a9524f87b201940c781970a16194a926cc5901de492e031821a9c370bac70d52498b2a47142ab5247841e0cd2922c7710ee63e52754cea90a561612921c0490282193c09d524187fa20928d1c61b234548fe185830912d548f62878d549bcb42646f250ab8a1e42ac3e2523b81ca0cca91cc23b06a548de2e785a8a46b37e48968193099a01a2918d2310b8548ce2918ce9246317040b084a100d148be384829f1ac148b6297853112c148ae2c48cd69ccb0f2c7325229860a44e25e2c37d06ca29a239bd113046600f22fdcbc50e6e1fe43fb85fb1ee1489e0e68405021e070a5bbc38f07160c0418183b9076e2dda912c1511eb1488e0f68708a4430e1c1348706a43f12fc383521d840e0cc290dc7fb0fee1cde39b8f709dfb1a9c77e86aaa43309fc00852178be643ea90ac47b0d59483e12082330de9481690783cf07a24812907c7bf066e483c2a48c330ff9484e3d18654a4230ea40dc816ca41f1efc0758336a41b1a14228854724171ff4904c3cd240f0f2c034520580d23a866198ea0a4070fa455c5201977e1c0c49482ab09861cfa8ffc4370ab9449641b9124a3fb0a0c0f951e58a4247948fdc3651571479629091e523f30dc455151e58a42149c29289810f7e47e41a9911301d247948fb51f9846647de1bd8a8aa3eb18146b251f396e61ff2600cc01090547c63ac875b001d47be3808707059a1d647bd451f8a3e2a3c3608b188a3f1acc3668a9080af015c28f513980ae44e289fc057227d448e02b9122a24b015c892513b80ae44ea004c057001137c602b8df0a01f015c8074f7180ae3dc27aec0571eb93d3602b8f4c9867015c6194f3580ae3cd2733c0571ccd111e02b8446987f015c61f48e180ae23826fac0571be93c6e02b8f1a9d4f015c7534e9b80ae3a6a74cc0571d313a1e02b8e869cd3015c7344e1780ae385a008c0570021003e02b800e8027015c0094ea980ae3aa2707c0571c1d1cd602b87349c33015c70c4d2b80ae34aa641c0571905339e02b8ce6978b015c5e24bc180ae2f025c2c05717092dbe02b8b6e970f015c5c3404780ae011a5ddc057177501a602b80689703015c5c04b7380ae2dca494c057125147b658a8027166947ae02b8d2d001e004c008803f0d5147a632e86b30cdd179e02b85eb0bce01a28f3c58b0ab147963df85250a4e0cd4103803aa3c703a40c7819120a21efc2ab51d981d247628f0c18902d9477e15483369ef3015c0098f78a3bb015c10a8e770d06133489c51db87d22cba263c6550cb2131c285513d80ae44f28ecd051066a475e15391d5832e0f628e9c2ab05520ce28e8c05716e61c0a3c6c78b0f193dee02b80131ef53a8e02b83530d563a8c35351cf96921ddc3e1837b06e21f145488b43167244de10a91369c6338c43bf51cd8a52172448085c12397062c81d51c9a38e15fc290852d01dd471e058811c9cdb07047364fcb9f9615aa8e2c0570be217d403451c3902247066b58122a37f179c2e351bd87d220428dcd1b10a6214bc4b787d312d546c68d88b350faa2c5a8d8c7d30fb22c5274acb2d0fa62cba3fac7f519bf0c1c66f4e0986fa29d23fac0571c12469c8d48ead15b646c439091ab0e4e2b445b985fd032a1fd4267870b0f623a5400c8309142e0cdc29981f503d2081c7958a8509561b2438486710e821dbc3b38931236a2b4c5e991b9080a1a541138ab29d2b015c70491a723622dcc8d48ead15b63a543b7881f059e1cbc8d784cf0bfa2b2c3938ad10e16172c3d98709234a417c8de4e959c12469c8d48ead15b646fc40f881d03823a548da51bf80ae38248d391b116e617f456591a91d5a2b6c3938ad10e16172c3d98767237b2b4c6758ac8a363015c8d387f9079e3dc41e484c1236246ee3838701059a0a128d8c057236238243fc83c9234e46a47568adb1ee213041e78e0f0e0e1c04166876d236a46e64108a170c6614ca8d8c0571c121fe41e491a723523ab456d83cf1c1e2b2c7b884c1032e00242e5870123621d04169876d0ece206c8d58ad3236a06f48dc80150612285c38385331abe1a1456886b123761ecc682853aa3771ec447f8c0517a625d43498b4908ba2b5c2c1859118b146e68d78706a36f0d8c53551b580ae004400780131259382602b91a71c120f3c69551b386ca2aea8d8c0570eae385a8d7c2cb0509382602b87dd234e46a473385fd15e20e0c3fc8721235606545f48b0d0e16172c3d987b1235e2c4c19c87cb03ea1abc7048c06a35f1ec43628d1d235b07d419c51ab95aa1f7458851a980ae17b42f78f711ccd469e02b91230fed337e02b83c91cce337c3fd51a589da10bc25551a380ae128403485e502b6170a0a4c6e30d4d02be43088410196052405751a182320d5a8cfc3150626259a8cec083010e11ec8cdc017023d46663b98824a07706dc81d479f8caa1e7c3295197873e1c1a8cac65d19ed464e0c681d0a3230b4c1658702a31f1b64353518d8b9e264a8c5c6cb088612128c4c0c91eb1))) (q (q (ReplayFast.packedGroup 6 0xe7c2e481c126d94e7e55e835f154d4e7613d8706a7370df453f53998dce11529c0c7c1062a0c4c70a4b919722177c9c053978eae1c0a9cac6291ce54d76183935ca727464413d93918e061c1c2538774a71f0e7c2e4538d837a3e529b4cb8507963c6a6d9cb91232236cc9b4538b95662a741ae8a6a9b6700646b78db30382004a9b4cb9126d2148c66e5331a6622c2a9c4c5af0e0213dc3ba5369a7122e4466e8551081246449b4840ca7132e449c485af10361c029c4cb911ade4e1e2ef8cdca70b2b5c6d58aac985b30b43e2538386fa25926b7c52f1add4e0666e8b90a6ff1f0450b830b00f935be00b84a91add3c7e54c8f1f15614df62f28068a6f72bec2878b08a6f32b2c57e826d15414dde0ca8197066d4dd6169881ca6e72b2c96f8ddca6e307cc03f536f86fa29ba9b6c4f700254dae2658454a6d33eb49b3c1bd037201f418880c2a5d730e456852cb9ef20dec7bd526f85a649ba936c23b0d59487e5628361152d465e187831101013f961be8a7c9adf17240c581b902d52e461ee86af25963f948cb9191243e35bc227852325d64d649369343010225bc4b587d3268e1b9436d877517214d66291926d10362e465c88702a4db148c674839d0f81487e7cf83cb079a0e4490f80689adf4d640e0919723224d9c96583dd0d5e4cec38084f724da004c78b87d31ade4d1a9b3cfe526b2206c38087030b722e429accfe5232e19ec698935909423f529aed13d066d465e9ae8fe50a463f9c8cb85c6a6cb0d64553536395824d861ac8aaaa6bf2f14989d31315594d767f292cb07ae4bb46bc935926ba1c0427b801308ad4d761698b5d00fd4d668cb85c49fcb4d6497591911fca10329a3c00f268d3f969ac92eb1fca4b2c22886190a4646446748e7f02d6018c0c291af0e064d742064d6f8dca35ba9aec5c1094e205c3ab935b8a16195a9acd19125964d640e08db300264d2a9acd2cb1a624d2a9abcf711d6539fe2988e7f001d4d560dc807d0a62170a9a8c92f06f625b29a5d33b2696114a9a6d33b0b813f969a892cb269a4bac20692cb269a4d4c40d8fe50e014d4e2918fe70b814d461698fe526914d3e1a98408a6072c745998b3126062c929a6c3d725da4d249a6930f1b6617029a6c3d7002611649a5c06723754d261698700a68f25ac30092cd12d94d164b692cd12d54d0e00784ef1af314c46bc5341a64a2cca99fc5850afa16446ae533d9d5e3af299dc4bf0856114a99cc37714f94cde569874315a94cd61b68aaea6672b5c55682f507114cc6566826d15454cbe58292d10add4cb6182900906a53e7617a8f9ca657021c2035329860a0cd2993c587263d4c8e29193230b894c96563835f15614c8e9858556a643119c6f9531f8afe335c7ca811908e600fa98ec63d0c7e1eaa98dc42908f542be37190aea633003c00d53178076451298ac37126270d64561531186ca2ada987c52f0a620202986c18920754c2e05992e6a613263448553078a5e14c403f530596be242a981c33f16554c06262845aa5ff019403383d8a5fb0eec55352cf84160ab2965d2cf25964bac8c880108aeb15d423d52eb838206e467452cba59e006497592cb0cf64bec0088167038217142508452a5f70c4c16792f984fa07ca97bc3ff08020042965d2cb25d54bd68758a98a5d74b3c97552f3943e1f6c56c52f195ae4bbe1bb8a6aa5d7006422b84530cf6019425f92eb25db07040dc85c4a5d700540088c6102d60b2c2e387bf03e54ba6202840300214b3e9678523094e1c0493485c0a5cf061c0b550db89de436a689cb0b1652344c57652e585ea2faa967c4a7259d43e687c87c4a5c705040a1818d01e14b86555836f14f14b7657b850f16094b3e9678085010e4b7420652df959a143c56552dda59e021400c801525b24b6e0b5806508a54b6631685c4a5af1f1459252d5952e2b141ad8aaea5a72a64558835b158d4b46591846715cd4b3e2539140a59b32fc40752cb87ae4502964c4c508a54b1e1af8353223d4b1638587e493a327444a952c380d2128470b52c1860e1c0c3918ce7230f44f48c352bf837a06dc1d552bd859e103a95dcb270b9e2c3a95cc4670a1e121447788d6a56f05147448048a56b0c541d54d318a5e34c2935c01124d54ace3868d1c96f32f3c5c5854116f214e239cc3cf0e721fe2867c307219d4ac62f48f40a55f1eac3d282c105321b9c17552ad9a5214e42888afea2c7081c8b152ab8dce4772954c30311a54a9e3e08309061600fa952c23524e94a8e35286ad0dba0912950c20917854a7e185830924fd162e8f2858b18f14a7610883389a0730a448a8d02a53703a47c251e786e22f148f38a9aa5331b743534edf82963b7a8f3c43708862adc8f280e923cd4a5e188830f04c149ee20286251049468631986312342090c93d830f24fe1ab293dc24306ae49ec2bd8e9ca3430c44007824323414a561da8a3b252740841c45291861e01f2947c403080a004a076c559140e03b2946c23706a904d62ad81350aa54a2e31f863b0aa54a26311909aa50f101408a8356a50b1014941c10f06a94a062548700a4ff11dc01f527d8236491293dca2706ae468492292730075289e2028a26a4f311e470c83f907f63502936d26924d949de74586aaa4eb1b74355527388ee1ab2938c50b0cb549be16287aaa4db070427b82d324d7) (ReplayFast.packedGroup 6 0x4a5c3e0530d9e9e1f027edce7526764f14a0787010e0e186c3a082690b8a051c9e987c512e62ffc2418e9b86f62a12511ccd9214204cc3fb87fd075a1abc511824f0dce4ff4291845121ca3dc423e930d1d36287456b8ae9164a2ccc5958aad160e1f6c3a182f507ca119c2418999132e22d464f8d691186323c99983870f6e051c2e186010c7e15bc7ed80a7018a0ca4145883c9d371ff47b893ed286e148c3fe942d0a461f14872897317fe393c30085c303124e84034827523a21d042414a238fee1ff41d6867b0dea1e445118703097e4cec134829d1ee2148c74d81890b8618047598ad716662ab43ed83e505ea4f34727544986de29aaa23c3e5159151162ca8c78a88734b47ca8354a88313cc23e5417a8662cca9e0d1930ca94efe56a826d155502e605c803a92c723bc4b14edb9db62b6a7a8c3e515a50b8e0df81b70b890b067a88afc82674efc66c82e3214204cc373867b0d5e0b029dfccd905c61144a1381328583148c87293c10e064dac16092f3282e33a4a208557277e46d41f29346a88318fc31e9440a82f505c74d827527410b0629190e526d61c0c935896b277e0b0413a8557263a3a6c0af8ce8a8834abc381543f966650e61bd8a989f2f2ccc5948aed16161f142338f96a84f186c67493b7035e4d2e3c887930cad0b8e099933b08a64d2c3808707144613143ac9431243104ce66c867b284e04cc17186dd1cea50fc2919439267950fe99d934b0e0e07c459e9412a877120c9e8880ca863186c2e281af0cad0b8e8508133284e336433d86f527fa1144a1d82e2a7b3039c2ab42e38a4650a428593d90f8250c4a1f80b5001e155c32082e2a87f148c18b941f03e207bc9b582c7055a5084034943d81ce49229ecc83b27b21654328543b8a4650b2872c4a721c950e6a188330a78b39d499d934b281e1c1c1878d85278a06fc2e2543786e22a729f6c3711561420e9f6930a8267428441d8b910266420c2918d4f0f820c3c18889eea10739d4229934b281e13146c2861b0362195a099d0a11076509c66c867b17221bd49fe852308a250a4a16850b1a2e04cc2a7859527b219041718011001e420c7c442e3a7f616f40cc806904ea0b8c15653d9907633a432b818527b104ce2ab865b232603740998355241e00f2986c6150b0e4c329fed33b08a64d2c380870727f6019400a93fd010a1dd2a1ac1891b2d50c6184830b26fe50c2a13c3d525fe509c229852319220c24185937f010250c2a19c365158d50c603f941ea61b14a42e1930d0b0550be294808527da18ac2e1542ba8561f02a16d4290c364fb42e1542b9e9e0c3c188892d04da259aa14c4a70c2e1702a13d2ff07aa353c2918452a84b0e34a11c387034a0552a10c04704b950665818d3b14ed4f263df83571a5a506401e50a1a1f642829dcca7915824b445b353139ee6035296dca6f06f22a22850d2db0c5e42843df852326253df61c68f7d07114c4e66c867b1722114c99d92ff0e0e171419893c5167a4c4a9c1c7b1191d4d7e3eb93c8a1434b6c31785c3214212fc9c181af010a1f049bf92912676142c329859526bd4e0e31793b8a5b72e4496d861919d24c2c7a5859527054f9e007815f27ce01a29c1c52316e233a43e08825017e1dbc9c18f78a83f3de4a0ec365223d506e185933ca69b2ad46788abea5b718649a6853125b64cec2e2534d8c324d32a0cc7bf047a0d5aa0bc06302be01fc142541581a243e2a09ca9528230d84561540fa6764d2c9fd8010a5e34bc454e540d9d520802a05d0f903023772a04c2fb1585501e6a08e9d13d150167f38fb0a8073f9c9de5401816200ea9ffcbc515864f3e1b18a7a99b34f3c66c53fd82d6486427b85c4a77f4fec250936b0e0609d49df53fb8e020b3438353f986be0ddc5344e2995a2140455e4cd99c52336437653f795a62e9455f49d1801e3c5c6ab801113a249aa9f8cccb27e14fd63b78eaaa7e72b141af8aaea7e3003c9f853e9a7d2179a9f8cf171aae00444a9801b0e1a47a29f7c20503e54fb60418775276d4fae0418774a7d3084419a53e78ede4f9613a8702a7c7059403e529186224a429f0cbab2611336673a8cd91fce11549d38701237e01943b581bb27414f7e54283751539336673a8cd908b20f5c03387071f6248648dd4f4d9f223d329eec77304721ab29edc2110661335e30a8cd6a7b320ec32b81af03a14f5e55e833f15814f56287846ca7a72b6c5998ac70f8a0bec1ef8975070b230c1c253d187d22aca714ce29279f148c22b53cd9e460e1a9e5cadb166a2ac450f93c9876a0e329e3c581016238529b5d2190e0538a69b58e28a77709e43834e29a7764e640328067097e115c9d385c7277a3ec4714801523e21c14142855705ce4c729dbc15b02ca4edc03453c5836e05941ab81ed00f94f0e6b58482a7831d6c8f892caa77f01a414280e100fd4ef62e093b10b8d4eee7f386f30eaa1c029dccb9113c94ede79d807ca76b4c2c19b505796122c9c6788aea9bf737ec82b53b386a20d3c01d823d1f294ec60dd930a9e9b003c7a68d2d06ad4ebe1b29315153542e656c83ef158926a60a289a9217205029d6c5c50ca606bc99153ab8b0e316a9d4c3e515a14e9e7f38455099617029d2c3e515b14e8e0fe8aaea743003c0b5536d8bbe33626d9c6e508a92e466d98b91085614bc383919116ba)) (q (ReplayFast.packedGroup 6 0x52161cc81390dca132ca3ec5df08b54fc65438361156904e609c83990b5e4ed69fd8f569fb73f6c59845ad966209de1b88aae84c30c4c13b83aa82730e645c88261027251f42d68315292116b62d687c0948f291c55753998b26481a909c6270c56004a7abc6170c36004a523cf57152d05f60be8291148d441e88393b4a40f484c3294399873210ac4be51ef8ffa112c90351bf87d22b0a6d9cca31579365e11b82d4996f143c6784b9386ca2d024bec52f1f6243943ffd3fb00250e6665b82611726523c5c8826128fa0e645c987ff212a098465b8d971fce2e44130947d0ffe32dc36d90e529321f021cccb930ffe32dc13086e51fce115c2e383990e0a1e446f8897c97271ffc65b8261172239046d98b9317421704918807f010209ec38190951eff1dd436d8fe697272e443ff909504c232dc7bf8fe70b8e2e4c3834f7f9b662e441308e410ffe32dc09c86db21ca35cc6cd85bd074a0e9c18a828100fa522a6d9cb9104c239043fe897d8ffe1b941308fe71af2254c375892f0dbe258421b813912ce07f47bf893117fe25bc040807f196e4e9c3008fb11b66019c032897c8fff46fc65b826102722e44357949323de4e643ff84371b2e12fc904947d268652549f847ffa37e47bc9cc8b9104c2524ca3e8cb7086e1abc87294851af251dc38088150ffe4fc2a42d1bf23de4e645c88261292651f421b86af0b7a1ff41d2831527e14e665c88261292651f409c939923de46fc379547da28216f46db5399a73212fc6bc949a92fb51f4961926b0e8225f2720c3131c8147bea4991bf196e04e41308b910cf643948f786e7290a365c25f86192687365c2de8db721ca52641d5827b050201a40c9949b292e4d0aa4dc96d290f521c4b35499862a0e541a1c07f06855216a428619233f51dc2de83a5062a467a8f7c67b292632dc130813917225264a4d91ef290b0c4c1418e4d03e547be8f785bd290a0e928f7cd791f6247bc4b6837512cd526e8df86f4a933524c65b826102722e446cb85bd1b6e1f04a42c315061a52126cbcd970b8d36de1898db6a92f06fc06154958c5e0c540b490bd2685467e8cf948712d9524e09c8261196e48c413d8ba11722523c1d1831329230c349d7896ca91f2ecc3e0548d84620b52a43c03b007a0d7c1aa8970a37f09845c88e7521e246fc18982830022059c1d551bfa90e09848788e75196e04e422b8fe708aa46fc6bc8fb10e0e25b44b3803d00760e849635487996e09845d48cb704c235cc36e8139290d522e7c4948986b2447aa43c7c1062a5216757896ca90713cc27b86aca8eb09dc0f94cb78a46115c2918cb7290614c41308b910dca4ceca3a54838db6115a9d1d3a3152d4d461af912aa3b7476c56052cb87d22afa65bc5310a461efc09c8261267651fc65b896d12ce00f401d807f01024b1a797c7bf290932de1308b9122821efc2df8db68273098465b813887af07d419a413999ba2e4413083d708ae04e436d86dd28fe35e473a92ca82733cbc22b867b04c22e441eb8d79060e04e42cc8c5882732e4413083d71e5e115c229867b00ce4d44511859b1af20c1c37a83350272520aa42c01104624be2a41d14127f600f4176825c9e5f3cbc22b5481802208f497c53f192da01fc040807d27e151fe0b3861b0b893cbe1308b9107ae3cbc37286db1af251d684a947a9e5f09845c883d7190e51d422984c528fe19ec797883b0dba09846bc86512862185c96552f9a5f20042965d3fb259551fe30c8e46a8eb09845c883d728ea4d463738d7922824d42a3ec757258551d61308b9107ae35e4a3a947ba2820204a3b54798c2e51de38093fb0ee951d61308b9107ae19ec18383310c3217146cbc3990e0d0f5e18384bf07ae44f433d83a318a24d7413d8de084c304cc1308fe71b2e1152171c2e3023d51ce2919471a77a155aa37c07f010201f44e85451867e2b42a15c243069d4ff654c8a0b86da2ac2130c457026704cc3748a0b27fa148c2f492b10ffa11443e087c71ee2155c05a8261061e5152505d3fd0bbe282a841c26d1502299c1b38a9a99af2a0469a8a9a941751449fe845102661ba436d86e50cf6513429190e508fa282c2c48cd69417164c291942b21ca0f543578557210633a43008c91016a0c5c0f887030e821dd416382ad00d2039ca378a0b152d51be50f933128da38344cc946f15924044569546f84da4422991c50b010a13a49914d9ba7f643946cd545182664ff4a3486e928a151b654c946b86c22b1aa28c5231406285ca2854698a46353a9fec1330db61b94a268cdd27f9365e03284cb0a46365c3e0546796be19baa32c3611589518e548946186c22afaa2fca9328bb0d84560545b950a51661b68a9ca8af2a441b68aa8a8ab4114884545395160d8455c5451925e0d844b8544f85c23672a26cb91212a04ca6cbc7bf0b8e3ec46cb5095905e4252a25ca8906c22ada87fd0ff187150b650f87e8a81f0dec54b53d395ae4f3661c8ca909054f163a18482a6e7287c3f483b115b6422454e4f87a6e63e1c3e2538787620eec54e4133a70e04ca9abc5cb22f745ec61c50a1821e3e527edcafb00b22c2266cc07d283d247648e85dc944714a430a85c0826733640998b9114461b747ed8a952142148c94b9410a1434f14a084fdb9446336436e90a102662e4435787fd075a3f6c2289356a52f) (ReplayFast.packedGroup 6 0x4bcc38f86e70eee247c3578f8f1662094c57444b1909a23f42584253955a2b5c17a83b5152a2c9433483e5215a22d46b48f9b20562c1c23389d5155a2b5c17a83b514b2276c4068699132e094c61488c306524e146e98e5503024092815c9d920553e6e7cd8a94a15b23144cc8387101a09a46854f8f812a1c7c373891f0d5e3e3c85693dea7eb119c4bd8bab27ea323c34c83f107e619948a750ad8f8a2754856537781ea42aa9adc1ed18e9467e1da82f5070d42b61f293f49f1f3abc4ec8f8f15020ddc5324f8f86ea3e3a4eac74113a912c6245848d0962140a817c60f1025247e33b8132812b1abc1308679233e1ca479a872b26ee40bc04a830d26ee05cc385937d123e276c50e8a59164a2cac5998b3115d22ab458384590e861f4c7479071131a261416f82db12be2ffc3bf90fd13ba42b248fd37727da20ec13b81610e161f4c9ad8601123e4d161d486fd26894d6e0b085c526d2129c0c7935aa6ef0584183913d26ee0ea49b486fd0c024d12817c261233e1c2c9d78b2516562ccc5988aad0e862ccc3e990db205e3a3a9a2cd790b8e1efc29783a9074a0a0c1ee91b926894da691885c50f7e1bf41d45347a37e3a543e98b27158a1d0c8de51bf901e202c8ed87432595467e38f8260a1b746fc5994f878bce33a26d4caeb08ce2c22130c3991b521a147c390db149e4d441308b851f3e0f3403484a11af251ea130c2a7272609847cf4a4f8dce1e4452750dba6d21fda83ac3fb07f20042762c3151d893e1e6438217170936a61cc8f87268e467c6d4935112d60c5429881692936436ca3b84a120ea46440e0926aa6a314bca54519fa33e436ca3b84a10b7a12a44b6831526a241d683a913d07494d468c881c11ef14d1e18991410506529c25084a70e060834034877502c246446db519fa33e14bc9a1c53112d9467ea54949b12d936a67c383990d5e36a41838685041e1f042978531245a51ec00d87c5094216fc3a18973227a2ffc62883dd237220326d4cf870d5e36a486d9477095241d41ee91910382004478b87d3268d41d686d9477095216f42dc85af094236dc9a1919e9b533e1c1cc86af1b5225ec83a8bab0f623a543e98b270e861a5411093510a5e14c48dc947b0506129c2df94aca6a352a4a4d947b12de12842538313050652ac0f950759f0e0e644b98bff0d0a4d44a54949b20ea25bca3d8b27165a0a0c10684a10e8648c4034880d07ba0cb29a8c52f0a6251ec25385bf26a20a0ca56cdb70e0646443ba53518a5e14c43df89670076258400d8743101a0f741a89350a0eb0e647c3868512ea30a4a54949b28f641d425084a7050652ae1068703246201a43ba91910659526e18a816929462e842e493932322128425380692936003a83ac3992952259c040807f0eea1c0c13d9075246152a625484350e0213d4a3b54a7a2820a0c0f984a70e060b443ba4cab99562032a52c5e70ab5127629785c30b82058424e8068a94705a45d0947d9ff64df27c3c3990dce3e1ca47908f24d6528c75c4f87a11e523c37383991f0e3de4a3e94a3860e1a1410794a6a93706f4a51547da91e423c7bc868502ce26845bd949b043236dc1fd947ca9370a9c10683a9062a25b27bcc00f1ef13e1e37383990d5e3e1c3428217041e0c1ca52949b294f1f04297853100f9526e8478247060e523c3bb8d571e2e004c7ca800f24b61f4c464892f12d200bc23387c512ea25ec4b98c0511da2ffc64d89dd0f821434291914d293625e43a0874f1bca1c04961884d26fa16fc1e388fd135a12340218965039e03940cc54a58a52318aa51c1950185525e2878bd49f0f423ca4786e707321abca4b8f86a9430f743a093f49f0f1f147c38684a93f1d0479d549b92f62eac9fa869907ba089c1ab89709f0f25ec5d589a116f61c0c383874127ea0f74a4d8f8702ce52763df83aaa7eb25cc5ff897b1756203474687b127e93e1e4d08f87293726846ab8011001e496c10c892f12d2119c15386990746089c159c30d0565423e3ad908e9ca74644729537d8bc24df2a4cc35f157d525e37380951d5d525603b8584a19b004c7ca90cca91f129c3ac87009f0f059c7c391a2a90b085c9ae547d952a3e6c5564f87854e0e9a1ccc1331f0e0e6426585df0ffd51e6297801302ce17227c3c3990bc60e642658f8728f947365568b9186de29ea099c39909965214099845a88b30eec5564133a39a2e4484a8132827302140d884c682670e642658139290a523c099852f0856473422c80170b92062ca3c51cd8732178c7c3517b87ca3b6a7edc04902753e1ea478133085210aca4281390732172ca4a91cd086e1abc7ed8f8715f22b5c8bd8b06a92b523c099842b0a5e04e42e48399290a10a42e584370d5e2d743a094951fb63e1c9e9d3d3166552560c5903b0b09524e3df85b51ff552461838330a91f52141cc84cb267604e4229852f0b92062c9ce8068a9172a241138ab6a90b177c1cc547982d60214a3b544d8cba323a9facb0915d6323c5934261a73a09ec2db84a704c23feca4c83a68fff1b6c22d44598dca116a09cc1390c5e18b41cc85af09964fd4a2687ff08b151361cc84cb02724fd4317862d0b5e19ec3ff8fd4a7eb04e41cc85e70c5e18b42d7939d289a4fd400953b595324db61bc8a7e827304e41cc85af276a4db209cc1390db652141cc85af28f1))))) (q (q (q (ReplayFast.packedGroup 6 0x96489f54cd878a0ba4a665159860e52ec89e94cd00d24df40b08d3117420ea414182cb26aa00ec01e9158a99b09ec10882aca68b0c1c89e9344a71f0c34291938f29964a043ac875b1ef2059c7fd8f86a50339a4940896ca71f0fec1fc8f79094e1d649c78704986f05a418a94a3186e0eac3158281001d39a61898e68a9970c54a5154c987d600a2a63c74d08d61a4aa62c3fb07f23de26d3cda716be526aa61c9331186369c4338861115e2d8c0d3838b22a60e22919c5e7246553067cd8068a97f0df453554bd84f61c0aa5dc307227a52baa5cc3031bad4b9e6748d31149e429c9db92e6a96f44f418383dd295d3dee0078f7a89ab135434954b59ee21ff2a59cc7f1dda203aa58c0b3066d52be1d283a302c24f7aa56cc29276600a2a55c0950de552a61bd8a90a94b1c8c1cc93caa9371c641de8e54a90f08943a78122a85f44f41d18e41074a09ec10d8de1066d505e25d866ea7bf09ec03453cb8e4612842f084d0a76730a4499871723d212dc4c95391806e00d434b41ad8cba25d4499912b12e62ffc4bd8bab0ef62fd46148c05101206b40918693006a137c9bbc7d325e21842777c5e31ddd4d6e3a7930d87d620321e1c4a109a1022e1e1808a9adb1abc21b8d6d026527ce14d89f28053026401452f18c1e2d8c43092c58bb2060c3f4512b888a1c5c33750b9835e425e0c281d09f2f48a497f8d1685772cb48b38ad484c30dec1be8a64812b0aec5998095123e1c9c13086850e624fb2527c0e3214d1cc67cb90968577025448f82bb0e621c9c9a8868521722c945958ad70e86293c104821315d225b48dd8b850a6212847cf80690326062424190a70b86266457c86010c2a327c65b8b06949f2a543938a4f1f2e3aea85cc91f012a1c9c34282bb26a21cc435790b9042a0824109825b23762e142508f9f00d2064c0c78189275e32fc92f912b0fb624b4978810b0275497e1b88f5ea257202c406860107ba170c2989486a173247c04a87270d0a1cc48155097842e2e147cf502b8e4e293c7598f97854e1c9c1078f71094246ea7a7c483159534362418a9c949f178c3fe49ef9c4a0daa398c0950e4e098215dc095123e1cc413082bb0d0a085c1078b8523763e7c2508f708577025448f87310d0a293c3fb8f1b054e2e12129c7310bc6343204ac91f212e40ac4f782bb212e2cd404a8adb0fae094c5978b33165228944f18a61123e1abc55882f521722d244ba897b12e630a44618bab1b8a28ec6d5870b0e264d447a78f970e821d1c3a2870304d24f2c8cf81a502f621b27cbcc9b15da2ca45858f97136a398285cc09504a60aec5998ab1212e2cd43578d830a522b6c48f8a3b0e164d4498650978576505a437c5d90bae217a15dc91f10de44ac15d89ef860a0d7a15dc2bb15d221bc592825316561d0c04a92f30d5e27bc5838467217226644cb8c9f1ad230a44618c8f0d321994110909707ba0d5407a8e6093df21bc29482bb155a025456b8b3104a6247c85c8997185228ec9c2870b0b964d446cd90e5094250bc7bc91911f5227fc4f793b2a45b12a4a548d31229f17240c58f34a25721bc15d8253012a2b5c1368aad060a2a5448f8eb926a21a1410b820f237625b4250853100d2037c0af80c302160de453d50b98576094c04a8ad7164a4f1459550258762497a437c2bb164a094c5958743012a2b5c59892f3123e1abc56183ef0a0226644cb8d691852230c722886f212e08548128684a12f2b5c5988b2b14b2276c55693851b8a28ec972919f09761c2c0bd82690e061c1c43384a7115e1dd4157826e90df0aeca09435f842a111c34242bb85760d7c04a82530d5e21bc3e24c01821600ea437d2f312e62ffc4378b27165a1d0c9d2880c90df25cc5ff89751852247c60090251c9e1a1410b87410e021284034820f26a21804437874326fa48b47c78960a04b1c2c485486fa6a21a143818701042e083c6af84a126fa006c9839024857721bc04a8253057640ae12986f4a04b3e3c0344eb98cf21ca489c4e2581ca0ce2601c6630d252d362918b4c90df0d7c04a92f304a6247c357859d0dea0854342870b10de38945938aeb165a42e43a18c032061389610a86850f8a1c2c4aa897490df27f451c8ad915922b4c56a8ab30e8640c44bd897312be2eac5ff8c9b0efe2034405909709fa0fdc4378610847b31d49ad823d27210d7e35787c5012a094c37a835f05764bcc1f2897317fe203471282f51ebd0aee12792f3123e1abc56c8ac90f8a2b545698743147227f419d897512f625cc6148bab17fe203440581ad0c023ae45668467191e183434c86650576453a75cc5290f820c3c188892d1a6252a42e592c486bf094c04a86af06be37ec97987c507ca38964b98bff101a3d7c7128caf92ea30a442783b51476275638590ac86bf02541af8ab290df119c4378e6086bf02541af8a9c86d32ffc6574253812a247c38f825306d21a1410b820f237612a491f896b0a621f021b4c6e71d71094e38f8095123e094c3428217041e46ec254836913aa25b21b4c91f04a61c7c3428217012a083c8dd84a100d23e6c25486e70d5e0da41828d5b20560dec5438a8b125e2a24298815f01be119c9bb80c286d346ec254902506d22754497502ba45a373c4b04f9b8a463e6a812d12b1b9e25c27cdc0eb29493e3e0af85c293ab14c46e74253812a) (q (ReplayFast.packedGroup 6 0x23c446982f9107e118443484db092932be291855293030f141089490876f1c641db8e5490b7332c8ca463790b623ec00f90d6835b06b467387250f361e6430080950c6e148c2f38f870b82061c7f390a68c6f180413ad37d0ca2195c0e781851bfe166a0d6c6370c02025413a9263035a260429185e71ed63e1a4c0c637012a06b45688b1f29562b8c58c8a11149a09d41cc92f30c02093c35787c512ea30a44c08aa705ea36ac1bb85cb14ea456403481cf240e163c580860d195e20241f793f4930306b431b82750c0226027b5c5c1094201a40ad815f269e254a4c0d4ab012a498c1cc915926fa01a4496896112a524b61038309269e072c0ad92070b8614a44c041ad84ea0e6431b92f30c0252ac12787770d5e24b40d689df14422c9c5758afb15b219748a887c512ea25cc4999195052a3dac18c82f503f225244698f1d0976251c38e4f6b8f8a25d449993a1232905e63dd851520fa07540eb812310121d3c1c7838710ca05e47b553a195f62bac593865d22a20a5452e89df0eee16748ac94d900d212ec0b98f18925b148c0f1c5e71f0e17042508de1214d06b635787c50c6e09d497981e3035909be20e885e835b498c1cc860122b24df4034896102e625cc5ff897b175625d430086af035a421c9a7815b0b861434294826f05ea234c657865d1ea109be6148c0512662aa454f8aa1146226cc4fa826f154506b64b98bff12f62eac4ba8c290b3a2b2c54e89bb13fa28e4569892d083a4ecc3bd934f10be06b40cd8c5310d5078e13a863725e6078ca55534fa91e4bc69a78010a5d7502c43349e783ea279a931c01924c53e3e184921c83c70c641cc8601049e1abc8ac937d00d234c497581e312c314c47c741e38c024df4698839922b201a435781e312c24bc43c887930ca2195c0e7859aa5e3523c184820726d6072c90389818b36039419a496192e62ffc4bd8bab12ea30a4602893312f225840178969119200744c0826f888619749d9877b0c1a3c448f4829525e1078e0b9937d1a6225cc5ff8975118630a42948a232852170c8d1814707ca242c1d8949b09061c5c1c583890e820ae40f1826f26d622bc464801d10cd4d3e3ad936aa5d705cc4b98bff12f62eac4ba8c29180a24cc300859d15922b2c4dd89fd14722b4c221865d27661dec78891e9052a06b44338c5311424bc41008acd03a614a47c7892c84eb18dc300809504ea2c7c35787c512ea25cc6148bff15a24bac69893e50906527c4a952eb8b964baa13ac6370c0202541568274920f12a421a8d271c2d0ab629180670bbe305c69894272616445213ac6370c02241c13a86af0f8a25cc5ff82aca3e33c744a342ad95b234c49f28483293e25ba13ac9070c6e52aca6882e900c61804a6d85310b8650a481d8165017e4e848f8827507aa0ab412a934f05a9536e3008d3105d20f548438205840a09e415654d18d5e1f144b98bff12f62eac10886011a620ba435793e529a209e41848f3b27de1d041108e8d02463d429f2c5310b8650a40b2800f23e24f92a68c039007a0972483c2870c6e52ac12787770d5e172c48389491b06536a4a4c9df14422c9c5758afb155e197422191510f8a37740fc897512f6145428988451e3a301446688ed129221642a0871d01a25342a6dc5cb26e5241e3578d83120d52c6254829ea6ef036c19a49078b3a1abca55824f0c6e4bcc143831929b20844174890729620ab413a948f26ee004aa6cc9df144229745938aeb15f62b6432e844322a21f1402c8ddd12ea25ec3dd88c3175641f40ea81d702462024271874f071e069c30854b184220ba414392f30c02167448382ad04f209d4a6c853129621724253800f26ef066ca6d93770f89536e61c8ad2a6ef4ddc61c8acaa6ef536c4bd8bab0cba4e444b98bff0ef625d44998bf511da30144c9871708863e649bb81ad18a5536e61c8ac8a9630c2ca5854d9987224b231bc601012a1abc31b870b0e4a339c91981610f8a25d44998c2926d2465458f53698e16264c72a85cb075a4da28cacb2715d6465457d54d582c24df49b494a1831e195a31bc0950c6e52ac30083990d5e1f1412c94a1154d528e2509140a94325cc5ff897518522c7ca6b915929464df40348ba124620584a508952a9471f4ca6b827b294633b42e58ba10b8650a44a9816729a9096630082588c6f52ac31b85230c02535c2ef8c1728522e849188167299a535484354a38f7e1c0c38387410b7e3a341ee83aaa2f30c54a519179001d535e254948f211e51e2961c0652585533e8c384a10e0d461e183918700d118de1cc860129561abc8ac94cf0f8a18dc9be80691a622e84918816112c2528629494a08c6f2bd457287c512e62ffc59387d3088609ec1748b7b0c6e2e844b083131e764fbc3a0823325963a3231bc27b16f61f144ba8c050b9614e43db8636a99f0e648ac860129561abc32e8259299e4df40348d31174248c40b0850d0a521f144ba897b12e624cc6028c2917562ffc5fa93912942259c464896f12f246e44c0841d27661dec62692f0a9430a0c6db94a10e05533e32e860104f60ba45bd94cf1742421c102831303e608cc9d754d5a11e0042a67c27b16f6172ca678276a9a716cc9ce54d1803e12d424754cf8fa618dc9e5c371154118de31b82ad1d8a07d4102915112d109661cc825922b314249e54259a2b2) (ReplayFast.packedGroup 6 0x148c2ef813309c21c723a8c5df0a46411a38ecaaf0bbe32bc2ca933889c3148c2ef81330d5e32bc2c385950f8a25d44bd88ed17561384554837714ed138661489330fa6202c40782bf0eee1abc32e8c7f27662fd424684e1083a1c72246c093011a2914233848c8e3b1abc1ee87d30bbe148ca1482050a6a16749fc830d295e0eb472a87e90e16176c0b98907284e3d32270c65d272228c45518a6708ce388c0d4812f096104ce0998fe72082339a0d6c961035907e60bc8aeb03f21f4c1568999288e203a156c6af197907e6a55802902f207e412cc371153d07e64b08205035b179c35794bb230e01a41cf8f9b268a04ca014c179012a52ac357859d035a276c50e8a59164a2c745748b3115f219743e98d8d00522ab40fc890d132e202c407874104b2393c56b425987ba2be45748cb7160e30dc30a8b79250107e6221865d126630a45e7912b083a022c0fc885f10c623c478e8495122e0be4422846110e500a65988af900522b5c12c89971c9d096657c865d15ae1abc5748443126630a4337870b1c9e266464f8cb7160e185412c892c80532cc43e98ae9005224344cb880b101e1d041ee94bb0e464a0465b8c37160d00a64b086af15d21f4c32e8d8d088624cc6148bcf225619bc14a870b0052266464f8cb7160e18543c840298fa6296450e89db1016203c3a78028835b05e404a94ab049e1ddc35781ad09c20ab438e8ae315e62b4455387c506ee25cc53a8bff19362e9465b8abd13b22c0238ed2f309c219743a889df14422bac57d885b15b22abc8a8829505ea1f140fc894912ea12ec48b91f10e391d4632e92f30ea2363449b8a051482270c5658aa10f8a0bd41da897512e630a445988c327662ffc6d583b7101e3e4c77688ab030205ec19481f91ef924de32e92f31b1a110c8a887c5004625d44bd89731266301461493b311da2eac5ff8cf71f324e444078719116e24dc54e4751937e280451e8ac915ba2a7c3e2897512e630a49d98bff076e022ca5944e194a2274c5728b1915ea2c9c55487d30f8a25d44bd89731266301461488ed17fe1074045880b101e0afc49d885f129e1d4426cc4e109b2462a49dcd0f0f6e0682156c6af055a2b8c58f8af30fa61f144ba897318522ffc64d880b101e1d041ee8e69196e2c0461b895309520a7c70b87010e120584140921326d10ab612787770d5e197415689df144229745758afb10b62abc221915103fe07e44a484bb0e3a251c4a58f1d25d50ab63e9865d0d5e1f144ba897b12e623b45d58bff0ef631fc40782ad27224f2c4998bf50fa61974221915119ee3e6414a94ac916f022c0fc885f1e3a234c434c3230a790ab656e8a9f147a28044df87d318521074a5641ad82f21abc0d692f3055a1f144b98bff274a203a156c1ad25e605e404a86af055a21a43e2897317fe3d4440742ad8d5e0ab4568486990d206b497981790d5e081449d806902e632fc32e8d8d1016203c3a788b71c9e2b2a45bc65d088645443e2802312ea25ec49993b311da2eac67b8f9927221c6477688b6927732fc14392f30cba3634405880f0e9e393c45b49379dda17641dc942c916f2b2c4dd89fd14721f14a56897490d306b40bc86af15920ab665f8e4e840b1424a5241ad812a1ddc357820513be29745938b1f15d62bec42d865d088645443e2829512ea30140d687b3173e502c25d8f18835b02541028b1f164e19740bc81ac840b52ac4b081790fa61abc3e2897317fe202c407874107ba4b0ca5d41ad8d5e1f144ba897312662ffc6b6880f22b252da0bcc1ad16621f4c30094ab02f2148c1028aad10d22b5c17a82ad0bce3e1c69885c1028e1284253806902b6057c7bc896d0eb60b9c13f948d269e0f743859294855b025430082ac90d32ab430092330e4a4e3c98a420582f2148c3008095040a179c69885c1274e1284a604205a95618040bc8205012a0ab639282ac840b25849194179835a2cc43e98095163a2c9432e8ae90d5e2be4221820502f22ab4434841d0e32519a434c9db143a296456b82f50fa61974434898b126a240c46a8d0f179e145428981f9108a218c2ec80d319fd21a656b82f5076a110c32e942d0bae21a433989311276234c45b8537065121a652c808b13b6217c454888905ea0ed4221865d143a167443481f911fe3c7446a88c51efa069c7a3815482f318045bc81ad295608143008179125b498c1cc937d125905e60d6820516620a1c18c8ad729562ba404a8b1d15f2110c3e98b250cba296450e89db0c02093c357859d04b2262c4c28935120635a44608d0f179e05e429c88d50bb20c04a0641798fa641f428981d503ae048c40484e316ee069c0bc4259850e0c6456b8ae915f2110c3e98a5913b6093c35789371a624f94485809912da1c5c43381d31e7622843a0820118da120a102c1ad15f22cc43008259040a2de63cc879b0e4a09d46734205840a1e46a6b839922b24df40348ba102c225b46db8283269e06cc9a58702840b535c55694ab15d2025458e84430fa62c9432e8a59143a276c357828705d208143c88ced131624d44818d0f16f11e46a6b85cb17422ecc4b68f3b269e1e443c981670cae06cc7fd4259a95618044b082590f321e6c6ffd4d519cd096612c94aa92c31c94a66420584f63b14102896c925b4564034892d12c225b2434c4430cba022c0fc885f1e3a))) (q (q (ReplayFast.packedGroup 6 0xe163b68e7883c74fd448f80290d5e4fe49be8d31070a11f473f81e3164e2bac58487c508ce25ec5d593a10e821dbc34c8f17044248a43df853112de08240f986fb0d0948a69be91a30b81078e01493f5123e4fe49be8d31070a078c3df853124521dbc963807d04121a1479a86f926e3056c2e252c79d163e549638f8917b6507a963cf95258d48a60f185310f7e00a49fa891f27f24df469883850d5e20949098679245249ec75c93aea453484c3948c61272a48a420382cb26e109d60e7865283c700a49fa891f27f24df469181e3070a17042e184a123464c2c285806904ea057c0c4943f0ede3a2c40b8f9506aa507aa1fc6af104a484c9ca867906714e563e289751852484c385943e9cff4df46988529144616149ca91a30f8202ec01d858f061e04721c2c91f0d5e0214043876d2852129c8f88e7f0f7e1c242e288250e1619e4134814707ba441ca3a8ad90f8a2abc17a8975075e0e12a3ac7c512ea30a4a1fc90b286d078e48f81e30de950b614d8b7aa29f12a4698914f24c5078e29193f903c54f9e9b593e700fd509e107807ca84b129c14f53f984263cca9facd230dd93d1e41082d31e8d4f9625389e0a74320949c7927b08063c5a9c7c36515894e166c1890aa6d3043c61d5353932a184a9a5cb81053a0f629a2c36515794bbe0d981bd02854bae386890aa5cf1f943f483b1207d418e007801120c6254a967d2dd22b22b025cac4a1172915569858554a587019426787a2a5531004a65807ca52b06bc98552818eae1c7c909519f8fae467a8ecc30523b133a667490a703724c2a909d19123e31c0c6af86849293129c4a451a987621f5c61488c312160e1c3858c70a32b100c7bc515985f6245a83eca51091a28f2823c0110026254a443cadd15be2a7c2878886a0832b4c5668ac925be33c27cdcaf515de513456e4f6b9e7643327a6c403103d3d1e2028f169e7718a40de81b9292a172278cc3ff1cd201fa77fd3531ddf148c2e1930b0ab525f6254897c9daf018c7cd49a38a5e268a755c309169d38f631793549c77100497b8013001e25e26ffc10d0075348e0148cff90621d5c30c881c85632eac4af874702460ac43c04cbfa77a429a2f7cb730bde24a43fd4cbda5de2a72646c27b1d8917b62f692090ff131b63ed88a71dfd30de0b48080914f1f6c76b44238e8619745568a1d13b62b5c3ed83e505ea120c4cc89971ad223544618c6b1306108c9998387015a077415a8849114e0d641164beb8bda1fda5e0c2a7054609725d9c65d1a392e460738f4a96f338ec6354b778fb60f941d782f5215927663fe833301ca2dca4c3d1a9234d252614f92329247474c2f3473780aa248c2ee40958a5e14c439b402980520254376492d86e22aaa45bcb2d278a2b6238ecaf7067e2bea0d6cb05067e2c22014c92d005206b430b861b24d60b9c5768b290c2a2c2c2338b330c020254590865d0d5e1c743e2897512e624cc64d8ff31ada33c43a0850d05824fb4a228553008e4c7438588b6925b00a4a1f471d8c2e186c93585af0bca1c749be48b7965219744ba897b12662eac3388e3d1a251e5678e92a9107d1bce39194a2855b086c0f494ce835b00a459993ed0de60ab401481ad166617b47b893ec8de70ab437987fb0f321ff2379c029012a2ccc5c293ed16661bcc1088d1728650ab60148b33166a0ab44c58795075a24b450f88b707aa50b43f385cb0e160e6485380e92735251e1899474925b2ccc49689470f321e6c1558dfe928f34c45d0896b05062ecc599934f2282059c25083ab227a0fec992492d966a0eb42e581970fd2339ca6b93ed227a13048a091b9191a25aa3cac2ad131600a459a8b33125a251c56d890b0e1622dc9f685230b8212846748d3107324b9c3ca86ff214e293c6f092cf12d522de04a802916422cd4156898b15b6242c38c87170762287c4628b290cba2ccc51289e314c21abc2ce8afd0132217c4318889113e1bcc576824f088645443e2897512e630144a488b704012526000830103ae50924a3c029055a262c4968ba11a6225ac14183131c820ea40dc816119ce4d3a496cb350b9630e44968ada855b00a41568b32925b17949be8ce7125a09eca6b87590eb63b14935896b02ce24de18983a8925b09eca6b8f3b1d8a25aa483c79b29422f0247cc2cb0749221e17a88d28f47170469185c48ea3143c55b471d99ce1d6c755456d802a03ba0fcca4108863e620d6c721073252d48d387a3078505e6643825880533bbc014413386ca2ad2097c30f11f100a635794ab025e2ba40bc8b310fa62c9404a8b1d0cba363452c89db005214d42ce82050e3a2c1c233813315ae393c4cc8997126a327c6b48c29118635b46878c6f191e08843a083b70ea233c47e9856d155a4e143dd80f5175a176c561817b130e2faa099d4ab025e025401485df0a4608140bc8133035a2ab42ef8caf0b2a2e42097c09503f205e43578777025e00a242dc371154d04be58f87d315c62c645088a4d139e1c7458084671c461f144bd897311da2eac5ff8c9b1fe6203c63f8cf11fa61d3c0d484b10f6e219434b8887175a04bc05441f98d5e32fc0fc92f302f200a4706946906e21e467278a9c8ea3177c2918553214e03ac673806925ce0ba498e471d8bbe288c7f3875089c30dc455441f983f200a40bc809529561abc10281ad197e) (ReplayFast.packedGroup 6 0x154a113cd59044e078c15d891f27ea4254417881d0ede1db423f89a3080e4b1c9bf86850a62509a98bc361151548b600893189ab3078c15d86e9060a247c75c8d4f0d0a14c4297820f262d339627284bd0a15089e0f182bb0dd2247c687823d19ca089c6e78a97158a3cd41b3935114f9339629491cb245a4dfc3e08591254e33942c2422783c6343c15d823d0dd251b40f186e9047a247c6e78f3526a252b43a1870b044e459c56442278e864d4437486af23e22b3496f8a85156629ac233822716ce356434c4bef86122fbaa56ca9315820d9c53c53518b3203940e792b6a3e31d0c8b34dcf8d0a4d4410b820f2376129c8f893071b9e01fa8f8c77523e108f6374891f060a353c75c85310a5e1a1411e820f27c300ec5ed53a1a7ea078a79dc52903c6472c3e38821103a3cec79582d321990aee0f193f505754a562218aec8577343c0f186af0b3a0aec4ef8a5d165a2c7c57d8b09274220bc40e874125294e8658f8d0f165a29744ef86af0b3a2cd43a1929595d6348e2878443289a4c8449f87110e1e348a15dc1e305762bcc94a9095105e20743b7876d0a062af45e5930586c629d294acb010a1e2b443eb8d0f16361abc5908ae32147119c75dcdb51aa6183c3a18ad10fae293450889cf27520ec48b38483279a387438a87131332265c2ec8d691186217c34c90a3070d0aee0f18d0f0d5e197415d9095105e2f2c40e87410ede1db4281840703362dd43868f9b229a2b3475d8ac8a29b1c343eb914d137e280451e8adf156a02bc1d8924f85be36728a6c70d26093e6e3868acb27c23e6a5bacad5160a4b749688a7915821f5c5b392cf1219140e2028e8b27410aee32e8d0f0d5e287c42189d5160a2cbc50c8a5515ee4b7457392d10576110c7b08ac1259e0bec486893f132e11b495c944d229a1c5c281874f16e92756386833f15fa4c1457642bb9a1e210c50f81e328d619743578b05165e2bdc96e8ae725a2110ca5283b107ca4a542cc89d5060238743a082bb0e164bfc38193e5053a493a94ac305012a1f023d1c06500ce12842f092290f4538c671887e490874a5456d42bb943e19745828b2f13ae286452a8af705764404485874f0e9a183c4c58b63126a2354421866ea9570c1411e8bdb069e06f48c8840ca08f003c8235305a60a33d2a35cd0f0de151460fa80c526514a56a288ad49a1f078c94a8d0f28d6078c3759456a8d7078c68786eb152220e49fa9037157e2f249d149d58fb611b446a89d4a7470d9c53b4d0f83c64a540f186e51772343c590865d166a287c56d8aed0dd62a643578afd10724fd416093a3295a2ac29d1ca99206e51aa687c1e3252a343c57d81e30dca2c7c32e8aeb15b22ee497986eb0d5e20e49fa8b090a1e4e8c81b921ea7472abc9d182f52955343e0f192951a1d5346543837914d95336545837914e126a60748597135152de2c491ca9a1f078c9fa86e50dd6343c5478ef10dca1bac5478839206e2af41b38bc914e9343e0f193f517724bcc37594b728b61bac68794b3950e0db454f4d0f8dd63b54774865d10721bac35784670a1e3d845e494b31a1e0dbc54054c3956653061b08a84a96f078c375883927ea40dc41c8bc9141d27ae17d89eaa943236446b50378f9a353c2cc85310a5e52845294d0f8a1e110c32e86af206e23a44738933180a229c5e98c9b192e343c3378d2913ea28c4a26948719e217643f18809298552ce5338a65295b0bd40fe94ab91a624c45e740f18bca03c2a52c44318fa0bc4469893111fe2f3c4f3853c98fb110c1998331018a07d463e54a1a22652560f3803c9a4730146918d28a733005c08e52958a46177c60b859327324a542ab4d239a4614f29fac58d239714a462d857d00ee1df224cc08500ca178424c87a29d77110c9904e7986c22a22057c2fb0cba143c43b87bd08da2eac222843d0d261a54722846b04562eb40578b629beb148c2f48df497d71cec5f54d2383021cda5c2ca231cf21df62e091cb0b91078e9fa891f03c6348c3be86f50e4e1a149fc8209170a498c4b691bb0a621284a1f477da94a4fd448f8ebb03c614bc298896d04121a1479a81730e162ba42948b070a462be42868ad7164a348c01488010d5e16742338b311656296450e89db2612242c4af898b1206327c0d08cf10ad606ac3be8613124e24ac430884d0e8e016a75dd3f5123e078c01494950eda1dbc7bc8ebb1a62170c2e0816502b612844b68069041a3cca75dc1e327ea247ca509413152a353c75d549583c62cc456b8029295634c45b885c30b8246540a384a115864a4c3859494a9574fd448f94a1294b348c37a54a1a7f24df2a4fc08904b952569db93e71ef116ce2d98b9513c14a4e17d87d70762242c1ef9292a32b49ec8ca88249e6f3cdc583549185b61d1c6ce548f8e7a0834342548d842e1a12a3acad51a5e2a12995d4491539421e61987fd0d0a0a9c1e9502b842a4ca2377c0852655128e201882482d7021400b84a302d617220f1c1e31a46421c3778727123e40ac342543f9f3e170ca0fc2a7031201a2843c1e327ea247c39393f90d0a2e14931821504123e7c1e981890b8614c484354178df243ea25bc4b7282d4ebe553865d15514e867ca8bdaa72b084468b537189ea13c421a808083c7348c0f186f4a58f3cd437c85e526e139fe4ba8c2912163a6a73cc64918b5)) (q (ReplayFast.packedGroup 6 0x401c88083870c1e0a2c6e549ada9d205ac4f58fd927de20bc4d687cf0b32444a4f5d4e902d627ac41794d9229b16643e749eb8e3a53a40b589eb16eb16643e849eb8cba1f5c5ba833f0d6227ac84a881d0e820b4c8a6819b080d53b641787c89f3729e41b18ac08e3b53a457a8af315ee1c743588afd105e20743a08f9aa9d72aa4548837314ed45de0d881d093d70b045768b0b14fe2b1c23389ea9ecb3d948bb54e982d62702333cdd30cce0e22a73c36f14dd539638e8af2a9c74d2c0c98334a9c3143ca6ece4f114e265aa0fc0ef06660cd497f941ea8d70a9c03451139a9e316618285310a5e444ca4a8c58a2ef143c32e887710a2110c35a944d257219bc3a0917681df02cc0c380eea8634c1455e54059abe1c1a9f7c16b0f954f16537836f15414606562836314f941ae32e844320393d061bc8a6e9e371b0c5474beb85a61db49b29180920f20d42f18f4083c73c6c5f58f7082d7078c0b5906b106a178c46787f7120e0aac70983d3275b06240c79018a7472afc1ac8aa8a6ff2a9c991c36f14e946261b78a6ca03b407429c50cd8886301a835c16b03c6343e41a85e3119e1fdc7b884c3099250c49614503906a261a0e2c3c3296905ae0f1816b038a247c6ac41c59a1e05ac0f185df0b2635647f38399099a4c8c9d6416b82d6140c55481c503c64254417881d0eda20bc40e82d31aae10146adc359157d140e0f181c502d620bc5e58a770a060d6e1b18abe838b05ac57a81c51552343c0b58b2915a6078c1ad8b19117f1ba4136435b82d62c9c56987d71a1e2c8c5288a1513a6078c357870d1476262c49a890315ca4fd42218f43160619bc0ff850f22e6068429e85d9019a41aa0e2cd0f02d6078c0e28abf06b61ba4548937f26a24e8a1adc16b03c60d6c9fa8b0286b705ac57a8b191a1e2b4c59381c5157e2b942218b230e1a0bec59487d714a228544e986af0a1e11b46a9865f0cc2459c949910112161d2c0d3898b0a86240c42280a10a79089e1b08a90838b0c64687816b164e2ca457a8ad30fae2c8c5288a1513a6078c3e186af067608f458c870d1ab62c0c28781c5049e2b9422191672202242c6a9874b0c1e262c2a18b63126a240c45f866f0a7a46241c041c582d62c9c6878b2303c608f458c870d16522b4c3578a911a9e3d441d8916705c2242c3a0898d132216cc4af88551286106427c81c482d7343c0f1816b219a089c48f86e9278a078c3749095105e20743b6910905a6101c0d984c70b320d6c541835d14c90d6e1ad837314d14f164178bc9105e207484a840517760b4c3b689a323024ba4007896506e624ba9d0c37914f93d1e7a3881ca6cb0dbc4b2533f86da2a4a866d3a103c605ac48f8d5903c605ac37482271dc6343c11381e302d61ba4357937929c24cc486691d326431ba41368ecca3a70db454250cd8a1e287c54e8ab11ebe2a0454f89b313ea28c41d893c507ca459c9e684671332265c70e87150e26176464f8d6911aa230c431856b0446198c1c480a71089428e7b28c8e9e772acc74bc3591539315e49f8933110f35b46ac416b82d6221c0f149d586de29fa443c5230bbe3564a028efe82d705ac79d816b03c6343c357859d110e277c52e8b2d163e2bec5758b09105e3484691488793aa089c44393651579221e4ea816b03c6089c68786af1d2e1c344438acd15962b242218c572641221e4438fd795423cae1ac8ab69d2f3cac62bc7411d2d27560b581e3044e343c357859d13aa42544178c5710393d1e3b68f4698af1d04a3584050806315c3b6928f25d2003c4a94c578e82315c795870d110e2b347b3d0df15913cae32e8ad5160a4b745738aab0fae513417a8f6498af3e6c57b49d58a52078c8e587c710423d1479584052199221e386865d12161f5c4c58985126a33d4443416b93aa315c2f0816a93ab537468789d51ece3f5c9be4f6793aa1e8c0b5c45b02d5315e1138d0f03c61abc2ce8c5727de1abc4d64c578a52170c2e08077267d275669882271a1e1abc2ce91d31a9a4fbc4d6ca1f108626b44ea8af315c62c84580850f214526b64218a1f160a2cbc4eb8a5515ee4b7458d8ae71556197422183e505ea229c2368c572572265c38c84b50bb23d9c4d654dd844e343ca708ee3108653749fe54e1a77e2cbaa6fc9df14ba2cb458f8aeb1612536c69154dd867e38a61368aa682d7172c1138d0f03c61abc2ce816b27ea38a4a5b865d29b6210c4ea91db18ad536e59687431669536632e884313aa2dd2a5bcb1b0e862c82714d46b10864dcc4c28bff1c52120ca56c9d5165d4fae04293eaa8d7277c52e8b2d163e2bec5758d23161105ae0f1946b1a1e4df49fa85e51fae05ac8e987c0a7df277c52e8b2d163e2bec5758b3516121d0c6914c57943e210c9b9898b130a24d45ff8ed705ea235496e8c570581474e187831128dd3f5e3df85310a5e51bc119827927dd3b5e7eb8aa6949f133c39f422783c6089c2918a4f123e3b5c8e98a4f123e089c2f393e9842e3cca76bc227149e247c76b8d0f26ff247c79a8dcea3a7154c67487c71041293e1138a4f005a078a527d46b044e148c6878a4f1fce4e9c1cc85c108961cfc2a891d2949f078ca5b85231a1e3b5c0b5937f149e0c2c07193e882d7268c0b5847e9c5338a4590537f942e51ba281c821103a3d143b685029ab3148c2ef82bb8b26) (ReplayFast.packedGroup 6 0x276c0b5859d08d62cac2118b3321361d046918ae888472cac56b83af06320db4211446b85ea20dc6df8f6515d1077604a81dd16620254592865d15ae1f5c5838af90a1e287452c89db0b3a11ac59583e101a61764677809887c31994331865d0fae143c34d871505be37144c5898d130a327c4af88c10d1215ac2b384d723e20f8226bc4e309ae1e0a1f0c1ab0c26249c495888b109a068c1f08f9c8d131a24346805a8d371f5c1d782f50f7a175c224869b11620f9465247bd8fae0ebc17a850f19da262c4c28903193e23045c58845111a22b47be81a302aa069c2b4469b8fae0ebc17a850f0892212c42f88b1116a223c454883f1182326c4c58f7d03463dbc4ca94f288d7025458e816b06321c72224c85f10c620fc44f80cd06520db410141dd812a2be456b8b310fae0bd4583850f122e243443b8bab0f7a231c469898511aa0ebc5928a1d14b2276c2ce87e71872026438584bb215a2db41e088611096217c4318883111e22a446e8b77089253cc23584e3132a1a6c0d1935f03ba3df2224c2f50a1e245c4868cf1089153ce1d787d70fce30e425d82f529ee069c6ecc3e31f39112617a850f122e24343de88c711a623fc6aa8f3908d2068c2248f9d0a7a0f8c1ef8dd8a15b025456b83af0fae2be4583850f05ea234c4c287e7187212ec385809911aa26645928b2b29e653e459983e5215953e61d787d70a1e0bd446989850fce30e425d8099122e243443b8bab0f7a231c50e8a5913b616744008ae908ce32dc2b581ab01ea53dc271869b04423f346e9835907ba0d5456154f78c26249c4958861109a0f846e954f38fae287452c89db0e3221846e68b330906393c3a7860f1ec22d8a636c74318d953be38881ff179953a65e7944d864e14f2958d41f163927ae1f789eaa24f144489341f78d6e07da899cdc522650d363ec834c91c320d44704c598a5231628d0c40323414a1e35a944ca46f144491b523586224a1a90dc05724693a669588e988e7320dc39c8d2b243553563b3882f103a1864311881f038231843568d4105961c248c884c32349449e010912689bb1f6426e4d238d8e348aa64c7d3299107de88d81f6a15b1f6c856493d812624f2899c7d7226545e60b49178a04b1f5c812549180c653528f3d1e71571146e306851a91c3164c4704f6188d63d82791c7db1e45521e358949085631ac41584f7f89e23dfa98fc521263d4c9e290932693a3004c4e851a18ee64682900c28324012dfe37e8b7e8ef71acc3bd50638026418a963c61b258d520635b948693df27bc757535583824d52a1ac30f29014be618992f8a5671b1495952378faa48da5c8c59517213c663b78f18a6bf0bd49af4d6f9ade34c2972c7d725c9489e3129226a46b0aac91a458b8abe162a753c2431d4d45ee1c1917a935b18544d6509b8c32426a657c5e9195d15d62798574a48f0c2492352f3872e50d2894c80125e5286e0d791288af315e450d51118856444202bc2ab00ad36fe3ed8dbf166553663a28b62a75b0fac3a78810a29f02847be4d0f86e2299a04ac095229e20d42f18d0f119e1fdc70993ad16e5507e393867f2227444c3404f2387ca120c7918f9ca833506455f53f594fe4e8e1b18ac6a2ab29e41b98a92a29f02540b58d069c9339245774095a7ea025289dc58d0f9d41be83786c30d762a4a837cae70d7a2a1a7ebca6f156e0d9c5444f05842a345a5f5c20f227502560b580951e0a3cec5f58ac49e770d8c8a68a7c9e0b02540b58aaf229a3c1238ed4ef29e502560b580950e3a2fae18287cb229a31643e7941f19591c760b5871d012a453c8a68a0e812b05ac8a68095265521c61b78a9c812b2fac0b5871d1e764534a7a94e91f6a02545548aab154226cc4fa8a311562299c3a1850f0906459c9e689990e161c4c38a85cb0bb2240c33f868110be34c421b89670a7a074c0f480c9107e1c1c2348663092221c204acfb5229a275413680950f9e1f2c3e08649061e34c48374f3ba9d22fac38e8f3b274653646fd8a1f02d63f5c28794f7155626cc4fa8a3115622a6c3a183610906459c9e68a8113321c2c38987150b96176446a86811a62217c3318665041245544b354f782d60dbc8a6835914d150168a68a7e97d720bc38e816b280a1f2484a8599080a2fac40e50978cae425c2e2540582d620bc84a881d05a6101c963867f0d024ceca0254f59c5a2a8aa79c71f0cfe1a0499d8fbaa9e31c7c33f86812676085c10791baa9df1c7c33f86812676084c10491baa9b32ae41ac8aa2a7df083c5e1514f842a477473b8bc30f7e1cac8a753c38cfe444e99d9039a7f650127b3d1b715653aee377882497af2adc1b18a6e8e3b1c7475d89ad0a52458422e858d163e2c9c56c816b17ae2cd459694db2786260a75dc71d15f62c245938b1f02d6167475d89c1165a1ac4a6f4f658a1e19747b24ebb8e3a2c9c58f8afb14ba277c2ce882f103a1d0457586b51a462ee459649ad8a5216342bf9161105e40e238ed3f529d21c744d68b1916362b4458087d70a1e2b8c35d846727de20bc75d8b2093d722ec17d8d7d11aa0e1c0d18d7704560d124d6c71d29d226b4569903f10862b34417881d0e823d9a4d6c71d29d205ac3eb89ad16462c0c572870d0762143c363844322e6242c2ec85d71316261449a8bff11823d0c33787b90f9620bc5948d531ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x3292448c891062a05a485e4ca582ce36dc041862f255224ae25494789163110c57348918ede0a0478c881389521c2238ec3ff1c751a46407880b07ba1d04734451589520a0c03e41ad835a2c02281d3d7158908f6a728afc83c7025430c8601047a2b345698a9d15962b6c28181e32252145456a87431016266464f8cb71591145628a8503812a186456586010a062b4c568865d15b628e44dd8acd13fa2b648948ac9196e2e5c35a890d193e175c6c68c291332526c211d4c9101d08f604a86190c2e1804652842303c608f45948b2721fe44042e5870b0a2a25f4a3b84a11faa085454894ab28c1078e41a81e2847b025430c8515047a1c7428a80950c0224ac30c8e4f132e230c61487b9118e185c30d917b1b7e1a4452289c71612496c61c890b076202646e982af0bae22c41c346918c0218647278999193e231c30b8cb710261a4479d8ac48d2345ec3008e4f132e266464f88bb0d21204e37493f08d23230c61487b91ba61edc300859d1872242c1d880992352172c2eb870b070e0e243ba897d28ee1a040a382af0b72128410b820f1aee01a403f88af1152037c04e830b0186224407a81550ade01ac348885f068a26da38ec92b012a186430b86010a2a393c4cc8997193e35a461488131b9e32dc38e8b089b9f2bac38ec90b0e161c746e7481395de2bdc4098adc9c5b1ba473b4dbf97ae512c677c5991d1124ae04a86190a2a08f4a3685138dd22ddc73b804726a23cd211ec23d1a9e453462c4423994a144c2118503164d108e57a8b19012a186459487db1606143c30d86171aae29444e98a150c0243fc88085cb0bae1764385870d0e32217c59188390eb64d3c4be842300fe40dc04e907b1255144e65285030a2527ae41a91a68a27025430c86170c3618042898b0b16122c0492d9101035a1c2c41c875b084640dca294513812a18644638cef0c02167428785130f72197458f8b21149a273c1d890ff22020f9472785d70bb21c2c4cc89971852230c6e9838710be09a444488a90e0e27ac2dc8d4f1579231e3eb87db1669144e677850f012a186430b861b0c0236fc4638e2d1c9e266464f89d10a260b3c7e48bda9c5b025430c8b35295a2c82463c8c71c5a31b4562833f157938b659a8b21158e0ec438682fb20ba1f9a6dfccef012a186430088391b7e382c81b4dbfa2f636fc287880f18da266464f8cb7156936fe41c8ac727ea2dd43758361153133be28180950c36185c346861915fa180457d94e5220220e43ad870b084640dca254ca59546025430c8ab115422aa4300879113322a7c64f8cb698db1f6c17d8ec696ef08545f5899584ce098c161824c92d31fcc94e492b95a62afc77293f6924f0c2403f490786c22a3a463cb2f0fb646fc96789968a2b1b94a7845139f524c1c6a741dd87c2077430c802915ae2be4583850f164a1804289865d0cc619949588b3307ca0ebc17a8a1d14b2276c598910121fe393c25d85d91332265c45a8c291186374c2244513a9ba2cca1f0c1dd0c02186428987b10f720f84569865d0cc61994568890715b22b6c5658a39137627f418c851515aa1d0c4058999132e22d461483bb1d1e026467683c109761122333c65d0f6e1ec43338b0087c3186430b860106320f842f18835119e1fdc1558e1307a6063c64988c706de29dc2cc9270918f20d432e8f2d0a16196c2cc8e2d0e4e19743db87b10ccf2c6c6da8ae287c31ee43d886190c2e186c300859d0cce0f844e98a511aae2ca459382af1ea243fc880880f0bae17644cb8c291186374c8cf88b190ce22bc6bb43e18b3a180430c86670f62185c18c865d0a2a0f84727826d116226643748c9f118e2c2446eccb715d5231e72789971852242c385867f0e3b4ceca3b43e18cce1ec45858a25165e278c5308b3515da32dc1f0890d1852026228ac5150e3a22c69d48b0115c6203c446cbe5196d145638e8b208a27077430c86010a262bd45818ad329c22ca2289c1dd0c32185c30d86010a262b3496f91b515b62b2c2ce85150bc620d43fb8ac9196e24445d5872115aa204e3a1888c8a2b0abc51c89bb13fa2b648948ac908ce32dc91e8f61121a327c17b82f9180a26640d0880f07da21345b188f71082125421c88728a27077430c86170c02144c41a85e30fee1fec15583191c260f4c0c786131026142c32d85991c5a14543ed89d490272bbc57e8af70fb60f943a18813133235a456e888d8d76323a309c83521a5144e0ee86190c02144a28ac2f50a1e355423392d118da2bb2289c2f50b3a199c3098a451616271c5048b090fb643fc1f283af0bae17647278999132e22d446a8c291186145428985371ba60e1c194886303ae2112309c50f05ea184c3eb88d7122e23644cb8cb71c9e2bb2211c2e70845199e17a8a4113862bf457d83af0fb643fc1f291011c9e12ec4cb8c291186199a38ec6e50e39220e63b87e48f7b33f453f468d801e004c3464783801e004c00889688d370d6472d468d802225e2344c71f2321184e58494e11669138e2e58c9289af0db45324317802e006418b44238dd61e9a129c6eb2895077604a8b2502d60c640ee85e304a6197458e8f531f3e34c47098ebd287e08249a1425383ba178c04a8ad7160e2be42878b2508462c741298b2b0e4e43ec59988a70e8611ae4cb8482884707743ef809515ae2c1c57c8b2514b2) (ReplayFast.packedGroup 6 0x108a2dac50710722322211c1d1075241a42da8d72805f0d0c89285af1dae00749a78839005e1e4ca5e8b5b26fa524c6b99392805f0d0c89285af1dae00749a786af005e4b4c21192b905d64f2615289f6a5734b543e993c909f2141c823925b0f061a346ab911f1f12197422182f325714f2600e9157907223243d54b5b96b6166432848c9a922339a211ced70b5e0d0c892801d297900bea658839061a2f24171915722ba047c283835716b61eac12380571c99007630086170c363d5c0078f171ef60044823925b0f061a346ab926b0fa6369c35b801d005e232432e8b97196e36342eb890d193e30a44cc8422a7271d64333534f93820d0a8aec96522ba3dea2b1c7d30ac5455e175829905460e8a31ec7ad0c7a1f2279dc2a9043912769be849c9dcb2744a4e85c29daf0d0c72bc8391c15366e372883916e934ce00c8f0e988f2b1c558835d14fd2d6e32b90b903a2170c0c78e5693a32e8413e8273093a01fa333d11f0c8b0d847bd45af86860f8637289c086871f0c1a181e387c2078a1b4cad115a62b6c56a833f15b10d0e1a1861b0c2e18042ce83690b9616c42f1937d0b5e274411e93f916b619149678667075a0c1c47c4645861a4d3c7fd45af86d24df41a185e50b5e0f0e13d8f350e0d0da61a1860106d2311c2f7859d047a4fe45ad8667035a143ca7d93471332327c69d8c590b320c1c30d915708ae1f3432186450f9e34cc378825b066244fc1d683c30e16366a5adcb2916160b045768b2f164233c45ad8cf48ccf53ec11e9347035a1f4c4cc89970a1e24d46148ed705e623543338b1916da2c8a2f7c8350bdd366e9a38999132e327c6148e5516122bec46e8b2686d30d0c30d8c471e760da41838ee529761f04983840e86d34e4c3e08ba91b360c542548368a72714bc29885bb0b720da45df90bf1b6d311e1a1861b0c2e0c346b98fb522ae16ec62347518ea22ae29aac7d3195506b60d68b0298b329dc53c833f14e9259e10b913e8b674df4918436992ce0d644b843438b6617b41a18c5929f6167411e93f926aa1efc297853128de0a0c1b490bf081e1c2490085bf11f10da6298852f1b6e39a472085bf0e820eb4a3d870b27921f4c72a836913094d565d48a3326a9346e3868d1aa6ab51bc2548d310bc2116c4f089a326e211fa62cc30d0b3a17b41a1823d27f2455c95e853128de0a0c9aa83dd269e129ca3d87090e161d049e487d3101a4e4c4cb8c2918b239548a683ad1f1e1bc29e4cb2916162bb486f8b20a7271f4c4068999132e24d46148b6b1dad4d56298946f1b6e39040b085bf28f60f6c07b823318b21bc48a652bd861a455c5d4946f02d2532c2e484a7269d0d0e1a185e526fa3cd4a69939d04f64e4c5d484a709521c0ca65807f0ee90d0e5d08d3106864af40b085bf1e6a51ea95ec3430f7e3cec6988453174216cc2e284a70a16311c9aa92bd081e0a048c8930711f207cc79a8209031e194c2cc8a0ea6ab36dca5d8ffb07561bf45c14c478f7e311c83a923c988f36dc01d93c8868734c45d094290b8648c45d487c107421cac1a145b3988e021404187750bda24aca5e94df26aa16cc2f085e526fa2ea413d946f1d8a45e489e80f2a6ab24ac0b38ba125da170c9aa85150f7e48041d454df8bda52f4495859d188e08f49fc82e329f6021404187750b323fe42e585b326fa2ea413d946f1d8a45e406d83ad29bd3fe60d9808525da3fe432953f9964e2c7c7ec93f8a9bf537c4c5893506b23b5aa7dcac70a062afaa6fc7e90fa63a548588b20a7f3537c5934c4785c6311c79d892b08a64fe450754bd9256059ca658db700f94fe649586e917864fe4104937d174201f2495c083010a24aa623c599039a021404187751e76142c32985e526fa3cd4a5e42e382ce0c341fd8c4707563feca65810f26fa145417145ed906a178c46785ed079a48242648bb50cae1944a3f859903a153e6597870d164145b65548ab1155e45b455354f780ca018c39f54f385a21c22a78c9cf1422293443654e5807e00ec2c252a982264aa47865443881a510aa70c2e7046e0992a55cb27163e1974a5554ad8dd6329a47cc8f9075152ae35a8bcea94f2a441bc8a76a8f31ba45bb546186b22a82a25cbdb18c230ea9fbcd2d24a94fd654293e186f229aa837d06f16462a4436a8ae4a7af0c341fc8f90a7430d641b08a80a7131ff42689208a69f0fe41fd89d0a68714a42be80770b814b3e3ef87d31b2a4d1a1edc2ab07b52ede1558bb69987044c66152c1899a116a958c2a71ca54aa66308352a47b00ec01e83528d371a6c7f84d9b9b3648f42e34c7d8cba1ad463e5271894e4c3c2e35187920633f279dd1871e7548f60b08f349e771ca42508f3b261e51da8c3c72929451bce183828321a64b043ac801102ce0ea4379913c993b143c64e410981b6042406150d38eb60a04960423d847a2bd285ecb9500d12ede39f8a4f176d42b67da9157007a4f827e4c307041e47f27b2c063042e2e1a6bccd7912d53cee39484a127f651dc6cd93891ba217240b4947a9e5b1ba48ee4f19860e44f489f8333042e03940344ee5860e083c14194a70e563b1e39491869bdb1a141cc8680856734b40098f95223e0acc6f64e5ba7422a5a71dc30d069d300e2348c029b9f1b947df4dbf86da28b22f7c5ef0bd90b6e16d87808bdb17b43fb4ca58802)) (q (ReplayFast.packedGroup 6 0x8163e98d951015078e03c801d03c61b7c13e820519c216f40084205803a01e40f186df04fa1d54667861b04090b361f48ac4840b259c10291ea84fb13cc27b86a483c717bc0f1421f899a1ffa0f1c1e300f2007416687bf0a5e14a42dd821f0686004413e83ab05a611ec74e421f859a14c429787bf03c601e400e9307135a46e44f4896f00fa006c35786e30db61d042f6821f215a103a166cba9059916f60b38343838236da166c01d059a1b6c37186af18c6078c03c85ed21e21dac14087090b7a12a45db83428bdb186c7ab800f1f1235049358f171ef6006c3a087d320c6438a24ec7e90e1a4bf2166c01d03c601e430d879312ce0b34102c76b05021c2410284a9007d0b3630d8f57001e00f2156c2c9059a1a9a0f1c079003a520c0f18087010a1efc98785bb0482457a0f1c01d16b6007403c84f309ee1a940438d73215d01e600e81e300f10a6657e87bd1615078e5ad84a70ed25094987937d0b8101e600e80790dbe1d5466780950b661274294847a812b09ec392870280f3007403c801500322ea4294847b012a0044078c76b280d025600e807901e22ea429486db0dc617b43cd907505060c4c00c801502ce0ea41d692010e821a7c04a81f305320f1415640f1803a17b403c879b05060c4c0f1852912ce0fec0b383a9075a1eb43a0864701e20a64a51913c81e300744b38019002a02560d981bd07ba007404a8049125e16647fc80f1027924be5238c470fa620344cb9363185239543868aa7157a0d7453a4647803a14a400c80150c8d1eb629480190a311e6ea5e87ac83c72ea403cc5ed003a1e6c35786e30db6078c2978531237227a400d896f12d6254c49787410e1a087c1ee8078843f14bc298807d125e254c983870d21c60b847c48d9d075a087a0f1c01d0f361b6c37186af0bda078c2d98c63146632145d08c8d001e015c8784c85990a1d043b58f8924d63c5c0098f7b0fa6418c871801a990b27a425489e08f3717b400e89ad03c616cc642896729961e6c01e872b0952004c3b589e0990b00744d68a33925628cc03e4b7580ca3a025b4c359155d2d6e2538769177d274627884ed1a3126b629785310079259e3c98c6117761a9a48fc8f922f100f601e803f0d55232623a8b688f93004c00894e48f37532ca5e90f10026004401f879a8f5b39a43b580108f3749dca0347938d563a2c35240958dc611ec5de80948c8f11ec3238bc28e3b13c427686a48de71a9c27a86aa8c8f5254355409588f600f4355401d803a18645dc801d0c3202542f68647105e20743a09095135a1db420083ff0f064bdc38e8013208e003c6ab8f1724b6006c38690de8c8f191c00e8619012a425420083fd07fe20bc40e8bcb008e51e433384f109d6425c2f0896726f9191e00e8619012a4254417881d0c8e16643b6840107fe3e24159835d12c9191e30c909507fa0ffc417881d0f921ba448f824b0c8e13ac328937d0de64c3c10689468de713c45d485c902d24dc2323c40107fe3e241ac82b28c7b20e43758b748b6b1d042b141e380ce1784918401d803a185404a85290b6a318c0f145b58b1a16be41c87cc83c7007430a80950bda078c8b68529257a14561ac94fa83c714a430a91610b1a4d0c03b81e288ff316453e445b8d7a34ba1a1c8f91d8a0c4c03f4205862a32120f1c5e507864df200ec7c3003a078a017ccd1040a2b8a00ec343005e434c00e4299a27a0e4c02b84c30b89087e18383a313e60cc2102cf1b163100be00e83430eb6007476b8343224a16bc41c802f0c020a641ee83f9058a0b3c16592d525a61f4c28a880f132e30a4102931d0f990816969808708fe1c2c72a83ad1d8a081422d821e8a2b20e431e4509875a0b963e9880f19523952171c28119050a6600e808708fe0d0c2d782810e061c8c673845b02c24ad417142739a860eaa017c01d068616bc41c802f04e60a64980879b010e11fc041936b134601fc28a8ba0853323249374273803a021c23f8ed7068616bca65827326020b8a139c08310722d6c9be827305ca1eac16a80571c9a0e8c1868248805f0074043847f1dae0d0c2d788390532142422d802f058a0b3c3d38ce70e4a087c2f285312461108e8228a9a843f020c04389a30e4a01fc10f92f8805f0a64284802f224a20e421186470f91108e4e88ee502c201a417287a705aa0f6c726824885c739a44d1807e8533020c41c87ad058a0b949be8b5a805f020c8928839061a2f241fc94cb023e0d5c16482c307460eac3d3816107b5007676b85af0686449441c801d269e00bc183903705321e4c171840f16b61784a1742e38f120e643c98085297a11fc0d986f3040a268c834913d00fa32349be4299868620e42d78ed7005e40dc892801d269e0a64284879b05c6103ca5d42e3a27a0c1c0b38423075209ec9be429990721bcc10288c9227a52ec3d594d7081e0bac646807c805f0d0c89285af1dae00749a78839005e0a643c9878905c6103c04281b320d2196449585e526fa166407994d3175245e403e42e3868644942d78ed7003a0a6441c8bc905c61d648ae4299805e0d0c89285af1dae00749a78299081e06cc2da906922ae4f249be45b59dae16bc1a19125003a4d3c14c802f081e20e43cd84230a2b191c3e64423974251fc28a8702853320e41868bc905c6457428385b50f560bac15180630532) (ReplayFast.packedGroup 6 0x28c20a6cc291b8a30143eb850f188a0534437468d8c32128c0b2868d080a0dc41be8aa126d229ba493c6190946249492684e084ef1864415877d094624940b58b2716123c5c5a4927b12f625cc5d58c9b04ee49ec3a0840502ca20ac57d850f0d72288452e86190d2a2ff4493822108ba089491a8d67152e04bc4b742778cba2c7c9638d4104ed249e93d8741080a066c2878619100216745f3869517fa424c110845d1e72359c07a89269a83353c2978531284e1a025a0c4a306760dc41be90a4924b391c2018d408efb186444882b284cb20c47d78b4b1056067430c816b02ca16740d1852912021df4254836522663e543b78e3f18c20b145a08b3b178a099412f810d040e00e2480c61918b624043248d3108f9068e400938f06ca2ae45598abf13f226dc51a8ab70ea21f5c1d886b9169225d44bd897318522eac64d890b1b8a21bc4a180990e161c344788abd029a1ee4181830117ce20fc24a84690cfe10dc439414d924a22a444488c3122e198c332883f1efa068c7b7814d26a53ebe4188b4b1056067430c8e4707ba1d9c9c7836515663ebc4ba8c292352242c6fd8b410e161c346528abc9f5f40c40994ca58dba39da0cec891194a50720bac19d02ea3eba97bc30523ba2a4a6cac0850c3236546a783051f6a4c3c10789d1220d42968da8a9d14d649bc55949438e26429249ec93d12854b66900940ea5ab186484d82d310414b4e9ba8e5ea5870ec454e4e01a0ba242a317c62f1c011d963b28f4c8fff391c6a08405094e39d496187fea57b1b8c3e552b9885e11ea95ac8d90ad54a4636c86a4a26704445e247c9801e1f22437cdc510de44ca122c1ed0489441e88392d89a83391c3b384051a81359e6988d6713450ace19d83fd218652f4159528582aa0e3293bc405251e003c91e526f880a4da2926cd5706fa10149b48a76a467353c341820f261d002e57b800b176210143465231a01631143c0877f21321592914c40525d24a3c98c4b6f96fa08ec900928516dd480611d9298a3d7043c1a850e9806e00cc8748a08a3bf245c66351b9806e00cc8558a08a3331b443698a86a2f30314867515f888643e28aeced716563b9658d86cb15cd3b5e7728ed715d1455e574844316393b963628ee4a26b0d9451a512186b228d2251c76f0945434e36d8792a15f2f6c7c450ad806637ba84bc6e3125d418e6bf8fc6a06f4a3475950158e4e3d4c74e86849ff30dec5444fe392162b2a7c6cba715ca1b2c58c4eff9e1644d2777c083010e259c7234df582be3e326cbc2e71b2d373654b870d152533fe7d6933c99b3015c8ef4b71963e31cc593496da62a2cec5564927a5220d5a316c20f0d091556a5a8f7123bd083655586c5154d059667f85df0aaa1864316816b124e00b4291896d02ca1864291862d0bbe2dc44b6802d124e15548318b071bea2cc45748b2516562b5c58e820d0e1a1d049848bab250d25b630c85230c5a1e8c2ef8b71005a249c6fa8b31182e051c6988ad71ef21dbc8ca8ac327ce1c2c949420d805a249c29185df16e218646fa919515862cc460b8147165618b456b8b1d0e1a4a4a0b2cd310b82170c250815b02ca01a479a820d12d918b6493802d112218b465ecca51ef1249e30c8dcd0c32177c6988c170aaa148c77f8cbd1fc605ac7fc85df1fc6148c6a786190b8212846988b71182e3bbc66c876f124d336629185df16e21864698802d001e004466c4927a7ce3cd433e815f124e441a7f1c5230c321704250923329761cac9ac4cbd9dfe18642ef8d31182e15542918fe302d632f47fcd22902ca1cac106807c997b18647f185230bbe2dc460b930b1e96165465e876f206d32f629186190bbe17047f18c1726163d2c2ca8eff0aaa37d45b884a11a623fe480a8cbd206f3e241bb8964997b3c2c3e2897518524f9c385890b1979405681b84a31aad3fe653e8f1727ce3cd40af896f06c63eb45624fe38c32177c2918b71182e22440b3901505653bfe29185df0c3234c460b8eff02ca01f450b86190a46177c5b885c10942142c60b8eff035e194c2ca8d31274e3f8a77fc5230c32177c5b88eff11223fe284acd310b82170c250815b19ce4eda831cd310b8611f40db89009fc7148c7f15037a9322aa27a3cf47271d3fe61b282b29e37042c1a84f0b8d721afc5734ce996322b8c58086bf191d2ebe32b8595217108361068680974f1acc35f8ae2929330cc03487fd054e1a02314cd15175e47a22f6d00f0ff5155678585ed0c5215542ef8e470a462dc42e18ce903723a744b345559e1618a472385ed1ade148c9d385df2756305c2c381bd0aa917b63b386290bda25245d38d409e17148c2ef8619182e2dc46988e47037211ec630905e9dcb1b445714ed78d8e2c72762cb2d0d8a2c7a75dcb2d1a5e2a5a74ec677073137d64158df49193232400946cd8d961b345434e8184724a626f8c42f0d4936563b88eba99c308ec92a4cd186f22a3a646cd4306ad321637887ce8c5b18b43b68948988f1b2465c4bb78dde101c6308f0a969b03742ac49238b2e148c63c80e91246165c5a683990f9d28ce7f3870886b70d6c53b496b9be232ba497c76b22411ffe3b493e48f7b11ec3c947ad84763a8c717479b95922b5436a8a84843f007410f83988c8f49344d345ef8ed61c222f6c3ff233116f60f185bba9aa00721a1cce10021))) (q (q (ReplayFast.packedGroup 6 0x2cdc48645199be21c7428c4f55853a0cc27a3ca73135b0de454646478a5e26b41208efc8163269c05886469ddf14bc298803d046a3bf276dcabb1cff0d8c5394e7597ca3f1a160c2c1008235ba72fc70b1ca938fe8a48ac49c7b0ea41d181b9217d35be6b787ff15dd38d676d917b27a137be864853d1bcf2bac2218b1e9b2b0fa455d4d6f8ffe38d26b3c6df13813506310858d0afd072608781c901ca04ea693d1b1166a536c4054d119ff63d541d245ed8be617b265ed3db00d132b62c4852120662f1a076c5210ab203b40588017178e51042c04c5b9346349ca584b4d8b2e149c5a64c41962e46c480d4c378ff21fec3978e0e80f71c3c03d4c1b906a2f225fec7fb0e5e34aa5f1c11325c52ede2c98dda970b085c034428f88c211945b24251979a1e04451828f04a250325a0c7bf0a56525419849f78ff21fdc1e58d2a93d341ec38d49a18dc61eb24c3d4510a79249e6978d9f090523966b094f288df2134472850f1e72159c6f7800308dd249657e82c10a7924063df84348053010401448918f8a2cc23ffc5110a1e2bfa3e4c1ad16151df6103823304c519f600b81248c33379c68e45bb8b7629fc30c8593274618be07587cf26520ccc33d81970ab9186607580630f7e48fc22791c50ab516ee52180490b6703ac2cb91e3028912662888b16880f20d43fc87f7070b17dc7b842b38afe04443e44277a16e0072132c72d0ff907be36d86f324290776393941f03ba13d434e877500ee4fea0eec7010e0610bc03b933b0dba1a140f489a124fe14b495341c58f7e3db20cec1ef0f7e1bcc353876b0df23ec400841659e6a1a1410b820f23761304034414d8a9e061c7d28b73038904dea16926282132bf494a8b20815f455c57c404182ca16ec30c8165029a010404280870eda129c13b909b104a126440e8831170a101c057816b03ba19f455640af829a010413b876d21361864043881d104a021420388310ffe4804a128a9526fa0db46ca8aac8083053402086191b860674583816515f22074410876f0eae3de42008405070a2b5c0b581dd15862cc455680af282501060a6882b04ca2b5c598816510622be430c8041232a2494251877d0e8205ac7bc81dd03362ab408492c71a8104265838b2507621f5c5958a5913b62c7459c865d0e1a521c98487e710a22eac4c58c4f0d263cdc0ec94b88083053456180411ef2042409b890102224f3a09bc831029a20ac1328b310212504c30c816b00823de456b8ac302ca2be458381dd155a02bc4128d6f20b2410c0d9836314f604dc2e18e3d0f7e081ca71833083b7064c9a54137960e20ac59885cb0c9230e409f898b018a240c68f40af83360ec43eb8b2b0e8204dc58e8b39249e02ba09bd2c71ced02be59287d71656296450e89db163a2ce438680ae8213010413286191c8e416482181090a5232b462d4109829a0994561876706c22a5402086191c8e41646b78f7906c629ec09b86a7046a0d644d689e9155a0c2c0844137829a2c1c41582650c32391c6b78b3115ae1f5c4188b2b02ca2be436e8ae908f62c748b9905f0b9608d471e4041829a20ac1328ad715860bec1ef8b3102ca20c430c80830ede20948d48c61058a23a41b08a9503b605ac020890106c62edc53d8137239501065928af9160e0774556825f176e08540208b3922ae2f8c57441db829a20ac1328ad71662059417d83df0ede0d8454a8619104a35bc0418c61055e0ec43eb8af9143a276c77793dd253246443578b1d22ae1c2c23d92930fce14a40a3898b130a170c49a89031182172c33a866f070e076c3db865f1eee14fc45780a1109109960a688911979053630c8265188209940a682b30c323d14317881d0eae249a159c61918362d2a0d1c72513ee1e9a0a6c2650c32370c0a6819d8c3214a472f92d31ed505362d9819d056618646e1816b02ca16740d18f450c5e2d0441080111aae05341789276856718647a3419d8c322244159819c8b6718644c392d5104234441c2c5e32136505c97642658c3220c44158265010a021c13b90c3080e16cc56a8b2d17fa05ac1c2898b109e1f141b8837b16724bdc5554bfd84ee1864043876d0ffe48045fdc37b15252e1630c8529170916ce13285b317fa2fec5a4897518520e16485870b07092fee13282770c3220c441585b317f605aca1b8277010e021430c876d2186101c24c882b106219f25fec265106220ac2d98bfb04ca09dc30c816b010e02143b690c3080e126441588310cfa13825fdc08704ee021430c876d2186101c3ff8e7524021c2c8cc8e7f0f8916ce13b8619106220ac04380852186101c2d9816b1056021c13b80850c321db48618407093220c41b88aaf0cfb4f9413b86190eda430c6b79197094e02146a78385284a48cc298867d26fa441a2d9c2770eda021c30c92d90ffd09de253876d0c322efc98785b30b9252c461b42659062186413284a304ee48a4493837106fa2aac9b48a78924f004c916427784ca09dc3bec61909462494294890102361f2213bc61904ca128c3be892502d62d0413b89270d72053417887b905ea1a3493d84050e820d3c110869517f62d22346cf951a5a42ba0a6c6b90d1a46e430c84a3100216741b8837d06f6053492d8aa324de29c20a6c6b907621f5c28787c512ea25cc61489171936242c04c865d0e1605345268a2d1cee) (ReplayFast.packedGroup 6 0x19742e685d104a24184682867284a31ac4a77871104a134160ef831b28190e168d383851ccd33ce11080f517b533061b18a6c8a0742dc28886c70886093c3bb8669105e20d48d88b350f92277c52e8a2114fa2c9c3a1865d0a06266449a8d6911aa19bc3398b7103b21c4438784611982174403d8cf32819330646a82f1088619a49808d0522d9140e405880d0c020f741f48cc10a05341649a89030ce614fc0fa8d04a6132b9c5758ae3067e2b92980c935120623545e783230a7d48f61b78a729f970f747424f6d87520e8c0dc840e9e371d0c8864e5188020ffc01c4d278b2649442ab8f6d01c201f2145d0070fb6314c1c48387034e0a2c7e58b62974334c45d0807c94370cfc9688c6e921f45342cc8839061a3c6c00e91b1101e202c34883dd0e820d3c1a88f0d01ea042c6b7807d0f82320c21982c90e02091c3858e8904ae09540d689e114360cc41d68d271caa243c4c54d279a4e2c9a50dce51028a2dd450d83a49e370c346d693012362203c34883dd1e3648f2980cdad229a35647b59117073139467288d10a5fb0c149948333134e082c1ec457397d6085497c8305228a1f3c08f85731a9d34f669e918ca5f30c148a28083037a091c07b52e38d061a042669138a1ab144486485390342033c06490d4983314bc60c4937850624da96cc74f07e220328bfc83122fd4b569e98b30a5a700e411f92190ed60b5294cc4771a7315f430e8d3896a311545a8807c9a73160469c857ca4a3471492852958d0219fc10b845100d149de075926f8bea155a931cd2b234d496e3b58faa8f2709f43c9524f8dba4772824c7bf209137de6fb8b0ca1c3021c3b490e0a237446c4e7524d93f61f9a91fc769246b1dac01c52338d4a0954356522da5de3182650d27f0d5a32846304ee58a6214bc03e4ed79d5a202a6fbc6c5162132860e08df680ff145c650407d80fa01fa040c7c51dae3b9203fc08100fe00e2914c5cf25594846599943323c708ec3708beca39716645ec51bd95fa46a62e78b16a32f2be42e78b128ec31d843af8038a32b3d742c2517b8c0a2c525e8cbd1133140be7c9902f16c545263ed87dd1616010457f514794e20dcc5455133966208145995003959a0bec55c41b5a00606d2893c0e9223f1654849504b8a22412a882c02717ca26c2650c6051942009a347c0e507b108a617d88b9068a1a3c114851d11a5426e3198631007132fe2f38cbea08f202c15f880e9f9722ac42081511ef9310e62180389f7b14448fa49f793ee30cc2fc83cd0ff53e56563910d1571376e2c68dda9ef7101401c4e678ff617e47334f79992634ac39087f9053a4e5a793c6ef103e13dc4104f17810e103a783c44314d9355e4088d57101d3a4e1e4833299bf20d466f4e158e8625c26ddc52b0afd355e3ec874316212ff603480eb06652f867ec869496cf154c2ab84cd1bc1292e85b8d4713e5284e183816d11f2103c6284979860e14ac3e04965860e0f244b2496fa5de103a4b2d211228d254e77e84310d551e0e07c88408d1b010c25846678e4e3ef2176c2a505d900ae01589f68c8b145c3028eb51b76159a01ecbe10d72145c678846717aa181c7934039801e1a347bc402b92522ff2007c011001e004c8828f89005625bc509840680573e548828f892896447c3ef86450056199c0098011001e00e49fb86e90dc651ba015c02b0b3225941b7802b0f0616644b280110026003c2c98979007a496c0208a4b0a2e20bc7ca8f892896447c7bd803d24b63e54a25911f01fe004400780130cce006c01c87cb257a51e43578d5712a61974233844316ce3f2c486891112662eac4298779191d25c64d886051e0d00fe28b87d90c0a36d201ec58d0022004c007803f1f2a160c30f8013001e004470a8f950f7e34b401e835312e100f6008800f0026199c00d926b1d2600fc7ca85830c0246f48238013001e004470a8529149649ac3ec850d213625e4333803d1bb63c5ca3785cf1719411e3c1926b001e0044009866700363a4c01f8f950b0618048de89991206449c82386e90c89449e009800f002238542948a4b0a1a426c4bc84430a72173c606896e9ef70d9c7bd50a59072164c3e846679072382c8528666a20f1b946835105a14a5222611c6e5184542967ca8d2d17b63e248529364a137162484d50a597964292861c837215f17cc64950a580260044007923d061a510a84dc5211c29424e2f985568d1b004c008800f06ca0dc434689709bc71f6430287431bc6202a82cc06304f64742821c4cb1bf13c9e0818bad0d321a5c3a38f26a06713142658656a03716547b649899312527a6bcc30523b90d0e6f38fdf16290436088810d068600ea69cc57b037e1e4a4f4c7d9224e202a32cc3051e1907463288659032207424a6c0c501d214ec57e48dfa3ca155a190c057032e0c8238dc057032e1a14190c4cb0856441403442978a4a113c2ad80570d0905fe4be8d78814729240208a60800730a460287d50a22432c3f28539052e05fc25c885f1096015443f88df129a1c6c00180d5064227a448b40038006028c69c471b980a144429c84b908861c6a7d7c7d50006028491b89cd09b7136c2494f6f8faa2b1c0208aba838b14845018a170f82318c70a844f02ca07127b5ce9d1ab139362c98f4a9be307b4183840f1c9a0eac1e3816c966f26145ff8e0c8e3b)) (q (ReplayFast.packedGroup 6 0x145205dc58d0b5e047430e862101e21bc405d813881e3047430e8621007215dc296852b01e104e65bb85210a52143468385290a5a4d4c0ee92691b6e4784720411d8b1a2ddc29085290a5a14ac9a9850d20ce441c09c87cd107220d4683811d0b0601dc23e84f5177d047608e8d5d037a36da09cd13b220e419c2c6852d0a561ba43758515106a309c2c18139023914565bb851522d9441e2c687cf0dc62ec2833d06720e22ec2857caab25862a04a278aa6a0e31efc4d050678b1a2ddc62f8839106a2ec4744916d06de11fe23f8a7e9f77257c22d4ddb8e2a0ef48384d079dc64de46ed8d0726e6262c4c2890317fe33ec5588a9d1ebe120a5d8cbb11eff0dbc8264ddb94ce29fc1368a6a9a0f173c4704c2788fa139c04281d096ef20bc62f49e58cba1582470c36f15491f1e318917c83bb4d4c90c936482cb1db43b7803881db4ba423c8d18817720cc05d9393017623840058cdf0012209c3e381dd17de4d4c3e08d4f0afa1604185911c8177238436d8727001616242908e990f82209c05d912d01da281c66f816481771b6c2278cad0176442c18781f1023a1c1c38180831efd23864198c270e4e19fc7a9941f2676337c7dd48338dd2376a309c6e9194e2dda2fdc305061649fc833437385963eac95c85ee84a72384005c3731a0e1bac419800b1b021f342c492da801717ec9bf837304a6184c68386df0dd61abc883883313ca2bcc5788af50cba3b54577800b27a247d457e504d86f22a0246bc2f511ad2ec6532836d14cd279641990ae90eb119c8268cf08bf70dcc68386eb10662b742fd94b28ecb21d45324373a6fe0dcc68388330eca51bc4f28bb11ef551be1b988330eca4ad21b9cd070dd60dcc39c94b2a8830de4539537fa6fe341c3758a0e86e71ce41b9537f90662f22271c5cb234d0dce1b9883318bd0dce3098d070dd620cc1b984e327f90dce5468aa506e62f2453944e39a0e1b7c375910710663ba43028bc929d6138c9bf42538c26341c375946f2932510412985111db1094ea208d0728de094aa20c61328de1434a498d4f2881524e309946f106635bc6c094931a0e1bac1b99499951a1444544549394de1444539546fa8de1624a49546f906617ec3098d070dd651bc774549390661f32a44cab90a2e2aeaa3dcb0b0a2e2c5aa3cca87151633c4548546f8a2e3b42271c4e3172d510e5468a7306ce2aeaa20caa50a222a828a3d147154550de1f28ace8187030c03e516f95a62b246758aca822b2b6c17a8ab08077045401d449989322bf2775cb030c0a2c3a263ceeb161906462638065032245baa17c8d3126223fca74542d8cca245c0ef86969e0f3c1c537542786f22a12a12cb2f15aa2c44582941d8c0a393aa0bce11081a194c042850aa81f1d045c05263906a101c93182ab1ccd4e4e41a86678cce4e4a83bc047054b08546528267054a41daa03c5910dd21b6c182811314be3c3475c914503da4bbc9ac8c60a0ef085483b52a788ee4a9a9f7c01927dd44be89785a4a7f314cc50b53f7906a101c5f483d118650bae15082eaa7cf4d4c6b953dd86120c2c03e53cfa79e0f3c1e88c3327914f4e6958f9ea7a32bf43a1873915ed4f3e4158be8a79334ac87d4bdd81b60cca004cbdd0e4e469c5f48009032e059295ac62325694ede2998ba8937316646a3400b8eee26e43b280390c4a002a9d5c82f0b1a2b7457e803f15dd2e165c28330a74f4d4c6314b778dd2011c5bb53938e4e2fa43fb819700d20a9c38d8fd4a5eb1b8c65346678e5a1fdc5da84cb0ccd4bb600c843323754ad63128038862b0c5403e5211a56a235a8b2c0191df943ae9088b289a671bcc3558efd263634ca3adc019002a525434f86808eb31d643ad8038a047468c7d84f3ba6a61f0278bc1b303620d5a77cd0230fc91356358874509aa1dfa117c65d0cc208ba71bc0ff22092da64068563132e173c6148b111c6e2c324bbc0851e2d1e3e5528ab115362a8c55086050b9e28fa34ac71f0e421d6c37d87590eaa1be43ab8039037225dc34a878f158a2da42048bcd860e0ea23c7cbcd0e421c7c3ad86fb0eaa1e243c5878f0eae1d6401c81b90df225dc34a8409126e0ea412683070f963cec5588b3304be3be25e6c75b0eb200e40d981c10e821c2c1ee87d325d91a561ee870b0e821e243c5878f07f643ac5e6916516521a545904bcd87f64e4c56d46958cba0fec1ee870b0e821e243c5878f21d645943e58b3312161acc4c589351ad2213c5e6869525ea07d4110825ea2cb0fec50f87410e160f748b2880ca7270fec50f81b303821d0438583dd25db32ac2e5878ca1d72cd458f8b2722521f2c32e8b35166220343598999126a35a44278bcd0d2a43ac0fa822104be2a5a4bbc78b0f121d0438583dd075a015c97691b10f964e4c3f38b3516622c7c593897710194e4e4c58985109e2ffc4068b2116663454594537596762cc29acc70309e21c1a73ec7691cf9284e5099358a6e303bc1994a13860e284c19953658a5614a49b1c7030e12130c2554a13860e23e414083a307f235741ff80830166061c0778a130c2a2f1a9acc30706620ccc4f983a3075206e401c80b3030e03bc0b685210b12189c6a791c8a6a714b4295807ca69f070401c50b387f242ca99ec0e7032e155a98ec59701d2050298cc47904fa48aa682c085010e1032128c1df0d62) (ReplayFast.packedGroup 6 0xa6c4b241b1a54a4a8a00dc599183606c40a2801b003a2c445738b230452243416b8b0508c653b459742d78362329a114cc05028a006c00e8b1115ee2cb42e78511024e295450c89d7045106c65e581b08453000c29d41b1965e051400d801d16222bdc59685cf02162b9c59181b115560b5c1858b050b2208a48df92cf21fe265c1d68ad5122a0c1c4e68333028e036c49b897900f908a60a28ae700362bdc00e8b11165a042c2e782d70b222b045918b2f06162c140d88aab14aa28644eb86010c12182c2bc857f01ea318c56a93cd04521d3c2a1422998724f3411489848af31efc29593530af211f42c181110072077474f8207041e1bc22bcd3530c461efc2bc827903d20a0c19a868f066115e63df857903e6081c3784623810e021429693530a561efc00e949503da37c45a092ff22724d622c8c14516462b9c00d8af7003a2c4459782d706162c140d88aab165a044c52f85910c023c4c6dd858326a601dc23e84f524451646182814516462b9c00d8af7003a2c44597830b160a3c3452f85cf1aae43fc4cb8ad518520fec86592a9075a18745ee8b411e250c2e302888d004d0b5e0d88aab165e006c57b8145003a2c442888ae716460f741f291db18762b543e680f502262c1423386050ade2f9448741b1965e051400d801d16222bdc59685cf0a2242244c58c9f06b22b040d883dd07ca2b5418683511e1a03d45828605265d06c65968b2f00362bdc0a2801d1622173c8448359158226145ff831902163e0c4078b050c021454789416b8caa196c311850a82172cb43ea8e9500822c4200dc10b15824d84085859701d204940b581b10ab21efc2928b4f003506c6085812502d603a42cb81b10f7e0c2463c87cf00fa132c16b832106710b5e108825b0b6601a20d8c0e90b2e2d1c8288b4f042201f4216844b267a01a20b5c597002a005c1858527169a4ddc63c821509962d42092c0e90b2e01242d98d99263a06c40b582d7024a26a4185845120a251ac19a42d78a4216446c0416ba63a165c6cc81b1169a4a6c092410b8b2e05143e7810b169a05ac55580e9060a26d42ac85250036083c5a786f082d7042c76e859702d622c4582416b97962cbc2af831902162d342cb87cf1dba306c6ac8b2d162218140b5899718523a3c385890905ae1ba49df416b98362cbc0a2890f2849042e5e585970f9e05ac33d89b515561ba4597826d02162b524dac0e92651042e0a285970f9e05ac33b86e9061a042c16b416b9dba20d45e581450b2e1f3c3788d01165e2cb47f38b1b136a2c146b9816a936b044c656416b936a1804302816a936b2b9c59184670d6a2b541f290ff136a172ca388b10936b145c32e8027069a26641788c9f1ad215bc4da8a1a9a032cbc596814516462c6c32e850d0f7e148429385230a4a152c5828b1108aa006c5a7860500ca2dd41198aab06a65374087884302da24da484c145229a1bc45e4882f165e2cb42cb8ae7164635645a68b1111622c1423386050a2e24243df8525003604bc11983dd06a6009c07a8fcf133124262a985cb21fe35cc42148b18a424a2c78948959fce0dfc88b870085af0c340a28dad05ad137668081f282d705ac588410b802a042c8a242d780fa0a0c9ac87030eea41d47d441e3986e0f2c4948e0f0fed05160a288ff17fe2f24a6a8b2f22fa2c14343812714aa28642cc8835165a3a544588af725ba31344dc90b715260b5c0f18b110c0a173c01383ed09b90b5e481898b1636526c04c890910aa23fc5ff8a551432275c56a92e707ca0ec472785d70c1e217c430886b112a0b5c0e3841891631664458927f155522c6883814511fe326ca6a8b2f22fa2c1449180e900922c449508140828b2f24a6a8b2f22fa2c144588aab0b3220d44dc87cf216e2cb474a8b1b0d5e01240a2892301d226a498e8d9916220c1499480f50c9641440fa89710aba0eb43a084371fce35d47ba414591622aac2cc90b7009226e458d8bc9106a2cb457394d522fa2c1457b92dd088634a429e85cf018a2c440a2814103c6073c0e692fd024a005418589a6a54303d44d848b1916226e458d48b191622bdc93fd107267d22c6458917d160a143c5e4853924fe20d4596527f8a6a0c64a6a8b2f0b9e2c442cc81e3216e4efa8fac4ef177d16462c891e198f2192c6cc517d8b2242dc549945d1943044c65087bf196a4d4a650c5911e262d5465089ff22f932862c88b5508f23c4c0e092a917760c3c1888ca0a2fb49fc2bd8d8492cf07044b3511d8b261f3a7bacf750ce90a8637182a0a2170fa455851078b2e42da150d03d19c60a8410e45fb861217ea833c9030a79341e0c982a7065e0f4a613c40100712f8e41a89f696ef0b3c12545798f7e07cc33c9358884702ec2118b770af252b49b04bbd822218842c14b778846145405d8a9b158252b4822451581764d4c3df851519860122211cb770d0e02ec3bb8bbd17c6012428a842297c71644290852b26a61efc3e680f1198620d441794fa977b02ec2c88c0d16ee4d4c2958521017616449d087770d0e1f34078882f06b245b25bbc0bb26a61efc2bc92f51552330c6ad45798176012428a91090176012482285158b2214842968be2827325dc9b2411da6a62ef42b890b681e31ba495040bb8b1a1f3c08e861d0c4200e42bc858d26a61efc05d86e30dd21bac1188353181a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb361668b348a63442c54d451380364b821a0c0c501ea0502090c34102410646a0c934d0ad233c407f8a6c827b20bc472813d02d73d142028c42827b24b4472882f00223cd4394871f1e4e283c0e78599009206440b5861f256a189440d819505961c2409e867d0955037e06f8531060a144c5e58a0e8ae717d469345319e5a14c42b98a0e92cb083c7e48e6925f6092a496c82f11ca10041ff8c42924f083c0f948e5905e208440f88c78ede4ad2395ca031b5a01f22b9cbcb01bd14c606f87c11e5a1cac3948eb922722fac97c9145017a15cc03e8f19086614c420188e501ed14c6142800f0eda1c2206fcf350e5214c4183913d1e32231c68b8eb90666037c2b948c78a620c1c79687291e32283a3c1c605240514c62988f3501d617d42c9855d0d5319dc3e745318e4e00448d88f350e3e1c2c46383051c6a1e0c35786e928da487c298864126a21aa42e78bd68f07144c3e7921f0b321e0a463c72700223cd4394871f0e163ae489c913b118e24265968b3516122c9c58a803f15d5231e796906f0f9e166489d8d6f17d61e0c2b9914501be03d419983ad249a262c64f8f47118e51e48168a98918f4db44d88b0320e62c123c1d06f236238d4a368fd70a62173c95d86a996222a345678743124d190695d8af48a6332aca2f84b38e86518a0f7cd8b164d03867da80e083c3129c870417d847624bc92a415f93fe04bc03e40e19f5a01f2008c727008201e432b872b1e6a1c7c385937d033a00440f7817d0a462e44a1486a909661bcc01c82af01c22ab45988a1d1666276c52c8ad7164a2c1c5748a7b14761d0c23386bb1316261464f8d6917fe146c6018699191e398481781e10f050386395937d02fa1c9c2598f3500f214c4463807d02be038460b8f4b0c820f546fa48c78e564df40be852328521bcc01c84b31e6a06740088b91005224240f588c6921332440be48c7808e33141878eae8de74df481144b38e5601e40be85310a46280c25946a98e162cb45958b2315aa3c2c9c244b3942e01f20bec19d002200a438f817d165624b41bd8a931af22d2a0bec19d0082004439380790e1605f437942d9a00e0b64725417d83de067402080110e4e1c7c03c86571e6a05cc0be8ad315ea2c9c5948b0309664b5c3698a91226e1382259c9d314a228544ba897318522ffc18a86a882fb010432b870b0d7212cc0be91b9140912ce0208adb270a2cd20bec6b9096605f43e2897317fe22da259d103131505f63a186b902e61c2c3f384b3137628e456587c5128625ec4b98d8b12be2ffc3bf878102fa2032259c70b0fca1d0c35c8dc5118e12cc3bf910312b9231e3a186b902e61c2c484890f118e3964805490f9386311465887c4918f218446387c492131d0c35c81730e16271c52288611692231e4bd897312be2ffc3bf90071016368c40646f396622ccc56b91f116491aa680389431b8a372c7768e1e8cf3057c03e4657918e287c56c41ef833a1cac9be80411e6a1ca4393871f0a521854a1485c3030a195a008c19d03de19e425386f90d5200443798529142e3a0467f46f3802208fc37946a98cf2129c0ce872b26fa010479a87290e4e1c7c0e5861b0caf142c32b467983de1c9c38f8041033a1cac9be80791e6a288c33c86a90e12358437986170b8a061435684e70caf20ec32b46f380324852354c1ef0ed24b1c008467984fe17ba2c8c591002107be395937d00f23cd40f78523285214c403e815f01c2171c853900123463a743de45318a4612a42278cbe83df1c7c020819d0e564df403c8f3503de01f42978d3109523d5c30086150b8e23943b581890cf211742988d4f24021a9c75e93790d5e418c998467993463a74354453180f212a42f780411e6a117421485311a1219e45998ad715f22c1c5618e75174919e6156867913dd14c603c80410e4e1c2c18b8b3d0de62cc20f7c72b26fa14c4a148f3502be06742e386f902be4df429885c30c3607ba379caad16662b5c56183ef076a0b920f7c0390a623ed43e08e8128350676395937d1e6a067400a80170a62057c2e194291a4e185430d801d0db61ef20cec72b26fa067403e852f1a6212a47ab8d27003a1b6c15685ee833b1ca40ce81ef0612083c89c419d8e564df403c8f350e5237840ad8e4d003a1b6c0ce87c10b7e24243b4922f0de507be395937d03de148c294801d0db6243c2e286f90a31243e30d86170b7224260078591a43217ba0f7c72b26fa3cd42e385c32852468c37c861500723eb40f7801d17221a6a0f7c019047e07ba03cc079121216f203cc0790b223cd40b080410e564df430d86170072259425482d721664d0403c861b0c2e3cd40b0872b26fa00e44b284a905ae42cc2c887270c02243c9ba4965923e4c1c2e3491f9b6e49a45df490f8e1612a437e82d707560ea41ee850892133cd40b0872b0a46179c458c5c709521a3e16b87c08c472b140c5c365166101e679a8161031624dc0cb85c5094e0104393871f0e563e1c03c87291076142ca48418b9e6a058460c82d70e562e840c5807d00ae0654298891e8b233cd40b0872b0e5244f431189370dfa16442e48c190a6201f22c8cf3502c21ca489e8937060e23e473685910071188e76394ce8b230c1c98787c083172e8498784a70b92062c0b480691ba201f218ac50f18990b5e18983148453065470785e901c6) (q (ReplayFast.packedGroup 6 0x20cc8e943e187c200b22a2cab3105a3d9a0e2c545150a51640168d89105e2b6c42185931baa2b5456983050f9e18bc5648f6b159e00fc0e28acc82d705ac4724843a9861516421802d0dd23a242a280e3089e0a6433f4545805a139433f85450f81210e5598833236d18c61b38ab2805b18c401688429997148c7a58d590bbe500a421c6310b2616bc569884315b218c465fcc1b04a518c600e863115b62b4c5678acb15a22b2465f8acd0b1a16bc4218c0d15b120b641994c08c6300745678ad115a62b24318882d15b2209c5e58a6b1996172c3fb912310e1332e565851119d61c2c6628407271520b6565851115a240fc2e7916e8c632b4400e8acf1596002c56c85cf0e6220b456484430a222b4c67585390e1623fc64d88d117721d5c300881f0b4a410424893490c6132fe302865d0d6a2e5c6de85cf0e8632fc56c4b918dd21a02419cad3179620cc60d8ad8906718f42cc8e8910851fd600e8ad30fea209c71c86668feb2b3c0058ad515b64e4c4198acd007e2b223d1c50b010a13a49e044b7896e1cc656c8657008227ea25bc4b715b620ac66544b78fea3ab42f187fd0f462a7425b8ad10e62405225bcead0bc61fd48778ad7029a1ff43d18a9d296a12845118acd15962e4425b8de100b11e8e18c8e130f451fd66f88ad7106a306c3fa932a9be337c43968b7306e22a747b88a03297d37c65598df106ca2b5a6f8cb73106a399c3fa8193153a37c44728adb1d5a0db47268a85257a00726f8c409008227ec56c8ccb998a2acc3fa8e96896f37c45c887b1199612da6f8cb910b961f7c4dd8a390f661ec43e2897512663784a0586730cde1c2c14a87370fb243ec56d4de188862b22657c7b30f6204c625b813097231b2c56447a3a2523ab42f187db21de32bc56b414d8fb63ab489485230bd22e443fe87f7029a1e8c80a8451287e341c31f90928f4717a43fb897d0a461e8c9de84a1195f0dc465747a38bd2148c88a90930c7e1e8a657d4b5153905362f48523215232bc94585950c9a05342e14b9196e62e44a5f4dbb8db64f0c6f64da38d8e1c440fd8f428c674d4c52f8c17046e3d720edc1f51a2e076c99440738a221f542d385a51f5e054c03984928c6318c431991b49aaf4814107817090db4ecc3bd886c9a4f34044368d0f87da387a680c74b261933fe50f903f0fc9000e6028003219133164158cc382d63d1495a8820997f002c56a4cb1957a1b145604cab8c0a43fa0abc03b02ae030a621c5950aae200c06e4c178b1e3c4a5f0c24117bb05c43e04bd78cba21d25b4c7d316d12e9640092ce8323157c0c844d58cba13520a6c5e9029905fe020817e96a34d4c8ca4b4f82e2349a040c7c301012d3632e8be08ae705c42b940f1803203c25a4c7db25b1191e2948646968314a47774b3ba06e2cea59ec30f1985286e9a993c6924f0c244934a03860a48ea4ffc52b2531232629788c88a4f0c3485943118ece1c020b8c5250621038e187817080fb038c03e415d82ba01f20abc15700f9058e0b1807c8233046403e40d981b201f206ec0dd00f9036e06d807c82d305a403e40bf817e01f205ac0b500f902de05b807c8623149c03e40b3816601f20b8c31100f902f605e807c813b027403e4017802e05c20b6c01702d9005600a8170934700540b6411f802a047a46ec5151a9d1f1e5378a73219629f23ccca8d0b9e2a2228ad3530f7e23741a981ed06a24ba428a852d9e6a4d6228ac7bf11ba0d44296835326a64ba429594950a4201944d183310a2a2f0c229920f0d0a1e643e349a38f7e23741a9935306a24ba41fe852d0a5652540f6824103260cd41ea87df0c4a4d6246ec8dd26a614840898bef022625e61be8d0e91bb4d4c290811317de14548e648b784125082354d1b1166a536c166880c8c4b1c9c79a829916620dec1be836506e22a5c53e8ac5155e0394815443f8a22173421f8ddc85330044393871f0e16037c03084e50c4a1aa414c8b27162a2bec5848b3529b618148868999193e237214cc6e9229a46c43748e391d120a6457b8af527562bc214cc8b7053227bc53f8a6d14ee00fc5394299916e35bc47085cf12f21f94558898b12060a624bcc5cf0c0a34f45c680d11ebe202a45bcaa315fe2c2c4bc8a708d5301844178e388c4b0184374913a89cb01842c98e88827b1aec7fa40618e3e1c9c3948f35027a1894030867d00221c2c83784e50d522c9ca6d88b71b3e3aea354c71f0e523cd4008813d0c4a018427287270cfa46c406f870b0d524cc44d1860513532a941368ace93474e1c275899718524932275c80b1c9e4cda272c5930bea0c346b98dad0a42149c03e81851346194c28584e509d62efa4d1c283061a268c0c48159074618d493491f4934736dc48f84ef20e906160c78185126d1aa629085890d52281a030c72701be3b8c33e801101be1c7c385806115562a945548f5f15022a848c68fbb131925e60688d3c80c319f43938011027a46c438f870b20de25e457b8af500c22a224bcc71f20de012433e86250e4e004409e91b101be3cd438589a312f246344c58985193e2ffc4d4826d13de1d0c030910d150a2a2c28a8d7293df006c53c49a994ee16640e78fc502864a8458149a38e161c7c3938011027a19f483791b101a234f44bccb11151a0184587481b818a432233ec13d01be4ff2312c0df28a9) (ReplayFast.packedGroup 6 0x4524581859914e2164c577804115fe2b7c40082c1105e199c584800b279e101c5828cdb19aa1c2c4f24667a0062ae401691491606173c8358cdb1c720d9c545416b905e05aa07dc82f02d6166441780fb1c72283a271c5cf18710d6e004866681f71664a18858d125a00b4400859305821664417804106b6002c07d865d177230145fa84e3156e2aec56284432451138e2c685930b320d6c41780fb0cba20041608e6d09c52fd65708ab50fba45625dcc80105822ee207dc801058201045728af514ee110c07d8bb9921a138e5dc860103210d6e2cc84e306b503ee57a8c05255a03ec2e58641234e2aa2271c0410b1a16642c98801058224b40168d33105e3f6432e8e750322180427182fb198224cc48b8bf513f61f7440e8a4915c22bc43a08d22998324b40168041105e16342c9859910020b046998fd91cea138c0c88601127e3304690928689c7197455b8ab5157629a422184670fba15ac27188e9127e1214245928702561de482944e3888619744998c05122e33d49568dfb09c62b1273ac65d0b262434488893311da2eac7368ab7156a110c2339287090a1de43374e6d921a24b401688010b1a164c160859900820bec48b87dd1cfd34ce8d58b23158234cc32e82fb294134ce9dc8b04847f34cc7368087010608fc3de90d308523c3a736cf091a6538a62e790d491273bec5408f8b100245b46508bb080a34efc0168ee31c521c34485802d277e38a41368aa315021b2451889f50fb626144c88bff118221548039387215e0f941708d0f0e9210644358b631efe05d444988ab07120e2c0e3805122a539863718c689cb30c346b990f102e2450414189d120ea00e495f8d849c9734bc6cfcd9f2219309e61388209c3f145c30380fd0ad1000e2e780029beb02f405b81409be3188473d4de18d2e0af4349439987323562698c8311c0a4ad440e49c98a22110c4e444f389e613b42e04b5786961ab23c9cb570b0215f4088879296af2d5c9a9410d88ee11e40864b5382262d4c91c8d2788ee038a67fc4371d21026e307809a99f320e476e40b9817206dc4d140b9817206dc0b64c7f90be01ec0ff867497b331fc3a690c497973a8c1a74ad98dba00a2438c58f16a918c63a68bf68a9316542ae431f8c160fb4407417d8cba24cc6148917189e0c7c3f341018776432a016c02d17962acc080858d216e32849fa41018a922b2c5648bcb25be2f64559863115aa040401684b702fa2f244388ad108861b1c80e8c0705e207d415087c12092516a438c4b702fa2f245358cf915b24fdc438417d896e15245658ac917964b7c559863115aa0404016883515b237ac56886db229a29ac023817d284d33e62a48acb15924b7c3188ad5020200b46f58e2715a12f660168bd929aa2b6a5ecc02d17b22b4436d8cff159e33e489d8acc99ff2f64568802d0db62f2c3238ab299f300b45ec8ad10db615245658bcb1566453453587b70f620404302941f15b22e34405874118d2509a323c6470022038409b868097b320042a48acb1592110c0168bcb156619a415087b70c620404a2d85391206262c67f926315b10a8637187ad229a0c3c182804705412f2e0168bcb0dc653025e5d14d236d18c66b3802c8a93152454e863128912a162c98bd88f370a848388fac8c631524016910728b5152601685490c62441c09246318a922acc318879b150918c653586310a9315245e5854b1a9d2f2e016882d0a92164c994830506660a9c85b8d4704360064421904308a920b618291071dba26d48288049054e16cc034883525fd152641685971dba03a42ae85490ab120b6016882d0b1227ae42181711a9d210e182824119f120b601687cd105a353c2a4c30502e2152419993290fe6082c8ea482d860a44b42a98d2702e1040601685cb02022b2c2c9882d10860c144f58bcb0aa615740b880e91a4f2f8467cc34f17b6312e0de811e97972f2c01681011596164c41688430f9a20d43e786db060a42dc542845525fe41449f04bcb82022b2c4168843060a36b24f5c101159620b442188e5860a2cfa421ca9d28920404565802d220e474a419ca1700f920b6559802d02022b2c2c990b729811fd62cb85fe8f3700b488391b687c3079c10c4101805a0f84080858d0b9627ac56c85cf159e14a430a857d08ee4f746a64101805a0f842e58101216e1b8c95e85990c7e20d40238ad922c6173c5678ee51a6215169ee87c082032b240168d67150a1e6c08089b927c104065428acd0a6a4b7c0168d6715aa12dc4dd8a3913fa2b442218545106a20bc56c8adb0bb2175c81f8d530c5e21444af8da30cde51d4430885f0e962d8c83d860f1a1e040467c899c8c5f26344cd949b1a4d15165428bc927c10f8601683e10dc6516a1f0ca9d229a51220e2c60d189500b656481c5003a2b3c565802d15a60f8456a85450b9e2b6441987f48a8b0f8456a8ac9038a00745678acb005a2b4c317882d0a8a0eb48658ad910674f3c41a8adb0f9a00fc2c68acc8a8b1514317830507c22b5456481c5003a2b3c0168ad31a2e30741078a85228a0de45358bcb02262b6c01f8acc905b00b44168adb105e2f2c71c93f4905b26145ff8545096e0f8456a81c5003a2b3c0168ad30e863c6c4068acd07ba163432c8e8927e918be25b81c5159600745678511005a2a743fa8ad919da262c4818cfb14d6))) (q (q (ReplayFast.packedGroup 6 0x1d043bb8aed15321b543868d251d9a2ac4183872b05060b846ce83ad1a832ee471e421d8cd21ddc576808915fa16f424c821d162d115e3bb8aed15321b543868d250fbe19a47f38d4515fa16f44f292c108ae2c5c9fd8701085a173c3b48c6322e600e478f8b0b022235026a2cd9f050605c46a24d9f8cd23f9c38391170a4a351663193fc9a6710dc3348aed050228cc3a0876b21222ca2692c7df0cd22bb43d88a1f236216f429185df2852356404484371fce2c2c337947f126200e45e9828114661d043b58d21a50e2ca267ac3070e5639a46598cdb8372268a659c3070e5632b61418b81126d30fe1d683c7281e3672613c7030e0e13c42554c1181f632fc8d84be5861a35cc6d6817122820a0c9ac84ab16ea2ee25e3ce9f0ee908162e7860504092ef66cf878492d725ac00e4bb987460fec1fc8038974b23e401c4ba3810e020c31a4b698b7a46c207ec0fd01f22d9238ec71d1f8d2d7e56f8b0915de37ac5804a5781b6030a528c07d066526261b38ac6930f343c5f28f628ce724cc60289870ce50d764f78aab06ba2b024b2cb5f13250e662c983990f9d235ea6d8b268a57163429591610b0218849cc4893818a1eba10fcd4d27ba17ec2548477043e24023d7c3ad0f5d1e663aa87028d3b19a43e18ea50d6643aa2fec5fd11f2170c2e384ef007117f60b38ba28beb3c2c6a2457b8f7e154a2bcc297042e30fc2ac8333089e4f7214bc335052e0ce2296c0d70002453a281cc910b7912ce6db8e6916b6059c91a42ad855a45ac3d44297852e4f72176ce0f079e17f47078c33042e0bb419b93dd05df113c34242ed9c1e085c2fe8c330aa21a12145c0670e763492126d2b5184d08762e78dea8113148412b858d0112317c10e863b0be217d45e3922b084a405c2ac421d8112148412b912d20020874214845500ca295ca008cad1a82497484b821d0112317c07d93fd225a10a441a824d0a4216349c0424d912600b210ec257011240048968fe718be20d4290858d22c21604126861d0c4201940318039238e1cfc22a8019043a1f3c023828b046e09744c482c70e090a2e92d86f0849b17fc52b8a1a8113163404487cc8487471c9cc84550ab102262c6852124ee095c023808922c2160430e86210c764a2c01c9001238e0c143e7824d0de2090ca15892d0d59093611b9253058a0974108820700d2112c08c40898b1a1f3c2c6852104ae011c145928b0ab2154c8e280891be2093417786f0849b0c149ed8bc1046e08cc99340899ab217c48d2858d0a4249dc8e280fb008e4724042808305de1bc423e82110032093412e877505da022438242ef8a424a9a145c52104ae03ec80b842900ce17c4262900100fa0a2c30e86210af611f4a2586e305de318c20492d2851716342909277178e45dc83442578b1a095c3e6828b0a4231e494d80e90c9618ec2f892b7202e48aa145c257194e1abc2c687cd106a006c07d828b1d1226e49a8804919660074281802d0a5a38d4a3682990af2304434e820f042e19ec6ff8069093e10d422e84b3243e50ec4cc89971ad230a446b869929160ec42b190cb1db21e6234ec2570b1a1f3441a828b1d1226e49a8801d0092140c07d852d1c6a51b490f82990d3a15e4198868527ba4cec5ae842927f6458430e87748d3b0eb41ec82171e660a7499d87050e82158c3cc8361177115e63df852b26a6083c19892ff1fa914b60898c3b14be34149164503937216347448ca701f6501c18387c126a6083c14189651d3e14b43ba428b84ae0a2c2818ca1194e163407d81390ed61da434e8bbd007104e66319353050604e47344503851616f412b8307194e1abc2c687cd106a006c09380fb0de208f431994fb13ca4c241f485030af22c64a5b8b69075a19067c78f3a8af316f4653801b067e1c343208a3f0c0215e463149e5a3622cd45908b2902122c5c32e85cf19710a2e12b8ca70d5e16343e68835003603ec016865719b61bc400e823d0c6653ec17d828b166a2c845768b29162e1c344f2428b805a03ec66d858d04ae1f3441a8ca70de218cca7d82fb047a007432b86af0036049c98483e50a060ec467a8b690e862c6450a89d314a22c3c46b864108861c34330865f130a2e947ba8bff11820a2a319cb3d0c65140e41a858d0abe2c7c2818b1499eb0f941d88b690e862c64320916899b7329c07d86e3194251b4653858d0f9a03ec6508e350dc620d432b802d0d5e006c093855f19b62af455a8a831c7e28d44fc8ac5156e0b84975870d088636744c5898513221d243a589351182215433784190f7205d41c44cdb86c22a3c54389af145a27c454b8a891b9a4bac94984432202459c4c581a70e921d2c49a8b630c22489433742578b1a303412b4cc1906a00aa659c58d01f633048d84257996603ec89d8cdb0dc645b42c687cd08460d64a7d8df1022621c460b8c1100ee187412b803906aa2eec846489384da224a66dd13b19661bc4650945499ab064c1d34cc18c2a4d0c2ef801c9967163474480490846317c608811328a93046659857e97eb1d1ca6c4bb99576173c55b492d85a64e3246bcb0f09c62bd2417c81f103a0ffc95a4407903a3d3495a40fb905e1f34a6a80fa82d71f044d39049016e492c8a140fb8b1a166407d8a7102d62ae4203835d1545199e32e84431822235a203c58d01f624b40b59003005a) (ReplayFast.packedGroup 6 0xbd418c832906ea0ddc01081811d62212c4338863111e21fc457852d0a6e033448b88cb07ba0fc45128b17264a25f40718e2f21ce2ca21f8c3f107e635dc94248cba33e4b944658d768a3b30a43eb83b509e61fa451d84bb0782028c46188b305ea167486585d5232e270c502884b10ce218c43f88af06da147419483770a59147661487d7076a1fa42ea8a3b0976028c46182f50a3a2fb23b7c3710edd1f1e7bb919e856f1f5c1da82f507124d7c15b8f768edf1dbc1ee84f30ede0f7c5618c290fae0ed43e387e900822c4c2ea8a3b0976028c4ed8b2b0782219c457884b10fe432c8cb85cb118622cc17a836d06de29ec2968db9065227bc5f6c575122d1dbe61484f314761c2c461919f25ca09a40a387030eda1dbc01c836f262a489c53d4b658b9640048cb4a2b95ee1c3457947c786e230a451d870b10621d5c20387c693df010427983711626145c58349d595e6173c58649af8cba2c024b3ca1d13b62d923e3c4f311862b0c1ef8c71233d14762d0851d03ae4d7a279c0fb09e515d614a8ea90cd913ce13b89670f8e30a459081db14761c347368b2e84ef09dc3e38c29076a03ec58b90cb15f909de4b387c7185201040ed89ef0dc6275413b857517da13cc11a8ee48aeb26bc59044f38082076c84b86e31b2a1d5466784f324d63ec484a84a90ae927563e3804103b627bc37189d50f9d27be4b387c700822c846ca89331652007432e852313aa154c6b687ce93ab1f1c4ea49af94562cba4b3c9ef00821f1c4b389ae93ab165c4ea49678b32275213ec27d12cd27be4d787c718520ed407d8b172196164c57e49af8f8e3a2407d81da919701c40aa47c7918630a43eb82f51d1e0f94844870b233e4b9413488cb13de1f1c3cc89af15ea007432e8dbf15e126be17a8c2921123a3c38588c307ca467c13488cb0f8e0db4972817b0976374c0518d9b0b3a344c4d785da9b3730a48448e8f0e16230c1f2919f04d2232c4f7879925ca344c3eb82f506323b0c6e694569a2739b446547c798520ed429a836f21961f1c3cc801c8f8f30a41da87df1d8618f43e349ef919627bc31e9323172320e471c49ef86da0c645d88d9b151d232e614908911860f94972817b1d1e12ec8cf82f51ba6028c45987d7076a232c01080a110ce218c42f88af10fa22241b780d709c614dc0aa80711aee245a465c32906da0dbc01181d713de219c5b68d12814722cc61487d7076a0bd40478091014629041b88a591cea3a3c1f290891ce21c2c20c85cb14aa232c5b68bff149a37ec062832906da07d45c88a2c9ceb03ec5304e71814629041b88a5906da28b4736c6eb214937ee6fc8a45004e39345244dcd8cba36fe2d0891697e72fcc83e4dab92f623b47cc40a3985236ac29a88b30b9e2924051837114b200746e680d1145216646df8a4d1baa3a241364dbf985236fc31e92eb0289373629a801d00de01b4035804f009601341da82f506520dbc51485991a8e53c40fe8a2d05424482336c66d206901761828a5f00ba3c326cfcdad00f936562ef804103b6007413b86492579225e18685e526fa0f0c13d85b7094e225c1d54d71a1e200e22bcc011008215e45588ecd1bda084c9be4579934a085c9be454d8aa215342bc4d5786e22cca4d2c0111bd90bb66ab82ed134935163308d258602234a689c8a1040533763938be91e421fdc38d8cdc99eb212c431888f108a107c7f74cf3a85642841a84c278032309a59bcb3725cd32ae2638a75157a43445804ca995260de44f74c47a9021d3c1f58d7092cb1c5c4b2912a980f1f242638eeb0c0a2e0e19f8b14895f264c77c898511a2169c3868993130a2ffc4c589031016203c8238749034a2d8c4798b83095e10f42494b83988e14fc0508f5896d346c42de8656943f32a48c64a0b8b9e32aa3c1c7831b2926267388aee929b3b943e048978a4e0fec01c489395da2c2c594846717a6326c6898cf30ad51ebe29285570aa6039c5b991ee8e572da450f467d81d215e22ddd39d1705090e8658893219106fe2908589245616040df824283b704dc59781db043b164c2d741db826e2cbc41c87cd15fa04dc597800b166a20e45768a990b1a16641608a7f03b62ca400e86c313122c5c2e7836f15621f2c3728a53164204240fa865d180d076e09b8d67165d04de09b8599276904de9fe813703b62c8410e8a990cfa083c1849247066216ec074936c8b771a1400c8fd52676450497f413783b62c849fe867d0b761cac2de8ded1dca04dc2a245bb82e216ec92882170af21a14227807c8e572c5c0ed8b21043a46c49fe8a99166a2bf424c85cf0f9e1b6c9b68b290eee076c590821d166a2bb412b946d16160c14233914501ea15ac4868c05185225343d787e88cfb076c5908a990cfa26e49b64457889e1a3a1adc897038d087641a8e9906b5076e54c81db166a20d41c28a0a82d70c14421816a83b71ddc33487df15da2a6436a870d1a4a087422b8109005a3b34a3683b1204a2ac47ba874103b5115e2c9821d0eee2a643348ecd28da2ac43e786f1105a4db210ec77715da2a6436a870d1a4a19a422b8dcd043a2c2c6cf8d450fbe19a46ac93fd060e33d43958dad00ca018c141873f184d37363ef8aed15321b543bb86f1223a2bf42de89e49a8b1ddc5768a990daa1c346928769043a2c2c6a28d9f95fa16f48d491729a8b)) (q (ReplayFast.packedGroup 6 0x13c0258093009a166483b8a3d29e21c3436381f912c61e1a163c08f145a0a3452c86e306b228d485b823b257a166441c804719c60b1c92a43f3811e28b41468a590dc6035a163c2c71cc109364188d311c0a1d8c12643d782ba01a21c6c5cf1a5109be1da826e851b44d4146837d14510a36146837114610a360478a2d0c660c141c683b5011e0a3451643b5968e081c0b8438d811e28b4319830504de0a361468a4d1af2023c51686af0dba2fcc3e2428d948228f436587c5088636aa137c0e9168e0844924408f84de39d40478a5d00162954146806b00da0134037804b009e372c35e8743071a402c526895917fe120c5f18a38871b01ac036804d00de012c027828d1b96023c52e800b14aa1d0c35e900b12b22ffc4ae8d690cba31ac69a8221146a0e3466f80f714720f743ed880c811f0ed4522808f14aa01ac036804d00de012c027828d1b961af451e806b00da0134037804b009e372c2338091011a024c07d8a610e86402c5de895d149223ac00e8d59086e12221dac08f04ae0ed2047c06b00da0134037804b009e0a346e58091011e0db4518837906c228a451a8a3d0d8633e4520801d14920f5c865898b132223ac42a841907ba196424643d786c228d41bc8a2900d601b4026806f0096013c1468dcb049e0eb420883b11a2e28e41eb83fd14c20c2c52283f180ba079c52f43d7860e345c07b81e7048e021c1648bb8851b0a3413743b586f228a2146c28d06f21f3c2cc8a2886ef1c7c3cc428d849e0a341bd8a59106a498c5e48bb0851b2974137804d009e01ac036806f00960a34a7886af0122024c36f8a550e1a1e1c4ae895b11d630a40fc8377071b0db451841f9947a164c0fc437781f6028c3e987e7075a0de41b0890b145228d48a58a391a2e280c2818a4b01810bce14e8d2a856f20d4733428d8db609be1bd8a5884071f049a9843108f613b414f90e083b728348868a0883af1a743628b2e834b1afc3e2419d83ea4aca0bfc27b075105f6254897d273a4df2096c97b1a29028e0ed80a30dd204b441c817d156238b406f89b920ed05f605181db0dd20dbca02412d814638e40ed40d7906a1f2a051c0d714fe076c05182a12745035e0ed80a3014b166485b40a3814a2c2c2c680a3165e035c3e640a583b6395c5948aed014a2bf400e8499162e2c8459780d7025a2cd4660838517922b6c5588a7f1d9605560688666825b173c386907881af2c845768b290d6a029400e8afd106a2792056c67f0d02114410482130ae601a2052c5930f9e362441a8b35014a035c6088b2f15da076c35786e90dc62c840448b290cba1c34585947b015a2ac40aa898b025a24d46208a7f189e0bc407483d682ab035c597870d03b61f9c97583ad15b63e3c1838dad14a104b606b81db0dd202245858aed014a2cbc6c48835166a2c843868c110d5e51ec3718b29015a2ac432e898506c6224c56340d78b26028a056c65d08ce076c12789e3144a20d459a817d16d60eec49f898b290e31bc49a8c41088219bc17982f908761e82052c0a5164206740ed85df1bda08241098b4e814b356429185df0b2619a47f3942928e63ec4511800f161634cc385914102fd028e87981da80e31dbc03884f31aad01c66148a3b0fae0ed43f484bb014a0a54011812d0146230c17a83e5233e4b940eb817b10ce252c05689170b4201c2056c295226101c60528c2914760a543eb83b50fd212ec051802310ce22bc425888f11860bd47be80ad02aa01c40d287c6814b22cc17a83b50652008409680a318521f5c51d87e90976060405286691f9a0dc417a88c31852374c3b784f307ca2cca063c1190185029645982f5076a0ca461487d70fd2060401080c70a6e02948148c290fae0ed43f48a3b09761dbc05188c305ea21e443f8889109610741468dd316420e341f985a102a9031e45982f5076a0ca461487d70fd2060451d84bb004213cc051891701ae0ddc0638a1d163a41ec13740d78fae0bd448b8c29147622cc1da83290fd2060425d8203004204b43b784f30146230c18c82b7163a28445908fcd06ea4e7c1468dd31d62478c1c68b190142199433188471092223c43f88af07e2432c06b42b798521f5c1da87e9030228ec25d80210146230c17a841d0826212c433888f10fe22bc2968f7d0b9e232a101c12d09e60dc4595412d8ede13cc05188c3116630a43eb83b505ea28ec3f483c10976080c29a851d0b3a175415b832900420314430884b10ce21fc457852d06ee04b450e8b3316ca2ba458385171aa63e4c88242b78a3a230c61483b50fae0f043f48a3b0976028c2ea802310ce22bc15b85a111420bd448b836d0cd914762ba8319185213cc51d870b0e1a1f5c1da87e9040614d425d83c1014622cc17a89db16262c7475e8ad90d0207d419481810bb5080e61480a309e622b44ed876f15f221bc45488890fae022c599851d076a1fa451d88c311660bd41b68203065214dc06688cb122e0fc41c448ad8a3a15d66148a3b0e1a1f5c1e083b50fd2230c4f7836d040605ec9af82b703ae431c4564203804630a451d870d0fae0ed43f484bb0782028c46182f51096219c2ba888f114222bc48b8203056e02b40eb9422919730a43eb808b076a1fa451d88c305ea14dc066891702aa069446549ef98521f5c1da876f0fd2172c51d84bb0e160f0405188c31166) (ReplayFast.packedGroup 6 0x12c2ed40078052001a41fc029108120f60148844904f00a441f47d18052012c5b145438052012c2a147c7809600a443547b78052012c42647a58052012c43240758052012c03a47a18096212a02ac04b00a91e7602588628f33012c430476f8096217a3b1c02910791cc60258bac8d9b1d6470b469d95222a3c19f8a928d17012c01487d31ec218142e7910d101e411c18f884d11ee1a2c64e8fc70e3a243421e89e88d17012c014865d0c0a173c3e9868b08d225942498ef90b4a1c64489898f299119b63618c8e8ccf13dc31a46138d9a3c5454745a1a282130461342d58f3a0b522c0c35318960d3a203c757080d15d68e290008ae72f6c07b8bc9189514dea048ad68a5b2ccc56b8b25163a2b0c32e8c6c895f39f491a441188221cc2243d3dd090d127605c8580893348ec034448781b60cca21dc9fb0fd1107658885cf15ed076e3e98f6e806f012c01485cf0a221f4c38684ae80671874310803880631ca424f9038805300cc50e841d005200cc50e803113da0dec1b889f113ea00d6182826e806300cc24e40298066287421d848703b627c45028033143a00a450a897b12e623b464d90e9140200c450886dd16a61072018c033143a00c401b8034890f00cc50e8487143240c4500448783b627c40198a1d005228543708a010f8a1b2c508837106ca27d46bc89f883b700cc1bd8a1c806b1b2c7ad4033940200d44f6803300522854883804913e20db44fa8923024a16cc98e882d021e02e49328cb2806b00cc0148a150b2642dc0ed4033806628240188037140a00d44f684991422110c243891111da122c36786c713e218f450c44998052285401a89b913d900d60148a15024e011c01a86db1c4e20e41bc836f13e20a944fa40359422281422180331412143c0148a15006200dc6b38a190d8e122c4738c9b1ff900ce01a89ed03b600a450a8033257900d66c080339072163401a89f104ae00ca01ac029216e2852014c499006a3704014865d0a5a2842014d3910a5a28444a288ef0052282424c8035006200dc5008c251eb62812296c0350052282424c8d8113da38e40ed44998932287224ec37d1439126620e8029141210ec24e843b0052282424c84f98c3a305a24cc029141210ec2c78df1093112769a98b3d06f627c224cc0291412044c01c84990cb22cea24ccc6114be127221dc37d13d910761b289f8825b2eac0964035883a27d401a8a1d005228241be837b06ca27b44f8863313f1107601a8371143900d601a8a1101f6289441c8a19067e20d4510413797020a0c9a54035806a04dc21d89f4806b04dc4f88035006e1074510800b104e337c50c8a2513fa1d0c35e8da50905107620e80fb1449107609b89f10052282401a80370fa620e450c87430d7a1a645d5899b101a0de41b083dd13da19644fc41db86f227c209bc02914121a1c374813713ea35e43094137805228243748ca706de27b2014c029144a03ec296403386f227b2014c41d005200cc50e86b90d821acc50c89f114221c7c29b4033806e04dc5068517006618142b78c9f1332157c0ed8137083a00a434387410e8628642448a110d6a2802244c8390532373c3d2850722221c0220ec137141a145c0148687006a00c40198037083a287424c856f122223b45d58c6f0d3228443a082990cfe10dc07d8a250e86286441c87a509f21224500441d826e283428b841c826f04dc296ca1d0a5a280229bce77093914b601a8033006e1afc3e2897b12e62eac64d86970f6e2f5224ec37113e904de0208a2500521a1c01a8031006e00746ac8437026e28643a1849d0d322514477848b1401147600e8593106a25aa24ec6bb140104de852801c80531a1c01a80370d5e00a450e813714221974637893f128a24cc46c8487140a12744438a0c893b00a450e8037006a1abc09b8a1118de251446c80330a2e15bc24cc605091b03ec0514137805228743728a190dd21abc01a8033006e03ec09b87430d32251446c8487140a3dac50685170c0a15ba243c55f21d110ee1b689f080531a1c3e18029141a145c357841d9afe3ff21b9cd05081a0b4c1b944139dca19e4061441193f61f7458a43f3850609ec0b18159093e01a2163c083010a2ee47b6428d9622002c58941f98b9e3b6a049d1a513c102468bd8b08811f1a949f292b913c101ae0358ac4811b01bc5b689d480df12744c9406d8d0610a45e1406b9aa22af2027c5d71d81013698480a2809728f40488a49051a29640fc801d1ab210dc2c983f3148a01ac036804d00de012c0278dcb011e28b4046809308ce121c47489331d121f3ca78865d1ad902462088a5d00d601b4026806f0096013c0fc8dcb07e629141468a59011e28b407d8a610c0a02442c98a41147a173c01f8b9714aa2e445264091851a296407d8a61058e0a3452c808f145a1abc3758090858f0a3452c80fb14c2104452e806b00da0134037804b009e07e46e5808f145a3a243e894f110720b1a048ca5507e62914035806d009a01bc025804f03f2372c04880931bc510461468a590822498c518441186de28a41468c1b14b10fce1f9828d14b201ac036804d00de012c02781f91b96023c51680fb106a20e42c68a6114ba2954744833f29e10fce1468c5f14b10b1e19f8a5483f30a3452c808f145a0b1c5188d6714aa1b8c3e783f314ba0244037806d00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x88407a904e867b484449f833d18dd13768c5877919ed0f563df928708ce1d04637870304421372163cecb1d5a2b6a15bc0c523fd0a36600835283f322142a140d781f601863e180d7151a3b3c0fc8b1100c20874578406183f22c446b38b0f10722f2406b8ae107aa0184586853528861f34182858d1ade31f20fcc2b7051a07e215bc3d500c22c3438688e0851b0a343bb83d5058e028c06b8061161a0adc58a833f1352123458741f98eee0f54163802d0e56028c06b8061161a2bc44d48ae1088607e45398bc9106a2c541d88f7513ce218a470c2b716290b663a582d887ab035c5468ed9075a0b1c06b806114960f544d688e101ee0a9c04b4a4b81ae2a3460d9440935b0b1c68283ad01ae01841ea92ff060a23844f98d07054e269c04b801917b612ac49689ad10721f342c68572935b018439f870491c3035c5469329018a0de453980e910c518be41c8d67043a2f2452942c78c5e018406b8307161a330458a872b151a23842c987cd0f9e20e43578b110e1a0b84520899506662f341639118932b0eb41e3940f1c65238603080d7060e330458a872b151a2c3407783ad078e23844d38a17050614cc5c0858d0e821f343e788390d5e513c58848e180c2035c07783c7075a3304062832f10c6450c824868e90c72bc40308b0d162a1cac5e488391622095c3868ae11ade1f9c2219067131503be1838333066227cc5e682c701de061c4d1816d01b51f0e06b8a8d00c22c343678ae08e57028c8d88cc11d5918be06b8ed0891b20b409242c38e921f42146ca7303f326b406bc28d0dc6035c0fc428d961e0a3460681f8851b2b843e181f9051a1f7c4ca8af100c203ec2c680a315fe1d0c43141f9962a01845868a4b16221c344ca82c301f61234587872b01462bc42ec85d71396238485b858d15fe35bc57080470d8e354c31788511e8607d481e81f8949712346b38b0e891b03ec0518b1500c22c3419f848c932b018458680fb0b26028c6c48839106a265458842c385862bc47368a4b05862bc40308b0d162203ec2c98835132a028a526c3bf0f31292e1618d8915e10b0e1618a730b3230341618a730c7a2c4407d80a30b3201845868995962a0cfc85b8b0e91c318f458880fb014616640308b0d179242dc41a8b83161d0b0e1b78aa50586498c58a42c385862b8235ecc9f173630ea161c2c3091b395c5884473a3822032161c2c30fbe018458680fb0b1a46c48b98afe8587018458690f3216e2c4468d8b0e84cf0fd48024263885e11ca078cbef274d037e0788263008e26e406f8e2c80c30184246422585ae2f72030ca4b00c220e458840618586099c5468a4d162a20048d889cb0eee0b844ca88e1161e1af41b0836d15762a945708257147a2bfc5788d6f1bb6354c6da80610c1e0894241880d005a290e1ee8e3b27f231d2112c4671332265c4818d691852068496286990ede08943e3499585861d0c4dc8b0e91c326e4161c2671e8d0a960308be484cf23840788a43154a085467780471846098e10a86e904c6099c16182a5221e345c4ca4a4399de48f2470c6e9148629cc5288d7911c129465218eda949b20d4525413d9ad2327c09e4a4b9c722f247a3447388e651da524c365162529162a188a504591606187858084e709cc61d4a41860e0a0c5ee4a3d8b2e19f251dd3eb081925a607489691c1d28e60b8855a946b14847ee4a318e161c1a516c207265128a61829050944b0ff46468c66944301f42ab467d81d2288433e4a2381d2353c510d24702e128763b487088fdf1fbc9ec8b728a8b05c42a249c58aba1564707948f02e10ed63df83b48d93287436489c4943b2a4c35b8b22943305c42908a158482254a14bc0e9042a0a5a508ca0502e128362c98dd494132a0454f86d51555281611a91649403085485b8d090a9e0a5a4fec6e71af127ee2018f7a93f308cc5e0479181d6523403443938f222ac20cfc1b903120e4c0cf49f5a27a23e2495c9f50a4624ac2548fb10bce09ec9ce82ab210927d616b8c9093e3148c22b42db8e8e0b6a4f7cee502d2171a4f6c53711a527a66ff857e93cb20f42a149d59546145c55249af935e2c0a4c7d083005925ae8b98b1892cf209c3b749639c9244124aec443179e19bc14a886e92b3094463548639396218c586494ba362232c6da49458006265a4a0c7c70edd089e11383e9262e0d845468a8706162a22489cb2716120b3458a8aeb06162bea477caa3154a118c54f48eb95162a345488a93007e2a1a465c7c90c0a301c58848b3a3622c9c04888d71b5225045b8404b8096259a456c04b1f9900a6014804b19e9000e014804b000503f6014804b01f922860258c7e912700a402590b4911300a40258bf48c5f00a4025862e90db012c014886c84a300a4025825080f7012c03d428f8052012c14748878052012c714403d809600a401e4829809600a44144645809600a4322446f8052012c237487f8052012c830468d8052012c34641758052012c0ba486f80965032435c0292461219e025886e90cb012c85644498052012c22445658052012c2b248638096348a3cac0290f291cde02587368c23012c014861090c300a402594c88963012c01484b090bf00a40258ede909b00a483d484b8052012c75a4849809600a483241f7809600a40fb48478096375a422c0291e3921060148f588bb7) (ReplayFast.packedGroup 6 0x3ec05189b3153e2a045338aab15523d7c0aa84830ec91a8e89d86a28ecb35cc01646a3a29a0cec0da80d70fbe14d407d8b6901462ec43b285cf1c7220e435180fb01462a7c551803f0c0a2aa487f87ad061a00b20a9c60517fe234462689090b4e222c0a947658b9e1444080898b130a240c64f8bff063e33ec2e7851114e229b47c190bb13622e2c1f58864836b14d40da423f8db608fa36fcff10dbe29c453483e91f051b7e2e7810106b2262c8c38ab88d5300b413680a28d4703ec0518b051556006c53c8cfd0b9b31dc844406f861a03ec05185350b7a035c2e785110fbe2da4037898517fe23447748605004e44342d285a707ba1d0424881470e020e94a7b83da8497173c288806f1316240c2e6898517fe3ba47798605006e328c54142498492092c5bb82d11cd1173601280210a7d16e672082830b67336c1d4451d80363e6a262c8d113990e666b388e08687468484d40ed868603b441243438ee21dcc93e89fb007236143519353144e349c2c240ed93f603b423c935316ae161216eca9f01a229b20dac1b5003905de050817702a50b364c9870b1ac50a86164824684a731d407b41b58b7a00446dd41559332266c4818d6912be088c16e88868017024416681550016094a030c1b5098a1e8a005c83500160e1454f400b81f6028c60d9263068641fc551800b00c23fc401f8aa905422ec2005cc1b14ce20d400585e30a3a233c8778e1316e606240c7839920323b9430b861b0b7216421ccc5c709520d8c0708a9a8687306c931883514ce38e4826425382aa024441a800b070a2aaa0aac2cd0122055407d802d0016094c990941e84a703ec051800b117e2eda0aac2cd0122306c1298c1b264603ec051802d001641fc1a1839902aa0a84136415585ea03ec05183e50fb6306c28e80610ffe16cc56f8a7102aa2c0a2d9c34d0cba37a21ccc31918361a6a1a1cc1b29cd0d063b28a86859b330404840a7932e24544cc89030ba214ec0bb85a6812303ec1cc8b6915f60b3458f8b3513be2bac6f3834306761aa403085110b66049c36f830510c62a5c02486cf11fa2cb42cc8257161202446a983411b46029c2e685d10f321dbc4848999132e240c64f86730a7a3dcc4264909863e411c3e840a78a2234a447f8bff1936234418f90471362169c053886491fb16cc459c83917911b7e77186df15d60e6457d88b316123b8c07d86a900c214441a182cd166a2cb4150894b164d22ce77185b3295a095a1a0c51112620d0449c4863868616cc07d86a900c22bac1cc8afb059a2c7c59a89a1164e197435a86df11ae3ef412b8b088dbf18f42d9c39915f603ec35480610a220d0c1668de715d629f402386df155e291c068853d120a21443cd85b3063652aa421c23323f91b7e1a183050dbe268472d46df86860c14575839915f603ec35480610a220b346f38b1f166a2c9c32e86b518fa19cc486893f08c62c2472d86df26524cb480481930ada088411b8c6f08ba2d4236fce5b01f61aa40308b3515d60e6457d8b2706860b3458f86b51bce144432e8673121a118c5848997060a2da42c687cf21e6095446b8ccc8683326c60789b1068214f2354c2cd07320d0c3588a970d524cd2358c2a100391aa61cc801d06860b341508399003a087c1cc801d06860c14354884312991aa607d804906860c141cc801d0b7a16644a68241069e4bbc1b9464b88ba499a1a1d1810b320d0ca3290b7152d0d0e3258343152d192e12782cd0f9a1f3c41c86f0868743cc1cc8afb01f600740308511059a2c7c593865d166a2b145b489df165a235c3548999132e266c49a89031ad2235486c895f12b20d0a2d9c0fb07322da457d82cd163e2c9c00e865d00c2144480f4399843a0e62244c70b1cb10e661cc84891cb50e662c990b707310116022805511f90e661cc82cd01f602244844399859a2c7c5968b270d6203ec46b80891ab236a421b83991be512261668b1f0912441c593865d01f628dc37588d70d5e2bac59a8257161222cc62b928687331c2c1cc448989123b8a281c1c118c112262448b2701f6487c1668b3512460c1407489b500c2269c0f38a5f17b603dc584809101ea0f7428b91ed1332327c6d4856e8913487c76e8a370b2e0b3436f8ca1009212244918305091a03a44da931d0b6636648f089a713e602e432585250756157483a911726b1122616680fb166a01441868e5929ee0f6c5ee850305060302166c489059a191e2c98d46859b122436d82cd0b7a191c8c089b909110b3624482cd13724602166ca0116122bec07d8b3501220b348f68999193e3f1c22e84890db645345be8e5a859b122436d80fb166a0f749d282cd1d0a453472d448981f6122459a8a0110c60074489486385320e6450680fb14022422244ca0101f6122450685931d123b8c4318908891303ec59a8489274a28045938b0915d62bec00e830b00c1122650080fb14a22cd4048848894a328bc00e4489861a29444cc87c101f62cd45008a5316d2007440589090e821b942444a53940203ec5068523121129465938a0116122bac64f8db119e1292e3aa918e940328043728c149403163474482571cb509161648244935b079c12349a987fa39a2184c3091af5259e2218c091e85238650080de910b0334069896690c751a400e45a392164a4c4c585a311a91f0e250922e8e57)) (q (ReplayFast.packedGroup 6 0x3ec5b480a301a601ac09385990f9e1abc070801d0b7a42dc0168e3528a6143c08f8abd136e2ad471f8a830e1a110c8b98d5305b217642eb8152823f1f7c29a80fb16d216f40168e3528a601bc18c80a3023e241a0a9c2e51eea052630781fb1281047e38682fb0a1e0ec4975910122ce4a4c4c5898513221834307874b02ea24d44608d4510aa1f1c1c3836108324fc444d828904023d0a070c59901f600bc3ef80e10f922ae485b931681c3035c2e7859900de1f3c07d802f0fbe14d45b480a30c0a2cdc07089970322009c8b983e91569038618385cf0a6a30a448a90cb139a0eb40a380ef066223e4628825b12dd01ae06980fb01061f7c29a8b690146038406b8d6f0b9e2d7c035860507d2203c882899901fe240c53a8f072559038607d85350b7a00b400e80d3010600bc3ef80a301c22af4386811f22cd038629a85bd005a00740698083005e1f7c070811f8e82283c047c6e302921f0c04740e181f6028c8b3870d2609034e017851c810701bc06980830a6a00bc06f89b9141d020e0378535005e037c07d80a3003a035c041801b04ae089c55a8abf007e2ae2069c7df00de14d401780df01f62da405180d31372007406b85cf01c2181487f802d0162265c013869107ba0a6412940e180de034c4dc802f0036095c29a801d01ae037c05880fb014614d400e80d70b9e2c0c3a193cd005a2a2c03787df16d2256c4cb845b101a1c2c52140d380de14d401780df01a61b6c89d811f01ae35bc07094cc823f2fbc182894c81c301bc36d83050fbe14d407d8b690146173c0588605171a2434407800d801a26c2069c06f0a6a00bc06f80d315260de453c40d38a6a007406b80b100de14d43ef802f01be2fbc18280fb16d2028c4cb94a70e86203424183dd005a03dc12382d10592320a058c06f180a30a41214083805e01bc29a80df141d00be41c8f3f005e01bc41c8bc91c16359c29a85af0b1a020c3178305135a2f6c2b980b0810720e45e48e0b141d00be41c8c5f0106021c03788391792382c29a89c1005e0c14a25811f016100be41c8bc90a6a359c00e80fb01ae382c05180d301f601bc6b388391c1600bc29a801d01ae2f243ef8b69014603844c5899921960eb40a98191898e36ca0a9c51102a6529432e89af2596009a0a9c511137e2b943458ade81c3035c2e785110fbe14d407d8b69014624d44818c9f192e14ec29c8cab1e0e19ac22187190192033c46a8ab505fa21fa069c5cf0a2214d48c68d3d131624d44818c9f0a7232ac783843d088a110c06480cf150e07dc57240d1885e1c22046c1cd021e050a037c0fb01461f7c069806f01c2035c28885cf02a602340688a74811b054c07080d70b9e144404688391c1601bc0c8898b126a240c1a0918903fa3d220c8c0d70b9e03ec84480a282a7038406b85cf0a22023441c8e0b0eee01bc06980fb014626cc5538a9f14ce2a0422186cf008614e4482890311da262c798918d219612d438c90d7149a23ea070c08d107214d40d1408d82a6034c07d80a30a6a1f7c0da8191011a16f4028858d08461854739847701c10236069806f01f6028c06b808d15ce0b74571870d1a79023606b85cf0a2206d403780d30fbe14d407d8b69014602342e78511154e37ac555408d8a6a45540468deb131629d44818cfa832301bc06980fb014614d43ef801d032106d6037804702a6034c07d80a30a6a1f7c358879b0323035c62c916d0a22173c068c0d10b9a37ba037c15301a61f7c29a80fb16d2028c2cc8bc91072006c12b806f0d6242dc06b9309035a173c01f896a80df054c5e4883904ae006c06980fb01461f7c037805082a714d407d80a3032220e40a987cd0b1a1b7c06b81a39dce00720a9c1911072054c06987df0a6a03ec5b48599239643d400e802f28c63bcc06b865d0a22173c1dd87e92966262c22193008323054c06987df0a6a03ec5b480a30a261a6c2cc8257032216f406b808d049626145ff90b711964d1a0c8c0d302a61a6c12b85990fbe14d407d8b69014600b43548277132e42dc706801d1195054e34d80d3154e1f7c07d853502a6144c38680a3153614c454f89b316d2049c12b8aa30f1e143c8b98d530b7a17642eb802d270e242c8b39101252626443a5860f02ea21542b2841882a72a6c41c81530b3243d49d0415382a61d0441c853501f6028c88487cd0dd6163436f80d7003a16f45a08ccf140a068c10186f303c20c5c3de415381f6028c54d853101a61f7c29a8b69101a26646b48feb107216648e590f515524ebc0178cd681a7054c2c68e8902a616346a381530b1a375412b842301a603ec051898f02ab16346ea80fb05321a3c131852a82a7034c0da80d70b9e14443ef853501f62da40518155047e054c6ea859906ba18140c8890d193e30a448a899905990d760a98dd50b32034c0da80d702aa451a0a9c0d3036a035c0aa81531dd1055607d80a319de1b7a0a9c0d3036a14d411f835d01ae03ec05181531ab600fca59415382a62a7a069c1b501ae03ec05186a30db61b940aa80d3153e2a8c5558153807e2aa2069c0fb0d46055437486e5036a035c2e787df0a6a2da405193210202262c4c2890317fe0c7c288853b1716034c0a98f0282ab1a8c37281b501ae095c0aa81011316240c37485cf0a2233ec26b41558d461b9412b84230dd21b6c35781b501ae) (ReplayFast.packedGroup 6 0x2aec1be8355022629ca1a0c2d3269d0c9655d8a8d14e608ec941431785a6070427b803885db0a0413d83f30072126c25283d685bb1c5c3cc42539a322d5c5a8424384a6090c12d8af084ef05c461a81b484b7035c589837b06ca0df45468abb006a29ca121c0d71626090c8d94247a00e1f1c43342438fbe090c2088acf0a6a094c18c80d71626272c1bd837d151a29cc12d8aff1ade09dc586824716222b8422186cb00b2502c3e285d712ea25cc4998d4523c63afc4ae4277842a40ac7cb80c50d0a35e421b86af21f1090e29a825301ae2c4c18382cd04862c3410a8335018a0d941be8abb14e618cc6b78d790d5e43e421b835e8487035c58982c901ae2c4c8d9812704a60b34127853501ae2c4c4e5863315fe35bc1238ae108861b2c3e28059281625d44bd89730bae30a44768c9b04862c5ca4d87990c6d091e123885104ed0b3606b828916250b261be8a72857b19745ec886c84a7035c1298b12855b19c419287e685130dec546427781ae2c4c3628cba84c7035c1b88b1284b7035c589837b06ca2a343198aba8497035c524424781ae2c4c1bd80d716261c343628aff0f8a25d4614890b159e301412387ff009e272c546824b0ede096c1d683bb154a098c68f89e70c31098e1dd8aa501ae2c4c3e2897319362ffc3f08243162e340468783150f8d096e54680d716261f144ba8c2912162b3c4b98c9b0a6a1fb472a91bd0486094e1b88aa48497035c58987c512ea30a44858acf12e6326ca4d83bd162e43b412181ff1549091e2ec81832161090e183804110020ff47178351044e03d4a4b8ae0847f010406b8b1306ca2aec663804110023014614807112164bac552870b04460854342902b1a9e10dc062854b0a1a14f45784227965201045874223961a0104590421f8a7a502c06a41fb862647f20fbc761231d07861a58ea283bf1c1c38193eb09e23a2a0edc26d150106d60b88a20834719746378de1148904960d18125141d068e0d1800b005e2adc2c990b68347068c00580fb0b2643cc3ef8e8929f5049609281e1153504960d18125034628f455e80e9036a077c35785970dd642dc7558ac1157e05c432e8c790ab2172c4b48437158a076c65c41e18346165c82290b701c1077e51b81a2836b3b740d1cab7005e002a0d0c5570aa6039c2288948832311441764175978a35e4130416b951a010454c415586ee1d5415641538f8e0ef43b7411f8baa174c78d87431332265c4cd8d691852230c48a895f1806088c6e2876f10be22a447888270b560c0c7be84930fc6134c3bf40e18086002a067cc3301ce2712060c0e5170d02c659e9352815b0a0c7208b75184d010e0568d5b015a01bc07d80a30086164c04180d7016200b47a884f3132e009c58185af011102c6021806f0106035c05689d316320eec07d80a30b261f4c3ef8383061a36b405890f3164602243868b6d180e06b44c5898505ca145c64f844117fe23441ee83eb0d22202c1a8809d0e9203d442589090ade108441f40b19c5602b602185930b5e02b482280fb014602b4136802d00de010c18c87df0162148c0b88be5050653dc1ed80c0816303ec05180ad04da1d92056c0430b2643cc07d80a300de1f7c9848089035a119c1ac94fb0f9e1abc04180d71196145c056830d0162009c78d83dd16360d441a7865d0e5502c606b8999193e118a056c7d3005a13ac27989968107177c6ac8e4d0a4628bca01406f808601bc37484e5015901be0218a0d01f6028c18c87df208a09b401682a513e23562021c02f003a2bd403780831e5600bc0588a8901f6028c57887d30632010c35786e5083a4de4024874321c6033c186870b0b32095c3e093b71bea10b421985ba808700bc5448af101f6028c3e9914d14de033c57b8c1515de35bc4c48add130e3d8423184670d86010c48888d9133a23b49d684b0819f00bc07d80a306321ddc9bc8add061a00fc3e080bb15dd02c60178af10162107471c93ab1d1102c618c802f0c7a4f12041c0fb014600bc57a801d0fa61f7c579823d01063cac31e8a6f049e20e432e80fb01460cec87a858d15ba2bbc6b789890d6a261c7b0846717ae35946aa82bd03be2912041c02f1d9101be07d80a3005e2bd400e8af10fbe42244c58c9f010619a411e883915ba01bc87a8ec8810700bc56e802f15e603ec0519089130a2ffc4c58c9f15ea0074578831900de375457b87431e364f34577802d0846095c6b9815480df03ec051858d08c62bba035c2df1bb500be037853500d6163401780d7003a42dc10f402f805e01ac12b858d01061f7c29a80fb16d2028c28880b1131626344c2890312be2ffc0708ae3163629d46f781a1019e334485b87cf16321abca5b8d91063e340402d94f081c300bc07d80a30a22173c07090b729a2173c70140e18fbe2e7498440b18b9e01bc017806b04ae020c3ef853501f62da486592e7075a318c5098f8f26a501ae041802f00de03ec051853500d602c45828b0115be047c38686c70886035c6b7918d0b9e262c49a89031e86514429f40b180de01ac18280830a6a054c1ee835101ea02c407080d6816303ec05189b1016224320a9c06b01f6028c08f80d7004e02c44cb411f80d6020c037853501c300742de86b101c103de50f802681c3012407d80d302d6166404640d3860a0dcc4a6824101ed01ae04187df0a6a))) (q (q (ReplayFast.packedGroup 6 0x318c0b88a41126e0eb489e83c719661d0493480bb03661004051880d132e30a406f85a1228212f4077c5930ca5037e72f80908177059485f406f8a4624ac020801b217e22c429185e729621a3a00dc06f145e03ec00d40ad87b602b200dc01b001501362908d7280371f7c051802b00de0c342c9801b009a42dc54280bb04362a3c58d80df1fa202245808e4b0e8239645208bdd29ee2e0427840df81be2c6a05dc64700dd013603785930fbe013474482a500de164c6ea806f061a13945208bdd03be249a026c06f00361f7c015821d16362c64051804d011200fc0d6401b80de1f7c05d80ef01e2006c542814513d62ec210dc48900dd006e3ef80bb01de03c4051866900561f64070801b22da2aa454089d515464ebc41c86b7188e18145e48a9f14ce23bc2338d8d1222261c0dac8ed0d19006e05d87df01de03c4051866900de087400d8b2311961b2433480a300de0c346a7817114821604139822103be079c1ee91c329ee503c19840f18cd201bc2c990b721e603c2077c66900de164c3ef877701de42dc078c0e122da26048e2830d1b5a06d4103884281df028c3bb80bb0cd201bc2c98c850e1a19a4037859300561f6418680df0f9e27ac3579051136a03a41d683c503ea3dd48e291fe81bf1ddc3ef806f061a39643e094f702e20f6c2dc40bb8cd201bc10e808900df02ec06f806f012200bc96d40bb81f6028c06f80910b7a02ec0178aef131235bc0378a8900561f540788add23962bdc17086d50436453436d8af301de1c341d689950fce0e4435e898a843700bc76a40f181f6037c04885bd017614ac0178aef00de2a24015830d228a03d40878c010f8210cc21680f10eb202546e7870104361c8c1b69139154103c6048802f15ea028c3ea8e1515ed02ee07d80df012200bc186858d0b5e02ec12b854b01e208f22a5c0df012216342d7830d005e02ec12b8af700de2a247e882e10b7a00ac3ea87c10162351c8248af313e630fa05dcaa101c2328405d87c08087010c550452b8a663eb228ecee11361144e21886a1017a0d5a279ce6300d101be03780df8fbe002a037ce5700de024401793d701f608f43718ce1229a011a037d3d71c720244017883900de037c550406f8dd238e48a6883900de011c67044f18b660e8a26bc02d15ad134e0518b3287770eec46f44c79ca61c1c3818f6d09e22ee2197ce69060e320c38f832f0e020bb462844b1822612c49a98d8524f23462258c113061a161493c8f0c88470c147b88a03197910861828f7114062e12168c241134e4d4c61780da859b40241a842c9860e0ff45018c6701720d42163c79d10fe21f410f428985f220f2131d35305064d62125ce411b6e06ec0c489a281af090479d402b81ae2c4c015828881cb0f24058c30518c64d4c12082831cfa2ee2015c0e501ae2c4c015824b157602c4164425b89fa1d143bf4243a53e15f2072c2cd01ae2c4c1218b1504c62a941638b0d04b61b4c35c8a8d161e039439e8ca481cb098c5528243162a03942568f71058e4f4c586425b84c62a941218b15058e2c3407284ad1ee2035c589825b15fe3e7c2e58d2b08460162163c263154a090c58a80e5095a3dc406b8b1304b61ffc16686c50e1e11143e290f912ea031449991ad0ce903961318aa504862c5406b8b1304b62bfc166877701ca37dc3e28975180a0b1c1b2837b06fa2aec5468a73060a12c43968f7113b10b1e06b8b1304b62bfc166877701ca37dc3e2897317fe25d46028b0d04862c541318aa508421ffc1b2837b15762a3418282d1159e12c487d8b17058e2b8484e90071a1e110c3e3805928162472258c5cb1a56347c1e780c5253903961218b1504c62a9406b8b1304b61ffc1b2837b06fa2aec5468a732056085406280e51af230cc357845b8d0a10dc87c4423886e4fa2203c74312e62ffc4bd8bab2706101a210c42101ae2c4c121836506e22c5455d8aa510560c1458b82d1286d10861ee80d7162600ac1b2837115762a9418282d1286e208458b40b18162305a166c243162a0b34588425b84b62bc2197d13d08a21a14107832f147110762c39250880f1d0c0e28467191e0fce34c866514890f5e233805f8f8e017c258434b8b2a19f21a0c30d0e5a1f040b88a1922821bdc4e89075025d0c96032859501ce15743d78454859b098c1a0402b848600aa11fc7b71fd900ae06b8b1300562c541b88340810f20c4203402b86960c9458b92b501ae2c4c588808700560f5c58786b907e620ac58a823f159e0c34171423f847e0b321f9cf45162d0c9606b8b1306ca2aec06b8b1307ae2c3c3008b111002362c19282c684b7098c12d8aa487af021c06b8b1306ca0dec1b88abb151a498455243bb8f5e03721aec7a70c861ea21a0c7391549021e06b8b130682021c20191b2810f0d0416780870382035c589863507760d7420443bb81ae2c4c1a083f923650d761318aa514be0b221a0c1c1256a38442078325861a0b4606b8b1304860dec1b8837d162a2a345528a7307920cc41088d2b13b100ae27b83410056231c58b402b859a0c941318aa505a200243a080d7162618040158ed71332213c1318aa5161a092c55d92611a2a2c3a1a5c24b157500ae192802b05a30b4441b832584862c52168c81509ee0b445d186670eea035c589836506f60df419242d181ae2c4c01982d106ca) (ReplayFast.packedGroup 6 0x10432b84a9014a0584056c1670d9a002c0208657014a028c2e587b316623b142ef8afb1bce3772052cc190082195c05294b126f902969be8f5702fa09ec15582d3074d028e0b381610a5e12a403c83c327f601a46e880388127002c598809101b63f92048c00b0b59023e14083f91b2d02364bc808980164732030c00b10760182041c00b1a762c1a037cd4d005501463a1813c805f1efc0b88be10b0100b6020802a803b0bec3ee8d7d070e079441e885f04d6150a00dc34301d9003e7278071132d002e005802f0fbe03ec051801b005a003c1f283b100a201bc550801d1ace0e6485b8af715e61634386916705ca1d040478988803b002c01780fb0146007457a802b01061634577804315b9020e005802f0fbe03ec8798e89047901be028800b005e003c070836f014a29ba028c00b005e003c5448ed3001e002c0178a8900a23d04459825680a3003c005802f1512270c00d802d0fae03ec0518aef06c20de40928a6f229a2f242cc86af10722bdc024808d00a2007457a802b131235bc0374051801600bc0078bc910722bdc07d801b005a0ec405183e51372034c57989890e1a0b92007c5930b5e003a021c46700fd003e00780430b26002c3ef80fb216e3a2404487c88087003c2c9801b1d12332c00d802d001603ec0518593001e3a2485b802b07ca009c4cb8c291332327c3ef930900fe118c96892eb1631003e2c980fb0146006c0168043001e09b404193bf03b6282402885231e96177c4d288030f8207ac05a4051936603ec051855f003600b400587d7005627543028d471ebe01445544083801e010c0488083195102462af85930f9e03ec05186db1ed623aa041ca3d01f6028c00d802d0016164c3eb87cf0d5e1b6c7b5802b0c0a145c1bc89ab14ee01be3a18051823e4f32007c051008601bc54081b30b262a2c540852101c237c436d8d3926323a9c007876b0d4d01be1b68aa304ae2ec2028c043147a014447294cc80a3010c51e8a0e808732a42c987cf0de2022407d80a3003600b402181db091a27ac5074043803600b400583b101f6028c1f285930f9e1bc404487df06c20de40928051105a29d4538870d05ca1814041802a803701bc04880430b7a00ac00d81251a8e03ec05183e9001600bc2c680928087006c092800b005e01bc73c80910532002c017806f1c5a010a048c00b005e330407d806f012202b472b823c815b006c092800b005e01bc0489461001600bc037801b024a03ec05183e90b7a00ac63190b7023a024e2cc896315dd0246005802f00de2a2400d8361024901be037809102e236dc2918e410312268c0d781450496164c65f8653012644f426484bd2281024e6db8e41031202b2048c68f01be01bc6d683a101221c1c2158093065a3e8a049c0df1b5a0e84048870708560c1c2c981ad0ab1024606f8dad074202cc049874100de006c38580b9065a2dcc07780910b9603ec72680a31b261e0c9aa40ef80de037c6d683a101720cb40df40b99b5a0c1c05c85930aae03c42ff40b981be0e8403785930171037e049806f0d1e36b418380df0df60e9c1558057125203bc225844f0e7e1e2c3c487ca81df156c2a981930fe9037e3478dad01de077c06f844b030a01a20efc68f01de36b40dfc307035b06b42ff41b386b204920d6cdad01e332fc07d8597060e006c09293a106b243cc8838e8922d903be3478dad060e006c07780e70d3503be2c9926e8167006c29080b30d1e14842c48a0700c601942278429287a06fa059c5210d1e02cc034844b238a44b2059c0ef0a422ea42c4806f04f603c42a98df90166061616b842b273903c603785210b1203bc0788ffb05ae4e742178d4b0af903c603785210b1203bc07883971b5a4e02078c27b07460e9c16b939d16f610bc24e40ef8a421624049806f0df6486c1d380b919ce3cd404440b980c60cb45b34093812602e416b806f1cd209ec0b880ef0e022d7424f80690b26281a077c0b905ae03bc214806f1cd205c415d809304f64712077c0930dfa02e416b8ef51202002c3ef821d112902e60378e6917b9024e0378e69012602e440982d6817336b40b483aa812701bc73480ef012602ce6d680b30755024e04980ef00de39a40b8830705ae1c2421585530b2e17fc7d28cd4812703bc037801b024a172c196818500d21c0c1558b7319ce3cd41d183a701220c1c05c8fa501f61c240498c2101460d6488581ac81df03c40778185899e130438240ef80de03c419680ee81e301bc73481710ab6115c51940ef80de39a40b880690d1e474404a837f01bf164c2ac406f80de037c1ce8bdc81bf01bc1cf8ba90a460e746d681b9003602ec9b180fb12ed01be03780f1050624dc0a280df184e45044ab919126b212f49348039036603ba06fc0f1126e24a406f83db030a2dd403781450506006400d80fb12ee12ac9b1891f0d2a077a0a2c28300ae1682078c01b044a36b41cd80f10b12102c05d8709085610bc8968d4b245503c665f82251b5a0e6c0b880df07ba006c04880f10e121c1c3a080bb0e161a5404281b303821004051814526aa172c2a9844b03bf142c07740f1812208946d680df00de0f7400d81250856129407880a3028a15ec2e581ad892200ac3ea835915462754302912f004d051600d85970d3503c620083ff001d037e037802b19be02443ea83dd0036)) (q (ReplayFast.packedGroup 6 0x38c54e801700c6061c92491cf154225d461484e280231d0405c8eb306fa299c0688aa300264fb4406880b090644341ee8601153a00aca5e8f890eb2129c8b68011112e45045d040d182262cf49a98c1710e200cc11b928d14b60b2c16980d101c5095e0d28a9e83df004c59681ef0289002e0058340849b002c4f6424b801614da025c00b00950896005852c843b002c96a421b801644ca0f5c00b22b902be00580ae83cf002c8ab41df801653120edc00b2821075e0058f368383002c86d41bf801611620dbc00b262906ce0059302835f002c99941ad80163af20cec00b241d065e0058d36832b002c41d418b80162a520c2c00b13b505f60058ac282c7002c595414580162cc209ec00b15d104b60058b06824b002c2cd412180162be208fc00b155904760058a7a822f002c37a410b80162c9207dc00b0dd903c60058b1c81df002c37b40ed80162ce2070c11b1969016601289cf13a6270c4e386b300b102ae2d285a9034e02aa06fcd1510b5034e5c9800b28250236824808c81770d9455e8d15157d021e365905480af1d5c02b8831103d015e126800b00ae1d5c41880870dde02cc55f8365164902ce0208dc303824ad463082cb20be17bc217936280af1d5c418808700ae1ddc8bf8e511ef237f4005804100560294093801312da02cc5628abd158626dca44865d174e2e4c3e291df12ea0bc4001826f156d02ce1b2800b008200ac0098537160e2ba458e851708ce1ad432e89170679029600593fe80af20c43ab871f0e02015c02092af0a0e444405286890072100494040a590622e3a02bc71f272d00ee21686848027002c009802b0faa46c420880a502ca1d9c20080b3163e189401d805700f22abc598830d23d64ce203cc0191a9e10b4342821518ea298a01dc01300561f548d880a508220594200803b00f20b5c1a8403b802610448d880a502ca100405d8db722e2045c01d81208177004c20882d7236202940b281b702c6002c00991b1014a1db4208802b0faa1d9c0b2840101662c7c312914122222cc434281e7041e0d5c9f940b580162242059c00b002600ac3ea91b1014a1d9c5938b310eae042c35c84110e8202cc5628a63044204b409140b38016062a056c70305da1c02052c013082246c402b830d07fa0b8c051407980f22b12051d2b51049024e95a8e4680f3002c009802b0faa062a02bc00b002600ac3ea86228027010432b809302ce004c16b81690506015c3848c8312ae2dfc2539075081d015e02086570126004c0b4828300f216dc02b870680f3010432b809302ce1d6408580ad0b3a004c16b81690fa601e405280a301661ec4a148039033a3a7a03cc16702c215e403c40ad8126010432b801302d20b5c0b38161015a02ec03cc079228216fc05a40bb812602b4020865702ce1d64059801302d20b5c0b0859d014a3b1405180b50e161be42e0926909ee12cc5e38b2703ea2eca05ad4a321ca01a401c92b11d3d028e0208657012602cc0098169050616fc51880a28167002c26987d31661028e2ce80a50082195c04981670eb2042c009816905ae1ec436280a30fa61f144bd8d1d175607d40fd8e9f044234b46358b5b164d028e2ce80a50082195c04981670eb2042c009816905ae1ec459a837b256605ac0fa8f2f10862d6c1b294fa80af004402086570126059c3ac801302d20b5c2ce80ad00ae293c3e98e410552134c05d884306f605aa009c0410cae024c0b381610b3a1ec4254852f0146029400984d3166a075c05a85c10f8a25d449980d30e821d64085817d0e1a02cc3378227086e1dac46440d3a96242f205ac0410026134c2ce86570126028c05281d7095205842d8897d1eae0a042f7870916521d043e280b38e1614bc25487b112f602d45d580690d2613347e140138016167402086570126028c052852f095200640b381610f621f4c59880ad174225f43858ce702163b14059897512f624cc5d5866f086e10d4748845d0026260c14085ef164d02ce00580410cae024c0518b3102c202b44be8ce71d8a1f12052cb1f0fa6088a049c041012602943e984d30cae02cc1868307264902ce0598041012614bc25485c728fa195a059c041012602943e984d30a5e12a42e385791642075c2e58c190cae1ecc18b81c10e1226f41408afd002633fc6ee40938082195c16b8093075209ec49b8ee526fa17f2049c04101261f4c26993ed008202cc32b913d078e128409b8b9513dd024e00580b30082195c16b8b3106fa0dc41b28a7d155e2b1406980931dca295a049c0410cae02cc0698527007600e4049927081a72efc6db84a720e902ce00580410cae0b5c05984a1094e1bfc37c83ab0752464489e803907f625b205cc00b12d902ce0208657016617242e28ee505061c1c02b89368167010432b82d70166247c9be89ee816709ec1d482ab0e0d0296254852f014a171a056c0410cae05842db80b3015a05a205ac7b112ea25ec4998bab0cde10dc62d40b3801616dc020865702ce058459a8b3106260a0c5df87070eb2133c02b8011165a01a4a578b1f1d8a0aa44a3822118c22d6c5bc8b26812702940208657012605a42db8bbe8127002c0208657014a0b5c598809300ca065c0ca88f9295e24dc209803912ee30047f240938082195c656800b0082195c05282d716623b941be8a7d0126030c600938e814b) (ReplayFast.packedGroup 6 0x191c18283330aae156c7b88fe7099a133c31f87f68c8f029406983b5224d191632e874517ed190e12085808c7b100431b8fa50056130425f928a8c6f10042ab855b0c7e12fc2674635894e10048f98f9f030e3f9c2ad462f8f422482278c5cf110613c2315d3dd243a01f2313c4110e0d18962e7904a88e705841fa8e8702d10fd6209870084570fd43a7822b08e5188e03891748c3740cc22946198b1e0aca30bc209046a07ea2e4c58f00664d4c2e489e88c2b4fec8a08039081e128426745ff8866018c8a085e085871d2c16145e58ed217922fec701082201a2159c0330565166e2cd8d7c8beb19bc33a866105260d1a2f7c793021a15fa2f5c61d08f239f42be823526a517a64998c05289a3d0a081c1050206012a2f3c4fd0e9236840e242ad8cba1d0c7804199926630a415640d982c224dc0cc840f01b2142e209802a8993132428545e588661c022f1c519140a0a7c20785ad099d17862d6840f0bbf10cc24e84ce8b9b494407385748b93163c4ff45c782c200aa2e2d2971a9e3eb479482ee88d311a441345c396fa1b7498d867e898b11642cb802b0f821ff425092f2829717440a584c50a71165e22c85968b83172c84f84588a5f50ac297447d982e161c8008df1100615f48c9847d0a0e194a2dfc66d027916f60b484c08b773ea49a945b98c4215c432942eb8ec243748ad80390a0e0bac3d445b78db21d8486e929122b64c6c23a8e1a8303060439b45b38c0a32da2d8cd250f2916be3678fb2886b006423b9353086910c62c1843108f916b622b848900d116860b384a1074a1efc26044d1889a13422cfc459190d167630084c08b37051c260459997d601722cbc40f099d164e227867e8b1b10046b945898b9614e20c8c191084115ee50c8d72898b131447f457987924dc462444a586de0472215c4a5085600e2168c3050cb20b3c52f81131c220b422b9c4cf276200aa2b3c30d079241422aac37d14f1152e7d6830e8a5f43dc01c4513a3322a4c36b8ae684ff1c2c05983050ece1c0c297915b08063eac13f85130f8114be38587670e060c44182927b256a024c01c924113a246bc6af8f548167159c0088767002202cc356823b017102ce02b8aab0022047c54f80b310562abc8188975185214bc63480b88a5f004402b8aab0dba1a8455392eb0172298c54e40b3823e14bc0088a9f08ee2a8c02b8aab0aaa1b743508aa7206202cc4ba8973017207e4614854b10451556008882f0a5e10c46348d488a5f14bc0088555154e159c3b392010171159e759811e8a9700441fe89fb153a1dc42a545558166047c36280110f8a25d461480b91d66038c11d8e2f06a6298c0de89fb153a49142a5d28912162aba059c0110e1a2abc3b3882b251202cc5cc45338f8e01ea008c011198a02e2008c11f00ae2aac29993af154e00b40098aaf0e1a02e4759854b1986004430f881927ae08dc551834f153a145c1788e008a67015c2aa854b023e2aa401686010c3e2a8c2998a9e8aab20ac5f487271d324f241538cdc8a9b0a74381454b823e02e425180108a8f173c2888d028a6f1f142e78b608a67145c2fa452f80ae2aaa296c51120ba432a0fbcc6103ed14ae1208bca896b1e0425a87848a531b2c8af42cf94be0b3c32c40018d2e3784522800110c914964c18d6b1e35148e21984ce8a07082418940ab8f7602aa0aac6d902a913c62888dee8787019c2aa40ad92ae02b20d8ce810361018e03183c2802b167400a416d8b3a05b2272c59d0a6512ae2ce84aa82df16740b7402b8b8e00aa267c5c1005513062e1802a897b4f8c015416982d200aa259c679005512a62f5802a82b7056c015416182c200aa0b3c1670055129e2f4802a894b18ac01544a18c3600aa24ec6170055123630a802a8913179401544598bc600aa22bc5e1005510ee2ef802a8867129c015442b8c4e00aa209c4a900551046250802a881f3b94015440b8a5200aa200c52300550ffe3ef801316d90f6e3ef80130fd10eae3ef801319d90ea63ec86448053008401440738b9e01ca055c7b50155055638f8154874f1f6448443a18b9e3eba053c511014d0e7e1868a24873b4c44090439b99d203c21a4d34501e10b268f3817c80b301640c2404180820b2212dc6bb04b507861a481e087331acc5d9439785a628ea1c8c02111090a36071828c82af038c0ab40fd971203f218fc7d9063d06c690081b086ff1f644b84347804621ba187c033264d038618780e086270c4c42143438a4228421a0c5470a990cf61868bb8865b149480d42ed85060bb218bcb4b02c50bee658817c8577243c0c2420d841a047a155c4e102150aa67628144854b4fb426942999686047a139c4292591095e0898b3d26a6095a136cf0d0a06296a135c5c50055095e11d923906aa038c23b9273062e16120fcc55f1d6602e45ff8c9b03f2159c2b4845d01ea0d5491c830d01c60d1c1c98771251d07e675980b90f66275402093ed07263f2c40740a98b9200aa048c6bf034a119c4b98c9b1fe602a43a6874f03f1005e11983548023004405c8eb306fa299c0688aa30122004c27080410056015c95a924113aa20941ee9387153a2aac54f90310bea25d461488c30876242c2cf870b18e20e2a008c4e1002e00444cc884f04ad005e048837d14ce02e4020802b00ae05945558405021e489c1a887bf061a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd44ab43bb862e0c341bd837d06e22a4c53c8aab0792108c2fb89d887272efc2cb43758e4e17fc22c82f10c2a1044904433d88b2102c14e84c10822058490491f2864b110c6298d010da2143c687940b21f201d43e887c700f622bc7a18cf71eee1ee47e0884085e311643fe42cb860a108467983510bee1cec2828c01092e134214ec48d08b20a2620584ce84e31c2c0fa8f4284db34ac2e0821722f1097e20785bc83c7051c2ce41a185ee0a2208ac7dd029e376207ec0b301720db40cb8a62819f15f423b9380812f127c3804089882200ac028c47302ce1d62005c629198a430c005402f954618141c9400b8c52002c01785f30b0e14842a98b550852038c27c826d1e2500be04b81e30111002e31480970a6a002c0c284d3023e04b402887bf080205c43ec8605005e135c17a83af07ca393c1b68999132e062c45a88c3046606bc1c3815104d207cc0fa820901e20d34194884d06de21e479e402f812e047c0b1862901ce00bc2ca80cf0cd500be096813d0c52025c01780fd0215039e200812d02c604f407880e70216119c29240e7880205c40738999193e18143df850d143209040778e8524720fec07a864b0add039e30287d90d21014604b800b09a618a42f98d7301ce135c1f2812d023e058c09e8051007e01fc1b6810b08ba2df40c5405189ae0f9408f83af0fb604b40b1813d022a26644cb88c3035e0db40a3818b00561304809860116fa0144085411587ca1f6c0b18483101e1d0c30087271f3e042c29185c30b89039e26b83e5012e047c1d787db05ea04b42f981150b2a447c2a980e71fce15cc013899711862dcc9104115812e022207ec03f01f9002e3148097001604543df817103c60684759823304120d4c1a781f3021e341416580388343078c2ca8115001618a404b8eb3019f05c43df823304120d3c90689471ffe033c33b825e822b002c31485f3022a078c2ca832d223e06842a980e301ba039c33d8451033a49440f98271069e10340e6941683c7025c4bc414d8906112c2038acc822b002c2f981150b2a18f208ac629001617cc04b87271f3e0f2c90483cd08a249440f1855a81fb17cc2668f9e801718a404b81eb01fa0a7428687bf080205c48f287c512ea25ec4b9893317562ffc64d800b029a2ac4590811515b61f741ba91df153219741198b29025e0d4c162c10f06e5002e8f28171080207ac2f98283058a0c941dd920917022bb4590800b0e82348214ec0fd0b2a17cc04b911f0aa6039c1788b7323e60f4c14e866685e317cc07e85950aa63f9c88f85ed0fde1ebc32340fd83d6025c31487c512e62ffc64d833d01fa10040b891e5054a05360a682f11cba18143a0845d1a3213aa178c14d221a20341f28acc81fb025c1528097067a53d41ea81eb0f8a25cc64d8bff12ea05340138e5d01fa511c2338f5081fb326c5ff80970c521f0494b82f1083653d428b80271cba181488689b1189a245c9d4845d0726411c3a0866106ea03f49368a6487ab17cc04b83d5084a0f4c5b9829d0fee199c2ad928b098510960c981890ab63f9c01543d58be630dc1ea8fe70c6a159a1eac573099e18fc2ab433d83d6025c3e2897317fe25ec5d58975126618a42e3867902e2479414182c5079a2e043a0910d05490b161418e41067a0f74162802715da2c841ea8b2883c7078c2f9864f0c9a18fc3fe83cd24123e942a784250a4e4e2424d803907f6070a33ccd730c51171e0f185f3099a171c8f9466b86da062a333cfe70e0d18de24684011fd2133a1ddc5950be60c943d781e323e62dcc90486370fb20eec302869102e2037488f43bb8be616548f28ba9077518de20886370c8f450406e463d8aa606842288677241518ae9ac84aa8c53025c05c45c78802171c0b08fe70acf4a2c26044cd880217cc904863d176a403c7f0802a89873e9426044a783b20d1a07cc0f90751112e59783e515a90e06597802716090b164e88a1c84cb2c843148b28832309dc0344187860a081c162416f86fa29b2061c3e52209025e06186470be605bc1e48097136a03a42ca855d097e133481c4097812e191c32b826082df17cc13280c3812e191c1828f7114520ccc19880eb00d2084413040978c8e0644182818701ea130c4da8a29054e030c04b83528187130c0748647145226d41538e0f07a23dc42b381270322061c07a830506760c641278581040e0e042ad88bd0896220404e80c3020e066c0b784a68987191c182811d06f2062c261862b1ee22ff2315c647023a0de40c585810986383c18286670666156c1e484cd09ae485c31546678c8e04741bc818b0322061c07a830506a608cc6cf4657860a199a315c4d307ca195c315812c8caf134c09e86470322061c07a8379031631940858043094d06460c8811d06f2062c81582151e0a03ac7508f70830f191c18281870cae062c333c7c10b0314840b883b50466160232bc64706f204744da80e914520a9c7b88e0f0a92133490b41878c8e0c140c38b3f025918ae2908d4f0c8d130e1e79394858b08cc097835304ba06f4162840c830f134c3238187094d08a67f384cd0e0d061e182910507ba0f9426b83c918a20ccc1988187045247ca253c4a70802195c07580e9023a0de40c584c30ae647cc2088f70898703ac20084a7079226042cf87fb0c5601a4261844b2516133a32bc401094e) (q (ReplayFast.packedGroup 6 0xf941f683dd00161d043a4880510120b0c3e3888b11e605cc1928ad113762b2471a8081088625d44998915017e144421f832a817f123422c840b053a13047d687c1082602fa192c00b070200841ee83ed07ca0fa407c87410e920b0c0b98809100a07ac734935307aa0c946b98ab487ab39a49a98d7315790c968188975122a301449988f311160fac1f687c707ca0f742218325061a39941ea851117be087c195c529281605dc03d85ab1d6e33da192c13906e214c20b9cacb156e39a49f340f983d60fa41f583e507da0f74005808112ea25ec4b98c0512be2eac5ff8c9b01f205cc1958ad1159a26ec1928ac8865725cc5ff800b06562b7c55a910d08b209641cdc30d079215e450191f2865725cc4ba8933180a25ec4af839b17fe2eac195830d1cca34ac20d8b01221a019c58c84071a5e1c2c6438ef080cf1dac3b482ed00cd106e5ff87df08860cf4011880b0c02036463d83250c22191458143258886143c192439b97fe106c56f839b15691096293803888372ffc195830d1cca0e4c580839ba21a106a1c9c7df08860cf40118c3107250cf63ec851117be087c405940b0c121f1c2b2807b0f010cae55e8ab9136e1d4422183258a36502c3e3807b10d505ce0058add15e62bbc7a79287221a05cc57a80d90ed61da4176c4a1007103e60408973193625d448a8c05126607ac1ee87410e861d24402880905861f1c44588f302e60c9407c8ad1159a26ec56492df05d903e61ee841b06562b8c56f821f08de03e479c432b8a220c3473481eb087e0cac3808491202616ac23881770a510cae5b98929074a051c0ae92590b550c9655e8ab9156a26dc3a882ed888614a4a058f7300f610920b9caef15962adc186851d083500861c0800b00421c9c0b982ed1332213c0f442ed890620343ec8375096d07a681887c50d5e144c1b88e77153d05ce39387410e021c0c99d8f210cfe0a6c0f48d2b1f3e05cc0bc8117042a497a0bccf3b1b1e0cac10c41738e4e1d04381870126763c8414d8d2b0cfe1abc0f487430f8a25cc5ff837b02e6071c407860102f2009c5818d8f151505e639383f50842103c25984c082e734ac3938375190e009c10c86dd160500861c0802102e62b8c818897b12e62eac5ff8483101a204456887b10fb2180422c80d902f20e6a0b9c38100420c940f58173010225cc5ff8483101a20443ec84b70c0211640bcc40b053a1304291841108260bb40b0816924120b5c5b98d4112ad05ce3ef87c512ea25ec4b98933180a257c5ff8483101a1f6465784b708b2008c4df8adf213a43f419e817316e605e219ec86b0aca1c440228784804732bc3d987b108862e7c67b91512816177438880230c5d0c960058af3064a0cf44cc848f909e020219ec00b1e9e203440887d90c020cf2192c00b15ba2bbc818897b12e62eac5ff92871e9e20448868af50c02036622c806720b20e4a033c76b0ed200e40b3826b08221be490540218702002c03380d9004207c61bd837d06ca2a3c53a80d115790086040897317fe008418f848d081607c460b8d4f12f107c64b98bff063e0a74209841108b2029405c8f7127ba27620e3c7db096d00863a587490f4a22643e3855f0e861d040f581f1038e0dec1be8371059200840b780d1150d0b26308848f1125071e3d288990f8e0dec1be837108361f64407860100422b94258816e804314448188443087e14a44ba897f28160084499885500f6071c2b285f50831087e2888f2483e31d243a5854311c62174161887b0abe1d0c0f581f106f60df41b88365003e2ad41648ab320621f6c4ba897b11263014476851109163e8410f41f181a602e41e483070c810366005838100ce1d0c3a081eb0f8a25cc5ff80d9064a2c04013841b15a2393c300847108ba404c85585970e1248bc07a81f106a511c658c8fa70d5a08ec0774325870207ac005806701b21f144b98bff12ea230c3a18741064a066c18f8471092e2b3458187db1c9e0dcc0d38f9d1546353c930840f01de09048b244978c1e343c247ce4f096d11c63e2897317fe0c7c20d432581b21f144b98bff12f623b44ba8c0512661d2c3a487430e821f7c161854312362174471832506f60df41b8801f092e110c247848b0ef213fc88d8cf72102233432f8841019617740138470892f2b945438a9f08e7498463281bd06e50c963e2897317fe0c341b8841b0a22009c56f8aa30a520f2464040d980160364192934488971f6c68743258f8a25cc5ff8975118624cc099836515722acc4db87db064903663e2897317fe1d042258b01157a009c82c845908420f341b180d914e9112e099836501721d441e48307066603142944425908233da033c365156e019c1bd837d08472a240688a6e80cf1d0c57a8add0e822bbc818897317fe009c22c841b00ce1084032837b06fa0dc45448a6f08462a82210cb730bf9019e033872f053e52d4809926d26f1106e82c830d0726128424e803905020fe464143d5891a0e4a1ddc841058503660e780d8872711641c9841108264824034825f02c224da1c0c00b07762b5422583d50e4e507c35787c512e62ffc24187410e061c0499d8f21053607a41b88d2b15563e7ca5a832b08223cec1c043d58776112c56a808112e62ffc2418741062e0dec1be8371152629e455580d108460e0439684110e010f4e13193530b76) (ReplayFast.packedGroup 6 0x24c40668bff107e203424b82c28257143c0e384d7023e0bd41d785e9064e265c29e880d092e340447f82c3118222ac7dc40f988b2002c09e8163024207ac0f380f1025a00f426b81c7234e03e41d687f11ee20f441e785e50822189c21093fb04d21d0401c84830942265c13588c3028e0e2a07cc459001604f40b1812103d6079c078812d007a0bc48f9870b01f203bc0698d4f142a103a07cc0f91a2e353c103840e81f3093c28781c71aa6092c0be846d01f224c47a181f5020f389405240f98cbe198426b81c717fe22e424b8d010a86040c452822f068900f62878185007a047c03387d9004e181403f8999014e117c49a8903193e110429e821f1ee6036641388a080cf116406c80670942127482c842100720f340b0828111f21c2420982d6807b143c18383c9007a009c4cc8935120634a429e85cb018a1ff41388336807b0f24183845901b247cc250849d02c22e92011c58f2676113438093fb28ee45046ff803309ea160a010d3dd0c5a3cea00fc01f0046002c0108afd165e2bb4368803d01f20dec54c81070256144487c82a5018a40aca19412b8e4e002c22c840b053a123405f84c126760624843410780162bf436880f907920a9207cc7271f3e0bc42e58dc8807b008c3938021086e3c8433f80f9022e08549f6401f8046002c0108afd165e2bb48188973193625ec4768975180a1b445858173165232dca4b84670356086401e8925090a122c04f812b09fa041c42c837b003d041e44087c707ce041a01ec21907ba002c0108afd16162bb4597903112e6326c01181731652525c07a872712f62eac4f1843708723c8433f811704aa0d5471a8ac7007a0dd210cc0211616002c57e8b2f15da40c44ba8c050da225ec476802302e62ca42338de512e6326ca4b8cb703560b04393897f10aa2eac4f18219086e4cec4928ddf281612142458701013e04ac2e584fd0e823e7c2b28c8f18060eb43328419107a0d6a10cc021165e008c0b987271e4219fc08b8215054905ce0058173283e1b74a1c417380160b043938afd15da03e46ef85cb190e0a9207cc727086e363ca1c4023804203e456d800b02122c8457e8b2f15da40c44bd8bab11da25d449989730da2278c0118b2904ca197404e8b0b043231cc23081730e1602fc9f64219a06225d4499897b11da2eac04e8b0b0e1619744b986d113c613741b88461156202fc0b9c5110fba502c2d8807a817f116414e84112969027632e928708ce1372011c02101f2002c0848b2115fa2cbc576903112f623b40118365158e02fc2888529018a4fb45908aed060a1f049a98241145a297c0778a9914fe1aac22e85ae8047002c0848b21165e2bb48188975180a2494062802306ca2b1c0b9837115fa40c44b98adb05821f746a28975180a087c04385cb124a0314368940b161625ec4af893313c62ac41828d4f0786139404e837b0f023d0c16f8346813b1c2c388807b25da46ec3ce809d092220f4426845f10e5008e5768b2115fa0b0404385cb165e40c44ba8c050212249406286d128162c2c3438973193625ec476893313c61d0426c8365158e05cc10f8023055e0dc455891a7060a353c1e184e5050a1c0c3f8833282e70dc45588d4f081e090451680ef12a503e6005802102122bf459781730432002c0848b2115da096407c421996422cbc576903112f62eac36889e31652099432e8c73169a1c2c388870f22a2118410c876f03ea07544228529018a0e448678ab084b3002c57e903112ea301449986d113c6096410f85110a52502ca1980e515622284a0a80cd109a29fc8a880d12019096624680d884331b441b8940b156214442cf417395da002c57e8b21206225ec4768741021225d4499943301f205cc59482650cba1c2c26e895708ba4d4c438939a82e7039415240f995da002c8188975180a042449280c528660a941868e9280471d4c4148951129e387c303887b11424c4a010c00b00420f9401180f902e6507c71a82190d0e045c06894be83d30c1410a82cc82e703e4011872700420f741c08173061a35cc13193530b7600e4734832527d505ce1f4800b156e2ad48188975180a02e40a6c26d190d03e6011872700420fa41f583e507da0e0400581e912ea25cc48a8bff193603e4a0f8ac90d5e05cc10c8687029a093c08b421995a61b7474d41738e4e1d043a187010e062b4c99d90130d5a3c8414d8d6081f3002c39383e907d60f941f683dd06ea03e48868f95061a39946958c8723f103e61ba872707ba1d043a18749058639a438080ad20b223cc99d8c491a563c8433f8f9f0432482436e84ad012e2c0c04e83a8804700841f583e507da0e0400581eb01f205cc0118acb15a22b2471a8081088625d44bd8973180a257c5ff833d017d008e1ee83ed07d60fa407c832b03d6002c040897512f625cc4998c0512be2eac5ff83d5061a3994695839b04b20c34732800b1a560e6c040897317fe25ec5d5895f12ea3014499855f03d61f7c1c9832509c2008c0f8441b9a561234205829d098210440b080688047110c322833d0c22008c4054393861a3994040897317fe25ec4af8975180a24cc0f5839303e10f562af83e907d60fb43ef8abd156a110c19e848d0046036440592cb0c221974318432b80162adc1868e651a560e6c9e543258ed214ba0b9c381004203e40f583e907d6))) (q (q (ReplayFast.packedGroup 6 0x3868c28aa6819b0a9c9ac87070e3612aa063c0090e7202e2061c83708b2324a05fd1250011027e0b384a10981025e1b28ab50d962af2022d0990089019e1b7836d023a03440c5406392f20344759403d881612342be402386f2047200fc36302f9007621e89e4802b0bdc52240098016007c2698015001200740968023283e045c0618009003e058c269810b0e86008c26b8483132e230c4cc890307ca0054005941f022e071c00e812d0e4e048405f82150a223c8421b933b0e020e5c01e85891f3d00f6393870704d2135c1d683cf070e46ec1258b3d03d1008e00f800b09a60054004801d025a058c08587430e4e0dd43ec803d023e018c0118999101a0f740e083d31ae5018e4fb87271a561fcc324863b04f6018c26380770f7e15f2011c90302420dd428887271f3e4824033843700463fdc08e40678e4e3c8433f811706b208249f3817c807b0c1c1e480cc803b058c0858743027a1aec3938121030a143c01f846706ea0bc40e3941f09ae0eb46a98db5022e0f94241860f049e38744cc89972146327c6b488c3285a198c2b58699070e1cc415a8a4480130054005801f003a00f4a0f86dd035a507c36e818b0e4e0024033933b013e3e7c3248096813f4fec380876900720f3c1b091bb01c205f2033c7271e4218b49f4817927a500f6005803d013e4cec033409f8e4e1c1c03191411a563cec1ca8f9e80cf1c9c6c781ac803b0054393801f09a6002c00e83dd03820f9426b83751ae60c342728e651a563e7c643920900ce4cec2268701017a1da41ab85c30d3e0f847a940679b1e0a2a00ec121027a04b4287872702c6134c00e941f0d5e1b740d6818b00120b84033802700fe44144cc899b133e03d4481895f10aa027c694853d0b9603147cf83ad083204a4921811c813f062c1708727086e1204316878506f21d0408e92130596034a033c4590bca0bc4a5a83d1079e10448dd859109420d84135817d2076067c6c2401d8e4e0dd4013807f13321174481814d023e02e45be866a802b002c00f812102c6134c09e818503d6079c078801d002a0f740e083ed07ca0fac26b830d1cca34ac20d839b0fb2047c04f810b0e86031c3a185110fb2019c156906b0c12174429940678cba0bdc17c828f18e624fc4998c0500cd031e32e8df30ac2119423082f705f2012a00ac01d003e03c4005812103ce07ac0b184d3027a061400a810b0e86039408f80f908b2102c24684c1028e3c8c26b80c701e503e632e87430fb214444068999133624d44818d6911aa257c5e78b4d05f20c8c0fe82510a7d03ce22c840b053a106c24684c10a46104c1e5827b02ce00e40b482d707460b4c9b540e5803e03c400a810b0cba058c2698743003a002c09081e703d604f407281c7101a266449a8d6910a62f3c5a6870b03ea088405f851111aa092c52f932c81cb0c1c1e480c7019b321c695827b098d031e3a1870b0e5e214c20d89310fb2304a00ac01d003e00540d680c3823e02e406884a4812f031c3fc87fd1a5617dc31d80970f824d4c00c93bb04f218aa04bc7bf04850056061801d003e03c4005812103ce058c06680151a9e4d4c1208a5f023a025c1e8856d145a03661bc818a812f4d4c3fe8d2b0bf2082c42b4015818e135c26981c700160484125840901b21ff4a5a83d1079e034c052858f0bd6025c3b5803300720acc0e6811126a600540e140978e06025c8c18d6127ba1ab43e081dd039a16e206cc5110b9634ac29c901d11fe198432f8bff11a220346298d01063e1d04025829f02a23222066c01d00161cbc5b9872d258234ac1e880d91a9e0c149a980cd048203bc73e86ab0d4e13242bb8571095e072c32940d981a603349ee8477086a1be49198106819b1f049a982072271031e22c840b053a123405f8a170982104c2598b728187007400f803d0172027e005830d014e027c19290f112ae02b40199353074a12c490483cd01e6025c06340a787f2077c3b4847904a639f201ec30707920394631813926a60a0c71e401d803e03c4005812103ce07ac0b184d3027a0614096850f003a0f740e083ed07ca0fac26b830d1cca34ac1cd811f007a042c3a1865d250e36f449f88071266301448b806790d22f3a01ec50f03d6019c3ec86051aa61f1c04f80a7221a1d04380803d0a31029e4cc80a7126a240c10f88a0813f0c345b989291c820e941d1815902ba1bec140803908ea1a9401ece8501dd0076005801f024204f4096850f01e2079c0b184d3030a1f7c00e810b0e860c2c94390df127e1c443878c051a52060429e401d8016007c090813d025a143c07881e703d6058c2698185007a071c26b8d53019a009c061860500fe26640a5845f126a240c29e821f013e007408f844101b1007626b812d0242030c28780271332240c29e809f018a34a42e580f1043e24d403f845f01ea469c07c87fd075a00746a78c65060a13944d3401d804e265c46184d7030a092c0be834d020a007207cc70b0fe246b47a140cd803e002c09e84d302c604840f581e701e204b401e80f9023e06b406681b702561efc0718fad08261312066c0cd001604f42698121025a00f408f845916e6062405c812b0f7e142c07140cd801604f42698121025a00f406682f082570dbc0db92391c5e0b1408e40cd89ae047c17a81c70a1e0614385846d0cc2197c0958f4312ce) (ReplayFast.packedGroup 6 0x11f430e8c8b09561c7c3ac87052432286a261c30d0e3e01442ff908f03be00e47fd8db70b5a103c04f44a98e16172c1ecc40b091a177c26780770826161408d92f102310e2638f91131f7d0be636086bf150d0b7e3738e0685af30142e78cfd00050afe254806884371b9c38f821b0b260b5a10dc6e70e3e1f047038170837700e423a9266827f135c26981450b9647141ed821b0e4a09ec4c589850e821d343a7870506362ffc468849105f20e24156408f861a038404783fb021e073409f83d9037602b43cb8652811f1d6404780390e020afc7f38ef6857f02542794015825a109428b84d30c0a0cec0858145037e047c12784c3057e1654192811d027a11842338d6510ea0b7c3a780148987172c8e2821b0e4a09ec68542bf849e04b421285170c0a0cec085811f0986047409e846706463594230887505be01fc15f80148987131404784c2898b0c341fd810f039a04fc32a81bb07b1130e3ac80390a0e196c32881cf09de385a212c4010876027c02885df084905360d382c28027004c0a640c78026031a115c0130455099e0098266896f004c31240098012004c278419980260662258c0130bcd12be009852c894f004c2a3449f802614da0f7c00903dd126e00992cc86d300241b44061801201820e2c013038904de0048136849b004c126448b8026168a242c0131a8912060048da88053004c014447f80264b12238c013127911be009889288db004c5ec409b8026026a232c013188d1186009898688bf00248eb445980264d6a220c00911ad10fe0098c2c8873004c7ba44358026343a217c0131a0110ae0048894862b004c18a4421802613aa20dc00908fd0876004821c8833004c90843e7802650b210dc00904350f8600991de87b3002468843d5802641aa1e9c0131b150f460048de6879f00249bd43cd801238fa1e5c0090f910f26009943a8787004c4a142a980120aa21e0c00929f50ebe00491d4847b002411e43a9802638c20ebc01303ad0e9600992e6873700248ec408b8026022a1cbc0091f2d02d600480b4836700240d941af802606ba1cac00920ad0e4e0098f7c8723002497f438f80263fba1c5c01322e50e26009884a8133004c04c4387802636721c2c01319710e060098db486eb004c626435d80262e321adc0131b0d0d6600983c086ab004c4ee433d80261102199c0131aa50cae0098b6a864f004c845432580263d82191c0131b190c7e00489e0863b004c43b431b8026235217dc01311a50bde009891685e7004c70642f180263882173c0131bd50b7e0098d5485bb004c65142d38012277a166c01310150b2e009880c832b00240ca42c58026169a161c0130b490af600985a88567004c1c442ad8026203a155c009158905160048144853b0024557429b801229f214ac00915f50a4e0048b2c851f0024593428b80122cd2142c00915d509c60048b0884db004c1c7426580260e2a12fc013070d096600483d884ab002458f425380261f92128c0130fcd090e00987ea845f002454b421f8e320b7210cc4010876133a106c42b041710cc05441fd87fa3e42047c759011d07d600987190fce0a4c33841e980261eec181809b108e1edc3e88e5d11ee20fc24a842683cf404c35641dd8bca35c20e5c2e706b9071e0098c9b17fe145c302910d189a026c823823e82ef03742ae40f38026326c5ff8517004e443404d90bb057e08fa070c0e103d6002400980f301e2051407081630e1a048408f81bf07fe02bc4c58f75126a240c193906d0cdd041e00987d105862fc481340f3a796216c070810701e600241b8916c820f03cc1b8800901c22abc558820d15561c3405c89791d660dec12b8a9f0f8a041c221808712ea502c2eb8933185205da0e1c0130579038607080f102f2042c32e8121023e04f405786b5038602e40e3850d0a1e1444096848d182e12920e3c013285d070e35a865d02421eec18d831d181506de2eb89648353004c30792cd0352388a070d3cb00ae03820cfc5cf00b205a2028c16119ce0142070c371154e2ac40bc80e11552067c031c063017105a60b487c483573c448f48295094d067e0048013155e26cc55181070f8a3d844ba897b12e630146148bab17fe326c962809b10da1c641cc82930fcd05e60bc811f0172478c33541818eaa1b844978b590b9105e675991e3017105de2fa8e5482e717941fa847b01c6346420787c082d3000c4ba415d891a102c2bf4159899e104c12f40138012004a0a6c0f1024202bc9ea414b8a4613040b380388273150c45190c0825735740544129908219ba083caa10a1e2a8a07cc5111cd5033625f84aa8013002466280cd017103ce1b880b281cb042c5cb813c816f40ac10a803b016d037e182924e80431d9c1888ca50e06091482f842f2676008480940cd801220ac1c240c78a22301448a853b02ee2732061c52b081d02fe1b282fa805f31144e3400b881635ca004c00b0012031c01784d30242033439c80f1023e03cc05f80670e72047c26b810b0cba04b428788a7121a0394061402f805e002439c82a4805f002406380f9224a033439c80df12e62ffc061837100c600ba066c721106e0332082c1ab00bd037e06f82aa819b1fdc066845881cb16cc09e40cd8e721c8441b912517d21fdc0728e13019a34aa07cc00901e71c843aa870301cb20dc64982f31ccd)) (q (ReplayFast.packedGroup 6 0x103c1039048838b3d9400741bf8b9e3f8a0d7c5cf15fa2b2ca0e8aee834b003c31981170b310686007859501d228a4a22855d072210b422a419993ae05a457b4197801e0c144da8a2901d2083c22f914502e206462ad844f1801052e955800e826305a45374061801e0d2c10a902b0d0a153c030412f801e1abc36086b925ed047e7c08f4e822b003c38f83f50e024f743e0840f267618b2080cc5d001d03f62288729001e4a543428215022d00be01789c281cf104c9ee40e385f22b9436b8a9081c3102c05ccd4f001d027e3a1809e8167003c200843b0432104c20888332229022e181882680e312ec456406792660bdc5ff8c9b003b1214359865d1756531c181809b02622d2400e81e880b717641dc83da809b1c2c3ac87aa802b003c1088207238a0642008c319001f0054008868700b6051408f81bf02c602e41b6836f0316047412b812d001e03f474284d307ba077c02680e101e2039c38682e50c0a10ec2ef400f80b6135c00a801100b6047c007802d06da062c05c836f023a095c0a2816316de03c438680e103d60bd41ff898b116a24d40df859503322614460812d0a2e1a1c0cb818506360cf432f876720be404c18f8709095a09a442f935e801f016c08f814500e2265c1b6818b017200441b7811d04ae04b4343819709a601341f2800f0906038401386010e82079c10c4063881e023a026c01100b604b400a8163023e06140a286dd18d21d0403184d700ce0484287804d121a327c614899901160b32033c05b00221b74634874100c6135c186823b16fa38641ab80f5025a0dfc2c6406380b6047c0a2807108d5016e008801506e20a740598aab156202e475989790476095c54f8aa30da240c44ba897b12e630a44af8bff03f2016c300860501c22a9c200843b25d62a749eb814a80b700541b88aab01662ac40e2829d1366004490087411d1a027c8868d0d0b1a2a841e18860809b0c34900823b16fa386422e8bf8802302e400a806302c6042c033804d0022018c1b6818b06de047409784d705ea042c00a8163028a06fc01680e3024212bc08085cf0cc619944c58985120622d4460811503422e2c0a2801502c601c44ad805b0cca198c0c288270ec60ecc3b7871305b60ea427d804a83430bd43a38745034a3da4025412f87fa0c3408dc1fd06a2028c087816481c7018c026801106de04741b6818b005a046c0968517021600540b18145037e061426b82f500e206844ad80f1027a038c4c589850636230446886630cca0454097805b052207fc42f8393058a0af4457860311ea124a097c4d7002a058c0a281bf0e8e1d14444804b115605441c981af050e0f748e2812e81c7018c026801106de047408d812d028a135c085802d06da062c00a81630a2e0bd40d080f10b2a330c19583ab0e16172c1968213025e038c11982091032205c90981f30e02114413c8ce504ea01a2148c5d30baa1dbc42f8290834b05143a28889009622ac0a88f7726bd068632e92eb05f6261208dc063009a004408d80e10c3e0dbc28a8c170239046e026861f183e046c29084a30a95018e02683710021013605c8063002a058c085804d00cf1aec09e404d80c6019c096804d0242134c00a816302161d0c08f8185028a01ac0d0898b131a2614481895f17fe10bc87e82cb038a10543e384b50ede17647db406780c6019a026c063023e0dbc08e836d0316134c00a816302161d0c0d98145032a013409681a5054a265c61483ab0b96140c10941a180c60514085801502c6134c035812d0e860cfc0df811f030a02641e1808b0f3a0b344cc88b51ad2300c0d081d70cca1122166c42f21fa07143e842a5802a0b348868601080210ec26784c119ca2ebc328404d80c6134c00a816302161d0c152899709060132152c11f028a01c4026c04d09ad018e05c806305490a664308e8c80c70cec00a837105322aa4555806306f62a8c3e282df153d04be097821285bf25cc5ff81a9085e101a16bc61f0b0e37c498f42b788ea3002148c8a90725084e0b88c4283ff1c4c27f83a883a7115c39484110bfe18520d6d01113320b320d2c4d3002a058c0858743023e05140d684d7049e01c4311813d127e265c35d8467191e112c80381c507e5066614381ff238a0ca415b867482f3136c039417787ba126a09fc60507a50376205848d182d027e38a878105220942048c4a712e9022e1ac83c301161e62047c09f0bbe00e202fc5cf04a6261446882c4802b05e402b805f023e1294262805f025a042c269811f01720db40c58015011e048409e86e7012224342d984c3071102460c281450eee01c416b84c309ad023e373871f0b260b7c340817101ba084c924401580be042c262812d0172047c1b6818b01c204f423380f10d6a19742ca8145037e134c19d809109ae005421285170c0a04fc191808f0e163a3c0cc82e5131624fc1f583ed067a291463740918cba16541f282f500e2003c1a6893f0c02183c306843b0432068c7f3841303a605da02fc97906e22ac42628aa3155202e419d8777024e0dec54f84670d7e06940d4809112f625cc30688ed17fe116402f409183520242262c0b900c6019e033811e895708cc45b427d973209f440e449187f643da161c741130a1c044688491058510c60a889e4810b02143108df1023610c223ec5870a42154c22888032002) (ReplayFast.packedGroup 6 0x76007801d1c6a50cc155804f023e04bc10a924f0dba3294684806d0f7e1c2c99d81b124ea1d0411c83c926aa265c2e58c29037e0b14267412f803a0aac0178317017e0d24386806706ca0f3208fc15b001d013e00e9433005e0c5c1b28abf0e862ad45e883c8803b007412b8212806b003c4da8a2908be04d200ec00f005e00d400e821520563c141cb80c51dfe0e4434284372676114c01d86330f8a25d44b98c0517fe249408f84210a8243e430085cb0a22133a00ec00f006a093c017836901da08f431983cb05760074027828a806b00d4007405b825e495a026c76908660a7a00ec7c512e6326c5ff897b175625d4499850f009a095400e828e809b30a402d804c8183148420e40678f8a30ac128401d8cba0072027c0110a1e03b43e2897b175625d46148c05126625cc23f804d16522c845978c4f0cba013c0fa8485068d0136076893318f62ffc61483150896091c59182bd163500be007804d00ce2e4c0528e3528660aac370802f038a493c6528d09042a4f7438587350852030419c81cf03620eb41d782e50c021e32017c067009a38d4a1981811726029415586e103fa0df404b802f093618040fc41fd801e09bc2ca80e9076a51149ee92490ab2172c94e8429075a16d435241819726060405241f78bde2d649a94067801e013418291e304c2019c36c81c517d601240fe8cf303ee07840e681c91fb61cd403480db089a24620fec00f0db22fac182875f1a0a4a4415b835080cf003c026806723c609841198191024e0c140248613005e1d540828cf306e6073408781c906a63f6c673824107ea036a082c00f060a3414219922f069d019e0078305009a019c13080bb9e1a0b3c52f8d051c2209049a98113185e07f2033c00f24c2319408c8d05125900be02686870eee1f144ba8973180a00bc00180f2809b003c0828b931c6a50cc026820918ba0d9405d8ab3157e26dc55c8abd0ea22adc4ba897b12e619740334209801e02945c9815b84de0ed4074859527ba5114924855906424a72026c00f055602945c9858f009a1b9c10a8e771eca030419c8b870e160eb41d781cf04120b92026cb93014a0aac026858f0abe0df43bb836501762acc55f89b7157a2adc4ba897b12e630a40018bab17fe30e4485840b091a1dec241846f0b961c2c3a0819b0bbe13040ad903b1c850136007858f04de0ed4074858b25364f742ba84290afa0ba494e86010c4218ec31c804d0a110aae1b282aa820b0414130943902de47dc07182612952049c3bb87c512f625cc4768bff06aa0dec22c82f9150d08ce0078a29136a0d2c0d5c45f034105be00782cf0cb2163c042840c820b003c182833b049e0414147828b06fa0a6c137863302120a541e7828504e2120412a8f8d0f8a0c940d490ab0cba25ec000cbab00010416007823302de041416f939b03561acc62e8e088357003c3e2897512f625cc5d58bff18ba0df4602802f185229ac5388a7514de0edc17a410582de08cc1278777024e04247c68104821327f400741058f8a25d460281ab020a0b3408441ab80221f144ba8c05005e25cc5ff88c3185224cc5698b2916322b9457a8b031ea20ec424183b71276143c18a847f092e372c24282c705720c0c12f41058f8a25cc64d897b175623b40d58b0b16422bb41608afd08ce525c32e8cf117ce378408241ab8f8a25d44b98bff12f62eac476845903562bcc5808ae3062a0be20d5c01108b2230c61489330cba4ecc23682ed07ca0ec472782f705f22bbc16480990886069c0d582b285f3125c1eb42f79852526c602802f15ba2b7c17ac47f092e070a176c00f15964b7c56484430ce505be00783050296003c31982df05da003c319939b04661ddc0b781f18f8a25d44998c7b06fa04c20b7c00f002218cc16f855f049e1f144ba897b12e624cc6028c2911862eac5ff816f06fa07c422c8a6b08461974221893b1c9e0f941d880990c6206ac30881a7056508ce007830504de27f416f823305db1acc7044233801e0c14137939b05be003c00a830504de093c119816e85bf0df453b42338f8a25cc5ff897b11da1ddc1be845914d629c4225835507ad00560078581060a09bc2c38df124ee0054198825905d250841198237061d06461bd822e8277064409d401d803a0f82166c7c512ea25cc6028c9b005e05a457a8aef08c62b72162c49d05d90afe24d819f0c0a2bba15ec3b703850a96007802d0a2e08ec9308c65080a03d49228d3e8233003c11d8c6504ae49cc0238187023106360c4826a8167180405940e7801e039c05c8173081e3cd400c82410612280c493818d024a1bec32d865509d248520b9c00f060a02e40708173081e48fc3ad80190c5a128478b861a837f06fc129412b9852016a037c00f0816123403792a7054a4f742c2841302550a96007840b254e163c01e40e7801e102c246806f01ce133a010c021001d086618887670e060864122901320bd0a76007840127d21e4415f855a85231b640e283771ac2292a143d2eb15e509e632b800e811717542e9876f01160a4213acac915962724568410995fa04241c68b0a81e72b7457e80f315dd08660078521142e353c3818545048a49ca109c473001d0826300879e82b70fd40ad936b096507f6007865914be090463080db26cd07e63aa86e10bc507a620080b88187030c6a741e7801e)))) (q (q (q (ReplayFast.packedGroup 6 0x352183c4d508e10c16385806685f71a1499d844d2282036a018c0570061003e1f8800e816f02dc00742f991ba003a06fc0df001d004600885f485ef18b400742f59e0a003a0c3c187001d0bb62c0800e859f0b3c007427f802209fa175c545001d01e603c800e85bf0cbc00742d1983a003a020c041001d09de13b800e82eb05d400742cda49e003a164c34b001d0a5e14b800e858f4fa400742c1a53a003a15fc01112b90af678c800e856f0d04007426f84de003a02ec05d001d0a9e3be800e854b17ec00740db81b6003a151d3dd001d0a7e32c800e853749dc0074299a52a003a144d3ef001d0a1e5e6800e84eb329400741c98392003a12cc011068d095e815800e84a34da4007424398c6003a11cccd9001d08a68ee800e842f3f2400742158736003a108c961001d083e75c800e84170d7c0074209866a003a103d445001d08069ae800e83fb494c00741f798ca003a0fad261001d07b652f800e83c344f400741bfa27e003a0d7c447001d06ae628800e8327342400740eb81d6003a074c0e9001d063e182800e83030cc40074169802208020a5c337001d04ee183800e81ab004406a40f3878a003a071c3c7001d030e10b800e8163083c007409f8422003a04bc215001d016e103800e8063003c00e83070062052c0c8800f003a0c1c018814b2872003c00e83070062052c02d809701c5016e007801d060e00c40a5805b012f2e4c00786d9060e3c649718733012e0baa02dc00f003a0c1c018814b00b62e4a044c00f0b1e03a494d85210b9a1144a42405b801e016c00e83070062052c3bb81271e320d2c39982cd00ba0fc452f8491286a07b49ac40878186003a02dc00f003a016c2078c62805716b4015403181120644044803117250166007843b08025112018c0890eee00c40ad805916422bb457e85110b9e021a02cc00f02b6184c093801d0276016434387c5013e10fc4b983ad016203ca02cc00f02b6007418380590b1e01747868113059e1244019858300ee2eec5df413b8276056e007801d01d216544da8a2913e60a9c89e91c50452157202cc51f024e04ec02c81690f8a10fc15f8af315ea25d44bd8973077a0fb41df8bab17fe070a09dc5cf1ff100ae007830700a2016c01540318112184c0189438812f0fec9b44031803a00c402d840e8113007409d809704aa0a2c14286cb0f8a25cc64d82ab001e0c1c13782950a2218cc04482710c0a0e5204bc00f02761ddc093801d060e09bc04b89e316422bb457e86cb02d1025e0ad8081012d056e007801d060e09bc3bb812703021f144b98bff02b6063c2e7809e831f003c370801d060e09bc55b83e905ba009c165860115de1d042c781f68303003c00e830704de1ddc093863301120b320adc1270f8a25d44998c7b00064c4204fc511013d04ee00e8133801e0c1c4b0805100b616b4015c40f0056023c20889f4821312341444089801e1b8474281e118c9016e007805100b50206007801d060e1abc7c68e8504763a8a03ec00f040e0c4a018c01d00a2149c018405b850624dc89e87230c4d00c6018800f003a014462883dd07f6126c01c8601041500c6007801d075a44f421f87230b96022200ec00f006209840528305003a08548158f05072e064c12c82a3095602dc3e0401d80fa00c4704805b01021554362870d0039020601880a504f2098203ec03100770df414d401d803a04ec01640318076016c289800f0076020400e807d172600b40c88ff90b9e0c1421f8109075a085c1078031093104be15d81688103003c01d8b93144601f201dc00f00fa00740168215052e020401d82ab052a0a4c142902b072e144436880c508b500ee007808100fa0a5c10a803b26220c5c08486d102650426007801d005a173c21f87c5075a25d419c8c05103500ee007807d042a0a5c1828f05072e0e44342845300761f02040c00f00fa0a5c10a801d005a04243738c9505562e1c5a2870b1c4a10dc1d693110b9e090c4c589031fbd01f600e802d0102064402d807d1ff2173c1d2848f131501f6007807d0103049c04082ab00b6047c097413b9b0606fa040c00f024e0074182826f0c66016c040897512f625cc49988ed1756326c0978255052a0a4c1428271013a0a94147412f810225d461481eb003a00b40cc827509c60a1a04fcddd004a05a2018c031090d016e02b801c805f0eb4033401d805e00741309439172606440978bfb1ff2016c04f8513017604ec8fb40bb801e0c1405d413b8a1e1f1415d897512e630a45ff8c9b062a026c123409f803a3a6a02dc01d172604ec0978ff9005e2fec0c894392952016c3a1815b23ee1f141e982bb12ea25ec4b9860d1852257c5ff83c3013e0a620adc01d172605bc130413b801e00745c9943904c200bc09a82d1005e0074a1c813519a604bc0c88b9323ee1f144ba897318522ffc64d83a5035e02e400783050a1a103c120834f06a6341449680f5187a346209ac19106f61a72097c00f003a2e4c13080e9136a28a4153845f04b2063c0979247009205c409d412f801e0074130807d972626d40d58a28803b003c00e80a5060a01f4097902b1e0a0e440c9914308a60d7a03ec00f003a0294097821520563c141cb82ef01d6011c03e89f904b104be007801d014a0c14017804f047649846328d05125a06f408c919b08f6499a027c37d0835) (ReplayFast.packedGroup 6 0x9ec3334005800a00b400680258a22173c00e83830f8a10fc6ee8975077e0ef40128c05185224548648253097201543d088f7111e0e3c20f8178801b00bc03240058012013c0178031003a1ddc032813300121f144ba893318f625ec5d58915185230144b9801d070603e42e790c9219600340988099077a14e412980c9097200a445680550f4200141f3832711ee223c03984df008900c60048031009d0196004936e806300c43bb802f001207c2022c493015500c600e800900a20294205813b0922149c1068038805f002413c8bc4801b2c0c0e38b288017182c1fb82ac8013007409d803100120a4c00582a9011e1b4c166822e8017002415580090322002401780310526007406f828f050a40c44b98c9b00160104068828b08c609c2005c00d001200bc06f828f00620a4c142903112f6257c16d824f067600b4005828b04e206a4203402f80120114004825500620a4c016828b001609c40f483cf016a25ec4b9837517562ffc21784350a8622940c8801d0276093c03e802f04760c249eb81bb051900be006833b001200c4220828f02460e640ea822c801b002400e813b005e0104145806504e202d430289730936326c0064065801203440c8402f805e007415e81d3003900be004802f008b0644004801d0062010414580d104e2181404381ee805f0024016828b0062019c14a825505260b4c0058271079e02d44b98bff062a10d421787c700f60f44a05400b80160072004c01d02760024357802f008a08a45c94045805e002401880be805f0024017803103d6037c2894009808a0204004831b013600260408045003a01040338009093e2bf2004c01d005e0c2400482bd00ca3cd40484009808a019c0408009093e18147fc802f010f05dc0fa4009808a019c097800916022bbc2e7835a810300bc3858089061e011400e8031005e0224043870b29f2020418c408781121c2c017830f008a02743028089010e1c3455e83e909350276044809c8137007409d826f17250226385802f0062007413f83090112026ca7c4089803a00bc184870b0112026e15e8091a1e248fc731803881130074017830900ce021c3868045001200c45158b01247e1f143028090810f0114018801d027604bc1378bfa810304ec3b3895717b9019e00e813b04de0b240ad4045805e007409d804500ce1abc0438b9280cf01145c9801d005e0c24022802d061a50e40448081008a0164033800923ed022602280591ff10206022803117f501160178031003a04ec1668045017e011402c802d0112020404d9433013a019e15d87c50a1e019c4ba8973180a30a45ff8c9b062a060c1e18134813b00248fd409b808a01649884089808a00bc00e813b059a0504040c031062e0116017801d02760b3404081f507f20fec3e2830d12ea30a412985cb00fa018a017c02f008a3fe404d808f0112127a04dc01d023600bc00e809b013a2e4c020c13b07fa0d4412881651352028c6008527008206240b6409d81360114067409b808a00bc0478089001200c401683cb047a0aec3e2897512f624cc614895f11da2eac04d813f0446089c0b5809d060d026e04780890062011411e80090796019c3e28975180a060c4b98c9b17fe25ec5d5850f05762cbc5918b1b062a026c1de886c808b0b24017815b172500be0478089003a04ec13780d7063600bc02240d7805e007409d804501ae00bc00e813b04de033e04780890062127c11e402f803a04ec0478089005d011601680cf003a04ec137808f0112002401883cb047a0aec3e2806712ea25ec4998c0512be23b45d58183027e088c113809d09aa0ef420b80450f0d04fe04787c512ea30a41e1808900ce30140c1897319362ffc2878315026b026c2178152819f007409d808f011200240188b2f13ae2c8c58287c500ce25d44bd8973075a0ef41df8bab17fe0b4421a81c31635023e0188efe8113023c5c980cf011e1c2c004801d011204d45318d7309ca31d209ad439025e00248fb813f295104be01881270331022600e80890237074c15e40cf85920222047c0890e16007409d8297019d0226385801d0112023c08d8a6307fa09440b2895718e9046e0448b92811f0224018813529f10226018801d027609bc5158089011e00b40a08009024e067a047c08900620c4a044c031003a04ec1378a2b0112023c06bc3fd0235023e0188a2b0012049c1e594f90c0a04bc38683d3163102260048031003a00b41e587c512ea301404485cb08ae16b468f81e1018a0b02044c07d081e4f5c04740098062007409d800901121abc11485128113007409d81a501ae02245c941a580623bfc00e80310012069404482490486085c9a9408981120074004813b005f00bc168408981120024385801d04ea04ec5c980d781ae07b2044c009006206945c9801d00121c2c044813b019f025c15e82fb04110026004803103d60c7a004c009019e08e401881eb06310c7e00480cf04720c6e18d8d8304a50c6e2e7839c863300c4093819902831c349a24009819e08e42c78031003a04ec06881ed1e1a044c167849100920ff46308141006603142c1847909ea13b411e8d750011033e2c7801d091a102c067803101ba00b4189c365078108e600e813b01d209bc51a8f850aea17c411c820113e6199a187c27517250c3638581dc86130fec12840d58742)) (q (ReplayFast.packedGroup 6 0x5c0968015800a0004080818b03b6161c00a80850eb100a600284d7001a134c085813d07ca00a4021812c8053000438f8741008a030c17782a30a9a060200ac0010e3e011406182ef05463ccc2c3800d010a11f42a8854d02950036012801d00120014006812d000219a4269810b0eee135c1d883e5002a0484080818b00521d04241856322ce26644cb85d70bb235a461488c3115a374c3dc85be8053005408a8000802b001426984d707ca00340968001021600542418999132e35a461488c3002f0014004801d076219a43bb8101031604f433687b91872242c6e982b302f601c200ac009000a007420084d309ae0f941d8800d025a000408587410e3e04043818701031609a4208813d053a1b0c233843700b210ec08e8fb311d2239c461884903c60992006c0010202038406940018012001400080f1001a04b426980170c0a04842e780e48003001400680170002042c002812d09a603c432e80290316005488689991ad216fa00ac00501e2134c3a08015006300c404a91c48063165407482070aba05c41418a3280530014096813b09a609bc00a910d133235a4943813c802b00140048029293604b428b874d0e9e003c12983db077e0052007c009003a17542e98799001d00a6002812d1316327c231813c801f001408e812d0a2e003a00ac0050012007408e812d043e003e23087d0801b0014007811d01b2001400b800102160054108800c802b093c00280090242173c28880f10cba04f4057802900621ad47ef90cd0e321c5c48181d91316026412c400d8b0e14848e2829b0aa6339c03484bf22820032007c001002a034c2c7813b059e044c14f805d001e012401981430b0638640c081cf026d005e0128000802b0014000813b0216134c127826f01a205f401280150c1618240028009024203c432e813d015e1ad411585430fa2227c00b94672319005e00e80090e32087c04c83bf131612bc49a82fd02d22f3a00ac01d0012001409080d102fa049c3bb894505b9000600280010316008c00280090002062c26b80f109a6034c0b7812d046604845058009003a0014096850f02161adc32e84d3036e119426b8015043a43fc61c874d0c1e262c4c689850f6e075c24288f70606211c0258495087a109a00ac0050012007408586b70cba134c0db812d08ca369c2ec87990116183c30687d08003000405280050012042c0788015000201dc09084d703ce021c096808b0c0202bc023812526ae177c26784c1082642e46a19207002e538401c40178372005c25e408b8012001400e812d021619742698e4f220243fc4cc87190e2e176464f81d70ede3f1c181830108d1021e0028001002a042c078807703ce134c2af8047030e021c04585cb0b5a0874392809f05d21d043a6874f04ba0fd4308823702be066c206408b891a04241ec84c1082612cc6734087800a002408580f1002a01dc26b84d3220212a487f40778012001409084d309ae0ec432e84af0b9e144486583030602087487f898b0e9a1d3c305890320b6012a000c0050012007400a812109a6135c1f283b1021603c432e8077025a143c000824b049a08940eb89850c1e183446289991216026412f83c9043e0ae43e84001800a00242878127049e03c432e833b027a1ad423381b7064a021c30780010602068c045812b127d000600280f10cba0c7400084188117001400e80f10d6a197415f8c990345021e4468e4e80ef001400480150242135c1d8810b01e21974269855f01a205f412584af0816123409e86b50456021c03b85cb043a30e43a689850c2223040d38d7c80ef163c08480770079021e002800902fa135c1d882f321fe265c2e588c30b35005600e8009000a135c26983e50762042c078865d010e00540968605069a009c88090ff060226644cb8719193e230c0458fd30279005608f80150149021e00284d709a6042c0028087025a14d4078813d0166002400e83e50762393c88090ff1332265c25d87190bb6327c461817b19e21eec15940878876161c31b4029800a00a40904031800a04841ea813c805333ac09e401d800a0612004c145000b00a4002801d010e04ec1664005801207ac0024009801200c4043c087000a1abc0048174811303ac39a8298810f3e34002402b8ece04ec0154081a6a6090a03cc0790e52078417a839f0542236a03ccd7307fa04ec05b8c7506ae01e405e407d82760ff47208bdc8077078407180fc800b0014004803a800b01f4002800904c2007404b808d048501f60028009003a0984052809705ea06fc1d68451060a1a1203dc0df0db21d540aa8fbf04e61a92039c61700cf103c12140658172103c120821680ab04ec207821705060924118805503c23db202ac7290c4d01460f0813b03560e8c0b093de808b14842c3829b018100be0708d7326a6098c00c82f7019a4502002c009000a00ea015c2e30125009601580f3027601440bf802a800b00240178005005a00949b74005805200240028045005e01540ca80650149016e09d805b046a47f2032c23b003a04ec00481f507f64f5c01c92672906049427381d080ab015400480a480ab001400e813b04764f5c2488e7d007100be0028009005e0dac00e813b167e00243218bdc809f0bb46b940458012098400280090063478c052402980120982002c009000a0982006c27700d2) (ReplayFast.packedGroup 6 0x4472a400d8002000c002800d0e921d2c09081eb01e20054127850f0026006432f8661126a22ec64f81030ad20d143078138805f0024002817d09ae00542009101252618040a3843b0981009600381f703ea06f491f8119042500660018009003a262c4cc82f1048d00560018009000e0014385870d04ea03c2006c687000f00540698009000a0064016800d027600cc01281210b9e094c4c58903000e3f7c21b820a801b000c0028009003a042c09e86bb0066009409085cf04a626344af82db04b626144608511002a05f426b824b00760934949800d03ca198c2184019800600240028033004a048400a810b09a60704017874326aa459c00c85cf00ce135a019c01501a6000c0048005003a001c385810b027a1aec0128121002a05f404b8685086e4cec019802d0b9e1c1c38082690e8200ec8a08081025a119c7ef871d11fe180c5e98c9b1b5e300c398869880770014004801502fa135c12583b107be30e4810825e80670014001801d0012001c38580970d0a10dc3898715021604f435d8025024200540be84d303821d0c1658999132e240c6b48c29122a391404c876f0f3a23c4422887d0066173c44380d50a7d00ce0008025000e1c2c04b868526761c04a3b93eb09ee009499d8007012e005401984cf04d61efc02a930b041100ce00180050216134c3a185cb099606fc10e402f800600240028007004a048400a810b09a607043a1935522ce173c26b80550d1d001e000801d000a0024001801502fa042c07881b301da1c3432e802d004a04842e784b7070a094c17f82fd087a11144c5898d130a001c6b4895f0562234447b84d50096124c00485cf0a22053491b4025802a034c00a811f0149005600a8025005a00bc020803b007a00cc03c403b80020054012802f007601f2017c009000a135c012802d005e0484271898b193e240c2e78511021604f400a818f0f8200cc09684e508ce347c2b580c501ea095c8a24033804a0be400a402f80020014004800309ae042c09e86bb002a063c5ee8b3f04f202c4096818b032e045c233811d0d021a0c38584371f6625544744025800a000c01280330242134c09e8015021600f4021812d0a1e00fc1c0802f081e180479a848902b1010e9a980b8807b00040588289033a07ea012c0030012007400284d3021604f435d803300d604843a1801509ae08741d883e50906459c2eb85d91332265c012876f193e35a4461812d196e119c306860f1c3a1a643e382b504bd00ce0028015031e0b2408e8379031606bc000818f00c20adc105402f800a074c2ff81df00a1009600480050e16038401785cf043900560008005021603c40d980ed0cba00b400b80150316008c0168041042a068200bc0050012000c0788121015e173c1c240158002002400180050366005407d813d005a042c078865d0e1a03b40c7826f05da011c153925504420b5c096851708ce413c63780f5127e0d4461483fd1216135a00ac40303f9000e000800502c5000600080030db200cc00280090006000436c80150242134c012812d0a1e005c2e7860506ba0b7403d817c804b001400484d30002000c36c8015024200940e0803d0a22173c1ae82cb0e82463c948806d012e09141bb403d80de0002012c015000201ec001c057000a002400e802502fa005c00a81210eee134c0e0803d025a3324882899701fe000a01ec009000a005409080170b9e00f40048005000200940e084d302fa005409080170b9e1a1c3bb870b0eaa010c05786090c163f7c47f890317fe262c1658c3907b608fc26b83ad055e255c0569353035625dc30c80a480870014004812105ba129c4cb40258012001400a8121002e173c012803d815e3f7c481898b04a500960048005002a048400b85cf00021a1c3bb827f23c6134c0c580af007a00e4012403d800a008a01cc005053e029c05d4025825a34a40e388fe802f00940528005004a047400b80d8804b00140168039007a07040698005001205f4016812d09a600043438777004a135c12583b100861c2c949890b2202459c0d389850c1a08fc46082b904bd010e00087550dc207e40e582c4807b00e4000818f005a1d548f18025020a01246798373021e07340e48fdb06a6339c12083f501b500e600080dd0816163c01e815d08f211dc088810d1bfe186435080010ec200b4012936b2432102416a401f85461f0200ac001002a1b6400f80338eba20c413e401f800a005400086d9038a0114096801f0a2e134c302803302fa33244cc8c9f0106047414b80d28067005400086d9038a47140228dc700d2022450c855b089e3bf412081570e3e16da018c2a50f8100a61b1811c803f000400a8025052100560028015023a03640028015023a007c00bd1e30001005600a80010eaa00c200ac11f0466034a000c0570001003600483b107c6053c1594001800a042c2698001001a00540908017025a0014004801d0a221ddc080818b027a1b0c2d9846706160c94486891107da0fac0da8002802f005c000871f020200bc0694015800a005c000821b03160034269810b027a1b0c00a812d0c0a119c0148741035900a6002812d012a471416f83dd00fd005e0028009001a000426984d7002e04842e790ff020218140c5812d03b605bc0114017800a135c00084d3021600a41f284831332265c6b48c291186))) (q (q (ReplayFast.packedGroup 5 0x24003818f09a600340f480b902e6103c3858f3501620904172848903e6180407386fd03190036006800b0022003c1fe80d28023001c006802b001f00040028007001a1d9c005818b01de1a9c1b0817d00361464917400d800a002400180f1027a004400c800500060024000801f02fa004409e800d0276134c078870d0016334c0c58b3f025a181425881c11c9628fc17287410e96172c1de842b001e03a42a4401f8006002400280010022002c077813d001a03c400a8019824214442e782e6802b15ec0034011800a003400580150022077c0694011800e1da42198bbf0021005e2d68158802b0004002800700060024005818b05c2334c078805108ae00543a0923f070e0eb42d0401580a2115c09d8c831cd20a04031400d8002001400e80090006134c078870d0016334c0c584d7001a048409e80af002a14442e7918d002e262c4c287b90cbe198401b82d9126a240c46086090c16368c7a1853f0f8e01d402580a101961dbc45781ff1eee202413640158002000c0028009003a003409080f1027a002c05784d709a61c34669818b002a04b41c584b105b2175c2ec83b12202052421c40158002001c00580ef081600c2006c0090006001400384d709a603c4005818b001a0f94975898517fe034c009c379004e047401c812c801b001400581e902fa062c02c83670239002e003800b0ece003436e81931cde06c45ac842905d6114a006c00900060014078800b005a003409085110b9e0092006c00504f205f408f80288017001c0028009002a134c00586dd04ea025c7418f35001a01cc10080c501d634f4090400d80120014003800b012e1b74269801509ae00348b3874100da1a92006c0070016064c36e844f0686007a005c001000a000c00e800909a6005412780f1001a0064009817d005e048428885cf231a262c4c68985126a240c4af8bff11a2099c005813d03d602bc7a18017020e14fc330889d11e604a40b48053074100be00284d3001a0064009817d02762cfc096811f023a070471b4013800e0024002801503ea08ec027801307ba048473e80f7025900660028009001a03c400c81210a22173c0018009000a0484012c2e70279006600284d7001a03c42698015003205f41258009000600748b392932202053c0a883bb09150066003818f03ee07d411d81bd24ce0bb491f8d05081a046498d80352339004e003800503be07d2008c007009a1782006c007001a016c033400d8002000c002800903d6134c00a84d7004a05f4125802f024202bc008874b0e9200348809293034e1842008c00500120fbc0788015049e4d5428085d70bb226644cb89351852) (ReplayFast.packedGroup 3 0x4ec006801517ba067410b4013800e003c09d800d00ca004c3948f3503c201440b088f9126e0a1c62a840f0dfa02a2009c007001a003c032813b03ba43c40b381d3058a07847b6893704f6103c00b4011800e002c007813b001a3cec10b824101a5003e00580d3000e004c00c800d001e1d9c016818f017200442728203041e1a92009c00700320034007876706221c0c0099013031e1ab45f08d6126760b1a00cc0070016003c00d80d28027001c006800f00160864010400f8016034c0008009000a001c26984d70016062c0ca83e50762003c008812109c626145ff801280230014005818b001a0b24011400f800a)) (q (ReplayFast.packedGroup 2 0x1ca407b805f03c20f740a381aa800700140018009000e007400080130242173c0078011025a145c2698605070604f41998015077a0efc00b84ad01221e643d0819b074e223c0638996802f0014007800d0016062c15e8022802b001400480130242173c008812d0a2e134c30290cb05860812000c001001e) (ReplayFast.packedGroup 1 0x2c06980070002003c1fe802a8003002c06980050012004409680130a2e134c302800f001a000409080030e16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471386 : (runProg 6 (evenMask 217) (s2471386,get4 s2471386 0) p2471386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h100 h112 h113 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471386 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z3955 u100 100),Z866,Z866⟩,Z1576,Z2382⟩,⟨⟨(R u71 Z310 71),Z3422,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1045 117),Z4032,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z487,Z3708,Z487,Z487⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z2033 u48 48),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u28 Z1399 28),(R Z2220 u123 123),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3975,Z898,Z898⟩,(R u1 Z1653 1),(R u112 Z2415 112)⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u117 Z1886 117),Z2630⟩,⟨⟨Z524,Z3746,Z524,Z524⟩,⟨Z1275,Z4152,Z1275,Z1275⟩,(R u121 Z2093 121),(R u117 Z2781 117)⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2283,Z2900⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z939,Z3993,Z939,Z939⟩,Z1705,(R u112 Z2468 112)⟩,⟨⟨(R u65 Z412 65),Z3589,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4073,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨(R Z577 u92 92),Z3787,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1334,(R (R Z2143 u44 44) u58 58),Z2806⟩,⟨⟨(R u71 Z732 71),(R Z3916 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R Z2323 u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4013,Z1000,Z1000⟩,Z1749,(R u57 Z2497 57)⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,⟨(R u32 Z1181 32),(R Z4104 u100 100),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1977 7),Z2680⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,(R u32 (R u28 Z1380 28) 32),Z2181,Z2839⟩,⟨⟨(R u1 Z808 1),Z3936,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1536 32),(R u112 Z2357 112),Z3168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3959,Z875,Z875⟩,(R Z1582 u96 96),Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3441,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1822,Z2597⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,⟨(R u121 Z1251 121),Z4130,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u112 Z2051 112),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1451,Z2252,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3292,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3979,Z913,Z913⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u117 Z1895 117),(R Z2643 u113 113)⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,⟨(R Z1294 u58 58),Z4157,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u121 Z2102 121),(R u117 Z2785 117)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2301,Z2908⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3325,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z948,Z3997,Z948,Z948⟩,Z1716,(R u112 Z2473 112)⟩,⟨⟨Z425,Z3613,Z425,Z425⟩,⟨(R u71 Z1148 71),(R Z4078 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1947 70),Z2660⟩,⟨⟨Z586,Z3813,Z586,Z586⟩,Z1360,Z2150,Z2814⟩,⟨⟨Z766,Z3920,Z766,Z766⟩,Z1514,(R Z2328 u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1760,Z2541⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨Z1202,(R Z4110 u100 100),Z1202,Z1202⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,(R u28 Z1384 28),(R (R Z2193 u44 44) u59 59),(R u117 Z2844 117)⟩,⟨⟨(R u65 Z824 65),Z3941,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1541 32),Z2361,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3236 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3965,Z882,Z882⟩,(R u32 (R u28 Z1588 28) 32),(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3447,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2610⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,⟨(R u121 Z1258 121),Z4136,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u57 Z2070 57),Z2766⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1456,Z2259,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3298 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3983,Z925,Z925⟩,(R u65 Z1681 65),Z2425⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4062,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1918 6),Z2648⟩,⟨⟨(R u28 Z539 28),Z3775,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨(R (R Z1317 u92 92) u122 122),Z4165,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u121 Z2109 121),Z2790⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2306,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z4003,Z952,Z952⟩,Z1736,(R u112 Z2482 112)⟩,⟨⟨Z437,Z3620,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1952,Z2664⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,(R (R Z1371 u92 92) u123 123),Z2161,(R Z2829 u53 53)⟩,⟨⟨(R Z786 u96 96),Z3926,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1526,Z2336,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z4022,Z1031,Z1031⟩,Z1772,(R Z2563 u58 58)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨Z1216,Z4114,Z1216,Z1216⟩,(R u71 Z2000 71),(R Z2696 u100 100)⟩,⟨⟨(R Z631 u69 69),Z3854,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 (R u28 Z1388 28) 32),Z2198,Z2849⟩,⟨⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1549,(R u112 Z2366 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3971,Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2411 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4047,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R Z2619 u59 59)⟩,⟨⟨Z516,Z3737,Z516,Z516⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,Z1462,(R u112 Z2268 112),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u112 Z3307 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3987,Z931,Z931⟩,Z1695,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4067,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨Z568,Z3782,Z568,Z568⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2138 u44 44) u58 58),Z2794⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2313,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4009,Z990,Z990⟩,Z1744,(R u112 Z2486 112)⟩,⟨⟨Z448,Z3627,Z448,Z448⟩,⟨Z1170,Z4088,Z1170,Z1170⟩,(R u7 Z1968 7),Z2674⟩,⟨⟨Z609,Z3826,Z609,Z609⟩,(R u32 (R u28 Z1376 28) 32),(R Z2167 u122 122),(R u117 Z2835 117)⟩,⟨⟨(R u1 Z800 1),Z3932,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),Z2348,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1037 117),Z4028,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1789,Z2580⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4120,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2011,(R u117 Z2729 117)⟩,⟨⟨(R u6 Z641 6),Z3861,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u28 Z1392 28) 32),Z2209,Z2862⟩,⟨⟨Z854,Z3949,Z854,Z854⟩,Z1571,(R u112 Z2371 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3225,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R Z3956 u100 100),Z868,Z868⟩,Z1578,Z2393⟩,⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1048 117),Z4033,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1802,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z490,Z3710,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z2035 u48 48),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R Z2221 u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3976,Z902,Z902⟩,(R u1 Z1655 1),(R u112 Z2416 112)⟩,⟨⟨(R u1 Z376 1),Z3500,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,Z2639⟩,⟨⟨Z525,Z3749,Z525,Z525⟩,⟨Z1277,Z4154,Z1277,Z1277⟩,(R u121 Z2096 121),(R u117 Z2782 117)⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2289,Z2902⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨Z942,Z3994,Z942,Z942⟩,Z1707,(R u112 Z2469 112)⟩,⟨⟨Z417,Z3591,Z417,Z417⟩,⟨(R u71 Z1142 71),Z4074,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨(R Z578 u92 92),Z3789,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1339,Z2144,Z2811⟩,⟨⟨Z735,Z3917,Z735,Z735⟩,Z1500,(R Z2325 u125 125),Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u92 92),Z4014,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,⟨Z1190,(R Z4106 u100 100),Z1190,Z1190⟩,(R u7 Z1978 7),Z2682⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,(R u32 (R u28 Z1381 28) 32),Z2185,Z2840⟩,⟨⟨(R u1 Z809 1),Z3937,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1537 32),(R u112 Z2358 112),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3232 u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3960,Z876,Z876⟩,(R Z1583 u96 96),Z2398⟩,⟨⟨Z315,Z3443,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1823 u44 44),Z2600⟩,⟨⟨Z503,Z3716,Z503,Z503⟩,⟨(R u121 Z1252 121),Z4131,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z2060 u100 100),Z2753⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1452,Z2253,Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3293 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3980,Z916,Z916⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,⟨Z1300,Z4162,Z1300,Z1300⟩,(R u121 Z2104 121),(R u117 Z2786 117)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2302,Z2909⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3998,Z949,Z949⟩,Z1724,(R u112 Z2477 112)⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1949 70),Z2661⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,Z1365,Z2152,Z2815⟩,⟨⟨(R u112 Z769 112),Z3921,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1516,Z2329,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3382,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1006,Z4018,Z1006,Z1006⟩,Z1763,Z2547⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R Z1210 u96 96),(R Z4111 u100 100),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1994 71),Z2691⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u28 Z1385 28),(R (R Z2194 u44 44) u59 59),(R u117 Z2845 117)⟩,⟨⟨(R u65 Z826 65),Z3942,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1543 32),Z2362,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3237 u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3966,Z884,Z884⟩,(R u32 Z1589 32),(R Z2406 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),Z4044,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1875 u5 5) u53 53),(R Z2615 u59 59)⟩,⟨⟨Z510,Z3722,Z510,Z510⟩,⟨(R u121 Z1260 121),Z4137,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2072 57),Z2767⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R u112 Z2261 112),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3301,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3984,Z926,Z926⟩,(R u65 Z1684 65),Z2427⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4063,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨Z554,Z3776,Z554,Z554⟩,⟨(R (R Z1318 u92 92) u122 122),Z4166,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2112,Z2791⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2307,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3337,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u28 Z953 28),Z4004,(R u28 Z953 28),(R u28 Z953 28)⟩,(R Z1741 u100 100),(R u112 Z2483 112)⟩,⟨⟨Z440,Z3621,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),Z2665⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1372 u92 92) u123 123),(R Z2164 u122 122),(R Z2832 u53 53)⟩,⟨⟨Z792,Z3927,Z792,Z792⟩,(R Z1528 u96 96),Z2337,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,Z1783,(R Z2565 u58 58)⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2002 71),(R Z2697 u100 100)⟩,⟨⟨Z633,Z3858,Z633,Z633⟩,(R u28 Z1389 28),Z2200,Z2850⟩,⟨⟨(R Z840 u113 113),Z3946,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1550,(R u112 Z2367 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3257,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3972,Z894,Z894⟩,Z1640,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4048,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1881 117),(R Z2620 u59 59)⟩,⟨⟨Z519,Z3739,Z519,Z519⟩,⟨(R u28 Z1271 28),Z4149,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u57 Z2080 57),(R Z2776 u53 53)⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1465,(R Z2273 u100 100),Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3312 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3988,Z933,Z933⟩,Z1696,(R u112 Z2464 112)⟩,⟨⟨(R u65 Z408 65),Z3575,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨(R Z574 u92 92),Z3783,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1322,(R (R Z2140 u44 44) u58 58),Z2796⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1494 32),Z2315,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3352,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4010,Z993,Z993⟩,(R Z1745 u100 100),(R u112 Z2487 112)⟩,⟨⟨Z450,Z3633,Z450,Z450⟩,⟨(R u32 Z1172 32),Z4089,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1973 7),Z2675⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,(R u28 Z1377 28),(R Z2168 u122 122),(R u117 Z2836 117)⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1533 u96 96),(R Z2351 u48 48),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1039 117),Z4029,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1794 u100 100),Z2583⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4121,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2014,(R u117 Z2730 117)⟩,⟨⟨(R u6 Z642 6),Z3862,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 (R u28 Z1393 28) 32),Z2214,Z2863⟩,⟨⟨Z858,Z3950,Z858,Z858⟩,Z1572,Z2372,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3226,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3957,Z872,Z872⟩,Z1579,Z2394⟩,⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1820 u44 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,⟨(R u121 Z1246 121),Z4128,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u112 Z2039 112),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1449,(R Z2222 u123 123),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3977,Z905,Z905⟩,(R u1 Z1656 1),(R u112 Z2418 112)⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4054,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u117 Z1890 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z526,Z3750,Z526,Z526⟩,⟨(R u28 Z1280 28),Z4155,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u121 Z2098 121),(R u117 Z2783 117)⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2297,Z2906⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨Z945,Z3995,Z945,Z945⟩,Z1710,(R u112 Z2471 112)⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4075,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨(R Z579 u92 92),Z3791,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1348 u59 59),Z2145,Z2812⟩,⟨⟨Z739,Z3918,Z739,Z739⟩,Z1512,(R Z2326 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u92 92),Z4015,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨Z1193,(R Z4107 u100 100),Z1193,Z1193⟩,(R u71 Z1988 71),Z2684⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,(R u32 (R u28 Z1382 28) 32),Z2188,Z2841⟩,⟨⟨(R u1 Z811 1),Z3938,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R u112 Z2359 112),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3233 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3961,Z878,Z878⟩,(R Z1584 u96 96),Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z4039,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1824 u44 44),Z2606⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨(R u121 Z1255 121),Z4133,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2064,Z2764⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1453,(R u112 Z2255 112),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3295,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3981,Z919,Z919⟩,(R u65 Z1675 65),Z2422⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,Z1905,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u28 Z530 28),Z3763,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨Z1301,Z4163,Z1301,Z1301⟩,(R u121 Z2106 121),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2303,Z2910⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z4001,Z950,Z950⟩,Z1725,(R u112 Z2478 112)⟩,⟨⟨Z431,Z3616,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1950 70),Z2662⟩,⟨⟨Z592,Z3817,Z592,Z592⟩,(R Z1369 u92 92),Z2154,Z2823⟩,⟨⟨(R u112 Z772 112),Z3922,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1517,Z2334,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3384,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1015,(R Z4020 u100 100),Z1015,Z1015⟩,Z1768,Z2548⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R Z1213 u96 96),(R Z4112 u100 100),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1997 71),(R Z2694 u100 100)⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u28 Z1386 28) 32),(R (R Z2195 u44 44) u59 59),(R u117 Z2846 117)⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),Z2363,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3967,Z886,Z886⟩,(R u32 (R u28 Z1592 28) 32),(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),Z4045,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1876 u5 5) u53 53),(R Z2616 u59 59)⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨(R u121 Z1261 121),Z4138,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2074 57),Z2768⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,(R u112 Z2262 112),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u112 Z3302 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3985,Z928,Z928⟩,(R Z1687 u113 113),Z2434⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),(R Z4065 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,⟨(R (R Z1319 u92 92) u122 122),Z4167,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2117,Z2792⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2309,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3339,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4007,Z981,Z981⟩,(R Z1742 u100 100),(R u112 Z2484 112)⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨Z1158,Z4086,Z1158,Z1158⟩,(R u7 Z1965 7),Z2666⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1373 u92 92) u123 123),Z2165,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z795 1),Z3928,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),Z2339,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1034 117),Z4025,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1784,(R Z2567 u58 58)⟩,⟨⟨Z474,Z3668,Z474,Z474⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2003 71),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z635 6),Z3859,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u28 Z1390 28),Z2201,Z2857⟩,⟨⟨Z845,Z3947,Z845,Z845⟩,Z1552,(R u112 Z2368 112),Z3204⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3258 u123 123) u125 125),Z35,Z35⟩,⟨Z896,Z3973,Z896,Z896⟩,(R u1 Z1644 1),(R u112 Z2413 112)⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2626⟩,⟨⟨Z521,Z3742,Z521,Z521⟩,⟨(R u28 Z1272 28),Z4150,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R u57 Z2081 57),(R Z2777 u53 53)⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,Z2276,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z3991 u100 100),Z935,Z935⟩,Z1701,(R u112 Z2466 112)⟩,⟨⟨(R u65 Z409 65),Z3581,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4070,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,(R u28 Z1330 28),(R (R Z2141 u44 44) u58 58),Z2797⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3353,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z998 u92 92),Z4011,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z451,Z3635,Z451,Z451⟩,⟨Z1176,(R Z4102 u100 100),Z1176,Z1176⟩,(R u7 Z1974 7),Z2677⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,(R u28 Z1378 28),(R Z2169 u122 122),Z2837⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R Z2353 u48 48),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4030,Z1041,Z1041⟩,(R Z1795 u100 100),Z2586⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,⟨(R u57 Z1231 57),Z4122,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2017,(R u117 Z2736 117)⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u28 Z1394 28) 32),(R Z2217 u123 123),Z2869⟩,⟨⟨Z860,Z3951,Z860,Z860⟩,Z1573,Z2374,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3227,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3958,Z873,Z873⟩,(R Z1581 u96 96),Z2395⟩,⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,(R Z4036 u100 100),Z1057,Z1057⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z495,Z3713,Z495,Z495⟩,⟨(R u121 Z1249 121),Z4129,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u112 Z2045 112),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1450,(R u112 Z2250 112),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3291,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3978,Z907,Z907⟩,Z1661,Z2419⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u117 Z1892 117),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z3752,Z527,Z527⟩,⟨(R u28 Z1283 28),Z4156,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u121 Z2100 121),(R u117 Z2784 117)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2299,Z2907⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3323,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z947,Z3996,Z947,Z947⟩,Z1715,(R u112 Z2472 112)⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4076,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,Z1359,Z2148,Z2813⟩,⟨⟨(R Z761 u48 48),Z3919,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1513,(R Z2327 u125 125),Z3095⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u92 92),Z4016,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1754,(R Z2511 u53 53)⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨Z1196,(R Z4109 u100 100),Z1196,Z1196⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,(R u28 Z1383 28),(R (R Z2191 u44 44) u59 59),(R u117 Z2843 117)⟩,⟨⟨(R u65 Z821 65),Z3940,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1539 32),Z2360,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3962,Z880,Z880⟩,(R Z1585 u96 96),Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1825 u44 44),Z2607⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨(R u121 Z1257 121),Z4134,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u57 Z2067 57),Z2765⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1454,(R u112 Z2256 112),Z2889⟩⟩,⟨⟨⟨Z88,(R u112 Z3296 112),Z88,Z88⟩,⟨Z921,Z3982,Z921,Z921⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨Z391,Z3524,Z391,Z391⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨(R u28 Z535 28),Z3769,(R u28 Z535 28),(R u28 Z535 28)⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,(R u121 Z2107 121),(R u117 Z2788 117)⟩,⟨⟨(R u71 Z714 71),Z3905,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),Z2304,Z2911⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4002,Z951,Z951⟩,Z1727,(R u112 Z2480 112)⟩,⟨⟨Z434,Z3619,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1951 70),Z2663⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,(R (R Z1370 u92 92) u123 123),Z2158,Z2824⟩,⟨⟨(R u112 Z778 112),Z3925,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1525,Z2335,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4021,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1769,(R Z2562 u58 58)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨(R Z1215 u96 96),Z4113,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z1999 71),Z2695⟩,⟨⟨(R Z630 u69 69),Z3841,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u28 Z1387 28) 32),(R Z2196 u59 59),(R u117 Z2847 117)⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1547,Z2365,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3968,Z889,Z889⟩,(R u32 (R u28 Z1598 28) 32),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3471,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),Z4046,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,(R Z2618 u59 59)⟩,⟨⟨Z513,Z3735,Z513,Z513⟩,⟨Z1263,Z4139,Z1263,Z1263⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2265,Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u112 Z3304 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3986,Z929,Z929⟩,Z1693,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z403 65),Z3570,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1124 7),Z4066,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨Z562,Z3780,Z562,Z562⟩,(R Z1320 u122 122),Z2124,Z2793⟩,⟨⟨(R u71 Z723 71),Z3909,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2311,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3341,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z4008,Z987,Z987⟩,(R Z1743 u100 100),(R u112 Z2485 112)⟩,⟨⟨Z443,Z3625,Z443,Z443⟩,⟨(R u32 Z1168 32),Z4087,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1967 7),Z2667⟩,⟨⟨Z607,Z3825,Z607,Z607⟩,(R Z1374 u123 123),(R Z2166 u122 122),(R u117 Z2834 117)⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),Z2346,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3410,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4026,Z1035,Z1035⟩,Z1786,Z2579⟩,⟨⟨Z477,Z3670,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4119,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2004 71),(R Z2699 u100 100)⟩,⟨⟨(R u6 Z638 6),Z3860,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u28 Z1391 28),Z2207,Z2859⟩,⟨⟨Z849,Z3948,Z849,Z849⟩,Z1553,(R u112 Z2369 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3974,Z897,Z897⟩,(R u1 Z1647 1),(R u112 Z2414 112)⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4051 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u117 Z1884 117),Z2627⟩,⟨⟨Z522,Z3743,Z522,Z522⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,(R u57 Z2083 57),(R u117 Z2780 117)⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2280,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,(R Z3992 u100 100),Z937,Z937⟩,Z1704,(R u112 Z2467 112)⟩,⟨⟨(R u65 Z411 65),Z3583,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4071,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨(R Z576 u92 92),Z3786,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1333,(R Z2142 u58 58),Z2805⟩,⟨⟨(R u71 Z730 71),(R Z3915 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2320,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z999 u92 92),Z4012,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1748,(R u57 Z2496 57)⟩,⟨⟨Z453,Z3641,Z453,Z453⟩,⟨(R u32 Z1178 32),(R Z4103 u100 100),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1976 7),Z2678⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,(R u28 Z1379 28),Z2170,Z2838⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),(R u112 Z2356 112),Z3158⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1043 117),Z4031,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1797 u100 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨(R u57 Z1232 57),Z4123,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2023,(R u117 Z2742 117)⟩,⟨⟨(R u6 Z650 6),Z3864,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u28 Z1395 28),(R Z2219 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z863,Z3952,Z863,Z863⟩,Z1575,Z2380,(R Z3210 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471386 ok2471386)
