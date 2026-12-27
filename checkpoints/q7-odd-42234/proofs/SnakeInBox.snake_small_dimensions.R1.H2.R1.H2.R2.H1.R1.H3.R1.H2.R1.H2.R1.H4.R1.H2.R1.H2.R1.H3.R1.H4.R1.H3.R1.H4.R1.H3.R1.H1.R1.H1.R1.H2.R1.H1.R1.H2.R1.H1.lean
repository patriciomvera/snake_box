import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 15033171973) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 1117015867454570696)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 12483436602) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 31338296188951) (lf 3359011) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579666835849238) (lf 116560312827956) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 15772442787)) (node (node (lf 53330676293663) (lf 3391845) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026797) (lf 125358553464916) (lf 35738222026797) (lf 35738222026797)) (lf 121510330785989) (lf 110016382146554406048989228))) (node (node (node (lf 172037) (lf 141303956054201) (lf 172037) (lf 172037)) (node (lf 828759099802173576) (lf 1187847) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1187942) (lf 106114751783085) (lf 106114751783085)) (lf 963883583311200390) (lf 122610245099679)) (node (node (lf 120409073885339) (lf 3424567) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558553) (lf 119858981978166) (lf 35737953558553) (lf 35737953558553)) (lf 14966989007) (lf 1612349146650951718)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 123159932829786) (lf 103916399665325) (lf 103916399665325)) (lf 1540279456911376406) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 745531) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 13422878792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 46732801155093) (lf 3293449) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 13422362648) (lf 12148170915) (lf 12148170915)) (lf 7969930299079227113608) (lf 12986944728738600517712)) (node (node (lf 10805813403) (lf 3227973) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974313) (lf 12483084346) (lf 101717107974313) (lf 101717107974313)) (lf 132505178595533) (lf 6778593321)) (node (node (lf 88255274378863047984037892) (lf 3359103) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 128658162139236) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348821) (lf 61030076833871))) (node (node (node (lf 1417373) (lf 8523604031) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 16107233392) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 109962437656616) (lf 103915996995733) (lf 103915996995733)) (lf 129207314768067) (lf 141302345474257)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 138551351017536) (lf 105016045559979) (lf 105016045559979)) (lf 14295916691) (lf 131407411765419)) (node (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 66526963769417) (lf 1144045712696787118)))) (node (node (node (node (lf 1204357) (lf 1153054011731837136) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 835589) (lf 2751766537) (lf 2751766537)) (lf 35738356260897) (lf 122610379350227)) (node (node (lf 1187857) (lf 141304358772929) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 13422960712) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 105785658228184424664121374)) (node (node (lf 84626873552489231146975240) (lf 3211559) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015642841239) (lf 125356405981236) (lf 105015642841239) (lf 105015642841239)) (lf 15906611405) (lf 1603340847750348836)) (node (node (lf 53330676293657) (lf 3211625) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 16711876792) (lf 1220741) (lf 1220741)) (node (lf 10994736881380318609451) (lf 1105944) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171361) (lf 53332555817045)) (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 16107315312) (lf 132504104607919) (lf 132504104607919)) (lf 5436416009) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3391803) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 128655075131446) (lf 66524279136281) (lf 66524279136281)) (lf 16040714443) (lf 6913040425)) (node (node (lf 12013854883) (lf 3473785) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021021) (lf 131956025983066) (lf 139100906021021) (lf 139100906021021)) (lf 119311441748167) (lf 9298240007368015970476))) (node (node (node (lf 900799099506311300) (lf 141304224653533) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 14362402902) (lf 1417261) (lf 1417261)) (lf 14161584323) (lf 123709890977949)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 15033171992) (lf 12282388627) (lf 12282388627)) (lf 972891882211803272) (lf 12986944727638820388896)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297257) (lf 138550948364346) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 8120770601)) (node (node (lf 99517413499043) (lf 3506559) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244527) (lf 139653278580836) (lf 35738356244527) (lf 35738356244527)) (lf 53332287348809) (lf 110621361578709332567638062))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 9298167940976811278492)) (node (node (lf 84022336846697872777953286) (lf 3277079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 123156577386536) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 123709622460577)) (node (node (lf 10805829783) (lf 3539287) (lf 10805829783) (lf 10805829783)) (node (lf 103916399583387) (lf 119860189937736) (lf 103916399583387) (lf 103916399583387)) (lf 14698569923) (lf 1071986469458493610)) (node (node (lf 30239724199971) (lf 12482723845) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117047) (lf 123709622509781) (lf 7584211025)))) (node (node (node (node (lf 1335431) (lf 1153054011731607728) (lf 1335431) (lf 1335431)) (node (lf 101716705222821) (lf 16107044869) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568160) (lf 121510733439131)) (node (node (lf 663569) (lf 141304224686305) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 14362484822) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 123710025195679)) (node (node (lf 84628054252200188107194376) (lf 3309873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 136351522422836) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 130307497435301)) (node (node (lf 864779649745649808) (lf 3342701) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311917) (lf 123159664394326) (lf 68723839311917) (lf 68723839311917)) (lf 990910679573217428) (lf 139104127639757))) (node (node (node (lf 73735) (lf 1024107) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 12080701492) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695649) (lf 51133398294557)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 16912621692) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013063) (lf 9371954918371161129118)) (node (node (lf 981886983818403986) (lf 3408193) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638497305) (lf 139650191573046) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 8121016393)) (node (node (lf 8338730055520019054755) (lf 3195259) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (lf 122609976631447) (lf 62129856929895))) (node (node (node (lf 630829) (lf 140754468831452) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 15033491552) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 139103053766861)) (node (node (lf 810733704834072708) (lf 3211535) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 16107044888) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 123710025179345)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184553) (lf 117660629778496) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 13355938164705535279146)) (node (node (lf 125905692598437) (lf 1106053) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211743) (lf 16912449638) (lf 35738356211743) (lf 35738356211743)) (lf 48934106505241) (lf 140203907735759))) (node (node (node (lf 647199) (lf 140754602934462) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1187864) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 53332690034775)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (node (lf 828761849185206420) (lf 131952670539816) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315529805) (lf 9445746397716005191840)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 128656283091016) (lf 102816351084699) (lf 102816351084699)) (lf 51133264076821) (lf 62129722712165)) (node (node (lf 88859811084653856798556166) (lf 13422362629) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 136904298930391) (lf 62129722499121)))) (node (node (node (node (lf 1597603) (lf 1728691) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 1712273) (lf 141303956250817) (lf 1712273) (lf 1712273)) (node (lf 62126769446957) (lf 15033573472) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 140202833862863)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 105565330604086) (lf 31339772813353) (lf 31339772813353)) (lf 7449731143) (lf 1062975421309026468)) (node (node (lf 1335331) (lf 3342703) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 1761367) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 1040475) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 12483354682) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 68725987057741)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497287824) (lf 12080021528) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455598217) (lf 53332690051153)) (node (node (lf 6241394717) (lf 3522881) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 117660227125306) (lf 66524816023593) (lf 66524816023593)) (lf 53331750395977) (lf 7584129097)) (node (node (lf 55528894275619) (lf 3416479) (lf 55528894275619) (lf 55528894275619)) (node (lf 7084401006900703232156) (lf 136354475212896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 972895731106496662) (lf 62129856897071))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 1106022) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 123709890928797)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 1387139475112755220) (lf 98967321215016) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129207314784459) (lf 123710025113761)) (node (node (lf 2214846487) (lf 3424597) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120764072) (lf 12885737536) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8855446076609772716176) (lf 130307900334251)) (node (node (lf 8412490009117514285188) (lf 196613) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 138554169589866) (lf 69823216705591) (lf 69823216705591)) (lf 53332287332377) (lf 1144046262788374734))) (node (node (node (lf 1695889) (lf 141304359002353) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 12080783412) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 963870385950048390) (lf 3277083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437260579666835849238) (lf 100067638165556) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 15772459235)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 139651399532616) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456545656852) (lf 68727060930661)) (node (node (lf 100617059360931) (lf 14362001413) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 136903762026697) (lf 132507192107217))))) (node (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 15033475168) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 1117015867454554312)) (node (node (lf 1695903) (lf 141304358969537) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 12885426193) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 69825364451415)) (node (node (lf 48930482233367) (lf 3391779) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091763) (lf 117659824472116) (lf 105015777091763) (lf 105015777091763)) (lf 15906513101) (lf 1053967672365564066)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 14227914836) (lf 68723839311931) (lf 68723839311931)) (lf 121510330785941) (lf 132507057873125))) (node (node (node (lf 303109) (lf 17181909208) (lf 303109) (lf 303109)) (node (lf 828759099802157192) (lf 1105937) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691323553) (lf 990912328639266970)) (node (node (lf 10403094675) (lf 9482770506746634698944) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 15704342545) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3473719) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 7584145509)) (node (node (lf 12013838499) (lf 3408249) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665309) (lf 125358956118106) (lf 103916399665309) (lf 103916399665309)) (lf 12617996333166656798742) (lf 9298240007368016167116))) (node (node (node (lf 40134926082057) (lf 13946306041454304903226) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 14227767303) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 46732801187861) (lf 3326217) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 14227767320) (lf 12148170899) (lf 12148170899)) (lf 936859236700815496) (lf 106389051217826615441096736)) (node (node (lf 10537361557) (lf 3293509) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 128655343566906) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573321) (lf 8121098313)) (node (node (lf 95119098552483) (lf 3383707) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 131956697071716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48934106603593) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 1720444884026638398) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 9298167940976811344076)) (node (node (lf 47832447000599) (lf 3162391) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (lf 981897982156300482) (lf 123709890896033)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 139650862661696) (lf 105016045559963) (lf 105016045559963)) (lf 14698602707) (lf 129207851638955)) (node (node (lf 56627600613411) (lf 12080685108) (lf 56627600613411) (lf 56627600613411)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 53332287234073) (lf 1974385)))) (node (node (node (node (lf 1335429) (lf 1153054011731837104) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 1089638) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738221944865) (lf 122610379350219)) (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 123710025195735)) (node (node (lf 84628054252200188107210772) (lf 3424553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855785096552530086) (lf 12080431156) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 130307497681093)) (node (node (lf 87045020344130017658339344) (lf 3309929) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738221977645) (lf 138552693194836) (lf 35738221977645) (lf 35738221977645)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 140754200232120) (lf 1351813) (lf 1351813)) (node (lf 96218878664867) (lf 11274616839) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 12013723795) (lf 3195139) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766697) (lf 16643981329) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 9371954918371161194702)) (node (node (lf 837756402579759250) (lf 3277117) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 131953610063926) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 8121098343)) (node (node (lf 15235080355) (lf 3506553) (lf 15235080355) (lf 15235080355)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 119311441748119) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 141304224653501) (lf 237585) (lf 237585)) (node (lf 3288703019) (lf 14630469639) (lf 3288703019) (lf 3288703019)) (lf 15235326147) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 15301640216) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 123710025212121)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (node (lf 106115288703145) (lf 139650460008506) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579145) (lf 13282196221107966115880)) (node (node (lf 125905692565667) (lf 3539327) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244511) (lf 15704342630) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769431) (lf 140203907735787))) (node (node (node (lf 385041) (lf 140203773386943) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 17046683655) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 9298154428528259072156)) (node (node (lf 84023517438318590189256710) (lf 3375385) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 125355600674856) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 141302345375905)) (node (node (lf 12819112095) (lf 3391835) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 123158724870216) (lf 105015911276715) (lf 105015911276715)) (lf 14698569875) (lf 1062978719843958954)) (node (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 119311441764553) (lf 62129856716849)))) (node (node (node (node (lf 1597575) (lf 1153054011597390000) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 16107217008) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779502624) (lf 121510733373595)) (node (node (lf 1187977) (lf 141304224686273) (lf 1187977) (lf 1187977)) (node (lf 35737416622121) (lf 14630469649) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 123710025162959)) (node (node (lf 10404224882845128286226) (lf 3375413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855784546461073558) (lf 138550545711156) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376005711) (lf 129757741859012)) (node (node (lf 1008894837821505680) (lf 3211631) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 68723570810909) (lf 125358687682646) (lf 68723570810909) (lf 68723570810909)) (lf 972894631594852500) (lf 139104127639725))) (node (node (node (lf 188423) (lf 1024091) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 12214255623) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 53332555767885)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7084346957107568115856) (lf 17046683665) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 9371954918370892693662)) (node (node (lf 981886983952621714) (lf 3440961) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279119913) (lf 105565599039546) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 8121016361)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 15033221216) (lf 139101174472861) (lf 139101174472861)) (lf 122609976533143) (lf 69826572574827))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 15301640199) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 139103053766813)) (node (node (lf 954848892909928580) (lf 3244303) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661720085) (lf 16643981336) (lf 33538661720085) (lf 33538661720085)) (lf 129206509478091) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 864792845495992488) (lf 119859653066816) (lf 864792845495992488) (lf 864792845495992488)) (lf 8855378520966094717072) (lf 131407546245323)) (node (node (lf 125906229469349) (lf 1187845) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956087) (lf 17046683750) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882073) (lf 140203907735727))) (node (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (node (lf 846776247694688404) (lf 136350717116456) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 9445746397716005126304)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 131954818023496) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456747122756) (lf 68727060930667)) (node (node (lf 96218610196643) (lf 13422862408) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 136903762043081) (lf 7583965233)))) (node (node (node (node (lf 873787397950718084) (lf 15168323762) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173604) (lf 16912523388) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115691421873) (lf 120410684874907)) (node (node (lf 1204243) (lf 141303956119745) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 15301640209) (lf 62126769446953) (lf 62126769446953)) (lf 927851487757353094) (lf 140202833862815)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 109963377180726) (lf 31339772813337) (lf 31339772813337)) (lf 7449862223) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 52232641372183) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 1040443) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 12885426183) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827363070096) (lf 12214255640) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119310502109321) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 119859250413626) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192781) (lf 7584129065)) (node (node (lf 29140078370853) (lf 3441021) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 138553498501216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 999917878962077846) (lf 69826572574799))) (node (node (node (lf 1286277) (lf 2089087) (lf 1286277) (lf 1286277)) (node (lf 15906218155) (lf 15704342535) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 30238247673875) (lf 3178773) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608667668) (lf 100066832859176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 123709890961617)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 128655746220096) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 130307900137643)) (node (node (lf 8412526037914533249156) (lf 1089560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672815) (lf 139653681234026) (lf 69823216672815) (lf 69823216672815)) (lf 66526426865737) (lf 1144046262788374702))) (node (node (node (lf 1302663) (lf 141304359002337) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 12214255633) (lf 11879702699) (lf 11879702699)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 963870386419851398) (lf 3178785) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1396149973103861798) (lf 102266661453876) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738507) (lf 15369789635)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855786745484361882) (lf 117661971955796) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544200349672429617172) (lf 68727060930637)) (node (node (lf 783718705347707014) (lf 14362386518) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551833759) (lf 136904298930377) (lf 132507192107185))))) (node (node (node (node (node (lf 548899) (lf 141303419347121) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 15301640197) (lf 3288670247) (lf 3288670247)) (lf 9371810785588483047582) (lf 1794139)) (node (node (lf 1695919) (lf 141304358904033) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 12886089792) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 48932092846103) (lf 3227941) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107957911) (lf 119858847760436) (lf 101717107957911) (lf 101717107957911)) (lf 14832738501) (lf 1876069)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 139104396091627))) (node (node (node (lf 565253) (lf 17181909176) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1187975) (lf 1400875) (lf 1400875)) (lf 141300197744817) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 9482770504547611443392) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 15704662122) (lf 106114751783081) (lf 106114751783081)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3506487) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772715033) (lf 125356540198966) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 8121016421)) (node (node (lf 15235063971) (lf 3424633) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 14630568026) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446259734) (lf 9298240007368016167084))) (node (node (node (lf 79791760605864921497911300) (lf 2072701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578930204834) (lf 14228185172) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 83417800140907063963435012) (lf 3178765) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 14362001432) (lf 12550856883) (lf 12550856883)) (lf 972888033719779464) (lf 12986944728738600517664)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 131953878499386) (lf 106115288719529) (lf 106115288719529)) (lf 132505178595529) (lf 8121098281)) (node (node (lf 99517145063587) (lf 3441023) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (lf 66526426882133) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 16644104312) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 47832446984211) (lf 3211543) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447589) (lf 117659019165736) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 141302345474209)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (node (lf 103916399648939) (lf 116561655005256) (lf 103916399648939) (lf 103916399648939)) (lf 14430134467) (lf 1071986469458690250)) (node (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372719) (lf 139654620758136) (lf 106115691372719) (lf 106115691372719)) (lf 66526963769369) (lf 7584211053)))) (node (node (node (node (lf 1597573) (lf 1085498367919390896) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 15704342533) (lf 97318121824421) (lf 97318121824421)) (lf 96716463925156082222497824) (lf 122610379350171)) (node (node (lf 270353) (lf 141304224751841) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 84628054252196339615170568) (lf 3195179) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855785096552530070) (lf 128654940913716) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 130307497681061)) (node (node (lf 123708011454623) (lf 3359083) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977629) (lf 139652204838996) (lf 35738221977629) (lf 35738221977629)) (lf 990910679573217476) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 140754200232120) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 11275395112) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 16644186232) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 8265145767599913156766)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542169) (lf 136351656640566) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 7584145481)) (node (node (lf 12013887651) (lf 3539321) (lf 12013887651) (lf 12013887651)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881991) (lf 9298240007367613317292))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 3288703013) (lf 14630838362) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 835608) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184565) (lf 109964048269376) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353741) (lf 13282196226605524254760)) (node (node (lf 125906229436579) (lf 1105925) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823350956091) (lf 16107044966) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348761) (lf 132507192090831))) (node (node (node (lf 647185) (lf 140754603065566) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 17046757502) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 100615985488019) (lf 3408153) (lf 100615985488019) (lf 100615985488019)) (node (lf 846777897163571364) (lf 11275124776) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 9445746397716005191888)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276699) (lf 125357748158536) (lf 105015911276699) (lf 105015911276699)) (lf 8043744303020015894674) (lf 1071985919098699946)) (node (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 136903762043093) (lf 7584194641)))) (node (node (node (node (lf 1335443) (lf 1859795) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 16643981317) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238511067168) (lf 122610245066955)) (node (node (lf 1319057) (lf 141304224555201) (lf 1319057) (lf 1319057)) (node (lf 62126769446959) (lf 14630920282) (lf 62126769446959) (lf 62126769446959)) (lf 118210990497987) (lf 140202833862871)) (node (node (lf 10404368998033204142098) (lf 3391797) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 129757741858980)) (node (node (lf 1008911880453079184) (lf 3285391) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 95509714830349899919622172) (lf 14362132566) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990909030104334484) (lf 139104396091621))) (node (node (node (lf 319495) (lf 1024059) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 12214919222) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 68725987057749)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 17046839422) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 9371950412022486253726)) (node (node (lf 1286173) (lf 3473729) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 109963645616186) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 6912811049)) (node (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 999917878962176198) (lf 69826572574823))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 15301927012) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 123709890928845)) (node (node (lf 954862087049461892) (lf 3260687) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387141674337476644) (lf 16912449560) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410282221763) (lf 123710025179297)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120780468) (lf 123158187999296) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8855446076609906966672) (lf 131407546245291)) (node (node (lf 125906229502117) (lf 1089553) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956079) (lf 131957099724906) (lf 69823350956079) (lf 69823350956079)) (lf 53332287332425) (lf 140203773485263))) (node (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 11275477032) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 819742003734659206) (lf 3162395) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163456660) (lf 138549740404776) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 9445746397715736690848)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 136352864600136) (lf 855787295844221082) (lf 855787295844221082)) (lf 1531274456747122708) (lf 62129722712141)) (node (node (lf 100616656707747) (lf 14227767301) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 123709622493385) (lf 13577312605488510795824)))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 17046683653) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744829) (lf 999920078253867210)) (node (node (lf 1543675923) (lf 141303419248833) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 15302008932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 963880284776317062) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3359031) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 116560447045686) (lf 66524279136309) (lf 66524279136309)) (lf 14027448523) (lf 6912794663)) (node (node (lf 1306066984232058915) (lf 3482023) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 1540282755513507910) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 876635) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 12886007872) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3178761) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 12482723864) (lf 12282405043) (lf 12282405043)) (lf 119311039013001) (lf 53332690018337)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 123157785346106) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192777) (lf 8121000009)) (node (node (lf 55528894308389) (lf 3506557) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 139653010145376) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 999917328870719638) (lf 69826572574767))) (node (node (node (lf 1417349) (lf 8523735135) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 15704580202) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 139103322218653)) (node (node (lf 47830433718291) (lf 3195157) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447603) (lf 102265856147496) (lf 103916265447603) (lf 103916265447603)) (lf 129206509461699) (lf 141302345474265)) (node (node (lf 6375612447) (lf 3539285) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455803985946) (lf 131954281152576) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14698586323) (lf 131407411962059)) (node (node (lf 8412526040113556504708) (lf 11274616837) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (lf 48933972287513) (lf 1080995317913600174))) (node (node (node (lf 1433735) (lf 141304359002305) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 12215001142) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 7896026205551422750854) (lf 3211553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396149973103861782) (lf 105565196386356) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480331) (lf 15369789603)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (lf 121510599237843) (lf 68727060930605)) (node (node (lf 819750800968704134) (lf 14630469637) (lf 819750800968704134) (lf 819750800968704134)) (lf 7084410014100092207262) (lf 1008925627905638600) (lf 141303419363537))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057660081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786647049) (lf 15301910628) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 141304358904001) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 13422362641) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 48930482233365) (lf 3162407) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091735) (lf 123157382692916) (lf 105015777091735) (lf 105015777091735)) (lf 15906480325) (lf 6778560549)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 140754200232120) (lf 1122437) (lf 1122437)) (node (lf 58826892337187) (lf 196615) (lf 58826892337187) (lf 58826892337187)) (lf 106115557171377) (lf 1810525)) (node (node (lf 14161191059) (lf 9482761497348356702400) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 16107044881) (lf 132503030849705) (lf 132503030849705)) (lf 5436416069) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3522871) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 12214648886) (lf 66524279136297) (lf 66524279136297)) (lf 14966972619) (lf 6913040457)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 128657491050586) (lf 139100906021037) (lf 139100906021037)) (lf 122610110882003) (lf 8855504637150434525356))) (node (node (node (lf 756683911430455428) (lf 1711436585126035516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 14362001415) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 83418980732527781374738436) (lf 3195149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 14630469656) (lf 12282388643) (lf 12282388643)) (lf 972891882211819656) (lf 12986944728738332016672)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353743) (lf 7583899689)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356244535) (lf 138553766936676) (lf 35738356244535) (lf 35738356244535)) (lf 48934106603545) (lf 110620845065368920025317422))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 16912449543) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 47832447049751) (lf 3227927) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 119858042454056) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 141302345441489)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648923) (lf 117661166649416) (lf 103916399648923) (lf 103916399648923)) (lf 14430134419) (lf 1071986469458690218)) (node (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691372703) (lf 139654889193596) (lf 106115691372703) (lf 106115691372703)) (lf 66526426767385) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 9445818464107209818288) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 15704563818) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 121510733439179)) (node (node (lf 401425) (lf 141304224751809) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 14362001425) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 84628054252200188107210760) (lf 3260721) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 828762948696850582) (lf 131953475846196) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465227) (lf 125909316706469)) (node (node (lf 123708011454621) (lf 3391851) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 119861129461846) (lf 68723839311925) (lf 68723839311925)) (lf 8117540287063797563540) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 1040509) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 12080021511) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 12013756563) (lf 3227907) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 16912449553) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 9371954918371161194654)) (node (node (lf 981886983952629915) (lf 3375425) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023605) (lf 138550679928886) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 7584145449)) (node (node (lf 15235113123) (lf 3187075) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472885) (lf 139652607492186) (lf 139101174472885) (lf 139101174472885)) (lf 122610110881943) (lf 1957999))) (node (node (node (lf 630801) (lf 139104127525053) (lf 630801) (lf 630801)) (node (lf 4094042157) (lf 15033171975) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 121510733455517)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 15704342552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 113813212455107) (lf 123710025212065)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 116561118134336) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353737) (lf 1925227)) (node (node (lf 99517413531813) (lf 1089543) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356211759) (lf 16643981414) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882121) (lf 132507192090799))) (node (node (node (lf 385055) (lf 140754603065534) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 196625) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 1826911)) (node (node (lf 118208171532435) (lf 3424537) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163571348) (lf 128654135607336) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 8302034753247350751392)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 13422608456) (lf 105015911211163) (lf 105015911211163)) (lf 1744981) (lf 1941613)) (node (node (lf 88858040197222780681601030) (lf 12885991488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 123709622509769) (lf 7584194609)))) (node (node (node (node (lf 1597587) (lf 1859763) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 16644087928) (lf 101716705222793) (lf 101716705222793)) (lf 11806208974138999439392) (lf 122610245066907)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 15033171985) (lf 35737416605737) (lf 35737416605737)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 87421711769747) (lf 3424565) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953558581) (lf 102266795671606) (lf 35737953558581) (lf 35737953558581)) (lf 6375989319) (lf 125909249589412)) (node (node (lf 1008911880453062800) (lf 3309935) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 95509714816837451367415836) (lf 128657222615126) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990910679573102740) (lf 132507057823949))) (node (node (node (lf 581639) (lf 1040491) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 12482723847) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 53332555767837)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 11274616856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 1843297)) (node (node (lf 2214830101) (lf 3506497) (lf 2214830101) (lf 2214830101)) (node (lf 35737953443865) (lf 116560715481146) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192783) (lf 8121098341)) (node (node (lf 29140078338083) (lf 3391869) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100905971869) (lf 131956428636256) (lf 139100905971869) (lf 139100905971869)) (lf 999917878962176150) (lf 62129856897103))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 835591) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 139103322218709)) (node (node (lf 954862087519248516) (lf 3293455) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1387141674337476628) (lf 17046683672) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780456) (lf 125357211287616) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 8855446076609906933904) (lf 130307900334283)) (node (node (lf 6641602578041397330052) (lf 1187973) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956063) (lf 136355146301546) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769429) (lf 140203773485231))) (node (node (node (lf 1433745) (lf 141304359002361) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 12080021521) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 963857191810515078) (lf 3195163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 9445746396616225063072)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 138551887888456) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531272257522401300) (lf 68726792478821)) (node (node (lf 100617059377319) (lf 14228168788) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 136904298930389) (lf 141303419363565)))) (node (node (node (node (lf 73733) (lf 206716306915384) (lf 73733) (lf 73733)) (node (lf 828755251310133384) (lf 17046741118) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115691389105) (lf 999920078253867162)) (node (node (lf 1812127763) (lf 9482770506747171700928) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 835601) (lf 97318524526761) (lf 97318524526761)) (lf 963883583378350214) (lf 140202699612375)) (node (node (lf 120407060603027) (lf 3408183) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (lf 14027448519) (lf 61029808136231)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 1540282755513507862) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 876603) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 13422362631) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 105181121531399715726917660)) (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550840499) (lf 12885426200) (lf 12550840499) (lf 12550840499)) (lf 972891882211819716) (lf 53332555735073)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 125356808634426) (lf 106115288719541) (lf 106115288719541)) (lf 101553901283135817486237712) (lf 8120999977)) (node (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 15301656676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1777753) (lf 69826438324327))) (node (node (node (lf 1679493) (lf 8523735103) (lf 1679493) (lf 1679493)) (node (lf 12685025453) (lf 16107044871) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (lf 129207314800843) (lf 123709890961569)) (node (node (lf 2080595991) (lf 3359063) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559987) (lf 136352327729216) (lf 105016045559987) (lf 105016045559987)) (lf 14295916739) (lf 131407411962027)) (node (node (lf 8412526040113757855876) (lf 11275378728) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865689) (lf 1144046262788145326))) (node (node (node (lf 1695879) (lf 141304358969585) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 12482723857) (lf 12819243183) (lf 12819243183)) (lf 8412670170696942895236) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396146674501730326) (lf 109963242962996) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432133) (lf 15772442819)) (node (node (lf 53328528793625) (lf 3539297) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026805) (lf 123159530176596) (lf 35738222026805) (lf 35738222026805)) (lf 119311307530437) (lf 68726792429613)) (node (node (lf 819750800901554310) (lf 14630821978) (lf 819750800901554310) (lf 819750800901554310)) (lf 9371810785588751548590) (lf 1117015867454570708) (lf 141303419363505))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a416683f702a60dd2637c37502f2187a636c36b188608ec11e8a9914a2280c4178833177a2e842708c6300363096094861e86d7310c11e8a5114060dac40a8c45174220cc5dd8c250eca1e2c3c28c5b98b62eda635cc21176531a607182fc98cf079c17d4c5f818230de2cf8575185b317c4af4c2594062944621823d06d631145d08833177620e45de8c2d18490dae621823b046a2a645288a0306d630dc5de882f10722eec5d08127025204840438c3f1856019c3b286510a5e187261bc36b188608ec11a8a9914a2280c61b8bbb10662e8409381290242318c4688c3f00ce187462ec5090ec930de6168c5d10ae21543c58785186d3176621836b06e231743af881a98bb310c54c8a03028e0dbc6158c5d176e1d9437c8c5b976230563918bb286d7316c6218c2d182a18945d08839177a20cc5dd836b18ce21244364c67985a30543128ba110722ef44198c4f1775316e6218c2d182a18945d08839177a20cc5dd8c258eaa1f2c5db8bb310a621dc612436b86d6215c3aa887486d70dac42b8c518eb2206a60acc2d188608ec11e823518a22e8441c8833177a2eec6338c6918b630544348854982b310c11a823d047631445d08833177630b441c8bbd18ce31a43b28785176e1e2c5d8886f10ee3052634c75510ca214a633c8170eb2214c434837498b71d94424886f06d6206a628ca9914a2280c3118c63177a20bc5dd8c510ca6019a616cc43047608f454c8a5114060da462d8bbd185a2eec4198ba1188a1894631c6a50d46021a616cc5b177a310c1b08365046a2a6450183a918ae019c6168c6298cb22cc48a82d698c731745db8bb3184a21dc40d8c618ebe21ba62ec8790f9621ba616c8150eca1f2c5db8bb3185a21442828c5c98bf22ec4aa4c5d8e461c4c5d84c2d90ee30b2454c007037e22a262dcc4306d208f411a8a9914a2280c417883917762e841d48c5380ce31463288623188b15ac2b4801a98872a645018c43188a205440b837918a2314c5de882f10722eec5d083a9074e188c62ac65100cd314e6288c43188a205c1bc837b102a2a645288a0307ee0fd446880870ed2315c5dd883317421a8c3124c519886311440b837906f62a645288a03188e2ef41fb83f5010e134c26f8c50988b310c54c8a51140631145de8c5b11a21db4629837906ee0b2c1668c550035314e5288a99188a2ef462d88d10eda1d9c6218a0318ae314c5dd88331742137c04383f518920dea62dcc45177a310c54c8a5114060fdc1bb837b10320b2c166801b18a61dac62b8bbb10662e84352862498af0ea46154c539532280c27084d718a32e844198bbb07520e9c0334c4598862a645288a03105e20e45dd8ba1188a1384623837918930b2c166801a988f20bc5dd83a9189131163b58c2b0752194c1bc88190c45310e54c8a51140631140a28c43024e04a461f8c4b11a22ef44178c49177630ac6234c4b8ece1db413384fd00cd310e62281451532280c5d08c4b1066310a622ca9914063114094811d174220e44198bbd177630ac627cc2f10a5311654c8a51140630fc62781270242311400d82cb06e631443b3876d1856137c5dd8087105e314a627cc57025a051c5d088331776313c5dc88570f0a1e2c6198bb698af2e844198bbb10722ef46278bb91406294461f8a99023230ac3b387cb1819313e5018a51187e316c165836d003631145d08c57107220cc0b98bbd189e2eea622ca9914a2280c093812118821384615876d177620bc6224c5b9406294461f8a9906e605c462887670eda13f462a801b18ae048426f8067010e099462cc2890361315e5d0812d107220cc0a38bbd177621dc42a4c559532294427084dd1742021c41c8c5387ea2ef2628c17115322944501828d010e1f542948bbd188e20bc41c8bbb174204846154c4b974220cc5dd8839177a311c54c8a5114060d8c0a283a700ce135c27d84d31896048c0b9801b0e021d9c3e58bb717661cac5dc8c4f90ee21c2626c1e1036606c2625cba110662eec41c8bbd1532294404387d70ece1be44288879186d312654c8a03105e20e45dd8ba1074e13640334c4795322944501876b0ed21bfc380801b0252048c5d08839188b2ef4468c7d70faa021a463c8d1115b014c45688c6988730ac5dd4c418dfe13843b54c3f8dfe1c0400d4c3d800e22a602988a9135e231261dc9a11873270c48e4c35986a233a61bc87717e130d64d7894e98671cdc5d84c3190aa30be43c8877176e30b66048bb898571e4c3c880669853137c351861c984f0afc1cc8374984b1cac5dc4c238926136c22b4c218e4a2ec260fc1eb03da30760038073115626cc4684c1b91a201ca60cc0b50165305e45a89ba982b1cdc5dc4c138896111c3b24c11903e1cac1918b5c981f15942b3801a981b30245db4c0b819a164a604c72b1765301e191881e980b1cac5934c0383a61c5a600cb0b0e562c3a5fbcbf717e92ff61978b1897ef2fdc5fe81d316320ce456d4bff97061cac5c34bfd97ee0c9c19181d315bd2fee2df8beb0b1a11dc5fccbf9172217845b34bf98b96173c5b54bf7862a0bb45facbf316320cbc57c4bf3863a0c8c57e4bf197de2f145e7872317b92fbe5f78bbf0e562f0a5f7c7250e6e2f325f6cb930b962ec25f5cbeb17da2dec2e58b7e97db175c2e28b9097d72e245cd85c117712fa6095800900cd) (ReplayFast.packedGroup 6 0x32d64408d51140228642ec883313ea27f434f84cc927b28246cb89f10b7e27340118021003a20ec4178839106e27a450c89fd141a222c4468563142228042dc85b70f6a176424a866f10c627d462489c10c9a206c45d893d122632d26d1c79700cd36861d788549217269c4854d9f869220a26ceca151402330c4114cef862a0c8467789ec9b3727b46608d549b3319fc4314d978bc617745008ccb13e9365623b87129b271e6c4094d918f2e204a6c7c79b1add36361f48cfe982f305c48b4d8b858a0dd26c4ccb913d934d61ee8d349b0f0b141f983749b0b331c4ba4d839ae623b2674c86f19d221c26c0c289010d35fe2bd853d1afb25643648d7b916a25e26bcc931082135de1a188269aeb24c46b9c9b91229348e1d78d22996f008c0108cb69ae31a2c2db4d6f8f3a019a6b6c351105135ae4d58d6992fa23c26b3c4770e2d35963df87209ac711cc2c64d61923a357e4e1892e9abb22d44d24d5b82f23566202828506f123d64d788f49aaf26944d389329aab16fc4114d538bbe17944fa8cfd1401354643d88771402179450a4d4f82f210126a6c6271a970df442a4d498ac61a7c30f4d47857e0dd247bc9b311ed35166a283e907ba287441d89e89a8b274c4e68d45143220cc41a882f13fa27a450e82c506f6350443883130506318a6a2c9d3139a34fc4f4883b107e210450e8a0d13fa21f443788710fae318a69fc2c51a7d350e2fc88289a830b14186842b06e934fe1cf83749a7b0ac421d4d3b906a20bc4f483f3143934e61d283749a6f0d2469ac2c5061934ce17587189a632234697c343104934b60e987149a570af41a1830c9a531a7426f862491a3274c4e683e307d60fb44f48087106a20fc3538a19141a21f4468886c9a4f20bc41c8a1913fa158c323868b0c3d3496236858c9a47274c00e887d10aa214c32f86611a431e840334d1f86a2209268ec65f10a1346e4d18d19937226da68bc5f11a2b226c4114d13998e244a688c5ed1051343e1a188289a1b009401085769a17220c4124d09869a2092683c5f31045341661c89129a0717c4680c881104533fe15e833f061933f62ad85e90d2a16da67dc2b1087933ce2ae8cf299f3338416a4cf789c2189267ac88f104933ce321861e99e322e448d4cef99822092676c35119d70ac41104ce98d521f4c0434cdf99be255a673c795102533964f08ce385b2338648a8cdf9166268c40f4cdd8762019a66dc2bd06820c3a66cc8b712b53306441888f1981335e16c8cd592b6334e4be891899a326e44ab4ccf869e20a2666c83b1439332e2ad85e90b6e1a543458a1d107227f2664c34b03a6086a663c9c31381331634f85bc998722044468cc1943a20bc50c4cbf8bee208a65ec2c9058e006a65dc88f19730d1c4124cb7904a0d3465ac2d913c132ce4e989cd07e20fbc0434cb190fa2142657c02300420b62656c477099132ae3c58852995317e44114ca792c6269c4e24ca5869a328e44c88249293267c4a44ca18ab617ac2dc4c9f911217bc34a86f498ff31fc48a4c9d875e10f264dc2bd06860c3a64cc8971045325e43e83af10a5323e1c482d4929b1414033493d902a30fc066859089d713ec64744cd8ab617b42db4443888613ac2668467129a26bc49e4c958e2e1c54283879900cd324e38b87150a0e11ea638c52d18e131ee11e876c931b270c4c64c71851a021a618c87f10d930be27e825b00cd0dae1b58bb510622eec41b8bbd185e30c46388c7b185e0dac5da8837177a20c45dd883d17422a645288a0307520e9c0338c930c421344644887499270dac5da8c7118f620dc5de836310e9313e37d8c4e992308dc1bd4c7186d62ed44188bbb106e2ef454c883d174231ec5288c6307ea31c263ec4fd0c4531ee1b58bb5106e2ef45288a99107a2e8463e8c6317661f4c5db8831177630bc43288550752280c1d3806710a21e7c63d4c7d985e0dac5da8837177a20c45dd883d17422a645288c7d10ce3224294862106c62152647c4fd10a1323640c83670c3d31f61b58bb5106e2ef44188c7d1775313e37e801a985f0dac5da8837177a20c45dd883d17422a645288a030ca2194c03383a7189e32246468c2f10e13236631860d191708b41bb4c8987ee0fd40434c2f86d62ed44188bbb106e30bc5de4c4f989e0b345288a030596006c40c836b176a20f45d08831177620dc5de86a309b618941b68c7d985e21c2627c36b176a20c45dd883d1742194454c8a030ca6019c1d38837177a31f41b9825b189d31f61b58bb510622eec41e8ba10ca22a64501865300ce0e9c41b8bbd14a20fdc1fa808718c631f2643c723176d321637e881a99071f44640c87910d931f64188bbb107a2e843288a991406194c0338837177a30bc43687d1176631f45db4c7f9372268a63ec8530f4231ee3918bb098f3039c0728c1e930f26744c34c7785aa06cc38c4c7398da15ca1b5c36b18e62ef2636c4590e25311e1fb86a910e9310e2b0881a86d731b45dd836b188608ec11e8235153229445018839188e2e8427084df09b2311400d808700ce04a4166865318dd31d60608ac898e731b45dd8c4306d61d8411d8a9914a231cc1fb80870a4e30bc4364c7398860dac6368bbb0ec231c6617886e98db0dac621823b047a08d454c8a51140620bc4198bbd1742138426f84d9188a006c043806718da)) (q (ReplayFast.packedGroup 6 0x24744e188ea9c371d0454485f91c362a32712c4891541386e55285bf0aee386c05a82f3107e2a04711c3a51c4320c45584e1f85fe38760f38aa09c370afc70cc83f1501383e7078aa0894b1684252810c8307060c05e810a915726cc45548c7918e01ca70bc251049a105a70ac0e305fd383e4ab8e0e9c2706041e884149c230d3c1114e0f836616fc04b80930e4a1c9c3838223155a2a241a785f914f22a345388e0d818215da705c1890d8d38261bf84109c0f0cbc1bf82d49c0b18a42b948c5918a014a701c66f0de538066fa8aac9bff0f8c21c4dfd9bd62ab26fdc5bf14e237e606085749bef2a746fac725154137ce19a881e9be337ac5444def954237b6244859c9bd337a453e4deb8e622a826f4c3e90875379e06082d69bcb130c5444d298ac634a26f1c81b08a637543078850877b111c27c848087770ef403083ba9bc3157430f4d1d9126377c66e879b1a39377e42a88530cc2363a6c8c54d1b21377605580f499bb0ecc66e4ddb8a0613fc3894dd79bae376632d879f10a1375e690885110a6197466e4dd589d6138a6e9c86d10e20fb46384dd18a12019c32e87aa9b9f141423d4dcd9b9a2dac2f88b669b9b17cc2fd8b909b9714142404daf9b5e372c570873b16d9372e3a3873915d5372604a809915222a642f886f49b8f2e4c3918b949b8b37145788ae10e5a2bb26e2cdc50e8e1cd45e64dc596e61cbc5b74dc38e6a2a826e0c03b007e16f45244dbf80ae016404c87ab102536be6d78bc29b7336d43cf87a11b7136f64f98735141536ee6da879d0f3636e662a80671b6f0ecc42a4db590a2214c1d88c549b670cc402181109b632e7c2f68b8c9b5f2dcc3a08af09b5b36ac5b7874115d936ae3938da98e522b826d3c5630c4a18742de80a90ca604aa62ac65318a936963e88545102136761f488709b370ebc1774d6f829a14246b74d97856210d26c4c46b0e2d35fe197881e9a8b0a044044d3b916625dc3624d238ce21b1267fccd1134533961318066999b04044ec4ccb8ca2215a500ccd10af527c645d895f0b3927b63e58c3093031dbc3fa4915934e258a468cc2d0b3904164e1895e820303644e9801d0202285446880e313ca041418a8335067627844f682bd1b1a28746a2883b105e20e441b89e9143227f450683a5024204a41778c2b1afe034a082c8d101c627940808a15020a0364011802119ca207c4c08a1d13a62734010801f134626ac48a88b3116e27b44ab88f11a1a04444fa8189140227c469d83fb07e60fe450c808713d221ec34c883f10da1f5450649818046008441d882f107220dc4f48a1913fa2834672802500460e9440f89a31166255c4c08d0d13ea193442b876f0f161c24502491587d233fc4f080230042268c459891505b132ce1db83b5196527c615e89d3139a0074186834113ba011c3a287490e7e28444f88a050bea153c65649f98df2206a468c101142a03644fc8ccb062a0cd4194833b13c227944f68d3519fe27a44688ccc999703640828101142a207c4fc8ccb13da00940118021134622cc48a895705b215dc4f089f50ab6362450e8a090e661c944ee8a050696074c62289e9106a348c50c4d89939a007441d8839106e27a44fe8a0d057e206c61f80cd025202ca6bfc64d10ad332e40f80250042007c4d189ab116622dc4ab88f10aee04444fa81891996280269ec0230042338a698c1d319f71be43c1871499870d2c69e4cc1869633ea659c79b00cd314e1528432988b0afc1cc82ec92e70d2c158843291b325cc458c07311622362080c10501b2040407189e5188a365c4f28c5313c231140118021003e0b644118915123222cc45b88ed12b6044468689f50bee28040c48d8898a734bc622c0230042007c66089ed188a278419682d9122a22cc47681110312330a622ccc113da274c4e6801d1a56326c15e83431a76286444588771422287441d8839106e27a44fe8a0d074a32cc26f82ef05da067c6228d3110360cdc61f89dd025203240e78c529a6334ac1e28021003e34c450081890cf6044447588ef117622d44e0893312f2349e43184150fd71fac3634cef8a7a1b1a65bc8170ecd040608280d913f232dc0808d97196e33bc4f289cd003a330469389ed0be217b42f9832d066e28044fa89f113c227746bf8d2b19360af450e81f5107620e441b8c0f13d227f4506881b196630fc34e84df0252189265bccb7140217c46818a1d107227f46b8c5631ae132de6cd80250042007c6ce85ed13ea15dc4ab88b311da04440c48cb713d936764118d9b998227b46cd8cc3998628026cdc9cd004a008c010801f003a062408888ed11de22cc45a891512ae25e416c857713c227d42ad85ed099a16e433786c50c4e16342c88445019a006c160881b0dfa28245028ccf0e5227726cbc315104935fe012802110ee21fc50c8a110c6a35fa6becd7d0af5354e4ab89b912ed349e18a8828996f34344ad88b7123232da65ac445093504162df81050ba617346ce41058b7e03644e9801d13f2041450a85df0bca354c4fa8a01143a156c693883b105e20e441b89e9143227f4506864d025204842c880d1185624f61d28856820b366c06c89f9020a16fc41185bf13a6273400e8cb5143a20ec41c8837127a27a44fe8a0d078a0f4c2b189e50b7216dc162852b0d42206c1898087187e0a0c6a8c12906f5) (ReplayFast.packedGroup 6 0x1ab430680fd0cde189c51289d71d0e39ac37d86fd003617fc03a8a2500aa275c745834d068e03ec06b80b29d1721f44124e6b95422a345488e251532170433786271cd53a2600a80170e053a1e40d8a85151a2a4454c85c100f2289474086fb094217f404c809314e2130c0c484590ae634ee69d89569d032a845468a910b8239ae54e8e771cd62a2273bc48908c6167461685729cd702640498df508a2112c2614df58132024c03c8a2500b2275c6fa420790ee1c8c3948825155229d472e834f1cd6081a712ca8d152219bc313809901261b2c73b8e81155a2a142e28e87103e26844d188bb1166257c4ab859d0ae6120c22c84c11c4a2a22743c33b14e13a0e40987951bed3a067408a8d152239dc556866f0c4e29c47418a910b8a025c049881f062a0cd419e8a7914ea088c55081d31d0b1c9454e4e838b8a025c04a89a1134622ec459895f12ae39b42ba8a7d018229e419f843b087a0f741d78a811cff20d455840fd9d022a345488e77155a171407e866f0c4e01e403a8a990d6639fc5428a711bd2207c4d089a3117622cc4af89571cda15d453e80c11b1a29e26f4c097012a0c541948de89cff171473f4e81951a2a4473b8aad0b8a19bc313807900ea016402a86cd15321acc336887d150a39fe5388d7b8676062440f86c51af6269273ecab50d661ad43238e7b905e2ac273bce770d9a208a468c8d10ae939de03c807500b20154359866d1ce721dc4114e6581c606242cf8c5f92be22ec4ba86c4986f062436240fd95222a34337862700f201d4512805900aa036462f8a990d6619b42e08c37155a21dc07e882714f20c5453880fb01820d1c2ba8a8512ae062445988ed021530de54885c101b230dc05a8e651cd729e4734c0c114e1317e54686270cde1b3407e8a7901b22a4453885c718bd03f603a8a2501fa39945568d7701f5399606c8a9100ea28942e2859f12be22ec4aa857301f6116473282c3002e39a47358a8908c62a7417881d30e9229d2735c099012601e451284a1098139a604c8093068229d43a484c91511399603a8a2501ed03f606c8a9100ea289405a80a101fa35dc55685c5186d1826548862700f201d402c80550c1219ac35a86651cca21ec3658e711ce639a47354e75820a2682735ca8d1cd6171c5384e6b94e22a3440c8e7710a619bc04b80951cf615d405a80c114f20bcc735843906ea2a1454083151cfa39d453e896701c60f1c45b892505f939ae18a88530cde0f147358967116e249473e8c6914f939f602b89d71aee0d045568a7503b21d143ca8aa89cf7255445d895f0cde39aa73cca8506fe2a0273bc097012a209c21e8aad150a29c42e2833b1cee337e66f85749cef02d406082ef14f139ce304805900aa1994365866b152a2a34548866f0c4e29c42e38e7312be22ec4aa8e771bf229e273bc3a510822a0273ac077144a167c0718a7d06260d040fd4e738b8e39aa738c07500aa39be058812c9cdb038c2cf4e6b8132024c2ce8483154212242638a889cd301d451280ad01ed399e4aa80e31176257c2cf4e5781c603042cf8e5705ad399600c80150c12016402a86650d2a15b2731cde30ec9398622a84e29cbf209c20c807700ea0e946bb83fc9cbb026404b87cb0f0a203a72dc4630ae5396634786f29a0b19c4360420794e2081c72a8e590cde392c43f882510e22a8418a83c50e5229d41a4834f14fa29e407182d91a0a0bf272cce5514e2081c2df8707155221fc4128aa1062a1ca453a8349069e29f453c80e305b2167c72bc105122539565528e53906e2ad2728c56b0255393e1a4830e9c9b0df442b4e4b8e0e2aa2724c34f1049391e0bf86c69c8b191c42a4e438b3a390624184c29c7f06246774e3d89ca189271bc87910a538ae43c88509c47222c40949398e06206a45cc8b91271387664d8a7c9beb120425084c28e0f1c8c550440d8bf238da103caa503661c1c45988ed123e24c46fa8aad1c7e387471e8a75037a29e410382bf1c460bb2103c1b31c7a29d40de8a7914e22a1453a8a811c5602d47208a91036616fc03b8a2500aa275c19b8e451c62036407182ed14fa0df464d830d078a081c0c48a990bee034c00a81fa840f0cdc0888207081939062df85f10be62a645448a710312010c19b81109c5706cc17882f5057a0df453e831f078e0bec101840d14e206247188a990be22a4270ece3f150a37d455687071166247c55283151c8229e41a7834314ea29f47158a81078e387417d4e2b9bea2ab455287071166247c71f8a851c8229e4538834314fa0d3c53a8821062a23b40d982bf1c562a440718e45016a390c1794e458b7e0434085804303122a242fd8a989c871c1404b83a51b7e1cec5544e2b954a1c1c459891f1bea2ab471f8a851c8229e41a78e2b14e9390641083150366025c04981bd14ea0d2410e8a7d14e2078417f82fb01c60f141e98a91156a21c434f883d152938fe6fa8aad1c7e0d441a68a75037a29e271fcdf5155a06cc71e8a750e76209444c8aa89c7b025c04982229c770d0c15e82ec9c73025c0498349044538de5448727154138d621c839f150138ce18a881e9c630af453e8e2f81c6383e1e382fc8e0f383c53a87070e7e2ab2716c2c10586006a70dc05513ae0bb417a82c301a51c1e7078a75037a29e44ab81b30e0e386a715c5f30e822a22714c10f1c4f))) (q (q (ReplayFast.packedGroup 6 0x16fc07e8097012a189c4d28aa912f637c42f58a910ce2390c6f989a714f225e43628189150a21f41d7843d0e8a0d2c53a497b8b7e25ea4d2c8391d062ad24bdc97b152217ac6f8497b9342270c4af89a5134e25e43388e6d0d8a29f40c4897a9d0721e4738c099012e3a0a721c0990126258c7214d798e862aa2627cd850d8926de6fe8a8892f72a1448ec87d1b3922ee4be897a9167016402a88b31cfe19a2459ce7f15620d9c07e8a2500b201544eb866d0aba22cc40d8c4906da18942708ecc916b3b5c20848b380aa01643368a9906ce0fcc53e83e3150a219c1e280fd0132024c4598c31155a0c8c45a881f0b7e178454484c9154211dc74248b595622a14191805500b219b476689a11176247440b855d01fa289402b805513ae30fc09486250ec60de41e180cd1d7e02ca459c81700aa0164336855d15322ac454280fd0c4e28944eb8aa9116a30fc37c8129153a18943bc876306f20df442389b714e222cc19081891af122d62ae80fd00f2016445a89b5802e04a471e48b5944a275c5508723189e2a721b3c0fd00f201dc02c805506ce26d443b887f1106220443a8a850cd219b43ee855d156203f43138a2500b2015c4eb8e7106e6205c1628c49057e29f475c8a79062e1dbc3d6838f08e2211c4dd88b5122e0b540d987169ce328944eb875f0eaa206c75c8c48936b03f47388879136a2ac268dcd1b108d3b2e23887129d7f036417e4eb99032138462083710c49318603c80770fb90d9e07e807900ee289402c805700aa275c4268c611032312415f836710ea0f0c44388890cd2189427087dc98c3213402b805518c20f0c44388831ce131866308e7f91022214738ced91559355637c8bf098c3213407e807900b2015433686690aba318443f88751036355400b81290c4a0dec6bbc76109c9355603c8077144a275c61f87dc98c321341cc8ab1114e03f44dacecf10e903f63138075144a015c02a866f01fa3ae45488ebf1d963b6c55689b5150a355453e8c6106860af45388d770d9a21a454c8d2b0b9a3b7c07b8977019a22cc17789b71da60efa6bbcd5514fa318415e8edb155a0d0c4da8ebf01fa3b2c75c807900ee01d402b80551aee17dc2c3857d0d5a0bbc178860d077e206c1f9886f034a0dec3af824098c3355453e89b51d7e3b2c03a805900ae01541e18e7f1502361c16283f30c1a04b47388669002a1b3403b805710360dcc63082409cff3b2c73f4d55936a3ae4548866f0c4e35543668a991dc217345384ee1950a3b7c4ba88bb12be39b45384edf8d8a3b5e0c48a709aab3ae454889b5150a3b6c55680fd0cde189c6aa8ed71045355676d8d5515593b5e2fb8a711cca2a624dacebf1d962ac44da83e31c3f20d454049b59d722a4475f8edb155a3b7453e88831d96025c04a805700aa10ec21c8315069a0d441e08a7514e2038c76989b51176247470f4ed386fa03f47698aa91d962ac43138847106220cc3b78779154a2a5454e86f90c163b5c1b2876a9dbb220c04b809507d20d1c21d4edb9da63b667528aa89daf157440d4ed39d7e19bc3138ed30d9a21fc4438a99155a2a146bd8a709dab0fcc4374ed39d7e3b2c04c809710221f2c7668ab09da304144ba4ecf8f963b364188aa49d973ae407e807900ea193432b86ac9d932ac4763c82f15693ae675c8ebf956a3afc73d4ec5953217945384ec38e8a29d2760cd1912ed3afe07e807900ea193432b86b09d7303f434a8eb91552015402c869f0cd23afc556874315121a5475c80fd00aa016434f86691d7e2ab404c80930bd6132423b8bee9d7f21dc7544ebd878a21ba75dc0cd05e53ae602a80590d2a1a7c3348099012e21e475c88129af717946bd4eb980aa016434a869f0cd21e5454e8e0100aa016434a869f0cd221e407e8ea98bda208a746ce8910351826228849a81fb016402a80fd0c121a5434f86648c131824546866f00b2015455a8e8d153219943068ea915523ae472a4e35812e025443183c5107638d275cc7850132025c0498eb50f5e204c550884d1116224c5568a850bae362c4e088bb1342207c3928733062a0cbc54e8a7514f23ade0e982229b17218c41d83c507a62a046c58a7c9d6b026404b881110922032759c7950fc22032754c05900aa3a34332860b01fa158c54c86090c4e3aa2758cea515593abe39b8a9c9d5b20dc5524ea9956a1f8c546866f00f201dc41b8aa51d4a2ab47548a890baa3a6c4bb88b312ae15cc2318a9d0f161be4755c7df0ec93aa655a883b150220dc5528aa10be6026404984c7144a275c24a8c4910361be4753c72315393a963958aa09d4717cc4144c378bb230da750ca711d3f06cc74ec0c105b13a6e2ea8e998a7a1b0274bc823155924864d38920930b269c4c24e958e6629d2673cce715393a4e2ef8e918182337a747c33514e13a3607e868b152a3a2e41c8ab49cfb177c19d881e9c4b207c2ef8a70916f01544eb80f101a5182607e805900aa19b4345866a81fb01e403a8e7d00b2015407e866d0d1e19aa07ece2501fa19bc30485ff0c4e22dc743c877104939e673b8aa09c63015c4eb81a303ad22de18a8a8d15222a642e08a71116e29e415e82bf069a29f45408a851cda39ac71848b7862a37ec060895512b622ec45b895f123239b416b8a7d068e0b1473c4e6b92ce25f449246098c12206c03a80791c4a) (ReplayFast.packedGroup 6 0x2a7404c809710261e0c7664f1186ce2a842cc80990126289403c86dd112e2aa477f8a891d4e3c1e26484c708d6128277fce971541379604c8093138a27044d389c312c625d42ce8e9909063792716c9d7144a38b277ec5f913393ab64d389589ce72aa455a867b1d353726162881a916f208c43b8e5286cf28944eb807501fa19ac5488dc90ac622dc40d83670b7a377477e8aa5058a386272ac5f311e31c9c54448b7952203f445b8aad0cd60d9c47885f315122a847398e550df61822739ca91116e2ab455088f10be62a2437c86089cab158c2de8aa10be62a2403a8a2500f2016478780f51e2218263938a9c86cf2a4445b8aad11e217cc51280790c1237243358a910ac603f403b89d7144a01e440d8e730c4a3c0c1b6837118920d9c72a876d18821e143ef4e978e5a2aa2739ca91116e2ab447885f3144a01e4226849a91e3372445b8aad1ce6275c5128a9101fa19ac2b185b711e203c42da8e97103630fc72a48ef934e23ba74bceff1d5a32f2478c0fd0cd62a4445b8aad1b9201dc03a8f15080a3a5c424888b11e13ab6226862491e32ad42b1807700ae275c51280791e0e1f7c4788eac9d2f22dc74b4f15911e208a6e4cdc9116e2ab4548805500b217b42f8866c9e270d4c4144dc98cd622dc55680fd1522158c2db8dc900ee01d4512807900b203d46ee80a91cf62ad440d8f0f0c4a1d7443a886d110622cc1fe4ec98822358417e4eb58ec6189272fc8811d8d372645b8aad01fa397c35b8dc911023b2272fca91116e2ab4335856301fa015402c866d0bda13342da80f110522a8402a89d7144a01e41a1834901a229d42c98cb5133a1ca454e48b7952222dc7898ec892af20ec54048b7952222dc4ab8a7c924f24ec49349579e263a945548aa10cd6191c54c864d151a175c03b80790c4e3ad43f087851d62224c5428323103e268c4dc89570ae61c9422c8a9d1bef1be438948f190361d943b384e1035a397a45bc66b1522158c07e88b70b7a16dc7528aa915423c4c33586470c9a20742b1807700f2180c24a8cbd1d6a206c3f086f91d0922de33586471532193454685d715223c4c7528aa90ac6275c51280d901e222dc5388f151d6221344498a851cfa0cec0c489ab12fa23c408580c114f20af46fb4f159522207433586470c9a158c07e85b50c0603c404c809315421c942618a9d08d63c42789cea515523a0c7898ea5155203f404c8095110a1bd46f8c5ef1be13c4e02a80591e1a19b2788c9d7144a006c65e8c849e1f005c0548e3c9e1b2a84785c7250e622a7454485eb1bdd3c2640e8d549e0f205c4eb8a25107620dc5408aa5187e04a43128f058ec60dea1b3c0fd06ce21c2781c07500aa3c06057812a997b275c5128cbc9dff01d402a82c5059204aa77ec5630b7a03c416282c71b4e138400d4efb857a206a77cc9d7144a38b440d4ef781520dd26fbc81b05e611440d2801a8cd719ac6fb4ef5930e2592779c0990126289403c84c7099211a42504ef18936005c00c84511ddf0b3c40d49b7874a0ff2335c66b136e208a758c099012e204c03b80790f0a1f8475a48b5862a22d274cc5c91d3126de758888b155226dc776c70715393ac607e80990cd6025402a80590cd21bd44db8eb11bef37dc5564eb1953a225c7254df7936e37da6f7c7311bdd39e615f89f89bdf267454449b7952a26dc4198ab0936f26dc73c8def1d6132b60e98a78933b02640498cac933726744cd4def9c462aa43358a9501fa015402c86271046212444686651bde3bb45504def9046223454c8e230132024c51280790e26132440a86fb1512126c2da8a910b9237ba776c4770e5a2a22630c4470e2526de33580fd00ee01e44db8ebf1dda2ab47728c611bc61f7a72fcc49047d378e02b805500f221dc429882710e2106472f83b906c20d7c6f1876a9dcb01dc03c8ee49d7f01dc03c8ebe9ddb3bb45504cff99fe15ca776c9b71dad3bae768859c9dd30b0c40d49b78cd603f404c809500aa01643ca89b70df22a847118aad1dd63ba43324eeb91221bd2711c7950132025c7114ee98e621c4c23b8a88936f1e5404c809700ee01e43f08879102525ee2ad85b48cd703f44bd86b70dba19ac5488dc90bde26da76dc95b19a7334c16b4ebf8df21f7273cceb5155119ae4bd85bf152a015402c86271d7e2ab42fb85fb151a19ac5448edb153a3ba455a86831cf13ba61038aa09dcf038c1908e6d07a639ac17e4edb952a3a2c4bd8ebf155a29c402c80550bee19ac54686dd0b7e03f43138871078a3b6c76e8a7d193a29e4771c31b1dc5327604b8095069a327276dc97b0dba016402a8ebf155a17dc33580fd10e20f144368a71151a16fc03b80790c4e2a1476d8a8107e629f41908ee314f20e9442987951dcb1e2c3ee456d802a00642b64ee381c603042ba82fd1dc330e44aa4edb950a03f443885bf00ee01d4313835b07fa3b6c2ba895b12fa24646978a791dbf0cb41bf82d69db703046978a789d7f25ec36e805500b23afc3358e71954239c476bc72b15513b4e17e8c7905f5234e46980729d7f25ec6f4c5f51be1339e6f48a8492f72a5402a80590cca19a44bd8aad19ce3a2a6f7c671155214f43608979134e258c6f74ce78bf22a2443b8ce71552390e2fc8a890e5a2a82673c099012e2a843938ce6934b1e5471b497b90722ad453885851532)) (q (ReplayFast.packedGroup 6 0x21fc20d8c0f1caa341c41283531b5a1e5448d4c0f902a20941a789e31612303c3ca8d49838e1c52644ccd31caa021c354887f13da322420d8d49104a0d3c586883f15f536b671b8813076a0aca659c87f0d5205d41fd8e5519a632246838cb30b7a126c228881b1b5a38dc16e88249b5b1e54412834f12b736b448dcbbf16da1cd4575441b99a621fc6838e550b320b4420d869f0ac621c44368dc119121f4c04383fb02ea32ca20dc2d110fe341c20d895b1c6a004400989d114aa1e54412882310a238dc2f685f102a6373c48d83a70cca1c6c28081d70422204a71accd31caa21fc674841b12b6334c43f8d071caa322448d8e370f2a3c5a6c0c03d1b01106e6698e5510fe1e143e58e3710de106c1b08c890ed2004c6ea495b90fe3aa4669887f1a0e39544ad8e351d9f1f4c1fa886e9c6b3c64767495b90fe341c788891b1a9216fc42a8627104a0c541a8895a99a71a9c641495b9e3638d423187270ae62d045668b5912b603041bf8cd29e372d943938b829c6b38d45b44f1994b21c9c5204f07854e1f4c4084d4990fe341c6d64c63805200b42c94c3f8baa396a48dc41b0fa61f443e58e5510fe166448d8c3f0d3e158c32888711b82021c0b881750c4a16f422684e4987f246c4278153187e21fc72a841b0fa21f4c631806500ba098c6a4801314b236ac52a871b104616146e74d49810e1aa443881751a0613343324c639236054c61f841b0fa61f441688e550772318c354808714b2290439a8a2c98c721fc43884191049246e43f8e550836166471582670f2a1e6c4128823062a17c448d869f0ac621c430f8171028a2fa261fc87f1caa106c3e882d10b322094411831506a217cc2f88ee31e0e099c4278795077205146a4891b903a211461f85bf0f96246c6318f1797463c5641e8bc098c70df42318c63174a2ecc566862901823b6c2b94f0790a2204c0a98eeb84be0ee2771c7f91dc5106e1be8e5510fe21b443786950d4e1aa420d8825104616fc2f685f31dd60d241fe827f1de3202c408879b0aa13bae18a82d106a60fe40438a3d148229445168a451452010c0c480c10222360c16b4ee58ab617b42c84ee38aa21404428441b87d60ec41d9841b010e27446c7806710a214044074e559c462a7443f8aa11caa208a304c60915413b3e0438c891d4d3afe1fd8ea78d5221c2631c879104a0c544118727123716fc715879b06fa1f4c3e887cb13e637345208ac11b1e03040a282d718c6246c5b4893b0c5225742ba4e8594ca021a740c1750b7932ce77885bc987f1f2c6598c3f170a27dc7158d8f075239ce41f8b3698c7318c731c61f0c42114c2724c3f8f961f4461f8e2b1b161e6c2ae8595005a37946c78dfb828a188a61fc7cb1c56362c61f85971bf6282c5e58d8f0752390e41f8b409bf7394c2fc8dfb0e4e378a6fdc7271c6930fe3e58e2b0f3630fc0168d8f075237ec3938e431046394e5eb883d1755233e4d788ce9c87378c71a85f9107a2f5a71ac83d16e137ee01682d1179e208c41285f90afe11f400b80190896206c16783491b59379622384e49bc72eac2fc8b689b1700a40a78d8e99671f2c5038bc11c56363c1d4883f167d31465038cb3161130fe43c887f17c52706014802d0b29258e43a886d07c6229a4acce851559255e03980e911aa265447448b787e60c4a45ac8b715522a8475388b5116e0d9c3358e430c9a2a343238a990b822a842cc80990126289403c86271e0e2a242448957156a39cc33d8eea92af22d445b8e4301fa01dc03c8e5d0fba3afc7728de2916b0d9c3358e430c9a2a343238a990b8203f4313895710ee21c41e288b5150a327476e8a7914fa3b8c53848b5916e2aa43358e430c8e2a644ab887701fa21c41e28aa11ca6258c4ac89a71d4e24cc43b878b10a60df445a49638cd6390c3238a9906ce189c3268a8d0b8215cc07e8aa11c8622dc5548e5308b21c8c54e878b1bed22d645a882492af189c07e83671c8619ac3238a990c9a2a3445b8e531552170403b8079156a1f7c33d8957109a21244478a85187e27144e08de5134e270c22c895912c625d478a857a987f2a8445b8aa90f6a19ac721864715320d9c33d89d7144a362c41d861315021d940948c3e92af2a8445b8aa9156a1ed43358e430c8e2a641b3867b0c4e19345468957150a327471a8dfb14f1255e721866b0c9a2a3431380fd116e394c55a8c5114f237ec73189569bf727144d389591bf5398e1b38aa11c8619ac326862701fa191c54c88b71ca62ad403c80770fbe19ec55487b50b32218c1e98a7d058a3b3c73186f91d013b3e55a8aa1116e2aa43da866b1c86191c54c83670cf6189c07e864d1ca61664427878b1b163a04308881a98a30d9c5508e430cd619345468ab5116e191c54c867b15521ed43138ecf10c620ec1e283d3150229f41d282c506ea214c1b9861118a13b3e2e08ece9e2b167c36280ff14e1394e03b8079154a1f7472e8e529d9f27144e089a7138625644b189750b3e1b145388eb181fe15d272ec87710d922de3358e430c9a2a3455083671c46222c54e8eb11cba081c45b4eb19c86222c75848b7954a22dc721ce43155203f45588ec715623b3c6184f1190fe208a721cf1106ce16647218aa10e5a3bcc5444e439c863c465588aa101fa026404a805500b219b478886f50bf62a2474b8aa10e4e) (q (ReplayFast.packedGroup 6 0x294400d49b994ca006a4d9ca6d003526c652e801a935f290400d499f9462006a4caca29003525f652c801a92e3295400d496b945a006a4b3ca39003524ee526801a925b289400d49299446006a03ec07d003501ee03d801a807f00fc00d403d807a006a01cc039003500be017801a921f273400d407f80fe006a01dc03b0035014e4968052918724b4461407392e201ca460c9711181232e4ca88ca915f2654457490d932a243a003c99f000d24164cf890491cf267c47348df933e237a421c9b31085241e4d9890c91bb26cc46e4903935e241a471c9af11c506764dc819c920326e44b548f3937224a2466c9c31199235e49d88f291ab25f44b348439362210a0cec90303392336480819c80e7235c03948cb91aa01ca029c8cd00a523264648052915f232c0294007915e001a63dc70118f531e60198c78983f00d460f4d6f812a35ba746c0af1d193c3e2b58f0e936b15ac4da4dd3807e374a6ddc8931b752fee40e8bfa9b7f1be47c44c518f2a31420c1c32d030535fe04b8dbe9a830fcc6a04d39857e34e269ec31d1a7912462e58d7e81d700cc075429d811e0a720c5c08d0315031e01080c68383008c0e040e9806603a20f8c03503e107be01a81ee88cf00dc2484025804a119a221c025088514fe048853e808b007c02240c5804203127b1c2571ec53ea64478f649f4f0d346224fa3812e3e8a7a3c34b1e8d32764478c9c936f02644db4cb5807e32d26e7c02d1b9d372e0168dca9bbb00ec6ee45578132155a250c03f0941127601f849c893f00fc24f449b807e126a23fc02d08fd156604c85588aa302642a84555813215522a9c0990aa5034601480d081ab00a406a40d38052034a15ac09705690ace04b82b28573025c15c42bb812e0aea0c8c0950321065604a8194808f00e40234197812a065a024c0390091064e04a819298e300fc63840f5807603d207bc03b01ed03ee01d80fa81f300ec07c41fd807a07f223dc02d08f5035e01480d6856f025c15b41df8056077a0ffc03d03fd07ee01e81fa890300b4240447d805a11f20eec02b03b9076601581d883b700ac0ed41d78056075a79ec0951e79379627c8de4877b00b41de4fa58ba639b27d1c255056d3e8637c878d0e293e7e0c4832d08213e760a9866d1f2f01941e14f5390722df279bc4df0c39269e7a98f37134e0f8c5c68a8d13ee3e5c5c588391b762df27cdc78510a53e6626f87649f2f269c1f18f1c9f2b14bc29088109f0f202c29188129ea73e1c68f8f37934e0f8c5c68f531e6d3e4e26f85309ea7269c1f18f929e4f1cb45b24f21863631a24d3c9a716ca2e0c3968731170e2e24651c3511945269e54689f717063c844d3839d0736019c68f8b8917fe1c94158854b1e4e2e0279fc8311709269e7908b831f2a291454689f71f2e2e245ff872505622e0421c8f3f1ea6205c21c8f3d1ea60ddc1658287134e1d547bf4f9786a23e5c21a49a78e261c544d3847503a2019a7cacf95073e2e2c790886f1e393e567908f951f2f0ac45ff8d1f17113e56790843506a22e245c18bff0e4a202c5c087830f2a3c965c28831171531263ad8622934f1c4c38a846b038e3124792801a922f269c48b4f219f2a2e347908f3797122ffc4498f36931f26e44c74f959e422e244438bfe9f272e344478f369f232d943968b829f1f2d943988b829f1b11ac22b4f8b88ea1c6a7c4c78d0eca13e43894f8797fe2e227c2c17306e935be4298d6f10a93e0e3c3878900cd3e0611a8372919f233c0394f7f84b609027bec69510e13dee38f82fa872709e413b82fa817b02f41c982d69ef33d2c38d4f7790320dd27bac62b16f93dce37488129ee3202c28188109edf05b421d4f6d81c60c6c17f8e6b0b453dae0c78438915722ac0034f539ea610e24a1c971128532de65b83729283267c4a0426f84de09b417d4f6984760dca7b3c951127f26cc49f4f65873e214a7b1c1a103b93d8624184c69ebf06a40d383729ebb205c37c86fd04820dca7adc6270d893d660718ac2994f329c7364f578a921bba7aac4fd0f513d4e79e8374986b30d40394f51847a0dca7a7c4950b713d361be8f4b83660b527a4c46b0e253d1e0e98c449def0b3477b4f45892a16d27a1c69f10e93d062b1881a9e7f153c0c78f269e7b059c0a081929e770634093817a9e7335ac0874f37905e2e2a79ac723170d20ae44d882a9e671c8c5c04f3196f6174c5614f2f96fa3cb641c8b8c9e5722742a788109e5319ec2cf4f278f4a204a792c11d06e93c8e23a87129b470dec1b981451895166e2cd82fe8f4b1e646d147a38f4601943d24e8d81623a32790c88f11063c7e5c58f1d905e2e3278dc06300c21e9a78cc55d0c9a21546f08d5f8c3a099c0a284eb00cd10060ba817909990ffe200808107fd257e19081891cda10446af895e9e2f038c2e885a09cdf0b1440d837306f20fc47374ef18cc2197c0334ee38cb619740334e558cea35ea10ac215099138d633c86c70a2216726e0c06300ca0ee26d6c179080533a62e0857299a70bc4176814f01a5324e6498cb3805a1c5a4dbc5030aa1246e1d789b68837246c52c841b146221fc7248a2d1a0e1cd45204c89863e303e1e382fa9237334c72a887f19d2334c43f8d071caa246c3e9827f10da1a54778491b9caa334c43f8d07010e1aa41f683fb10da340c7718cb31912) (ReplayFast.packedGroup 6 0x444cf4f758c6a3dd20afc5e5158d045640a8714813f057c04f8114a1db059433c8c1aa1d700444b550e9802226e2873c5e51be534f669e89e4a1cb22ec36250e3813a167a870c6f90e3114d629a86c6a1bf008400f81010219437623b871aa1b724646b4810ca1b311dc2c650d788e2163286ac0c115ad434e05d8574a1a314642ce445d919e117460d50cf90762c52866c85510a61e8462a445d918a117445550cb90762ef2860d0c1219320ec5f350c7a10e41ea862c8cf1836234c00388c5210e1172861c1a7047d4306817883b107e2f6c57b8a1f156a2f4c860872917914306655878b0df2214438a826318a942fe0d990bd8f1642ee37c8714a1730dfc84d50b796c60f1c59850b59db615d2859c2c7059226ca858c335156d42be2eb881f1346334446788d318362314843845d215a001a84fd09f05b142b605d8cde88bb11742b950ab8bae207a854c4891415429e2e08574a14b118c2bd50a38ca636da850c0c113b5427e0608abea13b17cc264509b81823e7c84ccd7505ad425e38082330ecd42561bf81810821424e06182d6a12305b421c508f8026003c01e4997932e1f8c3e3508d8df21e3c38c508b8f7e2f42842d08515c5031e06388df11a5357e42a88511abe187a81ad02d0ca2194c81a4f199856214a6fdc64d10aa2144133855d13823c646fd878b0f3e019c0a2814f0c461654844c5271bc937ee326885510a2099c2ae89c11e3237ec0a7806709d6188c0518fda9bf7099c2ae864d138216442ca85f90a0e11f403384471bf5421e31b8633115942163998b82a1072e94840c723175141fe66a857a99af030466b907aa0fb14f42f186c0a0f717646fc5079953e295c46350778e662efa83aca4515ad41ce31386c0a0e32eac837c733174941b65f2906b95ee41a63998bd2a0cf2bd45f1873317a141963d08852a0c706cc38d50618e2e1c4c13281d6a0bf1e54404505d9bb6154282dc29b081d06ee0dd82d4a0b30a6c52250558f1641547788850a0af2f5429e8b70a0ab1e8437c885304c6096438c87670ed611c42948dd4a0a70ccc40f49f193e22682828c6f90f16214442987130a0a413e0a98664a09b14d4463504b87b2319a824c3d905f9411e1a3882c91b7236c06350459cda2caa821c4770f161c4a820c55f08e2115a81fc817061940f657b872917a540ee06c830ca073024404686c6a06f40b4330865f206b30ac66e8852952b2a54009800f002224ea819c73f15d940c614d8a3ca05f20ec4208baea05b214442a83b3185540ae16381faa053176456250278b8e170456450258c6611942b9502395e62f143948bcea0431cfc573501f960a19c4581501d95ba1cfc59f501ba0360ce41978ad8a0372b7c1998afca0334064193833315f1406656c831d15b529661bf8a58a02f20ec41c8b3aa02b405480b8ba10d062e4280bc6750cf62e3a80acbbd173e19c45d75013845e1da2808c593088a16e2807c6a70d52004a806c5210a56131a805cfe708a216e2804c23d1b45401e29d8537118d401625b880ca00720c44d8500181c6168a7ffcfff15b60cf455d4fff86520c9c55b4ffd82e604b27fdc16d03253fe63d280671fef11e438c4ff5850e0a2c0d84ff3847a3e0c3b34ff19f061d927f7c0850a4e3fb63b68a49047d3fae41a883116853fa6295852708ad3f9e01f803b0b713f965688acd0e5a2b027f1c17701f53f8629584a09fbf20cc4188ba69fbb0f341ec8b189fb705cc0954fb980f201d435947779f722f543bb8bc2996700ac6594fd981021f7a7ebc52f0fbe3f5604086b29fa700ac01482f09fa31c04357c2c110351aae35780830d553f3e03f807b0d653f3641a882f16953f2e2af86ff10353f260bb80f69f8f167c7e2ce6b05fd3f0e7e18fc50bc2179c5644fc596d617945604fc397722b4c2f18b749f8311a42604e779f4639da7dfc2c1103606941764fbd85de0bd416081d89f773eec56d8321156d3eee19b831f15753ee63b9877917813ede004800b059d3ed656380e316413e8e7d18b910ba62b227d9c6ff0e02006a7d8c59302a21632621c2c31885299607e864b14c93ebe078830c9f5b20cc7d5c83516753e8e2e585e515893e264e185cb14493d8e49d862b138511b6223846d191d39de5dc8b9b0b9a2b4a6ebc2cf007600f41884d3f805600a417a4c8f8eca29243d64a6d965a26e40d3830a948306845204a69837a323a532c60b0c9e29240334a6185e20bbc13181d894bb157427084d90c1611f42c64a59865606f416a4a55878e0c7c2074a518df215742388a4d89c2115a524c76504b61db2522c189066e105a520c25703ad28f61e3831f03ce0bec51ccd61081d28b644a8dd69453170c73b401b9426006a512c9fb1459288e4fb8a28943727bc51249ff93ce288a4e6ca1b1399270e50189c29373285c4dc49b3943e26ca4d8ca0f136126be4f989ae933f278c4cf499593b626524beca0b12f925c6503897092d7277c4b5496793d6259a49dc9ff127528d61ee8d3e810f275c043492d93ae24b2494c9d5125100e60138038805f273c017490f803a243a518c02b1ec5274613d8fa2808f009c0234049804e0122022c08b00620112043c9d1010d004e009808680230044043400f801e021a00dca61003528b6524801a9453291400d4a25947a006a511ca3500352736534801a9387))))) (q (q (q (ReplayFast.packedGroup 6 0x624907895d20f620d49065225902e32ca911c817005a00340058009005620d44b382bf133e0e3c4178847143e1dbc43f871900361de450352198012002c0068cbb139a4864441921f905e287a90ec76f0ef21c645035219a43234244f15219940620644e089f70012002c0068cbb139a48644f3863513f60b44167835f243e487450f5221a416265290fc6350cf6484290ec9e7103227044fb8a03243a27ea90cc9e70c6a27ec006800b0012486c4cf82cf2432287c1f1921d90e219bc908521b869a34fa90cc9fb0cf6279c31a921193b6482e2e08e6d185a41ea65dccbb2422223c9058854a423484450f89fb140620644e089f70b8232ec4f3867b13de3b9c4ed4cbb9406484450f8819138227dc006800b00120af4162899f13d632ec4f783cd227e276a90bc5270c45484602e805b10ee215490882bd058a32e41dc521190ee21544fd8a03103227044fb85c1001a002c00489e7241627bc908899501c60624736920f12d148566de896aa427003400580091f6e0b747648994a42321dc42a920b1032003400580090cde19c472e887112760d7c146861f02e20ff2907c321001a002c00488d7124e042c17e80c1078e48364f182bf12cd482e0058009075e0e7c1675205903217b46314ec990ee3edc4f589e7001a002c0048d3f104e0df41d785bf13de0f1c1908ec90cde48245128695240a280a904c0e305fa481e49288d51cd948160c4866f001a002c004869f0bda17cc20d893b13ee27cc00d862920fa42a68aa84109d93279c7db8d3f075e27bc19089eb078e0df443b88271032003400580091cba21c414690a907fa280c04181751d9228942f99203893616f2764c1890642038c76450a98be217ec4fd89f301c60bf449288d521523c5a900c19703221b540b58870a3ff34fc42a88b518a91dfe3bf91fd8722211a8b7c5e922dd47ee3c7878d00cd47e603180610f5547de1be82f2a3eb113c28f84a0a3e712342478c1ca3e30ed41db8066929b214c42883b5076e2532672c85310a21c540a98ce4a3df1cd45bc51ed92aa257461c88d705fa102408551eb874e0ea477880670a0e21428f4cdfb0c9a215442883a70752141c03351e78c5241ea8f2ccd10aed478e3978af6a3c3171c70651df8242188a8eec73515ed476e3c18808a3b3171c0608edb0aed475e2a784c6a3ab111425051d38a9e1bda8e8c833175d473e3948af6a39b1cbc5f051cb8e462f828e4c14706f1471e2e38df8a38b0bf4632cc65123d470e1ba825906f547063918bd2a37f0e0c81851bd9a8e0de41428f7ea377297431151b982da06428dbc3f306e546d61b58841167946ce0e9878f0f1a0bb4178814f00cd46c641a91af86d62cf28d6ca990022003c4e148a9837222a28d5c3fb01ed46a61a1830aa34f00dc45691a0a34b0e2431790b4a34705bc07a51a18a2e467e0b28c1aa33b0bf413a82fe890b12142d0519b816e0b5a8ccc89919713fb640b8feca32f11cc8a551958022004c01d5193805200b42cb51918b7214ac65a518f8bce17445cd518d8f2a21428c5c2af087146264488854a1b7177c0608df318fe0b5a666c5c50b3d32be2e2859f1cea207a00fc021003e333465790db13b1461e087916191ae25a2415c347105515c605d857122c1461614a840ea3070c6c55b4de7865a379a8c0c88d104545fe13383b8a2fb15743218590a2f7197442a5179913645de2fd8822a2db40b432e916ca2eb1a5c349908e9a431e7c690516b8df21e2c015802d0e3103f607e916aa2e700a401689f70cae165a07ec095013203f437b51718cae45be2ad8590a2db40b478c83b11dc545ae04a80990de945a601b80330b41459e02989528e931d245b9505b86fe416a8b2c5f50c86157486c4115822a433a887c2c7221d3ac648a8ead1d62167a8b1c45919d14586074859ea2bf189c726515d866e062420a515b888e13e423e5159a216165283ac3cd21e1045683a8114a1831cb45e9507586b63f32836c6fd03961c5208ac83b21822f9c8368bbd15ee222c5f081150e762f2208acaf7111e2d8c4458be105360dfc83a8115171a2bdc4478b6306fe451456b411595ee223c5b1888b17c20a6c1bf811520eb35cc4989074822b2bdc4478b6311162f84195837f05ae0b5405a81b322b20454326902ea2ab22e44bf4115822a45528acc78b22af20fc5ed51558b2a11dc3a38b78a0db20ec8365153a0d22f928a8c4850b3904f60c3813d0d89453e23b914aa29b02d42ca514b8ab617ac2c65149813a03aa8a3c55d0c9a16428a2c3311bcd305e60b82d6a28711dc2c951418122401a83cca0920f144fe19690b8a27b2f1c3918bd0a27703b418651398eca44de424861ca26b147c2aa5133a2161642898c5f921b144be772910b1bc1444e889861ca25b1e0c389512b866642c2894c719224f29043b551258a761b02891c56b0592206a890c3cd223f0dfc7cf511d858e446e380881aa233079c5d9511782e602ca88ad10b0c45444e0b9862291ff062c46588fea2231b1c27786c4a21f07e4185510d8e662f32885c14301460342881d103103d44262f585b6a20f1d145d451058e8a2e62881c9ab117640e2880c78b10ad43fe3a28b86a1fb1134292849aa1f71e2c38c50f98e562e0a860c35b1f9a430287bc0cb02a943d627888c6a1e70e0c878c189082143be53c800f0026) (ReplayFast.packedGroup 6 0x2416e89b9102e32ca913c3d305f532ce6599227140d48f60f38a0a947b009c0158a3ca477153c26452278e4a282a902c17902e60dda69fc699190528f6158822286bf1f4c3e8808685bb0d7c4f182bf05ba34fc51e920500ba016c4458899077d481616e8824947b0d7c4f182dd1a7e0afc4f5800d0016002451e8a1b075e20d44e64a3d85ba101c006800b0012006c51e913513bd28f61af89e3057a279c16e8d3f057e27ac1be8a3c85bb0d7c4f182dd001a002c004834f12d64814912c5f31b7928f614d8a3d1415488e440888d143e486641789cca40b205c6598a0710460d7c4f182bf001a002c004834f12d64814445887f1f9a2732902c00d0016002439d801aa26b0174013802b043e088c13e82b686bf0034005800906be2734902888b0036223416e88171966281c39c89af0be644d2902c009001600341af89cd05ba48144fb88171966208c4128a070b7e17cc2f8831513e626545018463018236f44ef8351069227bc4f381890e72284c20d8a1f07a6426c1be88550c4e15ec6be895d0952235c08850a1801a002c004889724512fa665d801a86bf0034005800906be265418d921913fd0d7e40b8cb3140e0b7490289f7001a002c004835f0be6208c414897d21420034005800917d23ede394896a97d30b7490289f710320034005800906a20d244f7838f05ae245c4dd92230c4e18bc31a893b14061a2c30f91a31ae10d7e40b8cb3140e0b7490289f713e6118c1af891919b22fa47db89df244a20a42df85f10af618d4501522585ba48144fb8819001a002c0048349132a17742bd86270c5e18d449d8a030d16187c2f891a30b6d3ede40b8cb31f6e281a5f4c2dd240a42844fb435f85ba48144fb90a1102e32cc5038027001a002c004802b05ae0b641c781bd1436277c1a88223056248d216ec00d001600244fd8be905ba27341af924313ee48f44cf89950b8e03049128a07244e284c44b8823104a17ec4f9846323b215dc1c7895d143633c41a8923b05b1295614d8a54a48720642fb8c62a47b0024005800d05ba273415f920e86bf0024005800d05ba2fa402e805b062a0d7c4f182bf057a34fc4f383bf113626541928e4913bd48be4be92118e5a006a1afc35f13b532ee391897c86bf0024005800d17d20c6c19689ff1436226c65c42dd97d222344128be9111a32ec42a837d103227044fb89fb001a002c004831505ba267c90889e706be19bc4ed8e578b8e395a90dc5c71dcd0d7e004800b17d2223465d885505ba4844167800d06be323449d521185ba017402d82c5068e0ee21afc00b001200345f4888d1976215416e8819138227dc4fd9225140e0d7c4b58fb78e52282a1afc00d001600241a4835113ce0b3c4ca89ef06be171c50f86831dcd32ee5f4888d001a002c0048cbb22ee26ba65dcbe90cae27dc4fd888d001200340058647127632ec9128a07062a189c2e184630ae6255461c810510461b2c4ca923d0d06287c43883c5060631a44f34cbb93f62fa432b89f70012003400586471276189c44688170056209c2fd86cb132a27cc65d8a070e2a1e2c764c83d141d32ee006800b0012118c7db8683143e21c41af921b13d63b244f782bd133e0cb41bf91d897d32fa4004800b001a48bc4e68cbb2422282a920c83b13d548366f68ed11d3532ee445882497d327ec5f48a1f0012002c006922f139a32ec906864d247f20e449d523d8b7e37b45055135805a009c02f84c5226a132291cc5c1245b062469d8df8a41b280c4fb85c1062a48343138817001a002c00489951966281c9169239133e0b3c66b8349247706f44b55239857a0d344f38ee713dd48b6006800b00120afc162899f2416279a908c8171966281c006800b001247fe391801a9f6f28a45054be993f6280c004800b001a48bc4e6920d1976189c5f482bf058a267c4f38fb7242227da7dbc0090016003440c881718c617e44f98cb324592fa6004800b001a48bc4e6887713f632ec5f48a03241a206402d805f12fa47fc352866518c617e42df89f3132a37b44b489272472279c7db8ec901c60c541a782ff03ce25aa91cc825001a002c0048349242947fe0068009001648bc4e68be910ee47fc437852f13d6021c3eb883f141d484e26189aea3ff27ec65d80090016003491789cd17d221dc501920d00ba0f140bc9239010e1ab41fc864d13ce3edc90989f723fe17044ca8315241148e64f5800d0016002491bc6a3246d2fa61af89eb001a002c0048be9246f210449d435f90ee21c472e828d102e0174016805f00560fdc1af808710a61f443ea87170f4d483640c800d00160024337867b0ce2287c49d88771cba21c41468be907ee0db491b808697d3397443b8871051a20644eb805d00b6017c90683fb010e2fa491bc5290c49483643b887124363974146920d10320ff4909808302e2214c3ee87530c49486e1f183e91f6e484c90d52358e72006a906c87f241948ce1c786c91d82211a918c3e3110621c2917ccbb00b6017c42288190cda318c2fc800d0012002c4f99225245b281c915c72712f9483640c800d00be30c44f688710fa61f44272808702e2189265dc00d0016002465d89cd24324832914c01b244f1c8c5055219858a483e41a89eaa41b20644e089f70012002c0068cbb139a280c4fd89e7243227bc4ed86350b820034005800901c6)) (q (ReplayFast.packedGroup 6 0x1b2436288310a7a19bc803c9b113da284a659ca03001a002c0048cb29eb719e429a4db381c627544e7801d122e248448a919b05aa0bfc242819b115643b460d84872001361690789ef0012002c00680db139a0e3c8f68a030312279c18b909b0822288c499927d124231a44fd40dba3da280c4f3920f13de0c5c4eb805b001a002c02f80091eb6289493e89f72522036c50f8877213644fc1be896710aa19942b1869f10da21c41fb8c7101bf03d42de40db801200340058f5b144a36142f989f3252247b4501927d13ee1764060920f13de06244f38317243e426c06f80db06fa0e2c1c68db310aa214c313900714261e1441b8a0ea00f14f480386c89b6727bc006800b0012222c410801b226a25ac14d8db3082a35a449b4d85a41e27bc4f3831723da280c004800d00163d6c512927d13ee4a44411909b071a0e2c43b8a1f1116006c2ec80c10312487c06c80df01b6361480386c50cde19d42db85631275401e4f3920f13de0c5c4ea89cf003a25e44ba897f1d5a245c4908cc711720b6417d87bb082a066c14a845c9b0b27544e7800d001600740048629210e24ec2b185b90b6e14ac33786a1010e09ac8038c1b0d8e36143dd5291a41e27bc4f382dd00b600340058009078a0f1c1e98967143e21dc43788710d3e1a9c35492379ffa021c143837aa43f47b45018009001a002c7ad8a2524fa27dc2ec80c1241e27bc0c489e7062e0b7402d805f021623b44758d7318720b5c17e837d06fe0f141e98967143e0dd443b885510e218343324f5ba41e27bc8f68a030312279c18b82dd00ba016c006800b001216642e680e3234e288c946893b0ce23b9c2cf8a1f12d2245443b892712f20bf41e283c710e221bc4b3852f1ffa1ab41bd808104821d547ad8850a34f279c07185cd241e27bc0c4831713aa0074060810b11da23ac6688d73187204146fc82d705fa46742cf85a10c6618dc1c591a6a3db279c90789ef062e00340058009243e27ec0719291111a48dc06085c723da395c76d82d7094a19bc3138919135e35a42fd923f821605f437851eda43e27ec94892370b8e03044f380e3241e27bc18b923f23da3662252c5c709494a464f3921f13f6038c90789ef062e00340058009139a0e3c94885bf0bee17ec4fb89f3094b03048ec82d7122624640828d6909494a4690789ef0012002c00689cd071e279c90f89fb062e00a494886271db6288c8be883312753b6e06085c71db637e2948d20f13de0e3c4f3921f13f6038c18b802d0052165c4fb80c10b8e395c16b866f1226246461c8d6905fa042c1e9817d143e2204378523f801a002c004837d071e27344468854a43f0024005800d242627342f888231102487a90ac779108d42962ee90a4a42717c48c0520f801a002c004920f143e484c9488a17252a27341cf888f242a391491f52a18b8e37e43418e66a42b484c004800b001a4a544e69291142e223c9078a1f13ce208c501888f0016002400692a1144a17cc90a52a1873e223c42a862700160024006802b1f4e267c4ed800d00160024950928f14454a9e02d802d0052017c2c991930aba19a2952c5dd13b54a8e0868e2705fd485668f92149edb079c2448f6ca54319ec905529f987225d251eca3d24514a7644c882ca523484c16e802900564a444f1839905e54a6e39f896a996732cc7b152998506090294bc81f1cea1682948d291252b483c90f529193ce0c74909920f143e00340058009139a0e7c4ca924b1426224c94889f70bbe030442a92938c4e337a948c00d00160024947d23f251b00b4014928b8c9a4a262ae8594a50f0e54942c8af1255365e4498d96a5071cfc4dc4dbd805a009c91d8dbca503171440f527f8f2a1c6a93ec5ed24f7156c631527584324922937c00d001600242f885fb13f626544f9846323b148de006800b0012288c2fb9172a427483c9208a1e9967003400580090c6a32cc2ae8a22a41f00340058009246e273490983e3241d484e004800b001a484c93a89b924de484c4375275910621ba4a4c94908cd48de93a921300160024006887d10de0f8c1f583ed13d648dc0435275a42649d443652798bb2276a93bcded12f949d60058009001a220c443923d137149ce073859ea4e3268461c82fea4df221c91ed24b0035484e006800b0012279c909923d13720204013802b2496284c4be81ff0e66277c158821ca4c3049c310876106f548f61f6800d0016002444188710cde1a6c3548a0313f626542e68e6d12d2249c0718027001a002c004802b24c2267c18d82ff03c248f44ef8351043d49b606091a4a4c30b74014802b24c149a6398897ca427484c3e98281051649a2935c73513e549a60068009001625f400d802700560874933c72f12d54996016802b0e35484e04387d10a5a148c006800b0012006c4be802d004e003400580090e5a484a931c2dd005200ac1d782f2a4c30d34178525f8e5626e292ec723140d496e1e2866f10e942561e59094a4b30cd486d4d998c4e15d23ddc7bb1b31495e2e28574a4ab21ec43644ef89da13bc2b94139a4aa104409c81370ae9495609f813b0ae9494e1b2823ea4a30f8c444924f8d1e21c2926c6711d31492e3958a0aa49348f44b5521d805a00ac90e524787160b52922c9ff079a0b144b3524384761d9a659c00d0016002431386351382288a16ec00d0016) (ReplayFast.packedGroup 6 0x43c41e283c707a6469c4b38a1f1406487c0c489cd10e2105c659866f21ca24da878c00d0016002400e89e305ba00a401582f1069e25ac02d90f1244a2892803d007143e00744f182dd005200ac17980090016003441789cd074a4902803c05b05ba00a4015801d13c60bc4410920f13de279c02e800d0016002480383c5078e259c4378ecf10e20d7c3e5824102e60dea803c00d0012002c00e89e305ba00a4015899505e60df402d85bf22e6483c4f790f1144a17c42f9841b140627cc4e68189200e1042878c00d0012002c4be801d13c60b74014802b05e20d3c4b5805b21e2280c2fd926aa1e30034004800b12fa279c00e89e305ba00a401582f1069e25ac0f39173132a038c180892112660bcc1be920f21e227ba701c17d1c05487e16e802900563a4e1d282f2840b2654071830080b700744f1920f13de279c16e802d005200340058009005608141e283c707a6259c50f805b05e60df41d289cd19663a4c423920110621dbc50390e113613a4e02d801d13c60024006800b13ce483c4f78205078e259c16e802900560bcc1d292a713ee27346598a0306fa0bc41e98a1f078a45cc4dd89bd137e357445d88b91d26285c1a7896b132a29140c485d905361b1490eca130cde21fc438520186fa0b74006800b0012211c90a883110661dbc50989b112761f2c43a86a50d46021c4e7823b0c321da202dd20f13de279c10283d3143e0024006800b00b62214900801aa41348744d886f9140d4806006800b0012469c8f6d24b1371016e10289e7241e27bc1e9805b143d469e4f3920f13de0f4c50f888100b508168b98204a343171c7365173803a278c16e83151fa5081600e89e3241e27bc16e8029001a002c004802b040a24844938933135a3a4c50b82f105e60d3c1be896b132a1044207829b0312284c6de8a029d27483c4f7800d0016002440f89950ba63a4a102c9e7001a002c00482fd040a24cc6ae91731372276c90789ef13ce0034005800901c63a4e73e8e93144945ce4f382fb003a45cc4f15007940624dc45d800d0016002465986c50d9220bc418866f0a7a401c50f420593ce0bec00e89e3241e27bc16e802900560bcc1be8204a33718bc2ba517385ba00a4006800b001200ac178834f2491007600e89da83770e2c0dd516f87ea0dca126c38b05aa09342074205840a103a87ac7cb114d436e00d9093a4be25f2764c38b05ad241611d837a838324140e04e93a4f6288a704c2830ecd355e11d876c98c70a34202405ba41e27bc4f382dd00b600340058009078a0f1c438886f12ce1a6434d868f246d275616e805b001a002c00486990d361a3c7fe8087127620f442089b112ce273e11d83f506f5270618b83d101ce0bf22c7c38d2125081614881e1004e00ac102821d13bd121640f8d570821036e18b83c71c1102f60168027247500764f3920f13de0c5c006800b0012036c4dc80bd140627043138e93139a318c511858f13f6174c4f380bd140627043138009001a002c90789ef062e036c4dc8e93139a318c511858f13f6038c1c789d5139e00746f989a3134235cc61c810523360b5417e919d05fe066c8c985a11cda17d48d089f3090a22aa2c7c02d005217a42ad858e9d270024006800b241e27bc4f3831701b626e405e8a031382189c749837d10aa224491e4e9393aa273c014800d0016007400490db1446464c8b785bf0bea27ec6f989f301c6268c4d08d73187204148cd82d505fa467417f85a1090a39b40cd88ab23412706004800b001a483c4f789e7062e036c4dc89c11d2627da6d9c97d1aef1cac00d4c63871e436a4e0c0bd140600340058009005a00a44e0893b0aba190c2ca49c1a41e27bc4f38c6307a6287c004800d00160f1c4b383c5017a280c16889c10c0a02f4501800905ba016c34c869b1ffa021c1bd823b1d91318e05e8a0313ce0034005800901b626e490789ef062e35dc41c8a1f18c61a544fd85d3241135de05e8a03001a002c004866f18c6287c3418a250bd249ea631c0bd14060034005800905a2483c4e0c9c1106627324e0c56f00ba016c32b917310f6215443683b9240221c437983f507ee148c04340bd801a002c00480db1372279c168920f06aa27bc18b8027005617940c48df3134226b461c88b9017a0bec20a81e1052249d205ec0090016003405e89cd01b626e42f289e7241e27bc6f989ab117606241e283d3143e27046bd86c90cde35dc511928d127619c4512855b18c621c42f5887913e614f400d4d77801a002c00480db137227042f28df31346334483d49c18012002c00680bd139a279c90789ef078e259c1e98a1f07a20f3c1e280db137217946f989a1020a0c5c16e89d5139e007402f8627138227dc8d390db0c5218cc31b8a2506fa0e2c49d88ad0d3e0dcc2b18c1b0c3a21d42868d76938300340058009251a270449d855b13f636163388fa4817b0034005800901b626e42f289e7241e27bc6f989ad117226ac45d89a31ae634640c486b7062e0e3c05e82d51f3e385c1e783d1196606242f289d5139e00746bd88470d92144c87a40db93ce483c4f78317001a002c00491ed1406036c4e68d8521da0f4c5118db3143d43b61c780c10c6a176485a4db393ce483c4f78d8507a20f3c004800b001a036c4e6838f23da280c0c48317254e49f42df85f913f627cc6d989791966))) (q (q (ReplayFast.packedGroup 6 0x42a0dcc59f1c06042a05ec89522d900ae0dc82d8804f0fa400ec34506210036071810a8017017c1864009803a009c2df800d0016002493c8a0312fa4a944d780bd21f500760158a07004e16fc00e800d0016002451189fb13b6285c4f9834912d61cec6de8a1293e7428441349db8012002c0068027144648f44fd85bf017a27cc2f389da93f727ec2df92a693f716fc8c9865724f627ec50185cd13b5009e0138a0a93ef21e443749eb82de03da4f1c7f90de5277e1c581bf05b51b6624486858ce21672013c02b140e00340058009003a009c342834923ed1a160158a07001a002c0048fb685bb0384342859e810f0f14438402d81e60c4a013c9eb001a002c0048027143e342c89a402793d600b40158a07001a002c0049229001a002c004802712d500a670481fa804f009c90789eb0056281c00e800d001600244ca802912ce34d406c9283001a002c0048fd3253a267c2fc85fb0be627dc50189fb0c6a3ca46168df88053009c90789eb13be003400580090052285c7e9929d133e17e42fd85f3071227dc50189fb0c6a3b6a014c0270056281c4ef881f134635cc5348fd313c5009e4f5800d001600244e68029143e009c920402d8056281c006800b001228f2013c00d001600244f58cf5137200ac50389df0052287c40f89ab1ad2268c00e83dd1a6a28d41cf816f004e3cf421b889317d100a600e82dd07d224748b581770619009e0048cd113d6483c00e80270bde03dc69a9240804f27ac44a800d0012002c4ca9263133e483c4ef801d05ba00a4013802d061a036407b917113ee03046cc923e805b00b400e4027803a009c016c3dd2481009e00e82dd005a009c004830d061603dc2d986930982021c36c827d087545ae00e82dd07d2247443e830b10de0a2c8b54e0985163822907c9f30056281c006800b001248aa904c53305222032900c533098547de39289b8a2e71a0c2cf4ed58312042a4f5c009001600344f5913493df128426149eb801a002c00489eb140627bc4e6888d104927be4f58a0300160024006922313dd32ce2fd882c93df277c4f78cb313ee27ac501800b001200347e9899f071e00ac503926f105927ae4ed8ed5143e1adc0058009001a3f4c4cf801d196627dc4f789df05ba27ac18690ed139a21dc8b9882710e216bc2fe5173904e17cc7e4887093d700741e283f3227e27aa76aced5104943c61c5829522813b56004800b001a20bc4e6888b001a0024005917299670034005800923ee32cc50f88252142280c76a888b2431428601590a1140d3b56006800b001247dc6598a1f104a1adc94788a29d0f03641e2830c99670034004800b23ee26547e9899f13de48046598e87139932ce501801d001a002c0048845071e32cc95385f913e6482487888351062284c4b389b110fe1f2c76a5209831226f44df88bb11723e7c36286c9078a14f490e52018bee220441351f7801a00240059134a3db21e443851a78ce2167a89ad135137145ce87d897c93bf002c004800d062a3f4c4cf802b140e2654198832d13be28f450d516b8a5e021a7e9c2dd1fa543ee87d801aa26b00ac503872512f943ee015925ca1c31874803c52f0ec931463ea86a310e930f63a2896a93cf09fc15b49d78f6a25f202ec73312d5016e07b8312805700b4015805d00b649fc509405b801a0024005805b142e25f402e87e313ae2094447913524cd275e00680090016016c50b897d003a0d24933435f9172257202fc28903f5017602e89d7143d017600e805b142e017402f8a1310fe32e4412834913ce0fe41fd82b3010e0d7c7ca8c3080bf1f8c02e802d00be00ac38d87170df21ea2507cd191261279e00e82dd001621bc438835f0fa605dc0fd831284eb221c13a49d7801a002c0048837105e26c48b589cc84eb0fa4437426d84ea09b24eac19b05a909b6136840e80b70034004800b00b648f2102c6f921f5016e006800b001249943c187950409007616e89d7005200340058009005600744f190e11426016c50382f324ca31443c18205941e273202dc00d0016002480389b913aa279c02d85bf22e6483c4f7881f134226b461c88b9234e103c2088291187a26bc8fb89fb240247b40f08204a40300340058009200e4a6c4dc51f780b6483c4f7800d001600242f789950312280a8f6c027005608728d3c01d13c60b74014802b23ed439636485130a7d30f6004800b001a401c39e89b888b7116c61e50e1801a002c004900723d9275600e89e305ba00a401591f7001a002c004920f13de279c00e89e3078e259c90f89cd13aa283e4188a0e93ab2754509920f13de279c1e98a1f078a00b401587cb10de22148728a070f064382872c009001a002c4f3920f13de0f1c4b383d3143e00744f1921f200e26e402d85bf139a301c4d18d19078a0b74014802b05e632cc90049d593b60024006800b003a278c4f3920f13de0f1c4b3921f139a401c4dc805b0b7e20cc49d88311362301c4d18d1921e2189c1e98a1f078a43944ea887505ba1f543eb9261010d43c6006800b0012211c90a883124114396006800b0012401c4dc920f13de279c02d85bf180e26b445c89ab1176268c68c9173140632cc0c488470d921fc63f88416a00f016c2df9173003a278c90789ef13ce0b74014800d0016002401582f105e60d3c410837d12d62654803801b0536) (ReplayFast.packedGroup 6 0x392c2068a9d0df21bec37e8aa509ca24b46fa8a890be617ec71086ad0c4604a470c4e21881a2a7437c8aa50df601e445a881500b2139403b80750c3a20f454a4df595423a5c2068a9d0df22a947118e20881b392c20687051c960264049805925662a843938a890be637d295bc821044137d66fa845109854abe1be82da9c974abc54e8e4b104621fc55a888b1cf54ad635885b6a567112c24052af8df22a9441192af1552222c71052b18252188a957c82915421bf404c8097012601dc3968a8909921c3c3978a7506924ab60ff821c9ddb3bb45544dff812e02546ff42079542106c5488e23040e2a72955c44b10054aa62f880fca54f10ec1f183c08f7b0f6c3de8862a54b2a842cc8099012601e43988a892537131c8ea84c8a52b1e3423787650a5a115a948c2b110154a3e1a48824a51b0e9415f83728d1321843444e5b8bb6396a3c0c8311a32334431a857321a6030c3c088468017002c1875283802e034a93fc23d0ed549de17882ed029e49da93ec2bf05da49ee1d083a300cd49e616086fd05e20bb438a8717029e141c93bc26700cd49d6458899898b31c043a9826518b2368a937c2cb059a27fa935c34f008d49960908154a4c717f402384c2a4bf156c92f52618dfa1c6292fc5ed0b194976284815300cd494e924865d1dc6363c925c3a710a5492642a88510752363a922cc2b076e2152920c54f0bea1bb291fc3ed10e148f61f5886ea47729f4008800f002627fa91bc89313230ac4409478184a622a427a805313221e0291ac0cd019e04b290bc55d242e3782917c5c101864874915cd530ae948a60568fc8a44b29c40088013001e2652911c31705f5487e29d8633140548760c386370d89486640c830b061e05d407b51f5899247d42625215814e0352907c14f01a147ee57f872d161d47de7e48312a3e32b645858af9161e2bf48188afaa3d70bc40538cd2a3d30a6446351b3888216724a6c07700ea01e42ae859d0ce22a52004c0091299467e00491e8a32b00248f55193801247c28bac00922e945ae00491949a43002469050cd801247ea78cc0091e3140de0049036a18f00248d94ce5801233926afc0091abd424e00490cca06b002481a4db5801236d2847c009211d3fe60048ff8a05b00248165055801241527f9c0091fe54026004900880fb002403e4fcf80123f3a7f8c0091fe129960048a6480f7002403d403b801200ea03fc00900fd00f6004803c9fcf00247f3403f801200fa805c009201535be0048d6e9de3002477847a580121e92771c0091dc5368e0048da29f0700247c14cd38012334a6efc0091bbd37460048dd09b1f00246c74d1d801234726dcc0091b7128b60048a2c99bb002466e4dbb801236ea62ac00918a930be0048c2e992b002464a40678012019a625c009189530ae0048c2a98af002462b4e59818206244ef8111218e22fc0224db38132025472c4a0782a6051c1bb42e19b6625c4170897d140e17e48fb4a079b6625f44ebc9710e4e26ba401c50708f90b860048db3140e275c40c803f007224b42c6850708fa424c6c78c2b05c2200a849c00913ae2064503858d0a0e36cc23e8591007e00e40a7880390aa131c00489d700fe200c00d8555111a424a87dd0fb135d36ce50388191b6626e489889af13ae1e5491750fb8e5a25f26d9c9d70f2a36ca86dc4fd09c90b8613388190f4e3c6c23982e10b29281e00489d7125a21244278ddf0036424c4eb8849140e3ef665489ae940f00244eb892d1de21e844b88849109e377c91a49d7940e006c8498fb713ae28927dbc00910323eda4ebc00913ae195c32f807f140e155401f80391f7a26bc2fc84c69f7b275c326893b0cae270c3388627140e006c2e48e9912f2245493b49d790a2275c49d90db10ee3ef2170c2e101a1436e50390da9fa713e42714dd784b2494a689c25f056d275e004885110ae375c50d8a07003601ec8b5866f1fa627ec44686d3136626e48be89d721f6464c68988629fa7002403d885722d621446eb8a0700363f4c43b9092a3270df405a82e1133e0cbc16b4fd38012206403d807f114a1acc7dbc5ed1fcd375e00483af083a10ac1cf8dd6940f00244968d1d1f6e286c4e18fd310a2215c715888b06fa26cc4dc8a0721f626548b6c33b031212128b5c8190c3e323489ac145025543ee1e992449fa7193449d8fd30012193449d892d1de20e9c850c84112cd3f4e71b8fbd907226ca7dbc6571c0722444284a078012281a61ec257047d287e50f8c3d111e436a61eca1f003630f40048e03143e0ebc03e892d1b42214c50982610a120ad403387a702a2074c17a4e09935e1d0c4dc4e03875e215400483af1c1210f44968e031e32287c03d88531a4214243d3826505ea064c32b80d29c13287c61e801a9c07287c00d83af1c0630f421e4e03875e053442a4c3d869a0d2c61e89b89b7b1e744294a69829210e250fca1f069a26e41a5896b11260ebc53488529b3305340c94cbb828e04b2534c795147b1cfc4b84a1f925a224c1d78a1f05620abc42980091b1e1e547de815110a9287e0048893075e35bc21e4a178a26467a509c78500361e2c65d897094170bbc179834f03b1281e2df8f8910323f9a05ec0090179280e33d86c093f721ec42849f3871e211a454c46508be22a24edc1910de5145e2d085170b3d0576070859f02ba)) (q (ReplayFast.packedGroup 6 0x22cc53a833714e1025603b807500f243bc04a8dc3150a45161968a709b87370c03c807700ea43bc718d2b914fa0c6c5384dc380f201dc03a90ef1d1e2ab204acdc3155a20d454080951c6137fe2ec8a70812b01e403b807521de1c1c54680fd153218d4422895d1d5a33c44dd89f3105e2a1455a8095110629d46ff837d228a29c295ccedd1d8d38c603c807700ea43bc3838a8d01fa2a6431a907b14e1370e70f807900ee01d487780fd153229e43838a8d0c6a081c54e807700ea01e44178831106642ac55a8aa5152a268c68c89f3108e2a141be83e306e608f478689f894f3370c5568a71257238c453c52b98e0e2a3407e8a990bae18d419a8e909b87370c1668e1e9e17030418d82d69b87370c718c2bf1c3d37be1c18a549b8737bc07e8a990e0e2a3431a8207153a103403b807500f243bc7188a710bb2030438b845920fe10346f78e31040e2a7453a8a710e0e2a3403c807700ea43bc38b914507122a04165892d08d6370c5444def8e0e2a3407e805900aa21143368cad1bde24b204ac8b311060d4404a4def80f201dc03a88b321de206407e8a990c6a20bc4188833106a2ad45528a9515021384162861d14fa19bc34f8a91241629c2383c207153a01dc03a805500f24ae43838aad116a22cc4188833106a2a9454a8a810aba27e416582cd125a03442388594995b081c54e80970126071c0d4821c9167081c54e809701263842383c0fd153201dc03a8079195a43bc53885e51be60cd44d18d731166015406880a5105e1c1c55a48b3954203f41038a9d00f201dc03a8cad21de29c44598833152a15742ca8477103a16447858600995b081c54e8aa11bde32b420692ed0afe3be2976c207153a4ae40e9840d0e2d32b61038a9d08e24ae42068c03040e2a74238855f195a165400b805501a132b61038a9d08e24ae4206871714e232b4459c0fd153222cc4dd8d5d21cd22ce3138845105e27cc41a8847156a2a14540837d116637fa708c1d31c214bae0e9834b05d94ba677280a109994ae653a92b915414b9e1e99222a573081c54e87330e6a2ab477e8a88a54f06a40ff52858b96469a779c1a103b10e5e94283969c0308f43b34cc58ac6331204ac097012a015c02a92a7087937c60fa830a9aff0e646ff48f187c621ba383c835150201e403b807521de02d488582d706fa0e3c1ba83e31509081e103870715522a844788aa11afe17e495c4d7f9be22ad45508f111de63c2c5564207951a1c1c5548d7f15424ae46f88ab5040e3c426bfc707155237c455a8e0110fe37c455a87050132025c40887cb1afd4ab604b809300ee38e495652e5889e1282970c01525c14b8e43e8da0a5c3067c66952df8ace159449652dd878a0c024a6c0fd1532156c4a68a90a5b7165c2c8855f08f94b6600b80d0a5af093c14e45358cfe14d2876c32d21d94b5615e91a8a54b103403b807500f220ec41c8a81152a47a62b18dc89e531704794502b9e1a206a776c2211dda07fa786c56b0ad224b2776c0970126088c0cf82209d5f159c40d4df19c021c1c55488b5106e2a944178ab1111635e63c288509a4f3a7453846b58d8e1fcc20a460987a625a448a88b912f2271469340fd8c122a3407e8d7915121ad455688971dfa3bb235ac609151a35e454485f51be2025404c86ef1d5e01e403a92a51e1a1ad2757c0990c122a346bc8a890bea024c26480fd110a2aa43048a8d1af22a2423b8eae9af303f496a8ab5110a22046bc8aac88db11c42364de9802a04aa07ec609151a03f42fb8de9155937c63048a8d0c8619aa31ec63d08c215ca6d9c24d118d339e191830091b30a548f44689861a40ac1884609a5aa2ad446c8a711be2171c3448609155a39f4673881e8c134b5455a88d90c122ac403b807500f222d46d98ecc8d13236404c809525ae19bc37988b50c122ac446c92d5156a4b5c3378099012a1bcc33592d914fa37c453885c7134204143028c390d6e2ab41948688a5af268408292d5156a23646f88a710b8e18245588e6d14fa4b5c96cc87107e6387a96bd2d5156a1824558807700ea01e43478ecca5ab182473d52d3834e0dea968cc9b08094b3e2b4881aa5530c84060838f18ca4b2a868c0e10d0e167a28dc51b21a130962b58c249cff15ac2b480d3125a397e0e682f28d132884044868891b31824558882f1cfe2ad2344c0e31cda4674634851702ca23643444df18c122ac45488df1155a397c95452cd8c5e15ca781c40d0c3e206c15f8f029be30d9c54886091562026404a807700ea01e44198a950d1637c437752c581a60bca304c609111a4b1455652cb87a631a2964c4e10c3939c614d84168c1318247388aaca58f112440d460981fa17ec54486091512388c77f52c591223b62961c7df0ecd4a9604c80950dde1a2c9528a9092b330e4634440d954210344ac47f18fe21b1a960c2f10142334a95fc17f0d891f9e228849a88271f9c20952bd88a21282759c87b10a93a0e1e28f9e9c971934335440d95421be47258ab1081a2ab404c809700ee01e43958aa91d063aca4acc40d12b14aee04c809308ee130a95cc72515594ace09483789d9b20cc54a48df91be0312725ce4b0df23b3275bceb714e9459e1c482d69d2f205c1a2830c9c972a742068e009c430e3c16b4e19826e37d68b3853e92a3254429f440d902a01d403c8059116a) (q (ReplayFast.packedGroup 6 0x32745468a710c1201e403b807500b243bc07e90ed1531182603c807700ea01648778a8511662ab43048a71063629f465c8e1b111e2ac270dca8511662ab403c807700ea01648778e310c1301e403b807500b243bc1038a9d1bd62a244598aad1dfa2a3407e8a99081a29c42ec80c10c122ac404a86350ede1c5438981b308b241fc74e460980f201dc03a805921de22cc5568a850c120d1c53e8a711c36081c54e8deb15123bf454688b5111e38745408e2d06fa106473d8871104619bc2f98e57152139ee02c80fd022938b64598aad150a223c45a88549c3b0e7c42a460991662ab4542860919ea2ac2304c07900ee01d402c90ef040e2a746f58a891d462a4477e8a8d081a0254304876f12ba1c546788ea09c3722cc5568a851c362ad470e8cb9111e39ea70ec8b3155a2a141a88e2c9c3722cc5568a8506a23b7471648b391662a3464e8dc31db122ce5428e1b156222cc76c4e1b81fa2a642eb80950c6a1dbc70d89a319a235cc70e8a7100f201dc03a805921de081c54e80c11d3a15ec0d98e6988b21c6a716c097012601dc7764e1d80f201dc03a80591d1e43ba70dc0fd1532175c03c807700ea01648778e8f103d38164d18e6923c932766f58a89040e2a742068d948e0f189c38383669167026404b8dc325710c7e23b859480b3381402c8315040e2a746f58a89081a22d47518a91063e2a1464e8ab1012a18243b789550e2a04140e68ec71c350c7e4598a7500b23b14743831f14f9386e1038a9d1bd62a2477e8059062a3a8c54888b31d8a026404980770b3a167c24180d9098611ac7168a7125da39b40fd8e1c80b3081c54e8deb1512381402c8a85069a3a8c5488c9d156218244aa81051d8a386c2cf80d9081a02543b78715039a22cc03b81fb14e239b470e4e1b840e2a746f58a891c0a103402c8a85193a2ac404a876f0e2a07341a68ea3152222d47634e05955a081c54e840d154238146968e949c0b370c76b45a98b320d9c6f58a89040e453c54e42e3816a0bba02cc2e3152237ac544840d0132024c02c84c9098616a424a8ef880b3016455682e315223b146f58a89040e2a7422c847708d62a34716881f1346334476280fd1532103403b807500f23d047028a94923718d467442e3840e2a746f58a89081a246c5588e1b151a11dc97a8e4b0e2e206417185949c3701645568207153a103497980fd1532016455692f114fa3b1440f89a11872268c668891b1562081c54e8deb1512103403b807500ae01e422c846b19d215dc7168629016a2a5440d8f0d039a1c541798a79074a2a0412183c70362078417d491b80b22ab4762881f13463344304c0950ede37ac5448207153a10343898e1b08ee2a3202cd2f114fa3b141038a9d1bd62a2445a8efd151a3a2c548891b104a29c402c8609039a2ac47638e671c35246e54880fd153229c40c48207153a37ac5448efd151a22d4762840d0c122ac404a8e1b0ede334438a8977039a0b7c8154609840e2a746f58a891dfa2a3445a8a7d1d8a03f454c807700ea388c5548609156a21dc42a837d074a246c5408871078e19bc4af460981c6062433d86091e513a2e1038a9d1bd62a242068099012601dc03a80790be6208c264846b1c5a3adc7a088771d162a5275bc207153a37ac5448099012617cc264846b1c5a103455880950ede1c540e68eb69d8b37ac5448207153a03f454c8ec5155a37fe77e8dff15194bc697885bf1d8a343c5564ec581fa3b12978c2bd25e24bd61038a9d1bd62a2423b840d1036310c2af892d039a1c5a978ce87155a2a3407e8a99057a081c54e840d00ee01d403c92f115223d0454a8629103e268c668857308b24bce38b871303a6370c53a874515514bc674380fd0b3237ac5448099012601e42ff929a9d0f0af41038a9d1bd62a2407e8a99116a3bf44598343151a209453a8ea3152229c40c492ed205625e44bf8ead122a22e470d8ab11c4621dc5548ab505363ca4743915c9c37081c54e80fd1532103404a86350ede31b46744059840e2a74206805700b21c5470d8dc314f2212c3d452ed802a0734669502b81fa2a64206807700ea01e476386c50c5240ac54a4eff871e37f618b82d49bd737ac5568eff1b864bb443f8ab51cf6081c54e8eff1c4637f2977c2cb10354bb604c809710254b7e2ad881aa573224c4094f03865e0e3c67c4ec781fa2a6403b807500f219bc3388a951e1a3c0a53cc207153a1dbc3c58a789cff0b141f9830a9c3f00540684dc3840e2a743b7879514f135fe15e8cd3258200540054a79812a2ac250bc01702551c1e04a8ab11346334407e8a9919d211641038a9d0e0e1e5476c4707840e2a742068712812b285c5568ed90e0e02544178ab5110e35fc70f4a178e0e02541a6882511063b1a383c707151a03f454c8dc31cfe26ec6ae8a1721562ab250bce7f137e22e44de88bb13763ab46e180fd1532025453c8707151a18d41038a9d081a01dc03a8079142e073440d8f0d1d993ade96f881a942f22cc53a8a85151a03f454c8a210112274c75b837d14e217640c48a450aea15cc36486c508220a4c14b80bf09da22b450b4eb7881a015417980d3014e206a73fc0fd1532025453c8707151a18d402a8207153a103403b807500f220cc4238a9506fa39fc40d4dc3812a0c545428207153a025c0498dc3155a0ce475b4dc3950a) (ReplayFast.packedGroup 6 0x2dba6f5cdd70c4a18740a385010cd9375e28e84f70aa9370e1de86250c3a051c282866c9b0317649164d2783ee0c2a65ec0c1065a3b52632c14f078530f61a4837b034e07ea55aca591aea416a558c3f915492ab63538aa98faa21b2552c7d710dd2a865e38a8917a12a7614687dc95330c5c2e080e3018206246348e27021506e607180c10b8e0c6c634891f124a33446b488d50aea189c0dc4a9198ca31a2546c72716ed2a263918bde950b01540088013001e2732540c72915e9120626284c709fe120253ed13f15a929e65b78739179929d613f822094e305d46384a2197261ca457249eb851601d24e9c0f30b6d26768768ac480eb015403a495f8e762bb23c0c2d30f01133e37f84ce929b0c8496547db85923eba3ecc0550286019a333c7d9010a1f6a331c66300c6199a3c0c0210f0122a62e6895e8047008c454492d806e47ca47fc5c71d61133e2679294916b0c6c72b48b3811a23fa236c44b08d922ae2af90108e0f17247ad41bb865606ea335c52f1fdd182640a900a8b531c0493f45718bd245c2206c2c5236d0d9e37d9040840f0a0c86141c18e164aaa07ec1ad1bad02660d08c3c812f02a48d14095898a147c264409380aa0044007801312f9022602a8011001e004c50d4079815227aa03bc0551b0101d6008908e80b32e2c5f38f2917390156304807900ee01d402c90ef228a22cc04a8ab500aa4a945484055812a2ad41038a9d1bd62a2404b8aad1dfa2a3407e8a9914e2176404c80930112041433d80551ec2167204ac097155a025455888770ae102261038a9d1bd62a2404b8aad1dfa2a342cc807900ee01d402c90ef14e2030407e8a990bb2022404c809312aa244c2bb82db08b2070402bc4c30032128202ac59901fa2a643048207153a02545588097155a01e403b807500b243bc6f58a891dfa2a344598a71116a101c206805700aa04142b8887710422ad47dc867b106e3ca491c8aa501b218a453c9101152a1c541dc8c8d13f20d9c187457181fa2a643048207153a02545588097155a388c554807900ee01d402c90ef1bd62a2477e8a8d116629c406088b50112209442a834906fa29d416d829b1ae622aa04bc0891166182403c807700ea01648778deb1512081c54e80fd1532103404b8a8d133a4aec2d485bf09062a4424889a3134235cc0828e07129a37245404367833e3c3204bc09701fa2a642eb80951562081c54e840d1d4a2aa46e1871308b2207c4d18cd11ae624b43138ce906cd0706459860900f201dc03a805921de0dfc54082c5081a0254558881b06fa081c54e805700aa3c343358e6f2202090204bc0fd0c1201e403b807500b243bc40e80891166025455884071bd62a241038a9d081a025c04980570e2a1c5c2b881c10ede370c53c846b1c0e1c1c5548cbd15020b541be8855114a46dc12081a7043a3b0a044c1b30ae20222455c931148915c603c807700ea01648778207153a37ac544840d0e2e11dc546845901fa2a6448c8cd914e2176470641c1840e2a746f58a89081a1c5c23b8e25151902264598207153a37ac544840d03661c5c23b8a8d08b2182403c807700ea0164877858f0382022455641c180f201dc03a805921de182407e8a99036638e45388a750bb2062406091e511da08240884089840e2a746f58a89081a06cc38b8477151a03f454c84590bae207c4d18cd10ae601e403b807500b243bc1038a9d1bd62a2420681b30e2e11dc54680fd1532175c40f89a319a222cc2358cbd08b218a454a8f41152215dc169840d040e2a740d9871700f201dc03a805921de37ac5448477151a03f454c86090e2a370c55485d7103e49643148a950c6626844d688b9020a22cc2358cbd0112274c40d8f0d033215c470b841711920a6c0e04571833201e403b807500b243bc05d82f70c1203f454c8a2113a6060435d859d0ae22394455848d154122ce4598a85151924b603c807700ea01648778207153a06cc3888e4d05a922ce304807900ee01d402c90ef14fa0c5c4598aad125a16fc40f89a1020a268c6b98095156237ac5448207153a103423b92bb1c961c5c24181b3129a453416c4a858c1201644598a7100f201dc03a90ef14fa0c5c556892d0b7e207c4d18d73040e2a7420680c11d3a06cc38b845923c924b64598207153a37ac544899d0132024c26484590c1201e403b807500b243bc53e8317155a03f454c8a8d0bae381440f48b394e210341038a9d14fa24b40d9871708b222cc03c807700ea01648778deb15123bf45468609062e03f454c80c103122a142f98a9101c615dc656c10b193b235c4ae4a85881a081c54e8a7d125a06cc38b8deb151201e404c8093098e47542068207153a29f449681b30e2a03f454c8609012a2ac403c807700ea01648778deb15123bf45468407012e024c751882306a64ab443b884b043a32b40d38ab5080a0dcc1e9913f150124b645980fd153218241038a9d00f201dc03a805921de37ac5448efd151a0c5c2068099012632744998a850c522a5453880c103123a7406d8919150235a408580e3152217cc7a084c9059a0b2c235892c993b01e403b807500b243bc1038a9d1bd62a2477e8a8d0c120c5c48b8d26950b03f454c8609040e2a7403c807700ea01648778deb15123bf4546831719ae29c2459c0fd1532081c54e8deb1bfe2a2204ac0950ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d7e4378871050e14bc007535d86de4c029adc7cd0f9e003a83bc6051f5940ce819907715d540ce3929032a4bb2f1c39f8af480ab015492e526b80aa49aa93bc05524ed49f602a927ca4c70154931525380aa494a924c055249149e602a9278817b015405e400980aa00228cfc055233d465602a9194a32701548c9517580aa45d28b5c05522d5348602a8d20a19b01548664f1980aa3c6281bc055206d431e02a90c699cb01546724d5f80aa357a849c055212537ee02a8dfaa06b015481a4db580aa36d27fcc0551ff140b602a902ca0ab015482a4ff380aa3fca804c05520113fc602a8ff080230154008400f80aa003a009c0550025403e02a900e9de3015477847a580aa1e92771c0551dc5368e02a8da29f0701547c14d8b80aa362a6efc0551bbd374602a8dd09b1f01546c74d1d80aa34726dcc0551b7128b602a8a2c9ba701546e94cdd80aa33726ddc0551b75315602a8c54985f01546174c9580aa3252023c055008d012602a804898e30154638406780aa019a625c055189530ae02a8c2a98af015462b4cbb86f20dcc0b88cbaa6b31e143b4535780aa193c3258066a6ab098c0ee53538ab60b1467e86950bd203c407988750b6a14b473d9323050e4d461bd934f828a04b29a6c8851ef94d2e37d86fd13714d2602a919310a64d1e13282f2a1d3015400990e89d0b015435186a51d094d1643789eb06254d0e02a81d31a5a1c5c2839276a6831cac5e9533f97c20f4c5ae533d8b663f8a88cd11916454cee1e982fca673015434a8f7d10da0fdc63885b50b76159c07a527b80aa49ea99bc263266b054c1df533384ce099417a4df58d8204f46fa5331878a21d2997c05518561d9a4f1c05507520e9c1b1806718aa136431047f78fee278a875c055002643aa996c5292657158c3128cc50c3a4ca60a38eb0a64f2c9c596872b16554c9605080f4a6470fd41b9828710e93e160bc8f848cb3015432a865900cd4c862e48deca63f192c311531d87a6218a98dd3130ad615a498cc9cd105e26ca98bc67b1dcd4c4e98891d117cd4c46417930b90722eb2733cbdf105e2f82454c055248a399c3c5884f18561e4c0a3815111520afc1bc823d14161e143c58bf0915322a492292fb1cce1e1497e878b1db9399e02a88a9248a4bec3138853076a464c1d28ef11dc613ec80b8b37167a2d2c985931126264c5440b86ff10e221bc4b3866f0a5e1f5c007911702ee1aa405a82e7061a2ce42ba8abd1cce2c5a98ac76b0eca0a1c11f531380aa4c2c4548853074a491497d90171696464c27d83b51de21c043b58765050e1f5497f88711fa21aa42b653118bb22af2985c0551152214c1d2924525f6405c5a583b51dc62cf47788b37232613ec1d78b3302a60df4004862726064c1414687d525fa2d0497f83fb02ea05c458b930b0e021dac04c8719261f1c8c59f530d8e662b72985c3c526021dac40a88170dfe259c05980b5157a176419081890aea0d7c20852ff80aa0044007801312cd22a602a924525f60d6c817884125fe0ed48c98153109e13ec4548bab260a4bf4984c72b17494c0e3b293030ed14c1e1e38ed386463b4a454c055248a4bec1ad902f10824bfc1da8153109e0ebc5a9919309f63b8c5d08ef106fa4c1497e930710e221bc337852f0fae2a540bb86a91a562e3c59083c711522b1a983c05516a60df41ad93070ed61d9414380fd26021f5404c801500222e941fd8b2120622b9c1a78cd2a60f01541ad8815102e1c0437f893b26021da414687d5001e05d40b880b305ce2092982c0550f963fc43b4886f26071c04980c285047d4bfe420924525f60d6c429878525fa32ac5d1873717562094420834f0e762b9a97ecb4510822ea297dc0550ca2194c8c98f18a48b01549228850a5f3054417752f780aa223c81a52f580aa1e547918ce4a5e7015423b90d90e261c5c7d8850904ca019a978c82f16254a761a8929ca22f205c40a8177222d4b2e292844d09c5137600c84dd04814aee02a84d900ce192408d861ea57303c418952ad838e3fd2955c2cd0596267a758c16f1d614a960d98268a52b05240c8527f8d02306a916c17902e2187a8f9c12106f147963928b08a36f125c2da51a38e462c22795c2b11e5545c61948af8a29b0fec1fc90eea28b0e4414c840ea1871a64847c7d110d941fe1f683eb21dd416e33780d90b5e167c581504180aa202c40482af0a9a3b8c66e8858a0573ab42b9501182ea02ca10bc055042e011a805c0e315713fbe08a8afa9f731a948774faf8be643f27bacf3516113d862f885b49eb7098c1b94c5980aa138426c81210252019c62c807c9e6b2bfc3938b0a9e1b3a2c5844efd89f61392682c5c11a093a1e7438b089df30c5c7074eed968a3b7659f8723168106f659f81bd15b93b6618b832b15b53b5e57e8afb070647c276ac17507f93b1e312861d028e04aa762c0610cd93b0e5a28779167d3ade41a8afb13e62cca758c0a9025529c602a887114e221b2752cafd15f22ae457d8ea186420f1c8794e958e4e1c8c5b94e8f961e2c2c3968afe9d172c3c743c723161539ee02a800f22d539be5858bb316b243b45664e579e6a2e0a726ce4d12be2f32726c7290e462bc2643cc871761392e7ba8b7f0c5e2e8271cce231c632efc716cbc31c4b1cb45b64e239c0a2f3470dc72716e538163918dff8e72) (ReplayFast.packedGroup 6 0x1cac5ef54f1a77e0bcaa77d0c9169153b63968bdca1bf0af4960830e93b3437c4ec54eb8e6a2b72a74cb6517061cb45c354e7969a2d643968b5ca9cb2cd45a094e38e5a2d12a70c1151695537e1bf9258a9bb02141fe54db9bca111c03f54d9857a0bc20dec1bd15f5535e598831d1629535634e8013001e3f9aa69c8351689534605480f6a117422c5ec54cf820a0dac41b8b7117964c845cb54cd801e006a5f4cbe912e12ff65fe8b2d062e2d7a5fecbf317f9532e15e8d9aa9931a8c30e94c78ad215ac03f54c597922de439c8be0a2af455ca61c83b298320dc5a15157a2ae2d2aa47c0a3291d52fe7f58b49107e2f62a5ed45917c552ee2b4856b00f952e65e48b79296f1c9c5e945db96e2176c5c254b580c601941df54b396ae0e3c584503da07a2f22a58c72d17bd52be5e68af116e62cac5688f6d173152b65ee94ab979e52a63968b74a9432ddc3988bd08eef1ddca508bc6a94f0b2c14494a5846e06c2a51c3f507ee0042a50cbd90ee22f7aa4fcbc90e6e2f82a4ecb811706526e3948ae2a92b5174a4a54999f9a20ec5a45497851a0a143b35495a8f22f9aa49c17902e21882a48c3fb07f20042a47c1430255090e0308242a91b04545a44bf997f22dd45cd85c91771522e5e3873717bd52265d98b4116b22c2c88f8acca90f2d145ae8b0f176e44fc5685119a2322ba2a42cb87161e383456853d387d24f4aa41c5630b69520666e8856a8ff4efca3ec33f05d951ee3518620a8f320bca3bc83717b151d64d688b9106e0dac5ad8b0d1f3e2b3a9c8c34f272151965bb946517bd51ce1a782eca8e32f1c5408bd0a8df2f9c5ce867b17754d9e9b38b92a8db2ecc33d8b94a38347045e4546b97c22e6433d8bb6a8d32f4ca33c837179551963968bd0a8c72f342448b72a8c32de4860d0c117c1517e0fe81b0a8bb20bca2dc83117b551664188bd6a8af2e6c33d8bb897db2fb45e2545590ae21441cf88a4a6cf19ec5d85029a6ce2e4a813d029204e2b0c2e68b7ea0532e448148b7aa8a72c6c59594518e5a2c9aa27c3a900cd513625b84ff08f5512e9b190d8a89304840a78378a88f20bc9f65445906a259aa21cc1f05f551068ff8970a87f0afc3b387871f0650f693d91f2a87705d40b7837aa8730a2420254378c9e3b92964c569259145ee0e9834b05e928b644a917b145950d640a85b90b6e14ac3f353ed80224fb2a19c2a507ca10eaa18cc550762194c3238a3507ba049c0c984389b7b0ed46de4e93857e3a4aa17c55d242e3794311542d8b2a163405a85bf2857338416b54298c9a157484988510f1634840a2814f242e188c6f28594a84f1f343e78e7aa84b020404187dca84719c4a10c5cb0b39507e40d82c1058600faa0ec81705e126364c688eaa837159c07785bca833071c6495417877a130aa09c6a92825505643c93a0a8271a9c03a541182e60b141bd8f8504b20902a07c03d06255036163807aa817502c1bd4cb1996221541d98d20a8170a0c18949f78fa627da8dbc5eb236d50260fb8312a80f0fe41fd8012a80b164c7d880d08d9b1b4c366858ca8071a6492a4f7f835e3dfa9fdd3e90d524fea807c0130932403aa00c2c907f207dc95c53ff87f603b418953fd89c21d928d2c0c1166646945b053fba7d21a9c00753f98bbe176c560402d87f600b29fbc38f08214fd60c48bbca7e726ac45d86c6a7e30f741ba53ef8292064a9f6c00f002626ca9f5c52f02f20a3400853e981e2159c2de53e79022202413082b2a7cb138498a53e3829606429f0c013001e004451243ad875a064a9efc74515d94f763e987d122d54f6e110821f04ba0ada9ecc7d510e94f5e15e83411a4d4f5612e82b4a7a7229c436500fa01e15942de53d1892e16ea9e7c3f310e94aee34892baa79b1f3c9e5c2a710194f260d481a304394f1e16182c1136506fe90580e31d3a22d431a86370c6632f40df9286a78b142444793c508720534033825b06ee0dcc79e8167059a191c09653c58a1209840338147140e0dd413d82cb056a1e1412053c386a210d421b82ab029a019a9e0cecf10de1f4473d53bf875a0eac03353bba776187a9dec55d1bc24eee30e812109b2019a9dcc8150eda292410353b78ad215ac4be53b5881e35d416a53b39132341a9d8c349008d4ebe2f6897a9f030e9c7c04eb38cae3aca9d6c87b1ef94eae2fc8d9ea7530d0415e9276a74f4e9c55f832315754e9e19d8329163146e637b91b90dd94e9641f883d16754e8e90c81f500794e866ef938d27354e7e2fc8f10a73b0df41bf8d8716814e6e42988510cbe464a9ccc8150abe158423b8a25272f071c38b5395911e40da9c9c29b22b94e460e282eca71f2154428938d8f36464a9c5c72b17314e2611c8010a70f195c4fd53858d5a21d29c1c81903920ed4179538197324dfe3958b94a6df4dfc1da83b726dd4dfe40c82f326f6160c6908856a6fb0de40b8812ca6f7206406782f2a6f31f7443a5377873a0e6c033537590ae4dce1d483a700cd4dc642a8851075234829b7c81500ce3fde6908ff69fb3020c7ec536d902a31ec3b38c5704ce13f43d6536b874e3bc2626cc4d05f54da643c9248a3ef0fcc8fb8874a6cf1cdc5cc536586ae0bb2929c89124a54d8e2ad8b950ab615842af8a25102a1cc4399872516ce2b945c98d67838e359a9b0c12d00ce05c41d3823106e5)) (q (ReplayFast.packedGroup 6 0x20d459e566185065982b3ec3a7191559ee15e92c4acf30b2c118837aacef225cafd566facde2f7ab3ac69d0d42004aab0c5ed2ac159ce3468691002559c615f881aacdf2ddc39c8bc6ac6758cc5da566d970e2e6459588b515a159ae15f8399069a0dcc13d8434acd30aa421c5585a26a5612b33c3590619599658e8e1515853a967528b3e8bb7176c5b85663961a2e145ad8bb5197a2b3ab30c27d04d1597e93d8372abf30e6c11695f8acbb07dc14745db97962e5c2ed8decacb71484297880eacb315a488990e12b72004ab0ecb0f176e2e645c3961d1656595e9058ad0acab21fc767565396522e5c45a8acea8bf3724a2f56519fce3f3ab27d2b117d159363b5837110353c1640b86191e093d461658f5086cb0b341b292c380fa4b0ab25c3690ed558de1659636ac931a941668129139e542ab23c1f3051d55ce3e988872ae5591630e861f09f20484033564396520f4c5ad5641846206c2b1fcbd323df47bc57b563da3c62f8299fd33f165558ee5ac83d3164d32b60718cacac3b58745c3563590322054b1a563983122b32b1bc23d06f558d600881f3294958ce31a8b84ac63049c3488620ac5f20c45e554a5a94a0042b16c5a900fe58ae3b295b90fbd5766aec8b2cac53580407b4fd5810a3f52a57cb7317322c3c56885d1295d589e2ae958b285e3794b12c083291d3aaeadc90e11d55588e3ae881aac432efc5768b5914b22c2aa6cc2bd0686536440d81a514c1587e5ac83c7164d56f6ade8b82ab97572c5ce5527aa4e2d82b0ecbdf0c6a2edaaded5bd17a1493e440924eac37126c2dd4c8983ce3222b0cd5591e8614b424d56178ac62ce2b0ac5630d1618728c7c83b1679173e2e7918f0ba62d9ab09cb35079a2d32b08c0751cf60c42b07c52b093558362b595d2ac1702a401d5609822a2cf285bd0b71695581e5a48b3d0c6a2cdab02cb41079a2d62b00c1772c01580e1e98b32a8af515c5f2560182de1882afdc6912bf61882affc83b2bfb20bc5a455fb82ce1bca870c4df21c157e61508268abef00ec01e801ca00f137c80355f5967a19ec59c55f3962a0cbc5b155f1a5fe20ec9f655ef857a0d0417655ed92fa1ed400d55eb89be1a3430e55e9972a39b456655e78e5e2adaae9c819062601d4ae9803cabcb2dcc5688b2b28c63c5aa97cac315c641645a74f319e622e6c5c485c715a53cc6a978f30abc72b945cc8e7116a157863b082330c42046c03355df906a2ce2aeec00f023e576ead38066abb32c6c3988b26abaf1f2c43955d5963637b459355d3903207e418955d190323fd4a5d4a69829e29a2ae7d039152d57365a38af3179e2f745af91bf1659572e5c8863516f557266f295990d4621caae3cb5d078e2caaae0d5c1163957160f680e51259402e8058b02ab87028401d55c1878e2d3aadfc35714c156f631a8bb2ab77395c5c055b98eca0a1c3b555b7863a0cd455d55b590762cfaad9d5af0f6a56c641d8b44ab5f20ec5a055ad801e024c0089440ab57003c04980110e4a25c2ad4cb8b1626383456a4ec3908e20d476155a78fae08bc3b355a5824a01eaa06c2c92819568e5e394d18e4a2f428b5d16b03ee534418955a190ea566430e559f839e0bb2acecb250e462caaacdc72316b9305660a8bb6ab3314a46f2559784b20bcaacac0e3165d564e59983d3162d56462dc80a11fcd563e38093890ecd563638082330ed5561e08d81252b0e019aac5c61d2afe188aac4c2070625561e84b807aab0b523c1795583973a2f446f68b76ab030f1c59743d987b22c72abfc173291d173e56285cf158145ae007916b00ea0c4aabecbb915a617645c4557b96920f645975579a2b611f4282861caaef2d241e68b60aaeb19346e555738552203aab8c00f025555be79e84389d4b0f1c5ab47bf9d4a2c1a3d9c7bf0f6a1ecc5e547bf979a1efc5ea556d9d362d32ab5c68d0a6155862ae93af2ac216e2ab4c28504fe09a2a94c44b088e15a43b5949718260dbc31281792a51559e1fa86a30025559611a876aaac72e5c33d8bb4aac31a7473d555f880a546e0bc951aaabb0b341658fe6aa4b205c3809524a84f39eca1384df0ed1556e5ce8b13165e3c8456a4f938d461f547c955598d3e520aa8bc2bf2a2d555ea4b82352aab1d9c3b5955389be1f7aaa8cc55074e424aaa7c60b0eca14bc3ef554d9ac24e4a76bced71625552e41a8b46aa3b15a4a8e554990363f44161807aaa3b005c270951caa8f223c6dc5545977a2e3458a8b631b022b5aaa1c64900cd550603e83fcaa7f1a74008553d85820b0c7f3553b970a20dc5c6553990622c32a9bc15102a60bcaa9ac34129b154ce146886ca8ff0af4a3f553190762e32a97c5df0b8a2b12a96c87d1b7154ae5c58b9d165e2c4c0dc8ad4aa5314bc009552786fe40c2a92c0b300f5548e80d8fbb16bd548641a8b3ea0632d245978b6117a22f7c8188af4aa3f0b1c164807eaa3b5464312551b810605c46f28624aa33051c0b8812aaa2f49ec1795515a3822f82a6ac56329a93cde2b58f37001d544e0b8807b0ad6187aa88c28d20264c0aa87cc252a1b536c30e550b801e149c958c56b256154265a39507906a2f8aa82cb790e622f4a75dc2c31d75540e5f08af70e5e2f4aa80c83b16822b74a7fc72f168953f604b85bca9f72d1ca7cc83b17c953de27c844708f553d65e88be329e7) (ReplayFast.packedGroup 6 0x2d5c5d88b93164a5f0456557cf96c22eec5978b9d2f822b52be1d7c3172d5f3604180850fa20ff44394e3daae2004c71e57cbad561392be4c3f910dd5f1e1fd8a84af8b2bac5ab8c8916495f0e5ad8bb5159e2ca4be0c18900195efe0c786f2af7b0fd4804807ca1d720d459a89a1020a2d0459e9321167128f60078a3d21d55eee2ae97b98c3e523c2ca57b1801e004cbd857b7af6a1a8c2a8530580c6019498257b58f9621b2b2cc6ff09c2596275ac81502523ad495957b38ece205c1bd56c380c25b0abd8d44513995ebe61c8300af5b211c41a9606af571a7c4365305a60a019abd4c3ed0d4a21ca526c5691499577eaef8b9caf4f322457157a587ee528c009800f14455e8eb9e8b76af432e445ce8b3921e62d42982c4d926094d76434935d0c495e7e326855d10aa21441d291930a0e13f4ac59288af3b30ac329979b98ae2152461c8c312895e662f285df16fd5e5e57d833515795e5611a92b2af27315442482ab08695e4614181a703fd5e3e094807eaf1b0f548a0578b84c6097c10c57898cf64c72bc3c4d926e55e165ac832f16150a7e3c989d1053e4cbc3b585290fbd4e8e2b193a2af070484624943caf032254722577f89a21354250577d8aaa130297dd2fb24895dee52493bcaef32ecc2e58b9492df5d2c9ab463f80a625bc31f53a38ad215ac9d15777863a0bf2a9ec23d03613d167a2953caeeb2af4bb9c83515a95dc63918b98aedf496456b576d8f0e5ce2bb5c1d9034a0684b99564185965902bb4c2cb06f142460bc9090aecf0a141ba4e518c3a39443105765924e0c02bb1c22d06e5362e3268ddf1af221446c78d8b028a50bc94457618f3a0ec442c575f802646b2809cf830f9e404abaed37707be10e2500ca0113455d6e74482cd10355d662ae858caeaf3154305860d2eab0e9c11a9565102e0de2ba9c091011a1b226f8c2c71be14ff6804855d27fa26e43c48f8309c24d5c8ef5751ae8e3f9aba7d3772e195d360fb8074ae5b1e24b96574b8742073c15f82ecae9301fc27257478e025accba38010a7cb006437f93e4ae8f1f3cac75745838608cc13457438f9e0042ba0c6ff09c22922b9fc83516815cf641a8b34ae770484aa196df02961bcab9cc4d90b515cde26c973582a2019ab5eca230c6a270a808c2cd2d7a40440075733a87a13643b557318dfe1384b5992432d3950f615f943d00cd5cbe40a860f2ac95c262a69708ae5b0e841568235039e09a2b95c23518a94ff680489b90dfe4ff2b94c56302520b34b5e8d2906f65c9e350823b001d402638082cb20115c962d48f5109b24ddab91c2cd2d79391e02988ad12a6306c29f8e46ae4307ec18853bda6ae4ef2b8fc5e514dd5c7615f927b2e195c6e3c384d90a9611cc325850aae3302340478414ae2f003c8754e198c4e31542ba86c50d82092470c57158a96142aa27d70d1f02513ab89d19310ad5c464a7853eae1f573c54585d7152d5c361ba837302425c2a8d7c83b235d293637f8a4cae1708d403357098f0e1364322850aae0f31549dd570589b2142a779c2571de55c0e4488858ae03059cb7fc141032149063219240adfb03c424a803ea7f34fe456185e716c95bee26a807ca7534ea4a5a95eeadf30ce419d8ab6adef31fc70356f5819a4a22b79d6f303aa315488056f384c61e2c37c81cd2326136498a56f198aa215ab77c83b166d5bb641d8afaadd7020c3488e629c071e543238e02add31be427096c925925b9e312814721995b8606e892ca18f074c37c90c70e31554eaa98766a61b4c345a0555580525b840fc9554adcb051c31256e3adb24d5c8ac4ee9a76e3ba44be56c38aba033cb6156e1834e00a29f8d37727e15b7e9dd862110321d6c1bc56dd9cce20bc5e88b2f16c21ed498e56db8736096c1b953f1858a4fc2b6cd3571bc143a61fb83f5001e43a2b6bc4e525615b5609083c2a1d30fd41fb90e8ad5b5ab4a6450e9812643a439990eaada71a8c84756d196ee12245ce43658df2098caab836522015546aa88850ad9f0e9c62a556387e20fbc00854cfa99e20dcab156cd85960dec147812700214ace16692b2ad9724f40ea8c54ad93138422b87650a5a58aab63c5a9047a06c426f87672d8b0a2c3ef56c3a6ae1652b52c2bf02525a9461256c1ab86164ab5fc5690c3e187409084d500cd5af60948c2523860dd431293572a86054c27d866c9847308c03f56bb87363d7cb2056b9801e43a2b5bc81906f549be162926ea4871f3c9214f69a92e3da2aa1c6452a853d6e7ad81d6ad6b004c73d9202ad67137c3e68764acd30f7cb3456b18c021632b57c2bf0aba00540948c25019a5a9432581d52a2d23369f496a683c7470c9ab41b5836a078c46656ad89b601fab55c4db00253b160328ec4ad531bec37e807d1eb95a9eb4f85bcad4b189427d927b2d47351c1bc828504815a8613183c280bb25f402e89b8ad3f1bec37e803aad3b15a400981270c495a6e3e98872acc359840fd56999fba42da8c5d18b00cd5a5e40c861123855a565bf853d16c95a4e3978ae8ad2349ec15f92c4ad1f1b8c21c568d95c6079c58e556b8a8e55aab45c1cf05e1597ea8b82bf04ae597a609c7cb18250d96ab282350c26137cb3c91c306ca0ddab44c03f007616eab43c6252cf2470c16694daad0b09643b55683a9a62f7ab40d37706ed36d64478db4acff))) (q (q (ReplayFast.packedGroup 6 0x2a345e35821b1de0bbc17894b53041486615e856b0ad24864c348cd2b1df028c0a180d2b1db46c45dd58a5b14a2f22c75c727169963a65f398e796c6639656b90ed1629638e41a8b12b1b743b456b5577b1b62cda53ecbe716c255dc53e58e1973a51bc5b098dfa4722b52c6eca2916ed36ae6d598b89fdf0454a708fef16722cdc59e8b33157a19ec91c5499a9323f345f358db906a2e2ac6ccb4131af20d45e855fdabfa2d2ac6ac2b131a6635433658d38a12634ac6ac153029a10f2c69c5011025357e43b9855212621c472e8d5f10a215a43c58d21307a2a740a2947ab1a32ce45bd8b9116a244fc5624e1b9c362f32c67cb911db62b2218cc31919ad633643b8e5d10a21d4c31055a5ab4a20543b5588d96ae1cec56f581595e22d145878b5d302a0cacc46587397261cec57254879d1a63228d6d487170d453643883fb051a0f14c3987d5229a501ca4891ad001e0224912913f1445632e6e58569304d632600b856b307a1892728c87710e2214478d8e50b18f194462a919304ca214ac62d09330aa464ac61cb87267e521ac60cb790e822bdac5fcb57167e2c245e48b8117622b2c1e6913eb17b2c545bc8b8d16c62ef456b84630a7a03040c48d7cb17731543298651069236d466e82ab2f2610f41f38192b17304545a058b78e762bdaafdc88d0c8e3914428919309fa140cafd97f2b16b5c14b894e51a9263942c56cdb5111e0d3485183af1b423154999c265266662b417658b3967e1ca456e58b1976261be3948ae8a35320ec5e44a13a5ee62bc15e9867102a15ac2b491a914261e44c379276b15f222c6de8c55271d4e369c68854b15b029406958ab86320cc455d4a399472488ac39c87110da2ac41fd9872aa4f549c5a444a581c61292c54c00f12e1629e3938b34b14b1c9c5bc58a38e722de2c50c5630c3e187487e94fcb13f4b242b1861d103643f438085bd27d200eac4ed5b117c1386e70d8bc29c5b3a54716589b851207fac4ccbdf0f6a2f9ac4bcbc30f6a2f22524c625149202bc7ec812ab12b2d245c58be717762b545b08b132aee44fac49d0fd0b795fc6bf88ad4b12314243d6588f971a2e7c76d8ad6b11b2e645c38edb15a11abe37e86aeb11701ec03f807d1c795e2e1608fbf103606acbc5568badea0b0c066968b26ad62265269827093d621e438886d29ba2a72bbec03f00fe5df2c42c7b30f622f6ac41c2bd1036609c22a9407265234aac40c55d0c8617dc2c657658912079cbb2587f80225332b74c6f90ac65ba4aa4881b283e37742de587d85824bb2c3dc0fb016561e601d8c9ab0ef118c5bc587584ba097c17955558e5a2de28d4c2bd2aaa326c8d48175292e100abeac00f2fa961ce3ea92feb0e34c3c5a24d7fb0ce0d0c2b5856917d235fcc37c19f243161b66b08c88b0d717b4c3057659e2e038c192976512d161a60cf803cb0c3158cc3085b6b0cf0d0c7e882bd29b2206c00586ff2b8561960c48110b0c7526c5c043d987b22cdac30c5b521fa4ca2c2fcb7730bb1cd457a49d781260044007801313ad616e3938970b0b31f54c2358578aba19346af580590da601443858558f3e1944428585399065ae2c04d80910e561461fd8088af535094bd45805a65a2a72b0ad615300a4ca630e93290c49613e0e88268a06b21f481a584d98aa183c3c9958cb0970f1c89f51c581ca02ec8e25849902a183c647cc5d191d611e1f583ed2d7161163d081cb0e31610e62a884903aa1c62c20c83f17a960fe41f8aeea13f2d3c84f8afcb07b14a42724d33a5125b0c6908d3310ad60ee5e68b5d16563224578583997962d6c5948c8915dd60de69088570e32098c1dc5835976a0624567583383a654d2c18c0190df63bbac17c87b0c8e4954a1298310ad639144389135305e2a72c18c64710f6357ac17c5290c4160b654e8870b0572d6c1918b28b0532cf45998b1716725f0455e54dd81065372c13c083002e136c0958624b04b0cec55c5823a202187cc10c263028a019ac0fc75313f560765918b1d15f241ec55d581b81120f1c91d581998aa2134c0bc1cf2bdd60565ae837f161d604e1e394e6b02314b4294845700fd603e3f385bcb01b099c179580b96821cc459a58098c865922c03c889247d600e86687530c92600aad2c6252b1a5692c02c6dd1ae13e663ea8f98a577550c95d861cb007046c310532d8a5a4cb2787c0a91e1e189427d861eadcf4b2476284e125925b9c9f2580183a24232aeed58f2bba01f2bffc64f26ae433484682570ecd5ff626f8a48a7a74f4c43a57fb87da5fe641a92feaf8f21c414697c6877f312c12c83beafef0d2c0e282f498bb136462e57f587d60fb45424433855610cabf9c0630a123942bf8cb8b173a471c58957ef8fa60fac43957eb8f2a5faabf6c3f700f65c8e2b59722afd721e4aa857b78f321e9409096d8aae31be4b5953058f961e0c98297b71011059e30f86f30283059c0a09570afd307549ab96b0afcf13ec312568dad1a0bec58e57e5a1de0e2497f56499bc24a240b8948ea7fb3a143e983f527fa5924bf1c2cd03c55b9626f97dd2dca30a2bbdc4df2ef55f8614293590c1635e2befc8792f695f767c196b2afb70fec1fc96d32d714f0616293c0afb32e2c2e28b9cafaf20c45ce53c187e64f049a257d58022004c4b841e38c1a078abe9cec52d4958ceb198bd8afa3) (ReplayFast.packedGroup 6 0x6414c8cd9190e6a1cb4578591996e61cbc5705905894a074c111821f054a07fa97cd33525f253baa75cb2f19122bd28c7d18f17794be6c7f83851d4601244129203266a228c2b18835166a4be45a0995529d54be615e92f8a66b480c1c298ff104a158c441887f324a1be4c9599192dce206c6ee941f1989480e1c288251d46641444c9465266a6412057c563015e02ac6949202b20b0e14c7f88251d4664144519969af9a52facb3cb63162a2f9cc6d8bbcb20b0e144128ea310fe6414a325943b2862f7acb2c72d166965865ae90ed15a164161c2882510fe55dc75188351d1e641459e59579bce2b22abdc83717094b7627e8712870b0e1496e834d1a1653bc96e8385069a4cd66858fcca4f3074caf744a5839a49e21c3c72f15c50e1696e83851972220ca7792dd070a32e44418fcc870b4b7430293350d6e12945a48bd114322abc5c58b9d16262cbc56a85c70636038ccab8be72af64124548891f070a0e1c66891c70c7f56a4279863eb2af655ccb08bdeb2c70d44c9644a5894a226c4118d1f32bb17ec6e244a5894a3f32548c0c106362a42252c89b249e601c78897ef104a5b4c008800f2fca004c2fd831520fe48ec9f09225144612944d75335a5ba4cd45a48bd132ba2f7c86499619106347ccafc72f15e9657699a92dd29de655e44c88712da65fd299ad3351f9965368e38ad6a66b4b74441887110da20941f583ed062a52fc3ea9334b2731cbc572583191324a7415884b710254cd6bf2801320fe4f84008800f244a5af476d8a22a5bb63fc96e983116924cd4ca690c8a66b60c496e933529de220441185fb28c94cd696e98ff112e4cd494788230bf6449ca5f5335a5ba60c4c7f933529dd5f36c9c9126a66b225c927886d13da3c44be68825051a17ec99a5831b1fe4b74cab9830b2b71cbc56f59598e5e2b6acabd94d1f995d965ac8b5116322afc5a6976515bd65560e9834f24f2088c10f82a703fd654e39a8adab29b493c440886d1a5e0a34ca6824307f960c6c188fccb2a320ec5e95831b0624b74c7f8881104a208c2fd994d329f0d246e256ff8de65bfc310594d9102208c2fd924f10da0a34c4383fd0df2600c389871529ee63f2c18d2dd306263faca4d4eb1669449e37c87830e261c54a7b9126b06360c47e65941b20e0c8455c5831912e493c4f68c311e222094b6987d30bf64cd4c10c3fb2922501c97f800f107e26c299ac3fd06a605c4c1888150ad615a4a0c807aa5bb4b745c58b9d16c24cd45f3946f304265245975821b0426502ca4d21b15a94cd6c7f92dd3282652499a594bb2862f4299acbdf17762e2c5ce85c116c22d2499a8b2f15aa38461e3818901c60c847178925124235a4499810f272610540208af505223842720c5c10312038c1908e2f123e24946688d6911aa33a408785a108b201047205949986221fc3e987d12f8e090c5425941a5ba53bc96e8b6116922c4c5c58b9d17762abc5338a1932822f7cca3cad5328b0dfc2e0818901820cb489f8de7216a0f2c1e48913123235cc08288bb126238d420b8c1b0532421aca1c72d16ed65065898b9d171630c443f87d12f8e21c459783c515322b5296ed2dd2e7d64fe5938e2f159964f637c87830e261c54a7b81d5039a4c52c9dc83b173d4b7696e8fccb2731be43c187130e2a53dc0e881c7262964dea7b8712b26b1cb45b859338bfa3c4296ed2dd106a2cd4a5f89ed29c564c63968b4cb25f2c6c3968b2ab25353dcc81d5b931fb02643b552dda5ba3f32c10c343057a486497cd82125f2187a976d23915794b76c7e8835320663fc99a8ddb162e2ce459e8b370b822cccb038abd0642038cc978815103215ac2b48967039a4bb438b834f24d6116456e99290ae6079c410895510e230e496e592fb1fe1abcc9786f92dce206c1618966b25f63fc99a8ddb310e6494410926b3251640e41a8b3716662cf4c818afab25b1cbc56e533586860af4976982124324cd4c95c6f91df545368a6886cb24f45043644ddb9bd620546ed85550a46649ac94c4c7099247542969927a9ba21d2c92c6af32464cd4c10881705863c040318061028e1ea4c92861ca66b187c3128ec509f619b499a87a902a20bbc40b82c3324b536c38959238106509443a81712a36187c3128ec509f61ea427299218df61c4ac8fc16b0329647640d991b83461c52c8bd5c1163a2d3c5618321322d646637c96e72a91090e43f8871104a30c43e887d313da39240fe9919102a20642b5856900f6073464a8243036164660b8951b0c3e189427d84e50df60b7e40d82df0e2d60c630f862509f61394c649830b22f2dfc5bd8b4f163a2b0c879d0f3322b358471759138ac617c42db8f61110229c2c88c72915e1643e2fd8e949c5f0c84717590d9b8e2e62c85c2b10442088c0cf935503ba10f41328f72b2130ac41108223033e07fc145828910221ba421d5907862e0c6c55f5901906a3bb2c36d86d272539c65ef8b6117762d2456a837f062a062489f80c1078e0b5c5978d73069224c47388af4b1ff63fc55095212e7e63fcc8052f98c4a3b1427d933525f219b2c82cb33320743b455e59018e46534a8d1d1a3161d63fea4c98fd93da52fac49c5630be65ad40b8817531261892c7dc3fb27c163e639198beb1ef1c8c5e44e25a9a61c8c71258f595122f1ac79c82f177937363938dccb1e3)) (q (ReplayFast.packedGroup 6 0x2a47d7502ba5f6189c42688491afa292405a93c705dd0ef62b185f30b6e20a4994926b1bae0ef42644217815e3fbc6dc92af14260d7c97b8217194e62fc85983cd20563fbc0578db925ee4abc1af8a13042e42cc1e68ca7317e5bbc39c95faa4ff421c93f4a498ac61bfc96484e127ca3d043298a48abf7584c5b58b4d15fe44fc56050b386be02bc7f78db9255e284c10b8ca725ee6184c5f85bf171a2d2c5de8be1317a476431390b7259242ccc4f42178ac64abc97b85f30b6e16d44148823265212546eb95fb077a42749d88353012e085c10a861f18aa2134424974504d25a243b180ab1e8157ee37c878b0e2a3d04055830503460b3a957d2f7111a191cafd8e4510a2370461581450296208c31086f30bf6137c2a94ca78df21e2c38999290e29284e0578db9255e624c97b8fef204e56c4509883b16822cf459c8b33157a2c5c3da867b194e4c72509c0af1b72641497d835f06860af490c8a133032187c30e98ef09b2464c17758f98e462c92957d893015e36e4c7c86f90f161c4c38a81b308b24bdc41d9027166e2cf459c8b33157a2bec33d80c1065a38346c0895d0c4e33c49579100b27b0dfc6fe58f9b1260d7c0578db925ee3fbc1e698f91682282452b8a9f17062ecc5ac8b9516166496ca28accb1f363e41e6c3cd1689624e1af8db91fde02bc5e98be1312663dcc82c6f90f165bcc38a589386be3fbc0578db925ee624a53cca79177d63ae40c856b0ad263acc3481c700760c3ac7fd55517c163ae40a856919253ebe2db8faf0b7963464258f8b232563365838ab915f2038c7945045a04e2e64568946b208957a6af48b26b19713f43d358c18e462d5ac5cc5f3199d62761a182bd2432206c1778e8901a55bf62f985b72dfa16d2c49cb8d2a022d2ac47c83b20562d12ad2c73916990f365ae83cd235954065cf8a1d14d62acc56b8b1516c62ef4ca28be09db32d3c5808ed92d19486e8e58bd2a4075404a7051d995ae2c5489f8b62a29b63045e4502b8e722cd27f7c35f015e222cc578dbb1b7235e431386471eb2341c25e928f1fdd12f64458d790f0a214c62a98af0c8e3d64683825f04c60df43138dbb1abe045440984bd062a433c41d988e897b20b425e8222a017222c8498795300a214437d8c5504c6097c38d944d10253d66328865318aa363c4298ed784be394272ed8b1176539464098f870aa136e61af91569abf2cdc59e8b3916662d2c55e8b170cf6486a1afc0af10ee20947ac835f25f60d341a1988686bf02bc72e887710e20a346dc891d07f60d7c8a687d50c8e3914007913531990d7e057887710e239746dc83fb18e220949d88349123a208c7ac8ed7078a60bc54e85fd0a46130c22c8e512126357c1be8627302a5fcc8058b37167a2ccc57d8abd20f60d7c7cf500b90ee208c2df8825062a21c41e28e4120162c1c55c8afd15b24e4c8158932a01747649014e519cba14a472886533195390641f8b849b7302bc43b88231eb23b5c41283151cba21c414683c51b724bdc3ea83fd02e2633431386510ca63154323951d0aaa3c64615837d04b256943ae8ce50bfa46b472097f3166e2becc498b169c8346b4bf995751c82402c58c4e41b1262c1c55c8e4115f9624e5488acd30431c8c5655575aaea2c72bf9d8d1160555d65bf8b7b169e2c045618dd3a23e35847904db9815e21dc4118f591dae20944388e5d305e621c54e94251b7236d41a88dd30832148c29497f3008e17f442a84c3290e5464aba85690c493d660578e5d10ee21c414697df2da636ecc1083fd1eb205ac32387f71c553d660578dbb315e5f7c20d88771046209418a8871078a3d62c02d8550f2a3392b73cb5931d62d5a7acc5bf1eb22cdc59e8b3916662becb31cabd15322c5a7accf59217320fc5ad4f59a0163d6417e89251ad220fcb31500b963a2be459190b915753d661c2900b1eb2480e41f8ace9eb30dfc89f8a9117210e167ac8b7a815f0e140579913293106a641a8b4a815f0e1490180af069a0d440d498b92dce208c44c989d2dd30454c9656e7a40602bc1c281a906a20d342f98ddaaa4f1cd45bb4ddbb1720454ca441a99106208c4f38ed6815f480c1c2856331fe02bc1a1926b035220842db85b52a4e228c6ed9861265242747a2849713f23792a93c1a910fe53bcc7f8385240606a441096e710fe549ab73c5632dce5ba2a93c83529822d2a0d4c0af070a208c2f981a924060d3cc8c98d89daf21b4c028871155a1f5cc494e71b0be2f420d4d8ff015e0e1441185f3327a52fa057d2031dae02bc5c58e71162502be1c298ff0352158ca5f86f92dce206c64980af0346511276bd8ff035265a24f3c86d10e25b4c3e998928353480c18a83850ac663fc2f988230b6e16d424b8495320a228c99499250df2206c18280ab2d12068c0d487170e2a12bc3c7875310ea0f144f3821d1dae549c76b973f106a2ccc5a28b1715ba0e3c0f3829b147164967878de509ca5a7c96e5905870a17cc411887f312b4cd4c4a56e98ac616dc37c878310361c5405581a32d114cd641792f9b2ce2e32901c3851d46209497c8899240651927aac7131eaa115a901d203320a58ba901c38531fe209497c8899266a480c751856332565b9cc508dcf2dd164161c298ff104a4be444c92031d460124c82991903a657bc2168222b20b209444c8ea30092) (q (ReplayFast.packedGroup 6 0x28ccca2557597762d8450c8aaf173a2f7c53399469aeb2e1ca9892ed1aea2e2aa4dc011144535d643b82d12aea4a3c1c34a59969e0dfc571952f1aea296253ec2e325da19bc53e8b3916922cdc59e8b3329362af459e8b3716722d2c44592390c4e35e4a60549b96921a8c35292ff13ee0f141fc96629c331be43c1949694fb0b8ca4d92ed1c3229f275ecb1b0e4e2c9253ec2d114fa0454445928f097a455a53eca7d17753866171949b25da1a8c352887f1c32402c75e4e1985c64bb4a4d887f0d4a1a8c3378ebd1c3202243e989f72fc242e270cc37f2b823864c99583f92260414c5855c197224f8456289f7078a426a70cd02710fe209418a801f0946570470c8bb1159648e4313883f1af22f0270cc37f204e1f8ccb589131232041466c88bb0b3a573c247983f0c4e633c8128e18b07f35e4394983eb2d70dfc6f38a59156d570643f837f251e57046bc87850f963154156880aab8320fcb294ebd97762d8456a8a8506fe426c3e98ebca9374bb45c5949b2017222c8058822a9372e0444582d12aea4a3ca4d5575ab8255d2cb4c5030aa9659e8a086c6a5db211441a8b39166e2cccb038b3d0cde4bb2ca0c2630e355bbe6dd8bf085c70b8cca08647015e2d1cb778bc532aa2f5c3c589fb29f1655641f8b46addf65040578b470e0a5bbc5f859498c924332ca0c0af17c602bcaa542e3815e2d1c6dc82e29b27152c6c95929818618dc2ba4db9906a2f8c6dc87e329f2644ea968bf0a9db030c2ba4db9906a2f8c6dd8bdc85c702bc5a38835015e2f3c5a382d105c62dd45f18db929d962ee5f18ca7178936e60578b4729f25f7c6dc41bf8b8206fa6fac0211be9517e165945e890b172c242507786b641dac21c64731754d8600a9360a433158c90c4d33b08634caa6ac6a129a94f160bc93c4909f213c7d457558f265d52a92c6ff2a4962163f19884a7ff0b249ff52b985924ae282ad42920a937664488dbd1dc64e3a516c895145a376466e544385fa039c07294429cb30cb472c4e47a072391a0dfc31b037d37d681c8df49eab1bec7aa590b802656aac5ec89d32155e0ebc18066afd31574bf450118252404284dc32d213562ee44798ba94730c5c51c57ad908a5eb2bbec0392ef95cee030973aa6c34d8409857938bee4602906c5d524194f1e2e093c69eb3191c7ac56bb80aa5e4ab51c2bf2d4556b616596baa823004cad6516d8b9645b29b6c23d26d94f160409410909f213c9e24c598eb6316282dc5bf20b54d260329348a45f18dc917521f8b82487a8dec2bf2379600e3489802afff1be4bff56e58d465b92c21d843318959ae1ef966a9847531c611565f80ca597ab13c58b2c4d544e0bc9512aa4b2054a92560d8ad25832a52c2cb29494e662ad9398997b176465e4d058c523412995c69f2655410644e9040a6a70fcc9a953178b9a4c5a828d05520a13d1640c8f44a027018480958b18b8637b2bdec7d72f79601e34d9806919b205446656a7902a5a9aa85d50b18495476a8e92c8aacf05e4ab3539185824e42c4fc55b236d50ce1a29432a55b1bf495646d98b921b6298fc55d263d3fce3808ff2ad330d6cb4c5893880e6502c22c68b32255d864499760afdf221cbf757db8dfa6112bacc68f24a95746326975897fb0b445fe54cb902a5742955c33f2995173e40e85ce89bb021426e5229857e4aaa2d8c5b124513f4e2238fd280ab099c02a56ef907e20ec5eb97df17c912161e581810909584e061863724ad57ee046808f082d0b8e17180af142a298c5558b8917722e6c5888b5f17ba55c6ca28ad2a78f030c31b90b4a66337c40fa83f927b54be633e92af83021b12865c72f15e540ae3958b449d2353cc5e842e3815e0b8c748878520562d045a38b37167a2ce45998afb09220cbc4d18cd11ae61c9459f86f921761c4c0d9845905aa457c67450b387aa1f14431502b815e0b8c74897df0f0a53e408a9531216640ac86550b396b242cc8b1c72516ad42ce37c90bb0e26071c0e8846b08ea31548598a1aa05740ac585872516121be485d8713038e07442358475133e3154859c56b304540ae19790ab134635cc70381b3217620ec7f7cbd30e4a2f22748c2e3015e3a445a08b47166e2cf459c8b3316862bec24889a319a220dc5a588790e4a2cfc3ca909310a2189c62a8ce904c639a2748c2e31c823a4441f8bb49d2342e47488f03907e2c32748cdb9015e2fac197881f134635cc70381b31d2220fc5cb4e91903e268c668883f22ae2f2c3928bc10f2a38ac38d862722c536e60578a12949321e4bed91ec942720fc5eb42e3abfe0b8a1dec7811e050d7e3c1957085c702bc97c82e3297e1f2c1af883517c62c4c5b094df15a90d7e5f58b8917162dfc5a78ac307064cc48b642e397d62d1c59b97972c0e2af47488afa842f43b41bf925917c502be057835f1fde36e497b92af1426158c10b92fb320a3f441de98610b7e208485998a10c4e3154426884914924f1cafd902b166e2ccc55e8b35167e259c0c484630a7a0b0c171502b907640aaafdcbb33162270c0e782c305d90b8e1718d7ca78f02bc6dc8fef255e284c10b9905077a386a859d2fb0ac60af4c339819313d40ae0578db9042e4bec7f792af142664141de9861104216fc2b18fd106be4bdc5c68b63177a2f845e48b7908c614f456b818920564b2430e861f1366) (ReplayFast.packedGroup 6 0x315430f4a13968e6414509538d8446087c13e81fea40f36b41718b1121922f8c8968bf0a35306241908e2f1c4e0032896c8791b7a31549c68e2aa19336b4aa54f038df244b26d6c2e31e0636b27e2cb3115ee2b5ca8081e7064a038c7e2507fad262eda552c6a30d4a220c83f8aa521dd3c0e781910f315a57f488798ad2191443e1a68d0a9e072bec86780af15f61a8c352888320fe43bc43787d71e053cce2888df49b5b0b8c6d68b4132a22e0c5d98b0b16b22d04057866f0d461a940498f3307f24b54145886f10ee635a799cb950b822c9c7358acc9b5b02bc1718dad15f63ccc8d48b45221e2d2c39195ff240e2cfa887c343015e1a8c35292ff07f24f5c88792d529760a2c4378877169264ec7f551a9b15e2d247e686a30d4a54c497f4f3396722cdc59e85c1166602bc3378b172bc62d147998b4b0f6a0f4c43189c5122a39b455e4f33abc62d1458b8b33167202bc33791a915ba1cec59f8f332c0e21dcc624f33967a2cdc2e08f32a3532ccc59e8b39166e17041a7882510ee46a2af1cb1716722cdc59e85c1166602bc33798af2353581c799ce65157936b61718f33235202bcaf18fd51b5a5f8408a92d51a5607ec00a8fc8afc3578c0578fd51b5a0d246f890cf1a5605dc73d94c7107620d45f381771faa39ec2938e49303201e431151a985c63cccaf190cf2fc246a4903d90522ad46a61718f33240e578c8d4872310762f82bf0d5e32fc202baaf1d207015e578cc5e591787f24f5aaf1c66f10ee578cc8b994790ee34bac8bc66f0d461a9443b95e3161e645c3978ad8abc7651c5818b99318a578aca3d947160e2edc7249692b28f651c97d98c51c9265accad8b5cb2d71704c2098f91cd6579aca3c5c115fa2be455c8e6b9cda39ac71758bd815e1a943519207317a20d45898a8517be0fe49eb995eb27764acc335917a51e0d24c71c8692c2207dc188830b059203dac5ec83516c22c4c5978bbb173a17045ef8ad51c222a82903d207219262bc86757e18cde409c41a8b9d17ce2d84773cb2f1dce2b52903c0af0d461a9443f9207315e43bc6ba87d32fc23c0a903d8e3015e1a8c35298bd10fe39243379027106a2e745b08af5165e2b549038c88b17b54c473d8075193554c61fc8d749e670b8c5808f332a6162360fd81d3258160fec8b8b8a9e6720d45c598af10ee2e1cc628f32af030d0c90c992a9b734f5cc3342e385c6077c5a38db90d1e53e2a71c7d7110e0aa43c1880a9b73077c5a38db929c55bbea9696eeaca730e408289c124461674ab8c1eb1259538e0ef8b47106a0b8ca7c8be329c62f745c48b9b168e2ee45558a1516be298cab854e39d0a1f4c43c883f17ae3906bf089f688532f243c58bda83bf0b8c0ef868f085265445a0442985c6077c3478e411696538c44d95ff0c8e551c6da9781167e3374393850308522cd2a71cb4b05a257fc323888d10a2215413383b90296594c59a94e320161c9c59f5653911a62f45a291570f164c3a720c2e303be1a3c337988d1c82594a214c5fb0dee10a44165653911a191c42a837d2a626514c9d883b16f260fcb295945911a45dac67c78522ad62f62fd91d2b11b0b8c0ef98158d1e4322bf9c351317a4a72b29cb631bce2b5aa65c2a7101526de40889b71015526e044975f244a43b454241df85c6077c5a099510d461a94049949b25da2e0ca658b40a9372d04ca88b950d4a1a8c0498b4116b22e0c54f8a091766295ca4d99251799526e5c18d75078a0fe45938a7d95322b320efc2e314fa077ca4d97f3168a2d2cb2995feafe7077c8648e41a5ee455a0efc6a50d4639040ef92feaca7551c98741df91060fac43787d705a252fc0ef90a303253906a4d86a30d4a532c72055e38e462e4aae0c3eb1549532e44186a50d4619bc16895c125ee428c7fd81df2ebe1f7443783e92bc64f820efcdb525ee551c44183eb10de0a0421d843906a233741d8805503be13f4a6586231d1a44d2af1d2251a9a48eaae0c883106a2a14bfa886f0fae52fa720c883166e42e41f5886f0fae3902a4dcdbb29362d247e686a30d4a4bb497f549b9b76526c864c8352191540656b8e6d1661526e33786a30d4a4bb49f092252172526c91d834707d25842a4dc8b5071236ec54252ed87d635d285cc00f0026526a6bac87f1abf1f4c4374a7d85c629f46ba8b3d166e19bc5998b4525da2d2455e8d810c4e42e47eb8d5f325a2d2c7ea83492746540497f84030a4e37c43118079061a3fb4a60550182f205dc889830d281a1384a6050b9967a2d1459b866f157a2ce443b8d4d162e4a3cc964d7585c629f46ba90b905a220eca805575801e004c00889aea1730b8c97686a50d4629f46ba866f05a255d443b95c1212661541be90b917222d44bf98ac503120f1c1968de7163e35cc94789312bc542e643b965316aa2afc0448d4d16322ac485c5653ab8221dc8139653251e6054af3832d1bce3b6c00f89131232189c082883f117621448b495cf0f1665145da581585a2605431388510f166102b29c83f2ca661ce3c586f919c9570643b82d12b822e645a897f3078e2c7c9479872ab8321dcae08b55157e2d746a68b19251e62326a6c8b51a9a482aae0c8772b824a3cc67872314a62ec45028a9b328a2b2ac67d911178557061bf90272cda570418b9663865a2aeaae0c01f30420dfc45a8a7b1646))))) (q (q (q (ReplayFast.packedGroup 6 0x27d45619897065a06247cf8b1d082e0f4446c47f3969e3c743f983868ee758043b947f396fe2c043f98b8d2c022e2c1c78831170a273c5618f9f078a3144bee47f3905e24d45c546b9903a284c0438b831e3a2c045a78921122a1ae43d887b5170a2e3437c872f15c6409c3d78ac3065a625c58e87f324b631a23f9cac3163a400438f96648d732074509808717063c745a786b91e3e409c40e8a1316fe2e0c5c6872f15c624d44e588b9139222ec33d8b01148627d456183d7865a062436387f3082e10541c5838d07ae5e3249ac67b106e30545c246b9969e2dfc78e8b0114862a2c4fa960117161dccc2a86790cfa409c561832d03121ae43f992330c7618e446c46b9871e105c49889351a32266c4f986b90fe96156b008b4f1716409c561832d0e5e2b8c4188b850df26154c4bcdc906924e8ac2acb1d122a248456196650e3a4002760c53b0c721b0476089f28ee72e2c3b78773170a1be44e78f992f4a5f76cb090b8ac0321dc849d09326cf61549b94f1d970e402c5c58db31e3939be28887209b67595443f96d32f4a42e4144c6a510e1021e6d98f0d1b66021c737881d14265f741448bc9177e2d5c5d89367312e2f0c5759979138a20dc98e886317822c941e282c506923e04a278df1259e0c341858c5509b225c4b00997cb2f32e4c91785c11536294c5028bbf12422454794859d01b2123c2469979164a0b141a4830d078a2b2c431832d031248e486889cb0c665dc646c88b908290a266d982892b35061631b81850d890a266d982892ee165ee26c973925622892144d7dd010e65eccc1828912bd66160c086c685132ecc5e9867b103a284c41b8bcb159a48e48b080e30c4e03641448b26b3071c8ccbd4289858a0d2472792cf061a0a240fa803d07e2542a8b0c5c1197a45842cf4e4f858a393acbdcdb3179a65ecc88598183124444723597f878a4cfc1628f81289e4b3c62a879109b25ce4958801ab2f736cc04397dd176e51ac91785c1179a2f84cbd893312f2271441b8bd51d2a36cc043946b179a2f848598a5f14222edc737881d1426128ccbf88630f862b440c48f9f22220e2c723597f878a4cfc16283491f02513c186830b18aa1364b0080f732fb07dca85597b840217045538a11122a4c84b368ad0b2f30f4c18b9442982b4c744318b1d078a0b141a48f81289e4b3c1868df118aa1364958803a810f39bc6d98c15177e2e045c98b5717622c245e1808715d71cbc575408790ee4a3c5928087159530566d98c151d1532b60c485c125f2450405f8cad0ae930567378db3182a566a72bce892245305660a8e572ee159b675688ef122e396272bce572cda1c8c4af8877251e2c9c56680879532021c6a6566d90ee2f34cbc862710aa0df4c88928f16562b44b368a99010f19bc0435979b22265e4947895d16562b4446b80e3197965e68e38ad0ad9f2144b6788529cdf36cc7868db31cde65dec708aa09cdf36cc7378aa0b2eb64ec4e78a8532e70fdccb04e6f9b6620745098e6f315265c64188bc0b15364ecbded8a932c25f544e7d7bd059a04a44e75961824e58dccb758a987ea528c1fb8013315139be6d995bb1cde1c8ccb0596f81021a94cb597ecb2db0fd41fb8088b2c365845db596b89c25a72bdec7d704765ef437f995189c21db2c9dc6a318a2137c3ea8c7b298e53243128ec531220dbc3b457a587ea5e92c70c82f2a2962f65ea8bcb2fc31c8c5e0559bab362d62bb8d77117295f766d995baae873b14c484db3903a284c6d995c59116526e92486510ca64dcc6c788529b67526cae28db3010a020ca4d881d142662f45f38b8b28f2137c3e68c7b26366384313950b0c4601fc09086ff2fb955c626f87cd259e31ec03f4db3a936571440e8a13293636cc7ea86b302e605dc0bc8c3d0cde1f8cbf08b9d17ce2eec5e88b8b16c228645338aaf178e2cbca3c95712c6e189c98d911309c23f3c1668f85238631940594c3d858a0c3461e83129b67526c6d995c5962620bc58a51c5a0124b3c4cf4db3a936207450998bd173a2f9c5dd8bd117162d845e3946f28f236cc59782c531c24b3c3138c25139a558c80497432c6d36ce91785c1155e299c50c87e307a60c5cab886270c66309496489cd03321c0411e95c51266271485988630f5e1f0c7f9876700c20484b6f837d238a1044b298181122636caae2c317124224544e0922305fa57142ce5571862e0f4c2e08a292ae225e44e286c125f242cc43187c3119e253c29f84ef12aa30e4b298003288555c67568921122a434c4e092230b3a07b4ab858e1b1c22eeac5ed49b2fc320bcbf05743824e5d0a967c6ff259d5f865c68bbd31b62d8aa4dc81d1426595443f96d32fc21a94877949b21715f8643f965510e20fdcbf08a84b14f20bc542584789c208f403d57e190fe595443889ed29460fdc00780132005433e057868f219e2bec5a597e1308e57fac38c34329f1616658b91a115795f86057868d16822cfcc3897e1314d611e44698c4b02b1be469657e1912e17ec2a7882d24d64a6aa7cc5fb1051433e86780af0d1e53e4323888d248a455aaf1d771172553e6c0a80aea40f566c5ab50cf815e1a3c8674dad90e261644364d5f910e36b4b698e85308e357a6d6c88710e25b4cc234a139b5a2d1c50994f8a193074c252938c942736b41718b1121922f8c5099206aa63) (ReplayFast.packedGroup 6 0x1fb64188b5a8513595443f96d332da0a24044474d8df21d34cb686a30faa5ff426f886d0ef731ec3b694c726b91d364e78c5132c202221b2d00b2c022d745b1883716b664c40f7c78b0df2580485e871308d611d41b28059a6e65bc200fc01f103a0dac5094053a386090200fc81d1426014c00f805915b21cbc49a415d86a6209202cc81d1426021c0299601003e18e402c90ed156e1cbcb324059b2be5f1a029c059138a021c40e8a1300a62c5433d882f106e218cbc48b13161a0f1457c86f90f160b14891944f259e5ce44cf40538c72007c02c89c51376021c40e8a1300a6057428b97890c6a27cc418876f17b61be40f7415d938a1ae4417995f02b91ae6c6d8be682bb19ec417886328f22f7c5978ad5078a1be43c1835f2486458454280d91829014e00f8059138a18e4043881d1426057402944a7871a45020aec5c112f224cc3978af713ba28ac55b867b07ad007e00f89e1145e18e42e08059137625e44998087103a284c0ae9601126a2c4c55c86352a72062437c86c9312e2be4c498209195a1df48fe4209879e0a5420a415d803e01644e28087103a284c58a867b106e218c58683d30df2625c57c401f810e01644e289bb12f218e440e8a13003e128c396815d0412166cb3241ef871e1c540f78712841317f44148f1106922caa0aec72d00a608240ae834907ab2cc44178b2e8413145c1c78635105e27cc5f0876f28ba1be4781871503df11640d9891b19aa37f20aec4a303de4c84616815c83df19eca378b31058a63ac4fc945c82bb128c2e0815d0c6a246c25386c082bb2f9c5979479058a63ac4fc4053a0162f84a35883710c665fc5ea401f8c7201644dd89791266021c40e8a1302ba58042e08053062e166c00f8a2714de599456a838f0c6a27cc9e392f90fda1fbc3be877b0d82103c4568679079e306a029d6010b8207bc029895d11ae43b435c405383de5804100870500a619bc87691c7165e189c1f983491cfe625c6128df10df600f20f7d60115aa2aec41882c506924e8c4fc8ace80a71704029966515aa18d44f987ed0d81057602c89c512f224cc31c8087103a284c104859b03120cb406082010b821c1440e81ef12aa257408288d722d238d465e815d022203640458045117a2304467898b0e9a0a5420a83c507aa34dc598459b83120cb406085c101c600348b088eb187204142cd85a083df471c31382010e0a014c337867b184a2cc416283492746625c64286fb1365014e8e3863323c21704c948d0d03120cb4060903900a6044446181ef1dea46ca029c8ed11d635cc08291b3004a2514764805283df011446188bd117e00142468903115a1c841c5826d03dd166e38e859a92873d64924463b858a0c2a28bcbe728de4c72104cad70cf620dc4318acf07a61be4c4b8aba80b318e4043881d14263ab448a805915fa2d541048adf0e5e2d748058b610c6a471c55f420995fa2d5455f91c70c6a2d84b008b630cf6468458c82c506924e8c41b89f916b5016648a8639010e207450982090fc618ec02c8b07162a3ca406c872f15b263341628349251e393c9d19897061a228c0fb81f50df60fc44a1899e80b32074509836b04121cb439786390c7624544778ead010e1c142e0805915ee19ec2ce848d2bce03041968189238e478408886331185016631c85c104121cb4397863b0fc6261448a88ef1d5a021c382881d142627d402c851720b603041968189238e32f48f081110c660364461848d23661c8433d978ca0b72b5c55d8f29058a0d24c4b80d927460c3437d86fd07de0fc44ca8943aa1604a432980d70165145e48a85c122d20c5c4a18ab30a2e2b5a4a1c915124219ec913871d0b39230e02288c3004901664518ad500b24a3caca463b8412245431c8087103a284cb00863b14ee28bc583872f0e5a2b6455c851715f20b141f98349312e0c34414969f20b65c8a28bc1890b82245449088ef3126038c8d085a10a2e043c33e871d008a0c0445e83cf119d18ee40e8a13010e580410488ef0c7218ec5dd85c10e5e2bd435ccbbb15aa03041968cbd2f9e036416283f306920c3231dc209103a284c043863906d620745098ead0b8243b431a891b08b21cbc55b9601122a3ab431d981d058a0fcc1a49897061a0364b4f859f0cde5c8a31dc38f122e37f40d987170df218ea104c0870d7208245878b1520164bc2104c6b90c72021cbee9485010e18e44a185c10656245c47798552016082456858558b820cac48b88ef15aa082606081890222082474e4943928652165db900b1775250e2e089151d5a1c1440e985520162b44a42946b1286471ac2ac5c1122a3ab4a3797f12b52250e99091b30c661d34012894313155f764fa838f122e655abc6cb3103c2393a35cc639010e20745099601126a1ae4be3978d176e595443f96d30fe65d7abe3cbdf2caa21fcb698825150a1a941a997c718615e3649a90ed2ccb2b44b2a887f2da61fcc9124f1d82420dea60ac127187927d6876882f15ad24d6587965510fe5b4c87787f38d4a1dce1fb88708d73245c47790270ee60e3c35c99568ee72f7c56a887f01820cb494797ce8d733ab4876891b15a21164781863b90622b3a31cc087103a284c5c18b7f169e2c0478e86b9126626ec4e287f30f621edc3da8b85171a1be4b00877317160e3c4f9863b0c721cbc5718a431516)) (q (ReplayFast.packedGroup 6 0x56e4aa78dc293030afc3db89811d2663bc40d92cf1a7215aca5d807b0809260615f87b71302076413295571f0126061d282bf069e073c1778c55127a63bc3c897831a7215a4a5d951308091ede89192cf007a61e228ac81d1426001c15f83650a2a1edcb2a887f32665b4c4c089dd0df61bf469b800f19d134de35297ec99d31bf437d8cd5936220c44e64c158a96204a4eec2bf1036240c2b489c71182019c27281cd002254dc09086a50c41271e3cb8f22930321fc78892cf1e061f2ca2691da8f6f145440e8a13000e26043db89c713ba3052656c60f1705305637e86fb102a2074509800706ca30546568cd51282019476292b1184a149c2724cd58dfa1bec40a881d14260afc176927d10520e842fe96a508ea3f8438d850324c532b609482bf28e60d3c41283a12d4a1a8c3528869001e0dec13d82830435305637e86fb007200f4507834f043d27764e386fd102a1edc40e8a13000e14544c081d313ba283e37e86fb13eb006c4b5872f12f927760ea881d14260afc09496a52d461a94175987a938f207450980070a2a26041b282bf0d7e206c2b5898b931607344e3499f80c6267a4e3c7150e2e141cb48899f80c21ea24c5c56b0ad2006c4b5872f1dd11ede40e8a13000e14544c082bf06860fcc73f8d2b0f6e1bec37e969f2b8604a4b2f929906f51ede003881d0f6e284a4c0c365057e1be44e782770d7e26040fe898b133b1be415f81cd2a79262e15f89f90ad61be435f92cf24ce006a4c0c6f90f6f0d0c25287b6928b18d47324941857e5a940948fe32d460b9c059490380c2075464a48c1a4f6019c09096a2916f63bcb5147efa56226ca3f2c73516351f262a584c28f731e5c7c547b786860afc35f8dc92246002c2b4803a8a2b145440e8a13000e0d94a4a460f870e2e1a28ac81d1426001c1b282bf0df25e0428a835f1e061e0c9218715039a0754307971d24f6019ca9484051f0a01ec2b580c92021183e26c846f0a0a4ac498c4515800e207450982bf06ca14543074781905e2d823becd6106011d3637c878d09b256e4b158eab2a9e133c31281292c591afe1a793428c7320bc56a460fa63627e228ac6f9057e073411e96c70f1e13d63c6943c86cb0afcc6283a52c02021c1b284f51092194c62a96cb258a15ac09492b31a7208b4aaf871a89eb0e9449e8d210f3e1e84090943d1a7246f411b840502f2020c7314365810e0e9415f8343094a0bb4b658d21024246f2043c6f90f165b2c38a4007903a284c043800716f62e445a88b0306ca58044ce8b9c8917273c628996127c10d960038b9f06ca11064178b9c86cb001c5cf8087103a284c80582790df21e2c1b29551109a10a662a82352aca555c209c61306ed0d963c591012cb265ec9b94279906e2e5a00fc72d16cd001e043881d142618e400f8b0b000e58045e8962f04ef1be44e7805907ee024c35187d52ffa137c436876d18f64edc9ae4059939e3144cb08092800f2d6440e8a1317a6001c01087af20161ecc37c878b0eca1d9c26c823500b1001e5e98bb3000e00864178bd0800f2f4c8058bcd000e2c9c01082c50cce1be43c589f9259e448cb16860f09b24dd2003c67b245e170454f8a5714125e241e98317138a271c4e489cb1d5a245c4908915133622ec45c89c124460bf42ce921f049a0394464827703d20a540038271088233a213bca9f141223242ce8a5720f245042458e350d82001c138840b13a9008659382c50042519a138c627081e10541be86bf1302215a0f7d6391c69008637c878b13f21d9c11e93b6803f2074509836b103a284c043801f03de00845b0827105121d345ae87b116b509c64178b62804320745098087003e07bc3d7863906ca216c2148021126a0e3c27a8271082619bc33c867d18622a9c52f88b1133220c43e4427184e209e413b8a3888270e3c31a85c1062e42d442d87af0a2a245c49089151bfa27048b4859d0e3e0bec1e2883110de104c43f8977154e1e0228ac85b0f5e25e497c86c1106214cc28a841289eb18d427a866f247259923bdc075002639ec91d926f116d145652d8a5f10fe476a27acc31279e2caa209d0390d82145493a87c88043207450987af0e0a1ec42098021161a1be44e784f50d463ee227ac9cf10ea21b41fb90ef2ffa137c3bd40218f6e1ee431a85c10f5e0e3c18b87ef1d5a248448a802101220234afd91550d9100862e091691382246c1c78635062e42d405d8021278e234c4a084f50cde21d41e2922303d611743be9145141e27ca27ac6350b8248348d9802509ea3b02209c7b1103a284c3d78413161a2be437c82c507e6448c8e244138c6a17043f78ead21da434c2098091011a1f9491944138fde24548b48ead0f6e1ee43d784130b3e19bc9e7981c88270e3c4ab818125f205844bb897f1a3222e420989f28fdf26ec3f289f288531ebc2148bdf2caa21fc61896d30d4a2a12214c7af0f622c4c5ec86f908522cbc3f78ad4917f0e2c8a047ef81c62a6492d916088530b141f99123259e40244e643658c7217041b2882f31c90d9640e8a13010e007c0f787af31322f9ca37908b0df21e0c1af92430eca1d9c54298470ad6372477341ef8f5e402cb00836517c21ecc37c878b03dd0d96b00900b0f5e1c143d887b5310a10a437c81ef83de64dc3b2401f810e2074509801f06ca2d844178b630e9a) (ReplayFast.packedGroup 6 0xe74090970d06f20f1411e875b10c64c6c31189c50c4e3ab4bf845158df21c540e381d126361d349bb80672e1a3da409083e1150a137c803862482af1be41ee82c5068e4b3c8918d35061600ec7af9725073a4332003c81d1426055c00389dd173214546e34aeb9dea65bc9f049ddacaa21fcb6987f327c12606beb8b96800f055c5cf800704f108360e99472800f055c5cf8007103a284c22098af010e27744c086ff0419277604398af0e022772106ca250ad63b9a0abcaeb041a145440e8a1302ae595443f96d30fe6024cbea87292e2d055e003820d315e055ca4a4aeb800e0834c578157292a257e43f8e4892b32564575895f177d2bae3e28959978664445e647c58e461ede5758bbe841b2074509800702ae145410687b70f8a2564530cbdf140720c45ea49598e4622deb178bd08f8b65c45e347b7857e0e9443b885310aa3c6c62a98c704b64acc962420d82ae0834a4a4289979262dc5f0420d841a145440e8a13000e0afc1d293910f6e1f14144921a8f8b00543298c5503924b12144c515041a001c40e8a13074a4e441448e5d0cf6055ca4e85c10f6e006400a82bf127a3c6c96281c9034250f4c65928d0a0e140c1e29493080a36e404289c5094224543e29263097d0a261068007103a284c1d2834324323efa106c157292a055c28a881d1426001c15f83a5041a3a243818451116e0a240938121258a3bcc0ec928d00ca09941e2893d10a6189c501895919d2101472e80850aaa35fc53080b50aea255466395031b7319ec28b4d7fa4d62084a3484c7323133a628a8157116e20745098007041a3a241d2828902426272501cb81170e1cec57149598b822ec45db873b15d122de0ab881d1426001c1d282bf069e51cc17781cf116d1f162ce8e0528c5083640e8a13000e0afc81c881d1426001c1d281570a2a0afc106828902424b140ec8265127a1844b3847b7977e2bac5e145178f66218a144c2bf2d460de403280611de65a42106c81d14260e9415f9473039e315446096a3127a141c27e8127041a18746748fce841b15a4a2093b682af20745098007057e1edc3f198af041a055c4e78db310fe0a244f692cf2da619bc352877b001e2a14baf96bd0b823994b32420d857e1c0411e8f8b287e1f34008812706f25db493d4157800e1edcc57881d14260afc7d98ee904263f543db881d1426001c15f8515315e3ecc40a820d30ce3ba43f1815726b6084c0948405001e542c8e183750a420154159880c82af084c33782bf02ae3e140bc9117204e49ec78280b509d24ac43138f1f0a2e23442ba848912aa150608295e8842704a440a8eb51d921892106cfb3102a001c3db98af103a284c15f972d1dd204a41068fd50476189426c943c841b20745098007057e14543db98af1f6608347748129069e20a42df86ff0fc61f149ad8405001e542cb8e972306ea189c6e5805509d215043378fe1101a3c7c109938d283a012405a84a30aea145c4aa81052a02167c86880e71575084e10984c312b220bc5e98bc914522de24accbd131ba2f1a3e2c81d1426001c15f85150f6e62bc7d9820d1dd204a41a788290b7e5cb440a87e30106055c7608fb90bfa4e3493e80b50946152c25d804109d21e1c26c97050c4a189c3378517169e2e3458e838515860f4c190895911d6043228bc51711a215d401b851912aa334408289772a02573caf487c5119e253c29f8a0306d5083637f8815315e207450982bf1afe08341f78db8841b416c9ad834f0dfe0afc007950b09be0834a39941d00aa570c3b483611a55083682d800f0252205426f86250a424d6c1a786ff057e422c95982ef0eb2570c406820d1935422e82d800f0252137c31285212a164d6c15f82eb00aa02cca13880d06c2083496a505b87e203b46954fb3800e207450982bf1f6640e62b5881a8a2f15d44aa8cc7020a145c41795009fd304a4202800f2a160dd402a96b29d830afc0418fb905d64acc7c28ec09f7304a42b580b31fc640427d9c81d1426001c3db82bf315e3ba27c5c7cf047650fa794cb6303122b5a28bcb610a2e2cba774d2cf1aff55c44d9807d00f6629a3dbc515103a284c00387b7139e35fcc54993b1dea65bc774800f01261c8c7d94ef5939e0044a5199609dd31edc003881d14260afc40d856b0a2a35fcc5492cf23fe3ba26bfc87725f51ede28a881d1426001c15f87b7102a1bfc3808ee718b6228c5f495bb025217047248d7f28e23bd431a8f291f163ad46a38fd51f0a10127c5c129057e49ec17384d901663f8c3124f29902a507493e80b509b215d431289550cde331c08296dd2a013bd677981d904c64aca773c2bf074a3b9cbca8f81007a01f403d803b25a13b9e62a893d0f225e0a3dbc515103a284c00387b732ee277611e8015057e0e94946939106f2048461592c52aae5daa3dbc81d1426001c15f87b713023b9c77a82f331de0de46a38235047610144ee808300f6544c3ef80c918ba019a77ad27b074213644ee8be90ad604a463e8625200e58aa773c81d14260afc77381d91de60994131955706e53b9e40e8a13057e0d3c0e789dd17d215ac0948c7d2e663b0480386b32c563e14764c4d924f531f63d6989118f93b06094856b057e4eecb91862506c21364b9a82ee93bb13842b489dd0f5a624428392c9222633a67f486b293bb15a42708eab2d92))) (q (q (ReplayFast.packedGroup 6 0x352c6908e05875249926a5c71310ae11bc9b94a1b8ca6315469089c383a21c524cac049059a0b2c649922924de270c01e89b3143601f44ca81d107a64f6c84d8c551042352a6e5c56310360b341658dc910463f9c06a8c7d0d42065407a85b9088a1c4c690884b1092499263ec5630b6a16dc226829f812e18920dfc0070ac606fc15f8fd113f2206c9678ee717d25ca409482131a521a846e3800f18c608ec959927b0742136463e8768837f06fc14f95ba9b8f0fbc1f894108917158c2da90fd0c390a7e14f81bf0915316e14082208917122c62d442984ce0f0a14fc1bf000e0a7c21494709b73098c7b444298852155c40b8dc7025236e469483792e4e3ad26e3c7010dfe371a214c5570ac6206c21482cd0596371e4b5897d0e5225c214fc1bf15420a7c2abd79d2d9d0a7e0038c4f037e158c14f88170dfe1c042ab85f31fce04a46dc92b31d6a0dd411d86a1080936e6426937309b24ac22abc007037e0a7c38086ff0ac6012423f8dc710423f9c0948d290aae1f9c6dc85b90b6a4acc0bb823b1cf5371e38086ff102e313c6d981291a52155c6dc92b31d6a0dd451889d10d4250e410c4db9909a4dcc42597049b6700f403e93da853f313c2b1881b059624d441085f300924e3451881dd00c21e4cab2829f265e137cb628220989f0b148f48349259e1c044ee87db025203c41f88d2900ee0c3a4eec03b007a0c3a49ac56305960b347f3842989c210a4615884923bd10a6b2c97571d7106fe0df8f1f085263cc214848b905e639a214c1bf1146001c37c856313f20b34165874d139a2eec5ef84e10826189c33681210c4a2c4c5b0882315aa16fc2f980c103122ddc29e8d7d08b216b422b44138df23aac6748622837f1d3437c878b26e610a442b415788265592003c81d1426001c0ab8b95037e220c1f189dd10e2313c3f9886f17321a8c24587dd05021cbc572835111ff10ec21a84418296064a0dfc157173e001c0df8dbb088106fe0ab81bf32191f1621e83e11b3114562378712837f055c5cf80072a8e11020abc157000e329428a4157800e14546dd88990fc620745098935000e14546dd88ff02ae001c40e8a13037e269cc3141bf8a2a055c00381bf1762328cc3741bf8a2a1f140ab80071b762074509835b037e328c6d98db90cf6473a6dccca30b8220bc7e24db38c6a2c245928bc90cf6482c56541bf96262f1c50c946f037d1f168cc80068a2b001c28a834d1a16145400398ad0f8a23fe0108bd28f8b055c0038515315a1f1447f87231ccd23fe4178bc88f8b001c28a98ad02ae63d228ac157000e2074509851511fe220c1f188712f5221bc35189eb1c0a313c44183e310e219bc3e288b69aff20c45e847c59a1658741a887c4837f2abc59781bf15a9313e1f18883073e38743288aa5a786213a47fc515292a055c003881d1426223c6da839f1c3a428c62a826111fe39741a896bb087a0f840c948ff82ae56ec003881d1426223c70e8db518aa0984a18851502ae54542e0888f1c3a189c33d8c4f06a2213c1e28db911fe271448a95e891ff0d4433d85c11b722a944e2891511fe579c8224c4f8b82223c70e8627073e10d421e83c502fa2a9633d8c4f1b7114560ab8007103a284c97b8d7f11060f8c438993b139e65d43f9866f154a5d7c85c85150ef535fe0ab800725ee63840ab8aa0837f46844b089691ae6235c0df4157800e055c652800702ae0d3468580072a8e207450981571f4e07340ea834d057e0e641778d7f2929183e3078bd09aff0e6415f874d2e1a019c3ec83e107be054418c8cada88e2a1218cc4df298e188a0abc0072a8e207450981570fc6226418c893587c636cc97689352da621c43f9866f0ef62a14baf8515a44a18d49054319800e055caa3881d14260c64a4a43d5976a20c45dd4319a332551c37c835f1e061e0c92187150a2a449c52089c708d64ddc9598d7f07aa0c6485c8cad14450f56baf8cad13850c6637c87830e2a06cc1ea8635105e2c5457b831915ad35fe54289cd195b0f84b92451591320ac4c18905d1025055e00385151106347c656881d1426001c28a815711065ea41f1886f10e21a8c4f58e050cde551c6e38bb3161656f46bf8b269b8f001c28a88831a3e41fc003954702ae1454441881d14260f8c438866f1b8e18d44188dca9c0b0d1c73f4dcb961a32e4567920b1651371e68f860fb2be2f7a28ac0072a8e52540abc0072a8e207450981570a2a220c1f189cf0fe6314443890ef1dea42e454280132476003cbaf866f2d7a488228ac81d1426001c28a8b83134e183a28ac007103a284caa381570a2a2ecc5858bd3164e56f4a368d7fa4162b323a6cd7f0e9933a609090cc8e9b1be43c684d90e9a531cb1545158a2a001caa3882f1cce2c5467491e29aff1e34b9c4ce9903a284c0038157105e2cc48d886350df2371c40c82cb059a26cc2708ce9219a0484312866f1afd371e37c8007103a284c6e3823d038e5b1c7d090cd26ee47ca6e3c81d1426001c0ab882f166246c4aa3931b0e9a4ddcb8683e107be4fb426f8dc70cde187431281210cd9371e31a8d7fa4162b5a28ac0072a8e2eec40e8a1302ae2cbcc4c8bdf28de2c4c37c872f15ea145440c82cb059a27342708ce9219a0484311862724162b52674c4e11d723f5c3b24515800e551ca378be7103a284c28a90cd0f1a) (ReplayFast.packedGroup 6 0x1c9c5e44c4f9d921da24c2c82f1ce10f660df800700420f645c68bbd0be6333c683888b31d10f661ec8007037e0084683888b29290f664c28007037e00842f98ccf094608042b18c4f1faa341c44583d9105e31f275acfe701ea3d3a63ec7e317162f4450c8ad516262f1c5b08b2f155e299c2ec83d32cda426c4bc89c506fa0e2c1c68c7d0cde42cc43187c3330131f62b185b718fa5a240779729059a3ad47f4828525650086010898529713f5e2b18943a9fa1892010c985037e250c0108943105e63c27eac2cb22353efe0ee938c9287222c4a143d78692349c1eb8dca92a7254c29f43d78692349c1eb4ed995821c9c5654e5d91164a3a4c2c007037e402c2b189851cba5252734ce690af5388e2b185b50b6e31f424b8e229cbb17cc78189f908d655724c2c007037e402c35a94948fff1ffc5b285d915811ffe2ea85e315850a7e2b185b50b6e43f414f46b58ac61be4781878329ee490cb2686250c4659d46e743d9905e2eea1e6c8250092158c37c8f030f0627e4a7b924305961d940ff87ff044106fe0df83cd1faa0f6472e86b5169642dc5e98b6317c22cc457b986d15ad1ad67ea83cd07b206fc057866f20fe27144e5892111723f5c7df98b30e465f121eccfd52a063f5402383cd000e06fc057869d0cde41fc4e289c9139624844c288bb11720f647eb8fbf1db217cc75183151046228cc82992d1fba60e4b46995b2072120c6b2872f156e44642ec81890d6940e626384c509fe15527dfcbb316b25814576939315990f6681c960907b20d4c7df8ea332313f5ec1d8b449db33f546e243d997060f6476c4fd5879a06fc057866f000e3f5c2f98ccf3186428c83f89c51396245c45c909f20ea3f54c5f5075837e0f340038fd70be6333c85180af0cde3a8c411831520ea228a7ead08b0e463f52824c2fd2092580a851cb4b216e2e348ec8bbca0eb41fc4e2891720ea427e59e8b7f16aa2b24583837f1bcd41d683f907522ad422e1ec8b4f15862c0488f8b36a0eb1be485e8a1b036644041be9074a0ff56cc83f5075938a272c48b88b9213e0b5457d9075157141fe41d959310c53f5e7eb81bf079a012471c904531293f5e0df83cd1fae5314c4795b49faf01246538fd7208b0d3c8644fd7a31e530c5a590b723b22e327eacfbf16b129665a7899516010f3600383cd1146341c7eb43cd837e001c52c8fd51fae17cc68794e12c1240e41e6957b2dd23efa695cd2b19353f5e6e28fd5800e3f542f98d9e9fab0d2400381bf015e1a8434e8d9f0b5e01247ea4d2b80ee34aa7eacfcf03ee29d41884fcf80ea4f6a52cc007037e02bc34e85631f9e17cc6cf8fd530ce538400385631f9e17cc6cf81bf015e1a747ea98672c1206fc0038fcf0be6367c2b180af0d3a3f54c339039079a62fc7eb8a58a07304545994a599602296459b4fd7800e3f3c2f981bf015e367c2b1869d1faa619c1e698bf0e463efa7eac5630df21e2c7a091232c560b1c2708fe69f9f06fc0038563194e3f3cc338dab9b5662fa7e7c007037e02bc7e2c6a10d3a0d246cf85af2e9a0c3c1888817058e0b242018285051a654403e4fbfac0a2b34585913f16810aee00385632fa662820dfc1bf0576525277ec24106ed388e04b83658c4a3bf430f42bb837e001c2b183652eb6388c15d4fb99d2a3ece41b8bc09c47001c2f98e3887af1a7435085af00ea393a15dc1bf06ca001c15d8fa10cde2564a8a82011c0a27144e489cb1d5a23bc48b88bb1172333cadd83d71c46128c7d9872316ba2edc5538a11161e39645684fb394122a7c5d98b59159a2c2c72cc5d91cb10f5e5028a5316ae2ec45e18b09159617641eb4fa18ac616dc63e809701ea189430f80831df90aee1b281bf0cce001c2b182c51b92367c15d8dcb07de18242d98007008e158c6e48f691b5d18263048f8b83560c4a7b4c4c50896120215dc5631b920b14a4184511fce06ac0d78f69092e558cb66837304be0aea7b4c5630b6e0b1424588231052213418383729b971a74350801129a9349e16283ef1a4d352e5ae95a516ad265618b82fc86cb06fc1b28d4b2a750d964ca86fd0df6205c1b281bf000e17cc6e58f690ca2194c62a8dcf26e6348495982570e353da60948563184a4ac434e85af09ca02cc03180d69e3f194c62a8dcf1a423ba60e8871a9b9726c441b89b29a97265437e86fb102e0d940df80070ac63f9c0948d4b0d3a1a840078dcb1d723c4a760c0c125453ae6094856301e20fbc05983751d57053c06b4dcb800e06fc4ca86fb0ac61bf47f381291a961a74350800f0cde205c1b2882910460c541a48eab2562436c6e54eab98aa213411692b29b9704a495888571bca0df41d4871b01ae06cc05980d91b962c545b18bbd16622b5c6fe8d839b0632f26e5ce051b962712733caf916322c8c65e8aba9b97372c48b89212676427a702c517106e590a6e5c8371651352e2b185b50b6e3c3c2928624932b06fca9d80070ac6206c16682cb1b920d940df89951cce17cc06a8eab0d4206544fa96751a9634843298e049a9719bc6a5862718aa1834b3e83c51b96145c4e4991911762ecc5e68e9b16dd27d616682cb13e93aae2f985633142194483094db08f6189422294fc9ccf265400385631b920d947894dcbb2322f4a4cac0070ac6206c1668dc906ca372c2f980d5132a286cc5086a1032a)) (q (ReplayFast.packedGroup 6 0x25f26f5d6371bb700ecae94371a592309437c95eb0c3e4eec6ab89f906e21e3c96149e78e2e099438940d7800e0aeca4a89e7010602043ef8007057626445028ddb3092191432495431faa08d45f492b3202249ec06b4ddb9322049c61294930c3e544cc23881926da0de26e1d59d164d279e00382bb292a001c15d874d132211ec4f389849b570b344fc4985930a58fa502c991024e5c8cb1b807a93cf264437c8c933002071caa18c2500f52646040808332d5231e09396310c3e5baca7b881525b9213e0938081058a0fc461e837b23865c8c1ba95432d7e58a403d9847034e5bac96a839d80c60f0a15dc88d0c8e3914b678e1d07524dcc28184eb0de658c40c84007800e158c1ce869f015e0aec2f995590b6e125c24a8a7110ee21fc6f585ad1cf60fd4b9183d71aae370c07a85f31b3e011c84e42bb800e0e7434f80af24620aec43f89e710451f161f188708b5b020c62383f732c2509215dce39000e0e7434f80af0ac658046ab87c531423b1442788c7057623fccb796b48577001c1ce869f015e5804c508ec5118e0f6412085ad141e0aec7ce92b291ff158c4fc8c5106da34a2463d6010d3e0fd44e7972307b2283c2d6484f800e0e7434f80af0f8a158c6ab9601053e012442788c7010a07fc9ed88212f5614a42968fd6918f1a7c2b196b507ea3d0c43889eb05024ada427cd57010665bcc9147c58ac6355cb00869f07e63724b9188cd0df600fa1cec021000e1f149d9839d109d1f1601087c519460e746528dda8f8b0e743e294c328c1213e751834d06a2480a3e2c02125ee0e74a4c478785520f9447f43cdaaea5c5c3a097d4873b0f341ce94948d6b0b34094800f01663aac30445b3941a296c55188c68b5f28145298a9b118d16b62b18d5710360afc0eb871487b314243d443d7807e00ec2de439d800e00841e6839d07b21e1c35085f307ae158c7ea8eb487b317cc2b185b50b6e125c24a8fd50ac65a24ae1972907be40421cec3cd073a0f5c01080070ac616b42d783d90b661e1c7ea86b48f0f1a8434e972907be003a35ac96b135e1d044b843d9800e158c35a8fd507b11ad62b18daa87b3001c1ec84d90f0e3f5cb98803e8b5f0f347a785ad879a0f5c01080070ac627e46ab86b50e9a0b341ec85ad07be3ae22d6c00707ae0f342b18d570d6a1d344fc82cd07b20e7434e856313f20afc16686f91aae418475c94f7047658ac2098a0721990f660038563109e62821e6c39d07ae0084003856325ee551c1ec975b07c20f7c1e685f31d6a54fc7d043cd80420e746dd8dc4873b00840038351073a3d1c7518ca31c710e7600380210f8a0d441eb85631d46264434e86a119460f3471c88291aae16bc2d68049271a07447df897d059a04a4007860901660e7406b4fbfacea0f7c7e2497d9f7e25f27e2c5632cea3d54152846f04424ddc033828302420dda7dfc01b0e5a26ba7d7cb13165e2b547acc31b1d390f36003802119460d4475187c5079a3d3eb37882f29890f3600385631faa00841a88ea307ae27e41e682cd0e9a01249bb938d03a2019c0908eb907be08ec1bb4eb98d421a74b3a8dcbaaea36d690880929323001c01083511d461f141eb98a1132236d471c889931a936d600383511d4662843e285631a3e355c0248db507be10940ff82209b6b001c2b18d571d8a5c8c6da80f51f5e16f4312803f02423d3c222866d0a121c4a6dac0830102049c03d969d048213ecb404991800e00843e283d706a23a8cc508ec50ac63f544c880491f7d36aeb94812907c20f7c69496b49323001c2b18fd500421f141a883d71a3e27e47518899059a62843a6884f8cda04843128faf09c200ea3e2c351111e36d41cf8e1d18aa5aec15587c487af00841ee83d7058a0d1c00380470c761f6c69a85631b925a7c0d589dd03f6114413e828306f63cf421d88991c7217cc7b443d9911e213c70e43d7800e00841a38d3501e60f743ed863b0ac60f5c6938df100ea57dc26d84990c4a187409098430cda140428285090a6229343338899132106fe2019610804300840df83d9315e526227bcb4929d62d8225ecbd10e4e2f1a1ecc007004202bc34e81bf07b2625444584bd1a0e3d642b1885510a237046c781450c46139400b801908aa0b3c7a044bd87b2008425e81be87b3008427b94bf07b200840df8007111639746838daa89ef001c01080af0d421a740df84f71f8a4cd4a4644f791161e146bc885318aa182c12c90130ed6100c03a8e7b102e0c4a1ecc007004202bc35081bf201652fc2b186f92f9a3c0c3c191230be611acba84021837e008400385f30ac6571441484f707b20afc935881b1b963da424b84951d7252527f4c2bf258a04843044eb98ac60afc40d8fd5007e04a410986a1267a003c05982e70c11372e15f85f30ac61be435786fb1c46594434e86a10252003c304927b05ca1ee21ecc4f70042001c2f9882907b20d4a6abc6fd25dd1826bb383788b671bfc27096750f9e355a27bc007004217cc0df88292b8a158c16291e906864ec475c8dcb1ed25d6c24b8495007e558c0d783730c123e742d9861d1b86139427b909c9b970b142f985630df61bf47f38dcb2df93ae616280070be6158c7ea92cf2dfa59446e5ceb91b953f76409880905020aca7a7c45508a23f5a15dc6fd0df6001c15d803f2d4d3b2641794b898fb) (q (ReplayFast.packedGroup 6 0x3094b1896eb0c3e611c40a876699171274ab549dbae763e0a36fd8f117a1083e06b800724a6225c024820f0d1a1a4465682a70dbe0d3c41682210da20a2c40846df81ae001c9298897251e083c3468691195a0a9c024863b0dbe318c40886d110451b7e15386910d1a494c44b88230da2204440989eb0d960874165847f84ca0772107c00701ae225c024928f24a6083c04082a708fe0d3c1108223287207cc0e7972300fa550cb5f447f81ae083c1538081000e225c024928f0c76494c36f83c518c650e4a658f71043a0994aa180670f56048423f46df81ae083c00388970092494c41186df0242276c7c1949493b7001c44b94cb0f9e525236fc6df13b6550c02a8c8a93b7433cb5b861e8dbf0a9c44b94cb10260a1c36586db191a0dda365c081010a0a1c4f5837b06e6087409096a0841f001c06b88971c92001c06b889700924a3c929820f080a231c2a389db0c92550c1568f8704b60994214821d254e0dca107c0d7000e225c04181270d9605ac10787e119321b7c379880910220984aa146df8a9a1b6cb75420f800e035c36583c5024e225c947863b24a6083c3c4954308ff1b7cb6f420f800e035c3658991000e035c44b928f0c76494c411882508fe0ab4108820f2a864aec61296312a26205440c9847036111fe003899108fe5c241e28127112e202c40986db0c3e544caf0881906f21b7e1be91e30dbe20bc374cb9d17162c4c5488ad48dbf3af459346cb824e020c44b928f24a65c8c50280f90fc205ec41186df0dd259dcb7584fd101118ee00380d7112e18ec365868d0d223ddc1508f4f1a8a318c13f82851b22202c3cc943c9a8b3e9c09098ef0f4a597c033854d1a8a36427d3c2bf1a8e0dec93d827b1b213dde06b800724a618ec36586910d1a012482288c7105652526e3cb8d173e2cc458a88b515ad20ae3c186f924851b2e31d80d7000e494c44b86cb105602142a384052e46371c4ed86450c92550c88d815c9b8f151c44b89db0c92550c3d282ad1f0d276e37997010322187c0a58f769057001c06b86cb105618ec9298dc71e9e0a844ed86450c92550c4da911a93b7225c61289db1fd207340ea8fa6a19f309411b822d1f4f5afc03e49dba4f60e8c2a689da9e9f225c0ae4dc7800e20ac44b8049208a231c1538d911b8e19240908e629b8f0a9c3d28067299607444f5821c918f022454293e121724fb491d9225255243ba415c8971e061e0ca7b97311b9e11ec2a696fe8d97001c92988970106020441186cb118e1f8432486db0f4a2022365cf0313222814a7b8dcf292518ee06b800724a6225c9478d2f1046449c31d868d0d221b2c15083ef0daa0dc41ce8ef70d691b562d8960c873b0b146e483710df604a41ce92b08c77001c06b8897251e494c427863b010a151c9f385292dfe191432495430f4a204c12e871b192a1b3e225847a8c77001c06b9253109e225c947863b07de0a8231dd72306e203dcb0642a1aaea077e04987352e2d035e003881d01ae05260ef90ce81af001c06b868d0d22371c44d81490d9e1914aa182a1238a5042150c2a12eb905260038dc7113638747a780071b8e226c70e9495000e371c44d874d26ee18ec15f8fa7069a3d1cb3581d527aa0bbc0338149087918ee0038dc711361be406b868d0d2218ec3378d1f295e1b5430a84e11036355c16690fa8dab1d349bb86f90d1a4ac4209962b01aa185c866818f02a918ee44d882b07ba0d1c36a843b0c7609f4b084dc7800e371c3238f4f000e371c323954301ae192430594951bd71be411a90cd0ed5371e06b866f239e371c8b594612b76370cc868deb1c0945ae6e391cf000e035c33791e92b76370ca3096dd321a37ae4e28915234245126e3cdc7292a035c003888d10aa21449b984fd1bd53aae16283491c9e01dc1864deb858a001c348868d1d56188c1b1916b1b89371e16291cf000e035c34692cf1b8e37ac78287012c9d47a64468556a3c72e345cf8b31162a2a4456b51cf800e476406b869123c6473ca4a4eab8ad215ac2d88eab2c19478e00380d723c637121cec4e523860e728f1c349251e1b4c41451d9911a4d9c42a51cfa39e27e47ea8413059a13844be51cf8ad215ac30b861512fa31ec63196369bd7001c06b86910d1a0b146e49123259e185c6f540d7800e0aec06b9494a38b37141a882ab03a2463e0248222a2ab279c38984fd00cd035e00382bb01ae3d3a8a2cacd1f7f608456840d7800e035c44d86f90e9a4514964847b19d2137c2a986f3031e3efa674d2c9184a1be4b168ce90c4145163a686f90c92550c86682352aae55943099680a2370754b485119aa864eea88bd63b267e0f4cc6050db858a0dec11b80f7187943460fa8dc4a14706bc0d5837b211701e418940d7800e0aec06b8f4ea0eb481c5ac500b858a4b3c7ea8be902525c8c31284df1b8d3f5e02a87149f8b1cb45f040d7800e035c15d94949f7f279c0334fa188521c5275cc0792ba5376e2b494c71bb5261637d897c86e3355c1628dc90df65a7ca0740d7800e0aec37c80d70c92550c866972f2aca08d4aab8d5709be184c27097b32e4601f43ef40d78df2001c61292c906e2035c090861b219a58b206bc00706e220643a692c908f6309437c80d70576188426f8deb1d7250e4202823b297606c40e389849d731be41bd875b0e2537ae6f58eabaac6) (ReplayFast.packedGroup 6 0x35434580af0576158c2f885b71ec20524add8f0d0c7e125c24a86b50cce5d6c01f82cb103606bc0d5943b1cf61b541f780f48dab0b2cb66837306f6097cb6a46b581b2158c7ea900b17d2570c6e19729059a04a48089907078a182417e837d123e35cc78591448c7f001c06a868b015e0aec0a48ec90dbd05262b1868b1ec217c46ab8149092a5bf47118dab007d05262b18d570d163d842f885b7091643f4aa1862502525a24b4f844513cd0356003881d01aa052231dc89b069a32ca209c0130022003cb8b820f8dca024a06ac007041e226c8bb80d4841f001c06a85fb1932104c1078958879b0e9442a420f800e083c31f83cd0c761ad4a4a463b800e47a436a863b0e9a49ec3d680612f2a35123a6c64509b258c49588c63080a31ec1428be90dfe1db231dc6d5057e18ec38086ff17d204a4109868d0d2250446318285189e182236ac6f90e9a18ec3c79543287a08ec3ad9631080918eea4b95570c765ccc20295430ad6611cb1843cd8826083c36a8ebd074a0f3236ac63f0826083c06a86d5100d231e02384c8909f1cbc5774807857e001ca7c8807002a15ac09491c31281201e00386b5057e283c4c5881a8dab1d34b8e463f841e001cc3880d48c77525caab84052a861a449dd4413841e104c06a463989aa142a209c0070bf6333a107c63f0c72083c1e280d5000e1adc30284130c76201c36a94b32b360e3c745463f8c72083c1e280070d6a18fc307882f17a62f845b18b31162a2bdc1c7829b03ce28e231fc0070d6a18fca4a4807971a2e7c5b18b31162a2b5c375c38f152118fe30280070d6e083c1e286390d6a18ec37c863f051a0a14a4b876d0f1e4334270954302421bac30f866f0fee0df44178dc68fef182495982cb00f91bae04080852976071cb1a463f8e9a1be430280070d6e083c1e286390d6a18ec20280830d22049c3ef863f0f1e550cb6f837d105e478a31fc6912aae550c656463b973a2e2c50c8be7155e2d845978b1315aa18ec79085c7071a0e2c48f8cd10c7e5fc231cc00701aa17ec6cf84130c720f361e695148c73001c06a84130bf6367c10783ef07e218e4a4a46e98026004400790028c730b1437c92cf224618e43c795430dd21a3426f8ce88dd3024c00897170dcb1cbc00d46398df21c54b168a412aa50f364179470841f083c00380d508265454a3c820f079a001c06a84132b76370ca8a990d0dca19bcb6e89c5122a468431c46e5800e03542099723079a083c6e1990d0daa0df47a88be92592189c4178b6115aa5fc4770894c8dab64346e195bb228a445c5488f0c8c772d841e986e8879b083c00380d50bf6367c1e68081008e18ec36a8e5701ed1b560408085000e17ecb068dc9257a3da231dc081010a0b1411d92cf06f604a475c8fd500f9104e2fd888d0c8e21541d493730a9246e21e6c5fb1b3e0b141e6863b28221a342a1972301ee30f418981212e0207ec7af819f034e0f0c37781ab2d2e517a1e6c88d0576155c34686912ce61b5400887031b91083e00380d50bf61ad420980471046083c042929b0dc21b5c61287f6841f104c00386b501aa083c37581fd0dca231c346972307991bae35a863b0dd65c8c346800e8dd71ad431d85fb06e203dc61e960d2e02184430b85430ddd18ee348884e841f104c00386b50df21d34403863b1b920b142b58ddb2e1a436c1078121219a5b1a209c0070d6a035437584132929267e37d86fd00f9104e11d899f2976104c3d4807c88271be4270846b2d926524209499f85964ab480446eb81aa001c2fd8d9f0d6a18ec37288c70d1a5c8c64586eb13ea071c4cf89db0e2e3d7c23a964100cd322e37d86fd00fd27d66a486ea93b7267c21446eb984611ac03f46e58d6a17ec34881272e4603e40bd88230dca1bacb75963108ea5dfc25f463b900e231c346863a900f1a4450247f7941e1b3c165823706e60dec10781211f411ea61668d508d9f4184235807c8d6b191c8ec463b89be33a43248deb2a850f36507863b0d6a1b3c23584750e220f3403f46cf8e2e418452088068d6b1c4c38a846b148227d41b9463b8c761c5c389899f2d4118ee235847513ea01fc1078715079b59043d4420f94823c74b5040d79a26088a06ac007103a052406b820f194a083c06b800701aa0f841ee83df0d6a001c44b80490c761b3c2a3868d08460f347c387990f4a550c0c787f68d9f10bc85c44238a8e1a3440882af0846550c379442fa44a4f84aba809321de48ecb8b80e30b8e030418d804303ce4a8a06ac0d7000e083c06a86b50552001c44b8d912eba063c3d28f731045035606b800701aa083c21786b58d6a256a217c007112e4664024863b224e1f842a3868d079a36447c393771ed61e921e6c897055e550c379842f1049035606b820f000e035435a9253112e32e4367972313b603e479d83cd0a8e204440482af2a861eacb5f84d11915276e3678a05079a151c4ed88088d9f1a3434883cc8d6b0124bf940d5800e225c8cc80490c76449c06a854d26ee1b3c40586b5055e29040eb880785960dca367c54d26ee1e643d288072a86063c0908a6902a91ad638d86cf0e2903564088809055e1e5c3d2954326ee063c09081550de65bac06a9325242a1a3435a463b912e0d44c84929c841f18ec107895a9d7b0afc6a38373024204a477992c49a8b0994b484cad824e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ddc5dd8b2f15aa2e742e491a88d971b2c528c83516651b2e36589bb137e245c45c8e210f7d104e2ae87012792206a181ce490577090c15d82f715620c0c3f983f318a21dea181c55d04860aec55887771bf60c0c4388c510d4a104a181cab107f6294443687d5104a003c18196231d8d29461fd86a30efb4bfc41a8a8485773b640ae82430aba29447ea89cf0aae1fcc3bb8ed9057e3f2c4fc82bb18a2016400791ff2f790aee4e787f3057621b4347877c85771f5415d477d878a1a7c351996d0ef648949f08093001e5d7cb8b8fbb0312038c00d829b03ce1df420a4a519db205746fd8ed90eee3aa4121855d1fa22944438886f18a21a943eb8a850112024c007971700264bfc91d91bf003529466548ed929ba15741218fd1093e3dac37c8a5118865524aa04f6b84863b642ae88231ed621b4a8e87d72af20ff476a96492a9205c42c395249ed715747e88ed90d4a21ac1fe82851ed63ddc8ad836d0ed13dde52696f500f93dae9ab860b14ca161c3b4881704ca60323bbc2431db2362cb69939f1d521f2c4f6886f0d4a1a3c1e2877712be4a3c41289b7062a0a9c9128a8527c20224baf90ef24761e8e0c480e30e111dde12189ed0d4a4e7cb6987772caa0a823bbc24313da1a3c9cf930512b51b2e41a89f315f50db68ad81c10ed9090e76c855d0486020c04286a32da621c44369857078a31c429185290c3a189431393570d960fcc372836d06c60dbc3bb87a310363dac7b988230bf2539ca328e8f071e1d344f989bb137e245c45c9453081e37f414892a49ee70d3cba54f6bb0ae1e8c15c8269034a1c0c0238dc50bf23f02365c2430d463b64b699887104620942fc994e84871b2c12187dd10da1a940498013001e004400d872d1f79090e7548d8b0d96090c17b94bf0fe61dea121cd8b0d96090c3f98f698026003c7a7c0111e77400c542470985fa35849fb42439b161b2c3848ed90aba3cec121895f104a0c5477788710d4a0224912975f150a4f8491d92ff078e43ca777c3fd10d605c43128365002e006422a8eee84873b643658f3b273e3d3c4128353048621c435282a084870ff443582429e9f4e7c4ad4f3b986221bc35283fc8d971c24365939f0fa635d413f89b69dfb2ec45658b25167e46a45c94983959a2ecc5ca8b4123522c9a384c55d0c8662043478de50c391b2e365886f07ea3bf2365cca90d96020414689eb05020a1c79d88710d3e127c2ae881b1e9e21c476c94651b8a3da415f82cb1d1e01f47b58e311e9e1ddc024855d104a087418a81b303ba4d54030837701a218342ca84590e12260c67894e7071e0b527b5c47113ce3d527b4cf4f297d3d8682293c9059d3c3e90783768d9732a414682871e763d3c76c88710d3e205c7878049297e3924140828d0d953c3e95e80471e1d3d3e2ae864d2f3e21548cf920f0b293cee3d48efd9bf652fa76cced91106342c41183511df93c766548dc49e1f37142fc90389e1b29a40684efd8bf23712770c3511a153b6676c88832da64e7c9768ca32e2e3b84aba468987d20d1c3444ee1a5da1cd40494ed991061a9491f4ec9992641840eb806508f53af659c9859166d3ae6312861d028e609a69bc12707ee1a9404080831a6e014c2b482bf0c3e30f47628efc9d572dfca978b869d1701544064e6397d23e74b6b4ddb98aa3e726e3c40500a536ae14187a89aa3020403d82cd00a535165b083d3165d345e58992e716c11b5e30c845680a7014c1bd46d18da21b5c4114ce9961232ce5c98b251e422b2a656cb9f162a2cc47908ad6991b2e34ca68b9e989f08d43c48766936b04a44da8c24987b3e747318be980c63e5a51cc23106f126d6bf389b4941f182480840f981f2276e0cb817a93af20dc5b8498b911e38724a0c01300220f5a403cc250c3a543c01f80391bae130a0abc65126e631543298c2b046a055a375c6eb1032513c3c884d910ae592c31046eb90365c1c646879310ad1b7e06a81211a421c4c42b847526e503563108e6309f24b72057c0d5000e22048bb80ae85770fdc1fa94a300265f5400791ff012502be00380d50d1e02bc440924f07ee0fd437582bb2da6275a15dc00701aa1a3c05782bb0dd62204436924f07ee48c4c2286df100e1f5429485232dfe19143249543290e5a440e7895a900f0fdc1fa89d68f5b1c9c04946df8d1e21b41fb86b50faa14a429187772dfe5b9c36f86270c923dd40c886f513e616fc4dd8ead1e4a15d40608ed915991d36c4996628dd7001c06a868f015e0aec918924f110261143a686eb2da61ad23a6c0d5000e1a3c057924f07ee0fcc1fa9231110221b40249045054214a429196ff0dca191432495430ad6446a375c00701aa1a3c05782bb249e0fdc918888110da611435a87d50a52148cb7f95430dca20642b494c70c22373c0e5823124c2276c1bc46e58c4a04a41b68c8b10351ad61fb83f5078a43bcbd2996d0ef62a149f086eb2449122e2948d570c4a04a464598108427084c245466796ee1c9c5e8448b9cf63aaa109c3491a4d052629284be81ab001c06a8d17000e035434580af0ac617c42db8f61057618fc0a482bf103611442458497199e199ca4a82bf10363f441098be88ccf206c4fc8f0f141d122e003868b015e0afc2b18f610be2122c87e86450c92550c312927b02524b140e4803e8c7f17c464c4149800e) (ReplayFast.packedGroup 6 0xe3c76189bf117220d42088b3d03122af2236d1d520710ae613b83712762090c440887f00f202549d5855d06da619c88e81db0bf2501415c84c5002e3f8204ac5f9105211dc9d8809514b90db613b80792756090c43b855d06da11a42368feb28e111b61f98dc9058a428c38143719a8601e21b6c2771cae01e42fc855d06da501203cc24310fe21dca328277048621fcca78079009209dc1b886f922461574c95911d1f3a09dc121887f1db2112c7f484711b6501e613b824310fe653c03c42b99f4e3b642ae824310ee09dc71283bb10fe164ca02910b224618943ae87570ec621d413483f9057101e61b8855d04ee447412188771c4a21fc4408ed9105216fc24e866f0d4621a4432844b093e619c510915b0b0a11b4311944500f20b240054a218776076c52694450592002c18580d901424a2431393572d0659843b78eb7137626f445d8a21167a2cd483e8abc9443245448b96211442168c2448da916d91276121887f04ee157443b83711c4a20a488e888120023d84c338e2d00ca01842ac9889093a3e4ca2282c92246002c99480ed0eba39ec805c3f910e93d8613b855d1052400488e8f61057a5a2c7e589dca0031574abc858525913d8676c8277048621fc2ae88771c4a012499888811c5a01940308559311212747c990011ec2503489d807aa0030fec1fc8fce9c4b0bdc1f989cf1faa3144712477786562ada1b8c2430eee21dc1b894be9fd338b40e8822304c21c6a716c55d2dc525bec9a8bca873b0b1c642437184ee090c43b8ed90aba0fcc162837102525c8c6c386a303c60e74a1796f486e30fcc1b84777848621fc13b855d1b8a0d242258777279e0fcc162975b284a03dc186444b8d461a94c71436d84ee157415e834310363a241b681ab007a115471681f708965b0c7e0988312de18727e0c6a30d4a004a716c1fb0516017c0058fc910e90db61a182bd193646ac1854277848621fc43b836d04ee38b47e0869f0bda388ca324fc1848621dc1b6827710fe22042ae8fe90bf23f045504e2d8aba273c7ea8e2d1f2e2a127f4c24310ee09dc53ac87f28c909de1b6824310fe21dc53a869f0bda13342d68fe91c4609da7f4c55d139e3f547cb8e7a94eb0db4121887f1102157453a82770bf23f0623b92f314ba1a8c645886b825218946eb814884ef15741b68a751aae090c43f88771f82273c4fc82771c5a3e5c166886a9f8358bc121887f140620c4c9a4a7594ea17e41b6824310fe21dc440855d1f82273c7ea8e2d1f2e003c0098f6b007e40e27cbc55d1f2d3f06b178a030e4665c27cbc6a30faa137cbbd86250dfe5e3a7b5c00f002600e2716c08332dd305e60b89f29c4b65bc3bd4a79801e004c00d4a75848621fc53c824310fe38b21b6c36d048621fc43b855d14ea17b4c358e231c2264045504e118df24bca53ac36d048621fc43b88811db215747128b4917be2d845dd8b2f15aa2e741e381890642173471780e3082624947088d69178e043c39d804115ea29d47b54e25848621fc76c8f971f8241d47cb8e251f8317e41b6824310fe220476c855d226211dc52e92f30c96164c04194dd0df2322ca4798c910e93896121888110fe38927ded81b25fd3e9e2ae96d926ae44ca7cbc24310fe3b647cb94e69f431bec4f34f9d848621fc6e242cf8df2046c09290cd32360b3a7cbc243110221fc15d88351db93dae43a834f1ec20204a1293db1fa207fa7b0c87518b6314429486251d1a3b1a62dcfcf13d6316a53ac55d069e29d4040817127b65b64bc581fe94eb53741fe807714e93a862ae8ea09dbb65945a04ea1ab1616421b6c24310ca1a7c337887f10ee220476c855d0eee3a8437c8a652262539c2ae8ed90486220443b887f0cde1a7c43287771d421be4532913106da2d245ef8bbb165e2b545ce8b7703121734717853d253e1b1a1b6c243110259fc121888110fe1a7c15d855d1db221dc33788650eee3a8437c8a65226220d41b64ea1a0ea38945a48bbb165e2b545ce85cd1cd5389615d88351db9374ec7c8b2686db2ce45a08b17166a0db455e4a5d8aba17e4898847725e6192c95e8555097d1dde1218877297d1b2e2fc8cce85772b445958bb717322d14142d9151d41090e15d8243251e0a12121cca90eee090c2ae87f30aae273c7ea86cb18a2297402c46cb848615747ea89cf0fe632a43bb8ed90d9621b43ea809314bb003c435d57500264842365c66f0d3e1a8c347956732da1dec049800f244a4f84aba975f00360db62e68189091214f480083039da21b1a142cca90eee090c76c855d1bf63aa4181828510e221b41e287d710460ff42fb81710c4a187c209875d0c9e16148aa8e252e7d0a16654877704861a8c352828510de1f5c049800f002655d40089210850b1a3c76c82bb0d4a06546fd8303077632a402482430aba21ac1fe836d050a09fc37c881b14ca1d9c3b68f61219a1864052815486db0f146fd8ed90d1e0c0c7548ca906da104e5a48b6117762cbc56a8b131ba62e721b6c7771db241d4121886b1db21a941fe8ea91fc60aeca6e8077050a09fc024841306061a3c1b686cb0b7e012418187771d520aec121855d043a07741328065188211f42ca80b529a6260c3918efc8d9715743068a650b0e205c37f80b300f90db66fd855d104e297418a87690ede0db42c685930c4e02d43658b4916c2)) (q (ReplayFast.packedGroup 6 0xeac528442391121574321861d301221cc2118de4a24f22243e24e8b818e09241b38e8b24a2449a879c72b21e50d9e12480c71d1601e4a5e8249018e3a2c1b38c71a94220d4c0549af979616b63958bd486cf092406385ad135e0d9c5b749af8492031c2d6873112871d0c5e645ad99e6049c2ae86430c3a22142d6854d0a8e1394b5583f52d3516b64428cf30c865c0437943678e562dca0b7c1d50f321c6a063c0c700f252f4063824900f2615c43c94ac826f545c1b382ee818f05bc32680c71fd65282063c13700f205bc32680c726ae09242ae83e3130a5c8c5f88d57128504de0b7864d297e05bc32680c70c964d5c12485ad026e26bc2ae97b71aae1ba44a1c3d70df611c44f343d587e60f522d6c0790aba229c4b185ad10e20fcc54e8c710a52250a826c2ad039e088a66ac64d297d2fe675d988a826f05bc32694a0818f05bc32694bf00f209240b79357018e261432683e32e4604da4c2c3e312fb221c438413797e204dc4f3847112fa072cad641378dfa2612063c16f0c964d5c03c81370b16031c15f927b2cbe545c17783f306cf073c1ab40c782de04dc03c8bf90c9a192c9ab82490aba031c1b383c507e62fd48e2881f2f6e11c44d0906d1872556c80186e9825226d4c6486250a3a203412a825f25650d9e1249723238a5edc238906d19a9031e0b7864d00f215bc1b383c507ea0fdc1f980c686cf05bc3268079114e0d9a09bc07902de19349ab864f049204dc37491c52f6e5fa438d49afa03a58ba374c07904924714bdb89e70e361becb5081d104ae4acc37e805c87ab0bdc16293cf23861f4c3e881270ef504de03c816f0c9a09242ae856f114e0d9c1e283f507ee0fcc06382bf17e25abc4b1881b153a322c5f840c7a9ce2fe45fa89af2bb2207c01a89a3134226b46b98c3911720f54a328e8f2e3258bc1c793f7132a1ba40f682d71f3e04dc0c0809d0a1a031a1b3c24910e105be124855d0c3a187c87e83670a7241342de80a902de39ec04b93dd2d5a4f3cbdd839d22b529462ae8a50a09b413403c855d226645aa826c5390aba092430f861d024245ac2ae915b2a1e59143d2906ca03b1c948f14a518c3e442c94449afabb2207c4d08c3924463a3a29cd0db21f50d9e124855d0c3a02146f280812f761574124861d010a379430f89b502420d9c4cf915486cf01e412483672fde2fc21b3c55d0492187487e861f06ce1f4c29c85bd1e860fe404b4367810a092403c8367114e60b4436453980f21574124861d010a3794b584367810a1574124861d1bca187c03c928b0286028c5f88d21133e1c4a124c68f0d4626bc325855126ae193c1b380790d4a0924b5c8b75179e1f4c151880d0f4a428a124c3670d1e1a8c352920306ce01e434786a3135e192c2a893570492193c3138e250d3e2fe4337904d04d61f4c1518a51136e203443487a504b60a3c29c903303ee3d82528c68f0d461f4c1fa8a50935f26bc1b38e2500f254241b3868f0d4a1a8c80e9203a3b23e7280ec36700f226bc712869f0d1e2fe42ae91cf203a589ca17847108f21a943518f9d0d1e1a8c2a8869f0cde480c3d28711023e01f4908814505820bca908d4a121d6207c18a901b03e60a9c10d52038fa620341518067023e267cc8e807ca3ff1c94bea51f38e4a2f028e7d1cf23e547f63928bcaa3e72efc8f1c73116d9473e392873d16dd26be03c89af239e1a9403c86a3135e5ae4347869f0aba355c80e908908e24ac403e51cfa39e2dd28ecc7d3110e0aa44db51d596ea1c9c5e751cf979e428e3938bc4935f157485190892562473c2388d57135d473e1b38e25238b52848d5d62f0e4a65c24d7d269135d467e3928092a2ff1cc45bb516b80f2407289dc2ad044609944064e098596004411b94a306e5127e3928bc686cf382432694bf1c1218349ab86a306ce528cb3c43678d3e1a8c24f90111c12182c1b386a512fa36a40074e0980f21a7c347855d1c12428c899d6270c021642893d80b21f61cacc6b511b96160e245e851178e562f2a87dcbcd21e71cc45b950db8e561d0c5b750a38aba1a7c03c868f2d61413635286a31f3b3e740494e09a0221a3c34f80790aba355c80e908908e24ac4704801aa03b1574b58501180f22fc2800cf1b22fd3fa61bf832f28593e9e8ca88549f3b1cc4aba4f9397762d245b0911f1625049609283649ec34e9c40f4ed98e862db2761c73917893ade5ce8b611c5e2cba758c86d07d6229a745c87b30ad14e64d588bb2f463facae78a1914ce2eec5ce8b610d8a1b0497c81870a724132743c8352039389643c8d8a9b6703341b64da987ea5f8c03e4c1785960b8255ac551101929764188be294a34d5c325860d045a0a8c2a88e8b06ed0ae65dd8b2f173a2bd45a482b915a9288699484e506ca018c758449da4764f84044975f244a46a497f4095812a2c1a1b8c18708210db615f95170742095c1bc42bb83122b2a15cd915272509de5ef82bb16b9090e2ae8017059a04a4bf680fb184a161c05940f987ee049c07c4095871e305a03cc55d048621fc13b80790d3e0254b7e93ab073a256204ac0790d3e4ebc2f682770aba61ac1f98dc908a2586203cc277048621fc43b88811db2157403c85f9275602541b68e2530ce0dc418a93b1057211b46148c510c4e0f14b41849d16c22bd45e38b49156a2c4a24ece8714a2) (ReplayFast.packedGroup 6 0x11341b24807a84a05c443a47b180821ec480896af100e031c23b82bf26ae192c0ea83a1093a26345fd95171c12004c2c3977c900f010480887b1018e11dcb5782bf0aba187430f9289024e201c03283a1131a2fecbe548078fb213f44038d33839a4982403d6bf100d26361fa976290d7433c8b747b18082031c03c901108ee1ec4326898d10d652f24c6c0c708ee01e42ae93d3058a0fcc40d848b0fba5c8c4cf486b8082404406384770f624d5c2ae898d1a6621ac5fd4d338aba01044da898d2022031c23b87b10c964d5c6ab8fa12ef926360209011018e11dc3d8864d26ae090c5fd898c8487031c2f5801504852fee06384771916279a4c6c0c70082404423b87b100f219349ab855d136a258ca12922913cd1ec62ae861f184a04843c4449d87ee049c8e1404180f201045eb995500f21a7c0208bd7018e404423b87b11cee34cc24e8a5c8fe30624190800c8f6301e40208e8507ea40443d881e3059a2fea3d8c07900822c4474283f517722f745eb80c7202211dc2ae90d925123c3c2df80b5221608941418ad30c46132c4c682cd014218245e7837d0f62297403c869f173619bca968b5f065a06241898b2d001a23b4477898f126625e43f88750931b157406390d908ee4a248858623099601e45698e8507ea3c3c11b8225016a16fc588869f17362ee45ee8bd71372483c2268d87165a2f3c18d87b11eaa54b442b8b5f0ede06243a8898d001948a637d86fd133e3da66bb80929a6718343259357018e0afc1b68db3074218242c38f68808334cc66a8040a44335ec5b04f698d4a1a8c7e080112ef934ce020864d26ae404435286a31ed20fd411687a917f74d5c0638477133e279a020c0c7202211dc35286a30d3e157494480412d865bd45fd958b1bae45fc26191550dfa267c7b54bfba022157402086a5018e11dcb7a86a3057e2fec7a38d330126487e39997169a67267c40d4bfb8aba4044020869f17f6127406384772dea3f2494480b50d4a1a8c03c88a71a66446ebaf93e1244a02243bd8093065206246088d6b001934ce15f83f5268a4e9c367c81f0d9e26ac6b497c28d9f4e9c7b089ab1ad220c4be7449d8d3e031c23b96f51f925b0c94480b50d4a1a8ca9694291a66348443488170dfa1bec4cf893d007a0c4c24e404180821b3ca5f4eb9866a50b26a0d11b16811b3e808855d018e11dc944910b0c46487c34f804122fe02d45fd86a50d460fd43678f55059a0284304837d1d7235049a24eb99d722c3cadb942c9d733ae44d1872b103e300418e8b269d7335cc75c95b705ad3d5623b8f0f046e08b42ae8f5500f91b3e03c88a70d9d487e35286a3018e3f04007912709c91b3e063847707ea3c3c143886e8083157480880c708ee54b402084230e562c3c5ae8fe916890106808942910d2031c23b92890aba442c35286a31aae01047e0800f182e014a020c0c7202250a443484771e1e09ec141869f0aba4a24885862322fe54b46eb8bfb00f21b3c16680a106260d547b0913308ee4a2405a855d17f60102367c55d20221a7c5fd80c708ee4a2488594291aae21a4787827b050659f4a9680b500f2483cb548d8706aa1b3c1b4cf61008326ac6b489a31ae62fd410d8221036601041b482d916062ae4071810c9e1f1ea4787417f82fe450290cd1a91659484693d8e08a4070afc0f151e38c1a4d5cb3c8da89e1f4a248858f0ea3b35c4c8c99346a2ff11347f044f389e613b43604cb3964a3a946595133808e130a893c06308e61e2275ccb0d10622c4a3c4c0d125110da65918abb30ca2c62170cbb3159a2e5459397c116b1031e03c8789018e0b841b497df17c6552c3c482e1018e01e49de89cf1f2e3a2c627d9732d711e2617080c70f1214e43e5888510d9304e62793bc956b1cac5e8478985c2031c29c87cb0f1244cc75c8ab50df21e0c1af8f03120636fc38a876718265b64aee80989d731574041916b0c9e4d5c3258f83212e1544406825504be09746208ebb00f52ad689985390f12031c3e582e1224e193c9ab8f83156a425c2ae808509be3ae403f87691fda033404c9596956b14e43c48ab5321545ae964861d0c3e136408d8f832b0d44ce06385390f961e248e786f90f060d7c82e87150ece203404c82a714812ad606387cb05c22ad443a51278aba4b24abc97ba956b1574a8e827f2af25924327864b1f062ad23c4c079018e0b843e593bd1f2e01943c48551101a0ab48748874a1d70754846501d8df2279a7cbc7d509be31ec7cb4e8b8c9a1e4c1d3885685c30b8434786a300f23a2c742901d23b22f7280ec07929563a2e170868f0d4a1a8c901853899e721f481b42e180f2031c351868f06d21f2c1708e85179e2dd439a872715e62f1415386f90f06417440642e1818e0da467982e11abf407439887330df21e0c6968ae085c30da47128bd1018e0b84b9f4cf3818e1a3c1b48e250d3e19bc1708cf322fe1cc4b9e4cf396b22e545d98b0b17a243ac24849438ed20954406442396b22c2c7f48b4086d301e41b3c53929590b8635286a3139e3e72124c94316dd059e43288690c9a1a942ae89cf2a163f547e082e11036513c78287910ed2188c1b48856818f01e41b380c716ea2f3c3968d5f17b9031e06383671112157412486430c3a33cc74597ef224e108c3e895990282059cbdd854d1002046c1f680670872))) (q (q (ReplayFast.packedGroup 6 0x261401e405d80f20104063855d2f6e294438d8d9526ae192c0e881cb0df61ba402e403d896605bc0208e250326193c9ab83d51b52090c01e87d101f2385201ec079018e01040b7819326ae0f5412184b31c4a388c01e424380823894063855d04863ada01ec35526ae193c2ae8e15045650142a282ad2276203425a842904ca096c298821b0c265aacbb4803c9d6f26d409481490c49388e1fb88749c2b004c7a741498a8a0522259c0411c4a12cca5f4da9818e17ac71146d59ec2268461c97751fd63ada259c04102de1f4c1b4c3f510e9064e528816f818e010435186a502de003c3e9819321120da416180cd1b524d5c25982a32022221c40544b380f2031c020816f0d461a9400781930fa642241b48da909661b526d4c473285e4ac4750811f00ce0a8c8d490048dab189c3378e250da92fb65f687252ef112c6743925c832705bc258819305865bd4066935720221ec20c9c16f0962010435186a5001e005c00a8e25032636a4a5f4a31a036207a0c9c041018e1f4c00b80150aba064c94480cb2b161e94272871b00ca152c9e581d6896305bc34f855d06d20b0cb7a80cd0c1a02cc72b8fe286d3010435186a502de003c3e983690c9e4d5c15184b100821a8c352816f001e0da400a80171b52189c3378e2500f21b521b4c6a302de1a94007819303b90b861fc8e1483bb010471294be8327005c0208e25018e04a495882cd07ea0dd4272854b09fa55cc5f4416f8d4a1a8c063807902de11dc1b480c702de11cc23481dd0d4a1a8c33780411c4a01e403e82c12422589c0c9862726ae0724a7886d483271a8c35280c708e611a403e92112c4e0b0484484770d3e01047128079285e3f240fc8fdb226a3a84ac291f905de12dc0e2957306ad05be0ee86a50d46010406396c303263f04008803f1ed6130c2a5806702de0b823d8c1d50e350b8635186a5012601e48ff8e8483270774b618041018e064c4cf87a51b29064e0ee96c30d4a064c03c866f00823894170862726ae0a8c25986d5110e0fac1d584388dab1b543c4cfeb17c51b56bba8feb24422eea259c3f524050b860ee96c30d4a064c020928905c2221c15483eb08760b9c21c42e183ba4a2434f8fc900f239dc0208e25297e02d41fa82bf05c20c3418982e705060dca170d4bd1ec24e9c11bc9ab1ad25f4439282e083bb1a9435180c700f2077423b823706d3642c74241c3854607cc0e1821a846f01043e98237110e48f211bc1dd018e11a403e80411c4a08dca5f41f987f207e41638312846f01e402087d3018e11dc3518e2507ea08dc36a81f328e240cca2c422ba066408a0eec6a50d461a7c3378041018e01e42ae81dd1d0a3f04baf801121de3e2401f8f6b098614cc2a5922509ca37cc4d588bb0d82189c311878902864a220eec6a30082031c2ae81dd133e4bcc38b89c713ce16fc9ab92892216483c31184e50032075c153822b110e0fac786422ba6ae4a240208e25297e0104153910b016a01e4712869f07ea361c1bb835505060da4a5e41dd80821f4c0ee864f26ae0a8c11584b1910e0fac40580551ff610e2115c55d018e01040ee860b00f21a7c9ab8e250962542415187d320661ec41fc81f71e1e3f24518822b04b645bc10e807d101a205c25984568f6340cc73b83550f6207841228feb078a104a258c04103ba4d5c151860b0c1a1f4c063855d07ea08b40f191e306ee205c22b8055101a12c4a024e15a2de599a3d8cf61134230e46598e15051f1c94b174245843628c414741dd80821a8c34f8e25018e01e42ae8789224e4a2403080b5241e050c31184e5003207743d882452452221c15483eb14d148a6a8487d308460fe48198f0f854e5972211c4230b1a16fc3928efc8f63157494480b50b1a16fc02087d300f238941fa8f0f1b0e21bc13d8283110e0d5410d95230d9f1b3ca5e404180821ec406351a984ce099475d5171843a087c1558354996732cc5844f5580ce3a2c095404180f2031c7aa8040a1d71a94351870100221f5c532498393062d6275bceb71691404602a934682cf3e5ccb9800e808301040b39357203a404270acb9d15aa2c4c59783351c29423604184df1d8d3ac675888749f430d5410d416782ce0104063855d18524b2430e861f09b23e84b6196f50b1a452c94485bf016a423487597bb1fa201ea88dc72531b143ae0208079024e5c74b5c83e32235423604089cf02553e86528816780823e840b3860b20224d5c32786f92ffe433484687d731f93ae65fe8bf51621059e7d080410aba059cb6192892b16136403390eb2021059e7d081670d4a1a8c03c855d22e23a1454290ef244a5f9475c517180823e842ae92892b16138480886f91036029403e81a30e2d45be1fc9408a2cf56dc8b88ab88aaf2fd42ab982922ce5f3a7d0c1670d4a1a8c0208079139e3bd47428fc119ab003c7b44bf98e56024a0b3c04100f21574326928b02ce562c26c8bf92d8630acb894bf999e62fc437c9837029e4402403cbb9168e2d7c5968b9b23522b4a2abcb0715722be458187f115f9059e0b385568083031c02087b180f245945f8404180f2031c7aa8cd50f62010480896c30aba1abc40393570c9607544f3871b0df601545fc48078aba187c40397ba9dfb3bf45ab4f5588ee2fc266ac0c719aa11dc8084cd58f62010466a8a509c13074410d4bfb8a4a) (ReplayFast.packedGroup 6 0x1b1c29984c308ee47fa02ec03d008205bc2ae805d018e01e401e80412e361f2c7e8812b08ee11a403e80cd1886164425b81cb023e188c3ab93cd0455072e7c1806705464012095c55d1fa2273c34f85951eee45fcac5405d807a0104095805d02df4d5c0a0c60b202504ae063812b08d211dc03c86a50d4656ac742405d808200f43e580c72e3601e402e81c9156238940a083bb025611a423b86a5032a0d540b7807d03963c1c15381f3097208820e5c4b1204507267c180670546202a0e1d3890ed905267c195da80bb21a40208e2502820eec063812b08d211dc35286a30d3e00f43e58079029239dc0ca805d17722d1c5cd81c302de26e49c496472045070e063804108d201e45698b5f2e361f2c2ae8f8300ce5d1c80295a700fa164440b80b501420b8490c405d8d4a031c020803d025611a40ca8e2502820eec0a4886908ee1a7c03c87cb0aba070c0b7807d0e02447402e41c380f21a7c0638041007a1a9409584691cee050423b971b0f9615747c180672e8e4014ad3807d0b22205c05a80a105c23bf4392898282935c6c40282a32e8e019c03e819502dd0506063812b08ee1a943518079008200f471293fd139e467cbde412b8d4a1a8c03c8041007a1f2c09581410c9e4d5c87597ff0c163e0cba090130ed23a1403a8f6b0132095410e8a3c828304ac03c86a50d4615740a48141008204ac34f8079007a15745588e771e06070c2ca4141825601e435286a30aba05040a4ce8521de4bfc7f48088828321a40208e2502560eec352869f018e00f4b8d87cb00f215740a08e7702923e0c0339747045e569c13486f903b6165478781c3816a108c40341498d4a00f402080c72e360504434814880bb0d5473b83bb00ba268c4d58d731ad2155c05a81550c321db414182451d0e419a0b7c11f21ed052601e812b0d4a1a8c34f807900821f2c2ae8f030b2a02d4ac580cb09c201f49c4911d2c8e108c81141418aba201415197472cb2019c03e80cb0b2904ae35286a30d3e19bc03c80c7008200f471293fd139e3bd40b38fc10ef65d7c0448f6b1f1200fc5f9881f098626ac29988bb1c164892092c10f14dd00f60208e25018e15740b7803d02565fbc443814908ee11a423981cb277e077430e86250c9e4d5c1578da5024a0504a8c8438829305bc020812b110e5fbc01e80c70aba5b0c0a493570c960abc6d281c3247e38f20e1c3ab057e0f8c24e81939b3210e20a4c16f008204ac4438d9d018e00f46d496c30aba187430f8f3d029259240c993bf2315064e2a584fd2efe204c26182b1008d05260638041110e5fbc1f18399024e25cc43984392d56011c3e8880113dd04ae01e816f018e01042ae81c30c9e4d5c325812b08ee11a42c5813702920af477d901130ea064cacc87d10e064ca4a488f8a83270104063855d201621d4406951b0a8a38f20a4c16f007a070c9ab864b0256162c09b8079008238941214137808201e415f927b07aa04da095c1c326ae193c01e804102561e943d8412b846e031c01e81c30c964d5c327816f0082157412e8efb02561f4c3e88e3d07f621c43fe814903264af20a4c4bf0986161c02381cf2a6904ae325864f0082031c2ae900b10ea0fec71e8e570c9e1574c1385450c964d5c763812b31162fec0a481c90986161ca9a804684bb01e40208e25046e05bc121cda91cee1b543c44237818e00f40e1864b26ae05bc03c80411c4a0afc93d83d5093a26341218da9046e1f4415f927b131a08dc2a284b52a2e404412e880c896b39dc05a85870992011cacf83150d9d08de90880131e75070e01e816f018e157430e861f038611dc6f28083010a08dcb1395a11d1a0ff4a6d9135057a3bec0d282f2846f01e42ae803d018e05bc30e81c31bca46dc73b80411c4a11dcacc8473057e543cb2293cf24f6072417982ed016a08da0e1c55d018e05bc30f80411c4a1634944914b0b7e02d40e187d30fa252fc259c079024e1dec91280892d725d7c9f087f11ad6301a0e1c0411c4a52fc01e80c722965b0cb7a855d02de187c30e8041024e070c8aa8c8b0dfa1bec4cf92bd1ed61f24ba441c382de4f3c01e82bf251202d42ae858d0b7e031c8a596c30c3a01e40208e250386151426885250986019c93d80472b3e08de18a94bd046e207a0e1c55d0c3e049c03c81c307ea0a3a0e1c55d0c3e049c15f80c722965bd430e804100f20a3c43581c324f6011c2a5977f09850a3ebea919f2d71070e15f90cf10d60a9cb2396fb24f500f60b780411c4a00f40e181cb297d077644395991bca15146d28809055e1eaa0e5c041110e031c239855d26ee0f8cae4861d0c4a4d5c157956e83870774063803d08d205bc0208e250aba070cacc87d30fa218944da81271e9d070e063803d08ee01e40208e2502de4f3c0e58da91cee070c1e2828f2979070e9e7807906aa031c711935708d211dc0208e250aba5c8cb438613038638542a28531095e44ec11541c386aa01f40e1822a839705bc9e780c7007a11dc03c80411c4a157430e861f1bca46dc73b910b03960f141478bb916222f8c5cd8b5f15a62cb45fe87a2851f3d844d08c3919d20a3caad41cb8aba5914a87823105960104063837304ce097c8028590824b049471e41938bd6274a01ec03d03b9017640f978500ba479207ccbfb0c4901763928df3159500f60b7804100ba)) (q (ReplayFast.packedGroup 6 0x2e0c5808491135622ec3928b81044f417c3ca853320e62142020c137045e52f409b822f0d3e01044c0419d8e4a2e4a020c137045e089c020819d046f46acad141cb970606de3928b80833b072c35286a3133e271c48192111181010601e8137045e1a7c5f586a50d463c940208a3125020c545fa844b2781010601e866f026e1f8c34f8beb045e3c9411384a304d6268c4d089ab19a2041445d859d199a45a4b87836b008218d448d86c10d8a13cc288853f02b230d2020c69f026e08bc01e866f17d63c944d18cd11a1a2684082859d22d226ac45d970f06d6333406c84831872089c1358bd916262d845e8922f091e12343928bc700822cbc07280e718f20672020c6a304ba0fd402082c503f206dc189807d050611ac36b837a844f00f434f8137046e44b41138c711425090e5d9873116d5089e09b8237225a52f434f8255044e08dc15f83f5007a04dc896869f17d61a8c33791cf04864a0418a84a5048a1ea41b9837b133e01f493d860d20ba1e5c2378638848b2fac1418e7f1ec1090e4d081050486176a113c03d044d08de11b94bf026e1f4c3518879136e09fc4fb4237826e08bca5e81370d3e1a8c12a81b7007a04dc34f822717d61f4c1228a31250208dc5fa4245826e00f4117866f0d3e2fac4d08105048a176a12ec1b7133d09565ca873116cd091634f866f048720c4ac14237858a07dc8fb422f87ea01749b442279f1e2e220f9d83f166d07be4d081050b3a577a0e5c7d307ea04a43d48d4704f649ec2a5880d00aa13f495841b7802e00f41fa8129059a27dc7318608826f00f4057813682930a6c57a41378d4a1a7c01e8137036e284c1fa804117e20afc40d8149269506de34f93810d3e04dc01e8beb0cde06dc5e6873315e2645c5e68b2b182226840828e6d15a106de395874516b22bb4c8b8b270646207c2a089a0829304a43d48d39114e4d7a09bc137179e1a7c01e8a1317122d7c5cd8b11177219bc569859b22c22cb406c82c505c104de34f803d17d609ac3378bf1026e2e1c5538a5f14222edc5cc8bd516ba2c3c5e6922f0922268c4d089ab19a230e4082883f117616746668b45091e03641fa80410e3a052459589c101ca06760ce892d1836089c0e44149858a052440d419d891e334491789c101ca24b460d819d036e072684388ad02df13bc3604137826e059e3958e43179504de01e866f0d3e0d9c2518bf117d60fd40208bff18021cac54f8b9517662d64bc28491134626844d589ad19a235cc08288bb117233340f781368293267c6d58312826f03642ce91691a1a09ac6ab813708ce10fc8d9807d0aee04a41668c18826f251c4a588b125f20584126908682572dcc39e8bc2818f5a545c3407990aa4004428405d98aa1834b3e40419032185c64894ba807b031c020803d0d1e2214920403d808200f43e581490c9e4d5c7c1805d110e072202ec14926ae010401e87cb0c9e3e0c84b974100ba031cb8d855d00f204ac03d958705860334059817510e904ae09b80c7008200f43e5814926ae193c7c1822f025638943be413780f2031c020803d0f9605249ab864f1f0608bc84b974102560174b8d8e2532e6059c09b8f6b007e162c2c384c480f305249ab8041007a1f2c3278f83212e5d04095805d00f2031c712855d02de08dc03d9509039617ac07785b6839721d41e283fb17ea39dc2098f61135a07cc45c97752f42038c0e54237807a031c020805d025605240b78e250f964d5c3278f83045e425cbd8422f8a8a137c4a1416fa6ae01043e5864f1f06425c71280791f2e304ccb98235102e01d47b5876910ea184c8748379055a5a8410e41498256017403c80c7008200f4b8d87cb0aba30a430f916b2d72024c0a48f3d02de221c9df8cc1243d05be2ae803d00ba01043e5916b025630a40088e252f6215740638149007a017402087cb22d604ac79b8c2900224b2403c96b91cf600fc6628f890c3e5c6c9de84b3016a04da0a4c55d007a30a4095805d00821f2c8b58e25150a0524443887307c65fe20a4c55d007a30a4095805d00821f2c8b58e25150a5fe42ae803d185201e4095805d00821f2c8b596b91c4a2a148778089065e0e3c79b92c900225d7c73d803f198a4f8424889a31ae60b540d9803900ea4ef41ea887522e243a2095c05d00f2031c020803d2e361f2c712855d0102273cbf7900b0256193c9ab8f8302925d0480982a32e8e205c309880d00fa08bc0b780cd30f508be2f585b50b6e12acb60422b97da207a0f9c9a118720bf40eecb2f039720d458b416faa1203ec73b8f610166268c4d580b51ae635a42ab412b80ba010401e87cb139e0204063971b0aba4b2430f948f02565eec2c881cb023e3f4403e412b807a273c040855d00ba187ca4780c702de04ac2f5859082df00f402089cf1c4a01e4a84412b818e04ac03c80411c4a017401e87cb20165fbc4e7816e83b71c9459f416f88ee39dc7b089a11872446c659412b807a273c040855d2f72017603c803d0cde1a7c35186a500ba04ac7428fc1001e00449f08f8902dd0726157880a82df010409587cb04ea48ec9128329103e26840828fa48257010444380c72e361f2c2ae82a907d60724408864f14d24a2425b859080bb1a94351869f0cde01e4063805d1d0a3f04007975f002202247f08f89244a00447b580930676062440f89ab1176) (q (ReplayFast.packedGroup 6 0x2cf20f7c49d09561f5c02881ef0456577c7a18e1903de08ac1b344b1807a55da255c041093a1f5c1158eb0893b07bc11594be88cf021451081f900f910ee3998af0845707bc02081c9087608ac5f8444b807a180cc30443b83de092c88b81ef08271cac72143698e6e3b620f7c051139e0fd40f783690fa63d0c4c04369939e07bc530872b03de273c45b425d863a30020f7c0410392273c04281ef008201440e4938b008207244e78051172a02140f7c563136a07bc5f8416798aa5afa04fc49501bd014601e859902ce014450989cf297901462cc803d02ce2fac020860504ba0da4abb84130fa65fbc80598d900a246c441a809e88471e0c1eac6f918d9027ebf787d320162c5c5998c071346334448d845910623c0c5a140518b3209ac5578a1914ce2eec5a48b2f16c20c8c1e39281134626844d68cd111e630e408288b91c5e303c17e82a9027207ac072892d07aa19e446788cb00a223e4462805d813e0172209c16704ba0eaa1c0c32915a90da612e816706cf636424f87252a41097602083f504ba1f4c43a425d82ce273c12e435d992a074403342a98cfa49ca13dc04103922fc20b3c0410392059a0cdc87d10e1059e020819b17e208ac0b3824bb0822d12115c081010a1f5c37c878b1b7e563cad393e52bba52eca984167807a16640cd81671425016e15e805a8337021402089cf07ea08ac5e78bdd17e20da414387a9133e1cb43978b7503362bca115c3f5139e02140208bf106d20a1c3d481ef933e07bc879872b0e66066c57841ef979a1d0c3a28b6f03362bb20e4c7d3190106de6eb94168337286c36f405d8702103c125835c80a3232c47090ab134635cc66880510c66337c22e80c50336381a020c03d015e1a94351804100223f04007975f0d3e4f8401e866f1d0a017454296bd036e1decbfc41b7812600f485c85c10022003c03a81b701121cac00d88870e4a5f540e4881f0e660c74b8b90ef056233220e4c5c1135622ec360853320061f2c8ed41b781261704008800f007e00e460389a3134226ac66881051176246cc5886c108b24804aba405d80821a8c35280931d0a00447e0800f1252243c017975f0d3e4f8401e90b90cde017417b877b25fe06dc00d912d21de07246dd8088839317049178491065e0dfc4d189a1135626b4242925919a235cc08288bb11720b5c666859d0176123c4ab80e90792239412681c8836f010435186a517f23a1202ec03d0d461a9485c869f27c217040088fc1001e24a4487866f24761cac00d912d21de0c7440f89a1020a1674247848d00ba0224a9691fe80bb00f485c85c1247644b4877831d103e268461c9443080e3ef4bf591fe808300f4057805d00821f5c0db8275139e1a7c01e8a1306ce010401e869f00ba40d44e78a13036e1f5c13a8e90836f01044e7869f007a284c02e81b7172a1cac5cc94e3033906de0db8041139e1a7c01e8a1300ba40d41f5840717d61f5c135866f03de0eac44382a929c63dc44058811054614cc18a822b134226ac08288bb0b3a33348b486c10c6a09ea1b3c835045f2d1410bc72b168107be02089cf0d3e00f4509805d17661cac3928bb729c62ec20dbc041139e1a7c01e8a1317fe00f402089cf00ba2e0c34f8a1329c606da02ec041139e0174209869f00ba01044e795df007a1a7c5f5805d0082273c50983ab084608bc01e866f0d3e09ac02089cf17d6284c02e86a30d4a0eac1b382f708460fe421d81ef1342041466680d92c1a1c94c768835178e2b54c958217162507be59e81ef0e4a12443998b3f15f634c456e42458f0634b20f7cb3d2c0e35ec53f8a37134626844d581ef19a2041445d848f0aea333497c824488772eccade8d7b1599108e01e866f0d3e01044e78a1306ce0fe45bf8b4f17061c943998b8115c61e0c9eb93cd15862c042998df303124fca1b3d5772bbe0d9c209cb33078320d45b043678fc609ac1e098d907aa00dc247848d045e268c4d089ab19a230e445d8d0d2e1e0d9a1eac1ef1cfa5dca1e0cb3d146e29fc5a08b492c0e2c5c60389a3135607bc66888bb091e122448d92f90d8222c4279895287576364395968286cf4c1c170c835165d0176020805d0082355402089cf0d3e00f45098beb0fae1a943518bf10f16641485e958f2b4e4f9460081b318aa01f4880912306fa2fd467c429b88b22932122d0e312ad01763eb88791c81010601e80af00821a7c01e824514260174a5e42458d3e010414d8b97048a36ecbeb429b8d3e00f45f5804107d609ac33782451b761f4c44382a904ea3dc440588110a663c941518315103e26ac14d88bb176a58cc36042a3886a10ec9bb93bf04ce052c1e0429b880e26844d58105117633348b4859d106209ee5e88bbb165e123c36086c71cda039c31b88b2848b091412eca6104ab445c3958d7e848b644c0204227907e2d1202ec87d07d60e7c02e8854826f00f45ff4041807a02bc09b869f0cde00f40208a13044e2e445a882452b9635ec5624245807a2dec59c8b51225a2c0c1bf9259158908be73e9774844f089c02094be844f1a7c01e8041142604dc5f587d304d619bc43c912d045e5f245fa881f1342089c0828a0d15462d6c5e58b43161a2ca466683c701ca594a113c03d0cde04dc3e9869f17d601045098879135622ec7218245044e20fc0ed4245907e2cf2117cb7f169e) (ReplayFast.packedGroup 6 0x268c668891b08b20c8c1e289ad117204e44d08c3919be003c0088013125200bc48787e3077a092c78197bc8aaf3174336405989de0104b918003140a014402c8c5110ea004c00887cb1aed09563ea825510d9150609396370a8201ec3af87a889df010400184ef0972424c37c88670a83055c37544ef8082000c25c88750df21e2c4f187672e56440225cc041000612aebef8bf084ab137c63d94c729925c1c42482350ed1000e00184aa844f17fc25f40038006095202dc19f03fd000e020805b00060f8c25c822712fa280a12ec81f04ba4c9a25cc3e300822f44395897d17bd000e00184ab80b652f2233c3fb280e003c4ee425580b652fa062cefb0e2e0734a63400380b652fc00182f7007a016c0288041279e0fcc1628871114e1f443bd8d37024e03141bd8c3d074606840d381af192a39fc11bc3412065000e02d8003297d03560e9871a8007016c0018980818b049c1fb83748007016c0018b2f10622ca2001c03d17d6016c113825500061fb45b04003846e29841919281134626844d58cd1020a22ec1b4800306d618d448d8cdf08b202d4ba9883117961ccc57783bd161a074c38d87972a2d000e1919281134230e40208bd101aa119c1e2800303da0c040718ad480070c8c94089a1020a0da45578bbb135635a4be783232502268c66889ad117204e44d08105055209c46868c391ae6306c46e8ed318d2000c00280c5049a4312233c7d110e903560288041007a2a1469b812707ee0b2c37e837b06ea03540d08153192911363928b2484ab00f45c5803d1e7d092e68c8cd1204a1dfc45788e105fa31a407280c4844f095402dd6ef00b504de43e87c480b70144020803d026e016c5e78a1314924f3c162819d17ba14a4397872d17e22bcc5ba827b0956205450d405b826e014402082270496102c02d8b9923da320cc7d440b96ba47b4641985084972f548f68c8307f65244a03800f1361016e09b822700821134641805b04950a561a098192d5a07140fa95ef1a26086a02dc227026e01042268c83176e020c14a803d00a2119c5f583f300b62c3c24889a319a21ccc879840b15e111360208051096a11348f683fb107e4bfa226c44d26f112d69e783f3096747b43ee4467970e47b464183fb21710a565e582951c85089e9bf8227026e1cac3f18bb316821d0c3a28bf116de2bb42338b0b318a122e0e998d12bdd119e5ac8a57007a2e0c54f8a093249089e9bf803d00a204dc1f987e300824f3ca12805b17d61cac113427b903609ec31242278fc6014402093cf0fba0fcc01e8b832f0a4a044d18cd1044d016e1d2928d1a720484094805b2cf6069c139c2570481089e01e8b830fc61d0c3a28bf116de122c5764137807a04dc509822704e62f72221c7f330a5089e09b8b2d16be089c209c32115a5089e09b8227165909ee0948c8a844f1f8c01e8a13179e2d7c5cd8bb917d6089c588827b12d2235c3978af317e2074c74980b50fe22b4a13dcb110fc600f45e78b5f17721cbc5f88af303a63a4c05a8ad331de038c3f88d390b4223ac1e2871d2f5d089e01e8bcf16be2e6c5c48bb90b362b4a0cec7dd1c465ae209bc051008204dc0ce8bd5179609cc20991f2833b04dc0288041044e2e645ca827308260672113c13704f601040288e43044e20fc0ed8413990644b443c9805102a47b4777886c84f704dc13d8273165509ee09b827b17ea0c8c8968b5c84f704dc01e8beb04f609cc14a87310e664a044d081051346334461c8b7315e2102c1e282fb0e3a16840718ad088172fc4028804109164de214ac273179909ee01e8b871ce609ce43c949a826f04dc88b4271891e09ea09bc41326fe1f8c01e8beb026e0afc1d28bf10e561d145ff8c0d17ee2d645938aed2502074c4d58e931ad202d43f88acc826f04dc3958b58826f2fd4020803d17d6207c4d489a11872119c09b836b020a0da44d18cd11a1a1c144d688b91336263c6b987e300a2181439587430e8a30045938b6f15da584c15484b30a1a12d424583c524460934205829504da09cc138837d0ae6116422187510ede215c38d81d118a9102e54f881f135622ec4d4899b134635cc60d90af20f2450484389d50eea1fd420586c8891721d429484ab0c4e31542b9969708b2122a255cc250c42322c25544b580821ebc43a83c514f912ce3ee8e23012512ae4fa81211a4104de3f1813688cf1f8c5f8444d87f65244a0394cc86d300dc01985a1148d09ee33c859c83df3a94592419b8e861d14570416787ee528c53c412b82ce04ac5ee416786d23b0c5ba4051807a02bc02081ef00a22f8c0b383eb10ea1f5ca2c416783de01445f1804102ce0fd4aa5416790e221d43e988a680a3010402883eb033501460f78167168e01040e480511736158c01e8b89177202040428b5f04f6402c1fc87d713d64ae476384671bae37942268cc50b6a036456986030986011c9eb8b1106fe360c6f3427b80a207bc5cd84ab0fae3d0c13d86f90f16525a255c1ef02ce2d1c5af8b2d078e01040e48bdd00a22e6c2b1803d17122ee4040808517e22f3ca55809f14420d9466285b7095a2b4c89f8b11283e4d2c08f8d210e36074c865409f802e027a0b3c04103de01441fa887505020a1c5e789cf1736158c04289b503922f745f8872f15e6355c4dc8167074e1e84c27449d8bae31aa115cb370bae))))) (q (q (q (ReplayFast.packedGroup 6 0x52fa12ec04100ba000c13d932d013e158c01e83ab04ba34a461486f9211a047c2ab425d87560104001805d04f64cb44368167110e3d0c20e8421007a027c04185630b4233142da85bf012e4c946ee861f0c4e3b141ec8bff05de09744d18cd11ae63fac1c045a184f60104001805d092e112a1d5c0410006017413d932d10da0eac0b344ab970e1cdc5c0427b80ba000c020827b279e1f440d1c1a317e109ee04f805d008212ac13d85418faa0d7c4b1427b89561684001856300ba020c020809f0a82000c02084ab013e017413d8f4310e21f44453427b8ac601043728d5709b609ea2d0c09f00ba000c2b18051008200f424b852d0a4a126428f8f4312c6187431283e31d8a373c090827b0f4a1c6c40681c7056512ae04f805d000600f425587d509be34a4628993b18f60484094836f00fe166e7c18c408a830f8cb9180de8957000c2b184ab198a0174041975b01e912ae04f805d0006125c8e2427b80a2010401e807f184a3b1412096a51bb64aca04fc05d0006158c02084ab013e068c996886d04f6137c37c913884f70104001805d0956027c0d18563073a020c028827b1b4e4fec26884db2e9109ee020800300ba12ac2b18c83007a125c29284990c3a3c7c6e241a38ac64f3c162852904f5027e255952d00ba000c020816711fe027a0b3d32d29ba3d0a04fc4ab2a5a017400180410106158c028803d1aae12c466285b501b216fc0d1809f01be570c9d380971bba30940298c550ca20f141b68f61134226ac61c8d6902ce0bf473341a3800601040d144b18ac614b429286e51e8512ae02e804119062fc2218d75b01bd068e01e8603053d059e52c8b1c80bb000c2b1805100820d9c02e813932e6059c1fd80f310e212e466285b70346112c24a84ad281a0c341898345086207ec0bd819f0236433438d41a387f6068c7a1438195aa3ebc58981b3018239a2170c4590af5059e001804100a2158c1b3805d027265cc0b383ed0701059e02e81670df2010402880030ac60d9c09c9973007a12e41e2951d02ea05c466285b70c3e507c2df862709623d844d189ad19a235cc45c9775213e3e4c83d87be859f5e6456185d71591059e001805d0ac60104028836702ce0fb417041a38f962fc20b3c1390006158c020805106ce0174cb998d903b6000c020856300a20d9c02e8139097205d42db85bf32e600f47b081710c3e5dd431284d90cda05444d688b902e205d4a92951d078a158caa488351f2504e602e804100a2000c2b183670272059ca8e8175245a33142db8c55093612b480e84aa82cf0104028800300ba04e42b18367007a3d0c438903502ce12ac37c90bd320a329c3898f4108d611d40d1940d30460f5c167865301de276a255c04109560172259d61f2911059e3a9913680bb000c02080510ac60d9c07c816700ba52fa212c737167d03e62b1817502e203e46624367801e250209cc5632e0e1e4c11a83a72566310409c8f5107ad059e001856300a2010401e89b502723d0c438805d0fba221c4a081271a6e00641b2413987ee528c00983d680bb000c0288041005f12cc7a14003807a00bc509802f000601040b3805d0faa3144436813907d2229c1af83668437137c3ea803d211a30a43128ec5023e3e0c9814139805e059caef8041000600bc0b3805d02721f54028886d110e31442128421078a137c01e8beb1d22150437c97fd0eda026410393010436129480c881f31b21c5c4d189a108b2334461c967f12365a322a0c003005e017402081390faa21b41d5c88717e104e6a6e8c5080bb059c01780030082017409c83e907030aa41d5413980820144001805d02ce00bc25c83fb0ef901760288003005e059c02e81392ff6000c017816700ba04e40208835055208ba09cc0412fea0aa4a7998d880bb000c09c803d02ce00bc5f595df007a6364302957700ba20d4c6c8b3d16662c5c60389a319a2246c22c8f03205501765dd8b6116922cbc1c0805c8273000c02081390a820fa4170454180820144001813902ce12e41fd990a897321d487a8870827300f40b3802f00a2181409c84b907da642a25cc605007a000c017816702720104170cbf10553221caeb413997d6577cc6c8c2122c655dc0ed805d0646113202ec81f134626844d68cd111e630e408288b91a1a0b841b4827105520f1c607971902720bf40f681eb1836039447b805d2189059e001816709721be43c58f9889df5614a3d4255836664f20b3c00300825f7c017803d17d6059c48e84b90df21e2cc8290bd194e448c38981b308d6095439587330036071c578425596b22d04bc28b0b2dee207a0b3c00300825f7c017803d17d6014425c952d0df21e2cc8290bd194e1c4c5fa81b308b211ac23a881f02ce268c6688d7317fe15cc313910130460df42b582d500f6071c8f84167801e00447b4402f80060144020803d005e092c62787d509be31eca6394c90c4a3b14090812900ce059c4dc424b84aa5ae44c883f70a82388a017c00300a2010401e84ef00b200bc57587d509be31eca6394c90c4a3b14090812900ce28940b3c6ff18b9016617b83f318a228143bd402f89de000c020802f0faa137c4b18c7b298e5b943128817025255c2017c05907ee00f4277805100062fac542923b001e004c008975f01265af4017872b02cd00be1fb8a85007a5e941f1996d180e) (ReplayFast.packedGroup 6 0x21dc446888f0bda156c3378177264a03d43588591010a21342028ef70ef641fc4e289cb124222e43d8904915f22aec58c9121162d1dee5b18bbd162a2cc45a590b71df2358437247718bda1dc43bd87888f632c1c5aa87b116451efe99f8b5d161e265459547b187a626523d5c83710722e9a3d4c2cb14711e8e8a3864d22291e262f6855b232213323bdc5ed0ab61dec3bec08302ee32d49d7477ba64a03d42c880170cbe11f23bac88b1d511dc62ad8593280a028400b84cd2c1e16e23abc0e30b9a469a3a8d4b717911c7642a87931dc51bae7358b308dd317e423b8bc91046222c90d46e596c6447c56b46df859a305a36bc1b305b51b561c5832d1c2e0b6c0608b8d275637f459846cf8a02205489846b39132208a356d24510ae0ebc45246a5a36a2e82351ce4b175a2eec3148b8a8d3f1ffc5b585dd15911a3e5848ba3176218a46c0467d8d264f42336c88d0c73214c42883a71dc5186679085cd1c4e1fc230bc055273517fe0bb85568bb7019c6908f228b5b205c40c84568b432e2c5ce8bad0c52348a2cdcba521022e8a2abc6ad00061aca2a0c5090cc913be35385b4896b12d42ba44cb97a22f1c3928be2896b392c3148bac85270a4c1e4915c8963214428186f68897148c29786f48887157c2b089b2886341148ee43fd8cb6464a1ecc0af069e0d245988351062a2ebc1ec8bbd23024c4a1ecc82307572c545b18ad7171a29ac50e86b7031243b431491e70bb22f9caa28cd712ba3344445867719e222e44bb8be10b1e082470b992687034e6470843659b3e4eac2fd85f3015e2e345de8b9f1a0a2eba1b1c2bf05de49f4067826500cd0b8e35b8599175e40543158e6483932c546568ad7124224cc7cf417b90ca219c0bd41a380061db40d68fed260202140409384833b16240a1910b185662d206fc64d0cae2cec33a8b3c818b031406f800317c2056e41b8bd482b330342eb8bfe8273056c0ac82fc81bf037c395946681f30ca440f40df80064d02062cbd7000620dc5f2405d83021fac709403d971a61dc5e44003807a02bc001868f007a017406f80f9010602143ea84df039221d4436888511120d8c1fe82e3018a2c4207cc0df01f2000c347805d06ca00f46d6886d10e21f5c3e596b907ee0fec0d182e317c62c4409c95cc81f3037c001887b17c603e4aa5413997e2600cc0a40f981be01744e78c4e81bf0174001868f02722aa402e813901f20674001868f01be5ed4a69419d80061a3c02e8139033a03e4bda8bde81bf0674001868f2f6a037a07cc05d027203e21b7c1d50e290d96001868f0ac63df40b3836702ea05c41b740f9833a0d9407c436f9ae2331431285ef21f90d963f180df033b000c34797df033a21c40d181b700061a3c0ce887117f2068e00186472eb2607ca49413980ba000c442887b027207240d1968286c7000c34785632c29068e39581a300ba04e40e4973e818b2fc40e480030d1e1f54628951d2a3e137c04186f932563e64bfe80c50ad61c44aa184ee8393137c3ea80030d1e31eca6391190c4a5d04bc741b7802661fa0d1c00310f62ad209cc00310f6221402e80df2d06000c442887b01f2037e4e78ef532e6004c66a405d80ba037c0d18bdd2da604e20d1c05d17ae04e406f87e314ba000c34781b7305d04e602e81392d72037c3f981a3297d017602e8845039252fa184c73315dd0ae655e8f0b15f50a563249543044b074464a41c98392089409c87f304ba5b4c4d7427b87e621c212ec013001e00444d8424b95be0cf455f4225800622144d781c99062017602e81c9297e04e402e81c91d221fccb698a848393068c09c80030d1e0724c178d3f1c06642a0e4c0030c8e5d640db93690fb906de001868f10e2191cbac852928f60d8c72241a380061a3c438864702e2524c27596ea833b000c3479759051a21c20b3d5331ef904e609c94bf00061a3c0e4982e8273037c001868f07ea21c209bd259159903e639598d881bf000c43d94bd0006221402e962f106216b202ec00310f6221474840598fa65f22001c03d015e000a020cb492b020ae2017d5372589000e02e8059168e541c02e8059007a000c0208845005e5f7c5ee813909be4cac24b98bb0e722dd2028d13f15a500be02e8059168e00f45c48bb90006158c0288041005e020c641932d1e8621b41e2887d16be059c06f8cc51b4e4fec18484db13722b4c2258c85227e06dc5888295008d037e6418bdd179e125ca54402f80ba000c02880412d7203e4017405980ba000c028804101be04dc5f1805928b104de125825d034612d206fc05d00a2010406f819d026e1504627419d81be01740018051007a04dc62787d509be34a4628993b18f60484094836f0b3626e209bc05d17ae017452e80df80ba2cb401e8b891772000c2b180510082092c09b8b5f04ba08946ab819d0962331406c80df09a2136c29493732e92570c7a192b302520f141208ad306da2c444ca8e271979037e2b184b10106189409480de833b0104028805d04ba092c0ce425d90f2110a112c24b17ae2f142b18bdd0ee20974662843101b204dc5af803d1712158c1fb8c47024e1fcc3d786250c3e34e456984cb109a2c441bb8cbd044a23b44c7875084bb2f74125819d0e72125c5ba421b824e0d9204fc7991019017613d8041000601749968f4304ba027c2b193d30436)) (q (ReplayFast.packedGroup 6 0xa844cfc5fb23ad266e0098011001e000c43f93c121422a524c7c6571af126160098011001e277416281be9307156c7f349819d66195c13389fa8da3195c2c844818b7e0044009800f007e00e404984812d721c94398872b1301120604985bf0022004c007803f0072120400d87230e5a5f54aba9039098a131c23b8a23244a171c9f086d12d1112062df80110026003c01f80391cf6260caba8985090232844c195750b7e0044009800f007e00e4263854f2ebe4f842e69224930b260caba85bf0022004c007803f0072131c2a7975f098a39ec23b8f11015e288c35885c10b764f824c1c5bf1046489444b85e32ebd26060db97d52aea131426384770a9e288c2eb975e92d7004c008800f007201d440f831512fa022419c832f012625ac8778725043e074cbea497d862a004c008800f007201d4049872b0e6606dc675896a92e71e5471549638bea195c86c495791263e6a4a9c09312971cacb5c43d78ac60f5a147c6b70aae003c0088013007e0a3cab080ae917f000c9f6808924760f4c20280130022003c41b95f110c6097441787af0df227340ab8dbf26e644023d1ce13041222fc20b45358a6a0f4c2088415049e082429e86c724fe1b22068c0d1053f02bc3d140d19296333c0688bbb0f7e2d845978be707a62c4ca77882311460a7c490899501b252542ad8f031c221e2214fcb1315aa2cbc1e989331f3e20e441b837d175a2f644a9829e81a32d845dd8be715aa1efc0c494ef01a2078498994770ab63f545978b1316c20c5c1e98953053e0df45f49355082224cc48b892105ae265405a80d90b2650dc2dc8789095e019c12f821c92a710043508a04853f156c4a9829f1faa2a1411d92b3280a3ad407a8788853f14ac24b829e81a32d845978b1317761efca77855b15aa2f9c1e98d17124224cc7cf8839106e0df45d68bd91faa03444a98495139a4accb94823b080210124a9c5b50b721a8434e80971cf63774304494b97761efc2f68f1317761efca3885ed0ab639c497986fb0dfa11dc60589cc80b7016c11147bf8f7e2e7232ac6551ead251e6c780cf0ae1250e19190aa92832e3431a8be6926b0af49a149299236000c43b8b6910662dda48dcb7915fe2d342b78ac1015e2da431486751b01243e78d8540920723e45d448ff95ce23e63978ba491ef205c93d95170fb20de430487591efd23ce0e98711118d23b628282f32a6e162c33248e196622e7c5c68ad716c62d2c2e38e6a91bb1bb437a88c1829a064245bd3630b2122ae02a81530dfe1414223968500cd21ce02a86ff0e291fbeb2c87ee90d7000c5908b5317522e9c3e58274900f2a4c0018ab28feb20cc3fa47fd8cf619c43facb3100062c823f9c83916611fb62fb917c8fd72f9c33a8bac8fbf60d45ad47bf8f7e2b523e4cb5516462b247178b3c8f7f2d84597931717cd1ec656a8af517762d845978bad16ee2e740c487570086038c8c347a3a6162f9a3c0c6291cc91df61bc837302e2318a3bad0b72d32564a3b8cfb5171d1c0e59083d316a51ba664e81108953470c632837481df2c8c33a8b2081a317b42ad80d10b22164c282847d002e111445580f502ee16d2068c5ed0ab603bc33793af099a0284a0280d1088a018c23e40efa21617b44148351062a02943748703123222ec2548be717762b545978b1316c206241e980ef082112a63818919117635a42f68829062a0d4405a882f16c62ef45bc8ad70bc606242544703814a17b4414831506a202d40558781014a17b4414831506a202d437480ab25e2442c02482d7071e2eec56a8b2f03120f4c16c841503660a4410e81e1244e249445d80ee8953044425486c68dd302d4499891701564bc405a8933122e02ac49b88bb22160b5c3c080ef8bda156c1c78bbb15aa2ddc2f181890d8a4c4ca4a8627237644ba055cb63162a38845f340a58bda20a41a48ea9111e21dc05280ab08ee11c43c480ef1dca1b963be932481df025c2ad8ef1109a21240e8906d0e2a42f47f3881701de455c3048dc681573aa492f8ef110923ba2052c5ed10520d2418a8ccf1d52223444788770eea156c055925f0b265744a02865f1de202d48858015002e02840529591099a206c965866f0e065d5437244b386fe426406d40ab8bda333c41483490ee23aa443b8315111a1dd423484730156328426684970f461ac4200817309661b7c8ab44b38ee2328424b8877099a22343d186b101021f7c0b9840108e64b2c234888f0bda156c3d880b509661b7e9b986df06e912ce266866f0ee212cc37447b18b22549442487648f4719bc3b88473111a223c43b85ed0ab6451c3d186a1016a442c84487b10dcb12cc5b18bbd162a2d2c85b837f21321b92259d07f139622e477684b32346451483f89cb1172271448b84b31dbe481a3d8c93526e63564b8640ab8bda20a41a48ccf0156451c326912f02ee4c92055c5ed199e20a41a4877108d20c54754888f0eea156c3d893af095e02ac03086611dca4ba490795c3264a020415b93c90cc2215c40d87011e3502ae3b884730f624ebc965989f012e11a4447887700ce1efc97480ef0156003c3f5884d0c120ffa3dfc09701b221dc446888f0bda156c7f380d10b222134424958d0f521dec3df8921138a1f2470247eb81b221dc446888f0156470c80b877a8f9320ec06f47bf8f7e41246e947b181b2) (ReplayFast.packedGroup 6 0x77cb5c802727da000c54a80110026003c419883d139a09747b488790f96000c3c2886f1baa38dc1b093588073083c31c4027b14e009cbaf80930d1206dc0098011001e20ec9298966804f077cb5c848112d6268461c802710be006c04481df2d7201d419182fb05ee003c0088013107224ec01c8105198e120404988bf0e3e0a3c2ce83d727c101d641b825d001e0044009802710be216c00d8089007257c4c5389ad117226ac45d87af090227fc93780930f6a06dc3c289dd062a48940c4841524121b1a01cc85d004f006c01381df2d7202242408039138a3574603801b10b639ec009801100ea003c4ff8157037e49bc18742a1874a49e20abc1df2d72120471940398112216c73d8013002201d400795f110c60f141e989ff24de0c4a013c0130022003c337867b0cea4f8449d856306cd006e0ef96b912fa006c9f680130022003c41d8967004e0e7cc5340278026003c008801b27da009c912883b12ce24ec23f871d04ba077cb5c801b27da120440f89a1198e1ac491d8c39134635cc0098011001e00e4634882f10c64f844e6866f0ac65c1c1558e8b054100e60ef801b27da004c008800f078a20bc4e68889289e205c01c812102ad22263c88cca85430a84511471d803620dc9f6447f80364fb4009800f0022009c49d80130022003c417847f13991ac600d93ed0026004400795f707ba20ec4b3447f9b7657b20abc157007f30ac42b403986ee206440b8dbb018a055c6248856804f25c400dc01b2ebe077cb5c84810022004c007803f007239ec03a8003004e2a5491d847f036e0ac4110821d01260c541a581b30e621c9487792252aea5f542178a2308ee13144b585eb13424f840828d84885f18a466b401b80260044007842f003611fe0ef8952885f0ac421793ed00ea22240ef96b90022004c007803f0072088410e834b1f3a153c26188130e2211fa344c1df129510be42d81df2d72004c008800f085e20bc4e680bd01261f847958d76885f55d404981df0e625ae2150c0130022003c01c80750442087418a834b036643bc74e9224841f315c38e41df8022003c00981df0036083c3589716841f083c877842f03be004c008800f00720d3c7e7420f8542083cb8b42a1930a48ec912889b27da10bc04483d305424f84344975f0902004c008800f01c63c844178925139a23548b98837107624ec12e91e912cd261644d842f0692261244dc6892ebe226c2fd899a93071e2c3368ca691371a24680975e841f0044007801303be083a358c72f012510be344975f1a2a0044009800f0d125d7c2fb8a230bf6226c73d807513061ac42174983a7da1a24baf85f7015e26ca217c2a11a12347c217468985424f844e78003152a19c44c195750d6e077c0088013001e00fc01c8e7b00ea40e42fc89b5244a288c044862911063424877920b13fe009c34449b5939e000c54a80110026003c4c195750bf2288c314922505424f8433884811cf601d47328d811369273e15086b70aae4fb40098011001e20bc41c88371076273449d825d12ce02bc4e5c55d0c9a3a2c9dd49b593fe326c877499f92f23ab48f342a1854217cc4cdd57513070044009800f03be36d2358c34707d20c42150c0110026003c01f8e7b0b760a8434a81df007240e46e542a18026003c0088fe70ac625c454a41df8026004400781df13061ac20efc0110026003c01f8039054255d44cf855703be17e49cf84c527da11cc4cd893b0aba272c4da950c93971934c5349b58aba003c6f0859102863d54c53499b83be0a84aba939f12e320e49f641df933648ec9f080110026003c01f8039054255d44cf81df01125d7c2408a23244a4c5c9f68003152a18a43d646b1854255d40088013001e00fc01c899f1cf617cc05785bb1e221ac2150c97127da0a840098011001e272c4e6888b1369272ea2389718542128c0ef899b00260044007809312e22734c2d887f27421e54788882510a217dc778865f06a60ab4728497180062a54007801100260a844c193e103be02244cd923b09023c442fb975f1ec648943d6c6711cc90a860098011001e0a843d689708543128c0088013001e02bc54a82a1139a222c3ca883d10a209746e78f02854302bc76641df8542000c54a81df27c2106c4198a8483bf0a8465290ef00062a544cd923b0022004c007803f0072077caba899f273e5d7c51192250c5219c490542a180ea004c008800f007233b415090ef27da287cc5341df80ea004c008800f007233b40ef42a185424fb44e580af152a0044009800f1446266c91d803f0072267cbaf86b1244a18a495093e10be65a224e5c899139632fcbaf49cb936255d4912800f0022004c4c193e12e2e266c91d84810cf63db404949b18bf21aca4cdd199133626c44dcc897197d26c600780110026266c4c18557136227b4001887f27824e9412e49b1801e0044009899b27da26c441789cd136b362c4d9c8391529260e2f68982936326cc9f6499b93364fb44d889b39116629a4d8c99b130a0d244d893e1015e341c0088013001e5c5c73d8075193600fcaba87412faa18fc76486b12d4d26c64cd8985069248940448e7b00ea326c87793ed0022004c0078a23012602bc54a86831362030424080110026003c01f803911a21224aba899f1b025d7a4d8c0af152a0044009800f144600fc01c86292ebe))) (q (q (ReplayFast.packedGroup 6 0x24945d4493b80062ea44128877124b20cc5ef491990524ec480648f7a60621d2463cb570e4a2d62460c8c10dd922fe3ca8d2c913720ec4208b6300062d4a444c00311121d9c3b2930100ca4b2a444c0030f1a1e3c96593010ed91fa635486a7001d1f9e019803505fe28ca3ecd807110257043c0c0930d322aa23afd451163518e631c8d210cba0ea442a471f8ba6207a358c6f90f162144389850519c911feca280bd111a0d9c1be80390e3a246466c856f015e1ac423f471d9bce3c2c58c46b18bba118c70644c18e462e9223fcb3508fb21045b44455855a204a1ebc3fb01250d9e42a865d1e310d9641c8b04851f1da4625880f08aa151c2714265a9ba21bc297887084273bc42c19382818f04cc0ca81548143141c2c6402f874a0afc358888d111e21dc445802f002a005c147821301421584066871d05de282c1a1926b104201942c98db308fa048c2368085080902861478213078a1ac41b384c104ca00bc00a888b10ee223c44682bf074a1e0405a98ef014e032405083790c12217c3ec8067185624f431384fb0a02206c3af8365018e10140418f85283616dc2f987e6818f0e94358888d10ee222c017826509820a3c1b38213078a1e0405a80a701420054c77885f019230ac49e8627057e0de43ec806709f6140440d875f06ca16641a19867199e3a8c2df83d7298a031c33a8ba917461ce45b443d79b9a2ec2063c1d9138a272475688bb190e1b0436280c7031215ec5658463158107660ec886286cb4054355902708fe1c7c82d8c9b30ce34ac0f08ccf0a6217f424183650b3a25844b28cd1130e1c8435287e907ae20e45f0428f84ca00bc00a86b1111621dc447888d057e0e94106828f008e222444d86091a8e217c880878b0df227e400a820d03f6005c05380ad05de326c41084050e26020c2368dce9137099414786b1111a0e9415f820d008e00bc445811d01463484177893d10421994280850509923712444c3a5057e0834023828f04ca00bc00a86b1111a159c40d89f910be047405480a31a420bbc749893d10421c3c3328501099250d242fc2bf074a0de4b5180610fb1130613286b110ee13023ecc06504b6199449e478184ca00bc00a86b1111a0afc1d28a0b00ca018433291d88e3b084c017856704ca1ac443b888f111a0afc1d280cd1d7617b4052840129b23bcc2028379010a02a495a447f973e20e45c7428f805e1ac415f83a50ac2033475d82ef03aa2084778859084cb00bc00b80150d6221dc44780af0aba217461292b12dea3b9c8444213805e005415f83a51a72028cb2f8a0a834b2b3c59480d38b9a3992017c6b1111621dc44682bf074a00bc49e828f015e1c741b381a505da0bbc05a80d331de018c78d83791a8e1d643aa823d0eb63bcc1e2847f04ca0fc41098dc90aca113c81386ab0a6214cc2ac84c106cb4054af18781171a2ef45d783650c5248aa3c0c78110722ea23c0c7b50e46218c5c08bb11746272445d8d0484cb02bc40d856504ca578c38fc265202a409c352871f16622e345d7878115ad1c7e38f877d90722c8238fd3171f7d0996566826517a50696358871d051e02bc017893d111621dc44782bf074a0d3c1a1926b1042069417992c531de018c0308f1b06f223dc11e881b08fe159422491f51b5d09965ca8b27262e2eca0ecc8390f6a2ea20d2c2bf074a099477981d9251a0de43be8327003206940b880631e3610143b6808509c51c76017893d0f160e9415f820d051e02bc358888b10ee13043d5963c89832f4c41c8ba4851f00bc49e86b1074a0a3c690879f019e0d8c74988210e22165a147c4c1005e24f4358888b057e0e9438e871f0fb20a3c03387a7019e08f4505428f8a0e140cae8828f118d1f66358893d11161f643d385072ba20a3c6d747d998561e4406792da8e3f1ac4445888f13a20afc1d288210bf20bb41b1804903423bcc3c882410506088238ec6b106ce1304017893d111621dc447888d057e0e94946837902e21c741778363246a1e4427e85070aba187492f95d10cde16fc2fc9461299e25d47dc8acd179a2ecc71f8b6e8e3b0afc1bc8171068649ac4108405010a65a4344855f0ab6157494d92351006165a344c58d0b22141c3ec44c1805e24f4358888b0f423dcc4ac402f8d62222c43b888f111a0afc1d2884910ba32ec0178ef10cc23dcc32f82570462011c17682f311da11fc1a188210b061a2438d881b010611442aa84c112b500be01781a104ae11fc38f871d0df64b1c389471f88fe034c0338a0b0a0a6482358c3a510aa1c7c358885d8c9a02ba38fc3a510a6215428481bf057e005438e8f1900ce46f405193488e3b01840a88a0a8d630e9442988550a1206fc15f8cbb04b63bc4033802f02a206845054689857e04b430484051a8d11fe03f807d00f6077a193c2bf074a0c9a1ebcb7d214e2e3a107c20f1d350d9e445888f20e90c9e9be928c851f0afc1d2834f2722567c1778363019a033c3c891bd025a02040b8824125190976314907d041f354c61f41bf857e0e944298855195634843d081472a6e0734b5141b79106570455681df07da3a9a0b3c1890bc61b220abc69502cd024e007809281130c9c825400f801e5c5c0ef87332d7101d643d89fb07fa214a013c78b0df244a2008c261056d003e009800f002201d44b3802727da000c4208a9480eb) (ReplayFast.packedGroup 6 0x2cc42fc8823111e2d8c4458be1014a2e7cca28bbd15ae038c3bd86072ba2451c2398469016a442c30c83c50dbd181e5de8189173e038c2e6831714d628745d790150eae39944b08969122a18b46b98927117225e48ce89c10daa659a230c48b162a65145de856f08c20d241a883d916622b5c5b185f3173e038c8b080af202911862b780af1d46122cca2901508c233d45b1448b869e00bc5a5848b105a17e4057902e8917122c3658b8c89172234447834f1d4615bc24580212029122e1a78ea30ade223c4458be1005e2f4c470848b31ed11862b78407015e65145d78bbd0c5215bcaa2436590420f62106c20d06ca02bc5828b09162a118443b8d071e6908361b280b7041a00bc58a887726e10836057820d069e129a1d5c2cd1d5d08361b280af1d46209402483ab1146129c15f820d03a60e846698223208a500415b44a7960a11864198b1287573d1c6858b1486cb0d9405b898b015e4c421b2c85b015e0d94017834f114620920c1c739174502de0578663005e02dc43b8183144a2c120c1c0af03061a921c2cea30091060e0c18113015e198c05b8877111628e4017862707560e1453080af0c4e198c0178a39016e222c089818310ee20e41d5cb63175e2f8456b832d23ce0eac6688b3112ee0d240b38ea312510e1633a8ba9158e2e94060867516a60cb40c485d9149627f4340872d16d217cc6cf80ef0e06426c1c6838b0aea257466888b912ee0824c934183815e2df433180b710ee3cb2089c0af0cc602dc43b8a39005e189c80a95451ea6405438e40b7947202bc331802f0c4e11842538e5d14d202dc0898a791645044e05b80af0c4e198c0178a3908c2129c5348e5d022629f431380af0cc600bc0898183160636045624183815e198c017838515722c1498b8b151e2217f40c1850f907a2c321c2c0af0cc6409c313920b158e20e44be88230bfa1d340c1c7850f96214c404854b26e5044e5a88afd1632482c55f40b7815e189c331802f147211842538a691cba08041ad8b01169e2df458e8b7b062e2dfc5458a43204e2b0c1c28e6d031225844b489151046240446b892712f217f43f8810f030627048ce86c3094602dc02288bd11ea233c089850f0c0d29a620d8f2f0836551438ec83914c1129e2308a39015e198c0178627094e1c74534882506922c6453ecaf91b022aea107c68f041e246a347cacb0d1e2d5a107c20f14fa2c3c12e8b0494fb118c1078a7d16a609745ae420f841e2b4253ec0c1031234ec2bd4a698e3a4a3c591471d894e118451c80af0cc600bc3138a7d1a0e1a945348e8f05ee1c72554cba50e5a2ea238ed07b12ba33c438e837d154a2dcc5e68a5d0e4e32ac5e14aa5a0f633444bb8d812ad929a65648ad115823a6c4bc8ead14d230fc8288aca94fb129c2308a39015e198c0178627204e29e453e80af0cc600bc5638ad10c4e29e4552883d159e1ac4c104a7d94fa2c0c6c08b50954b2c2c566920b17292a1678d885294fb35347328afc94f32c1c5c88ac9238e30b48d04a61960a2d4c5d08d81158d28f61fb83f501251a7e3548092894f118451c8b4f17062e1c9478b1d15862dfc3138f271a0e2dec8138e6488c302bc331846116fe2df433a8671171a2dec683841b29d111863378a39015e198c017862708c221b413d8871051a0f141fb809319061f5425386a5203e1a7c563867115891a7e2ec8825062a030483d8a6112aa257466881891872235c45c897714ba042c3f389d902c63e7c3648415071a43c2253cd070d3e28f44ae8cd111ae22e44bb8a4914ba29a425386a494d32b1c3a6c83d159d129e530874d197a06240b389d90066058c58d84151f3e1b24104824f094d29865a9883d16b529765d48a59907a2f52524cb0f15722c1c57e816715fd28f67478a3d20f63f92230ca39015e198c017901508c22ebc5de8b1515ae479c668897712ba33c46838b790c4e2b5c5288e5d16623c2c1be8a4910a529465de8b6317c2059e29e81669493341c5bc87950ea111860578663147200bc313883908c128f663a85748d3f341c34f4461a02a2c149478ba10d0219fc5a980ef0e060c5c2308ba9158e426c1be88530f0a20dc5d344618e06341c5b485d516a6292c54989fd0a7a2b1c06081892136059c6be838d12fe1184bb84a39815e198c518c88f1a3d289641c8b1494474ddc4478aa494430dd4b6d814700cd032e065807a943f0e7c1b9463da592309403d45dd97a62d8c5988af719122d2a22dc343094a074c22d82bd0016343c07b85ab1df5116e15e8343001602040ba81fb25a902e62ee919b0ae618f405f80b908b5284e2b48cf6942308f4bb44a0b913a5efa504c3ed07d6003a501c885218527fe9ed808118b527d62b0855f00f620546b349ef88d212fa4f5cad10ba62e622e7c5cf17362b4c2e88b7493c71c5438981d508f2019a167c2cf2af9277640c91ea93b74fe45698b890bba2dd24e8cbc9176219d45d149cf87c2024a4e6c56b139315a403d49b5964218a459149b382f23a024cdcad716622e7c5c6832901c632ba03fcba300fb1cdc5d4407b80f601fc03e8092930b165c2ca855b0c01046e08d862284434ddc1f0843880b74a3c024805b044125f65cf8c8d185a54024b8c83b10822e7c0018b8e92d72d04c9f8b5892cf2f8c4adc82f17c9254e4418cb892972e744198b8e924b)) (q (ReplayFast.packedGroup 6 0x2ae45828b0716022bfc5898a7d072202e2662cead0d463306660883323622b1c83d8b7c99832b545dd907b171532fe41e8bac98b70fcc562d1ad01eb1cb4c8c8e9519722db2008c91b0ab6158c00886a710e24f6443b887f110203d4552c6a312f23f7c4ffcbdf16c22b545dd816716ed03d66438ead1fbe2b545898b8b197e2eea008cac51236156c2b185670aca1a9440a849b154a21c443a887710fe220400885bb01ea025ca1296371f5a2d8456a8b2f16262eec5c5984b16910ade5a78abf15fa46945a9401190fe01244108c5b0fba37144ff9869034e088c00882b70ed601942714c5b904221fc024808118b63712552c5a70d52024c6ba88230d2a156c48d85630d5219bc43b88650d461b0c7ef8bdf15aa2c4c5dd8aa5171532ee3968ad08d871a949c486c2958b159c2b28ac50d521a9c2d895d2958b2064438887f158a653c1854c918faa1f5c0494ac590e221fc86886a49237220c48d85a71045246e441887107da0fac049886d0fa23b846e246078c0e2e32237c91b16c90d96052921306ca1bec6608049192232ec3c590bd0e2611bc2238ac49983159400c80171d4617cc24a83490b6a16e40bb8eb4992302940108c9129d132fe8f38cbe992302949098a31004202bc1b286fb009232ec6438c91197f32745d44c9194620d9437d80491976484c05280af107a3222643cb59159a2e945e68b8317662dbc6438629192132ee822834f126932e637e9418996b02d4c194c9d8e5a2da2648cd5302cd0d961b280a5015e324465386da9937624cc838afc9923029464580af202d0e16822834f07090d9605280af1462484c05b83650df24dc443b8f2f014a02bc0178c8910ee20f43d58bae991b20dc5d74c8b9a0e21dc2304c8980422d6c3ef8bb5159e2e9c58685d90c52479c6c08cd10cea25dc5ed86c910ee341c82b4365814a02bc1d5807b038e42f46498d071d4621dc3d58364990f2b345d28bb323ce2c2a640cb3b166e2af48f38afa98f32af42f18b3c98eb196c66e4c1790a6370460b4467a922119a638c06500c21994bb04c6d8e6a2e92147c25904be0a3a375cb4b15ae1bac5b14c6b8e822b9a4fbc08301021f82445c41f22ad109e69f841b00b20f5a108c0b300f50086010888b04224924c67888b042249240108785083f000c36d441b93ee20148f642b9962e0ae459b421180421e743c282111116374477884270ff631ac20d886f10da30c4412841f04fe155c15980b7251e0992635c0210f0a1e7462a8c658f562ebc62ec83d17b5109e010879d1de2315410887851ba2109c05b86da986321bc0bc886c884f31744458825042200843c2879d1ba2109c20d8c6518d6024c2ab87d3186131ae3ce87851b1e05340a38c5500aa31ac1a98d870db531ae1f6843898cb3e546414b81828e281c1ba81ad0481109e010878504221e7462a84268d1f2e943938b6881db27443478b80807703b401d4c5d80421e7462a8785005e1b6e9d28b4310822e9a213c7ab20790086445885110a6054c411842700ce337412f88130db639442fc8c1700060082213c88b104a054c03298d30cb6197c28084271fba02dc72483b88423222c3ca8c5d104a2144429815304be109c03385050a021c6c1088fdc98bb1e5444588131046214442986db31a6054c7288067096e6502478c88311e1314615f83a51d260de40518143064d313e43883ed01251e1e0408786985301646144a218a1201545104c49976221ba61fd0b115b130a66ce9807185130f632b9702986b1c5438d86fb1b9e215a53ec189064229f25aec3b700c21e2c88082052a6e0b045ae417f8d8a05fc3604c2d912a21622a0c8550a82214a542c3b7150930a634c8092984b2ab45588ebf0125009e0139872984319c490646af8ada1aba60cc1790aad305e428904f10a5075e37e81d698270b04161807a982330441da83b71a42302a608c87b17f5302e77189fa91db23b442b40c9858603241794bfb90a621543d08ee297f3032403d436f8f420dba402c69910092fd62b68d5697e763bc1774bed90ee21c44379425176314bc2ab4b6b95862d3c5bf81891d56228c49b800311762df43518d2296cf032408e82ef1a8e05541a6991e96bb0afc1619315088e01ea581d0c910521c5c25d804895db10dc21e827f05692bae56286f9015e4dcc27191010a5202dc5208766958b1be43b5990314824dcc05b9100804f1e4442884eb0a0a009a53ed0a902cd201634d80928fef1fdc30481ad0ea30b3403d4443a7562de43a8928f112e2ef444c8b63031239745f3838f0ade0d244148db1275601245bc8a7d0886088c10f8bd30522201415681f5082e1c6c38a89330b0a11e423886f9122a019c03d86d9175e047ca17444397ce071c221883516960b144fc945a956b1c3c2ca4a7d866a0c6c1968be516622d8c44c928e94f317e47084a698df21c4c38a9903148228e67e985290ecd28963c19502931708f437c87130e3a3f4c2d449299ea20514b1b47cf8df23f544fc9061059a11c403d42e38b9a0b8a3e6c7cd0f9e024a482c88d10a124062fd88a291eb0afc1bc48e18e4a2f92416cbc90ef72f943a6c72517a51c7640a86d58ece14a43b546c3902a15942b184fd8ece1db427e84e28d4b159c2b2807a8c5b442c1ba461987de2412303c629175d122ea30846189162c542308b8d2756) (q (ReplayFast.packedGroup 6 0x18640498f8507e2054c1bd875b02364ac44e4456b89ea433409080030f1e1e343c5876f2db202bc2b5963714220df49bb81530c3e18842b184df2ac61ddc86681210ad658dc50881530c42137cab180030f161e0c3c796d9015e1e349bb889f02960df450984f50df25cec37885bf289a4e5c38b952320ce06cc4178be519f22c523bbc48b17d620bc5f294d7177a207c4a08d1a8ad743340908a130e821e3c3c5863d0eee01ec02a81510ad6283a27ad0cd02421e3c3c6927b09ea28443ad87a10c4a284c2b5807a8f434334090878d24f6284415f86091f0a1e8404944f58df213d4b9947a1857e531c4fc47778c7a531c26f8625028e04a403384cf00f51d462e28cff25011d0616587508daf215c38d837d0dad19f62f7867c864f0544778864d019a095c193473b8a1210dc21a814d04c2019a29ac5990d6e19c429a946a8d734b8c284885287b70f6c1c988628357205c18781ab00151a668868af08cdb11ac03d40279152009a2ddc6f10dee1a642a945a78abe197c77887932b1a08cc38e84e28a6b000c5d4407190aa198478c406f80de01c43e3443180062de45e9804918fa000c2188bd28a5b0d4494e8899056217e402d8085136d122e3df8bba88df326c55d8af9065a2c62225cb230ffa2c7a0b5c43d086a05ac6cc4289829e098c17583b88227044c0019495004202bc14485f9089620dca30444b92de2f52144c113000652548ab885d015e1574010858d285e04842258289091620dcc5e428985122f545e0873b15dd0a2641b8288889711e4690937487572d6c41b8b6284bb2c3441b8b148227044c0ae420d87ee024a0d2c6c71da239b20aecfdf197e2f62089cc650db600840178877075602a41068bcb04ba0694089815c834b08346328bcb00421b6c43b80a9165209745c283ab005e2c340d2866d1e3611bc56783c507ee0fd40c880932806112c29185f103722e5a0d2c20d18ca2f2c01086db10ee02a412e8b8507562d6c5d3802f034a32245cb425d98ca008452e8877195264d2107c72317450836106883d18ca008452e8ba510ee0972106c6db18ca20f4010887701522c840178b05174a29741078b7d041a044c5d1852d016e215439c837d16d2341c5c78bed158e0f14548452d804221dc0548b21005e2c141d5866d1e362b1c296887110de4eb433788051ffa2e3c14388b506fa0dda296cac7005e2c1443b83c507ee0fd40c880932806148c22581b90be22e3a237c6db0042319443b8bcb041e2974438886f0a5e5094049828708de4dc4bf0446f80aa281c0968376875721dc70e8fa907c61424511420f8756008436d8c6510ee02a45d3820f16410eae36d8c6510ee0eac41e8bcb08de044c2968bc0834b20f436d836b0c5219c40d2452d80421c8c52e446f8042213c52e43ab8ac25d6c166d3711de21e84925420f8db6319416683ab14ba20f45d28b53041e08321d5c8771c3a3ea41f18a20841f20f45d28c6510ee29741078b7d04bb32a464e420f8db600bc41e8b05174a319443b856f02263a245d183ab171e1c9c5b49945158e0dac5f683c51531044e1b2863902264dc2054c2c507e609ec437852f284a1f749a28287081a0dec1d480a90259083641e81838e5e2b9a07ac88d0c7103be34a886c81db0f4c9da4011841a169c008855b01da1a942b2852d17a603d45f040ed8ac6156c7a986a50aca158c2ad80110a5a03bc3ff80ed041a20e45d48ac716d2083c31386a3111e21544288cdd0f3e060a107c56316d22ea429e855b0aca1a9483d8cd112ee1b043a38ae719721a3c4e840ef961e2ae45828b0115fe2c5433a825d16121d1c65c8ad881db14b410680110ab6158c0768b0f15722c145838b0115fe2c5498985d9041e0d943a38ad881db14b410680110ab6158c35285bb0ffe11bc3bb86b901da1d047a9820f08c62ea44fe8a4b15262d4c563853d065a0624060857712ba334446b88b912ee32f489085350d8e036459d80ef03ea393a35cc56300224c4c1b286b88eef2e345d78ad70c0e267c528474188de1ffc8a680ed0eee1d04571477798d6083e3148675041d1ae62968dc48b7708342d3c011235e2ef2296c0110ac610be010931287231ae45b14331977a2e345d7842f15ad0c1e1bd934f06e50836008856324264c4a05cc44b0a46230203cc079157e1ddc55c407980f20cc41968ade80f32bf419b8ad88023156c2b185650d4a205448d8011072201e42f8869502ae21b405c94910a5a0c1a05cc69526723b54a6e961a80f3205435285630ab6246c00883910172008410683f3184a305c5528078860f16ec183882680f3243c03c420d8172156c48d85630042321c40a86a500220e442d394a3155a29241e2836b158a08341b280b71912352c42a883d06fa426c5634ac58ac62054352855b123600441c8815c954b0d946e24a498042156c2b286a501ea2e1a2d3c55b1236158c05c8021190e1a942b28011078a2b1205cc8150d4a158c2ad891b00220e4405c84a72946208c2d389ed0db5129e353908e8173158c2ad88150d4a159448d801107220f146438c5b0ab6158c35183c50d4a066405c8aa512f22ab44ff94a31f590e4643b887f1102219c351839112f226ec52489ff1f5a2a9411e87670ede27cc4198b528723220443b86a31d5a330425340b99d5a1a8cc0e8cc514ee28bc4f08afd161e) (ReplayFast.packedGroup 6 0x2c12076d693176503265c5883316f9015e3c180571b8901e63f4877303bd015e2df80b104ee032402086150f1e1e343c587830ede1be42f9804700f2220cae08d0b056a03b40f981a306fa106443787d532d208fc22c805720c108fe35188650ae625747568cf113765eb45898b2f1e162b520f9c8832b8221b443887d507da077a0d1d5c12122024c5d8866b0a4e15b40d1881a81db220c91888f126ee42445d8407984ee17cc2df80b10f16185406486a3008243343c186f906a6252c492882500f22fd48308459096e12b4235807b0e820474076837506f60df43aa8b6b10ea15cc3378cd114c20dac4bb883308b61682076c76f078a219c43486b50a621d6c1bc837d16d615cc4aa8ead187226ec423955a80f301e435182e9056e07ccc0e40b18f16185406482770cc6010486686f9047e12842f9895308da4184235807b0592206c90a80b1015a002c4108ab103f60c4c9ff83f3032a03b211fc0c904ee0c143c1878b089e185435180410ede011c4a58925047e321c307995b23f627cc1c789bb137a26fc75688bb11723aac8e38ac9158e4934560423f8c2a09dc182846d078208fa236c56d073908fe06480410f1e1e0c37c906108da02143ea866b047e21d43b688891bae131a1e0c30504ee032402086150f061be41f98bf520c211b448c93d8860b1854866878b0f060c1435283c107e624a222dcbbb16c2062456a43c19f5a183a182c0410df2206c88e82c900f641842228829060a16e213bd0cd0df209dc1e092df0ab617b416382c91f6211c47db43c187821282227c883208d0f062fc8477008e47d453c4277808209dc44184a106a6350a1c3d93917290b0e2e687ac84ef1e0c78e41fdabd257542cf8ded01c62b020eecab107f61e02064c8810f06657441140418f061be442780c9057a0104413995d1a01010606482bd0df2209c06482c1058601ec15f82bd1032213c30a878f219a1e2c3c18041019e11c42c985950b7e17e42f68055029a07f40ee8fad0f6107f61a6888315d901063c5861501920b04161807b057e0af4427878d0f06011c02081b7116a3714235909c83e707cc0fe8b4917a22eec56a84f7078e55320fec8350e5e2d020f9cadd15ea41dc57341dd9f762afc56f832516310106887902703e609dc0208387163d01060fe844f03ba01045a48abd128a2cca020c3c1106a0102227cb3d16462d545648e6b172107f6225838703fa2cf45dd8bb316aa46fc5744387973a2e5459c8ae5237e2d420fec6711f562eb2064c84f0c2a43343c6878b0f061be435f881b08b6011c064927b0d5e227c2bc81fd0d4a217429586630d4621b45b3807b0892113c8fa84c3104214cc17780b506d6252c1c385350ce223fa1c3d02706d61b044bc83871d5a15d45c3438792f23ab448a8575070e57a20fec6f9039a267480494a703f914ae3c6927b1f0a1be440d8615219a1e2c352885d0aae198c295852116ce19b4261489f8fae1f543aa81df07ee0dca357c88103620fdc1fa8780819303242bcc6f90d7e12863c18dc483632204438886f0fae2012064c84f019217ec68040c989420d3437c86bf008e116c427881b0c2a43343c6878b0f0622d40d894dd0af217cc2fc86af01921c4497284c28af3011c94d88f309924b7c22c86a305d221942bc80b5113e0bca432cb8b16fa41dc59b42e992aa30e4c6c8fad09ed06c63c1878d109e116c250834d116a1be435f804710361854866878b03620ba4410900d10c90ba61a68823195221bc2f9866317621abc0b9816d01920b94174815481931c5c235807b0192227e1be8fad20612196410886525361aa436141b18df21afc023845b109e206c43893d910ea20843eb8755253623cc0fe81b10d49128637c86bf008e116c427881b0f1a1e0c93b88291a16129441287110d4a220442e85fd116a130c22784a11fc2227a45ac5550a42227ea6e93d890bb310c7e5807a88b71be440d86bf0f1a0d0c93b84a5001602b422d484f8f16185498945d18ba239aa413c34f03a62c0a3ffc78329e91fb663c8b348f771f6c6f8807a823f047c03d461580061e2c02e94ef00063f322b5c83b09eb1d1456e41498b8a27c494040ed87760552059c7ed015d017602e87bb015d01762b590cd0242000c3c787830df2017434595430d221a34049823b0ffe185427087530e82368c30c944900ee02cc5f08be501da61ec03d40eda94a071c3a28af6816715ac02e86910d1a4334090878f2a86024c3ff84e10e8208ec37c87531b4601dc3c687f726ee0df4a2486190c2a1a2c27a878b0f0620bc5ef8b13165e2d845fe80fb016601eca5281b3038e052407647ff8f7a52ec311405d800601744ad87830006017441787fda6822f823dfc14d08711ef6b1b93eb18f51eee86681210f1e1eea02ec4f50f161e0c2b590cd02421e3c3c686f917be2eec5f1805d17161eee2ae93570c4613843bbc74113f101765578a6700062f9c5898a190cde04d42eb87a10eee2cbc18e881f134626844d589ad1ae6331c61c88bb11721ef43df86330ffa0f4c1c5931d0f76421c02e8c1a8ffb2abc50c835b026a3ebc12892868f7f1b1436081390a6e45041c582511eb222ca3bbc1210f420df4508866f27e20b143bb8b61298e34a418c832f173a189c0a88caf0ea21d0c06c845916ee02cc61147a1a4b22b523bbc121058a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c2d38817017211c438980952981169e5a581bd106e2d0c11f86f90e2615fc40d4579926a60cc25285678df601ea250c62b0941158659e928f1b3e16fc1a48b410006342c2a9887716762d1415a855f9da21b622a9c87f251d14fe01080bc896729c49d744a18ce2317c36c447f80e2185c92243ffa02e2d2a1b3c5bf0be62af459c81891a4506f605e80211dd902ce05e80b3111502f65a4949900063eb2059c0b3017a2d2c43d828f168a214432d8b4130e64c3a05ec0bd0166211480b8647120a2d1c1b38891033a215c0de8afb07fe641459f43ffa02e191c0598905096506f659b8b331072405c168832f1b8214fcb0b81bc86cf02cc80b864710a102ce05e80b303ba2d2c80b8367168e22346fd80ae86cf1e2c25a40b38f162cfc2598c2b0f1622341b3814f07fe06c45a580b3202d0ffe1ff80031f5a2d240ee8b3f11522bec2508b47157a5e4c23f8b36851f000c3c287cb1af21974771865b051e0d9a29fcb492502268c6b98b3b0006191c8ab84b5084b42f47a69100837b20ec80b95ff0c8e5c4c57d8905168e2cdc42d9157112a22445998b45065e109432390bd220206ccc11837d19f21a2c2e28b38833b20ec5a2885b22ae405caff855d0c9a06f459e80bd0abe215c428819d084a42f423c982305121b4c368419d8c9a157494595d10d9a1b9c0ce861e837b405caff864d0aba20ec5a2885b22ae207435b8553037a4a2cac584d90abe10ae326853e837b19345a29157103a157c356885710a210ac57d979706fa229467c8cdd085a06cc23984790092088c0de455f8c2a1092215c85710a210ac45245538bca2af229fd481114a2142298cc1305e500960128f670a7d14ae4198b48875b0ac444383e91b1a13dc6618169075913de1f483450869006e158854f1e56204c3c287950f3a363c6e88a0b031e14bc8488439051a006a263d36f039a031a261c0b5042112de34092be896b128459f44b3968e12863928b4085b302ec16c41dd90f60774558880510e111b68d98024822f00ec08b8210889f154c28f869312f510ee063881a883f1ba42ba40a9800602a220cc56f096907f62cc81fc834b17340d2419d8c9a0672205c0030fdd0b8e41782e287830c5c25942718b8209c21ddc5cd0fe10c1e07b8d508593357c87941858bb206120fcc6a52b21077e4e6950e8247048c2d341338d4a5bf2098c00326a504b616286188253157c86b4123b09a2732066d2f70225031e2af80c681730b1c05c407b819a01ea08ec11d00f5045e08b807a81ef048c03d40f181e201ea06bc12900f5029e053807a818f158403d40a3814601ea05cc2c900f502b6056807a8137026c03d4017802e04b200ac015026101de00a812c80a3005407b4011857a004402886a90d4e01dc0634051857a004402880b9018f0c343ed969f1df502e61fd807680a361f415e808500a2125c9f480b919a50146042987d057a623402840b983a607ea028c049010a020cc3e82bd00220c348078d8d0b6e0fcc00581d305da01444af80d680a30af40e982ed0c063044a5a93a908f61c6a008c6a5103202e418781a7061a5244008805107e6107a028d0cd0e39004640c80b9061a0fec2b3800307e604cc18786a503f2504ca4883e9078a1594c34855b102a0c1c1768011192619f490a80c70cc6320c8d681df0e562e245888051168d0c1e40c80b9061e1a940fc9413061a52441f983e9078a159c2b2986903ea156c40a814f05e20eec641830700222e245888b47192601465af867d00a22ee2008cea300210c1e34c82b78e564f7a13bc1630e3902e635285671032000c07980b907e639fc0d393511ebd02e613b85ab0d4a156cc3e8829056e5e5c55e8afb166e177c0608cdf0ab62cdc0018b3b0b6203cc2d586a50c5e18a45a48b3d145a02e4a4893ac856f03cc2b38003026616c4352855b056e21d46f893dd18020ba40db8b8303be496448e8d4085d30c1c56642b78d4a156c1f483f929220adc17443078e562b42174c00310822b1a15bc00305d20c1c15b8b0520ee2c4c6418c00817321ec05c9254856f0cd400194df16b20adc395840a860f000c5ff8c8310c90ba616785df14062ffa13bc5ab105203cc2b285671032000c5d5827710822d1a13bc00305ee0fcc536830683bf2c2c5e78b83159a2d649ce9258836f1cac21d41a38c524aba0b1c78b0ffe025630a878b262601063c1878b0c2a01040ef823f012a058c3c68d0111021f640d886af0bf64a3c1e294dd0aa63eb4a9541638d4609dc0648163160a2eb41828ba082c746d44198b13173a2d8409a98de803f007c5ca4135975a2eec3388b9c812b08fc0ef80410c2a433409a878b0f061be41748163012a367c2f980111b923eb20b1c6a314322f7c5338aaf16262eb45c58bbb15aa17648f3895d19a2235c45c8977262606dc5b0845b13fe0cb465e8d810d9217cc6cf81630ce614ec59788d90f4502563c58615047e0ba435180410ede4c4c0db8419034611bc1e0809488331e2c30a823f01910f06419830596a643b456342e98c2a1e2c6819312856b19c429e924d0d8e18ac22d427786a2342c989423f83be07cc30a878b0f062494ca58925106632745d241f393ea29e202bc0571449077e3c5861500ae4c4a058cd4517cd02565838ac916aa030404a405780ae02c402088291046220c1a941a39066) (ReplayFast.packedGroup 6 0x33444d1872b17c2207c6dd95f29183000c32690d5171922d662a80030c9a2e343238bbd14360dbc02b8af7162a2f9419985d7103e268c6688003177a2f943268b8d0bae189c22c90d50af5077e4e681df2112188a451c33515ad14de29b86730d81227e40c8e5f0d4922260678d20834719dc0d1407190ca4dac03848818ffa2f92434c81718ed2196bcd8850823727340a9814f02361384108485d8c86049c3488de0909f00643808528908f098c0a78066904f273406b86232f0e151a410ca850a81201669789011a1d1e3e3a3878f015e044c37c90bd0f162904400c71314721daa3c7c057005e1e3a3ecc6f9217a1e2cc8187131fa611d42358085013214a202bd03d02261be402b8715100a1f6401796f30fff40bc0de47d98ffe58fc81e8113100a1be402b87150e2611ac23a87d910022bac0578a68900b1f64b1f903d0ffe044c400874680af40f402b811290031be4821834c8fff008481e963f0e8e11dc78181128d0b04b41f8809285bb1d0440d42938b9a25e44bf891511721a1416e91a705265b823f8c0af0c0d1fbe3f08be68fdb2ef46778be08fd3062419b810e8fb31f64b1f47e1815e47423d8cdc9058a3f2c063823d0a521c743d847db989628423ecd17717a62bdc44b91cc8a531d9c3b5852909c51ec65f487a386e60fc41f780928f1f20ec0de47818bf632623a3c0af26250d366548d4311460d341a880e1808e11f206ec0e101ba307236dc5ff06250ad62e482b48d5f16fc6f18ac71c7e2d4a333c07b05dd09868c3917282d73bc402a826102d517c616292cf0aba372488e863d01ae04b431192170126544c78245d1911a00e22b3c74716d115562f685f1000e392a2a3c5470c12187c31185270125151e0938c6e88fb11dc2fc84c9098a147c2aa446388c60b6e77883b505b5118e26384631a42033c1db85950e2211c4298446388fa118c38985238dfa159a23ec4c70b2a118e23c971285b719847788d2103aa0b6c179881718260c96238871885b73bc40ea86611a42162c16d420d859a0afc1068ef10c9a21240ea88ed05e60b6e38c97db0acd083615f84c7127a34843cf80cf2a2e2ad440d41b999c20b6a0d8c805041903d63978ba880832ddc2e88ad4804f21bc43683f51009007e680801f037a17c44b881b1004e0fe41fd809311020fa42fd928f1b8a151c3e893e6804f007c0de8027000621045904027803e06f4001866701ea007c0de81b1078a17c42fb85fb0b7e2204001811300821be419287d9292e2b045a681b9100a0c8449089ed12662dcc0138e4913061e8c5bb402795c237bc0138b76864b03d42f881b10bf6010437c9497100a27b4192872d0d5d0c960d880f50df20104a4b880513da17c400f87d9037a0f142fd888112d2249c65d81b99c5e3c84bb28e4915f903d600f81bd0bf6000c07a8b6d177e2c9456584891e2e25a436d89271c5e1f645ab40f5803e06f40d883c50bee17ec2df8003037200843c0832519a211f407a8b1d16422cbc23192cc81eb16fc2fd801f0372000c07a85230db50c9648f872715822c6c7178b4d18d2328c1928ae08f0306f4001866790822e92291c9ed0cde07f20dcc01f0bf6000c97e990f1bfd03d64b48927003e06f400186db10821f645638e2f16a5007e0d885fb11020fd41fb8805012621b43e880f51c3603d400f81b107ee0fd40498881100a21b43e8852307e60f142fb85fb0f0238c4333802f1eea3e4439c8ac103722c6a07ac01f110206c41fa880510da0fdc049852307e60f142f885f70bf603d4a958e491ce11abeaf28b98803f06c41fb83f501262204402886d0fa2148c1f983c50bf617dc2f8801f17322f345c38ad116e62cac39a81b915e23924747401f8bf617c42fb8f91003e1abc3c788310e5a2f2a3c7c5fb03620fdc1fa809311022014436852307e60f145b78ac1163606e4397878f15fd1eb6c558ab9064a2be23d1cb6915fe2d949368ac08f1f3924570478d958e03045be41b18362044a3c0c5f10bf6007a3aac7d1041b083443846e9892a27ba373c693313d1a5e34b89d28d9f21fcb2a84a700f11afe43f8d2e8d3f1a9c34f46b5913a0ac42a7881284432214767880510d906360c6889d1002153411046ad84fe024a33ec6a10d3a024a336c80b1f0e1f82331c0c1083d0f961f283e70125196e2e28c068c5f1e646ca46199122263a30bc5271831169e4fa92f28a7f05d4028452b9fa201ea1b3c681330906f60de8b37015e2cec2d383670c522cf42fd8d010c2d0d9e2d381bd015e2cec0598b3d202e2d2c1b389791d5a2454640853f0be62ce43388ebd328e14aa29fc1bd01662cf4057836712f23ab46408b410a7e333cc964367837a02bc59d861901662cf459990171696169c1b3882310ee02f230cc53f1682658c0de80af1676342c30bc8391695170665a85748b5718a461045a79dba14fe29f8b448aab11dccb485551b2a1c6c03281d68ac31324262851f32d215543678d94837b2d040de8add0a7e53fa0dec1bd1672029405e41bd837a158455e835116662d0458b85a7168a16ac0598b3c8b574c5c0c48b4b00062cec33880d3034a18ac29e8b49166a21dc65445a7957a2ccc0108b49105e2d2c4dc8003273e2cf43f68b3b166a06242504561904a1584010887f2bf915866a194e4837b06f46cf93ab0bee17b459a8b390ac2)) (q (ReplayFast.packedGroup 6 0x2accae797530cf6155454743bb81c6043a1b7c833100d021e85e808706de1e2c38999030fb213e4a7b8ef12e25021e04396f283531be47f74097812e06a21c8cbe5000f001c7f74331a1ca1b12190cbbd0bae2e32145c03d1101025e145809685a702ac5e44097807a2f9404b8880852b1bfc27096592aca550a04bcfef000e0d7c4159659012e4fb43a084d907c25d3a145c03d17ca089630a8fee83931be430a8d94815700f43bd405780ce19646b1403d80ae00f4230874700ae00f40558be1022607cc8e0403da97200f45f381c90fc100f601e888d0d62044a0e4cb79218202ae4dc803c812f16a4205403d807a025c0898be100ae2f4c0558bc903e65552055cbd3012e472a01ec03d00ae0f644144097807a2ef402b8021253a025c5c68391199e2c5204bc021292a00849898057007a4a745b18bbd012e15742c880b501562d2c75084d915ae06241128b15019e0724033422580ae110c1e08b3083930d3c6a1829481572b5c04b85f1007a15742c88b3100ae00f494e8b63064202d404b802117ce2ef46678fd5162a442c31e838f0c4602ac2708d7305ba24c47418f0480b701c46fd403d807a17e4024805703920d441128899056233b4296828b00b50896169803c83932f4c01e85f916f22b5c02b8225162a07242218fc4844b00f4112802105a72f4c2fc98fe844b00f45de85bf0ade36c42fc8b7915ae2d8c0c48bd317ce12845d7805705a6089401e85f931490b4e01e85f9177a16fc2b78db116f22b5c5b1818917a612842188bae807b015c01e84610e8d00f601e805714621fba01ec5bf177a0b4c4bc8ead0bfa1d1c02b8365007a1fc42b98b8c85a72de456b8bbd015e181c2178a5083932f4c56b8b310b7e2ef42b785ed0bf236c45bc890512ea24bc48988eb03920cc45b181891dfe036c5f38b4b0042044c3f6866f139640520e4cb3115ae0c6c5de82d100ae08045358ab303661b745b181890776385c38382d30392105c1e783d100e62444396829c8dbb015c36e8fc4886b13843a0433196620cc42b785f91b6210d45bc433196622b5c18d80af066110d62cc8bd315ae0c6c02b8351094617f4482891305aa0df47e28899056214b447f8434920b12240828f16920317e43a348ff851a016a479c335065e2afa478d60b0b7923b65318a151839238619a8ac6916b2e943d6c72b17511e9642293128e1f0b443d6918315b51b8e5a9919916411b7694e8351056217e48c746858b5e18be036806b00d2013c025804d0b0b1c9483c457b950e01b40358069009e012c026873120f1100619a8a6e85eb225481b418d800605065e980071792238404bc003012e2f8400391c0812f02bc0018643177a193c2ae802117ce0634598805705ea17e494e8b631a860c541a78ad7162a06241ea857b173e526400193570e82025c1e28401080a1c2406c81130282133204bd35703c6470c04b84cc8af7157432782f50bf2000c02b818d26ae190c6a1834f07aa4a745b1802117ce2c541c78bbd15ae2cc42cc828503922d2c1e287411036470c06b870128b50f5623492d90b250ef671482fe85eb000c00394b8852b0124826418d8006015c1a4818d015e4d5c9d58ad70092110c8268b14831b02bc003800300ae2f845e493ab3145001e001818d000e015c6cf81130df218543898585015d08961a48579015d001e0018225031a001c17a829529290bd600182252931001e17a822500062f940038627177a0ef41ea935703a21c6c5e984770e622de21eac003171a175c85589a319a2000c5c6800317ce51741ea8572877b089438742f580062bdc0019152852b0b1432495431bd608d430984df0d0a0dea112c57b18aa5f6c329864700060bd43d281d503a2095c13188170df6538406b8378831b000c5e9818d17ce193462a865305ea02bc0e888a317c90636001818d0df251720c6c18d044a0a54057811326ae18544e1429580062202112c0032a050636422800317a608945f2818d162a1c3c69688a2831b000c112818d17c908960018057044a02ba0c6c29505a2000c0c683bd171a089436e94e0877b000c14a88450ade20d45a583bd10560d7c04983e1140a19bc33e899a877b2114157c0032929063600195430c8a227415787991016204c7c386e303520634bae8092852b000c16887e3108a001c30288070c5e2e340578be5077a2ef40018bd3052a228e3998af68c5f000c5e993570c5e08948f743bd962a2f9c5b18a6b2156268c6b983bd01551e9662a857b13cd0ef62eb83bc844b4d5c32782248e1f000c30a94948dbb4d5c32789e70f320e6c64a847120da095c06b83338e820de217ac57b1a421c6a003c003000e185419940078006001c58a82f50dba1c540e89357015e1c3c5f246dd80061be4199c33302262f92199c003000e228c58a42f580ae2bdc1998be4800f0c54001800705ea074c02b8af7116a2f9217ad41d1fae0bd2003c31500061e945f28057104a333c36e8587000d1e9600187a503a62bdc45ac33d15ad1e9640e8151062a000c45a82ed102e1c543d28880916b000c02a871b15ae141419d93bf16c51c3e00188a28af7141422c86270006191c3268bbd171a22d440b870f000e2f942eb88c10af62c52460d19305da0bcc18a80b51402207a2bdc647000619340038be5177a2e342eb8bd308b2189c16888c10af6) (ReplayFast.packedGroup 6 0xdd20b4c3e72e3e207a098c10914f60f9c036806b00d2013c025804d07a65c644998d5d215620e441b8a8b15262a8c0e4843c824b04940988aaf112205a45598725153620dc3588aa282d304940988aaf112201b40358069009e012c026810f14fe0a3c41f85b2826320bc5598555021f22141108ecf0fa206c2045c5230b29006e092843114fe0f9c1058a73011602340488a6f021e2abc1cf88931a3a006c5458a972f32207c4d58d691176044436480c10c4e368453b410f841629cc53783e7021e1c7c40f85bf2e3e177c3928a9715162a6c35a93630f32196486c410f94de10c453f83e7103a022c04689ab1ad222ec09880d9021e5c7c0b48a96826329bc046809105e22a5cb8f86c70d9204c4337862b0c6a2a3c5498a8b0ac64422178c84514de207444e844302d305a4178444394de04240988a8f0bde35c499c9312886310c441a8aae886312042188cdd0766110a240c8930249110e1058a730e562a9c1588d8f182910c641d8ab310fa214c3958aa70e4a1e5454d43d983a60bb440b8d8918250eee4208a7e86571ad400d879b19b90bc64178ab28547047403341c1952e19c4ae74131821229ec1f3808b011a0eea084c06d00d601a4027804b009a41e408481258e562a9a084c06900d60134036804b009e41e40928a8305e229dc1f38109103e26b445c95fb06562abc1be81c111222fec21e410987b216fc0e0812515060bc41f3820b14e6022c0468a6f0bbe179c5458a870ab61b9c34b809303ee0a8c53f82c507de04c41898ab301b210c449988ef021202d42b884a0886329dcafd832b06fa2abc31686d0854707040928a8305e229dc1f3837f2bf624cc48b883505ae2abc05a86d083832a5cb8f812515060bc453b83e7011e022c046881f086226ac4d6866f0a5a35a445d88b9151e5d4cafd84150656189c1be837f078a2abc53f82c506ea442c537810f022203640608a8b0ab616542c88857103616f425681c0824b0494547844305462a5c296843187ce440a151c06900d60134036804b009e082c53984810af641e41a284310b0a2a9c158889d1b221ad42fe82a2888704941ecca8f0ba629ba092c499152e5c7c1058a73068a0f9c045808d07b22abc41a881f14fe26ac69a8d6901b204921ecc499152e0f9c40f89ab07b2110a24cc06900d60134036804b009e082c539834520f217c455785fd09320b142aac83514fd12661058a731be21a94186830b01e203cc0fb9175012612642aa85b48bfb12041058a7307d20f94559872b154e20dc158889d1f0e1e0c55145f180d201ac026806d0096013c83c85858902082c53984310e622a9c54387950d691206026804f00d201ac036804b0d090f664498a6f117635a41788a7707ce022c04680910bca044436380c10cde2a2c48e985707b10bc6178820b14e60f9c045808d14de120454b862f153660cc05a81111ad226ac23090ab151514b6338867b100d1206036806b00d2013c025804d0d0a14b424082bd041629cc1a0806d00d601a4027804b009a074cc3e89dd2582437c83c81f722ea16dc2aac5ef0e622a1a296c481151629bc178820b14e60f9c045808d151e18bc54d9833016a04446b489ab250112061058a7300da01ac034804f0096013423085850b5d11861a0857885e30af41058a7306820f9c045808d0b7e29bc2f285df0bce174c54b8a8b150e2a3c9b186970dce024c69393d703ee0f141f28cdb15060364b8c893311de042405a88b70da20bc499b82ee87cf0f9c541833b14dd10060e983bc87cf110c1f3840114ed0f9e24083e708c2082c1d68a7287cf2acc1058a73062a1184537832914f60f9c250c82f155d10f639285ae87cf0ac495583af1126365c21e83e727dd1186230848194f60ca4537446194de0cd419d8a771506110c1058a7300da01ac034804f00960134158889d20f21c9454d81d31b2251fa221caa708631cac54f43bd857a0ebca3e420b80d201ac026806d0096013c83c820b0e662aaa0b4caab0bce174c2ef8a87151e2a2c2a78cfd0d2a627c64f97ef02d21202105c06900d60134036804b009e41e41058aaf00420ef2217c08b011a2a2c31485d90cc50f0631486c8841701a4035804d00da012c027907904160ef63978aa686570e3cafd420b84162a0c034806b009a01b4025804f20f20cac53b83c1085e01a4035804d00da012c0279079011602349d9919914de62ac5478a7b01c6079c1de43c191320f049d98a6f151e171c6548a8a878301a4035804d00da012c027842f20f10cae034806b009a01b4025804f20f2082c541832b14f610bc04680910c764ecc8878a9714de2a3c559867b03490cae10591991505082e105833714dd082e1958a7700d201ac026806d0096013c83c8201041657ecb8c837d07060f1453f82bf078229ec1e98ab30d9e007c43f887110de3e145d843c1857e38ec96a819f03f6021414187a284170cac53b806900d60134036804b009e41e4047808b126624dc48588bb0e6a1ca45438a9b0f020f047888ab30862343c0d98a7b03ce082a218c06900d60134036804b009e33ec41b85b287832a5c422808d012216fc1e085f90d92000c351432b80d201ac026806d0096013c83c832b0e5216ba195c83115460e3c19595fb1266245c7a58cfa885f1cd4543440b88d216321ecca930cea2aca1e0c5bf152e))) (q (q (ReplayFast.packedGroup 6 0x296a086c08d148e17bc3c186f9070234b45218a2f0bbe04320d8c035034a28cc01982ff006e00d43928a531246249c4c389ad1aca207c52d87310bae1e0c37c8a3f1b2a290a0d2c1c9144e023452381b1145e1c940868a530b7e17942f385df149e28fc5219363024a1b9c4b1838125e61a5c1ea8a67102e1bf404980f128120fbc7f5410d866a00d40188033006e1c946f98a53135226ac4c38d690e5635940868a5f14b6030437c8783148636540d241b186de06c43958725103e297c529833b02d228ea0d8c9ab1ad21cac52f8373067628ec0b481b086e700c40198725021a32d4529436f8bbe290c23081b082d3074c1a582b1044603dc1ec804881ef0d2c0e982b104464efc3cb871b08ea0122048c0f7012228bc0b48a630e561cc4399872514be28fc5158a5303a60d2c1ec87b9277d03de0488a2f02d2298c07b8a670e4a294c39587310e66297c51f8a2b117e1e5444881d3102e437438d8a4f31a2290c22c847510ae175c31388c083ef1bec77d40f782d2298c39280f714a60dcc519836f02d221144508091145e0af40468a4702d2298c3988733147e28ac2f781d30682129486f89dd258207dc8ba85b686e70dbc521816914c628ec01a803301ee29ac1e98ce7124e26b473e8a2686df05a45318a3b012228bc0468a4700664d8c1b9872514a60dbc4d08c39077628cc7078a372ce21cc42918a3f077f17ac8a143bb82d2298c3928a53012228bc23081c886e728ec531833b144d0dbe0488a2f02d2298c0469363103e1cc42df8a3f25e6070623b85230b2502460b48a63012229ac0018a4b0e56297c43c8368819b1cac52f4091838228ec0488a5f112603320e0c1c1149e024452f8891019902460b48090838300dc01a816914c60cbc3928a53080e216c35b88a103821f9c48f8923124e35cc4c389ad1aca20e48558a5b1496290c32684248383101c42d81690d6e2294531872514a602341b78a4326c6070452d89f91e0611c405c41c182d2298c01a80371aca261c4d481c086df05a4531832f006642ac4d58d69197a289a0e4c733145505a60e48a5306de0eec1b981c914a6008444c8897149e28ec5338a6b011a291c01987270e5228fc5158ea30692289c519818907a605a21ddc1c914a602345238a2f0e4e1ca451f98b914550dce0e48a5310fe0dbe3918a5e85e3312c11e83be83930724515836f019a0724515802105e10dbe535887f05e31cbc52f41c9811a291c1b28a67039220bc53541c9811a291c1b28a6701ef000c4198a4a80230e141a781d30af2004486f408d811a292c0e48a6b05e203dc43b836881ef02345258033006e0bc407b85a512d2249c46b896119a20724535801f149e00c441185bf06de28ac397873514be28fc9cf8a271486479c3f48a2f221e28ea1b7c825062a4a3c3f342f194c6023452582f106d320cc53342f18e4a294c3998a2b0e6228fc3958a5f039229ac2cc8035006e21e43ca88510416290c2e2836912ca261c39087af10da417c437880b18621484356422183a6002438d420ba1ba074477841c9811a20e452540f78d0619c401e801f149d02360468a6301ee293c2e5800314d600dc019867b0b4623544d5872514a600d44b289871aca296c30a86f90e6628ac6968a2f0383439c51341a58e6228fa07bc08d14c6000c5358599006a00cc01b80f714be1cc451f81c1148617141b492970e661c944b28a2b14a6261c6b28a5b0c2a1be435a8d2d034907060468a630e6228fc8b281b18e4a294a0d2ca3b065e28ba07bc08d01231cac531408d815e157404685f70c86024452f87230e5a294c86c8a3e812326e4057408d800629ac0468965130e024452f8021019b20bc5334091806a00dc3da8720811b000c5358a4f0cf600cc01b85a30b9a289a036c9cd023e0842035cfad10822eb2034c3f706ea0dcc0278f5101ee1bfc08c8c2b0eca214c43b87cb046a01a48808bf080d330ac03386ff0a0a016e3898bf0809f08f411a80f70232135c033404d8f0a224c02d804f009a214a02dc89300421ac45e2404f80424752026ccdd11261e14010854b009a2f145e78729246e2bca026c6f925e9012e5d480211755006e025801b155e20bc403404b8442006e53781c9151e006c555809115260234089805b111a2a5c0668a83100e0084553806900d60134036804b009e41e41058a73262e29ec9d581b0812302340e48a8f00d201ac026806d0096013c83c801b155629bc41c8ab3003e21dc54b8ca90b9a2a1c2af81c0811b29bc00d8aab06de2a0c44780af15260724547820b14e6023404882f1152e14b40d283c085e3006c1788aaa86df006c55580af15260dbc53b802f07750f069478a7a86df29bc00d8aab015e2a4c196842f152e0bc600f883915650726034806b009a01b4025804f20f2006c555820b14e60bc4557802106ca0722178c82f06dd08864198aae839316bc3918aa683631cb45434169862e1c22098c39f12ad04962f5847713ea3ec200dc01b0af504267bd8862811f0b6c2ca847908e2464c298401b953e049454b816900362a0c0928a970262201c0848a7b07ce023c036806b00d2013c046804b009a26ac4d688bb11721054afd83c5078e0df453f81c9151606c421e41c9811a02442eb83c08363082c53989f51aae06c42df85eb03822a3a0d8c47725e6164c40b86fb0146) (ReplayFast.packedGroup 6 0x230a03cc039111a2e3c5d09317158d00e640e803900f1033629f803c80f34c4c03c8112812b06f4b2a875510d901e600f83890df22e9404a8079251e309457380cd0a7a1f2c07a40cd84f627b42014079812a2e9400f8ba107122d4c8288bad0df22c8430b80cd1a0e2ab43eb87cb16d21a7c03c8ba910e212cc0de83c50d460e0c53e8ac68c2f2e3c00f8ba107122d4c8288bad0c2e21b443887d50c860fdc0de8285158d185e04a8ba5003e41445d686f90cde14f43e58ba9193a2e3c5d0838916a632a45be8ac7204e251229ec86f0c2e1d921c4cd1f15ce0e246368b68871314f468f8ae7103a32a46838ac7171e443c4a98b0516421c3c1c488f900950e265be801f17422eb43518edb24160e2433787c5037914f6203881d0f2e2ea40258ca50dc62c143c491770a791e2640e87888f2f2e9468f81828f132e945b48bab1a3e1cd4573453d974232a46838b7d0d462b1c5c7901524150c0e29e830288072ac4436840310e10c0e18193208073012c5d5811300724144260c4c1174500e6089801f00721ffa3c3ceff16091e0e3958baa8f034c245d545ad8b5a1d023bdc0850102155a390c7210006394a390c87d19562fc238fc151076e0bba1fed24507fa3c62384ccdd18591c1e4a38c3c8dcb3b9437287888807100c3ea83d686170b1c18546eb817203c4005451f88ee1314264851f257a47d497944039fb2100a266c477226247d44fa804681c30294010994501c112ce25984cc8dd3197c778884d1dad082e330820a824b453c092820b9a42082a373c5eb0dd1084e10980c68dbb185485d46ad838a54d2342c3f32116361a341c07b0b21198e42b82691de114d629a8b988cb355a4bb146438aae024ca9988708c77165c2c98ef12fb6031a31ac65f0f3611ccb8a430788f20c1a317c07312220a7210ac4770a12140410a90dc81a3208c44b8f1101a10f5e1fc83d68c5b074c86e462b85121c62303c6f91b2917f60bb8ddc8be3093c1cb45ef8e021daa2efcefb207e0c4c1a081fa8b972c149468b3a8b87082c18f45b3810a0d141f28c52863f27d418f43c3858a0f0c04943078f2e1c6a0efcacd0ba62e520d7cacb0ba62e4a062c0030102049c0d780190b66031415f805302f20c1c6f040c58b6606bc00c81270aba170c3268113222637840ef84d5018a172c9b9879d10ad170e15785b3835e15744c884e10dfe444c9ab82352aca099c90243c387e2014a183c64d2929086e11a968083c7049c04091c306ea014c08d83c2835f049c0f18de10c9a16cc00181af105a20bc26541af824e078c6f0864d2db2000c3a091c307c206bc42e83f102ea157401e8fd50422161c41780d083c706bc3a0855d02f205dc0f185e7222506be2ae87410106086c0bc812706f60c1c0d7881a8b6715742d985df0b85179e093837523861364b1b811b00cd177e2ef805d1882596411a93568bbf11c437d80190b66049c0408053057e279cb6c85cb803202042ae93570482444c2ca920509aa4dcc0a793770785170e6ab8777060d16ce09381792db215742e185b3024e05e4b6c81750aba546c238805d0e8241b410845c3824e05e46f096d90aba162c2d9c08313ce407437d821a8b5f56dc67c45a5939a035c31145a397722e6ca2b867100062eaa2c2c55d0a8d0b8e5d082e316a515ee7818bd8869b0d343c745798f922e422afc96b17290dc61c683708aab197c7788cdd20c914fe4178bac8a6320e401e452d978600845e34293884a0eea00dc01b11d9037600d8292806300c400d80dc82ff00c40bf45218062006c46c44fd8036396226bc03100363b4a250c0311c8d0e5e00d8396804700c400d80228933006c49644818036421a23ac031003642ba22ec0311165110e018801b08b910f60189140886300c400d8c1a885f00c400d88d2884b006c01888ce883700c400d88b087cf00c400d88ca80e700c400d807287b3006c45743d5803623221e0c01b11590eee00d88c4875b006c60f43818f9a3fc21b9c82f00790dbe24485c311a10da6a938bd086170c3c29f830a86031bac5cf42ff874a47242a041b18eda149c27e41a580060ebc43e8820817b0d2c1ec406b80d602f2019c887094e00ca087c8a90f550436086910515c9043694090ff15c5024641787f4811b18a42eb8cde806f2b6c3998b26806b189c49e4033afde024a018ca57011a291c01b80911d52290c01a80310066341c4128823147e0c542df8735144e28ac9478e4914663b0451740cd90de21b4a4b869e806f289c53180cd021a29ac04881a5036228ec0878037149d043e01880330bca062479c881e806f02345238a63021a29ac066934d14c6043453580cd0006292c0468a47078a00dc51983fb07f21a7c0498c8306d100de53181b10122043453580cd034a00d401982f70602249c4d68037149e17947b040378066298c048810d14d603340d280350602248c4c3808d148e00dc34a810f146e20d4533925503931ebc39041b18122043453580cd011a291c0d881c9094e28220e4c10f146e106c41a8a66836302440868a6b019a069401a8033149e17943998a2b036228cc938881e836304345358091019a023452383450f0e1a7c48e87c514ce20d451b41a586520cd419d833d146628bc51d8a2b18520eb2086c0cd034a28cc51383290362293c0e4872514a61cc451f810d106e)) (q (ReplayFast.packedGroup 6 0x2a02088c4252e21010e5ef913d008300445f38041015e4c2a020c04116ee2f4402189b92961010e099811100222f9c24580e30086157409a82c513f251da09ac0112931010e008800d01c604cc22d811109162b545ce804116ee2eec2e48b6117ce04d42308343057a129457a800b066e010c06c8260826b00445f38111026620ec5a480e3091620dc5ec86f902c61ec2099cbd10082650c651985e8223044457a804106d10446088863f177601045bb801119462b545b085e302660d246888b8b015e1a8c3f58c371b0225e45898ead0b8104ce00880d10bda0a7a088cbdf0082652a071c0110e8d01060088747008217cc2ad8e1102250106008804101c60d1c6a1874681c7010400880e329f217ec1a493b10222208a071cb6100822b545ce801117ce2eeca37845b0b9a038c2fc80af171616841638d8112f22c4c75688050ae620dc22c857a81c70044a378bbb16c2010456a8b9d1052343c9d88b130a3e02bc5c582c7247101060088041120201168bc86b31ada0d32020c01109161d1c8b293128023000c00f8bbb002201040998b2f008a04d45ce82c701c63b8456a80d316c1038e5e88133165e2bd411180e2858f189c35182b58bf21332022c1330082004400f80031a0e3a8c2f98883008a156c23b92f321b201e42c982150a460d4a022c0410022341c4418b6110fe2f7c099801f056a0e1456a845b008a2c4a15ac0111a0e088e43f860e82670104008801f1776000c006895315aa2d8422d822317be0ad4751831506924ec41a18af5162611f43518b8b0bb236048f380c10cde257409988d711720b1c085939320b203641e2837d06fe0c4c7af8b48856b004402082b50bf24eac1c1c0470a3d0ad600f8bbb00822b545ce85cd000604d44a9845b16c21a8c5c585a11b0225e45898ead122a0d0c15e84190b3e61f405a80d93066002a111c95316c2004456a801f1776000c43f939f1a0e1afc3518b8b026a3604589404197a22f1c008801f1776000c56a82230be617e409a8b9d0d462e2c0208b2f12a62d846c08b131a5e0d0c43f87231275088e5e38bd11e222a22020c01f1776000c00682c3241601045b041e78bfe0c32071c0030022007c0f38823104a16fc2f98315026a2e7456a80e31f8d08060cf81fa80232ddc7388011097901068878b128023080456a80411716007c00186a31dc22d845dd800d17a2004458991e712ba3344678897713fe154c3678b2f037a0dfc7854201800601045c58b77003e2eec2ea86a3026a2e74ac18961122a33444bc8e9917be257cbf840418006003415a8b9d003e04d45dd8b7715aa178c7708b612b0624544bc8201251e2cbc0208b49044620f45ec42b594ea3aa2100c01f1776000c006887f056a2f7a022c32d0402128c00f8bbb000600343518b8b0bb2360406091e7026a19cc33b841f12ba3a8c02288b9069222f4597820908490d9637d85652ce10d3e37d8c6085830b0472f43058a6a2eda17ac83b00790bc6419800c85c71574326803f0242477c21a8584850b347411f412ba72a347411f812a84fb40bc1ff420f841e08fe67982f5272a1be43c590bd0e2611e42388cdd085614a488082571de1083e9ca8bf083b3212c32b814f04ce019c25885030dda05b4283858d018e4f8c9718e1e835f06bc39b89ea830719846c740cd8cbe3bc4326937326c21ea204ac65f1de21934119884e809720542c84027804e4c4a01cc70105e100360068ae700722e8c3948ba4801b20740258095001a1a8c00f80cc812b00e45d1818301290386372925e812b32a4347400d801a2df40c18ca916d200e45d180e1001a2df40c18ac70042328c9478bad1d52208c5a98b21171e17dc1718ba1050a025433780d28307060c010887f019901e62ad85ed24be3ec4334400d801a2b1a025c0790095060e5d4807980721302006cba5103a00345d6804b0072083a006c00d160a00e45d187a512be420a006c00d0b8e17645c78ba1003e484c066400d818200e45d1881d001a2da48528079175a1ce402540e18e722ea2006c0e1175a28c40708bad01820b4401c8ba316a60cb46fc895512ba334461c88d719e222e44bb89df03062e3c0068b21251e21dc446901514c1003619680c1001a3c842048f0a83072d4c196881d009627f49098c8b1d462e8425b834903122c8438182090d920dc421e40e1818215d403cc95d1d5a33c44dd807919462d4c417838f007a3c2c2a98b2080f300e45d18ba90ef220bc4f9803d1dc22d4a01cc03900f22d4c441888f262501e603c803d00720384573887f120503860ec8b0503062da403c803d007221fc2038ccf069e074c365987d01c212ec38b86f90225076601c8079007a007c5d08877175a101c0ec830516f9076601c8079007a21dc035811305a20764111c6f9047e1c5438981c708e21d0421d41d98f9e031c11f898a830700e403c803d10fe2aa2088c78f0bf211dc28f84c90dc2497a07aca411eb503860e9834f043e088c13e8d131c764e3203cd31100f200bc80b4079903a012c42d807906ca2b9c2b3836501c21e3a03ccba5160a20740258183103a012c5c7885b0072223480a8ba10042101c382820100f22c841a48d9f158e03d44bc89c50d5e076480b8b7d078a0b1481d916081eb2b1c19681890b7e3ab447789150e5a378c5be878d2472478408886332366) (q (ReplayFast.packedGroup 6 0x1e6c6c78cdd0cba063c21c86f308df0a3421ac1790a5e024a15ac00d175610d45b486b50569112e1588d90886b00342508baa8687112c5d483430547009c5d6404f847608d4027809309a613741514343886a2254237844b175200345d5854f16d20d0c820449987be273a237c81108b7112c5d44435801a2eac45a82b104d910ae0068731175505a60068bab056a112c5d4800d17562e940b48352868f031c692804481ef09b40068bab01ee10ac59040f7868e08545d1800d175603dc1808b5281ef074caf7800d175603dc45a442b86522b1a1a3c00d175623845824303974a0a760068303175509b61a88ae6840721e43ca8e37249214149b940e581ca126207fc3d10861036e37c85a6815321ec0ee80a8813b112c1ad827d17520d6c04e866f086a2e8434a845b171d02765d4837f06b600345d5832f01b610ac59083c708de268c4d089ad051e0d1c6b98c391172381c16b8c0f1c1e0934207826d0406027407f829c88df05f40068bab065e11ba215c43b085511be40f85bf08de2e8444286f50a9e2da4250c731174911be35e843481b70dfc1ad800d1756116c06d8b7d24b22b1a06dcb8f06b600345d5936309422e8421a866f08de26b441a88b9175a036c21d8b2089432214245c5e90d2a33f423eca710b69116e0068bab065e0a3c40f85d3158d112e0068780851f2cec4d18835175a26b445c89a1187235cc1bf800d17560cbc3f1844b0cde09f421d828f16422e945d083c7068e07b43998679049a18bc207428f967620d45d68891051e20fc5d3444b967620d45d6843510762e845d78891051e222a21acb3b08b6112c41a8bad107610d45d7445b801a2eac2cc845b08df439c56341fd83fa2e8a22dc00d17562cec1bf832f0fc6268c4d089ad1ae620d461c88b91c0e0b5c5d6883b212a2ebc21a8b21078e303c707824d081e447c101826d013a0a76075829d121a23a2225c00d17560dfc1688b21078e0c8c2038b8f0922268c4d089ad1ae630e445c8e07181e103c0d981e104060a447d08ae6886b2cec43c87e3001a2eac4fe80590876109c34f8fa317422e3c5d2844b160a0cbc1bf8491134626ac4d684351ae622ec45c8489091e381c16b813d158e062488f8e1722220f24250444b90f2109c5d0800d17564e3c313843d9af62b1a21dd1ed19060f5a21ac00d175626840829421171d10ae41a8bac86d30fcc16287d1176217fc0b9836886e706245634027804e3eb21a9c72517450d46006907086071cc45b4430186762b1a171c21517450ad68378ae6842b00345d581fd8e4a2e920f9c00d0f0507065d1800317910386165953c81a3442c4238378814b19bc716901480f31bf46b34047818e16342c884730196019a022c0c70d0500be038864d005e1d044134043898e023c2c485230e31007e0018b21003e20f459440419652000c41e8b2080570e246ef401f803e2cb4593802b0e622c6a015cb270056007c59686f9089900ae0018b2100562c9400f8725165900ae6ca878b10662cba00fc02b15b62c9c0688041164e00ac56d8043003e1f940238d430bf211dc022851f098a0d4c2ad84950382507a00fc0410056011c00f8079163617e423b939f0ac101e6593802b32a5010e0108b2b164e00accac404180562c9c56d8b1d00862cbc010872f165500be32682e310965962015c02b01c62c8a015c02f164e00ac1a88ca31a8664ba015c02b0c4e00bc03c8041056a0294597842b06e5029631382b50875010655d8079163e173435b844b163206245938b1b008200841818b2a80f300ac31386b7005e0294070802f0ab617b45978d4306e6000c21590d908ee085403c402b805601060488b2e80572aec01780a5163e173435b844b00422cac5938041163200ac0c486cb06062c6a020c02f00422cac1a88d430ebd00ae57c8abb005e029458f85cd0d6e112c0108b2713ca2c6423781890d8a25e44ba8917122a331c0fe859f0b3a32a42fc848f091a21dc59887f31c0a42cc00681f30062451c59280b5005500be55d8b1d015e010c5908b2f00822c8c4da843d163210d458d802f15f2360433a8c8b089500be21a8b1b163a02bc0218041087a2c8c55d85d9165e333c724802f0be621dc80b844b060110d658e80af008601044da843d16322cbc0108b2b16462aec21a816710ee25e47248ead303910f658e804314622cba21dc0211b8510d659880af0ef910ae0218b1d273e370a07ccbe3165e03e456a441f989236721ffc38907fd10661eb8403acb6320a1ffcb47000621045d54389a6d64da21c2c3f707ea024c3e887851906149c3b4836110a50da69e292d306250d362538ecf01261a7c3b942ff874a0afc2a082ff2a6e051c0d0885e84975be412541ed83da0f3c17d4349878220cc4fe4347935a22e44d08c3907a204e42084027908a4c4c7ef88850f96009a1a1c7950e7a2e8a071c0e300810bc62ca80b50dad0b1e2f5944a853f20dc577413382661da2130c09d05f9088e049869311b904d605782f081c7007c1b940d18e522c92021c04300060bc2021c8450ade1d1a020c041002217440894041837a007c17a401181c6004402080430bf226c406840118082010c5bb80110bda03442f686b280232f44c2e80410086004465180d10bee122a099c4df012501060208bc717a204cc2fc8a8c826701045e38bd11b3e) (ReplayFast.packedGroup 6 0x2eb40478ef105b62e8c0068bab01c209f474981cf204103860068bab001e2eb404782db051d023e0078bad011e24f413e941508b5023e22d800f175a50543c28c64804b165404784790e225c4a007cba5108a4c4c7ef800d175606c40078fad108a4c4c7ef800d1756009c5d0813116a600941fb84b90cde10f2007cba51f5a057c5828fdf108a009c0068bab0d46003c0b44025974a00345d587ad004a2df4007825281370f044a8402581360094049409b82622d4c0138ba101ee00345d590ab135622ec4d18d1919a2175c66f8fad02be2c1415f884526263f7c4fe823b07ea12dc6d1887520122e8c37f866f0efe409404d813d1af6237c1ea4025801a2eac0138ba10bae04c45a980f72156268c6688573135622ec4d081051a32337c3f18ba5108a4c4c7d6850d01c22e3c1228b21279e19bc360932109e646cc6fa877f004909160988b53004e2e8407b800d175642ac4d588bb0bae4be44d08c390fc62e940af8b051fbe07b43998ae704a62054130824517450986212894f086204c45a98027174203dc0068bab215626ac45d89a31a3233442eb8e5b0efe409419881870691094e5d2815f160a3f7c7d6800d175605a673c835281c3009c5d080f7001a2eac85589a11872268c6688ba502be2c1442293131fbe3eb435393cf27b22c841e280e105fa1a9406c8e790b7a2e8c24b8e5b16d1057e013884502d21a8c313813116a60e3c07b800d1756057c40f89a31ae60b5c05a8ba5001a2eac39883510e4a2da4573831f174505a612981690605094e0068bab108a4c4c7ef87cb116905a60988b53071e03dc0068bab004e2e840af8cf9103e268c68c89f304a61dbc6b982d7135a22e44d08c3919a20b4442293131f5a27f40b48343078a0fcc1fb93f706e2103c7cf8b21152a0604137922304c214344ea8443084a236a1a1c2d102622d4c0068bab004e03dc0af881f134634644f9876f02d221149898fdf06862e3c34f84b886873f7c0988b53001a2eac0138ba101ee057c40f89a31a3227cc251838f19f2094c6b982d7135622ec4d08105108a4c4c25c886f0cde229c360859d0fc613c47994169908a4c4c7ef8fad026205a2192c7011c010b760138ba1001a2eac2f08b690bae2df47d1835105b90bde0068bab02622d4c1978027174242ac248881f16fa2e3c2f0835116d20b76573812503f90b26041980e8117205416d847901150ad65d789a508b50a8e43c88b4853b0d94b05416183020584208400f801e031a147d41500fd0a16a0a859a84eb1bec192402b90f200aa0f9c7cb10f20e144374169810a08ec1fa8cb70ed21d9c5f48e6082632e940f98bad02d209d41f18baf106e2e9c098845a84eb00345d587ad03e62eb413a8169004e31c4449839f0a8238744ab8d6f2cd22e0213dc893073e0f8c8f6886f176242443fd8f6482d300345d58353053a05a40f98bad10fa00345d5872b0e662ea45738795056238dc6c98cdc82d309d40f98bad02d22cec0068bab004e04542158b690fb21cac5d488930f2a0ac463892910cda364c1468cdd00ce1efc42c427790fa15540b2427583e62eb40068bab0e5634745d441f3908a01ac422931303e609d417b800d004e2eac07b8ba900663e8c40f89a1020a2e3c1f18831174e0aa433787710b3d09d65d48033110e101c0138b2110d609d413d874f06d108e638086ff0ec6149c29288f111e900ce44380330d3e1f4c91e4033910e48fc01941ad875e255a0a2c6a5047a1c72007c00f02ba003c5d38c8d001a2eac0a28b531a3a01fc0b285830afa160431d416590fa32c20a2c14508b5033633080cc828b00345d5814526c6505443c8b051bbe0e241474145801a2eac01393631742116ca0a8d1d160a12445a9400f82ca06b411c8123001a2eac0a28cf316a62114007809d167608f4a51936904ee01fa11cc145035a33cc5a9870100323f44582809d05ba2cea0d6c15f028a003c5d2800d175603dc070881e82bf009c5d0800d02be2eaa070c9a11872268c6b98bad01ee00345d583c50e0201ac1f983e316422d4c39982fb15ce078407081b3038a1e1a0a2d313028a1c0400c82dd174a00345d5872517461e2c4c54145974a00345d58b3b035a0d4a007cba5001a2eac1a9800f174a051411c8b3b050a059204ac78b01290a160068bab013a2d4c15487ac847305145d2800d175640240d8c7cb0f5905163808019035a2cec8048f512c6e051403b90cd06863f6423c8f02835b20d45d68163035a025604a81cd2e2611e410241ad906a2eb4582809d050a2d4a0b2cb05174a00345d583510e4a0b2457380791745003e0078f512c6e05cc0a28076801f003c5d284a10f96405c5d7400f8e0200640d881ad0342402459d800f0a4e1d940b2886f00d6206c6798c2b10962d4c9bd82a282cb009c0b2400f8e0200640d881ad004e003c0b2d2df0d55003e8048b3b0e0200640d881a7035a08e45d2800f02ee0c4c590866f004e00345d5869f171e3e8c0358cf316a639ac5634027801a2eac984802682c305840b28ccc8547027458240279752009c5828dd90545009e5d48027175a0ad42588b52804f009c5d44047818e102c0234045818e102c02244b784761be46d144b39a7263bc74944b1813a494c59d44a583a601fa250c1f317510d0eb858528856b116c1a182b50546063e3fc87fb113a))))) (q (q (q (ReplayFast.packedGroup 6 0x46a0afc9cd000652640b4817b0c4e2e2c00194990dfe138450981b10932057c0e4867d037a2e720e4c23b2b721424b40415f800652640bd81b10932284c0af837b047619f20dec01117c60afc162874116262cbc509831d0cde05243a884830535057e008817b139a2e745c5800329322f8c10886ff09c2284c33781b109320dd461388ab02be115c46a84831356046c0a441b194261bfc001813f0d1a401c30a97428343000c07cc01117162f8c5ce80b524ae33444d197d92932337c08d8ad501f20cec5b083dd184d046e0088be31626414c18e8c3f165e046c748417b80222734001949917c6188c26c84e10e8208442a380b506fa4ddc93d8b6116260cbca1541698e8208420afc9cd0cde182c2ce8483149a16b4108413f97ce51e4989835f178e0044a688be282370044a4c931302361f3409f809317c62f441af849e823700445e882c517c602041f880c5024e28145c583752c6e470c337869102ee19f44e68fa30bce046c5ce91131f06019c282850102be05242ce831512ca0c4481f898703c207243b2415f8022120c11396d0827f08ec1f78f0e827b609457e4135875e044e16d8854821f21b4be4869e804f000c01340f785762d5a071cc131e8a12542fe8ca0816f05ec6484011802206f417a8011037a000c4208026815f0684139402f96a21d5c55f4021956e1d5c57240118226038c0108011005e04d2010c02f004202dc0878864804300bc05780f710ee211482880208217205c085410f815e002c43b853081431424050402f805e002c09e810f10ee01c209ec02f01ed04ee6488c62807b157424c831909be192c9ab862526ee08d42378379102e5ff2017c003007a15747ea802f105e0042010c011004239343db852c826349ec1b1410f90660042085c6ff0eb204741bc40f78a62002a070c521062e105c104838b052502fe0de8b46813b148c0124047807a2f92007cef1008d002e0078bad05ba002a006c1b30409002e0138c6502622d4c0068bab00162c1410a8ba3001e2eb417b89a31ae60cbc04e837d217e0b5204ec02718ca04c45a9800b160a027459d8215174602fc11a800f175a1e2c37c82f71346334488086271de231cc5be40bf801e2eb40138c650f161be4400408f871a0dc416b8861027901fe1568268804f00345d581fd174a009c0078bad00162c1417b89a31ae604c45a9800d1756027459d832f0f5a01f64d2820306fa3de2013c00f175a00345d587950f59002e136800b001a2eac013983303f9009e59080bf00fa002c0068bab004e023c0078bad05a204c45a983c5078e0f3c1e885cb16760afc1d28e9303a6038403f887905fe4da2070cb3b10b6003c5d6874f00d208ec4218a950a1a10c205fc00d1756023c5be813116a6009c5d08b21128626b445c8323017e0df40af40bf80fa216c0078bad164202fc15a8ba3111622a443c9082817f00345d5808f16fa04c45a980271742250c4d688b913463344191800b0bae003c5d682d113fa0d6c74981d3158e2e8c0c49025082210541278397027604fc66f407d801600345d580271742023c5be85d7001e2eb40988b5313fa2ebc13e8c65021e0afc1d28e93114a0bbc3f18785062a24f48558627134626ac4d68cdf19a222ec45c807d0e0609b40e98ac71746062405f8d7b1cb640943648411082a19fc127809a80fb00345d580271742023c5be85d7001e2eb413e8c6502622ebc08788a50f0a24f43138b5300160e9415f82ef062a42ac4d18cd10ae626b445c89ab1176337c81782d113fa0d045738ac7031202fc6bd86c910c213b48ae85f10821002e0068bab004e2e840478b7d0bae003c5d6813116a602d40058baf04fa319408782bf114a1e1449e862702a2337c33283150672141457390c705c5002e0b48131001e2eb405a80e10c4e00345d580271742023c5be85d716a6002c5908943134633442bb845901ee042c5d181ab10aa21e403e41ab874a464c3c8888a82d3023c5be80b5001a2eac0138ba102622d4c0058b211286003c5d680e10c4e26b445c8323127a215c59d837d078e057e1b984108217042c49e885711160a24102410b9a421e2c1db814311160afc64291bc81ef02d40068bab01c2189c0078bad01ee0b9c151885481ef206407b80b5011e04c40708627001e2eb408583a505122772085c00f175a00345d5885505da21e425240f7801a2eac0058b21016a0384313800f175a2b9c07b885510f2441a07bc00d1756023c5be813116a6009c5d08943135a22e40078bad06fa0e9459d888b14aa22a443c8ba8801702d40708627001a2eac0138ba1011e2df42eb800f175a04c45a982bd158e0cec0c48e7d135635a408580d902d2206c07b8ae702be0af418792e1001503de1a08cdb01ee07d422980a682d302d40988b53001a2eac563833b004e2e840c4808f16fa175c73e89ab1ad2042c06c89ad11720af40708627001e2eb40b4834119b60c340fa83c507e61044445837d007e1bfc5fc4169816a04c45a9800d17562b1c19d8027174206240478b7d0bae39f44d58d69021603640708627001e2eb457381ab02bf0b9c42a8879120503de15e8cdb22de0c341f9846711161f549dc40e1801a2eac0138ba1011e2df42eb813116a60c0466f408f801e2eb404782db050a03840078bad011e3bc413e8c65064e08d462840e1801e) (ReplayFast.packedGroup 6 0x35e4058878503e61f2c00181530772097c12c8403265e1bfc6ea935881631e1443c81f30f9636f442992452326025e43784fb2605024600881df179d01b600893a7165a104c5af406b8022428c5ba405d8df6112438c403d9b0e63bc1604013802239da003c007055e0572003c011000e002c989883317c6004c3e58e9080270044003800b10662f8c00995a280731d9c0278764802700440098039000e002c4198be300d64c4c37c87670eca08ec02e8b61007a4f3c597832300da1a9462388751cf2024c1e28b130a4a13bc2de85bf01b2207c61d899480db0044003803900261be43b2806b00ba00f40058833173a01b4223874108b22d845f19313279e2cbc19189f9018e2f4406497d90e664a0457a89a319a234b4ad4406d802637da02ec03d0022001c0058833262601ac1f18be305523a4201ec00700261be43b285271fa61c4a009c007001620cc009403b8836266201cc007001620cc03583250027058c0088007001620cc265400780065264003812700261d0406b823d0e0200e43b68da3064a316426f84992ac6101201cc0110006526400381270f9a00e441788808073001c00194990026035c3a08127024203ec01c805d0b52186c01d4039800e000ca4c81270f9a522c01c403b8e025ce48708067012636e47fa40398022259a009c0032932001c302811b002602ac00880032932001c08d8121105e2f8c07d96591f06522a009cbc7105e0702003c0030072004c41780470ad2138400386228073004400194990e82031401c87f706ea0de45088235139a151caa19357007a024c6948beb007601b201ec9cd02f205d43129737042100ee00194990e8200e450889cd0a8e20bc0a04039802203140019499007620bc04b803d074249ec1d184d90072169402a95430a0222844048880807b000ca4c80c5007620bc023803d044a0c9201ec0032932031401d882f012e2fa401e8741016218f418c8091025a024c0bc817703c5024618c863d139a000c4178b1516c6011c1be87410c0a024407c8067029e084406c8177012608ec1bd83c5132a247c6b982d503661d3436e81c081f3000c4178047046a099c0d48766816300ec417818c812f000c04b403d800600ec4178047007a025caf9403d800600ec417804729320e640af8b62807700445f1803d16c200ec19d8ad480770044001803d17c60314a4c874100760e8493d83a309b24c7c01c85a517162734313813f0c4a01b466f8177098500f6062800329320e6c9bb84d918f6169409f803c8077031400194990e8202c409680f9139a00ec108814f095210a41b083f1026500ee00880032932031407c812d17c600ec0788ad501262e7418c85d300d903e663d963709be558a058c01116c22c4c5f1837d018a000ca4c874101622cbc07c8103064a1854ad141038022040c5f1800329321d044e6821101b226544908927126626b4208881f020e2b52081c01117c60b5c4898d73187224c44d197770822207c0818ad481f300445f4814f108e12a4033803904be626c0bd40c5800652643a080f909b2137c3ae87610ea60dec1bc9497078a1264237837d24f6024c06283f1027605a430f417b9f42419a0b4c011000605a4417839082d300445f18b130f422e2a09dc0111d72000c2b189cd02d22f8c5898b8b173a5f64597813b250105a60088eb9105e02440238b8d173e2d8c58a865b0b8a04ee4d08cf91872313207cc003293203e43128621139a08f42f78055142103e6008800329321d0409d852f0f7a27342d286272a864d5c237837b047619f44b38fa30bfe084405a80f9105e025c5c68b6319be057e19d8ad6827708d48e18379051a099c3b58815086a1892009c003293213842b48a130c4604ec09f80132e8104fe0088be32a864d5c5dd85d71715004e29786ff046a55941338377240a0a3400940fb80065264090861301f6035c37f811b027e3fc4647413f8022000ca4c80fb01ae046c0938be30f9a522a07dc0110c26000ca4c812717c608f463d85ef0f9a1854a45406d8276000ca4c806d01ae184c63d406d8022000ca4c813b0e82189c5f1813f02a619240a8864f0c1228445dd806d01f6024c5b08d2928de05ea09fc003293204fc11e87010fb504fe008862717c6273401e8b61027e137c312866f0d1a068209fc0110276000c09f949917c6024c11d87f71e12312a09fc0110006526409d874102be3fcc7c180d7007a04fc049823b2f6609fc405880d0dc222820afd49902a6051c304813f012504ee00194990dfe13840af8011027600643138be3007a284c5b0866f02d21a440d0cbbb02f735ec56a416994261bfc001949902d25d0453295430362155a0b4cbb12a8659cc14a823504ce0a341bb413b89c21bfc00c8003293205a401e8a130d4219f411d812d2b721db402a813b06ed05a627086ff000652640afc121024e046c1c08aa08237049c090856909c21bfc02e8deb2b72019c2678092807b000ca4c811b02be00f407d415f939a0c64311849909b213843a0974e81f72e2c001949902be05a424c83dd07c234a407d41698022000ca4c874117c6309c1ba8b1306fa1e820afc00329321bfc2708a13036205dc24c81c90025046e001949902f600f408d815e807b4d5c01e864b0435046e00880b50c4e000ca4c8be3171606842ba8cdf1a52334424c89a3184e)) (q (ReplayFast.packedGroup 6 0x205c38086ff0ccd101616a876a8807002c1ab81731e010ece09083951fe6035a1cac2dd0dfe1d9206dc0db00810dee19a86d506590cd640b86ff01ae0de2196c2352aca12641a49680863f18dc319839507b224aa188d5b90b52024c168831706ad0bde17a83650b520bda0e3c1c722ce0dec08342f785ee0b4417a831106ad0c6e16a835684c30ecc2ed41c7a2ce057a0dbc1210015032e0208079135e06dc41b8bd280f30914020c47713ea001c4b1820b063e01046ca87170f3e211c03c81690196059410040cb86e205d442a407980f2001c105831f008211dc38b81b3180602d420189f512c6004c671826080f311dc0208c0300f2300419a82e880f3001c105831f08ee0104601910b020e040c196831b02ee057c51a888a8083001c105831f13ea01e440b86fb013a032cae18d2110a2215c02081c7020e040c196831b02ee057c20e8e96838f0c548b3813d083a0c32020c007041601e418f86fb0196348442b837d08ee1c6c0d989f5013a02d42018963002601040dc82608083001c1058079063e1bec0658d2113ea0274201896308ee05a40ae8107020604ec0bd82f11226041441b8047004e071c3ab80408807049400343ff9072011a1fcc3d7275907e61ce81f887eb0cb408143e181ae0d521e8c29301f10c06352813a80ff01fc1c742f785ee0c0403340a3913a112a00bc01701450f0e41d80be86f70c6c08141c788ee09dc113862d00f2082c2e18d95038e1c6c42b910b102e570c144916f07e602bc1bd43bf90ae0a242ca43b986fe02fa1d1c0fb0e5a05721d0c2ef05e6074c0d44011802226921a7c34301ae215c37d851526e5027e1b9809f0242035c37d834f0e260d742828356813f0d541298351063a0d3c272983d00ce1474156809e87371c5440b838106e90e6616782c51b92355c1c0860907860a1c4668253092e43f21cbd37110a60c749b943918df63e321c7c73503190dce37e8d48838f1bec765419f86a20dca056c19f038e0684056438982ba1cbc07d41f783ee1baa1c2c2cb2216165423880d70dfa37221c0c0d706621bec40d4373863a019a176d8ef05cf23d430480ae8527063439480fa850f0c641768092848f214c428831d19b908ce0b9812e840320dc02341a7808e065e41b8168830f0d5cabf800a830342246f2962506a905c6029877b06a903ce0a0872701f502de0c38181052502660138085907a05a2040c729031900b61fc93d70102021415e80270fae563c361881b0dfe03c4375831305064a343b4835f00c613ec097885705ce084200ac69f057a009c61280150ab63f2c88e852b01e208442ef85bd02e20f5c1f988670a4a04bc03088f6802b0774612869f123a0af401380990faa3244433802d01e60c341a0820103f612cc00c8701034e1dac1af8063032e005405b409983ba1a7c15e8875279e0f5c12388150e3a1a943b280990466134c03395372e25091e43a83d7057a447440d86ff01e216f42db84970265066e0cd874915e102b618580ad061d01fe156906d1016091c0e8807e848f0a1c1234371907a009a0a2c6a5028a28f47a8436d804e0db458780030a1d0db63f1826083b307649c340e38bd6038a0b5c65702d5099e030826680730c9401c4025898e00921b4c6f916b909ee019827a853721f414d436580c237aa1b1c6050cc90056302801480ef181403b40178c0a005a1b0c6050ad90d7e30284e286b31814273412f8c0a04ba005c62300150d5e30e800a86ab187c00540d781ae002a08fc11f00150d4e26d800a86a3194c00543498c26002a1a1c60d00150486090800a824f049c00543318c22002a197c64d00150cae26a800a863b194400543198d42002a18bc69100150c46346800a86071a2c00543018c92002a17fc64700150bde322800a85eb137c00542ed8d3a002a171c4d100150b76270800a85ab136400542d1939a002a167c56300150b2e2ae800a83b3076475941e383c625f2163c8790805039607380e485830fa420f416b909205aa15dc2c50d090ad6227855884cf099c99942af8396046a048c0912bd1045e1eb934480af17d402b402585b60092080c0b9022d00c60808030841b0e94106422f845e02fa154c06506d90a8e2cc82c684f7494c13d40a9a4a602a2043c6f9010d0a6e1d786b8852b015439d428f912a0caa142c5f50ca908f62ad83be809f08f4027427f9a7a05e213ec65f232d033616580cc8247048c063427390f2109a121c24302f509be606817a845708ac05f426db05605a2134cbff023509866008106835706ac003413d91e604f2129c6250015093e37d86fd01e109160ae822781f61cbc0c6401180220ffa112c0110b45086e0088720842b00444c24209802256fa00dc0110035016e008805a840700442e741fd8022276a0f9c0112959078e0088f3083bf00449b241c9802253ea0dec01128a906c60088fc2835300441ab41a180220d620c6c01115e505ee0088bb882f3004450a417780222d7a0bac011114905a60088bd682c700441aa415f80222cb20aec01117b905060088b74827f0044300413b80222e6a099c0110c05046e0088b88820f0044588410380222b4a07dc011179d03e60088bc4819300445f840c5959a1c9456540b18b2216542f58802812f00441674003800e1f2c0f988790f0a35e471b80030762025c66e400390f2) (q (ReplayFast.packedGroup 6 0xa1c9e68208808b033c01291930cbe022c02280dd90720b4a041cb6315ae020c5984045a326197c1d282cb05aa061c02240cf804a03361d2888a81470b2c097859081072d2c7178b9e80af464c32f83b7076a11cc2fa80570a920d1c16591b90032212c28583590a4e020c0c8828480cb00948c980638cbe022c71c40458596197c2ca80a30a0e4e6a012c02505b60f6401282db065e195c3138043008a20e45e4404581561c945ac8bb31caa2b32012c02510ae1e1488080c8804b073c01280e3065d00960328025008a018c02180c5019a0af411b82ee819b03342ca846918260bcc17781a9038a24e2066c819018e042c9bd407b801642241aa40458cae17d406e80450b22165c9c184731bb21e9c42b402580ca009407f811302aa222c0c180cf04fa019c2f582bf019a0c9c32c807b092a1b9c2a280931f0a25ea0aac0630191044e0678025018b2154062885681ff010c0128063022603fc77898172065044e067804303e62fba07fc0250026010c7b08025002626844d58c39117603fc313832f02aa15e404e811282ab009407f832f0b0e162c109862700ca0afc066807b1036114425f853302a903fe4d08c39198e033c02180ff0af21dd40ca81f39b1e215a0cac0a10515055600989ab117605545da88371779055604e86c081ff03fc49e402580ca009406ec4c712c50096012865700ca17d40978dd901b904c641c949e825f0b2c0c381810b19009632b893d004a494c06440dd90725452032c06505b60c2c06e412384660b2409740dd80ca195c0d882db065e189c021806d103e26ac45d91b501ba044e41c8f290d89038e41c8c5c81bb19d47f7409d8ce219d45cf406580ca440442b87851c710196032941502a9025627f82b480cb019442b8dd91c720096444802480cb0194031885710aa05d46c780cf027e038a032c0950e0e019471c40958086018c2ad885510ae05d404a8d8f22b63fbc4458839036d018e089806302e902562ad85950b1a033c2f480c4808705dc02182bd051211fc04a837d074a464c426808b017e03cc13e847302760274013941503ba3f2c0bd82250026048c0638199032a03ec081818902ba05e40c6905901ba24cc36389150a6616742419132824714ac2ca409d874a072204ac2890086025404e86570c3217d401f815d008a033c3568226813b010c14482bd03e6009c04e82151de2048cc0b81311de61034016c841017d00560168014842b0af4a0a803f019e0bbc1a0895883e7010c144847f02ea1e14031885701f208547784095851207cca0a8785008e025442b4215b02e0a4a045d193074a131c3cf8479011618ac2ca41cf813a0f620cac34105c5055604e8e3881c708542c884491005010e144847f01c621ec0238657008617d40228155076a0edc02b816790720b2a0aac019182600fc06782f302170bbc0e281a880870a2423f80e310f6011c32b80430216033c01f83a5232620e4165811d85aa061a085c87b008e195c41c82cb0da21654369915b06ad038e175828908fe05d4013817b02be05dc03681030216189c7788123109a2124161813b023a038c96f81310816073c0d4411d82be009c081815d058604ec08e80bf078e06240a0804902ce25fc45c9393082a063414881cf0cc65e4410e41319f9614ac179411d857e01a44c682352ce2324404982390ed1042e175828908fe05d4021815f02ee042c05f8e39023a156c2f58fd100890476081813b00260894735410b874a0afc49e8069007e1e4c3c88131032a033c0d481552a2e0714063810b023a1a242ca92df08d204fa175d415008e0a243c28095127a0f0a144c197008e505402180c8841b11f42db409590720cba021c2db013a011c0cb91010f16009404a83a523260a240218346813b0b6c2638c11004a027410680cf1a425c4c42b84790c5501962b880cf0a4634844f140638f2a0b6c2639713004a027442b806300ca0bac7fc424b8f9a4d6207fc855018b363c0ba406d80da03fc1258461018a0cec463414396c60ce457b40ff80da05dc07f8103066e0634c1981d324f2148c0678ff7232503fe0bb80ff031a0cdc08140ff862a01b407983d9008e03fc77882bd05c60e3c067805700ce09f40a1807b10720cac31a818702ea0f321ecd41501910e3e177859508e6464a185d4151c710b8e2ad80c7028707d418540ff876a605a079c0f301f102c616580a32216002c1aa84f90d99028e16585910b2a1b4c27c835680ff0f3c07f406b912203ec3a780b1028201ac7718c750f3a1c9c07c925300fd01ae0a0806b0f2a1c24051838e816303ec147818d145a1ca407c40a1907202c4050839f0339028641c80b101420b8c0ce8517065e215c165803f0f2204840db852705ba126436f40a190720cbc42b82cb0cde19ec1ab835507b2050c05083df1a41028619782cb06aa0d5c0588f1b22b630bc2ca80a122164a340ce4143865e0b2c01f91010286456c2ca43d9865e0b2c1aa83d9007e0f7e090819c87b320dc5cb835385460322171c839065e0b2c1aa8863033a048401f87b2835719041ec896c81630cbc165885b02ea2154428837d0356067409e8fa710ca50b412e40a190b6067419782cb037a12641ef8e1d084202c409f8591014204c488583550a4e002a058c32f05960a1c1ab835505c60d4c090813107c2348470f80b08817) (ReplayFast.packedGroup 6 0x17e34380e7195d00ee0908a1080271be43c582f705fe004c18882d526e500ae01d87c680270bfc42b401185a20f82007c00f002600ac008806d00be01e2036c00f0026050401580110745017e3c58606801f004c02383c3001e004c023805f10720b2c038405f834e004e02f802b002611dc045806d0056017c009808b011e010415b408f80821a62045c973134a1e54778826321b9004e86d800f00be00ac009808b21f6156c43c8973134a129c778865f04c6097c2a88275101e126c3e9869f012626cc8f6408b80561e5487d40138026003c02f8243027a00ac7d1881f134204140478b7301162e62047c973134a1e54374408b804e1b64124405f81162d8c02f883b1665022e015800f0026022c3ca805f011e11dc6ca90dd102a0efc313820b29c2045406f8b3d1af62af2047d50500be20ecc05405f811e00ac04587950026003c09e82cd012a028423b8d9521ba205440b86fb0dfa028c7d1881f134626846b98c3905e23bc4105884d04ae068407a8379078a017cb058839061e32b2051c23d04fa049452080d08143541441c8095811e00ac0458795002604f419782cb10ae0df49b984790b2a163405a85bf037206cc183408f80262c54b768013162a20e40078013162a0b2c03888371619022e007802b02ea4154166888a80af0f248c2402b8056015c445808380060322032c6c50d8214dc29d80b68057015c01580c880af0b4c02b83c300ae018e41d84b480af0b4c0b382d3001e015c41c807080af065c41c8031001e004c197807100ae17ac8a580630b21015e007803100e2004c09e856f108a3e8c032881f134626ac4d68d731ad222ec45c80830116276404a82c501420f1441b94750756023c3ef838b00ad0286038832f002602849b983a908e616548858e1f02e1028619780c502420dd204ac013001e04f47d1881f1342041461c8cc7075620dc5cb8b292c8616744e083db10c60284084851900e6265a041c00f00e2004c12e4071865e01c40ba87850106215a045c00f235d020e025937280cb0cbc009866f06aa048406283a726e611cc05240578d8a44440d5404b85aa002c022c3b3024e1f32018d1cf01e5007e09f910b00f61632007c0130cae003c01882731d6602a44c089fb10f6077400f8dc100ce1e9c0a7814b008a012c2fa84770c75012e0638019103220546e085bb0afe02b438b40458b2a11c438580b9103500c602280310ae2195c2f4855b0b1a003c34b92950192258c09480950dde1a4c24d81f8806300c42fa80c901b60e0a012c1211a41003e32b80251d6627ec43d801f001e363c0a5804b0bea474a025c02510f6007c00786190132009443d801f001e494c009865712e6071c101881f134230e465987250abd007e2ad848a801f009443d865713f626047598027003e17d400781d90b2e012c00c847708e6465413280670f4e0d7c0a586f10d3632440e1401f804a195c4fd8eb3004e007c04c8c57005900be42080b2803f004c012836d0cae3acc1be887b038e058c101881f134230e471c93710166007cc0982fb03c2080c2d781b30092087c0cd40258cae015c2fa80251122153c8dc86f702964622012c0570026071c017817702be011c03280250275019608381030bea195c4a6891f1ae620dc41c816905961b4405a808307720b5a017c0570cae0d4c02b8065005e11dc036c6f90f16016a017c2d300da268441c802e8107442c041814f074e387c0074083807e2844030800e805f30e403280570bea195c00982cb0b1a1b44234910b00160d5417a8317012600bc0ce8082805f00bc3a0860880cb015c2fa801300ca04c4020838280db06bc7b040658cae0b2c2c686d100c7442c03d40578062011630c8043a4a6222a018c5390062011a012c839004900c60098657107220dc0b48e3922020f0c017c2cb0cae4dcc05884eb232a456400540258596195c2b8830322160d52009c025002650548c9865f01160322009c025074a033c0188045004a464c017827d0026128c27483a506fa010c036881f134226ac05181051176015c445847f107205d45a58b9f177a1f8c1e48485013a062471a81110d8d00c60129193005e11cc32f83a5059616540c382d5111500be012802f0062018c066855b057a0edc1d2911d1f9614ac40d80f102460842031c025074a464c1da802f057a0194018888b0ab6206c3cd865f05aa1c047e5835701e20c64143824b2a225622018c045036200948c9865f074a0df4021806d027e0d1c0cc8063103e00c4067c89b166500c64d081050362028c02b883916962de45cf8bbd079219c4a11928522a2121c01840a3935a22e402b883927ea1042031c65f0596028c08e859080af2af441d8ad6805f00948c9865f01160e941be804300da033c013941500ae018c13e802f01ee038a017c01316322d5440f8e75005d038e00980ff1866038c7b040ff976e2b448b68b9880c700948c980cf282a018a07bc1ef0e6e03da071c9ad1172038a07bd5c71689038e208873701ed015e0679415004a464c32f808b10f611fc02b8e38819f00948c983a5008601b4067847f008a05d4071827d0c6a004c07f82d481c700948c9865f0116037407140ff903e268461c88390105038e02280cf08fe05d401291930f220e9432f808b076e0b2c16a818708060d5c00585950b2205cc27f813f1bd2)))) (q (q (ReplayFast.packedGroup 6 0x1e141b98ca7217a1c4c16889c732060744235835d05ea0d4408f885700de211c0808556808b003c05b8035002200ac0458087002604f402580631f46207c4d688b9135622ec4d08105198e268c6b98cd10f0a2d2c5998b37167a2becafa8b3902222d04859804480c70b3c4fc404b81161be43c280b905ba640c85e4045966e64a45a089e91672017c1388431217a0f040d99246805701140e4803500220114043802b009620ec5b1404b801e00d40088045010e004c015883b16620c8404a8c7f1ec100ae009813d0eea00d43a780b70fc6003c5a58b17045627a45998b37167a2bec4a189a3134226ac4d68cd11ae6331c61c8105117622e4126858f244e0bf40158b410e6607b40f5804b10c6329c3e184a300be11d404d83668097250c4d688b900e500460088047016e00d4025808b0785012e00880470786011605b80350f0a012c01a80b70f0a01149b98a1105a2027c0318d4f04760cd4a4b4063a6e60ddc11a806310ad027e3c2804526e601bc129823505ba0cca008c2d3013e02dc01a8011011620ec0ed409f816e00d400895af01171e14022808b00970c7416a804b0b520b42045c12d058a4dcc508837506f20b441f882350126019c17a8351036d01be068835500c70d4403340118026004424e800f055d00461698063118e038c009836b006a02dc3c2804501b604f43a787e3015a01bc2268035016e1e14022881f135a22e44d081051872331c3a787e30056319c17e81ed01b201cc43187af072a0c943a082d1042202d466f86270022012c9b98d5b06e901ce33f868107ce01cc47489110116062435d914919bd01be40f89ad117226840828c39198e268c6b98cd1019a2efc5938b0b204a00ac17d82fd325209341e08b9511ca24244c9873f059e039c06f886307b601bc04f81f081bf19bc340835522924a4a06dc0b7006a018c3c28045074a24f447a8351063a5c2a03dc115017d017e319816e806b069c01a805f10722f6a02fc83d006b004c00780970069014e5c285d7176900d6445805301be03fc1ad8053002600d45da800f170a2d6c5ed8a0d016e037c3ca8b970cf62f2c02f813d161a207c0a4922f134626844d589ad091e12246b98cc7020a22ec45c8b712166044407a843115de241c0dd8229036a11d202fc93d0c4e35ec5674053911600d400980b70fc62f6c0078b85176a590c594826d16b6250c4d08cc7187204140158b97134635cc06f8bcb00a62c3403d830880a700d400980b70fc62f6c0078b85176a590c594826d16b6250c4d08cc7187204140158b97059e037c3ca80f101e60a1a015c67b00be218c0a4851b07260424015403581d2037c01a883716c6036c07f8b4b00a62c541bf976e80a720dc06f803501b602dc07f8b4b17a60b3c0098bbd16c628740748795001e0af407280531df619bc143814315ee093c56b826b103e06246bd89a9135626b43138987117622e442b86c706fa29142088297078a0f2c2408313086207843e08e6e81b703dc445405381b61e5469692793066035440a884d00a503de41b80e9006a2f4c5cf8013016e037c085813d103e268408280f731622de407a88a282234be48af816081eb1e541b980f505a24f141a7855717621514293880d00160ab40cf410b8542228a07fc2cf073a0b146e486fb049e035c07f8011050e0fbca0540ff816221341cc40e5859e3bec127839d0f2a16f42db8133011e12b40fb871b05ca07540cf885680a706040c3403581d2037c05b8013106e2d8c5de8035162a014c4458bd31662250c4d18d7300f6228a04fc00101d501ee05882cf0f2a027c1b98287069e01ec42b860906a20c7440b835c80f70df44268dfd00f6418a029cbd316622ef44a189a118720c8c0f68105143a1e545cf8271111602c407f859f029262c424680e516f2135c0cc83c505a2042c40d86fb01ae014c1ba877b109a0042085c8171e921d0207fcbd301ef19bc45180f58f2a027c1b982d0806b004c5de8b631662250c4d08c391346334419180b701be1e5401a82cf01ea03c444540f5859e2cc45b180b70f2a0a1c0798b4b0bba303c70781d301aa0a9c0f080d9043a012425d84af0b7103ce15f83a5127a0d0c30440f1816e037c3ca82bf074a24f404f8351063a019c0ea81de806b2e7c01a888b08b20afc49e8d330c4e0d4418e838124ae019c05a82a8806b15cc01a888a81d3003ca9d40df81be069a073c9ab1ad2268c6b98cd10e7a13f206fc0df1fdd038e1e9844d2c75037e7d9883723f9036e9c78dbd033d034618e831a816f02dc00981750d620322067c78b10a232ac0a986f90ece1d9412c84eb00cd033613f89e0818f49141a8831d23263c6205bc0b7034d031690e83bb0c66449205bc0c900260a2c0ba883b02b620e4058821681670e9442940b1a6e20e5c1a88d20815b003c0e540a58c6253b2036c76b06be098c43940138026224405687851bb201b492986f9195621446e08ee305fe096413186d50ed621cc1af406d814a01b416940ad91160296929801281431cac5c181371615023ec1981d324f2053cc688d210441004e009804700da0284009c7fd00da0324009808e8147003c13440a1808e032400981a6812b2d2c04390bd04aa2c52009c8390025023ea33872b02b5022e20a92d7082101e62888513029101c64718425079e03a2036c83b0165) (ReplayFast.packedGroup 6 0x2b3c58683db24b23a740c28251063e05fa00dc001075e0afc62282ed1b35005e3a189d6802b57d475e401380260046000839f002200fc01d82d0802700041cf8351063a30ac033823505565d141bd401180020e7c42b803f036e0b7417a875b0e82126450f400f95a217945db400d80020ebc9754009800228b40644005826a00060088027000a0004929802e8003004c0088005134a25cc0a980010012009c007902706c600546e040058002003c04b8011004e0014054802e800b0004007809700260024008802710f62fec0028dc100a600a4000800f02b2003400980090022009c43d8bfb1b82014c006801110f600040078017275a00ac077400d8002003c0ac80058026004443d86388003004402c803500b2003c00880090002012c036817b000a009c1b68177023602fc1fa817b0c5205dc1bf800c800b03ec00986f90f1600440ae800f0236009c16283f313f23e0400283a90e26176ca7b81410b5216ac1804005858a361c0348c910071000602c815d0022009c007811b02ee05e4004836d02be071c021862900da000405f837f078e42d4002909b123e24c44bb8e0f212a015c2078537085e109414c88e7018a19c48a44001802200241b68027001e016408d81c7008618a4000800da16a030408140058022003c02c811b02ee004c004836d19a235cc2b9800d1bf9000603680430012071c02c815f02ba016c48f893112c225dc02c81770022009c007811b0c5214dc0d1800906da0e2c011817900261c1400d8001000a01942cc806301f614ec1d686c90812488a00dc05902ee0044013800f023618a4009800906da0e2c1be801b21a6257467890bf05b1006e02c81770022009c007811b0c5214dc0d180130f1600241b680230e0a01940a280fb0eee07b421f801a80cb18a429b81a30d6e05e409d822501a6469c9268d05018a0194038853b03da0bec1e081e513121d2a02dc01300220164036878b0df2009c007811b008618a4668857308b2016a036c0590051018e00083c101c2239403f8431031203ac0f482f880870164008804302f5016602c8013002226944b981530f2a00241b6813d004e003c03186b706c6207c6e089a31ae601f2031c05900c6004c00889730f2a000c43c80270e621ccc41e8bb516e22bbc771854f08a9018e008801300b226944b981530f2a21e4004800f176618e47718eeb04c63254409871b0df6153c6e74059802200241b68059004e04f440f89a3014633448f382e880b3012c13740538f161be406789fb18161f5412c806c80970044021c027002621ec31c802e807b19dc09c86c48027004c00880c9006b000c04c402381860e3485a40138022020c008800f0026008c013883d00a5008e004801300220db4013800f004600d44454023827a00f441e91f3236a20f43148a0d16b62f045cb873d19be1d4485690ab0ce2030c232845f004626ac0a48cf911760e2c68283d500f2252201ec83d1709005e00b8bfe802700440418012806b0054064401380860322006c459001900260098011004e00b401e801100120e9415f80350f1605144fc403d8022020c01ac01300530264008401590f20d32004c029002a00d400980fb001e046c09d82250022009c0bd8629007a063415e872f02ba21e421d80590f2a36f40048062807b60cc04780b502820dbc07d4035802603e407d80810026003c08d80f902760044013801502f618a411280fb1452050401480c906820af40088027001e21e421d938f0e3e0d8c6c7854b10121f441eb81e68053004c09d8011004e003c08d817702be00540bd82250c52034c08140158022376460880c88027003c00a80130052025c2df8011001e21ec9d683f902ae0fec0fe85430445005e2e2938080270054008800f0026005c81380350f161be402540358022020c009401790f6005a009c013002a003c0088c11012d004e0148015001e025c008887b1bb24eb40778a85002600ae1328a9c80530054008800f204e376460884ab0b8a40a200ac011004e003c0158035057a00f43c586f913f200541b0806f0052021c1d282ba80df60cc0e9805d014d018e69982b303f60b1c20c86da807b00ac01a888b057a0044608800f074a0fcc2068d87007a12cc057932305061dec14e83128097018c04340358056012c01a808680c70e940a29670809700d44454045907a2ed201ac035008a00ac1d282bf17ee337c05a83a0806b00440158c11001e2d3c58e8323103e268461c8105170609a443c8795006a002459b80d52f4d0116008802b1822009c3138973008a18a41374045805600443138973014500ae0088083002200ac43c888b271e0e9415f80b31b1e54dc0a382e6806b003c5bf801110f2009c1a68ac30eae2dea015c011004e3c5400880270e6e296200bc3fd0cba4912009c07510f6009c1d282bf10aa3b8c12d9011251a23d41fb8077002d0046007801300220114015817702f6011c08d81070cea18a46c081028057004c0078097008a004c09e8011016e00d43c2800f103e268c668802b171a2ef4314857308b237dc169404580220ffc01a80b7005601140a18d311fdd011601a8045002202dc009800f00562e345de8321215618a44d18cd1084615ca022c0dd002100ae41c8011806a02dc009800f002200ac04580870096045402280be8097012c031808b0df2)) (q (ReplayFast.packedGroup 6 0xa3c00791cf0029005e00082b11126063c3369237051a153466e968f0e110056000806b02d1003e0048001051e00048e7804c8017091c3ce8d8f033e36da004c00500020024013887d001e0212004c005001205a400282008013001402380c91072002c1e14005800200540028a2d12b1001600a80010012004414d83af25c621f4013800506c601840a8814d15da4aac18a80170d3200dc076810d134204143a28020802f004400a8001001221f4971829b004e00141b1814d02a24aac1d7806115da325c00781a5113e006440d8017182611142358133041a16e43548ddc8033205c3869536802f0b7c0084005802a0004004801110fa00144ac401580020024008829b192e0d2c00a801704ce019a00bc00100120044971887d192e0d2c14a83eb07da024c1f183af0e3e054440b917b2fee3c6c3358c9110d900560008c9702d64b8a008c0090192004400b8019002a1a6200cc001145a21f41f482c110de1ac4a12401580120db400080c9145a004489580171f46207c4d588bb1342041461c89a319a209dc0b286270e0a009c2038c09210a029486991e7006e00543388386802f004434c8001001221f41b68011225603240b28a2d04ee005c1f4891d021e1a7c35386a9012e3664140881f0872268c1be8cdd00aa35cc2828869022e093c2d8881a802f0004004887d06da004489580c902ca189c51682770e0a009c20380ed210a02342eb80c3018202ec40f89a3134226ac6688c39020a22ec00b866f002a00da00bc00f002d00562eb85370ae61d0c02f80188023002400080c902ca189c516827706da004400a801b16562edc5cc8b87060a595a00dc009019200040b28a2d002209dc00a8fa3038e189c382836d004e207c4d189a11356334461c81051176302400d867126fd006e360853b0e8614dc20390f923ce02942b990d3180a0066362803d08ba062c8ce88fb11fa238c49f846d01d500560048001019221f4013800f0032005452c4019800228b413b8096802b0004004887d001e03245168011038e207c00a80178f8a222a00ac001001221f40648a2d02ca1a7c1f582a50cde003c3138277004e26ac45d8001008a1b140be843906fa0282008c001123a21f41f4886f0a5e0044a1287dd054a50cc22084f68023000443e834507d22474437852f184a2ac4648902d0bfe05b414a830d1d2e10dc07e876b09f63372007caad2b821a7c627400980121ff2006c08700171e2c0008011033e0c7401d400981920004006800b001e0ebc1de81d50012067c880815a8013002c56880c900020034007840115e20cf495580b500122edc0468463170d003e005800d0192002441c800f002a56c400f801a802b002c0078839001a032400b815a801f20e400680c900460054445400b801a03240048001001e006420092ab077a0cfcc7781cd03aa20e4168819f03ee002c1aa85270bfe1dec1f297208033002400680c90032045441c801d045e007e0008a35058a00d409081271a4206f40cf8349066208b4118809301ae124c1c8401d8032066a00dc001073e28d41628035024229046908c348033006c004800d019214e44458001068a0e7c1ee8a35058a00d479e85b308663d7412085db003207d408c87bb00a2007200dc009001e00340648839005e005c08a84f4802f00bc37c8001068a005c85e81d1033e00fa00bc78b0002091c37c8049002e44040cf8351063a60040e894f708f601743b2962b1fb214bc50b8252802f000466e83b1085a101416a82073206086200ac32f00020e1451a400f80560324065802b002d003600a815b00360054004800f16562b44194881f134230e44d18d7319a22e1c064801f161e0034578883900522d140448bcc803f03047858f5906fa009200dc0150192008c0ad40158192002400a801f0072010441c801b008720ec986401b80020ebc0df801b057e10841ba98ef0242597c690819f0379010601c801f019220e40148086807300e400a8745053d00e600a801f0012045400080c90f1620e404b8fff103e268c6b98039033e0c742b5803b8df20cb417a836480734404008837d0571009688081b30c4e0b84102401f8192118c064802b019600940158009027e20e4165832f003e1642012c015019220e419782a30335008e11f8000802b03240008015075e02f429c400d801a304c00083af22f6074c01d83692505005600480251f46005401c91af004619ec13c4039802a03240208016802b00240128fa3038e032401c803b103e26840828043002620ec00a40438cea1cac048403f84c2440201dc6f90f1600046ca812a804b0324004803b007200fc04b8839004619bc012872b2b5d00961678025008607440cf4043859e00041cf80b1004a21240cf8373055657e40ff839b08423822012c001073e0d5401288568047071c40f89ab1176268461c8cc7134635cc0118000807f032409285388047530c41d8023134d00ee0e380c9001200fc04b881f134635cc01d872b04d242f474f8acc807720ec01d403f80020494095403b9072004c57d4039801209ba01ac00107ba287a017c001073e0f7451a82c51ea23e0450f823b009e049c09080d705a2024c61580670dfe1d9429780d08057083c000402980020e7c15f80c700220d4418e8067046a3e0447a842117e5008e06681c70002101c42288371652) (q (ReplayFast.packedGroup 4 0x14000800b075e2694819400b8012001400081ad0006002c14f8af6801741a400288390015002600780170012000c0c683890002059400187950035005e007800300f6003c0048003048a00044498795002d0046026895880130024007c011001e00043ca80030032059400dc9a519ba0ec4282871303ae1c6a00cc011001e00044498795002e000c021906a802f3d9400040158012003e001903280130f44001c001000628b4000800f00061e5491b88930d620ac400c8d9319ba269400d4003801e0004001828f0061000e0078015002e00740018001001209ec4454009802e003c00a801d18ba000e00080091a3a06b40018b8d162a2ef4314809d03c5007600a80270156070200bc0150012003c00082b1068a0b4c000889308760fa47b782c0802b20e4007800b8002224c005400f800200140078047004e086c1cf802c801f001400781968027001400083af0435003e002883b017e20e400940098002002444982b1002a003c3ca86b1246e005c00d80198002224c3ca8e510a02463200bc00111261ac43ca80172521003e004801505a6002400a800f0062006400d879d00020ac44498d9319ba20e40cf88548037000415888931b263374948866d10b227dc14681928033000415888931b2633744ab401580660002007c0090002) (ReplayFast.packedGroup 1 0x38001000628b400a40038012000c005800d000a002400183ff00020ebc4d280128007001400180010022002e002816906e2069c002c0030012))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h52 h58 h59 h61 h64 h76 h115 h122 h123 h125
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3923,Z951,Z951⟩,Z1583,(R Z2274 u76 76)⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z3988,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2392⟩,⟨⟨Z533,Z3477,Z533,Z533⟩,⟨(R Z1347 u59 59),Z4052,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨Z749,Z3776,Z749,Z749⟩,⟨Z1483,Z4116,Z1483,Z1483⟩,Z2148,Z2776⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3097,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1002 u116 116),Z3940,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3313,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,(R Z4004 u115 115),Z1191,Z1191⟩,(R Z1798 u115 115),Z2421⟩,⟨⟨Z616,Z3575,Z616,Z616⟩,⟨Z1381,Z4068,Z1381,Z1381⟩,(R u71 Z1993 71),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4132,Z1512,Z1512⟩,(R (R Z2194 u41 41) u59 59),Z2797⟩⟩,⟨⟨⟨Z141,(R u61 (R u57 Z3124 57) 61),Z141,Z141⟩,⟨(R Z1053 u69 69),Z3956,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨Z437,Z3357,Z437,Z437⟩,⟨(R u121 Z1251 121),(R Z4020 u76 76),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1847,(R Z2456 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3635,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1403,(R Z4084 u115 115),Z1403,Z1403⟩,Z2040,(R u52 Z2663 52)⟩,⟨⟨Z868,Z3880,Z868,Z868⟩,⟨Z1532,Z4148,Z1532,Z1532⟩,Z2224,Z2818⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 Z3227 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z3972,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,Z2374⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨Z1301,Z4036,Z1301,Z1301⟩,Z1895,Z2475⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1456,Z4100,Z1456,Z1456⟩,(R u121 Z2100 121),Z2742⟩,⟨⟨Z898,Z3907,Z898,Z898⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,Z2240,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2906 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z967 52),(R Z3927 u115 115),(R u52 Z967 52),(R u52 Z967 52)⟩,Z1590,Z2303⟩,⟨⟨Z315,Z3300,Z315,Z315⟩,⟨(R u71 Z1153 71),Z3992,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,Z2406⟩,⟨⟨Z548,Z3500,Z548,Z548⟩,⟨Z1360,Z4056,Z1360,Z1360⟩,(R u70 Z1951 70),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z758,Z3794,Z758,Z758⟩,⟨Z1488,Z4120,Z1488,Z1488⟩,Z2158,Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1028 u5 5),(R Z3944 u76 76),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1625,Z2330⟩,⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z4008,Z1198,Z1198⟩,(R u52 Z1818 52),Z2427⟩,⟨⟨Z625,Z3591,Z625,Z625⟩,⟨Z1385,Z4072,Z1385,Z1385⟩,(R u71 Z2000 71),(R u52 Z2651 52)⟩,⟨⟨(R u65 Z832 65),Z3862,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1517,Z4136,Z1517,Z1517⟩,Z2198,Z2803⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3198,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1057,Z3960,Z1057,Z1057⟩,(R u65 Z1675 65),Z2359⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u121 Z1258 121),(R Z4024 u76 76),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1851 u116 116),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1410,Z4088,Z1410,Z1410⟩,Z2048,(R u52 Z2667 52)⟩,⟨⟨Z876,Z3885,Z876,Z876⟩,⟨Z1536,Z4152,Z1536,Z1536⟩,Z2228,Z2830⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,Z3976,Z1105,Z1105⟩,Z1721,Z2379⟩,⟨⟨Z495,Z3427,Z495,Z495⟩,⟨Z1309,Z4040,Z1309,Z1309⟩,Z1905,Z2479⟩,⟨⟨(R u71 Z717 71),Z3724,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1462,Z4104,Z1462,Z1462⟩,(R u121 Z2107 121),(R Z2750 u125 125)⟩,⟨⟨Z909,Z3911,Z909,Z909⟩,Z1567,Z2250,(R u52 Z2865 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2910 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z3931,Z988,Z988⟩,(R Z1610 u64 64),Z2309⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3304,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z3996,Z1163,Z1163⟩,Z1769,Z2412⟩,⟨⟨Z553,Z3550,Z553,Z553⟩,⟨(R Z1373 u123 123),Z4060,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),Z2586⟩,⟨⟨(R Z786 u76 76),Z3817,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1496,Z4124,Z1496,Z1496⟩,(R Z2166 u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3110 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z3948,Z1035,Z1035⟩,Z1632,Z2336⟩,⟨⟨(R u65 Z412 65),Z3328,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1207,Z4012,Z1207,Z1207⟩,Z1830,Z2432⟩,⟨⟨(R Z631 u69 69),Z3615,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1389,Z4076,Z1389,Z1389⟩,Z2005,(R u52 Z2655 52)⟩,⟨⟨Z840,Z3867,Z840,Z840⟩,⟨Z1522,Z4140,Z1522,Z1522⟩,Z2209,Z2807⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3205 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z3964,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2363⟩,⟨⟨(R Z468 u76 76),Z3384,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1269,(R Z4028 u76 76),Z1269,Z1269⟩,Z1880,Z2466⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1419,Z4092,Z1419,Z1419⟩,Z2059,(R Z2723 u49 49)⟩,⟨⟨Z884,Z3898,Z884,Z884⟩,⟨Z1540,(R Z4156 u115 115),Z1540,Z1540⟩,Z2232,Z2840⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3260 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),(R Z3980 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2383⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,⟨(R Z1319 u122 122),Z4044,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1921 6),Z2484⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1471,Z4108,Z1471,Z1471⟩,Z2130,Z2754⟩,⟨⟨Z921,Z3915,Z921,Z921⟩,Z1572,Z2255,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2944 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z3935,Z998,Z998⟩,Z1614,Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3308,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1178,Z4000,Z1178,Z1178⟩,Z1783,Z2416⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨Z1377,Z4064,Z1377,Z1377⟩,(R u7 Z1977 7),(R Z2592 u122 122)⟩,⟨⟨Z792,Z3825,Z792,Z792⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,Z2170,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z3952,Z1043,Z1043⟩,Z1637,Z2343⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨Z1214,(R Z4016 u76 76),Z1214,Z1214⟩,Z1838,Z2437⟩,⟨⟨(R u6 Z648 6),Z3619,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4080,Z1393,Z1393⟩,Z2022,(R u52 Z2659 52)⟩,⟨⟨Z854,Z3875,Z854,Z854⟩,⟨Z1528,Z4144,Z1528,Z1528⟩,(R Z2220 u123 123),Z2813⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3210 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),(R Z3968 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2368⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨(R (R Z1293 u25 25) u58 58),Z4032,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1886,Z2470⟩,⟨⟨(R u7 Z691 7),Z3710,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1427 u76 76),(R Z4096 u115 115),(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2063,Z2733⟩,⟨⟨Z894,(R Z3903 u76 76),Z894,Z894⟩,⟨Z1547,Z4160,Z1547,Z1547⟩,Z2236,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3292,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z3984,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2387⟩,⟨⟨(R Z524 u76 76),Z3446,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1343 u25 25),Z4048,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1938 70),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1479 u125 125),Z4112,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2142 u41 41) u58 58),Z2764⟩,⟨⟨Z935,Z3919,Z935,Z935⟩,Z1578,Z2263,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z3924,Z952,Z952⟩,Z1584,(R Z2275 u76 76)⟩,⟨⟨(R u71 Z312 71),Z3297,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z3989,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2394⟩,⟨⟨Z534,Z3479,Z534,Z534⟩,⟨Z1349,Z4053,Z1349,Z1349⟩,(R u70 Z1947 70),(R Z2537 u115 115)⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,⟨Z1485,(R Z4117 u115 115),Z1485,Z1485⟩,Z2150,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1003 u116 116),Z3941,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1621,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3314,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1193,Z4005,Z1193,Z1193⟩,Z1799,Z2422⟩,⟨⟨Z618,Z3577,Z618,Z618⟩,⟨Z1382,Z4069,Z1382,Z1382⟩,(R u71 Z1994 71),(R u52 Z2648 52)⟩,⟨⟨(R u65 Z826 65),Z3859,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1513,Z4133,Z1513,Z1513⟩,(R Z2195 u59 59),Z2800⟩⟩,⟨⟨⟨Z161,(R u61 Z3129 61),Z161,Z161⟩,⟨(R Z1054 u69 69),Z3957,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨Z440,Z3359,Z440,Z440⟩,⟨(R u121 Z1252 121),(R Z4021 u76 76),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1848 u116 116),Z2457⟩,⟨⟨(R u70 Z664 70),Z3639,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4085,Z1405,Z1405⟩,Z2042,(R u52 Z2664 52)⟩,⟨⟨Z872,Z3881,Z872,Z872⟩,⟨Z1533,Z4149,Z1533,Z1533⟩,Z2225,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2376⟩,⟨⟨Z484,Z3422,Z484,Z484⟩,⟨Z1303,Z4037,Z1303,Z1303⟩,(R Z1900 u69 69),Z2476⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1457,Z4101,Z1457,Z1457⟩,(R u121 Z2102 121),Z2745⟩,⟨⟨Z902,Z3908,Z902,Z902⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,Z2241,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2907 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R Z3928 u115 115),Z972,Z972⟩,Z1601,Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,Z2409⟩,⟨⟨Z550,Z3510,Z550,Z550⟩,⟨(R Z1370 u123 123),(R Z4057 u115 115),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,Z2573⟩,⟨⟨Z760,Z3799,Z760,Z760⟩,⟨Z1492,Z4121,Z1492,Z1492⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3103 u116 116) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1031,Z3945,Z1031,Z1031⟩,Z1626,Z2332⟩,⟨⟨(R u65 Z408 65),Z3319,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1200,Z4009,Z1200,Z1200⟩,Z1826,Z2429⟩,⟨⟨(R Z627 u69 69),Z3602,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4073,Z1386,Z1386⟩,(R u71 Z2002 71),(R u52 Z2652 52)⟩,⟨⟨(R u65 Z834 65),Z3863,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2200,Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3199,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1060 6),Z3961,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1676 65),Z2360⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u121 Z1260 121),(R Z4025 u76 76),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,Z2462⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1412,Z4089,Z1412,Z1412⟩,Z2049,(R u52 Z2671 52)⟩,⟨⟨Z878,Z3886,Z878,Z878⟩,⟨Z1537,(R Z4153 u115 115),Z1537,Z1537⟩,Z2229,Z2834⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3257,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z3977,Z1110,Z1110⟩,Z1722,Z2380⟩,⟨⟨Z496,Z3432,Z496,Z496⟩,⟨Z1312,Z4041,Z1312,Z1312⟩,(R u6 Z1912 6),Z2481⟩,⟨⟨(R u71 Z720 71),Z3735,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1465,Z4105,Z1465,Z1465⟩,(R u121 Z2109 121),(R Z2751 u125 125)⟩,⟨⟨Z913,Z3912,Z913,Z913⟩,Z1569,Z2251,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2911 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z3932,Z989,Z989⟩,(R Z1611 u64 64),Z2311⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3305,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1168,Z3997,Z1168,Z1168⟩,Z1773,Z2413⟩,⟨⟨(R Z601 u5 5),Z3563,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1374 u123 123),Z4061,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1967 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z787 u76 76),Z3820,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1500,Z4125,Z1500,Z1500⟩,(R Z2167 u122 122),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z3949,Z1037,Z1037⟩,Z1634,Z2340⟩,⟨⟨Z417,Z3331,Z417,Z417⟩,⟨Z1210,Z4013,Z1210,Z1210⟩,Z1832,Z2433⟩,⟨⟨(R Z632 u69 69),Z3616,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1390,Z4077,Z1390,Z1390⟩,Z2011,(R u52 Z2656 52)⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,⟨Z1523,(R Z4141 u115 115),Z1523,Z1523⟩,Z2214,Z2808⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z3965,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2365⟩,⟨⟨(R Z469 u76 76),Z3385,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1286,(R Z4029 u76 76),Z1286,Z1286⟩,Z1881,Z2467⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u76 76),Z4093,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2060,Z2729⟩,⟨⟨Z886,Z3900,Z886,Z886⟩,⟨Z1541,(R Z4157 u115 115),Z1541,Z1541⟩,Z2233,Z2841⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3261 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,Z2384⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,⟨(R Z1320 u122 122),Z4045,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),Z2485⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1476 u125 125),Z4109,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2138 u41 41) u58 58),Z2755⟩,⟨⟨Z925,Z3916,Z925,Z925⟩,Z1573,Z2257,(R u52 Z2878 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z999 u116 116),Z3936,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1615,Z2320⟩,⟨⟨Z368,Z3309,Z368,Z368⟩,⟨Z1181,Z4001,Z1181,Z1181⟩,(R Z1795 u115 115),Z2418⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨Z1378,Z4065,Z1378,Z1378⟩,(R u7 Z1978 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,Z2188,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z3953,Z1045,Z1045⟩,Z1638,Z2345⟩,⟨⟨Z431,Z3341,Z431,Z431⟩,⟨Z1215,(R Z4017 u76 76),Z1215,Z1215⟩,Z1840,Z2439⟩,⟨⟨(R u6 Z650 6),Z3620,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4081,Z1394,Z1394⟩,Z2025,(R u52 Z2660 52)⟩,⟨⟨Z856,Z3876,Z856,Z856⟩,⟨Z1529,Z4145,Z1529,Z1529⟩,(R Z2221 u123 123),Z2814⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3211,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1093 70),Z3969,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,Z2369⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,⟨(R Z1295 u58 58),Z4033,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2472⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4097,Z1428,Z1428⟩,(R u121 Z2093 121),Z2736⟩,⟨⟨Z895,(R Z3904 u76 76),Z895,Z895⟩,⟨Z1552,Z4161,Z1552,Z1552⟩,Z2237,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3293,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z3985,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1741,Z2388⟩,⟨⟨(R Z525 u76 76),Z3469,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4049,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1940 70),(R u121 Z2522 121)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,⟨(R Z1480 u125 125),Z4113,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2143 u58 58),Z2767⟩,⟨⟨(R Z947 u115 115),Z3920,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1579,Z2266,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2900,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z958 52),Z3925,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1585,Z2276⟩,⟨⟨(R u71 Z313 71),Z3298,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z3990,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2395⟩,⟨⟨Z537,Z3491,Z537,Z537⟩,⟨Z1351,Z4054,Z1351,Z1351⟩,(R u70 Z1949 70),Z2541⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,Z2154,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z3942,Z1004,Z1004⟩,Z1622,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3315,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1194,Z4006,Z1194,Z1194⟩,Z1803,Z2424⟩,⟨⟨Z619,Z3578,Z619,Z619⟩,⟨Z1383,Z4070,Z1383,Z1383⟩,(R u71 Z1997 71),(R u52 Z2649 52)⟩,⟨⟨(R u65 Z828 65),Z3860,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1514,(R Z4134 u115 115),Z1514,Z1514⟩,(R (R Z2196 u41 41) u59 59),Z2801⟩⟩,⟨⟨⟨Z164,Z3158,Z164,Z164⟩,⟨(R Z1055 u69 69),Z3958,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z442,Z3372,Z442,Z442⟩,⟨(R u121 Z1255 121),(R Z4022 u76 76),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1849 u116 116),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,Z4086,Z1406,Z1406⟩,Z2043,(R u52 Z2665 52)⟩,⟨⟨Z873,Z3883,Z873,Z873⟩,⟨Z1534,Z4150,Z1534,Z1534⟩,Z2226,Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z3974,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2377⟩,⟨⟨Z490,Z3424,Z490,Z490⟩,⟨Z1306,Z4038,Z1306,Z1306⟩,(R Z1901 u69 69),Z2477⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1459,Z4102,Z1459,Z1459⟩,(R u121 Z2104 121),(R Z2747 u125 125)⟩,⟨⟨Z903,Z3909,Z903,Z903⟩,⟨Z1565,Z4166,Z1565,Z1565⟩,Z2242,(R u52 Z2860 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2908 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z3929,Z978,Z978⟩,Z1608,Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3302,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2410⟩,⟨⟨Z551,Z3519,Z551,Z551⟩,⟨(R Z1371 u123 123),Z4058,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,Z2574⟩,⟨⟨Z775,Z3801,Z775,Z775⟩,⟨Z1493,Z4122,Z1493,Z1493⟩,(R Z2164 u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3104 u116 116) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1032,Z3946,Z1032,Z1032⟩,Z1628,Z2333⟩,⟨⟨(R u65 Z409 65),Z3320,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1202,Z4010,Z1202,Z1202⟩,Z1827,Z2430⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1387,Z4074,Z1387,Z1387⟩,(R u71 Z2003 71),(R u52 Z2653 52)⟩,⟨⟨(R u65 Z835 65),Z3864,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2201,Z2805⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1069 6),Z3962,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R u121 Z1261 121),(R (R Z4026 u76 76) u115 115),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1414,Z4090,Z1414,Z1414⟩,Z2051,(R u52 Z2673 52)⟩,⟨⟨Z880,Z3896,Z880,Z880⟩,⟨Z1538,(R Z4154 u115 115),Z1538,Z1538⟩,Z2230,Z2835⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3258 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1116 7),Z3978,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2381⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,⟨(R Z1317 u122 122),(R Z4042 u115 115),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),Z2482⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1466,Z4106,Z1466,Z1466⟩,Z2112,(R Z2752 u125 125)⟩,⟨⟨Z916,Z3913,Z916,Z916⟩,Z1570,Z2252,(R u52 Z2871 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2942 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,Z3933,Z991,Z991⟩,(R Z1612 u64 64),Z2313⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3306,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1172,Z3998,Z1172,Z1172⟩,Z1774,Z2414⟩,⟨⟨(R Z602 u5 5),Z3564,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1375,Z4062,Z1375,Z1375⟩,(R u7 Z1968 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z790 u76 76),Z3823,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1505,(R Z4126 u115 115),Z1505,Z1505⟩,(R Z2168 u122 122),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z3950,Z1039,Z1039⟩,Z1635,Z2341⟩,⟨⟨Z421,Z3333,Z421,Z421⟩,⟨Z1212,Z4014,Z1212,Z1212⟩,Z1834,Z2434⟩,⟨⟨Z633,Z3617,Z633,Z633⟩,⟨Z1391,Z4078,Z1391,Z1391⟩,Z2016,(R u52 Z2657 52)⟩,⟨⟨Z847,Z3873,Z847,Z847⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,(R Z2217 u123 123),Z2811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3207 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z3966,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),Z2366⟩,⟨⟨(R Z471 u76 76),Z3386,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4030 u76 76),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1883,Z2468⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨(R Z1424 u76 76),Z4094,(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2061,Z2730⟩,⟨⟨Z889,Z3901,Z889,Z889⟩,⟨Z1543,Z4158,Z1543,Z1543⟩,Z2234,Z2846⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3263 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z3982,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2385⟩,⟨⟨(R Z521 u76 76),Z3441,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1321 u122 122),Z4046,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),Z2486⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1477 u125 125),Z4110,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2140 u41 41) u58 58),Z2756⟩,⟨⟨Z926,Z3917,Z926,Z926⟩,Z1575,Z2260,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨(R Z1000 u116 116),Z3937,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1617,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3310,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1186,Z4002,Z1186,Z1186⟩,(R Z1796 u115 115),Z2419⟩,⟨⟨Z612,Z3572,Z612,Z612⟩,⟨Z1379,Z4066,Z1379,Z1379⟩,(R u71 Z1988 71),(R u52 Z2604 52)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3830,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,(R (R Z2191 u41 41) u59 59),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 (R u57 Z3122 57) 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z3954,Z1048,Z1048⟩,Z1639,Z2346⟩,⟨⟨Z433,Z3351,Z433,Z433⟩,⟨(R u121 Z1246 121),(R Z4018 u76 76),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1843,Z2442⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4082,Z1395,Z1395⟩,Z2028,(R u52 Z2661 52)⟩,⟨⟨Z860,Z3878,Z860,Z860⟩,⟨Z1530,Z4146,Z1530,Z1530⟩,(R Z2222 u123 123),Z2815⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 Z3225 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z3970,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2371⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,⟨Z1296,Z4034,Z1296,Z1296⟩,Z1890,Z2473⟩,⟨⟨(R u7 Z695 7),Z3715,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1449 u25 25),Z4098,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R u121 Z2096 121),Z2738⟩,⟨⟨Z896,Z3905,Z896,Z896⟩,⟨Z1561,Z4162,Z1561,Z1561⟩,Z2238,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3294,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z3986,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,Z2389⟩,⟨⟨Z526,Z3470,Z526,Z526⟩,⟨(R (R Z1345 u25 25) u59 59),Z4050,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1941 70),(R u121 Z2523 121)⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,⟨Z1481,Z4114,Z1481,Z1481⟩,Z2144,Z2768⟩,⟨⟨(R Z949 u115 115),Z3921,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1581,(R Z2271 u76 76),Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z963,Z3926,Z963,Z963⟩,Z1587,(R Z2298 u41 41)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3299,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z3991,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2401⟩,⟨⟨Z540,Z3498,Z540,Z540⟩,⟨Z1354,Z4055,Z1354,Z1354⟩,(R u70 Z1950 70),(R u52 Z2557 52)⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,Z2156,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1011,(R Z3943 u76 76),Z1011,Z1011⟩,Z1624,Z2329⟩,⟨⟨(R u65 Z403 65),Z3316,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1196,Z4007,Z1196,Z1196⟩,(R u52 Z1811 52),Z2425⟩,⟨⟨Z622,Z3579,Z622,Z622⟩,⟨Z1384,(R Z4071 u115 115),Z1384,Z1384⟩,(R u71 Z1999 71),(R u52 Z2650 52)⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4135,Z1516,Z1516⟩,Z2197,Z2802⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3184 u58 58) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1056 u69 69),Z3959,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z443,Z3373,Z443,Z443⟩,⟨(R u121 Z1257 121),(R Z4023 u76 76),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1850 u116 116),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4087,Z1408,Z1408⟩,Z2045,(R u52 Z2666 52)⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,⟨Z1535,Z4151,Z1535,Z1535⟩,Z2227,Z2829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z3975,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,Z2378⟩,⟨⟨Z493,Z3425,Z493,Z493⟩,⟨Z1307,Z4039,Z1307,Z1307⟩,(R Z1904 u69 69),Z2478⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1460,Z4103,Z1460,Z1460⟩,(R u121 Z2106 121),(R Z2748 u125 125)⟩,⟨⟨Z907,Z3910,Z907,Z907⟩,⟨Z1566,Z4167,Z1566,Z1566⟩,Z2243,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2909,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z3930,Z982,Z982⟩,(R Z1609 u64 64),Z2307⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3303,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,Z3995,Z1158,Z1158⟩,Z1763,Z2411⟩,⟨⟨Z552,Z3548,Z552,Z552⟩,⟨(R Z1372 u123 123),Z4059,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1962 7),Z2577⟩,⟨⟨Z781,Z3803,Z781,Z781⟩,⟨Z1494,Z4123,Z1494,Z1494⟩,Z2165,Z2786⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3106 57) 61),Z88,Z88⟩,⟨Z1034,Z3947,Z1034,Z1034⟩,Z1630,Z2335⟩,⟨⟨(R u65 Z411 65),Z3321,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1204,Z4011,Z1204,Z1204⟩,Z1829,Z2431⟩,⟨⟨(R Z630 u69 69),Z3614,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1388,Z4075,Z1388,Z1388⟩,(R u71 Z2004 71),(R u52 Z2654 52)⟩,⟨⟨(R u65 Z837 65),Z3866,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1520,Z4139,Z1520,Z1520⟩,Z2203,Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3204,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1071 6),Z3963,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),Z2362⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨Z1263,(R Z4027 u76 76),Z1263,Z1263⟩,Z1879,Z2465⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4091,Z1416,Z1416⟩,Z2054,Z2700⟩,⟨⟨Z882,Z3897,Z882,Z882⟩,⟨Z1539,(R Z4155 u115 115),Z1539,Z1539⟩,Z2231,Z2836⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3259 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),(R Z3979 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2382⟩,⟨⟨Z513,Z3434,Z513,Z513⟩,⟨(R Z1318 u122 122),Z4043,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),Z2483⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,(R Z4107 u115 115),Z1468,Z1468⟩,Z2117,Z2753⟩,⟨⟨Z919,Z3914,Z919,Z919⟩,Z1571,Z2254,(R u52 Z2872 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2943 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z3934,Z994,Z994⟩,(R Z1613 u64 64),Z2315⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1174,Z3999,Z1174,Z1174⟩,Z1777,Z2415⟩,⟨⟨Z607,Z3566,Z607,Z607⟩,⟨Z1376,Z4063,Z1376,Z1376⟩,(R u7 Z1976 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z791 u76 76),Z3824,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1506,Z4127,Z1506,Z1506⟩,(R Z2169 u122 122),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3116 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z3951,Z1041,Z1041⟩,Z1636,Z2342⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨Z1213,(R Z4015 u76 76),Z1213,Z1213⟩,Z1836,Z2435⟩,⟨⟨(R u6 Z644 6),Z3618,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1392,Z4079,Z1392,Z1392⟩,Z2019,(R u52 Z2658 52)⟩,⟨⟨Z850,Z3874,Z850,Z850⟩,⟨Z1526,Z4143,Z1526,Z1526⟩,(R Z2219 u123 123),Z2812⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3209 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),(R Z3967 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,Z2367⟩,⟨⟨(R Z473 u76 76),Z3388,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4031 u76 76),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1884,Z2469⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨(R Z1426 u76 76),Z4095,(R Z1426 u76 76),(R Z1426 u76 76)⟩,Z2062,Z2732⟩,⟨⟨Z892,Z3902,Z892,Z892⟩,⟨Z1544,Z4159,Z1544,Z1544⟩,Z2235,Z2847⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3291,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z3983,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,Z2386⟩,⟨⟨(R Z522 u76 76),Z3443,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1322,Z4047,Z1322,Z1322⟩,(R u70 Z1935 70),Z2487⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z4111,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2141 u41 41) u58 58),Z2758⟩,⟨⟨Z929,Z3918,Z929,Z929⟩,Z1576,Z2261,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1001 u116 116),Z3938,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1618,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3312,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1190,(R Z4003 u115 115),Z1190,Z1190⟩,(R Z1797 u115 115),Z2420⟩,⟨⟨Z613,Z3574,Z613,Z613⟩,⟨Z1380,Z4067,Z1380,Z1380⟩,(R u71 Z1991 71),Z2613⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,(R (R Z2193 u41 41) u59 59),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 (R u57 Z3123 57) 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z3955,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2353⟩,⟨⟨Z434,Z3352,Z434,Z434⟩,⟨(R u121 Z1249 121),(R Z4019 u76 76),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1846 u116 116),Z2450⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,Z4083,Z1402,Z1402⟩,Z2034,(R u52 Z2662 52)⟩,⟨⟨Z863,Z3879,Z863,Z863⟩,⟨Z1531,(R Z4147 u115 115),Z1531,Z1531⟩,Z2223,Z2817⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u61 Z3226 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1097 70),Z3971,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2372⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨Z1297,Z4035,Z1297,Z1297⟩,Z1892,Z2474⟩,⟨⟨(R u7 Z697 7),Z3716,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1455,Z4099,Z1455,Z1455⟩,(R u121 Z2098 121),Z2739⟩,⟨⟨Z897,Z3906,Z897,Z897⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,Z2239,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3295,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z3987,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1743,Z2390⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨(R (R Z1346 u25 25) u59 59),Z4051,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨Z746,Z3764,Z746,Z746⟩,⟨Z1482,Z4115,Z1482,Z1482⟩,Z2145,Z2771⟩,⟨⟨(R Z950 u115 115),Z3922,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1582,(R Z2272 u76 76),Z2894⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
